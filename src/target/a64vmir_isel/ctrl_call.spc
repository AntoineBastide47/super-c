// ARM64 VMIR comparisons, selects, branches, switches, calls, returns, asm, and varargs lowering.
import target::a64vmir_isel::isel as *;
import target::a64vmir_isel::scalar as *;
import target::a64vmir_isel::simd as *;
import lir::ir as *;
import lir::ir as ir;
import codegen::abi as ab;
import target::aapcs64 as cc;
import codegen::live as lv;
import codegen::obj as ob;
import codegen::place;
import codegen::place as *;
import codegen::gen_core as gc;
import target::a64 as a;
import target::a64vmir as m;
import target::assembler as asmr;
import lir::switches as sws;

extend Isel {
    // ---- Comparisons, flags, `O_SELECT`, `O_BR`, `O_JMP`, parallel phi copies, `O_SWITCH` ----

    // Emit comparison flags for `O_ICMP` `t` and return the AArch64 condition code `cc`.
    pub(module) fn emit_icmp_flags(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, t: Inst) u32 {
        let ty = cr.vt(t.a);
        let cond = t.aux;
        if ty == T_I128 {
            let (alo, ahi) = self.val_i128(cr, mf, t.a);
            let (blo, bhi) = self.val_i128(cr, mf, t.b);
            if cond == C_EQ || cond == C_NE {
                let x0 = mf.new_vreg(false, 8);
                let x1 = mf.new_vreg(false, 8);
                let or = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::logic_reg(true, 2, false, 0, 0, 0, 0, 0), x0, alo, blo, m::AIF_64);
                self.emit_raw2(mf, a::logic_reg(true, 2, false, 0, 0, 0, 0, 0), x1, ahi, bhi, m::AIF_64);
                self.emit_raw(
                    mf,
                    a::logic_reg(true, 1, false, 0, 0, 0, 0, 0),
                    m::RAW_RD | m::RAW_RN | m::RAW_RM,
                    or,
                    x0,
                    x1,
                    m::NO_REG,
                    m::AIF_64,
                );
                self.emit_raw(
                    mf,
                    a::cmp_imm(true, 0, 0),
                    m::RAW_RN | m::RAW_NO_WR,
                    m::NO_REG,
                    or,
                    m::NO_REG,
                    m::NO_REG,
                    m::AIF_64 | m::AIF_WFLAGS,
                );
                return if cond == C_EQ {
                    a::EQ
                } else {
                    a::NE
                };
            }
            // Ordered 128-bit compare via `subs xzr, lo1, lo2; sbcs xzr, hi1, hi2`.
            let swap = cond == C_SGT || cond == C_SLE || cond == C_UGT || cond == C_ULE;
            let (l1, h1, l2, h2) = if swap {
                (blo, bhi, alo, ahi)
            } else {
                (alo, ahi, blo, bhi)
            };
            self.emit_raw(
                mf,
                a::addsub_reg(true, 1, true, a::ZR, 0, 0, 0, 0),
                m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                m::NO_REG,
                l1,
                l2,
                m::NO_REG,
                m::AIF_64 | m::AIF_WFLAGS,
            );
            self.emit_raw(
                mf,
                a::adc(true, 1, true, a::ZR, 0, 0),
                m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                m::NO_REG,
                h1,
                h2,
                m::NO_REG,
                m::AIF_64 | m::AIF_RFLAGS | m::AIF_WFLAGS,
            );
            return switch cond {
                ir::C_SLT | ir::C_SGT => a::LT,
                ir::C_SGE | ir::C_SLE => a::GE,
                ir::C_ULT | ir::C_UGT => a::LO,
                _ => a::HS,
            };
        }

        let bits = type_bits(ty, 8);
        let sf = bits == 64;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        let signed = cond >= C_SLT && cond <= C_SGE;

        // Folded `CARRY_JOIN` compared against 0: carry flag is already live in NZCV.
        let mut kv: u64 = 0;
        if (cond == C_EQ || cond == C_NE) && cr.const_of(t.b, &mut kv) && (kv & mask_of(bits)) == 0 && (t.a & (VPARAM | VFLAG)) == 0 && cr.lv.carry[t.a as usize] == lv::CARRY_JOIN && self.folded[t.a as usize] {
            let (l, eq) = lv::join_link(cr.b(), t.a);
            let sub = cr.b().insts[l as usize].op == O_SUBO;
            let cc = if sub != eq {
                a::LO
            } else {
                a::HS
            };
            return if cond == C_EQ {
                a::invert(cc)
            } else {
                cc
            };
        }
        // Fold `reduce_or(16B vec) ==/!= 0` -> `umaxp.4s` + `fmov` + `cmp #0` (`mask.any()`).
        if (cond == C_EQ || cond == C_NE) && cr.const_of(t.b, &mut kv) && (kv & mask_of(bits)) == 0 && (t.a & (VPARAM | VFLAG)) == 0 {
            let at = cr.b().insts[t.a as usize];
            if at.op == O_VOP && cr.lv.pfold[t.a as usize] {
                let v = cr.b().pool[at.a as usize];
                if in_vreg(cr.vt(v)) && type_bytes(cr.vt(v), 8) == 16 {
                    let rv = self.val_reg(cr, cfg, mf, v);
                    let tv = mf.new_vreg(true, 16);
                    let gp = mf.new_vreg(false, 8);
                    self.emit_raw2(mf, 0x6EA0A400u32, tv, rv, rv, m::AIF_FP);
                    self.emit_raw1(mf, a::fmov_gv(true, false, 0, 0), gp, tv, m::AIF_64);
                    self.emit_cmp_raw(mf, a::cmp_imm(true, 0, 0), m::RAW_RN | m::RAW_NO_WR, gp, m::NO_REG, m::AIF_64);
                    return a64_cond(cond);
                }
            }
            if at.op == O_AND && at.ty == ty {
                let mut km: u64 = 0;
                if cr.const_of(at.b, &mut km) {
                    let mask = km & mask_of(bits);
                    let nrs = a::logical_imm(mask, sf);
                    if nrs != NONE {
                        let rn = self.val_reg(cr, cfg, mf, at.a);
                        self.emit_cmp_raw(
                            mf,
                            a::logic_imm(sf, 3, a::ZR, 0, nrs),
                            m::RAW_RN | m::RAW_NO_WR,
                            rn,
                            m::NO_REG,
                            fl64,
                        );
                        return a64_cond(cond);
                    }
                }
                if bits >= 32 {
                    let rn = self.val_reg(cr, cfg, mf, at.a);
                    let rm = self.val_reg(cr, cfg, mf, at.b);
                    self.emit_cmp_raw(
                        mf,
                        a::logic_reg(sf, 3, false, a::ZR, 0, 0, 0, 0),
                        m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                        rn,
                        rm,
                        fl64,
                    );
                    return a64_cond(cond);
                }
            }
        }

        // Folded 32->64 extension in compare (`cmp x, w, uxtw/sxtw`).
        if sf {
            let xb = self.ext_use_opt(cr, t.b);
            if xb != 0 {
                let ra = self.val_reg(cr, cfg, mf, t.a);
                let rm = self.val_reg(cr, cfg, mf, cr.b().insts[t.b as usize].a);
                self.emit_cmp_raw(
                    mf,
                    a::addsub_ext(true, 1, true, a::ZR, 0, 0, xb, 0),
                    m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                    ra,
                    rm,
                    m::AIF_64,
                );
                return a64_cond(cond);
            }
            let xa = self.ext_use_opt(cr, t.a);
            if xa != 0 {
                let rb = self.val_reg(cr, cfg, mf, t.b);
                let rm = self.val_reg(cr, cfg, mf, cr.b().insts[t.a as usize].a);
                self.emit_cmp_raw(
                    mf,
                    a::addsub_ext(true, 1, true, a::ZR, 0, 0, xa, 0),
                    m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                    rb,
                    rm,
                    m::AIF_64,
                );
                return a64_cond(swap_icmp(cond));
            }
        }

        // Narrow equality with 0: `cmp #0` (or producer flag-upgrade) when clean, `tst #1` for bools, else `tst #mask`.
        if bits < 32 && (cond == C_EQ || cond == C_NE) && cr.const_of(t.b, &mut kv) && (kv & mask_of(bits)) == 0 {
            let rn = self.val_reg(cr, cfg, mf, t.a);
            if self.clean[self.vx(t.a) as usize] || cr.is_clean_z(t.a, false) || cr.arrived_ext(t.a, false) {
                let fc = self.try_upgrade_set_flags(mf, rn, false, cond);
                if fc != NONE {
                    return fc;
                }
                self.emit_cmp_raw(mf, a::cmp_imm(false, 0, 0), m::RAW_RN | m::RAW_NO_WR, rn, m::NO_REG, 0);
                return a64_cond(cond);
            }
            let mask = if bits == 8 && self.is_bool_val(cr, t.a, 4) {
                1u64
            } else {
                mask_of(bits)
            };
            self.emit_cmp_raw(
                mf,
                a::logic_imm(false, 3, a::ZR, 0, a::logical_imm(mask, false)),
                m::RAW_RN | m::RAW_NO_WR,
                rn,
                m::NO_REG,
                0,
            );
            return a64_cond(cond);
        }

        // Immediate RHS compare (`cmp` / `cmn` / power-of-two `tst`).
        if cr.const_of(t.b, &mut kv) {
            let rn = if bits < 32 {
                if signed {
                    self.val_sext(cr, cfg, mf, t.a, ty, false)
                } else {
                    self.val_zext(cr, cfg, mf, t.a, ty)
                }
            } else {
                self.val_reg(cr, cfg, mf, t.a)
            };
            let sv = if signed {
                sign_ext_imm(kv, bits)
            } else {
                (kv & mask_of(bits)) as i64
            };
            if sv == 0 {
                let fc = self.try_upgrade_set_flags(mf, rn, sf, cond);
                if fc != NONE {
                    return fc;
                }
            }
            if sv >= 0 && sv < 4096 {
                self.emit_cmp_raw(mf, a::cmp_imm(sf, 0, sv as u32), m::RAW_RN | m::RAW_NO_WR, rn, m::NO_REG, fl64);
                return a64_cond(cond);
            }
            if sv < 0 && sv > -4096 {
                self.emit_cmp_raw(mf, a::cmn_imm(sf, 0, (-sv) as u32), m::RAW_RN | m::RAW_NO_WR, rn, m::NO_REG, fl64);
                return a64_cond(cond);
            }
            let neg = 0u64.wrapping_sub(kv) & mask_of(bits);
            if !signed && bits >= 32 && neg != 0 && neg < 4096 {
                self.emit_cmp_raw(mf, a::cmn_imm(sf, 0, neg as u32), m::RAW_RN | m::RAW_NO_WR, rn, m::NO_REG, fl64);
                return a64_cond(cond);
            }
            // Power-of-two unsigned bound: `x >= 2^j` / `x < 2^j` via `tst x, #~(2^j - 1)`.
            let m = mask_of(bits);
            let lo = if cond == C_UGT || cond == C_ULE {
                kv & m
            } else {
                (kv & m).wrapping_sub(1)
            };
            if (cond == C_UGT || cond == C_ULE || cond == C_UGE || cond == C_ULT) && (kv & m) >= 4096 && lo < m && (lo & lo + 1) == 0 {
                let nrs = a::logical_imm(m & ~lo, sf);
                if nrs != NONE {
                    self.emit_cmp_raw(
                        mf,
                        a::logic_imm(sf, 3, a::ZR, 0, nrs),
                        m::RAW_RN | m::RAW_NO_WR,
                        rn,
                        m::NO_REG,
                        fl64,
                    );
                    return a64_cond(
                        if cond == C_UGT || cond == C_UGE {
                            C_NE
                        } else {
                            C_EQ
                        },
                    );
                }
            }
            if sv > 0 && sv < 16777216 && (sv & 0xFFF) == 0 {
                self.emit_cmp_raw(
                    mf,
                    a::addsub_imm(sf, 1, true, a::ZR, 0, (sv >> 12) as u32, true),
                    m::RAW_RN | m::RAW_NO_WR,
                    rn,
                    m::NO_REG,
                    fl64,
                );
                return a64_cond(cond);
            }
            if sv < 0 && sv > -16777216 && (-sv & 0xFFF) == 0 {
                self.emit_cmp_raw(
                    mf,
                    a::addsub_imm(sf, 0, true, a::ZR, 0, (-sv >> 12) as u32, true),
                    m::RAW_RN | m::RAW_NO_WR,
                    rn,
                    m::NO_REG,
                    fl64,
                );
                return a64_cond(cond);
            }
            let rm = self.val_reg(cr, cfg, mf, t.b);
            self.emit_cmp_raw(
                mf,
                a::addsub_reg(sf, 1, true, a::ZR, 0, 0, 0, 0),
                m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                rn,
                rm,
                fl64,
            );
            return a64_cond(cond);
        }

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
        // Check if an earlier `sub rd, rn, rm` (or `sub rd, rm, rn`) in the same block can be upgraded to `subs`,
        // or if the exact same `cmp rn, rm` / `cmp rm, rn` is already live in NZCV!
        if bits >= 32 {
            let sub_cc = self.try_upgrade_sub_flags(mf, rn, rm, sf, cond);
            if sub_cc != NONE {
                return sub_cc;
            }
        }
        let cmp_w = a::addsub_reg(sf, 1, true, a::ZR, 0, 0, 0, 0);
        let swapped = self.emit_cmp_raw_swap(mf, cmp_w, m::RAW_RN | m::RAW_RM | m::RAW_NO_WR, rn, rm, fl64);
        return a64_cond(
            if swapped {
                swap_icmp(cond)
            } else {
                cond
            },
        );
    }

    const fn is_flag_clobber(ins: &m::MInst) bool {
        if (ins.fl & m::AIF_WFLAGS) != 0 {
            return true;
        }
        let op = ins.op;
        return op == m::AI_CALL || op == m::AI_TAILCALL || op == m::AI_ASM || op == m::AI_INTRIN || op == m::AI_ATOMIC || op == m::AI_MEMSET || op == m::AI_MEMCPY || op == m::AI_MEM_COPY_SLOTS || op == m::AI_VAARG || op == m::AI_DIT_ON || op == m::AI_DIT_OFF || op == m::AI_CANARY_CHK || op == m::AI_MASKED_MEM || op == m::AI_SYMADDR && (ins.sub == m::SYM_TLV_MACHO || ins.sub == m::SYM_TLSDESC_ELF);
    }

    // Emit a flag-setting `AI_RAW` comparison/test, skipping emission if the most recent flag-writer in
    // the current MIR block already executed the exact same comparison on the same SSA vregs.
    fn emit_cmp_raw(self: &Self, mf: &mut m::MirFn, word: u32, raw_fl: u8, rn: u32, rm: u32, fl: u16) {
        let lo = mf.blocks[self.cur_mblk as usize].lo as usize;
        let mut idx = mf.insts.len();
        while idx > lo {
            idx -= 1;
            let ins = mf.insts[idx];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            let writes_r = !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) && (ins.dst != m::NO_REG && (ins.dst == rn || ins.dst == rm) || ins.dst2 != m::NO_REG && (ins.dst2 == rn || ins.dst2 == rm));
            if Isel::is_flag_clobber(&ins) {
                if ins.op == m::AI_RAW && ins.sub == raw_fl && ins.imm_idx == word && ins.src0 == rn && ins.src1 == rm {
                    return;
                }
                break;
            }
            if writes_r {
                break;
            }
        }
        self.emit_raw(mf, word, raw_fl, m::NO_REG, rn, rm, m::NO_REG, fl | m::AIF_WFLAGS);
    }

    // Like `emit_cmp_raw`, also reusing `cmp rm, rn` (returning `true` if mirrored).
    fn emit_cmp_raw_swap(self: &Self, mf: &mut m::MirFn, word: u32, raw_fl: u8, rn: u32, rm: u32, fl: u16) bool {
        let lo = mf.blocks[self.cur_mblk as usize].lo as usize;
        let mut idx = mf.insts.len();
        while idx > lo {
            idx -= 1;
            let ins = mf.insts[idx];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            let writes_r = !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) && (ins.dst != m::NO_REG && (ins.dst == rn || ins.dst == rm) || ins.dst2 != m::NO_REG && (ins.dst2 == rn || ins.dst2 == rm));
            if Isel::is_flag_clobber(&ins) {
                if ins.op == m::AI_RAW && ins.sub == raw_fl && ins.imm_idx == word {
                    if ins.src0 == rn && ins.src1 == rm {
                        return false;
                    }
                    if ins.src0 == rm && ins.src1 == rn {
                        return true;
                    }
                }
                break;
            }
            if writes_r {
                break;
            }
        }
        self.emit_raw(mf, word, raw_fl, m::NO_REG, rn, rm, m::NO_REG, fl | m::AIF_WFLAGS);
        return false;
    }

    // Upgrade a preceding `add`/`sub`/`and`/`bic` producing `r` in the current block to set NZCV flags (`S=1`).
    fn try_upgrade_set_flags(self: &Self, mf: &mut m::MirFn, r: u32, sf: bool, c: u16) u32 {
        let lo = mf.blocks[self.cur_mblk as usize].lo as usize;
        let mut idx = mf.insts.len();
        while idx > lo {
            idx -= 1;
            let ins = mf.insts[idx];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if Isel::is_flag_clobber(&ins) || (ins.fl & m::AIF_RFLAGS) != 0 {
                return NONE;
            }
            if ins.op == m::AI_RAW && ins.dst == r && (ins.sub & m::RAW_RD) != 0 && (ins.sub & m::RAW_NO_WR) == 0 {
                let w = ins.imm_idx;
                if w >> 31 != 0 != sf {
                    return NONE;
                }
                let arith = (w & 0x3F200000) == 0x0B000000 || (w & 0x3F800000) == 0x11000000;
                let logic = (w & 0x7F000000) == 0x0A000000 || (w & 0x7F800000) == 0x12000000;
                if !arith && !logic {
                    return NONE;
                }
                let cc = if c == C_EQ || c == C_NE {
                    a64_cond(c)
                } else if c == C_SLT {
                    a::MI
                } else if c == C_SGE {
                    a::PL
                } else if logic && (c == C_SGT || c == C_SLE) {
                    a64_cond(c)
                } else {
                    return NONE;
                };
                if arith {
                    mf.insts.index_mut(idx).imm_idx = w | 1u32 << 29;
                } else {
                    mf.insts.index_mut(idx).imm_idx = w | 3u32 << 29;
                }
                mf.insts.index_mut(idx).fl |= m::AIF_WFLAGS;
                return cc;
            }
        }
        return NONE;
    }

    // Upgrade a preceding `sub rd, rn, rm` (or `sub rd, rm, rn`) in the current block to `subs` and reuse NZCV.
    fn try_upgrade_sub_flags(self: &Self, mf: &mut m::MirFn, rn: u32, rm: u32, sf: bool, c: u16) u32 {
        let lo = mf.blocks[self.cur_mblk as usize].lo as usize;
        let sub_pat = a::addsub_reg(sf, 1, false, 0, 0, 0, 0, 0) & 0xFFE0FC00;
        let subs_pat = a::addsub_reg(sf, 1, true, 0, 0, 0, 0, 0) & 0xFFE0FC00;
        let mut saw_rflags = false;
        let mut idx = mf.insts.len();
        while idx > lo {
            idx -= 1;
            let ins = mf.insts[idx];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::AI_RAW && (ins.sub & (m::RAW_RN | m::RAW_RM)) == (m::RAW_RN | m::RAW_RM) {
                let msk = ins.imm_idx & 0xFFE0FC00;
                if msk == subs_pat && (ins.fl & m::AIF_WFLAGS) != 0 {
                    if ins.src0 == rn && ins.src1 == rm {
                        return a64_cond(c);
                    }
                    if ins.src0 == rm && ins.src1 == rn {
                        return a64_cond(swap_icmp(c));
                    }
                    return NONE;
                }
                if !saw_rflags && msk == sub_pat && (ins.fl & m::AIF_WFLAGS) == 0 {
                    if ins.src0 == rn && ins.src1 == rm {
                        mf.insts.index_mut(idx).imm_idx |= 1u32 << 29;
                        mf.insts.index_mut(idx).fl |= m::AIF_WFLAGS;
                        return a64_cond(c);
                    }
                    if ins.src0 == rm && ins.src1 == rn {
                        mf.insts.index_mut(idx).imm_idx |= 1u32 << 29;
                        mf.insts.index_mut(idx).fl |= m::AIF_WFLAGS;
                        return a64_cond(swap_icmp(c));
                    }
                }
            }
            if Isel::is_flag_clobber(&ins) {
                return NONE;
            }
            if (ins.fl & m::AIF_RFLAGS) != 0 {
                saw_rflags = true;
            }
            if !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) && (ins.dst == rn || ins.dst2 == rn || ins.dst == rm || ins.dst2 == rm) {
                return NONE;
            }
        }
        return NONE;
    }

    // Conjunction / disjunction chain (`cr.lv.conj[v] != 0`) via `ccmp` / `ccmn`.
    pub(module) fn emit_conj_flags(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, v: Value) u32 {
        let b = cr.b();
        let t = b.insts[v as usize];
        let b_leaf = cr.lv.conj[t.b as usize] == 0;
        let b_tst = (t.b & (VPARAM | VFLAG)) == 0 && {
            let x = b.insts[t.b as usize];
            (x.a & (VPARAM | VFLAG)) == 0 && cr.lv.pfold[x.a as usize] && b.insts[x.a as usize].op == O_AND
        };
        let (first, leaf) = if b_leaf && !b_tst {
            (t.a, t.b)
        } else {
            (t.b, t.a)
        };
        let c1 = if cr.lv.conj[first as usize] != 0 {
            self.emit_conj_flags(cr, cfg, mf, first)
        } else {
            self.emit_icmp_flags(cr, cfg, mf, b.insts[first as usize])
        };
        let l = b.insts[leaf as usize];
        let c = l.aux;
        let ty = cr.vt(l.a);
        let bits = type_bits(ty, 8);
        let sf = bits == 64;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        let signed = c >= C_SLT && c <= C_SGE;
        let ra = if bits < 32 {
            if signed {
                self.val_sext(cr, cfg, mf, l.a, ty, false)
            } else {
                self.val_zext(cr, cfg, mf, l.a, ty)
            }
        } else {
            self.val_reg(cr, cfg, mf, l.a)
        };
        let lc = a64_cond(c);
        let and = t.op == O_AND;
        let run = if and {
            c1
        } else {
            a::invert(c1)
        };
        let nzcv = if and {
            a::nzcv_for(a::invert(lc))
        } else {
            a::nzcv_for(lc)
        };
        let mut k: u64 = 0;
        if cr.const_of(l.b, &mut k) {
            let kv: i64 = if signed {
                sign_ext_imm(k, bits)
            } else {
                (k & mask_of(bits)) as i64
            };
            if kv >= 0 && kv < 32 {
                self.emit_raw(
                    mf,
                    a::ccmp(sf, false, true, 0, kv as u32, nzcv, run),
                    m::RAW_RN | m::RAW_NO_WR,
                    m::NO_REG,
                    ra,
                    m::NO_REG,
                    m::NO_REG,
                    fl64 | m::AIF_RFLAGS | m::AIF_WFLAGS,
                );
                return lc;
            }
            if kv < 0 && kv > -32 {
                self.emit_raw(
                    mf,
                    a::ccmn_imm(sf, 0, (-kv) as u32, nzcv, run),
                    m::RAW_RN | m::RAW_NO_WR,
                    m::NO_REG,
                    ra,
                    m::NO_REG,
                    m::NO_REG,
                    fl64 | m::AIF_RFLAGS | m::AIF_WFLAGS,
                );
                return lc;
            }
            let neg = 0u64.wrapping_sub(k) & mask_of(bits);
            if !signed && bits >= 32 && neg != 0 && neg < 32 {
                self.emit_raw(
                    mf,
                    a::ccmn_imm(sf, 0, neg as u32, nzcv, run),
                    m::RAW_RN | m::RAW_NO_WR,
                    m::NO_REG,
                    ra,
                    m::NO_REG,
                    m::NO_REG,
                    fl64 | m::AIF_RFLAGS | m::AIF_WFLAGS,
                );
                return lc;
            }
        }
        let rb = if bits < 32 {
            if signed {
                self.val_sext(cr, cfg, mf, l.b, ty, false)
            } else {
                self.val_zext(cr, cfg, mf, l.b, ty)
            }
        } else {
            self.val_reg(cr, cfg, mf, l.b)
        };
        self.emit_raw(
            mf,
            a::ccmp(sf, false, false, 0, 0, nzcv, run),
            m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
            m::NO_REG,
            ra,
            rb,
            m::NO_REG,
            fl64 | m::AIF_RFLAGS | m::AIF_WFLAGS,
        );
        return lc;
    }

    // Emit FP comparison flags for `O_FCMP` `t`. Returns `(cc, extra_mode)` where:
    // `extra_mode == 0`: single condition `cc` is exact
    // `extra_mode == 1`: `ONE` (`MI || GT` = `NE && VC`, handled via `ccmp` or two-branch)
    // `extra_mode == 2`: `UEQ` (`EQ || VS`)
    fn emit_fcmp_flags(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, t: Inst) (u32, u8) {
        let ty = cr.vt(t.a);
        let d = ty == T_F64;
        let rn = self.val_reg(cr, cfg, mf, t.a);
        // Check zero RHS for `fcmp rn, #0.0`.
        let mut is_zero = false;
        if (t.b & (VPARAM | VFLAG)) == 0 {
            let bt = cr.b().insts[t.b as usize];
            if bt.op == O_FCONST {
                let bits = bt.b as u64 << 32 | bt.a as u64;
                is_zero = if d {
                    bits << 1 == 0
                } else {
                    (bits & 0x7FFFFFFF) == 0
                };
            }
        }
        if is_zero {
            self.emit_raw(
                mf,
                a::fcmp_zero(d, 0),
                m::RAW_RN | m::RAW_NO_WR,
                m::NO_REG,
                rn,
                m::NO_REG,
                m::NO_REG,
                m::AIF_FP | m::AIF_WFLAGS,
            );
        } else {
            let rm = self.val_reg(cr, cfg, mf, t.b);
            self.emit_raw(
                mf,
                a::fcmp(d, 0, 0),
                m::RAW_RN | m::RAW_RM | m::RAW_NO_WR,
                m::NO_REG,
                rn,
                rm,
                m::NO_REG,
                m::AIF_FP | m::AIF_WFLAGS,
            );
        }
        if t.aux == C_ONE {
            return (a::NE, 1u8);
        }
        if t.aux == C_UEQ {
            return (a::EQ, 2u8);
        }
        return (a64_fcond(t.aux), 0u8);
    }

    const fn set_live_cmp(self: &mut Self, mf: &m::MirFn, cond_v: u32, cc: u32) {
        self.live_cmp = cond_v;
        self.live_cmp_cc = cc;
        self.live_cmp_at = mf.insts.len() as u32;
        self.live_cmp_mblk = self.cur_mblk;
    }

    const fn live_cmp_valid(self: &mut Self, mf: &m::MirFn, cond_v: Value) bool {
        if self.live_cmp == NONE || (cond_v & (VPARAM | VFLAG)) != 0 || self.live_cmp != cond_v || self.live_cmp_mblk != self.cur_mblk {
            return false;
        }
        let n = mf.insts.len() as u32;
        if self.live_cmp_at > n {
            self.live_cmp = NONE;
            return false;
        }
        for k in self.live_cmp_at..n {
            let ins = mf.insts[k as usize];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if Isel::is_flag_clobber(&ins) {
                self.live_cmp = NONE;
                return false;
            }
        }
        self.live_cmp_at = n;
        return true;
    }

    pub(module) fn lower_icmp(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let dst = self.ensure_vreg(mf, i, T_I8);
        let cc = self.emit_icmp_flags(cr, cfg, mf, t);
        self.emit_raw(mf, a::cset(false, 0, cc), m::RAW_RD, dst, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
        self.clean[i as usize] = true;
        self.set_live_cmp(mf, i, cc);
    }

    pub(module) fn lower_fcmp(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let dst = self.ensure_vreg(mf, i, T_I8);
        let (cc, mode) = self.emit_fcmp_flags(cr, cfg, mf, t);
        if mode == 0 {
            self.emit_raw(mf, a::cset(false, 0, cc), m::RAW_RD, dst, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
            self.set_live_cmp(mf, i, cc);
        } else if mode == 1 {
            // `ONE` = `NE && VC` (ordered and not equal = `MI || GT`).
            let t0 = mf.new_vreg(false, 8);
            let t1 = mf.new_vreg(false, 8);
            self.emit_raw(mf, a::cset(false, 0, a::MI), m::RAW_RD, t0, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
            self.emit_raw(mf, a::cset(false, 0, a::GT), m::RAW_RD, t1, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
            self.emit_raw2(mf, a::logic_reg(false, 1, false, 0, 0, 0, 0, 0), dst, t0, t1, 0);
        } else {
            // `UEQ` = `EQ || VS`.
            let t0 = mf.new_vreg(false, 8);
            let t1 = mf.new_vreg(false, 8);
            self.emit_raw(mf, a::cset(false, 0, a::EQ), m::RAW_RD, t0, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
            self.emit_raw(mf, a::cset(false, 0, a::VS), m::RAW_RD, t1, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
            self.emit_raw2(mf, a::logic_reg(false, 1, false, 0, 0, 0, 0, 0), dst, t0, t1, 0);
        }
        self.clean[i as usize] = true;
    }

    // Emit condition flags for a boolean SSA value `cond_v` (reusing live NZCV or folding `O_ICMP`/`O_FCMP`/`conj`).
    pub(module) fn emit_cond_flags(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        cond_v: Value,
    ) u32 {
        if self.live_cmp_valid(mf, cond_v) {
            return self.live_cmp_cc;
        }
        if (cond_v & (VPARAM | VFLAG)) == 0 {
            if cr.lv.conj[cond_v as usize] != 0 && (self.folded[cond_v as usize] || cr.lv.pfold[cond_v as usize]) {
                let cc = self.emit_conj_flags(cr, cfg, mf, cond_v);
                self.set_live_cmp(mf, cond_v, cc);
                return cc;
            }
            if self.folded[cond_v as usize] {
                if cr.lv.carry[cond_v as usize] == lv::CARRY_JOIN {
                    let (l, eq) = lv::join_link(cr.b(), cond_v);
                    let sub = cr.b().insts[l as usize].op == O_SUBO;
                    return if sub != eq {
                        a::LO
                    } else {
                        a::HS
                    };
                }
                let ct = cr.b().insts[cond_v as usize];
                if ct.op == O_ICMP {
                    let cc = self.emit_icmp_flags(cr, cfg, mf, ct);
                    self.set_live_cmp(mf, cond_v, cc);
                    return cc;
                }
                if ct.op == O_FCMP {
                    let (cc, mode) = self.emit_fcmp_flags(cr, cfg, mf, ct);
                    if mode == 0 {
                        self.set_live_cmp(mf, cond_v, cc);
                        return cc;
                    }
                }
            }
        }
        let r = self.val_reg(cr, cfg, mf, cond_v);
        if (cond_v & VFLAG) != 0 {
            self.emit_cmp_raw(
                mf,
                a::addsub_imm(false, 1, true, a::ZR, 0, 0, false),
                m::RAW_RN | m::RAW_NO_WR,
                r,
                m::NO_REG,
                0,
            );
            return a::NE;
        }
        let cty = cr.vt(cond_v);
        let bits = type_bits(cty, 8);
        if bits == 64 {
            let fc = self.try_upgrade_set_flags(mf, r, true, C_NE);
            if fc != NONE {
                return fc;
            }
            self.emit_cmp_raw(
                mf,
                a::addsub_imm(true, 1, true, a::ZR, 0, 0, false),
                m::RAW_RN | m::RAW_NO_WR,
                r,
                m::NO_REG,
                m::AIF_64,
            );
        } else if bits == 32 || self.clean[self.vx(cond_v) as usize] || cr.arrived_ext(cond_v, false) {
            let fc = self.try_upgrade_set_flags(mf, r, false, C_NE);
            if fc != NONE {
                return fc;
            }
            self.emit_cmp_raw(
                mf,
                a::addsub_imm(false, 1, true, a::ZR, 0, 0, false),
                m::RAW_RN | m::RAW_NO_WR,
                r,
                m::NO_REG,
                0,
            );
        } else if bits == 16 {
            self.emit_cmp_raw(
                mf,
                a::logic_imm(false, 3, a::ZR, 0, a::logical_imm(0xFFFFu64, false)),
                m::RAW_RN | m::RAW_NO_WR,
                r,
                m::NO_REG,
                0,
            );
        } else {
            let mask = if self.is_bool_val(cr, cond_v, 4) {
                1u64
            } else {
                0xFFu64
            };
            self.emit_cmp_raw(
                mf,
                a::logic_imm(false, 3, a::ZR, 0, a::logical_imm(mask, false)),
                m::RAW_RN | m::RAW_NO_WR,
                r,
                m::NO_REG,
                0,
            );
        }
        return a::NE;
    }

    const fn same_sign_of(self: &Self, cr: &place::Core, y: Value, x: Value) bool {
        if (y & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let s = cr.b().insts[y as usize];
        if s.op != O_SELECT || s.c != x || (s.a & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let q = cr.b().insts[s.a as usize];
        let bits = type_bits(s.ty, 8);
        let mut kv: u64 = 0;
        let mut kq: u64 = 0;
        if q.op != O_ICMP || q.a != x || !cr.const_of(s.b, &mut kv) || !cr.const_of(q.b, &mut kq) {
            return false;
        }
        let kvs = sign_ext_imm(kv, bits);
        let kqs = sign_ext_imm(kq, bits);
        return kvs >= 0 && (q.aux == C_SGT && kqs >= -1 || q.aux == C_SGE && kqs >= 0);
    }

    const fn match_max_zero(self: &Self, cr: &place::Core, t: Inst) Value {
        let bits = type_bits(t.ty, 8);
        if !is_int(t.ty) || bits != 32 && bits != 64 || (t.a & (VPARAM | VFLAG)) != 0 || cr.lv.conj[t.a as usize] != 0 {
            return VNONE;
        }
        let c = cr.b().insts[t.a as usize];
        let mut z: u64 = 1;
        if c.op != O_ICMP || !cr.const_of(c.b, &mut z) || z != 0 || cr.vt(c.a) != t.ty {
            return VNONE;
        }
        let mut k: u64 = 1;
        let low = (c.aux == C_SLT || c.aux == C_SLE) && cr.const_of(t.b, &mut k) && k == 0;
        let high = (c.aux == C_SGT || c.aux == C_SGE) && cr.const_of(t.c, &mut k) && k == 0;
        let y = if low {
            t.c
        } else if high {
            t.b
        } else {
            return VNONE;
        };
        return if y == c.a || self.same_sign_of(cr, y, c.a) {
            y
        } else {
            VNONE
        };
    }

    pub(module) fn lower_select(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let ty = t.ty;
        if ty == T_I128 {
            let (dlo, dhi) = self.ensure_i128(mf, i);
            let (tlo, thi) = self.val_i128(cr, mf, t.b);
            let (flo, fhi) = self.val_i128(cr, mf, t.c);
            let cc = self.emit_cond_flags(cr, cfg, mf, t.a);
            self.emit_raw2(mf, a::csel(true, 0, 0, 0, 0, 0, cc), dlo, tlo, flo, m::AIF_64 | m::AIF_RFLAGS);
            self.emit_raw2(mf, a::csel(true, 0, 0, 0, 0, 0, cc), dhi, thi, fhi, m::AIF_64 | m::AIF_RFLAGS);
            return;
        }
        if is_vec(ty) {
            self.lower_vec_select(cr, cfg, mf, i, t);
            return;
        }
        let dst = self.ensure_vreg(mf, i, ty);
        if is_float(ty) {
            let d = ty == T_F64;
            let rn = self.val_reg(cr, cfg, mf, t.b);
            let rm = self.val_reg(cr, cfg, mf, t.c);
            let cc = self.emit_cond_flags(cr, cfg, mf, t.a);
            self.emit_raw2(mf, a::fcsel(d, 0, 0, 0, cc), dst, rn, rm, m::AIF_FP | m::AIF_RFLAGS);
            return;
        }
        let bits = type_bits(ty, 8);
        let sf = bits == 64;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        // `max(x, 0)` -> `bic rd, x, x, asr #(bits - 1)`, no comparison.
        let mz = self.match_max_zero(cr, t);
        if mz != VNONE {
            let rx = self.val_reg(cr, cfg, mf, mz);
            self.emit_raw2(mf, a::logic_reg(sf, 0, true, 0, 0, 0, 2, bits - 1), dst, rx, rx, fl64);
            return;
        }
        // FEAT_CSSC `smin`/`smax`/`umin`/`umax` and `abs`.
        if cfg.cpu.cssc && is_int(ty) && bits <= 64 && (t.a & (VPARAM | VFLAG)) == 0 && cr.lv.conj[t.a as usize] == 0 {
            let c = cr.b().insts[t.a as usize];
            if c.op == O_ICMP && c.aux >= C_SLT && c.aux <= C_UGE && cr.vt(c.a) == ty {
                let direct = t.b == c.a && t.c == c.b;
                if direct || t.b == c.b && t.c == c.a {
                    let less = c.aux == C_SLT || c.aux == C_SLE || c.aux == C_ULT || c.aux == C_ULE;
                    let signed = c.aux >= C_SLT && c.aux <= C_SGE;
                    let opc = if less == direct {
                        2u32
                    } else {
                        0u32
                    } | if signed {
                        0u32
                    } else {
                        1u32
                    };
                    let rn = if bits < 32 {
                        if signed {
                            self.val_sext(cr, cfg, mf, c.a, ty, false)
                        } else {
                            self.val_zext(cr, cfg, mf, c.a, ty)
                        }
                    } else {
                        self.val_reg(cr, cfg, mf, c.a)
                    };
                    let mut k: u64 = 0;
                    let kv: i64 = if !cr.const_of(c.b, &mut k) {
                        256
                    } else if signed {
                        sign_ext_imm(k, bits)
                    } else {
                        (k & mask_of(bits)) as i64
                    };
                    if a::minmax_imm_fits(opc, kv) {
                        self.emit_raw1(mf, a::minmax_imm(sf, opc, 0, 0, kv), dst, rn, fl64);
                    } else {
                        let rm = if bits < 32 {
                            if signed {
                                self.val_sext(cr, cfg, mf, c.b, ty, false)
                            } else {
                                self.val_zext(cr, cfg, mf, c.b, ty)
                            }
                        } else {
                            self.val_reg(cr, cfg, mf, c.b)
                        };
                        self.emit_raw2(mf, a::dp2(sf, a::DP2_SMAX + opc, 0, 0, 0), dst, rn, rm, fl64);
                    }
                    if bits == 32 || bits < 32 && !signed {
                        self.clean[i as usize] = true;
                    }
                    return;
                }
            }
            let mut z: u64 = 1;
            if c.op == O_ICMP && cr.const_of(c.b, &mut z) && z == 0 && cr.vt(c.a) == ty && (c.aux == C_SLT || c.aux == C_SLE || c.aux == C_SGT || c.aux == C_SGE) {
                let below = c.aux == C_SLT || c.aux == C_SLE;
                let (neg, x) = if below {
                    (t.b, t.c)
                } else {
                    (t.c, t.b)
                };
                let (kind, base) = lv::cs_base(cr.b(), neg);
                if x == c.a && kind == lv::CS_NEG && base == x {
                    let rn = if bits < 32 {
                        self.val_sext(cr, cfg, mf, x, ty, false)
                    } else {
                        self.val_reg(cr, cfg, mf, x)
                    };
                    self.emit_raw1(mf, a::dp1(sf, a::DP1_ABS, 0, 0), dst, rn, fl64);
                    if bits == 32 {
                        self.clean[i as usize] = true;
                    }
                    return;
                }
            }
        }

        // Pre-check `csinc`/`csinv`/`csneg` BEFORE emitting condition flags so operand materialization cannot clobber NZCV.
        let b = cr.b();
        let fb = (t.b & (VPARAM | VFLAG)) == 0 && (cr.lv.pfold[t.b as usize] || lv::neg_sub(b, t.b, t.c));
        let fc = (t.c & (VPARAM | VFLAG)) == 0 && (cr.lv.pfold[t.c as usize] || lv::neg_sub(b, t.c, t.b));
        if fb || fc {
            let (side, x, inv_cc) = if fb {
                (t.b, t.c, true)
            } else {
                (t.c, t.b, false)
            };
            let (kind, base) = if lv::neg_sub(b, side, x) {
                (lv::CS_NEG, x)
            } else {
                lv::cs_base(b, side)
            };
            if kind != 0 {
                let mut kz: u64 = 1;
                let xz = cr.const_of(x, &mut kz) && (kz & mask_of(bits)) == 0;
                let rx = if xz {
                    m::NO_REG
                } else {
                    self.val_reg(cr, cfg, mf, x)
                };
                let rm = if base == x {
                    rx
                } else {
                    self.val_reg(cr, cfg, mf, base)
                };
                let cc0 = self.emit_cond_flags(cr, cfg, mf, t.a);
                let cond = if inv_cc {
                    a::invert(cc0)
                } else {
                    cc0
                };
                let (op, o2) = if kind == lv::CS_INC {
                    (0u32, 1u32)
                } else if kind == lv::CS_NOT {
                    (1u32, 0u32)
                } else {
                    (1u32, 1u32)
                };
                if xz && rm == m::NO_REG {
                    self.emit_raw(
                        mf,
                        a::csel(sf, op, o2, 0, a::ZR, a::ZR, cond),
                        m::RAW_RD,
                        dst,
                        m::NO_REG,
                        m::NO_REG,
                        m::NO_REG,
                        fl64 | m::AIF_RFLAGS,
                    );
                } else if xz {
                    self.emit_raw(
                        mf,
                        a::csel(sf, op, o2, 0, a::ZR, 0, cond),
                        m::RAW_RD | m::RAW_RM_AS_RN,
                        dst,
                        rm,
                        m::NO_REG,
                        m::NO_REG,
                        fl64 | m::AIF_RFLAGS,
                    );
                } else {
                    self.emit_raw2(mf, a::csel(sf, op, o2, 0, 0, 0, cond), dst, rx, rm, fl64 | m::AIF_RFLAGS);
                }
                return;
            }
        }
        // Check constant 0 / 1 / all-ones sides for `csinc`/`csinv`/`csel ... zr`.
        let msk = mask_of(bits);
        let mut kb: u64 = 0;
        let mut kc: u64 = 0;
        let hb = cr.const_of(t.b, &mut kb);
        let hc = cr.const_of(t.c, &mut kc);
        let bz = hb && (kb & msk) == 0;
        let cz = hc && (kc & msk) == 0;
        let b1 = hb && (kb & msk) == 1;
        let c1 = hc && (kc & msk) == 1;
        let bm1 = hb && (kb & msk) == msk && bits >= 32;
        let cm1 = hc && (kc & msk) == msk && bits >= 32;
        if (b1 || bm1) && !cz {
            let rx = self.val_reg(cr, cfg, mf, t.c);
            let cc = self.emit_cond_flags(cr, cfg, mf, t.a);
            let (op, o2) = if b1 {
                (0u32, 1u32)
            } else {
                (1u32, 0u32)
            };
            self.emit_raw(
                mf,
                a::csel(sf, op, o2, 0, 0, a::ZR, a::invert(cc)),
                m::RAW_RD | m::RAW_RN,
                dst,
                rx,
                m::NO_REG,
                m::NO_REG,
                fl64 | m::AIF_RFLAGS,
            );
            return;
        }
        if (c1 || cm1) && !bz {
            let rx = self.val_reg(cr, cfg, mf, t.b);
            let cc = self.emit_cond_flags(cr, cfg, mf, t.a);
            let (op, o2) = if c1 {
                (0u32, 1u32)
            } else {
                (1u32, 0u32)
            };
            self.emit_raw(
                mf,
                a::csel(sf, op, o2, 0, 0, a::ZR, cc),
                m::RAW_RD | m::RAW_RN,
                dst,
                rx,
                m::NO_REG,
                m::NO_REG,
                fl64 | m::AIF_RFLAGS,
            );
            return;
        }
        if bz && cz {
            self.emit_movi(mf, dst, 0, sf, false);
            self.clean[i as usize] = true;
            return;
        }
        if bz {
            let rm = self.val_reg(cr, cfg, mf, t.c);
            let cc = self.emit_cond_flags(cr, cfg, mf, t.a);
            self.emit_raw(
                mf,
                a::csel(sf, 0, 0, 0, a::ZR, 0, cc),
                m::RAW_RD | m::RAW_RM_AS_RN,
                dst,
                rm,
                m::NO_REG,
                m::NO_REG,
                fl64 | m::AIF_RFLAGS,
            );
            if bits == 32 || bits < 32 && self.clean[self.vx(t.c) as usize] {
                self.clean[i as usize] = true;
            }
            return;
        }
        if cz {
            let rn = self.val_reg(cr, cfg, mf, t.b);
            let cc = self.emit_cond_flags(cr, cfg, mf, t.a);
            self.emit_raw(
                mf,
                a::csel(sf, 0, 0, 0, 0, a::ZR, cc),
                m::RAW_RD | m::RAW_RN,
                dst,
                rn,
                m::NO_REG,
                m::NO_REG,
                fl64 | m::AIF_RFLAGS,
            );
            if bits == 32 || bits < 32 && self.clean[self.vx(t.b) as usize] {
                self.clean[i as usize] = true;
            }
            return;
        }
        let rn = self.val_reg(cr, cfg, mf, t.b);
        let rm = self.val_reg(cr, cfg, mf, t.c);
        let cc = self.emit_cond_flags(cr, cfg, mf, t.a);
        self.emit_raw2(mf, a::csel(sf, 0, 0, 0, 0, 0, cc), dst, rn, rm, fl64 | m::AIF_RFLAGS);
        if bits == 32 || bits < 32 && self.clean[self.vx(t.b) as usize] && self.clean[self.vx(t.c) as usize] {
            self.clean[i as usize] = true;
        }
    }

    // Build parallel copies for LIR edge `ed` (`b.edge_target(ed)`, `b.edge_nargs(ed)`, `b.edge_arg(ed, k)`).
    fn build_edge_copies(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        ed: u32,
        out: &mut Vector<m::MInst>,
    ) {
        let b = cr.b();
        let np = b.edge_nargs(ed);
        if np == 0 {
            return;
        }
        let to_lir_blk = b.edge_target(ed);
        let tbk = b.blocks[to_lir_blk as usize];
        // Collect scalar/vreg copies (dst, src, fp, sz) and handle wide-vector slot copies directly.
        let mut dsts = Vector::<u32>::new();
        let mut srcs = Vector::<u32>::new();
        let mut fps = Vector::<bool>::new();
        let mut szs = Vector::<u8>::new();
        let mut z_dsts = Vector::<u32>::new();
        let mut z_szs = Vector::<u8>::new();
        let mut imm_dsts = Vector::<u32>::new();
        let mut imm_vals = Vector::<u64>::new();
        let mut imm_szs = Vector::<u8>::new();

        for k in 0..np {
            let px = self.ni + tbk.param_start + k;
            let ty = b.params[(tbk.param_start + k) as usize];
            let av = b.edge_arg(ed, k);
            if is_mem_ty(ty) {
                let doff = self.ensure_slot(cr, px, ty);
                let ax = self.vx(av);
                let soff = self.vslot[ax as usize];
                if doff != soff {
                    let mut ins = m::minit(m::AI_MEM_COPY_SLOTS, 8);
                    ins.base = m::MEM_SP_SLOT;
                    ins.src0 = m::MEM_SP_SLOT;
                    ins.disp = type_bytes(ty, 8) as i32;
                    let packed = (doff as u32) as u64 | (soff as u32) as u64 << 32;
                    ins.imm_idx = mf.add_imm(packed as i64);
                    ins.line_idx = self.cur_line;
                    out.push(ins);
                }
                continue;
            }
            if ty == T_I128 {
                let (dlo, dhi) = self.ensure_i128(mf, px);
                let (slo, shi) = self.val_i128_into(cr, mf, av, out);
                if dlo != slo {
                    dsts.push(dlo);
                    srcs.push(slo);
                    fps.push(false);
                    szs.push(8);
                }
                if dhi != shi {
                    dsts.push(dhi);
                    srcs.push(shi);
                    fps.push(false);
                    szs.push(8);
                }
                continue;
            }
            let dv = self.ensure_vreg(mf, px, ty);
            if is_vec(ty) && in_vreg(ty) && (av & (VPARAM | VFLAG)) == 0 && b.insts[av as usize].op == O_WCONST {
                let (w0, w1) = self.wconst_words(b, b.insts[av as usize]);
                if w0 == 0 && w1 == 0 {
                    z_dsts.push(dv);
                    z_szs.push(type_bytes(ty, 8) as u8);
                    continue;
                }
            }
            if !is_fp_ty(ty) && ty != T_I128 && (av & (VPARAM | VFLAG)) == 0 && b.insts[av as usize].op == O_ICONST {
                let mut kv: u64 = 0;
                if cr.const_of(av, &mut kv) {
                    let bts = type_bits(ty, 8);
                    let m = kv & mask_of(bts);
                    if self.folded[av as usize] || imm_fits_1inst(m, bts == 64) {
                        imm_dsts.push(dv);
                        imm_vals.push(m);
                        imm_szs.push(
                            if bts == 64 {
                                8u8
                            } else {
                                4u8
                            },
                        );
                        continue;
                    }
                }
            }
            let sv = self.val_reg_into(cr, cfg, mf, av, out);
            if dv != sv {
                let fp = is_fp_ty(ty);
                let sz: u8 = if in_vreg(ty) {
                    type_bytes(ty, 8) as u8
                } else if fp {
                    type_bytes(ty, 8) as u8
                } else if type_bytes(ty, 8) == 8 {
                    8u8
                } else {
                    4u8
                };
                dsts.push(dv);
                srcs.push(sv);
                fps.push(fp);
                szs.push(sz);
            }
        }

        // Cycle-safe parallel copy sequentialization.
        let nc = dsts.len();
        if nc != 0 {
            let mut done = Vector::<bool>::new();
            done.resize_default(nc);
            let mut rem = nc;
            while rem > 0 {
                let mut progressed = false;
                for k in 0..nc {
                    if done[k] {
                        continue;
                    }
                    let d = dsts[k];
                    let mut blocked = false;
                    for j in 0..nc {
                        if !done[j] && j != k && srcs[j] == d {
                            blocked = true;
                            break;
                        }
                    }
                    if !blocked {
                        let mut cp = m::minit(m::AI_COPY, szs[k]);
                        cp.dst = d;
                        cp.src0 = srcs[k];
                        if fps[k] {
                            cp.fl |= m::AIF_FP;
                        }
                        cp.line_idx = self.cur_line;
                        out.push(cp);
                        done[k] = true;
                        rem -= 1;
                        progressed = true;
                    }
                }
                if !progressed {
                    for k in 0..nc {
                        if !done[k] {
                            let tmp = mf.new_vreg(
                                fps[k],
                                if szs[k] == 16 {
                                    16u8
                                } else {
                                    8u8
                                },
                            );
                            let orig = srcs[k];
                            let mut cp = m::minit(m::AI_COPY, szs[k]);
                            cp.dst = tmp;
                            cp.src0 = orig;
                            if fps[k] {
                                cp.fl |= m::AIF_FP;
                            }
                            cp.line_idx = self.cur_line;
                            out.push(cp);
                            for j in 0..nc {
                                if !done[j] && srcs[j] == orig {
                                    srcs[j] = tmp;
                                }
                            }
                            break;
                        }
                    }
                }
            }
        }
        // Rematerialize zero vector edge arguments directly into their destination vregs (`movi.16b #0`).
        for k in 0..z_dsts.len() {
            let mut ins = m::minit(m::AI_FMOVI, z_szs[k]);
            ins.dst = z_dsts[k];
            ins.fl = m::AIF_FP;
            let idx = mf.add_imm(0);
            if z_szs[k] == 16 {
                let _ = mf.add_imm(0);
            }
            ins.imm_idx = idx;
            ins.line_idx = self.cur_line;
            out.push(ins);
        }
        // Rematerialize folded integer constant edge arguments directly into their destination vregs (`mov #imm`).
        for k in 0..imm_dsts.len() {
            let mut ins = m::minit(m::AI_MOVI, imm_szs[k]);
            ins.dst = imm_dsts[k];
            if imm_szs[k] == 8 {
                ins.fl = m::AIF_64;
            }
            ins.imm_idx = mf.add_imm(imm_vals[k] as i64);
            ins.line_idx = self.cur_line;
            out.push(ins);
        }
    }

    // Helper: like `val_reg` but appends any on-demand materialization into `out` (for edge blocks).
    fn val_reg_into(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        v: Value,
        out: &mut Vector<m::MInst>,
    ) u32 {
        let start = mf.insts.len();
        let r = self.val_reg_impl(cr, cfg, mf, v, false);
        while mf.insts.len() > start {
            let ins = mf.insts[start];
            // Move newly appended materialization instructions into `out` (in order).
            out.push(ins);
            let _ = mf.insts.remove(start);
        }
        return r;
    }

    fn val_i128_into(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, v: Value, out: &mut Vector<m::MInst>) (
        u32,
        u32
    ) {
        let start = mf.insts.len();
        let (lo, hi) = self.val_i128(cr, mf, v);
        while mf.insts.len() > start {
            out.push(mf.insts[start]);
            let _ = mf.insts.remove(start);
        }
        return (lo, hi);
    }

    pub(module) fn lower_jmp(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, t: Inst) {
        let ed = t.a;
        let to_lir = cr.b().edge_target(ed);
        let to_mir = self.blk_to_mir[to_lir as usize];
        let mut copies = Vector::<m::MInst>::new();
        self.build_edge_copies(cr, cfg, mf, ed, &mut copies);
        for k in 0..copies.len() {
            mf.insts.push(copies[k]);
        }
        let mut j = m::minit(m::AI_JMP, 8);
        j.disp = to_mir as i32;
        self.push_ins(mf, j);
        mf.blocks.index_mut(self.cur_mblk as usize).succ0 = to_mir;
        mf.blocks.index_mut(self.cur_mblk as usize).succ1 = m::NONE_BLK;
    }

    // Allocate a critical-edge split block holding `copies` and jumping to `to_mir`, deduplicating identical stubs.
    fn alloc_edge_blk(self: &mut Self, mf: &m::MirFn, from_mblk: u32, to_mir: u32, mut copies: Vector<m::MInst>) u32 {
        let fbk = mf.blocks[from_mblk as usize];
        let tfl: u16 = if to_mir as usize < mf.blocks.len() {
            mf.blocks[to_mir as usize].flags
        } else {
            0u16
        };
        let fl = fbk.flags | tfl & m::MBF_AFTER;
        // Share an existing edge stub when target, shrink-wrap region, and pure constant/copy moves match identically
        // (e.g. two branches zero-initializing the same block parameter before jumping to the same target).
        if copies.len() == 2 && copies[0].op == m::AI_MOVI && copies[1].op == m::AI_COPY && (copies[1].fl & m::AIF_FP) == 0 && copies[1].src0 == copies[0].dst {
            // Normalize `AI_MOVI tmp, #k; AI_COPY dst, tmp` into a single `AI_MOVI dst, #k` so identical stubs match.
            let mut m0 = copies[0];
            m0.dst = copies[1].dst;
            m0.sz = copies[1].sz;
            copies[0] = m0;
            let _ = copies.remove(1);
        }
        let mut jp = m::minit(m::AI_JMP, 8);
        jp.disp = to_mir as i32;
        jp.line_idx = self.cur_line;
        copies.push(jp);
        for ei in 0..self.edge_blks.len() {
            let eb = &self.edge_blks[ei];
            if eb.succ0 != to_mir || eb.flags != fl || eb.insts.len() != copies.len() {
                continue;
            }
            let mut same = true;
            for k in 0..copies.len() {
                let a_i = eb.insts[k];
                let b_i = copies[k];
                if a_i.op != b_i.op || a_i.sub != b_i.sub || a_i.sz != b_i.sz || a_i.dst != b_i.dst || a_i.dst2 != b_i.dst2 || a_i.src0 != b_i.src0 || a_i.src1 != b_i.src1 || a_i.src2 != b_i.src2 || a_i.base != b_i.base || a_i.idx != b_i.idx || a_i.disp != b_i.disp || (a_i.fl & ~m::AIF_REMAT) != (b_i.fl & ~m::AIF_REMAT) {
                    same = false;
                    break;
                }
                if a_i.op == m::AI_MOVI || a_i.op == m::AI_MEM_COPY_SLOTS {
                    if a_i.imm_idx != b_i.imm_idx && (a_i.imm_idx == m::NO_REG || b_i.imm_idx == m::NO_REG || mf.imm_pool[a_i.imm_idx as usize] != mf.imm_pool[b_i.imm_idx as usize]) {
                        same = false;
                        break;
                    }
                } else if a_i.op == m::AI_FMOVI {
                    if a_i.imm_idx != b_i.imm_idx && (a_i.imm_idx == m::NO_REG || b_i.imm_idx == m::NO_REG || mf.imm_pool[a_i.imm_idx as usize] != mf.imm_pool[b_i.imm_idx as usize] || a_i.sz == 16 && mf.imm_pool[a_i.imm_idx as usize + 1] != mf.imm_pool[b_i.imm_idx as usize + 1]) {
                        same = false;
                        break;
                    }
                } else if a_i.imm_idx != b_i.imm_idx {
                    same = false;
                    break;
                }
            }
            if same {
                return mf.blocks.len() as u32 + ei as u32;
            }
        }
        let eb_id = mf.blocks.len() as u32 + self.edge_blks.len() as u32;
        self.edge_blks.push(
            EdgeBlock {
                succ0: to_mir,
                succ1: m::NONE_BLK,
                freq: if fbk.freq > 1 {
                    fbk.freq / 2
                } else {
                    1u32
                },
                loop_depth: fbk.loop_depth,
                flags: fl,
                insts: copies,
            },
        );
        return eb_id;
    }

    const fn is_pure_edge_copy(ins: m::MInst) bool {
        return (ins.op == m::AI_COPY || ins.op == m::AI_MOVI || ins.op == m::AI_FMOVI) && ins.dst != m::NO_REG && m::is_vreg(
            ins.dst,
        );
    }

    const fn same_pure_copy(mf: &m::MirFn, a: m::MInst, b: m::MInst) bool {
        if !Isel::is_pure_edge_copy(a) || a.op != b.op || a.sub != b.sub || a.sz != b.sz || a.dst != b.dst || a.src0 != b.src0 || (a.fl & ~m::AIF_REMAT) != (b.fl & ~m::AIF_REMAT) {
            return false;
        }
        if a.op == m::AI_MOVI {
            return a.imm_idx == b.imm_idx || a.imm_idx != m::NO_REG && b.imm_idx != m::NO_REG && mf.imm_pool[a.imm_idx as usize] == mf.imm_pool[b.imm_idx as usize];
        }
        if a.op == m::AI_FMOVI {
            return a.imm_idx == b.imm_idx || a.imm_idx != m::NO_REG && b.imm_idx != m::NO_REG && mf.imm_pool[a.imm_idx as usize] == mf.imm_pool[b.imm_idx as usize] && (a.sz != 16 || mf.imm_pool[a.imm_idx as usize + 1] == mf.imm_pool[b.imm_idx as usize + 1]);
        }
        return true;
    }

    const fn copy_touches_reg(ins: m::MInst, reg: u32) bool {
        return ins.dst == reg || ins.dst2 == reg || ins.src0 == reg || ins.src1 == reg || ins.src2 == reg || ins.base == reg || ins.idx == reg;
    }

    const fn can_hoist_edge(
        self: &Self,
        cr: &place::Core,
        mf: &m::MirFn,
        tgt: u32,
        other_tgt: u32,
        copies: &Vector<m::MInst>,
        other: &Vector<m::MInst>,
    ) bool {
        if mf.blocks[self.cur_mblk as usize].loop_depth != 0 || copies.len() == 0 || copies.len() > 2 || tgt == other_tgt || tgt <= self.cur_mblk || tgt as usize >= mf.blocks.len() || mf.blocks[tgt as usize].loop_depth != 0 || (mf.blocks[tgt as usize].flags & m::MBF_AFTER) != (mf.blocks[self.cur_mblk as usize].flags & m::MBF_AFTER) {
            return false;
        }
        let orig_lir = mf.blocks[tgt as usize].lir_blk;
        if orig_lir == NONE || orig_lir as usize >= cr.lv.rare.len() || cr.lv.rare[orig_lir as usize] {
            return false;
        }
        for k in 0..copies.len() {
            let tc = copies[k];
            if !Isel::is_pure_edge_copy(tc) {
                return false;
            }
            for j in 0..other.len() {
                if Isel::copy_touches_reg(other[j], tc.dst) {
                    return false;
                }
            }
        }
        return true;
    }

    pub(module) fn lower_br(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, t: Inst) {
        let b = cr.b();
        let t_ed = t.b;
        let f_ed = t.c;
        let t_lir = b.edge_target(t_ed);
        let f_lir = b.edge_target(f_ed);
        let mut t_copies = Vector::<m::MInst>::new();
        let mut f_copies = Vector::<m::MInst>::new();
        self.build_edge_copies(cr, cfg, mf, t_ed, &mut t_copies);
        self.build_edge_copies(cr, cfg, mf, f_ed, &mut f_copies);

        let mut t_tgt = self.blk_to_mir[t_lir as usize];
        let mut f_tgt = self.blk_to_mir[f_lir as usize];
        let next_mblk = self.cur_mblk + 1;

        // If the false target is the fallthrough block, keep it as fallthrough.
        // If true target is the fallthrough block (and false isn't), invert the branch so true becomes
        // the fallthrough (`emit` inlines any single-pred edge block right before fallthrough with zero `b` jumps).
        let mut invert = false;
        if t_tgt == next_mblk && f_tgt != next_mblk && (f_copies.len() == 0 || t_copies.len() > 0) {
            invert = true;
            let tmp_t = t_tgt;
            t_tgt = f_tgt;
            f_tgt = tmp_t;
            let tmp_c = t_copies;
            t_copies = f_copies;
            f_copies = tmp_c;
        }
        // Factor identical pure copies common to both branch edges above the branch when their destination
        // is not referenced by any other copy on either edge.
        if t_copies.len() > 0 && f_copies.len() > 0 {
            let mut ti: usize = 0;
            while ti < t_copies.len() {
                let tc = t_copies[ti];
                if !Isel::is_pure_edge_copy(tc) {
                    ti += 1;
                    continue;
                }
                let mut fi: usize = f_copies.len();
                for j in 0..f_copies.len() {
                    if Isel::same_pure_copy(mf, tc, f_copies[j]) {
                        fi = j;
                        break;
                    }
                }
                if fi >= f_copies.len() {
                    ti += 1;
                    continue;
                }
                let mut safe = true;
                for j in 0..t_copies.len() {
                    if j != ti && Isel::copy_touches_reg(t_copies[j], tc.dst) {
                        safe = false;
                        break;
                    }
                }
                if safe {
                    for j in 0..f_copies.len() {
                        if j != fi && Isel::copy_touches_reg(f_copies[j], tc.dst) {
                            safe = false;
                            break;
                        }
                    }
                }
                if safe {
                    mf.insts.push(tc);
                    let _ = t_copies.remove(ti);
                    let _ = f_copies.remove(fi);
                } else {
                    ti += 1;
                }
            }
        }
        // Collapse `AI_MOVI tmp, #k; AI_COPY dst, tmp` pairs before checking the hoist cap.
        if t_copies.len() == 2 && t_copies[0].op == m::AI_MOVI && t_copies[1].op == m::AI_COPY && (t_copies[1].fl & m::AIF_FP) == 0 && t_copies[1].src0 == t_copies[0].dst {
            let mut m0 = t_copies[0];
            m0.dst = t_copies[1].dst;
            m0.sz = t_copies[1].sz;
            t_copies[0] = m0;
            let _ = t_copies.remove(1);
        }
        // When a non-fallthrough edge has <= 2 pure moves to a strictly-forward non-rare, non-loop
        // target in the same shrink-wrap region whose destinations do not collide with the other
        // edge's copies, hoist those moves before the branch to eliminate an out-of-line stub and
        // its unconditional jump (`T` cannot dominate `F`, so `T`'s params are dead along `F`).
        if self.can_hoist_edge(cr, mf, t_tgt, f_tgt, &t_copies, &f_copies) {
            for k in 0..t_copies.len() {
                mf.insts.push(t_copies[k]);
            }
            t_copies.truncate(0);
        }
        if f_tgt != next_mblk && self.can_hoist_edge(cr, mf, f_tgt, t_tgt, &f_copies, &t_copies) {
            for k in 0..f_copies.len() {
                mf.insts.push(f_copies[k]);
            }
            f_copies.truncate(0);
        }
        // Any remaining non-empty copies on either edge go in a split edge block so every MIR block
        // remains strictly single-exit (no instructions between conditional branch and jump).
        if t_copies.len() != 0 {
            t_tgt = self.alloc_edge_blk(mf, self.cur_mblk, t_tgt, t_copies);
        }
        if f_copies.len() != 0 {
            f_tgt = self.alloc_edge_blk(mf, self.cur_mblk, f_tgt, f_copies);
        }

        // Check `cbz`/`cbnz`/`tbz`/`tbnz` patterns on `t.a`.
        let mut emitted = false;
        if (t.a & (VPARAM | VFLAG)) == 0 && self.folded[t.a as usize] {
            let ct = b.insts[t.a as usize];
            if ct.op == O_ICMP && (ct.aux == C_EQ || ct.aux == C_NE) {
                let cty = cr.vt(ct.a);
                let mut kv: u64 = 0;
                if cty != T_I128 && cr.const_of(ct.b, &mut kv) && (kv & mask_of(type_bits(cty, 8))) == 0 {
                    let is_eq = ct.aux == C_EQ != invert;
                    // Check `(x & (1 << bit)) ==/!= 0` -> `tbz` / `tbnz`.
                    if (ct.a & (VPARAM | VFLAG)) == 0 {
                        let at = b.insts[ct.a as usize];
                        let mut km: u64 = 0;
                        if at.op == O_AND && at.ty == cty && cr.const_of(at.b, &mut km) {
                            let mask = km & mask_of(type_bits(cty, 8));
                            if mask != 0 && (mask & mask - 1) == 0 {
                                let bit_i = mask.trailing_zeros() as u8;
                                let r = self.val_reg(cr, cfg, mf, at.a);
                                let mut br = m::minit(m::AI_TBZ, 8);
                                br.src0 = r;
                                br.sub = bit_i;
                                br.imm_idx = if is_eq {
                                    0u32
                                } else {
                                    1u32
                                };
                                br.disp = t_tgt as i32;
                                self.push_ins(mf, br);
                                emitted = true;
                            }
                        }
                    }
                    if !emitted && !((ct.a & (VPARAM | VFLAG)) == 0 && cr.lv.carry[ct.a as usize] == lv::CARRY_JOIN && self.folded[ct.a as usize]) && !((ct.a & (VPARAM | VFLAG)) == 0 && cr.lv.pfold[ct.a as usize] && b.insts[ct.a as usize].op == O_VOP) && (type_bits(
                        cty,
                        8,
                    ) >= 32 || self.clean[self.vx(ct.a) as usize] || cr.is_clean_z(ct.a, false) || cr.arrived_ext(
                        ct.a,
                        false,
                    )) {
                        let r = self.val_reg(cr, cfg, mf, ct.a);
                        let sf = type_bits(cty, 8) == 64;
                        let mut br = m::minit(
                            m::AI_CBZ,
                            if sf {
                                8u8
                            } else {
                                4u8
                            },
                        );
                        br.src0 = r;
                        br.sub = if is_eq {
                            0u8
                        } else {
                            1u8
                        };
                        br.disp = t_tgt as i32;
                        if sf {
                            br.fl |= m::AIF_64;
                        }
                        self.push_ins(mf, br);
                        emitted = true;
                    }
                }
            } else if ct.op == O_ICMP && (ct.aux == C_SLT || ct.aux == C_SGE) {
                let cty = cr.vt(ct.a);
                let cb = type_bits(cty, 8);
                let mut kv: u64 = 0;
                if (cb == 32 || cb == 64) && cr.const_of(ct.b, &mut kv) && (kv & mask_of(cb)) == 0 {
                    let is_ge = ct.aux == C_SGE != invert;
                    let r = self.val_reg(cr, cfg, mf, ct.a);
                    let mut br = m::minit(m::AI_TBZ, 8);
                    br.src0 = r;
                    br.sub = (cb - 1) as u8;
                    br.imm_idx = if is_ge {
                        0u32
                    } else {
                        1u32
                    };
                    br.disp = t_tgt as i32;
                    self.push_ins(mf, br);
                    emitted = true;
                }
            }
        }
        if !emitted {
            let live_ok = self.live_cmp_valid(mf, t.a);
            let is_folded_cmp = (t.a & (VPARAM | VFLAG)) == 0 && (live_ok || self.folded[t.a as usize] || cr.lv.conj[t.a as usize] != 0) && (b.insts[t.a as usize].op == O_ICMP || b.insts[t.a as usize].op == O_FCMP || cr.lv.conj[t.a as usize] != 0 || cr.lv.carry[t.a as usize] == lv::CARRY_JOIN);
            if !is_folded_cmp {
                let cbits = if (t.a & VFLAG) != 0 {
                    8u32
                } else {
                    type_bits(cr.vt(t.a), 8)
                };
                let is_call_bool = cbits == 8 && (t.a & (VPARAM | VFLAG)) == 0 && (b.insts[t.a as usize].op == O_CALL || b.insts[t.a as usize].op == O_CALLIND) && (b.pool[b.insts[t.a as usize].b as usize + 2] & SIG_BOOL) != 0;
                if is_call_bool {
                    let r = self.val_reg(cr, cfg, mf, t.a);
                    let mut br = m::minit(m::AI_TBZ, 8);
                    br.src0 = r;
                    br.sub = 0;
                    br.imm_idx = if invert {
                        0u32
                    } else {
                        1u32
                    };
                    br.disp = t_tgt as i32;
                    self.push_ins(mf, br);
                    emitted = true;
                } else if cbits == 64 || cbits == 32 || (t.a & VFLAG) != 0 || self.clean[self.vx(t.a) as usize] || cr.is_clean_z(
                    t.a,
                    false,
                ) || cr.arrived_ext(t.a, false) {
                    let r = self.val_reg(cr, cfg, mf, t.a);
                    let sf = cbits == 64;
                    let mut br = m::minit(
                        m::AI_CBZ,
                        if sf {
                            8u8
                        } else {
                            4u8
                        },
                    );
                    br.src0 = r;
                    br.sub = if invert {
                        0u8
                    } else {
                        1u8
                    };
                    br.disp = t_tgt as i32;
                    if sf {
                        br.fl |= m::AIF_64;
                    }
                    self.push_ins(mf, br);
                    emitted = true;
                } else if cbits == 8 && self.is_bool_val(cr, t.a, 4) {
                    let r = self.val_reg(cr, cfg, mf, t.a);
                    let mut br = m::minit(m::AI_TBZ, 8);
                    br.src0 = r;
                    br.sub = 0;
                    br.imm_idx = if invert {
                        0u32
                    } else {
                        1u32
                    };
                    br.disp = t_tgt as i32;
                    self.push_ins(mf, br);
                    emitted = true;
                }
            }
        }
        if !emitted {
            let mut cc = self.emit_cond_flags(cr, cfg, mf, t.a);
            if invert {
                cc = a::invert(cc);
            }
            let mut br = m::minit(m::AI_BCC, 8);
            br.sub = cc as u8;
            br.disp = t_tgt as i32;
            br.fl = m::AIF_RFLAGS;
            self.push_ins(mf, br);
        }
        let mut jmp = m::minit(m::AI_JMP, 8);
        jmp.disp = f_tgt as i32;
        self.push_ins(mf, jmp);
        mf.blocks.index_mut(self.cur_mblk as usize).succ0 = t_tgt;
        mf.blocks.index_mut(self.cur_mblk as usize).succ1 = f_tgt;
    }

    pub(module) fn lower_switch(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, t: Inst) {
        let b = cr.b();
        let n = t.aux as u32;
        let def_ed = b.switch_edge(t, n);
        let mut def_mir = self.blk_to_mir[b.edge_target(def_ed) as usize];
        let mut def_copies = Vector::<m::MInst>::new();
        self.build_edge_copies(cr, cfg, mf, def_ed, &mut def_copies);
        if n == 0 {
            for k in 0..def_copies.len() {
                mf.insts.push(def_copies[k]);
            }
            let mut j = m::minit(m::AI_JMP, 8);
            j.disp = def_mir as i32;
            self.push_ins(mf, j);
            mf.blocks.index_mut(self.cur_mblk as usize).succ0 = def_mir;
            mf.blocks.index_mut(self.cur_mblk as usize).succ1 = m::NONE_BLK;
            return;
        }
        if def_copies.len() != 0 {
            def_mir = self.alloc_edge_blk(mf, self.cur_mblk, def_mir, def_copies);
        }
        let ty = cr.vt(t.a);
        let bits = type_bits(ty, 8);
        let sf = bits == 64;
        let fl64: u16 = if sf {
            m::AIF_64
        } else {
            0u16
        };
        let val = if bits < 32 {
            self.val_zext(cr, cfg, mf, t.a, ty)
        } else {
            self.val_reg(cr, cfg, mf, t.a)
        };
        // Fast path 1: constant-column lookup table (`sws::switch_lookup`).
        let mut lk = sws::Lookup::new();
        if sws::switch_lookup(b, t, bits, cr.ptr, false, &mut lk) {
            let to_lir = b.edge_target(b.switch_edge(t, 0));
            let tb = b.blocks[to_lir as usize];
            let ni = b.insts.len() as u32;
            let mut lk_ok = true;
            for q in 0..tb.param_len as u32 {
                let pty = cr.xty(ni + tb.param_start + q);
                if pty == T_I128 || is_mem_ty(pty) {
                    lk_ok = false;
                    break;
                }
            }
            if lk_ok {
                let to_mir = self.blk_to_mir[to_lir as usize];
                let direct = lk.min == 0 && tb.param_len == 1;
                let ix = if direct {
                    val
                } else if lk.min == 0 {
                    val
                } else {
                    let mut d = mf.new_vreg(false, 8);
                    let (ok, imm12, sh) = addsub_imm_enc(lk.min);
                    if ok {
                        self.emit_raw1(mf, a::addsub_imm(sf, 1, false, 0, 0, imm12, sh), d, val, fl64);
                    } else {
                        let mr = mf.new_vreg(false, 8);
                        self.emit_movi(mf, mr, lk.min, sf, false);
                        self.emit_raw2(mf, a::addsub_reg(sf, 1, false, 0, 0, 0, 0, 0), d, val, mr, fl64);
                    }
                    if bits < 32 && lk.min + lk.span as u64 > 1u64 << bits as u64 {
                        let w = mf.new_vreg(false, 8);
                        self.emit_raw1(mf, a::logic_imm(false, 0, 0, 0, bits - 1), w, d, 0);
                        d = w;
                    }
                    d
                };
                let ext_sub: u8 = if bits == 64 || !direct && lk.min != 0 {
                    1u8 // IX_LSLS (UXTX scaled)
                } else {
                    3u8 // IX_UXTWS (UXTW scaled)
                };
                let need_bound = !sws::default_unreachable(b, t);
                let need_holes = lk.holes != 0;
                // Build the load+jump continuation block if guarded by a conditional branch.
                let k_sym = gc::table_sym(cr, &lk);
                let mut load_insts = Vector::<m::MInst>::new();
                let mut sym_i = m::minit(m::AI_SYMADDR, 8);
                sym_i.sub = m::SYM_DIRECT;
                sym_i.dst = a::IP0;
                sym_i.disp = mf.add_sym(NONE, k_sym, 0) as i32;
                sym_i.line_idx = self.cur_line;
                load_insts.push(sym_i);
                let mut cur_off: u32 = 0;
                for q in 0..tb.param_len as u32 {
                    let px = ni + tb.param_start + q;
                    let pty = cr.xty(px);
                    let off = lk.off[q as usize];
                    if off != cur_off {
                        let mut ao = m::minit(m::AI_ADROFF, 8);
                        ao.dst = a::IP0;
                        ao.base = a::IP0;
                        ao.disp = (off - cur_off) as i32;
                        ao.line_idx = self.cur_line;
                        load_insts.push(ao);
                        cur_off = off;
                    }
                    let dst_v = self.ensure_vreg(mf, px, pty);
                    let pbytes = type_bytes(pty, 8) as u8;
                    let mut ld = m::minit(m::AI_LOAD_IX, pbytes);
                    ld.dst = dst_v;
                    ld.base = a::IP0;
                    ld.idx = ix;
                    ld.sub = ext_sub;
                    if is_fp_ty(pty) {
                        ld.fl |= m::AIF_FP;
                    }
                    ld.line_idx = self.cur_line;
                    load_insts.push(ld);
                }
                if !need_bound && !need_holes {
                    for k in 0..load_insts.len() {
                        mf.insts.push(load_insts[k]);
                    }
                    let mut j = m::minit(m::AI_JMP, 8);
                    j.disp = to_mir as i32;
                    self.push_ins(mf, j);
                    mf.blocks.index_mut(self.cur_mblk as usize).succ0 = to_mir;
                    mf.blocks.index_mut(self.cur_mblk as usize).succ1 = m::NONE_BLK;
                    return;
                }
                let load_blk = self.alloc_edge_blk(mf, self.cur_mblk, to_mir, load_insts);
                let mut next_after_bound = load_blk;
                if need_holes {
                    let mut h_insts = Vector::<m::MInst>::new();
                    let mut mv = m::minit(m::AI_MOVI, 8);
                    mv.dst = a::IP0;
                    mv.imm_idx = mf.add_imm(lk.holes as i64);
                    mv.fl = m::AIF_64;
                    mv.line_idx = self.cur_line;
                    h_insts.push(mv);
                    let mut ls = m::minit(m::AI_RAW, 8);
                    ls.sub = m::RAW_RD | m::RAW_RN | m::RAW_RM;
                    ls.imm_idx = a::dp2(true, a::DP2_LSRV, 0, 0, 0);
                    ls.dst = a::IP0;
                    ls.src0 = a::IP0;
                    ls.src1 = ix;
                    ls.fl = m::AIF_64;
                    ls.line_idx = self.cur_line;
                    h_insts.push(ls);
                    let mut tbz = m::minit(m::AI_TBZ, 8);
                    tbz.src0 = a::IP0;
                    tbz.sub = 0;
                    tbz.imm_idx = 1u32;
                    tbz.disp = def_mir as i32;
                    tbz.line_idx = self.cur_line;
                    h_insts.push(tbz);
                    let mut hj = m::minit(m::AI_JMP, 8);
                    hj.disp = load_blk as i32;
                    hj.line_idx = self.cur_line;
                    h_insts.push(hj);
                    if !need_bound {
                        for k in 0..h_insts.len() {
                            mf.insts.push(h_insts[k]);
                        }
                        mf.blocks.index_mut(self.cur_mblk as usize).succ0 = def_mir;
                        mf.blocks.index_mut(self.cur_mblk as usize).succ1 = load_blk;
                        return;
                    }
                    let hb_id = mf.blocks.len() as u32 + self.edge_blks.len() as u32;
                    let fbk = mf.blocks[self.cur_mblk as usize];
                    self.edge_blks.push(
                        EdgeBlock {
                            succ0: def_mir,
                            succ1: load_blk,
                            freq: fbk.freq,
                            loop_depth: fbk.loop_depth,
                            flags: fbk.flags,
                            insts: h_insts,
                        },
                    );
                    next_after_bound = hb_id;
                }
                let (ok, imm12, sh) = addsub_imm_enc(lk.span - 1);
                if ok {
                    let mut c = m::minit(m::AI_RAW, 8);
                    c.sub = m::RAW_RN | m::RAW_NO_WR;
                    c.imm_idx = a::addsub_imm(sf, 1, true, a::ZR, 0, imm12, sh);
                    c.src0 = ix;
                    c.fl = fl64 | m::AIF_WFLAGS;
                    self.push_ins(mf, c);
                } else {
                    let kr = mf.new_vreg(false, 8);
                    self.emit_movi(mf, kr, lk.span - 1, sf, false);
                    let mut c = m::minit(m::AI_RAW, 8);
                    c.sub = m::RAW_RN | m::RAW_RM | m::RAW_NO_WR;
                    c.imm_idx = a::addsub_reg(sf, 1, true, a::ZR, 0, 0, 0, 0);
                    c.src0 = ix;
                    c.src1 = kr;
                    c.fl = fl64 | m::AIF_WFLAGS;
                    self.push_ins(mf, c);
                }
                let mut br = m::minit(m::AI_BCC, 8);
                br.sub = a::HI as u8;
                br.disp = def_mir as i32;
                br.fl = m::AIF_RFLAGS;
                self.push_ins(mf, br);
                let mut j = m::minit(m::AI_JMP, 8);
                j.disp = next_after_bound as i32;
                self.push_ins(mf, j);
                mf.blocks.index_mut(self.cur_mblk as usize).succ0 = def_mir;
                mf.blocks.index_mut(self.cur_mblk as usize).succ1 = next_after_bound;
                return;
            }
        }
        // Fast path 2: dense jump table via `gc::jump_table_plan` (skips bound test when `cover != 0`).
        let mut jt_es = Vector::<u32>::new();
        let (jt_ok, jt_min, jt_span, jt_cover) = gc::jump_table_plan(b, t, bits, &mut jt_es);
        if jt_ok {
            let ix = if jt_min == 0 {
                val
            } else {
                let mut d = mf.new_vreg(false, 8);
                let (ok, imm12, sh) = addsub_imm_enc(jt_min);
                if ok {
                    self.emit_raw1(mf, a::addsub_imm(sf, 1, false, 0, 0, imm12, sh), d, val, fl64);
                } else {
                    let mr = mf.new_vreg(false, 8);
                    self.emit_movi(mf, mr, jt_min, sf, false);
                    self.emit_raw2(mf, a::addsub_reg(sf, 1, false, 0, 0, 0, 0, 0), d, val, mr, fl64);
                }
                if bits < 32 && jt_min + jt_span as u64 > 1u64 << bits as u64 {
                    let w = mf.new_vreg(false, 8);
                    self.emit_raw1(mf, a::logic_imm(false, 0, 0, 0, bits - 1), w, d, 0);
                    d = w;
                }
                d
            };
            // Deduplicate edge blocks per LIR edge so multiple slots targeting the same edge share one stub.
            let mut seen_e = Vector::<u32>::new();
            let mut seen_b = Vector::<u32>::new();
            let tgt_off = mf.jt_targets.len() as u32;
            for x in 0..jt_span as usize {
                let e = jt_es[x];
                let mut tb = def_mir;
                if e != def_ed {
                    let mut found = m::NONE_BLK;
                    for si in 0..seen_e.len() {
                        if seen_e[si] == e {
                            found = seen_b[si];
                            break;
                        }
                    }
                    if found != m::NONE_BLK {
                        tb = found;
                    } else {
                        let mut t_m = self.blk_to_mir[b.edge_target(e) as usize];
                        let mut e_copies = Vector::<m::MInst>::new();
                        self.build_edge_copies(cr, cfg, mf, e, &mut e_copies);
                        if e_copies.len() != 0 {
                            t_m = self.alloc_edge_blk(mf, self.cur_mblk, t_m, e_copies);
                        }
                        seen_e.push(e);
                        seen_b.push(t_m);
                        tb = t_m;
                    }
                }
                mf.jt_targets.push(tb);
            }
            let jt_def = if jt_cover != 0 {
                m::NONE_BLK
            } else {
                def_mir
            };
            let ji = mf.jtbls.len() as u32;
            mf.jtbls.push(m::MirJtbl { lo_val: jt_min as i64, tgt_off: tgt_off, tgt_len: jt_span, def_blk: jt_def });
            let mut ins = m::minit(
                m::AI_JTBL,
                if sf {
                    8u8
                } else {
                    4u8
                },
            );
            ins.src0 = ix;
            ins.imm_idx = ji;
            ins.fl = fl64;
            self.push_ins(mf, ins);
            mf.blocks.index_mut(self.cur_mblk as usize).succ0 = jt_def;
            mf.blocks.index_mut(self.cur_mblk as usize).succ1 = m::NONE_BLK;
            return;
        }
        let mut vals = Vector::<u64>::with_capacity(n as usize);
        let mut tgts = Vector::<u32>::with_capacity(n as usize);
        for k in 0..n {
            let e = b.switch_edge(t, k);
            let kv = b.words[(t.b + k) as usize] & mask_of(bits);
            let mut tb = self.blk_to_mir[b.edge_target(e) as usize];
            let mut e_copies = Vector::<m::MInst>::new();
            self.build_edge_copies(cr, cfg, mf, e, &mut e_copies);
            if e_copies.len() != 0 {
                tb = self.alloc_edge_blk(mf, self.cur_mblk, tb, e_copies);
            }
            vals.push(kv);
            tgts.push(tb);
        }
        // Sort cases ascending for balanced binary search when >= 5 sparse arms.
        if n >= 5 {
            for k in 1..n as usize {
                let kv = vals[k];
                let kt = tgts[k];
                let mut p = k;
                while p > 0 && vals[p - 1] > kv {
                    vals[p] = vals[p - 1];
                    tgts[p] = tgts[p - 1];
                    p -= 1;
                }
                vals[p] = kv;
                tgts[p] = kt;
            }
        }
        let freq = mf.blocks[self.cur_mblk as usize].freq;
        self.emit_switch_tree(mf, self.cur_mblk, val, sf, fl64, &vals, &tgts, 0, n as usize, def_mir, freq);
    }

    fn emit_switch_cmp(
        self: &Self,
        mf: &mut m::MirFn,
        out: &mut Vector<m::MInst>,
        val: u32,
        kv: u64,
        sf: bool,
        fl64: u16,
    ) {
        let (ok, imm12, sh) = addsub_imm_enc(kv);
        if ok {
            let mut c = m::minit(m::AI_RAW, 8);
            c.sub = m::RAW_RN | m::RAW_NO_WR;
            c.imm_idx = a::addsub_imm(sf, 1, true, a::ZR, 0, imm12, sh);
            c.src0 = val;
            c.fl = fl64 | m::AIF_WFLAGS;
            c.line_idx = self.cur_line;
            out.push(c);
            return;
        }
        let kr = mf.new_vreg(false, 8);
        let mut mv = m::minit(
            m::AI_MOVI,
            if sf {
                8u8
            } else {
                4u8
            },
        );
        mv.dst = kr;
        mv.imm_idx = mf.add_imm(kv as i64);
        mv.fl = fl64;
        mv.line_idx = self.cur_line;
        out.push(mv);
        let mut c = m::minit(m::AI_RAW, 8);
        c.sub = m::RAW_RN | m::RAW_RM | m::RAW_NO_WR;
        c.imm_idx = a::addsub_reg(sf, 1, true, a::ZR, 0, 0, 0, 0);
        c.src0 = val;
        c.src1 = kr;
        c.fl = fl64 | m::AIF_WFLAGS;
        c.line_idx = self.cur_line;
        out.push(c);
    }

    fn alloc_switch_blk(self: &mut Self, mf: &m::MirFn, freq: u32) u32 {
        let fbk = mf.blocks[self.cur_mblk as usize];
        let id = mf.blocks.len() as u32 + self.edge_blks.len() as u32;
        self.edge_blks.push(
            EdgeBlock {
                succ0: m::NONE_BLK,
                succ1: m::NONE_BLK,
                freq: freq,
                loop_depth: fbk.loop_depth,
                flags: fbk.flags,
                insts: Vector::<m::MInst>::new(),
            },
        );
        return id;
    }

    fn finish_switch_blk(
        self: &mut Self,
        mf: &mut m::MirFn,
        blk_id: u32,
        insts: Vector<m::MInst>,
        succ0: u32,
        succ1: u32,
    ) {
        if blk_id == self.cur_mblk {
            for j in 0..insts.len() {
                mf.insts.push(insts[j]);
            }
            mf.blocks.index_mut(self.cur_mblk as usize).succ0 = succ0;
            mf.blocks.index_mut(self.cur_mblk as usize).succ1 = succ1;
        } else {
            let ei = (blk_id - mf.blocks.len() as u32) as usize;
            self.edge_blks[ei].succ0 = succ0;
            self.edge_blks[ei].succ1 = succ1;
            self.edge_blks[ei].insts = insts;
        }
    }

    fn emit_switch_tree(
        self: &mut Self,
        mf: &mut m::MirFn,
        blk_id: u32,
        val: u32,
        sf: bool,
        fl64: u16,
        vals: &Vector<u64>,
        tgts: &Vector<u32>,
        lo: usize,
        hi: usize,
        def_mir: u32,
        freq: u32,
    ) {
        let count = hi - lo;
        let sub_freq = if freq > 1 {
            freq / 2
        } else {
            1u32
        };
        if count <= 4 {
            let mut cur = blk_id;
            for k in lo..hi {
                let target = tgts[k];
                let next_b = if k + 1 < hi {
                    self.alloc_switch_blk(mf, sub_freq)
                } else {
                    def_mir
                };
                let mut case_insts = Vector::<m::MInst>::new();
                self.emit_switch_cmp(mf, &mut case_insts, val, vals[k], sf, fl64);
                let mut br = m::minit(m::AI_BCC, 8);
                br.sub = a::EQ as u8;
                br.disp = target as i32;
                br.fl = m::AIF_RFLAGS;
                br.line_idx = self.cur_line;
                case_insts.push(br);
                let mut jp = m::minit(m::AI_JMP, 8);
                jp.disp = next_b as i32;
                jp.line_idx = self.cur_line;
                case_insts.push(jp);
                self.finish_switch_blk(mf, cur, case_insts, target, next_b);
                cur = next_b;
            }
            return;
        }
        let mid = lo + count / 2;
        let left_b = self.alloc_switch_blk(mf, sub_freq);
        let right_b = self.alloc_switch_blk(mf, sub_freq);
        let mut node_insts = Vector::<m::MInst>::new();
        self.emit_switch_cmp(mf, &mut node_insts, val, vals[mid], sf, fl64);
        let mut br = m::minit(m::AI_BCC, 8);
        br.sub = a::LO as u8;
        br.disp = left_b as i32;
        br.fl = m::AIF_RFLAGS;
        br.line_idx = self.cur_line;
        node_insts.push(br);
        let mut jp = m::minit(m::AI_JMP, 8);
        jp.disp = right_b as i32;
        jp.line_idx = self.cur_line;
        node_insts.push(jp);
        self.finish_switch_blk(mf, blk_id, node_insts, left_b, right_b);
        self.emit_switch_tree(mf, left_b, val, sf, fl64, vals, tgts, lo, mid, def_mir, sub_freq);
        self.emit_switch_tree(mf, right_b, val, sf, fl64, vals, tgts, mid, hi, def_mir, sub_freq);
    }

    // ---- Calls, tail calls, returns, panics, inline asm, sys, va_start/va_arg ----

    const fn cold_text_name(self: &Self, cfg: &m::MirCfg) str<'static> {
        return if cfg.apple {
            "__TEXT,__text_cold"
        } else {
            ".text.unlikely"
        };
    }

    pub(module) fn emit_thunk_frame(self: &Self, o: &mut ob::Obj, cfg: &m::MirCfg, sym: u32, size: u32) {
        if cfg.elf {
            let at = o.cfi.len() as u32;
            o.frames.push(ob::OFrame { sym: sym, size: size, cfi_at: at, cfi_len: 0, compact: 0, off: 0 });
        } else {
            o.frames.push(ob::OFrame { sym: sym, size: size, cfi_at: 0, cfi_len: 0, compact: 0x02000000, off: 0 });
        }
    }

    fn make_panic_thunk(self: &Self, cr: &mut place::Core, cfg: &m::MirCfg, text: str) u32 {
        let os = cr.cstr(text);
        let nm = format("__sc_pk.{}", os);
        let cold = self.cold_text_name(cfg);
        let k = cr.obj().sym(&nm);
        if cr.obj().syms[k as usize].sec != ob::NOSEC {
            return k;
        }
        let sec = cr.cold_sec(cold);
        let o = cr.obj();
        let at = o.define(k, sec, 2, 12, ob::SF_FUNC);
        let ps = o.sym("__sc_panic");
        let ws: [u32; 3] = [a::adr(true, 0, 0), a::add_imm(true, 0, 0, 0), a::b(0)];
        o.put_words(sec, ws);
        o.reloc(sec, a::R_PAGE21, at as u32, os, 0);
        o.reloc(sec, a::R_PAGEOFF12, at as u32 + 4, os, 0);
        o.reloc(sec, a::R_BRANCH26, at as u32 + 8, ps, 0);
        self.emit_thunk_frame(o, cfg, k, 12);
        return k;
    }

    fn make_const_thunk(self: &Self, cr: &mut place::Core, cfg: &m::MirCfg, t: Inst, nm: &String) u32 {
        let have = cr.obj().sym(nm.as_str());
        if cr.obj().syms[have as usize].sec != ob::NOSEC {
            return have;
        }
        let b = cr.b();
        let np = b.pool[t.b as usize];
        let callee = cr.osym_of(t.a);
        let mut ws = Vector::<u32>::new();
        let mut rl = Vector::<place::CRel>::new();
        for k in 0..np {
            let pt = b.pool[(t.b + 3 + k) as usize] as u8;
            let v = b.pool[(t.c + k) as usize];
            let mut u: u64 = 0;
            if cr.const_of(v, &mut u) {
                let x = u & mask_of(type_bits(pt, 8));
                ws.push(a::movw(true, 2, k, (x & 0xFFFF) as u32, 0));
                for h in 1..4u32 {
                    let part = x >> (16 * h) as u64 & 0xFFFF;
                    if part != 0 {
                        ws.push(a::movw(true, 3, k, part as u32, h));
                    }
                }
                continue;
            }
            let st = b.insts[v as usize];
            let os = cr.osym_of(st.a);
            let add = (st.b as i32) as i64;
            if !cfg.elf && (add < -0x800000 || add > 0x7FFFFF) {
                rl.push(place::CRel { at: ws.len() as u32, kind: a::R_PAGE21, sym: os, addend: 0 });
                ws.push(a::adr(true, k, 0));
                rl.push(place::CRel { at: ws.len() as u32, kind: a::R_PAGEOFF12, sym: os, addend: 0 });
                ws.push(a::add_imm(true, k, k, 0));
                let x = add as u64;
                ws.push(a::movw(true, 2, a::IP1, (x & 0xFFFF) as u32, 0));
                for h in 1..4u32 {
                    let part = x >> (16 * h) as u64 & 0xFFFF;
                    if part != 0 {
                        ws.push(a::movw(true, 3, a::IP1, part as u32, h));
                    }
                }
                ws.push(a::addsub_ext(true, 0, false, k, k, a::IP1, 3, 0));
            } else {
                rl.push(place::CRel { at: ws.len() as u32, kind: a::R_PAGE21, sym: os, addend: add });
                ws.push(a::adr(true, k, 0));
                rl.push(place::CRel { at: ws.len() as u32, kind: a::R_PAGEOFF12, sym: os, addend: add });
                ws.push(a::add_imm(true, k, k, 0));
            }
        }
        rl.push(place::CRel { at: ws.len() as u32, kind: a::R_BRANCH26, sym: callee, addend: 0 });
        ws.push(a::b(0));
        let sec = cr.cold_sec(self.cold_text_name(cfg));
        let o = cr.obj();
        let size = 4 * ws.len() as u32;
        let at = o.define(have, sec, 2, size, ob::SF_FUNC);
        o.put_words(sec, &ws);
        for q in 0..rl.len() {
            o.reloc(sec, rl[q].kind, at as u32 + 4 * rl[q].at, rl[q].sym, rl[q].addend);
        }
        self.emit_thunk_frame(o, cfg, have, size);
        return have;
    }

    // Lookup IPRA clobber mask for instruction `i` in `cr.lv.clob_*`, or `~0u64` if unavailable.
    const fn lookup_ipra(self: &Self, cr: &place::Core, lir_blk: u32, i: u32) u64 {
        let ord_pos = cr.lv.pos[lir_blk as usize];
        if ord_pos == NONE || ord_pos as usize >= cr.lv.clob_at.len() {
            return ~0u64;
        }
        let lo = cr.lv.clob_at[ord_pos as usize] as usize;
        let hi = if ord_pos as usize + 1 < cr.lv.clob_at.len() {
            cr.lv.clob_at[ord_pos as usize + 1] as usize
        } else {
            cr.lv.clob_inst.len()
        };
        for k in lo..hi {
            if cr.lv.clob_inst[k] == i {
                return cr.lv.clob_mask[k];
            }
        }
        return ~0u64;
    }

    pub(module) const fn default_call_clob(self: &Self, cfg: &m::MirCfg) u64 {
        let gp_c: u64 = 0xFFFFu64 | if cfg.elf && !cfg.apple {
            bit(18)
        } else {
            0u64
        } | bit(16) | bit(17) | bit(30);
        // Caller-saved FP: v0..v7 (32..39) and v16..v31 (48..63). v8..v15 (40..47) preserve low 64 bits.
        let fp_c: u64 = 0x00FFu64 << 32 | 0xFFFFu64 << 48;
        return gp_c | fp_c;
    }

    const fn pm_call_clob(self: &Self, cfg: &m::MirCfg) u64 {
        // `preserve_most` preserves x2..x15 and x19..x28, v8..v15; clobbers x0, x1, x16, x17, x18 (ELF), x30, v0..v7, v16..v31.
        let gp_c: u64 = 0x3u64 | bit(16) | bit(17) | bit(30) | if cfg.elf && !cfg.apple {
            bit(18)
        } else {
            0u64
        };
        let fp_c: u64 = 0x00FFu64 << 32 | 0xFFFFu64 << 48;
        return gp_c | fp_c;
    }

    // Check if call `i` (`t`) in `bk` is eligible for a sibling tail call.
    const fn is_sib_tail(self: &Self, cr: &place::Core, cfg: &m::MirCfg, bk: Block, i: u32, t: Inst) bool {
        if !cfg.tail_ok || cfg.pm || i + 1 != bk.start + bk.len - 1 {
            return false;
        }
        let b = cr.b();
        let r = b.insts[(i + 1) as usize];
        if r.op != O_RET {
            return false;
        }
        let sig = t.b;
        let rt = b.pool[sig as usize + 2];
        let self_rt = b.pool[b.sig as usize + 2];
        if ((rt ^ self_rt) & ~SIG_BOOL) != 0 {
            return false;
        }
        if cr.lay.unknown || cr.lay.ret.kind != cr.self_lay.ret.kind {
            return false;
        }
        if (rt & AGG) != 0 {
            if cr.lay.ret.kind != ab::L_SRET || r.a != VNONE {
                return false;
            }
            let np = b.pool[sig as usize];
            let self_np = b.pool[b.sig as usize];
            let self_sret = VPARAM | b.blocks[0].param_start + self_np;
            if b.pool[(t.c + np) as usize] != self_sret {
                return false;
            }
        } else {
            if cr.lay.ret.kind == ab::L_SRET {
                return false;
            }
            if !(r.a == i && t.ty != T_NONE || r.a == VNONE && t.ty == T_NONE) {
                return false;
            }
        }
        if cr.lay.stack_bytes != 0 {
            return false;
        }
        // Reject if any argument is passed by ref to a local stack slot.
        for k in 0..cr.lay.locs.len() {
            let kd = cr.lay.locs[k].kind;
            if kd == ab::L_STACK || kd == ab::L_REF_REG || kd == ab::L_REF_STACK {
                return false;
            }
        }
        if t.op == O_CALL && cr.intrinsic(t.a).len() != 0 {
            return false;
        }
        return true;
    }

    pub(module) fn lower_call(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        lir_blk: u32,
        bk: Block,
        i: u32,
        t: Inst,
    ) bool {
        let b = cr.b();
        let p = cr.p();
        let sig = t.b;
        let np = b.pool[sig as usize];
        let rt = b.pool[sig as usize + 2];

        // 1. Cold constant-argument thunk (`__sc_ct.*`, gated on `cfg.opt_tail` inside `place::const_call_key`).
        if t.op == O_CALL && cr.intrinsic(t.a).len() == 0 {
            let mut key = String::new();
            if place::const_call_key(cr, i, t, 8, cfg.elf && p.pic, &mut key) {
                let th = self.make_const_thunk(cr, cfg, t, &key);
                let csym = b.syms[t.a as usize];
                let is_pm = place::preserve_most(p, csym, b.pool[sig as usize + 1]);
                let ipra = self.lookup_ipra(cr, lir_blk, i);
                let mut clob = if is_pm {
                    self.pm_call_clob(cfg)
                } else if ipra != ~0u64 {
                    ipra | bit(30) | bit(16) | bit(17)
                } else {
                    self.default_call_clob(cfg)
                };
                // Thunk writes x0..x(np-1) before branching.
                let argm = if np == 0 {
                    0u64
                } else {
                    (1u64 << np as u64) - 1
                };
                clob |= argm;
                let known_nr = is_noret_name(p.spell(p.syms[csym as usize].name));
                let is_nr = !cr.cret[i as usize] || known_nr;
                let term_nr = known_nr || i + 1 == bk.start + bk.len - 1 && b.insts[(i + 1) as usize].op == O_UNREACHABLE;
                mf.has_call = true;
                let ci = mf.calls.len() as u32;
                mf.calls.push(
                    m::MirCall {
                        lir_sym: NONE,
                        obj_sym: th,
                        arg_mask: 0,
                        ret_mask: 0,
                        clob_mask: clob,
                        is_indirect: false,
                        is_noret: is_nr,
                        is_term_noret: term_nr,
                        is_pm: is_pm,
                        is_const_thunk: !is_nr,
                        is_tick: false,
                        got_ind: false,
                        pkg_sym: csym,
                    },
                );
                let mut ins = m::minit(m::AI_CALL, 8);
                ins.imm_idx = ci;
                ins.fl = m::AIF_VOLATILE;
                self.push_ins(mf, ins);
                if self.cur_mblk == 0 {
                    self.entry_called = true;
                }
                return true;
            }
        }

        // 2. Safepoint tick thunk (`TK_PRE`, `TK_BOTH`).
        if t.op == O_CALL && cr.tick[i as usize] != 0 {
            let both = cr.tick[i as usize] == place::TK_BOTH;
            let sym = if both {
                place::TK_BOTH_SYM
            } else {
                place::TK_PRE_SYM
            };
            let th = cr.obj().sym(sym);
            let clob = bit(16) | bit(17) | bit(30);
            let rmask = if both {
                bit(16) | bit(17)
            } else {
                bit(16)
            };
            mf.has_call = true;
            let ci = mf.calls.len() as u32;
            mf.calls.push(
                m::MirCall {
                    lir_sym: NONE,
                    obj_sym: th,
                    arg_mask: 0,
                    ret_mask: rmask,
                    clob_mask: clob,
                    is_indirect: false,
                    is_noret: false,
                    is_term_noret: false,
                    is_pm: false,
                    is_const_thunk: false,
                    is_tick: true,
                    got_ind: false,
                    pkg_sym: NONE,
                },
            );
            let mut ins = m::minit(m::AI_CALL, 8);
            ins.imm_idx = ci;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
            if cr.lv.count[i as usize] != 0 {
                let d = self.ensure_vreg(mf, i, t.ty);
                self.emit_copy(
                    mf,
                    d,
                    if both {
                        a::IP1
                    } else {
                        a::IP0
                    },
                    false,
                    4,
                );
                self.clean[i as usize] = true;
            }
            if both && i + 1 < self.ni && cr.lv.count[(i + 1) as usize] != 0 {
                let d2 = self.ensure_vreg(mf, i + 1, b.insts[(i + 1) as usize].ty);
                self.emit_copy(mf, d2, a::IP0, false, 4);
                self.clean[(i + 1) as usize] = true;
            }
            if self.cur_mblk == 0 {
                self.entry_called = true;
            }
            return true;
        }

        // Classify ABI call layout.
        let sc_wide = t.op == O_CALL && place::sc_wide_ret(p, b.syms[t.a as usize], b.pool[sig as usize + 1]);
        // 3. `@intrinsic` inline assembly template.
        let tpl = if t.op == O_CALL {
            cr.intrinsic(t.a)
        } else {
            ""
        };
        if tpl.len() != 0 {
            let gp: [u8; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
            ab::intrinsic_layout(b, sig, cr.ptr, gp[0..8], gp[0..2], &mut cr.lay);
            if cr.lay.unknown {
                return cr.refuse("an intrinsic passes an aggregate whose layout is unknown");
            }
            let mut text = String::new();
            if !gc::call_expand(cr, t, tpl, &mut text) {
                return false;
            }
            // Fast path: lower single-instruction NEON vector intrinsics directly to virtual-register
            // `AI_RAW` / `AI_RAW_TIED` so `greedy_ra` allocates their registers with zero `mov v, v` copies
            // and picks `bif`/`bit` for `bsl` when the mask stays live.
            if text.as_str().find("\n") < 0 && np >= 1 && np <= 3 && cr.lay.ret.kind == ab::L_REG && cr.lay.ret.n == 1 && cr.lay.parts[cr.lay.ret.p0 as usize].v && in_vreg(
                t.ty,
            ) {
                let mut all_vreg = true;
                let mut arg_regs: [u32; 3] = [NONE; 3];
                let mut arg_vals: [Value; 3] = [VNONE; 3];
                for k in 0..np as usize {
                    let loc = cr.lay.locs[k];
                    let v = b.pool[(t.c + k as u32) as usize];
                    if (v & VFLAG) != 0 || loc.kind != ab::L_REG || loc.n != 1 || !cr.lay.parts[loc.p0 as usize].v || !in_vreg(
                        cr.vt(v),
                    ) {
                        all_vreg = false;
                        break;
                    }
                    arg_regs[k] = cr.lay.parts[loc.p0 as usize].reg;
                    arg_vals[k] = v;
                }
                if all_vreg {
                    let mut vtext = String::from(&text);
                    let is_bsl = np == 3 && vtext.starts_with("bsl ");
                    if is_bsl {
                        let x0 = self.vx(arg_vals[0]) as usize;
                        let x1 = self.vx(arg_vals[1]) as usize;
                        let x2 = self.vx(arg_vals[2]) as usize;
                        if x0 != x1 && x0 != x2 && x1 != x2 {
                            let c0 = cr.lv.uses[x0];
                            let c1 = cr.lv.uses[x1];
                            let c2 = cr.lv.uses[x2];
                            let mut sel: u32 = 0;
                            if c0 > 1 && c1 == 1 {
                                sel = 1;
                            } else if c0 > 1 && c2 == 1 {
                                sel = 2;
                            } else if c1 == 1 && (arg_vals[0] & VPARAM) == 0 && b.insts[x0].op != O_CALL {
                                sel = 1;
                            } else if c2 == 1 && c0 > 1 {
                                sel = 2;
                            }
                            if sel != 0 {
                                vtext = a64_select_form(&vtext, sel);
                            }
                        }
                    }
                    // Parse `<mnem> <op0>, <op1>[, <op2>]` and verify register fields by dual assembly.
                    let vt = vtext.as_str();
                    let sp = vt.find(" ");
                    if sp > 0 {
                        let mnem = vt.slice(0, sp as usize);
                        let ops_s = vt.slice(sp as usize + 1, vt.len());
                        let mut op_reg: [u32; 3] = [NONE; 3];
                        let mut op_suf: [str; 3] = [""; 3];
                        let mut nops: usize = 0;
                        let mut pos: usize = 0;
                        let mut ops_ok = true;
                        while pos < ops_s.len() && nops < 3 {
                            let rem = ops_s.slice(pos, ops_s.len());
                            let cm = rem.find(", ");
                            let piece = if cm >= 0 {
                                rem.slice(0, cm as usize)
                            } else {
                                rem
                            };
                            let (rn, ds) = parse_vreg_op(piece);
                            if rn == NONE {
                                ops_ok = false;
                                break;
                            }
                            op_reg[nops] = rn;
                            op_suf[nops] = piece.slice(ds, piece.len());
                            nops += 1;
                            if cm < 0 {
                                pos = ops_s.len();
                            } else {
                                pos += cm as usize + 2;
                            }
                        }
                        if ops_ok && (nops == 2 && (np == 1 || np == 2) || nops == 3 && (np == 2 || np == 3)) {
                            let mut probe_s = String::from(mnem);
                            probe_s.push_str(" v10");
                            probe_s.push_str(op_suf[0]);
                            probe_s.push_str(", v11");
                            probe_s.push_str(op_suf[1]);
                            if nops == 3 {
                                probe_s.push_str(", v12");
                                probe_s.push_str(op_suf[2]);
                            }
                            let mut w0 = Vector::<u32>::new();
                            let mut wp = Vector::<u32>::new();
                            let mut r0 = Vector::<asmr::InlRel>::new();
                            let mut rp = Vector::<asmr::InlRel>::new();
                            let mut e0 = String::new();
                            let mut ep = String::new();
                            let ok0 = asmr::Asm::inline_a64(&vtext, cfg.apple, &mut w0, &mut r0, &mut e0);
                            let okp = asmr::Asm::inline_a64(&probe_s, cfg.apple, &mut wp, &mut rp, &mut ep);
                            if ok0 && okp && w0.len() == 1 && wp.len() == 1 && r0.len() == 0 && rp.len() == 0 {
                                let pword = wp[0];
                                let oword = w0[0];
                                let rd_p = pword & 31;
                                let rn_p = pword >> 5 & 31;
                                let rm_p = pword >> 16 & 31;
                                // Map each operand register number back to its LIR argument index.
                                let mut op_arg: [u32; 3] = [NONE; 3];
                                let mut map_ok = true;
                                for oi in 0..nops {
                                    let mut found = NONE;
                                    for ak in 0..np as usize {
                                        if arg_regs[ak] == op_reg[oi] {
                                            found = ak as u32;
                                            break;
                                        }
                                    }
                                    if found == NONE && oi > 0 {
                                        map_ok = false;
                                        break;
                                    }
                                    op_arg[oi] = found;
                                }
                                if map_ok && nops == 2 && rd_p == 10 && rn_p == 11 {
                                    let mask_f = 31u32 | 31u32 << 5;
                                    if (pword & ~mask_f) == (oword & ~mask_f) {
                                        let dst = self.ensure_vreg(mf, i, t.ty);
                                        let v_rn = self.val_reg(cr, cfg, mf, arg_vals[op_arg[1] as usize]);
                                        if np == 2 && op_arg[0] != NONE && op_arg[0] != op_arg[1] {
                                            let v_td = self.val_reg(cr, cfg, mf, arg_vals[op_arg[0] as usize]);
                                            self.emit_raw_tied(
                                                mf,
                                                pword & ~mask_f,
                                                m::RAW_RN,
                                                dst,
                                                v_td,
                                                v_rn,
                                                m::NO_REG,
                                                m::AIF_FP,
                                            );
                                        } else if np == 1 {
                                            self.emit_raw1(mf, pword & ~mask_f, dst, v_rn, m::AIF_FP);
                                        } else {
                                            map_ok = false;
                                        }
                                        if map_ok {
                                            return true;
                                        }
                                    }
                                } else if map_ok && nops == 3 && rd_p == 10 && rn_p == 11 && rm_p == 12 {
                                    let mask_f = 31u32 | 31u32 << 5 | 31u32 << 16;
                                    if (pword & ~mask_f) == (oword & ~mask_f) {
                                        let dst = self.ensure_vreg(mf, i, t.ty);
                                        let v_rn = self.val_reg(cr, cfg, mf, arg_vals[op_arg[1] as usize]);
                                        let v_rm = self.val_reg(cr, cfg, mf, arg_vals[op_arg[2] as usize]);
                                        let tied = np == 3 && op_arg[0] != NONE;
                                        if tied {
                                            let v_td = self.val_reg(cr, cfg, mf, arg_vals[op_arg[0] as usize]);
                                            self.emit_raw_tied(
                                                mf,
                                                pword & ~mask_f,
                                                m::RAW_RN | m::RAW_RM,
                                                dst,
                                                v_td,
                                                v_rn,
                                                v_rm,
                                                m::AIF_FP,
                                            );
                                        } else {
                                            self.emit_raw2(mf, pword & ~mask_f, dst, v_rn, v_rm, m::AIF_FP);
                                        }
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let mut arg_mask: u64 = 0;
            let mut ret_mask: u64 = 0;
            let mut clob: u64 = 0;
            for k in 0..np {
                let loc = cr.lay.locs[k as usize];
                let v = b.pool[(t.c + k) as usize];
                let pt = b.pool[(sig + 3 + k) as usize];
                let agg = (pt & AGG) != 0;
                let vty = cr.vt(v);
                if loc.kind == ab::L_REG {
                    if agg {
                        let mut rmask: u64 = 0;
                        if self.try_relay_agg_arg(cr, cfg, mf, i, v, loc, &mut rmask) {
                            arg_mask |= rmask;
                        } else {
                            let ad = self.resolve_addr(cr, cfg, mf, v, 0, 8, false, false);
                            for q in 0..loc.n as u32 {
                                let pa = cr.lay.parts[(loc.p0 + q) as usize];
                                let pr = if pa.v {
                                    m::FP_BASE + pa.reg as u32
                                } else {
                                    pa.reg as u32
                                };
                                self.emit_load_part(mf, pr, ad.base, ad.disp + pa.off as i32, pa);
                                arg_mask |= bit(pr);
                            }
                        }
                    } else if vty == T_I128 && loc.n == 2 {
                        let (vlo, vhi) = self.val_i128(cr, mf, v);
                        let pa0 = cr.lay.parts[loc.p0 as usize];
                        let pa1 = cr.lay.parts[loc.p0 as usize + 1];
                        self.emit_copy(mf, pa0.reg, vlo, false, 8);
                        self.emit_copy(mf, pa1.reg, vhi, false, 8);
                        arg_mask |= bit(pa0.reg) | bit(pa1.reg);
                    } else if is_mem_ty(vty) {
                        let soff = self.vslot[self.vx(v) as usize];
                        for q in 0..loc.n as u32 {
                            let pa = cr.lay.parts[(loc.p0 + q) as usize];
                            let pr = if pa.v {
                                m::FP_BASE + pa.reg as u32
                            } else {
                                pa.reg as u32
                            };
                            self.emit_load_part(mf, pr, m::MEM_SP_SLOT, soff + pa.off as i32, pa);
                            arg_mask |= bit(pr);
                        }
                    } else {
                        let pa = cr.lay.parts[loc.p0 as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        let vr = self.val_reg(cr, cfg, mf, v);
                        let sz: u8 = if pa.v {
                            if in_vreg(vty) {
                                type_bytes(vty, 8) as u8
                            } else {
                                pa.size
                            }
                        } else if type_bytes(vty, 8) == 8 {
                            8u8
                        } else {
                            4u8
                        };
                        self.emit_copy(mf, pr, vr, pa.v, sz);
                        arg_mask |= bit(pr);
                    }
                }
            }
            let na = cr.lay.nargs();
            for q in 0..cr.lay.parts.len() {
                let pa = cr.lay.parts[q];
                if pa.v || q >= na {
                    let pr = if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg as u32
                    };
                    clob |= bit(pr);
                }
            }
            // Scan template for register names written/clobbered.
            let tx = text.as_str();
            let mut j: usize = 0;
            while j < tx.len() {
                let st = j;
                while j < tx.len() {
                    let ch = tx.byte_at(j);
                    if !(ch >= b'a' && ch <= b'z' || ch >= b'0' && ch <= b'9') {
                        break;
                    }
                    j += 1;
                }
                if j > st {
                    let r = a64_clobber_reg(tx.slice(st, j));
                    if r != NONE {
                        clob |= bit(r);
                    }
                } else {
                    j += 1;
                }
            }
            if cr.lay.ret.kind == ab::L_REG {
                for q in 0..cr.lay.ret.n as u32 {
                    let pa = cr.lay.parts[(cr.lay.ret.p0 + q) as usize];
                    let pr = if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg as u32
                    };
                    ret_mask |= bit(pr);
                    clob |= bit(pr);
                }
            }
            let toff = mf.asm_text.len() as u32;
            mf.asm_text.push_str(&text);
            let ii = mf.intrins.len() as u32;
            mf.intrins.push(
                m::MirIntrin {
                    text_off: toff,
                    text_len: text.len() as u32,
                    arg_mask: arg_mask,
                    ret_mask: ret_mask,
                    clob_mask: clob,
                },
            );
            let mut ins = m::minit(m::AI_INTRIN, 8);
            ins.imm_idx = ii;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
            if cr.lay.ret.kind == ab::L_REG {
                if (rt & AGG) != 0 {
                    if i as usize < cr.rload.len() && cr.rload[i as usize] != 0 {
                        let rl = cr.lay.ret;
                        for k in 1..cr.rload[i as usize] + 1 {
                            let j = i + k;
                            let lt = b.insts[j as usize];
                            let pq = place::result_part(&cr.lay, cr.ptr, lt);
                            let pa = cr.lay.parts[(rl.p0 + pq) as usize];
                            let pr = if pa.v {
                                m::FP_BASE + pa.reg as u32
                            } else {
                                pa.reg as u32
                            };
                            let d = self.ensure_vreg(mf, j, lt.ty);
                            if is_fp_ty(lt.ty) && !pa.v {
                                self.emit_raw1(mf, a::fmov_gv(type_bytes(lt.ty, 8) == 8, true, 0, 0), d, pr, m::AIF_FP);
                            } else {
                                let sz: u8 = if pa.v {
                                    if in_vreg(lt.ty) {
                                        type_bytes(lt.ty, 8) as u8
                                    } else {
                                        pa.size
                                    }
                                } else if type_bytes(lt.ty, 8) == 8 {
                                    8u8
                                } else {
                                    4u8
                                };
                                self.emit_copy(mf, d, pr, pa.v, sz);
                            }
                            self.folded[j as usize] = true;
                        }
                    } else {
                        let dp = b.pool[(t.c + np) as usize];
                        let ad = self.resolve_addr(cr, cfg, mf, dp, 0, 8, false, false);
                        for q in 0..cr.lay.ret.n as u32 {
                            let pa = cr.lay.parts[(cr.lay.ret.p0 + q) as usize];
                            let pr = if pa.v {
                                m::FP_BASE + pa.reg as u32
                            } else {
                                pa.reg as u32
                            };
                            self.emit_store_part(mf, pr, ad.base, ad.disp + pa.off as i32, pa);
                        }
                    }
                } else if t.ty == T_I128 && cr.lay.ret.n == 2 {
                    let (dlo, dhi) = self.ensure_i128(mf, i);
                    let pa0 = cr.lay.parts[cr.lay.ret.p0 as usize];
                    let pa1 = cr.lay.parts[cr.lay.ret.p0 as usize + 1];
                    self.emit_copy(mf, dlo, pa0.reg, false, 8);
                    self.emit_copy(mf, dhi, pa1.reg, false, 8);
                } else if is_mem_ty(t.ty) {
                    let off = self.ensure_slot(cr, i, t.ty);
                    for q in 0..cr.lay.ret.n as u32 {
                        let pa = cr.lay.parts[(cr.lay.ret.p0 + q) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        self.emit_store_part(mf, pr, m::MEM_SP_SLOT, off + pa.off as i32, pa);
                    }
                } else if t.ty != T_NONE && cr.lv.count[i as usize] != 0 {
                    let pa = cr.lay.parts[cr.lay.ret.p0 as usize];
                    let pr = if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg as u32
                    };
                    let d = self.ensure_vreg(mf, i, t.ty);
                    let sz: u8 = if pa.v {
                        if in_vreg(t.ty) {
                            type_bytes(t.ty, 8) as u8
                        } else {
                            pa.size
                        }
                    } else if type_bytes(t.ty, 8) == 8 {
                        8u8
                    } else {
                        4u8
                    };
                    self.emit_copy(mf, d, pr, pa.v, sz);
                }
            }
            return true;
        }

        cc::classify(b, sig, cr.ptr, cfg.apple, cr.vregs, sc_wide, &mut cr.lay);
        if cr.lay.unknown {
            return cr.refuse("a call passes an aggregate whose C class is unknown");
        }

        // 4. Normal or sibling-tail call (`O_CALL` / `O_CALLIND`).
        let is_tail = self.is_sib_tail(cr, cfg, bk, i, t);
        if !is_tail && b.tail_call && gc::is_lir_tail_ret(b, bk, i, t) {
            return cr.refuse(
                if t.op == O_CALLIND {
                    "indirect tail call in '@tail_call' function cannot lower to a sibling jump"
                } else {
                    "tail call in '@tail_call' function cannot lower to a sibling jump"
                },
            );
        }

        // First: materialize stack arguments and by-ref copies (before touching ABI argument regs!).
        let mut ref_slots = Vector::<i32>::new();
        fill(&mut ref_slots, np as usize, -1i32);
        for k in 0..np {
            let loc = cr.lay.locs[k as usize];
            let v = b.pool[(t.c + k) as usize];
            let pt = b.pool[(sig + 3 + k) as usize];
            let agg = (pt & AGG) != 0;
            let vty = cr.vt(v);
            if loc.kind == ab::L_STACK {
                if agg {
                    let ad = self.resolve_addr(cr, cfg, mf, v, 0, 8, false, false);
                    self.emit_copy_slots(mf, m::MEM_OUT, loc.off as i32, ad.base, ad.disp, loc.size);
                } else if vty == T_I128 {
                    let (vlo, vhi) = self.val_i128(cr, mf, v);
                    self.emit_store(mf, vlo, m::MEM_OUT, loc.off as i32, 8, false, 0);
                    self.emit_store(mf, vhi, m::MEM_OUT, loc.off as i32 + 8, 8, false, 0);
                } else if is_mem_ty(vty) {
                    let soff = self.vslot[self.vx(v) as usize];
                    self.emit_copy_slots(mf, m::MEM_OUT, loc.off as i32, m::MEM_SP_SLOT, soff, loc.size);
                } else {
                    let r = if !is_fp_ty(vty) && (vty == T_I8 || vty == T_I16) {
                        if (pt & SIG_SEXT) != 0 {
                            self.val_sext(cr, cfg, mf, v, vty, false)
                        } else {
                            self.val_zext(cr, cfg, mf, v, vty)
                        }
                    } else {
                        self.val_reg(cr, cfg, mf, v)
                    };
                    let sz: u8 = if is_fp_ty(vty) {
                        type_bytes(vty, 8) as u8
                    } else if cfg.apple && loc.size < 4 {
                        loc.size as u8
                    } else if type_bytes(vty, 8) == 8 {
                        8u8
                    } else {
                        4u8
                    };
                    self.emit_store(mf, r, m::MEM_OUT, loc.off as i32, sz, is_fp_ty(vty), 0);
                }
            } else if loc.kind == ab::L_REF_STACK || loc.kind == ab::L_REF_REG {
                // Check whether a wide-vector or dead non-escaping local aggregate slot can lend
                // its own stack home directly without allocating a fresh staging copy.
                let mut lend_off: i32 = -1;
                if agg && (v & (VPARAM | VFLAG)) == 0 && v != VNONE && b.insts[v as usize].op == O_SLOTADDR {
                    let s = b.insts[v as usize].a as usize;
                    let (cpy_sz, cpy_al) = ab::size_align(b, pt, cr.ptr);
                    if s < cr.slot_off.len() && cr.slot_off[s] != NONE && b.slots[s].size >= cpy_sz && (cr.slot_off[s] & cpy_al.max(
                        1,
                    ) - 1) == 0 && (s >= self.salias_ptr.len() || self.salias_ptr[s] == m::NO_REG) {
                        let mut ok_lend = true;
                        for q in 0..np {
                            if q != k {
                                let av = b.pool[(t.c + q) as usize];
                                if (av & (VPARAM | VFLAG)) == 0 && av != VNONE && b.insts[av as usize].op == O_SLOTADDR && b.insts[av as usize].a as usize == s {
                                    ok_lend = false;
                                    break;
                                }
                            }
                        }
                        if ok_lend && (rt & AGG) != 0 {
                            let rv = b.pool[(t.c + np) as usize];
                            if (rv & (VPARAM | VFLAG)) == 0 && rv != VNONE && b.insts[rv as usize].op == O_SLOTADDR && b.insts[rv as usize].a as usize == s {
                                ok_lend = false;
                            }
                        }
                        if ok_lend && !(s < cr.lv.slot_end.len() && cr.lv.slot_end[s] == i) {
                            // Verify `s` never escapes (except as arg `k` of call `i`) and has no
                            // use after `i` in `lir_blk` or in any block reachable from `lir_blk`'s
                            // successors (conservatively requiring non-loop or single-block `s`).
                            let nb = b.blocks.len();
                            if b.insts.len() > 2048 || nb > 512 {
                                ok_lend = false;
                            } else {
                                let mut reach = Vector::<bool>::new();
                                reach.resize_default(nb);
                                let mut wl = Vector::<u32>::new();
                                let mut edges = Vector::<u32>::new();
                                let term = b.insts[(bk.start + bk.len - 1) as usize];
                                b.succ_edges(term, &mut edges);
                                for ei in 0..edges.len() {
                                    let tk = b.edge_target(edges[ei]) as usize;
                                    if tk < nb && !reach[tk] {
                                        reach[tk] = true;
                                        wl.push(tk as u32);
                                    }
                                }
                                while wl.len() != 0 {
                                    let cur_b = wl.pop().unwrap() as usize;
                                    let cbk = b.blocks[cur_b];
                                    if cbk.len == 0 {
                                        continue;
                                    }
                                    edges.truncate(0);
                                    b.succ_edges(b.insts[(cbk.start + cbk.len - 1) as usize], &mut edges);
                                    for ei in 0..edges.len() {
                                        let tk = b.edge_target(edges[ei]) as usize;
                                        if tk < nb && !reach[tk] {
                                            reach[tk] = true;
                                            wl.push(tk as u32);
                                        }
                                    }
                                }
                                // If `lir_blk` can reach itself (loop), reject unless all uses of `s`
                                // are inside `lir_blk` at `<= i` AND we don't risk reading stale bytes.
                                if reach[lir_blk as usize] {
                                    ok_lend = false;
                                }
                                let mut us = Vector::<Value>::new();
                                if ok_lend {
                                    for bi in 0..nb {
                                        if cr.lv.pos[bi] == NONE {
                                            continue;
                                        }
                                        let bk2 = b.blocks[bi];
                                        let in_after = reach[bi];
                                        let same_bk = bi == lir_blk as usize;
                                        for j in bk2.start..bk2.start + bk2.len {
                                            let u = b.insts[j as usize];
                                            if u.op == O_SLOTADDR && u.a as usize == s {
                                                if in_after || same_bk && j > i {
                                                    ok_lend = false;
                                                    break;
                                                }
                                                continue;
                                            }
                                            us.truncate(0);
                                            lv::each_use(b, u, &mut us);
                                            let mut uses_s = false;
                                            for ui in 0..us.len() {
                                                let uv = us[ui];
                                                if (uv & (VPARAM | VFLAG)) == 0 && uv != VNONE && b.insts[uv as usize].op == O_SLOTADDR && b.insts[uv as usize].a as usize == s {
                                                    uses_s = true;
                                                    break;
                                                }
                                            }
                                            if !uses_s {
                                                continue;
                                            }
                                            if in_after || same_bk && j > i {
                                                ok_lend = false;
                                                break;
                                            }
                                            if j == i {
                                                continue;
                                            }
                                            // Only allow non-escaping memory accesses before `i`.
                                            let safe_op = u.op == O_LOAD && u.a != VNONE && (u.a & (VPARAM | VFLAG)) == 0 && b.insts[u.a as usize].op == O_SLOTADDR && b.insts[u.a as usize].a as usize == s || u.op == O_STORE && u.a != u.b && (u.a & (VPARAM | VFLAG)) == 0 && b.insts[u.a as usize].op == O_SLOTADDR && b.insts[u.a as usize].a as usize == s || u.op == O_MEMSET && (u.a & (VPARAM | VFLAG)) == 0 && b.insts[u.a as usize].op == O_SLOTADDR && b.insts[u.a as usize].a as usize == s || u.op == O_MEMCPY;
                                            if !safe_op {
                                                ok_lend = false;
                                                break;
                                            }
                                        }
                                        if !ok_lend {
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                        if ok_lend {
                            lend_off = cr.slot_off[s] as i32;
                        }
                    }
                } else if !agg && is_mem_ty(vty) && loc.kind == ab::L_REF_REG {
                    let vx = self.vx(v) as usize;
                    let soff = self.vslot[vx];
                    if soff >= 0 && cr.lv.pos[lir_blk as usize] != NONE && cr.lv.end[vx] == cr.lv.pos[lir_blk as usize] && !cr.lv.reads_after(
                        b,
                        lir_blk,
                        i,
                        vx as u32,
                    ) {
                        let mut cnt: u32 = 0;
                        for q in 0..np {
                            if b.pool[(t.c + q) as usize] == v {
                                cnt += 1;
                            }
                        }
                        if cnt == 1 {
                            let mut ok_lend = !self.shared_mem[vx];
                            if !ok_lend && (v & (VPARAM | VFLAG)) == 0 {
                                let lt = b.insts[v as usize];
                                if lt.op == O_LOAD && lt.c == 0 && (lt.a & (VPARAM | VFLAG)) == 0 && b.insts[lt.a as usize].op == O_SLOTADDR {
                                    let ls = b.insts[lt.a as usize].a as usize;
                                    if ls < cr.lv.slot_end.len() && cr.lv.slot_end[ls] == i && cr.slot_off[ls] as i32 == soff {
                                        ok_lend = true;
                                    }
                                }
                            }
                            if ok_lend {
                                lend_off = soff;
                            }
                        }
                    }
                }
                if lend_off >= 0 {
                    if loc.kind == ab::L_REF_STACK {
                        let ptr_v = mf.new_vreg(false, 8);
                        self.emit_adroff(mf, ptr_v, m::MEM_SP_SLOT, lend_off, false);
                        self.emit_store(mf, ptr_v, m::MEM_OUT, loc.off as i32, 8, false, 0);
                    } else {
                        ref_slots[k as usize] = lend_off;
                    }
                } else {
                    // AAPCS64 passes large aggregates / wide vectors by hidden copy in caller's frame.
                    let (cpy_sz, _) = ab::size_align(b, pt, cr.ptr);
                    let cpy = cr.slot_alloc(cpy_sz, 16) as i32;
                    if agg {
                        let ad = self.resolve_addr(cr, cfg, mf, v, 0, 8, false, false);
                        self.emit_copy_slots(mf, m::MEM_SP_SLOT, cpy, ad.base, ad.disp, cpy_sz);
                    } else if is_mem_ty(vty) {
                        let vx = self.vx(v) as usize;
                        if self.ref_vreg[vx] != m::NO_REG {
                            self.emit_copy_slots(mf, m::MEM_SP_SLOT, cpy, self.ref_vreg[vx], 0, cpy_sz);
                        } else {
                            let soff = self.vslot[vx];
                            self.emit_copy_slots(mf, m::MEM_SP_SLOT, cpy, m::MEM_SP_SLOT, soff, cpy_sz);
                        }
                    }
                    if loc.kind == ab::L_REF_STACK {
                        let ptr_v = mf.new_vreg(false, 8);
                        self.emit_adroff(mf, ptr_v, m::MEM_SP_SLOT, cpy, false);
                        self.emit_store(mf, ptr_v, m::MEM_OUT, loc.off as i32, 8, false, 0);
                    } else {
                        ref_slots[k as usize] = cpy;
                    }
                }
            }
        }

        // Prepare sret pointer if returning via `L_SRET` (`x8`).
        let mut sret_ptr_v = m::NO_REG;
        let mut sret_local_slot: i32 = -1;
        if cr.lay.ret.kind == ab::L_SRET {
            if (rt & AGG) != 0 {
                // Caller passed destination pointer as the extra pool operand at `t.c + np`.
                sret_ptr_v = self.val_reg(cr, cfg, mf, b.pool[(t.c + np) as usize]);
            } else {
                let (rj, rs) = cr.result_into(i);
                if rs != NONE && rs as usize < self.salias_ptr.len() && self.salias_ptr[rs as usize] == m::NO_REG {
                    self.into_store = rj;
                    sret_local_slot = cr.slot_off[rs as usize] as i32;
                    self.vslot[i as usize] = sret_local_slot;
                    self.shared_mem[i as usize] = true;
                } else {
                    sret_local_slot = self.ensure_slot(cr, i, t.ty);
                }
                sret_ptr_v = mf.new_vreg(false, 8);
                self.emit_adroff(mf, sret_ptr_v, m::MEM_SP_SLOT, sret_local_slot, false);
            }
        }

        // Prepare indirect target pointer vreg BEFORE populating physical arg regs (avoids clobbering!).
        let target_v = if t.op == O_CALLIND {
            self.val_reg(cr, cfg, mf, t.a)
        } else {
            m::NO_REG
        };

        // Now load/copy all register arguments into physical ABI registers.
        let mut arg_mask: u64 = 0;
        if sret_ptr_v != m::NO_REG {
            self.emit_copy(mf, 8, sret_ptr_v, false, 8);
            arg_mask |= bit(8);
        }
        for k in 0..np {
            let loc = cr.lay.locs[k as usize];
            let v = b.pool[(t.c + k) as usize];
            let pt = b.pool[(sig + 3 + k) as usize];
            let agg = (pt & AGG) != 0;
            let vty = cr.vt(v);
            if loc.kind == ab::L_REF_REG {
                let pa = cr.lay.parts[loc.p0 as usize];
                let pr = pa.reg as u32;
                self.emit_adroff(mf, pr, m::MEM_SP_SLOT, ref_slots[k as usize], false);
                arg_mask |= bit(pr);
            } else if loc.kind == ab::L_REG {
                if agg {
                    let mut rmask: u64 = 0;
                    if self.try_relay_agg_arg(cr, cfg, mf, i, v, loc, &mut rmask) {
                        arg_mask |= rmask;
                    } else {
                        let ad = self.resolve_addr(cr, cfg, mf, v, 0, 8, false, false);
                        for q in 0..loc.n as u32 {
                            let pa = cr.lay.parts[(loc.p0 + q) as usize];
                            let pr = if pa.v {
                                m::FP_BASE + pa.reg as u32
                            } else {
                                pa.reg as u32
                            };
                            self.emit_load_part(mf, pr, ad.base, ad.disp + pa.off as i32, pa);
                            arg_mask |= bit(pr);
                        }
                    }
                } else if vty == T_I128 {
                    let (vlo, vhi) = self.val_i128(cr, mf, v);
                    let pa0 = cr.lay.parts[loc.p0 as usize];
                    let pa1 = cr.lay.parts[loc.p0 as usize + 1];
                    self.emit_copy(mf, pa0.reg, vlo, false, 8);
                    self.emit_copy(mf, pa1.reg, vhi, false, 8);
                    arg_mask |= bit(pa0.reg) | bit(pa1.reg);
                } else if is_mem_ty(vty) {
                    let soff = self.vslot[self.vx(v) as usize];
                    for q in 0..loc.n as u32 {
                        let pa = cr.lay.parts[(loc.p0 + q) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        self.emit_load_part(mf, pr, m::MEM_SP_SLOT, soff + pa.off as i32, pa);
                        arg_mask |= bit(pr);
                    }
                } else if is_vec(vty) && (loc.n > 1 || !cr.lay.parts[loc.p0 as usize].v) {
                    let nb = type_bytes(vty, 8);
                    let off = cr.slot_alloc(nb, 16) as i32;
                    let vr = self.val_reg(cr, cfg, mf, v);
                    self.emit_store(mf, vr, m::MEM_SP_SLOT, off, nb as u8, true, 0);
                    for q in 0..loc.n as u32 {
                        let pa = cr.lay.parts[(loc.p0 + q) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        self.emit_load_part(mf, pr, m::MEM_SP_SLOT, off + pa.off as i32, pa);
                        arg_mask |= bit(pr);
                    }
                } else {
                    let pa = cr.lay.parts[loc.p0 as usize];
                    let pr = if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg as u32
                    };
                    let vr = if !pa.v && (vty == T_I8 || vty == T_I16) {
                        if (pt & SIG_SEXT) != 0 {
                            self.val_sext(cr, cfg, mf, v, vty, false)
                        } else {
                            self.val_zext(cr, cfg, mf, v, vty)
                        }
                    } else {
                        self.val_reg(cr, cfg, mf, v)
                    };
                    let sz: u8 = if pa.v {
                        if in_vreg(vty) {
                            type_bytes(vty, 8) as u8
                        } else {
                            pa.size
                        }
                    } else if type_bytes(vty, 8) == 8 {
                        8u8
                    } else {
                        4u8
                    };
                    self.emit_copy(mf, pr, vr, pa.v, sz);
                    arg_mask |= bit(pr);
                }
            }
        }

        // Compute return mask and exact clobber mask (IPRA / preserve_most / ABI).
        let mut ret_mask: u64 = 0;
        if cr.lay.ret.kind == ab::L_REG {
            for q in 0..cr.lay.ret.n as u32 {
                let pa = cr.lay.parts[(cr.lay.ret.p0 + q) as usize];
                ret_mask |= bit(
                    if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg
                    },
                );
            }
        }
        let is_ind = t.op == O_CALLIND;
        let mut is_pm = false;
        let mut is_nr = false;
        let mut term_nr = false;
        let mut got_ind = false;
        let mut pkg_sym = NONE;
        let mut clob = self.default_call_clob(cfg);
        if !is_ind {
            pkg_sym = b.syms[t.a as usize];
            let ps = p.syms[pkg_sym as usize];
            is_pm = place::preserve_most(p, pkg_sym, b.pool[sig as usize + 1]);
            let ipra = self.lookup_ipra(cr, lir_blk, i);
            if is_pm {
                clob = self.pm_call_clob(cfg);
            } else if ipra != ~0u64 {
                clob = ipra | bit(30) | bit(16) | bit(17);
            }
            let known_nr = is_noret_name(p.spell(ps.name));
            is_nr = !cr.cret[i as usize] || known_nr;
            term_nr = known_nr || i + 1 == bk.start + bk.len - 1 && b.insts[(i + 1) as usize].op == O_UNREACHABLE;
            got_ind = cfg.elf && p.no_plt && ps.ext;
        }
        clob |= ret_mask;

        let ci = mf.calls.len() as u32;
        mf.calls.push(
            m::MirCall {
                lir_sym: if is_ind {
                    NONE
                } else {
                    t.a
                },
                obj_sym: NONE,
                arg_mask: arg_mask,
                ret_mask: ret_mask,
                clob_mask: clob,
                is_indirect: is_ind,
                is_noret: is_nr,
                is_term_noret: term_nr,
                is_pm: is_pm,
                is_const_thunk: false,
                is_tick: false,
                got_ind: got_ind,
                pkg_sym: pkg_sym,
            },
        );

        if is_tail {
            let mut ins = m::minit(m::AI_TAILCALL, 8);
            ins.imm_idx = ci;
            if is_ind {
                ins.src0 = target_v;
            }
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
            self.tail_ret = i + 1;
            mf.blocks.index_mut(self.cur_mblk as usize).succ0 = m::NONE_BLK;
            mf.blocks.index_mut(self.cur_mblk as usize).succ1 = m::NONE_BLK;
            return true;
        }

        mf.has_call = true;
        let mut ins = m::minit(m::AI_CALL, 8);
        ins.imm_idx = ci;
        if is_ind {
            ins.src0 = target_v;
        }
        ins.fl = m::AIF_VOLATILE;
        self.push_ins(mf, ins);
        if self.cur_mblk == 0 {
            self.entry_called = true;
        }

        // Capture return value from physical return registers.
        if cr.lay.ret.kind == ab::L_REG {
            if (rt & AGG) != 0 {
                if i as usize < cr.rload.len() && cr.rload[i as usize] != 0 {
                    let rl = cr.lay.ret;
                    for k in 1..cr.rload[i as usize] + 1 {
                        let j = i + k;
                        let lt = b.insts[j as usize];
                        let pq = place::result_part(&cr.lay, cr.ptr, lt);
                        let pa = cr.lay.parts[(rl.p0 + pq) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        let d = self.ensure_vreg(mf, j, lt.ty);
                        if is_fp_ty(lt.ty) && !pa.v {
                            self.emit_raw1(mf, a::fmov_gv(type_bytes(lt.ty, 8) == 8, true, 0, 0), d, pr, m::AIF_FP);
                        } else {
                            let sz: u8 = if pa.v {
                                if in_vreg(lt.ty) {
                                    type_bytes(lt.ty, 8) as u8
                                } else {
                                    pa.size
                                }
                            } else if type_bytes(lt.ty, 8) == 8 {
                                8u8
                            } else {
                                4u8
                            };
                            self.emit_copy(mf, d, pr, pa.v, sz);
                        }
                        self.folded[j as usize] = true;
                    }
                } else {
                    // Store returned aggregate parts into caller's destination slot (`b.pool[t.c + np]`).
                    let dp = b.pool[(t.c + np) as usize];
                    let ad = self.resolve_addr(cr, cfg, mf, dp, 0, 8, false, false);
                    for q in 0..cr.lay.ret.n as u32 {
                        let pa = cr.lay.parts[(cr.lay.ret.p0 + q) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        self.emit_store_part(mf, pr, ad.base, ad.disp + pa.off as i32, pa);
                    }
                }
            } else if t.ty == T_I128 {
                let (dlo, dhi) = self.ensure_i128(mf, i);
                let pa0 = cr.lay.parts[cr.lay.ret.p0 as usize];
                let pa1 = cr.lay.parts[cr.lay.ret.p0 as usize + 1];
                self.emit_copy(mf, dlo, pa0.reg, false, 8);
                self.emit_copy(mf, dhi, pa1.reg, false, 8);
            } else if is_mem_ty(t.ty) {
                let off = self.ensure_slot(cr, i, t.ty);
                for q in 0..cr.lay.ret.n as u32 {
                    let pa = cr.lay.parts[(cr.lay.ret.p0 + q) as usize];
                    let pr = if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg as u32
                    };
                    self.emit_store_part(mf, pr, m::MEM_SP_SLOT, off + pa.off as i32, pa);
                }
            } else if is_vec(t.ty) && t.ty != T_NONE && cr.lv.count[i as usize] != 0 && (cr.lay.ret.n > 1 || !cr.lay.parts[cr.lay.ret.p0 as usize].v) {
                let nb = type_bytes(t.ty, 8);
                let off = cr.slot_alloc(nb, 16) as i32;
                for q in 0..cr.lay.ret.n as u32 {
                    let pa = cr.lay.parts[(cr.lay.ret.p0 + q) as usize];
                    let pr = if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg as u32
                    };
                    self.emit_store_part(mf, pr, m::MEM_SP_SLOT, off + pa.off as i32, pa);
                }
                let d = self.ensure_vreg(mf, i, t.ty);
                self.emit_load(mf, d, m::MEM_SP_SLOT, off, nb as u8, true, false, 0);
            } else if t.ty != T_NONE && cr.lv.count[i as usize] != 0 {
                let pa = cr.lay.parts[cr.lay.ret.p0 as usize];
                let pr = if pa.v {
                    m::FP_BASE + pa.reg as u32
                } else {
                    pa.reg as u32
                };
                let d = self.ensure_vreg(mf, i, t.ty);
                let sz: u8 = if pa.v {
                    if in_vreg(t.ty) {
                        type_bytes(t.ty, 8) as u8
                    } else {
                        pa.size
                    }
                } else if type_bytes(t.ty, 8) == 8 {
                    8u8
                } else {
                    4u8
                };
                self.emit_copy(mf, d, pr, pa.v, sz);
                if cfg.apple && !pa.v && (t.ty == T_I8 || t.ty == T_I16) && (rt & SIG_SEXT) == 0 {
                    self.clean[i as usize] = true;
                }
            }
        }
        return true;
    }

    // Pack non-overlapping stores to the hidden return-aggregate slot directly into
    // ARM64 return registers when `has_ret_stores` was false due to sub-word GP stores
    // within an 8B return part (e.g. `pass_through_small`, `mixed_make`), deleting the
    // dead `AI_STORE`s and reclaiming the unused stack slot once all returns succeed.
    const fn sp_slot_overlaps(mf: &m::MirFn, ins: m::MInst, s_lo: i64, s_hi: i64) bool {
        if ins.op == m::AI_MEMSET {
            if ins.base == m::MEM_SP_SLOT {
                let m0 = ((mf.imm_pool[ins.imm_idx as usize] as u32) as i32) as i64;
                let m1 = m0 + ins.disp as i64;
                return m0 < s_hi && s_lo < m1;
            }
            return false;
        }
        if ins.op == m::AI_MEM_COPY_SLOTS {
            let packed = mf.imm_pool[ins.imm_idx as usize] as u64;
            let len = ins.disp as i64;
            if ins.base == m::MEM_SP_SLOT {
                let m0 = ((packed as u32) as i32) as i64;
                if m0 < s_hi && s_lo < m0 + len {
                    return true;
                }
            }
            if ins.src0 == m::MEM_SP_SLOT {
                let m0 = (((packed >> 32) as u32) as i32) as i64;
                if m0 < s_hi && s_lo < m0 + len {
                    return true;
                }
            }
            return false;
        }
        if ins.op == m::AI_STP || ins.op == m::AI_LDP {
            if ins.base == m::MEM_SP_SLOT {
                let msz = ins.sz as i64 * 2;
                return ins.disp as i64 < s_hi && s_lo < ins.disp as i64 + msz;
            }
            return false;
        }
        if ins.op == m::AI_ADROFF {
            if ins.base == m::MEM_SP_SLOT {
                return ins.disp as i64 >= s_lo && ins.disp as i64 < s_hi;
            }
            return false;
        }
        if ins.base == m::MEM_SP_SLOT {
            let msz = if ins.sz > 0 {
                ins.sz as i64
            } else {
                64i64
            };
            return ins.disp as i64 < s_hi && s_lo < ins.disp as i64 + msz;
        }
        return ins.src0 == m::MEM_SP_SLOT || ins.src1 == m::MEM_SP_SLOT || ins.src2 == m::MEM_SP_SLOT || ins.idx == m::MEM_SP_SLOT;
    }

    const fn uses_vreg(ins: m::MInst, r: u32) bool {
        if r == m::NO_REG {
            return false;
        }
        return ins.base == r || ins.src0 == r || ins.src1 == r || ins.src2 == r || ins.idx == r;
    }

    fn try_pack_ret_block(
        self: &mut Self,
        cr: &mut place::Core,
        mf: &mut m::MirFn,
        i: u32,
        rl: ab::ALoc,
        rt: u32,
        np: u32,
        rmask: &mut u64,
    ) bool {
        let b = cr.b();
        if rl.n == 0 || rl.n > 4 {
            return false;
        }
        let e0 = b.blocks[0].param_start;
        let rx = self.ni + e0 + np;
        let off = self.vslot[rx as usize];
        if off < 0 {
            return false;
        }
        let (agg_sz, _) = ab::size_align(b, rt, cr.ptr);
        if agg_sz == 0 || agg_sz > 32 {
            return false;
        }
        let pv = VPARAM | e0 + np;
        let rx_vreg = self.vmap[rx as usize];
        // Verify `pv` is write-only and only written inside `O_RET`-terminated blocks.
        let mut us = Vector::<Value>::new();
        let mut last_ret_inst = NONE;
        for q in 0..cr.lv.order.len() {
            let bk = b.blocks[cr.lv.order[q] as usize];
            if bk.len == 0 {
                continue;
            }
            let end = bk.start + bk.len - 1;
            let ends_ret = b.insts[end as usize].op == O_RET;
            if ends_ret {
                last_ret_inst = end;
            }
            for j in bk.start..end + 1 {
                let u = b.insts[j as usize];
                if u.op == O_STORE && u.a == pv && u.b != pv && (u.aux & MEM_VOLATILE) == 0 {
                    if !ends_ret {
                        return false;
                    }
                    continue;
                }
                if j == end && u.op == O_RET {
                    continue;
                }
                us.truncate(0);
                lv::each_use(b, u, &mut us);
                for ui in 0..us.len() {
                    if cr.lv.seen(us[ui]) == pv {
                        return false;
                    }
                }
            }
        }
        // Scan current MIR block's emitted instructions since the last call/asm/mem block op.
        let s_lo = off as i64;
        let s_hi = s_lo + agg_sz as i64;
        let blk_lo = mf.blocks[self.cur_mblk as usize].lo as usize;
        let blk_hi = mf.insts.len();
        let mut scan_lo = blk_hi;
        while scan_lo > blk_lo {
            let pins = mf.insts[scan_lo - 1];
            let pop = pins.op;
            if pop == m::AI_CALL || pop == m::AI_TAILCALL || pop == m::AI_ASM || pop == m::AI_MEMCPY || pop == m::AI_MEM_COPY_SLOTS || pop == m::AI_INTRIN || pop == m::AI_ATOMIC {
                break;
            }
            if pop == m::AI_MEMSET {
                let packed = mf.imm_pool[pins.imm_idx as usize] as u64;
                let m0 = ((packed as u32) as i32) as i64;
                let m1 = m0 + pins.disp as i64;
                if !(pins.base == m::MEM_SP_SLOT && packed >> 32 == 0 && m0 >= s_lo && m1 <= s_hi) {
                    break;
                }
            }
            scan_lo -= 1;
        }
        for mi in blk_lo..scan_lo {
            let ins = mf.insts[mi];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::AI_ADROFF && ins.base == m::MEM_SP_SLOT && ins.disp == off && ins.dst == rx_vreg {
                continue;
            }
            if Self::uses_vreg(ins, rx_vreg) || Self::sp_slot_overlaps(mf, ins, s_lo, s_hi) {
                return false;
            }
        }
        let mut st_idx = Vector::<usize>::new();
        let mut z_idx = Vector::<usize>::new();
        for mi in scan_lo..blk_hi {
            let ins = mf.insts[mi];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::AI_ADROFF && ins.base == m::MEM_SP_SLOT && ins.disp == off && ins.dst == rx_vreg {
                continue;
            }
            if Self::uses_vreg(ins, rx_vreg) {
                return false;
            }
            if !Self::sp_slot_overlaps(mf, ins, s_lo, s_hi) {
                continue;
            }
            if ins.op == m::AI_MEMSET {
                let packed = mf.imm_pool[ins.imm_idx as usize] as u64;
                let m0 = ((packed as u32) as i32) as i64;
                let m1 = m0 + ins.disp as i64;
                if ins.base == m::MEM_SP_SLOT && packed >> 32 == 0 && m0 >= s_lo && m1 <= s_hi && st_idx.len() == 0 {
                    z_idx.push(mi);
                    continue;
                }
                return false;
            }
            let m0 = ins.disp as i64;
            let m1 = m0 + ins.sz as i64;
            if ins.op != m::AI_STORE || ins.base != m::MEM_SP_SLOT || (ins.fl & m::AIF_VOLATILE) != 0 || m0 < s_lo || m1 > s_hi || ins.sz != 1 && ins.sz != 2 && ins.sz != 4 && ins.sz != 8 {
                return false;
            }
            st_idx.push(mi);
        }
        // Validate every part `q` has non-overlapping, class-compatible stores cleanly contained in it.
        for q in 0..rl.n as u32 {
            let pa = cr.self_lay.parts[(rl.p0 + q) as usize];
            let plo = s_lo + pa.off as i64;
            let phi = plo + pa.size as i64;
            let mut bmask: u8 = 0;
            let mut cnt: u32 = 0;
            for si in 0..st_idx.len() {
                let ins = mf.insts[st_idx[si]];
                let m0 = ins.disp as i64;
                let m1 = m0 + ins.sz as i64;
                if m1 <= plo || m0 >= phi {
                    continue;
                }
                if m0 < plo || m1 > phi {
                    return false;
                }
                let is_fp_st = (ins.fl & m::AIF_FP) != 0;
                if pa.v {
                    if !is_fp_st || m0 != plo || ins.sz != pa.size || cnt != 0 {
                        return false;
                    }
                } else if is_fp_st {
                    if m0 != plo || ins.sz != pa.size || cnt != 0 {
                        return false;
                    }
                } else {
                    let rel = (m0 - plo) as u32;
                    let bm = ((1u32 << ins.sz as u32) - 1 << rel) as u8;
                    if (bmask & bm) != 0 {
                        return false;
                    }
                    bmask |= bm;
                }
                cnt += 1;
            }
        }
        // All parts validated! Mark the stores dead, pack every part into a fresh vreg first
        // (so no physical return-register write can clobber an unread physical `src0` of a
        // later part), then move the packed vregs into physical return registers.
        for si in 0..st_idx.len() {
            mf.insts.index_mut(st_idx[si]).fl |= m::AIF_DEAD;
        }
        for zi in 0..z_idx.len() {
            mf.insts.index_mut(z_idx[zi]).fl |= m::AIF_DEAD;
        }
        let mut p_vreg: [u32; 4] = [m::NO_REG; 4];
        let mut p_pr: [u32; 4] = [0; 4];
        let mut p_fp: [bool; 4] = [false; 4];
        let mut p_sz: [u8; 4] = [0; 4];
        for q in 0..rl.n as u32 {
            let pa = cr.self_lay.parts[(rl.p0 + q) as usize];
            let pr = if pa.v {
                m::FP_BASE + pa.reg as u32
            } else {
                pa.reg as u32
            };
            p_pr[q as usize] = pr;
            p_fp[q as usize] = pa.v;
            p_sz[q as usize] = if pa.v {
                pa.size
            } else if pa.size == 8 {
                8u8
            } else {
                4u8
            };
            let plo = s_lo + pa.off as i64;
            let phi = plo + pa.size as i64;
            let mut cnt: u32 = 0;
            let mut first_mi: usize = 0;
            for si in 0..st_idx.len() {
                let ins = mf.insts[st_idx[si]];
                let m0 = ins.disp as i64;
                let m1 = m0 + ins.sz as i64;
                if m0 >= plo && m1 <= phi {
                    if cnt == 0 {
                        first_mi = st_idx[si];
                    }
                    cnt += 1;
                }
            }
            if cnt == 0 {
                let tv = mf.new_vreg(pa.v, p_sz[q as usize]);
                if !pa.v {
                    self.emit_movi(mf, tv, 0, pa.size == 8, false);
                } else {
                    let mut fi = m::minit(m::AI_FMOVI, pa.size);
                    fi.dst = tv;
                    fi.imm_idx = mf.add_imm(0);
                    fi.fl = m::AIF_FP;
                    self.push_ins(mf, fi);
                }
                p_vreg[q as usize] = tv;
                continue;
            }
            let f0 = mf.insts[first_mi];
            if cnt == 1 && f0.disp as i64 == plo {
                let is_fp_st = (f0.fl & m::AIF_FP) != 0;
                let tv = mf.new_vreg(pa.v, p_sz[q as usize]);
                if pa.v {
                    self.emit_copy(mf, tv, f0.src0, true, pa.size);
                } else if is_fp_st {
                    self.emit_raw1(
                        mf,
                        a::fmov_gv(f0.sz == 8, false, 0, 0),
                        tv,
                        f0.src0,
                        if f0.sz == 8 {
                            m::AIF_64
                        } else {
                            0u16
                        },
                    );
                } else if f0.src0 == a::ZR {
                    self.emit_movi(mf, tv, 0, pa.size == 8, false);
                } else if f0.sz == 1 && pa.size > 1 {
                    self.emit_raw1(mf, a::uxt(0, 0, 8), tv, f0.src0, 0);
                } else if f0.sz == 2 && pa.size > 2 {
                    self.emit_raw1(mf, a::uxt(0, 0, 16), tv, f0.src0, 0);
                } else if f0.sz == 4 && pa.size == 8 {
                    self.emit_raw1(mf, a::uxt(0, 0, 32), tv, f0.src0, 0);
                } else {
                    self.emit_copy(mf, tv, f0.src0, false, p_sz[q as usize]);
                }
                p_vreg[q as usize] = tv;
                continue;
            }
            // Pack multiple GP sub-word stores (or shifted single store) into a fresh vreg.
            let mut acc = m::NO_REG;
            for si in 0..st_idx.len() {
                let ins = mf.insts[st_idx[si]];
                let m0 = ins.disp as i64;
                let m1 = m0 + ins.sz as i64;
                if m0 < plo || m1 > phi {
                    continue;
                }
                if ins.src0 == a::ZR {
                    continue;
                }
                let rel = (m0 - plo) as u32;
                let z = if ins.sz == 1 {
                    let tv = mf.new_vreg(false, 8);
                    self.emit_raw1(mf, a::uxt(0, 0, 8), tv, ins.src0, 0);
                    tv
                } else if ins.sz == 2 {
                    let tv = mf.new_vreg(false, 8);
                    self.emit_raw1(mf, a::uxt(0, 0, 16), tv, ins.src0, 0);
                    tv
                } else if ins.sz == 4 {
                    let tv = mf.new_vreg(false, 8);
                    self.emit_raw1(mf, a::uxt(0, 0, 32), tv, ins.src0, 0);
                    tv
                } else {
                    ins.src0
                };
                if acc == m::NO_REG {
                    if rel == 0 {
                        acc = z;
                    } else {
                        let tv = mf.new_vreg(false, 8);
                        self.emit_raw1(mf, a::lsl_imm(true, 0, 0, 8 * rel), tv, z, m::AIF_64);
                        acc = tv;
                    }
                } else {
                    let nv = mf.new_vreg(false, 8);
                    self.emit_raw2(mf, a::logic_reg(true, 1, false, 0, 0, 0, 0, 8 * rel), nv, acc, z, m::AIF_64);
                    acc = nv;
                }
            }
            if acc == m::NO_REG {
                let tv = mf.new_vreg(false, p_sz[q as usize]);
                self.emit_movi(mf, tv, 0, pa.size == 8, false);
                p_vreg[q as usize] = tv;
            } else {
                p_vreg[q as usize] = acc;
            }
        }
        for q in 0..rl.n as u32 {
            self.emit_copy(mf, p_pr[q as usize], p_vreg[q as usize], p_fp[q as usize], p_sz[q as usize]);
            *rmask |= bit(p_pr[q as usize]);
        }
        // On the final `O_RET`, reclaim the unused return-aggregate stack slot when no live access remains.
        if i == last_ret_inst {
            let mut any_live = false;
            let mut adroff_mi: usize = NONE as usize;
            for mi in 0..mf.insts.len() {
                let ins = mf.insts[mi];
                if (ins.fl & m::AIF_DEAD) != 0 {
                    continue;
                }
                if ins.op == m::AI_ADROFF && ins.base == m::MEM_SP_SLOT && ins.disp == off && ins.dst == rx_vreg {
                    adroff_mi = mi;
                    continue;
                }
                if Self::uses_vreg(ins, rx_vreg) || Self::sp_slot_overlaps(mf, ins, s_lo, s_hi) {
                    any_live = true;
                    break;
                }
            }
            if !any_live {
                if adroff_mi != NONE as usize {
                    mf.insts.index_mut(adroff_mi).fl |= m::AIF_DEAD;
                }
                let alloc_sz = agg_sz.max(8);
                if off as u32 >= cr.spill_base && off as u32 + alloc_sz == cr.spill_base + cr.spill_top {
                    cr.spill_top = off as u32 - cr.spill_base;
                }
            }
        }
        return true;
    }

    pub(module) fn lower_ret(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) {
        if i == self.tail_ret {
            return;
        }
        let b = cr.b();
        let rl = cr.self_lay.ret;
        let rt = b.pool[b.sig as usize + 2];
        let np = b.pool[b.sig as usize];
        let mut rmask: u64 = 0;

        if rl.kind == ab::L_REG {
            if (rt & AGG) != 0 {
                if self.has_ret_stores {
                    for q in 0..rl.n as u32 {
                        let rv = self.ret_part_vreg[q as usize];
                        if rv != m::NO_REG {
                            let pa = cr.self_lay.parts[(rl.p0 + q) as usize];
                            let pr = if pa.v {
                                m::FP_BASE + pa.reg as u32
                            } else {
                                pa.reg as u32
                            };
                            let sz: u8 = if pa.v {
                                pa.size
                            } else if pa.size == 8 {
                                8u8
                            } else {
                                4u8
                            };
                            self.emit_copy(mf, pr, rv, pa.v, sz);
                            rmask |= bit(pr);
                        }
                    }
                } else if !self.try_pack_ret_block(cr, mf, i, rl, rt, np, &mut rmask) {
                    let rx = self.ni + b.blocks[0].param_start + np;
                    let off = self.vslot[rx as usize];
                    for q in 0..rl.n as u32 {
                        let pa = cr.self_lay.parts[(rl.p0 + q) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        self.emit_load_part(mf, pr, m::MEM_SP_SLOT, off + pa.off as i32, pa);
                        rmask |= bit(pr);
                    }
                }
            } else if t.a != VNONE {
                let ty = cr.vt(t.a);
                if ty == T_I128 {
                    let (vlo, vhi) = self.val_i128(cr, mf, t.a);
                    let pa0 = cr.self_lay.parts[rl.p0 as usize];
                    let pa1 = cr.self_lay.parts[rl.p0 as usize + 1];
                    self.emit_copy(mf, pa0.reg, vlo, false, 8);
                    self.emit_copy(mf, pa1.reg, vhi, false, 8);
                    rmask |= bit(pa0.reg) | bit(pa1.reg);
                } else if is_mem_ty(ty) {
                    let soff = self.vslot[self.vx(t.a) as usize];
                    for q in 0..rl.n as u32 {
                        let pa = cr.self_lay.parts[(rl.p0 + q) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        self.emit_load_part(mf, pr, m::MEM_SP_SLOT, soff + pa.off as i32, pa);
                        rmask |= bit(pr);
                    }
                } else if is_vec(ty) && (rl.n > 1 || !cr.self_lay.parts[rl.p0 as usize].v) {
                    let nb = type_bytes(ty, 8);
                    let off = cr.slot_alloc(nb, 16) as i32;
                    let vr = self.val_reg(cr, cfg, mf, t.a);
                    self.emit_store(mf, vr, m::MEM_SP_SLOT, off, nb as u8, true, 0);
                    for q in 0..rl.n as u32 {
                        let pa = cr.self_lay.parts[(rl.p0 + q) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        self.emit_load_part(mf, pr, m::MEM_SP_SLOT, off + pa.off as i32, pa);
                        rmask |= bit(pr);
                    }
                } else {
                    let pa = cr.self_lay.parts[rl.p0 as usize];
                    let pr = if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg as u32
                    };
                    let vr = if !pa.v && (ty == T_I8 || ty == T_I16) {
                        if (rt & SIG_SEXT) != 0 {
                            self.val_sext(cr, cfg, mf, t.a, ty, false)
                        } else {
                            self.val_zext(cr, cfg, mf, t.a, ty)
                        }
                    } else {
                        self.val_reg(cr, cfg, mf, t.a)
                    };
                    let sz: u8 = if pa.v {
                        if in_vreg(ty) {
                            type_bytes(ty, 8) as u8
                        } else {
                            pa.size
                        }
                    } else if type_bytes(ty, 8) == 8 {
                        8u8
                    } else {
                        4u8
                    };
                    self.emit_copy(mf, pr, vr, pa.v, sz);
                    rmask |= bit(pr);
                }
            }
        } else if rl.kind == ab::L_SRET && (rt & AGG) == 0 && t.a != VNONE {
            let ty = cr.vt(t.a);
            if t.a == self.ret_load {
                // Already written directly into `self.sret_vreg` via `SLOT_RET` alias.
            } else if is_mem_ty(ty) {
                let sx = self.vx(t.a) as usize;
                if self.ref_vreg[sx] != m::NO_REG {
                    self.emit_copy_slots(mf, self.sret_vreg, 0, self.ref_vreg[sx], 0, type_bytes(ty, 8));
                } else {
                    let soff = self.vslot[sx];
                    self.emit_copy_slots(mf, self.sret_vreg, 0, m::MEM_SP_SLOT, soff, type_bytes(ty, 8));
                }
            } else if ty == T_I128 {
                let (vlo, vhi) = self.val_i128(cr, mf, t.a);
                self.emit_store(mf, vlo, self.sret_vreg, 0, 8, false, 0);
                self.emit_store(mf, vhi, self.sret_vreg, 8, 8, false, 0);
            } else {
                let vr = self.val_reg(cr, cfg, mf, t.a);
                self.emit_store(mf, vr, self.sret_vreg, 0, type_bytes(ty, 8) as u8, is_fp_ty(ty), 0);
            }
        }

        mf.ret_mask |= rmask;
        let mut ret_ins = m::minit(m::AI_RET, 8);
        ret_ins.imm_idx = mf.add_imm(rmask as i64);
        self.push_ins(mf, ret_ins);
        mf.blocks.index_mut(self.cur_mblk as usize).succ0 = m::NONE_BLK;
        mf.blocks.index_mut(self.cur_mblk as usize).succ1 = m::NONE_BLK;
    }

    pub(module) fn lower_panic(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, t: Inst) {
        let b = cr.b();
        let p = cr.p();
        let msg = p.spell(p.msgs[b.msgs[t.a as usize] as usize]);
        mf.has_call = true;
        if t.b == VNONE {
            let th = self.make_panic_thunk(cr, cfg, msg);
            let ci = mf.calls.len() as u32;
            mf.calls.push(
                m::MirCall {
                    lir_sym: NONE,
                    obj_sym: th,
                    arg_mask: 0,
                    ret_mask: 0,
                    clob_mask: self.default_call_clob(cfg),
                    is_indirect: false,
                    is_noret: true,
                    is_term_noret: true,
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
        } else {
            // SIMD lane panic: `x0 = ctz64(mask)`, `x1 = msg`, call `__sc_lane_panic`.
            let rm = self.val_reg(cr, cfg, mf, t.b);
            let rev = mf.new_vreg(false, 8);
            let lane = mf.new_vreg(false, 8);
            self.emit_raw1(mf, a::dp1(true, a::DP1_RBIT, 0, 0), rev, rm, m::AIF_64);
            self.emit_raw1(mf, a::dp1(true, a::DP1_CLZ, 0, 0), lane, rev, m::AIF_64);
            self.emit_copy(mf, 0, lane, false, 8);
            let msg_os = cr.cstr(msg);
            let sidx = mf.add_sym(NONE, msg_os, 0);
            let mut sa = m::minit(m::AI_SYMADDR, 8);
            sa.dst = 1;
            sa.sub = m::SYM_RODATA;
            sa.disp = sidx as i32;
            sa.fl = m::AIF_64;
            self.push_ins(mf, sa);
            let ps = cr.obj().sym("__sc_lane_panic");
            let ci = mf.calls.len() as u32;
            mf.calls.push(
                m::MirCall {
                    lir_sym: NONE,
                    obj_sym: ps,
                    arg_mask: 0x3u64,
                    ret_mask: 0,
                    clob_mask: self.default_call_clob(cfg),
                    is_indirect: false,
                    is_noret: true,
                    is_term_noret: true,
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
        }
        mf.blocks.index_mut(self.cur_mblk as usize).succ0 = m::NONE_BLK;
        mf.blocks.index_mut(self.cur_mblk as usize).succ1 = m::NONE_BLK;
    }

    // Inline assembly (`O_ASM`):
    // Fast virtual-register path when `<= 2` outputs and `<= 4` inputs and no named physical reg constraints:
    // binds operands directly to virtual registers on `AI_ASM` so `greedy_ra` allocates straight into `x0..x28`
    // and `v0..v31` (critical for NEON `pmull`/`crc32` loops). Falls back cleanly to physical regs otherwise.
    pub(module) fn lower_asm(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) bool {
        let b = cr.b();
        let p = cr.p();
        let r = t.c;
        let no = asm_nout(b, r);
        let n = no + asm_nin(b, r);
        let mut clob: u64 = 0;
        for k in 0..asm_nclob(b, r) {
            let creg = a64_clobber_reg(p.spell(p.msgs[b.msgs[asm_clob(b, r, k) as usize] as usize]));
            if creg != NONE {
                clob |= bit(creg);
            }
        }
        let mut cls = Vector::<u8>::with_capacity(n as usize);
        let mut reg = Vector::<u32>::with_capacity(n as usize);
        let mut tys = Vector::<u8>::with_capacity(n as usize);
        let mut imm = Vector::<i64>::with_capacity(n as usize);
        let mut plus = Vector::<bool>::with_capacity(n as usize);
        let mut ties = Vector::<u32>::with_capacity(n as usize);
        let mut early = Vector::<bool>::with_capacity(n as usize);
        let mut any_named = false;
        let mut n_out_reg: u32 = 0;
        let mut n_in_reg: u32 = 0;

        for k in 0..n {
            let con_id = if k < no {
                asm_out_con(b, r, k)
            } else {
                asm_in_con(b, r, k - no)
            };
            let con = p.spell(p.msgs[b.msgs[con_id as usize] as usize]);
            let v = b.pool[(t.a + k) as usize];
            let ty = if k < no {
                asm_out_ty(b, r, k)
            } else {
                b.type_of(v)
            };
            let mut c: u8 = 0xFF;
            let mut rg: u32 = NONE;
            let mut pl = false;
            let mut ec = false;
            let mut tie: u32 = NONE;
            for j in 0..con.len() {
                let ch = con.byte_at(j);
                if ch == b'+' {
                    pl = true;
                } else if ch == b'&' {
                    ec = true;
                } else if ch == b'r' || ch == b'g' {
                    c = gc::AK_GP;
                } else if ch == b'w' || ch == b'x' || ch == b'v' {
                    c = gc::AK_FP;
                } else if ch == b'm' || ch == b'Q' || ch == b'o' {
                    c = gc::AK_MEM;
                } else if ch == b'i' || ch == b'n' || ch == b'I' || ch == b'K' || ch == b'L' {
                    c = gc::AK_IMM;
                } else if ch >= b'0' && ch <= b'9' && k >= no {
                    tie = ch - b'0';
                }
            }
            if tie != NONE {
                if tie >= no || cls[tie as usize] == gc::AK_MEM {
                    return cr.refuse("an asm input matches no register output");
                }
                c = cls[tie as usize];
                rg = reg[tie as usize];
            }
            if c == 0xFF {
                return cr.refuse("an asm constraint this generator does not take");
            }
            if c == gc::AK_FP && !is_fp_ty(ty) || k < no && c == gc::AK_IMM || c == gc::AK_GP && is_fp_ty(ty) {
                return cr.refuse("an asm operand of the wrong class for its type");
            }
            let mut kv: u64 = 0;
            if c == gc::AK_IMM && !lv::const_of(b, v, &mut kv) {
                return cr.refuse("an asm immediate operand of no constant value");
            }
            if rg != NONE {
                any_named = true;
            }
            if c != gc::AK_IMM {
                if k < no && c != gc::AK_MEM {
                    n_out_reg += 1;
                    if pl {
                        n_in_reg += 1;
                    }
                } else if k < no && c == gc::AK_MEM {
                    n_in_reg += 1;
                } else if tie == NONE {
                    n_in_reg += 1;
                }
            }
            cls.push(c);
            reg.push(rg);
            tys.push(ty);
            imm.push(kv as i64);
            plus.push(pl);
            ties.push(tie);
            early.push(ec);
        }

        // Check if we can use the direct virtual-register fast path (no tied multi-out ambiguity, <=2 out, <=4 in).
        let mut n_tied: u32 = 0;
        let mut tied_ok = true;
        for k in 0..n as usize {
            if plus[k] || ties[k] != NONE {
                n_tied += 1;
                if n_tied > 1 || ties[k] != NONE && ties[k] != 0 || plus[k] && k != 0 {
                    tied_ok = false;
                }
            }
        }
        let use_vreg = !any_named && tied_ok && n_out_reg <= 2 && n_in_reg <= 4 && clob == 0;

        let tpl = p.spell(p.msgs[b.msgs[asm_template(b, r) as usize] as usize]);
        let text_off = mf.asm_text.len() as u32;
        mf.asm_text.push_str(tpl);
        let op_off = mf.asm_ops.len() as u32;

        if use_vreg {
            let mut ins = m::minit(m::AI_ASM, 8);
            ins.fl = m::AIF_VOLATILE;
            let mut out_vregs = Vector::<u32>::new();
            fill(&mut out_vregs, no as usize, m::NO_REG);
            let mut w_idx: u32 = 0;
            let mut r_idx: u32 = 0;
            let mut any_ec = false;

            // Pre-allocate output vregs & prepare tied input if any.
            let mut tied_in_v = m::NO_REG;
            for k in 0..n as usize {
                if ties[k] == 0 {
                    tied_in_v = self.val_reg(cr, cfg, mf, b.pool[(t.a + k as u32) as usize]);
                }
            }
            if no > 0 && plus[0] && cls[0] != gc::AK_MEM {
                let pv = self.val_reg(cr, cfg, mf, b.pool[t.a as usize]);
                tied_in_v = mf.new_vreg(
                    cls[0] == gc::AK_FP,
                    if in_vreg(tys[0]) {
                        type_bytes(tys[0], 8) as u8
                    } else {
                        8u8
                    },
                );
                self.emit_load(mf, tied_in_v, pv, 0, type_bytes(tys[0], 8) as u8, cls[0] == gc::AK_FP, false, 0);
            }

            // Build `asm_ops` in LIR operand order `0..n`.
            let mut op_v = Vector::<u32>::new();
            fill(&mut op_v, n as usize, m::NO_REG);
            for k in 0..no as usize {
                let c = cls[k];
                if c == gc::AK_MEM {
                    let pv = self.val_reg(cr, cfg, mf, b.pool[(t.a + k as u32) as usize]);
                    op_v[k] = pv;
                    if r_idx == 0 {
                        ins.src0 = pv;
                    } else if r_idx == 1 {
                        ins.src1 = pv;
                    } else if r_idx == 2 {
                        ins.src2 = pv;
                    } else {
                        ins.base = pv;
                    }
                    r_idx += 1;
                    mf.asm_ops.push(
                        m::MirAsmOp { kind: 4, cls: c, reg: pv, ty: tys[k], mod_ch: 0, early_clob: false, imm: 0 },
                    );
                } else {
                    let is_fp = c == gc::AK_FP;
                    let vsz: u8 = if in_vreg(tys[k]) {
                        type_bytes(tys[k], 8) as u8
                    } else {
                        8u8
                    };
                    let dv = mf.new_vreg(is_fp, vsz);
                    out_vregs[k] = dv;
                    op_v[k] = dv;
                    if early[k] {
                        any_ec = true;
                    }
                    let is_inout = k == 0 && tied_in_v != m::NO_REG;
                    if w_idx == 0 {
                        ins.dst = dv;
                    } else {
                        ins.dst2 = dv;
                    }
                    w_idx += 1;
                    if is_inout {
                        ins.src0 = tied_in_v;
                        ins.fl |= m::AIF_TIED;
                        r_idx += 1;
                    }
                    mf.asm_ops.push(
                        m::MirAsmOp {
                            kind: if is_inout {
                                2u8
                            } else {
                                1u8
                            },
                            cls: c,
                            reg: dv,
                            ty: tys[k],
                            mod_ch: 0,
                            early_clob: early[k],
                            imm: 0,
                        },
                    );
                }
            }
            for k in no as usize..n as usize {
                let c = cls[k];
                let v = b.pool[(t.a + k as u32) as usize];
                if c == gc::AK_IMM {
                    mf.asm_ops.push(
                        m::MirAsmOp {
                            kind: 3,
                            cls: c,
                            reg: m::NO_REG,
                            ty: tys[k],
                            mod_ch: 0,
                            early_clob: false,
                            imm: imm[k],
                        },
                    );
                } else if ties[k] != NONE {
                    // Shares output 0's register (`apply_ra` already rewrites kind==2 output 0, mark as fixed/copy? Wait: emit_asm needs `reg`!).
                    // Mark kind=0? No, emit_asm reads `ao.reg` for each operand! Let's bind it to `ins.dst` via a post-loop check OR just keep tied input's `reg` equal to output 0?
                    // Better: in `apply_ra`, `ao.kind == 5` (tied-to-out0) copies `ins.dst`! Even simpler: push `kind: 0` with `reg: out_vregs[0]`? No, `apply_ra` would consume `r_idx`.
                    // Instead, keep tied-input in `use_vreg` only when `ties[k] == NONE` (plus `+` works cleanly since no extra input operand!).
                    mf.asm_ops.push(
                        m::MirAsmOp {
                            kind: 3,
                            cls: c,
                            reg: m::NO_REG,
                            ty: tys[k],
                            mod_ch: 0,
                            early_clob: false,
                            imm: 0,
                        },
                    );
                } else if c == gc::AK_MEM {
                    let sl = cr.slot_alloc(16, 16) as i32;
                    let sv = self.val_reg(cr, cfg, mf, v);
                    self.emit_store(mf, sv, m::MEM_SP_SLOT, sl, type_bytes(tys[k], 8) as u8, is_fp_ty(tys[k]), 0);
                    let pv = mf.new_vreg(false, 8);
                    self.emit_adroff(mf, pv, m::MEM_SP_SLOT, sl, false);
                    if r_idx == 0 {
                        ins.src0 = pv;
                    } else if r_idx == 1 {
                        ins.src1 = pv;
                    } else if r_idx == 2 {
                        ins.src2 = pv;
                    } else {
                        ins.base = pv;
                    }
                    r_idx += 1;
                    mf.asm_ops.push(
                        m::MirAsmOp { kind: 4, cls: c, reg: pv, ty: tys[k], mod_ch: 0, early_clob: false, imm: 0 },
                    );
                } else {
                    let sv = self.val_reg(cr, cfg, mf, v);
                    if r_idx == 0 {
                        ins.src0 = sv;
                    } else if r_idx == 1 {
                        ins.src1 = sv;
                    } else if r_idx == 2 {
                        ins.src2 = sv;
                    } else {
                        ins.base = sv;
                    }
                    r_idx += 1;
                    mf.asm_ops.push(
                        m::MirAsmOp { kind: 0, cls: c, reg: sv, ty: tys[k], mod_ch: 0, early_clob: false, imm: 0 },
                    );
                }
            }
            // Wait: if `ties[k] != NONE` was present, fall through to physical path below instead!
            let mut has_tie = false;
            for k in no as usize..n as usize {
                if ties[k] != NONE {
                    has_tie = true;
                }
            }
            if !has_tie {
                if any_ec {
                    ins.fl |= m::AIF_EARLY_CLOB;
                }
                let ai = mf.asms.len() as u32;
                mf.asms.push(
                    m::MirAsm {
                        inst_id: i,
                        nout: no,
                        text_off: text_off,
                        text_len: tpl.len() as u32,
                        op_off: op_off,
                        op_len: n,
                        clob_mask: clob,
                        volatile: true,
                        goto_off: 0,
                        goto_len: 0,
                    },
                );
                ins.imm_idx = ai;
                self.push_ins(mf, ins);
                // Store outputs back to their destination addresses (`b.pool[t.a + k]` is pointer to output `k`).
                for k in 0..no as usize {
                    if cls[k] != gc::AK_MEM {
                        let pv = self.val_reg(cr, cfg, mf, b.pool[(t.a + k as u32) as usize]);
                        self.emit_store(mf, out_vregs[k], pv, 0, type_bytes(tys[k], 8) as u8, cls[k] == gc::AK_FP, 0);
                    }
                }
                return true;
            }
            // Roll back `asm_ops` if `has_tie` and use physical-reg allocation below.
            mf.asm_ops.truncate(op_off as usize);
        }

        // General physical-register path (handles tied inputs `"0"`, clobbers, >2 outs, >4 ins).
        let gp_pool: u64 = 0xFFFFu64;
        let fp_pool: u64 = 0x00FFu64 << 32 | 0x3FFFu64 << 48; // v0..v7, v16..v29
        let mut taken: u64 = clob;
        for k in 0..n as usize {
            let c = cls[k];
            if ties[k] != NONE {
                reg[k] = reg[ties[k] as usize];
                continue;
            }
            if c == gc::AK_IMM {
                continue;
            }
            if reg[k] != NONE {
                taken |= bit(reg[k]);
                continue;
            }
            let free = if c == gc::AK_FP {
                fp_pool
            } else {
                gp_pool
            } & ~taken;
            if free == 0 {
                return cr.refuse("an asm with more register operands than the free registers");
            }
            let rg = free.trailing_zeros() as u32;
            taken |= bit(rg);
            reg[k] = rg;
        }
        // Materialize all inputs into their assigned physical regs.
        let mut in_mask: u64 = 0;
        let mut out_mask: u64 = 0;
        for k in 0..n as usize {
            let c = cls[k];
            let v = b.pool[(t.a + k as u32) as usize];
            if k < no as usize {
                if c == gc::AK_MEM {
                    let pv = self.val_reg(cr, cfg, mf, v);
                    self.emit_copy(mf, reg[k], pv, false, 8);
                    in_mask |= bit(reg[k]);
                } else {
                    out_mask |= bit(reg[k]);
                    if plus[k] {
                        let pv = self.val_reg(cr, cfg, mf, v);
                        self.emit_load(mf, reg[k], pv, 0, type_bytes(tys[k], 8) as u8, c == gc::AK_FP, false, 0);
                        in_mask |= bit(reg[k]);
                    }
                }
            } else if c == gc::AK_MEM {
                let sl = cr.slot_alloc(16, 16) as i32;
                let sv = self.val_reg(cr, cfg, mf, v);
                self.emit_store(mf, sv, m::MEM_SP_SLOT, sl, type_bytes(tys[k], 8) as u8, is_fp_ty(tys[k]), 0);
                self.emit_adroff(mf, reg[k], m::MEM_SP_SLOT, sl, false);
                in_mask |= bit(reg[k]);
            } else if c != gc::AK_IMM {
                let sv = self.val_reg(cr, cfg, mf, v);
                let sz: u8 = if c == gc::AK_FP {
                    if in_vreg(tys[k]) {
                        type_bytes(tys[k], 8) as u8
                    } else {
                        type_bytes(tys[k], 8) as u8
                    }
                } else {
                    8u8
                };
                self.emit_copy(mf, reg[k], sv, c == gc::AK_FP, sz);
                in_mask |= bit(reg[k]);
            }
        }
        for k in 0..n as usize {
            let c = cls[k];
            let kd: u8 = if c == gc::AK_IMM {
                3u8
            } else if c == gc::AK_MEM {
                4u8
            } else if k < no as usize {
                if plus[k] {
                    2u8
                } else {
                    1u8
                }
            } else {
                0u8
            };
            mf.asm_ops.push(
                m::MirAsmOp { kind: kd, cls: c, reg: reg[k], ty: tys[k], mod_ch: 0, early_clob: early[k], imm: imm[k] },
            );
        }
        let ai = mf.asms.len() as u32;
        mf.asms.push(
            m::MirAsm {
                inst_id: i,
                nout: no,
                text_off: text_off,
                text_len: tpl.len() as u32,
                op_off: op_off,
                op_len: n,
                clob_mask: clob | in_mask | out_mask,
                volatile: true,
                goto_off: 0,
                goto_len: 0,
            },
        );
        let mut ins = m::minit(m::AI_ASM, 8);
        ins.imm_idx = ai;
        ins.fl = m::AIF_VOLATILE;
        self.push_ins(mf, ins);
        for k in 0..no as usize {
            if cls[k] != gc::AK_MEM {
                let pv = self.val_reg(cr, cfg, mf, b.pool[(t.a + k as u32) as usize]);
                self.emit_store(mf, reg[k], pv, 0, type_bytes(tys[k], 8) as u8, cls[k] == gc::AK_FP, 0);
            }
        }
        return true;
    }

    pub(module) fn lower_sys(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, i: u32, t: Inst) bool {
        let s = t.aux;
        if s == SYS_BARRIER || s == SYS_KEEP {
            let mut ins = m::minit(m::AI_SYS, 8);
            ins.sub = s as u8;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
            return true;
        }
        if s == SYS_SPIN || s == SYS_SFENCE {
            let mut ins = m::minit(m::AI_SYS, 8);
            ins.sub = s as u8;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
            return true;
        }
        if sys_is_prefetch(s) || s == SYS_FPSAVE {
            let ra = self.val_reg(cr, cfg, mf, t.a);
            let mut ins = m::minit(m::AI_SYS, 8);
            ins.sub = s as u8;
            ins.src0 = ra;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
            return true;
        }
        if s == SYS_SVE || s == SYS_CYCLES || s == SYS_SVL || s == SYS_TPIDRRO {
            let d = self.ensure_vreg(mf, i, t.ty);
            let mut ins = m::minit(m::AI_SYS, 8);
            ins.sub = s as u8;
            ins.dst = d;
            ins.fl = m::AIF_VOLATILE | m::AIF_64;
            self.push_ins(mf, ins);
            if s == SYS_SVE {
                self.clean[i as usize] = true;
            }
            return true;
        }
        return cr.refuse("a system operation of another processor");
    }

    pub(module) fn lower_retaddr(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, i: u32) {
        let d = self.ensure_vreg(mf, i, T_PTR);
        let mut ins = m::minit(m::AI_RETADDR, 8);
        ins.dst = d;
        // Entry block before any call can read `x30` directly; otherwise read `[x29, #8]`.
        ins.sub = if self.cur_mblk == 0 && !self.entry_called && cr.lv.npred[0] == 0 {
            0u8
        } else {
            1u8
        };
        ins.fl = m::AIF_64;
        self.push_ins(mf, ins);
    }

    pub(module) fn lower_vastart(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, t: Inst) {
        let ra = self.val_reg(cr, cfg, mf, t.a);
        let mut ins = m::minit(m::AI_VASTART, 8);
        ins.base = ra;
        ins.disp = (16 + (cr.self_lay.named_bytes + 7 & ~7u32)) as i32;
        ins.fl = m::AIF_VOLATILE;
        self.push_ins(mf, ins);
    }

    pub(module) fn lower_vaarg(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        let ra = self.val_reg(cr, cfg, mf, t.a);
        let ty = t.ty;
        let sz = type_bytes(ty, 8);
        let al = type_align(ty, 8);
        let (vr, n, es, _byref) = cc::va_place(cr.b(), ty, 8, cr.vregs);
        let is_hfa = vr && n > 1;
        let needs_slot = ty == T_I128 || is_mem_ty(ty) || is_hfa;
        let ret_slot = if needs_slot {
            if is_mem_ty(ty) {
                self.ensure_slot(cr, i, ty)
            } else {
                cr.slot_alloc(
                    sz,
                    if al < 16 {
                        16
                    } else {
                        al
                    },
                ) as i32
            }
        } else {
            -1i32
        };
        let vi = mf.vaargs.len() as u32;
        mf.vaargs.push(
            m::MirVaArg {
                bytes: sz,
                align: al,
                is_fp: is_fp_ty(ty),
                is_hfa: is_hfa,
                hfa_n: n as u8,
                hfa_sz: es as u8,
                ret_slot: ret_slot,
            },
        );
        let mut ins = m::minit(m::AI_VAARG, sz as u8);
        ins.base = ra;
        ins.imm_idx = vi;
        ins.fl = m::AIF_VOLATILE | if is_fp_ty(ty) {
            m::AIF_FP
        } else {
            0u16
        };
        if ret_slot < 0 {
            ins.dst = self.ensure_vreg(mf, i, ty);
        }
        self.push_ins(mf, ins);
        if ty == T_I128 {
            let (dlo, dhi) = self.ensure_i128(mf, i);
            self.emit_load(mf, dlo, m::MEM_SP_SLOT, ret_slot, 8, false, false, 0);
            self.emit_load(mf, dhi, m::MEM_SP_SLOT, ret_slot + 8, 8, false, false, 0);
        } else if is_hfa && !is_mem_ty(ty) {
            let d = self.ensure_vreg(mf, i, ty);
            self.emit_load(mf, d, m::MEM_SP_SLOT, ret_slot, sz as u8, is_fp_ty(ty), false, 0);
        }
    }
}
