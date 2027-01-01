// ARM64 VMIR inline assembly, system operations, return-address, and varargs lowering.
import target::a64vmir_isel::isel as *;
import target::a64vmir_isel::scalar as *;
import lir::ir as *;
import target::aapcs64 as cc;
import codegen::live as lv;
import codegen::place;
import codegen::place as *;
import codegen::gen_core as gc;
import target::a64vmir as m;

extend Isel {
    // Inline assembly (`O_ASM`):
    // Fast virtual-register path when `<= 2` outputs and `<= 4` inputs and no named physical reg constraints:
    // binds operands directly to virtual registers on `AI_ASM` so `greedy_ra` allocates straight into `x0..x28`
    // and `v0..v31` (critical for NEON `pmull`/`crc32` loops). Falls back cleanly to physical regs otherwise.
    // Register outputs whose backing slot is elided by `place::plan_asm_outs` bind directly to vregs with zero
    // stack-slot stores or reloads.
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
        let mut has_tie = false;
        for k in 0..n as usize {
            if ties[k] != NONE {
                has_tie = true;
            }
            if plus[k] || ties[k] != NONE {
                n_tied += 1;
                if n_tied > 1 || ties[k] != NONE && ties[k] != 0 || plus[k] && k != 0 {
                    tied_ok = false;
                }
            }
        }
        let use_vreg = !any_named && !has_tie && tied_ok && n_out_reg <= 2 && n_in_reg <= 4 && clob == 0;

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

            // Prepare tied input for `+` output 0 (reading directly from `init_v` when elided).
            let mut tied_in_v = m::NO_REG;
            if no > 0 && plus[0] && cls[0] != gc::AK_MEM {
                let (el0, init0, _) = cr.asm_out_info(i, 0);
                if el0 {
                    tied_in_v = self.val_reg(cr, cfg, mf, init0);
                } else {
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
            }

            // Build `asm_ops` in LIR operand order `0..n`.
            for k in 0..no as usize {
                let c = cls[k];
                if c == gc::AK_MEM {
                    let pv = self.val_reg(cr, cfg, mf, b.pool[(t.a + k as u32) as usize]);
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
                    let (el, _, ld_i) = cr.asm_out_info(i, k as u32);
                    let dv = if el && ld_i != NONE {
                        self.ensure_vreg(mf, ld_i, tys[k])
                    } else {
                        mf.new_vreg(is_fp, vsz)
                    };
                    out_vregs[k] = dv;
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
            // Store non-elided outputs back to their destination addresses (`b.pool[t.a + k]`).
            for k in 0..no as usize {
                if cls[k] != gc::AK_MEM {
                    let (el, _, _) = cr.asm_out_info(i, k as u32);
                    if !el {
                        let pv = self.val_reg(cr, cfg, mf, b.pool[(t.a + k as u32) as usize]);
                        self.emit_store(mf, out_vregs[k], pv, 0, type_bytes(tys[k], 8) as u8, cls[k] == gc::AK_FP, 0);
                    }
                }
            }
            return true;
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
                        let (el, init_v, _) = cr.asm_out_info(i, k as u32);
                        if el {
                            let sv = self.val_reg(cr, cfg, mf, init_v);
                            let sz: u8 = if c == gc::AK_FP {
                                type_bytes(tys[k], 8) as u8
                            } else {
                                8u8
                            };
                            self.emit_copy(mf, reg[k], sv, c == gc::AK_FP, sz);
                        } else {
                            let pv = self.val_reg(cr, cfg, mf, v);
                            self.emit_load(mf, reg[k], pv, 0, type_bytes(tys[k], 8) as u8, c == gc::AK_FP, false, 0);
                        }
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
                    type_bytes(tys[k], 8) as u8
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
                let (el, _, ld_i) = cr.asm_out_info(i, k as u32);
                if el {
                    if ld_i != NONE {
                        let d = self.ensure_vreg(mf, ld_i, tys[k]);
                        let sz: u8 = if cls[k] == gc::AK_FP {
                            type_bytes(tys[k], 8) as u8
                        } else {
                            8u8
                        };
                        self.emit_copy(mf, d, reg[k], cls[k] == gc::AK_FP, sz);
                    }
                } else {
                    let pv = self.val_reg(cr, cfg, mf, b.pool[(t.a + k as u32) as usize]);
                    self.emit_store(mf, reg[k], pv, 0, type_bytes(tys[k], 8) as u8, cls[k] == gc::AK_FP, 0);
                }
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
