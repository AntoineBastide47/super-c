// x86-64 MIR register-allocation application, reg/flag masks, spill folding, and post-RA layout.
import lir::ir as *;
import codegen::greedy_ra as gra;
import target::x64 as x;
import target::x64mir as m;
import target::x64mir_simd as xsimd;

const X64_PHYS_MAX: u32 = 48; // 0..15 GP, 16..47 XMM0..XMM31
pub(module) const X64_PHYS_MASK: u64 = 0x0000FFFFFFFFFFFFu64;
pub(module) const DIV_MULX: u8 = 6;
pub(module) const SHIFT_SHRD: u8 = 8;
pub(package) const TAIL_MEM: u32 = 0xFE000000;
pub(package) const TAIL_REG: u32 = 0xFFFFFF00;

const fn is_vreg(r: u32) bool {
    return r >= m::VREG_BASE && r < m::MEM_OUT;
}

pub(module) const fn is_phys(r: u32) bool {
    return r < X64_PHYS_MAX;
}

pub(module) const fn is_gp(r: u32) bool {
    return r < m::FP_BASE;
}

pub(module) const fn is_fp(r: u32) bool {
    return r >= m::FP_BASE && r < X64_PHYS_MAX;
}

// True for any explicit register operand (physical 0..47 or virtual VREG_BASE..MEM_OUT-1),
// excluding `NO_REG` and memory base sentinels (`MEM_OUT..MEM_RSP`).
const fn is_reg_op(r: u32) bool {
    return r < m::MEM_OUT;
}

pub(module) const fn rbit(r: u32) u64 {
    return if r < X64_PHYS_MAX {
        1u64 << r as u64
    } else {
        0u64
    };
}

pub(module) const fn imm_of(mf: &m::MirFn, ins: &m::MInst) i64 {
    if ins.imm_idx != m::NO_REG && ins.imm_idx as usize < mf.imm_pool.len() {
        return mf.imm_pool[ins.imm_idx as usize];
    }
    if ins.op == m::MI_SHIFT_RI && ins.imm_idx != m::NO_REG && ins.imm_idx < 64 && ins.disp == 0 {
        return ins.imm_idx;
    }
    return ins.disp;
}

const fn slot_width(ra_res: &gra::RaResult, slot: u32, fp: bool) u8 {
    if slot as usize < ra_res.slot_size.len() {
        let s = ra_res.slot_size[slot as usize];
        if fp {
            if s == 4 || s == 8 || s == 16 || s == 32 || s == 64 {
                return s;
            }
        } else if s == 1 || s == 2 || s == 4 || s == 8 {
            return s;
        }
    }
    return 8;
}

pub(module) const fn mirror_cc(cc: u8) u8 {
    return switch cc as u32 {
        x::CC_E => x::CC_E as u8,
        x::CC_NE => x::CC_NE as u8,
        x::CC_B => x::CC_A as u8,
        x::CC_AE => x::CC_BE as u8,
        x::CC_BE => x::CC_AE as u8,
        x::CC_A => x::CC_B as u8,
        x::CC_L => x::CC_G as u8,
        x::CC_GE => x::CC_LE as u8,
        x::CC_LE => x::CC_GE as u8,
        x::CC_G => x::CC_L as u8,
        _ => 255u8,
    };
}

pub(module) const fn is_alu_commutative(sub: u8) bool {
    return sub == x::ADD as u8 || sub == x::OR as u8 || sub == x::ADC as u8 || sub == x::AND as u8 || sub == x::XOR as u8;
}

const fn is_fp_commutative(sub: u8) bool {
    return switch sub {
        m::FP_ADD | m::FP_MUL | m::FP_PCMPEQB | m::FP_PMINUB | m::FP_PAND | m::FP_POR | m::FP_PXOR | m::FP_ANDPS | m::FP_ORPS | m::FP_PADDB | m::FP_PADDW | m::FP_PADDD | m::FP_PADDQ | m::FP_PCMPEQW | m::FP_PCMPEQD | m::FP_PMAXUB | m::FP_PMINSW | m::FP_PMAXSW => true,
        _ => false,
    };
}

const TIED_ALWAYS_MASK: u64 = 1u64 << m::MI_ALU_RR | 1u64 << m::MI_ALU_RI | 1u64 << m::MI_ALU_RM | 1u64 << m::MI_UNARY | 1u64 << m::MI_SHIFT_RI | 1u64 << m::MI_SHIFT_CL | 1u64 << m::MI_IMUL_RR | 1u64 << m::MI_IMUL_RM | 1u64 << m::MI_CMOV_RR | 1u64 << m::MI_CMOV_RM | 1u64 << m::MI_FMA;

pub(module) const fn is_tied_op(op: u8, sub: u8) bool {
    if op >= 64 {
        return false;
    }
    if (TIED_ALWAYS_MASK >> op as u64 & 1) != 0 {
        return true;
    }
    if op == m::MI_FP_ALU_RR || op == m::MI_FP_ALU_RM {
        return sub != m::FP_SQRT && sub != m::FP_PSHUFD && sub != m::FP_PSHUFLW && !(sub <= m::FP_DIV || sub == m::FP_NEG || sub == m::FP_ABS || sub == m::FP_ANDPS || sub == m::FP_ANDNPS || sub == m::FP_ORPS);
    }
    if op == m::MI_BIT {
        return sub == m::BIT_BTC_RI;
    }
    if op == m::MI_FP_CVT {
        return sub == m::CVT_SPLAT_FP;
    }
    return op == m::MI_ATOMIC && (sub == m::AT_XCHG || sub == m::AT_XADD);
}

fn emit_spill_store(mf: &m::MirFn, ra_res: &gra::RaResult, e: gra::RaEdit, line_idx: u16, out: &mut Vector<m::MInst>) bool {
    if e.phys >= m::VREG_BASE as u8 || e.slot as usize >= mf.slot_off.len() {
        return false;
    }
    let mut st = m::minit(m::MI_SPILL_ST, slot_width(ra_res, e.slot, e.is_fp));
    st.src0 = e.phys;
    st.disp = e.slot as i32;
    st.fl = if e.is_fp {
        m::MIF_FP
    } else {
        0
    };
    st.line_idx = line_idx;
    out.push(st);
    return true;
}

const fn vreg_copy_sz(mf: &m::MirFn, r: u32) u8 {
    if is_vreg(r) {
        let v = (r - m::VREG_BASE) as usize;
        if v < mf.vreg_vec_sz.len() {
            let vs = mf.vreg_vec_sz[v];
            return if vs >= 32 {
                vs
            } else {
                16u8
            };
        }
    }
    return 0u8;
}

const fn fp_copy_sz_for_inst(mf: &m::MirFn, orig: &m::MInst, op_idx: u8) u8 {
    if op_idx == 5 {
        let s = vreg_copy_sz(mf, orig.src0);
        if s != 0 {
            return s;
        }
        let d = vreg_copy_sz(mf, orig.dst);
        if d != 0 {
            return d;
        }
    } else {
        let mut mx: u8 = 0;
        let ops: [u32; 4] = [orig.src0, orig.src1, orig.base, orig.idx];
        for oi in 0..4usize {
            let s = vreg_copy_sz(mf, ops[oi]);
            if s > mx {
                mx = s;
            }
        }
        if mx != 0 {
            if orig.sz > mx {
                return orig.sz;
            }
            return mx;
        }
    }
    if orig.sz >= 32 {
        return orig.sz;
    }
    if orig.sz > 0 {
        return 16u8;
    }
    if mf.uses_zmm {
        return 64u8;
    }
    if mf.uses_ymm {
        return 32u8;
    }
    return 16u8;
}

fn emit_before_edit(
    mf: &m::MirFn,
    ra_res: &gra::RaResult,
    e: gra::RaEdit,
    orig: &m::MInst,
    line_idx: u16,
    out: &mut Vector<m::MInst>,
) bool {
    if e.kind == gra::EDIT_STORE_BEFORE {
        return emit_spill_store(mf, ra_res, e, line_idx, out);
    }
    if e.kind == gra::EDIT_RELOAD {
        if e.phys >= m::VREG_BASE as u8 || e.slot as usize >= mf.slot_off.len() {
            return false;
        }
        let mut ld = m::minit(m::MI_SPILL_LD, slot_width(ra_res, e.slot, e.is_fp));
        ld.dst = e.phys;
        ld.disp = e.slot as i32;
        ld.fl = if e.is_fp {
            m::MIF_FP
        } else {
            0
        };
        ld.line_idx = line_idx;
        out.push(ld);
        return true;
    }
    if e.kind == gra::EDIT_REMAT {
        if e.phys >= m::VREG_BASE as u8 {
            return false;
        }
        let vid = e.vreg;
        if vid as usize >= mf.vreg_def.len() {
            return false;
        }
        let def_idx = mf.vreg_def[vid as usize];
        if def_idx == m::NO_REG || def_idx as usize >= mf.insts.len() {
            return false;
        }
        let mut rem = mf.insts[def_idx as usize];
        if is_vreg(rem.src0) || is_vreg(rem.src1) || is_vreg(rem.base) || is_vreg(rem.idx) {
            return false;
        }
        rem.dst = e.phys;
        rem.fl &= ~m::MIF_DEAD;
        rem.line_idx = line_idx;
        out.push(rem);
        return true;
    }
    if e.kind == gra::EDIT_COPY {
        if e.phys >= m::VREG_BASE as u8 || e.phys2 >= m::VREG_BASE as u8 {
            return false;
        }
        if e.phys != e.phys2 {
            let csz: u8 = if !e.is_fp {
                8u8
            } else if e.vreg < mf.vreg_vec_sz.len() as u32 {
                let vs = mf.vreg_vec_sz[e.vreg as usize];
                if vs >= 32 {
                    vs
                } else {
                    16u8
                }
            } else {
                fp_copy_sz_for_inst(mf, orig, e.op_idx)
            };
            let mut cp = m::minit(m::MI_COPY, csz);
            cp.dst = e.phys;
            cp.src0 = e.phys2;
            cp.fl = if e.is_fp {
                m::MIF_FP
            } else {
                0
            };
            cp.line_idx = line_idx;
            out.push(cp);
        }
        return true;
    }
    return true;
}

const fn rewrite_fold_mem(ins: &mut m::MInst, fold_op: u8, fold_slot: u32, ra_res: &gra::RaResult) bool {
    let op = ins.op;
    if op == m::MI_COPY {
        if fold_op != 0 {
            return false;
        }
        let fp = (ins.fl & m::MIF_FP) != 0;
        let sw = slot_width(ra_res, fold_slot, fp);
        ins.op = m::MI_SPILL_LD;
        if fp {
            ins.sz = sw;
        } else {
            let cw = if ins.sz <= 4 {
                4u8
            } else {
                8u8
            };
            ins.sz = if cw > sw {
                sw
            } else {
                cw
            };
        }
        ins.src0 = m::NO_REG;
        ins.src1 = m::NO_REG;
        ins.base = m::NO_REG;
        ins.idx = m::NO_REG;
        ins.scale = 0;
        ins.disp = fold_slot as i32;
        ins.fl |= m::MIF_SPILL_FOLDED;
        return true;
    }
    if op == m::MI_ALU_RR {
        if fold_op == 0 {
            if !is_alu_commutative(ins.sub) {
                return false;
            }
            ins.src0 = ins.src1;
            ins.src1 = m::NO_REG;
        } else if fold_op == 1 {
            ins.src1 = m::NO_REG;
        } else {
            return false;
        }
        ins.op = m::MI_ALU_RM;
    } else if op == m::MI_CMP_RR {
        if fold_op != 1 {
            return false;
        }
        ins.src1 = m::NO_REG;
        ins.op = m::MI_CMP_RM;
    } else if op == m::MI_CMP_RI {
        if fold_op != 0 || ins.imm_idx == m::NO_REG {
            return false;
        }
        ins.src0 = m::NO_REG;
        ins.op = m::MI_CMP_RM;
    } else if op == m::MI_TEST_RR {
        if fold_op == 0 {
            ins.src0 = ins.src1;
            ins.src1 = m::NO_REG;
        } else if fold_op == 1 {
            ins.src1 = m::NO_REG;
        } else {
            return false;
        }
        ins.op = m::MI_TEST_RM;
    } else if op == m::MI_TEST_RI {
        if fold_op != 0 || ins.imm_idx == m::NO_REG {
            return false;
        }
        ins.src0 = m::NO_REG;
        ins.op = m::MI_TEST_RM;
    } else if op == m::MI_CMOV_RR {
        if fold_op != 1 {
            return false;
        }
        ins.src1 = m::NO_REG;
        ins.op = m::MI_CMOV_RM;
    } else if op == m::MI_IMUL_RR {
        if fold_op == 0 {
            ins.src0 = ins.src1;
            ins.src1 = m::NO_REG;
        } else if fold_op == 1 {
            ins.src1 = m::NO_REG;
        } else {
            return false;
        }
        ins.op = m::MI_IMUL_RM;
    } else if op == m::MI_MOVSX {
        if fold_op != 0 {
            return false;
        }
        ins.src0 = m::NO_REG;
        ins.op = m::MI_MOVSX_M;
    } else if op == m::MI_MOVZX {
        if fold_op != 0 {
            return false;
        }
        ins.src0 = m::NO_REG;
        ins.op = m::MI_MOVZX_M;
    } else if op == m::MI_FP_ALU_RR {
        if ins.sub > m::FP_SQRT {
            return false;
        }
        if ins.sub == m::FP_SQRT {
            if fold_op != 0 {
                return false;
            }
            ins.src0 = m::NO_REG;
            ins.src1 = m::NO_REG;
        } else if fold_op == 0 {
            if !is_fp_commutative(ins.sub) {
                return false;
            }
            ins.src0 = ins.src1;
            ins.src1 = m::NO_REG;
        } else if fold_op == 1 {
            ins.src1 = m::NO_REG;
        } else {
            return false;
        }
        ins.op = m::MI_FP_ALU_RM;
    } else if op == m::MI_FP_CMP_RR {
        if fold_op != 1 {
            return false;
        }
        ins.src1 = m::NO_REG;
        ins.op = m::MI_FP_CMP_RM;
    } else {
        return false;
    }
    ins.base = m::MEM_SPILL;
    ins.idx = m::NO_REG;
    ins.scale = 0;
    ins.disp = fold_slot as i32;
    ins.fl |= m::MIF_SPILL_FOLDED;
    return true;
}

@noinline
/// Rewrite virtual-register `mf` into physical registers by applying `ra_res` edits; return false on invalid assignment or edit.
/// Preserves instruction order while splicing reloads/remats/stores around each
/// instruction, detects single-def CSR-based LEA rematerializations, and folds
/// eligible spill loads directly into memory operands.
pub(package) fn apply_ra(mf: &mut m::MirFn, ra_res: &gra::RaResult, cfg: &m::MirCfg) bool {
    // Phase 1: copy RA metadata and sort edit stream by instruction index.
    let ninst = mf.insts.len();
    if ra_res.inst_rd.len() != ninst || ra_res.inst_wr.len() != ninst {
        return false;
    }
    mf.spill_bytes = ra_res.spill_bytes;
    mf.used_csr = ra_res.used_csr;
    mf.slot_off.truncate(0);
    mf.slot_off.extend_copy(&ra_res.slot_off);

    let ned = ra_res.edits.len();
    let mut sorted = true;
    for k in 1..ned {
        if ra_res.edits[k].inst < ra_res.edits[k - 1].inst {
            sorted = false;
            break;
        }
    }
    let mut order = Vector::<u64>::new();
    if !sorted {
        order.reserve(ned);
        for k in 0..ned {
            order.push(ra_res.edits[k].inst as u64 << 32 | k as u64);
        }
        order.sort();
    }
    for k in 0..ned {
        if ra_res.edits[k].inst as usize >= ninst {
            return false;
        }
    }

    let nv = mf.nvregs as usize;
    // Phase 2: identify single-def LEA values anchored to an unmodified CSR so
    // reloads can rematerialize the LEA instead of spilling to stack memory.
    let mut remat_lea_p = Vector::<u8>::new();
    let mut remat_lea_disp = Vector::<i32>::new();
    let mut any_remat_lea = false;
    if nv > 0 && ned > 0 && mf.blocks.len() > 0 {
        let mut csr_mask: u32 = 1u32 << x::RBX | 1u32 << x::RBP | 1u32 << x::R12 | 1u32 << x::R13 | 1u32 << 14u32 | 1u32 << 15u32;
        if cfg.win {
            csr_mask |= 1u32 << x::RDI | 1u32 << x::RSI;
        }
        if cfg.fb != x::IN && cfg.fb as u32 < 16 {
            csr_mask &= ~(1u32 << cfg.fb as u32);
        }
        let mut is_del = Vector::<bool>::with_capacity(ninst);
        is_del.resize_default(ninst);
        let mut phys_wcnt: [u32; 16] = [0; 16];
        let mut phys_widx: [u32; 16] = [0; 16];
        let mut vreg_def_cnt = Vector::<u32>::with_capacity(nv);
        let mut vreg_def_inst = Vector::<u32>::with_capacity(nv);
        let mut vreg_store_cnt = Vector::<u32>::with_capacity(nv);
        let mut vreg_store_inst = Vector::<u32>::with_capacity(nv);
        let mut vreg_store_phys = Vector::<u8>::with_capacity(nv);
        vreg_def_cnt.resize_default(nv);
        vreg_def_inst.resize_default(nv);
        vreg_store_cnt.resize_default(nv);
        vreg_store_inst.resize_default(nv);
        vreg_store_phys.resize_default(nv);
        for k in 0..ned {
            let e = ra_res.edits[k];
            if e.kind == gra::EDIT_DEL_COPY {
                is_del[e.inst as usize] = true;
            } else if e.kind == gra::EDIT_STORE && e.vreg as usize < nv {
                vreg_store_cnt[e.vreg as usize] += 1;
                vreg_store_inst[e.vreg as usize] = e.inst;
                vreg_store_phys[e.vreg as usize] = e.phys;
            }
            if (e.kind == gra::EDIT_RELOAD || e.kind == gra::EDIT_REMAT || e.kind == gra::EDIT_COPY) && e.phys < 16 && (csr_mask & 1u32 << e.phys as u32) != 0 {
                phys_wcnt[e.phys as usize] += 2;
            }
        }
        let mut has_asm = false;
        let mut b0_has_pred = false;
        for k in 0..mf.jt_targets.len() {
            if mf.jt_targets[k] == 0 {
                b0_has_pred = true;
                break;
            }
        }
        for b in 0..mf.blocks.len() {
            if mf.blocks[b].succ0 == 0 || mf.blocks[b].succ1 == 0 {
                b0_has_pred = true;
            }
            let blo = mf.blocks[b].lo as usize;
            let bhi = mf.blocks[b].hi as usize;
            if blo > bhi || bhi > ninst {
                continue;
            }
            for i in blo..bhi {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 || is_del[i] {
                    continue;
                }
                if ins.op == m::MI_ASM {
                    has_asm = true;
                    break;
                }
                if is_vreg(ins.dst) {
                    let dv = (ins.dst - m::VREG_BASE) as usize;
                    if dv < nv {
                        vreg_def_cnt[dv] += 1;
                        vreg_def_inst[dv] = i as u32;
                    }
                    let pw = ra_res.inst_wr[i][0];
                    if pw < 16 && (csr_mask & 1u32 << pw as u32) != 0 {
                        phys_wcnt[pw as usize] += 1;
                        phys_widx[pw as usize] = i as u32;
                    }
                } else if ins.dst < 16 && (csr_mask & 1u32 << ins.dst) != 0 {
                    phys_wcnt[ins.dst as usize] += 1;
                    phys_widx[ins.dst as usize] = i as u32;
                }
                if ins.op != m::MI_TAILCALL {
                    let slow = ins.op < 64 && (WRITES_SLOW_MASK >> ins.op as u64 & 1) != 0;
                    if slow {
                        let mut sw = inst_writes_mask_slow(mf, &ins, 0) as u32 & csr_mask;
                        while sw != 0 {
                            let r = sw.trailing_zeros();
                            sw &= sw - 1;
                            phys_wcnt[r] += 2;
                        }
                    }
                }
            }
            if has_asm {
                break;
            }
        }
        if !has_asm && !b0_has_pred {
            let b0_lo = mf.blocks[0].lo;
            let b0_hi = mf.blocks[0].hi;
            let mut const_csr: u32 = 0;
            for p in 0..16usize {
                if (csr_mask & 1u32 << p as u32) != 0 && phys_wcnt[p] == 1 && phys_widx[p] >= b0_lo && phys_widx[p] < b0_hi {
                    const_csr |= 1u32 << p as u32;
                }
            }
            if const_csr != 0 {
                remat_lea_p.reserve(nv);
                remat_lea_disp.reserve(nv);
                for _ in 0..nv {
                    remat_lea_p.push(0xFF);
                    remat_lea_disp.push(0);
                }
                let mut v_bad = Vector::<bool>::with_capacity(nv);
                v_bad.resize_default(nv);
                for v in 0..nv {
                    if vreg_def_cnt[v] != 1 || vreg_store_cnt[v] != 1 {
                        continue;
                    }
                    let di = vreg_store_inst[v];
                    if di != vreg_def_inst[v] || di as usize >= ninst || is_del[di as usize] {
                        continue;
                    }
                    let d = mf.insts[di as usize];
                    if (d.fl & m::MIF_DEAD) == 0 && d.op == m::MI_LEA && d.sz == 8 && d.idx == m::NO_REG && is_reg_op(
                        d.base,
                    ) && ra_res.inst_wr[di as usize][0] == vreg_store_phys[v] {
                        let pb = if d.base < 16 {
                            d.base as u8
                        } else {
                            ra_res.inst_rd[di as usize][0]
                        };
                        if pb < 16 && (const_csr & 1u32 << pb as u32) != 0 {
                            let bdi = phys_widx[pb as usize];
                            if di < b0_lo || di >= b0_hi || di > bdi {
                                remat_lea_p[v] = pb;
                                remat_lea_disp[v] = d.disp;
                                any_remat_lea = true;
                            }
                        }
                    }
                }
                if any_remat_lea {
                    for k in 0..ned {
                        let e = ra_res.edits[k];
                        let vid = e.vreg as usize;
                        if vid >= nv || remat_lea_p[vid] == 0xFF {
                            continue;
                        }
                        if e.kind == gra::EDIT_STORE_BEFORE || e.kind == gra::EDIT_COPY || e.is_fp {
                            v_bad[vid] = true;
                        } else if e.kind == gra::EDIT_FOLD_MEM {
                            let fi = e.inst as usize;
                            let mut fold_ok = false;
                            if fi < ninst && e.op_idx == 0 {
                                let fins = mf.insts[fi];
                                if fins.op == m::MI_COPY && fins.sz == 8 && (fins.fl & m::MIF_FP) == 0 && is_reg_op(
                                    fins.dst,
                                ) && (fins.dst < 16 || fins.dst >= m::VREG_BASE as u8 && ra_res.inst_wr[fi][0] < 16) {
                                    fold_ok = true;
                                }
                            }
                            if !fold_ok {
                                v_bad[vid] = true;
                            } else if e.inst >= b0_lo && e.inst < b0_hi {
                                let pb = remat_lea_p[vid] as usize;
                                if e.inst <= phys_widx[pb] {
                                    v_bad[vid] = true;
                                }
                            }
                        } else if e.kind == gra::EDIT_RELOAD && e.inst >= b0_lo && e.inst < b0_hi {
                            let pb = remat_lea_p[vid] as usize;
                            if e.inst <= phys_widx[pb] {
                                v_bad[vid] = true;
                            }
                        }
                    }
                    any_remat_lea = false;
                    for v in 0..nv {
                        if v_bad[v] {
                            remat_lea_p[v] = 0xFF;
                        } else if remat_lea_p[v] != 0xFF {
                            any_remat_lea = true;
                        }
                    }
                }
            }
        }
    }

    let mut new_insts = Vector::<m::MInst>::with_capacity(ninst + ned);
    let mut ep: usize = 0;

    for b in 0..mf.blocks.len() {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        if lo > hi || hi > ninst {
            return false;
        }
        // Phase 3: rebuild `mf.insts` per block by emitting pre-instruction edits,
        // rewriting operands (folding spills where legal), and emitting post-edits.
        let new_lo = new_insts.len() as u32;
        for i in lo..hi {
            let e_lo = ep;
            while ep < ned {
                let ei = if sorted {
                    ep
                } else {
                    (order[ep] & 0xFFFFFFFF) as usize
                };
                if ra_res.edits[ei].inst as usize != i {
                    break;
                }
                ep += 1;
            }
            let e_hi = ep;

            let mut ins = mf.insts[i];
            let line_idx = ins.line_idx;

            // `EDIT_STORE_BEFORE` must precede reload/remat/copy edits so evicted values save before registers overwrite.
            for k in e_lo..e_hi {
                let ei = if sorted {
                    k
                } else {
                    (order[k] & 0xFFFFFFFF) as usize
                };
                let e = ra_res.edits[ei];
                if e.kind == gra::EDIT_STORE_BEFORE {
                    if !emit_before_edit(mf, ra_res, e, &mf.insts[i], line_idx, &mut new_insts) {
                        return false;
                    }
                }
            }

            let before_lo = new_insts.len();
            let mut del_copy = false;
            let mut has_fold = false;
            let mut fold_op: u8 = 0;
            let mut fold_slot: u32 = 0;
            let mut fold_vreg: u32 = m::NO_REG;
            for k in e_lo..e_hi {
                let ei = if sorted {
                    k
                } else {
                    (order[k] & 0xFFFFFFFF) as usize
                };
                let e = ra_res.edits[ei];
                if e.kind == gra::EDIT_RELOAD && any_remat_lea && e.vreg as usize < remat_lea_p.len() && remat_lea_p[e.vreg as usize] != 0xFF {
                    if e.phys >= m::VREG_BASE as u8 {
                        return false;
                    }
                    let mut nl = m::minit(m::MI_LEA, 8);
                    nl.dst = e.phys;
                    nl.base = remat_lea_p[e.vreg as usize];
                    nl.idx = m::NO_REG;
                    nl.scale = 0;
                    nl.disp = remat_lea_disp[e.vreg as usize];
                    nl.line_idx = line_idx;
                    new_insts.push(nl);
                } else if e.kind == gra::EDIT_RELOAD || e.kind == gra::EDIT_REMAT || e.kind == gra::EDIT_COPY {
                    if !emit_before_edit(mf, ra_res, e, &mf.insts[i], line_idx, &mut new_insts) {
                        return false;
                    }
                } else if e.kind == gra::EDIT_DEL_COPY {
                    del_copy = true;
                } else if e.kind == gra::EDIT_FOLD_MEM {
                    if has_fold {
                        return false;
                    }
                    has_fold = true;
                    fold_op = e.op_idx;
                    fold_slot = e.slot;
                    fold_vreg = e.vreg;
                }
            }

            if (ins.fl & m::MIF_DEAD) == 0 && !del_copy {
                let rd_map = ra_res.inst_rd[i];
                let wr_map = ra_res.inst_wr[i];

                if is_reg_op(ins.dst) {
                    let pw = wr_map[0];
                    if pw < m::VREG_BASE as u8 {
                        ins.dst = pw;
                    } else if is_vreg(ins.dst) {
                        return false;
                    }
                }

                let mut rp: usize = 0;
                if is_reg_op(ins.src0) {
                    let pr = rd_map[rp];
                    if !(has_fold && rp == fold_op as usize) {
                        if pr < m::VREG_BASE as u8 {
                            ins.src0 = pr;
                        } else if is_vreg(ins.src0) {
                            return false;
                        }
                    }
                    rp += 1;
                }
                if is_reg_op(ins.src1) {
                    let pr = rd_map[rp];
                    if !(has_fold && rp == fold_op as usize) {
                        if pr < m::VREG_BASE as u8 {
                            ins.src1 = pr;
                        } else if is_vreg(ins.src1) {
                            return false;
                        }
                    }
                    rp += 1;
                }
                if is_reg_op(ins.base) {
                    let pr = rd_map[rp];
                    if pr < m::VREG_BASE as u8 {
                        ins.base = pr;
                    } else if is_vreg(ins.base) {
                        return false;
                    }
                    rp += 1;
                }
                if is_reg_op(ins.idx) {
                    let pr = rd_map[rp];
                    if pr < m::VREG_BASE as u8 {
                        ins.idx = pr;
                    } else if is_vreg(ins.idx) {
                        return false;
                    }
                }

                if has_fold {
                    if any_remat_lea && fold_op == 0 && ins.op == m::MI_COPY && ins.sz == 8 && (ins.fl & m::MIF_FP) == 0 && ins.dst < 16 && fold_vreg as usize < remat_lea_p.len() && remat_lea_p[fold_vreg as usize] != 0xFF {
                        let dst_p = ins.dst;
                        ins = m::minit(m::MI_LEA, 8);
                        ins.dst = dst_p;
                        ins.base = remat_lea_p[fold_vreg as usize];
                        ins.idx = m::NO_REG;
                        ins.scale = 0;
                        ins.disp = remat_lea_disp[fold_vreg as usize];
                        ins.line_idx = line_idx;
                    } else {
                        if fold_slot as usize >= mf.slot_off.len() {
                            return false;
                        }
                        if !rewrite_fold_mem(&mut ins, fold_op, fold_slot, ra_res) {
                            return false;
                        }
                    }
                }

                if (is_tied_op(ins.op, ins.sub) || (ins.fl & m::MIF_TIED) != 0) && is_phys(ins.dst) && is_phys(ins.src0) && ins.dst != ins.src0 {
                    let can_swap = ins.dst == ins.src1 && (ins.op == m::MI_ALU_RR && is_alu_commutative(ins.sub) || ins.op == m::MI_IMUL_RR || ins.op == m::MI_FP_ALU_RR && is_fp_commutative(
                        ins.sub,
                    ));
                    if can_swap {
                        let tmp = ins.src0;
                        ins.src0 = ins.src1;
                        ins.src1 = tmp;
                    } else if ins.dst != ins.src1 && ins.dst != ins.base && ins.dst != ins.idx && !(ins.op == m::MI_SHIFT_CL && ins.dst == x::RCX) {
                        let mut retargeted = false;
                        if ins.src0 != ins.src1 && ins.src0 != ins.base && ins.src0 != ins.idx && is_fp(ins.dst) == is_fp(
                            ins.src0,
                        ) {
                            let mut k = new_insts.len();
                            while k > before_lo {
                                k -= 1;
                                let bi = new_insts[k];
                                if bi.op == m::MI_SPILL_LD && bi.dst == ins.src0 {
                                    new_insts.index_mut(k).dst = ins.dst;
                                    ins.src0 = ins.dst;
                                    retargeted = true;
                                    break;
                                }
                                if bi.dst == ins.src0 || bi.dst == ins.dst || bi.src0 == ins.src0 || bi.src0 == ins.dst || bi.src1 == ins.src0 || bi.src1 == ins.dst || bi.base == ins.src0 || bi.base == ins.dst || bi.idx == ins.src0 || bi.idx == ins.dst {
                                    break;
                                }
                            }
                        }
                        if !retargeted {
                            let csz: u8 = if !is_fp(ins.dst) {
                                8u8
                            } else if ins.sz >= 32 {
                                ins.sz
                            } else if ins.sz > 0 {
                                16u8
                            } else {
                                fp_copy_sz_for_inst(mf, &mf.insts[i], 5)
                            };
                            let mut cp = m::minit(m::MI_COPY, csz);
                            cp.dst = ins.dst;
                            cp.src0 = ins.src0;
                            cp.fl = if is_fp(ins.dst) {
                                m::MIF_FP
                            } else {
                                0
                            };
                            cp.line_idx = line_idx;
                            new_insts.push(cp);
                            ins.src0 = ins.dst;
                        }
                    } else {
                        return false;
                    }
                }

                if is_vreg(ins.dst) || is_vreg(ins.src0) || is_vreg(ins.src1) || is_vreg(ins.base) || is_vreg(ins.idx) {
                    return false;
                }
                new_insts.push(ins);
            }

            for k in e_lo..e_hi {
                let ei = if sorted {
                    k
                } else {
                    (order[k] & 0xFFFFFFFF) as usize
                };
                let e = ra_res.edits[ei];
                if e.kind == gra::EDIT_STORE {
                    if any_remat_lea && e.vreg as usize < remat_lea_p.len() && remat_lea_p[e.vreg as usize] != 0xFF {
                        continue;
                    }
                    if !emit_spill_store(mf, ra_res, e, line_idx, &mut new_insts) {
                        return false;
                    }
                }
            }
        }
        mf.blocks.index_mut(b).lo = new_lo;
        mf.blocks.index_mut(b).hi = new_insts.len() as u32;
    }

    for i in 0..new_insts.len() {
        let ins = new_insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        if is_vreg(ins.dst) || is_vreg(ins.src0) || is_vreg(ins.src1) || is_vreg(ins.base) || is_vreg(ins.idx) {
            return false;
        }
    }

    mf.insts = new_insts;
    return true;
}

const CAN_REWRITE_ANY_MASK: u64 = 1u64 << m::MI_CMP_RR | 1u64 << m::MI_CMP_RI | 1u64 << m::MI_CMP_RM | 1u64 << m::MI_TEST_RR | 1u64 << m::MI_TEST_RI | 1u64 << m::MI_TEST_RM | 1u64 << m::MI_BT_RR | 1u64 << m::MI_BT_RI | 1u64 << m::MI_FP_CMP_RR | 1u64 << m::MI_FP_CMP_RM | 1u64 << m::MI_STORE | 1u64 << m::MI_FP_STORE | 1u64 << m::MI_LOAD | 1u64 << m::MI_FP_LOAD | 1u64 << m::MI_MOVSX_M | 1u64 << m::MI_MOVZX_M | 1u64 << m::MI_LEA | 1u64 << m::MI_MOVSX | 1u64 << m::MI_MOVZX | 1u64 << m::MI_IMUL_RRI | 1u64 << m::MI_BIT | 1u64 << m::MI_SHX | 1u64 << m::MI_COPY;
const CAN_REWRITE_NONTIED_MASK: u64 = 1u64 << m::MI_ALU_RR | 1u64 << m::MI_IMUL_RR | 1u64 << m::MI_CMOV_RR | 1u64 << m::MI_FP_ALU_RR | 1u64 << m::MI_ALU_RM | 1u64 << m::MI_IMUL_RM | 1u64 << m::MI_CMOV_RM | 1u64 << m::MI_FP_ALU_RM;
const RETARGET_PROD_MASK: u64 = 1u64 << m::MI_LOAD | 1u64 << m::MI_FP_LOAD | 1u64 << m::MI_SPILL_LD | 1u64 << m::MI_MOVI | 1u64 << m::MI_FP_MOVI | 1u64 << m::MI_LEA | 1u64 << m::MI_MOVSX | 1u64 << m::MI_MOVZX | 1u64 << m::MI_MOVSX_M | 1u64 << m::MI_MOVZX_M | 1u64 << m::MI_IMUL_RRI | 1u64 << m::MI_SHX;

pub(module) const fn can_rewrite_read_reg(ins: &m::MInst, r: u32) bool {
    if (is_tied_op(ins.op, ins.sub) || (ins.fl & m::MIF_TIED) != 0) && (ins.dst == r || ins.src0 == r) {
        return false;
    }
    if ins.op >= 64 {
        return false;
    }
    let bit = 1u64 << ins.op as u64;
    if (CAN_REWRITE_ANY_MASK & bit) != 0 {
        return true;
    }
    return (CAN_REWRITE_NONTIED_MASK & bit) != 0 && ins.dst != r && ins.src0 != r;
}

pub(module) const fn is_retarget_producer(ins: &m::MInst) bool {
    if is_tied_op(ins.op, ins.sub) || (ins.fl & (m::MIF_TIED | m::MIF_EARLY_CLOB)) != 0 {
        return false;
    }
    if ins.op == m::MI_SYMADDR {
        return ins.sub == 0 || ins.sub == 3;
    }
    return ins.op < 64 && (RETARGET_PROD_MASK >> ins.op as u64 & 1) != 0;
}

@noinline
const fn inst_reads_mask_slow(mf: &m::MirFn, ins: &m::MInst, cfg: &m::MirCfg, rd0: u64) u64 {
    let mut rd = rd0;
    if ins.op == m::MI_SHIFT_CL {
        rd |= rbit(x::RCX);
    } else if ins.op == m::MI_IDIV {
        if ins.sub == DIV_MULX {
            rd |= rbit(x::RDX);
        } else {
            rd |= rbit(x::RAX);
        }
    } else if ins.op == m::MI_ATOMIC && ins.sub == m::AT_CAS {
        rd |= rbit(x::RAX);
    } else if ins.op == m::MI_SYS {
        let s = ins.sub as u16;
        if s == SYS_XGETBV {
            rd |= rbit(x::RCX);
        } else if s == SYS_CPUID {
            rd |= rbit(x::RAX) | rbit(x::RCX);
        }
    } else if ins.op == m::MI_CANARY_ST {
        rd |= rbit(x::RSP);
    } else if ins.op == m::MI_ASM {
        if ins.imm_idx as usize < mf.asms.len() {
            rd |= mf.asms[ins.imm_idx as usize].in_mask;
        }
    } else if ins.op == m::MI_CALL || ins.op == m::MI_TAILCALL {
        if ins.imm_idx as usize < mf.calls.len() {
            rd |= mf.calls[ins.imm_idx as usize].arg_mask;
        }
        rd |= rbit(x::RSP);
    } else if ins.op == m::MI_RET {
        rd |= mf.ret_mask | rbit(x::RSP);
    } else if ins.op == m::MI_SPILL_LD || ins.op == m::MI_SPILL_ST {
        rd |= rbit(x::RSP);
    }
    if ins.base == m::MEM_RSP || ins.base == m::MEM_OUT || ins.base == m::MEM_SPILL {
        rd |= rbit(x::RSP);
    } else if ins.base == m::MEM_FB {
        rd |= rbit(
            if cfg.fb < 16 {
                cfg.fb
            } else {
                x::RSP
            },
        );
    }
    return rd;
}

const READS_DST_MASK: u64 = 1u64 << m::MI_CMOV_RR | 1u64 << m::MI_CMOV_RM | 1u64 << m::MI_ALU_RM | 1u64 << m::MI_IMUL_RM | 1u64 << m::MI_UNARY | 1u64 << m::MI_SHIFT_RI | 1u64 << m::MI_SHIFT_CL;
const READS_SLOW_MASK: u64 = 1u64 << m::MI_SHIFT_CL | 1u64 << m::MI_IDIV | 1u64 << m::MI_ATOMIC | 1u64 << m::MI_SYS | 1u64 << m::MI_CANARY_ST | 1u64 << m::MI_ASM | 1u64 << m::MI_CALL | 1u64 << m::MI_TAILCALL | 1u64 << m::MI_RET | 1u64 << m::MI_SPILL_LD | 1u64 << m::MI_SPILL_ST;
const WRITES_SLOW_MASK: u64 = 1u64 << m::MI_IDIV | 1u64 << m::MI_ATOMIC | 1u64 << m::MI_SYS | 1u64 << m::MI_CANARY_ST | 1u64 << m::MI_ASM | 1u64 << m::MI_SIMD | 1u64 << m::MI_CALL | 1u64 << m::MI_TAILCALL | 1u64 << m::MI_JTBL | 1u64 << m::MI_SYMADDR | 1u64 << m::MI_FP_CVT | 1u64 << m::MI_BIT | 1u64 << m::MI_FP_ALU_RR;
const WFLAGS_ALWAYS_MASK: u64 = 1u64 << m::MI_ALU_RR | 1u64 << m::MI_ALU_RI | 1u64 << m::MI_ALU_RM | 1u64 << m::MI_RMW_MR | 1u64 << m::MI_RMW_MI | 1u64 << m::MI_CMP_RR | 1u64 << m::MI_CMP_RI | 1u64 << m::MI_CMP_RM | 1u64 << m::MI_TEST_RR | 1u64 << m::MI_TEST_RI | 1u64 << m::MI_TEST_RM | 1u64 << m::MI_BT_RR | 1u64 << m::MI_BT_RI | 1u64 << m::MI_SHIFT_RI | 1u64 << m::MI_SHIFT_CL | 1u64 << m::MI_IMUL_RR | 1u64 << m::MI_IMUL_RM | 1u64 << m::MI_IMUL_RRI | 1u64 << m::MI_FP_CMP_RR | 1u64 << m::MI_FP_CMP_RM | 1u64 << m::MI_FENCE | 1u64 << m::MI_CALL | 1u64 << m::MI_TAILCALL | 1u64 << m::MI_JTBL;
const PURE_WRITE_MASK: u64 = 1u64 << m::MI_COPY | 1u64 << m::MI_MOVI | 1u64 << m::MI_MOVSX | 1u64 << m::MI_MOVZX | 1u64 << m::MI_LEA | 1u64 << m::MI_SPILL_LD | 1u64 << m::MI_FP_MOVI | 1u64 << m::MI_SETCC | 1u64 << m::MI_CMOV_RR | 1u64 << m::MI_UNARY | 1u64 << m::MI_SHIFT_RI | 1u64 << m::MI_SHIFT_CL | 1u64 << m::MI_IMUL_RR | 1u64 << m::MI_IMUL_RRI | 1u64 << m::MI_ALU_RR | 1u64 << m::MI_ALU_RI | 1u64 << m::MI_BIT | 1u64 << m::MI_SHX | 1u64 << m::MI_FP_ALU_RR | 1u64 << m::MI_FP_CVT;
const FULL_WRITE_ALWAYS_MASK: u64 = 1u64 << m::MI_COPY | 1u64 << m::MI_MOVI | 1u64 << m::MI_MOVSX | 1u64 << m::MI_MOVZX | 1u64 << m::MI_MOVSX_M | 1u64 << m::MI_MOVZX_M | 1u64 << m::MI_LEA | 1u64 << m::MI_SYMADDR | 1u64 << m::MI_LOAD | 1u64 << m::MI_SPILL_LD | 1u64 << m::MI_SETCC | 1u64 << m::MI_FP_CVT;
const FULL_WRITE_ALU_MASK: u64 = 1u64 << m::MI_ALU_RR | 1u64 << m::MI_ALU_RI | 1u64 << m::MI_ALU_RM;
const FULL_WRITE_SZ4_MASK: u64 = 1u64 << m::MI_UNARY | 1u64 << m::MI_SHIFT_RI | 1u64 << m::MI_SHIFT_CL | 1u64 << m::MI_IMUL_RR | 1u64 << m::MI_IMUL_RM | 1u64 << m::MI_IMUL_RRI | 1u64 << m::MI_BIT | 1u64 << m::MI_SHX;

@always_inline
pub(module) const fn inst_reads_mask(mf: &m::MirFn, ins: &m::MInst, cfg: &m::MirCfg) u64 {
    let mut rd = rbit(ins.src0) | rbit(ins.src1) | rbit(ins.base) | rbit(ins.idx);
    let bit = if ins.op < 64 {
        1u64 << ins.op as u64
    } else {
        0u64
    };
    if (READS_DST_MASK & bit) != 0 || ins.op == m::MI_FP_ALU_RM && ins.sub != m::FP_SQRT && (ins.fl & m::MIF_TIED) != 0 {
        rd |= rbit(ins.dst);
    }
    if unlikely((READS_SLOW_MASK & bit) != 0 || ins.base >= m::MEM_OUT && ins.base <= m::MEM_RSP) {
        return inst_reads_mask_slow(mf, ins, cfg, rd);
    }
    return rd;
}

@noinline
const fn inst_writes_mask_slow(mf: &m::MirFn, ins: &m::MInst, wr0: u64) u64 {
    let mut wr = wr0;
    if ins.op == m::MI_IDIV {
        if ins.sub == DIV_MULX {
            wr |= rbit(ins.imm_idx);
        } else {
            wr |= rbit(x::RAX) | rbit(x::RDX);
        }
    } else if ins.op == m::MI_ATOMIC && ins.sub == m::AT_CAS {
        wr |= rbit(x::RAX);
    } else if ins.op == m::MI_SYS {
        let s = ins.sub as u16;
        if s == SYS_CYCLES || s == SYS_XGETBV {
            wr |= rbit(x::RAX) | rbit(x::RDX);
        } else if s == SYS_CPUID {
            wr |= rbit(x::RAX) | rbit(x::RCX) | rbit(x::RDX) | rbit(x::R10) | rbit(x::R11);
        }
    } else if ins.op == m::MI_CANARY_ST {
        wr |= rbit(x::R11);
    } else if ins.op == m::MI_ASM {
        if ins.imm_idx as usize < mf.asms.len() {
            let ma = &mf.asms[ins.imm_idx as usize];
            wr |= ma.out_mask | ma.clob_mask;
        }
    } else if ins.op == m::MI_SIMD {
        if ins.imm_idx as usize < mf.simds.len() {
            wr |= mf.simds[ins.imm_idx as usize].clob;
        }
    } else if ins.op == m::MI_CALL {
        if ins.imm_idx as usize < mf.calls.len() {
            let mc = mf.calls[ins.imm_idx as usize];
            wr |= mc.ret_mask | mc.clob_mask;
            if mc.has_al {
                wr |= rbit(x::RAX);
            }
        } else {
            wr |= X64_PHYS_MASK;
        }
    } else if ins.op == m::MI_TAILCALL {
        wr |= X64_PHYS_MASK;
    } else if ins.op == m::MI_JTBL {
        wr |= rbit(x::R10) | rbit(x::R11);
    } else if ins.op == m::MI_SYMADDR && ins.sub == 1 {
        wr |= rbit(x::R10);
    } else if ins.op == m::MI_BIT && ins.sub == m::BIT_POPCNT && (ins.fl & m::MIF_EARLY_CLOB) != 0 {
        wr |= rbit(x::R10) | rbit(x::R11);
    } else if ins.op == m::MI_FP_ALU_RR && ins.sub == m::FP_ROUND {
        wr |= rbit(m::FP_BASE + xsimd::SV0 as u32);
    } else if ins.op == m::MI_FP_CVT {
        if (ins.sub == m::CVT_F2SI || ins.sub == m::CVT_F2UI) && ins.disp != 0 {
            wr |= rbit(x::R11);
        }
        if ins.sub == m::CVT_SI2F && ins.scale < 4 || ins.sub == m::CVT_UI2F && ins.scale < 8 {
            wr |= rbit(x::R10);
        } else if ins.sub == m::CVT_UI2F && ins.scale == 8 {
            wr |= rbit(x::R10) | rbit(x::R11);
        } else if ins.sub == m::CVT_F2UI && ins.sz == 8 {
            wr |= rbit(m::FP_BASE + xsimd::SV0 as u32);
        }
    }
    return wr;
}

@always_inline
pub(module) const fn inst_clob_mask(mf: &m::MirFn, ins: &m::MInst) u64 {
    let slow = ins.op < 64 && (WRITES_SLOW_MASK >> ins.op as u64 & 1) != 0;
    if unlikely(slow) {
        return inst_writes_mask_slow(mf, ins, 0);
    }
    return 0u64;
}

@always_inline
pub(module) const fn inst_writes_mask(mf: &m::MirFn, ins: &m::MInst) u64 {
    let wr = rbit(ins.dst);
    let slow = ins.op < 64 && (WRITES_SLOW_MASK >> ins.op as u64 & 1) != 0;
    if unlikely(slow) {
        return inst_writes_mask_slow(mf, ins, wr);
    }
    return wr;
}

const WFLAGS_MAYBE_MASK: u64 = 1u64 << m::MI_UNARY | 1u64 << m::MI_BIT | 1u64 << m::MI_SHX | 1u64 << m::MI_IDIV | 1u64 << m::MI_ATOMIC | 1u64 << m::MI_FP_CVT;

@noinline
const fn inst_writes_flags_slow(ins: &m::MInst) bool {
    if ins.op == m::MI_IDIV {
        return ins.sub != DIV_MULX;
    }
    if ins.op == m::MI_UNARY {
        return ins.sub == x::NEG as u8;
    }
    if ins.op == m::MI_BIT {
        return ins.sub != m::BIT_BSWAP && ins.sub != m::BIT_RORX;
    }
    if ins.op == m::MI_SHX {
        return ins.sub == m::SHX_ANDN;
    }
    if ins.op == m::MI_ATOMIC {
        return ins.sub != m::AT_XCHG;
    }
    if ins.op == m::MI_FP_CVT {
        return ins.sub == m::CVT_UI2F && ins.scale == 8 || (ins.sub == m::CVT_F2SI || ins.sub == m::CVT_F2UI) && (ins.disp != 0 || ins.sz == 8);
    }
    return false;
}

@always_inline
pub(module) const fn inst_writes_flags(ins: &m::MInst) bool {
    if (ins.fl & m::MIF_WFLAGS) != 0 {
        return true;
    }
    if ins.op >= 64 {
        return false;
    }
    let bit = 1u64 << ins.op as u64;
    if (WFLAGS_ALWAYS_MASK & bit) != 0 {
        return true;
    }
    if unlikely((WFLAGS_MAYBE_MASK & bit) != 0) {
        return inst_writes_flags_slow(ins);
    }
    return false;
}

@always_inline
pub(module) const fn inst_reads_flags(ins: &m::MInst) bool {
    if (ins.fl & m::MIF_RFLAGS) != 0 {
        return true;
    }
    if ins.op == m::MI_JCC || ins.op == m::MI_CMOV_RR || ins.op == m::MI_CMOV_RM || ins.op == m::MI_SETCC {
        return true;
    }
    if (ins.op == m::MI_ALU_RR || ins.op == m::MI_ALU_RI || ins.op == m::MI_ALU_RM) && (ins.sub == x::ADC as u8 || ins.sub == x::SBB as u8) {
        return true;
    }
    return false;
}

@always_inline
pub(module) const fn is_pure_write(ins: &m::MInst) bool {
    if (ins.fl & m::MIF_VOLATILE) != 0 || !is_phys(ins.dst) {
        return false;
    }
    if (ins.fl & m::MIF_SPILL_FOLDED) != 0 {
        return ins.op != m::MI_SPILL_ST;
    }
    if ins.op == m::MI_SYMADDR {
        return ins.sub == 0 || ins.sub == 3;
    }
    return ins.op < 64 && (PURE_WRITE_MASK >> ins.op as u64 & 1) != 0;
}

@always_inline
pub(module) const fn is_full_write(ins: &m::MInst) bool {
    if !is_phys(ins.dst) {
        return false;
    }
    if is_fp(ins.dst) {
        return true;
    }
    if ins.op >= 64 {
        return false;
    }
    let bit = 1u64 << ins.op as u64;
    if (FULL_WRITE_ALWAYS_MASK & bit) != 0 {
        return true;
    }
    if (FULL_WRITE_ALU_MASK & bit) != 0 {
        return ins.sub != x::CMP as u8 && ins.sz >= 4;
    }
    return (FULL_WRITE_SZ4_MASK & bit) != 0 && ins.sz >= 4;
}

pub(module) const fn inst_produces_z32(mf: &m::MirFn, ins: &m::MInst, prev_z32: u32) bool {
    if !is_gp(ins.dst) {
        return false;
    }
    return switch ins.op {
        m::MI_MOVI => imm_of(mf, ins) as u64 <= 0xFFFFFFFFu64,
        m::MI_LEA => ins.sz <= 4,
        m::MI_COPY => ins.sz <= 4 || is_gp(ins.src0) && (prev_z32 & 1u32 << ins.src0) != 0,
        m::MI_LOAD => ins.sz >= 1 && ins.sz <= 4,
        m::MI_MOVZX => ins.sub < 8,
        m::MI_MOVZX_M => if ins.sub == 0 {
            ins.sz
        } else {
            ins.sub
        } <= 4,
        m::MI_SETCC => ins.sz != 0,
        m::MI_SPILL_LD => (ins.fl & m::MIF_FP) == 0 && ins.sz >= 1 && ins.sz <= 4,
        m::MI_ALU_RI => ins.sub != x::CMP as u8 && (ins.sz == 4 || ins.sub == x::AND as u8 && ins.sz == 8 && {
            let v = imm_of(mf, ins);
            v >= 0 && v <= 0x7FFFFFFFi64
        }),
        m::MI_ALU_RR | m::MI_ALU_RM => ins.sub != x::CMP as u8 && ins.sz == 4,
        m::MI_SHIFT_RI => ins.sz == 4 || ins.sub == x::SHR as u8 && ins.sz == 8 && imm_of(mf, ins) >= 32,
        m::MI_BIT => ins.sz == 4 || ins.sub == m::BIT_CLZ || ins.sub == m::BIT_CLZ_NZ || ins.sub == m::BIT_CTZ || ins.sub == m::BIT_BSF || ins.sub == m::BIT_POPCNT || ins.sub == m::BIT_BSR || ins.sub == m::BIT_HI8,
        m::MI_UNARY | m::MI_SHIFT_CL | m::MI_IMUL_RR | m::MI_IMUL_RM | m::MI_IMUL_RRI | m::MI_SHX | m::MI_CMOV_RR | m::MI_CMOV_RM => ins.sz == 4,
        m::MI_FP_CVT => (ins.sub == m::CVT_F2SI || ins.sub == m::CVT_XMM_GP) && ins.sz == 4 || ins.sub == m::CVT_PMOVMSKB || ins.sub == m::CVT_MOVMSKPS || ins.sub == m::CVT_MOVMSKPD || ins.sub == m::CVT_VEXTRACT && ins.sz <= 4,
        _ => false,
    };
}

pub(module) const fn is_fp_zero_imm(mf: &m::MirFn, ins: &m::MInst) bool {
    if ins.op != m::MI_FP_MOVI || !is_fp(ins.dst) || ins.sz > 16 {
        return false;
    }
    if imm_of(mf, ins) != 0 {
        return false;
    }
    if ins.sz == 16 && ins.imm_idx != m::NO_REG && ins.imm_idx as usize + 1 < mf.imm_pool.len() {
        return mf.imm_pool[ins.imm_idx as usize + 1] == 0;
    }
    return true;
}

pub(module) const fn is_zf_sf_pf_cc(cc: u8) bool {
    return cc == x::CC_E as u8 || cc == x::CC_NE as u8 || cc == x::CC_S as u8 || cc == x::CC_NS as u8;
}

pub(module) const fn can_prop_read(r: u32, copy_of: &[u32; 48], copy_full: &[bool; 48], need_full: bool) u32 {
    if !is_phys(r) {
        return m::NO_REG;
    }
    let src = copy_of[r as usize];
    if src == m::NO_REG || src == x::RSP as u32 {
        return m::NO_REG;
    }
    if need_full && !copy_full[r as usize] {
        return m::NO_REG;
    }
    return src;
}

@inline
pub(module) const fn wide_transfer_block(
    mf: &m::MirFn,
    cfg: &m::MirCfg,
    b: usize,
    out_w: u16,
    keep_mask: u16,
    flags_live_out_b: bool,
) u16 {
    let lo = mf.blocks[b].lo as usize;
    let hi = mf.blocks[b].hi as usize;
    let mut w: u64 = out_w | keep_mask;
    let mut fd = !flags_live_out_b;
    let mut idx = hi;
    while idx > lo {
        idx -= 1;
        let ins = mf.insts[idx];
        if (ins.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        let fd_after = fd;
        if inst_writes_flags(&ins) {
            fd = true;
        }
        if inst_reads_flags(&ins) {
            fd = false;
        }
        let dst_was_wide = is_gp(ins.dst) && (w & rbit(ins.dst)) != 0;
        if is_full_write(&ins) {
            w &= ~rbit(ins.dst);
        }
        let rmask = inst_reads_mask(mf, &ins, cfg) & 0xFFFFu64;
        if ins.op == m::MI_TEST_RR || ins.op == m::MI_TEST_RI || ins.op == m::MI_CMP_RR || ins.op == m::MI_CMP_RI {
            if ins.sz != 1 {
                w |= rmask;
            }
        } else if ins.op == m::MI_ALU_RR || ins.op == m::MI_ALU_RI {
            let bit_op = ins.sub == x::AND as u8 || ins.sub == x::OR as u8 || ins.sub == x::XOR as u8;
            if ins.sz != 1 && !(bit_op && !dst_was_wide && fd_after) {
                w |= rmask;
            }
        } else if ins.op == m::MI_TEST_RM || ins.op == m::MI_CMP_RM || ins.op == m::MI_ALU_RM {
            if ins.sz != 1 {
                w |= rmask;
            } else {
                if is_gp(ins.base) {
                    w |= rbit(ins.base);
                }
                if is_gp(ins.idx) {
                    w |= rbit(ins.idx);
                }
            }
        } else if ins.op == m::MI_COPY && is_gp(ins.dst) && is_gp(ins.src0) {
            if dst_was_wide {
                w |= rbit(ins.src0);
            }
        } else if ins.op == m::MI_CMOV_RR && is_gp(ins.dst) {
            if dst_was_wide {
                w |= rmask;
            }
        } else if ins.op == m::MI_CMOV_RM && is_gp(ins.dst) {
            if dst_was_wide && is_gp(ins.src0) {
                w |= rbit(ins.src0);
            }
            if is_gp(ins.base) {
                w |= rbit(ins.base);
            }
            if is_gp(ins.idx) {
                w |= rbit(ins.idx);
            }
        } else if ins.op == m::MI_STORE {
            if ins.sz != 1 && is_gp(ins.src0) {
                w |= rbit(ins.src0);
            }
            if is_gp(ins.base) {
                w |= rbit(ins.base);
            }
            if is_gp(ins.idx) {
                w |= rbit(ins.idx);
            }
        } else if ins.op == m::MI_SPILL_ST && ins.sz == 1 {} else if (ins.op == m::MI_MOVZX || ins.op == m::MI_MOVSX) && ins.sub == 1 {} else if ins.op == m::MI_RET && ins.sz == 1 && mf.ret_mask == rbit(
            x::RAX,
        ) {} else {
            w |= rmask;
        }
        if ins.op == m::MI_CALL {
            let clob = if ins.imm_idx as usize < mf.calls.len() {
                mf.calls[ins.imm_idx as usize].clob_mask
            } else {
                0u64
            };
            w = (w & ~clob | rmask | keep_mask as u64) & 0xFFFFu64;
            fd = true;
        } else if ins.op == m::MI_TRAP {
            w = keep_mask;
            fd = true;
        } else if ins.op == m::MI_RET {
            w = if ins.sz == 1 && mf.ret_mask == rbit(x::RAX) {
                keep_mask
            } else {
                (rmask | keep_mask as u64) & 0xFFFFu64
            };
            fd = true;
        } else if ins.op == m::MI_TAILCALL {
            w = (rmask | keep_mask as u64) & 0xFFFFu64;
            fd = true;
        } else if ins.op == m::MI_JMP {
            w |= out_w | keep_mask;
            fd = !flags_live_out_b;
        } else if ins.op == m::MI_JTBL {
            w |= out_w | keep_mask;
            fd = true;
        } else if ins.op == m::MI_JCC {
            w |= out_w | keep_mask;
            fd = false;
        }
    }
    return (w & 0xFFFFu64) as u16;
}

// Forward-fold single-use `MI_SPILL_LD` instructions into a consuming ALU,
// compare, test, move-extend, or FP instruction within a 10-instruction window
// of block `[lo, hi)`. Verifies that neither the destination register, `RSP`,
// nor the spill slot is clobbered in between and that the loaded register is
// dead after the consumer (or overwritten by a self-extension).
@noinline
pub(module) fn post_ra_spill_fold(
    mf: &mut m::MirFn,
    cfg: &m::MirCfg,
    lo: usize,
    hi: usize,
    blk_live_out: u64,
    keep_mask: u64,
    flags_live_out_b: bool,
) {
    for sidx in lo..hi {
        let ins = mf.insts[sidx];
        if (ins.fl & m::MIF_DEAD) != 0 || ins.op != m::MI_SPILL_LD {
            continue;
        }
        let is_gp_ld = (ins.fl & m::MIF_FP) == 0 && is_gp(ins.dst);
        let is_fp_ld = (ins.fl & m::MIF_FP) != 0 && is_fp(ins.dst);
        if !is_gp_ld && !is_fp_ld {
            continue;
        }
        let rd = ins.dst;
        let mut steps: u32 = 0;
        let mut k = sidx + 1;
        let mut target_k: usize = hi;
        while k < hi && steps < 10 {
            let uk = mf.insts[k];
            if (uk.fl & m::MIF_DEAD) != 0 {
                k += 1;
                continue;
            }
            let rm = inst_reads_mask(mf, &uk, cfg);
            if (rm & rbit(rd)) != 0 {
                target_k = k;
                break;
            }
            let wm = inst_writes_mask(mf, &uk);
            if (wm & (rbit(rd) | rbit(x::RSP))) != 0 || uk.op == m::MI_CALL || uk.op == m::MI_TAILCALL || uk.op == m::MI_RET || uk.op == m::MI_TRAP {
                break;
            }
            if uk.op == m::MI_SPILL_ST && uk.disp == ins.disp {
                break;
            }
            if (uk.op == m::MI_STORE || uk.op == m::MI_FP_STORE) && (uk.base == m::MEM_RSP || uk.base == m::MEM_OUT || uk.base == m::MEM_SPILL) {
                break;
            }
            steps += 1;
            k += 1;
        }
        if target_k >= hi || steps == 0 {
            continue;
        }
        let mut u = mf.insts[target_k];
        let self_ext = is_gp_ld && (u.op == m::MI_MOVZX || u.op == m::MI_MOVSX) && u.dst == rd && u.src0 == rd;
        let mut rd_dead = self_ext;
        if !rd_dead {
            rd_dead = (blk_live_out & rbit(rd)) == 0 && (keep_mask & rbit(rd)) == 0;
            for fk in target_k + 1..hi {
                let fk_ins = mf.insts[fk];
                if (fk_ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                let frm = inst_reads_mask(mf, &fk_ins, cfg);
                if (frm & rbit(rd)) != 0 {
                    rd_dead = false;
                    break;
                }
                if is_full_write(&fk_ins) && fk_ins.dst == rd {
                    rd_dead = true;
                    break;
                }
                if fk_ins.op == m::MI_CALL {
                    let clob = if fk_ins.imm_idx as usize < mf.calls.len() {
                        mf.calls[fk_ins.imm_idx as usize].clob_mask | mf.calls[fk_ins.imm_idx as usize].ret_mask
                    } else {
                        0u64
                    };
                    if (clob & rbit(rd)) != 0 {
                        rd_dead = true;
                        break;
                    }
                }
                if fk_ins.op == m::MI_TRAP || fk_ins.op == m::MI_RET || fk_ins.op == m::MI_TAILCALL {
                    rd_dead = true;
                    break;
                }
            }
        }
        if !rd_dead {
            continue;
        }
        let mut folded = false;
        if is_gp_ld {
            let sz_ok = u.sz <= ins.sz;
            if u.op == m::MI_CMP_RI && u.src0 == rd && u.imm_idx != m::NO_REG && sz_ok {
                u.op = m::MI_CMP_RM;
                u.src0 = m::NO_REG;
                folded = true;
            } else if u.op == m::MI_TEST_RI && u.src0 == rd && u.imm_idx != m::NO_REG {
                let imm = imm_of(mf, &u);
                if sz_ok {
                    u.op = m::MI_TEST_RM;
                    u.src0 = m::NO_REG;
                    folded = true;
                } else if ins.sz == 1 && imm >= 0 && imm <= 0x7F {
                    u.op = m::MI_TEST_RM;
                    u.src0 = m::NO_REG;
                    u.sz = 1;
                    folded = true;
                }
            } else if u.op == m::MI_CMP_RR && u.src1 == rd && u.src0 != rd && sz_ok {
                u.op = m::MI_CMP_RM;
                u.src1 = m::NO_REG;
                folded = true;
            } else if u.op == m::MI_CMP_RR && u.src0 == rd && u.src1 != rd && sz_ok {
                let mut n2 = target_k + 1;
                while n2 < hi && (mf.insts[n2].fl & m::MIF_DEAD) != 0 {
                    n2 += 1;
                }
                if n2 < hi {
                    let u2 = mf.insts[n2];
                    let is_cc_op = u2.op == m::MI_JCC || u2.op == m::MI_SETCC || u2.op == m::MI_CMOV_RR || u2.op == m::MI_CMOV_RM;
                    let mcc = if is_cc_op {
                        mirror_cc(u2.sub)
                    } else {
                        255u8
                    };
                    if mcc != 255u8 {
                        let mut sole_user = true;
                        let mut wfl_after = false;
                        for k2 in n2 + 1..hi {
                            let ik = mf.insts[k2];
                            if (ik.fl & m::MIF_DEAD) != 0 {
                                continue;
                            }
                            if inst_reads_flags(&ik) {
                                sole_user = false;
                                break;
                            }
                            if inst_writes_flags(&ik) {
                                wfl_after = true;
                                break;
                            }
                        }
                        if sole_user && (!flags_live_out_b || wfl_after) {
                            u.op = m::MI_CMP_RM;
                            u.src0 = u.src1;
                            u.src1 = m::NO_REG;
                            mf.insts.index_mut(n2).sub = mcc;
                            folded = true;
                        }
                    }
                }
            } else if u.op == m::MI_TEST_RR && u.src0 == rd && u.src1 == rd && sz_ok {
                let z_idx = mf.imm_pool.len() as u32;
                mf.imm_pool.push(0);
                u.op = m::MI_CMP_RM;
                u.src0 = m::NO_REG;
                u.src1 = m::NO_REG;
                u.imm_idx = z_idx;
                folded = true;
            } else if u.op == m::MI_TEST_RR && sz_ok {
                if u.src0 == rd && u.src1 != rd {
                    u.op = m::MI_TEST_RM;
                    u.src0 = u.src1;
                    u.src1 = m::NO_REG;
                    folded = true;
                } else if u.src1 == rd && u.src0 != rd {
                    u.op = m::MI_TEST_RM;
                    u.src1 = m::NO_REG;
                    folded = true;
                }
            } else if u.op == m::MI_ALU_RR && u.dst == u.src0 && u.src1 == rd && u.dst != rd && sz_ok {
                u.op = m::MI_ALU_RM;
                u.src1 = m::NO_REG;
                folded = true;
            } else if u.op == m::MI_IMUL_RR && u.dst == u.src0 && u.src1 == rd && u.dst != rd && sz_ok && (u.sz == 4 || u.sz == 8) {
                u.op = m::MI_IMUL_RM;
                u.src1 = m::NO_REG;
                folded = true;
            } else if u.op == m::MI_CMOV_RR && u.dst == u.src0 && u.src1 == rd && u.dst != rd && sz_ok && (u.sz == 4 || u.sz == 8) {
                u.op = m::MI_CMOV_RM;
                u.src1 = m::NO_REG;
                folded = true;
            } else if u.op == m::MI_MOVZX && u.src0 == rd && (u.sub == 1 || u.sub == 2 || u.sub == 4) && u.sub <= ins.sz {
                u.op = m::MI_MOVZX_M;
                u.src0 = m::NO_REG;
                folded = true;
            } else if u.op == m::MI_MOVSX && u.src0 == rd && u.sz == 8 && (u.sub == 1 || u.sub == 2 || u.sub == 4) && u.sub <= ins.sz {
                u.op = m::MI_MOVSX_M;
                u.src0 = m::NO_REG;
                folded = true;
            }
        } else if (ins.sz == 4 || ins.sz == 8) && ins.sz == u.sz {
            if u.op == m::MI_FP_ALU_RR && u.sub <= m::FP_DIV && ((u.fl & m::MIF_TIED) == 0 || u.dst == u.src0 && u.dst != rd) && u.src1 == rd && u.src0 != rd {
                u.op = m::MI_FP_ALU_RM;
                u.src1 = m::NO_REG;
                folded = true;
            } else if u.op == m::MI_FP_CMP_RR && u.src1 == rd && u.src0 != rd {
                u.op = m::MI_FP_CMP_RM;
                u.src1 = m::NO_REG;
                folded = true;
            }
        }
        if folded {
            u.base = m::MEM_SPILL;
            u.idx = m::NO_REG;
            u.scale = 0;
            u.disp = ins.disp;
            u.fl |= m::MIF_SPILL_FOLDED;
            mf.insts[target_k] = u;
            mf.insts.index_mut(sidx).fl |= m::MIF_DEAD;
        }
    }
}

pub(module) fn try_free_reg_for_sink(
    mf: &mut m::MirFn,
    blk_id: usize,
    scan_lo: usize,
    r: u32,
    live_out: &Vector<u64>,
    cfg: &m::MirCfg,
) bool {
    if !is_gp(r) || r == x::RSP as u32 {
        return false;
    }
    let blk = mf.blocks[blk_id];
    let hi = blk.hi as usize;
    let rb = rbit(r);
    let mut d_idx: usize = hi;
    let mut n_wr: u32 = 0;
    for k in scan_lo..hi {
        let u = mf.insts[k];
        if (u.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        if u.op == m::MI_ASM {
            return false;
        }
        if (inst_writes_mask(mf, &u) & rb) != 0 {
            n_wr += 1;
            if n_wr > 1 {
                return false;
            }
            d_idx = k;
        }
    }
    if n_wr == 0 {
        return true;
    }
    if (live_out[blk_id] & rb) != 0 {
        return false;
    }
    let du = mf.insts[d_idx];
    let ok_def = du.dst == r && (is_retarget_producer(&du) || du.op == m::MI_COPY || du.op == m::MI_SETCC) && du.op != m::MI_FP_LOAD && du.op != m::MI_FP_MOVI;
    if !ok_def {
        return false;
    }
    let mut busy: u64 = live_out[blk_id] | rbit(x::RSP) | rb;
    busy |= inst_reads_mask(mf, &du, cfg) | inst_writes_mask(mf, &du);
    for k in d_idx + 1..hi {
        let w = mf.insts[k];
        if (w.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        let rm = inst_reads_mask(mf, &w, cfg);
        let wm = inst_writes_mask(mf, &w);
        busy |= rm | wm;
        if (rm & rb) != 0 {
            if w.op == m::MI_CALL || w.op == m::MI_TAILCALL || w.op == m::MI_RET || w.op == m::MI_IDIV || w.op == m::MI_SHIFT_CL || w.op == m::MI_SYS || w.op == m::MI_ATOMIC || w.op == m::MI_JTBL || !can_rewrite_read_reg(
                &w,
                r,
            ) {
                return false;
            }
        }
    }
    let caller_gp: u64 = if cfg.win {
        rbit(x::RAX) | rbit(x::RCX) | rbit(x::RDX) | rbit(x::R8) | rbit(x::R9) | rbit(x::R10) | rbit(x::R11)
    } else {
        rbit(x::RAX) | rbit(x::RCX) | rbit(x::RDX) | rbit(x::RSI) | rbit(x::RDI) | rbit(x::R8) | rbit(x::R9) | rbit(
            x::R10,
        ) | rbit(x::R11)
    };
    let pool = (caller_gp | mf.used_csr & 0xFFFFu64) & ~rbit(x::RSP);
    let free_m = pool & ~busy;
    if free_m == 0 {
        return false;
    }
    let fr = free_m.trailing_zeros() as u32;
    mf.insts.index_mut(d_idx).dst = fr;
    for k in d_idx + 1..hi {
        let mut w = mf.insts[k];
        if (w.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        let mut ch = false;
        if w.src0 == r {
            w.src0 = fr;
            ch = true;
        }
        if w.src1 == r {
            w.src1 = fr;
            ch = true;
        }
        if w.base == r {
            w.base = fr;
            ch = true;
        }
        if w.idx == r {
            w.idx = fr;
            ch = true;
        }
        if ch {
            mf.insts[k] = w;
        }
    }
    return true;
}

// Reorder physical-register MIR blocks before machine encoding to defer
// cold/side-exit triangles and eliminate hot unconditional jumps inside loops.
fn clean_fallthrough_branches(mf: &mut m::MirFn) {
    let nblk = mf.blocks.len();
    if nblk < 2 {
        return;
    }
    let mut nl2 = Vector::<u32>::with_capacity(nblk);
    for _ in 0..nblk {
        nl2.push(m::NONE_BLK);
    }
    let mut c2: u32 = m::NONE_BLK;
    let mut bi2 = nblk;
    while bi2 > 0 {
        bi2 -= 1;
        nl2[bi2] = c2;
        let blk = mf.blocks[bi2];
        for k in blk.lo as usize..blk.hi as usize {
            if (mf.insts[k].fl & m::MIF_DEAD) == 0 {
                c2 = bi2 as u32;
                break;
            }
        }
    }
    for b in 0..nblk {
        let nl = nl2[b];
        let blk = mf.blocks[b];
        let mut last1: usize = 0xFFFFFFFF;
        let mut last2: usize = 0xFFFFFFFF;
        for k in blk.lo as usize..blk.hi as usize {
            if (mf.insts[k].fl & m::MIF_DEAD) == 0 {
                last2 = last1;
                last1 = k;
            }
        }
        if last1 == 0xFFFFFFFF || nl == m::NONE_BLK {
            continue;
        }
        if last2 != 0xFFFFFFFF && mf.insts[last2].op == m::MI_JCC && mf.insts[last1].op == m::MI_JMP {
            let t1 = mf.insts[last2].disp as u32;
            let t2 = mf.insts[last1].disp as u32;
            if t1 == nl {
                mf.insts.index_mut(last2).sub ^= 1;
                mf.insts.index_mut(last2).disp = t2 as i32;
                mf.insts.index_mut(last1).fl |= m::MIF_DEAD;
                mf.blocks.index_mut(b).succ0 = t2;
                mf.blocks.index_mut(b).succ1 = t1;
            } else if t2 == nl {
                mf.insts.index_mut(last1).fl |= m::MIF_DEAD;
                mf.blocks.index_mut(b).succ0 = t1;
                mf.blocks.index_mut(b).succ1 = t2;
            }
        } else if mf.insts[last1].op == m::MI_JMP && mf.insts[last1].disp as u32 == nl {
            mf.insts.index_mut(last1).fl |= m::MIF_DEAD;
            mf.blocks.index_mut(b).succ0 = nl;
            mf.blocks.index_mut(b).succ1 = m::NONE_BLK;
        }
    }
}

// Respects `MBF_AFTER` and `MBF_FLAGS_OUT` boundaries so shrink-wrap zones and
// live-flag fall-through edges remain intact, then remaps jump targets and
// jump-table entries to the new block indices.
pub(module) fn post_ra_layout(mf: &mut m::MirFn) {
    let nblk = mf.blocks.len();
    if nblk < 4 || (mf.blocks[0].flags & m::MBF_AFTER) != 0 {
        clean_fallthrough_branches(mf);
        return;
    }
    let mut has_cand = false;
    for b in 0..nblk {
        let blk = mf.blocks[b];
        if (blk.flags & m::MBF_FLAGS_OUT) != 0 {
            continue;
        }
        let mut last1: usize = 0xFFFFFFFF;
        let mut last2: usize = 0xFFFFFFFF;
        let mut nlive: u32 = 0;
        let mut i = blk.hi as usize;
        while i > blk.lo as usize {
            i -= 1;
            if (mf.insts[i].fl & m::MIF_DEAD) != 0 {
                continue;
            }
            nlive += 1;
            if last1 == 0xFFFFFFFF {
                last1 = i;
            } else if last2 == 0xFFFFFFFF {
                last2 = i;
            }
        }
        if last1 == 0xFFFFFFFF {
            continue;
        }
        let i1 = mf.insts[last1];
        if b > 0 && nlive <= 8 && i1.op == m::MI_JMP && (last2 == 0xFFFFFFFF || mf.insts[last2].op != m::MI_JCC) {
            let tj = i1.disp as usize;
            if tj > b + 1 && tj < nblk && tj - b <= 24 && mf.blocks[tj].loop_depth == blk.loop_depth && (mf.blocks[tj].flags & m::MBF_AFTER) == (blk.flags & m::MBF_AFTER) {
                has_cand = true;
                break;
            }
        }
        if b > 0 && b + 1 < nblk && nlive <= 8 && mf.blocks[b + 1].loop_depth > blk.loop_depth && (mf.blocks[b + 1].flags & BLOCK_RARE) == 0 && (mf.blocks[b - 1].flags & m::MBF_FLAGS_OUT) == 0 {
            has_cand = true;
            break;
        }
        if blk.loop_depth == 0 || last2 == 0xFFFFFFFF {
            continue;
        }
        let i2 = mf.insts[last2];
        if i1.op != m::MI_JCC || i1.sub != x::CC_NE || i2.op != m::MI_CMP_RI {
            continue;
        }
        let imm = if i2.imm_idx as usize < mf.imm_pool.len() {
            mf.imm_pool[i2.imm_idx as usize]
        } else {
            i2.disp as i64
        };
        if imm == 0 || imm == -1 {
            continue;
        }
        let tj = i1.disp as usize;
        if tj <= b + 1 || tj >= nblk || tj - b > 14 || mf.blocks[tj].loop_depth != blk.loop_depth || (mf.blocks[tj].flags & m::MBF_AFTER) != (blk.flags & m::MBF_AFTER) {
            continue;
        }
        let tblk = mf.blocks[tj];
        let mut tlast: usize = 0xFFFFFFFF;
        let mut ti = tblk.hi as usize;
        while ti > tblk.lo as usize {
            ti -= 1;
            if (mf.insts[ti].fl & m::MIF_DEAD) == 0 {
                tlast = ti;
                break;
            }
        }
        if tlast != 0xFFFFFFFF {
            let ti1 = mf.insts[tlast];
            if (ti1.op == m::MI_JCC || ti1.op == m::MI_JMP) && ti1.disp >= 0 && ti1.disp as usize <= b {
                has_cand = true;
                break;
            }
        }
    }
    if !has_cand {
        clean_fallthrough_branches(mf);
        return;
    }

    let mut is_live = Vector::<bool>::new();
    is_live.resize_default(nblk);
    let mut is_latch_cand = Vector::<bool>::new();
    is_latch_cand.resize_default(nblk);
    let mut s_jmp = Vector::<u32>::with_capacity(nblk);
    let mut s_jcc = Vector::<u32>::with_capacity(nblk);
    let mut s_fall = Vector::<u32>::with_capacity(nblk);
    let mut impl_fall = Vector::<u32>::with_capacity(nblk);
    let mut next_live = Vector::<u32>::with_capacity(nblk);
    for _ in 0..nblk {
        s_jmp.push(m::NONE_BLK);
        s_jcc.push(m::NONE_BLK);
        s_fall.push(m::NONE_BLK);
        impl_fall.push(m::NONE_BLK);
        next_live.push(m::NONE_BLK);
    }
    let mut in_deg = Vector::<u32>::new();
    let mut zone = Vector::<u8>::new();
    in_deg.resize_default(nblk);
    zone.resize_default(nblk);

    let mut cur_nl: u32 = m::NONE_BLK;
    let mut bi = nblk;
    while bi > 0 {
        bi -= 1;
        next_live[bi] = cur_nl;
        let blk = mf.blocks[bi];
        let mut live = false;
        for i in blk.lo as usize..blk.hi as usize {
            if (mf.insts[i].fl & m::MIF_DEAD) == 0 {
                live = true;
                break;
            }
        }
        is_live[bi] = live || bi == 0;
        if live {
            cur_nl = bi as u32;
        }
        zone[bi] = if (blk.flags & m::MBF_AFTER) != 0 {
            1
        } else {
            0
        };
    }

    for b in 0..nblk {
        if !is_live[b] {
            continue;
        }
        let blk = mf.blocks[b];
        let mut last1: usize = 0xFFFFFFFF;
        let mut last2: usize = 0xFFFFFFFF;
        for i in blk.lo as usize..blk.hi as usize {
            if (mf.insts[i].fl & m::MIF_DEAD) == 0 {
                last2 = last1;
                last1 = i;
            }
        }
        let nl = next_live[b];
        if last1 == 0xFFFFFFFF {
            if nl != m::NONE_BLK {
                s_jmp[b] = nl;
                impl_fall[b] = nl;
                in_deg[nl as usize] += 1;
            }
            continue;
        }
        let op1 = mf.insts[last1].op;
        if op1 == m::MI_JMP {
            let t = mf.insts[last1].disp as u32;
            if last2 != 0xFFFFFFFF && mf.insts[last2].op == m::MI_JCC {
                let tj = mf.insts[last2].disp as u32;
                if tj as usize < nblk && t as usize < nblk {
                    s_jcc[b] = tj;
                    s_fall[b] = t;
                    in_deg[tj as usize] += 1;
                    in_deg[t as usize] += 1;
                }
            } else if t as usize < nblk {
                s_jmp[b] = t;
                in_deg[t as usize] += 1;
            }
        } else if op1 == m::MI_JCC {
            let tj = mf.insts[last1].disp as u32;
            if tj as usize < nblk {
                s_jcc[b] = tj;
                in_deg[tj as usize] += 1;
                if blk.loop_depth > 0 && last2 != 0xFFFFFFFF && mf.insts[last1].sub == x::CC_NE && mf.insts[last2].op == m::MI_CMP_RI {
                    let i2 = mf.insts[last2];
                    let imm = if i2.imm_idx as usize < mf.imm_pool.len() {
                        mf.imm_pool[i2.imm_idx as usize]
                    } else {
                        i2.disp as i64
                    };
                    if imm != 0 && imm != -1 {
                        is_latch_cand[b] = true;
                    }
                }
            }
            if nl != m::NONE_BLK {
                s_fall[b] = nl;
                impl_fall[b] = nl;
                in_deg[nl as usize] += 1;
            }
        } else if op1 == m::MI_RET || op1 == m::MI_TAILCALL || op1 == m::MI_TRAP || op1 == m::MI_JTBL {} else if op1 == m::MI_CALL && mf.insts[last1].imm_idx as usize < mf.calls.len() && mf.calls[mf.insts[last1].imm_idx as usize].is_noret {} else if nl != m::NONE_BLK {
            s_jmp[b] = nl;
            impl_fall[b] = nl;
            in_deg[nl as usize] += 1;
        }
    }
    for k in 0..mf.jt_targets.len() {
        let t = mf.jt_targets[k];
        if t != m::NONE_BLK && t as usize < nblk {
            in_deg[t as usize] += 1;
            is_live[t as usize] = true;
        }
    }
    for k in 0..mf.jtbls.len() {
        let db = mf.jtbls[k].def_blk;
        if db != m::NONE_BLK && db as usize < nblk {
            in_deg[db as usize] += 1;
            is_live[db as usize] = true;
        }
    }
    for b in 1..nblk {
        if in_deg[b] > 0 {
            is_live[b] = true;
        }
    }

    let mut is_loop_hdr = Vector::<bool>::new();
    is_loop_hdr.resize_default(nblk);
    for b in 0..nblk {
        if !is_live[b] {
            continue;
        }
        let ld = mf.blocks[b].loop_depth;
        if ld == 0 || (mf.blocks[b].flags & BLOCK_RARE) != 0 {
            continue;
        }
        let ss: [u32; 3] = [s_jmp[b], s_jcc[b], s_fall[b]];
        for si in 0..3usize {
            let h = ss[si] as usize;
            if h > 0 && h <= b && is_live[h] && mf.blocks[h].loop_depth == ld && (mf.blocks[h].flags & BLOCK_RARE) == 0 {
                is_loop_hdr[h] = true;
            }
        }
    }

    let mut skip_to = Vector::<u32>::with_capacity(nblk);
    let mut skip_defer_end = Vector::<bool>::new();
    let mut defer_edge = Vector::<u32>::with_capacity(nblk);
    let mut is_defer_edge = Vector::<bool>::new();
    skip_defer_end.resize_default(nblk);
    is_defer_edge.resize_default(nblk);
    for _ in 0..nblk {
        skip_to.push(m::NONE_BLK);
        defer_edge.push(m::NONE_BLK);
    }
    let mut any_tri = false;
    let mut b_scan: usize = 0;
    while b_scan < nblk {
        let cur = b_scan;
        b_scan += 1;
        if !is_live[cur] || (mf.blocks[cur].flags & m::MBF_FLAGS_OUT) != 0 {
            continue;
        }
        if cur > 0 && cur + 1 < nblk && in_deg[cur] == 1 && s_jcc[cur] == m::NONE_BLK {
            let p = cur - 1;
            let h = cur + 1;
            if is_live[p] && impl_fall[p] as usize == cur && s_jcc[p] as usize == h && is_loop_hdr[h] && mf.blocks[cur].loop_depth < mf.blocks[h].loop_depth && zone[p] == zone[cur] && zone[h] == zone[cur] && (mf.blocks[p].flags & m::MBF_FLAGS_OUT) == 0 && (s_jmp[cur] as usize == h || impl_fall[cur] as usize == h) {
                let mut nlive_c: u32 = 0;
                for ii in mf.blocks[cur].lo as usize..mf.blocks[cur].hi as usize {
                    if (mf.insts[ii].fl & m::MIF_DEAD) == 0 {
                        nlive_c += 1;
                    }
                }
                if nlive_c <= 8 {
                    let hld = mf.blocks[h].loop_depth;
                    let hz = zone[h];
                    let mut lend = nblk;
                    for m in h + 1..nblk {
                        if !is_live[m] {
                            continue;
                        }
                        if zone[m] != hz || mf.blocks[m].loop_depth < hld {
                            lend = m;
                            break;
                        }
                    }
                    is_defer_edge[p] = true;
                    defer_edge[p] = if lend < nblk && zone[lend] == hz {
                        lend as u32
                    } else {
                        m::NONE_BLK
                    };
                    any_tri = true;
                    continue;
                }
            }
        }
        if cur > 0 && in_deg[cur] == 1 && s_jmp[cur] != m::NONE_BLK && impl_fall[cur] == m::NONE_BLK && s_jcc[cur] == m::NONE_BLK {
            let tj = s_jmp[cur] as usize;
            let p = cur - 1;
            if tj > cur + 1 && tj < nblk && tj - cur <= 24 && !is_loop_hdr[tj] && in_deg[tj] >= 2 && is_live[p] && impl_fall[p] as usize == cur && s_jcc[p] as usize == cur + 1 && zone[p] == zone[cur] && zone[tj] == zone[cur] && mf.blocks[tj].loop_depth == mf.blocks[cur].loop_depth {
                let mut nlive_c: u32 = 0;
                for ii in mf.blocks[cur].lo as usize..mf.blocks[cur].hi as usize {
                    if (mf.insts[ii].fl & m::MIF_DEAD) == 0 {
                        nlive_c += 1;
                    }
                }
                if nlive_c <= 8 {
                    let z = zone[cur];
                    let ld = mf.blocks[cur].loop_depth;
                    let mut ok_b = true;
                    for m in cur + 1..tj {
                        if !is_live[m] {
                            continue;
                        }
                        if zone[m] != z || mf.blocks[m].loop_depth < ld || (mf.blocks[m].flags & m::MBF_FLAGS_OUT) != 0 {
                            ok_b = false;
                            break;
                        }
                        let mut int_in: u32 = if m == cur + 1 {
                            1
                        } else {
                            0
                        };
                        for k2 in cur + 1..tj {
                            if !is_live[k2] {
                                continue;
                            }
                            if s_jmp[k2] as usize == m {
                                int_in += 1;
                            }
                            if s_jcc[k2] as usize == m {
                                int_in += 1;
                            }
                            if s_fall[k2] as usize == m {
                                int_in += 1;
                            }
                        }
                        if int_in != in_deg[m] {
                            ok_b = false;
                            break;
                        }
                    }
                    if ok_b {
                        skip_to[cur] = tj as u32;
                        skip_defer_end[cur] = true;
                        any_tri = true;
                        b_scan = tj;
                        continue;
                    }
                }
            }
        }
        if !is_latch_cand[cur] || s_jcc[cur] == m::NONE_BLK || impl_fall[cur] == m::NONE_BLK {
            continue;
        }
        let tf = impl_fall[cur] as usize;
        let tj = s_jcc[cur] as usize;
        if tf <= cur || tj <= tf || tj - tf > 12 || in_deg[tf] != 1 || in_deg[tj] < 2 {
            continue;
        }
        let z = zone[cur];
        let ld = mf.blocks[cur].loop_depth;
        if zone[tf] != z || zone[tj] != z || mf.blocks[tf].loop_depth != ld || mf.blocks[tj].loop_depth != ld {
            continue;
        }
        let is_back = s_jcc[tj] != m::NONE_BLK && s_jcc[tj] as usize <= cur || s_jmp[tj] != m::NONE_BLK && s_jmp[tj] as usize <= cur;
        if !is_back {
            continue;
        }
        let mut ok = true;
        let mut rejoins = false;
        for m in tf..tj {
            if !is_live[m] {
                continue;
            }
            if zone[m] != z || mf.blocks[m].loop_depth < ld || (mf.blocks[m].flags & m::MBF_FLAGS_OUT) != 0 {
                ok = false;
                break;
            }
            if s_jmp[m] as usize == tj || s_fall[m] as usize == tj || s_jcc[m] as usize == tj {
                rejoins = true;
            }
        }
        if ok && rejoins {
            skip_to[cur] = tj as u32;
            any_tri = true;
            b_scan = tj;
        }
    }
    if !any_tri {
        clean_fallthrough_branches(mf);
        return;
    }

    let mut order = Vector::<u32>::with_capacity(nblk);
    let mut placed = Vector::<bool>::new();
    placed.resize_default(nblk);
    let mut def_lo = Vector::<u32>::new();
    let mut def_hi = Vector::<u32>::new();
    let mut def_latch = Vector::<u32>::new();

    for z in 0..2u8 {
        let mut b: usize = 0;
        while b < nblk {
            if zone[b] != z || placed[b] {
                b += 1;
                continue;
            }
            placed[b] = true;
            order.push(b as u32);
            if skip_to[b] != m::NONE_BLK {
                let tj = skip_to[b] as usize;
                if skip_defer_end[b] {
                    def_lo.push((b + 1) as u32);
                    def_hi.push(tj as u32);
                    def_latch.push(m::NONE_BLK);
                    b = tj;
                    continue;
                }
                let tf = impl_fall[b] as usize;
                for g in b + 1..tf {
                    if !placed[g] && zone[g] == z {
                        placed[g] = true;
                        order.push(g as u32);
                    }
                }
                def_lo.push(tf as u32);
                def_hi.push(tj as u32);
                def_latch.push(tj as u32);
                b = tj;
                continue;
            }
            if def_lo.len() != 0 {
                let mut k: usize = 0;
                while k < def_lo.len() {
                    if def_latch[k] != m::NONE_BLK && def_latch[k] as usize <= b {
                        let lo = def_lo[k] as usize;
                        let hi = def_hi[k] as usize;
                        for m in lo..hi {
                            if !placed[m] && zone[m] == z {
                                placed[m] = true;
                                order.push(m as u32);
                            }
                        }
                        let _ = def_lo.remove(k);
                        let _ = def_hi.remove(k);
                        let _ = def_latch.remove(k);
                    } else {
                        k += 1;
                    }
                }
            }
            if is_defer_edge[b] && b + 1 < nblk && !placed[b + 1] && zone[b + 1] == z {
                def_lo.push((b + 1) as u32);
                def_hi.push((b + 2) as u32);
                def_latch.push(defer_edge[b]);
                b += 2;
                continue;
            }
            b += 1;
        }
        for k in 0..def_lo.len() {
            let lo = def_lo[k] as usize;
            let hi = def_hi[k] as usize;
            for m in lo..hi {
                if !placed[m] && zone[m] == z {
                    placed[m] = true;
                    order.push(m as u32);
                }
            }
        }
        def_lo.truncate(0);
        def_hi.truncate(0);
        def_latch.truncate(0);
    }
    if order.len() != nblk {
        return;
    }
    let mut changed = false;
    for i in 0..nblk {
        if order[i] as usize != i {
            changed = true;
            break;
        }
    }
    if !changed {
        clean_fallthrough_branches(mf);
        return;
    }
    let mut old_to_new = Vector::<u32>::new();
    old_to_new.resize_default(nblk);
    for i in 0..nblk {
        old_to_new[order[i] as usize] = i as u32;
    }
    let mut new_next_live = Vector::<u32>::with_capacity(nblk);
    for _ in 0..nblk {
        new_next_live.push(m::NONE_BLK);
    }
    let mut cnl: u32 = m::NONE_BLK;
    let mut ni = nblk;
    while ni > 0 {
        ni -= 1;
        new_next_live[ni] = cnl;
        let ob = order[ni] as usize;
        if is_live[ob] {
            let blk = mf.blocks[ob];
            let mut any = false;
            for k in blk.lo as usize..blk.hi as usize {
                if (mf.insts[k].fl & m::MIF_DEAD) == 0 {
                    any = true;
                    break;
                }
            }
            if any || impl_fall[ob] != m::NONE_BLK && old_to_new[impl_fall[ob] as usize] != cnl {
                cnl = ni as u32;
            }
        }
    }
    let mut new_blocks = Vector::<m::MBlock>::with_capacity(nblk);
    let mut new_insts = Vector::<m::MInst>::with_capacity(mf.insts.len() + nblk / 8);
    for i in 0..nblk {
        let ob = order[i] as usize;
        let mut blk = mf.blocks[ob];
        let nlo = new_insts.len() as u32;
        for k in blk.lo as usize..blk.hi as usize {
            let mut ins = mf.insts[k];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if (ins.op == m::MI_JMP || ins.op == m::MI_JCC) && ins.disp >= 0 && ins.disp as usize < nblk {
                ins.disp = old_to_new[ins.disp as usize] as i32;
            }
            new_insts.push(ins);
        }
        let ofall = impl_fall[ob];
        if ofall != m::NONE_BLK {
            let nfall = old_to_new[ofall as usize];
            if nfall != new_next_live[i] {
                let mut ji = m::minit(m::MI_JMP, 0);
                ji.disp = nfall as i32;
                new_insts.push(ji);
            }
        }
        blk.lo = nlo;
        blk.hi = new_insts.len() as u32;
        if blk.succ0 != m::NONE_BLK && blk.succ0 as usize < nblk {
            blk.succ0 = old_to_new[blk.succ0 as usize];
        }
        if blk.succ1 != m::NONE_BLK && blk.succ1 as usize < nblk {
            blk.succ1 = old_to_new[blk.succ1 as usize];
        }
        new_blocks.push(blk);
    }
    for k in 0..mf.jt_targets.len() {
        let t = mf.jt_targets[k];
        if t != m::NONE_BLK && t as usize < nblk {
            mf.jt_targets[k] = old_to_new[t as usize];
        }
    }
    for k in 0..mf.jtbls.len() {
        let db = mf.jtbls[k].def_blk;
        if db != m::NONE_BLK && db as usize < nblk {
            mf.jtbls.index_mut(k).def_blk = old_to_new[db as usize];
        }
    }
    mf.blocks = new_blocks;
    mf.insts = new_insts;
    clean_fallthrough_branches(mf);
}

pub(module) fn try_fold_mulx(
    mf: &mut m::MirFn,
    cfg: &m::MirCfg,
    lo: usize,
    hi: usize,
    idx: usize,
    flags_dead: bool,
    overwritten: &mut u64,
    cp_idx: &[usize; 48],
    cp_dst: &[u32; 48],
    cp_sz: &[u8; 48],
) bool {
    if !cfg.cpu.bmi2 || !flags_dead {
        return false;
    }
    let mut ins = mf.insts[idx];
    if ins.op != m::MI_IDIV || ins.sub != m::DIV_UMUL || ins.dst != m::NO_REG || ins.sz != 8 || ins.base == m::MEM_CONST || (ins.fl & m::MIF_VOLATILE) != 0 {
        return false;
    }
    let rax_dead = (*overwritten & rbit(x::RAX)) != 0;
    let rdx_dead = (*overwritten & rbit(x::RDX)) != 0;
    let use_cp_hi = cp_idx[x::RDX as usize] < hi && cp_sz[x::RDX as usize] >= 8 && is_gp(cp_dst[x::RDX as usize]) && cp_dst[x::RDX as usize] != x::RSP as u32;
    let use_cp_lo = cp_idx[x::RAX as usize] < hi && cp_sz[x::RAX as usize] >= 8 && is_gp(cp_dst[x::RAX as usize]) && cp_dst[x::RAX as usize] != x::RSP as u32;
    let hi_live = !rdx_dead || use_cp_hi;
    let lo_live = !rax_dead || use_cp_lo;
    if !hi_live && !lo_live {
        mf.insts.index_mut(idx).fl |= m::MIF_DEAD;
        return true;
    }
    let mut hi_dst: u32 = if use_cp_hi {
        cp_dst[x::RDX as usize]
    } else {
        x::RDX
    };
    let mut lo_dst: u32 = if use_cp_lo {
        cp_dst[x::RAX as usize]
    } else {
        x::RAX
    };
    if hi_live && !lo_live {
        lo_dst = hi_dst;
    } else if !hi_live && lo_live {
        if lo_dst != x::RDX as u32 && rdx_dead {
            hi_dst = x::RDX;
        } else if lo_dst != x::RAX as u32 && rax_dead {
            hi_dst = x::RAX;
        } else {
            return false;
        }
    } else if hi_dst == lo_dst {
        return false;
    }

    let mut p_idx = idx;
    let mut has_p = false;
    let mut k = idx;
    while k > lo {
        k -= 1;
        if (mf.insts[k].fl & m::MIF_DEAD) == 0 {
            p_idx = k;
            has_p = true;
            break;
        }
    }
    let p_is_rax_cp = has_p && mf.insts[p_idx].op == m::MI_COPY && mf.insts[p_idx].dst == x::RAX as u32 && mf.insts[p_idx].sz >= 8 && is_gp(
        mf.insts[p_idx].src0,
    );
    let ins_reads_rdx = ins.src0 == x::RDX as u32 || ins.base == x::RDX as u32 || ins.idx == x::RDX as u32;
    if p_is_rax_cp && mf.insts[p_idx].src0 == x::RDX as u32 {
        if ins.src0 == x::RAX as u32 {
            ins.src0 = x::RDX;
        }
        if ins.base == x::RAX as u32 {
            ins.base = x::RDX;
        }
        if ins.idx == x::RAX as u32 {
            ins.idx = x::RDX;
        }
        mf.insts.index_mut(p_idx).fl |= m::MIF_DEAD;
    } else if ins.base == m::NO_REG && ins.src0 == x::RDX as u32 {
        if p_is_rax_cp {
            ins.src0 = mf.insts[p_idx].src0;
            mf.insts.index_mut(p_idx).fl |= m::MIF_DEAD;
        } else {
            ins.src0 = x::RAX;
        }
    } else if p_is_rax_cp && !ins_reads_rdx {
        if ins.src0 == x::RAX as u32 {
            ins.src0 = x::RDX;
        }
        if ins.base == x::RAX as u32 {
            ins.base = x::RDX;
        }
        if ins.idx == x::RAX as u32 {
            ins.idx = x::RDX;
        }
        mf.insts.index_mut(p_idx).dst = x::RDX;
    } else {
        return false;
    }

    if use_cp_hi {
        mf.insts.index_mut(cp_idx[x::RDX as usize]).fl |= m::MIF_DEAD;
    }
    if use_cp_lo {
        mf.insts.index_mut(cp_idx[x::RAX as usize]).fl |= m::MIF_DEAD;
    }
    ins.sub = DIV_MULX;
    ins.dst = hi_dst;
    ins.imm_idx = lo_dst;
    ins.fl &= ~m::MIF_WFLAGS;
    mf.insts[idx] = ins;
    *overwritten |= rbit(hi_dst) | rbit(lo_dst);
    *overwritten &= ~inst_reads_mask(mf, &ins, cfg);
    return true;
}

pub(module) fn try_fold_call_load(
    mf: &mut m::MirFn,
    cfg: &m::MirCfg,
    lo: usize,
    hi: usize,
    idx: usize,
    overwritten: u64,
) bool {
    let mut ins = mf.insts[idx];
    if ins.op != m::MI_CALL && ins.op != m::MI_TAILCALL || ins.imm_idx as usize >= mf.calls.len() {
        return false;
    }
    let mc = mf.calls[ins.imm_idx as usize];
    if !mc.is_indirect || !is_gp(ins.src0) || ins.base != m::NO_REG {
        return false;
    }
    let mut cur_reg = ins.src0;
    if (mc.arg_mask & rbit(cur_reg)) != 0 && !(ins.op == m::MI_TAILCALL && cur_reg == x::R11 as u32) {
        return false;
    }
    if ins.op == m::MI_CALL && ((overwritten | inst_writes_mask(mf, &ins)) & rbit(cur_reg)) == 0 {
        return false;
    }
    let sysv_csr = rbit(x::RBX) | rbit(x::RBP) | rbit(x::RSP) | rbit(x::R12) | rbit(x::R13) | 1u64 << 14 | 1u64 << 15;
    let mut written_between: u64 = 0;
    let mut rw_cur: u64 = 0;
    let mut saw_mem_w = false;
    let mut saw_out_w = false;
    let mut saw_spill_w = false;
    let mut copy_idx = hi;
    let mut steps: u32 = 0;
    let mut k = idx;
    while k > lo && steps < 16 {
        k -= 1;
        let p = mf.insts[k];
        if (p.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        steps += 1;
        let is_ld = (p.op == m::MI_LOAD || p.op == m::MI_SPILL_LD && (p.fl & m::MIF_FP) == 0) && p.dst == cur_reg && p.sz == 8 && (p.fl & (m::MIF_GOT | m::MIF_VOLATILE)) == 0 && p.base != m::MEM_CONST;
        if is_ld && (rw_cur & rbit(cur_reg)) == 0 {
            let mut mem_ok = true;
            if is_gp(p.base) && (written_between & rbit(p.base)) != 0 {
                mem_ok = false;
            }
            if is_gp(p.idx) && (written_between & rbit(p.idx)) != 0 {
                mem_ok = false;
            }
            if (p.base == m::MEM_RSP || p.base == m::MEM_SPILL || p.base == m::MEM_OUT) && (written_between & rbit(
                x::RSP,
            )) != 0 {
                mem_ok = false;
            }
            if p.base == m::MEM_FB && cfg.fb < 16 && (written_between & rbit(cfg.fb)) != 0 {
                mem_ok = false;
            }
            if p.base == m::MEM_RIP && (p.disp < 0 || p.disp as usize >= mf.syms.len() || mf.syms[p.disp as usize].is_got) {
                mem_ok = false;
            }
            if mc.has_al && (p.base == x::RAX as u32 || p.idx == x::RAX as u32 || p.base == m::MEM_FB && cfg.fb == x::RAX) {
                mem_ok = false;
            }
            if p.base == m::MEM_SPILL {
                if saw_spill_w {
                    mem_ok = false;
                }
            } else if p.base == m::MEM_OUT {
                if saw_mem_w || saw_out_w {
                    mem_ok = false;
                }
            } else if p.base == m::MEM_RSP {
                if saw_mem_w {
                    mem_ok = false;
                }
            } else if saw_mem_w {
                mem_ok = false;
            }
            if ins.op == m::MI_TAILCALL {
                if cfg.win || p.base == m::MEM_RSP || p.base == m::MEM_FB || p.base == m::MEM_SPILL || p.base == m::MEM_OUT {
                    mem_ok = false;
                }
                if is_gp(p.base) && (sysv_csr & rbit(p.base)) != 0 || is_gp(p.idx) && (sysv_csr & rbit(p.idx)) != 0 {
                    mem_ok = false;
                }
            }
            if mem_ok {
                if p.op == m::MI_SPILL_LD {
                    ins.base = m::MEM_SPILL;
                    ins.idx = m::NO_REG;
                    ins.scale = 0;
                    ins.disp = p.disp;
                    ins.fl |= m::MIF_SPILL_FOLDED;
                } else {
                    ins.base = p.base;
                    ins.idx = p.idx;
                    ins.scale = p.scale;
                    ins.disp = p.disp;
                }
                ins.src0 = m::NO_REG;
                mf.insts[idx] = ins;
                mf.insts.index_mut(k).fl |= m::MIF_DEAD;
                if copy_idx < hi {
                    mf.insts.index_mut(copy_idx).fl |= m::MIF_DEAD;
                }
                return true;
            }
            return false;
        }
        if copy_idx == hi && p.op == m::MI_COPY && p.dst == cur_reg && p.sz >= 8 && is_gp(p.src0) && (rw_cur & rbit(
            cur_reg,
        )) == 0 && (mc.arg_mask & rbit(p.src0)) == 0 && (ins.op == m::MI_TAILCALL || ((overwritten | inst_writes_mask(
            mf,
            &ins,
        )) & rbit(p.src0)) != 0) {
            copy_idx = k;
            cur_reg = p.src0;
            written_between |= inst_writes_mask(mf, &p);
            rw_cur |= inst_reads_mask(mf, &p, cfg) | inst_writes_mask(mf, &p);
            continue;
        }
        if p.op == m::MI_CALL || p.op == m::MI_TAILCALL || p.op == m::MI_ASM || p.op == m::MI_ATOMIC || p.op == m::MI_FENCE || p.op == m::MI_SYS || (p.fl & m::MIF_VOLATILE) != 0 {
            break;
        }
        if p.op == m::MI_SPILL_ST {
            saw_spill_w = true;
        } else if p.op == m::MI_STORE || p.op == m::MI_STOREI || p.op == m::MI_FP_STORE || p.op == m::MI_RMW_MR || p.op == m::MI_RMW_MI || p.op == m::MI_SIMD {
            if p.base == m::MEM_SPILL {
                saw_spill_w = true;
            } else if p.base == m::MEM_OUT {
                saw_out_w = true;
            } else {
                saw_mem_w = true;
            }
        }
        let pw = inst_writes_mask(mf, &p);
        written_between |= pw;
        rw_cur |= inst_reads_mask(mf, &p, cfg) | pw;
    }
    return false;
}

pub(module) fn try_fold_shrd(mf: &mut m::MirFn, cfg: &m::MirCfg, lo: usize, idx: usize, ov_after: u64, flags_dead: bool) bool {
    if !flags_dead {
        return false;
    }
    let ins = mf.insts[idx];
    if ins.op != m::MI_ALU_RR || ins.sub != x::OR as u8 || ins.sz != 8 || !is_gp(ins.dst) || !is_gp(ins.src1) || ins.dst != ins.src0 || ins.dst == ins.src1 {
        return false;
    }
    let ra = ins.dst;
    let rb = ins.src1;
    let pair_mask = rbit(ra) | rbit(rb);
    let mut s1_idx: usize = 0xFFFFFFFF;
    let mut s2_idx: usize = 0xFFFFFFFF;
    let mut rw_mask: u64 = 0;
    let mut steps: u32 = 0;
    let mut k = idx;
    while k > lo && steps < 6 {
        k -= 1;
        let p = mf.insts[k];
        if (p.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        steps += 1;
        let prw = inst_reads_mask(mf, &p, cfg) | inst_writes_mask(mf, &p);
        let is_sh = p.op == m::MI_SHIFT_RI && p.sz == 8 && (p.sub == x::SHR as u8 || p.sub == x::SHL as u8) && p.dst == p.src0 && (p.dst == ra || p.dst == rb);
        if is_sh && (rw_mask & rbit(p.dst)) == 0 {
            if s1_idx == 0xFFFFFFFF {
                s1_idx = k;
                rw_mask |= prw;
                continue;
            } else if p.dst != mf.insts[s1_idx].dst && p.sub != mf.insts[s1_idx].sub {
                s2_idx = k;
                break;
            }
        }
        if (prw & pair_mask) != 0 {
            break;
        }
        rw_mask |= prw;
    }
    if s1_idx == 0xFFFFFFFF || s2_idx == 0xFFFFFFFF {
        return false;
    }
    let i1 = mf.insts[s1_idx];
    let (shr_idx, shl_idx) = if i1.sub == x::SHR as u8 {
        (s1_idx, s2_idx)
    } else {
        (s2_idx, s1_idx)
    };
    let s_shr = mf.insts[shr_idx];
    let s_shl = mf.insts[shl_idx];
    let k_shr = imm_of(mf, &s_shr) & 63;
    let k_shl = imm_of(mf, &s_shl) & 63;
    if k_shr <= 0 || k_shr >= 64 || k_shr + k_shl != 64 {
        return false;
    }
    let r_shr = s_shr.dst;
    let r_shl = s_shl.dst;
    if ins.dst == r_shr && (ov_after & rbit(r_shl)) != 0 {
        let mut shrd = m::minit(m::MI_SHIFT_RI, 8);
        shrd.sub = SHIFT_SHRD;
        shrd.dst = r_shr;
        shrd.src0 = r_shr;
        shrd.src1 = r_shl;
        shrd.disp = k_shr as i32;
        shrd.imm_idx = mf.push_imm(k_shr);
        shrd.fl = m::MIF_TIED | m::MIF_WFLAGS;
        shrd.line_idx = ins.line_idx;
        mf.insts.index_mut(shr_idx).fl |= m::MIF_DEAD;
        mf.insts.index_mut(shl_idx).fl |= m::MIF_DEAD;
        mf.insts[idx] = shrd;
        return true;
    }
    if ins.dst == r_shl && (ov_after & rbit(r_shr)) != 0 {
        let mut shrd = m::minit(m::MI_SHIFT_RI, 8);
        shrd.sub = SHIFT_SHRD;
        shrd.dst = r_shr;
        shrd.src0 = r_shr;
        shrd.src1 = r_shl;
        shrd.disp = k_shr as i32;
        shrd.imm_idx = mf.push_imm(k_shr);
        shrd.fl = m::MIF_TIED | m::MIF_WFLAGS;
        shrd.line_idx = s_shr.line_idx;
        let mut cp = m::minit(m::MI_COPY, 8);
        cp.dst = r_shl;
        cp.src0 = r_shr;
        cp.line_idx = ins.line_idx;
        mf.insts[shr_idx] = shrd;
        mf.insts.index_mut(shl_idx).fl |= m::MIF_DEAD;
        mf.insts[idx] = cp;
        return true;
    }
    return false;
}

const fn flag_users_only(mf: &m::MirFn, start: usize, hi: usize, flags_live_out: bool, zf_only: bool) bool {
    let mut ended = false;
    for j in start..hi {
        let u = mf.insts[j];
        if (u.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        if inst_reads_flags(&u) {
            let cc_op = u.op == m::MI_JCC || u.op == m::MI_CMOV_RR || u.op == m::MI_CMOV_RM || u.op == m::MI_SETCC;
            let cc_ok = if zf_only {
                u.sub == x::CC_E as u8 || u.sub == x::CC_NE as u8
            } else {
                is_zf_sf_pf_cc(u.sub)
            };
            if !cc_op || !cc_ok {
                return false;
            }
        }
        if inst_writes_flags(&u) || u.op == m::MI_RET || u.op == m::MI_TRAP || u.op == m::MI_TAILCALL || u.op == m::MI_JTBL {
            ended = true;
            break;
        }
    }
    return ended || !flags_live_out;
}

pub(module) fn try_fuse_alu_cmp(
    mf: &mut m::MirFn,
    hi: usize,
    idx: usize,
    next_idx: usize,
    ov_after_next: u64,
    flags_live_out: bool,
) i32 {
    if next_idx >= hi {
        return 0;
    }
    let ins = mf.insts[idx];
    let nxt = mf.insts[next_idx];
    if ins.sz < 4 || !is_gp(ins.dst) {
        return 0;
    }
    let is_alu_step = ins.op == m::MI_ALU_RI && (ins.sub == x::SUB as u8 || ins.sub == x::ADD as u8) && ins.dst == ins.src0;
    let is_lea_step = ins.op == m::MI_LEA && is_gp(ins.base) && ins.idx == m::NO_REG;
    if (is_alu_step || is_lea_step) && nxt.op == m::MI_CMP_RI && nxt.src0 == ins.dst && nxt.sz == ins.sz && (ov_after_next & rbit(
        ins.dst,
    )) != 0 {
        if flag_users_only(mf, next_idx + 1, hi, flags_live_out, true) {
            let c_cmp = imm_of(mf, &nxt);
            let delta = if is_alu_step {
                let c_alu = imm_of(mf, &ins);
                if ins.sub == x::SUB as u8 {
                    c_alu
                } else {
                    -c_alu
                }
            } else {
                -(ins.disp as i64)
            };
            let sum = c_cmp as i128 + delta;
            let fits = if ins.sz == 4 {
                true
            } else {
                sum >= -2147483648i128 && sum <= 2147483647i128
            };
            if fits {
                let nv = if ins.sz == 4 {
                    (sum as i32) as i64
                } else {
                    sum as i64
                };
                if is_lea_step {
                    mf.insts.index_mut(next_idx).src0 = ins.base;
                }
                mf.insts.index_mut(next_idx).imm_idx = mf.push_imm(nv);
                mf.insts.index_mut(next_idx).disp = nv as i32;
                mf.insts.index_mut(idx).fl |= m::MIF_DEAD;
                return 1;
            }
        }
    }
    if is_lea_step && ins.dst == ins.base && ins.disp != 0 && nxt.sz == ins.sz {
        let is_zcmp = nxt.op == m::MI_CMP_RI && nxt.src0 == ins.dst && imm_of(mf, &nxt) == 0 || nxt.op == m::MI_TEST_RR && nxt.src0 == ins.dst && nxt.src1 == ins.dst;
        if is_zcmp && flag_users_only(mf, next_idx + 1, hi, flags_live_out, false) {
            let mut alu = m::minit(m::MI_ALU_RI, ins.sz);
            if ins.disp < 0 && ins.disp > -2147483648 {
                alu.sub = x::SUB as u8;
                alu.disp = -ins.disp;
                alu.imm_idx = mf.push_imm(-ins.disp);
            } else {
                alu.sub = x::ADD as u8;
                alu.disp = ins.disp;
                alu.imm_idx = mf.push_imm(ins.disp);
            }
            alu.dst = ins.dst;
            alu.src0 = ins.dst;
            alu.fl = m::MIF_TIED | m::MIF_WFLAGS;
            alu.line_idx = ins.line_idx;
            mf.insts[idx] = alu;
            mf.insts.index_mut(next_idx).fl |= m::MIF_DEAD;
            return 2;
        }
    }
    return 0;
}

pub(module) fn forward_mem_gp(
    mf: &mut m::MirFn,
    i: usize,
    ins: &mut m::MInst,
    r: u32,
    ss: u8,
    z32: u32,
    allow_alu: bool,
) bool {
    if ins.op == m::MI_LOAD && is_gp(ins.dst) && ins.sz >= 4 && ss >= ins.sz {
        if ins.dst == r {
            if ins.sz >= 8 || (z32 & 1u32 << r) != 0 {
                mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                return true;
            }
            ins.op = m::MI_MOVZX;
            ins.src0 = r;
            ins.sub = 4;
            ins.sz = 8;
            ins.base = m::NO_REG;
            ins.idx = m::NO_REG;
            ins.disp = 0;
            mf.insts[i] = *ins;
        } else {
            ins.op = m::MI_COPY;
            ins.src0 = r;
            ins.base = m::NO_REG;
            ins.idx = m::NO_REG;
            ins.disp = 0;
            mf.insts[i] = *ins;
        }
    } else if ins.op == m::MI_CMP_RM && ss >= ins.sz {
        if is_gp(ins.src0) {
            ins.op = m::MI_CMP_RR;
            ins.src1 = r;
            ins.base = m::NO_REG;
            ins.idx = m::NO_REG;
            ins.disp = 0;
            mf.insts[i] = *ins;
        } else if ins.src0 == m::NO_REG && ins.imm_idx != m::NO_REG {
            ins.op = m::MI_CMP_RI;
            ins.src0 = r;
            ins.base = m::NO_REG;
            ins.idx = m::NO_REG;
            ins.disp = imm_of(mf, ins) as i32;
            mf.insts[i] = *ins;
        }
    } else if ins.op == m::MI_TEST_RM && ss >= ins.sz {
        if is_gp(ins.src0) {
            ins.op = m::MI_TEST_RR;
            ins.src1 = r;
            ins.base = m::NO_REG;
            ins.idx = m::NO_REG;
            ins.disp = 0;
            mf.insts[i] = *ins;
        } else if ins.src0 == m::NO_REG && ins.imm_idx != m::NO_REG {
            ins.op = m::MI_TEST_RI;
            ins.src0 = r;
            ins.base = m::NO_REG;
            ins.idx = m::NO_REG;
            ins.disp = imm_of(mf, ins) as i32;
            mf.insts[i] = *ins;
        }
    } else if ins.op == m::MI_MOVZX_M && is_gp(ins.dst) && ss >= ins.sub {
        ins.op = m::MI_MOVZX;
        ins.src0 = r;
        ins.base = m::NO_REG;
        ins.idx = m::NO_REG;
        ins.disp = 0;
        mf.insts[i] = *ins;
    } else if ins.op == m::MI_MOVSX_M && is_gp(ins.dst) && ss >= ins.sub {
        ins.op = m::MI_MOVSX;
        ins.src0 = r;
        ins.base = m::NO_REG;
        ins.idx = m::NO_REG;
        ins.disp = 0;
        mf.insts[i] = *ins;
    } else if allow_alu && ins.op == m::MI_ALU_RM && ss >= ins.sz && is_gp(ins.dst) {
        ins.op = m::MI_ALU_RR;
        ins.src1 = r;
        ins.base = m::NO_REG;
        ins.idx = m::NO_REG;
        ins.disp = 0;
        mf.insts[i] = *ins;
    }
    return false;
}

pub(module) const fn transfer_gp_aliases(
    regs: &mut [u32; 4],
    szs: &[u8; 4],
    n: usize,
    wr: u64,
    copy_of: &[u32; 48],
    copy_full: &[bool; 48],
) {
    for k in 0..n {
        let rr = regs[k];
        if rr < 16 && (wr & 1u64 << rr as u64) != 0 {
            let need_full = szs[k] > 4;
            let mut repl = m::NO_REG;
            let c0 = copy_of[rr as usize];
            if c0 < 16 && (wr & 1u64 << c0 as u64) == 0 && (!need_full || copy_full[rr as usize]) {
                repl = c0;
            } else {
                for r in 0..16usize {
                    if copy_of[r] == rr && (wr & 1u64 << r as u64) == 0 && (!need_full || copy_full[r]) {
                        repl = r as u32;
                        break;
                    }
                }
            }
            regs[k] = repl;
        }
    }
}

const fn z32_prop_edge(
    mf: &m::MirFn,
    src_after: bool,
    tgt: usize,
    z: u32,
    in_z32: &mut Vector<u32>,
    seen: &mut Vector<bool>,
    changed: &mut bool,
) {
    if tgt == 0 || tgt >= mf.blocks.len() {
        return;
    }
    let tgt_after = (mf.blocks[tgt].flags & m::MBF_AFTER) != 0;
    let ez = if src_after != tgt_after {
        0u32
    } else {
        z
    };
    if !seen[tgt] {
        seen[tgt] = true;
        in_z32[tgt] = ez;
        *changed = true;
    } else if (in_z32[tgt] & ez) != in_z32[tgt] {
        in_z32[tgt] &= ez;
        *changed = true;
    }
}

pub(module) fn compute_blk_in_z32(mf: &m::MirFn) Vector<u32> {
    let nblk = mf.blocks.len();
    let mut in_z32 = Vector::<u32>::new();
    in_z32.resize_default(nblk);
    if nblk < 2 {
        return in_z32;
    }
    let mut seen = Vector::<bool>::new();
    seen.resize_default(nblk);
    seen[0] = true;
    let mut changed = true;
    let mut iter: u32 = 0;
    while changed && iter < 16 {
        changed = false;
        iter += 1;
        for b in 0..nblk {
            if !seen[b] {
                continue;
            }
            let blk = mf.blocks[b];
            let src_after = (blk.flags & m::MBF_AFTER) != 0;
            let lo = blk.lo as usize;
            let hi = blk.hi as usize;
            if lo > hi || hi > mf.insts.len() {
                continue;
            }
            let mut z = in_z32[b];
            let mut last_op = m::MI_NOP;
            let mut noret_call = false;
            for i in lo..hi {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                last_op = ins.op;
                noret_call = ins.op == m::MI_CALL && ins.imm_idx as usize < mf.calls.len() && mf.calls[ins.imm_idx as usize].is_noret;
                if ins.op == m::MI_JCC && ins.disp >= 0 && ins.disp as usize < nblk {
                    z32_prop_edge(mf, src_after, ins.disp as usize, z, &mut in_z32, &mut seen, &mut changed);
                }
                let prev_z = z;
                let wr_z = inst_writes_mask(mf, &ins);
                if wr_z != 0 {
                    z &= ~(wr_z as u32 & 0xFFFFu32);
                }
                if inst_produces_z32(mf, &ins, prev_z) {
                    z |= 1u32 << ins.dst;
                }
                if ins.op == m::MI_JMP && ins.disp >= 0 && ins.disp as usize < nblk {
                    z32_prop_edge(mf, src_after, ins.disp as usize, z, &mut in_z32, &mut seen, &mut changed);
                } else if ins.op == m::MI_JTBL && ins.imm_idx as usize < mf.jtbls.len() {
                    let jtbl = mf.jtbls[ins.imm_idx as usize];
                    if jtbl.def_blk != m::NONE_BLK {
                        z32_prop_edge(mf, src_after, jtbl.def_blk as usize, z, &mut in_z32, &mut seen, &mut changed);
                    }
                    let lo_t = jtbl.tgt_lo as usize;
                    let hi_t = lo_t + jtbl.tgt_len as usize;
                    if hi_t <= mf.jt_targets.len() {
                        for q in lo_t..hi_t {
                            z32_prop_edge(
                                mf,
                                src_after,
                                mf.jt_targets[q] as usize,
                                z,
                                &mut in_z32,
                                &mut seen,
                                &mut changed,
                            );
                        }
                    }
                }
            }
            if b + 1 < nblk && last_op != m::MI_JMP && last_op != m::MI_RET && last_op != m::MI_TRAP && last_op != m::MI_TAILCALL && last_op != m::MI_JTBL && !noret_call {
                z32_prop_edge(mf, src_after, b + 1, z, &mut in_z32, &mut seen, &mut changed);
            }
        }
    }
    if changed {
        for b in 0..nblk {
            in_z32[b] = 0;
        }
    }
    return in_z32;
}
