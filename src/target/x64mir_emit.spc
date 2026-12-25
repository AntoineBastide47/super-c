// Post-RA x86-64 MIR edit application, post-RA MIR peepholes, and linear `x64::Code` emitter
// (`target::x64mir_emit`).
import lir::ir as *;
import codegen::obj as ob;
import codegen::place as place;
import codegen::greedy_ra as gra;
import target::x64 as x;
import target::x64mir as m;
import target::x64mir_simd as xsimd;
import target::assembler as asmr;
import target::intrin as intrin;

const TAIL_REG: u32 = 0xFFFFFF00;

// ---- Physical/virtual register & operand predicates ----

const fn is_vreg(r: u32) bool {
    return r >= m::VREG_BASE && r < m::MEM_OUT;
}

const fn is_phys(r: u32) bool {
    return r < m::VREG_BASE;
}

const fn is_gp(r: u32) bool {
    return r < m::FP_BASE;
}

const fn is_fp(r: u32) bool {
    return r >= m::FP_BASE && r < m::VREG_BASE;
}

// True for any explicit register operand (physical 0..31 or virtual 32..MEM_OUT-1),
// excluding `NO_REG` and memory base sentinels (`MEM_OUT..MEM_RSP`).
const fn is_reg_op(r: u32) bool {
    return r < m::MEM_OUT;
}

const fn rbit(r: u32) u64 {
    return if r < m::VREG_BASE {
        1u64 << r as u64
    } else {
        0u64
    };
}

const fn imm_of(mf: &m::MirFn, ins: &m::MInst) i64 {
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

const fn mirror_cc(cc: u8) u8 {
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

const fn is_alu_commutative(sub: u8) bool {
    return sub == x::ADD as u8 || sub == x::OR as u8 || sub == x::ADC as u8 || sub == x::AND as u8 || sub == x::XOR as u8;
}

const fn is_fp_commutative(sub: u8) bool {
    return switch sub {
        m::FP_ADD | m::FP_MUL | m::FP_PCMPEQB | m::FP_PMINUB | m::FP_PAND | m::FP_POR | m::FP_PXOR | m::FP_PADDB | m::FP_PADDW | m::FP_PADDD | m::FP_PADDQ | m::FP_PCMPEQW | m::FP_PCMPEQD | m::FP_PMAXUB | m::FP_PMINSW | m::FP_PMAXSW => true,
        _ => false,
    };
}

const TIED_ALWAYS_MASK: u64 = 1u64 << m::MI_ALU_RR | 1u64 << m::MI_ALU_RI | 1u64 << m::MI_ALU_RM | 1u64 << m::MI_UNARY | 1u64 << m::MI_SHIFT_RI | 1u64 << m::MI_SHIFT_CL | 1u64 << m::MI_IMUL_RR | 1u64 << m::MI_IMUL_RM | 1u64 << m::MI_CMOV_RR | 1u64 << m::MI_CMOV_RM | 1u64 << m::MI_FMA;

const fn is_tied_op(op: u8, sub: u8) bool {
    if op >= 64 {
        return false;
    }
    if (TIED_ALWAYS_MASK >> op as u64 & 1) != 0 {
        return true;
    }
    if op == m::MI_FP_ALU_RR || op == m::MI_FP_ALU_RM {
        return sub != m::FP_SQRT && sub != m::FP_PSHUFD && sub != m::FP_PSHUFLW;
    }
    if op == m::MI_BIT {
        return sub == m::BIT_BTC_RI;
    }
    if op == m::MI_FP_CVT {
        return sub == m::CVT_SPLAT_FP;
    }
    return op == m::MI_ATOMIC && (sub == m::AT_XCHG || sub == m::AT_XADD);
}

// ============================================================================
// 1. Apply RA edits & rewrite virtual registers to physical registers
// ============================================================================

fn emit_before_edit(mf: &m::MirFn, ra_res: &gra::RaResult, e: gra::RaEdit, line_idx: u16, out: &mut Vector<m::MInst>) bool {
    if e.kind == gra::EDIT_STORE_BEFORE {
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
        // `e.vreg` from `greedy_ra` is always a 0-based vreg index (`0..mf.nvregs`).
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
            } else if mf.uses_zmm {
                64u8
            } else if mf.uses_ymm {
                32u8
            } else {
                16u8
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

fn emit_after_edit(mf: &m::MirFn, ra_res: &gra::RaResult, e: gra::RaEdit, line_idx: u16, out: &mut Vector<m::MInst>) bool {
    if e.kind == gra::EDIT_STORE {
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

/// Rewrite virtual-register `mf` into physical-register `mf` by applying `ra_res` edits.
@noinline
pub(package) fn apply_ra(mf: &mut m::MirFn, ra_res: &gra::RaResult, cfg: &m::MirCfg) bool {
    let ninst = mf.insts.len();
    if ra_res.inst_rd.len() != ninst || ra_res.inst_wr.len() != ninst {
        return false;
    }
    mf.spill_bytes = ra_res.spill_bytes;
    mf.used_csr = ra_res.used_csr;
    mf.slot_off.truncate(0);
    mf.slot_off.extend_copy(&ra_res.slot_off);

    // Check if `ra_res.edits` is already sorted by `inst`; if not, stably sort edit indices.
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

    // Rematerialize spilled single-def `MI_LEA(dst=v, base=vb, idx=NO_REG, disp)` directly from `vb`'s
    // physical CSR `p` whenever `p` is exclusively owned by `vb` (defined once in block 0 and never
    // written anywhere else in the function, e.g. `self`, `pk`, `b`), eliminating spill stores/loads
    // before stack-slot coloring merges slots across unrelated vregs.
    let nv = mf.nvregs as usize;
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
        let new_lo = new_insts.len() as u32;
        for i in lo..hi {
            // Locate all edits attached to instruction `i`.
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

            // Phase 0: `EDIT_STORE_BEFORE` strictly precedes Phase 1 (`RELOAD`/`REMAT`/`COPY`).
            for k in e_lo..e_hi {
                let ei = if sorted {
                    k
                } else {
                    (order[k] & 0xFFFFFFFF) as usize
                };
                let e = ra_res.edits[ei];
                if e.kind == gra::EDIT_STORE_BEFORE {
                    if !emit_before_edit(mf, ra_res, e, line_idx, &mut new_insts) {
                        return false;
                    }
                }
            }

            // Phase 1: before-inst edits (RELOAD, REMAT, COPY) and scan at-inst edits.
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
                    if !emit_before_edit(mf, ra_res, e, line_idx, &mut new_insts) {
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

            // Phase 2: at-inst operand rewrite & fold.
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
                    if rp >= 4 {
                        return false;
                    }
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
                    if rp >= 4 {
                        return false;
                    }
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
                    if rp >= 4 {
                        return false;
                    }
                    let pr = rd_map[rp];
                    if pr < m::VREG_BASE as u8 {
                        ins.base = pr;
                    } else if is_vreg(ins.base) {
                        return false;
                    }
                    rp += 1;
                }
                if is_reg_op(ins.idx) {
                    if rp >= 4 {
                        return false;
                    }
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

                // Ensure two-address invariant `dst == src0` (preserving EFLAGS via pure copy if needed).
                if (is_tied_op(ins.op, ins.sub) || (ins.op == m::MI_SIMD || ins.op == m::MI_ASM && ins.sub == 1) && (ins.fl & m::MIF_TIED) != 0) && is_phys(
                    ins.dst,
                ) && is_phys(ins.src0) && ins.dst != ins.src0 {
                    let can_swap = ins.dst == ins.src1 && (ins.op == m::MI_ALU_RR && is_alu_commutative(ins.sub) || ins.op == m::MI_IMUL_RR || ins.op == m::MI_FP_ALU_RR && is_fp_commutative(
                        ins.sub,
                    ));
                    if can_swap {
                        let tmp = ins.src0;
                        ins.src0 = ins.src1;
                        ins.src1 = tmp;
                    } else if ins.dst != ins.src1 && ins.dst != ins.base && ins.dst != ins.idx && !(ins.op == m::MI_SHIFT_CL && ins.dst == x::RCX) {
                        // If `ins.src0` came solely from a Phase 1 `MI_SPILL_LD` (reload) and is not
                        // also used by another operand or subsequent before-edit, retarget that reload
                        // directly into `ins.dst` to eliminate the extra copy.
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
                            } else if mf.uses_zmm {
                                64u8
                            } else if mf.uses_ymm {
                                32u8
                            } else {
                                16u8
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

            // Phase 3: after-inst edits (STORE).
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
                    if !emit_after_edit(mf, ra_res, e, line_idx, &mut new_insts) {
                        return false;
                    }
                }
            }
        }
        mf.blocks.index_mut(b).lo = new_lo;
        mf.blocks.index_mut(b).hi = new_insts.len() as u32;
    }

    // Final invariant check: no live physical instruction holds a virtual register or invalid phys sentinel.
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

// ============================================================================
// 2. Post-RA physical-register MIR peepholes
// ============================================================================

const CAN_REWRITE_ANY_MASK: u64 = 1u64 << m::MI_CMP_RR | 1u64 << m::MI_CMP_RI | 1u64 << m::MI_CMP_RM | 1u64 << m::MI_TEST_RR | 1u64 << m::MI_TEST_RI | 1u64 << m::MI_TEST_RM | 1u64 << m::MI_BT_RR | 1u64 << m::MI_BT_RI | 1u64 << m::MI_FP_CMP_RR | 1u64 << m::MI_FP_CMP_RM | 1u64 << m::MI_STORE | 1u64 << m::MI_FP_STORE | 1u64 << m::MI_LOAD | 1u64 << m::MI_FP_LOAD | 1u64 << m::MI_MOVSX_M | 1u64 << m::MI_MOVZX_M | 1u64 << m::MI_LEA | 1u64 << m::MI_MOVSX | 1u64 << m::MI_MOVZX | 1u64 << m::MI_IMUL_RRI | 1u64 << m::MI_BIT | 1u64 << m::MI_SHX | 1u64 << m::MI_COPY;
const CAN_REWRITE_NONTIED_MASK: u64 = 1u64 << m::MI_ALU_RR | 1u64 << m::MI_IMUL_RR | 1u64 << m::MI_CMOV_RR | 1u64 << m::MI_FP_ALU_RR | 1u64 << m::MI_ALU_RM | 1u64 << m::MI_IMUL_RM | 1u64 << m::MI_CMOV_RM | 1u64 << m::MI_FP_ALU_RM;
const RETARGET_PROD_MASK: u64 = 1u64 << m::MI_LOAD | 1u64 << m::MI_FP_LOAD | 1u64 << m::MI_SPILL_LD | 1u64 << m::MI_MOVI | 1u64 << m::MI_FP_MOVI | 1u64 << m::MI_LEA | 1u64 << m::MI_MOVSX | 1u64 << m::MI_MOVZX | 1u64 << m::MI_MOVSX_M | 1u64 << m::MI_MOVZX_M | 1u64 << m::MI_IMUL_RRI | 1u64 << m::MI_SHX;

const fn can_rewrite_read_reg(ins: &m::MInst, r: u32) bool {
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

const fn is_retarget_producer(ins: &m::MInst) bool {
    if is_tied_op(ins.op, ins.sub) || (ins.fl & m::MIF_TIED) != 0 {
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
        rd |= rbit(x::RAX);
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
const WFLAGS_ALWAYS_MASK: u64 = 1u64 << m::MI_ALU_RR | 1u64 << m::MI_ALU_RI | 1u64 << m::MI_ALU_RM | 1u64 << m::MI_RMW_MR | 1u64 << m::MI_RMW_MI | 1u64 << m::MI_CMP_RR | 1u64 << m::MI_CMP_RI | 1u64 << m::MI_CMP_RM | 1u64 << m::MI_TEST_RR | 1u64 << m::MI_TEST_RI | 1u64 << m::MI_TEST_RM | 1u64 << m::MI_BT_RR | 1u64 << m::MI_BT_RI | 1u64 << m::MI_SHIFT_RI | 1u64 << m::MI_SHIFT_CL | 1u64 << m::MI_IMUL_RR | 1u64 << m::MI_IMUL_RM | 1u64 << m::MI_IMUL_RRI | 1u64 << m::MI_IDIV | 1u64 << m::MI_FP_CMP_RR | 1u64 << m::MI_FP_CMP_RM | 1u64 << m::MI_FENCE | 1u64 << m::MI_CALL | 1u64 << m::MI_TAILCALL | 1u64 << m::MI_JTBL;
const PURE_WRITE_MASK: u64 = 1u64 << m::MI_COPY | 1u64 << m::MI_MOVI | 1u64 << m::MI_MOVSX | 1u64 << m::MI_MOVZX | 1u64 << m::MI_LEA | 1u64 << m::MI_SPILL_LD | 1u64 << m::MI_FP_MOVI | 1u64 << m::MI_SETCC | 1u64 << m::MI_CMOV_RR | 1u64 << m::MI_UNARY | 1u64 << m::MI_SHIFT_RI | 1u64 << m::MI_SHIFT_CL | 1u64 << m::MI_IMUL_RR | 1u64 << m::MI_IMUL_RRI | 1u64 << m::MI_ALU_RR | 1u64 << m::MI_ALU_RI | 1u64 << m::MI_BIT | 1u64 << m::MI_SHX | 1u64 << m::MI_FP_ALU_RR | 1u64 << m::MI_FP_CVT;
const FULL_WRITE_ALWAYS_MASK: u64 = 1u64 << m::MI_COPY | 1u64 << m::MI_MOVI | 1u64 << m::MI_MOVSX | 1u64 << m::MI_MOVZX | 1u64 << m::MI_MOVSX_M | 1u64 << m::MI_MOVZX_M | 1u64 << m::MI_LEA | 1u64 << m::MI_SYMADDR | 1u64 << m::MI_LOAD | 1u64 << m::MI_SPILL_LD | 1u64 << m::MI_SETCC | 1u64 << m::MI_FP_CVT;
const FULL_WRITE_ALU_MASK: u64 = 1u64 << m::MI_ALU_RR | 1u64 << m::MI_ALU_RI | 1u64 << m::MI_ALU_RM;
const FULL_WRITE_SZ4_MASK: u64 = 1u64 << m::MI_UNARY | 1u64 << m::MI_SHIFT_RI | 1u64 << m::MI_SHIFT_CL | 1u64 << m::MI_IMUL_RR | 1u64 << m::MI_IMUL_RM | 1u64 << m::MI_IMUL_RRI | 1u64 << m::MI_BIT | 1u64 << m::MI_SHX;

@always_inline
const fn inst_reads_mask(mf: &m::MirFn, ins: &m::MInst, cfg: &m::MirCfg) u64 {
    let mut rd = rbit(ins.src0) | rbit(ins.src1) | rbit(ins.base) | rbit(ins.idx);
    let bit = if ins.op < 64 {
        1u64 << ins.op as u64
    } else {
        0u64
    };
    if (READS_DST_MASK & bit) != 0 || ins.op == m::MI_FP_ALU_RM && ins.sub != m::FP_SQRT {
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
        wr |= rbit(x::RAX) | rbit(x::RDX);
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
            wr |= gra::PHYS_MASK;
        }
    } else if ins.op == m::MI_TAILCALL {
        wr |= gra::PHYS_MASK;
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
const fn inst_writes_mask(mf: &m::MirFn, ins: &m::MInst) u64 {
    let wr = rbit(ins.dst);
    let slow = ins.op < 64 && (WRITES_SLOW_MASK >> ins.op as u64 & 1) != 0;
    if unlikely(slow) {
        return inst_writes_mask_slow(mf, ins, wr);
    }
    return wr;
}

const WFLAGS_MAYBE_MASK: u64 = 1u64 << m::MI_UNARY | 1u64 << m::MI_BIT | 1u64 << m::MI_SHX | 1u64 << m::MI_ATOMIC | 1u64 << m::MI_FP_CVT;

@noinline
const fn inst_writes_flags_slow(ins: &m::MInst) bool {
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
const fn inst_writes_flags(ins: &m::MInst) bool {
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
const fn inst_reads_flags(ins: &m::MInst) bool {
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
const fn is_pure_write(ins: &m::MInst) bool {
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
const fn is_full_write(ins: &m::MInst) bool {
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

const fn inst_produces_z32(mf: &m::MirFn, ins: &m::MInst, prev_z32: u32) bool {
    if !is_gp(ins.dst) {
        return false;
    }
    return switch ins.op {
        m::MI_MOVI => imm_of(mf, ins) as u64 <= 0xFFFFFFFFu64,
        m::MI_LEA => ins.sz <= 4,
        m::MI_COPY => ins.sz <= 4 || is_gp(ins.src0) && (prev_z32 & 1u32 << ins.src0) != 0,
        m::MI_LOAD => ins.sz <= 4,
        m::MI_MOVZX | m::MI_MOVZX_M => true,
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

const fn is_fp_zero_imm(mf: &m::MirFn, ins: &m::MInst) bool {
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

const fn is_zf_sf_pf_cc(cc: u8) bool {
    return cc == x::CC_E as u8 || cc == x::CC_NE as u8 || cc == x::CC_S as u8 || cc == x::CC_NS as u8;
}

const fn can_prop_read(r: u32, copy_of: &[u32; 48], copy_full: &[bool; 48], need_full: bool) u32 {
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

// Backward transfer of GP registers (0..15) whose bits 8..63 are read before overwrite across block `b`.
@inline
const fn wide_transfer_block(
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
        } else if ins.op == m::MI_SPILL_ST && ins.sz == 1 {
            // 1-byte spill store only reads low byte.
        } else if (ins.op == m::MI_MOVZX || ins.op == m::MI_MOVSX) && ins.sub == 1 {
            // `movzbl`/`movsbl` reads only low byte.
        } else if ins.op == m::MI_RET && ins.sz == 1 && mf.ret_mask == rbit(x::RAX) {
            // 1-byte scalar return reads only `%al`.
        } else {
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

// Distance-N private `MI_SPILL_LD` into consumer folding: private spill slots cannot alias heap
// memory, so fold a `MI_SPILL_LD` up to 10 live instructions forward into its sole consumer when
// `rd` is untouched and the slot is not overwritten in between.
@noinline
fn post_ra_spill_fold(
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
        // Distance-0 (adjacent) is already handled by Pass 3 with zero extra forward liveness scan.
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
            if u.op == m::MI_FP_ALU_RR && u.sub <= m::FP_DIV && u.dst == u.src0 && u.src1 == rd && u.dst != rd {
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

// Try to keep GP register `r` unclobbered over `mf.blocks[blk_id]` starting at `scan_lo` by
// renaming a single dead-at-exit local def of `r` (plus its local reads in the same block) to a
// free caller-saved or already-used CSR GP register. Returns `true` iff `r` is now unclobbered
// across `[scan_lo..blk.hi)`.
fn try_free_reg_for_sink(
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

/// Run post-RA physical-register MIR peepholes (self-copy, z32 zero-ext, copy prop,
/// spill store-load fwd / dead spill store, flag reuse, dead pure writes).
pub(package) fn post_ra_opt(mf: &mut m::MirFn, cfg: &m::MirCfg) {
    let nb = mf.blocks.len();
    let nslots = mf.slot_off.len();
    let mut slot_reg = Vector::<u32>::with_capacity(nslots);
    let mut slot_sz = Vector::<u8>::with_capacity(nslots);
    let mut slot_st = Vector::<u32>::with_capacity(nslots);
    slot_reg.resize_default(nslots);
    slot_sz.resize_default(nslots);
    slot_st.resize_default(nslots);

    // Precompute acyclic forward predecessor sets (up to 4 preds, all `p < b`, no jump-table targets)
    // so Pass 1 intersects live spill-slot bindings, `copy_of`, and `z32` across both fallthrough
    // edges and diamond merges (keeping `slot_st` strictly block-local).
    let mut pred_cnt = Vector::<u8>::with_capacity(nb);
    let mut pred_bad = Vector::<bool>::with_capacity(nb);
    let mut pred_list = Vector::<u32>::with_capacity(nb * 4);
    let mut snap_id = Vector::<u32>::with_capacity(nb);
    let mut out_flag_reg = Vector::<u32>::with_capacity(nb);
    let mut out_flag_sz = Vector::<u8>::with_capacity(nb);
    let mut out_flag_logic = Vector::<bool>::with_capacity(nb);
    let mut out_b8_clean = Vector::<u32>::with_capacity(nb);
    let mut out_b16_clean = Vector::<u32>::with_capacity(nb);
    let mut out_cmp_op = Vector::<u8>::with_capacity(nb);
    let mut out_cmp_sz = Vector::<u8>::with_capacity(nb);
    let mut out_cmp_a = Vector::<u32>::with_capacity(nb);
    let mut out_cmp_b = Vector::<u32>::with_capacity(nb);
    let mut out_cmp_imm = Vector::<i64>::with_capacity(nb);
    let mut flags_live_out = Vector::<bool>::with_capacity(nb);
    pred_cnt.resize_default(nb);
    pred_bad.resize_default(nb);
    pred_list.resize_default(nb * 4);
    snap_id.resize_default(nb);
    out_flag_reg.resize_default(nb);
    out_flag_sz.resize_default(nb);
    out_flag_logic.resize_default(nb);
    out_b8_clean.resize_default(nb);
    out_b16_clean.resize_default(nb);
    out_cmp_op.resize_default(nb);
    out_cmp_sz.resize_default(nb);
    out_cmp_a.resize_default(nb);
    out_cmp_b.resize_default(nb);
    out_cmp_imm.resize_default(nb);
    flags_live_out.resize_default(nb);
    for b in 0..nb {
        snap_id[b] = m::NONE_BLK;
        out_flag_reg[b] = m::NO_REG;
        out_cmp_a[b] = m::NO_REG;
        out_cmp_b[b] = m::NO_REG;
    }
    if nb > 0 {
        pred_bad[0] = true;
    }
    for b in 0..nb {
        let s0 = mf.blocks[b].succ0;
        let s1 = mf.blocks[b].succ1;
        if s0 != m::NONE_BLK && s0 as usize < nb {
            let su = s0 as usize;
            if b >= su || pred_cnt[su] >= 4 {
                pred_bad[su] = true;
            } else {
                pred_list[su * 4 + pred_cnt[su] as usize] = b as u32;
                pred_cnt[su] += 1;
            }
        }
        if s1 != m::NONE_BLK && s1 as usize < nb && s1 != s0 {
            let su = s1 as usize;
            if b >= su || pred_cnt[su] >= 4 {
                pred_bad[su] = true;
            } else {
                pred_list[su * 4 + pred_cnt[su] as usize] = b as u32;
                pred_cnt[su] += 1;
            }
        }
        let mut last_op: u8 = 0;
        let blo = mf.blocks[b].lo as usize;
        let bhi = mf.blocks[b].hi as usize;
        for ii in blo..bhi {
            let ins = mf.insts[ii];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            last_op = ins.op;
            if (ins.op == m::MI_JMP || ins.op == m::MI_JCC) && ins.disp >= 0 && ins.disp as usize < nb {
                let t = ins.disp as u32;
                if t != s0 && t != s1 {
                    pred_bad[t as usize] = true;
                }
            }
        }
        if b + 1 < nb && last_op != m::MI_JMP && last_op != m::MI_RET && last_op != m::MI_TRAP && last_op != m::MI_TAILCALL && last_op != m::MI_JTBL {
            let ft = (b + 1) as u32;
            if ft != s0 && ft != s1 {
                pred_bad[ft as usize] = true;
            }
        }
    }
    for q in 0..mf.jt_targets.len() {
        let tgt = mf.jt_targets[q] as usize;
        if tgt < nb {
            pred_bad[tgt] = true;
        }
    }
    for q in 0..mf.jtbls.len() {
        let db = mf.jtbls[q].def_blk as usize;
        if db < nb {
            pred_bad[db] = true;
        }
    }
    let mut nsnaps: usize = 0;
    for b in 1..nb {
        if !pred_bad[b] && pred_cnt[b] >= 1 {
            for k in 0..pred_cnt[b] as usize {
                let p = pred_list[b * 4 + k] as usize;
                if snap_id[p] == m::NONE_BLK {
                    snap_id[p] = nsnaps as u32;
                    nsnaps += 1;
                }
            }
        }
    }
    let mut has_fb_load = false;
    let mut has_fb_mut = false;
    for i in 0..mf.insts.len() {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 || ins.base != m::MEM_FB {
            continue;
        }
        if ins.op == m::MI_LEA || ins.op == m::MI_STORE || ins.op == m::MI_STOREI || ins.op == m::MI_RMW_MR || ins.op == m::MI_RMW_MI || ins.op == m::MI_FP_STORE || ins.op == m::MI_ATOMIC || ins.op == m::MI_SIMD {
            has_fb_mut = true;
            break;
        }
        has_fb_load = true;
    }
    let track_fb = has_fb_load && !has_fb_mut;
    let track_fb_snap = track_fb && nsnaps > 0 && nsnaps <= 16384;
    let track_const_snap = nsnaps > 0 && nsnaps <= 16384;
    let track_slots = nslots > 0 && nslots <= 128 && nsnaps * nslots <= 262144;
    let mut end_copy_of = Vector::<u32>::with_capacity(nsnaps * 48);
    let mut end_copy_full = Vector::<bool>::with_capacity(nsnaps * 48);
    let mut end_z32 = Vector::<u32>::with_capacity(nsnaps);
    let mut end_xmm_zero = Vector::<u32>::with_capacity(nsnaps);
    let mut end_const_idx = Vector::<u32>::with_capacity(
        if track_const_snap {
            nsnaps * 16
        } else {
            0usize
        },
    );
    let mut end_const_disp = Vector::<i32>::with_capacity(
        if track_const_snap {
            nsnaps * 16
        } else {
            0usize
        },
    );
    let mut end_fb_off = Vector::<i32>::with_capacity(
        if track_fb_snap {
            nsnaps * 4
        } else {
            0usize
        },
    );
    let mut end_fb_reg = Vector::<u32>::with_capacity(
        if track_fb_snap {
            nsnaps * 4
        } else {
            0usize
        },
    );
    let mut end_fb_sz = Vector::<u8>::with_capacity(
        if track_fb_snap {
            nsnaps * 4
        } else {
            0usize
        },
    );
    let mut end_fb_n = Vector::<u8>::with_capacity(
        if track_fb_snap {
            nsnaps
        } else {
            0usize
        },
    );
    let slot_cap = if track_slots {
        nsnaps * nslots
    } else {
        0usize
    };
    let mut end_slot_reg = Vector::<u32>::with_capacity(slot_cap);
    let mut end_slot_sz = Vector::<u8>::with_capacity(slot_cap);
    end_copy_of.resize_default(nsnaps * 48);
    end_copy_full.resize_default(nsnaps * 48);
    end_z32.resize_default(nsnaps);
    end_xmm_zero.resize_default(nsnaps);
    if track_const_snap {
        end_const_idx.resize_default(nsnaps * 16);
        end_const_disp.resize_default(nsnaps * 16);
    }
    if track_fb_snap {
        end_fb_off.resize_default(nsnaps * 4);
        end_fb_reg.resize_default(nsnaps * 4);
        end_fb_sz.resize_default(nsnaps * 4);
        end_fb_n.resize_default(nsnaps);
    }
    if track_slots {
        end_slot_reg.resize_default(nsnaps * nslots);
        end_slot_sz.resize_default(nsnaps * nslots);
    }

    for b in 0..nb {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;

        // ---- Pass 1: Forward self-copy, z32, copy/const propagation, spill store-to-load fwd & dead spill stores ----
        let mut copy_of: [u32; 48] = [m::NO_REG; 48];
        let mut copy_full: [bool; 48] = [false; 48];
        let mut const_idx: [u32; 16] = [m::NO_REG; 16];
        let mut const_disp: [i32; 16] = [0; 16];
        let mut z32: u32 = 0;
        let mut xmm_zero: u32 = 0;
        let mut fb_off: [i32; 4] = [0; 4];
        let mut fb_reg: [u32; 4] = [m::NO_REG; 4];
        let mut fb_sz: [u8; 4] = [0; 4];
        let mut fb_n: usize = 0;
        for s in 0..nslots {
            slot_reg[s] = m::NO_REG;
            slot_sz[s] = 0;
            slot_st[s] = m::NO_REG;
        }
        if b > 0 && !pred_bad[b] && pred_cnt[b] >= 1 {
            let sid0 = snap_id[pred_list[b * 4] as usize] as usize;
            let cbase0 = sid0 * 48;
            for r in 0..48usize {
                copy_of[r] = end_copy_of[cbase0 + r];
                copy_full[r] = end_copy_full[cbase0 + r];
            }
            z32 = end_z32[sid0];
            xmm_zero = end_xmm_zero[sid0];
            if pred_cnt[b] == 1 {
                if track_const_snap {
                    let kbase0 = sid0 * 16;
                    for r in 0..16usize {
                        const_idx[r] = end_const_idx[kbase0 + r];
                        const_disp[r] = end_const_disp[kbase0 + r];
                    }
                }
                if track_fb_snap {
                    fb_n = end_fb_n[sid0] as usize;
                    let fbase0 = sid0 * 4;
                    for fk in 0..fb_n {
                        fb_off[fk] = end_fb_off[fbase0 + fk];
                        fb_reg[fk] = end_fb_reg[fbase0 + fk];
                        fb_sz[fk] = end_fb_sz[fbase0 + fk];
                    }
                }
            }
            if track_slots {
                let sbase0 = sid0 * nslots;
                for s in 0..nslots {
                    slot_reg[s] = end_slot_reg[sbase0 + s];
                    slot_sz[s] = end_slot_sz[sbase0 + s];
                }
            }
            for k in 1..pred_cnt[b] as usize {
                let sid = snap_id[pred_list[b * 4 + k] as usize] as usize;
                let cbase = sid * 48;
                for r in 0..48usize {
                    if copy_of[r] != end_copy_of[cbase + r] {
                        copy_of[r] = m::NO_REG;
                        copy_full[r] = false;
                    } else if !end_copy_full[cbase + r] {
                        copy_full[r] = false;
                    }
                }
                z32 &= end_z32[sid];
                xmm_zero &= end_xmm_zero[sid];
                if track_slots {
                    let sbase = sid * nslots;
                    for s in 0..nslots {
                        if slot_reg[s] != end_slot_reg[sbase + s] {
                            slot_reg[s] = m::NO_REG;
                            slot_sz[s] = 0;
                        } else if slot_reg[s] != m::NO_REG {
                            let sz_a = if slot_sz[s] == 0 {
                                8u8
                            } else {
                                slot_sz[s]
                            };
                            let sz_b = if end_slot_sz[sbase + s] == 0 {
                                8u8
                            } else {
                                end_slot_sz[sbase + s]
                            };
                            slot_sz[s] = if sz_a < sz_b {
                                sz_a
                            } else {
                                sz_b
                            };
                        }
                    }
                }
            }
        }
        if lo >= hi {
            if snap_id[b] != m::NONE_BLK {
                let sid = snap_id[b] as usize;
                let cbase = sid * 48;
                for r in 0..48usize {
                    end_copy_of[cbase + r] = copy_of[r];
                    end_copy_full[cbase + r] = copy_full[r];
                }
                end_z32[sid] = z32;
                end_xmm_zero[sid] = xmm_zero;
                if track_const_snap {
                    let kbase = sid * 16;
                    for r in 0..16usize {
                        end_const_idx[kbase + r] = const_idx[r];
                        end_const_disp[kbase + r] = const_disp[r];
                    }
                }
                if track_fb_snap {
                    end_fb_n[sid] = fb_n as u8;
                    let fbase = sid * 4;
                    for fk in 0..fb_n {
                        end_fb_off[fbase + fk] = fb_off[fk];
                        end_fb_reg[fbase + fk] = fb_reg[fk];
                        end_fb_sz[fbase + fk] = fb_sz[fk];
                    }
                }
                if track_slots {
                    let sbase = sid * nslots;
                    for s in 0..nslots {
                        end_slot_reg[sbase + s] = slot_reg[s];
                        end_slot_sz[sbase + s] = slot_sz[s];
                    }
                }
            }
            continue;
        }

        let mut rsp_off: [i32; 4] = [0; 4];
        let mut rsp_reg: [u32; 4] = [m::NO_REG; 4];
        let mut rsp_sz: [u8; 4] = [0; 4];
        let mut rsp_n: usize = 0;

        for i in lo..hi {
            let mut ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }

            // 1a. Self-copy, redundant same-value copy, and redundant XMM zero-fill elimination.
            if ins.op == m::MI_COPY && is_phys(ins.dst) && is_phys(ins.src0) {
                let same_val = ins.dst == ins.src0 || copy_of[ins.dst as usize] == ins.src0 && (is_fp(ins.dst) && copy_full[ins.dst as usize] || !is_fp(
                    ins.dst,
                ) && (ins.sz >= 8 && copy_full[ins.dst as usize] || ins.sz <= 4 && (z32 & 1u32 << ins.dst) != 0));
                if same_val {
                    mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    continue;
                }
                if is_fp(ins.dst) && is_fp(ins.src0) && ins.sz <= 16 && (xmm_zero & 1u32 << ins.src0 - m::FP_BASE) != 0 {
                    ins.op = m::MI_FP_MOVI;
                    ins.src0 = m::NO_REG;
                    ins.imm_idx = m::NO_REG;
                    ins.disp = 0;
                    ins.fl |= m::MIF_REMAT;
                    mf.insts[i] = ins;
                }
            }
            if is_fp_zero_imm(mf, &ins) {
                let fbit = 1u32 << ins.dst - m::FP_BASE;
                if (xmm_zero & fbit) != 0 {
                    mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    continue;
                }
            }

            // 1b. Spill store-to-load forwarding & dead spill-store elimination.
            if ins.op == m::MI_SPILL_LD && ins.disp >= 0 && ins.disp as usize < nslots {
                let s = ins.disp as usize;
                let r = slot_reg[s];
                if r != m::NO_REG && is_fp(r) == ((ins.fl & m::MIF_FP) != 0) {
                    let ss = if slot_sz[s] == 0 {
                        8u8
                    } else {
                        slot_sz[s]
                    };
                    let ls = if ins.sz == 0 {
                        8u8
                    } else {
                        ins.sz
                    };
                    let width_ok = if is_fp(r) {
                        ss == ls
                    } else {
                        ss >= ls
                    };
                    if width_ok {
                        if ins.dst == r {
                            if is_fp(r) || ls >= 8 || (z32 & 1u32 << r) != 0 {
                                mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                                continue;
                            } else if ls == 4 {
                                ins.op = m::MI_MOVZX;
                                ins.src0 = r;
                                ins.sub = 4;
                                ins.sz = 8;
                                ins.disp = 0;
                                mf.insts[i] = ins;
                            }
                        } else {
                            ins.op = m::MI_COPY;
                            ins.src0 = r;
                            ins.disp = 0;
                            mf.insts[i] = ins;
                        }
                    }
                }
            } else if ins.op == m::MI_SPILL_ST && ins.disp >= 0 && ins.disp as usize < nslots {
                let s = ins.disp as usize;
                // Propagate copy into `MI_SPILL_ST` src0 if available.
                let need_full = (ins.fl & m::MIF_FP) != 0 || ins.sz == 0 || ins.sz > 4;
                let ps = can_prop_read(ins.src0, &copy_of, &copy_full, need_full);
                if ps != m::NO_REG {
                    ins.src0 = ps;
                    mf.insts[i] = ins;
                }
                if slot_reg[s] == ins.src0 && slot_sz[s] == ins.sz {
                    mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    continue;
                }
                if slot_st[s] != m::NO_REG && slot_sz[s] <= ins.sz {
                    mf.insts.index_mut(slot_st[s] as usize).fl |= m::MIF_DEAD;
                }
                slot_reg[s] = ins.src0;
                slot_sz[s] = ins.sz;
                slot_st[s] = i as u32;
                continue;
            }

            // 1b2. Local `[MEM_RSP + disp]` store-to-load forwarding (exact offset, zero-alias window).
            if rsp_n != 0 && ins.base == m::MEM_RSP && ins.idx == m::NO_REG && (ins.fl & m::MIF_VOLATILE) == 0 {
                let mut hit: usize = 4;
                for rk in 0..rsp_n {
                    if rsp_off[rk] == ins.disp && is_gp(rsp_reg[rk]) {
                        hit = rk;
                        break;
                    }
                }
                if hit < 4 {
                    let r = rsp_reg[hit];
                    let ss = rsp_sz[hit];
                    if ins.op == m::MI_LOAD && is_gp(ins.dst) && ins.sz >= 4 && ss >= ins.sz {
                        if ins.dst == r {
                            if ins.sz >= 8 || (z32 & 1u32 << r) != 0 {
                                mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                                continue;
                            }
                            ins.op = m::MI_MOVZX;
                            ins.src0 = r;
                            ins.sub = 4;
                            ins.sz = 8;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            mf.insts[i] = ins;
                        } else {
                            ins.op = m::MI_COPY;
                            ins.src0 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            mf.insts[i] = ins;
                        }
                    } else if ins.op == m::MI_CMP_RM && ss >= ins.sz {
                        if is_gp(ins.src0) {
                            ins.op = m::MI_CMP_RR;
                            ins.src1 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            mf.insts[i] = ins;
                        } else if ins.src0 == m::NO_REG && ins.imm_idx != m::NO_REG {
                            ins.op = m::MI_CMP_RI;
                            ins.src0 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = imm_of(mf, &ins) as i32;
                            mf.insts[i] = ins;
                        }
                    } else if ins.op == m::MI_TEST_RM && ss >= ins.sz {
                        if is_gp(ins.src0) {
                            ins.op = m::MI_TEST_RR;
                            ins.src1 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            mf.insts[i] = ins;
                        } else if ins.src0 == m::NO_REG && ins.imm_idx != m::NO_REG {
                            ins.op = m::MI_TEST_RI;
                            ins.src0 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = imm_of(mf, &ins) as i32;
                            mf.insts[i] = ins;
                        }
                    } else if ins.op == m::MI_MOVZX_M && is_gp(ins.dst) && ss >= ins.sub {
                        ins.op = m::MI_MOVZX;
                        ins.src0 = r;
                        ins.base = m::NO_REG;
                        ins.idx = m::NO_REG;
                        ins.disp = 0;
                        mf.insts[i] = ins;
                    } else if ins.op == m::MI_MOVSX_M && is_gp(ins.dst) && ss >= ins.sub {
                        ins.op = m::MI_MOVSX;
                        ins.src0 = r;
                        ins.base = m::NO_REG;
                        ins.idx = m::NO_REG;
                        ins.disp = 0;
                        mf.insts[i] = ins;
                    }
                }
            }

            // 1b3. Immutable incoming stack-arg (`[MEM_FB + disp]`) load caching & forwarding.
            if track_fb && fb_n != 0 && ins.base == m::MEM_FB && ins.idx == m::NO_REG && (ins.fl & m::MIF_VOLATILE) == 0 {
                let mut fhit: usize = 4;
                for fk in 0..fb_n {
                    if fb_off[fk] == ins.disp && is_gp(fb_reg[fk]) {
                        fhit = fk;
                        break;
                    }
                }
                if fhit < 4 {
                    let r = fb_reg[fhit];
                    let ss = fb_sz[fhit];
                    if ins.op == m::MI_LOAD && is_gp(ins.dst) && ins.sz >= 4 && ss >= ins.sz {
                        if ins.dst == r {
                            if ins.sz >= 8 || (z32 & 1u32 << r) != 0 {
                                mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                                continue;
                            }
                            ins.op = m::MI_MOVZX;
                            ins.src0 = r;
                            ins.sub = 4;
                            ins.sz = 8;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            mf.insts[i] = ins;
                        } else {
                            ins.op = m::MI_COPY;
                            ins.src0 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            mf.insts[i] = ins;
                        }
                    } else if ins.op == m::MI_CMP_RM && ss >= ins.sz {
                        if is_gp(ins.src0) {
                            ins.op = m::MI_CMP_RR;
                            ins.src1 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            mf.insts[i] = ins;
                        } else if ins.src0 == m::NO_REG && ins.imm_idx != m::NO_REG {
                            ins.op = m::MI_CMP_RI;
                            ins.src0 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = imm_of(mf, &ins) as i32;
                            mf.insts[i] = ins;
                        }
                    } else if ins.op == m::MI_TEST_RM && ss >= ins.sz {
                        if is_gp(ins.src0) {
                            ins.op = m::MI_TEST_RR;
                            ins.src1 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            mf.insts[i] = ins;
                        } else if ins.src0 == m::NO_REG && ins.imm_idx != m::NO_REG {
                            ins.op = m::MI_TEST_RI;
                            ins.src0 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = imm_of(mf, &ins) as i32;
                            mf.insts[i] = ins;
                        }
                    } else if ins.op == m::MI_MOVZX_M && is_gp(ins.dst) && ss >= ins.sub {
                        ins.op = m::MI_MOVZX;
                        ins.src0 = r;
                        ins.base = m::NO_REG;
                        ins.idx = m::NO_REG;
                        ins.disp = 0;
                        mf.insts[i] = ins;
                    } else if ins.op == m::MI_MOVSX_M && is_gp(ins.dst) && ss >= ins.sub {
                        ins.op = m::MI_MOVSX;
                        ins.src0 = r;
                        ins.base = m::NO_REG;
                        ins.idx = m::NO_REG;
                        ins.disp = 0;
                        mf.insts[i] = ins;
                    } else if ins.op == m::MI_ALU_RM && ss >= ins.sz && is_gp(ins.dst) {
                        ins.op = m::MI_ALU_RR;
                        ins.src1 = r;
                        ins.base = m::NO_REG;
                        ins.idx = m::NO_REG;
                        ins.disp = 0;
                        mf.insts[i] = ins;
                    }
                }
            }

            // If this instruction reads a folded spill slot whose value is still live in a GP register,
            // forward it back to register-register/reg-imm form (avoiding the stack read and allowing dead-store elim).
            if ins.base == m::MEM_SPILL && ins.disp >= 0 && ins.disp as usize < nslots {
                let s = ins.disp as usize;
                let r = slot_reg[s];
                let mut forwarded = false;
                if is_gp(r) {
                    let ss = if slot_sz[s] == 0 {
                        8u8
                    } else {
                        slot_sz[s]
                    };
                    if ins.op == m::MI_MOVZX_M && ss >= ins.sub {
                        ins.op = m::MI_MOVZX;
                        ins.src0 = r;
                        ins.base = m::NO_REG;
                        ins.idx = m::NO_REG;
                        ins.disp = 0;
                        ins.fl &= ~m::MIF_SPILL_FOLDED;
                        mf.insts[i] = ins;
                        forwarded = true;
                    } else if ins.op == m::MI_MOVSX_M && ss >= ins.sub {
                        ins.op = m::MI_MOVSX;
                        ins.src0 = r;
                        ins.base = m::NO_REG;
                        ins.idx = m::NO_REG;
                        ins.disp = 0;
                        ins.fl &= ~m::MIF_SPILL_FOLDED;
                        mf.insts[i] = ins;
                        forwarded = true;
                    } else if ins.op == m::MI_ALU_RM && ss >= ins.sz && is_gp(ins.dst) {
                        ins.op = m::MI_ALU_RR;
                        ins.src1 = r;
                        ins.base = m::NO_REG;
                        ins.idx = m::NO_REG;
                        ins.disp = 0;
                        ins.fl &= ~m::MIF_SPILL_FOLDED;
                        mf.insts[i] = ins;
                        forwarded = true;
                    } else if ins.op == m::MI_CMP_RM && ss >= ins.sz {
                        if is_gp(ins.src0) {
                            ins.op = m::MI_CMP_RR;
                            ins.src1 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            ins.fl &= ~m::MIF_SPILL_FOLDED;
                            mf.insts[i] = ins;
                            forwarded = true;
                        } else if ins.src0 == m::NO_REG && ins.imm_idx != m::NO_REG {
                            ins.op = m::MI_CMP_RI;
                            ins.src0 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = imm_of(mf, &ins) as i32;
                            ins.fl &= ~m::MIF_SPILL_FOLDED;
                            mf.insts[i] = ins;
                            forwarded = true;
                        }
                    } else if ins.op == m::MI_TEST_RM && ss >= ins.sz {
                        if is_gp(ins.src0) {
                            ins.op = m::MI_TEST_RR;
                            ins.src1 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            ins.fl &= ~m::MIF_SPILL_FOLDED;
                            mf.insts[i] = ins;
                            forwarded = true;
                        } else if ins.src0 == m::NO_REG && ins.imm_idx != m::NO_REG {
                            ins.op = m::MI_TEST_RI;
                            ins.src0 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = imm_of(mf, &ins) as i32;
                            ins.fl &= ~m::MIF_SPILL_FOLDED;
                            mf.insts[i] = ins;
                            forwarded = true;
                        }
                    } else if ins.op == m::MI_CMOV_RM && ss >= ins.sz && is_gp(ins.dst) {
                        ins.op = m::MI_CMOV_RR;
                        ins.src1 = r;
                        ins.base = m::NO_REG;
                        ins.idx = m::NO_REG;
                        ins.disp = 0;
                        ins.fl &= ~m::MIF_SPILL_FOLDED;
                        mf.insts[i] = ins;
                        forwarded = true;
                    } else if ins.op == m::MI_IMUL_RM && ss >= ins.sz && is_gp(ins.dst) {
                        ins.op = m::MI_IMUL_RR;
                        ins.src1 = r;
                        ins.base = m::NO_REG;
                        ins.idx = m::NO_REG;
                        ins.disp = 0;
                        ins.fl &= ~m::MIF_SPILL_FOLDED;
                        mf.insts[i] = ins;
                        forwarded = true;
                    }
                }
                if !forwarded {
                    slot_st[s] = m::NO_REG;
                }
            }

            // 1c. Forward copy propagation into read operands (skipping fixed-reg, tied src0,
            // early-clobber dst, and MI_SIMD scratch clobbers).
            let fixed_op = ins.op == m::MI_IDIV || ins.op == m::MI_CALL || ins.op == m::MI_TAILCALL || ins.op == m::MI_RET || ins.op == m::MI_JTBL || ins.op == m::MI_ASM || ins.op == m::MI_SYS || ins.op == m::MI_ATOMIC;
            if !fixed_op {
                let tied = (ins.fl & m::MIF_TIED) != 0 || is_tied_op(ins.op, ins.sub);
                let mut ec_forbid: u64 = 0;
                if (ins.fl & m::MIF_EARLY_CLOB) != 0 && is_phys(ins.dst) {
                    ec_forbid |= rbit(ins.dst);
                }
                if ins.op == m::MI_SIMD && ins.imm_idx as usize < mf.simds.len() {
                    ec_forbid |= mf.simds[ins.imm_idx as usize].clob;
                    if is_phys(ins.dst) {
                        ec_forbid |= rbit(ins.dst);
                    }
                }
                if !tied && is_phys(ins.src0) {
                    let need_full = if is_fp(ins.src0) {
                        true
                    } else if ins.op == m::MI_MOVSX || ins.op == m::MI_MOVZX {
                        ins.sub > 4
                    } else if ins.op == m::MI_FP_CVT {
                        ins.scale > 4
                    } else {
                        ins.sz > 4
                    };
                    let ps = can_prop_read(ins.src0, &copy_of, &copy_full, need_full);
                    let no_up = ins.op == m::MI_SIMD || ins.op == m::MI_FP_ALU_RR && (ins.sub == m::FP_ROUND || ins.sub == m::FP_PINSR || ins.sub == m::FP_PSHUFD || ins.sub == m::FP_PSHUFLW);
                    if ps != m::NO_REG && !(ps >= 32 && no_up) && (ec_forbid & rbit(ps)) == 0 {
                        ins.src0 = ps;
                        mf.insts[i] = ins;
                    }
                }
                if is_phys(ins.src1) && ins.op != m::MI_SHIFT_CL {
                    let need_full = is_fp(ins.src1) || ins.sz > 4;
                    let ps = can_prop_read(ins.src1, &copy_of, &copy_full, need_full);
                    let no_up = ins.op == m::MI_SIMD || ins.op == m::MI_FP_ALU_RR && (ins.sub == m::FP_ROUND || ins.sub == m::FP_PINSR || ins.sub == m::FP_PSHUFD || ins.sub == m::FP_PSHUFLW);
                    if ps != m::NO_REG && !(ps >= 32 && no_up) && (ec_forbid & rbit(ps)) == 0 {
                        ins.src1 = ps;
                        mf.insts[i] = ins;
                    }
                }
                if is_gp(ins.base) {
                    let ps = can_prop_read(ins.base, &copy_of, &copy_full, true);
                    if ps != m::NO_REG && (ec_forbid & rbit(ps)) == 0 {
                        ins.base = ps;
                        mf.insts[i] = ins;
                    }
                }
                if is_gp(ins.idx) {
                    let ps = can_prop_read(ins.idx, &copy_of, &copy_full, true);
                    if ps != m::NO_REG && (ec_forbid & rbit(ps)) == 0 {
                        ins.idx = ps;
                        mf.insts[i] = ins;
                    }
                }
            }

            // Copy propagation may have turned a `MI_COPY` into a self-copy or redundant same-value copy.
            if ins.op == m::MI_COPY && is_phys(ins.dst) && is_phys(ins.src0) {
                let same_val = ins.dst == ins.src0 || copy_of[ins.dst as usize] == ins.src0 && (is_fp(ins.dst) && copy_full[ins.dst as usize] || !is_fp(
                    ins.dst,
                ) && (ins.sz >= 8 && copy_full[ins.dst as usize] || ins.sz <= 4 && (z32 & 1u32 << ins.dst) != 0));
                if same_val {
                    mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    continue;
                }
                // Propagate a small (u32) `MI_MOVI` constant through `MI_COPY` so Pass 3 DCE drops the temp movi.
                if is_gp(ins.dst) && is_gp(ins.src0) && const_idx[ins.src0 as usize] != m::NO_REG {
                    ins.op = m::MI_MOVI;
                    ins.imm_idx = const_idx[ins.src0 as usize];
                    ins.disp = const_disp[ins.src0 as usize];
                    ins.src0 = m::NO_REG;
                    ins.sz = 8;
                    mf.insts[i] = ins;
                }
            }

            // Propagate a small signed-32-bit `MI_MOVI` constant into `MI_STORE` -> `MI_STOREI`,
            // `MI_CMP_RR` -> `MI_CMP_RI`, `MI_ALU_RR` -> `MI_ALU_RI`, and `MI_TEST_RR` -> `MI_TEST_RI`.
            if ins.op == m::MI_STORE && (ins.fl & m::MIF_VOLATILE) == 0 && is_gp(ins.src0) && const_idx[ins.src0 as usize] != m::NO_REG {
                let c_idx = const_idx[ins.src0 as usize];
                if c_idx as usize < mf.imm_pool.len() {
                    let val = mf.imm_pool[c_idx as usize];
                    if val >= -2147483648i64 && val <= 2147483647i64 || ins.sz <= 4 && val >= 0 && val <= 0xFFFFFFFFi64 {
                        ins.op = m::MI_STOREI;
                        ins.src0 = m::NO_REG;
                        ins.imm_idx = c_idx;
                        mf.insts[i] = ins;
                    }
                }
            } else if (ins.op == m::MI_CMP_RR || ins.op == m::MI_ALU_RR && ins.sub != x::ADC as u8 && ins.sub != x::SBB as u8) && is_gp(
                ins.src1,
            ) && ins.src0 != ins.src1 && const_idx[ins.src1 as usize] != m::NO_REG {
                let c_idx = const_idx[ins.src1 as usize];
                if c_idx as usize < mf.imm_pool.len() {
                    let val = mf.imm_pool[c_idx as usize];
                    let ok_imm = ins.sz == 1 && val >= -128i64 && val <= 127i64 || ins.sz == 2 && val >= -32768i64 && val <= 32767i64 || ins.sz >= 4 && val >= -2147483648i64 && val <= 2147483647i64;
                    if ok_imm {
                        ins.op = if ins.op == m::MI_CMP_RR {
                            m::MI_CMP_RI
                        } else {
                            m::MI_ALU_RI
                        };
                        ins.src1 = m::NO_REG;
                        ins.imm_idx = c_idx;
                        ins.disp = val as i32;
                        mf.insts[i] = ins;
                    }
                }
            } else if ins.op == m::MI_TEST_RR && is_gp(ins.src1) && ins.src0 != ins.src1 && const_idx[ins.src1 as usize] != m::NO_REG {
                let c_idx = const_idx[ins.src1 as usize];
                if c_idx as usize < mf.imm_pool.len() {
                    let val = mf.imm_pool[c_idx as usize];
                    let ok_imm = val >= 0 && (ins.sz == 1 && val <= 0xFFi64 || ins.sz == 2 && val <= 0xFFFFi64 || ins.sz >= 4 && val <= 0x7FFFFFFFi64);
                    if ok_imm {
                        ins.op = m::MI_TEST_RI;
                        ins.src1 = m::NO_REG;
                        ins.imm_idx = c_idx;
                        ins.disp = val as i32;
                        mf.insts[i] = ins;
                    }
                }
            } else if ins.op == m::MI_BT_RR && is_gp(ins.src1) && const_idx[ins.src1 as usize] != m::NO_REG {
                let c_idx = const_idx[ins.src1 as usize];
                if c_idx as usize < mf.imm_pool.len() {
                    let val = (mf.imm_pool[c_idx as usize] as u64 & ins.sz as u64 * 8 - 1) as i32;
                    ins.op = m::MI_BT_RI;
                    ins.src1 = m::NO_REG;
                    ins.imm_idx = mf.push_imm(val);
                    ins.disp = val;
                    mf.insts[i] = ins;
                }
            }

            // 1c2. Rewrite unfused `test reg, sign_bit` -> macro-fused `test reg, reg` (`js`/`jns`)
            // and `test r32, high_mask` (e.g. `0xC0000000`) -> macro-fused `cmp r32, low_mask` (`jbe`/`ja`).
            if ins.op == m::MI_TEST_RI && is_gp(ins.src0) && (ins.sz == 1 || ins.sz == 4) {
                let mut kind_rw: u8 = 0; // 1 = test_rr (E->NS, NE->S), 2 = cmp_ri (E->BE, NE->A)
                let mut cmp_lo: u32 = 0;
                if ins.sz == 1 {
                    if (imm_of(mf, &ins) as u64 & 0xFFu64) == 0x80u64 {
                        kind_rw = 1;
                    }
                } else {
                    let m32 = imm_of(mf, &ins) as u64 & 0xFFFFFFFFu64;
                    if m32 == 0x80000000u64 {
                        kind_rw = 1;
                    } else if m32 != 0 && m32 != 0xFFFFFFFFu64 {
                        let lo = ~m32 & 0xFFFFFFFFu64;
                        if lo <= 0x7FFFFFFFu64 && (lo & lo + 1) == 0 {
                            kind_rw = 2;
                            cmp_lo = lo as u32;
                        }
                    }
                }
                if kind_rw != 0 {
                    let mut ok_rw = true;
                    let mut n_fusers: u32 = 0;
                    for k2 in i + 1..hi {
                        let ik = mf.insts[k2];
                        if (ik.fl & m::MIF_DEAD) != 0 {
                            continue;
                        }
                        if inst_reads_flags(&ik) {
                            let is_cc = ik.op == m::MI_JCC || ik.op == m::MI_SETCC || ik.op == m::MI_CMOV_RR || ik.op == m::MI_CMOV_RM;
                            if is_cc && (ik.sub == x::CC_E as u8 || ik.sub == x::CC_NE as u8) {
                                n_fusers += 1;
                            } else {
                                ok_rw = false;
                                break;
                            }
                        }
                        if inst_writes_flags(&ik) {
                            break;
                        }
                    }
                    if ok_rw && n_fusers > 0 {
                        if kind_rw == 1 {
                            ins.op = m::MI_TEST_RR;
                            ins.src1 = ins.src0;
                            ins.imm_idx = m::NO_REG;
                            ins.disp = 0;
                        } else {
                            ins.op = m::MI_CMP_RI;
                            ins.imm_idx = mf.push_imm(cmp_lo);
                            ins.disp = cmp_lo as i32;
                        }
                        mf.insts[i] = ins;
                        for k2 in i + 1..hi {
                            let ik = mf.insts[k2];
                            if (ik.fl & m::MIF_DEAD) != 0 {
                                continue;
                            }
                            if inst_reads_flags(&ik) {
                                let new_cc = if kind_rw == 1 {
                                    if ik.sub == x::CC_E as u8 {
                                        x::CC_NS as u8
                                    } else {
                                        x::CC_S as u8
                                    }
                                } else if ik.sub == x::CC_E as u8 {
                                    x::CC_BE as u8
                                } else {
                                    x::CC_A as u8
                                };
                                mf.insts.index_mut(k2).sub = new_cc;
                            }
                            if inst_writes_flags(&ik) {
                                break;
                            }
                        }
                    }
                }
            }

            // 1d. Redundant 32-bit zero-extension elimination (`z32`).
            if ins.op == m::MI_MOVZX && ins.sub == 4 && ins.sz == 8 && is_gp(ins.src0) && (z32 & 1u32 << ins.src0) != 0 {
                if ins.dst == ins.src0 {
                    mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    continue;
                }
                ins.op = m::MI_COPY;
                ins.sz = 8;
                ins.sub = 0;
                mf.insts[i] = ins;
            }

            // Update tracking state after `ins`.
            let prev_z32 = z32;
            let wr = inst_writes_mask(mf, &ins);

            // Transfer cached spill-slot / frame-slot register bindings to any unclobbered
            // copy alias before invalidating `copy_of` for written/clobbered registers.
            if wr != 0 {
                for s in 0..nslots {
                    let sr = slot_reg[s];
                    if sr < 48 && (wr & 1u64 << sr as u64) != 0 {
                        let ssz = if slot_sz[s] == 0 {
                            8u8
                        } else {
                            slot_sz[s]
                        };
                        let need_full = is_fp(sr) || ssz > 4;
                        let mut repl = m::NO_REG;
                        let c0 = copy_of[sr as usize];
                        if c0 < 48 && (wr & 1u64 << c0 as u64) == 0 && is_fp(c0) == is_fp(sr) && (!need_full || copy_full[sr as usize]) {
                            repl = c0;
                        } else {
                            let lo_r: usize = if is_fp(sr) {
                                16
                            } else {
                                0
                            };
                            let hi_r: usize = if is_fp(sr) {
                                48
                            } else {
                                16
                            };
                            for r in lo_r..hi_r {
                                if copy_of[r] == sr && (wr & 1u64 << r as u64) == 0 && (!need_full || copy_full[r]) {
                                    repl = r as u32;
                                    break;
                                }
                            }
                        }
                        slot_reg[s] = repl;
                    }
                }
                for rk in 0..rsp_n {
                    let rr = rsp_reg[rk];
                    if rr < 16 && (wr & 1u64 << rr as u64) != 0 {
                        let need_full = rsp_sz[rk] > 4;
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
                        rsp_reg[rk] = repl;
                    }
                }
                for fk in 0..fb_n {
                    let fr = fb_reg[fk];
                    if fr < 16 && (wr & 1u64 << fr as u64) != 0 {
                        let need_full = fb_sz[fk] > 4;
                        let mut repl = m::NO_REG;
                        let c0 = copy_of[fr as usize];
                        if c0 < 16 && (wr & 1u64 << c0 as u64) == 0 && (!need_full || copy_full[fr as usize]) {
                            repl = c0;
                        } else {
                            for r in 0..16usize {
                                if copy_of[r] == fr && (wr & 1u64 << r as u64) == 0 && (!need_full || copy_full[r]) {
                                    repl = r as u32;
                                    break;
                                }
                            }
                        }
                        fb_reg[fk] = repl;
                    }
                }
                for r in 0..48usize {
                    if (wr & 1u64 << r as u64) != 0 {
                        copy_of[r] = m::NO_REG;
                        copy_full[r] = false;
                    } else if copy_of[r] < 48 && (wr & 1u64 << copy_of[r] as u64) != 0 {
                        copy_of[r] = m::NO_REG;
                        copy_full[r] = false;
                    }
                }
                z32 &= ~(wr as u32 & 0xFFFFu32);
                xmm_zero &= (~(wr >> 16)) as u32;
                for r in 0..16usize {
                    if (wr & 1u64 << r as u64) != 0 {
                        const_idx[r] = m::NO_REG;
                    }
                }
            }

            if (ins.fl & m::MIF_VOLATILE) != 0 {
                for s in 0..nslots {
                    slot_st[s] = m::NO_REG;
                }
                rsp_n = 0;
                fb_n = 0;
            }
            if track_fb && ins.base == m::MEM_FB && ins.idx == m::NO_REG && (ins.fl & m::MIF_VOLATILE) == 0 && is_gp(
                ins.dst,
            ) && (ins.op == m::MI_LOAD && ins.sz >= 4 || ins.op == m::MI_MOVZX_M && ins.sub >= 1 && ins.sub <= 4) {
                let rsz = if ins.op == m::MI_MOVZX_M {
                    ins.sub
                } else {
                    ins.sz
                };
                let mut w: usize = 0;
                for fk in 0..fb_n {
                    if fb_reg[fk] == m::NO_REG || fb_off[fk] == ins.disp {
                        continue;
                    }
                    fb_off[w] = fb_off[fk];
                    fb_reg[w] = fb_reg[fk];
                    fb_sz[w] = fb_sz[fk];
                    w += 1;
                }
                if w == 4 {
                    for fk in 0..3usize {
                        fb_off[fk] = fb_off[fk + 1];
                        fb_reg[fk] = fb_reg[fk + 1];
                        fb_sz[fk] = fb_sz[fk + 1];
                    }
                    w = 3;
                }
                fb_off[w] = ins.disp;
                fb_reg[w] = ins.dst;
                fb_sz[w] = rsz;
                fb_n = w + 1;
            }
            if ins.op == m::MI_STORE && ins.base == m::MEM_RSP && ins.idx == m::NO_REG && (ins.fl & m::MIF_VOLATILE) == 0 && is_gp(
                ins.src0,
            ) && ins.sz > 0 {
                let s0 = ins.disp as i64;
                let s1 = s0 + ins.sz as i64;
                let mut w: usize = 0;
                for rk in 0..rsp_n {
                    if rsp_reg[rk] == m::NO_REG {
                        continue;
                    }
                    let o0 = rsp_off[rk] as i64;
                    let o1 = o0 + rsp_sz[rk] as i64;
                    if o0 < s1 && s0 < o1 {
                        continue;
                    }
                    rsp_off[w] = rsp_off[rk];
                    rsp_reg[w] = rsp_reg[rk];
                    rsp_sz[w] = rsp_sz[rk];
                    w += 1;
                }
                if w == 4 {
                    for rk in 0..3usize {
                        rsp_off[rk] = rsp_off[rk + 1];
                        rsp_reg[rk] = rsp_reg[rk + 1];
                        rsp_sz[rk] = rsp_sz[rk + 1];
                    }
                    w = 3;
                }
                rsp_off[w] = ins.disp;
                rsp_reg[w] = ins.src0;
                rsp_sz[w] = ins.sz;
                rsp_n = w + 1;
            } else if ins.op == m::MI_STOREI && ins.base == m::MEM_RSP && ins.idx == m::NO_REG && (ins.fl & m::MIF_VOLATILE) == 0 && ins.sz > 0 {
                let s0 = ins.disp as i64;
                let s1 = s0 + ins.sz as i64;
                let mut w: usize = 0;
                for rk in 0..rsp_n {
                    if rsp_reg[rk] == m::NO_REG {
                        continue;
                    }
                    let o0 = rsp_off[rk] as i64;
                    let o1 = o0 + rsp_sz[rk] as i64;
                    if o0 < s1 && s0 < o1 {
                        continue;
                    }
                    rsp_off[w] = rsp_off[rk];
                    rsp_reg[w] = rsp_reg[rk];
                    rsp_sz[w] = rsp_sz[rk];
                    w += 1;
                }
                rsp_n = w;
            } else if ins.op == m::MI_STORE || ins.op == m::MI_STOREI || ins.op == m::MI_RMW_MR || ins.op == m::MI_RMW_MI || ins.op == m::MI_FP_STORE || ins.op == m::MI_ATOMIC || ins.op == m::MI_FENCE || ins.op == m::MI_CALL || ins.op == m::MI_TAILCALL || ins.op == m::MI_SIMD || ins.op == m::MI_ASM || ins.op == m::MI_SYS {
                rsp_n = 0;
            }

            // Record small u32 `MI_MOVI` constants for copy folding and zeroed XMM registers.
            if is_fp_zero_imm(mf, &ins) {
                xmm_zero |= 1u32 << ins.dst - m::FP_BASE;
            }
            if ins.op == m::MI_MOVI && is_gp(ins.dst) && imm_of(mf, &ins) as u64 <= 0xFFFFFFFFu64 {
                const_idx[ins.dst as usize] = ins.imm_idx;
                const_disp[ins.dst as usize] = ins.disp;
            }

            // Record new `MI_SPILL_LD` slot-to-reg binding.
            if ins.op == m::MI_SPILL_LD && ins.disp >= 0 && ins.disp as usize < nslots && is_phys(ins.dst) {
                let s = ins.disp as usize;
                slot_st[s] = m::NO_REG;
                slot_reg[s] = ins.dst;
                slot_sz[s] = ins.sz;
            }

            // Record new `MI_COPY` or `MI_MOVZX(sub=4)` equivalence.
            if ins.op == m::MI_COPY && is_phys(ins.dst) && is_phys(ins.src0) && ins.dst != ins.src0 {
                let full = if is_fp(ins.dst) {
                    ins.sz == 64 || !mf.uses_zmm && ins.sz == 32 || !mf.uses_ymm && !mf.uses_zmm
                } else {
                    ins.sz >= 8 || is_gp(ins.src0) && (prev_z32 & 1u32 << ins.src0) != 0
                };
                copy_of[ins.dst as usize] = ins.src0;
                copy_full[ins.dst as usize] = full;
            } else if ins.op == m::MI_MOVZX && ins.sub == 4 && is_gp(ins.dst) && is_gp(ins.src0) && ins.dst != ins.src0 {
                copy_of[ins.dst as usize] = ins.src0;
                copy_full[ins.dst as usize] = (prev_z32 & 1u32 << ins.src0) != 0;
            }

            // Update `z32` for GP writes that zero bits 32..63.
            if inst_produces_z32(mf, &ins, prev_z32) {
                z32 |= 1u32 << ins.dst;
            }
        }
        if snap_id[b] != m::NONE_BLK {
            let sid = snap_id[b] as usize;
            let cbase = sid * 48;
            for r in 0..48usize {
                end_copy_of[cbase + r] = copy_of[r];
                end_copy_full[cbase + r] = copy_full[r];
            }
            end_z32[sid] = z32;
            end_xmm_zero[sid] = xmm_zero;
            if track_const_snap {
                let kbase = sid * 16;
                for r in 0..16usize {
                    end_const_idx[kbase + r] = const_idx[r];
                    end_const_disp[kbase + r] = const_disp[r];
                }
            }
            if track_fb_snap {
                let mut fn_out: usize = 0;
                let fbase = sid * 4;
                for fk in 0..fb_n {
                    if fb_reg[fk] != m::NO_REG {
                        end_fb_off[fbase + fn_out] = fb_off[fk];
                        end_fb_reg[fbase + fn_out] = fb_reg[fk];
                        end_fb_sz[fbase + fn_out] = fb_sz[fk];
                        fn_out += 1;
                    }
                }
                end_fb_n[sid] = fn_out as u8;
            }
            if track_slots {
                let sbase = sid * nslots;
                for s in 0..nslots {
                    end_slot_reg[sbase + s] = slot_reg[s];
                    end_slot_sz[sbase + s] = slot_sz[s];
                }
            }
        }

        // ---- Pass 1.5: 3-address `MI_COPY` + `ADD`/`SUB` -> `MI_LEA` (64-bit and 32-bit) fusion ----
        let mut i15 = lo;
        while i15 < hi {
            let ci = mf.insts[i15];
            if (ci.fl & m::MIF_DEAD) != 0 || ci.op != m::MI_COPY || !is_gp(ci.dst) || !is_gp(ci.src0) || ci.dst == ci.src0 || ci.sz < 4 {
                i15 += 1;
                continue;
            }
            let mut j15 = i15 + 1;
            while j15 < hi && (mf.insts[j15].fl & m::MIF_DEAD) != 0 {
                j15 += 1;
            }
            if j15 >= hi {
                break;
            }
            let nj = mf.insts[j15];
            let sz_ok = nj.sz == 8 && ci.sz >= 8 || nj.sz == 4;
            let mut can_lea = false;
            let mut lea = m::minit(m::MI_LEA, nj.sz);
            if sz_ok && nj.op == m::MI_ALU_RR && nj.sub == x::ADD as u8 && nj.dst == ci.dst && nj.src0 == ci.dst && is_gp(
                nj.src1,
            ) && nj.src1 != x::RSP as u32 {
                let idx_r = if nj.src1 == ci.dst {
                    ci.src0
                } else {
                    nj.src1
                };
                if idx_r != x::RSP as u32 {
                    lea.dst = nj.dst;
                    lea.base = ci.src0;
                    lea.idx = idx_r;
                    lea.scale = 0;
                    lea.disp = 0;
                    can_lea = true;
                }
            } else if sz_ok && nj.op == m::MI_ALU_RI && (nj.sub == x::ADD as u8 || nj.sub == x::SUB as u8) && nj.dst == ci.dst && nj.src0 == ci.dst {
                let imm = imm_of(mf, &nj);
                let disp64 = if nj.sub == x::SUB as u8 {
                    -imm
                } else {
                    imm
                };
                if disp64 >= -2147483648i64 && disp64 <= 2147483647i64 {
                    lea.dst = nj.dst;
                    lea.base = ci.src0;
                    lea.idx = m::NO_REG;
                    lea.scale = 0;
                    lea.disp = disp64 as i32;
                    can_lea = true;
                }
            } else if sz_ok && nj.op == m::MI_SHIFT_RI && nj.sub == x::SHL as u8 && nj.dst == ci.dst && nj.src0 == ci.dst && ci.src0 != x::RSP as u32 {
                let sh = imm_of(mf, &nj);
                if sh == 1 {
                    lea.dst = nj.dst;
                    lea.base = ci.src0;
                    lea.idx = ci.src0;
                    lea.scale = 0;
                    lea.disp = 0;
                    can_lea = true;
                } else if sh == 2 || sh == 3 {
                    lea.dst = nj.dst;
                    lea.base = m::NO_REG;
                    lea.idx = ci.src0;
                    lea.scale = sh as u8;
                    lea.disp = 0;
                    can_lea = true;
                }
            }
            if can_lea {
                // Verify EFLAGS written by `nj` are not read before the next flag write / block end.
                let mut fdead = true;
                for k15 in j15 + 1..hi {
                    let u = mf.insts[k15];
                    if (u.fl & m::MIF_DEAD) != 0 {
                        continue;
                    }
                    if inst_reads_flags(&u) {
                        fdead = false;
                        break;
                    }
                    if inst_writes_flags(&u) {
                        break;
                    }
                }
                if fdead {
                    mf.insts.index_mut(i15).fl |= m::MIF_DEAD;
                    mf.insts[j15] = lea;
                    i15 = j15 + 1;
                    continue;
                }
            }
            i15 += 1;
        }

        // ---- Pass 2: Flag reuse (GP ALU + `MI_SETCC` -> redundant `cmp dst, 0` / `test dst, dst` + duplicate cmp/test) ----
        let mut flag_reg: u32 = m::NO_REG;
        let mut flag_sz: u8 = 0;
        let mut flag_logic = false; // true for AND/OR/XOR (OF=0, CF=0 exact); false for ADD/SUB/NEG (ZF/SF/PF only)
        let mut setcc_reg: u32 = m::NO_REG;
        let mut setcc_cc: u8 = 0;
        let mut b8_clean: u32 = 0; // GP regs whose bits 8..31 are known zero (`0..=255`)
        let mut b16_clean: u32 = 0; // GP regs whose bits 16..63 are known zero (`0..=65535`)
        let mut flag_pred: u32 = m::NONE_BLK;
        let mut live_cmp_op: u8 = 0;
        let mut live_cmp_sz: u8 = 0;
        let mut live_cmp_a: u32 = m::NO_REG;
        let mut live_cmp_b: u32 = m::NO_REG;
        let mut live_cmp_imm: i64 = 0;
        let mut cmp_pred: u32 = m::NONE_BLK;
        if !pred_bad[b] && pred_cnt[b] == 1 {
            let p = pred_list[b * 4] as usize;
            if p < b {
                b8_clean = out_b8_clean[p];
                b16_clean = out_b16_clean[p];
                if (mf.blocks[p].flags & m::MBF_AFTER) == (mf.blocks[b].flags & m::MBF_AFTER) {
                    if out_flag_reg[p] != m::NO_REG {
                        flag_reg = out_flag_reg[p];
                        flag_sz = out_flag_sz[p];
                        flag_logic = out_flag_logic[p];
                        flag_pred = p as u32;
                    }
                    if out_cmp_op[p] != 0 {
                        live_cmp_op = out_cmp_op[p];
                        live_cmp_sz = out_cmp_sz[p];
                        live_cmp_a = out_cmp_a[p];
                        live_cmp_b = out_cmp_b[p];
                        live_cmp_imm = out_cmp_imm[p];
                        cmp_pred = p as u32;
                    }
                }
            }
        }

        for i in lo..hi {
            let mut ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            // Identical live-flag `MI_CMP_RR` / `MI_CMP_RI` / `MI_TEST_RR` / `MI_TEST_RI` elimination
            // (e.g. `cmpl a, b; cmovb; [dead cmpl a, b]; cmova` or `if x < K {} else if x == K {}`).
            if live_cmp_op != 0 && ins.op == live_cmp_op && ins.sz == live_cmp_sz {
                let same_cmp = if ins.op == m::MI_CMP_RR {
                    ins.src0 == live_cmp_a && ins.src1 == live_cmp_b
                } else if ins.op == m::MI_TEST_RR {
                    ins.src0 == live_cmp_a && ins.src1 == live_cmp_b || ins.src0 == live_cmp_b && ins.src1 == live_cmp_a
                } else {
                    ins.src0 == live_cmp_a && imm_of(mf, &ins) == live_cmp_imm
                };
                if same_cmp {
                    if cmp_pred != m::NONE_BLK {
                        flags_live_out[cmp_pred as usize] = true;
                        mf.blocks.index_mut(cmp_pred as usize).flags |= m::MBF_FLAGS_OUT;
                    }
                    mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    continue;
                }
            }
            // Carry-flag fold: `setb %r; [movzbl %r, %r]; add/sub %r, dst` -> `adc/sbb $0, dst`.
            if setcc_reg != m::NO_REG && setcc_cc == x::CC_B as u8 && ins.op == m::MI_ALU_RR && (ins.sub == x::ADD as u8 || ins.sub == x::SUB as u8) && ins.sz >= 4 && is_gp(
                ins.dst,
            ) && ins.dst == ins.src0 && ins.src1 == setcc_reg && ins.dst != setcc_reg {
                ins.op = m::MI_ALU_RI;
                ins.sub = if ins.sub == x::ADD as u8 {
                    x::ADC as u8
                } else {
                    x::SBB as u8
                };
                ins.src1 = m::NO_REG;
                ins.imm_idx = m::NO_REG;
                ins.disp = 0;
                mf.insts[i] = ins;
            }
            if setcc_reg != m::NO_REG && (ins.op == m::MI_TEST_RR && ins.src0 == setcc_reg && ins.src1 == setcc_reg || ins.op == m::MI_CMP_RI && ins.src0 == setcc_reg && imm_of(
                mf,
                &ins,
            ) == 0) {
                let mut ok = true;
                let mut ended = false;
                for j in i + 1..hi {
                    let u = mf.insts[j];
                    if (u.fl & m::MIF_DEAD) != 0 {
                        continue;
                    }
                    if inst_reads_flags(&u) {
                        let cc_op = u.op == m::MI_JCC || u.op == m::MI_CMOV_RR || u.op == m::MI_CMOV_RM || u.op == m::MI_SETCC;
                        if !cc_op || u.sub != x::CC_E as u8 && u.sub != x::CC_NE as u8 {
                            ok = false;
                            break;
                        }
                    }
                    if inst_writes_flags(&u) || u.op == m::MI_RET || u.op == m::MI_TRAP || u.op == m::MI_TAILCALL || u.op == m::MI_JTBL {
                        ended = true;
                        break;
                    }
                }
                if ok && !ended {
                    let mut last_live = m::MI_NOP;
                    for j in i + 1..hi {
                        if (mf.insts[j].fl & m::MIF_DEAD) == 0 {
                            last_live = mf.insts[j].op;
                        }
                    }
                    if last_live != m::MI_JCC && last_live != m::MI_JMP {
                        ok = false;
                    }
                }
                if ok {
                    mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    for j in i + 1..hi {
                        let u = mf.insts[j];
                        if (u.fl & m::MIF_DEAD) != 0 {
                            continue;
                        }
                        if inst_reads_flags(&u) {
                            mf.insts.index_mut(j).sub = if u.sub == x::CC_NE as u8 {
                                setcc_cc
                            } else {
                                setcc_cc ^ 1
                            };
                        }
                        if inst_writes_flags(&u) || u.op == m::MI_RET || u.op == m::MI_TRAP || u.op == m::MI_TAILCALL || u.op == m::MI_JTBL {
                            break;
                        }
                    }
                    continue;
                }
            }
            let sz_match = ins.sz == flag_sz || ins.sz == 1 && (flag_sz == 4 || flag_sz == 8) && flag_logic && is_gp(
                flag_reg,
            ) && (b8_clean & 1u32 << flag_reg) != 0;
            let is_zero_cmp = ins.op == m::MI_CMP_RI && ins.src0 == flag_reg && sz_match && imm_of(mf, &ins) == 0;
            let is_self_test = ins.op == m::MI_TEST_RR && ins.src0 == flag_reg && ins.src1 == flag_reg && sz_match;
            if flag_reg != m::NO_REG && (is_zero_cmp || is_self_test) {
                let mut ok = flag_logic && ins.sz == flag_sz;
                if !ok {
                    // For ADD/SUB/NEG (or narrow `testb` on `b8_clean` 32-bit logic op): verify every flag
                    // consumer before the next flag write uses only ZF (for narrow) or ZF/SF/PF and flags
                    // do not escape the block live.
                    let zf_only = ins.sz != flag_sz;
                    ok = true;
                    let mut ended = false;
                    for j in i + 1..hi {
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
                                ok = false;
                                break;
                            }
                        }
                        if inst_writes_flags(&u) || u.op == m::MI_RET || u.op == m::MI_TRAP || u.op == m::MI_TAILCALL || u.op == m::MI_JTBL {
                            ended = true;
                            break;
                        }
                    }
                    // Also safe if block ends in `MI_JCC` (the conditional jump already checked above, and the
                    // other successor does not read flags).
                    if !ended {
                        let mut last_live = m::MI_NOP;
                        for j in i + 1..hi {
                            if (mf.insts[j].fl & m::MIF_DEAD) == 0 {
                                last_live = mf.insts[j].op;
                            }
                        }
                        if last_live != m::MI_JCC && last_live != m::MI_JMP {
                            ok = false;
                        }
                    }
                }
                if ok {
                    mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    if flag_pred != m::NONE_BLK {
                        flags_live_out[flag_pred as usize] = true;
                        mf.blocks.index_mut(flag_pred as usize).flags |= m::MBF_FLAGS_OUT;
                    }
                    continue;
                }
            }

            // Redundant 8/16->32/64 zero-extension elimination (`b8_clean` / `b16_clean`).
            if ins.op == m::MI_MOVZX && (ins.sz == 4 || ins.sz == 8) && is_gp(ins.src0) && (ins.sub == 1 && (b8_clean & 1u32 << ins.src0) != 0 || ins.sub == 2 && (b16_clean & 1u32 << ins.src0) != 0) {
                if ins.dst == ins.src0 {
                    mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    continue;
                }
                ins.op = m::MI_COPY;
                ins.sz = 4;
                ins.sub = 0;
                mf.insts[i] = ins;
            }
            // Merge back-to-back `and r, k1; and r, k2` (same 32/64-bit GP reg, non-negative imms) and
            // drop redundant `and r, 0xFF` / `and r, 0xFFFF` on already-clean regs when the next live
            // instruction clobbers flags without reading them.
            if ins.op == m::MI_ALU_RI && ins.sub == x::AND as u8 && (ins.sz == 4 || ins.sz == 8) && is_gp(ins.dst) {
                let v1 = imm_of(mf, &ins);
                let mut nxt = i + 1;
                while nxt < hi && (mf.insts[nxt].fl & m::MIF_DEAD) != 0 {
                    nxt += 1;
                }
                if nxt < hi {
                    let ni = mf.insts[nxt];
                    if ni.op == m::MI_ALU_RI && ni.sub == x::AND as u8 && ni.dst == ins.dst && (ni.sz == 4 || ni.sz == 8) && v1 >= 0 {
                        let v2 = imm_of(mf, &ni);
                        if v2 >= 0 {
                            let merged = v1 & v2;
                            mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                            mf.insts.index_mut(nxt).imm_idx = mf.push_imm(merged);
                            continue;
                        }
                    }
                    if (ni.fl & (m::MIF_RFLAGS | m::MIF_WFLAGS)) == m::MIF_WFLAGS && (v1 == 255 && (b8_clean & 1u32 << ins.dst) != 0 || v1 == 65535 && (b16_clean & 1u32 << ins.dst) != 0) {
                        mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                        continue;
                    }
                }
            }

            // Update `b8_clean` (0..=255) and `b16_clean` (0..=65535) in bits 0..63.
            let prev_b8 = b8_clean;
            let prev_b16 = b16_clean;
            let wr_gp = inst_writes_mask(mf, &ins) as u32 & 0xFFFFu32;
            b8_clean &= ~wr_gp;
            b16_clean &= ~wr_gp;
            if is_gp(ins.dst) {
                let is_b8 = if ins.op == m::MI_SETCC || ins.op == m::MI_LOAD && ins.sz == 1 || (ins.op == m::MI_MOVZX || ins.op == m::MI_MOVZX_M) && ins.sub == 1 {
                    true
                } else if ins.op == m::MI_MOVI {
                    let v = imm_of(mf, &ins);
                    v >= 0 && v <= 255
                } else if ins.op == m::MI_COPY && ins.sz >= 4 && is_gp(ins.src0) && (prev_b8 & 1u32 << ins.src0) != 0 {
                    true
                } else if ins.op == m::MI_ALU_RI && (ins.sz == 4 || ins.sz == 8) && (ins.sub == x::AND as u8 || (ins.sub == x::OR as u8 || ins.sub == x::XOR as u8) && (prev_b8 & 1u32 << ins.dst) != 0) {
                    let v = imm_of(mf, &ins);
                    v >= 0 && v <= 255
                } else if ins.op == m::MI_SHIFT_RI && ins.sub == x::SHR as u8 && (ins.sz == 4 && imm_of(mf, &ins) >= 24 || ins.sz == 8 && imm_of(
                    mf,
                    &ins,
                ) >= 56) {
                    true
                } else if ins.op == m::MI_ALU_RR && (ins.sz == 4 || ins.sz == 8) && is_gp(ins.src0) && is_gp(ins.src1) && (ins.sub == x::AND as u8 && ((prev_b8 & 1u32 << ins.src0) != 0 || (prev_b8 & 1u32 << ins.src1) != 0) || (ins.sub == x::OR as u8 || ins.sub == x::XOR as u8) && (prev_b8 & 1u32 << ins.src0) != 0 && (prev_b8 & 1u32 << ins.src1) != 0) {
                    true
                } else if ins.op == m::MI_ALU_RM && (ins.sz == 4 || ins.sz == 8) && ins.sub == x::AND as u8 && is_gp(
                    ins.src0,
                ) && (prev_b8 & 1u32 << ins.src0) != 0 {
                    true
                } else {
                    false
                };
                if is_b8 {
                    b8_clean |= 1u32 << ins.dst;
                    b16_clean |= 1u32 << ins.dst;
                } else {
                    let is_b16 = if ins.op == m::MI_LOAD && ins.sz == 2 || (ins.op == m::MI_MOVZX || ins.op == m::MI_MOVZX_M) && ins.sub == 2 {
                        true
                    } else if ins.op == m::MI_MOVI {
                        let v = imm_of(mf, &ins);
                        v >= 0 && v <= 65535
                    } else if ins.op == m::MI_COPY && ins.sz >= 4 && is_gp(ins.src0) && (prev_b16 & 1u32 << ins.src0) != 0 {
                        true
                    } else if ins.op == m::MI_ALU_RI && (ins.sz == 4 || ins.sz == 8) && (ins.sub == x::AND as u8 || (ins.sub == x::OR as u8 || ins.sub == x::XOR as u8) && (prev_b16 & 1u32 << ins.dst) != 0) {
                        let v = imm_of(mf, &ins);
                        v >= 0 && v <= 65535
                    } else if ins.op == m::MI_SHIFT_RI && ins.sub == x::SHR as u8 && (ins.sz == 4 && imm_of(mf, &ins) >= 16 || ins.sz == 8 && imm_of(
                        mf,
                        &ins,
                    ) >= 48) {
                        true
                    } else {
                        false
                    };
                    if is_b16 {
                        b16_clean |= 1u32 << ins.dst;
                    }
                }
            }

            // Update `flag_reg` tracking.
            let is_gp_alu = (ins.op == m::MI_ALU_RR || ins.op == m::MI_ALU_RI || ins.op == m::MI_ALU_RM) && is_gp(
                ins.dst,
            ) && ins.sub != x::CMP as u8 && ins.sub != x::ADC as u8 && ins.sub != x::SBB as u8;
            if is_gp_alu {
                flag_reg = ins.dst;
                flag_sz = ins.sz;
                flag_logic = ins.sub == x::AND as u8 || ins.sub == x::OR as u8 || ins.sub == x::XOR as u8;
                flag_pred = m::NONE_BLK;
            } else if ins.op == m::MI_UNARY && ins.sub == x::NEG as u8 && is_gp(ins.dst) {
                flag_reg = ins.dst;
                flag_sz = ins.sz;
                flag_logic = false;
                flag_pred = m::NONE_BLK;
            } else if ins.op == m::MI_SHIFT_RI && is_gp(ins.dst) && ins.sz >= 4 && (ins.sub == x::SHL as u8 || ins.sub == x::SHR as u8 || ins.sub == x::SAR as u8) && (imm_of(
                mf,
                &ins,
            ) & if ins.sz == 4 {
                31
            } else {
                63
            }) != 0 {
                flag_reg = ins.dst;
                flag_sz = ins.sz;
                flag_logic = false;
                flag_pred = m::NONE_BLK;
            } else if ins.op == m::MI_BIT && (ins.sub == m::BIT_BLSR || ins.sub == m::BIT_BLSMSK || ins.sub == m::BIT_BLSI) && is_gp(
                ins.dst,
            ) {
                flag_reg = ins.dst;
                flag_sz = ins.sz;
                flag_logic = false;
                flag_pred = m::NONE_BLK;
            } else if ins.op == m::MI_TEST_RR && ins.src0 == ins.src1 && is_gp(ins.src0) {
                flag_reg = ins.src0;
                flag_sz = ins.sz;
                flag_logic = true;
                flag_pred = m::NONE_BLK;
            } else if inst_writes_flags(&ins) {
                flag_reg = m::NO_REG;
                flag_pred = m::NONE_BLK;
            } else if flag_reg != m::NO_REG && (inst_writes_mask(mf, &ins) & rbit(flag_reg)) != 0 {
                flag_reg = m::NO_REG;
                flag_pred = m::NONE_BLK;
            }
            if ins.op == m::MI_SETCC && is_gp(ins.dst) {
                setcc_reg = ins.dst;
                setcc_cc = ins.sub;
            } else if ins.op == m::MI_MOVZX && ins.sub == 1 && setcc_reg != m::NO_REG && ins.src0 == setcc_reg && is_gp(
                ins.dst,
            ) {
                setcc_reg = ins.dst;
            } else if inst_writes_flags(&ins) {
                setcc_reg = m::NO_REG;
            } else if setcc_reg != m::NO_REG && (inst_writes_mask(mf, &ins) & rbit(setcc_reg)) != 0 {
                setcc_reg = m::NO_REG;
            }
            if ins.op == m::MI_CMP_RR || ins.op == m::MI_TEST_RR {
                if is_gp(ins.src0) && is_gp(ins.src1) {
                    live_cmp_op = ins.op;
                    live_cmp_sz = ins.sz;
                    live_cmp_a = ins.src0;
                    live_cmp_b = ins.src1;
                    live_cmp_imm = 0;
                    cmp_pred = m::NONE_BLK;
                } else {
                    live_cmp_op = 0;
                    cmp_pred = m::NONE_BLK;
                }
            } else if ins.op == m::MI_CMP_RI || ins.op == m::MI_TEST_RI {
                if is_gp(ins.src0) {
                    live_cmp_op = ins.op;
                    live_cmp_sz = ins.sz;
                    live_cmp_a = ins.src0;
                    live_cmp_b = m::NO_REG;
                    live_cmp_imm = imm_of(mf, &ins);
                    cmp_pred = m::NONE_BLK;
                } else {
                    live_cmp_op = 0;
                    cmp_pred = m::NONE_BLK;
                }
            } else if inst_writes_flags(&ins) || ins.op == m::MI_SIMD || ins.op == m::MI_ASM || ins.op == m::MI_SYS {
                live_cmp_op = 0;
                cmp_pred = m::NONE_BLK;
            } else if live_cmp_op != 0 {
                let wm_c = inst_writes_mask(mf, &ins);
                if (wm_c & rbit(live_cmp_a)) != 0 || live_cmp_b != m::NO_REG && (wm_c & rbit(live_cmp_b)) != 0 {
                    live_cmp_op = 0;
                    cmp_pred = m::NONE_BLK;
                }
            }
        }
        out_b8_clean[b] = b8_clean;
        out_b16_clean[b] = b16_clean;
        if flag_pred == m::NONE_BLK {
            out_flag_reg[b] = flag_reg;
            out_flag_sz[b] = flag_sz;
            out_flag_logic[b] = flag_logic;
        }
        if cmp_pred == m::NONE_BLK && live_cmp_op != 0 {
            out_cmp_op[b] = live_cmp_op;
            out_cmp_sz[b] = live_cmp_sz;
            out_cmp_a[b] = live_cmp_a;
            out_cmp_b[b] = live_cmp_b;
            out_cmp_imm[b] = live_cmp_imm;
        }
    }

    // Delete any `MI_SPILL_ST` to a spill slot that has zero live reads anywhere in the function
    // (exposed by Pass 1 intra-block and multi-pred spill store-to-load forwarding), and narrow
    // `MI_SPILL_ST` to 1 byte (`movb`) when every reader of that slot reads only byte 0 so
    // `wide_live` drops redundant `movzbl` after feeding `MI_SETCC`.
    if nslots > 0 {
        let nb_st = mf.blocks.len();
        let mut slot_reads = Vector::<bool>::new();
        let mut slot_wide = Vector::<bool>::new();
        slot_reads.resize_default(nslots);
        slot_wide.resize_default(nslots);
        for b in 0..nb_st {
            let lo = mf.blocks[b].lo as usize;
            let hi = mf.blocks[b].hi as usize;
            for i in lo..hi {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if (ins.op == m::MI_SPILL_LD || ins.base == m::MEM_SPILL) && ins.disp >= 0 && ins.disp as usize < nslots {
                    let s = ins.disp as usize;
                    slot_reads[s] = true;
                    let byte_only = ins.op == m::MI_SPILL_LD && (ins.fl & m::MIF_FP) == 0 && ins.sz == 1 || (ins.op == m::MI_CMP_RM || ins.op == m::MI_TEST_RM || ins.op == m::MI_ALU_RM || ins.op == m::MI_LOAD) && ins.sz == 1 || (ins.op == m::MI_MOVZX_M || ins.op == m::MI_MOVSX_M) && ins.sub == 1;
                    if !byte_only {
                        slot_wide[s] = true;
                    }
                }
            }
        }
        for b in 0..nb_st {
            let lo = mf.blocks[b].lo as usize;
            let hi = mf.blocks[b].hi as usize;
            for i in lo..hi {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if ins.op == m::MI_SPILL_ST && ins.disp >= 0 && ins.disp as usize < nslots {
                    let s = ins.disp as usize;
                    if !slot_reads[s] {
                        mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    } else if !slot_wide[s] && (ins.fl & m::MIF_FP) == 0 {
                        mf.insts.index_mut(i).sz = 1;
                    }
                }
            }
        }
    }

    // ---- Inter-block physical-register liveness (`live_out[b]`) for Pass 3 ----
    // Enables folding `MI_LOAD + MI_CMP/MI_TEST/MI_ALU` across block-ending branches and killing
    // pure writes that are dead on all outgoing CFG paths.
    let nblk_l = mf.blocks.len();
    let keep_mask = rbit(x::RSP) | if cfg.fb < 16 {
        rbit(cfg.fb)
    } else {
        0u64
    };
    let mut use_b = Vector::<u64>::with_capacity(nblk_l);
    let mut def_b = Vector::<u64>::with_capacity(nblk_l);
    let mut live_in = Vector::<u64>::with_capacity(nblk_l);
    let mut live_out = Vector::<u64>::with_capacity(nblk_l);
    let mut ws_off = Vector::<u32>::with_capacity(nblk_l + 1);
    let mut ws_tgt = Vector::<u32>::with_capacity(nblk_l * 2);
    let mut has_setcc = false;
    for b in 0..nblk_l {
        ws_off.push(ws_tgt.len() as u32);
        let blk = mf.blocks[b];
        if blk.succ0 != m::NONE_BLK && blk.succ0 as usize < nblk_l {
            ws_tgt.push(blk.succ0);
        }
        if blk.succ1 != m::NONE_BLK && blk.succ1 as usize < nblk_l && blk.succ1 != blk.succ0 {
            ws_tgt.push(blk.succ1);
        }
        let mut ub: u64 = 0;
        let mut db: u64 = 0;
        let mut last_op: u8 = 0;
        for i in blk.lo as usize..blk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            last_op = ins.op;
            if ins.op == m::MI_SETCC {
                has_setcc = true;
            } else if (ins.op == m::MI_JMP || ins.op == m::MI_JCC) && ins.disp >= 0 && ins.disp as usize < nblk_l {
                let t = ins.disp as u32;
                if t != blk.succ0 && t != blk.succ1 {
                    ws_tgt.push(t);
                }
            } else if ins.op == m::MI_JTBL && ins.imm_idx as usize < mf.jtbls.len() {
                let jt = mf.jtbls[ins.imm_idx as usize];
                if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nblk_l {
                    ws_tgt.push(jt.def_blk);
                }
                let lo_t = jt.tgt_lo as usize;
                let hi_t = lo_t + jt.tgt_len as usize;
                for ti in lo_t..hi_t {
                    let tb = mf.jt_targets[ti];
                    if tb as usize < nblk_l {
                        ws_tgt.push(tb);
                    }
                }
            }
            let rd = inst_reads_mask(mf, &ins, cfg) & gra::PHYS_MASK;
            ub |= rd & ~db;
            let mut wr: u64 = 0;
            if is_full_write(&ins) {
                wr |= rbit(ins.dst);
            } else if ins.op == m::MI_SYS {
                let s = ins.sub as u16;
                if s == SYS_CYCLES || s == SYS_XGETBV {
                    wr |= rbit(x::RAX) | rbit(x::RDX);
                } else if s == SYS_CPUID {
                    wr |= rbit(x::RAX) | rbit(x::RCX) | rbit(x::RDX) | rbit(x::R10) | rbit(x::R11);
                }
            } else if ins.op == m::MI_CANARY_ST {
                wr |= rbit(x::R11);
            } else if ins.op == m::MI_CALL {
                if ins.imm_idx as usize < mf.calls.len() {
                    let mc = mf.calls[ins.imm_idx as usize];
                    wr |= (mc.clob_mask | mc.ret_mask) & gra::PHYS_MASK;
                }
            } else if ins.op == m::MI_IDIV {
                wr |= rbit(x::RAX) | rbit(x::RDX);
            } else if ins.op == m::MI_TRAP || ins.op == m::MI_TAILCALL || ins.op == m::MI_RET {
                wr |= gra::PHYS_MASK;
            }
            db |= wr;
        }
        if b + 1 < nblk_l && last_op != m::MI_JMP && last_op != m::MI_RET && last_op != m::MI_TRAP && last_op != m::MI_TAILCALL && last_op != m::MI_JTBL {
            let ft = (b + 1) as u32;
            if ft != blk.succ0 && ft != blk.succ1 {
                ws_tgt.push(ft);
            }
        }
        use_b.push(ub);
        def_b.push(db);
        live_in.push(ub);
        live_out.push(0);
    }
    ws_off.push(ws_tgt.len() as u32);
    let max_iter: usize = if nblk_l * 2 + 16 > 256 {
        256
    } else {
        nblk_l * 2 + 16
    };
    let mut converged = false;
    for _ in 0..max_iter {
        let mut changed = false;
        let mut b = nblk_l;
        while b > 0 {
            b -= 1;
            let mut lo_m: u64 = 0;
            for si in ws_off[b] as usize..ws_off[b + 1] as usize {
                lo_m |= live_in[ws_tgt[si] as usize];
            }
            live_out[b] = lo_m;
            let li = use_b[b] | lo_m & ~def_b[b];
            if li != live_in[b] {
                live_in[b] = li;
                changed = true;
            }
        }
        if !changed {
            converged = true;
            break;
        }
    }
    if !converged {
        for b in 0..nblk_l {
            live_out[b] = gra::PHYS_MASK;
        }
    }

    // Inter-block backward `wide_live` (GP regs whose bits 8..63 are read before overwrite),
    // computed only when the function contains `MI_SETCC` so byte-only booleans omit `movzbl`.
    let mut wide_out = Vector::<u16>::with_capacity(nblk_l);
    if has_setcc && converged {
        let mut wide_in = Vector::<u16>::with_capacity(nblk_l);
        for _ in 0..nblk_l {
            wide_in.push(0);
            wide_out.push(0);
        }
        let km16 = (keep_mask & 0xFFFFu64) as u16;
        let mut wconv = false;
        let wmax: usize = if nblk_l * 2 + 16 > 128 {
            128
        } else {
            nblk_l * 2 + 16
        };
        for it in 0..wmax {
            let mut changed = false;
            let mut b = nblk_l;
            while b > 0 {
                b -= 1;
                let mut wo: u16 = 0;
                for si in ws_off[b] as usize..ws_off[b + 1] as usize {
                    wo |= wide_in[ws_tgt[si] as usize];
                }
                wo &= (live_out[b] & 0xFFFFu64) as u16;
                if it > 0 && wo == wide_out[b] {
                    continue;
                }
                wide_out[b] = wo;
                let wi = wide_transfer_block(mf, cfg, b, wo, km16, flags_live_out[b]) & (live_in[b] & 0xFFFFu64) as u16;
                if wi != wide_in[b] {
                    wide_in[b] = wi;
                    changed = true;
                }
            }
            if !changed {
                wconv = true;
                break;
            }
        }
        if !wconv {
            for b in 0..nblk_l {
                wide_out[b] = (live_out[b] & 0xFFFFu64) as u16;
            }
        }
    } else {
        for b in 0..nblk_l {
            wide_out.push((live_out[b] & 0xFFFFu64) as u16);
        }
    }

    for b in 0..nblk_l {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        if lo >= hi {
            continue;
        }

        // ---- Pass 2.9: Producer + `MI_COPY d, r` + trailing read-only uses of `r` -> write `d` directly ----
        // Handles loop-latch patterns like `movl 12(%rcx), %ecx; movq %rcx, %rdx; cmpl $-1, %ecx; jne`
        // where `r` is only kept alive past the copy by pure reads before dying at block exit or overwrite.
        for c in lo..hi {
            let cp = mf.insts[c];
            if (cp.fl & m::MIF_DEAD) != 0 || cp.op != m::MI_COPY || !is_phys(cp.dst) || !is_phys(cp.src0) || cp.dst == cp.src0 || is_fp(
                cp.dst,
            ) != is_fp(cp.src0) {
                continue;
            }
            let r = cp.src0;
            let d = cp.dst;
            if (keep_mask & (rbit(r) | rbit(d))) != 0 {
                continue;
            }
            // Find the non-tied producer `p < c` of `r` (or a `MI_COPY r, orig` + tied GP ALU/SHIFT/UNARY `r` pair)
            // with no intervening reads/writes of `r` or `d`.
            let mut prod: usize = hi;
            let mut prod2: usize = hi;
            let mut prod_comm = false;
            let mut p = c;
            let mut steps: usize = 0;
            while p > lo && steps < 16 {
                p -= 1;
                let pi = mf.insts[p];
                if (pi.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                steps += 1;
                if is_retarget_producer(&pi) && pi.dst == r && !(flags_live_out[b] && inst_writes_flags(&pi)) {
                    let w_ok = if is_fp(r) {
                        cp.sz >= pi.sz
                    } else {
                        cp.sz >= 8 || cp.sz == 4 && pi.sz <= 4 && (pi.op == m::MI_LOAD || pi.op == m::MI_MOVZX || pi.op == m::MI_MOVZX_M || pi.op == m::MI_MOVI)
                    };
                    if w_ok {
                        prod = p;
                    }
                    break;
                }
                let is_comm_swap = !(flags_live_out[b] && inst_writes_flags(&pi)) && !is_fp(r) && pi.dst == r && pi.src0 == r && pi.src1 == d && pi.sz >= 4 && (cp.sz >= 8 || cp.sz == 4 && pi.sz == 4) && (pi.op == m::MI_ALU_RR && is_alu_commutative(
                    pi.sub,
                ) || pi.op == m::MI_IMUL_RR);
                if is_comm_swap {
                    prod = p;
                    prod_comm = true;
                    break;
                }
                let is_tied_gp_alu = !(flags_live_out[b] && inst_writes_flags(&pi)) && !is_fp(r) && pi.dst == r && pi.src0 == r && pi.src1 != d && pi.sz >= 4 && (cp.sz >= 8 || cp.sz == 4 && pi.sz == 4) && (pi.op == m::MI_ALU_RR || pi.op == m::MI_ALU_RI || pi.op == m::MI_SHIFT_RI || pi.op == m::MI_UNARY);
                if is_tied_gp_alu {
                    // Look backward for `MI_COPY r, orig` feeding `pi` with no intervening touch of `r` or `d`.
                    let mut q = p;
                    let mut qsteps: usize = 0;
                    while q > lo && qsteps < 8 {
                        q -= 1;
                        let qi = mf.insts[q];
                        if (qi.fl & m::MIF_DEAD) != 0 {
                            continue;
                        }
                        qsteps += 1;
                        if qi.op == m::MI_COPY && qi.dst == r && is_gp(qi.src0) {
                            prod = p;
                            prod2 = q;
                            break;
                        }
                        if qi.op == m::MI_CALL || qi.op == m::MI_TAILCALL || qi.op == m::MI_RET || qi.op == m::MI_TRAP {
                            break;
                        }
                        let qtouch = inst_reads_mask(mf, &qi, cfg) | inst_writes_mask(mf, &qi);
                        if (qtouch & (rbit(r) | rbit(d))) != 0 {
                            break;
                        }
                    }
                    break;
                }
                if pi.op == m::MI_CALL || pi.op == m::MI_TAILCALL || pi.op == m::MI_RET || pi.op == m::MI_TRAP {
                    break;
                }
                let ptouch = inst_reads_mask(mf, &pi, cfg) | inst_writes_mask(mf, &pi);
                if (ptouch & (rbit(r) | rbit(d))) != 0 {
                    break;
                }
            }
            if prod >= hi {
                continue;
            }
            // Scan forward from `c + 1`: ensure every remaining read of `r` is rewritable to `d`
            // while `d` holds the copied value, and that `r` dies before block exit or is not live-out.
            let mut rewrites: [usize; 16] = [0; 16];
            let mut n_rew: usize = 0;
            let mut ok = true;
            let mut r_dead = false;
            for k in c + 1..hi {
                let uk = mf.insts[k];
                if (uk.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                let rm = inst_reads_mask(mf, &uk, cfg);
                let wm = inst_writes_mask(mf, &uk);
                if (rm & rbit(r)) != 0 {
                    if !can_rewrite_read_reg(&uk, r) || n_rew >= 16 {
                        ok = false;
                        break;
                    }
                    rewrites[n_rew] = k;
                    n_rew += 1;
                }
                if is_full_write(&uk) && uk.dst == r || uk.op == m::MI_TRAP || (uk.op == m::MI_RET || uk.op == m::MI_TAILCALL) && (rm & rbit(
                    r,
                )) == 0 {
                    r_dead = true;
                    break;
                }
                if uk.op == m::MI_CALL {
                    let clob = if uk.imm_idx as usize < mf.calls.len() {
                        mf.calls[uk.imm_idx as usize].clob_mask | mf.calls[uk.imm_idx as usize].ret_mask
                    } else {
                        0u64
                    };
                    if (clob & rbit(r)) != 0 {
                        r_dead = true;
                        break;
                    }
                }
                if (wm & (rbit(r) | rbit(d))) != 0 {
                    ok = false;
                    break;
                }
            }
            if ok && !r_dead && (live_out[b] & rbit(r)) == 0 {
                r_dead = true;
            }
            if ok && r_dead {
                if prod_comm {
                    let p1 = mf.insts.index_mut(prod);
                    p1.dst = d;
                    p1.src0 = d;
                    p1.src1 = r;
                } else if prod2 < hi {
                    let prod_sz = mf.insts[prod].sz;
                    let p2 = mf.insts.index_mut(prod2);
                    p2.dst = d;
                    if p2.src0 == d && (p2.sz >= 8 || prod_sz == 4) {
                        p2.fl |= m::MIF_DEAD;
                    }
                    let p1 = mf.insts.index_mut(prod);
                    p1.dst = d;
                    p1.src0 = d;
                    if p1.src1 == r {
                        p1.src1 = d;
                    }
                } else {
                    mf.insts.index_mut(prod).dst = d;
                }
                mf.insts.index_mut(c).fl |= m::MIF_DEAD;
                for ri in 0..n_rew {
                    let u = mf.insts.index_mut(rewrites[ri]);
                    if u.src0 == r {
                        u.src0 = d;
                    }
                    if u.src1 == r {
                        u.src1 = d;
                    }
                    if u.base == r {
                        u.base = d;
                    }
                    if u.idx == r {
                        u.idx = d;
                    }
                }
            }
        }

        if mf.slot_off.len() > 0 {
            post_ra_spill_fold(mf, cfg, lo, hi, live_out[b], keep_mask, flags_live_out[b]);
        }

        // ---- Pass 3: Backward dead pure write elimination, load-into-use folding, copy-dst retargeting & byte-only `MI_SETCC` ----
        let mut overwritten: u64 = ~live_out[b] & gra::PHYS_MASK & ~keep_mask;
        let mut wide_live: u64 = (wide_out[b] as u64 | keep_mask) & 0xFFFFu64;
        let mut flags_dead = !flags_live_out[b];
        let mut next_idx: usize = hi;
        let mut ov_after_next: u64 = 0;
        let mut wl_after_next: u64 = wide_live;
        let mut fd_after_next = false;
        let mut cp_idx: [usize; 48] = [hi; 48];
        let mut cp_dst: [u32; 48] = [m::NO_REG; 48];
        let mut cp_sz: [u8; 48] = [0; 48];
        let mut idx = hi;
        while idx > lo {
            idx -= 1;
            let mut ins = mf.insts[idx];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            let wfl = inst_writes_flags(&ins);
            if is_pure_write(&ins) && (overwritten & rbit(ins.dst)) != 0 && (!wfl || flags_dead) {
                mf.insts.index_mut(idx).fl |= m::MIF_DEAD;
                continue;
            }
            // Dead-destination `AND -> TEST` and `SUB -> CMP` when `dst` is dead and only flags are live.
            // Also folds an immediately preceding non-narrowing `MI_COPY` so Pass 3 kills the copy.
            if !flags_dead && is_gp(ins.dst) && (overwritten & rbit(ins.dst)) != 0 {
                let is_and_ri = ins.op == m::MI_ALU_RI && ins.sub == x::AND as u8 && ins.src0 == ins.dst;
                let is_and_rr = ins.op == m::MI_ALU_RR && ins.sub == x::AND as u8 && ins.src0 == ins.dst && is_gp(
                    ins.src1,
                );
                let is_sub_ri = ins.op == m::MI_ALU_RI && ins.sub == x::SUB as u8 && ins.src0 == ins.dst;
                let is_sub_rr = ins.op == m::MI_ALU_RR && ins.sub == x::SUB as u8 && ins.src0 == ins.dst && is_gp(
                    ins.src1,
                );
                if is_and_ri || is_and_rr || is_sub_ri || is_sub_rr {
                    ins.op = if is_and_ri {
                        m::MI_TEST_RI
                    } else if is_and_rr {
                        m::MI_TEST_RR
                    } else if is_sub_ri {
                        m::MI_CMP_RI
                    } else {
                        m::MI_CMP_RR
                    };
                    ins.sub = 0;
                    ins.dst = m::NO_REG;
                    ins.fl &= ~m::MIF_TIED;
                    let mut pj = idx;
                    while pj > lo {
                        pj -= 1;
                        let pi = mf.insts[pj];
                        if (pi.fl & m::MIF_DEAD) != 0 {
                            continue;
                        }
                        if pi.op == m::MI_COPY && pi.dst == ins.src0 && ins.src1 != pi.dst && is_gp(pi.src0) && (pi.sz >= ins.sz || pi.sz >= 8) {
                            ins.src0 = pi.src0;
                        }
                        break;
                    }
                    mf.insts[idx] = ins;
                }
            }
            // Dead in-place `MI_MOVZX`/`MI_MOVSX` whose sole immediate consumer only reads `<= ins.sub` bytes.
            if next_idx < hi && (ins.op == m::MI_MOVZX || ins.op == m::MI_MOVSX) && is_gp(ins.dst) && ins.dst == ins.src0 && ins.sub != 0 && (ov_after_next & rbit(
                ins.dst,
            )) != 0 {
                let rd = ins.dst;
                let u = mf.insts[next_idx];
                let narrow_only = (u.op == m::MI_CMP_RR || u.op == m::MI_CMP_RI || u.op == m::MI_TEST_RR || u.op == m::MI_TEST_RI) && u.sz <= ins.sub || (u.op == m::MI_CMP_RM || u.op == m::MI_TEST_RM) && u.sz <= ins.sub && u.base != rd && u.idx != rd || u.op == m::MI_STORE && u.sz <= ins.sub && u.src0 == rd && u.base != rd && u.idx != rd;
                if narrow_only {
                    mf.insts.index_mut(idx).fl |= m::MIF_DEAD;
                    continue;
                }
            }
            // Narrow `MI_LOAD(sz=8, r)` / `MI_SPILL_LD(sz=8, r)` immediately followed by zero-extending
            // `MI_COPY(sz=4, d, r)` into a 32-bit load directly into `d` (`movq mem, %rcx; movl %ecx, %ecx`
            // -> `movl mem, %ecx`) when `d == r` or `r` is dead after the copy.
            if next_idx < hi && (ins.op == m::MI_LOAD || ins.op == m::MI_SPILL_LD && (ins.fl & m::MIF_FP) == 0) && ins.sz == 8 && is_gp(
                ins.dst,
            ) && ins.base != m::MEM_RIP && (ins.fl & (m::MIF_GOT | m::MIF_VOLATILE)) == 0 {
                let u = mf.insts[next_idx];
                if u.op == m::MI_COPY && u.sz == 4 && u.src0 == ins.dst && is_gp(u.dst) && (u.dst == ins.dst || (ov_after_next & rbit(
                    ins.dst,
                )) != 0) {
                    ins.sz = 4;
                    ins.dst = u.dst;
                    mf.insts[idx] = ins;
                    mf.insts.index_mut(next_idx).fl |= m::MIF_DEAD;
                    overwritten = ov_after_next;
                    wide_live = wl_after_next;
                    flags_dead = fd_after_next;
                    if is_full_write(&ins) {
                        overwritten |= rbit(ins.dst);
                        wide_live &= ~rbit(ins.dst);
                    }
                    let irmask = inst_reads_mask(mf, &ins, cfg);
                    overwritten &= ~irmask;
                    wide_live |= irmask & 0xFFFFu64;
                    next_idx = hi;
                    for s in 0..48usize {
                        cp_idx[s] = hi;
                    }
                    continue;
                }
            }
            // Fold an immediately preceding `MI_LOAD` / `MI_FP_LOAD` / `MI_SPILL_LD` into the next live
            // consumer (`MI_CMP_*`, `MI_TEST_*`, `MI_ALU_RR`, `MI_IMUL_RR`, `MI_CMOV_RR`, `MI_MOVZX`,
            // `MI_MOVSX`, `MI_FP_ALU_RR`, `MI_FP_CMP_RR`) when the loaded register is dead after that
            // consumer. Because no live instruction executes between the load and the consumer, memory
            // aliasing cannot occur.
            let is_gp_ld = (ins.op == m::MI_LOAD || ins.op == m::MI_SPILL_LD && (ins.fl & m::MIF_FP) == 0) && is_gp(
                ins.dst,
            );
            let is_fp_ld = (ins.op == m::MI_FP_LOAD || ins.op == m::MI_SPILL_LD && (ins.fl & m::MIF_FP) != 0) && is_fp(
                ins.dst,
            ) && ins.sz <= 8;
            let rd_dead_after = next_idx < hi && ((ov_after_next & rbit(ins.dst)) != 0 || is_gp_ld && {
                let u0 = mf.insts[next_idx];
                (u0.op == m::MI_MOVZX || u0.op == m::MI_MOVSX) && u0.dst == ins.dst
            });
            if rd_dead_after && (is_gp_ld || is_fp_ld) && ins.base != m::MEM_RIP && (ins.fl & m::MIF_GOT) == 0 {
                let rd = ins.dst;
                let mut u = mf.insts[next_idx];
                let mut folded = false;
                let non_vol = (ins.fl & m::MIF_VOLATILE) == 0;
                if is_gp_ld {
                    let sz_ok = ins.sz == u.sz || non_vol && u.sz <= ins.sz;
                    if u.op == m::MI_CMP_RI && u.src0 == rd && u.imm_idx != m::NO_REG && sz_ok {
                        u.op = m::MI_CMP_RM;
                        u.src0 = m::NO_REG;
                        folded = true;
                    } else if u.op == m::MI_TEST_RI && u.src0 == rd && u.imm_idx != m::NO_REG {
                        let imm = imm_of(mf, &u);
                        if u.sz <= ins.sz && (ins.sz == u.sz || non_vol) {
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
                        // Mirror `cmp(mem, reg)` -> `cmp(reg, mem)` + mirrored CC on the sole flag user.
                        let mut n2 = next_idx + 1;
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
                                if sole_user && (!flags_live_out[b] || wfl_after) {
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
                    } else if u.op == m::MI_MOVZX && u.src0 == rd && non_vol && (u.sub == 1 || u.sub == 2 || u.sub == 4) && u.sub <= ins.sz {
                        u.op = m::MI_MOVZX_M;
                        u.src0 = m::NO_REG;
                        folded = true;
                    } else if u.op == m::MI_MOVSX && u.src0 == rd && u.sz == 8 && non_vol && (u.sub == 1 || u.sub == 2 || u.sub == 4) && u.sub <= ins.sz {
                        u.op = m::MI_MOVSX_M;
                        u.src0 = m::NO_REG;
                        folded = true;
                    }
                } else if (ins.sz == 4 || ins.sz == 8) && ins.sz == u.sz {
                    if u.op == m::MI_FP_ALU_RR && u.sub <= m::FP_DIV && u.dst == u.src0 && u.src1 == rd && u.dst != rd {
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
                    if ins.op == m::MI_SPILL_LD {
                        u.base = m::MEM_SPILL;
                        u.idx = m::NO_REG;
                        u.scale = 0;
                        u.disp = ins.disp;
                        u.fl |= m::MIF_SPILL_FOLDED;
                    } else {
                        u.base = ins.base;
                        u.idx = ins.idx;
                        u.scale = ins.scale;
                        u.disp = ins.disp;
                        if ins.base == m::MEM_SPILL {
                            u.fl |= m::MIF_SPILL_FOLDED;
                        }
                    }
                    mf.insts[next_idx] = u;
                    mf.insts.index_mut(idx).fl |= m::MIF_DEAD;
                    // Recompute liveness state across the rewritten consumer `u`.
                    overwritten = ov_after_next;
                    wide_live = wl_after_next;
                    flags_dead = fd_after_next;
                    if inst_writes_flags(&u) {
                        flags_dead = true;
                    }
                    if inst_reads_flags(&u) {
                        flags_dead = false;
                    }
                    if is_full_write(&u) {
                        overwritten |= rbit(u.dst);
                        wide_live &= ~rbit(u.dst);
                    }
                    let urmask = inst_reads_mask(mf, &u, cfg);
                    overwritten &= ~urmask;
                    wide_live |= urmask & 0xFFFFu64;
                    next_idx = hi;
                    for s in 0..48usize {
                        cp_idx[s] = hi;
                    }
                    continue;
                }
            }
            // Backward copy-destination retargeting: if a non-tied producer writes `r` and a later
            // `MI_COPY d, r` (where `r` dies and neither `r` nor `d` is touched in between) moves it
            // to `d`, write directly into `d` and delete the `MI_COPY`.
            let retarget_op = !is_tied_op(ins.op, ins.sub) && (ins.fl & m::MIF_TIED) == 0 && (switch ins.op {
                m::MI_LOAD | m::MI_FP_LOAD | m::MI_SPILL_LD | m::MI_MOVI | m::MI_FP_MOVI | m::MI_LEA | m::MI_MOVSX | m::MI_MOVZX | m::MI_MOVSX_M | m::MI_MOVZX_M | m::MI_IMUL_RRI | m::MI_SHX => true,
                m::MI_BIT => ins.sub != m::BIT_BSWAP && ins.sub != m::BIT_BTC_RI,
                m::MI_SYMADDR => ins.sub == 0 || ins.sub == 3,
                _ => false,
            });
            if retarget_op && is_phys(ins.dst) && cp_idx[ins.dst as usize] < hi {
                let r = ins.dst;
                let d = cp_dst[r as usize];
                let csz = cp_sz[r as usize];
                let w_ok = if is_fp(r) {
                    csz >= ins.sz
                } else {
                    csz >= 8 || csz == 4 && ins.sz <= 4
                };
                if is_phys(d) && d != x::RSP as u32 && is_fp(d) == is_fp(r) && w_ok {
                    mf.insts.index_mut(cp_idx[r as usize]).fl |= m::MIF_DEAD;
                    ins.dst = d;
                    mf.insts[idx] = ins;
                    overwritten |= rbit(r);
                    cp_idx[r as usize] = hi;
                    for s in 0..48usize {
                        if cp_idx[s] < hi && (s as u32 == d || cp_dst[s] == d || cp_dst[s] == r) {
                            cp_idx[s] = hi;
                        }
                    }
                }
            }
            // Fold `MI_SETCC dst; xor dst, 1` (with dead flags) -> invert `MI_SETCC` condition.
            if ins.op == m::MI_SETCC && is_gp(ins.dst) && next_idx < hi && fd_after_next {
                let ni = mf.insts[next_idx];
                if ni.op == m::MI_ALU_RI && ni.sub == x::XOR as u8 && ni.dst == ins.dst && ni.src0 == ins.dst && imm_of(
                    mf,
                    &ni,
                ) == 1 {
                    ins.sub ^= 1;
                    mf.insts.index_mut(idx).sub = ins.sub;
                    mf.insts.index_mut(next_idx).fl |= m::MIF_DEAD;
                    overwritten = ov_after_next;
                    wide_live = wl_after_next;
                    flags_dead = fd_after_next;
                }
            }
            ov_after_next = overwritten;
            wl_after_next = wide_live;
            fd_after_next = flags_dead;
            next_idx = idx;
            let cp_cand = ins.op == m::MI_COPY && is_phys(ins.dst) && is_phys(ins.src0) && ins.dst != ins.src0 && (overwritten & rbit(
                ins.src0,
            )) != 0;
            // If `MI_SETCC` writes a GP reg whose upper bits (8..63) are never read before overwrite,
            // mark `sz = 0` so emission skips the redundant `movzbl %r8, %r32`.
            if ins.op == m::MI_SETCC && is_gp(ins.dst) && (wide_live & rbit(ins.dst)) == 0 {
                mf.insts.index_mut(idx).sz = 0;
            }
            if wfl {
                flags_dead = true;
            }
            if inst_reads_flags(&ins) {
                flags_dead = false;
            }
            let dst_was_wide = is_gp(ins.dst) && (wide_live & rbit(ins.dst)) != 0;
            if is_full_write(&ins) {
                overwritten |= rbit(ins.dst);
                if !(ins.op == m::MI_SETCC && mf.insts[idx].sz == 0) {
                    wide_live &= ~rbit(ins.dst);
                }
            }
            let rmask = inst_reads_mask(mf, &ins, cfg);
            let wmask = inst_writes_mask(mf, &ins);
            let touch = rmask | wmask;
            if ins.op == m::MI_CALL || ins.op == m::MI_TAILCALL || ins.op == m::MI_RET || ins.op == m::MI_TRAP {
                for s in 0..48usize {
                    cp_idx[s] = hi;
                }
            } else {
                for s in 0..48usize {
                    if cp_idx[s] < hi && ((touch & rbit(s as u32)) != 0 || (touch & rbit(cp_dst[s])) != 0) {
                        cp_idx[s] = hi;
                    }
                }
                if cp_cand {
                    cp_idx[ins.src0 as usize] = idx;
                    cp_dst[ins.src0 as usize] = ins.dst;
                    cp_sz[ins.src0 as usize] = ins.sz;
                }
            }
            overwritten &= ~rmask;
            // Track reads that may depend on bits 8..63 of a GP register.
            if ins.op == m::MI_TEST_RR || ins.op == m::MI_TEST_RI || ins.op == m::MI_CMP_RR || ins.op == m::MI_CMP_RI {
                if ins.sz != 1 {
                    wide_live |= rmask & 0xFFFFu64;
                }
            } else if ins.op == m::MI_ALU_RR || ins.op == m::MI_ALU_RI {
                let bit_op = ins.sub == x::AND as u8 || ins.sub == x::OR as u8 || ins.sub == x::XOR as u8;
                if ins.sz != 1 && !(bit_op && !dst_was_wide && fd_after_next) {
                    wide_live |= rmask & 0xFFFFu64;
                }
            } else if ins.op == m::MI_TEST_RM || ins.op == m::MI_CMP_RM || ins.op == m::MI_ALU_RM {
                if ins.sz != 1 {
                    wide_live |= rmask & 0xFFFFu64;
                } else {
                    if is_gp(ins.base) {
                        wide_live |= rbit(ins.base);
                    }
                    if is_gp(ins.idx) {
                        wide_live |= rbit(ins.idx);
                    }
                }
            } else if ins.op == m::MI_COPY && is_gp(ins.dst) && is_gp(ins.src0) {
                if dst_was_wide {
                    wide_live |= rbit(ins.src0);
                }
            } else if ins.op == m::MI_CMOV_RR && is_gp(ins.dst) {
                if dst_was_wide {
                    wide_live |= rmask & 0xFFFFu64;
                }
            } else if ins.op == m::MI_CMOV_RM && is_gp(ins.dst) {
                if dst_was_wide && is_gp(ins.src0) {
                    wide_live |= rbit(ins.src0);
                }
                if is_gp(ins.base) {
                    wide_live |= rbit(ins.base);
                }
                if is_gp(ins.idx) {
                    wide_live |= rbit(ins.idx);
                }
            } else if ins.op == m::MI_STORE {
                if ins.sz != 1 && is_gp(ins.src0) {
                    wide_live |= rbit(ins.src0);
                }
                if is_gp(ins.base) {
                    wide_live |= rbit(ins.base);
                }
                if is_gp(ins.idx) {
                    wide_live |= rbit(ins.idx);
                }
            } else if ins.op == m::MI_SPILL_ST && ins.sz == 1 {
                // 1-byte spill store only reads the low byte of `src0`.
            } else if ins.op == m::MI_MOVZX && ins.sub == 1 {
                // `movzbl` reads only the low byte of `src0`.
            } else if ins.op == m::MI_RET && ins.sz == 1 && mf.ret_mask == rbit(x::RAX) {
                // 1-byte scalar return reads only `%al`.
            } else {
                wide_live |= rmask & 0xFFFFu64;
            }
            if ins.op == m::MI_CALL {
                let clob = if ins.imm_idx as usize < mf.calls.len() {
                    mf.calls[ins.imm_idx as usize].clob_mask
                } else {
                    0u64
                };
                overwritten = clob & ~rmask & ~keep_mask;
                wide_live = (wide_live & ~clob | rmask | keep_mask) & 0xFFFFu64;
                flags_dead = true;
            } else if ins.op == m::MI_TRAP {
                overwritten = gra::PHYS_MASK & ~keep_mask;
                wide_live = keep_mask & 0xFFFFu64;
                flags_dead = true;
            } else if ins.op == m::MI_RET {
                overwritten = gra::PHYS_MASK & ~rmask & ~keep_mask;
                wide_live = if ins.sz == 1 && mf.ret_mask == rbit(x::RAX) {
                    keep_mask & 0xFFFFu64
                } else {
                    (rmask | keep_mask) & 0xFFFFu64
                };
                flags_dead = true;
            } else if ins.op == m::MI_TAILCALL {
                overwritten = gra::PHYS_MASK & ~rmask & ~keep_mask;
                wide_live = (rmask | keep_mask) & 0xFFFFu64;
                flags_dead = true;
            } else if ins.op == m::MI_JMP {
                wide_live |= (wide_out[b] as u64 | keep_mask) & 0xFFFFu64;
                flags_dead = !flags_live_out[b];
            } else if ins.op == m::MI_JTBL {
                wide_live |= (wide_out[b] as u64 | keep_mask) & 0xFFFFu64;
                flags_dead = true;
            } else if ins.op == m::MI_JCC {
                wide_live |= (wide_out[b] as u64 | keep_mask) & 0xFFFFu64;
                flags_dead = false;
            }
        }
        // Hoist `MI_MOVI(0, dst=r)` past an immediately preceding flag-setting `CMP`/`TEST`/`BT`
        // that does not read `r`, unlocking 2-byte zero-cycle `xorl r32, r32` before `MI_CMOV`.
        let mut prev_live: usize = hi;
        for i in lo..hi {
            let cur = mf.insts[i];
            if (cur.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if cur.op == m::MI_MOVI && is_gp(cur.dst) && imm_of(mf, &cur) == 0 && prev_live < hi {
                let pv = mf.insts[prev_live];
                let is_cmp = pv.op == m::MI_CMP_RR || pv.op == m::MI_CMP_RI || pv.op == m::MI_CMP_RM || pv.op == m::MI_TEST_RR || pv.op == m::MI_TEST_RI || pv.op == m::MI_TEST_RM || pv.op == m::MI_BT_RR || pv.op == m::MI_BT_RI;
                if is_cmp && !inst_reads_flags(&pv) && (inst_reads_mask(mf, &pv, cfg) & rbit(cur.dst)) == 0 {
                    mf.insts[prev_live] = cur;
                    mf.insts[i] = pv;
                    // `pv` is now at `i`, so keep `prev_live = i` for chained zero-inits.
                    prev_live = i;
                    continue;
                }
            }
            prev_live = i;
        }
    }

    // ---- Pass 3.2: Cross-block dead spill-store elimination & spill-store sinking past early exits ----
    // Moves entry-block (and non-loop) `MI_SPILL_ST` past conditional fast-exit branches into the
    // single-predecessor successor that actually reads the slot, and kills cross-block dead spill stores.
    let nslots_c = mf.slot_off.len();
    if nslots_c > 0 && nslots_c <= 128 && nblk_l >= 2 && converged {
        let mut s_use0 = Vector::<u64>::with_capacity(nblk_l);
        let mut s_use1 = Vector::<u64>::with_capacity(nblk_l);
        let mut s_def0 = Vector::<u64>::with_capacity(nblk_l);
        let mut s_def1 = Vector::<u64>::with_capacity(nblk_l);
        let mut s_in0 = Vector::<u64>::with_capacity(nblk_l);
        let mut s_in1 = Vector::<u64>::with_capacity(nblk_l);
        let mut s_out0 = Vector::<u64>::with_capacity(nblk_l);
        let mut s_out1 = Vector::<u64>::with_capacity(nblk_l);
        let mut sp_pred = Vector::<u32>::new();
        sp_pred.resize_default(nblk_l);
        sp_pred[0] = 1;
        let mut sp_sole = Vector::<u32>::new();
        sp_sole.resize_default(nblk_l);
        for bi in 0..nblk_l {
            sp_sole[bi] = m::NONE_BLK;
        }
        let mut s_succ_off = Vector::<u32>::with_capacity(nblk_l + 1);
        let mut s_succs = Vector::<u32>::with_capacity(nblk_l * 2);
        let mut s_br0 = Vector::<u32>::with_capacity(nblk_l);
        let mut s_br1 = Vector::<u32>::with_capacity(nblk_l);
        let mut sp_safe = true;
        for b in 0..nblk_l {
            let blk = mf.blocks[b];
            let mut u0: u64 = 0;
            let mut u1: u64 = 0;
            let mut d0: u64 = 0;
            let mut d1: u64 = 0;
            s_succ_off.push(s_succs.len() as u32);
            let mut last_op = m::MI_NOP;
            let mut jcc_t: u32 = m::NONE_BLK;
            let mut jmp_t: u32 = m::NONE_BLK;
            let mut n_jcc: u32 = 0;
            let mut n_jmp: u32 = 0;
            let mut has_other_ctrl = false;
            for i in blk.lo as usize..blk.hi as usize {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                last_op = ins.op;
                if ins.op == m::MI_SPILL_ST && ins.disp >= 0 && ins.disp as usize < nslots_c {
                    let s = ins.disp as u32;
                    if s < 64 {
                        let bit = 1u64 << s as u64;
                        if (u0 & bit) == 0 {
                            d0 |= bit;
                        }
                    } else {
                        let bit = 1u64 << (s - 64) as u64;
                        if (u1 & bit) == 0 {
                            d1 |= bit;
                        }
                    }
                } else if (ins.op == m::MI_SPILL_LD || ins.base == m::MEM_SPILL) && ins.disp >= 0 && ins.disp as usize < nslots_c {
                    if ins.base == m::MEM_SPILL && (ins.op == m::MI_LEA || ins.op == m::MI_STORE || ins.op == m::MI_FP_STORE || ins.op == m::MI_RMW_MR || ins.op == m::MI_RMW_MI) {
                        sp_safe = false;
                    }
                    let s = ins.disp as u32;
                    if s < 64 {
                        let bit = 1u64 << s as u64;
                        if (d0 & bit) == 0 {
                            u0 |= bit;
                        }
                    } else {
                        let bit = 1u64 << (s - 64) as u64;
                        if (d1 & bit) == 0 {
                            u1 |= bit;
                        }
                    }
                }
                if ins.op == m::MI_JCC && ins.disp >= 0 && ins.disp as usize < nblk_l {
                    let t = ins.disp as u32;
                    s_succs.push(t);
                    sp_pred[t as usize] += 1;
                    if sp_sole[t as usize] == m::NONE_BLK {
                        sp_sole[t as usize] = b as u32;
                    }
                    jcc_t = t;
                    n_jcc += 1;
                } else if ins.op == m::MI_JMP && ins.disp >= 0 && ins.disp as usize < nblk_l {
                    let t = ins.disp as u32;
                    s_succs.push(t);
                    sp_pred[t as usize] += 1;
                    if sp_sole[t as usize] == m::NONE_BLK {
                        sp_sole[t as usize] = b as u32;
                    }
                    jmp_t = t;
                    n_jmp += 1;
                } else if ins.op == m::MI_JTBL && ins.imm_idx as usize < mf.jtbls.len() {
                    has_other_ctrl = true;
                    let jt = mf.jtbls[ins.imm_idx as usize];
                    if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nblk_l {
                        s_succs.push(jt.def_blk);
                        sp_pred[jt.def_blk as usize] += 2;
                    }
                    let lo_t = jt.tgt_lo as usize;
                    let hi_t = lo_t + jt.tgt_len as usize;
                    for ti in lo_t..hi_t {
                        let tb = mf.jt_targets[ti];
                        if tb as usize < nblk_l {
                            s_succs.push(tb);
                            sp_pred[tb as usize] += 2;
                        }
                    }
                } else if ins.op == m::MI_RET || ins.op == m::MI_TRAP || ins.op == m::MI_TAILCALL {
                    has_other_ctrl = true;
                }
            }
            let has_ft = b + 1 < nblk_l && last_op != m::MI_JMP && last_op != m::MI_RET && last_op != m::MI_TRAP && last_op != m::MI_TAILCALL && last_op != m::MI_JTBL;
            if has_ft {
                let ft = (b + 1) as u32;
                s_succs.push(ft);
                sp_pred[ft as usize] += 1;
                if sp_sole[ft as usize] == m::NONE_BLK {
                    sp_sole[ft as usize] = b as u32;
                }
            }
            if !has_other_ctrl && n_jcc == 1 && n_jmp == 1 && last_op == m::MI_JMP && jcc_t != jmp_t {
                s_br0.push(jcc_t);
                s_br1.push(jmp_t);
            } else if !has_other_ctrl && n_jcc == 1 && n_jmp == 0 && last_op == m::MI_JCC && has_ft && jcc_t != (b + 1) as u32 {
                s_br0.push(jcc_t);
                s_br1.push((b + 1) as u32);
            } else {
                s_br0.push(m::NONE_BLK);
                s_br1.push(m::NONE_BLK);
            }
            s_use0.push(u0);
            s_use1.push(u1);
            s_def0.push(d0);
            s_def1.push(d1);
            s_in0.push(u0);
            s_in1.push(u1);
            s_out0.push(0);
            s_out1.push(0);
        }
        s_succ_off.push(s_succs.len() as u32);
        if sp_safe {
            // Pre-sinking sole-predecessor `MI_SPILL_LD` forwarding: propagate up to 8 live
            // `(slot -> phys_reg)` bindings across `sp_pred[b] == 1 && sp_sole[b] < b` chains.
            // Deleting reloads on fast-exit blocks exposes their slots as dead for Pass 3.2 sinking.
            let mut out_bind = Vector::<u32>::new();
            out_bind.resize_default(nblk_l * 8);
            let mut slot_from_pred = Vector::<bool>::new();
            slot_from_pred.resize_default(nslots_c);
            for b in 0..nblk_l {
                for s in 0..nslots_c {
                    slot_reg[s] = m::NO_REG;
                    slot_sz[s] = 0;
                    slot_from_pred[s] = false;
                }
                let p = sp_sole[b];
                if b > 0 && sp_pred[b] == 1 && p != m::NONE_BLK && p as usize < b && (mf.blocks[b].flags & m::MBF_AFTER) == (mf.blocks[p as usize].flags & m::MBF_AFTER) {
                    let base_p = p as usize * 8;
                    for bi in 0..8usize {
                        let pk = out_bind[base_p + bi];
                        if pk == 0 {
                            break;
                        }
                        let s = (pk >> 16 & 0x7FFF) as usize;
                        let sz = (pk >> 8 & 0xFF) as u8;
                        let r = pk & 0xFF;
                        if s < nslots_c {
                            slot_reg[s] = r;
                            slot_sz[s] = sz;
                            slot_from_pred[s] = true;
                        }
                    }
                }
                let blk = mf.blocks[b];
                let mut blk_changed = false;
                for i in blk.lo as usize..blk.hi as usize {
                    let mut ins = mf.insts[i];
                    if (ins.fl & m::MIF_DEAD) != 0 {
                        continue;
                    }
                    if ins.op == m::MI_SPILL_LD && ins.disp >= 0 && ins.disp as usize < nslots_c {
                        let s = ins.disp as usize;
                        let sr = slot_reg[s];
                        let ssz = slot_sz[s];
                        let is_fp_ld = (ins.fl & m::MIF_FP) != 0;
                        let exact_sz = ssz == ins.sz || ssz == 0 && ins.sz == 8 || ssz == 8 && ins.sz == 0;
                        let trunc32 = !is_fp_ld && ins.sz == 4 && (ssz == 8 || ssz == 0);
                        if sr != m::NO_REG && is_fp(sr) == is_fp_ld && (exact_sz || trunc32) {
                            let need_live = slot_from_pred[s];
                            if exact_sz && ins.dst == sr {
                                mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                            } else {
                                ins.op = m::MI_COPY;
                                ins.src0 = sr;
                                ins.disp = 0;
                                if is_fp_ld {
                                    ins.fl |= m::MIF_FP;
                                }
                                mf.insts[i] = ins;
                            }
                            blk_changed = true;
                            if need_live {
                                let rb = rbit(sr);
                                let mut cur_b = b;
                                for _hop in 0..nblk_l {
                                    let was_in = (live_in[cur_b] & rb) != 0;
                                    live_in[cur_b] |= rb;
                                    let pb = sp_sole[cur_b];
                                    if cur_b == 0 || sp_pred[cur_b] != 1 || pb == m::NONE_BLK || pb as usize >= cur_b {
                                        break;
                                    }
                                    if was_in && (live_out[pb as usize] & rb) != 0 {
                                        break;
                                    }
                                    live_out[pb as usize] |= rb;
                                    cur_b = pb as usize;
                                }
                            }
                            let wm_d = if is_phys(ins.dst) {
                                rbit(ins.dst)
                            } else {
                                0u64
                            };
                            if wm_d != 0 && ins.dst != sr {
                                for s2 in 0..nslots_c {
                                    if slot_reg[s2] != m::NO_REG && (wm_d & rbit(slot_reg[s2])) != 0 {
                                        slot_reg[s2] = m::NO_REG;
                                        slot_sz[s2] = 0;
                                    }
                                }
                            }
                            continue;
                        }
                    }
                    if ins.op == m::MI_SPILL_ST && ins.disp >= 0 && ins.disp as usize < nslots_c {
                        let s = ins.disp as usize;
                        if is_phys(ins.src0) && ins.src0 != x::RSP as u32 {
                            slot_reg[s] = ins.src0;
                            slot_sz[s] = ins.sz;
                            slot_from_pred[s] = false;
                        } else {
                            slot_reg[s] = m::NO_REG;
                            slot_sz[s] = 0;
                            slot_from_pred[s] = false;
                        }
                        continue;
                    }
                    let wm = if ins.op == m::MI_ASM {
                        ~0u64
                    } else {
                        inst_writes_mask(mf, &ins)
                    };
                    if wm != 0 {
                        for s2 in 0..nslots_c {
                            if slot_reg[s2] != m::NO_REG && (wm & rbit(slot_reg[s2])) != 0 {
                                slot_reg[s2] = m::NO_REG;
                                slot_sz[s2] = 0;
                            }
                        }
                    }
                }
                if blk_changed {
                    let mut u0: u64 = 0;
                    let mut u1: u64 = 0;
                    let mut d0: u64 = 0;
                    let mut d1: u64 = 0;
                    for i in blk.lo as usize..blk.hi as usize {
                        let ins = mf.insts[i];
                        if (ins.fl & m::MIF_DEAD) != 0 {
                            continue;
                        }
                        if ins.op == m::MI_SPILL_ST && ins.disp >= 0 && ins.disp as usize < nslots_c {
                            let s = ins.disp as u32;
                            if s < 64 {
                                let bit = 1u64 << s as u64;
                                if (u0 & bit) == 0 {
                                    d0 |= bit;
                                }
                            } else {
                                let bit = 1u64 << (s - 64) as u64;
                                if (u1 & bit) == 0 {
                                    d1 |= bit;
                                }
                            }
                        } else if (ins.op == m::MI_SPILL_LD || ins.base == m::MEM_SPILL) && ins.disp >= 0 && ins.disp as usize < nslots_c {
                            let s = ins.disp as u32;
                            if s < 64 {
                                let bit = 1u64 << s as u64;
                                if (d0 & bit) == 0 {
                                    u0 |= bit;
                                }
                            } else {
                                let bit = 1u64 << (s - 64) as u64;
                                if (d1 & bit) == 0 {
                                    u1 |= bit;
                                }
                            }
                        }
                    }
                    s_use0[b] = u0;
                    s_use1[b] = u1;
                    s_def0[b] = d0;
                    s_def1[b] = d1;
                    s_in0[b] = u0;
                    s_in1[b] = u1;
                }
                let mut n_out: usize = 0;
                let base_b = b * 8;
                for s in 0..nslots_c {
                    let sr = slot_reg[s];
                    if sr != m::NO_REG && is_phys(sr) && sr < 48 {
                        out_bind[base_b + n_out] = 0x80000000u32 | s as u32 << 16 | slot_sz[s] as u32 << 8 | sr;
                        n_out += 1;
                        if n_out == 8 {
                            break;
                        }
                    }
                }
            }

            let mut sp_conv = false;
            let sp_max: usize = if nblk_l * 2 + 16 > 128 {
                128
            } else {
                nblk_l * 2 + 16
            };
            for _ in 0..sp_max {
                let mut ch = false;
                let mut b = nblk_l;
                while b > 0 {
                    b -= 1;
                    let mut o0: u64 = 0;
                    let mut o1: u64 = 0;
                    for si in s_succ_off[b] as usize..s_succ_off[b + 1] as usize {
                        let t = s_succs[si] as usize;
                        o0 |= s_in0[t];
                        o1 |= s_in1[t];
                    }
                    s_out0[b] = o0;
                    s_out1[b] = o1;
                    let n0 = s_use0[b] | o0 & ~s_def0[b];
                    let n1 = s_use1[b] | o1 & ~s_def1[b];
                    if n0 != s_in0[b] || n1 != s_in1[b] {
                        s_in0[b] = n0;
                        s_in1[b] = n1;
                        ch = true;
                    }
                }
                if !ch {
                    sp_conv = true;
                    break;
                }
            }
            if sp_conv {
                let mut sink0 = Vector::<m::MInst>::new();
                let mut sink1 = Vector::<m::MInst>::new();
                for _round in 0..3u32 {
                    let mut any_sunk = false;
                    for b in 0..nblk_l {
                        let blk = mf.blocks[b];
                        let t0 = s_br0[b];
                        let t1 = s_br1[b];
                        let can_br = t0 != m::NONE_BLK && t1 != m::NONE_BLK && t0 as usize != b && t1 as usize != b;
                        let can_s0 = can_br && t0 != 0 && sp_pred[t0 as usize] == 1 && (mf.blocks[t0 as usize].flags & m::MBF_AFTER) == (blk.flags & m::MBF_AFTER) && mf.blocks[t0 as usize].loop_depth <= blk.loop_depth;
                        let can_s1 = can_br && t1 != 0 && sp_pred[t1 as usize] == 1 && (mf.blocks[t1 as usize].flags & m::MBF_AFTER) == (blk.flags & m::MBF_AFTER) && mf.blocks[t1 as usize].loop_depth <= blk.loop_depth;
                        sink0.truncate(0);
                        sink1.truncate(0);
                        for i in blk.lo as usize..blk.hi as usize {
                            let mut ins = mf.insts[i];
                            if (ins.fl & m::MIF_DEAD) != 0 {
                                continue;
                            }
                            if ins.op == m::MI_JCC {
                                break;
                            }
                            if ins.op != m::MI_SPILL_ST || ins.disp < 0 || ins.disp as usize >= nslots_c {
                                continue;
                            }
                            let s = ins.disp as u32;
                            let mut r = ins.src0;
                            let mut read_in_b = false;
                            let mut over_in_b = false;
                            let mut r_clob = !is_phys(r) || r == x::RSP as u32;
                            let mut rb = if r_clob {
                                0u64
                            } else {
                                rbit(r)
                            };
                            for k in i + 1..blk.hi as usize {
                                let u = mf.insts[k];
                                if (u.fl & m::MIF_DEAD) != 0 {
                                    continue;
                                }
                                if (u.op == m::MI_SPILL_LD || u.base == m::MEM_SPILL) && u.disp == ins.disp {
                                    read_in_b = true;
                                    break;
                                }
                                if u.op == m::MI_SPILL_ST && u.disp == ins.disp {
                                    over_in_b = true;
                                    break;
                                }
                                if !r_clob && ((inst_writes_mask(mf, &u) & rb) != 0 || u.op == m::MI_ASM) {
                                    r_clob = true;
                                }
                            }
                            if read_in_b {
                                continue;
                            }
                            if over_in_b {
                                mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                                continue;
                            }
                            let live_out_s = if s < 64 {
                                (s_out0[b] & 1u64 << s as u64) != 0
                            } else {
                                (s_out1[b] & 1u64 << (s - 64) as u64) != 0
                            };
                            if !live_out_s {
                                mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                                continue;
                            }
                            if !can_br || !is_phys(r) || r == x::RSP as u32 {
                                continue;
                            }
                            let in0 = if s < 64 {
                                (s_in0[t0 as usize] & 1u64 << s as u64) != 0
                            } else {
                                (s_in1[t0 as usize] & 1u64 << (s - 64) as u64) != 0
                            };
                            let in1 = if s < 64 {
                                (s_in0[t1 as usize] & 1u64 << s as u64) != 0
                            } else {
                                (s_in1[t1 as usize] & 1u64 << (s - 64) as u64) != 0
                            };
                            // Determine sink target: sole-pred successor (`sink_side = 0/1`) or
                            // 2-pred short-circuit diamond (`b -> {mid, slow}`, `mid -> {fast, slow}`).
                            let mut sink_side: i32 = -1;
                            let mut d_mid: usize = nblk_l;
                            if in0 && !in1 && can_s0 {
                                sink_side = 0;
                            } else if !in0 && in1 && can_s1 {
                                sink_side = 1;
                            } else if in0 && in1 {
                                for side in 0..2u32 {
                                    let mid_b = if side == 0 {
                                        t0
                                    } else {
                                        t1
                                    } as usize;
                                    let slow_b = if side == 0 {
                                        t1
                                    } else {
                                        t0
                                    } as usize;
                                    if mid_b == 0 || slow_b == 0 || mid_b == slow_b || sp_pred[mid_b] != 1 || sp_pred[slow_b] != 2 {
                                        continue;
                                    }
                                    if (mf.blocks[slow_b].flags & m::MBF_AFTER) != (blk.flags & m::MBF_AFTER) || mf.blocks[slow_b].loop_depth > blk.loop_depth {
                                        continue;
                                    }
                                    let mb0 = s_br0[mid_b];
                                    let mb1 = s_br1[mid_b];
                                    if mb0 == m::NONE_BLK || mb1 == m::NONE_BLK {
                                        continue;
                                    }
                                    let other_b = if mb0 as usize == slow_b {
                                        mb1 as usize
                                    } else if mb1 as usize == slow_b {
                                        mb0 as usize
                                    } else {
                                        continue;
                                    };
                                    let mid_touch = if s < 64 {
                                        ((s_use0[mid_b] | s_def0[mid_b]) & 1u64 << s as u64) != 0
                                    } else {
                                        ((s_use1[mid_b] | s_def1[mid_b]) & 1u64 << (s - 64) as u64) != 0
                                    };
                                    let in_other = if s < 64 {
                                        (s_in0[other_b] & 1u64 << s as u64) != 0
                                    } else {
                                        (s_in1[other_b] & 1u64 << (s - 64) as u64) != 0
                                    };
                                    if !mid_touch && !in_other {
                                        sink_side = if side == 0 {
                                            1i32
                                        } else {
                                            0i32
                                        };
                                        d_mid = mid_b;
                                        break;
                                    }
                                }
                            }
                            if sink_side < 0 {
                                continue;
                            }
                            // If `r` was clobbered in `b`, check for a live copy alias `r2` first,
                            // else try renaming the single dead local def of `r` in `b`.
                            if r_clob && is_gp(r) {
                                let mut alias_r = m::NO_REG;
                                for k in i + 1..blk.hi as usize {
                                    let u = mf.insts[k];
                                    if (u.fl & m::MIF_DEAD) != 0 {
                                        continue;
                                    }
                                    if (u.op == m::MI_COPY && u.src0 == r && (u.sz == 0 || ins.sz == 0 || u.sz >= ins.sz) || u.op == m::MI_MOVZX && u.src0 == r && ins.sz != 0 && u.sub >= ins.sz) && is_gp(
                                        u.dst,
                                    ) && u.dst != r && u.dst != x::RSP as u32 {
                                        let ab = rbit(u.dst);
                                        let mut a_ok = true;
                                        for k2 in k + 1..blk.hi as usize {
                                            let u2 = mf.insts[k2];
                                            if (u2.fl & m::MIF_DEAD) != 0 {
                                                continue;
                                            }
                                            if (inst_writes_mask(mf, &u2) & ab) != 0 || u2.op == m::MI_ASM {
                                                a_ok = false;
                                                break;
                                            }
                                        }
                                        if a_ok {
                                            alias_r = u.dst;
                                            break;
                                        }
                                    }
                                    if (inst_writes_mask(mf, &u) & rb) != 0 || u.op == m::MI_ASM {
                                        break;
                                    }
                                }
                                if alias_r != m::NO_REG {
                                    r = alias_r;
                                    rb = rbit(r);
                                    ins.src0 = r;
                                    r_clob = false;
                                } else if try_free_reg_for_sink(mf, b, i + 1, r, &live_out, cfg) {
                                    r_clob = false;
                                }
                            }
                            if r_clob {
                                continue;
                            }
                            if d_mid < nblk_l {
                                // Ensure `r` is also unclobbered across `d_mid` (renaming a dead
                                // local scratch def inside `d_mid` if needed, e.g. `mov $mask, r10`).
                                let mblk = mf.blocks[d_mid];
                                let mut m_clob = false;
                                for mk in mblk.lo as usize..mblk.hi as usize {
                                    let mu = mf.insts[mk];
                                    if (mu.fl & m::MIF_DEAD) != 0 {
                                        continue;
                                    }
                                    if (inst_writes_mask(mf, &mu) & rb) != 0 || mu.op == m::MI_ASM {
                                        m_clob = true;
                                        break;
                                    }
                                }
                                if m_clob && !try_free_reg_for_sink(mf, d_mid, mblk.lo as usize, r, &live_out, cfg) {
                                    continue;
                                }
                            }
                            if sink_side == 0 {
                                sink0.push(ins);
                                mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                                live_out[b] |= rb;
                                live_in[t0 as usize] |= rb;
                                if d_mid < nblk_l {
                                    live_in[d_mid] |= rb;
                                    live_out[d_mid] |= rb;
                                    if s < 64 {
                                        let bit = 1u64 << s as u64;
                                        s_in0[d_mid] &= ~bit;
                                        s_out0[d_mid] &= ~bit;
                                    } else {
                                        let bit = 1u64 << (s - 64) as u64;
                                        s_in1[d_mid] &= ~bit;
                                        s_out1[d_mid] &= ~bit;
                                    }
                                }
                            } else {
                                sink1.push(ins);
                                mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                                live_out[b] |= rb;
                                live_in[t1 as usize] |= rb;
                                if d_mid < nblk_l {
                                    live_in[d_mid] |= rb;
                                    live_out[d_mid] |= rb;
                                    if s < 64 {
                                        let bit = 1u64 << s as u64;
                                        s_in0[d_mid] &= ~bit;
                                        s_out0[d_mid] &= ~bit;
                                    } else {
                                        let bit = 1u64 << (s - 64) as u64;
                                        s_in1[d_mid] &= ~bit;
                                        s_out1[d_mid] &= ~bit;
                                    }
                                }
                            }
                        }
                        if sink0.len() != 0 {
                            any_sunk = true;
                            let dst_b = t0 as usize;
                            let dblk = mf.blocks[dst_b];
                            let new_lo = mf.insts.len() as u32;
                            for si in 0..sink0.len() {
                                mf.insts.push(sink0[si]);
                                let s = sink0[si].disp as u32;
                                if s < 64 {
                                    let bit = 1u64 << s as u64;
                                    s_in0[dst_b] &= ~bit;
                                    s_out0[b] &= ~bit;
                                } else {
                                    let bit = 1u64 << (s - 64) as u64;
                                    s_in1[dst_b] &= ~bit;
                                    s_out1[b] &= ~bit;
                                }
                            }
                            for di in dblk.lo as usize..dblk.hi as usize {
                                let dins = mf.insts[di];
                                if (dins.fl & m::MIF_DEAD) == 0 {
                                    mf.insts.push(dins);
                                }
                            }
                            mf.blocks.index_mut(dst_b).lo = new_lo;
                            mf.blocks.index_mut(dst_b).hi = mf.insts.len() as u32;
                        }
                        if sink1.len() != 0 {
                            any_sunk = true;
                            let dst_b = t1 as usize;
                            let dblk = mf.blocks[dst_b];
                            let new_lo = mf.insts.len() as u32;
                            for si in 0..sink1.len() {
                                mf.insts.push(sink1[si]);
                                let s = sink1[si].disp as u32;
                                if s < 64 {
                                    let bit = 1u64 << s as u64;
                                    s_in0[dst_b] &= ~bit;
                                    s_out0[b] &= ~bit;
                                } else {
                                    let bit = 1u64 << (s - 64) as u64;
                                    s_in1[dst_b] &= ~bit;
                                    s_out1[b] &= ~bit;
                                }
                            }
                            for di in dblk.lo as usize..dblk.hi as usize {
                                let dins = mf.insts[di];
                                if (dins.fl & m::MIF_DEAD) == 0 {
                                    mf.insts.push(dins);
                                }
                            }
                            mf.blocks.index_mut(dst_b).lo = new_lo;
                            mf.blocks.index_mut(dst_b).hi = mf.insts.len() as u32;
                        }
                    }
                    if !any_sunk {
                        break;
                    }
                }
            }
        }
    }

    // ---- Pass 3.3: Post-DCE & post-sinking redundant `MI_SPILL_LD` / `MEM_SPILL` forwarding ----
    // Pass 3 DCE deletes dead `MI_COPY`s that invalidated `slot_reg` in Pass 1, and Pass 3.2
    // prepends sunk `MI_SPILL_ST`s directly into consumer blocks; a fast local scan deletes
    // now-redundant reloads and unfolds `MEM_SPILL` compares/ALU back to reg-reg/reg-imm
    // (avoiding partial store-to-load forwarding stalls), then drops any now-unread `MI_SPILL_ST`.
    if nslots_c > 0 && nslots_c <= nslots {
        let mut any_p33_fwd = false;
        for b in 0..nblk_l {
            let blk = mf.blocks[b];
            for s in 0..nslots_c {
                slot_reg[s] = m::NO_REG;
                slot_sz[s] = 0;
            }
            for i in blk.lo as usize..blk.hi as usize {
                let mut ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if ins.op == m::MI_SPILL_ST && ins.disp >= 0 && ins.disp as usize < nslots_c && is_phys(ins.src0) {
                    let s = ins.disp as usize;
                    slot_reg[s] = ins.src0;
                    slot_sz[s] = ins.sz;
                    continue;
                }
                if ins.op == m::MI_SPILL_LD && ins.disp >= 0 && ins.disp as usize < nslots_c {
                    let s = ins.disp as usize;
                    let r = slot_reg[s];
                    if r != m::NO_REG && is_fp(r) == ((ins.fl & m::MIF_FP) != 0) {
                        let ss = if slot_sz[s] == 0 {
                            8u8
                        } else {
                            slot_sz[s]
                        };
                        let ls = if ins.sz == 0 {
                            8u8
                        } else {
                            ins.sz
                        };
                        let width_ok = if is_fp(r) {
                            ss == ls
                        } else {
                            ss >= ls
                        };
                        if width_ok {
                            if ins.dst == r && (is_fp(r) || ls >= 8) {
                                mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                                any_p33_fwd = true;
                                continue;
                            } else if ins.dst != r {
                                ins.op = m::MI_COPY;
                                ins.src0 = r;
                                ins.disp = 0;
                                mf.insts[i] = ins;
                                any_p33_fwd = true;
                            }
                        }
                    }
                } else if ins.base == m::MEM_SPILL && ins.disp >= 0 && ins.disp as usize < nslots_c {
                    let s = ins.disp as usize;
                    let r = slot_reg[s];
                    if is_gp(r) {
                        let ss = if slot_sz[s] == 0 {
                            8u8
                        } else {
                            slot_sz[s]
                        };
                        let mut fwd = false;
                        if ins.op == m::MI_MOVZX_M && ss >= ins.sub {
                            ins.op = m::MI_MOVZX;
                            ins.src0 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            ins.fl &= ~m::MIF_SPILL_FOLDED;
                            fwd = true;
                        } else if ins.op == m::MI_MOVSX_M && ss >= ins.sub {
                            ins.op = m::MI_MOVSX;
                            ins.src0 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            ins.fl &= ~m::MIF_SPILL_FOLDED;
                            fwd = true;
                        } else if ins.op == m::MI_ALU_RM && ss >= ins.sz && is_gp(ins.dst) {
                            ins.op = m::MI_ALU_RR;
                            ins.src1 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            ins.fl &= ~m::MIF_SPILL_FOLDED;
                            fwd = true;
                        } else if ins.op == m::MI_CMP_RM && ss >= ins.sz {
                            if is_gp(ins.src0) {
                                ins.op = m::MI_CMP_RR;
                                ins.src1 = r;
                                ins.base = m::NO_REG;
                                ins.idx = m::NO_REG;
                                ins.disp = 0;
                                ins.fl &= ~m::MIF_SPILL_FOLDED;
                                fwd = true;
                            } else if ins.src0 == m::NO_REG && ins.imm_idx != m::NO_REG {
                                ins.op = m::MI_CMP_RI;
                                ins.src0 = r;
                                ins.base = m::NO_REG;
                                ins.idx = m::NO_REG;
                                ins.disp = imm_of(mf, &ins) as i32;
                                ins.fl &= ~m::MIF_SPILL_FOLDED;
                                fwd = true;
                            }
                        } else if ins.op == m::MI_TEST_RM && ss >= ins.sz {
                            if is_gp(ins.src0) {
                                ins.op = m::MI_TEST_RR;
                                ins.src1 = r;
                                ins.base = m::NO_REG;
                                ins.idx = m::NO_REG;
                                ins.disp = 0;
                                ins.fl &= ~m::MIF_SPILL_FOLDED;
                                fwd = true;
                            } else if ins.src0 == m::NO_REG && ins.imm_idx != m::NO_REG {
                                ins.op = m::MI_TEST_RI;
                                ins.src0 = r;
                                ins.base = m::NO_REG;
                                ins.idx = m::NO_REG;
                                ins.disp = imm_of(mf, &ins) as i32;
                                ins.fl &= ~m::MIF_SPILL_FOLDED;
                                fwd = true;
                            }
                        } else if ins.op == m::MI_CMOV_RM && ss >= ins.sz && is_gp(ins.dst) {
                            ins.op = m::MI_CMOV_RR;
                            ins.src1 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            ins.fl &= ~m::MIF_SPILL_FOLDED;
                            fwd = true;
                        } else if ins.op == m::MI_IMUL_RM && ss >= ins.sz && is_gp(ins.dst) {
                            ins.op = m::MI_IMUL_RR;
                            ins.src1 = r;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            ins.fl &= ~m::MIF_SPILL_FOLDED;
                            fwd = true;
                        }
                        if fwd {
                            mf.insts[i] = ins;
                            any_p33_fwd = true;
                        }
                    }
                }
                let wr = inst_writes_mask(mf, &ins);
                if wr != 0 {
                    for s in 0..nslots_c {
                        if slot_reg[s] < 48 && (wr & 1u64 << slot_reg[s] as u64) != 0 {
                            slot_reg[s] = m::NO_REG;
                        }
                    }
                }
                if ins.op == m::MI_SPILL_LD && ins.disp >= 0 && ins.disp as usize < nslots_c && is_phys(ins.dst) {
                    let s = ins.disp as usize;
                    slot_reg[s] = ins.dst;
                    slot_sz[s] = ins.sz;
                }
            }
        }
        if any_p33_fwd {
            let mut p33_reads = Vector::<bool>::new();
            p33_reads.resize_default(nslots_c);
            for b in 0..nblk_l {
                let blk = mf.blocks[b];
                for i in blk.lo as usize..blk.hi as usize {
                    let ins = mf.insts[i];
                    if (ins.fl & m::MIF_DEAD) != 0 {
                        continue;
                    }
                    if (ins.op == m::MI_SPILL_LD || ins.base == m::MEM_SPILL) && ins.disp >= 0 && ins.disp as usize < nslots_c {
                        p33_reads[ins.disp as usize] = true;
                    }
                }
            }
            for b in 0..nblk_l {
                let blk = mf.blocks[b];
                for i in blk.lo as usize..blk.hi as usize {
                    let ins = mf.insts[i];
                    if (ins.fl & m::MIF_DEAD) == 0 && ins.op == m::MI_SPILL_ST && ins.disp >= 0 && ins.disp as usize < nslots_c && !p33_reads[ins.disp as usize] {
                        mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    }
                }
            }
        }
    }

    // ---- Pass 3.4: Spill-slot RMW folding ----
    // Fold `MI_SPILL_LD(s -> r); MI_ALU_RI/RR(op, sz, r, imm/r2); MI_SPILL_ST(r -> s)` into a single
    // `MI_RMW_MI`/`MI_RMW_MR` on `MEM_SPILL` when `r` is dead after the store and either `sz == 8` or
    // every store to `s` is proven `z32` (upper 32 bits invariantly zero, e.g. spilled tick counters).
    if nslots_c > 0 && converged {
        let mut slot_z32 = Vector::<bool>::with_capacity(nslots_c);
        for _ in 0..nslots_c {
            slot_z32.push(true);
        }
        for b in 0..nblk_l {
            let blk = mf.blocks[b];
            let mut z32: u32 = 0;
            for i in blk.lo as usize..blk.hi as usize {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if ins.op == m::MI_SPILL_ST && ins.disp >= 0 && ins.disp as usize < nslots_c {
                    if (ins.fl & m::MIF_FP) != 0 || !is_gp(ins.src0) || (z32 & 1u32 << ins.src0) == 0 {
                        slot_z32[ins.disp as usize] = false;
                    }
                } else if (ins.op == m::MI_STORE || ins.op == m::MI_STOREI || ins.op == m::MI_FP_STORE || ins.op == m::MI_LEA || ins.op == m::MI_RMW_MR || ins.op == m::MI_RMW_MI) && ins.base == m::MEM_SPILL && ins.disp >= 0 && ins.disp as usize < nslots_c {
                    slot_z32[ins.disp as usize] = false;
                }
                let prev_z = z32;
                let wr = inst_writes_mask(mf, &ins);
                if wr != 0 {
                    z32 &= ~(wr as u32 & 0xFFFFu32);
                }
                if inst_produces_z32(mf, &ins, prev_z) {
                    z32 |= 1u32 << ins.dst;
                }
            }
        }
        for b in 0..nblk_l {
            let blk = mf.blocks[b];
            let lo = blk.lo as usize;
            let hi = blk.hi as usize;
            let mut i0 = lo;
            while i0 < hi {
                let ld = mf.insts[i0];
                if (ld.fl & m::MIF_DEAD) != 0 || ld.op != m::MI_SPILL_LD || (ld.fl & m::MIF_FP) != 0 || !is_gp(ld.dst) || ld.disp < 0 || ld.disp as usize >= nslots_c {
                    i0 += 1;
                    continue;
                }
                let mut i1 = i0 + 1;
                while i1 < hi && (mf.insts[i1].fl & m::MIF_DEAD) != 0 {
                    i1 += 1;
                }
                if i1 >= hi {
                    break;
                }
                let alu = mf.insts[i1];
                let rd = ld.dst;
                let slot = ld.disp;
                let sub_ok = alu.sub == x::ADD as u8 || alu.sub == x::SUB as u8 || alu.sub == x::AND as u8 || alu.sub == x::OR as u8 || alu.sub == x::XOR as u8;
                let sz_ok = alu.sz == 8 || alu.sz == 4 && slot_z32[slot as usize];
                let is_ri = alu.op == m::MI_ALU_RI && alu.dst == rd && alu.src0 == rd && sub_ok && sz_ok;
                let is_rr = alu.op == m::MI_ALU_RR && alu.dst == rd && alu.src0 == rd && is_gp(alu.src1) && alu.src1 != rd && sub_ok && sz_ok;
                if !is_ri && !is_rr {
                    i0 += 1;
                    continue;
                }
                if is_ri {
                    let imm = imm_of(mf, &alu);
                    if imm < -0x80000000i64 || imm > 0x7FFFFFFFi64 {
                        i0 += 1;
                        continue;
                    }
                }
                let mut i2 = i1 + 1;
                while i2 < hi && (mf.insts[i2].fl & m::MIF_DEAD) != 0 {
                    i2 += 1;
                }
                if i2 >= hi {
                    break;
                }
                let st = mf.insts[i2];
                if st.op != m::MI_SPILL_ST || (st.fl & m::MIF_FP) != 0 || st.src0 != rd || st.disp != slot {
                    i0 += 1;
                    continue;
                }
                let mut rd_dead = (live_out[b] & rbit(rd)) == 0 && (keep_mask & rbit(rd)) == 0;
                for fk in i2 + 1..hi {
                    let fi = mf.insts[fk];
                    if (fi.fl & m::MIF_DEAD) != 0 {
                        continue;
                    }
                    if (inst_reads_mask(mf, &fi, cfg) & rbit(rd)) != 0 {
                        rd_dead = false;
                        break;
                    }
                    if is_full_write(&fi) && fi.dst == rd {
                        rd_dead = true;
                        break;
                    }
                    if fi.op == m::MI_CALL {
                        let clob = if fi.imm_idx as usize < mf.calls.len() {
                            mf.calls[fi.imm_idx as usize].clob_mask | mf.calls[fi.imm_idx as usize].ret_mask
                        } else {
                            0u64
                        };
                        if (clob & rbit(rd)) != 0 {
                            rd_dead = true;
                            break;
                        }
                    }
                    if fi.op == m::MI_RET || fi.op == m::MI_TRAP || fi.op == m::MI_TAILCALL {
                        rd_dead = (keep_mask & rbit(rd)) == 0;
                        break;
                    }
                }
                if !rd_dead {
                    i0 += 1;
                    continue;
                }
                let mut rmw = alu;
                if is_ri {
                    rmw.op = m::MI_RMW_MI;
                    rmw.src0 = m::NO_REG;
                } else {
                    rmw.op = m::MI_RMW_MR;
                    rmw.src0 = alu.src1;
                }
                rmw.dst = m::NO_REG;
                rmw.src1 = m::NO_REG;
                rmw.base = m::MEM_SPILL;
                rmw.idx = m::NO_REG;
                rmw.scale = 0;
                rmw.disp = slot;
                rmw.fl = alu.fl & ~m::MIF_TIED | m::MIF_WFLAGS;
                mf.insts.index_mut(i0).fl |= m::MIF_DEAD;
                mf.insts[i1] = rmw;
                mf.insts.index_mut(i2).fl |= m::MIF_DEAD;
                i0 = i2 + 1;
            }
        }
    }

    // ---- Pass 3.4b: Narrow single-byte `MI_TEST_RM`/`MI_TEST_RI` masks to `testb` ----
    // Eliminates `0x66 F7` Intel LCP decoder stalls on 16-bit `testw` and shrinks 32/64-bit
    // single-byte flag tests (e.g. `testl $0x800000, disp(r)` -> `testb $0x80, disp+2(r)`) when
    // downstream flag readers consume only ZF (`CC_E`/`CC_NE`).
    for b in 0..nblk_l {
        let blk = mf.blocks[b];
        let lo = blk.lo as usize;
        let hi = blk.hi as usize;
        for i in lo..hi {
            let mut ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 || ins.sz < 2 || ins.imm_idx == m::NO_REG {
                continue;
            }
            let is_tm = ins.op == m::MI_TEST_RM && ins.src0 == m::NO_REG && ins.base != m::MEM_RIP && ins.base != m::MEM_CONST;
            let is_ti = ins.op == m::MI_TEST_RI && is_gp(ins.src0);
            if !is_tm && !is_ti {
                continue;
            }
            let raw = imm_of(mf, &ins) as u64;
            let u = if ins.sz == 2 {
                raw & 0xFFFFu64
            } else if ins.sz == 4 {
                raw & 0xFFFFFFFFu64
            } else {
                raw
            };
            if u == 0 {
                continue;
            }
            let bk = (u.trailing_zeros() / 8) as u32;
            let single_byte = bk < ins.sz as u32 && (u & ~(0xFFu64 << bk as u64 * 8)) == 0;
            let can_narrow = single_byte && (is_ti && bk == 0 || is_tm && !(ins.base == m::MEM_SPILL && bk != 0 || ins.disp as i64 + bk as i64 > 0x7FFFFFFFi64));
            let can_widen16 = !can_narrow && is_ti && ins.sz == 2;
            if !can_narrow && !can_widen16 {
                continue;
            }
            let mut zf_only = true;
            let mut ended = false;
            for j in i + 1..hi {
                let u2 = mf.insts[j];
                if (u2.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if inst_reads_flags(&u2) {
                    let is_cc = u2.op == m::MI_JCC || u2.op == m::MI_CMOV_RR || u2.op == m::MI_CMOV_RM || u2.op == m::MI_SETCC;
                    if !is_cc || u2.sub != x::CC_E as u8 && u2.sub != x::CC_NE as u8 {
                        zf_only = false;
                        break;
                    }
                }
                if inst_writes_flags(&u2) || u2.op == m::MI_RET || u2.op == m::MI_TRAP || u2.op == m::MI_TAILCALL || u2.op == m::MI_JTBL {
                    ended = true;
                    break;
                }
            }
            if !zf_only || !ended && flags_live_out[b] {
                continue;
            }
            if can_narrow {
                let bval = (u >> bk as u64 * 8 & 0xFFu64) as i64;
                let nidx = mf.imm_pool.len() as u32;
                mf.imm_pool.push(bval);
                ins.sz = 1;
                ins.imm_idx = nidx;
                if is_tm {
                    ins.disp += bk as i32;
                }
                mf.insts[i] = ins;
            } else {
                // Widen remaining 16-bit `testw $imm16, r16` to `testl $imm16, r32` (zero-extended
                // imm16): identical `ZF` regardless of upper 16 bits, eliminates `66 F7` Intel LCP stalls.
                let nidx = mf.imm_pool.len() as u32;
                mf.imm_pool.push(u as i64);
                ins.sz = 4;
                ins.imm_idx = nidx;
                mf.insts[i] = ins;
            }
        }
    }

    // ---- Pass 3.5: Dead spill-slot compaction & hotness-descending `disp8` layout ----
    // Reclaims spill slots left unused by Pass 1 forwarding / Pass 2.5 / Pass 3 DCE and places the
    // hottest live spill slots at the lowest `[rsp + spill_base + off]` offsets (`disp8` = 5 B vs 8 B).
    // When swapping spills ahead of local LIR slots (`[out_size..out_size + sp_al)`) moves more hot
    // spill weight into `disp8` (`< 128 B`) than local weight pushed out of `disp8`, swap them.
    if nslots_c > 0 {
        let mut slot_wt = Vector::<u64>::with_capacity(nslots_c);
        let mut slot_sz = Vector::<u8>::with_capacity(nslots_c);
        for _ in 0..nslots_c {
            slot_wt.push(0);
            slot_sz.push(8);
        }
        let mut has_canary_st = false;
        let mut max_rsp_disp: i64 = -0x80000000i64;
        for b in 0..nblk_l {
            let blk = mf.blocks[b];
            let bw: u64 = if blk.freq > 0 {
                (blk.freq as u64).min(0x10000000u64)
            } else {
                1u64
            };
            for i in blk.lo as usize..blk.hi as usize {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if ins.op == m::MI_CANARY_ST {
                    has_canary_st = true;
                }
                if ins.base == m::MEM_RSP && ins.disp as i64 > max_rsp_disp {
                    max_rsp_disp = ins.disp;
                }
                let is_sp = ins.op == m::MI_SPILL_LD || ins.op == m::MI_SPILL_ST || ins.base == m::MEM_SPILL;
                if !is_sp || ins.disp < 0 || ins.disp as usize >= nslots_c {
                    continue;
                }
                let s = ins.disp as usize;
                if slot_wt[s] < 0xFFFFFFFFu64 {
                    slot_wt[s] = (slot_wt[s] + bw).min(0xFFFFFFFFu64);
                }
                let rsz: u8 = if ins.sz > 32 {
                    64
                } else if ins.sz > 16 {
                    32
                } else if ins.sz > 8 {
                    16
                } else {
                    8
                };
                if rsz > slot_sz[s] {
                    slot_sz[s] = rsz;
                }
            }
        }
        let mut order = Vector::<u64>::new();
        for s in 0..nslots_c {
            if slot_wt[s] > 0 {
                order.push(0xFFFFFFFFu64 - slot_wt[s] << 32 | s as u64);
            }
        }
        order.sort();
        let mut next_off: u32 = 0;
        let mut hole8: u32 = NONE;
        let mut max_spill_sz: u32 = 8;
        for oi in 0..order.len() {
            let s = (order[oi] & 0xFFFFFFFFu64) as usize;
            let sz = slot_sz[s] as u32;
            if sz > max_spill_sz {
                max_spill_sz = sz;
            }
            if sz == 8 && hole8 != NONE {
                mf.slot_off[s] = hole8;
                hole8 = NONE;
            } else if sz >= 16 {
                let aligned = next_off + sz - 1 & ~(sz - 1);
                if aligned > next_off && hole8 == NONE && aligned - next_off >= 8 {
                    hole8 = next_off;
                }
                next_off = aligned;
                mf.slot_off[s] = next_off;
                next_off += sz;
            } else {
                mf.slot_off[s] = next_off;
                next_off += 8;
            }
        }
        if max_spill_sz > mf.max_slot_align {
            mf.max_slot_align = max_spill_sz;
        }
        if max_spill_sz > 16 && (mf.spill_base & max_spill_sz - 1) != 0 {
            mf.spill_base = mf.spill_base + max_spill_sz - 1 & ~(max_spill_sz - 1);
        }
        mf.spill_bytes = next_off;
        if next_off > 0 && mf.frame_bytes == 0 && !has_canary_st && mf.va_save_off < 0 && mf.asms.len() == 0 && cfg.max_align <= 16 && max_spill_sz <= 16 && (cfg.out_size & 15) == 0 && mf.spill_base > cfg.out_size && mf.spill_base + next_off > 128 {
            let sp_al = next_off + 15 & ~15u32;
            let mut disp8_gain: u64 = 0;
            if max_rsp_disp + sp_al as i64 <= 0x7FFFFFFFi64 {
                for oi in 0..order.len() {
                    let s = (order[oi] & 0xFFFFFFFFu64) as usize;
                    if mf.spill_base + mf.slot_off[s] >= 128 && cfg.out_size + mf.slot_off[s] < 128 {
                        disp8_gain = disp8_gain.saturating_add(slot_wt[s]);
                    }
                }
            }
            let mut disp8_loss: u64 = 0;
            if disp8_gain > 0 {
                let sh_i = sp_al as i32;
                for b in 0..nblk_l {
                    let blk = mf.blocks[b];
                    let bw: u64 = if blk.freq > 0 {
                        (blk.freq as u64).min(0x10000000u64)
                    } else {
                        1u64
                    };
                    for i in blk.lo as usize..blk.hi as usize {
                        let ins = mf.insts[i];
                        if (ins.fl & m::MIF_DEAD) == 0 && ins.base == m::MEM_RSP && ins.disp >= -128 && ins.disp < 128 && ins.disp + sh_i >= 128 {
                            disp8_loss = disp8_loss.saturating_add(bw);
                        }
                    }
                }
            }
            if disp8_gain > disp8_loss {
                let old_base = mf.spill_base;
                mf.spill_base = cfg.out_size;
                mf.frame_bytes = old_base + sp_al;
                let sh_i = sp_al as i32;
                for b in 0..nblk_l {
                    let lo = mf.blocks[b].lo as usize;
                    let hi = mf.blocks[b].hi as usize;
                    for i in lo..hi {
                        if (mf.insts[i].fl & m::MIF_DEAD) == 0 && mf.insts[i].base == m::MEM_RSP {
                            mf.insts.index_mut(i).disp += sh_i;
                        }
                    }
                }
            }
        }
    }

    // ---- Pass 3b: Hoist non-clobbering single-pred edge-copy trampolines before `cmp`/`test` ----
    // Turns `cmp a, b; jcc E; jmp other` + `E: mov dst, src; jmp tgt` into `mov dst, src; cmp a, b; jcc tgt; jmp other`
    // whenever `dst` is dead on `other` and not read by `cmp`/`test`, eliminating the trampoline jump and
    // restoring x86-64 `cmp+jcc` macro-fusion on loop back-edges.
    if converged {
        let mut pred_cnt = Vector::<u32>::new();
        pred_cnt.resize_default(nblk_l);
        if nblk_l > 0 {
            pred_cnt[0] = 1;
        }
        for b in 0..nblk_l {
            let blk = mf.blocks[b];
            let mut last_op = m::MI_NOP;
            for i in blk.lo as usize..blk.hi as usize {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                last_op = ins.op;
                if (ins.op == m::MI_JMP || ins.op == m::MI_JCC) && ins.disp >= 0 && ins.disp as usize < nblk_l {
                    pred_cnt[ins.disp as usize] += 1;
                }
            }
            if b + 1 < nblk_l && last_op != m::MI_JMP && last_op != m::MI_RET && last_op != m::MI_TRAP && last_op != m::MI_TAILCALL && last_op != m::MI_JTBL {
                pred_cnt[b + 1] += 1;
            }
        }
        for k in 0..mf.jt_targets.len() {
            let t = mf.jt_targets[k];
            if t != m::NONE_BLK && t as usize < nblk_l {
                pred_cnt[t as usize] += 2;
            }
        }
        for k in 0..mf.jtbls.len() {
            let db = mf.jtbls[k].def_blk;
            if db != m::NONE_BLK && db as usize < nblk_l {
                pred_cnt[db as usize] += 2;
            }
        }
        for b in 0..nblk_l {
            let blk = mf.blocks[b];
            let mut l1: usize = 0xFFFFFFFF;
            let mut l2: usize = 0xFFFFFFFF;
            let mut l3: usize = 0xFFFFFFFF;
            for i in blk.lo as usize..blk.hi as usize {
                if (mf.insts[i].fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                l3 = l2;
                l2 = l1;
                l1 = i;
            }
            if l1 == 0xFFFFFFFF {
                continue;
            }
            let (i_cmp, i_jcc, i_jmp, t_true, t_false) = if l3 != 0xFFFFFFFF && mf.insts[l2].op == m::MI_JCC && mf.insts[l1].op == m::MI_JMP {
                (l3, l2, l1, mf.insts[l2].disp as usize, mf.insts[l1].disp as usize)
            } else if l2 != 0xFFFFFFFF && mf.insts[l1].op == m::MI_JCC && b + 1 < nblk_l {
                (l2, l1, 0xFFFFFFFFusize, mf.insts[l1].disp as usize, b + 1)
            } else {
                continue;
            };
            let cmp_ins = mf.insts[i_cmp];
            let is_pure_cmp = cmp_ins.op == m::MI_CMP_RR || cmp_ins.op == m::MI_CMP_RI || cmp_ins.op == m::MI_CMP_RM || cmp_ins.op == m::MI_TEST_RR || cmp_ins.op == m::MI_TEST_RI || cmp_ins.op == m::MI_TEST_RM;
            if !is_pure_cmp {
                continue;
            }
            let cmp_rd = inst_reads_mask(mf, &cmp_ins, cfg) & gra::PHYS_MASK;
            for side in 0..2u32 {
                let (e_blk, o_blk) = if side == 0 {
                    (t_true, t_false)
                } else {
                    (t_false, t_true)
                };
                if e_blk == b || e_blk == 0 || e_blk >= nblk_l || o_blk >= nblk_l || pred_cnt[e_blk] != 1 {
                    continue;
                }
                if (mf.blocks[e_blk].flags & m::MBF_AFTER) != (blk.flags & m::MBF_AFTER) {
                    continue;
                }
                let eblk = mf.blocks[e_blk];
                let mut cps: [usize; 4] = [0; 4];
                let mut ncp: usize = 0;
                let mut real_tgt: usize = 0xFFFFFFFF;
                let mut ok = true;
                for ei in eblk.lo as usize..eblk.hi as usize {
                    let eins = mf.insts[ei];
                    if (eins.fl & m::MIF_DEAD) != 0 {
                        continue;
                    }
                    if real_tgt != 0xFFFFFFFF {
                        ok = false;
                        break;
                    }
                    if eins.op == m::MI_COPY && eins.dst < 48 && eins.src0 < 48 && ncp < 4 {
                        if (live_in[o_blk] & rbit(eins.dst)) != 0 || (cmp_rd & rbit(eins.dst)) != 0 {
                            ok = false;
                            break;
                        }
                        cps[ncp] = ei;
                        ncp += 1;
                    } else if eins.op == m::MI_MOVI && eins.dst < 16 && ncp < 4 {
                        let iv = imm_of(mf, &eins);
                        if (live_in[o_blk] & rbit(eins.dst)) != 0 || (cmp_rd & rbit(eins.dst)) != 0 || eins.sz > 4 && (iv < -2147483648 || iv > 2147483647) {
                            ok = false;
                            break;
                        }
                        cps[ncp] = ei;
                        ncp += 1;
                    } else if eins.op == m::MI_JMP && eins.disp >= 0 && eins.disp as usize < nblk_l {
                        real_tgt = eins.disp as usize;
                    } else {
                        ok = false;
                        break;
                    }
                }
                if !ok || ncp == 0 || real_tgt == 0xFFFFFFFF {
                    continue;
                }
                // If `side == 1` and `i_jmp == 0xFFFFFFFF` (fallthrough to `e_blk`), only hoist when
                // we can emit an explicit `MI_JMP real_tgt` after `MI_JCC`.
                let new_lo = mf.insts.len() as u32;
                for bi in blk.lo as usize..i_cmp {
                    let bins = mf.insts[bi];
                    if (bins.fl & m::MIF_DEAD) == 0 {
                        mf.insts.push(bins);
                    }
                }
                for ci in 0..ncp {
                    mf.insts.push(mf.insts[cps[ci]]);
                }
                mf.insts.push(cmp_ins);
                let mut jcc_i = mf.insts[i_jcc];
                if side == 0 {
                    jcc_i.disp = real_tgt as i32;
                }
                mf.insts.push(jcc_i);
                if i_jmp != 0xFFFFFFFF {
                    let mut jmp_i = mf.insts[i_jmp];
                    if side == 1 {
                        jmp_i.disp = real_tgt as i32;
                    }
                    mf.insts.push(jmp_i);
                } else if side == 1 {
                    let mut jmp_i = m::minit(m::MI_JMP, 0);
                    jmp_i.disp = real_tgt as i32;
                    mf.insts.push(jmp_i);
                }
                let new_hi = mf.insts.len() as u32;
                mf.blocks.index_mut(b).lo = new_lo;
                mf.blocks.index_mut(b).hi = new_hi;
                if side == 0 {
                    mf.blocks.index_mut(b).succ0 = real_tgt as u32;
                } else {
                    mf.blocks.index_mut(b).succ1 = real_tgt as u32;
                }
                for ei in eblk.lo as usize..eblk.hi as usize {
                    mf.insts.index_mut(ei).fl |= m::MIF_DEAD;
                }
                mf.blocks.index_mut(e_blk).succ0 = m::NONE_BLK;
                mf.blocks.index_mut(e_blk).succ1 = m::NONE_BLK;
                pred_cnt[e_blk] = 0;
                pred_cnt[real_tgt] += 1;
                break;
            }
        }
    }

    // ---- Pass 4: Empty-trampoline jump threading & fallthrough branch inversion ----
    // After coalescing deletes edge copies, trampoline blocks often hold only a single `MI_JMP`.
    // Thread branches and jump tables directly to the final target, kill dead empty trampolines,
    // and invert `MI_JCC cc, next_live; MI_JMP other` -> `MI_JCC cc^1, other` so `next_live` falls through.
    let nblk = mf.blocks.len();
    let mut direct_jmp = Vector::<u32>::with_capacity(nblk);
    for b in 0..nblk {
        let blk = mf.blocks[b];
        let mut live_cnt: u32 = 0;
        let mut sole_tgt: u32 = b as u32;
        for i in blk.lo as usize..blk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            live_cnt += 1;
            if live_cnt == 1 && ins.op == m::MI_JMP && ins.disp >= 0 && ins.disp as usize < nblk && ins.disp as usize != b {
                sole_tgt = ins.disp as u32;
            } else {
                sole_tgt = b as u32;
            }
        }
        if b != 0 && live_cnt == 1 && sole_tgt != b as u32 {
            direct_jmp.push(sole_tgt);
        } else if b != 0 && live_cnt == 0 && b + 1 < nblk {
            direct_jmp.push((b + 1) as u32);
        } else {
            direct_jmp.push(b as u32);
        }
    }
    let mut fwd = Vector::<u32>::with_capacity(nblk);
    for b in 0..nblk {
        let mut cur = b as u32;
        for _ in 0..16u32 {
            let nxt = direct_jmp[cur as usize];
            if nxt == cur {
                break;
            }
            cur = nxt;
        }
        fwd.push(cur);
    }
    // Rewrite branch and jump-table targets through `fwd`.
    for b in 0..nblk {
        let blk = mf.blocks[b];
        for i in blk.lo as usize..blk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if (ins.op == m::MI_JMP || ins.op == m::MI_JCC) && ins.disp >= 0 && ins.disp as usize < nblk {
                let nt = fwd[ins.disp as usize];
                if nt != ins.disp as u32 {
                    mf.insts.index_mut(i).disp = nt as i32;
                }
            }
        }
        let s0 = mf.blocks[b].succ0;
        if s0 != m::NONE_BLK && s0 as usize < nblk {
            mf.blocks.index_mut(b).succ0 = fwd[s0 as usize];
        }
        let s1 = mf.blocks[b].succ1;
        if s1 != m::NONE_BLK && s1 as usize < nblk {
            mf.blocks.index_mut(b).succ1 = fwd[s1 as usize];
        }
    }
    for k in 0..mf.jt_targets.len() {
        let t = mf.jt_targets[k];
        if t != m::NONE_BLK && t as usize < nblk {
            mf.jt_targets[k] = fwd[t as usize];
        }
    }
    for k in 0..mf.jtbls.len() {
        let db = mf.jtbls[k].def_blk;
        if db != m::NONE_BLK && db as usize < nblk {
            mf.jtbls.index_mut(k).def_blk = fwd[db as usize];
        }
    }
    // Kill empty jump-only trampolines whose incoming edges were all redirected (and previous block does not fall through).
    let mut blk_in_ref = Vector::<bool>::new();
    blk_in_ref.resize_default(nblk);
    let mut explicit_ref = Vector::<bool>::new();
    explicit_ref.resize_default(nblk);
    if nblk > 0 {
        blk_in_ref[0] = true;
        explicit_ref[0] = true;
    }
    for b in 0..nblk {
        let blk = mf.blocks[b];
        let mut last_op = m::MI_NOP;
        for i in blk.lo as usize..blk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            last_op = ins.op;
            if (ins.op == m::MI_JMP || ins.op == m::MI_JCC) && ins.disp >= 0 && ins.disp as usize < nblk {
                blk_in_ref[ins.disp as usize] = true;
                explicit_ref[ins.disp as usize] = true;
            }
        }
        if b + 1 < nblk && last_op != m::MI_JMP && last_op != m::MI_RET && last_op != m::MI_TRAP && last_op != m::MI_TAILCALL && last_op != m::MI_JTBL {
            blk_in_ref[b + 1] = true;
        }
    }
    for k in 0..mf.jt_targets.len() {
        let t = mf.jt_targets[k];
        if t != m::NONE_BLK && t as usize < nblk {
            blk_in_ref[t as usize] = true;
            explicit_ref[t as usize] = true;
        }
    }
    for k in 0..mf.jtbls.len() {
        let db = mf.jtbls[k].def_blk;
        if db != m::NONE_BLK && db as usize < nblk {
            blk_in_ref[db as usize] = true;
            explicit_ref[db as usize] = true;
        }
    }
    for b in 1..nblk {
        if direct_jmp[b] != b as u32 && !blk_in_ref[b] {
            let blk = mf.blocks[b];
            for i in blk.lo as usize..blk.hi as usize {
                mf.insts.index_mut(i).fl |= m::MIF_DEAD;
            }
            mf.blocks.index_mut(b).succ0 = m::NONE_BLK;
            mf.blocks.index_mut(b).succ1 = m::NONE_BLK;
        }
    }
    // Pass 4a: Identical edge-stub merging — share one stub across identical short jump/ret/trap
    // blocks in the same shrink-wrap region (`MBF_AFTER`), shrinking code and sharing late edge stubs.
    // When `!cfg.opt_tail`, only merge pure edge-copy stubs (`<= 3` insns of `MI_COPY`/`MI_MOVI` + `MI_JMP`).
    {
        let max_stub: usize = if cfg.opt_tail {
            6usize
        } else {
            3usize
        };
        let mut falls_into = Vector::<bool>::new();
        falls_into.resize_default(nblk);
        if nblk > 0 {
            falls_into[0] = true;
        }
        for b in 0..nblk {
            let blk = mf.blocks[b];
            let mut last_op = m::MI_NOP;
            let mut has_any = false;
            for i in blk.lo as usize..blk.hi as usize {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                last_op = ins.op;
                has_any = true;
            }
            if has_any && b + 1 < nblk && last_op != m::MI_JMP && last_op != m::MI_RET && last_op != m::MI_TRAP && last_op != m::MI_TAILCALL && last_op != m::MI_JTBL {
                falls_into[b + 1] = true;
            }
        }
        let mut stub_blks = Vector::<usize>::new();
        let mut stub_len = Vector::<u8>::new();
        let mut stub_idx = Vector::<[usize; 6]>::new();
        for b in 1..nblk {
            let blk = mf.blocks[b];
            let mut arr: [usize; 6] = [0; 6];
            let mut cnt: usize = 0;
            let mut ok = true;
            let mut last_op = m::MI_NOP;
            for i in blk.lo as usize..blk.hi as usize {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if cnt >= max_stub {
                    ok = false;
                    break;
                }
                let op = ins.op;
                if !cfg.opt_tail {
                    if op != m::MI_COPY && op != m::MI_MOVI && op != m::MI_JMP {
                        ok = false;
                        break;
                    }
                } else if op == m::MI_CALL || op == m::MI_TAILCALL || op == m::MI_ASM || op == m::MI_SIMD || op == m::MI_JTBL || op == m::MI_SYMADDR || op == m::MI_SYS || op == m::MI_ATOMIC || op == m::MI_FENCE || op == m::MI_CANARY_ST || ins.base == m::MEM_RIP || ins.base == m::MEM_CONST {
                    ok = false;
                    break;
                }
                arr[cnt] = i;
                cnt += 1;
                last_op = op;
            }
            let end_ok = if cfg.opt_tail {
                last_op == m::MI_JMP || last_op == m::MI_RET || last_op == m::MI_TRAP
            } else {
                last_op == m::MI_JMP
            };
            if ok && cnt >= 1 && end_ok {
                stub_blks.push(b);
                stub_len.push(cnt as u8);
                stub_idx.push(arr);
            }
        }
        let mut merge_to = Vector::<u32>::with_capacity(nblk);
        for b in 0..nblk {
            merge_to.push(b as u32);
        }
        let mut any_merged = false;
        for si in 1..stub_blks.len() {
            let b = stub_blks[si];
            if falls_into[b] {
                continue;
            }
            let cnt = stub_len[si] as usize;
            let bf = mf.blocks[b].flags & m::MBF_AFTER;
            for sj in 0..si {
                let a = stub_blks[sj];
                if merge_to[a] != a as u32 || stub_len[sj] as usize != cnt || (mf.blocks[a].flags & m::MBF_AFTER) != bf {
                    continue;
                }
                let mut same = true;
                for k in 0..cnt {
                    let ia = mf.insts[stub_idx[sj][k]];
                    let ib = mf.insts[stub_idx[si][k]];
                    if ia.op != ib.op || ia.sub != ib.sub || ia.sz != ib.sz || ia.dst != ib.dst || ia.src0 != ib.src0 || ia.src1 != ib.src1 || ia.base != ib.base || ia.idx != ib.idx || ia.scale != ib.scale || ia.disp != ib.disp || ia.fl != ib.fl {
                        same = false;
                        break;
                    }
                    if ia.imm_idx != ib.imm_idx {
                        let pool_imm = ia.op == m::MI_MOVI || ia.op == m::MI_ALU_RI || ia.op == m::MI_CMP_RI || ia.op == m::MI_TEST_RI || (ia.op == m::MI_CMP_RM || ia.op == m::MI_TEST_RM) && ia.src0 == m::NO_REG || ia.op == m::MI_RMW_MI || ia.op == m::MI_SHIFT_RI || ia.op == m::MI_BT_RI || ia.op == m::MI_STOREI || ia.op == m::MI_IMUL_RRI || ia.op == m::MI_BIT || ia.op == m::MI_FP_MOVI;
                        if !pool_imm || ia.imm_idx == m::NO_REG || ib.imm_idx == m::NO_REG {
                            same = false;
                            break;
                        }
                        if ia.op == m::MI_FP_MOVI {
                            let nw: usize = if ia.sz >= 16 {
                                (ia.sz / 8) as usize
                            } else {
                                1usize
                            };
                            if ia.imm_idx as usize + nw > mf.imm_pool.len() || ib.imm_idx as usize + nw > mf.imm_pool.len() {
                                same = false;
                                break;
                            }
                            let mut w_ok = true;
                            for w in 0..nw {
                                if mf.imm_pool[ia.imm_idx as usize + w] != mf.imm_pool[ib.imm_idx as usize + w] {
                                    w_ok = false;
                                    break;
                                }
                            }
                            if !w_ok {
                                same = false;
                                break;
                            }
                        } else if ia.op == m::MI_SHIFT_RI && ia.disp == 0 && (ia.imm_idx < 64 || ib.imm_idx < 64) {
                            if imm_of(mf, &ia) != imm_of(mf, &ib) {
                                same = false;
                                break;
                            }
                        } else if ia.imm_idx as usize >= mf.imm_pool.len() || ib.imm_idx as usize >= mf.imm_pool.len() || mf.imm_pool[ia.imm_idx as usize] != mf.imm_pool[ib.imm_idx as usize] {
                            same = false;
                            break;
                        }
                    }
                }
                if same {
                    merge_to[b] = a as u32;
                    any_merged = true;
                    break;
                }
            }
        }
        if any_merged {
            for b in 0..nblk {
                let blk = mf.blocks[b];
                for i in blk.lo as usize..blk.hi as usize {
                    let ins = mf.insts[i];
                    if (ins.fl & m::MIF_DEAD) != 0 {
                        continue;
                    }
                    if (ins.op == m::MI_JMP || ins.op == m::MI_JCC) && ins.disp >= 0 && ins.disp as usize < nblk {
                        let nt = merge_to[ins.disp as usize];
                        if nt != ins.disp as u32 {
                            mf.insts.index_mut(i).disp = nt as i32;
                        }
                    }
                }
                let s0 = mf.blocks[b].succ0;
                if s0 != m::NONE_BLK && s0 as usize < nblk {
                    mf.blocks.index_mut(b).succ0 = merge_to[s0 as usize];
                }
                let s1 = mf.blocks[b].succ1;
                if s1 != m::NONE_BLK && s1 as usize < nblk {
                    mf.blocks.index_mut(b).succ1 = merge_to[s1 as usize];
                }
            }
            for k in 0..mf.jt_targets.len() {
                let t = mf.jt_targets[k];
                if t != m::NONE_BLK && t as usize < nblk {
                    mf.jt_targets[k] = merge_to[t as usize];
                }
            }
            for k in 0..mf.jtbls.len() {
                let db = mf.jtbls[k].def_blk;
                if db != m::NONE_BLK && db as usize < nblk {
                    mf.jtbls.index_mut(k).def_blk = merge_to[db as usize];
                }
            }
            for b in 1..nblk {
                if merge_to[b] != b as u32 {
                    let blk = mf.blocks[b];
                    for i in blk.lo as usize..blk.hi as usize {
                        mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    }
                    mf.blocks.index_mut(b).succ0 = m::NONE_BLK;
                    mf.blocks.index_mut(b).succ1 = m::NONE_BLK;
                }
            }
        }
    }
    // Compute next live block after `b` (skipping completely dead empty blocks) for fallthrough inversion.
    let mut next_live = Vector::<u32>::new();
    next_live.resize_default(nblk);
    let mut cur_nl: u32 = m::NONE_BLK;
    let mut bi = nblk;
    while bi > 0 {
        bi -= 1;
        next_live[bi] = cur_nl;
        let blk = mf.blocks[bi];
        let mut has_live = false;
        for i in blk.lo as usize..blk.hi as usize {
            if (mf.insts[i].fl & m::MIF_DEAD) == 0 {
                has_live = true;
                break;
            }
        }
        if has_live {
            cur_nl = bi as u32;
        }
    }
    for b in 0..nblk {
        let nl = next_live[b];
        let blk = mf.blocks[b];
        let mut last1: usize = 0xFFFFFFFF;
        let mut last2: usize = 0xFFFFFFFF;
        for i in blk.lo as usize..blk.hi as usize {
            if (mf.insts[i].fl & m::MIF_DEAD) == 0 {
                last2 = last1;
                last1 = i;
            }
        }
        if last1 == 0xFFFFFFFF {
            continue;
        }
        if last2 != 0xFFFFFFFF && mf.insts[last2].op == m::MI_JCC && mf.insts[last1].op == m::MI_JMP {
            let t1 = mf.insts[last2].disp as u32;
            let t2 = mf.insts[last1].disp as u32;
            if t1 == t2 {
                mf.insts.index_mut(last2).fl |= m::MIF_DEAD;
                if nl != m::NONE_BLK && t2 == nl {
                    mf.insts.index_mut(last1).fl |= m::MIF_DEAD;
                }
                mf.blocks.index_mut(b).succ0 = t2;
                mf.blocks.index_mut(b).succ1 = m::NONE_BLK;
            } else if nl != m::NONE_BLK && t1 == nl {
                mf.insts.index_mut(last2).sub ^= 1;
                mf.insts.index_mut(last2).disp = t2 as i32;
                mf.insts.index_mut(last1).fl |= m::MIF_DEAD;
                mf.blocks.index_mut(b).succ0 = t2;
                mf.blocks.index_mut(b).succ1 = t1;
            } else if nl != m::NONE_BLK && t2 == nl {
                mf.insts.index_mut(last1).fl |= m::MIF_DEAD;
                mf.blocks.index_mut(b).succ0 = t1;
                mf.blocks.index_mut(b).succ1 = t2;
            }
        } else if mf.insts[last1].op == m::MI_JMP && nl != m::NONE_BLK && mf.insts[last1].disp as u32 == nl {
            mf.insts.index_mut(last1).fl |= m::MIF_DEAD;
            mf.blocks.index_mut(b).succ0 = nl;
            mf.blocks.index_mut(b).succ1 = m::NONE_BLK;
        } else if mf.insts[last1].op == m::MI_JCC && nl != m::NONE_BLK {
            // Invert `b: jcc t1` falling through to a fallthrough-only trampoline `nl: jmp t2`
            // directly before `t1`, turning `jcc +5; jmp t2; t1:` into `jcc^1 t2; t1:`.
            let t1 = mf.insts[last1].disp as u32;
            let nlu = nl as usize;
            if t1 == nl {
                mf.insts.index_mut(last1).fl |= m::MIF_DEAD;
                mf.blocks.index_mut(b).succ0 = nl;
                mf.blocks.index_mut(b).succ1 = m::NONE_BLK;
            } else if nlu != 0 && direct_jmp[nlu] != nl && fwd[nlu] != nl && next_live[nlu] == t1 && !explicit_ref[nlu] && (mf.blocks[nlu].flags & m::MBF_AFTER) == (blk.flags & m::MBF_AFTER) {
                let mut clean_gap = true;
                for g in b + 1..nlu {
                    if explicit_ref[g] {
                        clean_gap = false;
                        break;
                    }
                }
                if clean_gap {
                    let t2 = fwd[nlu];
                    if t2 == t1 {
                        mf.insts.index_mut(last1).fl |= m::MIF_DEAD;
                        mf.blocks.index_mut(b).succ0 = t1;
                        mf.blocks.index_mut(b).succ1 = m::NONE_BLK;
                    } else {
                        mf.insts.index_mut(last1).sub ^= 1;
                        mf.insts.index_mut(last1).disp = t2 as i32;
                        mf.blocks.index_mut(b).succ0 = t2;
                        mf.blocks.index_mut(b).succ1 = t1;
                    }
                    let nblk_s = mf.blocks[nlu];
                    for i in nblk_s.lo as usize..nblk_s.hi as usize {
                        mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    }
                    mf.blocks.index_mut(nlu).succ0 = m::NONE_BLK;
                    mf.blocks.index_mut(nlu).succ1 = m::NONE_BLK;
                }
            }
        }
    }
    post_ra_layout(mf);
}

// Zero-alloc fast-skip post-RA loop-latch side-arm deferral: when a loop block `cur` tests
// `cmp $K, r; jne latch` (`K != 0 && K != -1`, e.g. `op == O_PTRADD`) jumping over a private
// side-arm `[tf .. latch)` (`<= 12` blocks, `in_deg[tf] == 1`) to a loop latch `latch` (ending in
// a backward branch to `<= cur`), defer `[tf .. latch)` to right after the loop latch so the hot
// skip path `cur -> latch` becomes a zero-cycle fallthrough. Non-matching functions return with
// zero heap allocations and zero code bloat.
fn post_ra_layout(mf: &mut m::MirFn) {
    let nblk = mf.blocks.len();
    if nblk < 4 || (mf.blocks[0].flags & m::MBF_AFTER) != 0 {
        return;
    }
    // Zero-allocation fast pre-check: require either (a) a loop block ending in
    // `MI_CMP_RI(imm != 0 && imm != -1); MI_JCC(CC_NE, latch)` where `latch` is a loop latch,
    // or (b) a tiny fallthrough block ending in `MI_JMP tj` jumping over an intervening side arm.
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
        // Confirm `tj` is a loop latch (ends with backward branch to `<= b`).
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
        } else if op1 == m::MI_RET || op1 == m::MI_TAILCALL || op1 == m::MI_TRAP || op1 == m::MI_JTBL {
            // No fallthrough.
        } else if op1 == m::MI_CALL && mf.insts[last1].imm_idx as usize < mf.calls.len() && mf.calls[mf.insts[last1].imm_idx as usize].is_noret {
            // Noreturn call.
        } else if nl != m::NONE_BLK {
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

    let mut skip_to = Vector::<u32>::with_capacity(nblk);
    let mut skip_defer_end = Vector::<bool>::new();
    skip_defer_end.resize_default(nblk);
    for _ in 0..nblk {
        skip_to.push(m::NONE_BLK);
    }
    let mut any_tri = false;
    let mut b_scan: usize = 0;
    while b_scan < nblk {
        let cur = b_scan;
        b_scan += 1;
        if !is_live[cur] || (mf.blocks[cur].flags & m::MBF_FLAGS_OUT) != 0 {
            continue;
        }
        // Pattern B: `p -> cur (fallthrough, in_deg == 1, <= 8 live insts, ends in MI_JMP tj)`
        // jumping over a single-entry side arm `cur+1..tj` branched to from `p`'s `MI_JCC`.
        // Defer `cur+1..tj` to the end of `zone[cur]` so `p -> cur -> tj` falls straight through.
        if cur > 0 && in_deg[cur] == 1 && s_jmp[cur] != m::NONE_BLK && impl_fall[cur] == m::NONE_BLK && s_jcc[cur] == m::NONE_BLK {
            let tj = s_jmp[cur] as usize;
            let p = cur - 1;
            if tj > cur + 1 && tj < nblk && tj - cur <= 24 && in_deg[tj] >= 2 && is_live[p] && impl_fall[p] as usize == cur && s_jcc[p] as usize == cur + 1 && zone[p] == zone[cur] && zone[tj] == zone[cur] && mf.blocks[tj].loop_depth == mf.blocks[cur].loop_depth {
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
        // Confirm `tj` is a loop latch (has a backward branch to `<= cur`).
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
            // Flush deferred arm immediately after its loop latch `tj`.
            if def_lo.len() != 0 {
                let mut k: usize = 0;
                while k < def_lo.len() {
                    if def_latch[k] as usize == b {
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
    // Final fallthrough cleanup after reordering: elide `MI_JMP next_live` and invert `MI_JCC next_live; MI_JMP other`.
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

// ============================================================================
// 3. Linear `x64::Code` emitter
// ============================================================================

fn reloc_rip(cr: &mut place::Core, c: &x::Code, kind: u8, sym: u32, addend: i64) {
    let at = c.rip_at;
    let end = c.len();
    cr.rels.push(place::CRel { at: at, kind: kind, sym: sym, addend: addend - (end - at) as i64 });
}

fn refptr(cr: &mut place::Core, os: u32) u32 {
    let o = cr.obj();
    let nm = format(".refptr.{}", o.name_of(os));
    let k = o.sym(&nm);
    if o.syms[k as usize].sec == ob::NOSEC {
        let at = o.define(k, ob::S_RELRO, 3, 8, 0);
        o.pad_to(ob::S_RELRO, at + 8);
        o.reloc(ob::S_RELRO, x::R_ABS64, at as u32, os, 0);
    }
    return k;
}

fn panic_thunk_sym(cr: &mut place::Core, cfg: &m::MirCfg, msg_idx: u32) u32 {
    if cr.bp == null || msg_idx as usize >= cr.b().msgs.len() {
        return cr.obj().sym("__sc_panic");
    }
    let text = String::from_str(cr.p().spell(cr.p().msgs[cr.b().msgs[msg_idx as usize] as usize]));
    let os = cr.cstr(&text);
    let nm = format("__sc_pk.{}", os);
    let k = cr.obj().sym(&nm);
    if cr.obj().syms[k as usize].sec != ob::NOSEC {
        return k;
    }
    let cold = if cfg.win {
        ".text$u"
    } else {
        ".text.unlikely"
    };
    let sec = cr.cold_sec(cold);
    let o = cr.obj();
    let at = o.define(k, sec, 4, 12, ob::SF_FUNC);
    let ps = o.sym("__sc_panic");
    let r: u8 = if cfg.win {
        x::RCX
    } else {
        x::RDI
    };
    // lea r, [rip + disp32]; jmp rel32.
    let bs: [u8; 12] = [0x48 | (r >> 3 & 1) << 2, 0x8D, (r & 7) << 3 | 5, 0, 0, 0, 0, 0xE9, 0, 0, 0, 0];
    o.put(sec, bs);
    o.reloc(sec, x::R_PC32, at as u32 + 3, os, -4);
    o.reloc(sec, x::R_PLT32, at as u32 + 8, ps, -4);
    return k;
}

fn lane_panic_thunk_sym(cr: &mut place::Core, cfg: &m::MirCfg, msg_idx: u32) u32 {
    if cr.bp == null || msg_idx as usize >= cr.b().msgs.len() {
        return cr.obj().sym("__sc_lane_panic");
    }
    let text = String::from_str(cr.p().spell(cr.p().msgs[cr.b().msgs[msg_idx as usize] as usize]));
    let os = cr.cstr(&text);
    let nm = format("__sc_lpk.{}", os);
    let k = cr.obj().sym(&nm);
    if cr.obj().syms[k as usize].sec != ob::NOSEC {
        return k;
    }
    let cold = if cfg.win {
        ".text$u"
    } else {
        ".text.unlikely"
    };
    let sec = cr.cold_sec(cold);
    let o = cr.obj();
    let at = o.define(k, sec, 4, 12, ob::SF_FUNC);
    let ps = o.sym("__sc_lane_panic");
    let r: u8 = if cfg.win {
        x::RDX
    } else {
        x::RSI
    };
    let bs: [u8; 12] = [0x48 | (r >> 3 & 1) << 2, 0x8D, (r & 7) << 3 | 5, 0, 0, 0, 0, 0xE9, 0, 0, 0, 0];
    o.put(sec, bs);
    o.reloc(sec, x::R_PC32, at as u32 + 3, os, -4);
    o.reloc(sec, x::R_PLT32, at as u32 + 8, ps, -4);
    return k;
}

fn const_call_thunk_sym(cr: &mut place::Core, cfg: &m::MirCfg, inst_i: u32) u32 {
    if cr.bp == null || cr.pkg == null {
        return 0;
    }
    let max_regs: u32 = if cfg.win {
        4u32
    } else {
        6u32
    };
    let t = cr.b().insts[inst_i as usize];
    let mut nm = String::new();
    if !place::const_call_key(cr, inst_i, t, max_regs, !cfg.win && cr.p().pic, &mut nm) {
        return cr.osym_of(t.a);
    }
    let k = cr.obj().sym(&nm);
    if cr.obj().syms[k as usize].sec != ob::NOSEC {
        return k;
    }
    let b = cr.b();
    let np = b.pool[t.b as usize];
    let callee = cr.osym_of(t.a);
    let mut sc = x::Code::new();
    let mut rels = Vector::<(u32, u32, i64)>::new();
    for q in 0..np {
        let pt = b.pool[(t.b + 3 + q) as usize] as u8;
        let v = b.pool[(t.c + q) as usize];
        let r: u8 = if cfg.win {
            switch q {
                0 => x::RCX,
                1 => x::RDX,
                2 => x::R8,
                _ => x::R9,
            }
        } else {
            switch q {
                0 => x::RDI,
                1 => x::RSI,
                2 => x::RDX,
                3 => x::RCX,
                4 => x::R8,
                _ => x::R9,
            }
        };
        let mut u: u64 = 0;
        if cr.const_of(v, &mut u) {
            let val = if pt == T_I32 {
                u & 0xFFFFFFFFu64
            } else {
                u
            };
            sc.mov_ri(r, val);
            continue;
        }
        let st = b.insts[v as usize];
        let os = cr.osym_of(st.a);
        let add = (st.b as i32) as i64;
        sc.lea(r, x::rip());
        rels.push((sc.len() - 4, os, add - 4));
    }
    let jmp_at = sc.len() + 1;
    sc.byte(0xE9);
    for _ in 0..4usize {
        sc.byte(0);
    }
    let cold = if cfg.win {
        ".text$u"
    } else {
        ".text.unlikely"
    };
    let sec = cr.cold_sec(cold);
    let o = cr.obj();
    let at = o.define(k, sec, 4, sc.len(), ob::SF_FUNC);
    o.put(sec, sc.b[0..sc.b.len()]);
    for j in 0..rels.len() {
        let (off, os, add) = rels[j];
        o.reloc(sec, x::R_PC32, at as u32 + off, os, add);
    }
    o.reloc(sec, x::R_PLT32, at as u32 + jmp_at, callee, -4);
    return k;
}

const MEM_FAST_SET: u32 = 2048;
const MEM_FAST_CPY: u32 = 512;
const MEM_FAST_MOVE: u32 = 64;

/// Emit (once per object) and return the object symbol for the shared SSE2 fast-path leaf stub
/// (`__sc_out.mset0`, `__sc_out.mset`, `__sc_out.mcpy`, `__sc_out.mmov`, `__sc_out.mcmp0`).
pub(package) fn ensure_mem_stub(cr: &mut place::Core, win: bool, mem_stubs: &mut [u32; 5], kind: usize, name: str) u32 {
    let mut sym = mem_stubs[kind];
    if sym != 0 {
        return sym - 1;
    }
    let dst = if win {
        x::RCX
    } else {
        x::RDI
    };
    let val = if win {
        x::RDX
    } else {
        x::RSI
    };
    let len = if win {
        x::R8
    } else {
        x::RDX
    };
    let t0 = x::R10;
    let t1 = x::R11;
    let t2 = x::RAX;
    let t3 = x::R9;
    let mut sc = x::Code::new();
    let avx2 = cr.p().cpu.vector >= 32;
    let lim = if kind == 4 {
        32u32
    } else if kind <= 1 {
        if avx2 {
            MEM_FAST_SET
        } else {
            1024u32
        }
    } else if kind == 3 {
        MEM_FAST_MOVE
    } else if avx2 {
        MEM_FAST_CPY
    } else {
        128u32
    };
    sc.alu_ri(x::CMP, 8, len, lim as i32);
    let b_slow = sc.jcc32(x::CC_A);
    let mut b_zero: u32 = NONE;
    if kind == 4 {
        sc.alu_ri(x::CMP, 8, len, 16);
        let b_le16 = sc.jcc32(x::CC_BE);
        sc.vload(16, 0, x::at(dst, 0));
        sc.vload(16, 1, x::at(val, 0));
        sc.sse_rr(0x66, 0x0F74, 0, 1);
        sc.vload(16, 2, x::ix(dst, len, 0, -16));
        sc.vload(16, 3, x::ix(val, len, 0, -16));
        sc.sse_rr(0x66, 0x0F74, 2, 3);
        sc.sse_rr(0x66, 0x0FDB, 0, 2);
        sc.sse_rr(0x66, 0x0FD7, t2, 0);
        sc.alu_ri(x::XOR, 4, t2, 0xFFFF);
        sc.ret();
        sc.land(b_le16, sc.len());
        sc.alu_ri(x::CMP, 8, len, 8);
        let b_lt8 = sc.jcc32(x::CC_B);
        sc.load(8, false, t0, x::at(dst, 0));
        sc.alu_rm(x::XOR, 8, t0, x::at(val, 0));
        sc.load(8, false, t1, x::ix(dst, len, 0, -8));
        sc.alu_rm(x::XOR, 8, t1, x::ix(val, len, 0, -8));
        sc.alu_rr(x::XOR, 4, t2, t2);
        sc.alu_rr(x::OR, 8, t0, t1);
        sc.setcc(x::CC_NE, t2);
        sc.ret();
        sc.land(b_lt8, sc.len());
        sc.alu_ri(x::CMP, 8, len, 4);
        let b_lt4 = sc.jcc32(x::CC_B);
        sc.load(4, false, t2, x::at(dst, 0));
        sc.alu_rm(x::XOR, 4, t2, x::at(val, 0));
        sc.load(4, false, t0, x::ix(dst, len, 0, -4));
        sc.alu_rm(x::XOR, 4, t0, x::ix(val, len, 0, -4));
        sc.alu_rr(x::OR, 4, t2, t0);
        sc.ret();
        sc.land(b_lt4, sc.len());
        sc.alu_ri(x::CMP, 8, len, 2);
        let b_lt2 = sc.jcc32(x::CC_B);
        sc.load(2, false, t2, x::at(dst, 0));
        sc.load(2, false, t0, x::at(val, 0));
        sc.alu_rr(x::XOR, 4, t2, t0);
        sc.load(2, false, t1, x::ix(dst, len, 0, -2));
        sc.load(2, false, t3, x::ix(val, len, 0, -2));
        sc.alu_rr(x::XOR, 4, t1, t3);
        sc.alu_rr(x::OR, 4, t2, t1);
        sc.ret();
        sc.land(b_lt2, sc.len());
        sc.alu_rr(x::XOR, 4, t2, t2);
        sc.test_ri(4, len, 1);
        b_zero = sc.jcc32(x::CC_E);
        sc.load(1, false, t2, x::at(dst, 0));
        sc.load(1, false, t0, x::at(val, 0));
        sc.alu_rr(x::SUB, 4, t2, t0);
    } else if kind <= 1 {
        if kind != 0 {
            sc.ext(1, 4, false, t2, val);
            sc.mov_ri(t0, 0x0101010101010101);
            sc.imul_rr(8, t2, t0);
        }
        sc.lea(t1, x::ix(dst, len, 0, 0));
        sc.alu_ri(x::CMP, 8, len, 16);
        let b_lt16 = sc.jcc32(x::CC_B);
        sc.alu_ri(x::CMP, 8, len, 32);
        let b_gt32 = sc.jcc32(x::CC_A);
        if kind == 0 {
            sc.sse_rr(0x66, 0x0FEF, 0, 0);
        } else {
            sc.movd_to_x(8, 0, t2);
            sc.sse_rr(0x66, 0x0F6C, 0, 0);
        }
        sc.vstore(16, 0, x::at(dst, 0));
        sc.vstore(16, 0, x::at(t1, -16));
        sc.ret();
        sc.land(b_gt32, sc.len());
        if kind == 0 {
            if avx2 {
                sc.vex_rr(0x66, 1, 0xEF, false, true, 0, 0, 0);
            } else {
                sc.sse_rr(0x66, 0x0FEF, 0, 0);
            }
        } else {
            sc.movd_to_x(8, 0, t2);
            if avx2 {
                sc.vex_rr(0x66, 2, 0x78, false, true, 0, 0, 0);
            } else {
                sc.sse_rr(0x66, 0x0F6C, 0, 0);
            }
        }
        let mut b_gt64: u32 = NONE;
        if lim > 64 {
            sc.alu_ri(x::CMP, 8, len, 64);
            b_gt64 = sc.jcc32(x::CC_A);
        }
        if avx2 {
            sc.vstore(32, 0, x::at(dst, 0));
            sc.vstore(32, 0, x::at(t1, -32));
            sc.vzeroupper();
        } else {
            sc.vstore(16, 0, x::at(dst, 0));
            sc.vstore(16, 0, x::at(dst, 16));
            sc.vstore(16, 0, x::at(t1, -32));
            sc.vstore(16, 0, x::at(t1, -16));
        }
        sc.ret();
        if lim > 64 {
            sc.land(b_gt64, sc.len());
            if avx2 {
                sc.alu_ri(x::CMP, 8, len, 128);
                let b_gt128 = sc.jcc32(x::CC_A);
                sc.vstore(32, 0, x::at(dst, 0));
                sc.vstore(32, 0, x::at(dst, 32));
                sc.vstore(32, 0, x::at(t1, -64));
                sc.vstore(32, 0, x::at(t1, -32));
                sc.vzeroupper();
                sc.ret();
                sc.land(b_gt128, sc.len());
                sc.alu_ri(x::SUB, 8, t1, 128);
                let loop_at = sc.len();
                sc.vstore(32, 0, x::at(dst, 0));
                sc.vstore(32, 0, x::at(dst, 32));
                sc.vstore(32, 0, x::at(dst, 64));
                sc.vstore(32, 0, x::at(dst, 96));
                sc.alu_ri(x::ADD, 8, dst, 128);
                sc.alu_rr(x::CMP, 8, dst, t1);
                sc.jcc_back(x::CC_B, loop_at);
                sc.vstore(32, 0, x::at(t1, 0));
                sc.vstore(32, 0, x::at(t1, 32));
                sc.vstore(32, 0, x::at(t1, 64));
                sc.vstore(32, 0, x::at(t1, 96));
                sc.vzeroupper();
                sc.ret();
            } else {
                sc.alu_ri(x::SUB, 8, t1, 64);
                let loop_at = sc.len();
                sc.vstore(16, 0, x::at(dst, 0));
                sc.vstore(16, 0, x::at(dst, 16));
                sc.vstore(16, 0, x::at(dst, 32));
                sc.vstore(16, 0, x::at(dst, 48));
                sc.alu_ri(x::ADD, 8, dst, 64);
                sc.alu_rr(x::CMP, 8, dst, t1);
                sc.jcc_back(x::CC_B, loop_at);
                sc.vstore(16, 0, x::at(t1, 0));
                sc.vstore(16, 0, x::at(t1, 16));
                sc.vstore(16, 0, x::at(t1, 32));
                sc.vstore(16, 0, x::at(t1, 48));
                sc.ret();
            }
        }
        sc.land(b_lt16, sc.len());
        if kind == 0 {
            sc.alu_rr(x::XOR, 4, t2, t2);
        }
        sc.test_ri(4, len, 8);
        let b_lt8 = sc.jcc32(x::CC_E);
        sc.store(8, t2, x::at(dst, 0));
        sc.store(8, t2, x::at(t1, -8));
        sc.ret();
        sc.land(b_lt8, sc.len());
        sc.test_ri(4, len, 4);
        let b_lt4 = sc.jcc32(x::CC_E);
        sc.store(4, t2, x::at(dst, 0));
        sc.store(4, t2, x::at(t1, -4));
        sc.ret();
        sc.land(b_lt4, sc.len());
        sc.test_ri(4, len, 2);
        let b_lt2 = sc.jcc32(x::CC_E);
        sc.store(2, t2, x::at(dst, 0));
        sc.store(2, t2, x::at(t1, -2));
        sc.ret();
        sc.land(b_lt2, sc.len());
        sc.test_ri(4, len, 1);
        b_zero = sc.jcc32(x::CC_E);
        sc.store(1, t2, x::at(dst, 0));
    } else {
        let overlap = kind == 3;
        sc.lea(t0, x::ix(dst, len, 0, 0));
        sc.lea(t1, x::ix(val, len, 0, 0));
        sc.alu_ri(x::CMP, 8, len, 16);
        let b_lt16 = sc.jcc32(x::CC_B);
        sc.alu_ri(x::CMP, 8, len, 32);
        let b_gt32 = sc.jcc32(x::CC_A);
        sc.vload(16, 0, x::at(val, 0));
        sc.vload(16, 1, x::at(t1, -16));
        sc.vstore(16, 0, x::at(dst, 0));
        sc.vstore(16, 1, x::at(t0, -16));
        sc.ret();
        sc.land(b_gt32, sc.len());
        let mut b_gt64 = NONE;
        if !overlap && lim > 64 {
            sc.alu_ri(x::CMP, 8, len, 64);
            b_gt64 = sc.jcc32(x::CC_A);
        }
        if avx2 {
            sc.vload(32, 0, x::at(val, 0));
            sc.vload(32, 1, x::at(t1, -32));
            sc.vstore(32, 0, x::at(dst, 0));
            sc.vstore(32, 1, x::at(t0, -32));
            sc.vzeroupper();
        } else {
            sc.vload(16, 0, x::at(val, 0));
            sc.vload(16, 1, x::at(val, 16));
            sc.vload(16, 2, x::at(t1, -32));
            sc.vload(16, 3, x::at(t1, -16));
            sc.vstore(16, 0, x::at(dst, 0));
            sc.vstore(16, 1, x::at(dst, 16));
            sc.vstore(16, 2, x::at(t0, -32));
            sc.vstore(16, 3, x::at(t0, -16));
        }
        sc.ret();
        if !overlap && lim > 64 {
            sc.land(b_gt64, sc.len());
            if avx2 {
                sc.alu_ri(x::CMP, 8, len, 128);
                let b_gt128 = sc.jcc32(x::CC_A);
                sc.vload(32, 0, x::at(val, 0));
                sc.vload(32, 1, x::at(val, 32));
                sc.vload(32, 2, x::at(t1, -64));
                sc.vload(32, 3, x::at(t1, -32));
                sc.vstore(32, 0, x::at(dst, 0));
                sc.vstore(32, 1, x::at(dst, 32));
                sc.vstore(32, 2, x::at(t0, -64));
                sc.vstore(32, 3, x::at(t0, -32));
                sc.vzeroupper();
                sc.ret();
                sc.land(b_gt128, sc.len());
                sc.alu_ri(x::SUB, 8, t0, 128);
                sc.alu_ri(x::SUB, 8, t1, 128);
                let loop_at = sc.len();
                sc.vload(32, 0, x::at(val, 0));
                sc.vload(32, 1, x::at(val, 32));
                sc.vload(32, 2, x::at(val, 64));
                sc.vload(32, 3, x::at(val, 96));
                sc.vstore(32, 0, x::at(dst, 0));
                sc.vstore(32, 1, x::at(dst, 32));
                sc.vstore(32, 2, x::at(dst, 64));
                sc.vstore(32, 3, x::at(dst, 96));
                sc.alu_ri(x::ADD, 8, val, 128);
                sc.alu_ri(x::ADD, 8, dst, 128);
                sc.alu_rr(x::CMP, 8, dst, t0);
                sc.jcc_back(x::CC_B, loop_at);
                sc.vload(32, 0, x::at(t1, 0));
                sc.vload(32, 1, x::at(t1, 32));
                sc.vload(32, 2, x::at(t1, 64));
                sc.vload(32, 3, x::at(t1, 96));
                sc.vstore(32, 0, x::at(t0, 0));
                sc.vstore(32, 1, x::at(t0, 32));
                sc.vstore(32, 2, x::at(t0, 64));
                sc.vstore(32, 3, x::at(t0, 96));
                sc.vzeroupper();
                sc.ret();
            } else {
                sc.alu_ri(x::SUB, 8, t0, 64);
                sc.alu_ri(x::SUB, 8, t1, 64);
                let loop_at = sc.len();
                sc.vload(16, 0, x::at(val, 0));
                sc.vload(16, 1, x::at(val, 16));
                sc.vload(16, 2, x::at(val, 32));
                sc.vload(16, 3, x::at(val, 48));
                sc.vstore(16, 0, x::at(dst, 0));
                sc.vstore(16, 1, x::at(dst, 16));
                sc.vstore(16, 2, x::at(dst, 32));
                sc.vstore(16, 3, x::at(dst, 48));
                sc.alu_ri(x::ADD, 8, val, 64);
                sc.alu_ri(x::ADD, 8, dst, 64);
                sc.alu_rr(x::CMP, 8, dst, t0);
                sc.jcc_back(x::CC_B, loop_at);
                sc.vload(16, 0, x::at(t1, 0));
                sc.vload(16, 1, x::at(t1, 16));
                sc.vload(16, 2, x::at(t1, 32));
                sc.vload(16, 3, x::at(t1, 48));
                sc.vstore(16, 0, x::at(t0, 0));
                sc.vstore(16, 1, x::at(t0, 16));
                sc.vstore(16, 2, x::at(t0, 32));
                sc.vstore(16, 3, x::at(t0, 48));
                sc.ret();
            }
        }
        sc.land(b_lt16, sc.len());
        sc.test_ri(4, len, 8);
        let b_lt8 = sc.jcc32(x::CC_E);
        sc.load(8, false, t2, x::at(val, 0));
        sc.load(8, false, t3, x::at(t1, -8));
        sc.store(8, t2, x::at(dst, 0));
        sc.store(8, t3, x::at(t0, -8));
        sc.ret();
        sc.land(b_lt8, sc.len());
        sc.test_ri(4, len, 4);
        let b_lt4 = sc.jcc32(x::CC_E);
        sc.load(4, false, t2, x::at(val, 0));
        sc.load(4, false, t3, x::at(t1, -4));
        sc.store(4, t2, x::at(dst, 0));
        sc.store(4, t3, x::at(t0, -4));
        sc.ret();
        sc.land(b_lt4, sc.len());
        sc.test_ri(4, len, 2);
        let b_lt2 = sc.jcc32(x::CC_E);
        sc.load(2, false, t2, x::at(val, 0));
        sc.load(2, false, t3, x::at(t1, -2));
        sc.store(2, t2, x::at(dst, 0));
        sc.store(2, t3, x::at(t0, -2));
        sc.ret();
        sc.land(b_lt2, sc.len());
        sc.test_ri(4, len, 1);
        b_zero = sc.jcc32(x::CC_E);
        sc.load(1, false, t2, x::at(val, 0));
        sc.store(1, t2, x::at(dst, 0));
    }
    sc.land(b_zero, sc.len());
    sc.ret();
    sc.land(b_slow, sc.len());
    let mut ats = Vector::<u32>::new();
    let mut cfi_pts: [u32; 14] = [0; 14];
    let has_slow_cfi = kind == 0 && !win;
    if has_slow_cfi {
        // Preserve caller-saved GP regs (`rcx, rdx, rsi, r8, r9, r10`) across the rare `> lim` libc
        // `memset` fallback so callers keep live GP scratch registers across `__sc_out.mset0`.
        sc.push(x::RCX);
        cfi_pts[0] = sc.len();
        sc.push(x::RDX);
        cfi_pts[1] = sc.len();
        sc.push(x::RSI);
        cfi_pts[2] = sc.len();
        sc.push(x::R8);
        cfi_pts[3] = sc.len();
        sc.push(x::R9);
        cfi_pts[4] = sc.len();
        sc.push(x::R10);
        cfi_pts[5] = sc.len();
        sc.alu_ri(x::SUB, 8, x::RSP, 8);
        cfi_pts[6] = sc.len();
        sc.alu_rr(x::XOR, 4, x::RSI, x::RSI);
        sc.byte(0xE8);
        ats.push(sc.len());
        sc.d32(0);
        sc.alu_ri(x::ADD, 8, x::RSP, 8);
        cfi_pts[7] = sc.len();
        sc.pop(x::R10);
        cfi_pts[8] = sc.len();
        sc.pop(x::R9);
        cfi_pts[9] = sc.len();
        sc.pop(x::R8);
        cfi_pts[10] = sc.len();
        sc.pop(x::RSI);
        cfi_pts[11] = sc.len();
        sc.pop(x::RDX);
        cfi_pts[12] = sc.len();
        sc.pop(x::RCX);
        cfi_pts[13] = sc.len();
        sc.ret();
        for ci in 0..14usize {
            ats.push(cfi_pts[ci]);
        }
    } else {
        if kind == 0 {
            sc.alu_rr(x::XOR, 4, val, val);
        }
        sc.byte(0xE9);
        ats.push(sc.len());
        sc.d32(0);
    }
    let no_heads = Vector::<u32>::new();
    let no_ins: [u8; 0] = [];
    sc.relax(&mut ats, &no_heads, 0, x::NO_INS, no_ins);
    let sname = if kind == 4 {
        "__sc_out.mcmp0"
    } else if avx2 {
        switch kind {
            0 => "__sc_out.mset0.avx2",
            1 => "__sc_out.mset.avx2",
            2 => "__sc_out.mcpy.avx2",
            _ => "__sc_out.mmov.avx2",
        }
    } else {
        switch kind {
            0 => "__sc_out.mset0",
            1 => "__sc_out.mset",
            2 => "__sc_out.mcpy",
            _ => "__sc_out.mmov",
        }
    };
    let weak_comdat = (cr.p().split & ob::SPLIT_FUNCS) != 0;
    let o_e = cr.obj();
    let esym = o_e.sym(sname);
    let ext = o_e.sym(name);
    let sz = sc.len();
    let sflags = if weak_comdat {
        ob::SF_FUNC | ob::SF_GLOBAL | ob::SF_HIDDEN | ob::SF_WEAK
    } else {
        ob::SF_FUNC
    };
    let at = o_e.define(esym, ob::S_TEXT, 4, sz, sflags);
    o_e.put(ob::S_TEXT, sc.b[0..sc.b.len()]);
    o_e.reloc(ob::S_TEXT, x::R_PLT32, at as u32 + ats[0], ext, -4);
    if !win {
        let c0 = o_e.cfi.len() as u32;
        if has_slow_cfi {
            let cfa_offs: [u32; 14] = [16, 24, 32, 40, 48, 56, 64, 56, 48, 40, 32, 24, 16, 8];
            let mut prev: u32 = 0;
            for ci in 0..14usize {
                let cur = ats[1 + ci];
                let d = cur - prev;
                if d != 0 {
                    if d < 64 {
                        o_e.cfi.push(0x40 | d as u8);
                    } else if d < 256 {
                        o_e.cfi.push(0x02);
                        o_e.cfi.push(d as u8);
                    } else {
                        o_e.cfi.push(0x03);
                        o_e.cfi.push((d & 0xFF) as u8);
                        o_e.cfi.push((d >> 8 & 0xFF) as u8);
                    }
                    prev = cur;
                }
                o_e.cfi.push(0x0E);
                ob::uleb(&mut o_e.cfi, cfa_offs[ci]);
            }
        }
        o_e.frames.push(ob::OFrame { sym: esym, size: sz, cfi_at: c0, cfi_len: o_e.cfi.len() as u32 - c0 });
    }
    sym = esym + 1;
    mem_stubs[kind] = sym;
    return esym;
}

fn resolve_call_sym(cr: &mut place::Core, cfg: &m::MirCfg, mc: &m::MirCall, mem_stubs: &mut [u32; 5]) (bool, u32) {
    if mc.ext_kind == 0 {
        if cr.bp == null || cr.pkg == null {
            return (false, 0);
        }
        return (true, cr.osym_of(mc.sym));
    }
    if mc.ext_kind == 4 {
        return (true, panic_thunk_sym(cr, cfg, mc.sym));
    }
    if mc.ext_kind == 17 {
        return (true, lane_panic_thunk_sym(cr, cfg, mc.sym));
    }
    if mc.ext_kind == 28 {
        return (true, const_call_thunk_sym(cr, cfg, mc.sym));
    }
    if mc.ext_kind == 27 {
        let fb = if cfg.win {
            "memcmp"
        } else {
            "bcmp"
        };
        return (true, ensure_mem_stub(cr, cfg.win, mem_stubs, 4, fb));
    }
    if mc.ext_kind >= 9 && mc.ext_kind <= 12 {
        let (kind, fallback) = switch mc.ext_kind {
            9 => (0usize, "memset"),
            10 => (1usize, "memset"),
            11 => (2usize, "memcpy"),
            _ => (3usize, "memmove"),
        };
        return (true, ensure_mem_stub(cr, cfg.win, mem_stubs, kind, fallback));
    }
    let name = switch mc.ext_kind {
        1 => "memcpy",
        2 => "memset",
        3 => "memmove",
        5 => place::TK_PRE_GP_SYM,
        6 => place::TK_BOTH_GP_SYM,
        7 => place::TK_PRE_SYM,
        8 => place::TK_BOTH_SYM,
        13 => if cfg.win {
            "__sc_divti3"
        } else {
            "__divti3"
        },
        14 => if cfg.win {
            "__sc_udivti3"
        } else {
            "__udivti3"
        },
        15 => if cfg.win {
            "__sc_modti3"
        } else {
            "__modti3"
        },
        16 => if cfg.win {
            "__sc_umodti3"
        } else {
            "__umodti3"
        },
        19 => "__floattisf",
        20 => "__floattidf",
        21 => "__floatuntisf",
        22 => "__floatuntidf",
        23 => if cfg.win {
            "__sc_fixsfti"
        } else {
            "__fixsfti"
        },
        24 => if cfg.win {
            "__sc_fixdfti"
        } else {
            "__fixdfti"
        },
        25 => if cfg.win {
            "__sc_fixunssfti"
        } else {
            "__fixunssfti"
        },
        26 => if cfg.win {
            "__sc_fixunsdfti"
        } else {
            "__fixunsdfti"
        },
        _ => "",
    };
    if name.len() == 0 {
        return (false, 0);
    }
    return (true, cr.obj().sym(name));
}

struct MemReloc {
    has: bool,
    kind: u8,
    sym: u32,
    addend: i64,
}

extend MemReloc as Copy {}

fn resolve_mem(mf: &m::MirFn, ins: &m::MInst, cr: &mut place::Core, cfg: &m::MirCfg) (bool, x::Mem, MemReloc) {
    let no_rel = MemReloc { has: false, kind: 0, sym: 0, addend: 0 };
    if ins.base == m::MEM_SPILL {
        if ins.disp < 0 || ins.disp as usize >= mf.slot_off.len() {
            return (false, x::at(x::RSP, 0), no_rel);
        }
        let off = mf.spill_base as i32 + mf.slot_off[ins.disp as usize] as i32;
        return (true, x::at(x::RSP, off), no_rel);
    }
    if ins.base == m::MEM_RSP || ins.base == m::MEM_OUT || ins.base == m::MEM_FB {
        let base_r: u8 = if ins.base == m::MEM_FB {
            cfg.fb
        } else {
            x::RSP
        };
        if ins.idx == m::NO_REG {
            return (true, x::at(base_r, ins.disp), no_rel);
        }
        if !is_gp(ins.idx) || ins.idx == x::RSP {
            return (false, x::at(x::RSP, 0), no_rel);
        }
        return (true, x::ix(base_r, ins.idx as u8, ins.scale, ins.disp), no_rel);
    }
    if ins.base == m::MEM_CONST {
        let base_i = ins.imm_idx as usize;
        if ins.imm_idx == m::NO_REG {
            return (false, x::rip(), no_rel);
        }
        let k = if (ins.sz == 4 || ins.sz == 8) && base_i < mf.imm_pool.len() {
            let w0 = mf.imm_pool[base_i] as u64;
            cr.const_sym("__sc_tab.", [w0])
        } else if ins.sz == 16 && base_i + 2 <= mf.imm_pool.len() {
            let w0 = mf.imm_pool[base_i] as u64;
            let w1 = mf.imm_pool[base_i + 1] as u64;
            cr.const_sym("__sc_tab.", [w0, w1])
        } else if ins.sz == 32 && base_i + 4 <= mf.imm_pool.len() {
            let ws: [u64; 4] = [
                mf.imm_pool[base_i] as u64,
                mf.imm_pool[base_i + 1] as u64,
                mf.imm_pool[base_i + 2] as u64,
                mf.imm_pool[base_i + 3] as u64,
            ];
            cr.const_sym("__sc_tab.", ws[0..4])
        } else if ins.sz == 64 && base_i + 8 <= mf.imm_pool.len() {
            let mut ws: [u64; 8] = [0; 8];
            for wi in 0..8usize {
                ws[wi] = mf.imm_pool[base_i + wi] as u64;
            }
            cr.const_sym("__sc_tab.", ws[0..8])
        } else {
            return (false, x::rip(), no_rel);
        };
        return (true, x::rip(), MemReloc { has: true, kind: x::R_PC32, sym: k, addend: 0 });
    }
    if ins.base == m::MEM_RIP {
        if ins.disp < 0 || ins.disp as usize >= mf.syms.len() {
            return (false, x::rip(), no_rel);
        }
        let ms = mf.syms[ins.disp as usize];
        if cr.bp == null || cr.pkg == null {
            return (false, x::rip(), no_rel);
        }
        let ps = cr.p().syms[cr.b().syms[ms.lir_sym as usize] as usize];
        if ps.kind == SK_TLS {
            return (false, x::rip(), no_rel);
        }
        let os = cr.osym_of(ms.lir_sym);
        let kind = if ms.is_got {
            x::R_REX_GOTPCRELX
        } else {
            x::R_PC32
        };
        return (true, x::rip(), MemReloc { has: true, kind: kind, sym: os, addend: ms.addend });
    }
    if is_gp(ins.base) {
        let idx = if ins.idx == m::NO_REG {
            x::NOREG
        } else if is_gp(ins.idx) {
            ins.idx as u8
        } else {
            return (false, x::at(x::RSP, 0), no_rel);
        };
        return (true, x::ix(ins.base as u8, idx, ins.scale, ins.disp), no_rel);
    }
    if ins.base == m::NO_REG && is_gp(ins.idx) && ins.idx != x::RSP as u32 {
        return (true, x::ix(x::NOREG, ins.idx as u8, ins.scale, ins.disp), no_rel);
    }
    return (false, x::at(x::RSP, 0), no_rel);
}

const fn pick_two_gp(avoid0: u8, avoid1: u8) (u8, u8) {
    let cands: [u8; 4] = [x::RAX, x::RCX, x::RDX, x::RBX];
    let mut t0: u8 = x::RAX;
    let mut t1: u8 = x::RCX;
    let mut found: u32 = 0;
    for r in cands {
        if r != avoid0 && r != avoid1 {
            if found == 0 {
                t0 = r;
                found = 1;
            } else {
                t1 = r;
                break;
            }
        }
    }
    return (t0, t1);
}

fn emit_popcount_sw(c: &mut x::Code, dst: u8, src: u8, sz: u32, use_scratch: bool) {
    let (t0, t1) = if use_scratch {
        (x::R10, x::R11)
    } else {
        pick_two_gp(dst, src)
    };
    let wsz = if sz <= 4 {
        4u32
    } else {
        8u32
    };
    if !use_scratch {
        c.push(t0);
        c.push(t1);
    }
    if sz < 4 {
        c.ext(sz, 4, false, dst, src);
    } else if dst != src || sz == 4 {
        c.mov_rr(wsz, dst, src);
    }
    c.mov_rr(8, t0, dst);
    c.shift_ri(x::SHR, 8, t0, 1);
    c.mov_ri(t1, 0x5555555555555555u64);
    c.alu_rr(x::AND, 8, t0, t1);
    c.alu_rr(x::SUB, 8, dst, t0);
    c.mov_ri(t1, 0x3333333333333333u64);
    c.mov_rr(8, t0, dst);
    c.alu_rr(x::AND, 8, t0, t1);
    c.shift_ri(x::SHR, 8, dst, 2);
    c.alu_rr(x::AND, 8, dst, t1);
    c.alu_rr(x::ADD, 8, dst, t0);
    c.mov_rr(8, t0, dst);
    c.shift_ri(x::SHR, 8, t0, 4);
    c.alu_rr(x::ADD, 8, dst, t0);
    c.mov_ri(t1, 0x0F0F0F0F0F0F0F0Fu64);
    c.alu_rr(x::AND, 8, dst, t1);
    c.mov_ri(t1, 0x0101010101010101u64);
    c.imul_rr(8, dst, t1);
    c.shift_ri(x::SHR, 8, dst, 56);
    if !use_scratch {
        c.pop(t1);
        c.pop(t0);
    }
}

fn emit_bit_op(c: &mut x::Code, ins: &m::MInst, cfg: &m::MirCfg) bool {
    if !is_gp(ins.dst) || !is_gp(ins.src0) {
        return false;
    }
    let dst = ins.dst as u8;
    let src = ins.src0 as u8;
    let sz = ins.sz as u32;
    let bits = 8 * sz;
    let wsz = if sz <= 4 {
        4u32
    } else {
        8u32
    };
    if ins.sub == m::BIT_BLSR || ins.sub == m::BIT_BLSMSK || ins.sub == m::BIT_BLSI {
        let kind = if ins.sub == m::BIT_BLSR {
            x::BLSR
        } else if ins.sub == m::BIT_BLSMSK {
            x::BLSMSK
        } else {
            x::BLSI
        };
        c.bls(kind, wsz, dst, src);
        return true;
    }
    if ins.sub == m::BIT_RORX {
        c.rorx(wsz, dst, src, ins.disp as u32);
        return true;
    }
    if ins.sub == m::BIT_BSF {
        c.bsx(false, wsz, dst, src);
        return true;
    }
    if ins.sub == m::BIT_BSR {
        c.bsx(true, wsz, dst, src);
        return true;
    }
    if ins.sub == m::BIT_CLZ_NZ {
        c.bsx(true, wsz, dst, src);
        c.alu_ri(x::XOR, 4, dst, (bits - 1) as i32);
        return true;
    }
    if ins.sub == m::BIT_BTC_RI {
        if dst != src {
            return false;
        }
        c.btc_ri(dst, ins.disp as u32);
        return true;
    }
    if ins.sub == m::BIT_HI8 {
        if src < 4 && dst < 8 {
            // movzx r32, {ah,ch,dh,bh} (`0F B6 /r` where rm = 4 + src; MUST NOT have a REX prefix
            // or x86-64 decodes rm=4..7 as spl/bpl/sil/dil!).
            c.mark_written(1u64 << dst as u64);
            c.byte(0x0F);
            c.byte(0xB6);
            c.byte(0xC0 | dst << 3 | 4 + src);
        } else {
            if dst != src {
                c.mov_rr(4, dst, src);
            }
            c.shift_ri(x::SHR, 4, dst, 8);
            c.alu_ri(x::AND, 4, dst, 255);
        }
        return true;
    }
    if ins.sub == m::BIT_BSWAP {
        if sz == 2 {
            if dst != src {
                c.mov_rr(4, dst, src);
            }
            c.shift_ri(x::ROL, 2, dst, 8);
            return true;
        }
        if sz == 4 || sz == 8 {
            if dst != src {
                c.mov_rr(sz, dst, src);
            }
            c.bswap(sz, dst);
            return true;
        }
        return false;
    }
    if ins.sub == m::BIT_POPCNT {
        if cfg.cpu.popcnt {
            if sz < 4 {
                c.ext(sz, 4, false, dst, src);
                c.rr(0xF3, 0x0FB8, false, dst, dst, false);
            } else {
                c.rr(0xF3, 0x0FB8, wsz == 8, dst, src, false);
            }
        } else {
            emit_popcount_sw(c, dst, src, sz, (ins.fl & m::MIF_EARLY_CLOB) != 0);
        }
        return true;
    }
    if ins.sub == m::BIT_CLZ {
        if cfg.cpu.lzcnt {
            if sz < 4 {
                c.ext(sz, 4, false, dst, src);
                c.rr(0xF3, 0x0FBD, false, dst, dst, false);
                c.alu_ri(x::SUB, 4, dst, (32 - bits) as i32);
            } else {
                c.rr(0xF3, 0x0FBD, wsz == 8, dst, src, false);
            }
            return true;
        }
        let s = if sz < 4 {
            c.ext(sz, 4, false, dst, src);
            dst
        } else {
            src
        };
        c.test_rr(wsz, s, s);
        let z = c.jcc32(x::CC_E);
        c.bsx(true, wsz, dst, s);
        c.alu_ri(x::XOR, 4, dst, (bits - 1) as i32);
        let done = c.jmp32();
        c.land(z, c.len());
        c.mov_ri(dst, bits);
        c.land(done, c.len());
        return true;
    }
    if ins.sub == m::BIT_CTZ {
        if cfg.cpu.bmi1 && sz >= 4 {
            c.rr(0xF3, 0x0FBC, wsz == 8, dst, src, false);
            return true;
        }
        let s = if sz < 4 {
            c.ext(sz, 4, false, dst, src);
            dst
        } else {
            src
        };
        c.test_rr(wsz, s, s);
        let z = c.jcc32(x::CC_E);
        c.bsx(false, wsz, dst, s);
        let done = c.jmp32();
        c.land(z, c.len());
        c.mov_ri(dst, bits);
        c.land(done, c.len());
        return true;
    }
    return false;
}

fn emit_saturate_indefinite(c: &mut x::Code, d: bool, sz: u32, rd: u8, xs: u8) {
    c.alu_ri(x::CMP, sz, rd, 1);
    let ok = c.jcc32(x::CC_NO);
    let sw = c.written;
    c.sse_rr(
        if d {
            0x66u32
        } else {
            0u32
        },
        0x0F2E,
        xs,
        xs,
    );
    c.written = sw;
    let nan = c.jcc32(x::CC_P);
    let fb: u32 = if d {
        8u32
    } else {
        4u32
    };
    c.movd_from_x(fb, x::R11, xs);
    c.test_rr(fb, x::R11, x::R11);
    let neg = c.jcc32(x::CC_S);
    c.alu_ri(x::SUB, sz, rd, 1);
    let out = c.jmp32();
    c.land(nan, c.len());
    c.alu_rr(x::XOR, 4, rd, rd);
    c.land(neg, c.len());
    c.land(out, c.len());
    c.land(ok, c.len());
}

fn emit_fp_cvt(cr: &mut place::Core, c: &mut x::Code, ins: &m::MInst) bool {
    if ins.sub == m::CVT_SI2F {
        if !is_fp(ins.dst) || !is_gp(ins.src0) {
            return false;
        }
        let d = ins.sz == 8;
        let src_sz = ins.scale as u32;
        let xd = (ins.dst - m::FP_BASE) as u8;
        let gp = ins.src0 as u8;
        if src_sz >= 4 {
            c.cvtsi2f(d, src_sz, xd, gp);
        } else {
            c.ext(src_sz, 4, true, x::R10, gp);
            c.cvtsi2f(d, 4, xd, x::R10);
        }
        return true;
    }
    if ins.sub == m::CVT_UI2F {
        if !is_fp(ins.dst) || !is_gp(ins.src0) {
            return false;
        }
        let d = ins.sz == 8;
        let src_sz = ins.scale as u32;
        let xd = (ins.dst - m::FP_BASE) as u8;
        let gp = ins.src0 as u8;
        if src_sz < 8 {
            c.ext(src_sz, 4, false, x::R10, gp);
            c.cvtsi2f(d, 8, xd, x::R10);
            return true;
        }
        c.test_rr(8, gp, gp);
        let neg = c.jcc32(x::CC_S);
        c.cvtsi2f(d, 8, xd, gp);
        let done = c.jmp32();
        c.land(neg, c.len());
        c.mov_rr(8, x::R10, gp);
        c.shift_ri(x::SHR, 8, x::R10, 1);
        c.mov_rr(4, x::R11, gp);
        c.alu_ri(x::AND, 4, x::R11, 1);
        c.alu_rr(x::OR, 8, x::R10, x::R11);
        c.cvtsi2f(d, 8, xd, x::R10);
        c.sse_rr(
            if d {
                0xF2u32
            } else {
                0xF3u32
            },
            0x0F58,
            xd,
            xd,
        );
        c.land(done, c.len());
        return true;
    }
    if ins.sub == m::CVT_F2SI {
        if !is_gp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        let d = ins.scale == 8;
        let gp = ins.dst as u8;
        let xs = (ins.src0 - m::FP_BASE) as u8;
        let checked = ins.disp != 0;
        if ins.sz >= 4 {
            let dst_sz = ins.sz as u32;
            c.cvtf2si(d, dst_sz, gp, xs);
            if checked {
                emit_saturate_indefinite(c, d, dst_sz, gp, xs);
            }
            return true;
        }
        c.cvtf2si(d, 8, gp, xs);
        if !checked {
            return true;
        }
        emit_saturate_indefinite(c, d, 8, gp, xs);
        let tb = ins.sz as u32 * 8;
        let lo = (1u64 << (tb - 1) as u64).wrapping_neg();
        let hi = (1u64 << (tb - 1) as u64) - 1;
        c.mov_ri(x::R11, hi);
        c.alu_rr(x::CMP, 8, gp, x::R11);
        c.cmov(x::CC_G, 8, gp, x::R11);
        c.mov_ri(x::R11, lo);
        c.alu_rr(x::CMP, 8, gp, x::R11);
        c.cmov(x::CC_L, 8, gp, x::R11);
        return true;
    }
    if ins.sub == m::CVT_F2UI {
        if !is_gp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        let d = ins.scale == 8;
        let gp = ins.dst as u8;
        let xs = (ins.src0 - m::FP_BASE) as u8;
        let checked = ins.disp != 0;
        if ins.sz < 8 {
            c.cvtf2si(d, 8, gp, xs);
            if !checked {
                return true;
            }
            emit_saturate_indefinite(c, d, 8, gp, xs);
            let hi: u64 = if ins.sz == 1 {
                0xFFu64
            } else if ins.sz == 2 {
                0xFFFFu64
            } else {
                0xFFFFFFFFu64
            };
            c.mov_ri(x::R11, hi);
            c.alu_rr(x::CMP, 8, gp, x::R11);
            c.cmov(x::CC_G, 8, gp, x::R11);
            c.alu_rr(x::XOR, 4, x::R11, x::R11);
            c.alu_rr(x::CMP, 8, gp, x::R11);
            c.cmov(x::CC_L, 8, gp, x::R11);
            return true;
        }
        let two63: u64 = if d {
            0x43E0000000000000u64
        } else {
            0x5F000000u64
        };
        let k = cr.const_sym("__sc_tab.", [two63]);
        let sw = c.written;
        c.rm(
            if d {
                0x66u32
            } else {
                0u32
            },
            0x0F2E,
            false,
            xs,
            x::rip(),
            false,
        );
        c.written = sw;
        reloc_rip(cr, c, x::R_PC32, k, 0);
        let big = c.jcc32(x::CC_AE);
        c.cvtf2si(d, 8, gp, xs);
        if checked {
            c.alu_rr(x::XOR, 4, x::R11, x::R11);
            c.test_rr(8, gp, gp);
            c.cmov(x::CC_S, 8, gp, x::R11);
        }
        let done = c.jmp32();
        c.land(big, c.len());
        let tx = xsimd::SV0;
        c.vmov(tx, xs);
        c.rm(
            if d {
                0xF2u32
            } else {
                0xF3u32
            },
            0x0F5C,
            false,
            tx,
            x::rip(),
            false,
        );
        reloc_rip(cr, c, x::R_PC32, k, 0);
        c.cvtf2si(d, 8, gp, tx);
        if checked {
            c.alu_ri(x::CMP, 8, gp, 1);
            let ok = c.jcc32(x::CC_NO);
            c.mov_ri(gp, 0xFFFFFFFFFFFFFFFFu64);
            let out = c.jmp32();
            c.land(ok, c.len());
            c.btc_ri(gp, 63);
            c.land(out, c.len());
        } else {
            c.btc_ri(gp, 63);
        }
        c.land(done, c.len());
        return true;
    }
    if ins.sub == m::CVT_F32_F64 {
        if !is_fp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        c.sse_rr(0xF3, 0x0F5A, (ins.dst - m::FP_BASE) as u8, (ins.src0 - m::FP_BASE) as u8);
        return true;
    }
    if ins.sub == m::CVT_F64_F32 {
        if !is_fp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        c.sse_rr(0xF2, 0x0F5A, (ins.dst - m::FP_BASE) as u8, (ins.src0 - m::FP_BASE) as u8);
        return true;
    }
    if ins.sub == m::CVT_GP_XMM {
        if !is_fp(ins.dst) || !is_gp(ins.src0) {
            return false;
        }
        c.movd_to_x(ins.sz, (ins.dst - m::FP_BASE) as u8, ins.src0 as u8);
        return true;
    }
    if ins.sub == m::CVT_XMM_GP {
        if !is_gp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        c.movd_from_x(ins.sz, ins.dst as u8, (ins.src0 - m::FP_BASE) as u8);
        return true;
    }
    if ins.sub == m::CVT_VEXTRACT {
        if !is_gp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        let rd = ins.dst as u8;
        let xs = (ins.src0 - m::FP_BASE) as u8;
        let lane = ins.disp as u32 & 0xFF;
        if ins.sz == 1 {
            c.rr(0x66, 0x0F3A14, false, xs, rd, false);
        } else if ins.sz == 2 {
            c.rr(0x66, 0x0FC5, false, rd, xs, false);
        } else if ins.sz == 4 {
            c.rr(0x66, 0x0F3A16, false, xs, rd, false);
        } else {
            c.rr(0x66, 0x0F3A16, true, xs, rd, false);
        }
        c.byte(lane);
        return true;
    }
    if ins.sub == m::CVT_HTOF {
        if !is_fp(ins.dst) || !is_gp(ins.src0) {
            return false;
        }
        let xd = (ins.dst - m::FP_BASE) as u8;
        c.movd_to_x(4, xd, ins.src0 as u8);
        c.vex_rr(0x66, 2, 0x13, false, false, xd, 0, xd);
        return true;
    }
    if ins.sub == m::CVT_FTOH {
        if !is_fp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        let xd = (ins.dst - m::FP_BASE) as u8;
        let xs = (ins.src0 - m::FP_BASE) as u8;
        c.vex_rr(0x66, 3, 0x1D, false, false, xs, 0, xd);
        c.byte(0);
        return true;
    }
    if ins.sub == m::CVT_PMOVMSKB || ins.sub == m::CVT_MOVMSKPS || ins.sub == m::CVT_MOVMSKPD {
        if !is_gp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        let (pfx, opc) = if ins.sub == m::CVT_PMOVMSKB {
            (0x66u32, 0x0FD7u32)
        } else if ins.sub == m::CVT_MOVMSKPS {
            (0u32, 0x0F50u32)
        } else {
            (0x66u32, 0x0F50u32)
        };
        c.rr(pfx, opc, false, ins.dst as u8, (ins.src0 - m::FP_BASE) as u8, false);
        return true;
    }
    if ins.sub == m::CVT_SPLAT_GP {
        if !is_fp(ins.dst) || !is_gp(ins.src0) {
            return false;
        }
        let xd = (ins.dst - m::FP_BASE) as u8;
        let eb = ins.sz;
        c.movd_to_x(
            if eb == 8 {
                8u32
            } else {
                4u32
            },
            xd,
            ins.src0 as u8,
        );
        if eb == 8 {
            c.sse_rr(0x66, 0x0F6C, xd, xd);
            return true;
        }
        if eb == 1 {
            c.sse_rr(0x66, 0x0F60, xd, xd);
        }
        if eb <= 2 {
            c.sse_rr(0xF2, 0x0F70, xd, xd);
            c.byte(0);
        }
        c.sse_rr(0x66, 0x0F70, xd, xd);
        c.byte(0);
        return true;
    }
    if ins.sub == m::CVT_SPLAT_FP {
        if !is_fp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        let xd = (ins.dst - m::FP_BASE) as u8;
        let xs = (ins.src0 - m::FP_BASE) as u8;
        if xd != xs {
            c.vmov(xd, xs);
        }
        if ins.sz == 8 {
            c.sse_rr(0x66, 0x0F14, xd, xd);
        } else {
            c.sse_rr(0, 0x0FC6, xd, xd);
            c.byte(0);
        }
        return true;
    }
    return false;
}

/// Emit physical-register `mf` linearly into `c` (`x64::Code`) and populate `cr` / `out` for `x64gen::finish`.
pub(package) fn emit(
    mf: &m::MirFn,
    cr: &mut place::Core,
    c: &mut x::Code,
    calls: &mut Vector<ob::OCall>,
    jt: &mut Vector<(u32, u32, u32, u32)>,
    cjt: &mut Vector<(u32, u32, u32, u32, u32, u32)>,
    mem_stubs: &mut [u32; 5],
    noret_rels: &mut Vector<u32>,
    cfg: &m::MirCfg,
    out: &mut m::MirOut,
) bool {
    let nblk = mf.blocks.len();
    c.vex = cfg.avx;
    out.uses_ymm = mf.uses_ymm;
    let blk_cap = if cr.blk_at.len() > nblk {
        cr.blk_at.len()
    } else {
        nblk
    };
    cr.blk_at.truncate(0);
    cr.blk_at.reserve(blk_cap);
    for _ in 0..blk_cap {
        cr.blk_at.push(NONE);
    }

    out.called = false;
    out.has_ind_call = false;
    out.warm_fall = false;
    out.stop = NONE;
    out.used_csr = mf.used_csr;
    out.warm_csr = 0;
    out.spill_top = mf.spill_bytes;
    out.frame_bytes = if mf.frame_bytes != 0 {
        mf.frame_bytes
    } else {
        mf.spill_base + mf.spill_bytes
    };
    out.max_slot_align = mf.max_slot_align;

    let mut flags_live = Vector::<bool>::new();
    let mut cf_live = Vector::<bool>::new();
    let mut mir_written: u64 = 0;
    let mut asm_written: u64 = 0;
    let mut warm_written: u64 = 0;
    let mut shrink_cfg_bad = false;
    if cr.shrink {
        let mut first_after: usize = nblk;
        for b in 0..nblk {
            if (mf.blocks[b].flags & m::MBF_AFTER) != 0 {
                first_after = b;
                break;
            }
        }
        if first_after == 0 || first_after >= nblk {
            shrink_cfg_bad = true;
        } else {
            // `x64mir` shrink-wrap requires a monotonic `0..first_after` / `first_after..nblk`
            // partition with NO `after -> warm` edges (`f.leave` pops CSRs and would clobber
            // CSR-held values live across `after -> warm` or `after -> warm -> after`).
            for b in first_after..nblk {
                let bk = mf.blocks[b];
                if (bk.flags & m::MBF_AFTER) == 0 {
                    shrink_cfg_bad = true;
                    break;
                }
                if bk.succ0 != m::NONE_BLK && bk.succ0 as usize < first_after || bk.succ1 != m::NONE_BLK && bk.succ1 as usize < first_after {
                    shrink_cfg_bad = true;
                    break;
                }
            }
            if !shrink_cfg_bad && mf.jtbls.len() > 0 {
                for b in first_after..nblk {
                    let bk = mf.blocks[b];
                    let mut bi = bk.hi as usize;
                    while bi > bk.lo as usize {
                        bi -= 1;
                        let ins = mf.insts[bi];
                        if (ins.fl & m::MIF_DEAD) != 0 {
                            continue;
                        }
                        if ins.op == m::MI_JTBL && ins.imm_idx as usize < mf.jtbls.len() {
                            let jt = mf.jtbls[ins.imm_idx as usize];
                            if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < first_after {
                                shrink_cfg_bad = true;
                            } else {
                                for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
                                    if mf.jt_targets[k as usize] as usize < first_after {
                                        shrink_cfg_bad = true;
                                        break;
                                    }
                                }
                            }
                        }
                        break;
                    }
                    if shrink_cfg_bad {
                        break;
                    }
                }
            }
        }
    }

    for b in 0..nblk {
        let blk = mf.blocks[b];
        if cr.shrink && cr.fat == NONE && (blk.flags & m::MBF_AFTER) != 0 {
            cr.fat = c.len();
            out.warm_csr = if shrink_cfg_bad {
                gra::PHYS_MASK
            } else {
                c.written | warm_written
            };
            if !shrink_cfg_bad && b > 0 {
                let prev = mf.blocks[b - 1];
                let mut fall = true;
                let mut pk = prev.hi as usize;
                while pk > prev.lo as usize {
                    pk -= 1;
                    let pins = mf.insts[pk];
                    if (pins.fl & m::MIF_DEAD) != 0 {
                        continue;
                    }
                    if pins.op == m::MI_RET || pins.op == m::MI_TAILCALL || pins.op == m::MI_TRAP || pins.op == m::MI_JTBL {
                        fall = false;
                    } else if pins.op == m::MI_JMP {
                        fall = pins.disp as usize == b;
                    } else if pins.op == m::MI_CALL && pins.imm_idx as usize < mf.calls.len() && mf.calls[pins.imm_idx as usize].is_noret {
                        fall = false;
                    }
                    break;
                }
                out.warm_fall = fall;
            }
        }
        cr.blk_at[b] = c.len();
        let lo = blk.lo as usize;
        let hi = blk.hi as usize;
        if lo > hi || hi > mf.insts.len() {
            return false;
        }

        // Find last non-dead instruction in block `b` and precompute per-instruction flag & CF liveness.
        let blen = hi - lo;
        flags_live.truncate(0);
        flags_live.resize_default(blen);
        cf_live.truncate(0);
        cf_live.resize_default(blen);
        let mut last_live: usize = hi;
        let mut flive = (blk.flags & m::MBF_FLAGS_OUT) != 0;
        let mut cflive = flive;
        let mut k = hi;
        while k > lo {
            k -= 1;
            let ins = mf.insts[k];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if last_live == hi {
                last_live = k;
            }
            flags_live[k - lo] = flive;
            cf_live[k - lo] = cflive;
            if inst_writes_flags(&ins) {
                flive = false;
                cflive = false;
            }
            if inst_reads_flags(&ins) {
                flive = true;
                if ins.op == m::MI_JCC || ins.op == m::MI_SETCC || ins.op == m::MI_CMOV_RR || ins.op == m::MI_CMOV_RM {
                    let cc = ins.sub;
                    if cc == x::CC_B || cc == x::CC_AE || cc == x::CC_BE || cc == x::CC_A {
                        cflive = true;
                    }
                } else {
                    cflive = true;
                }
            }
        }

        let mut z32_e: u32 = 0;
        let mut setcc_prezeroed: usize = hi;
        for i in lo..hi {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            // Pre-zero the destination of an immediately following zero-extending `MI_SETCC`
            // before a `CMP`/`TEST` that does not read that register: `xorl r32, r32; cmp/test; setcc r8`
            // replaces the dependent `movzbl r8, r32` with a 0-cycle rename-stage zero idiom.
            if ins.op == m::MI_CMP_RR || ins.op == m::MI_CMP_RI || ins.op == m::MI_CMP_RM || ins.op == m::MI_TEST_RR || ins.op == m::MI_TEST_RI || ins.op == m::MI_TEST_RM {
                let mut ni = i + 1;
                while ni < hi && (mf.insts[ni].fl & m::MIF_DEAD) != 0 {
                    ni += 1;
                }
                if ni < hi {
                    let nxt = mf.insts[ni];
                    if nxt.op == m::MI_SETCC && nxt.sz != 0 && is_gp(nxt.dst) && nxt.dst != x::RSP && (cfg.fb >= 16 || nxt.dst != cfg.fb) && (inst_reads_mask(
                        mf,
                        &ins,
                        cfg,
                    ) & rbit(nxt.dst)) == 0 {
                        c.alu_rr(x::XOR, 4, nxt.dst as u8, nxt.dst as u8);
                        setcc_prezeroed = ni;
                    }
                }
            }
            let prev_z32_e = z32_e;
            let wr_z = inst_writes_mask(mf, &ins);
            if wr_z != 0 {
                z32_e &= ~(wr_z as u32 & 0xFFFFu32);
            }
            if inst_produces_z32(mf, &ins, prev_z32_e) {
                z32_e |= 1u32 << ins.dst;
            }
            if ins.line_idx != 0 {
                place::row(&mut cr.rows, c.len(), ins.line_idx);
            }
            if ins.op != m::MI_CALL && ins.op != m::MI_TAILCALL {
                let wm = inst_writes_mask(mf, &ins);
                mir_written |= wm;
                if cr.shrink && cr.fat == NONE {
                    warm_written |= wm | inst_reads_mask(mf, &ins, cfg);
                }
            } else if cr.shrink && cr.fat == NONE {
                if ins.op == m::MI_TAILCALL {
                    warm_written |= inst_reads_mask(mf, &ins, cfg);
                } else {
                    warm_written |= gra::PHYS_MASK;
                }
            }
            let is_last = i == last_live;

            switch ins.op {
                m::MI_NOP => {},
                m::MI_COPY => {
                    if (ins.fl & m::MIF_FP) != 0 {
                        if !is_fp(ins.dst) || !is_fp(ins.src0) {
                            return false;
                        }
                        let xd = (ins.dst - m::FP_BASE) as u8;
                        let xs = (ins.src0 - m::FP_BASE) as u8;
                        if xd != xs {
                            if ins.sz == 64 {
                                c.evex_rr(0x66, 1, 0x6F, true, xd, 0, xs);
                            } else if ins.sz == 32 {
                                c.vex_rr(0, 1, 0x28, false, true, xd, 0, xs);
                            } else {
                                c.vmov(xd, xs);
                            }
                        }
                    } else {
                        if !is_gp(ins.dst) || !is_gp(ins.src0) {
                            cr.err.format_into("MI_COPY gp bad dst={} src0={} sz={}", ins.dst, ins.src0, ins.sz);
                            return false;
                        }
                        if ins.dst != ins.src0 {
                            let sz = if ins.sz <= 4 || ins.dst < 8 && ins.src0 < 8 && (prev_z32_e & 1u32 << ins.src0) != 0 {
                                4u32
                            } else {
                                8u32
                            };
                            c.mov_rr(sz, ins.dst as u8, ins.src0 as u8);
                        }
                    }
                },
                m::MI_MOVI => {
                    if !is_gp(ins.dst) {
                        return false;
                    }
                    let v = imm_of(mf, &ins) as u64;
                    if v == 0 && !flags_live[i - lo] {
                        c.alu_rr(x::XOR, 4, ins.dst as u8, ins.dst as u8);
                    } else {
                        c.mov_ri(ins.dst as u8, v);
                    }
                },
                m::MI_MOVSX => {
                    if !is_gp(ins.dst) || !is_gp(ins.src0) {
                        return false;
                    }
                    if ins.sub == 8 {
                        if ins.dst != ins.src0 {
                            c.mov_rr(8, ins.dst as u8, ins.src0 as u8);
                        }
                    } else {
                        let to = if ins.sz <= 4 {
                            4u32
                        } else {
                            8u32
                        };
                        c.ext(ins.sub, to, true, ins.dst as u8, ins.src0 as u8);
                    }
                },
                m::MI_MOVZX => {
                    if !is_gp(ins.dst) || !is_gp(ins.src0) {
                        return false;
                    }
                    if ins.sub == 8 {
                        if ins.dst != ins.src0 {
                            c.mov_rr(8, ins.dst as u8, ins.src0 as u8);
                        }
                    } else {
                        c.ext(ins.sub, 4, false, ins.dst as u8, ins.src0 as u8);
                    }
                },
                m::MI_MOVSX_M => {
                    if !is_gp(ins.dst) {
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    let from = if ins.sub == 0 {
                        ins.sz as u32
                    } else {
                        ins.sub as u32
                    };
                    if ins.sz <= 4 && from < 4 {
                        c.load_sx32(from, ins.dst as u8, mem);
                    } else {
                        c.load(from, from < 8 && (from != 4 || ins.sz == 8), ins.dst as u8, mem);
                    }
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_MOVZX_M => {
                    if !is_gp(ins.dst) {
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    let from = if ins.sub == 0 {
                        ins.sz as u32
                    } else {
                        ins.sub as u32
                    };
                    c.load(from, false, ins.dst as u8, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_LEA => {
                    if !is_gp(ins.dst) {
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    if ins.sz <= 4 {
                        c.lea32(ins.dst as u8, mem);
                    } else {
                        c.lea(ins.dst as u8, mem);
                    }
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_SYMADDR => {
                    if !is_gp(ins.dst) || ins.disp < 0 || ins.disp as usize >= mf.syms.len() {
                        return false;
                    }
                    if cr.bp == null || cr.pkg == null {
                        return false;
                    }
                    let ms = mf.syms[ins.disp as usize];
                    let dst = ins.dst as u8;
                    if ins.sub == 3 {
                        c.lea(dst, x::rip());
                        reloc_rip(cr, c, x::R_PC32, ms.lir_sym, ms.addend);
                        continue;
                    }
                    let ps = cr.p().syms[cr.b().syms[ms.lir_sym as usize] as usize];
                    let os = cr.osym_of(ms.lir_sym);
                    if ps.kind == SK_TLS {
                        if cfg.win {
                            if dst == x::R10 {
                                return false;
                            }
                            cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
                            let ti = cr.obj().sym("_tls_index");
                            c.rm(0, 0x8B, false, x::R10, x::rip(), false);
                            reloc_rip(cr, c, x::R_PC32, ti, 0);
                            // mov dst, gs:[0x58]
                            c.mark_written(1u64 << dst as u64);
                            c.byte(0x65);
                            c.byte(0x48 | dst >> 3 << 2);
                            c.byte(0x8B);
                            c.byte((dst & 7) << 3 | 4);
                            c.byte(0x25);
                            c.d32(0x58);
                            c.rm(0, 0x8B, true, dst, x::ix(dst, x::R10, 3, 0), false);
                            // lea dst, [dst + os@SECREL + addend]
                            c.mark_written(1u64 << dst as u64);
                            c.byte(0x48 | dst >> 3 << 2 | dst >> 3);
                            c.byte(0x8D);
                            c.byte(0x80 | (dst & 7) << 3 | dst & 7);
                            if (dst & 7) == 4 {
                                c.byte(0x24);
                            }
                            let at = c.len();
                            c.d32(0);
                            cr.rels.push(place::CRel { at: at, kind: x::R_SECREL, sym: os, addend: ms.addend });
                        } else if !cr.p().pic && !ps.ext {
                            cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
                            // mov dst, fs:[0]
                            c.mark_written(1u64 << dst as u64);
                            c.byte(0x64);
                            c.byte(0x48 | dst >> 3 << 2);
                            c.byte(0x8B);
                            c.byte((dst & 7) << 3 | 4);
                            c.byte(0x25);
                            c.d32(0);
                            // lea dst, [dst + os@TPOFF32 + addend]
                            c.mark_written(1u64 << dst as u64);
                            c.byte(0x48 | dst >> 3 << 2 | dst >> 3);
                            c.byte(0x8D);
                            c.byte(0x80 | (dst & 7) << 3 | dst & 7);
                            if (dst & 7) == 4 {
                                c.byte(0x24);
                            }
                            let at = c.len();
                            c.d32(0);
                            cr.rels.push(place::CRel { at: at, kind: x::R_TPOFF32, sym: os, addend: ms.addend });
                        } else {
                            return false;
                        }
                        continue;
                    }
                    let use_got = (ins.fl & m::MIF_GOT) != 0 || ms.is_got || ps.ext || cr.p().pic && ps.linkage == SL_GLOBAL;
                    if use_got && cfg.win && ps.ext {
                        let rp = refptr(cr, os);
                        c.rm(0, 0x8B, true, dst, x::rip(), false);
                        reloc_rip(cr, c, x::R_PC32, rp, 0);
                        if ms.addend != 0 {
                            c.lea(dst, x::at(dst, ms.addend));
                        }
                    } else if use_got {
                        c.rm(0, 0x8B, true, dst, x::rip(), false);
                        reloc_rip(cr, c, x::R_REX_GOTPCRELX, os, 0);
                        if ms.addend != 0 {
                            c.lea(dst, x::at(dst, ms.addend));
                        }
                    } else {
                        c.lea(dst, x::rip());
                        reloc_rip(cr, c, x::R_PC32, os, ms.addend);
                    }
                },
                m::MI_LOAD => {
                    if !is_gp(ins.dst) {
                        return false;
                    }
                    if ins.base == m::MEM_RIP && ins.disp >= 0 && ins.disp as usize < mf.syms.len() && cr.bp != null && cr.pkg != null {
                        let ms = mf.syms[ins.disp as usize];
                        let ps = cr.p().syms[cr.b().syms[ms.lir_sym as usize] as usize];
                        if ps.kind == SK_TLS && !cfg.win && !cr.p().pic && !ps.ext {
                            let os = cr.osym_of(ms.lir_sym);
                            cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
                            let dst = ins.dst as u8;
                            c.mark_written(1u64 << dst as u64);
                            c.byte(0x64); // fs:
                            if ins.sz == 1 || ins.sz == 2 {
                                if dst >= 8 {
                                    c.byte(0x44);
                                }
                                c.byte(0x0F);
                                c.byte(
                                    if ins.sz == 1 {
                                        0xB6u8
                                    } else {
                                        0xB7u8
                                    },
                                );
                            } else {
                                let rex: u8 = if ins.sz == 8 {
                                    8u8
                                } else {
                                    0u8
                                } | dst >> 3 << 2;
                                if rex != 0 {
                                    c.byte(0x40 | rex);
                                }
                                c.byte(0x8B);
                            }
                            c.byte((dst & 7) << 3 | 4);
                            c.byte(0x25);
                            let at = c.len();
                            c.d32(0);
                            cr.rels.push(place::CRel { at: at, kind: x::R_TPOFF32, sym: os, addend: ms.addend });
                            continue;
                        }
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        cr.err.format_into("MI_LOAD resolve_mem base={} idx={} disp={}", ins.base, ins.idx, ins.disp);
                        return false;
                    }
                    c.load(ins.sz, false, ins.dst as u8, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_STORE => {
                    if !is_gp(ins.src0) {
                        cr.err.format_into("MI_STORE bad src0={}", ins.src0);
                        return false;
                    }
                    if ins.base == m::MEM_RIP && ins.disp >= 0 && ins.disp as usize < mf.syms.len() && cr.bp != null && cr.pkg != null {
                        let ms = mf.syms[ins.disp as usize];
                        let ps = cr.p().syms[cr.b().syms[ms.lir_sym as usize] as usize];
                        if ps.kind == SK_TLS && !cfg.win && !cr.p().pic && !ps.ext {
                            let os = cr.osym_of(ms.lir_sym);
                            cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
                            let src = ins.src0 as u8;
                            c.byte(0x64); // fs:
                            if ins.sz == 2 {
                                c.byte(0x66);
                            }
                            let rex: u8 = if ins.sz == 8 {
                                8u8
                            } else {
                                0u8
                            } | src >> 3 << 2;
                            if rex != 0 || ins.sz == 1 && src >= 4 {
                                c.byte(0x40 | rex);
                            }
                            c.byte(
                                if ins.sz == 1 {
                                    0x88u8
                                } else {
                                    0x89u8
                                },
                            );
                            c.byte((src & 7) << 3 | 4);
                            c.byte(0x25);
                            let at = c.len();
                            c.d32(0);
                            cr.rels.push(place::CRel { at: at, kind: x::R_TPOFF32, sym: os, addend: ms.addend });
                            continue;
                        }
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    c.store(ins.sz, ins.src0 as u8, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_RMW_MR => {
                    if !is_gp(ins.src0) {
                        cr.err.format_into("MI_RMW_MR bad src0={}", ins.src0);
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        cr.err.format_into("MI_RMW_MR resolve_mem base={} idx={} disp={}", ins.base, ins.idx, ins.disp);
                        return false;
                    }
                    c.alu_mr(ins.sub, ins.sz, mem, ins.src0 as u8);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_RMW_MI => {
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        cr.err.format_into("MI_RMW_MI resolve_mem base={} idx={} disp={}", ins.base, ins.idx, ins.disp);
                        return false;
                    }
                    let imm = imm_of(mf, &ins) as i32;
                    c.alu_mi(ins.sub, ins.sz, mem, imm);
                    if rel.has {
                        let isz: u32 = if ins.sz == 1 || imm >= -128 && imm < 128 {
                            1u32
                        } else if ins.sz == 2 {
                            2u32
                        } else {
                            4u32
                        };
                        cr.rels.push(
                            place::CRel {
                                at: c.len() - 4 - isz,
                                kind: rel.kind,
                                sym: rel.sym,
                                addend: rel.addend - (4 + isz) as i32,
                            },
                        );
                    }
                },
                m::MI_STOREI => {
                    let imm = imm_of(mf, &ins) as i32;
                    if ins.base == m::MEM_RIP && ins.disp >= 0 && ins.disp as usize < mf.syms.len() && cr.bp != null && cr.pkg != null {
                        let ms = mf.syms[ins.disp as usize];
                        let ps = cr.p().syms[cr.b().syms[ms.lir_sym as usize] as usize];
                        if ps.kind == SK_TLS && !cfg.win && !cr.p().pic && !ps.ext {
                            let os = cr.osym_of(ms.lir_sym);
                            cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
                            c.byte(0x64); // fs:
                            if ins.sz == 2 {
                                c.byte(0x66);
                            } else if ins.sz == 8 {
                                c.byte(0x48);
                            }
                            c.byte(
                                if ins.sz == 1 {
                                    0xC6u8
                                } else {
                                    0xC7u8
                                },
                            );
                            c.byte(0x04); // ModRM /0 + SIB
                            c.byte(0x25); // SIB disp32
                            let at = c.len();
                            c.d32(0);
                            if ins.sz == 1 {
                                c.byte(imm as u8);
                            } else if ins.sz == 2 {
                                c.byte(imm as u8);
                                c.byte((imm >> 8) as u8);
                            } else {
                                c.d32(imm as u32);
                            }
                            cr.rels.push(place::CRel { at: at, kind: x::R_TPOFF32, sym: os, addend: ms.addend });
                            continue;
                        }
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    c.store_i(ins.sz, imm, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_ALU_RR => {
                    if !is_gp(ins.dst) || !is_gp(ins.src1) {
                        cr.err.format_into("MI_ALU_RR bad dst={} src1={}", ins.dst, ins.src1);
                        return false;
                    }
                    c.alu_rr(ins.sub, ins.sz, ins.dst as u8, ins.src1 as u8);
                },
                m::MI_ALU_RI => {
                    if !is_gp(ins.dst) {
                        cr.err.format_into("MI_ALU_RI bad dst={}", ins.dst);
                        return false;
                    }
                    let imm = imm_of(mf, &ins) as i32;
                    if !cf_live[i - lo] && (ins.sz == 4 || ins.sz == 8) && (ins.sub == x::ADD as u8 || ins.sub == x::SUB as u8) && (imm == 1 || imm == -1) {
                        c.inc_dec_r(ins.sz, ins.sub == x::SUB as u8 == (imm == 1), ins.dst as u8);
                    } else {
                        c.alu_ri(ins.sub, ins.sz, ins.dst as u8, imm);
                    }
                },
                m::MI_ALU_RM => {
                    if !is_gp(ins.dst) {
                        cr.err.format_into("MI_ALU_RM bad dst={}", ins.dst);
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    c.alu_rm(ins.sub, ins.sz, ins.dst as u8, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_CMP_RR => {
                    if !is_gp(ins.src0) || !is_gp(ins.src1) {
                        return false;
                    }
                    c.alu_rr(x::CMP, ins.sz, ins.src0 as u8, ins.src1 as u8);
                },
                m::MI_CMP_RI => {
                    if !is_gp(ins.src0) {
                        return false;
                    }
                    let imm = imm_of(mf, &ins) as i32;
                    if imm == 0 {
                        c.test_rr(ins.sz, ins.src0 as u8, ins.src0 as u8);
                    } else {
                        c.alu_ri(x::CMP, ins.sz, ins.src0 as u8, imm);
                    }
                },
                m::MI_CMP_RM => {
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    if ins.src0 == m::NO_REG {
                        let imm = imm_of(mf, &ins) as i32;
                        c.alu_mi(x::CMP, ins.sz, mem, imm);
                    } else if is_gp(ins.src0) {
                        c.alu_rm(x::CMP, ins.sz, ins.src0 as u8, mem);
                    } else {
                        return false;
                    }
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_TEST_RR => {
                    if !is_gp(ins.src0) || !is_gp(ins.src1) {
                        return false;
                    }
                    c.test_rr(ins.sz, ins.src0 as u8, ins.src1 as u8);
                },
                m::MI_BT_RR => {
                    if !is_gp(ins.src0) || !is_gp(ins.src1) {
                        return false;
                    }
                    c.bt_rr(ins.sz, ins.src0 as u8, ins.src1 as u8);
                },
                m::MI_BT_RI => {
                    if !is_gp(ins.src0) {
                        return false;
                    }
                    let k = imm_of(mf, &ins) as u32 & ins.sz as u32 * 8 - 1;
                    c.bt_ri(ins.sz, ins.src0 as u8, k);
                },
                m::MI_TEST_RI => {
                    if !is_gp(ins.src0) {
                        return false;
                    }
                    let imm = imm_of(mf, &ins) as u32;
                    if ins.sz == 2 {
                        let r = ins.src0 as u8;
                        c.byte(0x66);
                        if r == x::RAX {
                            c.byte(0xA9);
                        } else {
                            let sw = c.written;
                            c.rr(0, 0xF7, false, 0, r, false);
                            c.written = sw;
                        }
                        c.byte(imm);
                        c.byte(imm >> 8);
                    } else {
                        c.test_ri(ins.sz, ins.src0 as u8, imm);
                    }
                },
                m::MI_TEST_RM => {
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    if ins.src0 == m::NO_REG {
                        let imm = imm_of(mf, &ins) as u32;
                        c.test_mi(ins.sz, mem, imm);
                    } else if is_gp(ins.src0) {
                        let sz = ins.sz as u32;
                        let sw = c.written;
                        if sz == 2 {
                            c.byte(0x66);
                        }
                        c.rm(
                            0,
                            if sz == 1 {
                                0x84u32
                            } else {
                                0x85u32
                            },
                            sz == 8,
                            ins.src0 as u8,
                            mem,
                            sz == 1,
                        );
                        c.written = sw;
                    } else {
                        return false;
                    }
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_UNARY => {
                    if !is_gp(ins.dst) {
                        cr.err.format_into("MI_UNARY bad dst={}", ins.dst);
                        return false;
                    }
                    c.unary(ins.sub, ins.sz, ins.dst as u8);
                },
                m::MI_SHIFT_RI => {
                    if !is_gp(ins.dst) {
                        cr.err.format_into("MI_SHIFT_RI bad dst={}", ins.dst);
                        return false;
                    }
                    let mask = if ins.sz == 8 {
                        63u32
                    } else {
                        31u32
                    };
                    let amt = imm_of(mf, &ins) as u32 & mask;
                    c.shift_ri(ins.sub, ins.sz, ins.dst as u8, amt);
                },
                m::MI_SHIFT_CL => {
                    if !is_gp(ins.dst) {
                        cr.err.format_into(
                            "MI_SHIFT_CL bad dst={} src0={} sub={} sz={}",
                            ins.dst,
                            ins.src0,
                            ins.sub,
                            ins.sz,
                        );
                        return false;
                    }
                    c.shift_cl(ins.sub, ins.sz, ins.dst as u8);
                },
                m::MI_IMUL_RR => {
                    if !is_gp(ins.dst) || !is_gp(ins.src1) {
                        return false;
                    }
                    let sz = if ins.sz == 1 {
                        4u32
                    } else {
                        ins.sz as u32
                    };
                    c.imul_rr(sz, ins.dst as u8, ins.src1 as u8);
                },
                m::MI_IMUL_RM => {
                    if !is_gp(ins.dst) {
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    let sz = if ins.sz == 1 {
                        4u32
                    } else {
                        ins.sz as u32
                    };
                    c.imul_rm(sz, ins.dst as u8, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_IMUL_RRI => {
                    if !is_gp(ins.dst) || !is_gp(ins.src0) {
                        return false;
                    }
                    let imm = imm_of(mf, &ins) as i32;
                    let sz = if ins.sz <= 4 {
                        4u32
                    } else {
                        8u32
                    };
                    c.imul_ri(sz, ins.dst as u8, ins.src0 as u8, imm);
                },
                m::MI_IDIV => {
                    let is_mul = ins.sub == m::DIV_UMUL || ins.sub == m::DIV_SMUL;
                    let sz = if ins.sz <= 4 {
                        4u32
                    } else {
                        8u32
                    };
                    if is_mul && ins.src0 == m::NO_REG && ins.base != m::NO_REG {
                        let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                        if !ok {
                            return false;
                        }
                        c.unary_m(
                            if ins.sub == m::DIV_UMUL {
                                x::MUL
                            } else {
                                x::IMUL1
                            },
                            sz,
                            mem,
                        );
                        if rel.has {
                            reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                        }
                    } else {
                        if !is_gp(ins.src0) || !is_mul && ins.src0 == x::RDX as u32 {
                            return false;
                        }
                        if ins.sub == m::DIV_UMUL {
                            c.unary(x::MUL, sz, ins.src0 as u8);
                        } else if ins.sub == m::DIV_SMUL {
                            c.unary(x::IMUL1, sz, ins.src0 as u8);
                        } else if ins.sub == m::DIV_UDIV || ins.sub == m::DIV_UREM {
                            c.alu_rr(x::XOR, 4, x::RDX, x::RDX);
                            c.unary(x::DIV, sz, ins.src0 as u8);
                        } else {
                            c.cqo(sz);
                            c.unary(x::IDIV, sz, ins.src0 as u8);
                        }
                    }
                    if is_gp(ins.dst) {
                        let res_reg = if ins.sub == m::DIV_UDIV || ins.sub == m::DIV_SDIV || ins.sub == m::DIV_UMUL || ins.sub == m::DIV_SMUL {
                            x::RAX
                        } else {
                            x::RDX
                        };
                        if ins.dst as u8 != res_reg {
                            c.mov_rr(sz, ins.dst as u8, res_reg);
                        }
                    }
                },
                m::MI_BIT => {
                    if !emit_bit_op(c, &ins, cfg) {
                        cr.err.format_into("MI_BIT bad sub={} dst={} src0={} sz={}", ins.sub, ins.dst, ins.src0, ins.sz);
                        return false;
                    }
                },
                m::MI_SHX => {
                    if !is_gp(ins.dst) || !is_gp(ins.src0) || !is_gp(ins.src1) {
                        cr.err.format_into("MI_SHX bad sub={} dst={} s0={} s1={}", ins.sub, ins.dst, ins.src0, ins.src1);
                        return false;
                    }
                    let wsz = if ins.sz <= 4 {
                        4u32
                    } else {
                        8u32
                    };
                    if ins.sub == m::SHX_ANDN {
                        c.andn(wsz, ins.dst as u8, ins.src0 as u8, ins.src1 as u8);
                    } else {
                        c.shiftx(ins.sub, wsz, ins.dst as u8, ins.src0 as u8, ins.src1 as u8);
                    }
                },
                m::MI_CMOV_RR => {
                    if !is_gp(ins.dst) || !is_gp(ins.src1) {
                        return false;
                    }
                    let sz = if ins.sz <= 4 {
                        4u32
                    } else {
                        8u32
                    };
                    c.cmov(ins.sub, sz, ins.dst as u8, ins.src1 as u8);
                },
                m::MI_CMOV_RM => {
                    if !is_gp(ins.dst) {
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    let sz = if ins.sz <= 4 {
                        4u32
                    } else {
                        8u32
                    };
                    c.cmov_rm(ins.sub, sz, ins.dst as u8, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_SETCC => {
                    if !is_gp(ins.dst) {
                        return false;
                    }
                    c.setcc(ins.sub, ins.dst as u8);
                    if ins.sz != 0 && i != setcc_prezeroed {
                        c.ext(1, 4, false, ins.dst as u8, ins.dst as u8);
                    }
                },
                m::MI_FP_LOAD => {
                    if !is_fp(ins.dst) {
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    c.vload(ins.sz, (ins.dst - m::FP_BASE) as u8, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_FP_STORE => {
                    if !is_fp(ins.src0) {
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    c.vstore(ins.sz, (ins.src0 - m::FP_BASE) as u8, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_FP_MOVI => {
                    if !is_fp(ins.dst) {
                        return false;
                    }
                    let bits = imm_of(mf, &ins) as u64;
                    let xd = (ins.dst - m::FP_BASE) as u8;
                    if ins.sz == 64 {
                        let base_i = ins.imm_idx as usize;
                        if ins.imm_idx == m::NO_REG || base_i + 8 > mf.imm_pool.len() {
                            return false;
                        }
                        let mut all_z = true;
                        let mut all_1 = true;
                        let mut ws: [u64; 8] = [0; 8];
                        for k in 0..8usize {
                            ws[k] = mf.imm_pool[base_i + k] as u64;
                            all_z = all_z && ws[k] == 0;
                            all_1 = all_1 && ws[k] == ~0u64;
                        }
                        if all_z {
                            c.vex_rr(0, 1, 0x57, false, false, xd, xd, xd);
                        } else if all_1 {
                            c.vones(64, xd);
                        } else {
                            let k = cr.const_sym("__sc_tab.", ws[0..8]);
                            c.vload(64, xd, x::rip());
                            reloc_rip(cr, c, x::R_PC32, k, 0);
                        }
                    } else if ins.sz == 32 {
                        let base_i = ins.imm_idx as usize;
                        if ins.imm_idx == m::NO_REG || base_i + 4 > mf.imm_pool.len() {
                            return false;
                        }
                        let w0 = mf.imm_pool[base_i] as u64;
                        let w1 = mf.imm_pool[base_i + 1] as u64;
                        let w2 = mf.imm_pool[base_i + 2] as u64;
                        let w3 = mf.imm_pool[base_i + 3] as u64;
                        if w0 == 0 && w1 == 0 && w2 == 0 && w3 == 0 {
                            c.vex_rr(0, 1, 0x57, false, false, xd, xd, xd);
                        } else if w0 == ~0u64 && w1 == ~0u64 && w2 == ~0u64 && w3 == ~0u64 {
                            if xd >= 16 {
                                c.vones(32, xd);
                            } else {
                                c.vex_rr(0x66, 1, 0x76, false, true, xd, xd, xd);
                            }
                        } else {
                            let k = cr.const_sym("__sc_tab.", [w0, w1, w2, w3]);
                            c.vload(32, xd, x::rip());
                            reloc_rip(cr, c, x::R_PC32, k, 0);
                        }
                    } else if ins.sz == 16 {
                        let bits2 = if ins.imm_idx != m::NO_REG && ins.imm_idx as usize + 1 < mf.imm_pool.len() {
                            mf.imm_pool[ins.imm_idx as usize + 1] as u64
                        } else {
                            0u64
                        };
                        if bits == 0 && bits2 == 0 {
                            c.sse_rr(0, 0x0F57, xd, xd);
                        } else if bits == ~0u64 && bits2 == ~0u64 {
                            if xd >= 16 {
                                c.vones(16, xd);
                            } else {
                                c.sse_rr(0x66, 0x0F76, xd, xd);
                            }
                        } else {
                            let k = cr.const_sym("__sc_tab.", [bits, bits2]);
                            c.vload(16, xd, x::rip());
                            reloc_rip(cr, c, x::R_PC32, k, 0);
                        }
                    } else if bits == 0 {
                        c.sse_rr(0, 0x0F57, xd, xd);
                    } else {
                        let k = cr.const_sym("__sc_tab.", [bits]);
                        c.vload(ins.sz, xd, x::rip());
                        reloc_rip(cr, c, x::R_PC32, k, 0);
                    }
                },
                m::MI_FP_ALU_RR => {
                    if !is_fp(ins.dst) {
                        return false;
                    }
                    let d = ins.sz == 8;
                    let pfx: u32 = if d {
                        0xF2u32
                    } else {
                        0xF3u32
                    };
                    let xd = (ins.dst - m::FP_BASE) as u8;
                    if ins.sub == m::FP_NEG || ins.sub == m::FP_ABS {
                        if is_fp(ins.src0) && ins.dst != ins.src0 {
                            c.vmov(xd, (ins.src0 - m::FP_BASE) as u8);
                        }
                        let w: u64 = if ins.sub == m::FP_ABS {
                            if d {
                                0x7FFFFFFFFFFFFFFFu64
                            } else {
                                0x7FFFFFFF7FFFFFFFu64
                            }
                        } else if d {
                            0x8000000000000000u64
                        } else {
                            0x8000000080000000u64
                        };
                        let opc: u32 = if ins.sub == m::FP_ABS {
                            0x0F54u32
                        } else {
                            0x0F57u32
                        };
                        let k = cr.const_sym("__sc_tab.", [w, w]);
                        c.rm(0, opc, false, xd, x::rip(), false);
                        reloc_rip(cr, c, x::R_PC32, k, 0);
                    } else if ins.sub == m::FP_ROUND {
                        if is_fp(ins.src0) && ins.dst != ins.src0 {
                            c.vmov(xd, (ins.src0 - m::FP_BASE) as u8);
                        }
                        let sb: u64 = if d {
                            0x8000000000000000u64
                        } else {
                            0x8000000080000000u64
                        };
                        let half: u64 = if d {
                            0x3FDFFFFFFFFFFFFFu64
                        } else {
                            0x3EFFFFFF3EFFFFFFu64
                        };
                        let rpfx: u32 = if d {
                            0x66u32
                        } else {
                            0u32
                        };
                        let tx = xsimd::SV0;
                        let ks = cr.const_sym("__sc_tab.", [sb, sb]);
                        c.vload(16, tx, x::rip());
                        reloc_rip(cr, c, x::R_PC32, ks, 0);
                        c.sse_rr(rpfx, 0x0F54, tx, xd);
                        let kh = cr.const_sym("__sc_tab.", [half, half]);
                        c.rm(rpfx, 0x0F56, false, tx, x::rip(), false);
                        reloc_rip(cr, c, x::R_PC32, kh, 0);
                        c.sse_rr(pfx, 0x0F58, tx, xd);
                        c.sse_rr(
                            0x66,
                            if d {
                                0x0F3A0Bu32
                            } else {
                                0x0F3A0Au32
                            },
                            xd,
                            tx,
                        );
                        c.byte(11);
                    } else if ins.sub == m::FP_SQRT {
                        if !is_fp(ins.src0) {
                            return false;
                        }
                        c.sse_rr(pfx, 0x0F51, xd, (ins.src0 - m::FP_BASE) as u8);
                    } else if ins.sub == m::FP_PINSR {
                        if !is_gp(ins.src1) {
                            return false;
                        }
                        let rs = ins.src1 as u8;
                        let lane = ins.disp as u32 & 0xFF;
                        if ins.sz == 1 {
                            c.rr(0x66, 0x0F3A20, false, xd, rs, false);
                        } else if ins.sz == 2 {
                            c.rr(0x66, 0x0FC4, false, xd, rs, false);
                        } else if ins.sz == 4 {
                            c.rr(0x66, 0x0F3A22, false, xd, rs, false);
                        } else {
                            c.rr(0x66, 0x0F3A22, true, xd, rs, false);
                        }
                        c.byte(lane);
                    } else if ins.sub == m::FP_PSHUFD || ins.sub == m::FP_PSHUFLW {
                        if !is_fp(ins.src0) {
                            return false;
                        }
                        let spfx: u32 = if ins.sub == m::FP_PSHUFD {
                            0x66u32
                        } else {
                            0xF2u32
                        };
                        c.sse_rr(spfx, 0x0F70, xd, (ins.src0 - m::FP_BASE) as u8);
                        c.byte(ins.disp as u32 & 0xFF);
                    } else if ins.sub >= m::FP_PSLLW_I && ins.sub <= m::FP_PSRLQ_I || ins.sub == m::FP_PSRLDQ_I {
                        let (opc, digit): (u32, u8) = switch ins.sub {
                            m::FP_PSLLW_I => (0x0F71u32, 6u8),
                            m::FP_PSRLW_I => (0x0F71u32, 2u8),
                            m::FP_PSRAW_I => (0x0F71u32, 4u8),
                            m::FP_PSLLD_I => (0x0F72u32, 6u8),
                            m::FP_PSRLD_I => (0x0F72u32, 2u8),
                            m::FP_PSRAD_I => (0x0F72u32, 4u8),
                            m::FP_PSLLQ_I => (0x0F73u32, 6u8),
                            m::FP_PSRLDQ_I => (0x0F73u32, 3u8),
                            _ => (0x0F73u32, 2u8),
                        };
                        c.sse_rr(0x66, opc, digit, xd);
                        c.byte(ins.disp as u32 & 0xFF);
                    } else if ins.sub >= m::FP_PCMPEQB && ins.sub <= m::FP_PACKSSWB || ins.sub == m::FP_PUNPCKLQDQ {
                        if !is_fp(ins.src1) {
                            return false;
                        }
                        let opc: u32 = switch ins.sub {
                            m::FP_PCMPEQB => 0x0F74u32,
                            m::FP_PMINUB => 0x0FDAu32,
                            m::FP_PAND => 0x0FDBu32,
                            m::FP_POR => 0x0FEBu32,
                            m::FP_PXOR => 0x0FEFu32,
                            m::FP_PANDN => 0x0FDFu32,
                            m::FP_PADDB => 0x0FFCu32,
                            m::FP_PADDW => 0x0FFDu32,
                            m::FP_PADDD => 0x0FFEu32,
                            m::FP_PADDQ => 0x0FD4u32,
                            m::FP_PSUBB => 0x0FF8u32,
                            m::FP_PSUBW => 0x0FF9u32,
                            m::FP_PSUBD => 0x0FFAu32,
                            m::FP_PSUBQ => 0x0FFBu32,
                            m::FP_PCMPEQW => 0x0F75u32,
                            m::FP_PCMPEQD => 0x0F76u32,
                            m::FP_PCMPGTB => 0x0F64u32,
                            m::FP_PCMPGTW => 0x0F65u32,
                            m::FP_PCMPGTD => 0x0F66u32,
                            m::FP_PMAXUB => 0x0FDEu32,
                            m::FP_PMINSW => 0x0FEAu32,
                            m::FP_PMAXSW => 0x0FEEu32,
                            m::FP_PUNPCKLQDQ => 0x0F6Cu32,
                            _ => 0x0F63u32,
                        };
                        c.sse_rr(0x66, opc, xd, (ins.src1 - m::FP_BASE) as u8);
                    } else {
                        if !is_fp(ins.src1) {
                            return false;
                        }
                        let opc: u32 = switch ins.sub {
                            m::FP_ADD => 0x0F58u32,
                            m::FP_SUB => 0x0F5Cu32,
                            m::FP_MUL => 0x0F59u32,
                            m::FP_DIV => 0x0F5Eu32,
                            _ => {
                                return false;
                            },
                        };
                        c.sse_rr(pfx, opc, xd, (ins.src1 - m::FP_BASE) as u8);
                    }
                },
                m::MI_FP_ALU_RM => {
                    if !is_fp(ins.dst) {
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    let d = ins.sz == 8;
                    let pfx: u32 = if d {
                        0xF2u32
                    } else {
                        0xF3u32
                    };
                    let xd = (ins.dst - m::FP_BASE) as u8;
                    if ins.sub == m::FP_SQRT {
                        let sw = c.written;
                        c.rm(pfx, 0x0F51, false, xd, mem, false);
                        c.written = sw | 1u64 << 16 + xd as u64;
                    } else if ins.sub == m::FP_PCMPEQB || ins.sub == m::FP_PMINUB {
                        let sw = c.written;
                        let opc: u32 = if ins.sub == m::FP_PCMPEQB {
                            0x0F74u32
                        } else {
                            0x0FDAu32
                        };
                        c.rm(0x66, opc, false, xd, mem, false);
                        c.written = sw | 1u64 << 16 + xd as u64;
                    } else {
                        let opc: u32 = switch ins.sub {
                            m::FP_ADD => 0x0F58u32,
                            m::FP_SUB => 0x0F5Cu32,
                            m::FP_MUL => 0x0F59u32,
                            m::FP_DIV => 0x0F5Eu32,
                            _ => {
                                return false;
                            },
                        };
                        c.rm(pfx, opc, false, xd, mem, false);
                    }
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_FP_CMP_RR => {
                    if !is_fp(ins.src0) || !is_fp(ins.src1) {
                        return false;
                    }
                    let pfx: u32 = if ins.sz == 8 {
                        0x66u32
                    } else {
                        0u32
                    };
                    c.sse_rr(pfx, 0x0F2E, (ins.src0 - m::FP_BASE) as u8, (ins.src1 - m::FP_BASE) as u8);
                },
                m::MI_FP_CMP_RM => {
                    if !is_fp(ins.src0) {
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    let pfx: u32 = if ins.sz == 8 {
                        0x66u32
                    } else {
                        0u32
                    };
                    let sw = c.written;
                    c.rm(pfx, 0x0F2E, false, (ins.src0 - m::FP_BASE) as u8, mem, false);
                    c.written = sw;
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_FP_CVT => {
                    if !emit_fp_cvt(cr, c, &ins) {
                        return false;
                    }
                },
                m::MI_CALL => {
                    if ins.imm_idx as usize >= mf.calls.len() {
                        return false;
                    }
                    let mc = mf.calls[ins.imm_idx as usize];
                    let mut tgt_reg: u8 = x::R11;
                    if mc.is_indirect {
                        if !is_gp(ins.src0) {
                            return false;
                        }
                        tgt_reg = ins.src0 as u8;
                        if mc.has_al && tgt_reg == x::RAX {
                            c.mov_rr(8, x::R11, x::RAX);
                            tgt_reg = x::R11;
                        }
                    }
                    if mc.has_al {
                        if mc.al_count == 0 {
                            c.alu_rr(x::XOR, 4, x::RAX, x::RAX);
                        } else {
                            c.mov_ri(x::RAX, mc.al_count);
                        }
                    }
                    if mf.uses_ymm && (ins.fl & m::MIF_YMM_CALL) == 0 {
                        c.vzeroupper();
                    }
                    if mc.ext_kind == 18 {
                        let os = cr.osym_of(mc.sym);
                        cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
                        c.byte(0x66);
                        c.lea(x::RDI, x::rip());
                        reloc_rip(cr, c, x::R_TLSGD, os, 0);
                        c.byte(0x66);
                        c.byte(0x66);
                        c.byte(0x48);
                        let at = c.call32();
                        c.set_last_call(mc.arg_mask, mc.clob_mask);
                        let g = cr.obj().sym("__tls_get_addr");
                        cr.rels.push(place::CRel { at: at, kind: x::R_PLT32, sym: g, addend: -4 });
                        out.called = true;
                        continue;
                    }
                    if mc.is_indirect {
                        out.has_ind_call = true;
                        c.call_r(tgt_reg);
                        c.set_last_call(mc.arg_mask, mc.clob_mask);
                    } else {
                        let (ok, os) = resolve_call_sym(cr, cfg, &mc, mem_stubs);
                        if !ok {
                            return false;
                        }
                        let no_plt = mc.ext_kind == 0 && !cfg.win && cr.bp != null && cr.pkg != null && cr.p().no_plt && cr.p().syms[cr.b().syms[mc.sym as usize] as usize].ext;
                        if no_plt {
                            out.has_ind_call = true;
                            c.rm(0, 0xFF, false, 2, x::rip(), false);
                            reloc_rip(cr, c, x::R_GOTPCRELX, os, 0);
                        } else {
                            let at = c.call32();
                            c.set_last_call(mc.arg_mask, mc.clob_mask);
                            let rkind = if mc.ext_kind == 4 || mc.ext_kind == 17 || mc.ext_kind == 28 {
                                x::R_PC32
                            } else {
                                x::R_PLT32
                            };
                            cr.rels.push(place::CRel { at: at, kind: rkind, sym: os, addend: -4 });
                            if mc.is_noret {
                                noret_rels.push(cr.rels.len() as u32 - 1);
                            }
                        }
                        let ef: u64 = if mf.blocks.len() > 0 && mf.blocks[0].freq > 0 {
                            mf.blocks[0].freq
                        } else {
                            1024u64
                        };
                        let cw: u64 = (blk.freq as u64 * ob::CALL_UNIT as u64 + ef / 2) / ef;
                        if cw != 0 {
                            calls.push(ob::OCall { from: 0, to: os, w: cw.min(0xFFFFFFFFu64) as u32 });
                        }
                    }
                    out.called = true;
                    if mc.is_noret {
                        out.stop = c.len();
                    }
                },
                m::MI_JMP => {
                    let tgt = ins.disp as u32;
                    if tgt as usize >= nblk {
                        return false;
                    }
                    if !(is_last && tgt == b as u32 + 1) {
                        let at = c.jmp32();
                        cr.fix.push(at as u64 << 32 | tgt as u64);
                    }
                },
                m::MI_JCC => {
                    let tgt = ins.disp as u32;
                    if tgt as usize >= nblk {
                        return false;
                    }
                    if !(is_last && tgt == b as u32 + 1) {
                        let at = c.jcc32(ins.sub);
                        cr.fix.push(at as u64 << 32 | tgt as u64);
                    }
                },
                m::MI_JTBL => {
                    if !is_gp(ins.src0) || ins.imm_idx as usize >= mf.jtbls.len() {
                        return false;
                    }
                    let jtbl = mf.jtbls[ins.imm_idx as usize];
                    let span = jtbl.tgt_len;
                    if span == 0 || (jtbl.tgt_lo + span) as usize > mf.jt_targets.len() {
                        return false;
                    }
                    let src = ins.src0 as u8;
                    let sz = if ins.sz <= 4 {
                        4u32
                    } else {
                        8u32
                    };
                    if jtbl.def_blk != m::NONE_BLK {
                        if jtbl.def_blk as usize >= nblk {
                            return false;
                        }
                        c.alu_ri(x::CMP, sz, src, span as i32);
                        let at = c.jcc32(x::CC_AE);
                        cr.fix.push(at as u64 << 32 | jtbl.def_blk as u64);
                    }
                    c.mov_rr(4, x::R10, src);
                    if span >= 16 && span <= 256 {
                        let mut zs = Vector::<u8>::new();
                        zs.resize_default(span as usize);
                        let tk = cr.rodata_sym("__sc_tab.", &zs, 0);
                        let ro_off = cr.obj().syms[tk as usize].off as u32;
                        c.lea(x::R11, x::rip());
                        let rel_idx = cr.rels.len() as u32;
                        reloc_rip(cr, c, x::R_PC32, tk, 0);
                        let from = c.len();
                        // movzx r10d, byte ptr [r11 + r10] (upgraded in place by `finish_in` if needed)
                        c.byte(0x47);
                        c.byte(0x0F);
                        c.byte(0xB6);
                        c.byte(0x14);
                        c.byte(0x13);
                        c.lea(x::R11, x::rip());
                        let lea_disp_at = c.len() - 4;
                        c.alu_rr(x::ADD, 8, x::R10, x::R11);
                        c.byte(0x41);
                        c.byte(0xFF);
                        c.byte(0xE2);
                        let jt_start = jt.len() as u32;
                        cjt.push((jt_start, span, ro_off, from, lea_disp_at, rel_idx));
                        for q in 0..span {
                            let tgt = mf.jt_targets[(jtbl.tgt_lo + q) as usize];
                            if tgt as usize >= nblk {
                                return false;
                            }
                            jt.push((NONE, 0, from, tgt));
                        }
                    } else {
                        let mut zs = Vector::<u8>::new();
                        zs.resize_default(4 * span as usize);
                        let tk = cr.rodata_sym("__sc_tab.", &zs, 2);
                        let tat = cr.obj().syms[tk as usize].off as u32;
                        c.lea(x::R11, x::rip());
                        reloc_rip(cr, c, x::R_PC32, tk, 0);
                        let from = c.len();
                        c.rm(0, 0x63, true, x::R10, x::ix(x::R11, x::R10, 2, 0), false);
                        c.alu_rr(x::ADD, 8, x::R10, x::R11);
                        c.byte(0x41);
                        c.byte(0xFF);
                        c.byte(0xE2);
                        for q in 0..span {
                            let tgt = mf.jt_targets[(jtbl.tgt_lo + q) as usize];
                            if tgt as usize >= nblk {
                                return false;
                            }
                            jt.push((tat + 4 * q, tat, from, tgt));
                        }
                    }
                },
                m::MI_RET => {
                    if !(is_last && b + 1 == nblk) {
                        let at = c.jmp32();
                        cr.epi.push(at);
                    }
                },
                m::MI_TAILCALL => {
                    if ins.imm_idx as usize >= mf.calls.len() {
                        return false;
                    }
                    let mc = mf.calls[ins.imm_idx as usize];
                    let mut tgt_reg: u8 = x::R11;
                    if mc.is_indirect {
                        if !is_gp(ins.src0) {
                            return false;
                        }
                        tgt_reg = ins.src0 as u8;
                        if mc.has_al && tgt_reg == x::RAX {
                            c.mov_rr(8, x::R11, x::RAX);
                            tgt_reg = x::R11;
                        }
                    }
                    if mc.has_al {
                        if mc.al_count == 0 {
                            c.alu_rr(x::XOR, 4, x::RAX, x::RAX);
                        } else {
                            c.mov_ri(x::RAX, mc.al_count);
                        }
                    }
                    let os: u32 = if mc.is_indirect {
                        TAIL_REG | tgt_reg as u32
                    } else {
                        let (ok, sym) = resolve_call_sym(cr, cfg, &mc, mem_stubs);
                        if !ok {
                            return false;
                        }
                        sym
                    };
                    let at = c.jmp32();
                    let ty_flag = if (ins.fl & m::MIF_YMM_CALL) != 0 {
                        1u64 << 63
                    } else {
                        0u64
                    };
                    cr.tails.push(ty_flag | at as u64 << 32 | os as u64);
                },
                m::MI_TRAP => {
                    c.ud2();
                    out.stop = c.len();
                },
                m::MI_FENCE => {
                    c.fence_seqcst(!cfg.win);
                },
                m::MI_FMA => {
                    if !is_fp(ins.dst) || !is_fp(ins.src1) || !is_fp(ins.base) {
                        return false;
                    }
                    c.vfma231(
                        ins.sz == 8,
                        (ins.dst - m::FP_BASE) as u8,
                        (ins.src1 - m::FP_BASE) as u8,
                        (ins.base - m::FP_BASE) as u8,
                    );
                },
                m::MI_SIMD => {
                    if ins.imm_idx as usize >= mf.simds.len() {
                        return false;
                    }
                    let ms = &mf.simds[ins.imm_idx as usize];
                    let mut bad_in: u64 = ms.clob;
                    if (ins.fl & m::MIF_EARLY_CLOB) != 0 && is_phys(ins.dst) {
                        bad_in |= rbit(ins.dst);
                    }
                    if bad_in != 0 {
                        let mut in_m: u64 = 0;
                        if is_phys(ins.src0) {
                            in_m |= rbit(ins.src0);
                        }
                        if is_phys(ins.src1) {
                            in_m |= rbit(ins.src1);
                        }
                        if is_phys(ins.base) {
                            in_m |= rbit(ins.base);
                        }
                        if is_phys(ins.idx) {
                            in_m |= rbit(ins.idx);
                        }
                        if (in_m & bad_in) != 0 {
                            cr.err.format_into(
                                "x64mir MI_SIMD input aliases clobber/early-clob dst (kind={} aux=0x{:x} fl=0x{:x} dst={} s0={} s1={} b={} ix={} clob=0x{:x})",
                                ms.kind,
                                ms.aux,
                                ins.fl,
                                ins.dst,
                                ins.src0,
                                ins.src1,
                                ins.base,
                                ins.idx,
                                ms.clob,
                            );
                            return false;
                        }
                    }
                    if !xsimd::emit_simd(mf, &ins, cr, c, cfg) {
                        return false;
                    }
                },
                m::MI_ASM => {
                    if ins.imm_idx as usize >= mf.asms.len() {
                        return false;
                    }
                    let ma = &mf.asms[ins.imm_idx as usize];
                    let mut renamed = String::new();
                    let tx_ref: str = if ins.sub == 1 && is_fp(ins.dst) && is_fp(ins.src1) {
                        c.mark_written(1u64 << ins.dst as u64);
                        let from: [u32; 2] = [0u32, 1u32];
                        let to: [u32; 2] = [ins.dst - m::FP_BASE, ins.src1 - m::FP_BASE];
                        intrin::vrename(false, &ma.text, from[0..2], to[0..2], (99, 99), &mut renamed);
                        renamed.as_str()
                    } else {
                        ma.text.as_str()
                    };
                    let mut rels = Vector::<asmr::InlRel>::new();
                    let mut err = String::new();
                    if !asmr::Asm::inline_x64(tx_ref, ins.sub != 0 && cfg.avx, &mut c.b, &mut rels, &mut err) {
                        cr.err.format_into("inline assembly: {}", err.as_str());
                        return false;
                    }
                    for rk in 0..rels.len() {
                        let s = cr.obj().sym(&rels[rk].name);
                        cr.rels.push(
                            place::CRel { at: rels[rk].at, kind: rels[rk].kind, sym: s, addend: rels[rk].addend },
                        );
                    }
                    let wm = ma.out_mask | ma.clob_mask;
                    c.mark_written(wm);
                    asm_written |= wm;
                    out.used_csr |= wm;
                    if cr.shrink && cr.fat == NONE {
                        out.warm_csr |= wm;
                    }
                },
                m::MI_CANARY_ST => {
                    if !cfg.win {
                        c.mark_written(1u64 << x::R11 as u64);
                        c.byte(0x64);
                        c.byte(0x48 | (x::R11 as u32 >> 3 & 1) << 2);
                        c.byte(0x8B);
                        c.byte((x::R11 as u32 & 7) << 3 | 4);
                        c.byte(0x25);
                        c.d32(0x28);
                    } else {
                        let os = cr.obj().sym("__stack_chk_guard");
                        let rp = refptr(cr, os);
                        c.rm(0, 0x8B, true, x::R11, x::rip(), false);
                        reloc_rip(cr, c, x::R_PC32, rp, 0);
                        c.load(8, false, x::R11, x::at(x::R11, 0));
                    }
                    c.store(8, x::R11, x::at(x::RSP, ins.disp));
                },
                m::MI_SYS => {
                    let s = ins.sub as u16;
                    if s == SYS_SPIN {
                        c.byte(0xF3);
                        c.byte(0x90);
                    } else if s == SYS_SFENCE {
                        c.byte(0x0F);
                        c.byte(0xAE);
                        c.byte(0xF8);
                    } else if sys_is_prefetch(s) {
                        if !is_gp(ins.src0) {
                            return false;
                        }
                        let ra = ins.src0 as u8;
                        if s == SYS_PREFETCH_W0 && cfg.cpu.vector >= 64 {
                            c.rm(0, 0x0F0D, false, 1, x::at(ra, 0), false);
                        } else {
                            let reg_op = if s == SYS_PREFETCH_RNTA || s == SYS_PREFETCH_WNTA {
                                0u8
                            } else if s == SYS_PREFETCH_R0 || s == SYS_PREFETCH_W0 {
                                1u8
                            } else if s == SYS_PREFETCH_R1 || s == SYS_PREFETCH_W1 {
                                2u8
                            } else {
                                3u8
                            };
                            c.rm(0, 0x0F18, false, reg_op, x::at(ra, 0), false);
                        }
                    } else if s == SYS_CYCLES || s == SYS_XGETBV {
                        c.byte(0x0F);
                        if s == SYS_CYCLES {
                            c.byte(0x31);
                        } else {
                            c.byte(0x01);
                            c.byte(0xD0);
                        }
                        c.mark_written(1u64 << x::RAX as u64 | 1u64 << x::RDX as u64);
                        c.shift_ri(x::SHL, 8, x::RDX, 32);
                        c.alu_rr(x::OR, 8, x::RDX, x::RAX);
                    } else if s == SYS_FPSAVE {
                        if !is_gp(ins.src0) {
                            return false;
                        }
                        let ra = ins.src0 as u8;
                        c.rm(0, 0x0FAE, false, 3, x::at(ra, 0), false);
                        c.rm(0, 0xD9, false, 7, x::at(ra, 4), false);
                    } else if s == SYS_GSLOAD {
                        if !is_gp(ins.dst) || !is_gp(ins.src0) {
                            return false;
                        }
                        c.rm(0x65, 0x8B, true, ins.dst as u8, x::at(ins.src0 as u8, 0), false);
                    } else if s == SYS_GSSTORE {
                        if !is_gp(ins.src0) || !is_gp(ins.src1) {
                            return false;
                        }
                        c.rm(0x65, 0x89, true, ins.src1 as u8, x::at(ins.src0 as u8, 0), false);
                    } else if s == SYS_CPUID {
                        if !is_gp(ins.src0) {
                            return false;
                        }
                        let mut ra = ins.src0 as u8;
                        if ra == x::RBX || ra == x::RAX || ra == x::RCX || ra == x::RDX || ra == x::R11 {
                            c.mov_rr(8, x::R10, ra);
                            ra = x::R10;
                        }
                        c.mov_rr(8, x::R11, x::RBX);
                        c.byte(0x0F);
                        c.byte(0xA2);
                        c.mark_written(
                            1u64 << x::RAX as u64 | 1u64 << x::RBX as u64 | 1u64 << x::RCX as u64 | 1u64 << x::RDX as u64,
                        );
                        c.rm(0, 0x89, false, x::RAX, x::at(ra, 0), false);
                        c.rm(0, 0x89, false, x::RBX, x::at(ra, 4), false);
                        c.rm(0, 0x89, false, x::RCX, x::at(ra, 8), false);
                        c.rm(0, 0x89, false, x::RDX, x::at(ra, 12), false);
                        c.mov_rr(8, x::RBX, x::R11);
                    } else {
                        return false;
                    }
                },
                m::MI_ATOMIC => {
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    let sz = ins.sz as u32;
                    if ins.sub == m::AT_XCHG {
                        if !is_gp(ins.dst) {
                            return false;
                        }
                        c.xchg_m(sz, ins.dst as u8, mem);
                    } else if ins.sub == m::AT_XADD {
                        if !is_gp(ins.dst) {
                            return false;
                        }
                        c.lock_xadd(sz, ins.dst as u8, mem);
                    } else if ins.sub == m::AT_CAS {
                        if !is_gp(ins.src0) {
                            return false;
                        }
                        c.lock_cmpxchg(sz, ins.src0 as u8, mem);
                    } else {
                        if !is_gp(ins.src0) {
                            return false;
                        }
                        let aop = switch ins.sub {
                            m::AT_LOCK_ADD => x::ADD,
                            m::AT_LOCK_SUB => x::SUB,
                            m::AT_LOCK_AND => x::AND,
                            m::AT_LOCK_OR => x::OR,
                            _ => x::XOR,
                        };
                        c.byte(0xF0);
                        c.alu_mr(aop, sz, mem, ins.src0 as u8);
                    }
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_SPILL_ST => {
                    if ins.disp < 0 || ins.disp as usize >= mf.slot_off.len() {
                        return false;
                    }
                    let off = mf.spill_base as i32 + mf.slot_off[ins.disp as usize] as i32;
                    let mem = x::at(x::RSP, off);
                    let sz = if ins.sz == 0 {
                        8u32
                    } else {
                        ins.sz as u32
                    };
                    if (ins.fl & m::MIF_FP) != 0 {
                        if !is_fp(ins.src0) {
                            return false;
                        }
                        c.vstore(sz, (ins.src0 - m::FP_BASE) as u8, mem);
                    } else {
                        if !is_gp(ins.src0) {
                            return false;
                        }
                        c.store(sz, ins.src0 as u8, mem);
                    }
                },
                m::MI_SPILL_LD => {
                    if ins.disp < 0 || ins.disp as usize >= mf.slot_off.len() {
                        return false;
                    }
                    let off = mf.spill_base as i32 + mf.slot_off[ins.disp as usize] as i32;
                    let mem = x::at(x::RSP, off);
                    let sz = if ins.sz == 0 {
                        8u32
                    } else {
                        ins.sz as u32
                    };
                    if (ins.fl & m::MIF_FP) != 0 {
                        if !is_fp(ins.dst) {
                            return false;
                        }
                        c.vload(sz, (ins.dst - m::FP_BASE) as u8, mem);
                    } else {
                        if !is_gp(ins.dst) {
                            return false;
                        }
                        c.load(sz, false, ins.dst as u8, mem);
                    }
                },
                _ => {
                    cr.err.format_into("unknown MI op={}", ins.op);
                    return false;
                },
            }
        }
    }

    if cr.shrink && cr.fat == NONE {
        out.warm_csr = if shrink_cfg_bad {
            gra::PHYS_MASK
        } else {
            c.written | warm_written
        };
    }
    out.used_csr = (c.written | mir_written) & (mf.used_csr | asm_written | if cfg.win {
        0xFFC00000u64
    } else {
        0u64
    });
    return true;
}
