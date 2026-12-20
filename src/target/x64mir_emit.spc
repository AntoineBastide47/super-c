// Post-RA x86-64 MIR edit application, post-RA MIR peepholes, and linear `x64::Code` emitter
// (`target::x64mir_emit`).
import lir::ir as *;
import codegen::obj as ob;
import codegen::place as place;
import codegen::greedy_ra as gra;
import target::x64 as x;
import target::x64mir as m;

const TAIL_REG: u32 = 0xFFFFFF00;

// ---- Physical/virtual register & operand predicates ----

const fn is_vreg(r: u32) bool {
    return r >= m::VREG_BASE && r < m::MEM_SPILL;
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

// True for any explicit register operand (physical 0..31 or virtual 32..MEM_SPILL-1),
// excluding `NO_REG` and memory base sentinels (`MEM_SPILL..MEM_RSP`).
const fn is_reg_op(r: u32) bool {
    return r < m::MEM_SPILL;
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
            if s == 4 || s == 8 || s == 16 {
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

const fn is_tied_op(op: u8, sub: u8) bool {
    return switch op {
        m::MI_ALU_RR | m::MI_ALU_RI | m::MI_ALU_RM | m::MI_UNARY | m::MI_SHIFT_RI | m::MI_SHIFT_CL | m::MI_IMUL_RR | m::MI_IMUL_RM | m::MI_CMOV_RR | m::MI_CMOV_RM => true,
        m::MI_FP_ALU_RR | m::MI_FP_ALU_RM => sub != m::FP_SQRT && sub != m::FP_PSHUFD && sub != m::FP_PSHUFLW,
        m::MI_ATOMIC => sub == m::AT_XCHG || sub == m::AT_XADD,
        _ => false,
    };
}

// ============================================================================
// 1. Apply RA edits & rewrite virtual registers to physical registers
// ============================================================================

fn emit_before_edit(mf: &m::MirFn, ra_res: &gra::RaResult, e: gra::RaEdit, line_idx: u16, out: &mut Vector<m::MInst>) bool {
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
            let mut cp = m::minit(m::MI_COPY, 8);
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
pub(package) fn apply_ra(mf: &mut m::MirFn, ra_res: &gra::RaResult, _cfg: &m::MirCfg) bool {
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

            // Phase 1: before-inst edits (RELOAD, REMAT, COPY) and scan at-inst edits.
            let before_lo = new_insts.len();
            let mut del_copy = false;
            let mut has_fold = false;
            let mut fold_op: u8 = 0;
            let mut fold_slot: u32 = 0;
            for k in e_lo..e_hi {
                let ei = if sorted {
                    k
                } else {
                    (order[k] & 0xFFFFFFFF) as usize
                };
                let e = ra_res.edits[ei];
                if e.kind == gra::EDIT_RELOAD || e.kind == gra::EDIT_REMAT || e.kind == gra::EDIT_COPY {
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
                    if fold_slot as usize >= mf.slot_off.len() {
                        return false;
                    }
                    if !rewrite_fold_mem(&mut ins, fold_op, fold_slot, ra_res) {
                        return false;
                    }
                }

                // Ensure two-address invariant `dst == src0` (preserving EFLAGS via pure copy if needed).
                if is_tied_op(ins.op, ins.sub) && is_phys(ins.dst) && is_phys(ins.src0) && ins.dst != ins.src0 {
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
                            let mut cp = m::minit(m::MI_COPY, 8);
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

const fn can_rewrite_read_reg(ins: &m::MInst, r: u32) bool {
    return switch ins.op {
        m::MI_CMP_RR | m::MI_CMP_RI | m::MI_CMP_RM | m::MI_TEST_RR | m::MI_TEST_RI | m::MI_TEST_RM | m::MI_BT_RR | m::MI_BT_RI | m::MI_FP_CMP_RR | m::MI_FP_CMP_RM | m::MI_STORE | m::MI_FP_STORE | m::MI_LOAD | m::MI_FP_LOAD | m::MI_MOVSX_M | m::MI_MOVZX_M | m::MI_LEA | m::MI_MOVSX | m::MI_MOVZX | m::MI_IMUL_RRI | m::MI_BIT | m::MI_SHX | m::MI_COPY => true,
        m::MI_ALU_RR | m::MI_IMUL_RR | m::MI_CMOV_RR | m::MI_FP_ALU_RR | m::MI_ALU_RM | m::MI_IMUL_RM | m::MI_CMOV_RM | m::MI_FP_ALU_RM => ins.dst != r && ins.src0 != r,
        _ => false,
    };
}

const fn is_retarget_producer(ins: &m::MInst) bool {
    return switch ins.op {
        m::MI_LOAD | m::MI_FP_LOAD | m::MI_SPILL_LD | m::MI_MOVI | m::MI_FP_MOVI | m::MI_LEA | m::MI_MOVSX | m::MI_MOVZX | m::MI_MOVSX_M | m::MI_MOVZX_M | m::MI_IMUL_RRI | m::MI_SHX => true,
        m::MI_SYMADDR => ins.sub == 0,
        _ => false,
    };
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
    if ins.base == m::MEM_RSP || ins.base == m::MEM_SPILL {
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

@always_inline
const fn inst_reads_mask(mf: &m::MirFn, ins: &m::MInst, cfg: &m::MirCfg) u64 {
    let mut rd = rbit(ins.src0) | rbit(ins.src1) | rbit(ins.base) | rbit(ins.idx);
    if ins.op == m::MI_CMOV_RR || ins.op == m::MI_CMOV_RM || ins.op == m::MI_ALU_RM || ins.op == m::MI_IMUL_RM || ins.op == m::MI_UNARY || ins.op == m::MI_SHIFT_RI || ins.op == m::MI_SHIFT_CL || ins.op == m::MI_FP_ALU_RM && ins.sub != m::FP_SQRT {
        rd |= rbit(ins.dst);
    }
    let slow = ins.op == m::MI_SHIFT_CL || ins.op == m::MI_IDIV || ins.op == m::MI_ATOMIC || ins.op == m::MI_CALL || ins.op == m::MI_TAILCALL || ins.op == m::MI_RET || ins.op == m::MI_SPILL_LD || ins.op == m::MI_SPILL_ST || ins.base >= m::MEM_RSP;
    if unlikely(slow) {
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
    } else if ins.op == m::MI_CALL {
        if ins.imm_idx as usize < mf.calls.len() {
            let mc = mf.calls[ins.imm_idx as usize];
            wr |= mc.ret_mask | mc.clob_mask;
            if mc.has_al {
                wr |= rbit(x::RAX);
            }
        } else {
            wr |= 0xFFFFFFFFu64;
        }
    } else if ins.op == m::MI_TAILCALL {
        wr |= 0xFFFFFFFFu64;
    } else if ins.op == m::MI_JTBL {
        wr |= rbit(x::R10) | rbit(x::R11);
    } else if ins.op == m::MI_SYMADDR && ins.sub == 1 {
        wr |= rbit(x::R10);
    }
    return wr;
}

@always_inline
const fn inst_writes_mask(mf: &m::MirFn, ins: &m::MInst) u64 {
    let wr = rbit(ins.dst);
    let slow = ins.op == m::MI_IDIV || ins.op == m::MI_ATOMIC || ins.op == m::MI_CALL || ins.op == m::MI_TAILCALL || ins.op == m::MI_JTBL || ins.op == m::MI_SYMADDR;
    if unlikely(slow) {
        return inst_writes_mask_slow(mf, ins, wr);
    }
    return wr;
}

const fn inst_writes_flags(ins: &m::MInst) bool {
    if (ins.fl & m::MIF_WFLAGS) != 0 {
        return true;
    }
    return switch ins.op {
        m::MI_ALU_RR | m::MI_ALU_RI | m::MI_ALU_RM | m::MI_CMP_RR | m::MI_CMP_RI | m::MI_CMP_RM | m::MI_TEST_RR | m::MI_TEST_RI | m::MI_TEST_RM | m::MI_BT_RR | m::MI_BT_RI | m::MI_SHIFT_RI | m::MI_SHIFT_CL | m::MI_IMUL_RR | m::MI_IMUL_RM | m::MI_IMUL_RRI | m::MI_IDIV | m::MI_FP_CMP_RR | m::MI_FP_CMP_RM | m::MI_CALL | m::MI_TAILCALL | m::MI_JTBL => true,
        m::MI_UNARY => ins.sub == x::NEG as u8,
        m::MI_BIT => ins.sub != m::BIT_BSWAP && ins.sub != m::BIT_RORX,
        m::MI_SHX => ins.sub == m::SHX_ANDN,
        m::MI_ATOMIC => ins.sub != m::AT_XCHG,
        m::MI_FP_CVT => ins.sub == m::CVT_UI2F && ins.scale == 8 || ins.sub == m::CVT_F2UI && ins.sz == 8,
        _ => false,
    };
}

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

const fn is_pure_write(ins: &m::MInst) bool {
    if (ins.fl & m::MIF_VOLATILE) != 0 || !is_phys(ins.dst) {
        return false;
    }
    if (ins.fl & m::MIF_SPILL_FOLDED) != 0 {
        return ins.op != m::MI_SPILL_ST;
    }
    return switch ins.op {
        m::MI_COPY | m::MI_MOVI | m::MI_MOVSX | m::MI_MOVZX | m::MI_LEA | m::MI_SPILL_LD | m::MI_FP_MOVI | m::MI_SETCC | m::MI_CMOV_RR | m::MI_UNARY | m::MI_SHIFT_RI | m::MI_SHIFT_CL | m::MI_IMUL_RR | m::MI_IMUL_RRI | m::MI_ALU_RR | m::MI_ALU_RI | m::MI_BIT | m::MI_SHX | m::MI_FP_ALU_RR | m::MI_FP_CVT => true,
        m::MI_SYMADDR => ins.sub == 0,
        _ => false,
    };
}

const fn is_full_write(ins: &m::MInst) bool {
    if !is_phys(ins.dst) {
        return false;
    }
    if is_fp(ins.dst) {
        return true;
    }
    return switch ins.op {
        m::MI_COPY | m::MI_MOVI | m::MI_MOVSX | m::MI_MOVZX | m::MI_MOVSX_M | m::MI_MOVZX_M | m::MI_LEA | m::MI_SYMADDR | m::MI_LOAD | m::MI_SPILL_LD | m::MI_SETCC | m::MI_FP_CVT => true,
        m::MI_ALU_RR | m::MI_ALU_RI | m::MI_ALU_RM => ins.sub != x::CMP as u8 && ins.sz >= 4,
        m::MI_UNARY | m::MI_SHIFT_RI | m::MI_SHIFT_CL | m::MI_IMUL_RR | m::MI_IMUL_RM | m::MI_IMUL_RRI | m::MI_BIT | m::MI_SHX => ins.sz >= 4,
        _ => false,
    };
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
        m::MI_MOVZX | m::MI_MOVZX_M | m::MI_SETCC => true,
        m::MI_SPILL_LD => (ins.fl & m::MIF_FP) == 0 && ins.sz >= 1 && ins.sz <= 4,
        m::MI_ALU_RI => ins.sub != x::CMP as u8 && (ins.sz == 4 || ins.sub == x::AND as u8 && ins.sz == 8 && {
            let v = imm_of(mf, ins);
            v >= 0 && v <= 0x7FFFFFFFi64
        }),
        m::MI_ALU_RR | m::MI_ALU_RM => ins.sub != x::CMP as u8 && ins.sz == 4,
        m::MI_SHIFT_RI => ins.sz == 4 || ins.sub == x::SHR as u8 && ins.sz == 8 && imm_of(mf, ins) >= 32,
        m::MI_BIT => ins.sz == 4 || ins.sub != m::BIT_BSWAP && ins.sub != m::BIT_RORX,
        m::MI_UNARY | m::MI_SHIFT_CL | m::MI_IMUL_RR | m::MI_IMUL_RM | m::MI_IMUL_RRI | m::MI_SHX | m::MI_CMOV_RR | m::MI_CMOV_RM => ins.sz == 4,
        m::MI_FP_CVT => (ins.sub == m::CVT_F2SI || ins.sub == m::CVT_XMM_GP) && ins.sz == 4 || ins.sub == m::CVT_PMOVMSKB || ins.sub == m::CVT_MOVMSKPS || ins.sub == m::CVT_MOVMSKPD || ins.sub == m::CVT_VEXTRACT && ins.sz <= 4,
        _ => false,
    };
}

const fn is_zf_sf_pf_cc(cc: u8) bool {
    return cc == x::CC_E as u8 || cc == x::CC_NE as u8 || cc == x::CC_S as u8 || cc == x::CC_NS as u8 || cc == x::CC_P as u8 || cc == x::CC_NP as u8;
}

const fn can_prop_read(r: u32, copy_of: &[u32; 32], copy_full: &[bool; 32], need_full: bool) u32 {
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
const fn wide_transfer_block(mf: &m::MirFn, cfg: &m::MirCfg, b: usize, out_w: u16, keep_mask: u16) u16 {
    let lo = mf.blocks[b].lo as usize;
    let hi = mf.blocks[b].hi as usize;
    let mut w: u64 = out_w | keep_mask;
    let mut fd = true;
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
        } else if ins.op == m::MI_MOVZX && ins.sub == 1 {
            // `movzbl` reads only low byte.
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
        } else if ins.op == m::MI_JMP || ins.op == m::MI_JTBL {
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
fn post_ra_spill_fold(mf: &mut m::MirFn, cfg: &m::MirCfg, lo: usize, hi: usize, blk_live_out: u64, keep_mask: u64) {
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
            if (uk.op == m::MI_STORE || uk.op == m::MI_FP_STORE) && (uk.base == m::MEM_RSP || uk.base == m::MEM_SPILL) {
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
                                break;
                            }
                        }
                        if sole_user {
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
    pred_cnt.resize_default(nb);
    pred_bad.resize_default(nb);
    pred_list.resize_default(nb * 4);
    snap_id.resize_default(nb);
    for b in 0..nb {
        snap_id[b] = m::NONE_BLK;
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
    }
    for q in 0..mf.jt_targets.len() {
        let tgt = mf.jt_targets[q] as usize;
        if tgt < nb {
            pred_bad[tgt] = true;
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
        if ins.op == m::MI_LEA || ins.op == m::MI_STORE || ins.op == m::MI_STOREI || ins.op == m::MI_FP_STORE || ins.op == m::MI_ATOMIC {
            has_fb_mut = true;
            break;
        }
        has_fb_load = true;
    }
    let track_fb = has_fb_load && !has_fb_mut;
    let track_fb_snap = track_fb && nsnaps > 0 && nsnaps <= 16384;
    let track_const_snap = nsnaps > 0 && nsnaps <= 16384;
    let track_slots = nslots > 0 && nslots <= 128 && nsnaps * nslots <= 262144;
    let mut end_copy_of = Vector::<u32>::with_capacity(nsnaps * 32);
    let mut end_copy_full = Vector::<bool>::with_capacity(nsnaps * 32);
    let mut end_z32 = Vector::<u32>::with_capacity(nsnaps);
    let mut end_xmm_zero = Vector::<u16>::with_capacity(nsnaps);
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
    end_copy_of.resize_default(nsnaps * 32);
    end_copy_full.resize_default(nsnaps * 32);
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
        let mut copy_of: [u32; 32] = [m::NO_REG; 32];
        let mut copy_full: [bool; 32] = [false; 32];
        let mut const_idx: [u32; 16] = [m::NO_REG; 16];
        let mut const_disp: [i32; 16] = [0; 16];
        let mut z32: u32 = 0;
        let mut xmm_zero: u16 = 0;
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
            let cbase0 = sid0 * 32;
            for r in 0..32usize {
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
                let cbase = sid * 32;
                for r in 0..32usize {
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
                let cbase = sid * 32;
                for r in 0..32usize {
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
                let same_val = ins.dst == ins.src0 || copy_of[ins.dst as usize] == ins.src0 && (is_fp(ins.dst) || ins.sz >= 8 && copy_full[ins.dst as usize] || ins.sz <= 4 && (z32 & 1u32 << ins.dst) != 0);
                if same_val {
                    mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    continue;
                }
            }
            if ins.op == m::MI_FP_MOVI && is_fp(ins.dst) && ins.sz <= 16 && imm_of(mf, &ins) == 0 {
                let fbit = 1u16 << (ins.dst - m::FP_BASE) as u16;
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

            // 1c. Forward copy propagation into read operands (skipping fixed-reg & tied src0).
            let fixed_op = ins.op == m::MI_IDIV || ins.op == m::MI_CALL || ins.op == m::MI_TAILCALL || ins.op == m::MI_RET || ins.op == m::MI_JTBL;
            if !fixed_op {
                let tied = (ins.fl & m::MIF_TIED) != 0 || is_tied_op(ins.op, ins.sub);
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
                    if ps != m::NO_REG {
                        ins.src0 = ps;
                        mf.insts[i] = ins;
                    }
                }
                if is_phys(ins.src1) && ins.op != m::MI_SHIFT_CL {
                    let need_full = is_fp(ins.src1) || ins.sz > 4;
                    let ps = can_prop_read(ins.src1, &copy_of, &copy_full, need_full);
                    if ps != m::NO_REG {
                        ins.src1 = ps;
                        mf.insts[i] = ins;
                    }
                }
                if is_gp(ins.base) {
                    let ps = can_prop_read(ins.base, &copy_of, &copy_full, true);
                    if ps != m::NO_REG {
                        ins.base = ps;
                        mf.insts[i] = ins;
                    }
                }
                if is_gp(ins.idx) {
                    let ps = can_prop_read(ins.idx, &copy_of, &copy_full, true);
                    if ps != m::NO_REG {
                        ins.idx = ps;
                        mf.insts[i] = ins;
                    }
                }
            }

            // Copy propagation may have turned a `MI_COPY` into a self-copy or redundant same-value copy.
            if ins.op == m::MI_COPY && is_phys(ins.dst) && is_phys(ins.src0) {
                let same_val = ins.dst == ins.src0 || copy_of[ins.dst as usize] == ins.src0 && (is_fp(ins.dst) || ins.sz >= 8 && copy_full[ins.dst as usize] || ins.sz <= 4 && (z32 & 1u32 << ins.dst) != 0);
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

            // Invalidate `copy_of` for every written/clobbered register.
            if wr != 0 {
                for r in 0..32usize {
                    if (wr & 1u64 << r as u64) != 0 {
                        copy_of[r] = m::NO_REG;
                        copy_full[r] = false;
                    } else if copy_of[r] < 32 && (wr & 1u64 << copy_of[r] as u64) != 0 {
                        copy_of[r] = m::NO_REG;
                        copy_full[r] = false;
                    }
                }
                // Invalidate any spill slot whose cached register was written/clobbered.
                for s in 0..nslots {
                    if slot_reg[s] < 32 && (wr & 1u64 << slot_reg[s] as u64) != 0 {
                        slot_reg[s] = m::NO_REG;
                    }
                }
                z32 &= ~(wr as u32 & 0xFFFFu32);
                xmm_zero &= (~(wr >> 16)) as u16;
                for r in 0..16usize {
                    if (wr & 1u64 << r as u64) != 0 {
                        const_idx[r] = m::NO_REG;
                    }
                }
                for rk in 0..rsp_n {
                    if rsp_reg[rk] < 16 && (wr & 1u64 << rsp_reg[rk] as u64) != 0 {
                        rsp_reg[rk] = m::NO_REG;
                    }
                }
                for fk in 0..fb_n {
                    if fb_reg[fk] < 16 && (wr & 1u64 << fb_reg[fk] as u64) != 0 {
                        fb_reg[fk] = m::NO_REG;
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
            } else if ins.op == m::MI_STORE || ins.op == m::MI_STOREI || ins.op == m::MI_FP_STORE || ins.op == m::MI_ATOMIC || ins.op == m::MI_FENCE || ins.op == m::MI_CALL || ins.op == m::MI_TAILCALL {
                rsp_n = 0;
            }

            // Record small u32 `MI_MOVI` constants for copy folding and zeroed XMM registers.
            if ins.op == m::MI_FP_MOVI && is_fp(ins.dst) && ins.sz <= 16 && imm_of(mf, &ins) == 0 {
                xmm_zero |= 1u16 << (ins.dst - m::FP_BASE) as u16;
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
                let full = is_fp(ins.dst) || ins.sz >= 8 || is_gp(ins.src0) && (prev_z32 & 1u32 << ins.src0) != 0;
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
            let cbase = sid * 32;
            for r in 0..32usize {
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

        // ---- Pass 2: Flag reuse (GP ALU + `MI_SETCC` -> redundant `cmp dst, 0` / `test dst, dst`) ----
        let mut flag_reg: u32 = m::NO_REG;
        let mut flag_sz: u8 = 0;
        let mut flag_logic = false; // true for AND/OR/XOR (OF=0, CF=0 exact); false for ADD/SUB/NEG (ZF/SF/PF only)
        let mut setcc_reg: u32 = m::NO_REG;
        let mut setcc_cc: u8 = 0;
        let mut b8_clean: u32 = 0; // GP regs whose bits 8..31 are known zero (`0..=255`)

        for i in lo..hi {
            let mut ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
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
            let sz_match = ins.sz == flag_sz || ins.sz == 1 && flag_sz == 4 && flag_logic && is_gp(flag_reg) && (b8_clean & 1u32 << flag_reg) != 0;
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
                    continue;
                }
            }

            // Redundant 8->32/64 zero-extension elimination (`b8_clean`: bits 8..63 already zero).
            if ins.op == m::MI_MOVZX && ins.sub == 1 && (ins.sz == 4 || ins.sz == 8) && is_gp(ins.src0) && (b8_clean & 1u32 << ins.src0) != 0 {
                if ins.dst == ins.src0 {
                    mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    continue;
                }
                ins.op = m::MI_COPY;
                ins.sz = 4;
                ins.sub = 0;
                mf.insts[i] = ins;
            }

            // Update `b8_clean` (GP regs known to hold `0..=255` in bits 0..63).
            let prev_b8 = b8_clean;
            b8_clean &= ~(inst_writes_mask(mf, &ins) as u32 & 0xFFFFu32);
            if is_gp(ins.dst) {
                let is_b8 = if ins.op == m::MI_SETCC || ins.op == m::MI_LOAD && ins.sz == 1 || (ins.op == m::MI_MOVZX || ins.op == m::MI_MOVZX_M) && ins.sub == 1 {
                    true
                } else if ins.op == m::MI_MOVI {
                    let v = imm_of(mf, &ins);
                    v >= 0 && v <= 255
                } else if ins.op == m::MI_COPY && ins.sz >= 4 && is_gp(ins.src0) && (prev_b8 & 1u32 << ins.src0) != 0 {
                    true
                } else if ins.op == m::MI_ALU_RI && ins.sz == 4 && (ins.sub == x::AND as u8 || (ins.sub == x::OR as u8 || ins.sub == x::XOR as u8) && (prev_b8 & 1u32 << ins.dst) != 0) {
                    let v = imm_of(mf, &ins);
                    v >= 0 && v <= 255
                } else if ins.op == m::MI_SHIFT_RI && ins.sub == x::SHR as u8 && (ins.sz == 4 && imm_of(mf, &ins) >= 24 || ins.sz == 8 && imm_of(
                    mf,
                    &ins,
                ) >= 56) {
                    true
                } else if ins.op == m::MI_ALU_RR && ins.sz == 4 && is_gp(ins.src0) && is_gp(ins.src1) && (ins.sub == x::AND as u8 && ((prev_b8 & 1u32 << ins.src0) != 0 || (prev_b8 & 1u32 << ins.src1) != 0) || (ins.sub == x::OR as u8 || ins.sub == x::XOR as u8) && (prev_b8 & 1u32 << ins.src0) != 0 && (prev_b8 & 1u32 << ins.src1) != 0) {
                    true
                } else if ins.op == m::MI_ALU_RM && ins.sz == 4 && ins.sub == x::AND as u8 && is_gp(ins.src0) && (prev_b8 & 1u32 << ins.src0) != 0 {
                    true
                } else {
                    false
                };
                if is_b8 {
                    b8_clean |= 1u32 << ins.dst;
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
            } else if ins.op == m::MI_UNARY && ins.sub == x::NEG as u8 && is_gp(ins.dst) {
                flag_reg = ins.dst;
                flag_sz = ins.sz;
                flag_logic = false;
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
            } else if inst_writes_flags(&ins) {
                flag_reg = m::NO_REG;
            } else if flag_reg != m::NO_REG && (inst_writes_mask(mf, &ins) & rbit(flag_reg)) != 0 {
                flag_reg = m::NO_REG;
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
        }
    }

    // Delete any `MI_SPILL_ST` to a spill slot that has zero live reads anywhere in the function
    // (exposed by Pass 1 intra-block and multi-pred spill store-to-load forwarding).
    if nslots > 0 {
        let nb_st = mf.blocks.len();
        let mut slot_reads = Vector::<bool>::new();
        slot_reads.resize_default(nslots);
        for b in 0..nb_st {
            let lo = mf.blocks[b].lo as usize;
            let hi = mf.blocks[b].hi as usize;
            for i in lo..hi {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if (ins.op == m::MI_SPILL_LD || ins.base == m::MEM_SPILL) && ins.disp >= 0 && ins.disp as usize < nslots {
                    slot_reads[ins.disp as usize] = true;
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
                if ins.op == m::MI_SPILL_ST && ins.disp >= 0 && ins.disp as usize < nslots && !slot_reads[ins.disp as usize] {
                    mf.insts.index_mut(i).fl |= m::MIF_DEAD;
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
    let mut has_setcc = false;
    for b in 0..nblk_l {
        let blk = mf.blocks[b];
        let mut ub: u64 = 0;
        let mut db: u64 = 0;
        for i in blk.lo as usize..blk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::MI_SETCC {
                has_setcc = true;
            }
            let rd = inst_reads_mask(mf, &ins, cfg) & 0xFFFFFFFFu64;
            ub |= rd & ~db;
            let mut wr: u64 = 0;
            if is_full_write(&ins) {
                wr |= rbit(ins.dst);
            } else if ins.op == m::MI_CALL {
                if ins.imm_idx as usize < mf.calls.len() {
                    let mc = mf.calls[ins.imm_idx as usize];
                    wr |= (mc.clob_mask | mc.ret_mask) & 0xFFFFFFFFu64;
                }
            } else if ins.op == m::MI_IDIV {
                wr |= rbit(x::RAX) | rbit(x::RDX);
            } else if ins.op == m::MI_TRAP || ins.op == m::MI_TAILCALL || ins.op == m::MI_RET {
                wr |= 0xFFFFFFFFu64;
            }
            db |= wr;
        }
        use_b.push(ub);
        def_b.push(db);
        live_in.push(ub);
        live_out.push(0);
    }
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
            let blk = mf.blocks[b];
            let mut lo_m: u64 = 0;
            if blk.succ0 != m::NONE_BLK && blk.succ0 as usize < nblk_l {
                lo_m |= live_in[blk.succ0 as usize];
            }
            if blk.succ1 != m::NONE_BLK && blk.succ1 as usize < nblk_l {
                lo_m |= live_in[blk.succ1 as usize];
            }
            let mut last_op: u8 = 0;
            for i in blk.lo as usize..blk.hi as usize {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                last_op = ins.op;
                if (ins.op == m::MI_JMP || ins.op == m::MI_JCC) && ins.disp >= 0 && ins.disp as usize < nblk_l {
                    lo_m |= live_in[ins.disp as usize];
                } else if ins.op == m::MI_JTBL && ins.imm_idx as usize < mf.jtbls.len() {
                    let jt = mf.jtbls[ins.imm_idx as usize];
                    if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nblk_l {
                        lo_m |= live_in[jt.def_blk as usize];
                    }
                    let lo_t = jt.tgt_lo as usize;
                    let hi_t = lo_t + jt.tgt_len as usize;
                    for ti in lo_t..hi_t {
                        let tb = mf.jt_targets[ti] as usize;
                        if tb < nblk_l {
                            lo_m |= live_in[tb];
                        }
                    }
                }
            }
            if b + 1 < nblk_l && last_op != m::MI_JMP && last_op != m::MI_RET && last_op != m::MI_TRAP && last_op != m::MI_TAILCALL && last_op != m::MI_JTBL {
                lo_m |= live_in[b + 1];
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
            live_out[b] = 0xFFFFFFFFu64;
        }
    }

    // Inter-block backward `wide_live` (GP regs whose bits 8..63 are read before overwrite),
    // computed only when the function contains `MI_SETCC` so byte-only booleans omit `movzbl`.
    let mut wide_out = Vector::<u16>::with_capacity(nblk_l);
    if has_setcc && converged {
        let mut wide_in = Vector::<u16>::with_capacity(nblk_l);
        for b in 0..nblk_l {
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
        for _ in 0..wmax {
            let mut changed = false;
            let mut b = nblk_l;
            while b > 0 {
                b -= 1;
                let blk = mf.blocks[b];
                let mut wo: u16 = 0;
                if blk.succ0 != m::NONE_BLK && blk.succ0 as usize < nblk_l {
                    wo |= wide_in[blk.succ0 as usize];
                }
                if blk.succ1 != m::NONE_BLK && blk.succ1 as usize < nblk_l {
                    wo |= wide_in[blk.succ1 as usize];
                }
                let mut last_op: u8 = 0;
                for i in blk.lo as usize..blk.hi as usize {
                    let ins = mf.insts[i];
                    if (ins.fl & m::MIF_DEAD) != 0 {
                        continue;
                    }
                    last_op = ins.op;
                    if (ins.op == m::MI_JMP || ins.op == m::MI_JCC) && ins.disp >= 0 && ins.disp as usize < nblk_l {
                        wo |= wide_in[ins.disp as usize];
                    } else if ins.op == m::MI_JTBL && ins.imm_idx as usize < mf.jtbls.len() {
                        let jt = mf.jtbls[ins.imm_idx as usize];
                        if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nblk_l {
                            wo |= wide_in[jt.def_blk as usize];
                        }
                        let lo_t = jt.tgt_lo as usize;
                        let hi_t = lo_t + jt.tgt_len as usize;
                        for ti in lo_t..hi_t {
                            let tb = mf.jt_targets[ti] as usize;
                            if tb < nblk_l {
                                wo |= wide_in[tb];
                            }
                        }
                    }
                }
                if b + 1 < nblk_l && last_op != m::MI_JMP && last_op != m::MI_RET && last_op != m::MI_TRAP && last_op != m::MI_TAILCALL && last_op != m::MI_JTBL {
                    wo |= wide_in[b + 1];
                }
                wo &= (live_out[b] & 0xFFFFu64) as u16;
                wide_out[b] = wo;
                let wi = wide_transfer_block(mf, cfg, b, wo, km16) & (live_in[b] & 0xFFFFu64) as u16;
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
                if is_retarget_producer(&pi) && pi.dst == r {
                    let w_ok = if is_fp(r) {
                        cp.sz >= 16 || cp.sz == pi.sz
                    } else {
                        cp.sz >= 8 || cp.sz == 4 && pi.sz <= 4 && (pi.op == m::MI_LOAD || pi.op == m::MI_MOVZX || pi.op == m::MI_MOVZX_M || pi.op == m::MI_MOVI)
                    };
                    if w_ok {
                        prod = p;
                    }
                    break;
                }
                let is_comm_swap = !is_fp(r) && pi.dst == r && pi.src0 == r && pi.src1 == d && pi.sz >= 4 && (cp.sz >= 8 || cp.sz == 4 && pi.sz == 4) && (pi.op == m::MI_ALU_RR && is_alu_commutative(
                    pi.sub,
                ) || pi.op == m::MI_IMUL_RR);
                if is_comm_swap {
                    prod = p;
                    prod_comm = true;
                    break;
                }
                let is_tied_gp_alu = !is_fp(r) && pi.dst == r && pi.src0 == r && pi.src1 != d && pi.sz >= 4 && (cp.sz >= 8 || cp.sz == 4 && pi.sz == 4) && (pi.op == m::MI_ALU_RR || pi.op == m::MI_ALU_RI || pi.op == m::MI_SHIFT_RI || pi.op == m::MI_UNARY);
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
                if (wm & rbit(d)) != 0 {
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
            post_ra_spill_fold(mf, cfg, lo, hi, live_out[b], keep_mask);
        }

        // ---- Pass 3: Backward dead pure write elimination, load-into-use folding, copy-dst retargeting & byte-only `MI_SETCC` ----
        let mut overwritten: u64 = ~live_out[b] & 0xFFFFFFFFu64 & ~keep_mask;
        let mut wide_live: u64 = (wide_out[b] as u64 | keep_mask) & 0xFFFFu64;
        let mut flags_dead = true;
        let mut next_idx: usize = hi;
        let mut ov_after_next: u64 = 0;
        let mut wl_after_next: u64 = wide_live;
        let mut fd_after_next = false;
        let mut cp_idx: [usize; 32] = [hi; 32];
        let mut cp_dst: [u32; 32] = [m::NO_REG; 32];
        let mut cp_sz: [u8; 32] = [0; 32];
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
            );
            if next_idx < hi && (is_gp_ld || is_fp_ld) && ins.base != m::MEM_RIP && (ins.fl & m::MIF_GOT) == 0 && (ov_after_next & rbit(
                ins.dst,
            )) != 0 {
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
                                        break;
                                    }
                                }
                                if sole_user {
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
                    for s in 0..32usize {
                        cp_idx[s] = hi;
                    }
                    continue;
                }
            }
            // Backward copy-destination retargeting: if a non-tied producer writes `r` and a later
            // `MI_COPY d, r` (where `r` dies and neither `r` nor `d` is touched in between) moves it
            // to `d`, write directly into `d` and delete the `MI_COPY`.
            let retarget_op = switch ins.op {
                m::MI_LOAD | m::MI_FP_LOAD | m::MI_SPILL_LD | m::MI_MOVI | m::MI_FP_MOVI | m::MI_LEA | m::MI_MOVSX | m::MI_MOVZX | m::MI_MOVSX_M | m::MI_MOVZX_M | m::MI_IMUL_RRI | m::MI_SHX => true,
                m::MI_BIT => ins.sub != m::BIT_BSWAP,
                m::MI_SYMADDR => ins.sub == 0,
                _ => false,
            };
            if retarget_op && is_phys(ins.dst) && cp_idx[ins.dst as usize] < hi {
                let r = ins.dst;
                let d = cp_dst[r as usize];
                let csz = cp_sz[r as usize];
                let w_ok = is_fp(r) || csz >= 8 || csz == 4 && ins.sz <= 4;
                if is_phys(d) && d != x::RSP as u32 && is_fp(d) == is_fp(r) && w_ok {
                    mf.insts.index_mut(cp_idx[r as usize]).fl |= m::MIF_DEAD;
                    ins.dst = d;
                    mf.insts[idx] = ins;
                    overwritten |= rbit(r);
                    cp_idx[r as usize] = hi;
                    for s in 0..32usize {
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
                for s in 0..32usize {
                    cp_idx[s] = hi;
                }
            } else {
                for s in 0..32usize {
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
                overwritten = 0xFFFFFFFFu64 & ~keep_mask;
                wide_live = keep_mask & 0xFFFFu64;
                flags_dead = true;
            } else if ins.op == m::MI_RET {
                overwritten = 0xFFFFFFFFu64 & ~rmask & ~keep_mask;
                wide_live = if ins.sz == 1 && mf.ret_mask == rbit(x::RAX) {
                    keep_mask & 0xFFFFu64
                } else {
                    (rmask | keep_mask) & 0xFFFFu64
                };
                flags_dead = true;
            } else if ins.op == m::MI_TAILCALL {
                overwritten = 0xFFFFFFFFu64 & ~rmask & ~keep_mask;
                wide_live = (rmask | keep_mask) & 0xFFFFu64;
                flags_dead = true;
            } else if ins.op == m::MI_JMP || ins.op == m::MI_JTBL {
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

    // ---- Pass 3.5: Dead spill-slot compaction & hotness-descending `disp8` layout ----
    // Reclaims spill slots left unused by Pass 1 forwarding / Pass 2.5 / Pass 3 DCE and places the
    // hottest live spill slots at the lowest `[rsp + spill_base + off]` offsets (`disp8` = 5 B vs 8 B).
    let nslots_c = mf.slot_off.len();
    if nslots_c > 0 {
        let mut slot_wt = Vector::<u64>::with_capacity(nslots_c);
        let mut slot_sz = Vector::<u8>::with_capacity(nslots_c);
        for _ in 0..nslots_c {
            slot_wt.push(0);
            slot_sz.push(8);
        }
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
                let is_sp = ins.op == m::MI_SPILL_LD || ins.op == m::MI_SPILL_ST || ins.base == m::MEM_SPILL;
                if !is_sp || ins.disp < 0 || ins.disp as usize >= nslots_c {
                    continue;
                }
                let s = ins.disp as usize;
                if slot_wt[s] < 0xFFFFFFFFu64 {
                    slot_wt[s] = (slot_wt[s] + bw).min(0xFFFFFFFFu64);
                }
                if ins.sz > 8 {
                    slot_sz[s] = 16;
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
        for oi in 0..order.len() {
            let s = (order[oi] & 0xFFFFFFFFu64) as usize;
            let sz = slot_sz[s] as u32;
            if sz == 8 && hole8 != NONE {
                mf.slot_off[s] = hole8;
                hole8 = NONE;
            } else if sz == 16 {
                if (next_off & 8) != 0 {
                    hole8 = next_off;
                    next_off += 8;
                }
                mf.slot_off[s] = next_off;
                next_off += 16;
            } else {
                mf.slot_off[s] = next_off;
                next_off += 8;
            }
        }
        mf.spill_bytes = next_off;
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
    let text = String::from_str(cr.p().spell(cr.b().msgs[msg_idx as usize]));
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

const MEM_FAST_SET: u32 = 2048;
const MEM_FAST_CPY: u32 = 512;
const MEM_FAST_MOVE: u32 = 64;

/// Emit (once per object) and return the object symbol for the shared SSE2 fast-path leaf stub
/// (`__sc_out.mset0`, `__sc_out.mset`, `__sc_out.mcpy`, `__sc_out.mmov`).
pub(package) fn ensure_mem_stub(cr: &mut place::Core, win: bool, mem_stubs: &mut [u32; 4], kind: usize, name: str) u32 {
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
    sc.test_rr(8, len, len);
    let b_zero = sc.jcc32(x::CC_E);
    let avx2 = cr.p().cpu.vector >= 32;
    let lim = if kind <= 1 {
        if avx2 {
            MEM_FAST_SET
        } else {
            256u32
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
    if kind <= 1 {
        if kind == 0 {
            sc.alu_rr(x::XOR, 4, t2, t2);
        } else {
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
        sc.alu_ri(x::CMP, 8, len, 64);
        let b_gt64 = sc.jcc32(x::CC_A);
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
        sc.land(b_lt16, sc.len());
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
        if !overlap {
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
        if !overlap {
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
        sc.load(1, false, t2, x::at(val, 0));
        sc.store(1, t2, x::at(dst, 0));
    }
    sc.land(b_zero, sc.len());
    sc.ret();
    sc.land(b_slow, sc.len());
    sc.byte(0xE9);
    let mut ats = Vector::<u32>::new();
    ats.push(sc.len());
    sc.d32(0);
    let no_heads = Vector::<u32>::new();
    let no_ins: [u8; 0] = [];
    sc.relax(&mut ats, &no_heads, 0, x::NO_INS, no_ins);
    let sname = switch kind {
        0 => "__sc_out.mset0",
        1 => "__sc_out.mset",
        2 => "__sc_out.mcpy",
        _ => "__sc_out.mmov",
    };
    let o_e = cr.obj();
    let esym = o_e.sym(sname);
    let ext = o_e.sym(name);
    let sz = sc.len();
    let at = o_e.define(esym, ob::S_TEXT, 4, sz, ob::SF_FUNC);
    o_e.put(ob::S_TEXT, sc.b[0..sc.b.len()]);
    o_e.reloc(ob::S_TEXT, x::R_PLT32, at as u32 + ats[0], ext, -4);
    if !win {
        o_e.frames.push(ob::OFrame { sym: esym, size: sz, cfi_at: 0, cfi_len: 0 });
    }
    sym = esym + 1;
    mem_stubs[kind] = sym;
    return esym;
}

fn resolve_call_sym(cr: &mut place::Core, cfg: &m::MirCfg, mc: &m::MirCall, mem_stubs: &mut [u32; 4]) (bool, u32) {
    if mc.ext_kind == 0 {
        if cr.bp == null || cr.pkg == null {
            return (false, 0);
        }
        return (true, cr.osym_of(mc.sym));
    }
    if mc.ext_kind == 4 {
        return (true, panic_thunk_sym(cr, cfg, mc.sym));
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
    if ins.base == m::MEM_RSP || ins.base == m::MEM_FB {
        let base_r: u8 = if ins.base == m::MEM_RSP {
            x::RSP
        } else {
            cfg.fb
        };
        if ins.idx == m::NO_REG {
            return (true, x::at(base_r, ins.disp), no_rel);
        }
        if !is_gp(ins.idx) || ins.idx == x::RSP {
            return (false, x::at(x::RSP, 0), no_rel);
        }
        return (true, x::ix(base_r, ins.idx as u8, ins.scale, ins.disp), no_rel);
    }
    if ins.base == m::MEM_RIP {
        if ins.disp < 0 || ins.disp as usize >= mf.syms.len() {
            return (false, x::rip(), no_rel);
        }
        let ms = mf.syms[ins.disp as usize];
        if cr.bp == null || cr.pkg == null {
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

fn emit_popcount_sw(c: &mut x::Code, dst: u8, src: u8, sz: u32) {
    let (t0, t1) = pick_two_gp(dst, src);
    let wsz = if sz <= 4 {
        4u32
    } else {
        8u32
    };
    c.push(t0);
    c.push(t1);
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
    c.pop(t1);
    c.pop(t0);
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
            emit_popcount_sw(c, dst, src, sz);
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
        if sz >= 4 && dst != src {
            c.mov_ri(dst, bits);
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
            let t: u8 = if gp == x::RAX {
                x::RCX
            } else {
                x::RAX
            };
            c.push(t);
            c.ext(src_sz, 4, true, t, gp);
            c.cvtsi2f(d, 4, xd, t);
            c.pop(t);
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
            let t: u8 = if gp == x::RAX {
                x::RCX
            } else {
                x::RAX
            };
            c.push(t);
            c.ext(src_sz, 4, false, t, gp);
            c.cvtsi2f(d, 8, xd, t);
            c.pop(t);
            return true;
        }
        let (t0, t1) = pick_two_gp(gp, gp);
        c.test_rr(8, gp, gp);
        let neg = c.jcc32(x::CC_S);
        c.cvtsi2f(d, 8, xd, gp);
        let done = c.jmp32();
        c.land(neg, c.len());
        c.push(t0);
        c.push(t1);
        c.mov_rr(8, t0, gp);
        c.shift_ri(x::SHR, 8, t0, 1);
        c.mov_rr(4, t1, gp);
        c.alu_ri(x::AND, 4, t1, 1);
        c.alu_rr(x::OR, 8, t0, t1);
        c.cvtsi2f(d, 8, xd, t0);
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
        c.pop(t1);
        c.pop(t0);
        c.land(done, c.len());
        return true;
    }
    if ins.sub == m::CVT_F2SI {
        if !is_gp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        let d = ins.scale == 8;
        let dst_sz = if ins.sz <= 4 {
            4u32
        } else {
            8u32
        };
        c.cvtf2si(d, dst_sz, ins.dst as u8, (ins.src0 - m::FP_BASE) as u8);
        return true;
    }
    if ins.sub == m::CVT_F2UI {
        if !is_gp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        let d = ins.scale == 8;
        let gp = ins.dst as u8;
        let xs = (ins.src0 - m::FP_BASE) as u8;
        if ins.sz < 8 {
            c.cvtf2si(d, 8, gp, xs);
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
        let done = c.jmp32();
        c.land(big, c.len());
        let tx: u8 = if xs == 0 {
            1
        } else {
            0
        };
        c.alu_ri(x::SUB, 8, x::RSP, 16);
        c.vstore(16, tx, x::at(x::RSP, 0));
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
        c.vload(16, tx, x::at(x::RSP, 0));
        c.alu_ri(x::ADD, 8, x::RSP, 16);
        c.btc_ri(gp, 63);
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
    mem_stubs: &mut [u32; 4],
    noret_rels: &mut Vector<u32>,
    cfg: &m::MirCfg,
    out: &mut m::MirOut,
) bool {
    let nblk = mf.blocks.len();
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
    out.stop = NONE;
    out.used_csr = mf.used_csr;
    out.warm_csr = 0;
    out.spill_top = mf.spill_bytes;

    let mut flags_live = Vector::<bool>::new();
    let mut mir_written: u64 = 0;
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
            if !shrink_cfg_bad {
                for q in 0..mf.jtbls.len() {
                    let jt = mf.jtbls[q];
                    if jt.def_blk != m::NONE_BLK && jt.def_blk as usize >= first_after {
                        for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
                            if mf.jt_targets[k as usize] as usize < first_after {
                                shrink_cfg_bad = true;
                                break;
                            }
                        }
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
                0xFFFFFFFFu64
            } else {
                c.written | warm_written
            };
        }
        cr.blk_at[b] = c.len();
        let lo = blk.lo as usize;
        let hi = blk.hi as usize;
        if lo > hi || hi > mf.insts.len() {
            return false;
        }

        // Find last non-dead instruction in block `b` and precompute per-instruction flag liveness.
        let blen = hi - lo;
        flags_live.truncate(0);
        flags_live.resize_default(blen);
        let mut last_live: usize = hi;
        let mut flive = false;
        let mut k = hi;
        while k > lo {
            k -= 1;
            let ins = mf.insts[k];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if last_live == hi {
                last_live = k;
                flive = false;
            }
            flags_live[k - lo] = flive;
            if inst_writes_flags(&ins) {
                flive = false;
            }
            if inst_reads_flags(&ins) {
                flive = true;
            }
        }

        for i in lo..hi {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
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
                warm_written |= 0xFFFFFFFFu64;
            }
            let is_last = i == last_live;

            switch ins.op {
                m::MI_NOP => {},
                m::MI_COPY => {
                    if (ins.fl & m::MIF_FP) != 0 {
                        if !is_fp(ins.dst) || !is_fp(ins.src0) {
                            return false;
                        }
                        c.vmov((ins.dst - m::FP_BASE) as u8, (ins.src0 - m::FP_BASE) as u8);
                    } else {
                        if !is_gp(ins.dst) || !is_gp(ins.src0) {
                            return false;
                        }
                        if ins.dst != ins.src0 {
                            let sz = if ins.sz <= 4 {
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
                    c.load(from, from < 8, ins.dst as u8, mem);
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
                    let ps = cr.p().syms[cr.b().syms[ms.lir_sym as usize] as usize];
                    let os = cr.osym_of(ms.lir_sym);
                    let dst = ins.dst as u8;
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
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    c.load(ins.sz, false, ins.dst as u8, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_STORE => {
                    if !is_gp(ins.src0) {
                        return false;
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
                m::MI_STOREI => {
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    let imm = imm_of(mf, &ins) as i32;
                    c.store_i(ins.sz, imm, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_ALU_RR => {
                    if !is_gp(ins.dst) || !is_gp(ins.src1) {
                        return false;
                    }
                    c.alu_rr(ins.sub, ins.sz, ins.dst as u8, ins.src1 as u8);
                },
                m::MI_ALU_RI => {
                    if !is_gp(ins.dst) {
                        return false;
                    }
                    let imm = imm_of(mf, &ins) as i32;
                    c.alu_ri(ins.sub, ins.sz, ins.dst as u8, imm);
                },
                m::MI_ALU_RM => {
                    if !is_gp(ins.dst) {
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
                    c.alu_ri(x::CMP, ins.sz, ins.src0 as u8, imm);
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
                        return false;
                    }
                    c.unary(ins.sub, ins.sz, ins.dst as u8);
                },
                m::MI_SHIFT_RI => {
                    if !is_gp(ins.dst) {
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
                    if !is_gp(ins.src0) || !is_mul && ins.src0 == x::RDX as u32 {
                        return false;
                    }
                    let sz = if ins.sz <= 4 {
                        4u32
                    } else {
                        8u32
                    };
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
                        return false;
                    }
                },
                m::MI_SHX => {
                    if !is_gp(ins.dst) || !is_gp(ins.src0) || !is_gp(ins.src1) {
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
                    if ins.sz != 0 {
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
                    if ins.sz == 16 {
                        let bits2 = if ins.imm_idx != m::NO_REG && ins.imm_idx as usize + 1 < mf.imm_pool.len() {
                            mf.imm_pool[ins.imm_idx as usize + 1] as u64
                        } else {
                            0u64
                        };
                        if bits == 0 && bits2 == 0 {
                            c.sse_rr(0, 0x0F57, xd, xd);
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
                    if ins.sub == m::FP_NEG {
                        if is_fp(ins.src0) && ins.dst != ins.src0 {
                            c.vmov(xd, (ins.src0 - m::FP_BASE) as u8);
                        }
                        let w: u64 = if d {
                            0x8000000000000000u64
                        } else {
                            0x8000000080000000u64
                        };
                        let k = cr.const_sym("__sc_tab.", [w, w]);
                        c.rm(0, 0x0F57, false, xd, x::rip(), false);
                        reloc_rip(cr, c, x::R_PC32, k, 0);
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
                    } else if ins.sub >= m::FP_PSLLW_I && ins.sub <= m::FP_PSRLQ_I {
                        let (opc, digit): (u32, u8) = switch ins.sub {
                            m::FP_PSLLW_I => (0x0F71u32, 6u8),
                            m::FP_PSRLW_I => (0x0F71u32, 2u8),
                            m::FP_PSRAW_I => (0x0F71u32, 4u8),
                            m::FP_PSLLD_I => (0x0F72u32, 6u8),
                            m::FP_PSRLD_I => (0x0F72u32, 2u8),
                            m::FP_PSRAD_I => (0x0F72u32, 4u8),
                            m::FP_PSLLQ_I => (0x0F73u32, 6u8),
                            _ => (0x0F73u32, 2u8),
                        };
                        c.sse_rr(0x66, opc, digit, xd);
                        c.byte(ins.disp as u32 & 0xFF);
                    } else if ins.sub >= m::FP_PCMPEQB && ins.sub <= m::FP_PACKSSWB {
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
                            let rkind = if mc.ext_kind == 4 {
                                x::R_PC32
                            } else {
                                x::R_PLT32
                            };
                            cr.rels.push(place::CRel { at: at, kind: rkind, sym: os, addend: -4 });
                            if mc.is_noret {
                                noret_rels.push(cr.rels.len() as u32 - 1);
                            }
                        }
                        calls.push(ob::OCall { from: 0, to: os, w: blk.freq });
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
                    cr.tails.push(at as u64 << 32 | os as u64);
                },
                m::MI_TRAP => {
                    c.ud2();
                    out.stop = c.len();
                },
                m::MI_FENCE => {
                    c.mfence();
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
                    return false;
                },
            }
        }
    }

    if cr.shrink && cr.fat == NONE {
        out.warm_csr = if shrink_cfg_bad {
            0xFFFFFFFFu64
        } else {
            c.written | warm_written
        };
    }
    out.used_csr = (c.written | mir_written) & mf.used_csr;
    return true;
}
