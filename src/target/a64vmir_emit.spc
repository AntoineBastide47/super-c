// Post-RA ARM64 MIR edit application, post-RA MIR peepholes, and AArch64 word emitter
// (`target::a64vmir_emit`).
import lir::ir as *;
import ast::ast as ast;
import codegen::obj as ob;
import codegen::place as place;
import codegen::greedy_ra as gra;
import codegen::postreg as pr;
import target::a64 as a;
import target::a64vmir as m;
import target::assembler as asmr;
import target::table as tgt;

const A64_PHYS_MAX: u32 = 64;
const A64_PHYS_MASK: u64 = 0xFFFFFFFFFFFFFFFFu64;
const CJT_CODE: u32 = 0x80000000;
const NORET_TERM: u32 = 0x80000000;
const MRS_DIT_BASE: u32 = 0xD53B42A0; // mrs x<rt>, dit
const MSR_DIT_1: u32 = 0xD503415F; // msr dit, #1
const MSR_DIT_0: u32 = 0xD503405F; // msr dit, #0

const fn imm_of(mf: &m::MirFn, ins: &m::MInst) i64 {
    if ins.imm_idx != m::NO_REG && ins.imm_idx as usize < mf.imm_pool.len() {
        return mf.imm_pool[ins.imm_idx as usize];
    }
    return ins.disp;
}

const fn mkind_of(sz: u8, fp: bool, signed: bool) u32 {
    if fp {
        return switch sz {
            1 => a::M_VB,
            2 => a::M_VH,
            4 => a::M_VS,
            8 => a::M_VD,
            _ => a::M_VQ,
        };
    }
    if signed {
        return switch sz {
            1 => a::M_SB,
            2 => a::M_SH,
            _ => a::M_SW,
        };
    }
    return switch sz {
        1 => a::M_B,
        2 => a::M_H,
        4 => a::M_W,
        _ => a::M_X,
    };
}

const fn qpair_fits(off: i64) bool {
    return (off & 15) == 0 && off >= -1024 && off <= 1008;
}

const fn xpair_fits(off: i64) bool {
    return (off & 7) == 0 && off >= -512 && off <= 504;
}

const fn slot_width(ra_res: &gra::RaResult, slot: u32, fp: bool) u8 {
    if slot as usize < ra_res.slot_size.len() {
        let s = ra_res.slot_size[slot as usize];
        if fp {
            if s == 8 || s == 16 {
                return s;
            }
        } else if s == 4 || s == 8 {
            return s;
        }
    }
    return if fp {
        16u8
    } else {
        8u8
    };
}

// ---- Stage 1: Apply Greedy RA Result (`apply_ra`) ----

const fn build_remat_inst(mf: &m::MirFn, def_idx: u32, phys: u8, is_fp: bool) (bool, m::MInst) {
    if def_idx == m::NO_REG || def_idx as usize >= mf.insts.len() {
        return (false, m::minit(m::AI_NOP, 0));
    }
    let mut ri = mf.insts[def_idx as usize];
    ri.dst = phys;
    ri.fl &= ~m::AIF_DEAD;
    if is_fp {
        ri.fl |= m::AIF_FP;
    }
    return (true, ri);
}

fn emit_edit_inst(mf: &m::MirFn, ra_res: &gra::RaResult, e: gra::RaEdit, line_idx: u32, out: &mut Vector<m::MInst>) bool {
    if e.phys >= A64_PHYS_MAX as u8 {
        return false;
    }
    if e.kind == gra::EDIT_STORE || e.kind == gra::EDIT_STORE_BEFORE {
        let sz = slot_width(ra_res, e.slot, e.is_fp);
        let mut st = m::minit(m::AI_SPILL_ST, sz);
        st.src0 = e.phys;
        st.base = m::MEM_SPILL;
        st.disp = e.slot as i32;
        st.fl = if e.is_fp {
            m::AIF_FP
        } else {
            0
        };
        st.line_idx = line_idx;
        out.push(st);
        return true;
    }
    if e.kind == gra::EDIT_RELOAD {
        let sz = slot_width(ra_res, e.slot, e.is_fp);
        let mut ld = m::minit(m::AI_SPILL_LD, sz);
        ld.dst = e.phys;
        ld.base = m::MEM_SPILL;
        ld.disp = e.slot as i32;
        ld.fl = if e.is_fp {
            m::AIF_FP
        } else {
            0
        };
        ld.line_idx = line_idx;
        out.push(ld);
        return true;
    }
    if e.kind == gra::EDIT_REMAT {
        if e.vreg as usize >= mf.vreg_def.len() {
            return false;
        }
        let (ok, mut ri) = build_remat_inst(mf, mf.vreg_def[e.vreg as usize], e.phys, e.is_fp);
        if !ok {
            return false;
        }
        ri.line_idx = line_idx;
        out.push(ri);
        return true;
    }
    if e.kind == gra::EDIT_COPY {
        if e.phys2 >= A64_PHYS_MAX as u8 {
            return false;
        }
        if e.phys == e.phys2 {
            return true;
        }
        let mut cp = m::minit(
            m::AI_COPY,
            if e.is_fp {
                16u8
            } else {
                8u8
            },
        );
        cp.dst = e.phys;
        cp.src0 = e.phys2;
        cp.fl = if e.is_fp {
            m::AIF_FP
        } else {
            0
        };
        cp.line_idx = line_idx;
        out.push(cp);
        return true;
    }
    return true;
}

/// Apply `ra_res` to `mf`: materialize spill/reload/remat/copy edits, delete coalesced copies,
/// rewrite every virtual register operand to its allocated physical register (`0..63`), and
/// copy spill-slot geometry onto `mf`.
pub(package) fn apply_ra(mf: &mut m::MirFn, ra_res: &gra::RaResult, _cfg: &m::MirCfg) bool {
    let ni = mf.insts.len();
    let nb = mf.blocks.len();
    if ra_res.inst_rd.len() != ni || ra_res.inst_wr.len() != ni {
        return false;
    }

    // Verify edit ordering by `inst`; stably sort edit indices if needed.
    let ne = ra_res.edits.len();
    let mut sorted = true;
    for ei in 1..ne {
        if ra_res.edits[ei].inst < ra_res.edits[ei - 1].inst {
            sorted = false;
            break;
        }
    }
    let mut order = Vector::<u64>::new();
    if !sorted {
        order.reserve(ne);
        for ei in 0..ne {
            order.push(ra_res.edits[ei].inst as u64 << 32 | ei as u64);
        }
        order.sort();
    }
    for ei in 0..ne {
        if ra_res.edits[ei].inst as usize >= ni {
            return false;
        }
    }

    let mut out_insts = Vector::<m::MInst>::new();
    out_insts.reserve(ni + ne);
    let mut ep: usize = 0;

    for b in 0..nb {
        let blk = mf.blocks[b];
        let new_lo = out_insts.len() as u32;
        let lo = blk.lo as usize;
        let hi = blk.hi as usize;
        for i in lo..hi {
            let a0 = ep;
            while ep < ne {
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
            let a1 = ep;

            let mut ins = mf.insts[i];
            let line_idx = ins.line_idx;

            // Phase 0: EDIT_STORE_BEFORE strictly before RELOAD/REMAT/COPY (runs even on dead/deleted insts).
            for k in a0..a1 {
                let ei = if sorted {
                    k
                } else {
                    (order[k] & 0xFFFFFFFF) as usize
                };
                if ra_res.edits[ei].kind == gra::EDIT_STORE_BEFORE {
                    if !emit_edit_inst(mf, ra_res, ra_res.edits[ei], line_idx, &mut out_insts) {
                        return false;
                    }
                }
            }
            // Phase 1: EDIT_RELOAD / EDIT_REMAT / EDIT_COPY (runs even on dead/deleted insts).
            let mut is_del = false;
            for k in a0..a1 {
                let ei = if sorted {
                    k
                } else {
                    (order[k] & 0xFFFFFFFF) as usize
                };
                let ek = ra_res.edits[ei].kind;
                if ek == gra::EDIT_DEL_COPY {
                    is_del = true;
                } else if ek == gra::EDIT_RELOAD || ek == gra::EDIT_REMAT || ek == gra::EDIT_COPY {
                    if !emit_edit_inst(mf, ra_res, ra_res.edits[ei], line_idx, &mut out_insts) {
                        return false;
                    }
                }
            }

            // Phase 2: rewrite operands and emit live, non-deleted instruction.
            if (ins.fl & m::AIF_DEAD) == 0 && !is_del {
                // Rewrite operands using the exact canonical slot order from `build_ra_func`.
                let mut w_slot: usize = 0;
                if m::is_reg_op(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
                    let pw = ra_res.inst_wr[i][w_slot];
                    if pw >= A64_PHYS_MAX as u8 {
                        return false;
                    }
                    ins.dst = pw;
                    w_slot += 1;
                }
                if m::is_reg_op(ins.dst2) {
                    let pw = ra_res.inst_wr[i][w_slot];
                    if pw >= A64_PHYS_MAX as u8 {
                        return false;
                    }
                    ins.dst2 = pw;
                }
                let mut r_slot: usize = 0;
                if m::is_reg_op(ins.src0) {
                    let pr = ra_res.inst_rd[i][r_slot];
                    if pr >= A64_PHYS_MAX as u8 {
                        return false;
                    }
                    ins.src0 = pr;
                    r_slot += 1;
                }
                if m::is_reg_op(ins.src1) {
                    let pr = ra_res.inst_rd[i][r_slot];
                    if pr >= A64_PHYS_MAX as u8 {
                        return false;
                    }
                    ins.src1 = pr;
                    r_slot += 1;
                }
                if m::is_reg_op(ins.src2) {
                    let pr = ra_res.inst_rd[i][r_slot];
                    if pr >= A64_PHYS_MAX as u8 {
                        return false;
                    }
                    ins.src2 = pr;
                    r_slot += 1;
                }
                if m::is_reg_op(ins.base) {
                    let pr = ra_res.inst_rd[i][r_slot];
                    if pr >= A64_PHYS_MAX as u8 {
                        return false;
                    }
                    ins.base = pr;
                    r_slot += 1;
                }
                if m::is_reg_op(ins.idx) {
                    let pr = ra_res.inst_rd[i][r_slot];
                    if pr >= A64_PHYS_MAX as u8 {
                        return false;
                    }
                    ins.idx = pr;
                }

                // Rewrite inline-asm operand table regs that bound directly to `ins` operands.
                if ins.op == m::AI_ASM && ins.imm_idx as usize < mf.asms.len() {
                    let ma = mf.asms[ins.imm_idx as usize];
                    let mut o_w: usize = 0;
                    let mut o_r: usize = 0;
                    for oi in ma.op_off as usize..(ma.op_off + ma.op_len) as usize {
                        let ao = mf.asm_ops[oi];
                        if ao.kind == 1 || ao.kind == 2 {
                            if m::is_vreg(ao.reg) {
                                let p = if o_w == 0 {
                                    ins.dst
                                } else {
                                    ins.dst2
                                };
                                mf.asm_ops.index_mut(oi).reg = p;
                            }
                            if m::is_vreg(ao.reg) {
                                o_w += 1;
                            }
                            if ao.kind == 2 && m::is_vreg(ao.reg) {
                                o_r += 1;
                            }
                        } else if ao.kind == 0 || ao.kind == 4 {
                            if m::is_vreg(ao.reg) {
                                let p = if o_r == 0 {
                                    ins.src0
                                } else if o_r == 1 {
                                    ins.src1
                                } else if o_r == 2 {
                                    ins.src2
                                } else {
                                    ins.base
                                };
                                mf.asm_ops.index_mut(oi).reg = p;
                                o_r += 1;
                            }
                        }
                    }
                }

                // Skip nop self-copy after RA.
                if ins.op == m::AI_COPY && ins.dst == ins.src0 && (ins.fl & m::AIF_NO_COALESCE) == 0 {
                    // Still emit post-stores below.
                } else {
                    out_insts.push(ins);
                }
            }

            // Phase 3: EDIT_STORE after instruction (runs even on dead/deleted insts).
            for k in a0..a1 {
                let ei = if sorted {
                    k
                } else {
                    (order[k] & 0xFFFFFFFF) as usize
                };
                if ra_res.edits[ei].kind == gra::EDIT_STORE {
                    if !emit_edit_inst(mf, ra_res, ra_res.edits[ei], line_idx, &mut out_insts) {
                        return false;
                    }
                }
            }
        }
        mf.blocks.index_mut(b).lo = new_lo;
        mf.blocks.index_mut(b).hi = out_insts.len() as u32;
    }

    // Final invariant check: no live instruction holds a virtual register.
    for i in 0..out_insts.len() {
        let ins = out_insts[i];
        if (ins.fl & m::AIF_DEAD) != 0 {
            continue;
        }
        if m::is_vreg(ins.dst) || m::is_vreg(ins.dst2) || m::is_vreg(ins.src0) || m::is_vreg(ins.src1) || m::is_vreg(
            ins.src2,
        ) || m::is_vreg(ins.base) || m::is_vreg(ins.idx) {
            return false;
        }
    }

    mf.insts = out_insts;
    mf.num_slots = ra_res.num_slots;
    mf.slot_size.truncate(0);
    for s in 0..ra_res.slot_size.len() {
        mf.slot_size.push(ra_res.slot_size[s]);
    }
    mf.slot_off.truncate(0);
    for s in 0..ra_res.slot_off.len() {
        mf.slot_off.push(ra_res.slot_off[s]);
    }
    mf.spill_bytes = ra_res.spill_bytes;
    mf.used_csr = ra_res.used_csr;
    return true;
}

// ---- Stage 2: Post-RA ARM64 MIR Peepholes (`post_ra_opt`) ----

const fn inst_reads_mask(mf: &m::MirFn, ins: &m::MInst) u64 {
    let mut rd: u64 = 0;
    if m::is_phys(ins.src0) {
        rd |= m::rbit(ins.src0);
    }
    if m::is_phys(ins.src1) {
        rd |= m::rbit(ins.src1);
    }
    if m::is_phys(ins.src2) {
        rd |= m::rbit(ins.src2);
    }
    if m::is_phys(ins.base) {
        rd |= m::rbit(ins.base);
    }
    if m::is_phys(ins.idx) {
        rd |= m::rbit(ins.idx);
    }
    if ins.op == m::AI_CALL || ins.op == m::AI_TAILCALL {
        if ins.imm_idx as usize < mf.calls.len() {
            rd |= mf.calls[ins.imm_idx as usize].arg_mask;
        }
    } else if ins.op == m::AI_INTRIN {
        if ins.imm_idx as usize < mf.intrins.len() {
            rd |= mf.intrins[ins.imm_idx as usize].arg_mask;
        }
    } else if ins.op == m::AI_RET {
        rd |= mf.ret_mask;
    } else if ins.op == m::AI_ASM && ins.imm_idx as usize < mf.asms.len() {
        let ma = mf.asms[ins.imm_idx as usize];
        for oi in ma.op_off as usize..(ma.op_off + ma.op_len) as usize {
            let ao = mf.asm_ops[oi];
            if (ao.kind == 0 || ao.kind == 2 || ao.kind == 4) && m::is_phys(ao.reg) {
                rd |= m::rbit(ao.reg);
            }
        }
    }
    return rd;
}

const fn inst_writes_mask(mf: &m::MirFn, ins: &m::MInst) u64 {
    let mut wr: u64 = 0;
    if m::is_phys(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
        wr |= m::rbit(ins.dst);
    }
    if m::is_phys(ins.dst2) {
        wr |= m::rbit(ins.dst2);
    }
    if (ins.fl & m::AIF_POST_IDX) != 0 && m::is_phys(ins.base) {
        wr |= m::rbit(ins.base);
    }
    if ins.op == m::AI_CALL {
        if ins.imm_idx as usize < mf.calls.len() {
            let mc = mf.calls[ins.imm_idx as usize];
            wr |= mc.ret_mask | mc.clob_mask;
        } else {
            wr = A64_PHYS_MASK;
        }
    } else if ins.op == m::AI_TAILCALL {
        wr = 0;
    } else if ins.op == m::AI_INTRIN {
        if ins.imm_idx as usize < mf.intrins.len() {
            let mi = mf.intrins[ins.imm_idx as usize];
            wr |= mi.ret_mask | mi.clob_mask;
        }
    } else if ins.op == m::AI_SYMADDR && (ins.sub == m::SYM_TLV_MACHO || ins.sub == m::SYM_TLSDESC_ELF) {
        wr |= m::rbit(0) | m::rbit(a::IP0) | m::rbit(a::IP1) | m::rbit(a::LR);
    } else if ins.op == m::AI_MEMCPY || ins.op == m::AI_MEMSET || ins.op == m::AI_MEM_COPY_SLOTS || ins.op == m::AI_VAARG {
        wr |= m::rbit(a::IP0) | m::rbit(a::IP1) | m::rbit(m::FP_BASE + 30) | m::rbit(m::FP_BASE + 31);
    } else if ins.op == m::AI_LD3 {
        wr |= m::rbit(m::FP_BASE) | m::rbit(m::FP_BASE + 1) | m::rbit(m::FP_BASE + 2);
    } else if ins.op == m::AI_MASKED_MEM || ins.op == m::AI_ATOMIC || ins.op == m::AI_VASTART || ins.op == m::AI_CANARY_ST || ins.op == m::AI_CANARY_CHK || ins.op == m::AI_DIT_ON || ins.op == m::AI_DIT_OFF {
        wr |= m::rbit(a::IP0) | m::rbit(a::IP1);
    } else if ins.op == m::AI_ASM && ins.imm_idx as usize < mf.asms.len() {
        let ma = mf.asms[ins.imm_idx as usize];
        wr |= ma.clob_mask;
        for oi in ma.op_off as usize..(ma.op_off + ma.op_len) as usize {
            let ao = mf.asm_ops[oi];
            if (ao.kind == 1 || ao.kind == 2) && m::is_phys(ao.reg) {
                wr |= m::rbit(ao.reg);
            }
        }
    }
    return wr;
}

const fn is_pure_def(ins: &m::MInst) bool {
    if (ins.fl & (m::AIF_VOLATILE | m::AIF_WFLAGS)) != 0 {
        return false;
    }
    return ins.op == m::AI_COPY || ins.op == m::AI_MOVI || ins.op == m::AI_FMOVI || ins.op == m::AI_ADROFF || ins.op == m::AI_SYMADDR && ins.sub != m::SYM_TLV_MACHO && ins.sub != m::SYM_TLSDESC_ELF || ins.op == m::AI_SPILL_LD || ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) == 0;
}

const fn is_retargetable_def(ins: &m::MInst) bool {
    if (ins.fl & (m::AIF_VOLATILE | m::AIF_WFLAGS | m::AIF_POST_IDX | m::AIF_TIED)) != 0 {
        return false;
    }
    return ins.op == m::AI_SYMADDR && ins.sub != m::SYM_TLV_MACHO && ins.sub != m::SYM_TLSDESC_ELF || ins.op == m::AI_MOVI || ins.op == m::AI_FMOVI || ins.op == m::AI_ADROFF || ins.op == m::AI_SPILL_LD || ins.op == m::AI_COPY && (ins.fl & m::AIF_NO_COALESCE) == 0 || ins.op == m::AI_LOAD || ins.op == m::AI_LOAD_IX || ins.op == m::AI_LOAD_SYM || ins.op == m::AI_RAW && (ins.sub & (m::RAW_RD | m::RAW_RD_TIED | m::RAW_NO_WR | m::RAW_DST_RT2)) == m::RAW_RD;
}

/// Post-RA MIR peepholes on `mf`:
/// 1. Cross-block + diamond-merge copy propagation, spill store-to-load forwarding, and
///    64-bit `AI_MOVI` / pure `AI_SYMADDR` / `AI_ADROFF` materialization CSE.
/// 2. Backward CFG spill-slot liveness (128 slots, across loop backedges) for global dead
///    spill-store elimination.
/// 3. Backward physical-register liveness for dead pure-instruction elimination.
pub(package) fn post_ra_opt(mf: &mut m::MirFn, _cfg: &m::MirCfg) {
    let nb = mf.blocks.len();
    if nb == 0 || mf.insts.len() == 0 {
        return;
    }

    // Build predecessor lists for forward cross-block intersection.
    let mut pred_cnt = Vector::<u32>::new();
    pred_cnt.resize_default(nb);
    let mut pred_off = Vector::<u32>::new();
    pred_off.resize_default(nb + 1);
    let mut pred_list = Vector::<u32>::new();
    for b in 0..nb {
        let blk = mf.blocks[b];
        if blk.succ0 as usize < nb {
            pred_cnt[blk.succ0 as usize] += 1;
        }
        if blk.succ1 as usize < nb && blk.succ1 != blk.succ0 {
            pred_cnt[blk.succ1 as usize] += 1;
        }
        if blk.lo < blk.hi {
            let last = mf.insts[blk.hi as usize - 1];
            if last.op == m::AI_JTBL && last.imm_idx as usize < mf.jtbls.len() {
                let jt = mf.jtbls[last.imm_idx as usize];
                for ti in jt.tgt_off as usize..(jt.tgt_off + jt.tgt_len) as usize {
                    let tb = mf.jt_targets[ti] as usize;
                    if tb < nb {
                        pred_cnt[tb] += 1;
                    }
                }
                if jt.def_blk as usize < nb {
                    pred_cnt[jt.def_blk as usize] += 1;
                }
            }
        }
    }
    let mut acc: u32 = 0;
    for b in 0..nb {
        pred_off[b] = acc;
        acc += pred_cnt[b];
    }
    pred_off[nb] = acc;
    pred_list.resize_default(acc as usize);
    let mut cur_p = Vector::<u32>::new();
    cur_p.resize_default(nb);
    for b in 0..nb {
        cur_p[b] = pred_off[b];
    }
    for b in 0..nb {
        let blk = mf.blocks[b];
        if blk.succ0 as usize < nb {
            let s = blk.succ0 as usize;
            pred_list[cur_p[s] as usize] = b as u32;
            cur_p[s] += 1;
        }
        if blk.succ1 as usize < nb && blk.succ1 != blk.succ0 {
            let s = blk.succ1 as usize;
            pred_list[cur_p[s] as usize] = b as u32;
            cur_p[s] += 1;
        }
        if blk.lo < blk.hi {
            let last = mf.insts[blk.hi as usize - 1];
            if last.op == m::AI_JTBL && last.imm_idx as usize < mf.jtbls.len() {
                let jt = mf.jtbls[last.imm_idx as usize];
                for ti in jt.tgt_off as usize..(jt.tgt_off + jt.tgt_len) as usize {
                    let tb = mf.jt_targets[ti] as usize;
                    if tb < nb {
                        pred_list[cur_p[tb] as usize] = b as u32;
                        cur_p[tb] += 1;
                    }
                }
                if jt.def_blk as usize < nb {
                    let tb = jt.def_blk as usize;
                    pred_list[cur_p[tb] as usize] = b as u32;
                    cur_p[tb] += 1;
                }
            }
        }
    }

    // Pass 1: Forward spill-slot forwarding + cross-block diamond-merge materialization CSE.
    let nslots = mf.num_slots as usize;
    let track_slots = if nslots <= 128 {
        nslots
    } else {
        128
    };
    let mut end_mat = Vector::<u64>::new();
    end_mat.resize_default(nb * 64);
    let mut end_valid = Vector::<bool>::new();
    end_valid.resize_default(nb);
    let mut zero_edge_blk = Vector::<u32>::new();
    let mut zero_edge_reg = Vector::<u8>::new();
    let mut zero_edge_sz = Vector::<u8>::new();
    fill(&mut zero_edge_blk, nb, m::NONE_BLK);
    fill(&mut zero_edge_reg, nb, 32u8);
    fill(&mut zero_edge_sz, nb, 0u8);
    let mut slot_reg = Vector::<u32>::new();
    slot_reg.resize_default(track_slots);
    let mut slot_sz = Vector::<u8>::new();
    slot_sz.resize_default(track_slots);
    let mut fp_rodata = Vector::<(u8, u64, u64)>::new();

    for b in 0..nb {
        let mut mat_key: [u64; 64] = [0; 64];
        let mut copy_of: [u32; 64] = [m::NO_REG; 64];
        let mut copy_sz: [u8; 64] = [0; 64];
        for s in 0..track_slots {
            slot_reg[s] = m::NO_REG;
            slot_sz[s] = 0;
        }

        // Intersect `mat_key` across all preceding predecessors (skipping backedges where pred >= b).
        let pc = pred_cnt[b] as usize;
        if pc >= 1 && b > 0 {
            let p0 = pred_off[b] as usize;
            let mut all_ready = true;
            for pi in 0..pc {
                let pb = pred_list[p0 + pi] as usize;
                if pb >= b || !end_valid[pb] {
                    all_ready = false;
                    break;
                }
            }
            if all_ready {
                let pb0 = pred_list[p0] as usize;
                for r in 0..64usize {
                    mat_key[r] = end_mat[pb0 * 64 + r];
                }
                for pi in 1..pc {
                    let pb = pred_list[p0 + pi] as usize;
                    for r in 0..64usize {
                        if mat_key[r] != end_mat[pb * 64 + r] {
                            mat_key[r] = 0;
                        }
                    }
                }
                if pc == 1 && zero_edge_blk[pb0] == b as u32 && zero_edge_reg[pb0] < 31 {
                    mat_key[zero_edge_reg[pb0] as usize] = if zero_edge_sz[pb0] == 8 {
                        pr::mat_const_key(0)
                    } else {
                        pr::mat_const_key(0) ^ 1u64
                    };
                }
            }
        }

        let blk = mf.blocks[b];
        let lo = blk.lo as usize;
        let hi = blk.hi as usize;
        for i in lo..hi {
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }

            // 1a. Delete redundant self-copy (`mov x, x` / `mov v, v`) and reverse/duplicate copies
            // (`mov x19, x0; mov x0, x19` -> kill the second copy when `copy_of` proves equality).
            if ins.op == m::AI_COPY && (ins.sz != 4 || (ins.fl & m::AIF_NO_COALESCE) == 0) {
                if ins.dst == ins.src0 {
                    mf.insts.index_mut(i).fl |= m::AIF_DEAD;
                    continue;
                }
                if ins.dst < 64 && ins.src0 < 64 {
                    let d = ins.dst as usize;
                    let s = ins.src0 as usize;
                    let same_val = copy_of[s] == ins.dst && copy_sz[s] >= ins.sz || copy_of[d] == ins.src0 && copy_sz[d] >= ins.sz || copy_of[s] < 64 && copy_of[s] == copy_of[d] && copy_sz[s] >= ins.sz && copy_sz[d] >= ins.sz;
                    if same_val {
                        mf.insts.index_mut(i).fl |= m::AIF_DEAD;
                        continue;
                    }
                }
            }

            // 1b. Spill store-to-load forwarding & redundant reload elimination.
            if ins.op == m::AI_SPILL_LD && ins.disp >= 0 && ins.disp as usize < track_slots {
                let s = ins.disp as usize;
                let sr = slot_reg[s];
                let is_fp_ld = (ins.fl & m::AIF_FP) != 0;
                if sr < A64_PHYS_MAX && m::is_fp(sr) == is_fp_ld && slot_sz[s] >= ins.sz {
                    if sr == ins.dst {
                        mf.insts.index_mut(i).fl |= m::AIF_DEAD;
                        continue;
                    }
                    let mut cp = m::minit(m::AI_COPY, ins.sz);
                    cp.dst = ins.dst;
                    cp.src0 = sr;
                    cp.fl = ins.fl & m::AIF_FP;
                    cp.line_idx = ins.line_idx;
                    mf.insts[i] = cp;
                }
            }

            // 1c. Materialization CSE (`AI_MOVI` multi-word + zero self-kill, `AI_FMOVI` zero + rodata,
            // pure `AI_SYMADDR`, `AI_ADROFF`).
            let mut mkey: u64 = 0;
            let mut self_only = false;
            if ins.op == m::AI_MOVI && m::is_gp(ins.dst) {
                let v = imm_of(mf, &ins) as u64;
                if v == 0 {
                    mkey = pr::mat_const_key(0);
                    self_only = true;
                } else if v > 0xFFFFu64 {
                    mkey = pr::mat_const_key(
                        if ins.sz == 8 {
                            v
                        } else {
                            v & 0xFFFFFFFFu64
                        },
                    );
                }
            } else if ins.op == m::AI_FMOVI && m::is_fp(ins.dst) {
                let w0 = if ins.imm_idx != m::NO_REG && ins.imm_idx as usize < mf.imm_pool.len() {
                    mf.imm_pool[ins.imm_idx as usize] as u64
                } else {
                    0u64
                };
                let w1 = if ins.sz == 16 && ins.imm_idx != m::NO_REG && ins.imm_idx as usize + 1 < mf.imm_pool.len() {
                    mf.imm_pool[ins.imm_idx as usize + 1] as u64
                } else {
                    0u64
                };
                if w0 == 0 && w1 == 0 {
                    mkey = 1u64;
                    self_only = true;
                } else if fconst_is_rodata(ins.sz, w0, w1) {
                    let mut fp_id = fp_rodata.len();
                    for fi in 0..fp_rodata.len() {
                        let e = fp_rodata[fi];
                        if e.0 == ins.sz && e.1 == w0 && e.2 == w1 {
                            fp_id = fi;
                            break;
                        }
                    }
                    if fp_id == fp_rodata.len() && fp_rodata.len() < 256 {
                        fp_rodata.push((ins.sz, w0, w1));
                    }
                    if fp_id < fp_rodata.len() {
                        mkey = 0x8000000000000000u64 | fp_id as u64 + 1u64;
                    }
                }
            } else if ins.op == m::AI_SYMADDR && (ins.sub == m::SYM_DIRECT || ins.sub == m::SYM_GOT || ins.sub == m::SYM_RODATA) && m::is_gp(
                ins.dst,
            ) && ins.disp as usize < mf.syms.len() {
                let ms = mf.syms[ins.disp as usize];
                let sid = if ms.lir_sym != NONE {
                    ms.lir_sym
                } else {
                    ms.obj_sym | 0x40000000u32
                };
                mkey = pr::mat_sym_key(sid ^ ins.sub as u32 << 28, ms.addend);
            } else if ins.op == m::AI_ADROFF && m::is_gp(ins.dst) && (ins.base == m::MEM_SP_SLOT || ins.base == m::MEM_ARG || ins.base == m::MEM_OUT || ins.base == m::MEM_SPILL || ins.base == a::SP || ins.base == a::FP) {
                mkey = pr::mat_const_key(ins.base as u64 << 32 | (ins.disp as u32) as u64) ^ 0x5A5A5A5A5A5A5A5Au64;
                if mkey == 0 {
                    mkey = 1;
                }
            }
            if mkey != 0 {
                let d = ins.dst as usize;
                let is_fp_dst = m::is_fp(ins.dst);
                let z_hit = self_only && !is_fp_dst && d < 31 && (mat_key[d] == pr::mat_const_key(0) || ins.sz == 4 && mat_key[d] == (pr::mat_const_key(
                    0,
                ) ^ 1u64));
                if (is_fp_dst && d < 64 || !is_fp_dst && d < 31) && (mat_key[d] == mkey || z_hit) {
                    mf.insts.index_mut(i).fl |= m::AIF_DEAD;
                    continue;
                }
                if !self_only {
                    let lo_r: usize = if is_fp_dst {
                        32
                    } else {
                        0
                    };
                    let hi_r: usize = if is_fp_dst {
                        64
                    } else {
                        31
                    };
                    let mut found: u32 = m::NO_REG;
                    for r in lo_r..hi_r {
                        if mat_key[r] == mkey {
                            found = r as u32;
                            break;
                        }
                    }
                    if found != m::NO_REG {
                        let mut cp = m::minit(
                            m::AI_COPY,
                            if is_fp_dst {
                                ins.sz
                            } else {
                                8u8
                            },
                        );
                        cp.dst = ins.dst;
                        cp.src0 = found;
                        cp.fl = if is_fp_dst {
                            m::AIF_FP
                        } else {
                            0u16
                        };
                        cp.line_idx = ins.line_idx;
                        mf.insts[i] = cp;
                    }
                }
            }

            // Re-read possibly rewritten instruction to update tracking state.
            let ins2 = mf.insts[i];
            if (ins2.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            let wr = inst_writes_mask(mf, &ins2);

            // Invalidate overwritten GP/FP mat_keys, copies, and spill-slot bindings.
            let mut wm = wr;
            while wm != 0 {
                let r = wm.trailing_zeros();
                wm &= wm - 1;
                if r < 64 {
                    mat_key[r] = 0;
                }
                copy_of[r] = m::NO_REG;
                copy_sz[r] = 0;
            }
            if ins2.op == m::AI_CALL {
                // Calls preserve only the low 64 bits of v8..v15, clobbering the upper 64 bits.
                for r in (m::FP_BASE + 8) as usize..(m::FP_BASE + 16) as usize {
                    mat_key[r] = 0;
                }
            }
            if wr != 0 {
                for r in 0..64usize {
                    let c = copy_of[r];
                    if c < 64 && (wr >> c as u64 & 1u64) != 0 {
                        copy_of[r] = m::NO_REG;
                        copy_sz[r] = 0;
                    }
                }
                for s in 0..track_slots {
                    let sr = slot_reg[s];
                    if sr < 64 && ((wr >> sr as u64 & 1u64) != 0 || ins2.op == m::AI_CALL && slot_sz[s] == 16 && sr >= m::FP_BASE + 8 && sr < m::FP_BASE + 16) {
                        slot_reg[s] = m::NO_REG;
                        slot_sz[s] = 0;
                    }
                }
            }

            // Record new facts.
            if mkey != 0 && (ins2.dst < 31 || m::is_fp(ins2.dst)) {
                mat_key[ins2.dst as usize] = mkey;
            } else if ins2.op == m::AI_COPY && ins2.dst < 64 && ins2.src0 < 64 && ins2.dst != ins2.src0 {
                if ins2.dst < 31 && ins2.src0 < 31 && ins2.sz == 8 {
                    mat_key[ins2.dst as usize] = mat_key[ins2.src0 as usize];
                } else if m::is_fp(ins2.dst) && m::is_fp(ins2.src0) && (ins2.sz == 16 || mat_key[ins2.src0 as usize] == 1u64) {
                    mat_key[ins2.dst as usize] = mat_key[ins2.src0 as usize];
                }
                let root = if copy_of[ins2.src0 as usize] < 64 && copy_sz[ins2.src0 as usize] >= ins2.sz {
                    copy_of[ins2.src0 as usize]
                } else {
                    ins2.src0
                };
                copy_of[ins2.dst as usize] = root;
                copy_sz[ins2.dst as usize] = ins2.sz;
            } else if ins2.op == m::AI_SPILL_ST && ins2.disp >= 0 && ins2.disp as usize < track_slots && ins2.src0 < 64 {
                slot_reg[ins2.disp as usize] = ins2.src0;
                slot_sz[ins2.disp as usize] = ins2.sz;
            } else if ins2.op == m::AI_SPILL_LD && ins2.disp >= 0 && ins2.disp as usize < track_slots && ins2.dst < 64 {
                slot_reg[ins2.disp as usize] = ins2.dst;
                slot_sz[ins2.disp as usize] = ins2.sz;
            }
        }

        // Record `cbz xR, tgt` / `cbnz xR, tgt` known-zero edge fact for single-pred target blocks.
        if lo < hi {
            let mut ti = hi;
            while ti > lo {
                ti -= 1;
                let tins = mf.insts[ti];
                if (tins.fl & m::AIF_DEAD) != 0 || tins.op == m::AI_JMP {
                    continue;
                }
                if tins.op == m::AI_CBZ && (tins.sz == 8 || tins.sz == 4) && tins.src0 < 31 {
                    let ztgt = if tins.sub == 0 {
                        tins.disp as u32
                    } else if blk.succ0 != tins.disp as u32 {
                        blk.succ0
                    } else {
                        blk.succ1
                    };
                    if ztgt as usize < nb {
                        zero_edge_blk[b] = ztgt;
                        zero_edge_reg[b] = tins.src0 as u8;
                        zero_edge_sz[b] = tins.sz;
                    }
                }
                break;
            }
        }
        for r in 0..64usize {
            end_mat[b * 64 + r] = mat_key[r];
        }
        end_valid[b] = true;
    }

    // Pass 2: Backward CFG spill-slot liveness (128 slots) -> global dead spill-store elimination.
    if track_slots > 0 {
        let mut suse0 = Vector::<u64>::new();
        let mut suse1 = Vector::<u64>::new();
        let mut sdef0 = Vector::<u64>::new();
        let mut sdef1 = Vector::<u64>::new();
        let mut sin0 = Vector::<u64>::new();
        let mut sin1 = Vector::<u64>::new();
        let mut sout0 = Vector::<u64>::new();
        let mut sout1 = Vector::<u64>::new();
        suse0.resize_default(nb);
        suse1.resize_default(nb);
        sdef0.resize_default(nb);
        sdef1.resize_default(nb);
        sin0.resize_default(nb);
        sin1.resize_default(nb);
        sout0.resize_default(nb);
        sout1.resize_default(nb);

        for b in 0..nb {
            let blk = mf.blocks[b];
            let mut u0: u64 = 0;
            let mut u1: u64 = 0;
            let mut d0: u64 = 0;
            let mut d1: u64 = 0;
            for i in blk.lo as usize..blk.hi as usize {
                let ins = mf.insts[i];
                if (ins.fl & m::AIF_DEAD) != 0 || ins.disp < 0 || ins.disp as usize >= track_slots {
                    continue;
                }
                let s = ins.disp as u32;
                if ins.op == m::AI_SPILL_LD {
                    if s < 64 {
                        u0 |= 1u64 << s as u64 & ~d0;
                    } else {
                        u1 |= 1u64 << (s - 64) as u64 & ~d1;
                    }
                } else if ins.op == m::AI_SPILL_ST {
                    if s < 64 {
                        d0 |= 1u64 << s as u64;
                    } else {
                        d1 |= 1u64 << (s - 64) as u64;
                    }
                }
            }
            suse0[b] = u0;
            suse1[b] = u1;
            sdef0[b] = d0;
            sdef1[b] = d1;
            sin0[b] = u0;
            sin1[b] = u1;
        }
        let max_it = (nb * 2 + 16).min(256);
        let mut conv = false;
        for _ in 0..max_it {
            let mut changed = false;
            let mut b = nb;
            while b > 0 {
                b -= 1;
                let blk = mf.blocks[b];
                let mut o0: u64 = 0;
                let mut o1: u64 = 0;
                if blk.succ0 as usize < nb {
                    o0 |= sin0[blk.succ0 as usize];
                    o1 |= sin1[blk.succ0 as usize];
                }
                if blk.succ1 as usize < nb {
                    o0 |= sin0[blk.succ1 as usize];
                    o1 |= sin1[blk.succ1 as usize];
                }
                if blk.lo < blk.hi {
                    let last = mf.insts[blk.hi as usize - 1];
                    if last.op == m::AI_JTBL && last.imm_idx as usize < mf.jtbls.len() {
                        let jt = mf.jtbls[last.imm_idx as usize];
                        for ti in jt.tgt_off as usize..(jt.tgt_off + jt.tgt_len) as usize {
                            let tb = mf.jt_targets[ti] as usize;
                            if tb < nb {
                                o0 |= sin0[tb];
                                o1 |= sin1[tb];
                            }
                        }
                        if jt.def_blk as usize < nb {
                            o0 |= sin0[jt.def_blk as usize];
                            o1 |= sin1[jt.def_blk as usize];
                        }
                    }
                }
                sout0[b] = o0;
                sout1[b] = o1;
                let i0 = suse0[b] | o0 & ~sdef0[b];
                let i1 = suse1[b] | o1 & ~sdef1[b];
                if i0 != sin0[b] || i1 != sin1[b] {
                    sin0[b] = i0;
                    sin1[b] = i1;
                    changed = true;
                }
            }
            if !changed {
                conv = true;
                break;
            }
        }
        if conv {
            for b in 0..nb {
                let blk = mf.blocks[b];
                let mut l0 = sout0[b];
                let mut l1 = sout1[b];
                let mut i = blk.hi as usize;
                while i > blk.lo as usize {
                    i -= 1;
                    let ins = mf.insts[i];
                    if (ins.fl & m::AIF_DEAD) != 0 || ins.disp < 0 || ins.disp as usize >= track_slots {
                        continue;
                    }
                    let s = ins.disp as u32;
                    if ins.op == m::AI_SPILL_ST {
                        let live = if s < 64 {
                            (l0 >> s as u64 & 1u64) != 0
                        } else {
                            (l1 >> (s - 64) as u64 & 1u64) != 0
                        };
                        if !live {
                            mf.insts.index_mut(i).fl |= m::AIF_DEAD;
                        } else if s < 64 {
                            l0 &= ~(1u64 << s as u64);
                        } else {
                            l1 &= ~(1u64 << (s - 64) as u64);
                        }
                    } else if ins.op == m::AI_SPILL_LD {
                        if s < 64 {
                            l0 |= 1u64 << s as u64;
                        } else {
                            l1 |= 1u64 << (s - 64) as u64;
                        }
                    }
                }
            }
        }
    }

    // Pass 3: Backward physical-register liveness -> delete dead pure instructions.
    let mut use_b = Vector::<u64>::new();
    let mut def_b = Vector::<u64>::new();
    let mut live_in = Vector::<u64>::new();
    let mut live_out = Vector::<u64>::new();
    use_b.resize_default(nb);
    def_b.resize_default(nb);
    live_in.resize_default(nb);
    live_out.resize_default(nb);
    for b in 0..nb {
        let blk = mf.blocks[b];
        let mut ub: u64 = 0;
        let mut db: u64 = 0;
        for i in blk.lo as usize..blk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            let rd = inst_reads_mask(mf, &ins);
            ub |= rd & ~db;
            db |= inst_writes_mask(mf, &ins);
        }
        use_b[b] = ub;
        def_b[b] = db;
        live_in[b] = ub;
    }
    let max_it2 = (nb * 2 + 16).min(256);
    let mut conv2 = false;
    for _ in 0..max_it2 {
        let mut changed = false;
        let mut b = nb;
        while b > 0 {
            b -= 1;
            let blk = mf.blocks[b];
            let mut lo_m: u64 = 0;
            if blk.succ0 as usize < nb {
                lo_m |= live_in[blk.succ0 as usize];
            }
            if blk.succ1 as usize < nb {
                lo_m |= live_in[blk.succ1 as usize];
            }
            if blk.lo < blk.hi {
                let last = mf.insts[blk.hi as usize - 1];
                if last.op == m::AI_JTBL && last.imm_idx as usize < mf.jtbls.len() {
                    let jt = mf.jtbls[last.imm_idx as usize];
                    for ti in jt.tgt_off as usize..(jt.tgt_off + jt.tgt_len) as usize {
                        let tb = mf.jt_targets[ti] as usize;
                        if tb < nb {
                            lo_m |= live_in[tb];
                        }
                    }
                    if jt.def_blk as usize < nb {
                        lo_m |= live_in[jt.def_blk as usize];
                    }
                }
            }
            live_out[b] = lo_m;
            let li = use_b[b] | lo_m & ~def_b[b];
            if li != live_in[b] {
                live_in[b] = li;
                changed = true;
            }
        }
        if !changed {
            conv2 = true;
            break;
        }
    }
    if conv2 {
        let keep_mask = m::rbit(a::FP) | m::rbit(a::LR) | m::rbit(a::SP);
        for b in 0..nb {
            let blk = mf.blocks[b];
            let mut live = live_out[b] | keep_mask;
            let mut i = blk.hi as usize;
            while i > blk.lo as usize {
                i -= 1;
                let ins = mf.insts[i];
                if (ins.fl & m::AIF_DEAD) != 0 {
                    continue;
                }
                if is_pure_def(&ins) && m::is_phys(ins.dst) && ins.dst2 == m::NO_REG && (live & m::rbit(ins.dst)) == 0 {
                    mf.insts.index_mut(i).fl |= m::AIF_DEAD;
                    continue;
                }
                // Backward copy retargeting: if `ins` is `dst = copy src0`, `src0` is dead after `ins`,
                // and the immediately preceding defining instruction of `src0` can write `dst` directly
                // without interfering with intervening instructions, retarget that def and delete `ins`.
                if ins.op == m::AI_COPY && (ins.fl & m::AIF_NO_COALESCE) == 0 && m::is_phys(ins.dst) && m::is_phys(
                    ins.src0,
                ) && ins.dst != ins.src0 && (live & m::rbit(ins.src0)) == 0 && ins.dst >= m::FP_BASE == ins.src0 >= m::FP_BASE && ins.dst != a::SP && ins.dst != a::FP && ins.dst != a::LR && ins.src0 != a::SP && ins.src0 != a::FP && ins.src0 != a::LR {
                    let sbit = m::rbit(ins.src0);
                    let dbit = m::rbit(ins.dst);
                    let both = sbit | dbit;
                    let mut j = i;
                    let mut steps: u32 = 0;
                    let mut folded = false;
                    while j > blk.lo as usize && steps < 8 {
                        j -= 1;
                        let def = mf.insts[j];
                        if (def.fl & m::AIF_DEAD) != 0 {
                            continue;
                        }
                        steps += 1;
                        if def.dst == ins.src0 {
                            let same_cls = (ins.fl & m::AIF_FP) != 0 == ((def.fl & m::AIF_FP) != 0);
                            let sz_ok = def.sz == ins.sz || (ins.fl & m::AIF_FP) == 0 && ins.sz == 8 && def.sz >= 1 && def.sz <= 4;
                            if is_retargetable_def(&def) && def.dst2 == m::NO_REG && same_cls && sz_ok && (inst_writes_mask(
                                mf,
                                &def,
                            ) & ~sbit) == 0 && (inst_reads_mask(mf, &def) & dbit) == 0 {
                                mf.insts.index_mut(j).dst = ins.dst;
                                mf.insts.index_mut(i).fl |= m::AIF_DEAD;
                                folded = true;
                            }
                            break;
                        }
                        if ((inst_reads_mask(mf, &def) | inst_writes_mask(mf, &def)) & both) != 0 {
                            break;
                        }
                    }
                    if folded {
                        continue;
                    }
                }
                let wr = inst_writes_mask(mf, &ins);
                let rd = inst_reads_mask(mf, &ins);
                live = live & ~wr | rd | keep_mask;
            }
        }
    }
    // Pass 4: Hoist identical leading `AI_COPY` from both single-predecessor targets of a conditional
    // branch into the branch block (right before the branch) when the destination is not read by the branch.
    let mut hoist_at = Vector::<u32>::new();
    let mut hoist_ins = Vector::<m::MInst>::new();
    fill(&mut hoist_at, nb, NONE);
    let mut any_hoist = false;
    for b in 0..nb {
        let blk = mf.blocks[b];
        let s0 = blk.succ0;
        let s1 = blk.succ1;
        if s0 as usize >= nb || s1 as usize >= nb || s0 == s1 || s0 as usize == b || s1 as usize == b {
            continue;
        }
        if pred_cnt[s0 as usize] != 1 || pred_cnt[s1 as usize] != 1 {
            continue;
        }
        // Find conditional branch instruction in `b`.
        let mut br_idx: usize = blk.hi as usize;
        let mut k = blk.hi as usize;
        while k > blk.lo as usize {
            k -= 1;
            let ins = mf.insts[k];
            if (ins.fl & m::AIF_DEAD) != 0 || ins.op == m::AI_JMP {
                continue;
            }
            if ins.op == m::AI_CBZ || ins.op == m::AI_TBZ || ins.op == m::AI_BCC {
                br_idx = k;
            }
            break;
        }
        if br_idx >= blk.hi as usize {
            continue;
        }
        // Follow a single-pred empty `AI_JMP` trampoline (e.g. an edge block whose self-copy was killed).
        let mut t0 = s0;
        let mut i0: usize = mf.blocks[t0 as usize].hi as usize;
        for q in mf.blocks[t0 as usize].lo as usize..mf.blocks[t0 as usize].hi as usize {
            if (mf.insts[q].fl & m::AIF_DEAD) == 0 {
                i0 = q;
                break;
            }
        }
        if i0 < mf.blocks[t0 as usize].hi as usize && mf.insts[i0].op == m::AI_JMP {
            let nxt = mf.insts[i0].disp as u32;
            if nxt as usize < nb && nxt != t0 && nxt != s1 && nxt as usize != b && pred_cnt[nxt as usize] == 1 && (mf.blocks[nxt as usize].flags & m::MBF_AFTER) == (blk.flags & m::MBF_AFTER) {
                t0 = nxt;
                i0 = mf.blocks[t0 as usize].hi as usize;
                for q in mf.blocks[t0 as usize].lo as usize..mf.blocks[t0 as usize].hi as usize {
                    if (mf.insts[q].fl & m::AIF_DEAD) == 0 {
                        i0 = q;
                        break;
                    }
                }
            }
        }
        let mut t1 = s1;
        let mut i1: usize = mf.blocks[t1 as usize].hi as usize;
        for q in mf.blocks[t1 as usize].lo as usize..mf.blocks[t1 as usize].hi as usize {
            if (mf.insts[q].fl & m::AIF_DEAD) == 0 {
                i1 = q;
                break;
            }
        }
        if i1 < mf.blocks[t1 as usize].hi as usize && mf.insts[i1].op == m::AI_JMP {
            let nxt = mf.insts[i1].disp as u32;
            if nxt as usize < nb && nxt != t1 && nxt != t0 && nxt as usize != b && pred_cnt[nxt as usize] == 1 && (mf.blocks[nxt as usize].flags & m::MBF_AFTER) == (blk.flags & m::MBF_AFTER) {
                t1 = nxt;
                i1 = mf.blocks[t1 as usize].hi as usize;
                for q in mf.blocks[t1 as usize].lo as usize..mf.blocks[t1 as usize].hi as usize {
                    if (mf.insts[q].fl & m::AIF_DEAD) == 0 {
                        i1 = q;
                        break;
                    }
                }
            }
        }
        if t0 == t1 || i0 >= mf.blocks[t0 as usize].hi as usize || i1 >= mf.blocks[t1 as usize].hi as usize {
            continue;
        }
        if (mf.blocks[t0 as usize].flags & m::MBF_AFTER) != (blk.flags & m::MBF_AFTER) || (mf.blocks[t1 as usize].flags & m::MBF_AFTER) != (blk.flags & m::MBF_AFTER) {
            continue;
        }
        let c0 = mf.insts[i0];
        let c1 = mf.insts[i1];
        if (c0.op == m::AI_COPY || c0.op == m::AI_MOVI) && c0.op == c1.op && c0.dst == c1.dst && c0.src0 == c1.src0 && c0.sz == c1.sz && c0.imm_idx == c1.imm_idx && (c0.fl & (m::AIF_FP | m::AIF_64)) == (c1.fl & (m::AIF_FP | m::AIF_64)) {
            let br = mf.insts[br_idx];
            if c0.dst != br.src0 && c0.dst != br.src1 {
                mf.insts.index_mut(i0).fl |= m::AIF_DEAD;
                mf.insts.index_mut(i1).fl |= m::AIF_DEAD;
                hoist_at[b] = br_idx as u32;
                hoist_ins.push(c0);
                any_hoist = true;
            }
        }
    }
    if any_hoist {
        let mut new_insts = Vector::<m::MInst>::with_capacity(mf.insts.len() + hoist_ins.len());
        let mut hi_cur: usize = 0;
        for b in 0..nb {
            let blk = mf.blocks[b];
            let nlo = new_insts.len() as u32;
            let hat = hoist_at[b];
            for i in blk.lo as usize..blk.hi as usize {
                if hat != NONE && i == hat as usize {
                    new_insts.push(hoist_ins[hi_cur]);
                    hi_cur += 1;
                }
                new_insts.push(mf.insts[i]);
            }
            mf.blocks.index_mut(b).lo = nlo;
            mf.blocks.index_mut(b).hi = new_insts.len() as u32;
        }
        mf.insts = new_insts;
    }

    // Pass 5: Pair separated adjacent-slot GP `AI_SPILL_LD`s that reuse the same destination register
    // by renaming the first reload + its intervening uses to a free caller-saved scratch register
    // and moving the second reload adjacent so `emit` emits a single `ldp`.
    if conv2 && mf.num_slots >= 2 {
        let mut s_off = Vector::<u32>::new();
        s_off.resize_default(mf.num_slots as usize);
        let mut cur_o: u32 = 0;
        for s in 0..mf.num_slots as usize {
            let sz = mf.slot_size[s] as u32;
            let al = if sz >= 16 {
                16u32
            } else {
                8u32
            };
            cur_o = cur_o + al - 1 & ~(al - 1);
            s_off[s] = cur_o;
            cur_o += if sz < 8 {
                8u32
            } else {
                sz
            };
        }
        let scratch_pool: u64 = 0xFFFFu64;
        for b in 0..nb {
            let blk = mf.blocks[b];
            let lo = blk.lo as usize;
            let hi = blk.hi as usize;
            // Compute per-instruction live-after mask in block `b`.
            let len = hi - lo;
            if len < 3 || len > 512 {
                continue;
            }
            let mut live_after = Vector::<u64>::new();
            live_after.resize_default(len);
            let mut lv_m = live_out[b] | m::rbit(a::FP) | m::rbit(a::LR) | m::rbit(a::SP);
            let mut idx = len;
            while idx > 0 {
                idx -= 1;
                live_after[idx] = lv_m;
                let ins = mf.insts[lo + idx];
                if (ins.fl & m::AIF_DEAD) != 0 {
                    continue;
                }
                let wr = inst_writes_mask(mf, &ins);
                let rd = inst_reads_mask(mf, &ins);
                lv_m = lv_m & ~wr | rd;
            }
            for i in 0..len {
                let a_ins = mf.insts[lo + i];
                if (a_ins.fl & (m::AIF_DEAD | m::AIF_FP)) != 0 || a_ins.op != m::AI_SPILL_LD || a_ins.sz != 8 || a_ins.dst >= 31 || a_ins.disp < 0 || a_ins.disp as usize >= s_off.len() {
                    continue;
                }
                let r1 = a_ins.dst;
                let oa = s_off[a_ins.disp as usize];
                let lim = (i + 8).min(len);
                let mut busy = live_after[i] | m::rbit(r1);
                let mut mid_rw: u64 = 0;
                let mut ok_mid = true;
                for j in i + 1..lim {
                    let b_ins = mf.insts[lo + j];
                    if (b_ins.fl & m::AIF_DEAD) != 0 {
                        continue;
                    }
                    if b_ins.op == m::AI_SPILL_LD && (b_ins.fl & m::AIF_FP) == 0 && b_ins.sz == 8 && b_ins.dst < 31 && b_ins.disp >= 0 && b_ins.disp as usize < s_off.len() {
                        let ob = s_off[b_ins.disp as usize];
                        if (ob == oa + 8 || oa == ob + 8) && j > i + 1 && ok_mid {
                            if b_ins.dst != r1 {
                                if (mid_rw & m::rbit(b_ins.dst)) == 0 {
                                    // `b_ins.dst` is untouched in `i+1..j`: hoist `b_ins` right after `lo + i`.
                                    let mut k = j;
                                    while k > i + 1 {
                                        mf.insts[lo + k] = mf.insts[lo + k - 1];
                                        k -= 1;
                                    }
                                    mf.insts[lo + i + 1] = b_ins;
                                    break;
                                }
                            } else {
                                let avail = scratch_pool & ~(busy | live_after[j]);
                                if avail != 0 {
                                    let rf = avail.trailing_zeros() as u32;
                                    // Rename `r1 -> rf` in `lo + i` and in all intervening instructions `i+1..j`.
                                    mf.insts.index_mut(lo + i).dst = rf;
                                    for k in i + 1..j {
                                        let mut mid = mf.insts[lo + k];
                                        if (mid.fl & m::AIF_DEAD) != 0 {
                                            continue;
                                        }
                                        if mid.src0 == r1 {
                                            mid.src0 = rf;
                                        }
                                        if mid.src1 == r1 {
                                            mid.src1 = rf;
                                        }
                                        if mid.src2 == r1 {
                                            mid.src2 = rf;
                                        }
                                        if mid.base == r1 {
                                            mid.base = rf;
                                        }
                                        if mid.idx == r1 {
                                            mid.idx = rf;
                                        }
                                        if mid.dst == r1 {
                                            mid.dst = rf;
                                        }
                                        mf.insts[lo + k] = mid;
                                    }
                                    // Move `b_ins` immediately after `lo + i` (shifting `i+1..j` down by 1).
                                    let mut k = j;
                                    while k > i + 1 {
                                        mf.insts[lo + k] = mf.insts[lo + k - 1];
                                        k -= 1;
                                    }
                                    mf.insts[lo + i + 1] = b_ins;
                                    break;
                                }
                            }
                        }
                        break;
                    }
                    let opj = b_ins.op;
                    if opj != m::AI_RAW && opj != m::AI_COPY && opj != m::AI_MOVI && opj != m::AI_ADROFF {
                        ok_mid = false;
                        break;
                    }
                    if (b_ins.fl & (m::AIF_VOLATILE | m::AIF_WFLAGS | m::AIF_RFLAGS)) != 0 {
                        ok_mid = false;
                        break;
                    }
                    let rw = inst_reads_mask(mf, &b_ins) | inst_writes_mask(mf, &b_ins);
                    busy |= rw;
                    mid_rw |= rw;
                }
            }
        }
    }

    // Pass 6: Fold `AI_LOAD`/`AI_LDP [xB, #0]` + `add/sub xB, xB, #delta` (no intervening use/def of `xB`)
    // into post-indexed `AI_LOAD`/`AI_LDP [xB], #delta` (works at all optimization levels).
    for b in 0..nb {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        for i in lo..hi {
            let ins = mf.insts[i];
            if (ins.fl & (m::AIF_DEAD | m::AIF_VOLATILE | m::AIF_POST_IDX)) != 0 {
                continue;
            }
            if ins.op != m::AI_LOAD && ins.op != m::AI_LDP {
                continue;
            }
            if ins.disp != 0 || ins.base >= 31 {
                continue;
            }
            let base = ins.base;
            let is_fp = (ins.fl & m::AIF_FP) != 0;
            if !is_fp && (ins.dst == base || ins.op == m::AI_LDP && ins.dst2 == base) {
                continue;
            }
            let bbit = m::rbit(base);
            let lim = (i + 12).min(hi);
            for j in i + 1..lim {
                let mj = mf.insts[j];
                if (mj.fl & m::AIF_DEAD) != 0 {
                    continue;
                }
                let mut has_delta = false;
                let mut delta: i32 = 0;
                if mj.op == m::AI_ADROFF && (mj.fl & (m::AIF_WFLAGS | m::AIF_RFLAGS | m::AIF_VOLATILE)) == 0 && mj.dst == base && mj.base == base && mj.disp != 0 {
                    has_delta = true;
                    delta = mj.disp;
                } else if mj.op == m::AI_RAW && mj.sub == (m::RAW_RD | m::RAW_RN) && (mj.fl & (m::AIF_WFLAGS | m::AIF_RFLAGS | m::AIF_VOLATILE)) == 0 && mj.dst == base && mj.src0 == base {
                    let is_add = (mj.imm_idx & 0xFFC003FF) == 0x91000000;
                    let is_sub = (mj.imm_idx & 0xFFC003FF) == 0xD1000000;
                    if is_add || is_sub {
                        let imm12 = (mj.imm_idx >> 10 & 0xFFF) as i32;
                        delta = if is_sub {
                            -imm12
                        } else {
                            imm12
                        };
                        has_delta = true;
                    }
                }
                if has_delta {
                    let ok = if ins.op == m::AI_LOAD {
                        delta >= -256 && delta <= 255
                    } else {
                        let sz_i = ins.sz as i32;
                        sz_i >= 4 && delta % sz_i == 0 && delta >= -64 * sz_i && delta <= 63 * sz_i
                    };
                    if ok {
                        mf.insts.index_mut(i).disp = delta;
                        mf.insts.index_mut(i).fl |= m::AIF_POST_IDX;
                        mf.insts.index_mut(j).fl |= m::AIF_DEAD;
                    }
                    break;
                }
                let opj = mj.op;
                if opj == m::AI_CALL || opj == m::AI_TAILCALL || opj == m::AI_ASM || opj == m::AI_INTRIN || opj == m::AI_JMP || opj == m::AI_BCC || opj == m::AI_CBZ || opj == m::AI_TBZ || opj == m::AI_JTBL || opj == m::AI_RET || opj == m::AI_TRAP {
                    break;
                }
                if ((inst_reads_mask(mf, &mj) | inst_writes_mask(mf, &mj)) & bbit) != 0 {
                    break;
                }
            }
        }
    }
}

struct EmitCtx<'a> {
    mf: &'a m::MirFn,
    cr: &'a mut place::Core,
    code: &'a mut Vector<u32>,
    cjt_hdr: &'a mut Vector<u64>,
    cjt_meta: &'a mut Vector<u64>,
    cjt_ent: &'a mut Vector<u32>,
    call_at: &'a mut Vector<u32>,
    call_rd: &'a mut Vector<u64>,
    call_clob: &'a mut Vector<u64>,
    noret_rels: &'a mut Vector<u32>,
    const_rels: &'a mut Vector<u64>,
    const_argm: &'a mut Vector<u64>,
    vol_ranges: &'a mut Vector<u64>,
    no_ldp: &'a mut Vector<u32>,
    cfg: &'a m::MirCfg,
    fp_zero_mask: u32,
    warm_uses_stack: bool,
    warm_uses_fp: bool,
    in_warm: bool,
}

pub(package) const fn movi_imm(k: u64) u32 {
    return (k as u32 >> 5 & 7) << 16 | (k as u32 & 31) << 5;
}

/// Encode a 1-instruction AdvSIMD `MOVI`/`MVNI`/`FMOV` splat (without `rd`) for an
/// 8-byte or 16-byte constant `(w0, w1)`, or `0xFFFFFFFF` if `.rodata` / GPR pair is needed.
pub(package) const fn movi_vec_word(sz: u8, w0: u64, w1: u64) u32 {
    if sz != 8 && sz != 16 {
        return 0xFFFFFFFF;
    }
    if sz == 16 && w0 != w1 {
        return 0xFFFFFFFF;
    }
    let q = sz == 16;
    let qb: u32 = ast::pick(q, 1u32 << 30, 0u32);
    let w = w0;
    let lo = w & 0xFF;
    if w == lo * 0x0101010101010101u64 {
        return 0x0F00E400u32 | qb | movi_imm(lo);
    }
    let mut m: u64 = 0;
    let mut mask = true;
    for k in 0..8u64 {
        let x = w >> 8 * k & 0xFF;
        mask = mask && (x == 0 || x == 0xFF);
        m |= (x & 1) << k;
    }
    if mask {
        return 0x2F00E400u32 | qb | movi_imm(m);
    }
    let w32 = w & 0xFFFFFFFFu64;
    if w == (w32 << 32 | w32) {
        for p in 0..4u64 {
            if (w32 & ~(0xFFu64 << 8 * p)) == 0 {
                return 0x0F000400u32 | qb | p as u32 * 2 << 12 | movi_imm(w32 >> 8 * p);
            }
        }
        let nw32 = ~w32 & 0xFFFFFFFFu64;
        for p in 0..4u64 {
            if (nw32 & ~(0xFFu64 << 8 * p)) == 0 {
                return 0x2F000400u32 | qb | p as u32 * 2 << 12 | movi_imm(nw32 >> 8 * p);
            }
        }
        if (w32 & 0xFFFF00FFu64) == 0xFFu64 {
            return 0x0F00C400u32 | qb | movi_imm(w32 >> 8 & 0xFF);
        }
        if (w32 & 0xFF00FFFFu64) == 0xFFFFu64 {
            return 0x0F00D400u32 | qb | movi_imm(w32 >> 16 & 0xFF);
        }
        if (nw32 & 0xFFFF00FFu64) == 0xFFu64 {
            return 0x2F00C400u32 | qb | movi_imm(nw32 >> 8 & 0xFF);
        }
        if (nw32 & 0xFF00FFFFu64) == 0xFFFFu64 {
            return 0x2F00D400u32 | qb | movi_imm(nw32 >> 16 & 0xFF);
        }
        let fi32 = a::fp_imm8(false, w32);
        if fi32 != 0xFFFFFFFF {
            return 0x0F00F400u32 | qb | movi_imm(fi32);
        }
    }
    let w16 = w & 0xFFFFu64;
    if w == w16 * 0x0001000100010001u64 {
        for p in 0..2u64 {
            if (w16 & ~(0xFFu64 << 8 * p)) == 0 {
                return 0x0F008400u32 | qb | p as u32 * 2 << 12 | movi_imm(w16 >> 8 * p);
            }
        }
        let nw16 = ~w16 & 0xFFFFu64;
        for p in 0..2u64 {
            if (nw16 & ~(0xFFu64 << 8 * p)) == 0 {
                return 0x2F008400u32 | qb | p as u32 * 2 << 12 | movi_imm(nw16 >> 8 * p);
            }
        }
    }
    if q {
        let fi64 = a::fp_imm8(true, w);
        if fi64 != 0xFFFFFFFF {
            return 0x6F00F400u32 | movi_imm(fi64);
        }
    }
    return 0xFFFFFFFF;
}

/// Returns `true` when `emit_fconst(sz, w0, w1)` emits an `ADRP+LDR` `.rodata` load.
pub(package) const fn fconst_is_rodata(sz: u8, w0: u64, w1: u64) bool {
    if sz == 16 {
        return movi_vec_word(16, w0, w1) == 0xFFFFFFFF;
    }
    if sz == 8 {
        return a::fp_imm8(true, w0) == 0xFFFFFFFF && movi_vec_word(8, w0, w0) == 0xFFFFFFFF && mov_imm64_expensive(w0);
    }
    return false;
}

const fn mov_imm64_expensive(v: u64) bool {
    let mut zeros: u32 = 0;
    let mut ones: u32 = 0;
    for k in 0..4u32 {
        let h = v >> (16 * k) as u64 & 0xFFFF;
        if h == 0 {
            zeros += 1;
        } else if h == 0xFFFF {
            ones += 1;
        }
    }
    if 4 - zeros.max(ones) < 3 {
        return false;
    }
    if a::logical_imm(v, true) != 0xFFFFFFFF {
        return false;
    }
    for k in 0..4u32 {
        for j in 0..4u32 {
            let c = v & ~(0xFFFFu64 << (16 * k) as u64) | (v >> (16 * j) as u64 & 0xFFFF) << (16 * k) as u64;
            if j != k && a::logical_imm(c, true) != 0xFFFFFFFF {
                return false;
            }
        }
    }
    return true;
}

extend EmitCtx<'_> {
    fn put(self: &mut Self, w: u32) {
        self.code.push(w);
    }

    fn reloc(self: &mut Self, kind: u8, sym: u32, addend: i64) {
        self.cr.rels.push(place::CRel { at: self.code.len() as u32, kind: kind, sym: sym, addend: addend });
    }

    const fn note_base(self: &mut Self, base: u32) {
        if self.in_warm {
            if base == a::SP {
                self.warm_uses_stack = true;
            } else if base == a::FP {
                self.warm_uses_fp = true;
            }
        }
    }

    fn mov_imm(self: &mut Self, rd: u32, v0: u64, sf: bool) {
        let v = if sf {
            v0
        } else {
            v0 & 0xFFFFFFFFu64
        };
        let nh: u32 = ast::pick(sf, 4u32, 2u32);
        let mut zeros: u32 = 0;
        let mut ones: u32 = 0;
        for k in 0..nh {
            let h = v >> (16 * k) as u64 & 0xFFFF;
            if h == 0 {
                zeros += 1;
            } else if h == 0xFFFF {
                ones += 1;
            }
        }
        if zeros < nh - 1 && ones < nh - 1 {
            let li = a::logical_imm(v, sf);
            if li != 0xFFFFFFFF {
                self.put(a::logic_imm(sf, 1, rd, a::ZR, li));
                return;
            }
        }
        if sf && nh - zeros.max(ones) >= 3 {
            for k in 0..4u32 {
                let h = v >> (16 * k) as u64 & 0xFFFF;
                for j in 0..4u32 {
                    let c = v & ~(0xFFFFu64 << (16 * k) as u64) | (v >> (16 * j) as u64 & 0xFFFF) << (16 * k) as u64;
                    let li = a::logical_imm(c, true);
                    if j != k && li != 0xFFFFFFFF {
                        self.put(a::logic_imm(true, 1, rd, a::ZR, li));
                        self.put(a::movw(true, 3, rd, h as u32, k));
                        return;
                    }
                }
            }
        }
        let inv = ones > zeros;
        let skip: u64 = ast::pick(inv, 0xFFFFu64, 0u64);
        let mut first = true;
        for k in 0..nh {
            let h = v >> (16 * k) as u64 & 0xFFFF;
            if h == skip {
                continue;
            }
            if first {
                let imm = if inv {
                    ~h & 0xFFFF
                } else {
                    h
                };
                self.put(a::movw(sf, ast::pick(inv, 0u32, 2u32), rd, imm as u32, k));
                first = false;
            } else {
                self.put(a::movw(sf, 3, rd, h as u32, k));
            }
        }
        if first {
            self.put(a::movw(sf, ast::pick(inv, 0u32, 2u32), rd, 0, 0));
        }
    }

    fn add_off(self: &mut Self, rd: u32, base: u32, off: i64) {
        self.note_base(base);
        if off == 0 && rd == base && base != a::SP {
            return;
        }
        if off >= 0 && off < 4096 {
            self.put(a::add_imm(true, rd, base, off as u32));
        } else if off < 0 && off > -4096 {
            self.put(a::sub_imm(true, rd, base, (-off) as u32));
        } else if off >= 0 && off < 1 << 24 && (off & 0xFFF) == 0 {
            self.put(a::addsub_imm(true, 0, false, rd, base, (off >> 12) as u32, true));
        } else if off >= 0 && off < 1 << 24 {
            self.put(a::addsub_imm(true, 0, false, rd, base, (off >> 12) as u32, true));
            self.put(a::add_imm(true, rd, rd, (off & 0xFFF) as u32));
        } else {
            let tmp = ast::pick(base == a::IP1, a::IP0, a::IP1);
            self.mov_imm(tmp, off as u64, true);
            self.put(a::addsub_ext(true, 0, false, rd, base, tmp, 3, 0));
        }
    }

    fn mem(self: &mut Self, mk: u32, load: bool, rt: u32, base: u32, off: i64) {
        self.note_base(base);
        let r = rt & 31;
        if a::uimm_fits(mk, off) {
            self.put(a::ldst_uimm(mk, load, r, base, off as u32));
        } else if off >= -256 && off < 256 {
            self.put(a::ldst_unscaled(mk, load, r, base, off as i32));
        } else {
            let tmp = ast::pick(base == a::IP1 || !load && mk < a::M_VB && r == a::IP1, a::IP0, a::IP1);
            self.mov_imm(tmp, off as u64, true);
            self.put(a::ldst_reg(mk, load, r, base, tmp, false));
        }
    }

    const fn resolve_mem_base(self: &mut Self, base: u32, disp: i32) (u32, i64) {
        if base == m::MEM_SP_SLOT || base == m::MEM_OUT {
            return (a::SP, disp as i64);
        }
        if base == m::MEM_ARG {
            return (ast::pick(self.cfg.sp_args, a::SP, a::FP), disp as i64);
        }
        if base == m::MEM_SPILL {
            let s = disp as usize;
            let off = if s < self.mf.slot_off.len() {
                self.cr.spill_base as i64 + self.mf.slot_off[s] as i64
            } else {
                self.cr.spill_base as i64
            };
            return (a::SP, off);
        }
        return (base & 31, disp as i64);
    }

    fn emit_fconst(self: &mut Self, vreg: u32, sz: u8, w0: u64, w1: u64) {
        let vr = vreg & 31;
        let zbit = 1u32 << vr;
        if w0 == 0 && w1 == 0 {
            if (self.fp_zero_mask & zbit) != 0 {
                return;
            }
            self.fp_zero_mask |= zbit;
        } else {
            self.fp_zero_mask &= ~zbit;
        }
        if sz == 16 {
            let mw = movi_vec_word(16, w0, w1);
            if mw != 0xFFFFFFFF {
                self.put(mw | vr);
                return;
            }
            // Emit deduplicated 16-byte rodata literal and load via ADRP+LDR q.
            let sym = self.cr.const_sym("__sc_vc.", [w0, w1]);
            self.reloc(a::R_PAGE21, sym, 0);
            self.put(a::adr(true, a::IP0, 0));
            self.reloc(a::R_PAGEOFF12, sym, 0);
            self.put(a::ldst_uimm(a::M_VQ, true, vr, a::IP0, 0));
            return;
        }
        let d = sz == 8;
        let i8 = a::fp_imm8(d, w0);
        if i8 != 0xFFFFFFFF {
            self.put(a::fmov_imm(d, vr, i8));
            return;
        }
        if d {
            let mw = movi_vec_word(8, w0, w0);
            if mw != 0xFFFFFFFF {
                self.put(mw | vr);
                return;
            }
        } else if w0 == 0 {
            self.put(0x6F00E400u32 | vr);
            return;
        }
        if d && mov_imm64_expensive(w0) {
            let sym = self.cr.const_sym("__sc_fc.", [w0]);
            self.reloc(a::R_PAGE21, sym, 0);
            self.put(a::adr(true, a::IP0, 0));
            self.reloc(a::R_PAGEOFF12, sym, 0);
            self.put(a::ldst_uimm(a::M_VD, true, vr, a::IP0, 0));
            return;
        }
        self.mov_imm(a::IP0, w0, d);
        self.put(a::fmov_gv(d, true, vr, a::IP0));
    }

    fn emit_symaddr(self: &mut Self, rd: u32, sub: u8, sym_idx: u32) {
        let ms = self.mf.syms[sym_idx as usize];
        let os = if ms.lir_sym != NONE {
            self.cr.osym_of(ms.lir_sym)
        } else {
            ms.obj_sym
        };
        let addend = ms.addend as i64;
        if sub == m::SYM_TLSDESC_ELF {
            self.cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
            self.reloc(a::R_TLSDESC_PAGE21, os, 0);
            self.put(a::adr(true, 0, 0));
            self.reloc(a::R_TLSDESC_LD64, os, 0);
            self.put(a::ldst_uimm(a::M_X, true, a::IP0, 0, 0));
            self.reloc(a::R_TLSDESC_ADD, os, 0);
            self.put(a::add_imm(true, 0, 0, 0));
            self.reloc(a::R_TLSDESC_CALL, os, 0);
            self.call_at.push(self.code.len() as u32);
            self.call_rd.push(m::rbit(0) | m::rbit(a::IP0) | m::rbit(29) | m::rbit(30));
            self.call_clob.push(m::rbit(0) | m::rbit(a::IP0) | m::rbit(a::IP1) | m::rbit(30));
            self.put(a::blr(a::IP0));
            self.put(a::mrs_tp(a::IP1));
            self.put(a::addsub_reg(true, 0, false, rd, a::IP1, 0, 0, 0));
            if addend != 0 {
                self.add_off(rd, rd, addend);
            }
            return;
        }
        if sub == m::SYM_TLV_MACHO {
            self.reloc(a::R_TLV_PAGE21, os, 0);
            self.put(a::adr(true, 0, 0));
            self.reloc(a::R_TLV_PAGEOFF12, os, 0);
            self.put(a::ldst_uimm(a::M_X, true, 0, 0, 0));
            self.put(a::ldst_uimm(a::M_X, true, a::IP0, 0, 0));
            self.call_at.push(self.code.len() as u32);
            self.call_rd.push(m::rbit(0) | m::rbit(a::IP0) | m::rbit(29) | m::rbit(30));
            self.call_clob.push(m::rbit(0) | m::rbit(a::IP0) | m::rbit(a::IP1) | m::rbit(30));
            self.put(a::blr(a::IP0));
            if rd != 0 {
                self.put(a::mov_reg(true, rd, 0));
            }
            if addend != 0 {
                self.add_off(rd, rd, addend);
            }
            return;
        }
        if sub == m::SYM_GOT {
            self.reloc(a::R_GOT_PAGE21, os, 0);
            self.put(a::adr(true, rd, 0));
            self.reloc(a::R_GOT_PAGEOFF12, os, 0);
            self.put(a::ldst_uimm(a::M_X, true, rd, rd, 0));
            if addend != 0 {
                self.add_off(rd, rd, addend);
            }
            return;
        }
        if !self.cfg.elf && (addend < -0x800000 || addend > 0x7FFFFF) {
            self.reloc(a::R_PAGE21, os, 0);
            self.put(a::adr(true, rd, 0));
            self.reloc(a::R_PAGEOFF12, os, 0);
            self.put(a::add_imm(true, rd, rd, 0));
            self.add_off(rd, rd, addend);
            return;
        }
        self.reloc(a::R_PAGE21, os, addend);
        self.put(a::adr(true, rd, 0));
        self.reloc(a::R_PAGEOFF12, os, addend);
        self.put(a::add_imm(true, rd, rd, 0));
    }

    fn copy_mem(self: &mut Self, db0: u32, do0: i64, sb0: u32, so0: i64, n: u32) {
        let mut db = db0;
        let mut do_ = do0;
        let mut sb = sb0;
        let mut so = so0;
        if n >= 32 && n <= 1040 {
            let need_s = !qpair_fits(so) || !qpair_fits(so + (n - 32) as i64);
            let need_d = !qpair_fits(do_) || !qpair_fits(do_ + (n - 32) as i64);
            let s_small = so > -4096 && so < 4096;
            let d_small = do_ > -4096 && do_ < 4096;
            if need_s && need_d && sb != a::IP1 && db != a::IP0 && (db != a::IP1 || s_small && d_small) {
                self.add_off(a::IP0, sb, so);
                self.add_off(a::IP1, db, do_);
                sb = a::IP0;
                so = 0;
                db = a::IP1;
                do_ = 0;
            } else if need_s && db != a::IP0 && (sb != a::IP1 || s_small) && (db != a::IP1 || s_small) {
                self.add_off(a::IP0, sb, so);
                sb = a::IP0;
                so = 0;
            } else if need_d && sb != a::IP1 && (db != a::IP1 || d_small) {
                self.add_off(a::IP1, db, do_);
                db = a::IP1;
                do_ = 0;
            }
        }
        let mut at: u32 = 0;
        while at < n {
            let left = n - at;
            if left >= 32 && qpair_fits(so + at as i64) && qpair_fits(do_ + at as i64) {
                self.note_base(sb);
                self.note_base(db);
                self.put(a::ldstp(a::M_VQ, true, 2, 30, 31, sb, (so + at as i64) as i32));
                self.put(a::ldstp(a::M_VQ, false, 2, 30, 31, db, (do_ + at as i64) as i32));
                at += 32;
                continue;
            }
            if left >= 16 {
                self.mem(a::M_VQ, true, 30, sb, so + at as i64);
                self.mem(a::M_VQ, false, 30, db, do_ + at as i64);
                at += 16;
                continue;
            }
            let step: u32 = if left >= 8 {
                8
            } else if left >= 4 {
                4
            } else if left >= 2 {
                2
            } else {
                1
            };
            let mk = mkind_of(step as u8, true, false);
            self.mem(mk, true, 30, sb, so + at as i64);
            self.mem(mk, false, 30, db, do_ + at as i64);
            at += step;
        }
    }

    fn emit_memset(self: &mut Self, db0: u32, doff0: i64, byte_reg: u32, const_byte: i32, n: u32, nt: bool) {
        let mut db = db0;
        let mut doff = doff0;
        let src = if const_byte == 0 {
            a::ZR
        } else if const_byte >= 0 {
            self.mov_imm(a::IP0, (const_byte as u64 & 0xFF) * 0x0101010101010101u64, true);
            a::IP0
        } else {
            self.put(a::uxt(a::IP0, byte_reg & 31, 8));
            self.mov_imm(a::IP1, 0x0101010101010101u64, true);
            self.put(a::mul(true, a::IP0, a::IP0, a::IP1));
            a::IP0
        };
        let mut at: u32 = 0;
        if n >= 32 {
            let fits = qpair_fits(doff) && qpair_fits(doff + (n as i64 & ~31i64) - 32);
            if !fits && const_byte == 0 && db != a::IP1 && doff >= 0 && doff < 4096 {
                self.note_base(db);
                self.put(a::add_imm(true, a::IP1, db, doff as u32));
                db = a::IP1;
                doff = 0;
            }
            if qpair_fits(doff) && qpair_fits(doff + (n as i64 & ~31i64) - 32) {
                if const_byte == 0 {
                    if (self.fp_zero_mask & 1u32 << 31) == 0 {
                        self.put(0x6F00E41F); // movi v31.2d, #0
                        self.fp_zero_mask |= 1u32 << 31;
                    }
                } else {
                    self.put(0x4E010C00u32 | a::IP0 << 5 | 31); // dup v31.16b, w16
                    self.fp_zero_mask &= ~(1u32 << 31);
                }
                self.note_base(db);
                let qmode = if nt {
                    0u32
                } else {
                    2u32
                };
                while n - at >= 32 {
                    self.put(a::ldstp(a::M_VQ, false, qmode, 31, 31, db, (doff + at as i64) as i32));
                    at += 32;
                }
            }
        }
        if n - at >= 16 && xpair_fits(doff + at as i64) {
            self.note_base(db);
            self.put(a::ldstp(a::M_X, false, 2, src, src, db, (doff + at as i64) as i32));
            at += 16;
        }
        while at < n {
            let left = n - at;
            let step: u32 = if left >= 8 {
                8
            } else if left >= 4 {
                4
            } else if left >= 2 {
                2
            } else {
                1
            };
            self.mem(mkind_of(step as u8, false, false), false, src, db, doff + at as i64);
            at += step;
        }
    }

    fn emit_guard(self: &mut Self, r: u32) {
        let os = self.cr.obj().sym("__stack_chk_guard");
        self.reloc(a::R_GOT_PAGE21, os, 0);
        self.put(a::adr(true, r, 0));
        self.reloc(a::R_GOT_PAGEOFF12, os, 0);
        self.put(a::ldst_uimm(a::M_X, true, r, r, 0));
        self.put(a::ldst_uimm(a::M_X, true, r, r, 0));
    }

    fn emit_dit_supported(self: &mut Self) u32 {
        if self.cr.p().dit != tgt::DIT_HWCAP {
            return NONE;
        }
        let os = self.cr.obj().sym("__sc_dit");
        self.reloc(a::R_GOT_PAGE21, os, 0);
        self.put(a::adr(true, a::IP0, 0));
        self.reloc(a::R_GOT_PAGEOFF12, os, 0);
        self.put(a::ldst_uimm(a::M_X, true, a::IP0, a::IP0, 0));
        self.put(a::ldst_uimm(a::M_B, true, a::IP0, a::IP0, 0));
        self.put(0);
        return self.code.len() as u32 - 1;
    }

    fn emit_atomic(self: &mut Self, ins: &m::MInst) u32 {
        let ma = self.mf.atomics[ins.imm_idx as usize];
        let size = (ma.bytes as u32).trailing_zeros() as u32;
        let acq = ma.ord == MO_ACQUIRE || ma.ord == MO_ACQ_REL || ma.ord == MO_SEQ_CST;
        let rel = ma.ord == MO_RELEASE || ma.ord == MO_ACQ_REL || ma.ord == MO_SEQ_CST;
        let (base, off) = self.resolve_mem_base(ins.base, ins.disp);
        if ma.op == O_ALOAD && !acq {
            self.mem(mkind_of(ma.bytes, false, false), true, ins.dst & 31, base, off);
            return NONE;
        }
        if ma.op == O_ASTORE && !rel {
            self.mem(mkind_of(ma.bytes, false, false), false, ins.src0 & 31, base, off);
            return NONE;
        }
        let rp = if off != 0 {
            self.add_off(a::IP1, base, off);
            a::IP1
        } else {
            self.note_base(base);
            base
        };
        if ma.op == O_ALOAD {
            let rd = ins.dst & 31;
            if ma.ord == MO_ACQUIRE && self.cfg.cpu.rcpc {
                self.put(a::ldapr(size, rd, rp));
            } else {
                self.put(a::ldar(size, true, rd, rp));
            }
            return NONE;
        }
        if ma.op == O_ASTORE {
            self.put(a::ldar(size, false, ins.src0 & 31, rp));
            return NONE;
        }
        if ma.op == O_ARMW {
            let rd = ins.dst & 31;
            let rv = ins.src0 & 31;
            if ma.has_lse {
                let mut src = rv;
                let opc = if ma.rmw_op == RMW_XCHG {
                    a::LSE_SWP
                } else if ma.rmw_op == RMW_ADD {
                    a::LSE_ADD
                } else if ma.rmw_op == RMW_SUB {
                    self.put(a::addsub_reg(true, 1, false, a::IP0, a::ZR, rv, 0, 0));
                    src = a::IP0;
                    a::LSE_ADD
                } else if ma.rmw_op == RMW_AND {
                    self.put(a::logic_reg(true, 1, true, a::IP0, a::ZR, rv, 0, 0));
                    src = a::IP0;
                    a::LSE_CLR
                } else if ma.rmw_op == RMW_OR {
                    a::LSE_SET
                } else {
                    a::LSE_EOR
                };
                self.put(a::lse(size, opc, acq, rel, src, rd, rp));
                return NONE;
            }
            // LL/SC loop: `rd` is early-clobber (`!= rv && != rp`), `IP0` holds computed value, `src1` (or `IP1` if unused) holds status.
            let sf = size == 3;
            let st_reg = if m::is_phys(ins.src1) {
                ins.src1 & 31
            } else {
                a::IP0
            };
            let top = self.code.len();
            self.put(a::ldxr(size, acq, rd, rp));
            let src = if ma.rmw_op == RMW_XCHG {
                rv
            } else {
                if ma.rmw_op == RMW_ADD || ma.rmw_op == RMW_SUB {
                    self.put(a::addsub_reg(sf, (ma.rmw_op == RMW_SUB) as u32, false, a::IP0, rd, rv, 0, 0));
                } else {
                    let opc = if ma.rmw_op == RMW_AND {
                        0u32
                    } else if ma.rmw_op == RMW_OR {
                        1u32
                    } else {
                        2u32
                    };
                    self.put(a::logic_reg(sf, opc, false, a::IP0, rd, rv, 0, 0));
                }
                a::IP0
            };
            self.put(a::stxr(size, rel, st_reg, src, rp));
            self.put(a::cbz(false, true, st_reg, (top as i32 - self.code.len() as i32) * 4));
            return NONE;
        }
        // O_ACAS: `src0` = expected, `src1` = desired, `dst` = bool result (1=ok, 0=fail; also sets NZCV EQ on success).
        let acq2 = acq || ma.ord_fail == MO_ACQUIRE || ma.ord_fail == MO_SEQ_CST;
        let rel2 = rel || ma.ord_fail == MO_SEQ_CST;
        let re = ins.src0 & 31;
        let rn = ins.src1 & 31;
        let rd = ins.dst & 31;
        if ma.has_lse {
            self.put(a::mov_reg(true, a::IP0, re));
            self.put(a::cas(size, acq2, rel2, a::IP0, rn, rp));
            if size < 2 {
                self.put(a::addsub_ext(false, 1, true, a::ZR, a::IP0, re, size, 0));
            } else {
                self.put(a::addsub_reg(size == 3, 1, true, a::ZR, a::IP0, re, 0, 0));
            }
        } else {
            let st_reg = rd; // early-clobber: rd != re, rn, rp
            let top = self.code.len();
            self.put(a::ldxr(size, acq2, a::IP0, rp));
            if size < 2 {
                self.put(a::addsub_ext(false, 1, true, a::ZR, a::IP0, re, size, 0));
            } else {
                self.put(a::addsub_reg(size == 3, 1, true, a::ZR, a::IP0, re, 0, 0));
            }
            let ne_at = self.code.len();
            self.put(a::bcond(a::NE, 0));
            self.put(a::stxr(size, rel2, st_reg, rn, rp));
            self.put(a::cbz(false, true, st_reg, (top as i32 - self.code.len() as i32) * 4));
            let off_ne = (self.code.len() as i32 - ne_at as i32) * 4;
            self.code[ne_at] = a::bcond(a::NE, off_ne);
        }
        // Close the volatile pin before the trailing `cset` so peephole can fuse `cmp; cset; cbnz`.
        let vol_end = self.code.len() as u32;
        if m::is_phys(ins.dst) {
            self.put(a::cset(false, rd, a::EQ));
        }
        return vol_end;
    }

    fn emit_asm(self: &mut Self, ins: &m::MInst, blk_fixups: &mut Vector<(u32, u32)>) bool {
        let ma = self.mf.asms[ins.imm_idx as usize];
        let tmpl = self.mf.asm_text.as_str().slice(ma.text_off as usize, (ma.text_off + ma.text_len) as usize);
        let mut cls = Vector::<u8>::with_capacity(ma.op_len as usize);
        let mut reg = Vector::<u8>::with_capacity(ma.op_len as usize);
        let mut tys = Vector::<u8>::with_capacity(ma.op_len as usize);
        let mut imm = Vector::<i64>::with_capacity(ma.op_len as usize);
        for oi in ma.op_off as usize..(ma.op_off + ma.op_len) as usize {
            let ao = self.mf.asm_ops[oi];
            cls.push(ao.cls);
            reg.push(
                if m::is_phys(ao.reg) {
                    ao.reg as u8
                } else {
                    place::NOREG
                },
            );
            tys.push(ao.ty);
            imm.push(ao.imm);
        }
        let mut expanded = String::new();
        let why = place::format_asm_tpl(
            ma.inst_id,
            tmpl,
            ma.nout,
            ma.op_len,
            false,
            &cls,
            &reg,
            &tys,
            &imm,
            a64_asm_op_text,
            &mut expanded,
        );
        if why.len() != 0 {
            return self.cr.refuse(why);
        }
        let base_w = self.code.len() as u32;
        let mut rels = Vector::<asmr::InlRel>::new();
        let mut err = String::new();
        if !asmr::Asm::inline_a64(&expanded, self.cfg.apple, self.code, &mut rels, &mut err) {
            self.cr.err.format_into("inline assembly: {}", err.as_str());
            return false;
        }
        for ri in 0..rels.len() {
            let os = self.cr.obj().sym(&rels[ri].name);
            self.cr.rels.push(
                place::CRel { at: base_w + rels[ri].at, kind: rels[ri].kind, sym: os, addend: rels[ri].addend },
            );
        }
        let _ = blk_fixups;
        return true;
    }
}

fn a64_asm_op_text(o: &mut String, c: u8, rg: u8, ty: u8, k: i64, md: u8, _out: bool) bool {
    if c == 3 {
        if md != 0 && md != b'c' {
            return false;
        }
        o.push_i64(k);
        return true;
    }
    if c == 2 {
        o.format_into("[x{}]", rg);
        return md == 0;
    }
    if c == 0 {
        let wide = if md == 0 {
            ty == T_I64 || ty == T_PTR
        } else {
            md == b'x'
        };
        if md != 0 && md != b'w' && md != b'x' {
            return false;
        }
        o.format_into(
            "{}{}",
            if wide {
                "x"
            } else {
                "w"
            },
            rg,
        );
        return true;
    }
    let l = if md != 0 {
        md
    } else if ty == T_F64 {
        b'd'
    } else if is_vec(ty) {
        b'v'
    } else {
        b's'
    };
    if l != b'b' && l != b'h' && l != b's' && l != b'd' && l != b'q' && l != b'v' {
        return false;
    }
    o.push_byte(l);
    o.push_u64(rg - m::FP_BASE as u8);
    return true;
}

/// Emit post-RA `mf` to AArch64 words (`code`) and metadata consumed by `a64gen::Gen::finish`.
pub(package) fn emit(
    mf: &m::MirFn,
    cr: &mut place::Core,
    code: &mut Vector<u32>,
    cjt_hdr: &mut Vector<u64>,
    cjt_meta: &mut Vector<u64>,
    cjt_ent: &mut Vector<u32>,
    call_at: &mut Vector<u32>,
    call_rd: &mut Vector<u64>,
    call_clob: &mut Vector<u64>,
    noret_rels: &mut Vector<u32>,
    const_rels: &mut Vector<u64>,
    const_argm: &mut Vector<u64>,
    vol_ranges: &mut Vector<u64>,
    no_ldp: &mut Vector<u32>,
    cfg: &m::MirCfg,
    out: &mut m::MirOut,
) bool {
    let nb = mf.blocks.len();
    let mut ctx = EmitCtx {
        mf: mf,
        cr: cr,
        code: code,
        cjt_hdr: cjt_hdr,
        cjt_meta: cjt_meta,
        cjt_ent: cjt_ent,
        call_at: call_at,
        call_rd: call_rd,
        call_clob: call_clob,
        noret_rels: noret_rels,
        const_rels: const_rels,
        const_argm: const_argm,
        vol_ranges: vol_ranges,
        no_ldp: no_ldp,
        cfg: cfg,
        fp_zero_mask: 0,
        warm_uses_stack: false,
        warm_uses_fp: false,
        in_warm: false,
    };

    let mut mblk_at = Vector::<u32>::new();
    mblk_at.resize_default(nb);
    let mut mblk_to_bat = Vector::<u32>::new();
    mblk_to_bat.resize_default(nb);
    let nb_lir = ctx.cr.b().blocks.len();
    ctx.cr.blk_at.truncate(0);
    for _ in 0..nb_lir {
        ctx.cr.blk_at.push(NONE);
    }
    ctx.cr.fix.truncate(0);
    let mut br_fixups = Vector::<(u32, u32)>::new(); // (code_word_idx, target_mblk)
    let mut jt_fixups = Vector::<(u32, u32)>::new(); // (code_word_idx, target_mblk)
    let mut cjt_fixups = Vector::<(u32, u32)>::new(); // (cjt_ent_idx, target_mblk)

    let mut written_all: u64 = 0;
    let mut warm_written: u64 = 0;
    let mut called = false;

    // When safepoint ticks are present, compute exact post-RA FP-register liveness so ticks with
    // no live FP/vector registers downgrade to the cheaper GP-only thunks (`__sc_tk.*_gp`).
    let mut tick_gp = Vector::<bool>::new();
    let mut has_tick = false;
    for ci in 0..mf.calls.len() {
        if mf.calls[ci].is_tick {
            has_tick = true;
            break;
        }
    }
    if has_tick {
        tick_gp.resize_default(mf.calls.len());
        let mut f_use = Vector::<u32>::new();
        let mut f_def = Vector::<u32>::new();
        let mut f_in = Vector::<u32>::new();
        let mut f_out = Vector::<u32>::new();
        f_use.resize_default(nb);
        f_def.resize_default(nb);
        f_in.resize_default(nb);
        f_out.resize_default(nb);
        for b in 0..nb {
            let blk = mf.blocks[b];
            let mut u: u32 = 0;
            let mut d: u32 = 0;
            for i in blk.lo as usize..blk.hi as usize {
                let ins = mf.insts[i];
                if (ins.fl & m::AIF_DEAD) != 0 {
                    continue;
                }
                let rd = (inst_reads_mask(mf, &ins) >> 32) as u32;
                let wr = (inst_writes_mask(mf, &ins) >> 32) as u32;
                u |= rd & ~d;
                d |= wr;
            }
            f_use[b] = u;
            f_def[b] = d;
            f_in[b] = u;
        }
        let max_it = (nb * 2 + 16).min(256);
        for _ in 0..max_it {
            let mut chg = false;
            let mut b = nb;
            while b > 0 {
                b -= 1;
                let blk = mf.blocks[b];
                let mut o: u32 = 0;
                if blk.succ0 as usize < nb {
                    o |= f_in[blk.succ0 as usize];
                }
                if blk.succ1 as usize < nb {
                    o |= f_in[blk.succ1 as usize];
                }
                if blk.lo < blk.hi {
                    let last = mf.insts[blk.hi as usize - 1];
                    if last.op == m::AI_JTBL && last.imm_idx as usize < mf.jtbls.len() {
                        let jt = mf.jtbls[last.imm_idx as usize];
                        for ti in jt.tgt_off as usize..(jt.tgt_off + jt.tgt_len) as usize {
                            let tb = mf.jt_targets[ti] as usize;
                            if tb < nb {
                                o |= f_in[tb];
                            }
                        }
                        if jt.def_blk as usize < nb {
                            o |= f_in[jt.def_blk as usize];
                        }
                    }
                }
                f_out[b] = o;
                let ni = f_use[b] | o & ~f_def[b];
                if ni != f_in[b] {
                    f_in[b] = ni;
                    chg = true;
                }
            }
            if !chg {
                break;
            }
        }
        for b in 0..nb {
            let blk = mf.blocks[b];
            let mut live = f_out[b];
            let mut i = blk.hi as usize;
            while i > blk.lo as usize {
                i -= 1;
                let ins = mf.insts[i];
                if (ins.fl & m::AIF_DEAD) != 0 {
                    continue;
                }
                if ins.op == m::AI_CALL && ins.imm_idx as usize < mf.calls.len() && mf.calls[ins.imm_idx as usize].is_tick {
                    tick_gp[ins.imm_idx as usize] = live == 0;
                }
                let rd = (inst_reads_mask(mf, &ins) >> 32) as u32;
                let wr = (inst_writes_mask(mf, &ins) >> 32) as u32;
                live = live & ~wr | rd;
            }
        }
    }

    // Thread empty single-jump edge blocks (`lir_blk == NONE_BLK` with only `AI_JMP tgt` in the
    // same shrink-wrap region) and inline single-predecessor fallthrough edge blocks right after
    // their predecessor so coalesced/fallthrough edges emit zero unconditional `b` jumps.
    let mut alias_blk = Vector::<u32>::new();
    let mut skip_blk = Vector::<bool>::new();
    alias_blk.reserve(nb);
    skip_blk.resize_default(nb);
    for b in 0..nb {
        alias_blk.push(b as u32);
    }
    for b in 0..nb {
        let blk = mf.blocks[b];
        if blk.lir_blk != m::NONE_BLK || b == 0 {
            continue;
        }
        let mut live_cnt: u32 = 0;
        let mut jmp_tgt: u32 = m::NONE_BLK;
        for i in blk.lo as usize..blk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 || ins.op == m::AI_NOP {
                continue;
            }
            live_cnt += 1;
            if live_cnt == 1 && ins.op == m::AI_JMP && ins.disp >= 0 && ins.disp as usize < nb {
                jmp_tgt = ins.disp as u32;
            }
        }
        if live_cnt == 1 && jmp_tgt != m::NONE_BLK && jmp_tgt != b as u32 && (mf.blocks[jmp_tgt as usize].flags & m::MBF_AFTER) == (blk.flags & m::MBF_AFTER) {
            alias_blk[b] = jmp_tgt;
            skip_blk[b] = true;
        }
    }
    for b in 0..nb {
        let mut t = alias_blk[b];
        for _ in 0..16 {
            let nt = alias_blk[t as usize];
            if nt == t {
                break;
            }
            t = nt;
        }
        alias_blk[b] = t;
    }

    // Count incoming references to each non-skipped block so we know which edge blocks have a
    // single predecessor and can be placed inline right after that predecessor.
    let mut ref_cnt = Vector::<u32>::new();
    ref_cnt.resize_default(nb);
    for b in 0..nb {
        if skip_blk[b] {
            continue;
        }
        let blk = mf.blocks[b];
        for i in blk.lo as usize..blk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if (ins.op == m::AI_JMP || ins.op == m::AI_BCC || ins.op == m::AI_CBZ || ins.op == m::AI_TBZ) && ins.disp >= 0 && ins.disp as usize < nb {
                let t = alias_blk[ins.disp as usize] as usize;
                ref_cnt[t] += 1;
            } else if ins.op == m::AI_JTBL && ins.imm_idx as usize < mf.jtbls.len() {
                let jt = mf.jtbls[ins.imm_idx as usize];
                if jt.def_blk as usize < nb {
                    ref_cnt[alias_blk[jt.def_blk as usize] as usize] += 1;
                }
                for ti in jt.tgt_off as usize..(jt.tgt_off + jt.tgt_len) as usize {
                    let tb = mf.jt_targets[ti] as usize;
                    if tb < nb {
                        ref_cnt[alias_blk[tb] as usize] += 1;
                    }
                }
            }
        }
    }

    // Build emission order: all warm blocks before all `MBF_AFTER` blocks. Place single-pred
    // unconditional tail edge blocks immediately after their predecessor, invert loop-exit
    // conditional branches into hotter loop-latch edge blocks so the hot back-edge falls through,
    // and anchor remaining hot/warm phi-copy edge blocks inline after the nearest non-falling-through
    // block in the same loop/region instead of dumping them at the end of the function.
    let mut emit_order = Vector::<u32>::with_capacity(nb);
    let mut placed = Vector::<bool>::new();
    placed.resize_default(nb);
    let mut inv_br_inst = Vector::<u32>::new();
    let mut inv_br_tgt = Vector::<u32>::new();
    let mut inv_jmp_inst = Vector::<u32>::new();
    let mut inv_jmp_tgt = Vector::<u32>::new();
    fill(&mut inv_br_inst, nb, m::NO_REG);
    fill(&mut inv_br_tgt, nb, m::NONE_BLK);
    fill(&mut inv_jmp_inst, nb, m::NO_REG);
    fill(&mut inv_jmp_tgt, nb, m::NONE_BLK);

    for pass in 0..2u32 {
        let want_after = pass == 1;
        // Collect main blocks (`lir_blk != NONE_BLK` or block 0) in this region first.
        let mut main_blks = Vector::<u32>::new();
        for b in 0..nb {
            if skip_blk[b] || placed[b] {
                continue;
            }
            let is_a = (mf.blocks[b].flags & m::MBF_AFTER) != 0;
            if is_a != want_after {
                continue;
            }
            if mf.blocks[b].lir_blk != m::NONE_BLK || b == 0 {
                main_blks.push(b as u32);
                placed[b] = true;
            }
        }
        let nm = main_blks.len();
        let mut inline_after = Vector::<u32>::new();
        let mut can_anchor = Vector::<bool>::new();
        fill(&mut inline_after, nm, m::NONE_BLK);
        fill(&mut can_anchor, nm, false);

        for mi in 0..nm {
            let b = main_blks[mi] as usize;
            let next_main: u32 = if mi + 1 < nm {
                main_blks[mi + 1]
            } else {
                m::NONE_BLK
            };
            let blk = mf.blocks[b];
            let mut last_i: u32 = m::NO_REG;
            let mut prev_i: u32 = m::NO_REG;
            let mut k = blk.hi as usize;
            while k > blk.lo as usize {
                k -= 1;
                let ins = mf.insts[k];
                if (ins.fl & m::AIF_DEAD) != 0 || ins.op == m::AI_NOP {
                    continue;
                }
                if last_i == m::NO_REG {
                    last_i = k as u32;
                } else {
                    prev_i = k as u32;
                    break;
                }
            }
            if last_i == m::NO_REG {
                continue;
            }
            let lins = mf.insts[last_i as usize];
            let mut placed_inline = false;
            if lins.op == m::AI_JMP && lins.disp >= 0 && lins.disp as usize < nb {
                let last_jmp = alias_blk[lins.disp as usize];
                // Rule 1: single-pred unconditional jump to an edge block -> inline directly after `b`.
                if last_jmp as usize < nb && !placed[last_jmp as usize] && !skip_blk[last_jmp as usize] && mf.blocks[last_jmp as usize].lir_blk == m::NONE_BLK && ref_cnt[last_jmp as usize] == 1 && (mf.blocks[last_jmp as usize].flags & m::MBF_AFTER) != 0 == want_after {
                    let eblk = mf.blocks[last_jmp as usize];
                    let mut e_last: u32 = m::NO_REG;
                    let mut ek = eblk.hi as usize;
                    while ek > eblk.lo as usize {
                        ek -= 1;
                        let eins = mf.insts[ek];
                        if (eins.fl & m::AIF_DEAD) != 0 || eins.op == m::AI_NOP {
                            continue;
                        }
                        e_last = ek as u32;
                        break;
                    }
                    if e_last != m::NO_REG {
                        let el = mf.insts[e_last as usize];
                        let e_uncond = el.op == m::AI_JMP || el.op == m::AI_RET || el.op == m::AI_TAILCALL || el.op == m::AI_TRAP || el.op == m::AI_JTBL;
                        if e_uncond {
                            let e_tgt = if el.op == m::AI_JMP && el.disp >= 0 && el.disp as usize < nb {
                                alias_blk[el.disp as usize]
                            } else {
                                m::NONE_BLK
                            };
                            placed[last_jmp as usize] = true;
                            inline_after[mi] = last_jmp;
                            can_anchor[mi] = e_tgt == m::NONE_BLK || e_tgt != next_main;
                            placed_inline = true;
                        }
                    }
                }
                // Rule 2: conditional branch to a hotter loop-latch edge block + fallthrough `AI_JMP next_main` ->
                // invert branch to jump to `next_main` and fall straight through into the hot edge block.
                if !placed_inline && !cfg.far && next_main != m::NONE_BLK && last_jmp == next_main && prev_i != m::NO_REG {
                    let pins = mf.insts[prev_i as usize];
                    if (pins.op == m::AI_BCC || pins.op == m::AI_CBZ || pins.op == m::AI_TBZ) && pins.disp >= 0 && pins.disp as usize < nb {
                        let eb = alias_blk[pins.disp as usize];
                        if eb as usize < nb && !placed[eb as usize] && !skip_blk[eb as usize] && mf.blocks[eb as usize].lir_blk == m::NONE_BLK && (mf.blocks[eb as usize].flags & m::MBF_AFTER) != 0 == want_after && mf.blocks[eb as usize].loop_depth > mf.blocks[next_main as usize].loop_depth {
                            let eblk = mf.blocks[eb as usize];
                            let mut e_last: u32 = m::NO_REG;
                            let mut ek = eblk.hi as usize;
                            while ek > eblk.lo as usize {
                                ek -= 1;
                                let eins = mf.insts[ek];
                                if (eins.fl & m::AIF_DEAD) != 0 || eins.op == m::AI_NOP {
                                    continue;
                                }
                                e_last = ek as u32;
                                break;
                            }
                            if e_last != m::NO_REG {
                                let el = mf.insts[e_last as usize];
                                let e_uncond = el.op == m::AI_JMP || el.op == m::AI_RET || el.op == m::AI_TAILCALL || el.op == m::AI_TRAP;
                                let e_tgt = if el.op == m::AI_JMP && el.disp >= 0 && el.disp as usize < nb {
                                    alias_blk[el.disp as usize]
                                } else {
                                    m::NONE_BLK
                                };
                                if e_uncond && e_tgt != next_main {
                                    placed[eb as usize] = true;
                                    inline_after[mi] = eb;
                                    inv_br_inst[b] = prev_i;
                                    inv_br_tgt[b] = next_main;
                                    inv_jmp_inst[b] = last_i;
                                    inv_jmp_tgt[b] = eb;
                                    can_anchor[mi] = true;
                                    placed_inline = true;
                                }
                            }
                        }
                    }
                }
            }
            if !placed_inline {
                if lins.op == m::AI_RET || lins.op == m::AI_TAILCALL || lins.op == m::AI_TRAP || lins.op == m::AI_JTBL || lins.op == m::AI_CALL && lins.imm_idx as usize < mf.calls.len() && mf.calls[lins.imm_idx as usize].is_noret {
                    can_anchor[mi] = true;
                } else if lins.op == m::AI_JMP && lins.disp >= 0 && lins.disp as usize < nb {
                    let tgt = alias_blk[lins.disp as usize];
                    can_anchor[mi] = next_main == m::NONE_BLK || tgt != next_main;
                }
            }
        }

        // Rule 3: anchor remaining hot/warm phi-copy edge blocks after the nearest non-falling-through
        // main block in the same loop (or warm region) starting at their last predecessor.
        let mut last_pred_mi = Vector::<u32>::new();
        fill(&mut last_pred_mi, nb, m::NONE_BLK);
        for mi in 0..nm {
            let b = main_blks[mi] as usize;
            let blk = mf.blocks[b];
            for ii in blk.lo as usize..blk.hi as usize {
                let ins = mf.insts[ii];
                if (ins.fl & m::AIF_DEAD) != 0 {
                    continue;
                }
                if (ins.op == m::AI_JMP || ins.op == m::AI_BCC || ins.op == m::AI_CBZ || ins.op == m::AI_TBZ) && ins.disp >= 0 && ins.disp as usize < nb {
                    let t = alias_blk[ins.disp as usize] as usize;
                    last_pred_mi[t] = mi as u32;
                }
            }
        }
        let mut anchor_head = Vector::<u32>::new();
        let mut anchor_tail = Vector::<u32>::new();
        let mut anchor_next = Vector::<u32>::new();
        fill(&mut anchor_head, nm, m::NONE_BLK);
        fill(&mut anchor_tail, nm, m::NONE_BLK);
        fill(&mut anchor_next, nb, m::NONE_BLK);
        for eb in 0..nb {
            if skip_blk[eb] || placed[eb] || mf.blocks[eb].lir_blk != m::NONE_BLK {
                continue;
            }
            let eblk = mf.blocks[eb];
            if (eblk.flags & m::MBF_AFTER) != 0 != want_after {
                continue;
            }
            let pred_mi = last_pred_mi[eb];
            if pred_mi == m::NONE_BLK {
                continue;
            }
            if eblk.loop_depth == 0 && (eblk.flags & m::MBF_COLD) != 0 {
                continue;
            }
            let mut e_last: u32 = m::NO_REG;
            let mut ek = eblk.hi as usize;
            while ek > eblk.lo as usize {
                ek -= 1;
                let eins = mf.insts[ek];
                if (eins.fl & m::AIF_DEAD) != 0 || eins.op == m::AI_NOP {
                    continue;
                }
                e_last = ek as u32;
                break;
            }
            if e_last == m::NO_REG {
                continue;
            }
            let el = mf.insts[e_last as usize];
            if el.op != m::AI_JMP && el.op != m::AI_RET && el.op != m::AI_TAILCALL && el.op != m::AI_TRAP {
                continue;
            }
            let mut anc = m::NONE_BLK;
            for mi in pred_mi as usize..nm {
                let mb = mf.blocks[main_blks[mi] as usize];
                if eblk.loop_depth > 0 {
                    if mb.loop_depth < eblk.loop_depth {
                        break;
                    }
                } else if (mb.flags & m::MBF_COLD) != 0 {
                    break;
                }
                if can_anchor[mi] {
                    anc = mi as u32;
                    break;
                }
            }
            if anc == m::NONE_BLK && eblk.loop_depth > 0 {
                for mi in pred_mi as usize..nm {
                    if (mf.blocks[main_blks[mi] as usize].flags & m::MBF_COLD) != 0 {
                        break;
                    }
                    if can_anchor[mi] {
                        anc = mi as u32;
                        break;
                    }
                }
            }
            if anc != m::NONE_BLK {
                placed[eb] = true;
                let ai = anc as usize;
                if anchor_head[ai] == m::NONE_BLK {
                    anchor_head[ai] = eb as u32;
                } else {
                    anchor_next[anchor_tail[ai] as usize] = eb as u32;
                }
                anchor_tail[ai] = eb as u32;
            }
        }

        for mi in 0..nm {
            emit_order.push(main_blks[mi]);
            if inline_after[mi] != m::NONE_BLK {
                emit_order.push(inline_after[mi]);
            }
            let mut cur_e = anchor_head[mi];
            while cur_e != m::NONE_BLK {
                emit_order.push(cur_e);
                cur_e = anchor_next[cur_e as usize];
            }
        }
        // Append any remaining non-inlined edge/split blocks belonging to this region.
        for b in 0..nb {
            if skip_blk[b] || placed[b] {
                continue;
            }
            let is_a = (mf.blocks[b].flags & m::MBF_AFTER) != 0;
            if is_a != want_after {
                continue;
            }
            placed[b] = true;
            emit_order.push(b as u32);
        }
    }

    for eo in 0..emit_order.len() {
        let b = emit_order[eo] as usize;
        let next_emit_blk: u32 = if eo + 1 < emit_order.len() {
            emit_order[eo + 1]
        } else {
            m::NONE_BLK
        };
        let blk = mf.blocks[b];
        if ctx.cr.shrink && ctx.cr.fat == NONE && (blk.flags & m::MBF_AFTER) != 0 {
            out.warm_csr = warm_written | if ctx.warm_uses_fp {
                m::rbit(a::FP)
            } else {
                0u64
            };
            out.warm_uses_stack = ctx.warm_uses_stack;
            // Check whether the previous emitted block falls through into block `b`.
            let mut fall = false;
            if eo > 0 {
                let pb = mf.blocks[emit_order[eo - 1] as usize];
                fall = true;
                let mut pk = pb.hi as usize;
                while pk > pb.lo as usize {
                    pk -= 1;
                    let pins = mf.insts[pk];
                    if (pins.fl & m::AIF_DEAD) != 0 {
                        continue;
                    }
                    if pins.op == m::AI_RET || pins.op == m::AI_TAILCALL || pins.op == m::AI_TRAP || pins.op == m::AI_JTBL || pins.op == m::AI_JMP {
                        fall = false;
                    } else if pins.op == m::AI_CALL && pins.imm_idx as usize < mf.calls.len() && mf.calls[pins.imm_idx as usize].is_noret {
                        fall = false;
                    }
                    break;
                }
            }
            out.warm_fall = fall;
            if fall {
                // Shrink-wrapping requires every warm->after transition to be an explicit branch
                // in `ctx.cr.fix` so `finish_in` can route it through the prologue stub (or inline it).
                br_fixups.push((ctx.code.len() as u32, b as u32));
                ctx.put(a::b(0));
            }
            ctx.cr.fat = ctx.code.len() as u32;
        }
        if ctx.cr.shrink && ctx.cr.fat != NONE && (blk.flags & m::MBF_AFTER) == 0 {
            // A warm block landed after `fat`: disable shrink-wrap.
            out.warm_csr |= m::rbit(a::FP);
        }
        ctx.in_warm = ctx.cr.shrink && ctx.cr.fat == NONE;
        ctx.fp_zero_mask = 0;
        let at = ctx.code.len() as u32;
        mblk_at[b] = at;
        if blk.lir_blk != m::NONE_BLK && blk.lir_blk as usize < nb_lir {
            ctx.cr.blk_at[blk.lir_blk as usize] = at;
            mblk_to_bat[b] = blk.lir_blk;
        } else {
            let idx = ctx.cr.blk_at.len() as u32;
            ctx.cr.blk_at.push(at);
            mblk_to_bat[b] = idx;
        }

        let lo = blk.lo as usize;
        let hi = blk.hi as usize;
        let mut i = lo;
        while i < hi {
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 {
                i += 1;
                continue;
            }
            // Pair contiguous `AI_SPILL_ST` or `AI_SPILL_LD` runs (8B or 16B) into `stp`/`ldp`,
            // sorting by frame offset and hoisting a shared `x17` base on far frames (`>504`/`>1008`).
            if (ins.op == m::AI_SPILL_ST || ins.op == m::AI_SPILL_LD) && (ins.sz == 8 || ins.sz == 16) && ins.base == m::MEM_SPILL && (ins.fl & m::AIF_NO_LDP) == 0 {
                let run_op = ins.op;
                let run_sz = ins.sz;
                let run_fp = (ins.fl & m::AIF_FP) != 0;
                let mut run_regs: [u32; 16] = [0; 16];
                let mut run_offs: [i64; 16] = [0; 16];
                let mut run_n: usize = 0;
                let mut j = i;
                while j < hi && run_n < 16 {
                    let r_ins = mf.insts[j];
                    if (r_ins.fl & m::AIF_DEAD) != 0 {
                        j += 1;
                        continue;
                    }
                    if r_ins.op != run_op || r_ins.sz != run_sz || (r_ins.fl & m::AIF_FP) != 0 != run_fp || r_ins.base != m::MEM_SPILL || (r_ins.fl & m::AIF_NO_LDP) != 0 {
                        break;
                    }
                    let rg = if run_op == m::AI_SPILL_LD {
                        r_ins.dst
                    } else {
                        r_ins.src0
                    };
                    let (_, roff) = ctx.resolve_mem_base(r_ins.base, r_ins.disp);
                    let mut dup = false;
                    for rk in 0..run_n {
                        if run_offs[rk] == roff || run_op == m::AI_SPILL_LD && run_regs[rk] == rg {
                            dup = true;
                            break;
                        }
                    }
                    if dup {
                        break;
                    }
                    run_regs[run_n] = rg;
                    run_offs[run_n] = roff;
                    run_n += 1;
                    j += 1;
                }
                if run_n >= 2 {
                    // Record debug rows & register masks for every instruction in the run.
                    for k_i in i..j {
                        let r_ins = mf.insts[k_i];
                        if (r_ins.fl & m::AIF_DEAD) != 0 {
                            continue;
                        }
                        if r_ins.line_idx != 0 {
                            place::row(&mut ctx.cr.rows, ctx.code.len() as u32, r_ins.line_idx);
                        }
                        let wm_r = inst_writes_mask(mf, &r_ins);
                        written_all |= wm_r;
                        ctx.fp_zero_mask &= ~((wm_r >> 32) as u32);
                        if ctx.in_warm {
                            warm_written |= wm_r | inst_reads_mask(mf, &r_ins);
                        }
                    }
                    ctx.note_base(a::SP);
                    // Insertion sort by offset ascending.
                    for a_i in 1..run_n {
                        let key_o = run_offs[a_i];
                        let key_r = run_regs[a_i];
                        let mut b_i = a_i;
                        while b_i > 0 && run_offs[b_i - 1] > key_o {
                            run_offs[b_i] = run_offs[b_i - 1];
                            run_regs[b_i] = run_regs[b_i - 1];
                            b_i -= 1;
                        }
                        run_offs[b_i] = key_o;
                        run_regs[b_i] = key_r;
                    }
                    let step = run_sz as i64;
                    let mk = mkind_of(run_sz, run_fp, false);
                    let is_ld = run_op == m::AI_SPILL_LD;
                    // Check if any adjacent pair has a far offset (> pair limit) and benefits from `x17` base.
                    let mut need_x17 = false;
                    let min_off = run_offs[0];
                    let max_off = run_offs[run_n - 1];
                    let span_fits = if run_sz == 16 {
                        qpair_fits(max_off - min_off)
                    } else {
                        xpair_fits(max_off - min_off)
                    };
                    if span_fits {
                        let mut rk: usize = 0;
                        while rk + 1 < run_n {
                            if run_offs[rk + 1] == run_offs[rk] + step {
                                let direct_fits = if run_sz == 16 {
                                    qpair_fits(run_offs[rk])
                                } else {
                                    xpair_fits(run_offs[rk])
                                };
                                if !direct_fits {
                                    need_x17 = true;
                                    break;
                                }
                                rk += 2;
                            } else {
                                rk += 1;
                            }
                        }
                    }
                    let base_reg = if need_x17 {
                        ctx.add_off(a::IP1, a::SP, min_off);
                        a::IP1
                    } else {
                        a::SP
                    };
                    let base_off = if need_x17 {
                        min_off
                    } else {
                        0i64
                    };
                    let mut rk: usize = 0;
                    while rk < run_n {
                        let rel = run_offs[rk] - base_off;
                        let pair_fits = if run_sz == 16 {
                            qpair_fits(rel)
                        } else {
                            xpair_fits(rel)
                        };
                        if rk + 1 < run_n && run_offs[rk + 1] == run_offs[rk] + step && pair_fits {
                            ctx.put(
                                a::ldstp(mk, is_ld, 2, run_regs[rk] & 31, run_regs[rk + 1] & 31, base_reg, rel as i32),
                            );
                            rk += 2;
                        } else {
                            ctx.mem(mk, is_ld, run_regs[rk], base_reg, rel);
                            rk += 1;
                        }
                    }
                    i = j;
                    continue;
                }
            }
            if ins.line_idx != 0 {
                place::row(&mut ctx.cr.rows, ctx.code.len() as u32, ins.line_idx);
            }
            let wm = inst_writes_mask(mf, &ins);
            written_all |= wm;
            if ctx.in_warm {
                warm_written |= wm | inst_reads_mask(mf, &ins);
            }
            let vol_start = ctx.code.len() as u32;
            let mut vol_end = NONE;

            switch ins.op {
                m::AI_NOP => {},
                m::AI_COPY => {
                    if (ins.fl & m::AIF_FP) != 0 {
                        let d = ins.dst & 31;
                        let s = ins.src0 & 31;
                        let dbit = 1u32 << d;
                        let sbit = 1u32 << s;
                        if (ctx.fp_zero_mask & sbit) != 0 {
                            if (ctx.fp_zero_mask & dbit) == 0 {
                                if ins.sz == 16 {
                                    ctx.put(a::vmov(true, d, s));
                                } else if ins.sz == 4 {
                                    ctx.put(a::fmov(false, d, s));
                                } else {
                                    ctx.put(a::fmov(true, d, s));
                                }
                                ctx.fp_zero_mask |= dbit;
                            }
                        } else {
                            ctx.fp_zero_mask &= ~dbit;
                            if ins.dst != ins.src0 {
                                if ins.sz == 16 {
                                    ctx.put(a::vmov(true, d, s));
                                } else if ins.sz == 4 {
                                    ctx.put(a::fmov(false, d, s));
                                } else {
                                    ctx.put(a::fmov(true, d, s));
                                }
                            }
                        }
                    } else {
                        let d = ins.dst & 31;
                        let s = ins.src0 & 31;
                        if d != s || ins.sz == 4 && (ins.fl & m::AIF_NO_COALESCE) != 0 {
                            ctx.put(a::mov_reg(ins.sz == 8, d, s));
                        }
                    }
                },
                m::AI_MOVI => {
                    ctx.mov_imm(ins.dst & 31, imm_of(mf, &ins) as u64, ins.sz == 8);
                },
                m::AI_FMOVI => {
                    let w0 = if ins.imm_idx != m::NO_REG && ins.imm_idx as usize < mf.imm_pool.len() {
                        mf.imm_pool[ins.imm_idx as usize] as u64
                    } else {
                        0u64
                    };
                    let w1 = if ins.sz == 16 && ins.imm_idx != m::NO_REG && ins.imm_idx as usize + 1 < mf.imm_pool.len() {
                        mf.imm_pool[ins.imm_idx as usize + 1] as u64
                    } else {
                        0u64
                    };
                    ctx.emit_fconst(ins.dst, ins.sz, w0, w1);
                },
                m::AI_ADROFF => {
                    let (base, off) = ctx.resolve_mem_base(ins.base, ins.disp);
                    ctx.add_off(ins.dst & 31, base, off);
                },
                m::AI_SYMADDR => {
                    ctx.emit_symaddr(ins.dst & 31, ins.sub, ins.disp as u32);
                },
                m::AI_RAW => {
                    let mut w = ins.imm_idx;
                    let fl = ins.sub;
                    if (fl & m::RAW_RD_TIED) != 0 {
                        if (fl & m::RAW_NO_WR) != 0 {
                            if m::is_phys(ins.src0) {
                                w |= ins.src0 & 31;
                            }
                        } else {
                            w |= ins.dst & 31;
                        }
                        if (fl & m::RAW_RN) != 0 && m::is_phys(ins.src1) {
                            w |= (ins.src1 & 31) << 5;
                        }
                        if (fl & m::RAW_RM) != 0 && m::is_phys(ins.src2) {
                            w |= (ins.src2 & 31) << 16;
                        }
                    } else {
                        if (fl & m::RAW_RD) != 0 && m::is_phys(ins.dst) {
                            w |= ins.dst & 31;
                        }
                        if (fl & m::RAW_RN) != 0 && m::is_phys(ins.src0) {
                            w |= (ins.src0 & 31) << 5;
                        }
                        if (fl & m::RAW_RM_AS_RN) != 0 && m::is_phys(ins.src0) {
                            w |= (ins.src0 & 31) << 16;
                        } else if (fl & m::RAW_RM) != 0 && m::is_phys(ins.src1) {
                            w |= (ins.src1 & 31) << 16;
                        }
                        if (fl & m::RAW_RA) != 0 && m::is_phys(ins.src2) {
                            w |= (ins.src2 & 31) << 10;
                        }
                        if (fl & m::RAW_DST_RT2) != 0 && m::is_phys(ins.dst2) {
                            w |= (ins.dst2 & 31) << 10;
                        }
                    }
                    if ins.base == m::MEM_SP_SLOT {
                        ctx.note_base(a::SP);
                    }
                    ctx.put(w);
                },
                m::AI_LOAD | m::AI_SPILL_LD => {
                    let mk = mkind_of(ins.sz, (ins.fl & m::AIF_FP) != 0, (ins.fl & m::AIF_SIGNED) != 0);
                    if (ins.fl & m::AIF_NO_LDP) != 0 {
                        ctx.no_ldp.push(ctx.code.len() as u32);
                    }
                    if (ins.fl & m::AIF_POST_IDX) != 0 {
                        ctx.put(a::ldst_post(mk, true, ins.dst & 31, ins.base & 31, ins.disp));
                    } else {
                        let (base, off) = ctx.resolve_mem_base(ins.base, ins.disp);
                        ctx.mem(mk, true, ins.dst, base, off);
                    }
                },
                m::AI_STORE | m::AI_SPILL_ST => {
                    let (base, off) = ctx.resolve_mem_base(ins.base, ins.disp);
                    let mk = mkind_of(ins.sz, (ins.fl & m::AIF_FP) != 0, false);
                    if (ins.fl & m::AIF_NO_LDP) != 0 {
                        ctx.no_ldp.push(ctx.code.len() as u32);
                    }
                    ctx.mem(mk, false, ins.src0, base, off);
                },
                m::AI_LOAD_IX => {
                    let mk = mkind_of(ins.sz, (ins.fl & m::AIF_FP) != 0, (ins.fl & m::AIF_SIGNED) != 0);
                    let scaled = (ins.sub & 1) != 0;
                    let opt = if ins.sub < 2 {
                        3u32
                    } else if ins.sub < 4 {
                        2u32
                    } else {
                        6u32
                    };
                    let base = if ins.base == m::MEM_SP_SLOT {
                        ctx.note_base(a::SP);
                        a::SP
                    } else {
                        ins.base & 31
                    };
                    ctx.put(a::ldst_ext(mk, true, ins.dst & 31, base, ins.idx & 31, scaled, opt));
                },
                m::AI_STORE_IX => {
                    let mk = mkind_of(ins.sz, (ins.fl & m::AIF_FP) != 0, false);
                    let scaled = (ins.sub & 1) != 0;
                    let opt = if ins.sub < 2 {
                        3u32
                    } else if ins.sub < 4 {
                        2u32
                    } else {
                        6u32
                    };
                    let base = if ins.base == m::MEM_SP_SLOT {
                        ctx.note_base(a::SP);
                        a::SP
                    } else {
                        ins.base & 31
                    };
                    ctx.put(a::ldst_ext(mk, false, ins.src0 & 31, base, ins.idx & 31, scaled, opt));
                },
                m::AI_LOAD_SYM => {
                    let ms = mf.syms[ins.disp as usize];
                    let os = if ms.lir_sym != NONE {
                        ctx.cr.osym_of(ms.lir_sym)
                    } else {
                        ms.obj_sym
                    };
                    let mk = mkind_of(ins.sz, (ins.fl & m::AIF_FP) != 0, (ins.fl & m::AIF_SIGNED) != 0);
                    ctx.reloc(a::R_PAGE21, os, ms.addend);
                    ctx.put(a::adr(true, a::IP1, 0));
                    ctx.reloc(a::R_PAGEOFF12, os, ms.addend);
                    ctx.put(a::ldst_uimm(mk, true, ins.dst & 31, a::IP1, 0));
                },
                m::AI_STORE_SYM => {
                    let ms = mf.syms[ins.disp as usize];
                    let os = if ms.lir_sym != NONE {
                        ctx.cr.osym_of(ms.lir_sym)
                    } else {
                        ms.obj_sym
                    };
                    let mk = mkind_of(ins.sz, (ins.fl & m::AIF_FP) != 0, false);
                    ctx.reloc(a::R_PAGE21, os, ms.addend);
                    ctx.put(a::adr(true, a::IP1, 0));
                    ctx.reloc(a::R_PAGEOFF12, os, ms.addend);
                    ctx.put(a::ldst_uimm(mk, false, ins.src0 & 31, a::IP1, 0));
                },
                m::AI_LDP => {
                    let mk = if (ins.fl & m::AIF_FP) != 0 {
                        if ins.sz == 16 {
                            a::M_VQ
                        } else if ins.sz == 8 {
                            a::M_VD
                        } else {
                            a::M_VS
                        }
                    } else {
                        ast::pick(ins.sz == 8, a::M_X, a::M_W)
                    };
                    if (ins.fl & m::AIF_POST_IDX) != 0 {
                        ctx.put(a::ldstp(mk, true, 1, ins.dst & 31, ins.dst2 & 31, ins.base & 31, ins.disp));
                    } else {
                        let (base, off) = ctx.resolve_mem_base(ins.base, ins.disp);
                        ctx.note_base(base);
                        let fits = ins.sz == 16 && qpair_fits(off) || ins.sz == 8 && xpair_fits(off) || ins.sz == 4 && (off & 3) == 0 && off >= -256 && off <= 252;
                        if fits {
                            ctx.put(a::ldstp(mk, true, 2, ins.dst & 31, ins.dst2 & 31, base, off as i32));
                        } else {
                            ctx.mem(mk, true, ins.dst, base, off);
                            ctx.mem(mk, true, ins.dst2, base, off + ins.sz as i64);
                        }
                    }
                },
                m::AI_STP => {
                    let (base, off) = ctx.resolve_mem_base(ins.base, ins.disp);
                    let mk = if (ins.fl & m::AIF_FP) != 0 {
                        if ins.sz == 16 {
                            a::M_VQ
                        } else if ins.sz == 8 {
                            a::M_VD
                        } else {
                            a::M_VS
                        }
                    } else {
                        ast::pick(ins.sz == 8, a::M_X, a::M_W)
                    };
                    ctx.note_base(base);
                    let fits = ins.sz == 16 && qpair_fits(off) || ins.sz == 8 && xpair_fits(off) || ins.sz == 4 && (off & 3) == 0 && off >= -256 && off <= 252;
                    if fits {
                        ctx.put(a::ldstp(mk, false, 2, ins.src0 & 31, ins.src1 & 31, base, off as i32));
                    } else {
                        ctx.mem(mk, false, ins.src0, base, off);
                        ctx.mem(mk, false, ins.src1, base, off + ins.sz as i64);
                    }
                },
                m::AI_JMP => {
                    let tgt = if i as u32 == inv_jmp_inst[b] {
                        inv_jmp_tgt[b]
                    } else if ins.disp as usize < nb {
                        alias_blk[ins.disp as usize]
                    } else {
                        ins.disp as u32
                    };
                    let cross_sw = ctx.cr.shrink && ctx.cr.fat == NONE && tgt as usize < nb && (mf.blocks[tgt as usize].flags & m::MBF_AFTER) != 0;
                    if tgt != next_emit_blk || cross_sw {
                        br_fixups.push((ctx.code.len() as u32, tgt));
                        ctx.put(a::b(0));
                    }
                },
                m::AI_BCC => {
                    let inv = i as u32 == inv_br_inst[b];
                    let tgt = if inv {
                        inv_br_tgt[b]
                    } else if ins.disp as usize < nb {
                        alias_blk[ins.disp as usize]
                    } else {
                        ins.disp as u32
                    };
                    let cc = if inv {
                        a::invert(ins.sub)
                    } else {
                        ins.sub as u32
                    };
                    if cfg.far {
                        ctx.put(a::bcond(a::invert(cc), 8));
                        br_fixups.push((ctx.code.len() as u32, tgt));
                        ctx.put(a::b(0));
                    } else {
                        br_fixups.push((ctx.code.len() as u32, tgt));
                        ctx.put(a::bcond(cc, 0));
                    }
                },
                m::AI_CBZ => {
                    let inv = i as u32 == inv_br_inst[b];
                    let tgt = if inv {
                        inv_br_tgt[b]
                    } else if ins.disp as usize < nb {
                        alias_blk[ins.disp as usize]
                    } else {
                        ins.disp as u32
                    };
                    let sf = (ins.fl & m::AIF_64) != 0;
                    let nz = ins.sub != 0 != inv;
                    if cfg.far {
                        ctx.put(a::cbz(sf, !nz, ins.src0 & 31, 8));
                        br_fixups.push((ctx.code.len() as u32, tgt));
                        ctx.put(a::b(0));
                    } else {
                        br_fixups.push((ctx.code.len() as u32, tgt));
                        ctx.put(a::cbz(sf, nz, ins.src0 & 31, 0));
                    }
                },
                m::AI_TBZ => {
                    let inv = i as u32 == inv_br_inst[b];
                    let tgt = if inv {
                        inv_br_tgt[b]
                    } else if ins.disp as usize < nb {
                        alias_blk[ins.disp as usize]
                    } else {
                        ins.disp as u32
                    };
                    let nz = ins.imm_idx != 0 != inv;
                    if cfg.far {
                        ctx.put(a::tbz(!nz, ins.src0 & 31, ins.sub, 8));
                        br_fixups.push((ctx.code.len() as u32, tgt));
                        ctx.put(a::b(0));
                    } else {
                        br_fixups.push((ctx.code.len() as u32, tgt));
                        ctx.put(a::tbz(nz, ins.src0 & 31, ins.sub, 0));
                    }
                },
                m::AI_JTBL => {
                    let jt = mf.jtbls[ins.imm_idx as usize];
                    let ix = ins.src0 & 31;
                    let sf = (ins.fl & m::AIF_64) != 0;
                    let span = jt.tgt_len;
                    if jt.def_blk != m::NONE_BLK {
                        let jt_def = if jt.def_blk as usize < nb {
                            alias_blk[jt.def_blk as usize]
                        } else {
                            jt.def_blk
                        };
                        if span - 1 < 4096 {
                            ctx.put(a::cmp_imm(sf, ix, span - 1));
                        } else {
                            ctx.mov_imm(a::IP1, span - 1, sf);
                            ctx.put(a::addsub_reg(sf, 1, true, a::ZR, ix, a::IP1, 0, 0));
                        }
                        if cfg.far {
                            ctx.put(a::bcond(a::LS, 8));
                            br_fixups.push((ctx.code.len() as u32, jt_def));
                            ctx.put(a::b(0));
                        } else {
                            br_fixups.push((ctx.code.len() as u32, jt_def));
                            ctx.put(a::bcond(a::HI, 0));
                        }
                    }
                    // Compact 1-byte rodata table when eligible, else inline `b` table.
                    if !cfg.wide_jt && !cfg.far && span >= 16 && span <= 256 && mf.insts.len() <= 600 {
                        let mut zs = Vector::<u8>::new();
                        zs.resize_default(span as usize);
                        let tk = ctx.cr.rodata_sym("__sc_tab.", &zs, 0);
                        let ro_off = ctx.cr.obj().syms[tk as usize].off as u32;
                        let ext: u32 = ast::pick(sf, 3u32, 2u32);
                        ctx.reloc(a::R_PAGE21, tk, 0);
                        ctx.put(a::adr(true, a::IP0, 0));
                        ctx.reloc(a::R_PAGEOFF12, tk, 0);
                        ctx.put(a::add_imm(true, a::IP0, a::IP0, 0));
                        ctx.put(a::ldst_ext(a::M_B, true, a::IP1, a::IP0, ix, false, ext));
                        let adr_w = ctx.code.len() as u32;
                        ctx.put(a::adr(false, a::IP0, 0));
                        ctx.put(a::addsub_ext(true, 0, false, a::IP0, a::IP0, a::IP1, 2, 2));
                        ctx.put(0xD61F0000u32 | a::IP0 << 5);
                        let ent_start = ctx.cjt_ent.len() as u32;
                        ctx.cjt_hdr.push(adr_w as u64 << 32 | ro_off as u64);
                        ctx.cjt_meta.push(ent_start as u64 << 32 | span as u64);
                        for k in 0..span {
                            let raw_tb = mf.jt_targets[(jt.tgt_off + k) as usize];
                            let tb = if raw_tb as usize < nb {
                                alias_blk[raw_tb as usize]
                            } else {
                                raw_tb
                            };
                            cjt_fixups.push((ctx.cjt_ent.len() as u32, tb));
                            ctx.cjt_ent.push(0);
                        }
                    } else {
                        ctx.put(a::adr(false, a::IP0, 12));
                        ctx.put(a::addsub_ext(true, 0, false, a::IP0, a::IP0, ix, 2 | sf as u32, 2));
                        ctx.put(0xD61F0000u32 | a::IP0 << 5);
                        for k in 0..span {
                            let raw_tb = mf.jt_targets[(jt.tgt_off + k) as usize];
                            let tb = if raw_tb as usize < nb {
                                alias_blk[raw_tb as usize]
                            } else {
                                raw_tb
                            };
                            jt_fixups.push((ctx.code.len() as u32, tb));
                            ctx.put(a::b(0));
                        }
                    }
                },
                m::AI_CALL => {
                    called = true;
                    let mc = mf.calls[ins.imm_idx as usize];
                    if mc.is_indirect {
                        let tr = ins.src0 & 31;
                        ctx.call_at.push(ctx.code.len() as u32);
                        ctx.call_rd.push(mc.arg_mask | m::rbit(tr) | m::rbit(29) | m::rbit(30));
                        ctx.call_clob.push(mc.clob_mask);
                        ctx.put(a::blr(tr));
                    } else {
                        let mut os = if mc.obj_sym != NONE {
                            mc.obj_sym
                        } else {
                            ctx.cr.osym_of(mc.lir_sym)
                        };
                        if mc.is_tick && has_tick && tick_gp[ins.imm_idx as usize] {
                            let is_both = ctx.cr.obj().name_of(os) == place::TK_BOTH_SYM;
                            os = ctx.cr.obj().sym(
                                if is_both {
                                    place::TK_BOTH_GP_SYM
                                } else {
                                    place::TK_PRE_GP_SYM
                                },
                            );
                        }
                        if mc.got_ind {
                            ctx.reloc(a::R_GOT_PAGE21, os, 0);
                            ctx.put(a::adr(true, a::IP0, 0));
                            ctx.reloc(a::R_GOT_PAGEOFF12, os, 0);
                            ctx.put(a::ldst_uimm(a::M_X, true, a::IP0, a::IP0, 0));
                            ctx.call_at.push(ctx.code.len() as u32);
                            ctx.call_rd.push(mc.arg_mask | m::rbit(a::IP0) | m::rbit(29) | m::rbit(30));
                            ctx.call_clob.push(mc.clob_mask);
                            ctx.put(a::blr(a::IP0));
                        } else {
                            if mc.is_noret {
                                ctx.noret_rels.push(
                                    ctx.cr.rels.len() as u32 | ast::pick(mc.is_term_noret, NORET_TERM, 0u32),
                                );
                            } else if mc.is_const_thunk {
                                ctx.const_rels.push(ctx.cr.rels.len() as u64 << 32 | mc.pkg_sym as u64);
                                ctx.const_argm.push(mc.arg_mask);
                            }
                            ctx.reloc(a::R_BRANCH26, os, 0);
                            ctx.call_at.push(ctx.code.len() as u32);
                            ctx.call_rd.push(mc.arg_mask | m::rbit(29) | m::rbit(30));
                            ctx.call_clob.push(mc.clob_mask);
                            ctx.put(a::bl(0));
                        }
                    }
                },
                m::AI_TAILCALL => {
                    let mc = mf.calls[ins.imm_idx as usize];
                    if mc.is_indirect {
                        let tr = ins.src0 & 31;
                        if tr != a::IP0 {
                            let mut folded_ld = false;
                            if ctx.code.len() > 0 && (mc.arg_mask & m::rbit(tr)) == 0 {
                                let prev = ctx.code[ctx.code.len() - 1];
                                let is_ld64 = (prev & 0xFFC00000) == 0xF9400000 || (prev & 0xFFE00C00) == 0xF8400000 || (prev & 0xFFE00C00) == 0xF8600800;
                                if is_ld64 && (prev & 31) == tr {
                                    ctx.code[ctx.code.len() - 1] = prev & ~31u32 | a::IP0;
                                    folded_ld = true;
                                }
                            }
                            if !folded_ld {
                                ctx.put(a::mov_reg(true, a::IP0, tr));
                            }
                        }
                        ctx.cr.tails.push(ctx.code.len() as u64 << 32 | NONE as u64);
                        ctx.put(a::b(0));
                    } else if mc.got_ind {
                        let mut os = if mc.obj_sym != NONE {
                            mc.obj_sym
                        } else {
                            ctx.cr.osym_of(mc.lir_sym)
                        };
                        if mc.is_tick && has_tick && tick_gp[ins.imm_idx as usize] {
                            let is_both = ctx.cr.obj().name_of(os) == place::TK_BOTH_SYM;
                            os = ctx.cr.obj().sym(
                                if is_both {
                                    place::TK_BOTH_GP_SYM
                                } else {
                                    place::TK_PRE_GP_SYM
                                },
                            );
                        }
                        ctx.reloc(a::R_GOT_PAGE21, os, 0);
                        ctx.put(a::adr(true, a::IP0, 0));
                        ctx.reloc(a::R_GOT_PAGEOFF12, os, 0);
                        ctx.put(a::ldst_uimm(a::M_X, true, a::IP0, a::IP0, 0));
                        ctx.cr.tails.push(ctx.code.len() as u64 << 32 | NONE as u64);
                        ctx.put(a::b(0));
                    } else {
                        let mut os = if mc.obj_sym != NONE {
                            mc.obj_sym
                        } else {
                            ctx.cr.osym_of(mc.lir_sym)
                        };
                        if mc.is_tick && has_tick && tick_gp[ins.imm_idx as usize] {
                            let is_both = ctx.cr.obj().name_of(os) == place::TK_BOTH_SYM;
                            os = ctx.cr.obj().sym(
                                if is_both {
                                    place::TK_BOTH_GP_SYM
                                } else {
                                    place::TK_PRE_GP_SYM
                                },
                            );
                        }
                        ctx.cr.tails.push(ctx.code.len() as u64 << 32 | os as u64);
                        ctx.put(a::b(0));
                    }
                },
                m::AI_RET => {
                    ctx.cr.epi.push(ctx.code.len() as u32);
                    ctx.put(a::b(0));
                },
                m::AI_TRAP => {
                    ctx.put(a::brk(1));
                },
                m::AI_MEMCPY => {
                    let (db, doff) = ctx.resolve_mem_base(ins.base, 0);
                    let sb = ins.src0 & 31;
                    ctx.copy_mem(db, doff, sb, 0, ins.disp as u32);
                },
                m::AI_MEM_COPY_SLOTS => {
                    let packed = imm_of(mf, &ins) as u64;
                    let doff_raw = ((packed & 0xFFFFFFFFu64) as u32) as i32;
                    let soff_raw = ((packed >> 32) as u32) as i32;
                    let (db, doff) = ctx.resolve_mem_base(ins.base, doff_raw);
                    let (sb, soff) = ctx.resolve_mem_base(ins.src0, soff_raw);
                    ctx.copy_mem(db, doff, sb, soff, ins.disp as u32);
                },
                m::AI_MEMSET => {
                    let packed = imm_of(mf, &ins) as u64;
                    let doff_raw = ((packed & 0xFFFFFFFFu64) as u32) as i32;
                    let cbyte_u = (packed >> 32) as u32;
                    let cbyte = if cbyte_u == 0x100u32 {
                        -1i32
                    } else {
                        cbyte_u as i32
                    };
                    let (db, doff) = ctx.resolve_mem_base(ins.base, doff_raw);
                    ctx.emit_memset(db, doff, ins.src0, cbyte, ins.disp as u32, (ins.sub & 1) != 0);
                },
                m::AI_ATOMIC => {
                    vol_end = ctx.emit_atomic(&ins);
                },
                m::AI_FENCE => {
                    if (ins.sub & 7) != MO_RELAXED {
                        ctx.put(a::DMB_ISH);
                    }
                },
                m::AI_ASM => {
                    if !ctx.emit_asm(&ins, &mut br_fixups) {
                        return false;
                    }
                },
                m::AI_INTRIN => {
                    let mi = mf.intrins[ins.imm_idx as usize];
                    let text = mf.asm_text.as_str().slice(mi.text_off as usize, (mi.text_off + mi.text_len) as usize);
                    let mut rels = Vector::<asmr::InlRel>::new();
                    let mut err = String::new();
                    if !asmr::Asm::inline_a64(text, cfg.apple, ctx.code, &mut rels, &mut err) {
                        ctx.cr.err.format_into("intrinsic: {}", err.as_str());
                        return false;
                    }
                },
                m::AI_SYS => {
                    let s = ins.sub as u16;
                    if s == SYS_BARRIER || s == SYS_KEEP {
                        // no-op
                    } else if s == SYS_SPIN {
                        ctx.put(a::ISB);
                    } else if s == SYS_SFENCE {
                        ctx.put(a::DMB_ISHST);
                    } else if sys_is_prefetch(s) {
                        let prfop = if s == SYS_PREFETCH_R0 {
                            0u32
                        } else if s == SYS_PREFETCH_RNTA {
                            1u32
                        } else if s == SYS_PREFETCH_R1 {
                            2u32
                        } else if s == SYS_PREFETCH_R2 {
                            4u32
                        } else if s == SYS_PREFETCH_W0 {
                            16u32
                        } else if s == SYS_PREFETCH_WNTA {
                            17u32
                        } else if s == SYS_PREFETCH_W1 {
                            18u32
                        } else {
                            20u32
                        };
                        ctx.put(a::prfm(prfop, ins.src0 & 31, 0));
                    } else if s == SYS_SVE {
                        let rd = ins.dst & 31;
                        let os = ctx.cr.obj().sym("__sc_sve");
                        let got = cfg.elf && ctx.cr.p().pic;
                        ctx.reloc(ast::pick(got, a::R_GOT_PAGE21, a::R_PAGE21), os, 0);
                        ctx.put(a::adr(true, rd, 0));
                        if got {
                            ctx.reloc(a::R_GOT_PAGEOFF12, os, 0);
                            ctx.put(a::ldst_uimm(a::M_X, true, rd, rd, 0));
                        } else {
                            ctx.reloc(a::R_PAGEOFF12, os, 0);
                        }
                        ctx.put(a::ldst_uimm(a::M_B, true, rd, rd, 0));
                    } else if s == SYS_CYCLES {
                        ctx.put(a::mrs_cntvct(ins.dst & 31));
                    } else if s == SYS_SVL {
                        ctx.put(a::rdsvl1(ins.dst & 31));
                    } else if s == SYS_TPIDRRO {
                        ctx.put(a::mrs_tpidrro(ins.dst & 31));
                    } else if s == SYS_FPSAVE {
                        ctx.put(a::mrs_fpcr(a::IP0));
                        ctx.mem(a::M_X, false, a::IP0, ins.src0 & 31, 0);
                    } else {
                        ctx.cr.err.format_into("unsupported a64 AI_SYS {}", s);
                        return false;
                    }
                },
                m::AI_RETADDR => {
                    let rd = ins.dst & 31;
                    if ins.sub == 0 {
                        ctx.put(a::mov_reg(true, rd, a::LR));
                    } else {
                        out.used_fp_retaddr = true;
                        ctx.mem(a::M_X, true, rd, a::FP, 8);
                    }
                },
                m::AI_CANARY_ST => {
                    ctx.emit_guard(a::IP0);
                    ctx.mem(a::M_X, false, a::IP0, a::SP, ins.disp);
                },
                m::AI_CANARY_CHK => {
                    ctx.emit_guard(a::IP0);
                    ctx.mem(a::M_X, true, a::IP1, a::SP, ins.disp);
                    ctx.put(a::addsub_reg(true, 1, true, a::ZR, a::IP0, a::IP1, 0, 0));
                    ctx.put(a::bcond(a::EQ, 8));
                    let fail = ctx.cr.obj().sym("__stack_chk_fail");
                    ctx.noret_rels.push(ctx.cr.rels.len() as u32 | NORET_TERM);
                    ctx.reloc(a::R_BRANCH26, fail, 0);
                    ctx.put(a::bl(0));
                },
                m::AI_DIT_ON => {
                    let rd = ins.dst & 31;
                    let skip = ctx.emit_dit_supported();
                    ctx.put(MRS_DIT_BASE | rd);
                    ctx.put(a::tbz(true, rd, 24, 12));
                    ctx.put(MSR_DIT_1);
                    ctx.put(a::ISB);
                    if skip != NONE {
                        ctx.code[skip as usize] = a::cbz(
                            false,
                            false,
                            a::IP0,
                            4 * (ctx.code.len() as u32 - skip) as i32,
                        );
                    }
                },
                m::AI_DIT_OFF => {
                    let rs = ins.src0 & 31;
                    let skip = ctx.emit_dit_supported();
                    ctx.put(a::tbz(true, rs, 24, 8));
                    ctx.put(MSR_DIT_0);
                    if skip != NONE {
                        ctx.code[skip as usize] = a::cbz(
                            false,
                            false,
                            a::IP0,
                            4 * (ctx.code.len() as u32 - skip) as i32,
                        );
                    }
                },
                m::AI_LD3 => {
                    let base = ins.base & 31;
                    // `ld3 {v0.T, v1.T, v2.T}, [base]` (encoding passed in `imm_idx`).
                    ctx.put(ins.imm_idx | base << 5);
                },
                m::AI_MASKED_MEM => {
                    // sub: bit0=store, bit1=gather, bits2..3=eb_log2, bits4..5=ib_log2, bit6=q(16B)
                    let store = (ins.sub & 1) != 0;
                    let gather = (ins.sub & 2) != 0;
                    let eb_sh = (ins.sub >> 2 & 3) as u32;
                    let ib_sh = (ins.sub >> 4 & 3) as u32;
                    let q = (ins.sub & 64) != 0;
                    let eb = 1u32 << eb_sh;
                    let nb: u32 = if q {
                        16
                    } else {
                        8
                    };
                    let n = nb / eb;
                    let p = ins.base & 31;
                    let act = if m::is_phys(ins.src1) {
                        ins.src1 & 31
                    } else {
                        31u32
                    };
                    let rd = if store {
                        ins.src0 & 31
                    } else {
                        ins.dst & 31
                    };
                    let mk = mkind_of(eb as u8, false, false);
                    if gather {
                        let ri = ins.src2 & 31;
                        // `p` holds pointer to slice struct (`[p, #0]` = base data ptr).
                        ctx.mem(a::M_X, true, a::IP0, p, 0);
                        for k in 0..n {
                            let w0 = ctx.code.len();
                            if act < 31 {
                                ctx.put(a::tbz(false, act, k, 0));
                            }
                            let im = (k << 1 | 1) << ib_sh;
                            ctx.put(0x0E003C00 | a::on(ib_sh == 3, 1u32 << 30) | im << 16 | ri << 5 | a::IP1);
                            ctx.put(a::addsub_reg(true, 0, false, a::IP1, a::IP0, a::IP1, 0, eb_sh));
                            ctx.mem(mk, true, a::IP1, a::IP1, 0);
                            let em = (k << 1 | 1) << eb_sh;
                            ctx.put(0x4E001C00 | em << 16 | a::IP1 << 5 | rd);
                            if act < 31 {
                                ctx.code[w0] = a::tbz(false, act, k, (ctx.code.len() as i32 - w0 as i32) * 4);
                            }
                        }
                    } else {
                        for k in 0..n {
                            let w0 = ctx.code.len();
                            if act < 31 {
                                ctx.put(a::tbz(false, act, k, 0));
                            }
                            let im = (k << 1 | 1) << eb_sh;
                            if k == 0 {
                                let sz_tbl: [u32; 4] = [0x0000, 0x4000, 0x8000, 0x8400];
                                ctx.put(0x0D000000 | a::on(!store, 1u32 << 22) | sz_tbl[eb_sh as usize] | p << 5 | rd);
                            } else if store {
                                ctx.put(0x0E003C00 | a::on(eb == 8, 1u32 << 30) | im << 16 | rd << 5 | a::IP0);
                                ctx.mem(mk, false, a::IP0, p, k * eb);
                            } else {
                                ctx.mem(mk, true, a::IP0, p, k * eb);
                                ctx.put(0x4E001C00 | im << 16 | a::IP0 << 5 | rd);
                            }
                            if act < 31 {
                                ctx.code[w0] = a::tbz(false, act, k, (ctx.code.len() as i32 - w0 as i32) * 4);
                            }
                        }
                    }
                },
                m::AI_VASTART => {
                    let ra = ins.base & 31;
                    if cfg.apple {
                        ctx.add_off(a::IP0, a::FP, ins.disp);
                        ctx.mem(a::M_X, false, a::IP0, ra, 0);
                    } else {
                        // Standard AAPCS64 va_list: {stack, gr_top, vr_top, gr_offs, vr_offs}
                        let va_save = cfg.va_save;
                        let ngp = ctx.cr.self_lay.named_gp as i32;
                        let nvr = ctx.cr.self_lay.named_vr as i32;
                        ctx.add_off(a::IP0, a::FP, ins.disp);
                        ctx.mem(a::M_X, false, a::IP0, ra, 0);
                        ctx.add_off(a::IP0, a::SP, va_save as i64 + 64);
                        ctx.mem(a::M_X, false, a::IP0, ra, 8);
                        ctx.add_off(a::IP0, a::SP, va_save as i64 + 192);
                        ctx.mem(a::M_X, false, a::IP0, ra, 16);
                        ctx.mov_imm(a::IP0, ((-(8 * (8 - ngp))) as i64) as u64, false);
                        ctx.mem(a::M_W, false, a::IP0, ra, 24);
                        ctx.mov_imm(a::IP0, ((-(16 * (8 - nvr))) as i64) as u64, false);
                        ctx.mem(a::M_W, false, a::IP0, ra, 28);
                    }
                },
                m::AI_VAARG => {
                    let va = mf.vaargs[ins.imm_idx as usize];
                    let ra = ins.base & 31;
                    let sz = va.bytes;
                    let al16 = va.align == 16;
                    if cfg.apple {
                        ctx.mem(a::M_X, true, a::IP0, ra, 0);
                        if sz > 16 {
                            // Non-HFA/HVA values above 16 bytes (including >16B SIMD vectors) pass by reference in an
                            // 8-byte slot on Apple arm64.
                            ctx.put(a::add_imm(true, a::IP1, a::IP0, 8));
                            ctx.mem(a::M_X, false, a::IP1, ra, 0);
                            ctx.mem(a::M_X, true, a::IP0, a::IP0, 0);
                        } else {
                            if al16 {
                                ctx.put(a::add_imm(true, a::IP0, a::IP0, 15));
                                ctx.put(a::logic_imm(true, 0, a::IP0, a::IP0, a::logical_imm(~15u64, true)));
                            }
                            ctx.put(a::add_imm(true, a::IP1, a::IP0, sz + 7 & ~7u32));
                            ctx.mem(a::M_X, false, a::IP1, ra, 0);
                        }
                        if va.ret_slot >= 0 {
                            ctx.copy_mem(a::SP, va.ret_slot, a::IP0, 0, sz);
                        } else {
                            let mk = mkind_of(sz as u8, va.is_fp, false);
                            ctx.mem(mk, true, ins.dst, a::IP0, 0);
                        }
                    } else {
                        // Standard AAPCS64 va_arg using IP0 (ap) and IP1 (off).
                        let vr = va.is_fp || va.is_hfa;
                        let n: u32 = if va.is_hfa {
                            va.hfa_n
                        } else if vr {
                            1
                        } else {
                            (sz + 7) / 8
                        };
                        let byref = !vr && sz > 16;
                        let field: i64 = ast::pick(vr, 28i64, 24i64);
                        let step: u32 = if vr {
                            16 * n
                        } else if byref {
                            8
                        } else {
                            8 * n
                        };
                        ctx.mem(a::M_SW, true, a::IP1, ra, field);
                        let w_stack = ctx.code.len();
                        ctx.put(a::tbz(false, a::IP1, 63, 0));
                        if !vr && al16 && !byref {
                            ctx.put(a::add_imm(true, a::IP1, a::IP1, 15));
                            ctx.put(a::logic_imm(true, 0, a::IP1, a::IP1, a::logical_imm(~15u64, true)));
                        }
                        ctx.put(a::add_imm(true, a::IP0, a::IP1, step));
                        ctx.mem(a::M_W, false, a::IP0, ra, field);
                        ctx.put(a::cmp_imm(true, a::IP0, 0));
                        let w_over = ctx.code.len();
                        ctx.put(a::bcond(a::GT, 0));
                        ctx.mem(a::M_X, true, a::IP0, ra, ast::pick(vr, 16i64, 8i64));
                        ctx.put(a::addsub_reg(true, 0, false, a::IP0, a::IP0, a::IP1, 0, 0));
                        if va.ret_slot >= 0 {
                            if va.is_hfa && n > 1 {
                                let es = va.hfa_sz as u32;
                                for k in 0..n {
                                    ctx.copy_mem(a::SP, va.ret_slot as i64 + (k * es) as i64, a::IP0, 16 * k, es);
                                }
                            } else {
                                ctx.copy_mem(a::SP, va.ret_slot, a::IP0, 0, sz);
                            }
                        } else {
                            let mk = mkind_of(sz as u8, va.is_fp, false);
                            ctx.mem(mk, true, ins.dst, a::IP0, 0);
                        }
                        let w_done = ctx.code.len();
                        ctx.put(a::b(0));
                        let stk_at = ctx.code.len();
                        ctx.code[w_stack] = a::tbz(false, a::IP1, 63, (stk_at as i32 - w_stack as i32) * 4);
                        ctx.code[w_over] = a::bcond(a::GT, (stk_at as i32 - w_over as i32) * 4);
                        ctx.mem(a::M_X, true, a::IP0, ra, 0);
                        if al16 && !byref {
                            ctx.put(a::add_imm(true, a::IP0, a::IP0, 15));
                            ctx.put(a::logic_imm(true, 0, a::IP0, a::IP0, a::logical_imm(~15u64, true)));
                        }
                        let used = if byref {
                            8u32
                        } else {
                            sz + 7 & ~7u32
                        };
                        ctx.put(a::add_imm(true, a::IP1, a::IP0, used));
                        ctx.mem(a::M_X, false, a::IP1, ra, 0);
                        if byref {
                            ctx.mem(a::M_X, true, a::IP0, a::IP0, 0);
                        }
                        if va.ret_slot >= 0 {
                            ctx.copy_mem(a::SP, va.ret_slot, a::IP0, 0, sz);
                        } else {
                            let mk = mkind_of(sz as u8, va.is_fp, false);
                            ctx.mem(mk, true, ins.dst, a::IP0, 0);
                        }
                        let done_at = ctx.code.len();
                        ctx.code[w_done] = a::b((done_at as i32 - w_done as i32) * 4);
                    }
                },
                _ => {
                    ctx.cr.err.format_into("unknown a64vmir op {}", ins.op);
                    return false;
                },
            }

            if ins.op == m::AI_CALL || ins.op == m::AI_TAILCALL || ins.op == m::AI_JMP || ins.op == m::AI_BCC || ins.op == m::AI_CBZ || ins.op == m::AI_TBZ || ins.op == m::AI_JTBL || ins.op == m::AI_ASM || ins.op == m::AI_INTRIN || ins.op == m::AI_RET || ins.op == m::AI_TRAP || ins.op == m::AI_CANARY_CHK {
                ctx.fp_zero_mask = 0;
            } else if ins.op != m::AI_FMOVI && ins.op != m::AI_MEMSET && !(ins.op == m::AI_COPY && (ins.fl & m::AIF_FP) != 0) {
                ctx.fp_zero_mask &= ~((wm >> 32) as u32);
            }
            let ve = if vol_end != NONE {
                vol_end
            } else {
                ctx.code.len() as u32
            };
            if (ins.fl & m::AIF_VOLATILE) != 0 && ve > vol_start {
                ctx.vol_ranges.push(vol_start as u64 << 32 | ve as u64);
            }
            i += 1;
        }
    }

    // Patch all local block branches (`b`, `b.cc`, `cbz/cbnz`, `tbz/tbnz`) and jump tables,
    // and record them in `ctx.cr.fix` so `peephole()`, `mir_opt()`, and `finish_in()` shrink-wrapping see them.
    for fi in 0..br_fixups.len() {
        let (w_idx, tgt_blk) = br_fixups[fi];
        if tgt_blk as usize >= nb {
            return false;
        }
        let off = (mblk_at[tgt_blk as usize] as i64 - w_idx as i64) * 4;
        let w = ctx.code[w_idx as usize];
        if !a::reaches(w, off) {
            return false;
        }
        ctx.code[w_idx as usize] = a::repatch(w, off as i32);
        ctx.cr.fix.push(w_idx as u64 << 32 | mblk_to_bat[tgt_blk as usize] as u64);
    }
    for fi in 0..jt_fixups.len() {
        let (w_idx, tgt_blk) = jt_fixups[fi];
        if tgt_blk as usize >= nb {
            return false;
        }
        let off = (mblk_at[tgt_blk as usize] as i64 - w_idx as i64) * 4;
        if !a::reaches(ctx.code[w_idx as usize], off) {
            return false;
        }
        ctx.code[w_idx as usize] = a::repatch(ctx.code[w_idx as usize], off as i32);
        ctx.cr.fix.push(w_idx as u64 << 32 | mblk_to_bat[tgt_blk as usize] as u64);
    }
    for fi in 0..cjt_fixups.len() {
        let (ent_idx, tgt_blk) = cjt_fixups[fi];
        if tgt_blk as usize >= nb {
            return false;
        }
        ctx.cjt_ent[ent_idx as usize] = mblk_to_bat[tgt_blk as usize];
    }

    if ctx.cr.shrink && ctx.cr.fat == NONE {
        out.warm_csr = warm_written | if ctx.warm_uses_fp {
            m::rbit(a::FP)
        } else {
            0u64
        };
        out.warm_uses_stack = ctx.warm_uses_stack;
    }
    out.called = called;
    out.used_csr = written_all & (m::GP_CALLEE | m::FP_CALLEE);
    out.spill_top = mf.spill_bytes;
    out.frame_bytes = ctx.cr.spill_base + mf.spill_bytes;
    return true;
}
