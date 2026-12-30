// x86-64 MIR post-RA peephole and copy/flag/memory optimization pass.
import lir::ir as *;
import codegen::postreg as pr;
import target::x64 as x;
import target::x64mir as m;
import target::x64mir_emit::ra_apply as *;

// Promote packed 8B `MI_FP_STORE` -> `MI_FP_LOAD`/`MI_FP_ALU_RM` (`+0` / `+4` f32x2 lane reads)
// on `MEM_RSP` in single-block leaf functions into unused volatile XMM registers (`xmm0..xmm5` on
// Win64, `xmm0..xmm15` on SysV), eliminating stack round-trips in `Vec4` functions (`take_vec4`,
// `vec4_dot`, `vec4_get_y`).
fn forward_fp_rsp_leaf(mf: &mut m::MirFn, cfg: &m::MirCfg) {
    if mf.blocks.len() != 1 || mf.called || mf.asms.len() != 0 || mf.va_save_off >= 0 || mf.uses_ymm || mf.uses_zmm {
        return;
    }
    let lo = mf.blocks[0].lo as usize;
    let hi = mf.blocks[0].hi as usize;
    if hi <= lo || hi != mf.insts.len() {
        return;
    }
    let mut used_xmm: u32 = 0;
    let mut st_idx = Vector::<usize>::new();
    let mut st_off = Vector::<i32>::new();
    let mut st_reg = Vector::<u32>::new();
    for i in lo..hi {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        if ins.op == m::MI_CALL || ins.op == m::MI_TAILCALL || ins.op == m::MI_ASM || ins.op == m::MI_CANARY_ST || ins.op == m::MI_ATOMIC || (ins.fl & m::MIF_VOLATILE) != 0 {
            return;
        }
        let rm = inst_reads_mask(mf, &ins, cfg) | inst_writes_mask(mf, &ins);
        used_xmm |= (rm >> 16 & 0xFFFFu64) as u32;
        if ins.base != m::MEM_RSP {
            continue;
        }
        if ins.op == m::MI_LEA || ins.idx != m::NO_REG {
            return;
        }
        if ins.op == m::MI_FP_STORE && is_fp(ins.src0) && ins.sz == 8 {
            st_idx.push(i);
            st_off.push(ins.disp);
            st_reg.push(ins.src0);
        }
    }
    if st_idx.len() == 0 || st_idx.len() > 8 {
        return;
    }
    // Check each 8B FP store `si`: unique store to `[off..off+8)`, all reads occur after it and are
    // `MI_FP_LOAD (sz=4/8 at +0, sz=4 at +4)` or `MI_FP_ALU_RM (sub<=FP_DIV, sz=4/8 at +0, sz=4 at +4)`.
    let nst = st_idx.len();
    let mut ok = Vector::<bool>::with_capacity(nst);
    let mut last_read = Vector::<usize>::with_capacity(nst);
    let mut clob_before_last = Vector::<bool>::with_capacity(nst);
    let mut need_tmp_hi = Vector::<bool>::with_capacity(nst);
    let mut home = Vector::<u32>::with_capacity(nst);
    for si in 0..nst {
        ok.push(true);
        last_read.push(0);
        clob_before_last.push(false);
        need_tmp_hi.push(false);
        home.push(m::NO_REG);
    }
    for a in 0..nst {
        let a0 = st_off[a] as i64;
        let a1 = a0 + 8;
        for b in a + 1..nst {
            let b0 = st_off[b] as i64;
            let b1 = b0 + 8;
            if a0 < b1 && b0 < a1 {
                ok[a] = false;
                ok[b] = false;
            }
            if st_reg[a] == st_reg[b] {
                clob_before_last[a] = true;
                clob_before_last[b] = true;
            }
        }
    }
    for i in lo..hi {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 || ins.base != m::MEM_RSP {
            continue;
        }
        let rsz: i64 = if ins.op == m::MI_MOVZX_M || ins.op == m::MI_MOVSX_M {
            ins.sub
        } else if ins.sz > 0 {
            ins.sz
        } else {
            64i64
        };
        let m0 = ins.disp as i64;
        let m1 = m0 + rsz;
        for si in 0..nst {
            if !ok[si] || i == st_idx[si] {
                continue;
            }
            let s0 = st_off[si] as i64;
            let s1 = s0 + 8;
            if !(m0 < s1 && s0 < m1) {
                continue;
            }
            if i < st_idx[si] {
                ok[si] = false;
                continue;
            }
            let valid_ld = ins.op == m::MI_FP_LOAD && is_fp(ins.dst) && (m0 == s0 && (ins.sz == 4 || ins.sz == 8) || m0 == s0 + 4 && ins.sz == 4);
            let valid_alu = ins.op == m::MI_FP_ALU_RM && is_fp(ins.dst) && ins.sub <= m::FP_DIV && (m0 == s0 && (ins.sz == 4 || ins.sz == 8) || m0 == s0 + 4 && ins.sz == 4);
            if !valid_ld && !valid_alu {
                ok[si] = false;
                continue;
            }
            last_read[si] = i;
        }
    }
    for si in 0..nst {
        if !ok[si] || last_read[si] <= st_idx[si] {
            ok[si] = false;
            continue;
        }
        let sr = st_reg[si];
        let sbit = 1u64 << sr as u64;
        for i in st_idx[si] + 1..last_read[si] {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if (inst_writes_mask(mf, &ins) & sbit) != 0 {
                clob_before_last[si] = true;
                break;
            }
        }
        // Check whether any non-final `+4` `MI_FP_ALU_RM` needs a scratch XMM reg (final read can shuffle in-place).
        let s0 = st_off[si] as i64;
        for i in st_idx[si] + 1..last_read[si] {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 || ins.base != m::MEM_RSP {
                continue;
            }
            if ins.op == m::MI_FP_ALU_RM && ins.disp as i64 == s0 + 4 {
                need_tmp_hi[si] = true;
                break;
            }
        }
        // Also if `home == sr` (not clobbered), shuffling `sr` in-place on `last_read` is only safe
        // if `sr` is NOT live-out (e.g. `xmm0` return reg!) and NOT read by `last_read` itself as `dst`.
        if !clob_before_last[si] {
            let last_ins = mf.insts[last_read[si]];
            if last_ins.op == m::MI_FP_ALU_RM && last_ins.disp as i64 == s0 + 4 {
                let mut sr_live_after = sr == m::FP_BASE;
                for j in last_read[si] + 1..hi {
                    let u = mf.insts[j];
                    if (u.fl & m::MIF_DEAD) != 0 {
                        continue;
                    }
                    if (inst_reads_mask(mf, &u, cfg) & sbit) != 0 {
                        sr_live_after = true;
                        break;
                    }
                    if (inst_writes_mask(mf, &u) & sbit) != 0 {
                        break;
                    }
                }
                if sr_live_after || last_ins.dst == sr || last_ins.src0 == sr {
                    need_tmp_hi[si] = true;
                }
            }
        }
    }
    let vol_limit: u32 = if cfg.win {
        6u32
    } else {
        16u32
    };
    let mut free_mask: u32 = (1u32 << vol_limit) - 1 & ~used_xmm;
    let mut any_promote = false;
    let mut any_need_tmp = false;
    for si in 0..nst {
        if !ok[si] {
            continue;
        }
        if clob_before_last[si] {
            if free_mask == 0 {
                ok[si] = false;
                continue;
            }
            let r = free_mask.trailing_zeros() as u32;
            free_mask &= ~(1u32 << r);
            home[si] = m::FP_BASE + r;
        } else {
            home[si] = st_reg[si];
        }
        if need_tmp_hi[si] {
            any_need_tmp = true;
        }
        any_promote = true;
    }
    if !any_promote {
        return;
    }
    let mut scratch_xmm = m::NO_REG;
    if any_need_tmp {
        if free_mask != 0 {
            let r = free_mask.trailing_zeros() as u32;
            free_mask &= ~(1u32 << r);
            scratch_xmm = m::FP_BASE + r;
        } else {
            for si in 0..nst {
                if ok[si] && need_tmp_hi[si] {
                    ok[si] = false;
                }
            }
        }
    }
    let mut did_any = false;
    for si in 0..nst {
        if ok[si] {
            did_any = true;
            break;
        }
    }
    if !did_any {
        return;
    }
    let mut out_insts = Vector::<m::MInst>::with_capacity(hi - lo + nst * 2);
    for i in lo..hi {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 {
            out_insts.push(ins);
            continue;
        }
        let mut handled = false;
        for si in 0..nst {
            if !ok[si] {
                continue;
            }
            if i == st_idx[si] {
                if home[si] != st_reg[si] {
                    let mut cp = m::minit(m::MI_COPY, 8);
                    cp.dst = home[si];
                    cp.src0 = st_reg[si];
                    cp.fl = m::MIF_FP;
                    out_insts.push(cp);
                }
                handled = true;
                break;
            }
            if ins.base == m::MEM_RSP && (ins.disp == st_off[si] || ins.disp == st_off[si] + 4) {
                let h = home[si];
                if ins.op == m::MI_FP_LOAD {
                    if ins.disp == st_off[si] {
                        if ins.dst != h || ins.sz == 4 && h != st_reg[si] {
                            let mut cp = m::minit(m::MI_COPY, ins.sz);
                            cp.dst = ins.dst;
                            cp.src0 = h;
                            cp.fl = m::MIF_FP;
                            out_insts.push(cp);
                        }
                    } else {
                        let mut sh = m::minit(m::MI_FP_ALU_RR, 16);
                        sh.sub = m::FP_PSHUFD;
                        sh.dst = ins.dst;
                        sh.src0 = h;
                        sh.disp = 0x55;
                        sh.fl = m::MIF_FP;
                        out_insts.push(sh);
                    }
                    handled = true;
                    break;
                }
                if ins.op == m::MI_FP_ALU_RM {
                    let s0 = if cfg.avx && is_fp(ins.src0) {
                        ins.src0
                    } else {
                        ins.dst
                    };
                    if ins.disp == st_off[si] {
                        let mut rr = ins;
                        rr.op = m::MI_FP_ALU_RR;
                        rr.src0 = s0;
                        rr.src1 = h;
                        rr.base = m::NO_REG;
                        rr.idx = m::NO_REG;
                        rr.disp = 0;
                        if cfg.avx {
                            rr.fl = rr.fl & ~m::MIF_TIED | m::MIF_FP;
                        } else {
                            rr.fl |= m::MIF_FP | m::MIF_TIED;
                        }
                        out_insts.push(rr);
                    } else {
                        let t_reg = if i == last_read[si] && !need_tmp_hi[si] {
                            h
                        } else {
                            scratch_xmm
                        };
                        let mut sh = m::minit(m::MI_FP_ALU_RR, 16);
                        sh.sub = m::FP_PSHUFD;
                        sh.dst = t_reg;
                        sh.src0 = h;
                        sh.disp = 0x55;
                        sh.fl = m::MIF_FP;
                        out_insts.push(sh);
                        let mut rr = ins;
                        rr.op = m::MI_FP_ALU_RR;
                        rr.src0 = s0;
                        rr.src1 = t_reg;
                        rr.base = m::NO_REG;
                        rr.idx = m::NO_REG;
                        rr.disp = 0;
                        if cfg.avx {
                            rr.fl = rr.fl & ~m::MIF_TIED | m::MIF_FP;
                        } else {
                            rr.fl |= m::MIF_FP | m::MIF_TIED;
                        }
                        out_insts.push(rr);
                    }
                    handled = true;
                    break;
                }
            }
        }
        if !handled {
            out_insts.push(ins);
        }
    }
    mf.insts.truncate(lo);
    for q in 0..out_insts.len() {
        mf.insts.push(out_insts[q]);
    }
    mf.blocks.index_mut(0).hi = mf.insts.len() as u32;
}

/// Run physical-register MIR peepholes (copy/const/spill forwarding, flag reuse, dead writes, spill compaction, and trampoline cleanup) on `mf`.
/// Executes nine ordered sub-passes after `apply_ra`: predecessor snapshot setup,
/// forward value/flag/spill propagation, dead spill-store trimming, dataflow
/// liveness + copy/narrowing/dead-write cleanup, spill-slot liveness & RMW
/// folding, byte-`test` narrowing, hot-slot stack compaction, trampoline/stub
/// merging, and `post_ra_layout`.
pub(package) fn post_ra_opt(mf: &mut m::MirFn, cfg: &m::MirCfg) {
    forward_fp_rsp_leaf(mf, cfg);
    // Phase 1: compute predecessor graph and snapshot eligibility for forward propagation.
    let nb = mf.blocks.len();
    let nslots = mf.slot_off.len();
    let mut slot_reg = Vector::<u32>::with_capacity(nslots);
    let mut slot_sz = Vector::<u8>::with_capacity(nslots);
    let mut slot_st = Vector::<u32>::with_capacity(nslots);
    slot_reg.resize_default(nslots);
    slot_sz.resize_default(nslots);
    slot_st.resize_default(nslots);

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
        let bf = mf.blocks[b].flags & m::MBF_AFTER;
        if s0 != m::NONE_BLK && s0 as usize < nb {
            let su = s0 as usize;
            if b >= su || pred_cnt[su] >= 4 || (mf.blocks[su].flags & m::MBF_AFTER) != bf {
                pred_bad[su] = true;
            } else {
                pred_list[su * 4 + pred_cnt[su] as usize] = b as u32;
                pred_cnt[su] += 1;
            }
        }
        if s1 != m::NONE_BLK && s1 as usize < nb && s1 != s0 {
            let su = s1 as usize;
            if b >= su || pred_cnt[su] >= 4 || (mf.blocks[su].flags & m::MBF_AFTER) != bf {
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
    let mut end_gp_zero = Vector::<u32>::with_capacity(nsnaps);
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
    let mut end_mat_key = Vector::<u64>::with_capacity(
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
    end_gp_zero.resize_default(nsnaps);
    end_xmm_zero.resize_default(nsnaps);
    if track_const_snap {
        end_const_idx.resize_default(nsnaps * 16);
        end_const_disp.resize_default(nsnaps * 16);
        end_mat_key.resize_default(nsnaps * 16);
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

    // Phase 2: per-block forward propagation of register copies, known constants,
    // zeroed upper-32/XMM registers, frame-base stores, spill slots, and EFLAGS.
    for b in 0..nb {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;

        let mut copy_of: [u32; 48] = [m::NO_REG; 48];
        let mut copy_full: [bool; 48] = [false; 48];
        let mut const_idx: [u32; 16] = [m::NO_REG; 16];
        let mut const_disp: [i32; 16] = [0; 16];
        let mut mat_key: [u64; 16] = [0; 16];
        let mut z32: u32 = 0;
        let mut gp_zero: u32 = 0;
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
            gp_zero = end_gp_zero[sid0];
            xmm_zero = end_xmm_zero[sid0];
            if track_const_snap {
                let kbase0 = sid0 * 16;
                for r in 0..16usize {
                    const_idx[r] = end_const_idx[kbase0 + r];
                    const_disp[r] = end_const_disp[kbase0 + r];
                    mat_key[r] = end_mat_key[kbase0 + r];
                }
            }
            if pred_cnt[b] == 1 {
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
                gp_zero &= end_gp_zero[sid];
                xmm_zero &= end_xmm_zero[sid];
                if track_const_snap {
                    let kbase = sid * 16;
                    for r in 0..16usize {
                        if const_idx[r] != end_const_idx[kbase + r] || const_disp[r] != end_const_disp[kbase + r] {
                            const_idx[r] = m::NO_REG;
                            const_disp[r] = 0;
                        }
                        if mat_key[r] != end_mat_key[kbase + r] {
                            mat_key[r] = 0;
                        }
                    }
                }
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
                end_gp_zero[sid] = gp_zero;
                end_xmm_zero[sid] = xmm_zero;
                if track_const_snap {
                    let kbase = sid * 16;
                    for r in 0..16usize {
                        end_const_idx[kbase + r] = const_idx[r];
                        end_const_disp[kbase + r] = const_disp[r];
                        end_mat_key[kbase + r] = mat_key[r];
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
                if !pred_bad[b] && pred_cnt[b] >= 1 {
                    let p0 = pred_list[b * 4] as usize;
                    if p0 < b && (mf.blocks[p0].flags & m::MBF_AFTER) == (mf.blocks[b].flags & m::MBF_AFTER) {
                        let mut b8c = out_b8_clean[p0];
                        let mut b16c = out_b16_clean[p0];
                        for k in 1..pred_cnt[b] as usize {
                            let pk = pred_list[b * 4 + k] as usize;
                            if pk < b && (mf.blocks[pk].flags & m::MBF_AFTER) == (mf.blocks[b].flags & m::MBF_AFTER) {
                                b8c &= out_b8_clean[pk];
                                b16c &= out_b16_clean[pk];
                            } else {
                                b8c = 0;
                                b16c = 0;
                                break;
                            }
                        }
                        out_b8_clean[b] = b8c;
                        out_b16_clean[b] = b16c;
                    }
                }
            }
            continue;
        }

        let mut rsp_off: [i32; 8] = [0; 8];
        let mut rsp_reg: [u32; 8] = [m::NO_REG; 8];
        let mut rsp_sz: [u8; 8] = [0; 8];
        let mut rsp_n: usize = 0;

        for i in lo..hi {
            let mut ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }

            if ins.op == m::MI_COPY && is_phys(ins.dst) && is_phys(ins.src0) {
                let same_val = ins.dst == ins.src0 || copy_of[ins.dst as usize] == ins.src0 && (is_fp(ins.dst) && copy_full[ins.dst as usize] || !is_fp(
                    ins.dst,
                ) && (ins.sz >= 8 && copy_full[ins.dst as usize] || ins.sz <= 4 && (z32 & 1u32 << ins.dst) != 0)) || is_gp(
                    ins.dst,
                ) && is_gp(ins.src0) && ins.sz >= 4 && (gp_zero & 1u32 << ins.dst) != 0 && (gp_zero & 1u32 << ins.src0) != 0;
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
            if ins.op == m::MI_MOVI && is_gp(ins.dst) && !inst_writes_flags(&ins) && imm_of(mf, &ins) == 0 && (gp_zero & 1u32 << ins.dst) != 0 {
                mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                continue;
            }
            if is_fp_zero_imm(mf, &ins) {
                let fbit = 1u32 << ins.dst - m::FP_BASE;
                if (xmm_zero & fbit) != 0 {
                    mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    continue;
                }
            }
            // 1a2. Cross-block materialization CSE for 64-bit `MI_MOVI` (`movabs`) and pure `MI_SYMADDR` (`lea [rip+sym]`).
            let mut cur_mat: u64 = 0;
            if ins.op == m::MI_MOVI && is_gp(ins.dst) && ins.sz >= 8 {
                let iv = imm_of(mf, &ins) as u64;
                if iv > 0xFFFFFFFFu64 {
                    cur_mat = pr::mat_const_key(iv);
                }
            } else if ins.op == m::MI_SYMADDR && is_gp(ins.dst) && (ins.sub == 0 || ins.sub == 3) && ins.disp >= 0 && ins.disp as usize < mf.syms.len() {
                let ms = mf.syms[ins.disp as usize];
                cur_mat = pr::mat_sym_key(ms.lir_sym ^ ins.sub as u32 << 30, ms.addend);
            }
            if cur_mat != 0 {
                let mut mhit: u32 = m::NO_REG;
                if mat_key[ins.dst as usize] == cur_mat {
                    mhit = ins.dst;
                } else {
                    for r in 0..16usize {
                        if mat_key[r] == cur_mat {
                            mhit = r as u32;
                            break;
                        }
                    }
                }
                if mhit == ins.dst {
                    mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    continue;
                }
                if mhit != m::NO_REG {
                    ins.op = m::MI_COPY;
                    ins.src0 = mhit;
                    ins.src1 = m::NO_REG;
                    ins.base = m::NO_REG;
                    ins.idx = m::NO_REG;
                    ins.sz = 8;
                    ins.sub = 0;
                    ins.disp = 0;
                    ins.imm_idx = m::NO_REG;
                    ins.fl &= ~m::MIF_REMAT;
                    mf.insts[i] = ins;
                }
            }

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

            if rsp_n != 0 && ins.base == m::MEM_RSP && ins.idx == m::NO_REG && (ins.fl & m::MIF_VOLATILE) == 0 {
                let mut hit: usize = 8;
                let mut hit_hi4: usize = 8;
                let mut hit_pack_hi: usize = 8;
                for rk in 0..rsp_n {
                    let rr = rsp_reg[rk];
                    if rr == m::NO_REG {
                        continue;
                    }
                    if rsp_off[rk] == ins.disp {
                        hit = rk;
                    } else if is_fp(rr) && rsp_sz[rk] == 8 && rsp_off[rk] + 4 == ins.disp {
                        hit_hi4 = rk;
                    } else if is_fp(rr) && rsp_sz[rk] == 4 && rsp_off[rk] == ins.disp + 4 {
                        hit_pack_hi = rk;
                    }
                }
                if hit < 8 {
                    let rr = rsp_reg[hit];
                    let rsz = rsp_sz[hit];
                    if is_fp(rr) && rsz == 4 && hit_pack_hi < 8 && ins.op == m::MI_FP_LOAD && is_fp(ins.dst) && ins.sz == 8 {
                        let rb = rsp_reg[hit_pack_hi];
                        if cfg.avx || ins.dst != rb || ins.dst == rr {
                            let ms_idx = mf.simds.len() as u32;
                            let v4f = vec_type(T_F32, 4);
                            mf.simds.push(
                                m::MirSimd {
                                    kind: m::MS_VZIP,
                                    ty: v4f,
                                    src_ty: v4f,
                                    src_ty2: T_NONE,
                                    aux: 0,
                                    clob: 0,
                                    imm0: 0,
                                    imm1: 0,
                                    w_lo: 0,
                                    w_len: 0,
                                },
                            );
                            ins.op = m::MI_SIMD;
                            ins.sub = 0;
                            ins.sz = 16;
                            ins.src0 = rr;
                            ins.src1 = rb;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            ins.imm_idx = ms_idx;
                            ins.fl = m::MIF_FP;
                            mf.insts[i] = ins;
                        }
                    } else if is_gp(rr) {
                        if ins.op == m::MI_FP_LOAD && is_fp(ins.dst) && ins.sz == 8 && rsz >= 8 {
                            ins.op = m::MI_FP_CVT;
                            ins.sub = m::CVT_GP_XMM;
                            ins.scale = 8;
                            ins.src0 = rr;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            ins.fl |= m::MIF_FP;
                            mf.insts[i] = ins;
                        } else if forward_mem_gp(mf, i, &mut ins, rr, rsz, z32, true) {
                            continue;
                        }
                    } else if is_fp(rr) {
                        if ins.op == m::MI_FP_LOAD && is_fp(ins.dst) && (ins.sz == 4 || ins.sz == 8) && rsz >= ins.sz {
                            if ins.dst == rr && (ins.sz == 8 || rsz == 4) {
                                mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                                continue;
                            }
                            ins.op = m::MI_COPY;
                            ins.src0 = rr;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            ins.fl |= m::MIF_FP;
                            mf.insts[i] = ins;
                        } else if ins.op == m::MI_FP_ALU_RM && is_fp(ins.dst) && ins.sub <= m::FP_DIV && (ins.sz == 4 || ins.sz == 8) && rsz >= ins.sz {
                            ins.op = m::MI_FP_ALU_RR;
                            if !cfg.avx || !is_fp(ins.src0) {
                                ins.src0 = ins.dst;
                            }
                            ins.src1 = rr;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            if cfg.avx {
                                ins.fl = ins.fl & ~m::MIF_TIED | m::MIF_FP;
                            } else {
                                ins.fl |= m::MIF_FP | m::MIF_TIED;
                            }
                            mf.insts[i] = ins;
                        } else if ins.op == m::MI_LOAD && is_gp(ins.dst) && ins.sz == 8 && rsz >= 8 {
                            ins.op = m::MI_FP_CVT;
                            ins.sub = m::CVT_XMM_GP;
                            ins.scale = 8;
                            ins.src0 = rr;
                            ins.base = m::NO_REG;
                            ins.idx = m::NO_REG;
                            ins.disp = 0;
                            ins.fl |= m::MIF_FP;
                            mf.insts[i] = ins;
                        }
                    }
                } else if hit_hi4 < 8 && ins.op == m::MI_FP_LOAD && is_fp(ins.dst) && ins.sz == 4 {
                    ins.op = m::MI_FP_ALU_RR;
                    ins.sub = m::FP_PSHUFD;
                    ins.sz = 16;
                    ins.src0 = rsp_reg[hit_hi4];
                    ins.src1 = m::NO_REG;
                    ins.base = m::NO_REG;
                    ins.idx = m::NO_REG;
                    ins.disp = 0x55;
                    ins.fl |= m::MIF_FP;
                    mf.insts[i] = ins;
                }
            }

            if track_fb && fb_n != 0 && ins.base == m::MEM_FB && ins.idx == m::NO_REG && (ins.fl & m::MIF_VOLATILE) == 0 {
                let mut fhit: usize = 4;
                for fk in 0..fb_n {
                    if fb_off[fk] == ins.disp && is_gp(fb_reg[fk]) {
                        fhit = fk;
                        break;
                    }
                }
                if fhit < 4 && forward_mem_gp(mf, i, &mut ins, fb_reg[fhit], fb_sz[fhit], z32, true) {
                    continue;
                }
            }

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

            let fixed_op = ins.op == m::MI_IDIV || ins.op == m::MI_CALL || ins.op == m::MI_TAILCALL || ins.op == m::MI_RET || ins.op == m::MI_JTBL || ins.op == m::MI_ASM || ins.op == m::MI_SYS || ins.op == m::MI_ATOMIC;
            if !fixed_op {
                let tied = (ins.fl & m::MIF_TIED) != 0 || is_tied_op(ins.op, ins.sub);
                let mut ec_forbid: u64 = inst_clob_mask(mf, &ins);
                if (ins.fl & m::MIF_EARLY_CLOB) != 0 && is_phys(ins.dst) {
                    ec_forbid |= rbit(ins.dst);
                }
                if ins.op == m::MI_SIMD && is_phys(ins.dst) {
                    ec_forbid |= rbit(ins.dst);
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
                    let no_up = ins.op == m::MI_SIMD || m::inst_forbids_upper_xmm(mf, &ins);
                    if ps != m::NO_REG && !(ps >= 32 && no_up) && (ec_forbid & rbit(ps)) == 0 {
                        ins.src0 = ps;
                        mf.insts[i] = ins;
                    }
                }
                if is_phys(ins.src1) && ins.op != m::MI_SHIFT_CL {
                    let need_full = is_fp(ins.src1) || ins.sz > 4;
                    let ps = can_prop_read(ins.src1, &copy_of, &copy_full, need_full);
                    let no_up = ins.op == m::MI_SIMD || m::inst_forbids_upper_xmm(mf, &ins);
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

            if ins.op == m::MI_COPY && is_phys(ins.dst) && is_phys(ins.src0) {
                let same_val = ins.dst == ins.src0 || copy_of[ins.dst as usize] == ins.src0 && (is_fp(ins.dst) && copy_full[ins.dst as usize] || !is_fp(
                    ins.dst,
                ) && (ins.sz >= 8 && copy_full[ins.dst as usize] || ins.sz <= 4 && (z32 & 1u32 << ins.dst) != 0));
                if same_val {
                    mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    continue;
                }
                if is_gp(ins.dst) && is_gp(ins.src0) && const_idx[ins.src0 as usize] != m::NO_REG {
                    ins.op = m::MI_MOVI;
                    ins.imm_idx = const_idx[ins.src0 as usize];
                    ins.disp = const_disp[ins.src0 as usize];
                    ins.src0 = m::NO_REG;
                    ins.sz = 8;
                    mf.insts[i] = ins;
                }
            }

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

            if ins.op == m::MI_TEST_RI && is_gp(ins.src0) && (ins.sz == 1 || ins.sz == 4) {
                let mut kind_rw: u8 = 0;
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

            let prev_z32 = z32;
            let prev_gp_zero = gp_zero;
            let wr = inst_writes_mask(mf, &ins);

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
                    if rr < 48 && (wr & 1u64 << rr as u64) != 0 {
                        let need_full = is_fp(rr) || rsp_sz[rk] > 4;
                        let mut repl = m::NO_REG;
                        let c0 = copy_of[rr as usize];
                        if c0 < 48 && (wr & 1u64 << c0 as u64) == 0 && is_fp(c0) == is_fp(rr) && (!need_full || copy_full[rr as usize]) {
                            repl = c0;
                        } else {
                            let lo_r: usize = if is_fp(rr) {
                                16
                            } else {
                                0
                            };
                            let hi_r: usize = if is_fp(rr) {
                                48
                            } else {
                                16
                            };
                            for r in lo_r..hi_r {
                                if copy_of[r] == rr && (wr & 1u64 << r as u64) == 0 && (!need_full || copy_full[r]) {
                                    repl = r as u32;
                                    break;
                                }
                            }
                        }
                        rsp_reg[rk] = repl;
                    }
                }
                transfer_gp_aliases(&mut fb_reg, &fb_sz, fb_n, wr, &copy_of, &copy_full);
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
                gp_zero &= ~(wr as u32 & 0xFFFFu32);
                xmm_zero &= (~(wr >> 16)) as u32;
                for r in 0..16usize {
                    if (wr & 1u64 << r as u64) != 0 {
                        const_idx[r] = m::NO_REG;
                        mat_key[r] = 0;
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
            if (ins.op == m::MI_STORE && is_gp(ins.src0) || ins.op == m::MI_STOREI || ins.op == m::MI_FP_STORE && is_fp(
                ins.src0,
            ) && (ins.sz == 4 || ins.sz == 8)) && ins.base == m::MEM_RSP && ins.idx == m::NO_REG && (ins.fl & m::MIF_VOLATILE) == 0 && ins.sz > 0 {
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
                if ins.op == m::MI_STORE || ins.op == m::MI_FP_STORE {
                    if w == 8 {
                        for rk in 0..7usize {
                            rsp_off[rk] = rsp_off[rk + 1];
                            rsp_reg[rk] = rsp_reg[rk + 1];
                            rsp_sz[rk] = rsp_sz[rk + 1];
                        }
                        w = 7;
                    }
                    rsp_off[w] = ins.disp;
                    rsp_reg[w] = ins.src0;
                    rsp_sz[w] = ins.sz;
                    w += 1;
                }
                rsp_n = w;
            } else if ins.op == m::MI_STORE || ins.op == m::MI_STOREI || ins.op == m::MI_RMW_MR || ins.op == m::MI_RMW_MI || ins.op == m::MI_FP_STORE || ins.op == m::MI_ATOMIC || ins.op == m::MI_FENCE || ins.op == m::MI_CALL || ins.op == m::MI_TAILCALL || ins.op == m::MI_SIMD && (ins.imm_idx as usize >= mf.simds.len() || mf.simds[ins.imm_idx as usize].kind != m::MS_VZIP) || ins.op == m::MI_ASM || ins.op == m::MI_SYS {
                rsp_n = 0;
            }

            if is_fp_zero_imm(mf, &ins) {
                xmm_zero |= 1u32 << ins.dst - m::FP_BASE;
            }
            if ins.op == m::MI_MOVI && is_gp(ins.dst) && imm_of(mf, &ins) as u64 <= 0xFFFFFFFFu64 {
                const_idx[ins.dst as usize] = ins.imm_idx;
                const_disp[ins.dst as usize] = ins.disp;
            }
            if cur_mat != 0 && is_gp(ins.dst) {
                mat_key[ins.dst as usize] = cur_mat;
            } else if ins.op == m::MI_COPY && is_gp(ins.dst) && is_gp(ins.src0) && ins.sz >= 8 && mat_key[ins.src0 as usize] != 0 {
                mat_key[ins.dst as usize] = mat_key[ins.src0 as usize];
            }

            if ins.op == m::MI_SPILL_LD && ins.disp >= 0 && ins.disp as usize < nslots && is_phys(ins.dst) {
                let s = ins.disp as usize;
                slot_st[s] = m::NO_REG;
                slot_reg[s] = ins.dst;
                slot_sz[s] = ins.sz;
            }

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

            if is_gp(ins.dst) {
                let is_gpz = ins.op == m::MI_MOVI && imm_of(mf, &ins) == 0 || ins.op == m::MI_ALU_RR && (ins.sub == x::XOR as u8 || ins.sub == x::SUB as u8) && ins.sz >= 4 && ins.src0 == ins.src1 || (ins.op == m::MI_COPY || ins.op == m::MI_MOVZX) && ins.sz >= 4 && is_gp(
                    ins.src0,
                ) && (prev_gp_zero & 1u32 << ins.src0) != 0;
                if is_gpz {
                    gp_zero |= 1u32 << ins.dst;
                }
            }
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
            end_gp_zero[sid] = gp_zero;
            end_xmm_zero[sid] = xmm_zero;
            if track_const_snap {
                let kbase = sid * 16;
                for r in 0..16usize {
                    end_const_idx[kbase + r] = const_idx[r];
                    end_const_disp[kbase + r] = const_disp[r];
                    end_mat_key[kbase + r] = mat_key[r];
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
                let mut fdead = true;
                let mut dst_clob = false;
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
                        if !dst_clob && nj.op == m::MI_ALU_RI && (nj.sub == x::SUB as u8 || nj.sub == x::ADD as u8) && u.sz == nj.sz && (u.op == m::MI_TEST_RR && u.src0 == nj.dst && u.src1 == nj.dst || u.op == m::MI_CMP_RI && u.src0 == nj.dst && imm_of(
                            mf,
                            &u,
                        ) == 0) {
                            let mut zf_ok = true;
                            let mut ended = false;
                            for k2 in k15 + 1..hi {
                                let u2 = mf.insts[k2];
                                if (u2.fl & m::MIF_DEAD) != 0 {
                                    continue;
                                }
                                if inst_reads_flags(&u2) {
                                    let cc_op = u2.op == m::MI_JCC || u2.op == m::MI_CMOV_RR || u2.op == m::MI_CMOV_RM || u2.op == m::MI_SETCC;
                                    if !cc_op || !is_zf_sf_pf_cc(u2.sub) {
                                        zf_ok = false;
                                        break;
                                    }
                                }
                                if inst_writes_flags(&u2) || u2.op == m::MI_RET || u2.op == m::MI_TRAP || u2.op == m::MI_TAILCALL || u2.op == m::MI_JTBL {
                                    ended = true;
                                    break;
                                }
                            }
                            if zf_ok && !ended {
                                let mut last_live = m::MI_NOP;
                                for k2 in k15 + 1..hi {
                                    if (mf.insts[k2].fl & m::MIF_DEAD) == 0 {
                                        last_live = mf.insts[k2].op;
                                    }
                                }
                                if last_live != m::MI_JCC && last_live != m::MI_JMP {
                                    zf_ok = false;
                                }
                            }
                            if zf_ok {
                                fdead = false;
                            }
                        }
                        break;
                    }
                    if (inst_writes_mask(mf, &u) & rbit(nj.dst)) != 0 {
                        dst_clob = true;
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

        let mut flag_reg: u32 = m::NO_REG;
        let mut flag_sz: u8 = 0;
        let mut flag_logic = false;
        let mut setcc_reg: u32 = m::NO_REG;
        let mut setcc_cc: u8 = 0;
        let mut b8_clean: u32 = 0;
        let mut b16_clean: u32 = 0;
        let mut flag_pred: u32 = m::NONE_BLK;
        let mut live_cmp_op: u8 = 0;
        let mut live_cmp_sz: u8 = 0;
        let mut live_cmp_a: u32 = m::NO_REG;
        let mut live_cmp_b: u32 = m::NO_REG;
        let mut live_cmp_imm: i64 = 0;
        let mut cmp_pred: u32 = m::NONE_BLK;
        if !pred_bad[b] && pred_cnt[b] >= 1 {
            let p0 = pred_list[b * 4] as usize;
            if p0 < b && (mf.blocks[p0].flags & m::MBF_AFTER) == (mf.blocks[b].flags & m::MBF_AFTER) {
                b8_clean = out_b8_clean[p0];
                b16_clean = out_b16_clean[p0];
                for k in 1..pred_cnt[b] as usize {
                    let pk = pred_list[b * 4 + k] as usize;
                    if pk < b && (mf.blocks[pk].flags & m::MBF_AFTER) == (mf.blocks[b].flags & m::MBF_AFTER) {
                        b8_clean &= out_b8_clean[pk];
                        b16_clean &= out_b16_clean[pk];
                    } else {
                        b8_clean = 0;
                        b16_clean = 0;
                        break;
                    }
                }
                if pred_cnt[b] == 1 {
                    if out_flag_reg[p0] != m::NO_REG {
                        flag_reg = out_flag_reg[p0];
                        flag_sz = out_flag_sz[p0];
                        flag_logic = out_flag_logic[p0];
                        flag_pred = p0 as u32;
                    }
                    if out_cmp_op[p0] != 0 {
                        live_cmp_op = out_cmp_op[p0];
                        live_cmp_sz = out_cmp_sz[p0];
                        live_cmp_a = out_cmp_a[p0];
                        live_cmp_b = out_cmp_b[p0];
                        live_cmp_imm = out_cmp_imm[p0];
                        cmp_pred = p0 as u32;
                    }
                }
            }
        }

        for i in lo..hi {
            let mut ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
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
                } else if ins.op == m::MI_CMOV_RR && ins.sz >= 4 && is_gp(ins.src1) && (prev_b8 & 1u32 << ins.dst) != 0 && (prev_b8 & 1u32 << ins.src1) != 0 {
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
                    } else if ins.op == m::MI_CMOV_RR && ins.sz >= 4 && is_gp(ins.src1) && (prev_b16 & 1u32 << ins.dst) != 0 && (prev_b16 & 1u32 << ins.src1) != 0 {
                        true
                    } else {
                        false
                    };
                    if is_b16 {
                        b16_clean |= 1u32 << ins.dst;
                    }
                }
            }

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

    // Phase 3: kill spill stores whose slots are never read and shrink byte-only spill stores.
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

    // Phase 4: backward physical-register and 64-bit-width liveness dataflow.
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
            let rd = inst_reads_mask(mf, &ins, cfg) & X64_PHYS_MASK;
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
                    wr |= (mc.clob_mask | mc.ret_mask) & X64_PHYS_MASK;
                }
            } else if ins.op == m::MI_IDIV {
                if ins.sub == DIV_MULX {
                    wr |= rbit(ins.imm_idx);
                } else {
                    wr |= rbit(x::RAX) | rbit(x::RDX);
                }
            } else if ins.op == m::MI_TRAP || ins.op == m::MI_TAILCALL || ins.op == m::MI_RET {
                wr |= X64_PHYS_MASK;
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
            live_out[b] = X64_PHYS_MASK;
        }
    }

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

    // Phase 5: backward peepholes using liveness (copy-to-producer retargeting,
    // dead-write elimination, `post_ra_spill_fold`, and redundant zero-extension removal).
    for b in 0..nblk_l {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        if lo >= hi {
            continue;
        }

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
                    let uk_forbid = inst_clob_mask(mf, &uk) | if (uk.fl & m::MIF_EARLY_CLOB) != 0 {
                        rbit(uk.dst)
                    } else {
                        0u64
                    };
                    if !can_rewrite_read_reg(&uk, r) || d >= 32 && m::inst_forbids_upper_xmm(mf, &uk) || (uk_forbid & rbit(
                        d,
                    )) != 0 || n_rew >= 16 {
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
        let mut overwritten: u64 = ~live_out[b] & X64_PHYS_MASK & ~keep_mask;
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
            if try_fold_mulx(mf, cfg, lo, hi, idx, flags_dead, &mut overwritten, &cp_idx, &cp_dst, &cp_sz) {
                let mi = mf.insts[idx];
                if (mi.fl & m::MIF_DEAD) == 0 {
                    wide_live &= ~(rbit(mi.dst) | rbit(mi.imm_idx));
                    wide_live |= inst_reads_mask(mf, &mi, cfg) & 0xFFFFu64;
                }
                next_idx = hi;
                ov_after_next = overwritten;
                wl_after_next = wide_live;
                fd_after_next = flags_dead;
                for s in 0..48usize {
                    cp_idx[s] = hi;
                }
                continue;
            }
            if (ins.op == m::MI_CALL || ins.op == m::MI_TAILCALL) && try_fold_call_load(
                mf,
                cfg,
                lo,
                hi,
                idx,
                overwritten,
            ) {
                ins = mf.insts[idx];
            } else if ins.op == m::MI_ALU_RR && ins.sub == x::OR as u8 && ins.sz == 8 && try_fold_shrd(
                mf,
                cfg,
                lo,
                idx,
                overwritten,
                flags_dead,
            ) {
                ins = mf.insts[idx];
            } else if (ins.op == m::MI_ALU_RI || ins.op == m::MI_LEA) && next_idx < hi {
                let fuse_rc = try_fuse_alu_cmp(mf, hi, idx, next_idx, ov_after_next, flags_live_out[b]);
                if fuse_rc == 1 {
                    let saved_nxt = next_idx;
                    overwritten = ov_after_next;
                    wide_live = wl_after_next;
                    flags_dead = fd_after_next;
                    next_idx = hi;
                    for s in 0..48usize {
                        cp_idx[s] = hi;
                    }
                    idx = saved_nxt + 1;
                    continue;
                } else if fuse_rc == 2 {
                    ins = mf.insts[idx];
                    overwritten = ov_after_next;
                    wide_live = wl_after_next;
                    flags_dead = fd_after_next;
                    next_idx = hi;
                    for s in 0..48usize {
                        cp_idx[s] = hi;
                    }
                }
            }
            let wfl = inst_writes_flags(&ins);
            if is_pure_write(&ins) && (overwritten & rbit(ins.dst)) != 0 && (!wfl || flags_dead) {
                mf.insts.index_mut(idx).fl |= m::MIF_DEAD;
                continue;
            }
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
                let dst_ok = (inst_clob_mask(mf, &ins) & rbit(d)) == 0 && ((ins.fl & m::MIF_EARLY_CLOB) == 0 || (inst_reads_mask(
                    mf,
                    &ins,
                    cfg,
                ) & rbit(d)) == 0);
                if is_phys(d) && d != x::RSP as u32 && is_fp(d) == is_fp(r) && w_ok && dst_ok {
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
            } else if ins.op == m::MI_SPILL_ST && ins.sz == 1 {} else if ins.op == m::MI_MOVZX && ins.sub == 1 {} else if ins.op == m::MI_RET && ins.sz == 1 && mf.ret_mask == rbit(
                x::RAX,
            ) {} else {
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
                overwritten = X64_PHYS_MASK & ~keep_mask;
                wide_live = keep_mask & 0xFFFFu64;
                flags_dead = true;
            } else if ins.op == m::MI_RET {
                overwritten = X64_PHYS_MASK & ~rmask & ~keep_mask;
                wide_live = if ins.sz == 1 && mf.ret_mask == rbit(x::RAX) {
                    keep_mask & 0xFFFFu64
                } else {
                    (rmask | keep_mask) & 0xFFFFu64
                };
                flags_dead = true;
            } else if ins.op == m::MI_TAILCALL {
                overwritten = X64_PHYS_MASK & ~rmask & ~keep_mask;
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
                    prev_live = i;
                    continue;
                }
            }
            prev_live = i;
        }
    }

    let nslots_c = mf.slot_off.len();
    if nslots_c > 0 && nslots_c <= 128 && nblk_l >= 2 && converged {
        // Phase 6: spill-slot liveness analysis, dead spill-store elimination,
        // spill-slot coalescing, and load-ALU-store RMW folding on spill slots.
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

    // Phase 7: narrow `test reg/mem, imm` masks that fit in a single byte or u32.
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
                let nidx = mf.imm_pool.len() as u32;
                mf.imm_pool.push(u as i64);
                ins.sz = 4;
                ins.imm_idx = nidx;
                mf.insts[i] = ins;
            }
        }
    }

    // Phase 7.5: delete dead `MEM_RSP` stores whose byte range is never read (when
    // no instruction takes the address of or indexes into `MEM_RSP`).
    if mf.asms.len() == 0 && mf.va_save_off < 0 {
        let mut rsp_dse_ok = true;
        let mut rsp_read_lo = Vector::<i64>::new();
        let mut rsp_read_hi = Vector::<i64>::new();
        let mut rsp_st_idx = Vector::<usize>::new();
        let mut rsp_st_lo = Vector::<i64>::new();
        let mut rsp_st_hi = Vector::<i64>::new();
        for b in 0..nblk_l {
            let blk = mf.blocks[b];
            for i in blk.lo as usize..blk.hi as usize {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if ins.op == m::MI_CANARY_ST {
                    rsp_dse_ok = false;
                    break;
                }
                if ins.base != m::MEM_RSP {
                    continue;
                }
                if ins.op == m::MI_LEA || ins.idx != m::NO_REG || (ins.fl & m::MIF_VOLATILE) != 0 || ins.op == m::MI_ATOMIC {
                    rsp_dse_ok = false;
                    break;
                }
                let is_pure_st = ins.op == m::MI_STORE || ins.op == m::MI_STOREI || ins.op == m::MI_FP_STORE;
                if is_pure_st {
                    if ins.sz == 0 {
                        rsp_dse_ok = false;
                        break;
                    }
                    rsp_st_idx.push(i);
                    rsp_st_lo.push(ins.disp);
                    rsp_st_hi.push(ins.disp as i64 + ins.sz as i64);
                } else {
                    let rsz: i64 = if ins.op == m::MI_MOVZX_M || ins.op == m::MI_MOVSX_M {
                        ins.sub
                    } else if ins.sz > 0 {
                        ins.sz
                    } else {
                        64i64
                    };
                    if rsz <= 0 {
                        rsp_dse_ok = false;
                        break;
                    }
                    rsp_read_lo.push(ins.disp);
                    rsp_read_hi.push(ins.disp as i64 + rsz);
                }
            }
            if !rsp_dse_ok {
                break;
            }
        }
        if rsp_dse_ok && rsp_st_idx.len() > 0 {
            for si in 0..rsp_st_idx.len() {
                let s0 = rsp_st_lo[si];
                let s1 = rsp_st_hi[si];
                let mut live = false;
                for ri in 0..rsp_read_lo.len() {
                    if rsp_read_lo[ri] < s1 && s0 < rsp_read_hi[ri] {
                        live = true;
                        break;
                    }
                }
                if !live {
                    mf.insts.index_mut(rsp_st_idx[si]).fl |= m::MIF_DEAD;
                }
            }
        }
    }

    // Phase 8: compact active spill slots ordered by loop-weighted access frequency
    // so hot slots stay within 1-byte `disp8` of `RSP`, shrinking frame size.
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

    // Phase 8.5: reclaim the local stack-slot region when no live `MEM_RSP` reference remains.
    if mf.asms.len() == 0 && mf.va_save_off < 0 {
        let mut any_rsp_or_canary = false;
        for b in 0..nblk_l {
            let blk = mf.blocks[b];
            for i in blk.lo as usize..blk.hi as usize {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if ins.base == m::MEM_RSP || ins.op == m::MI_CANARY_ST {
                    any_rsp_or_canary = true;
                    break;
                }
            }
            if any_rsp_or_canary {
                break;
            }
        }
        if !any_rsp_or_canary {
            let mut new_base = cfg.out_size;
            if mf.spill_bytes > 0 && mf.max_slot_align > 16 {
                new_base = new_base + mf.max_slot_align - 1 & ~(mf.max_slot_align - 1);
            }
            if new_base < mf.spill_base || mf.frame_bytes != 0 {
                mf.spill_base = new_base;
                mf.frame_bytes = 0;
            }
            if mf.spill_bytes == 0 && mf.max_slot_align > 16 {
                mf.max_slot_align = 16;
            }
        }
    }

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
            let cmp_rd = inst_reads_mask(mf, &cmp_ins, cfg) & X64_PHYS_MASK;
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

    // Phase 9: thread empty/single-jump trampoline blocks, deduplicate identical
    // stub blocks, prune unreachable blocks, and run `post_ra_layout`.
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
            for b in 0..nblk {
                if merge_to[b] != b as u32 {
                    direct_jmp[b] = b as u32;
                    fwd[b] = b as u32;
                } else {
                    if direct_jmp[b] as usize < nblk {
                        direct_jmp[b] = merge_to[direct_jmp[b] as usize];
                    }
                    if fwd[b] as usize < nblk {
                        fwd[b] = merge_to[fwd[b] as usize];
                    }
                }
            }
        }
    }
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
