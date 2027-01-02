// ARM64 VMIR pre-RA optimization passes (LICM, CSE, peepholes) and `RaFunc` extraction for `greedy_ra`.
import codegen::greedy_ra as gra;
import target::a64 as a;
import target::a64vmir as m;
import target::a64vmir_emit as aemit;
import target::a64vmir_isel::isel as *;

const LICM_MAX_GP_LIVE: u32 = 16;
const LICM_MAX_FP_LIVE: u32 = 16;

const fn is_licm_candidate(mf: &m::MirFn, idx: u32, ins: m::MInst, defs: []u32, vreg_def_blk: []u32, in_loop: []bool) (
    bool,
    bool,
    bool
) {
    if (ins.fl & (m::AIF_DEAD | m::AIF_WFLAGS | m::AIF_RFLAGS | m::AIF_VOLATILE | m::AIF_NO_COALESCE)) != 0 {
        return (false, false, false);
    }
    if !m::is_vreg(ins.dst) || ins.dst2 != m::NO_REG {
        return (false, false, false);
    }
    let dv = (ins.dst - m::VREG_BASE) as usize;
    if dv >= defs.len() || defs[dv] != 1 || mf.vreg_def[dv] != idx {
        return (false, false, false);
    }
    let is_fp = mf.vreg_fp[dv];
    if ins.op == m::AI_SYMADDR {
        let ok = ins.sub != m::SYM_TLV_MACHO && ins.sub != m::SYM_TLSDESC_ELF && ins.base == m::NO_REG;
        return (ok, is_fp, ok);
    }
    if ins.op == m::AI_ADROFF {
        if ins.base >= m::MEM_OUT {
            return (true, is_fp, false);
        }
        if m::is_vreg(ins.base) {
            let bv = (ins.base - m::VREG_BASE) as usize;
            let inv = bv < defs.len() && defs[bv] == 1 && vreg_def_blk[bv] != NONE && !in_loop[vreg_def_blk[bv] as usize];
            return (inv, is_fp, inv);
        }
        return (false, is_fp, false);
    }
    if ins.op == m::AI_MOVI && ins.imm_idx as usize < mf.imm_pool.len() {
        let v = mf.imm_pool[ins.imm_idx as usize] as u64;
        let heavy = imm_insts_count(v, (ins.fl & m::AIF_64) != 0) > 1;
        return (true, is_fp, heavy);
    }
    if ins.op == m::AI_FMOVI && ins.imm_idx as usize < mf.imm_pool.len() {
        let w0 = mf.imm_pool[ins.imm_idx as usize] as u64;
        let w1 = if ins.sz == 16 && ins.imm_idx as usize + 1 < mf.imm_pool.len() {
            mf.imm_pool[ins.imm_idx as usize + 1] as u64
        } else {
            0u64
        };
        let heavy = aemit::fconst_is_rodata(ins.sz, w0, w1);
        return (true, is_fp, heavy);
    }
    return (false, false, false);
}

// Hoist loop-invariant constants, `.rodata` vector loads, symbol addresses, and stack-slot
// base addresses out of single-entry natural loops into their preheader before RA.
fn pre_ra_licm(mf: &mut m::MirFn) {
    let nb = mf.blocks.len();
    let nv = mf.nvregs as usize;
    if nb < 2 || nv == 0 || mf.insts.len() == 0 {
        return;
    }
    let mut defs = Vector::<u32>::new();
    let mut vreg_def_blk = Vector::<u32>::new();
    defs.resize_default(nv);
    fill(&mut vreg_def_blk, nv, NONE);
    for b in 0..nb {
        let bk = mf.blocks[b];
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if m::is_vreg(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
                let dv = (ins.dst - m::VREG_BASE) as usize;
                defs[dv] += 1;
                vreg_def_blk[dv] = b as u32;
            }
            if m::is_vreg(ins.dst2) {
                let dv = (ins.dst2 - m::VREG_BASE) as usize;
                defs[dv] += 1;
                vreg_def_blk[dv] = b as u32;
            }
        }
    }
    let mut succ_off = Vector::<u32>::with_capacity(nb + 1);
    let mut succs = Vector::<u32>::with_capacity(nb * 2);
    let mut pred_cnt = Vector::<u32>::new();
    fill(&mut pred_cnt, nb, 0);
    let mut seen_s = Vector::<u32>::new();
    fill(&mut seen_s, nb, 0);
    let mut sgen: u32 = 0;
    for b in 0..nb {
        succ_off.push(succs.len() as u32);
        sgen += 1;
        let bk = mf.blocks[b];
        if bk.succ0 != m::NONE_BLK && bk.succ0 as usize < nb {
            seen_s[bk.succ0 as usize] = sgen;
            succs.push(bk.succ0);
            pred_cnt[bk.succ0 as usize] += 1;
        }
        if bk.succ1 != m::NONE_BLK && bk.succ1 as usize < nb && seen_s[bk.succ1 as usize] != sgen {
            seen_s[bk.succ1 as usize] = sgen;
            succs.push(bk.succ1);
            pred_cnt[bk.succ1 as usize] += 1;
        }
        if bk.hi > bk.lo {
            let last = mf.insts[(bk.hi - 1) as usize];
            if last.op == m::AI_JTBL && last.imm_idx as usize < mf.jtbls.len() {
                let jt = mf.jtbls[last.imm_idx as usize];
                if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nb && seen_s[jt.def_blk as usize] != sgen {
                    seen_s[jt.def_blk as usize] = sgen;
                    succs.push(jt.def_blk);
                    pred_cnt[jt.def_blk as usize] += 1;
                }
                let tlo = jt.tgt_off as usize;
                let thi = tlo + jt.tgt_len as usize;
                if thi <= mf.jt_targets.len() {
                    for ti in tlo..thi {
                        let t = mf.jt_targets[ti];
                        if t != m::NONE_BLK && t as usize < nb && seen_s[t as usize] != sgen {
                            seen_s[t as usize] = sgen;
                            succs.push(t);
                            pred_cnt[t as usize] += 1;
                        }
                    }
                }
            }
        }
    }
    succ_off.push(succs.len() as u32);
    let mut pred_off = Vector::<u32>::with_capacity(nb + 1);
    let mut tot: u32 = 0;
    for b in 0..nb {
        pred_off.push(tot);
        tot += pred_cnt[b];
    }
    pred_off.push(tot);
    let mut preds = Vector::<u32>::new();
    fill(&mut preds, tot as usize, 0);
    let mut cur = Vector::<u32>::new();
    cur.extend_copy(&pred_off);
    for b in 0..nb {
        let slo = succ_off[b] as usize;
        let shi = succ_off[b + 1] as usize;
        for si in slo..shi {
            let s = succs[si] as usize;
            let p = cur[s] as usize;
            preds[p] = b as u32;
            cur[s] += 1;
        }
    }
    let mut reach = Vector::<bool>::new();
    fill(&mut reach, nb, false);
    let mut work = Vector::<u32>::new();
    reach[0] = true;
    work.push(0);
    let mut rwi: usize = 0;
    while rwi < work.len() {
        let x = work[rwi] as usize;
        rwi += 1;
        let slo = succ_off[x] as usize;
        let shi = succ_off[x + 1] as usize;
        for si in slo..shi {
            let s = succs[si] as usize;
            if !reach[s] {
                reach[s] = true;
                work.push(s as u32);
            }
        }
    }
    let mut is_hdr = Vector::<bool>::new();
    fill(&mut is_hdr, nb, false);
    for b in 0..nb {
        if !reach[b] {
            continue;
        }
        let slo = succ_off[b] as usize;
        let shi = succ_off[b + 1] as usize;
        for si in slo..shi {
            let s = succs[si] as usize;
            if s > 0 && s <= b && reach[s] && mf.blocks[s].loop_depth > 0 {
                is_hdr[s] = true;
            }
        }
    }
    let mut in_loop = Vector::<bool>::new();
    let mut seen_v = Vector::<u32>::new();
    fill(&mut seen_v, nv, 0);
    let mut gen: u32 = 0;
    let mut hoist_blk = Vector::<u32>::new();
    let mut hoist_inst = Vector::<m::MInst>::new();
    let mut moved = Vector::<bool>::new();
    fill(&mut moved, mf.insts.len(), false);
    for h in 0..nb {
        if !is_hdr[h] {
            continue;
        }
        fill(&mut in_loop, nb, false);
        work.truncate(0);
        in_loop[h] = true;
        for b in h..nb {
            if !reach[b] {
                continue;
            }
            let slo = succ_off[b] as usize;
            let shi = succ_off[b + 1] as usize;
            for si in slo..shi {
                if succs[si] == h as u32 && !in_loop[b] {
                    in_loop[b] = true;
                    work.push(b as u32);
                    break;
                }
            }
        }
        let mut wi: usize = 0;
        while wi < work.len() {
            let x = work[wi] as usize;
            wi += 1;
            let plo = pred_off[x] as usize;
            let phi = pred_off[x + 1] as usize;
            for pi in plo..phi {
                let pr = preds[pi] as usize;
                if reach[pr] && !in_loop[pr] {
                    in_loop[pr] = true;
                    work.push(pr as u32);
                }
            }
        }
        if in_loop[0] {
            continue;
        }
        let mut pre = m::NONE_BLK;
        let mut bad_entry = false;
        let hlo = pred_off[h] as usize;
        let hhi = pred_off[h + 1] as usize;
        for pi in hlo..hhi {
            let pr = preds[pi];
            if reach[pr as usize] && !in_loop[pr as usize] {
                if pre != m::NONE_BLK {
                    bad_entry = true;
                    break;
                }
                pre = pr;
            }
        }
        if bad_entry || pre == m::NONE_BLK {
            continue;
        }
        let pbk = mf.blocks[pre as usize];
        if pbk.succ0 != h as u32 || pbk.succ1 != m::NONE_BLK {
            continue;
        }
        if pbk.hi > pbk.lo {
            let lop = mf.insts[(pbk.hi - 1) as usize].op;
            if lop == m::AI_BCC || lop == m::AI_CBZ || lop == m::AI_TBZ || lop == m::AI_JTBL || lop == m::AI_RET || lop == m::AI_TAILCALL || lop == m::AI_TRAP {
                continue;
            }
        }
        let pre_after = pbk.flags & m::MBF_AFTER;
        gen += 1;
        let mut live_gp: u32 = 0;
        let mut live_fp: u32 = 0;
        for b in 0..nb {
            if !in_loop[b] {
                continue;
            }
            let bk = mf.blocks[b];
            for idx in bk.lo..bk.hi {
                let ins = mf.insts[idx as usize];
                if (ins.fl & m::AIF_DEAD) != 0 {
                    continue;
                }
                let ops: [u32; 7] = [ins.dst, ins.dst2, ins.src0, ins.src1, ins.src2, ins.base, ins.idx];
                for oi in 0..7 {
                    let r = ops[oi];
                    if m::is_vreg(r) {
                        let v = (r - m::VREG_BASE) as usize;
                        if seen_v[v] != gen {
                            seen_v[v] = gen;
                            if mf.vreg_fp[v] {
                                live_fp += 1;
                            } else {
                                live_gp += 1;
                            }
                        }
                    }
                }
            }
        }
        let mut heavy_hoisted: u32 = 0;
        for b in 0..nb {
            if !in_loop[b] || (mf.blocks[b].flags & m::MBF_AFTER) != pre_after {
                continue;
            }
            let bk = mf.blocks[b];
            for idx in bk.lo..bk.hi {
                if moved[idx as usize] {
                    continue;
                }
                let ins = mf.insts[idx as usize];
                let (ok, is_fp, heavy) = is_licm_candidate(mf, idx, ins, &defs, &vreg_def_blk, &in_loop);
                if !ok {
                    continue;
                }
                let under_cap = if is_fp {
                    live_fp < LICM_MAX_FP_LIVE
                } else {
                    live_gp < LICM_MAX_GP_LIVE
                };
                if under_cap {
                    moved[idx as usize] = true;
                    vreg_def_blk[(ins.dst - m::VREG_BASE) as usize] = pre;
                    hoist_blk.push(pre);
                    hoist_inst.push(ins);
                    if is_fp {
                        live_fp += 1;
                    } else {
                        live_gp += 1;
                    }
                } else if heavy && heavy_hoisted < 4 {
                    moved[idx as usize] = true;
                    vreg_def_blk[(ins.dst - m::VREG_BASE) as usize] = pre;
                    hoist_blk.push(pre);
                    hoist_inst.push(ins);
                    heavy_hoisted += 1;
                }
            }
        }
    }
    if hoist_blk.len() == 0 {
        return;
    }
    let mut new_insts = Vector::<m::MInst>::with_capacity(mf.insts.len());
    for b in 0..nb {
        let bk = mf.blocks[b];
        let lo = new_insts.len() as u32;
        let body_hi = if bk.hi > bk.lo && mf.insts[(bk.hi - 1) as usize].op == m::AI_JMP {
            bk.hi - 1
        } else {
            bk.hi
        };
        for idx in bk.lo..body_hi {
            if !moved[idx as usize] {
                new_insts.push(mf.insts[idx as usize]);
            }
        }
        for k in 0..hoist_blk.len() {
            if hoist_blk[k] == b as u32 {
                new_insts.push(hoist_inst[k]);
            }
        }
        if body_hi < bk.hi {
            new_insts.push(mf.insts[body_hi as usize]);
        }
        let hi = new_insts.len() as u32;
        mf.blocks.index_mut(b).lo = lo;
        mf.blocks.index_mut(b).hi = hi;
    }
    mf.insts = new_insts;
    rebuild_vreg_defs(mf);
}

// Intra-block CSE for pure constants, `.rodata` vector loads, symbol addresses, stack offsets, and pure ADDs.
fn pre_ra_cse(mf: &mut m::MirFn) {
    let nv = mf.nvregs as usize;
    if nv == 0 || mf.insts.len() == 0 {
        return;
    }
    let mut defs = Vector::<u32>::new();
    defs.resize_default(nv);
    for i in 0..mf.insts.len() {
        let ins = mf.insts[i];
        if (ins.fl & m::AIF_DEAD) != 0 {
            continue;
        }
        if m::is_vreg(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
            defs[(ins.dst - m::VREG_BASE) as usize] += 1;
        }
        if m::is_vreg(ins.dst2) {
            defs[(ins.dst2 - m::VREG_BASE) as usize] += 1;
        }
    }
    let mut k_op = Vector::<u8>::new();
    let mut k_sub = Vector::<u8>::new();
    let mut k_sz = Vector::<u8>::new();
    let mut k_a = Vector::<u64>::new();
    let mut k_b = Vector::<u64>::new();
    let mut k_s0 = Vector::<u32>::new();
    let mut k_s1 = Vector::<u32>::new();
    let mut k_dst = Vector::<u32>::new();
    let mut k_cheap = Vector::<bool>::new();
    let mut changed = false;
    for bi in 0..mf.blocks.len() {
        k_op.truncate(0);
        k_sub.truncate(0);
        k_sz.truncate(0);
        k_a.truncate(0);
        k_b.truncate(0);
        k_s0.truncate(0);
        k_s1.truncate(0);
        k_dst.truncate(0);
        k_cheap.truncate(0);
        let lo = mf.blocks[bi].lo as usize;
        let hi = mf.blocks[bi].hi as usize;
        for i in lo..hi {
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::AI_CALL || ins.op == m::AI_TAILCALL || ins.op == m::AI_ASM || ins.op == m::AI_INTRIN {
                let mut wq: usize = 0;
                for q in 0..k_op.len() {
                    if !k_cheap[q] {
                        k_op[wq] = k_op[q];
                        k_sub[wq] = k_sub[q];
                        k_sz[wq] = k_sz[q];
                        k_a[wq] = k_a[q];
                        k_b[wq] = k_b[q];
                        k_s0[wq] = k_s0[q];
                        k_s1[wq] = k_s1[q];
                        k_dst[wq] = k_dst[q];
                        k_cheap[wq] = false;
                        wq += 1;
                    }
                }
                k_op.truncate(wq);
                k_sub.truncate(wq);
                k_sz.truncate(wq);
                k_a.truncate(wq);
                k_b.truncate(wq);
                k_s0.truncate(wq);
                k_s1.truncate(wq);
                k_dst.truncate(wq);
                k_cheap.truncate(wq);
                continue;
            }
            let wr0 = if ins.dst != m::NO_REG && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
                ins.dst
            } else {
                m::NO_REG
            };
            let wr1 = ins.dst2;
            let clob_phys = ins.op == m::AI_ATOMIC || ins.op == m::AI_MEMCPY || ins.op == m::AI_MEMSET || ins.op == m::AI_MEM_COPY_SLOTS || ins.op == m::AI_VAARG || ins.op == m::AI_VASTART || ins.op == m::AI_LOAD_SYM || ins.op == m::AI_STORE_SYM || ins.op == m::AI_SYS || ins.op == m::AI_DIT_ON || ins.op == m::AI_DIT_OFF || ins.op == m::AI_CANARY_ST || ins.op == m::AI_CANARY_CHK || ins.op == m::AI_MASKED_MEM || ins.op == m::AI_LD3;
            if wr0 != m::NO_REG || wr1 != m::NO_REG || clob_phys {
                let mut wq: usize = 0;
                for q in 0..k_op.len() {
                    let s0 = k_s0[q];
                    let s1 = k_s1[q];
                    let kill0 = s0 != m::NO_REG && (s0 == wr0 || s0 == wr1 || clob_phys && !m::is_vreg(s0));
                    let kill1 = s1 != m::NO_REG && (s1 == wr0 || s1 == wr1 || clob_phys && !m::is_vreg(s1));
                    if !kill0 && !kill1 {
                        k_op[wq] = k_op[q];
                        k_sub[wq] = k_sub[q];
                        k_sz[wq] = k_sz[q];
                        k_a[wq] = k_a[q];
                        k_b[wq] = k_b[q];
                        k_s0[wq] = s0;
                        k_s1[wq] = s1;
                        k_dst[wq] = k_dst[q];
                        k_cheap[wq] = k_cheap[q];
                        wq += 1;
                    }
                }
                k_op.truncate(wq);
                k_sub.truncate(wq);
                k_sz.truncate(wq);
                k_a.truncate(wq);
                k_b.truncate(wq);
                k_s0.truncate(wq);
                k_s1.truncate(wq);
                k_dst.truncate(wq);
                k_cheap.truncate(wq);
            }
            if !m::is_vreg(ins.dst) || ins.dst2 != m::NO_REG || (ins.fl & m::AIF_NO_COALESCE) != 0 {
                continue;
            }
            let dv = (ins.dst - m::VREG_BASE) as usize;
            if dv >= nv || defs[dv] != 1 {
                continue;
            }
            let mut elig = false;
            let mut ka: u64 = 0;
            let mut kb: u64 = 0;
            let mut ks0: u32 = m::NO_REG;
            let mut ks1: u32 = m::NO_REG;
            let mut ksub: u8 = ins.sub;
            let mut ksz: u8 = ins.sz;
            let mut cheap = true;
            if ins.op == m::AI_SYMADDR && ins.sub != m::SYM_TLV_MACHO && ins.sub != m::SYM_TLSDESC_ELF && ins.base == m::NO_REG && ins.disp as usize < mf.syms.len() {
                let ms = mf.syms[ins.disp as usize];
                elig = true;
                ka = ms.lir_sym as u64 << 32 | ms.obj_sym as u64;
                kb = ms.addend as u64;
                ksz = 8;
                cheap = false;
            } else if ins.op == m::AI_ADROFF && (ins.base >= m::MEM_OUT || m::is_vreg(ins.base) && defs[(ins.base - m::VREG_BASE) as usize] == 1) {
                elig = true;
                ka = ins.base;
                kb = ins.disp as u64;
                ksz = 8;
            } else if ins.op == m::AI_MOVI && ins.imm_idx as usize < mf.imm_pool.len() {
                let iv = mf.imm_pool[ins.imm_idx as usize] as u64;
                elig = true;
                ka = iv;
                kb = ins.fl & m::AIF_64;
                cheap = imm_insts_count(iv, (ins.fl & m::AIF_64) != 0) <= 1;
            } else if ins.op == m::AI_FMOVI && ins.imm_idx as usize < mf.imm_pool.len() {
                let w0 = mf.imm_pool[ins.imm_idx as usize] as u64;
                let w1 = if ins.sz == 16 && ins.imm_idx as usize + 1 < mf.imm_pool.len() {
                    mf.imm_pool[ins.imm_idx as usize + 1] as u64
                } else {
                    0u64
                };
                elig = true;
                ka = w0;
                kb = w1;
                ksub = 0;
                cheap = !aemit::fconst_is_rodata(ins.sz, w0, w1);
            } else if ins.op == m::AI_RAW && (ins.fl & ~m::AIF_64) == 0 && ins.base == m::NO_REG && ins.idx == m::NO_REG && ins.src2 == m::NO_REG && (ins.fl & m::AIF_64) != 0 == (ins.imm_idx >> 31 != 0) {
                let is_add_reg = ins.sub == (m::RAW_RD | m::RAW_RN | m::RAW_RM) && (ins.imm_idx & 0x7F000000) == 0x0B000000;
                let is_add_imm = ins.sub == (m::RAW_RD | m::RAW_RN) && (ins.imm_idx & 0x7F000000) == 0x11000000;
                if is_add_reg && (m::is_vreg(ins.src0) || ins.src0 < 31) && (m::is_vreg(ins.src1) || ins.src1 < 31) {
                    let mut s0 = ins.src0;
                    let mut s1 = ins.src1;
                    if (ins.imm_idx & 0x7FE0FC00) == 0x0B000000 && s0 > s1 {
                        let tmp = s0;
                        s0 = s1;
                        s1 = tmp;
                    }
                    elig = true;
                    ka = ins.imm_idx as u64 << 32 | ins.fl as u64;
                    kb = s0 as u64 << 32 | s1 as u64;
                    ksz = if (ins.fl & m::AIF_64) != 0 {
                        8u8
                    } else {
                        4u8
                    };
                    ks0 = s0;
                    ks1 = s1;
                } else if is_add_imm && (m::is_vreg(ins.src0) || ins.src0 < 31) {
                    elig = true;
                    ka = ins.imm_idx as u64 << 32 | ins.fl as u64;
                    kb = ins.src0;
                    ksz = if (ins.fl & m::AIF_64) != 0 {
                        8u8
                    } else {
                        4u8
                    };
                    ks0 = ins.src0;
                }
            }
            if !elig {
                continue;
            }
            let mut found = m::NO_REG;
            for q in 0..k_op.len() {
                if k_op[q] == ins.op && k_sub[q] == ksub && k_sz[q] == ksz && k_a[q] == ka && k_b[q] == kb {
                    found = k_dst[q];
                    break;
                }
            }
            if found != m::NO_REG {
                let mut cp = m::minit(m::AI_COPY, ksz);
                cp.dst = ins.dst;
                cp.src0 = found;
                cp.fl = if (ins.fl & m::AIF_FP) != 0 {
                    m::AIF_FP
                } else if ksz == 8 {
                    m::AIF_64
                } else {
                    0u16
                };
                cp.line_idx = ins.line_idx;
                mf.insts[i] = cp;
                mf.vreg_remat[dv] = false;
                changed = true;
            } else if k_op.len() < 64 {
                k_op.push(ins.op);
                k_sub.push(ksub);
                k_sz.push(ksz);
                k_a.push(ka);
                k_b.push(kb);
                k_s0.push(ks0);
                k_s1.push(ks1);
                k_dst.push(ins.dst);
                k_cheap.push(cheap);
            }
        }
    }
    if changed {
        rebuild_vreg_defs(mf);
    }
}

/// Return true when `blk` is a cold `noreturn` trap/panic block (no successors, ends in `AI_TRAP` or a `noreturn` call).
const fn is_cold_trap_blk(mf: &m::MirFn, blk: u32) bool {
    if blk as usize >= mf.blocks.len() {
        return false;
    }
    let bk = mf.blocks[blk as usize];
    if bk.succ0 != m::NONE_BLK || bk.succ1 != m::NONE_BLK {
        return false;
    }
    let mut has_term = false;
    for k in bk.lo as usize..bk.hi as usize {
        let ins = mf.insts[k];
        if (ins.fl & m::AIF_DEAD) != 0 {
            continue;
        }
        if ins.op == m::AI_RET || ins.op == m::AI_TAILCALL {
            return false;
        }
        if ins.op == m::AI_TRAP {
            has_term = true;
        } else if ins.op == m::AI_CALL && ins.imm_idx as usize < mf.calls.len() && mf.calls[ins.imm_idx as usize].is_noret {
            has_term = true;
        }
    }
    return has_term;
}

/// Pre-RA virtual-register optimization: loop-invariant constant/address hoisting,
/// intra-block CSE, dead pure instruction elimination, copy propagation, and load pairing.
pub(package) fn pre_ra_opt(mf: &mut m::MirFn, _cfg: &m::MirCfg) {
    let nv = mf.nvregs as usize;
    if nv == 0 || mf.insts.len() == 0 {
        return;
    }
    pre_ra_cse(mf);
    pre_ra_licm(mf);
    pre_ra_cse(mf);
    // Count defs and uses of each vreg.
    let mut defs = Vector::<u32>::new();
    let mut uses = Vector::<u32>::new();
    let mut alias = Vector::<u32>::new();
    defs.resize_default(nv);
    uses.resize_default(nv);
    fill(&mut alias, nv, m::NO_REG);

    let ni = mf.insts.len();
    for i in 0..ni {
        let ins = mf.insts[i];
        if (ins.fl & m::AIF_DEAD) != 0 {
            continue;
        }
        if m::is_vreg(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
            defs[(ins.dst - m::VREG_BASE) as usize] += 1;
        }
        if m::is_vreg(ins.dst2) {
            defs[(ins.dst2 - m::VREG_BASE) as usize] += 1;
        }
    }
    // Fold single-def `fmov` GP<->FP roundtrips into direct copies before copy propagation.
    let fmov_g2f_32 = a::fmov_gv(false, true, 0, 0);
    let fmov_f2g_32 = a::fmov_gv(false, false, 0, 0);
    let fmov_g2f_64 = a::fmov_gv(true, true, 0, 0);
    let fmov_f2g_64 = a::fmov_gv(true, false, 0, 0);
    for i in 0..ni {
        let ins = mf.insts[i];
        if (ins.fl & m::AIF_DEAD) != 0 || ins.op != m::AI_RAW || ins.sub != (m::RAW_RD | m::RAW_RN) || !m::is_vreg(
            ins.dst,
        ) || !m::is_vreg(ins.src0) {
            continue;
        }
        let sv = (ins.src0 - m::VREG_BASE) as usize;
        if defs[sv] != 1 {
            continue;
        }
        let d_idx = mf.vreg_def[sv];
        if d_idx == m::NO_REG || d_idx as usize >= ni {
            continue;
        }
        let d_ins = mf.insts[d_idx as usize];
        if (d_ins.fl & m::AIF_DEAD) != 0 || d_ins.op != m::AI_RAW || d_ins.sub != (m::RAW_RD | m::RAW_RN) || !m::is_vreg(
            d_ins.src0,
        ) {
            continue;
        }
        let ov = (d_ins.src0 - m::VREG_BASE) as usize;
        if defs[ov] != 1 {
            continue;
        }
        let pair_f32 = ins.imm_idx == fmov_g2f_32 && d_ins.imm_idx == fmov_f2g_32;
        let pair_f64 = ins.imm_idx == fmov_g2f_64 && d_ins.imm_idx == fmov_f2g_64;
        let pair_g32 = ins.imm_idx == fmov_f2g_32 && d_ins.imm_idx == fmov_g2f_32;
        let pair_g64 = ins.imm_idx == fmov_f2g_64 && d_ins.imm_idx == fmov_g2f_64;
        if pair_f32 || pair_f64 || pair_g32 || pair_g64 {
            let dv = (ins.dst - m::VREG_BASE) as usize;
            let sz: u8 = if pair_f64 || pair_g64 {
                8u8
            } else {
                4u8
            };
            if (pair_f32 || pair_f64) && mf.vreg_size[dv] == sz && mf.vreg_size[ov] == sz || pair_g32 || pair_g64 {
                let mut cp = m::minit(m::AI_COPY, sz);
                cp.dst = ins.dst;
                cp.src0 = d_ins.src0;
                cp.fl = if pair_f32 || pair_f64 {
                    m::AIF_FP
                } else if pair_g64 {
                    m::AIF_64
                } else {
                    0u16
                };
                cp.line_idx = ins.line_idx;
                mf.insts[i] = cp;
            }
        }
    }
    // Identify single-def vreg <- single-def vreg full-width copies (`AI_COPY`, same reg class, same size).
    for i in 0..ni {
        let ins = mf.insts[i];
        if (ins.fl & m::AIF_DEAD) != 0 || ins.op != m::AI_COPY || (ins.fl & m::AIF_NO_COALESCE) != 0 {
            continue;
        }
        if m::is_vreg(ins.dst) && m::is_vreg(ins.src0) && ins.dst != ins.src0 {
            let dv = (ins.dst - m::VREG_BASE) as usize;
            let sv = (ins.src0 - m::VREG_BASE) as usize;
            let full_w = (ins.fl & m::AIF_FP) != 0 || ins.sz == 8;
            if full_w && defs[dv] == 1 && defs[sv] == 1 && mf.vreg_fp[dv] == mf.vreg_fp[sv] && mf.vreg_size[dv] == mf.vreg_size[sv] && mf.vreg_no_csr[dv] == mf.vreg_no_csr[sv] {
                alias[dv] = ins.src0;
                mf.insts.index_mut(i).fl |= m::AIF_DEAD;
            }
        }
    }
    // Resolve transitive alias chains (bounded).
    for v in 0..nv {
        let mut r = alias[v];
        let mut steps: u32 = 0;
        while m::is_vreg(r) && steps < 16 {
            let nxt = alias[(r - m::VREG_BASE) as usize];
            if nxt == m::NO_REG || nxt == m::VREG_BASE + v as u32 {
                break;
            }
            r = nxt;
            steps += 1;
        }
        alias[v] = r;
    }
    // Rewrite reads through `alias` and count uses.
    for i in 0..ni {
        let mut ins = mf.insts[i];
        if (ins.fl & m::AIF_DEAD) != 0 {
            continue;
        }
        let mut chg = false;
        if m::is_vreg(ins.src0) && alias[(ins.src0 - m::VREG_BASE) as usize] != m::NO_REG {
            ins.src0 = alias[(ins.src0 - m::VREG_BASE) as usize];
            chg = true;
        }
        if m::is_vreg(ins.src1) && alias[(ins.src1 - m::VREG_BASE) as usize] != m::NO_REG {
            ins.src1 = alias[(ins.src1 - m::VREG_BASE) as usize];
            chg = true;
        }
        if m::is_vreg(ins.src2) && alias[(ins.src2 - m::VREG_BASE) as usize] != m::NO_REG {
            ins.src2 = alias[(ins.src2 - m::VREG_BASE) as usize];
            chg = true;
        }
        if m::is_vreg(ins.base) && alias[(ins.base - m::VREG_BASE) as usize] != m::NO_REG {
            ins.base = alias[(ins.base - m::VREG_BASE) as usize];
            chg = true;
        }
        if m::is_vreg(ins.idx) && alias[(ins.idx - m::VREG_BASE) as usize] != m::NO_REG {
            ins.idx = alias[(ins.idx - m::VREG_BASE) as usize];
            chg = true;
        }
        if chg {
            mf.insts[i] = ins;
            // Also keep `AI_ASM` operand table in sync if rewritten.
            if ins.op == m::AI_ASM && ins.imm_idx as usize < mf.asms.len() {
                let ma = mf.asms[ins.imm_idx as usize];
                for oi in ma.op_off as usize..(ma.op_off + ma.op_len) as usize {
                    let ao = mf.asm_ops[oi];
                    if (ao.kind == 0 || ao.kind == 4) && m::is_vreg(ao.reg) && alias[(ao.reg - m::VREG_BASE) as usize] != m::NO_REG {
                        mf.asm_ops.index_mut(oi).reg = alias[(ao.reg - m::VREG_BASE) as usize];
                    }
                }
            }
        }
        if m::is_vreg(ins.src0) {
            uses[(ins.src0 - m::VREG_BASE) as usize] += 1;
        }
        if m::is_vreg(ins.src1) {
            uses[(ins.src1 - m::VREG_BASE) as usize] += 1;
        }
        if m::is_vreg(ins.src2) {
            uses[(ins.src2 - m::VREG_BASE) as usize] += 1;
        }
        if m::is_vreg(ins.base) {
            uses[(ins.base - m::VREG_BASE) as usize] += 1;
        }
        if m::is_vreg(ins.idx) {
            uses[(ins.idx - m::VREG_BASE) as usize] += 1;
        }
    }
    // Single backward pass: kill pure instructions whose single vreg dst has 0 uses.
    let mut i = ni;
    while i > 0 {
        i -= 1;
        let ins = mf.insts[i];
        if (ins.fl & (m::AIF_DEAD | m::AIF_VOLATILE | m::AIF_WFLAGS)) != 0 {
            continue;
        }
        let pure = ins.op == m::AI_COPY || ins.op == m::AI_MOVI || ins.op == m::AI_FMOVI || ins.op == m::AI_ADROFF || ins.op == m::AI_SYMADDR && ins.sub != m::SYM_TLV_MACHO && ins.sub != m::SYM_TLSDESC_ELF || ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) == 0;
        if pure && m::is_vreg(ins.dst) && ins.dst2 == m::NO_REG && uses[(ins.dst - m::VREG_BASE) as usize] == 0 {
            mf.insts.index_mut(i).fl |= m::AIF_DEAD;
            if m::is_vreg(ins.src0) && uses[(ins.src0 - m::VREG_BASE) as usize] > 0 {
                uses[(ins.src0 - m::VREG_BASE) as usize] -= 1;
            }
            if m::is_vreg(ins.src1) && uses[(ins.src1 - m::VREG_BASE) as usize] > 0 {
                uses[(ins.src1 - m::VREG_BASE) as usize] -= 1;
            }
            if m::is_vreg(ins.src2) && uses[(ins.src2 - m::VREG_BASE) as usize] > 0 {
                uses[(ins.src2 - m::VREG_BASE) as usize] -= 1;
            }
            if m::is_vreg(ins.base) && uses[(ins.base - m::VREG_BASE) as usize] > 0 {
                uses[(ins.base - m::VREG_BASE) as usize] -= 1;
            }
            if m::is_vreg(ins.idx) && uses[(ins.idx - m::VREG_BASE) as usize] > 0 {
                uses[(ins.idx - m::VREG_BASE) as usize] -= 1;
            }
        }
    }
    // Suppress `AI_LDP` / post-RA `ldp` across hot unpaired scalar stores to the same SSA base
    // register (e.g. `vec.len` updated by 64-bit `str [v, #8]` while `vec.cap` at `[v, #16]` is
    // read-only) to avoid ~15-cycle partial store-to-load forwarding stalls across iterations/calls.
    let mut st4_v = Vector::<u64>::new();
    let mut st8_v = Vector::<u64>::new();
    let mut st4_sp: u64 = 0;
    let mut st8_sp: u64 = 0;
    let mut any_unpaired_st = false;
    for b in 0..mf.blocks.len() {
        if (mf.blocks[b].flags & m::MBF_COLD) != 0 {
            continue;
        }
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        for i in lo..hi {
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 || ins.op != m::AI_STORE || ins.disp < 0 || ins.sz != 4 && ins.sz != 8 {
                continue;
            }
            let is_vr = m::is_vreg(ins.base);
            if !is_vr && ins.base != m::MEM_SP_SLOT {
                continue;
            }
            let sz_i = ins.sz as i32;
            let mut has_sib = false;
            let mut step: u32 = 0;
            let mut k = i;
            while k > lo && step < 4 {
                k -= 1;
                let pk = mf.insts[k];
                if (pk.fl & m::AIF_DEAD) != 0 {
                    continue;
                }
                step += 1;
                if pk.op == m::AI_STORE && pk.base == ins.base && pk.sz == ins.sz && (pk.disp == ins.disp + sz_i || pk.disp == ins.disp - sz_i) {
                    has_sib = true;
                    break;
                }
                if pk.op == m::AI_CALL || pk.op == m::AI_TAILCALL || pk.op == m::AI_ASM || pk.op == m::AI_JMP || pk.op == m::AI_BCC || pk.op == m::AI_CBZ || pk.op == m::AI_TBZ {
                    break;
                }
            }
            if !has_sib {
                step = 0;
                k = i + 1;
                while k < hi && step < 4 {
                    let pk = mf.insts[k];
                    k += 1;
                    if (pk.fl & m::AIF_DEAD) != 0 {
                        continue;
                    }
                    step += 1;
                    if pk.op == m::AI_STORE && pk.base == ins.base && pk.sz == ins.sz && (pk.disp == ins.disp + sz_i || pk.disp == ins.disp - sz_i) {
                        has_sib = true;
                        break;
                    }
                    if pk.op == m::AI_CALL || pk.op == m::AI_TAILCALL || pk.op == m::AI_ASM || pk.op == m::AI_JMP || pk.op == m::AI_BCC || pk.op == m::AI_CBZ || pk.op == m::AI_TBZ {
                        break;
                    }
                }
            }
            if has_sib {
                continue;
            }
            if ins.sz == 8 && ins.disp < 512 && (ins.disp & 7) == 0 {
                let bit = 1u64 << (ins.disp >> 3) as u64;
                if is_vr {
                    if st8_v.len() == 0 {
                        fill(&mut st8_v, nv, 0u64);
                    }
                    st8_v[(ins.base - m::VREG_BASE) as usize] |= bit;
                } else {
                    st8_sp |= bit;
                }
                any_unpaired_st = true;
            } else if ins.sz == 4 && ins.disp < 256 && (ins.disp & 3) == 0 {
                let bit = 1u64 << (ins.disp >> 2) as u64;
                if is_vr {
                    if st4_v.len() == 0 {
                        fill(&mut st4_v, nv, 0u64);
                    }
                    st4_v[(ins.base - m::VREG_BASE) as usize] |= bit;
                } else {
                    st4_sp |= bit;
                }
                any_unpaired_st = true;
            }
        }
    }
    if any_unpaired_st {
        for i in 0..mf.insts.len() {
            let ins = mf.insts[i];
            if (ins.fl & (m::AIF_DEAD | m::AIF_NO_LDP)) != 0 || ins.op != m::AI_LOAD || ins.disp < 0 || ins.sz != 4 && ins.sz != 8 {
                continue;
            }
            let (m4, m8) = if m::is_vreg(ins.base) {
                let bv = (ins.base - m::VREG_BASE) as usize;
                (
                    if bv < st4_v.len() {
                        st4_v[bv]
                    } else {
                        0u64
                    },
                    if bv < st8_v.len() {
                        st8_v[bv]
                    } else {
                        0u64
                    }
                )
            } else if ins.base == m::MEM_SP_SLOT {
                (st4_sp, st8_sp)
            } else {
                continue;
            };
            let hit = if ins.sz == 8 {
                (ins.disp & 7) == 0 && ins.disp < 512 && (m8 >> (ins.disp >> 3) as u64 & 1) != 0 || (ins.disp & 3) == 0 && ins.disp + 4 < 256 && (m4 >> (ins.disp >> 2) as u64 & 3) != 0
            } else {
                (ins.disp & 3) == 0 && ins.disp < 256 && (m4 >> (ins.disp >> 2) as u64 & 1) != 0
            };
            if hit {
                mf.insts.index_mut(i).fl |= m::AIF_NO_LDP;
            }
        }
    }
    // Pair adjacent non-volatile `AI_LOAD`s (same base/size/class, disp +/- sz, no intervening memory write
    // or base overwrite) into a single `AI_LDP` before RA so both dsts interfere and RA picks valid regs.
    // Also pairs across cold `noreturn` overflow-trap `AI_BCC` branches (intra-block or into a sole-predecessor
    // continuation block at the same loop depth and shrink-wrap region) when fault-safe.
    let nb = mf.blocks.len();
    let mut pred_cnt = Vector::<u32>::new();
    pred_cnt.resize_default(nb);
    if nb > 0 {
        pred_cnt[0] = 1;
    }
    for b in 0..nb {
        let bk = mf.blocks[b];
        if bk.succ0 as usize < nb {
            pred_cnt[bk.succ0 as usize] += 1;
        }
        if bk.succ1 as usize < nb && bk.succ1 != bk.succ0 {
            pred_cnt[bk.succ1 as usize] += 1;
        }
    }
    for q in 0..mf.jtbls.len() {
        let jt = mf.jtbls[q];
        if jt.def_blk as usize < nb {
            pred_cnt[jt.def_blk as usize] += 1;
        }
        for k in jt.tgt_off..jt.tgt_off + jt.tgt_len {
            let t = mf.jt_targets[k as usize] as usize;
            if t < nb {
                pred_cnt[t] += 1;
            }
        }
    }
    for b in 0..nb {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        let b_depth = mf.blocks[b].loop_depth;
        let b_after = mf.blocks[b].flags & m::MBF_AFTER;
        for i in lo..hi {
            let a_ins = mf.insts[i];
            if (a_ins.fl & (m::AIF_DEAD | m::AIF_VOLATILE | m::AIF_NO_LDP | m::AIF_SIGNED)) != 0 || a_ins.op != m::AI_LOAD {
                continue;
            }
            if a_ins.sz != 4 && a_ins.sz != 8 && a_ins.sz != 16 {
                continue;
            }
            if a_ins.base == m::MEM_ARG || a_ins.base == m::MEM_OUT || a_ins.base == m::NO_REG {
                continue;
            }
            if !m::is_vreg(a_ins.dst) || defs[(a_ins.dst - m::VREG_BASE) as usize] != 1 || uses[(a_ins.dst - m::VREG_BASE) as usize] == 0 {
                continue;
            }
            let sz_i = a_ins.sz as i32;
            let mut mid_idxs: [usize; 24] = [0; 24];
            let mut n_mid: usize = 0;
            let mut cur_blk = b;
            let mut j = i + 1;
            let mut steps: usize = 0;
            let mut hops: u32 = 0;
            let mut crossed_bcc = false;
            while steps < 24 {
                let cur_hi = mf.blocks[cur_blk].hi as usize;
                if j >= cur_hi {
                    if hops >= 2 {
                        break;
                    }
                    let cbk = mf.blocks[cur_blk];
                    let mut next_blk = m::NONE_BLK as usize;
                    if cbk.succ0 as usize < nb && cbk.succ1 == m::NONE_BLK {
                        next_blk = cbk.succ0 as usize;
                    } else if cbk.succ0 as usize < nb && cbk.succ1 as usize < nb {
                        if is_cold_trap_blk(mf, cbk.succ0) {
                            next_blk = cbk.succ1 as usize;
                        } else if is_cold_trap_blk(mf, cbk.succ1) {
                            next_blk = cbk.succ0 as usize;
                        }
                    }
                    if next_blk >= nb || next_blk == b || next_blk == cur_blk || pred_cnt[next_blk] != 1 || mf.blocks[next_blk].loop_depth != b_depth || (mf.blocks[next_blk].flags & m::MBF_AFTER) != b_after {
                        break;
                    }
                    cur_blk = next_blk;
                    j = mf.blocks[cur_blk].lo as usize;
                    hops += 1;
                    continue;
                }
                let b_ins = mf.insts[j];
                if (b_ins.fl & m::AIF_DEAD) != 0 {
                    j += 1;
                    continue;
                }
                if b_ins.op == m::AI_LOAD && (b_ins.fl & (m::AIF_VOLATILE | m::AIF_NO_LDP | m::AIF_SIGNED)) == 0 && b_ins.base == a_ins.base && b_ins.sz == a_ins.sz && (b_ins.fl & m::AIF_FP) == (a_ins.fl & m::AIF_FP) && m::is_vreg(
                    b_ins.dst,
                ) && defs[(b_ins.dst - m::VREG_BASE) as usize] == 1 && uses[(b_ins.dst - m::VREG_BASE) as usize] > 0 && b_ins.dst != a_ins.dst && b_ins.dst != a_ins.base && a_ins.dst != a_ins.base && (b_ins.disp == a_ins.disp + sz_i || b_ins.disp == a_ins.disp - sz_i) {
                    let lo_d = if a_ins.disp < b_ins.disp {
                        a_ins.disp
                    } else {
                        b_ins.disp
                    };
                    let range_ok = lo_d % sz_i == 0 && lo_d >= -64 * sz_i && lo_d <= 63 * sz_i && (a_ins.base != m::MEM_SP_SLOT && !crossed_bcc || lo_d >= 0);
                    if range_ok {
                        let mut safe = true;
                        for mk in 0..n_mid {
                            let mid = mf.insts[mid_idxs[mk]];
                            if mid.dst == b_ins.dst || mid.dst2 == b_ins.dst || mid.src0 == b_ins.dst || mid.src1 == b_ins.dst || mid.src2 == b_ins.dst || mid.base == b_ins.dst || mid.idx == b_ins.dst {
                                safe = false;
                                break;
                            }
                            if mid.dst == a_ins.dst || mid.dst2 == a_ins.dst {
                                safe = false;
                                break;
                            }
                        }
                        if safe {
                            let mut ldp = m::minit(m::AI_LDP, a_ins.sz);
                            ldp.base = a_ins.base;
                            ldp.disp = lo_d;
                            ldp.fl = a_ins.fl & (m::AIF_FP | m::AIF_64) | if (a_ins.fl & m::AIF_FP) == 0 && a_ins.sz == 8 {
                                m::AIF_64
                            } else {
                                0u16
                            };
                            ldp.line_idx = a_ins.line_idx;
                            if a_ins.disp < b_ins.disp {
                                ldp.dst = a_ins.dst;
                                ldp.dst2 = b_ins.dst;
                            } else {
                                ldp.dst = b_ins.dst;
                                ldp.dst2 = a_ins.dst;
                            }
                            mf.insts[i] = ldp;
                            mf.insts.index_mut(j).fl |= m::AIF_DEAD;
                            break;
                        }
                    }
                }
                let opj = b_ins.op;
                if opj == m::AI_BCC {
                    let bcc_ok = b_ins.disp >= 0 && a_ins.base == m::MEM_SP_SLOT && is_cold_trap_blk(
                        mf,
                        b_ins.disp as u32,
                    );
                    if !bcc_ok {
                        break;
                    }
                    crossed_bcc = true;
                    mid_idxs[n_mid] = j;
                    n_mid += 1;
                    steps += 1;
                    j += 1;
                    continue;
                }
                if opj == m::AI_JMP {
                    let next_blk = b_ins.disp as usize;
                    if hops >= 2 || b_ins.disp < 0 || next_blk >= nb || next_blk == b || next_blk == cur_blk || pred_cnt[next_blk] != 1 || mf.blocks[next_blk].loop_depth != b_depth || (mf.blocks[next_blk].flags & m::MBF_AFTER) != b_after {
                        break;
                    }
                    cur_blk = next_blk;
                    j = mf.blocks[cur_blk].lo as usize;
                    hops += 1;
                    continue;
                }
                if opj == m::AI_STORE || opj == m::AI_STP || opj == m::AI_STORE_IX || opj == m::AI_STORE_SYM || opj == m::AI_MEMCPY || opj == m::AI_MEMSET || opj == m::AI_MEM_COPY_SLOTS || opj == m::AI_CALL || opj == m::AI_TAILCALL || opj == m::AI_ASM || opj == m::AI_INTRIN || opj == m::AI_ATOMIC || opj == m::AI_SYS || opj == m::AI_VASTART || opj == m::AI_VAARG || opj == m::AI_CANARY_ST || opj == m::AI_DIT_ON || opj == m::AI_DIT_OFF || opj == m::AI_CBZ || opj == m::AI_TBZ || opj == m::AI_JTBL || opj == m::AI_RET || opj == m::AI_TRAP {
                    break;
                }
                if b_ins.dst == a_ins.base && !(opj == m::AI_RAW && (b_ins.sub & m::RAW_NO_WR) != 0) || b_ins.dst2 == a_ins.base {
                    break;
                }
                mid_idxs[n_mid] = j;
                n_mid += 1;
                steps += 1;
                j += 1;
            }
        }
    }
    rebuild_vreg_defs(mf);
}

// ============================================================================
// Exact `RaFunc` Extraction for 64-Register `greedy_ra` (`build_ra_func`)
// ============================================================================

const fn push_rd(ri: &mut gra::RaInst, r: u32) {
    if m::is_reg_op(r) && ri.nrd < 4 {
        ri.rd[ri.nrd as usize] = r;
        ri.nrd += 1;
    }
}

const fn push_wr(ri: &mut gra::RaInst, r: u32) {
    if m::is_reg_op(r) && ri.nwr < 2 {
        ri.wr[ri.nwr as usize] = r;
        ri.nwr += 1;
    }
}

/// Populate `ra` (`gra::RaFunc`) from `mf` using the exact canonical operand slot order
/// matched by `a64vmir_emit::apply_ra`:
///   wr: `[dst (if is_reg_op && !(AI_RAW && RAW_NO_WR)), dst2 (if is_reg_op)]`
///   rd: `[src0, src1, src2, base, idx]` (each if `is_reg_op`)
pub(package) fn build_ra_func(mf: &m::MirFn, ra: &mut gra::RaFunc) {
    ra.clear();
    ra.nvregs = mf.nvregs;
    ra.vreg_fp.extend_copy(&mf.vreg_fp);
    ra.vreg_remat.extend_copy(&mf.vreg_remat);
    ra.vreg_def.extend_copy(&mf.vreg_def);
    ra.vreg_size.extend_copy(&mf.vreg_size);
    ra.vreg_no_csr.extend_copy(&mf.vreg_no_csr);

    let nb = mf.blocks.len();
    for bi in 0..nb {
        let bk = mf.blocks[bi];
        ra.blocks.push(
            gra::RaBlock {
                lo: bk.lo,
                hi: bk.hi,
                succ0: bk.succ0,
                succ1: bk.succ1,
                freq: bk.freq,
                loop_depth: bk.loop_depth,
                flags: bk.flags,
            },
        );
    }

    let ni = mf.insts.len();
    for i in 0..ni {
        let ins = mf.insts[i];
        let mut ri = gra::RaInst {
            rd: [gra::NO_REG; 4],
            wr: [gra::NO_REG; 2],
            nrd: 0,
            nwr: 0,
            fold_idx: -1,
            fl: 0,
            clob: 0,
            fix_rd: 0,
            fix_wr: 0,
        };
        if (ins.fl & m::AIF_DEAD) != 0 {
            ri.fl |= gra::RAF_DEAD;
            ra.insts.push(ri);
            continue;
        }
        if (ins.fl & m::AIF_TIED) != 0 {
            ri.fl |= gra::RAF_TIED;
        }
        if (ins.fl & m::AIF_FP) != 0 {
            ri.fl |= gra::RAF_FP;
        }
        if (ins.fl & m::AIF_REMAT) != 0 {
            ri.fl |= gra::RAF_REMAT;
        }
        if (ins.fl & m::AIF_VOLATILE) != 0 {
            ri.fl |= gra::RAF_VOLATILE;
        }
        if (ins.fl & m::AIF_WFLAGS) != 0 {
            ri.fl |= gra::RAF_WFLAGS;
        }
        if (ins.fl & m::AIF_RFLAGS) != 0 {
            ri.fl |= gra::RAF_RFLAGS;
        }
        if (ins.fl & m::AIF_NO_COALESCE) != 0 {
            ri.fl |= gra::RAF_NO_COALESCE;
        }
        if (ins.fl & m::AIF_EARLY_CLOB) != 0 {
            ri.fl |= gra::RAF_EARLY_CLOB;
        }

        // Canonical operand slots (exact match with `a64vmir_emit::apply_ra`).
        if m::is_reg_op(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
            push_wr(&mut ri, ins.dst);
        }
        if m::is_reg_op(ins.dst2) {
            push_wr(&mut ri, ins.dst2);
        }
        push_rd(&mut ri, ins.src0);
        push_rd(&mut ri, ins.src1);
        push_rd(&mut ri, ins.src2);
        push_rd(&mut ri, ins.base);
        push_rd(&mut ri, ins.idx);

        // Opcode-specific flags, fixed masks, and clobbers.
        switch ins.op {
            m::AI_COPY => {
                if (ins.fl & m::AIF_NO_COALESCE) == 0 {
                    ri.fl |= gra::RAF_COPY;
                }
            },
            m::AI_JMP | m::AI_BCC | m::AI_CBZ | m::AI_TBZ | m::AI_TRAP => {
                ri.fl |= gra::RAF_BRANCH;
            },
            m::AI_JTBL => {
                ri.fl |= gra::RAF_BRANCH;
                ri.clob |= bit(a::IP0) | bit(a::IP1);
            },
            m::AI_CALL | m::AI_TAILCALL => {
                ri.fl |= gra::RAF_CALL;
                if ins.op == m::AI_TAILCALL {
                    ri.fl |= gra::RAF_BRANCH;
                }
                let mc = mf.calls[ins.imm_idx as usize];
                ri.fix_rd = mc.arg_mask & gra::PHYS_MASK;
                ri.fix_wr = mc.ret_mask & gra::PHYS_MASK;
                ri.clob = mc.clob_mask | mc.arg_mask | mc.ret_mask;
            },
            m::AI_RET => {
                ri.fl |= gra::RAF_BRANCH;
                let rm = if ins.imm_idx != m::NO_REG && ins.imm_idx as usize < mf.imm_pool.len() {
                    mf.imm_pool[ins.imm_idx as usize] as u64
                } else {
                    mf.ret_mask
                };
                ri.fix_rd = rm & gra::PHYS_MASK;
                ri.clob = rm;
            },
            m::AI_MOVI => {
                if (ins.fl & m::AIF_REMAT) != 0 && ins.imm_idx as usize < mf.imm_pool.len() {
                    let v = mf.imm_pool[ins.imm_idx as usize] as u64;
                    if imm_insts_count(v, (ins.fl & m::AIF_64) != 0) > 1 {
                        ri.fl |= gra::RAF_REMAT_HEAVY;
                    }
                }
            },
            m::AI_FMOVI => {
                if (ins.fl & m::AIF_REMAT) != 0 && ins.imm_idx as usize < mf.imm_pool.len() {
                    let w0 = mf.imm_pool[ins.imm_idx as usize] as u64;
                    let w1 = if ins.sz == 16 && ins.imm_idx as usize + 1 < mf.imm_pool.len() {
                        mf.imm_pool[ins.imm_idx as usize + 1] as u64
                    } else {
                        0u64
                    };
                    if aemit::fconst_is_rodata(ins.sz, w0, w1) {
                        ri.fl |= gra::RAF_REMAT_HEAVY;
                    }
                }
            },
            m::AI_SYMADDR => {
                if ins.sub == m::SYM_TLV_MACHO || ins.sub == m::SYM_TLSDESC_ELF {
                    ri.clob |= bit(0) | bit(a::IP0) | bit(a::IP1) | bit(a::LR);
                } else if (ins.fl & m::AIF_REMAT) != 0 {
                    ri.fl |= gra::RAF_REMAT_HEAVY;
                }
            },
            m::AI_MEMCPY | m::AI_MEMSET | m::AI_MEM_COPY_SLOTS | m::AI_VAARG => {
                ri.fl |= gra::RAF_VOLATILE;
                ri.clob |= bit(a::IP0) | bit(a::IP1) | bit(m::FP_BASE + 30) | bit(m::FP_BASE + 31);
            },
            m::AI_LD3 => {
                ri.fl |= gra::RAF_VOLATILE;
                ri.fix_wr |= bit(m::FP_BASE) | bit(m::FP_BASE + 1) | bit(m::FP_BASE + 2);
                ri.clob |= ri.fix_wr;
            },
            m::AI_INTRIN => {
                ri.fl |= gra::RAF_VOLATILE;
                let mi = mf.intrins[ins.imm_idx as usize];
                ri.fix_rd = mi.arg_mask & gra::PHYS_MASK;
                ri.fix_wr = mi.ret_mask & gra::PHYS_MASK;
                ri.clob = mi.clob_mask | mi.arg_mask | mi.ret_mask;
            },
            m::AI_ASM => {
                ri.fl |= gra::RAF_VOLATILE;
                let ma = mf.asms[ins.imm_idx as usize];
                let mut frd: u64 = 0;
                let mut fwr: u64 = 0;
                for oi in ma.op_off as usize..(ma.op_off + ma.op_len) as usize {
                    let ao = mf.asm_ops[oi];
                    if m::is_phys(ao.reg) {
                        if ao.kind == 0 || ao.kind == 2 || ao.kind == 4 {
                            frd |= bit(ao.reg);
                        }
                        if ao.kind == 1 || ao.kind == 2 {
                            fwr |= bit(ao.reg);
                        }
                    }
                }
                ri.fix_rd = frd;
                ri.fix_wr = fwr;
                ri.clob = ma.clob_mask | frd | fwr;
            },
            m::AI_ATOMIC | m::AI_FENCE | m::AI_SYS | m::AI_VASTART | m::AI_CANARY_ST | m::AI_CANARY_CHK | m::AI_DIT_ON | m::AI_DIT_OFF | m::AI_MASKED_MEM => {
                ri.fl |= gra::RAF_VOLATILE;
                ri.clob |= bit(a::IP0) | bit(a::IP1);
            },
            _ => {},
        }
        ra.insts.push(ri);
    }

    // Export jump-table extra successors so `greedy_ra` liveness sees all switch targets.
    if mf.jtbls.len() != 0 {
        ra.extra_succ_off.reserve(nb);
        ra.extra_succ_len.reserve(nb);
        let mut seen = Vector::<bool>::new();
        seen.resize_default(nb);
        for bi in 0..nb {
            let off = ra.extra_succs.len() as u32;
            let bk = mf.blocks[bi];
            if bk.hi > bk.lo {
                let last = mf.insts[bk.hi as usize - 1];
                if last.op == m::AI_JTBL && last.imm_idx as usize < mf.jtbls.len() {
                    let jt = mf.jtbls[last.imm_idx as usize];
                    let tlo = jt.tgt_off as usize;
                    let thi = tlo + jt.tgt_len as usize;
                    for k in tlo..thi {
                        let tg = mf.jt_targets[k];
                        if tg != m::NONE_BLK && tg as usize < nb && !seen[tg as usize] {
                            seen[tg as usize] = true;
                            ra.extra_succs.push(tg);
                        }
                    }
                    if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nb && !seen[jt.def_blk as usize] {
                        seen[jt.def_blk as usize] = true;
                        ra.extra_succs.push(jt.def_blk);
                    }
                    for k in off as usize..ra.extra_succs.len() {
                        seen[ra.extra_succs[k] as usize] = false;
                    }
                }
            }
            let len = ra.extra_succs.len() as u32 - off;
            ra.extra_succ_off.push(off);
            ra.extra_succ_len.push(len);
        }
    }
}
