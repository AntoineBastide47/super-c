// x86-64 pre-RA virtual-register optimizations, shrink-wrap split, and RaFunc extraction.
import lir::ir as *;
import codegen::greedy_ra as gra;
import target::x64 as x;
import target::x64mir as m;
import target::x64mir_simd as xsimd;
import ast::ast as ast;
import target::x64mir_isel::core as *;

fn clone_warm_exit_blk(mf: &mut m::MirFn, ret_clone: &mut Vector<u32>, w: usize) u32 {
    let mut cidx = ret_clone[w];
    if cidx != m::NONE_BLK {
        return cidx;
    }
    let wbk = mf.blocks[w];
    let mut pure_exit = wbk.succ0 == m::NONE_BLK && wbk.succ1 == m::NONE_BLK && wbk.hi >= wbk.lo && wbk.hi - wbk.lo <= 14;
    let mut has_term = false;
    if pure_exit {
        for wi in wbk.lo as usize..wbk.hi as usize {
            let wins = mf.insts[wi];
            if (wins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if wins.op == m::MI_RET || wins.op == m::MI_TRAP || wins.op == m::MI_TAILCALL {
                has_term = true;
            } else if wins.op == m::MI_CALL || wins.op == m::MI_ASM || wins.op == m::MI_JTBL || wins.op == m::MI_JMP || wins.op == m::MI_JCC {
                pure_exit = false;
                break;
            }
        }
    }
    if !pure_exit || !has_term {
        return m::NONE_BLK;
    }
    let mut loc_from = Vector::<u32>::new();
    let mut loc_to = Vector::<u32>::new();
    for wi in wbk.lo as usize..wbk.hi as usize {
        let wins = mf.insts[wi];
        if (wins.fl & m::MIF_DEAD) == 0 && is_vreg(wins.dst) {
            let old_v = wins.dst;
            let mut found = false;
            for li in 0..loc_from.len() {
                if loc_from[li] == old_v {
                    found = true;
                    break;
                }
            }
            if !found {
                let ov = (old_v - m::VREG_BASE) as usize;
                let nv_r = if ov < mf.vreg_vec_sz.len() && mf.vreg_vec_sz[ov] > 0 {
                    mf.new_vec_vreg(mf.vreg_vec_sz[ov])
                } else {
                    mf.new_vreg(mf.vreg_fp[ov])
                };
                if mf.vreg_remat[ov] {
                    mf.vreg_remat[(nv_r - m::VREG_BASE) as usize] = true;
                }
                loc_from.push(old_v);
                loc_to.push(nv_r);
            }
        }
    }
    let clo = mf.insts.len() as u32;
    for wi in wbk.lo as usize..wbk.hi as usize {
        let mut cins = mf.insts[wi];
        for li in 0..loc_from.len() {
            let f = loc_from[li];
            let t = loc_to[li];
            if cins.dst == f {
                cins.dst = t;
            }
            if cins.src0 == f {
                cins.src0 = t;
            }
            if cins.src1 == f {
                cins.src1 = t;
            }
            if cins.base == f {
                cins.base = t;
            }
            if cins.idx == f {
                cins.idx = t;
            }
        }
        mf.insts.push(cins);
    }
    let chi = mf.insts.len() as u32;
    cidx = mf.blocks.len() as u32;
    mf.blocks.push(
        m::MBlock {
            lo: clo,
            hi: chi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: wbk.lir_blk,
            freq: wbk.freq,
            loop_depth: 0,
            flags: wbk.flags | m::MBF_AFTER,
        },
    );
    ret_clone[w] = cidx;
    return cidx;
}
const fn is_licm_candidate(mf: &m::MirFn, idx: u32, ins: m::MInst) bool {
    if (ins.fl & (m::MIF_DEAD | m::MIF_WFLAGS | m::MIF_RFLAGS)) != 0 {
        return false;
    }
    if !is_vreg(ins.dst) {
        return false;
    }
    let v = (ins.dst - m::VREG_BASE) as usize;
    if mf.vreg_fp[v] || mf.vreg_def[v] != idx {
        return false;
    }
    if ins.op == m::MI_SYMADDR {
        return ins.sub == 0 || ins.sub == 3;
    }
    if ins.op == m::MI_LEA && ins.idx == m::NO_REG && (ins.base == m::MEM_RSP || ins.base == m::MEM_FB) {
        return true;
    }
    if ins.op == m::MI_MOVI {
        let val = mf.imm_pool[ins.imm_idx as usize];
        return val < -2147483648 || val > 2147483647;
    }
    return false;
}

// Hoist loop-invariant pure MIR definitions (constants, address LEAs, and
// invariant arithmetic) out of single-entry natural loops into their preheader
// before register allocation, bounding hoisted pressure to avoid new spills.
@noinline
fn pre_ra_licm(mf: &mut m::MirFn) {
    let nb = mf.blocks.len();
    if nb < 2 || mf.nvregs == 0 {
        return;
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
            if last.op == m::MI_JTBL && last.imm_idx as usize < mf.jtbls.len() {
                let jt = mf.jtbls[last.imm_idx as usize];
                if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nb && seen_s[jt.def_blk as usize] != sgen {
                    seen_s[jt.def_blk as usize] = sgen;
                    succs.push(jt.def_blk);
                    pred_cnt[jt.def_blk as usize] += 1;
                }
                let tlo = jt.tgt_lo as usize;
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
    let mut seen_gp = Vector::<u32>::new();
    fill(&mut seen_gp, mf.nvregs as usize, 0);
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
            if lop == m::MI_JCC || lop == m::MI_JTBL || lop == m::MI_RET || lop == m::MI_TAILCALL || lop == m::MI_TRAP {
                continue;
            }
        }
        gen += 1;
        let mut live_gp: u32 = 0;
        for b in 0..nb {
            if !in_loop[b] {
                continue;
            }
            let bk = mf.blocks[b];
            for idx in bk.lo..bk.hi {
                let ins = mf.insts[idx as usize];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                let ops: [u32; 5] = [ins.dst, ins.src0, ins.src1, ins.base, ins.idx];
                for oi in 0..5 {
                    let r = ops[oi];
                    if is_vreg(r) {
                        let v = (r - m::VREG_BASE) as usize;
                        if !mf.vreg_fp[v] && seen_gp[v] != gen {
                            seen_gp[v] = gen;
                            live_gp += 1;
                        }
                    }
                }
            }
        }
        let mut sym_hoisted: u32 = 0;
        for b in 0..nb {
            if !in_loop[b] || live_gp >= LICM_MAX_GP_LIVE && sym_hoisted >= 4 {
                continue;
            }
            let bk = mf.blocks[b];
            for idx in bk.lo..bk.hi {
                if live_gp >= LICM_MAX_GP_LIVE && sym_hoisted >= 4 {
                    break;
                }
                if moved[idx as usize] {
                    continue;
                }
                let ins = mf.insts[idx as usize];
                if !is_licm_candidate(mf, idx, ins) {
                    continue;
                }
                if live_gp < LICM_MAX_GP_LIVE {
                    moved[idx as usize] = true;
                    hoist_blk.push(pre);
                    hoist_inst.push(ins);
                    live_gp += 1;
                } else if ins.op == m::MI_SYMADDR && mf.vreg_remat[(ins.dst - m::VREG_BASE) as usize] && sym_hoisted < 4 {
                    moved[idx as usize] = true;
                    hoist_blk.push(pre);
                    hoist_inst.push(ins);
                    sym_hoisted += 1;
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
        let body_hi = if bk.hi > bk.lo && mf.insts[(bk.hi - 1) as usize].op == m::MI_JMP {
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

const fn inst_is_sched_pure(ins: m::MInst) bool {
    if (ins.fl & (m::MIF_DEAD | m::MIF_VOLATILE | m::MIF_RFLAGS)) != 0 {
        return false;
    }
    if is_phys(ins.dst) || is_phys(ins.src0) || is_phys(ins.src1) || is_phys(ins.base) || is_phys(ins.idx) {
        return false;
    }
    return switch ins.op {
        m::MI_COPY | m::MI_MOVI | m::MI_MOVSX | m::MI_MOVZX | m::MI_LEA | m::MI_SYMADDR | m::MI_ALU_RR | m::MI_ALU_RI | m::MI_UNARY | m::MI_SHIFT_RI | m::MI_IMUL_RR | m::MI_IMUL_RRI | m::MI_BIT | m::MI_SHX | m::MI_FP_MOVI | m::MI_FP_ALU_RR | m::MI_FP_CVT => true,
        _ => false,
    };
}

const fn inst_reads_vreg(ins: m::MInst, v: u32) bool {
    return ins.src0 == v || ins.src1 == v || ins.base == v || ins.idx == v;
}

fn pre_ra_schedule(mf: &mut m::MirFn) {
    let nb = mf.blocks.len();
    let nv = mf.nvregs as usize;
    if nb == 0 || nv <= 12 {
        return;
    }
    let mut has_win = false;
    for b in 0..nb {
        let bk = mf.blocks[b];
        let mut run: u32 = 0;
        for pos in bk.lo..bk.hi {
            if inst_is_sched_pure(mf.insts[pos as usize]) {
                run += 1;
                if run >= 2 {
                    has_win = true;
                    break;
                }
            } else {
                run = 0;
            }
        }
        if has_win {
            break;
        }
    }
    if !has_win {
        return;
    }
    pre_ra_schedule_body(mf);
}

// Intra-block pre-RA instruction scheduler that sinks single-block definitions
// closer to their first use and reduces overlapping live ranges across calls
// and flag-setting regions while preserving memory/EFLAGS/volatile barriers.
@noinline
fn pre_ra_schedule_body(mf: &mut m::MirFn) {
    let nb = mf.blocks.len();
    let nv = mf.nvregs as usize;
    let mut v_blk = Vector::<u32>::new();
    let mut v_last = Vector::<u32>::new();
    fill(&mut v_blk, nv, m::NONE_BLK);
    fill(&mut v_last, nv, 0);
    for b in 0..nb {
        let bk = mf.blocks[b];
        for idx in bk.lo..bk.hi {
            let ins = mf.insts[idx as usize];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            let ops: [u32; 5] = [ins.dst, ins.src0, ins.src1, ins.base, ins.idx];
            for oi in 0..5 {
                let r = ops[oi];
                if !is_vreg(r) {
                    continue;
                }
                let vi = (r - m::VREG_BASE) as usize;
                if v_blk[vi] == m::NONE_BLK {
                    v_blk[vi] = b as u32;
                } else if v_blk[vi] != b as u32 {
                    v_blk[vi] = NONE - 1;
                }
                if oi != 0 {
                    v_last[vi] = idx;
                }
            }
        }
    }
    let mut changed = false;
    let mut deps: [u64; 64] = [0; 64];
    let mut in_deg: [u8; 64] = [0; 64];
    let mut done: [bool; 64] = [false; 64];
    let mut win_buf: [m::MInst; 64] = [m::minit(m::MI_NOP, 0); 64];
    let mut rem_uses = Vector::<u32>::new();
    fill(&mut rem_uses, nv, 0);
    let mut touched = Vector::<u32>::new();
    for b in 0..nb {
        let bk = mf.blocks[b];
        let mut pos = bk.lo;
        while pos < bk.hi {
            if !inst_is_sched_pure(mf.insts[pos as usize]) {
                pos += 1;
                continue;
            }
            let w_lo = pos;
            let mut w_hi = pos;
            while w_hi < bk.hi && (w_hi - w_lo) as usize < SCHED_WIN_CAP && inst_is_sched_pure(mf.insts[w_hi as usize]) {
                w_hi += 1;
            }
            let mut eff_hi = w_hi;
            let mut flags_live = false;
            let mut fq = w_hi;
            while fq < bk.hi {
                let fi = mf.insts[fq as usize];
                if (fi.fl & m::MIF_DEAD) != 0 {
                    fq += 1;
                    continue;
                }
                if (fi.fl & m::MIF_RFLAGS) != 0 || fi.op == m::MI_ASM || fi.op == m::MI_JCC || fi.op == m::MI_SETCC || fi.op == m::MI_CMOV_RR || fi.op == m::MI_CMOV_RM {
                    flags_live = true;
                    break;
                }
                if (fi.fl & m::MIF_WFLAGS) != 0 || fi.op == m::MI_CMP_RR || fi.op == m::MI_CMP_RI || fi.op == m::MI_CMP_RM || fi.op == m::MI_TEST_RR || fi.op == m::MI_TEST_RI || fi.op == m::MI_TEST_RM || fi.op == m::MI_CALL || fi.op == m::MI_TAILCALL || fi.op == m::MI_RET || fi.op == m::MI_TRAP || fi.op == m::MI_JMP || fi.op == m::MI_JTBL {
                    break;
                }
                fq += 1;
            }
            if !flags_live && fq == bk.hi && (bk.flags & m::MBF_FLAGS_OUT) != 0 {
                flags_live = true;
            }
            if flags_live {
                let mut k = w_hi;
                while k > w_lo {
                    k -= 1;
                    if (mf.insts[k as usize].fl & m::MIF_WFLAGS) != 0 {
                        eff_hi = k;
                        break;
                    }
                }
            }
            let wn = (eff_hi - w_lo) as usize;
            if wn > 1 {
                for i in 0..wn {
                    deps[i] = 0;
                    in_deg[i] = 0;
                    done[i] = false;
                    win_buf[i] = mf.insts[w_lo as usize + i];
                }
                for i in 0..wn {
                    let ai = win_buf[i];
                    for j in i + 1..wn {
                        let aj = win_buf[j];
                        let raw = is_vreg(ai.dst) && inst_reads_vreg(aj, ai.dst);
                        let war = is_vreg(aj.dst) && inst_reads_vreg(ai, aj.dst);
                        let waw = is_vreg(ai.dst) && ai.dst == aj.dst;
                        if raw || war || waw {
                            deps[j] |= 1u64 << i as u64;
                            in_deg[j] += 1;
                        }
                    }
                }
                touched.truncate(0);
                for i in 0..wn {
                    let ins = win_buf[i];
                    let rds: [u32; 4] = [ins.src0, ins.src1, ins.base, ins.idx];
                    for ri in 0..4 {
                        let r = rds[ri];
                        if !is_vreg(r) {
                            continue;
                        }
                        let vi = (r - m::VREG_BASE) as usize;
                        if v_blk[vi] == b as u32 && v_last[vi] < eff_hi {
                            if rem_uses[vi] == 0 {
                                touched.push(vi as u32);
                            }
                            rem_uses[vi] += 1;
                        }
                    }
                }
                let mut reordered = false;
                for step in 0..wn {
                    let mut best: usize = wn;
                    let mut best_score: i32 = -1000000;
                    for i in 0..wn {
                        if done[i] || in_deg[i] != 0 {
                            continue;
                        }
                        let ins = win_buf[i];
                        let rds: [u32; 4] = [ins.src0, ins.src1, ins.base, ins.idx];
                        let mut deaths: i32 = 0;
                        for ri in 0..4 {
                            let r = rds[ri];
                            if !is_vreg(r) {
                                continue;
                            }
                            let mut dup = false;
                            for prev in 0..ri {
                                if rds[prev] == r {
                                    dup = true;
                                    break;
                                }
                            }
                            if dup {
                                continue;
                            }
                            let vi = (r - m::VREG_BASE) as usize;
                            if v_blk[vi] == b as u32 && v_last[vi] < eff_hi {
                                let mut cnt_here: u32 = 0;
                                for c in ri..4 {
                                    if rds[c] == r {
                                        cnt_here += 1;
                                    }
                                }
                                if rem_uses[vi] == cnt_here {
                                    deaths += 1;
                                }
                            }
                        }
                        let defs: i32 = ast::pick(is_vreg(ins.dst), 1, 0);
                        let score = deaths - defs;
                        if best == wn || score > best_score {
                            best = i;
                            best_score = score;
                        }
                    }
                    if best != step {
                        reordered = true;
                    }
                    done[best] = true;
                    mf.insts[w_lo as usize + step] = win_buf[best];
                    let ins = win_buf[best];
                    let rds: [u32; 4] = [ins.src0, ins.src1, ins.base, ins.idx];
                    for ri in 0..4 {
                        let r = rds[ri];
                        if is_vreg(r) {
                            let vi = (r - m::VREG_BASE) as usize;
                            if rem_uses[vi] > 0 {
                                rem_uses[vi] -= 1;
                            }
                        }
                    }
                    let mask = 1u64 << best as u64;
                    for j in 0..wn {
                        if !done[j] && (deps[j] & mask) != 0 {
                            in_deg[j] -= 1;
                        }
                    }
                }
                for ti in 0..touched.len() {
                    rem_uses[touched[ti] as usize] = 0;
                }
                if reordered {
                    changed = true;
                }
            }
            pos = w_hi;
        }
    }
    if changed {
        rebuild_vreg_defs(mf);
    }
}

const fn pre_ra_flags_dead(mf: &m::MirFn, idx: usize, hi: usize) bool {
    for j in idx + 1..hi {
        let u = mf.insts[j];
        if (u.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        if u.op == m::MI_JCC || u.op == m::MI_SETCC || u.op == m::MI_CMOV_RR || u.op == m::MI_CMOV_RM || (u.fl & m::MIF_RFLAGS) != 0 || (u.op == m::MI_ALU_RR || u.op == m::MI_ALU_RI || u.op == m::MI_ALU_RM) && (u.sub == x::ADC as u8 || u.sub == x::SBB as u8) {
            return false;
        }
        if (u.fl & m::MIF_WFLAGS) != 0 || u.op == m::MI_CALL || u.op == m::MI_TAILCALL || u.op == m::MI_RET || u.op == m::MI_TRAP || u.op == m::MI_JMP || u.op == m::MI_JTBL {
            return true;
        }
    }
    return true;
}

fn pre_ra_cse(mf: &mut m::MirFn) bool {
    let nv = mf.nvregs as usize;
    let mut def_cnt = Vector::<u32>::new();
    fill(&mut def_cnt, nv, 0);
    for i in 0..mf.insts.len() {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        if is_vreg(ins.dst) {
            let v = (ins.dst - m::VREG_BASE) as usize;
            if v < nv {
                def_cnt[v] += 1;
            }
        }
    }
    let mut keys = Vector::<u64>::new();
    let mut vals = Vector::<u32>::new();
    let mut k_op = Vector::<u8>::new();
    let mut k_sub = Vector::<u8>::new();
    let mut k_sz = Vector::<u8>::new();
    let mut k_a = Vector::<u32>::new();
    let mut k_b = Vector::<u32>::new();
    let mut k_imm = Vector::<i64>::new();
    let mut k_dst = Vector::<u32>::new();
    let mut changed = false;
    for bi in 0..mf.blocks.len() {
        keys.truncate(0);
        vals.truncate(0);
        k_op.truncate(0);
        k_sub.truncate(0);
        k_sz.truncate(0);
        k_a.truncate(0);
        k_b.truncate(0);
        k_imm.truncate(0);
        k_dst.truncate(0);
        let lo = mf.blocks[bi].lo as usize;
        let hi = mf.blocks[bi].hi as usize;
        for i in lo..hi {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::MI_SYMADDR && ins.sub == 0 && is_vreg(ins.dst) && ins.disp as usize < mf.syms.len() {
                let ms = mf.syms[ins.disp as usize];
                let key = ms.lir_sym as u64 << 33 | (ms.addend as u32) as u64 << 1 | ms.is_got as u64;
                let mut found: u32 = m::NO_REG;
                for q in 0..keys.len() {
                    if keys[q] == key {
                        found = vals[q];
                        break;
                    }
                }
                if found != m::NO_REG {
                    let mut cp = m::minit(m::MI_COPY, 8);
                    cp.dst = ins.dst;
                    cp.src0 = found;
                    mf.insts[i] = cp;
                    let v = (ins.dst - m::VREG_BASE) as usize;
                    if v < mf.vreg_remat.len() {
                        mf.vreg_remat[v] = false;
                    }
                    changed = true;
                } else {
                    keys.push(key);
                    vals.push(ins.dst);
                }
                continue;
            }
            if !is_vreg(ins.dst) || (ins.fl & m::MIF_NO_COALESCE) != 0 {
                continue;
            }
            let dv = (ins.dst - m::VREG_BASE) as usize;
            if dv >= nv || def_cnt[dv] != 1 {
                continue;
            }
            let mut elig = false;
            let mut oa: u32 = 0;
            let mut ob: u32 = 0;
            let mut osub: u8 = ins.sub;
            let mut osz: u8 = ins.sz;
            let mut oimm: i64 = ins.disp;
            if ins.op == m::MI_LEA && ins.base != m::MEM_RIP {
                let ok_b = ins.base == m::MEM_FB || is_vreg(ins.base) && (ins.base - m::VREG_BASE) as usize < nv && def_cnt[(ins.base - m::VREG_BASE) as usize] == 1;
                let ok_x = ins.idx == m::NO_REG || is_vreg(ins.idx) && (ins.idx - m::VREG_BASE) as usize < nv && def_cnt[(ins.idx - m::VREG_BASE) as usize] == 1;
                if ok_b && ok_x {
                    elig = true;
                    oa = ins.base;
                    ob = ins.idx;
                    osub = ins.scale;
                    osz = 8;
                }
            } else if ins.op == m::MI_MOVZX || ins.op == m::MI_MOVSX {
                if is_vreg(ins.src0) && (ins.src0 - m::VREG_BASE) as usize < nv && def_cnt[(ins.src0 - m::VREG_BASE) as usize] == 1 {
                    elig = true;
                    oa = ins.src0;
                    oimm = 0;
                }
            } else if ins.op == m::MI_SHIFT_RI || ins.op == m::MI_ALU_RI {
                let reads_fl = (ins.fl & m::MIF_RFLAGS) != 0 || ins.op == m::MI_ALU_RI && (ins.sub == x::ADC as u8 || ins.sub == x::SBB as u8);
                if !reads_fl && is_vreg(ins.src0) && (ins.src0 - m::VREG_BASE) as usize < nv && def_cnt[(ins.src0 - m::VREG_BASE) as usize] == 1 {
                    elig = true;
                    oa = ins.src0;
                    if ins.op == m::MI_ALU_RI && ins.imm_idx as usize < mf.imm_pool.len() {
                        oimm = mf.imm_pool[ins.imm_idx as usize];
                    }
                }
            }
            if !elig {
                continue;
            }
            let mut found: u32 = m::NO_REG;
            for q in 0..k_op.len() {
                if k_op[q] == ins.op && k_sub[q] == osub && k_sz[q] == osz && k_a[q] == oa && k_b[q] == ob && k_imm[q] == oimm {
                    found = k_dst[q];
                    break;
                }
            }
            if found != m::NO_REG {
                let need_fl = (ins.fl & m::MIF_WFLAGS) != 0 && !pre_ra_flags_dead(mf, i, hi);
                if !need_fl {
                    let mut cp = m::minit(m::MI_COPY, osz);
                    cp.dst = ins.dst;
                    cp.src0 = found;
                    mf.insts[i] = cp;
                    if dv < mf.vreg_remat.len() {
                        mf.vreg_remat[dv] = false;
                    }
                    changed = true;
                }
            } else if k_op.len() < 64 {
                k_op.push(ins.op);
                k_sub.push(osub);
                k_sz.push(osz);
                k_a.push(oa);
                k_b.push(ob);
                k_imm.push(oimm);
                k_dst.push(ins.dst);
            }
        }
    }
    if changed {
        rebuild_vreg_defs(mf);
    }
    return changed;
}

fn pre_ra_dce(mf: &mut m::MirFn) {
    let nv = mf.nvregs as usize;
    if nv == 0 {
        return;
    }
    let mut uses = Vector::<u32>::new();
    uses.resize_default(nv);
    let mut any_changed = false;
    for _pass in 0..4 {
        for v in 0..nv {
            uses[v] = 0;
        }
        for i in 0..mf.insts.len() {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if is_vreg(ins.src0) {
                uses[(ins.src0 - m::VREG_BASE) as usize] += 1;
            }
            if is_vreg(ins.src1) {
                uses[(ins.src1 - m::VREG_BASE) as usize] += 1;
            }
            if is_vreg(ins.base) {
                uses[(ins.base - m::VREG_BASE) as usize] += 1;
            }
            if is_vreg(ins.idx) {
                uses[(ins.idx - m::VREG_BASE) as usize] += 1;
            }
        }
        let mut killed = false;
        for bi in 0..mf.blocks.len() {
            let lo = mf.blocks[bi].lo as usize;
            let hi = mf.blocks[bi].hi as usize;
            let mut flive = false;
            let mut i = hi;
            while i > lo {
                i -= 1;
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                let is_pure = (ins.fl & m::MIF_VOLATILE) == 0 && is_vreg(ins.dst) && (switch ins.op {
                    m::MI_MOVI | m::MI_FP_MOVI | m::MI_SYMADDR | m::MI_LEA | m::MI_COPY | m::MI_MOVSX | m::MI_MOVZX | m::MI_ALU_RR | m::MI_ALU_RI | m::MI_UNARY | m::MI_SHIFT_RI | m::MI_IMUL_RR | m::MI_IMUL_RRI | m::MI_BIT | m::MI_SHX | m::MI_FP_ALU_RR | m::MI_FP_CVT => true,
                    _ => false,
                });
                let writes_f = (ins.fl & m::MIF_WFLAGS) != 0;
                if is_pure && uses[(ins.dst - m::VREG_BASE) as usize] == 0 && (!writes_f || !flive) {
                    mf.insts.index_mut(i).fl |= m::MIF_DEAD;
                    killed = true;
                    any_changed = true;
                    continue;
                }
                if writes_f {
                    flive = false;
                }
                if (ins.fl & m::MIF_RFLAGS) != 0 || ins.op == m::MI_JCC || ins.op == m::MI_CMOV_RR || ins.op == m::MI_CMOV_RM || ins.op == m::MI_SETCC {
                    flive = true;
                }
            }
        }
        if !killed {
            break;
        }
    }
    if any_changed {
        rebuild_vreg_defs(mf);
    }
}

fn pre_ra_two_addr(mf: &mut m::MirFn) {
    let mut need = false;
    for i in 0..mf.insts.len() {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 || (ins.fl & m::MIF_TIED) == 0 || !is_vreg(ins.dst) || ins.dst == ins.src0 {
            continue;
        }
        let non_comm_multi = ins.op == m::MI_SHIFT_CL || ins.op == m::MI_ALU_RM || ins.op == m::MI_CMOV_RR || ins.op == m::MI_CMOV_RM || ins.op == m::MI_IMUL_RM || ins.op == m::MI_FP_ALU_RM || ins.op == m::MI_ATOMIC || ins.op == m::MI_ALU_RR && (ins.sub == x::SUB as u8 || ins.sub == x::SBB as u8) || ins.op == m::MI_FP_ALU_RR && (ins.sub == m::FP_SUB || ins.sub == m::FP_DIV || ins.sub == m::FP_ANDNPS);
        if non_comm_multi {
            need = true;
            break;
        }
    }
    if !need {
        return;
    }
    let mut out = Vector::<m::MInst>::with_capacity(mf.insts.len() + 32);
    for b in 0..mf.blocks.len() {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        let new_lo = out.len() as u32;
        for i in lo..hi {
            let mut ins = mf.insts[i];
            let non_comm_multi = (ins.fl & m::MIF_DEAD) == 0 && (ins.fl & m::MIF_TIED) != 0 && is_vreg(ins.dst) && ins.dst != ins.src0 && (ins.op == m::MI_SHIFT_CL || ins.op == m::MI_ALU_RM || ins.op == m::MI_CMOV_RR || ins.op == m::MI_CMOV_RM || ins.op == m::MI_IMUL_RM || ins.op == m::MI_FP_ALU_RM || ins.op == m::MI_ATOMIC || ins.op == m::MI_ALU_RR && (ins.sub == x::SUB as u8 || ins.sub == x::SBB as u8) || ins.op == m::MI_FP_ALU_RR && (ins.sub == m::FP_SUB || ins.sub == m::FP_DIV || ins.sub == m::FP_ANDNPS));
            if non_comm_multi {
                let mut cp = m::minit(
                    m::MI_COPY,
                    if (ins.fl & m::MIF_FP) != 0 {
                        ins.sz
                    } else {
                        8u8
                    },
                );
                cp.dst = ins.dst;
                cp.src0 = ins.src0;
                cp.fl = ins.fl & m::MIF_FP;
                cp.line_idx = ins.line_idx;
                out.push(cp);
                ins.src0 = ins.dst;
            }
            out.push(ins);
        }
        mf.blocks.index_mut(b).lo = new_lo;
        mf.blocks.index_mut(b).hi = out.len() as u32;
    }
    mf.insts = out;
    rebuild_vreg_defs(mf);
}

// Sink single-def rematerializable instructions (`MI_IMM`, `MI_LEA`, `MI_FIMM`,
// `MI_SYMADDR`) from dominating cold/entry blocks directly into their sole
// non-loop consuming block so greedy RA does not keep them live across calls.
@noinline
fn pre_ra_sink_remat(mf: &mut m::MirFn) {
    let nv = mf.nvregs as usize;
    let nb = mf.blocks.len();
    if nv == 0 || nb <= 1 {
        return;
    }
    let mut def_cnt = Vector::<u32>::new();
    let mut def_inst = Vector::<u32>::new();
    let mut def_blk = Vector::<u32>::new();
    let mut use_cnt = Vector::<u32>::new();
    let mut use_blk = Vector::<u32>::new();
    let mut has_loop_use = Vector::<bool>::new();
    let mut has_entry_use = Vector::<bool>::new();
    fill(&mut def_cnt, nv, 0);
    fill(&mut def_inst, nv, m::NO_REG);
    fill(&mut def_blk, nv, m::NONE_BLK);
    fill(&mut use_cnt, nv, 0);
    fill(&mut use_blk, nv, m::NONE_BLK);
    fill(&mut has_loop_use, nv, false);
    fill(&mut has_entry_use, nv, false);

    let multi_blk: u32 = 0xFFFFFFFEu32;
    for b in 0..nb {
        let bk = mf.blocks[b];
        let in_loop = bk.loop_depth > 0;
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if is_vreg(ins.dst) {
                let v = (ins.dst - m::VREG_BASE) as usize;
                def_cnt[v] += 1;
                def_inst[v] = i as u32;
                def_blk[v] = b as u32;
            }
            let rds: [u32; 4] = [ins.src0, ins.src1, ins.base, ins.idx];
            for k in 0..4 {
                if is_vreg(rds[k]) {
                    let v = (rds[k] - m::VREG_BASE) as usize;
                    use_cnt[v] += 1;
                    if use_blk[v] == m::NONE_BLK {
                        use_blk[v] = b as u32;
                    } else if use_blk[v] != b as u32 {
                        use_blk[v] = multi_blk;
                    }
                    if in_loop {
                        has_loop_use[v] = true;
                    }
                    if b == 0 {
                        has_entry_use[v] = true;
                    }
                }
            }
        }
    }

    let mut sink_kind = Vector::<u8>::new();
    fill(&mut sink_kind, nv, 0);
    let mut any = false;
    for v in 0..nv {
        if def_cnt[v] != 1 || use_cnt[v] == 0 {
            continue;
        }
        let ins = mf.insts[def_inst[v] as usize];
        let db = def_blk[v] as usize;
        if mf.vreg_remat[v] {
            let is_pure_remat = ins.op == m::MI_MOVI || ins.op == m::MI_FP_MOVI || ins.op == m::MI_SYMADDR && (ins.sub == 0 || ins.sub == 3) || (ins.op == m::MI_LEA || ins.op == m::MI_LOAD || ins.op == m::MI_FP_LOAD) && ins.idx == m::NO_REG && (ins.base == m::MEM_FB || ins.op == m::MI_LEA && (ins.base == m::MEM_RSP || ins.base == m::MEM_RIP));
            if !is_pure_remat {
                continue;
            }
            if use_blk[v] < nb as u32 && use_blk[v] != def_blk[v] && mf.blocks[use_blk[v] as usize].loop_depth <= mf.blocks[db].loop_depth {
                sink_kind[v] = 1;
                any = true;
            } else if db == 0 && !has_entry_use[v] && !has_loop_use[v] && use_blk[v] == multi_blk && use_cnt[v] <= 12 {
                sink_kind[v] = 2;
                any = true;
            }
        } else if ins.op == m::MI_LEA && ins.idx == m::NO_REG && is_vreg(ins.base) {
            let bv = (ins.base - m::VREG_BASE) as usize;
            if bv < nv && def_cnt[bv] == 1 && !mf.vreg_remat[bv] && mf.insts[def_inst[bv] as usize].op != m::MI_LEA {
                if use_blk[v] < nb as u32 && use_blk[v] != def_blk[v] && mf.blocks[use_blk[v] as usize].loop_depth <= mf.blocks[db].loop_depth && use_cnt[bv] >= 2 {
                    sink_kind[v] = 1;
                    any = true;
                } else if use_blk[v] == multi_blk && !has_loop_use[v] && use_cnt[v] <= 4 && def_blk[bv] == 0 && use_cnt[bv] >= 4 {
                    sink_kind[v] = 2;
                    any = true;
                }
            }
        } else if (ins.op == m::MI_MOVZX || ins.op == m::MI_MOVSX) && is_vreg(ins.src0) {
            let sv = (ins.src0 - m::VREG_BASE) as usize;
            if sv < nv && def_cnt[sv] == 1 && !mf.vreg_remat[sv] && use_cnt[sv] >= 2 {
                let sdef = mf.insts[def_inst[sv] as usize];
                if sdef.op != m::MI_LEA && sdef.op != m::MI_MOVZX && sdef.op != m::MI_MOVSX && sdef.op != m::MI_SHIFT_RI {
                    if use_blk[v] < nb as u32 && use_blk[v] != def_blk[v] && mf.blocks[use_blk[v] as usize].loop_depth <= mf.blocks[db].loop_depth {
                        sink_kind[v] = 1;
                        any = true;
                    }
                }
            }
        } else if ins.op == m::MI_SHIFT_RI && is_vreg(ins.src0) && use_blk[v] < nb as u32 && use_blk[v] != def_blk[v] && mf.blocks[use_blk[v] as usize].loop_depth <= mf.blocks[db].loop_depth {
            let sv = (ins.src0 - m::VREG_BASE) as usize;
            if sv < nv && def_cnt[sv] == 1 && !mf.vreg_remat[sv] && use_cnt[sv] >= 2 {
                let sdef = mf.insts[def_inst[sv] as usize];
                if sdef.op != m::MI_LEA && sdef.op != m::MI_MOVZX && sdef.op != m::MI_MOVSX && sdef.op != m::MI_SHIFT_RI {
                    let mut flags_used = false;
                    let dhi = mf.blocks[db].hi as usize;
                    for j in def_inst[v] as usize + 1..dhi {
                        let u = mf.insts[j];
                        if (u.fl & m::MIF_DEAD) != 0 {
                            continue;
                        }
                        if u.op == m::MI_JCC || u.op == m::MI_CMOV_RR || u.op == m::MI_CMOV_RM || u.op == m::MI_SETCC || (u.op == m::MI_ALU_RR || u.op == m::MI_ALU_RI || u.op == m::MI_ALU_RM) && (u.sub == x::ADC as u8 || u.sub == x::SBB as u8) {
                            flags_used = true;
                            break;
                        }
                        if (u.fl & m::MIF_WFLAGS) != 0 || u.op == m::MI_CMP_RR || u.op == m::MI_CMP_RI || u.op == m::MI_CMP_RM || u.op == m::MI_TEST_RR || u.op == m::MI_TEST_RI || u.op == m::MI_TEST_RM || u.op == m::MI_CALL || u.op == m::MI_TAILCALL {
                            break;
                        }
                    }
                    if !flags_used {
                        sink_kind[v] = 3;
                        any = true;
                    }
                }
            }
        }
    }
    if !any {
        return;
    }

    let mut top_head = Vector::<u32>::new();
    let mut top_next = Vector::<u32>::new();
    let mut has_top = false;
    for v in 0..nv {
        if sink_kind[v] == 3 {
            has_top = true;
            break;
        }
    }
    if has_top {
        fill(&mut top_head, nb, m::NO_REG);
        fill(&mut top_next, nv, m::NO_REG);
        let mut v = nv;
        while v > 0 {
            v -= 1;
            if sink_kind[v] == 3 {
                let ub = use_blk[v] as usize;
                top_next[v] = top_head[ub];
                top_head[ub] = v as u32;
            }
        }
    }

    let mut emitted_move = Vector::<bool>::new();
    fill(&mut emitted_move, nv, false);
    let mut blk_cache_orig = Vector::<u32>::new();
    let mut blk_cache_new = Vector::<u32>::new();
    let mut out = Vector::<m::MInst>::with_capacity(mf.insts.len() + 32);

    for b in 0..nb {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        let new_lo = out.len() as u32;
        if has_top {
            let mut tv = top_head[b];
            while tv != m::NO_REG {
                let mut mv = mf.insts[def_inst[tv as usize] as usize];
                if lo < hi {
                    mv.line_idx = mf.insts[lo].line_idx;
                }
                out.push(mv);
                emitted_move[tv as usize] = true;
                tv = top_next[tv as usize];
            }
        }
        blk_cache_orig.truncate(0);
        blk_cache_new.truncate(0);
        for i in lo..hi {
            let mut ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if is_vreg(ins.dst) {
                let dv = (ins.dst - m::VREG_BASE) as usize;
                if dv < nv && sink_kind[dv] != 0 && def_inst[dv] == i as u32 {
                    continue;
                }
            }
            for slot in 0..4 {
                let r = switch slot {
                    0 => ins.src0,
                    1 => ins.src1,
                    2 => ins.base,
                    _ => ins.idx,
                };
                if !is_vreg(r) {
                    continue;
                }
                let v = (r - m::VREG_BASE) as usize;
                if v >= nv || sink_kind[v] == 0 || sink_kind[v] == 3 {
                    continue;
                }
                if sink_kind[v] == 1 {
                    if !emitted_move[v] {
                        emitted_move[v] = true;
                        let mut mv = mf.insts[def_inst[v] as usize];
                        mv.line_idx = ins.line_idx;
                        out.push(mv);
                    }
                } else {
                    let mut nv_reg = m::NO_REG;
                    for c in 0..blk_cache_orig.len() {
                        if blk_cache_orig[c] == v as u32 {
                            nv_reg = blk_cache_new[c];
                            break;
                        }
                    }
                    if nv_reg == m::NO_REG {
                        nv_reg = mf.new_vreg(mf.vreg_fp[v]);
                        let mut cl = mf.insts[def_inst[v] as usize];
                        cl.dst = nv_reg;
                        cl.line_idx = ins.line_idx;
                        out.push(cl);
                        blk_cache_orig.push(v as u32);
                        blk_cache_new.push(nv_reg);
                    }
                    switch slot {
                        0 => {
                            ins.src0 = nv_reg;
                        },
                        1 => {
                            ins.src1 = nv_reg;
                        },
                        2 => {
                            ins.base = nv_reg;
                        },
                        _ => {
                            ins.idx = nv_reg;
                        },
                    }
                }
            }
            out.push(ins);
        }
        mf.blocks.index_mut(b).lo = new_lo;
        mf.blocks.index_mut(b).hi = out.len() as u32;
    }
    mf.insts = out;
    rebuild_vreg_defs(mf);
}

// Split virtual registers live across the shrink-wrap boundary (`MBF_AFTER`)
// so fast-path blocks before `first_after` stay in caller-saved registers
// without pushing callee-saved registers, while cold `MBF_AFTER` regions copy
// crossing values into fresh vregs free to claim CSRs.
@noinline
fn pre_ra_shrink_split(mf: &mut m::MirFn, cfg: &m::MirCfg) {
    // Phase 1: locate `first_after` and clone shared tail blocks reachable from both regions.
    let mut nb = mf.blocks.len();
    let mut nv = mf.nvregs as usize;
    if nb < 2 || nv == 0 {
        return;
    }
    let mut first_after: usize = nb;
    for b in 0..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) != 0 {
            first_after = b;
            break;
        }
    }
    if first_after == 0 || first_after >= nb {
        return;
    }
    let mut ret_clone = Vector::<u32>::new();
    fill(&mut ret_clone, first_after, m::NONE_BLK);
    let orig_nb = nb;
    let mut clone_abort = false;
    let mut has_after_to_warm = false;
    for b in first_after..orig_nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) == 0 {
            clone_abort = true;
            break;
        }
        let succs: [u32; 2] = [mf.blocks[b].succ0, mf.blocks[b].succ1];
        for si in 0..2usize {
            let tgt = succs[si];
            if tgt == m::NONE_BLK || tgt as usize >= first_after {
                continue;
            }
            let w = tgt as usize;
            let cidx = clone_warm_exit_blk(mf, &mut ret_clone, w);
            if cidx == m::NONE_BLK {
                if cfg.win {
                    clone_abort = true;
                    break;
                }
                has_after_to_warm = true;
                continue;
            }
            if si == 0 {
                mf.blocks.index_mut(b).succ0 = cidx;
            } else {
                mf.blocks.index_mut(b).succ1 = cidx;
            }
            let blo = mf.blocks[b].lo as usize;
            let bhi = mf.blocks[b].hi as usize;
            for bi in blo..bhi {
                let bins = mf.insts[bi];
                if (bins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if (bins.op == m::MI_JMP || bins.op == m::MI_JCC) && bins.disp == w as i32 {
                    mf.insts.index_mut(bi).disp = cidx as i32;
                } else if bins.op == m::MI_JTBL && bins.imm_idx as usize < mf.jtbls.len() && mf.jtbls[bins.imm_idx as usize].def_blk == w as u32 {
                    mf.jtbls.index_mut(bins.imm_idx as usize).def_blk = cidx;
                }
            }
        }
        if clone_abort {
            break;
        }
        let blo = mf.blocks[b].lo as usize;
        let bhi = mf.blocks[b].hi as usize;
        let mut bi_j = bhi;
        while bi_j > blo {
            bi_j -= 1;
            let bins = mf.insts[bi_j];
            if (bins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if bins.op == m::MI_JTBL && bins.imm_idx as usize < mf.jtbls.len() {
                let q = bins.imm_idx as usize;
                let jt_lo = mf.jtbls[q].tgt_lo as usize;
                let jt_hi = jt_lo + mf.jtbls[q].tgt_len as usize;
                let def_t = mf.jtbls[q].def_blk;
                let n_chk = jt_hi - jt_lo + 1;
                for ci in 0..n_chk {
                    let tgt = if ci == 0 {
                        def_t
                    } else {
                        mf.jt_targets[jt_lo + ci - 1]
                    };
                    if tgt == m::NONE_BLK || tgt as usize >= first_after {
                        continue;
                    }
                    let cidx = clone_warm_exit_blk(mf, &mut ret_clone, tgt as usize);
                    if cidx == m::NONE_BLK {
                        if cfg.win {
                            clone_abort = true;
                            break;
                        }
                        has_after_to_warm = true;
                        continue;
                    }
                    if ci == 0 {
                        mf.jtbls.index_mut(q).def_blk = cidx;
                    } else {
                        mf.jt_targets[jt_lo + ci - 1] = cidx;
                    }
                }
            }
            break;
        }
        if clone_abort {
            break;
        }
    }
    nv = mf.nvregs as usize;
    nb = mf.blocks.len();
    if nb != orig_nb {
        rebuild_vreg_defs(mf);
    }
    if clone_abort {
        return;
    }
    let mut is_entry = Vector::<bool>::new();
    let mut has_after_pred = Vector::<bool>::new();
    fill(&mut is_entry, nb, false);
    fill(&mut has_after_pred, nb, false);
    for b in first_after..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) == 0 {
            return;
        }
        let s0 = mf.blocks[b].succ0;
        let s1 = mf.blocks[b].succ1;
        if s0 != m::NONE_BLK {
            if s0 as usize < first_after {
                if cfg.win {
                    return;
                }
                has_after_to_warm = true;
            } else {
                has_after_pred[s0 as usize] = true;
            }
        }
        if s1 != m::NONE_BLK {
            if s1 as usize < first_after {
                if cfg.win {
                    return;
                }
                has_after_to_warm = true;
            } else {
                has_after_pred[s1 as usize] = true;
            }
        }
    }
    let mut warm_has_loop = false;
    for b in 0..first_after {
        if mf.blocks[b].loop_depth > 0 {
            warm_has_loop = true;
        }
        let s0 = mf.blocks[b].succ0;
        let s1 = mf.blocks[b].succ1;
        if s0 != m::NONE_BLK && s0 as usize >= first_after {
            is_entry[s0 as usize] = true;
        }
        if s1 != m::NONE_BLK && s1 as usize >= first_after {
            is_entry[s1 as usize] = true;
        }
    }
    let mut jtbl_blk = Vector::<u32>::new();
    let mut blk_jtbl = Vector::<u32>::new();
    fill(&mut jtbl_blk, mf.jtbls.len(), m::NONE_BLK);
    fill(&mut blk_jtbl, nb, m::NONE_BLK);
    // Phase 2: build CFG edges and find vregs defined before `first_after` and
    // used inside `MBF_AFTER` within the caller-saved register budget.
    for b in 0..nb {
        let bk = mf.blocks[b];
        let mut bi = bk.hi as usize;
        while bi > bk.lo as usize {
            bi -= 1;
            let ins = mf.insts[bi];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::MI_JTBL && ins.imm_idx as usize < mf.jtbls.len() {
                jtbl_blk[ins.imm_idx as usize] = b as u32;
                blk_jtbl[b] = ins.imm_idx;
            }
            break;
        }
    }
    for q in 0..mf.jtbls.len() {
        let jb = jtbl_blk[q];
        if jb == m::NONE_BLK {
            continue;
        }
        let jt = mf.jtbls[q];
        let in_warm = jb as usize < first_after;
        if jt.def_blk != m::NONE_BLK {
            let d = jt.def_blk as usize;
            if in_warm {
                if d >= first_after {
                    is_entry[d] = true;
                }
            } else if d < first_after {
                if cfg.win {
                    return;
                }
                has_after_to_warm = true;
            } else {
                has_after_pred[d] = true;
            }
        }
        for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
            let t = mf.jt_targets[k as usize] as usize;
            if in_warm {
                if t >= first_after {
                    is_entry[t] = true;
                }
            } else if t < first_after {
                if cfg.win {
                    return;
                }
                has_after_to_warm = true;
            } else {
                has_after_pred[t] = true;
            }
        }
    }
    let mut def_warm = Vector::<bool>::new();
    let mut def_warm_non0 = Vector::<bool>::new();
    let mut use_warm = Vector::<bool>::new();
    let mut def_after = Vector::<bool>::new();
    let mut use_after = Vector::<bool>::new();
    fill(&mut def_warm, nv, false);
    fill(&mut def_warm_non0, nv, false);
    fill(&mut use_warm, nv, false);
    fill(&mut def_after, nv, false);
    fill(&mut use_after, nv, false);
    for b in 0..nb {
        let is_a = b >= first_after;
        let bk = mf.blocks[b];
        let mut saw_jcc = false;
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::MI_JCC && (b != 0 || ins.disp >= 0 && ins.disp as usize >= first_after) {
                saw_jcc = true;
            }
            if is_vreg(ins.dst) {
                let dv = (ins.dst - m::VREG_BASE) as usize;
                if is_a {
                    def_after[dv] = true;
                } else {
                    def_warm[dv] = true;
                    if b != 0 || saw_jcc {
                        def_warm_non0[dv] = true;
                    }
                }
            }
            let rds: [u32; 4] = [ins.src0, ins.src1, ins.base, ins.idx];
            for rk in 0..4usize {
                if is_vreg(rds[rk]) {
                    let rv = (rds[rk] - m::VREG_BASE) as usize;
                    if is_a {
                        use_after[rv] = true;
                    } else {
                        use_warm[rv] = true;
                    }
                }
            }
        }
    }
    // Sink warm-defined pure `MI_SYMADDR` with zero warm uses into a unique non-loop `MBF_AFTER`
    // entry block so warm paths skip the `lea` and cold loops can hold the symbol address in a CSR.
    let mut n_entries: usize = 0;
    let mut sole_entry: usize = 0;
    for b in first_after..nb {
        if is_entry[b] {
            n_entries += 1;
            sole_entry = b;
        }
    }
    if n_entries == 1 && !has_after_pred[sole_entry] && mf.blocks[sole_entry].loop_depth == 0 {
        let mut sym_sink = Vector::<bool>::new();
        fill(&mut sym_sink, nv, false);
        let mut any_sym_sink = false;
        for v in 0..nv {
            if def_warm[v] && !def_after[v] && !use_warm[v] && use_after[v] && mf.vreg_remat[v] {
                let di = mf.vreg_def[v];
                if di != m::NO_REG && di as usize < mf.insts.len() {
                    let dins = mf.insts[di as usize];
                    if (dins.fl & m::MIF_DEAD) == 0 && dins.op == m::MI_SYMADDR && (dins.sub == 0 || dins.sub == 3) {
                        sym_sink[v] = true;
                        any_sym_sink = true;
                    }
                }
            }
        }
        if any_sym_sink {
            let mut sunk = Vector::<m::MInst>::new();
            let mut out_s = Vector::<m::MInst>::with_capacity(mf.insts.len());
            for b in 0..nb {
                let bk = mf.blocks[b];
                let new_lo = out_s.len() as u32;
                if b == sole_entry {
                    for k in 0..sunk.len() {
                        out_s.push(sunk[k]);
                    }
                }
                for i in bk.lo as usize..bk.hi as usize {
                    let ins = mf.insts[i];
                    if b < first_after && (ins.fl & m::MIF_DEAD) == 0 && is_vreg(ins.dst) {
                        let dv = (ins.dst - m::VREG_BASE) as usize;
                        if dv < nv && sym_sink[dv] {
                            sunk.push(ins);
                            def_warm[dv] = false;
                            def_after[dv] = true;
                            continue;
                        }
                    }
                    out_s.push(ins);
                }
                mf.blocks.index_mut(b).lo = new_lo;
                mf.blocks.index_mut(b).hi = out_s.len() as u32;
            }
            mf.insts = out_s;
            rebuild_vreg_defs(mf);
        }
    }
    let mut warm_has_jtbl = false;
    for q in 0..mf.jtbls.len() {
        let jb = jtbl_blk[q];
        if jb != m::NONE_BLK && jb as usize < first_after {
            warm_has_jtbl = true;
            break;
        }
    }
    let gp_cap: usize = if cfg.win {
        if nb >= 20 {
            7usize
        } else {
            5usize
        }
    } else if nb >= 20 {
        12usize
    } else {
        9usize
    };
    let fp_cap: usize = if cfg.win {
        4usize
    } else {
        12usize
    };
    let mut n_gp: usize = 0;
    let mut n_fp: usize = 0;
    let mut split_id = Vector::<u8>::new();
    fill(&mut split_id, nv, 255u8);
    let mut split_vregs = Vector::<u32>::new();
    for v in 0..nv {
        if def_warm[v] && (!def_after[v] || !has_after_to_warm && !warm_has_jtbl && !def_warm_non0[v]) && use_after[v] && !mf.vreg_remat[v] {
            if split_vregs.len() >= 32 {
                return;
            }
            split_id[v] = split_vregs.len() as u8;
            split_vregs.push(v as u32);
            if mf.vreg_fp[v] {
                n_fp += 1;
            } else {
                n_gp += 1;
            }
        }
    }
    if n_gp > gp_cap || n_fp > fp_cap {
        return;
    }
    // Compute exact CFG backward liveness and per-instruction simultaneous GP/FP live pressure
    // across `0..first_after` (seeded by exact live-in at `MBF_AFTER` successors) so disjoint warm
    // branches or cold-only `use_after` values never inflate warm pressure.
    let mut track_id = Vector::<u32>::new();
    fill(&mut track_id, nv, m::NO_REG);
    let mut track_fp = Vector::<bool>::new();
    for v in 0..nv {
        if (def_warm[v] || use_warm[v]) && !mf.vreg_remat[v] {
            track_id[v] = track_fp.len() as u32;
            track_fp.push(mf.vreg_fp[v]);
        }
    }
    let nt = track_fp.len();
    let max_warm_gp: i32 = if cfg.win {
        if warm_has_loop {
            6
        } else {
            7
        }
    } else if warm_has_loop {
        8
    } else {
        9
    };
    let max_warm_fp: i32 = if cfg.win {
        5
    } else if warm_has_loop {
        14
    } else {
        15
    };
    let gp_cal: u64 = if cfg.win {
        0x0F07u64
    } else {
        0x0FC7u64
    };
    let fp_cal: u64 = if cfg.win {
        0x003F0000u64
    } else {
        0xFFFF0000u64
    };
    if nt > 0 {
        let words = (nt + 63) / 64;
        if nb * words > 16384 {
            return;
        }
        let mut use_bv = Vector::<u64>::new();
        let mut def_bv = Vector::<u64>::new();
        let mut in_bv = Vector::<u64>::new();
        fill(&mut use_bv, nb * words, 0u64);
        fill(&mut def_bv, nb * words, 0u64);
        fill(&mut in_bv, nb * words, 0u64);
        for b in 0..nb {
            let bk = mf.blocks[b];
            let base = b * words;
            for i in bk.lo as usize..bk.hi as usize {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                let rds: [u32; 4] = [ins.src0, ins.src1, ins.base, ins.idx];
                for rk in 0..4usize {
                    if is_vreg(rds[rk]) {
                        let tid = track_id[(rds[rk] - m::VREG_BASE) as usize];
                        if tid != m::NO_REG {
                            let w = (tid / 64) as usize;
                            let mbit = 1u64 << (tid & 63) as u64;
                            if (def_bv[base + w] & mbit) == 0 {
                                use_bv[base + w] |= mbit;
                            }
                        }
                    }
                }
                if is_vreg(ins.dst) {
                    let tid = track_id[(ins.dst - m::VREG_BASE) as usize];
                    if tid != m::NO_REG {
                        let w = (tid / 64) as usize;
                        def_bv[base + w] |= 1u64 << (tid & 63) as u64;
                    }
                }
            }
            for w in 0..words {
                in_bv[base + w] = use_bv[base + w];
            }
        }
        for _iter in 0..nb + 2 {
            let mut chg = false;
            let mut b = nb;
            while b > 0 {
                b -= 1;
                let base = b * words;
                let s0 = mf.blocks[b].succ0;
                let s1 = mf.blocks[b].succ1;
                let jt_idx = blk_jtbl[b];
                for w in 0..words {
                    let mut out_w: u64 = 0;
                    if s0 != m::NONE_BLK && s0 as usize < nb {
                        out_w |= in_bv[s0 as usize * words + w];
                    }
                    if s1 != m::NONE_BLK && s1 as usize < nb {
                        out_w |= in_bv[s1 as usize * words + w];
                    }
                    if jt_idx != m::NONE_BLK {
                        let jt = mf.jtbls[jt_idx as usize];
                        if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nb {
                            out_w |= in_bv[jt.def_blk as usize * words + w];
                        }
                        for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
                            let t = mf.jt_targets[k as usize] as usize;
                            if t < nb {
                                out_w |= in_bv[t * words + w];
                            }
                        }
                    }
                    let ni_w = use_bv[base + w] | out_w & ~def_bv[base + w];
                    if ni_w != in_bv[base + w] {
                        in_bv[base + w] = ni_w;
                        chg = true;
                    }
                }
            }
            if !chg {
                break;
            }
        }
        let mut cur_bv = Vector::<u64>::new();
        fill(&mut cur_bv, words, 0u64);
        for b in 0..first_after {
            let bk = mf.blocks[b];
            let s0 = bk.succ0;
            let s1 = bk.succ1;
            let jt_idx = blk_jtbl[b];
            for w in 0..words {
                let mut out_w: u64 = 0;
                if s0 != m::NONE_BLK && s0 as usize < nb {
                    out_w |= in_bv[s0 as usize * words + w];
                }
                if s1 != m::NONE_BLK && s1 as usize < nb {
                    out_w |= in_bv[s1 as usize * words + w];
                }
                if jt_idx != m::NONE_BLK {
                    let jt = mf.jtbls[jt_idx as usize];
                    if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nb {
                        out_w |= in_bv[jt.def_blk as usize * words + w];
                    }
                    for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
                        let t = mf.jt_targets[k as usize] as usize;
                        if t < nb {
                            out_w |= in_bv[t * words + w];
                        }
                    }
                }
                cur_bv[w] = out_w;
            }
            let mut cur_gp: i32 = 0;
            let mut cur_fp: i32 = 0;
            for ti in 0..nt {
                if (cur_bv[ti / 64] >> (ti & 63) as u64 & 1u64) != 0 {
                    if track_fp[ti] {
                        cur_fp += 1;
                    } else {
                        cur_gp += 1;
                    }
                }
            }
            if cur_gp > max_warm_gp || cur_fp > max_warm_fp {
                return;
            }
            let mut i = bk.hi as usize;
            while i > bk.lo as usize {
                i -= 1;
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                let mut clob_gp: i32 = 0;
                let mut clob_fp: i32 = 0;
                let mut cm: u64 = 0;
                if ins.op == m::MI_SIMD && ins.imm_idx as usize < mf.simds.len() {
                    cm = mf.simds[ins.imm_idx as usize].clob;
                } else if ins.op == m::MI_ASM && ins.imm_idx as usize < mf.asms.len() {
                    let ma = &mf.asms[ins.imm_idx as usize];
                    cm = ma.out_mask | ma.clob_mask;
                } else if ins.op == m::MI_IDIV {
                    cm = 1u64 << x::RAX as u64 | 1u64 << x::RDX as u64;
                } else if ins.op == m::MI_FP_CVT && (ins.sub == m::CVT_F2SI || ins.sub == m::CVT_F2UI) && ins.disp != 0 {
                    cm = 1u64 << x::R11 as u64;
                }
                if cm != 0 {
                    clob_gp = (cm & gp_cal).count_ones() as i32;
                    clob_fp = (cm & fp_cal).count_ones() as i32;
                }
                let mut d_tid = m::NO_REG;
                if is_vreg(ins.dst) {
                    d_tid = track_id[(ins.dst - m::VREG_BASE) as usize];
                    if d_tid != m::NO_REG {
                        let w = (d_tid / 64) as usize;
                        let mbit = 1u64 << (d_tid & 63) as u64;
                        if (cur_bv[w] & mbit) == 0 {
                            cur_bv[w] |= mbit;
                            if track_fp[d_tid as usize] {
                                cur_fp += 1;
                            } else {
                                cur_gp += 1;
                            }
                        }
                    }
                }
                if cur_gp + clob_gp > max_warm_gp || cur_fp + clob_fp > max_warm_fp {
                    return;
                }
                let is_ec = (ins.fl & m::MIF_EARLY_CLOB) != 0;
                if !is_ec && d_tid != m::NO_REG {
                    let w = (d_tid / 64) as usize;
                    let mbit = 1u64 << (d_tid & 63) as u64;
                    if (cur_bv[w] & mbit) != 0 {
                        cur_bv[w] &= ~mbit;
                        if track_fp[d_tid as usize] {
                            cur_fp -= 1;
                        } else {
                            cur_gp -= 1;
                        }
                    }
                }
                let rds: [u32; 4] = [ins.src0, ins.src1, ins.base, ins.idx];
                for rk in 0..4usize {
                    if is_vreg(rds[rk]) {
                        let tid = track_id[(rds[rk] - m::VREG_BASE) as usize];
                        if tid != m::NO_REG {
                            let w = (tid / 64) as usize;
                            let mbit = 1u64 << (tid & 63) as u64;
                            if (cur_bv[w] & mbit) == 0 {
                                cur_bv[w] |= mbit;
                                if track_fp[tid as usize] {
                                    cur_fp += 1;
                                } else {
                                    cur_gp += 1;
                                }
                            }
                        }
                    }
                }
                if cur_gp + clob_gp > max_warm_gp || cur_fp + clob_fp > max_warm_fp {
                    return;
                }
                if is_ec && d_tid != m::NO_REG {
                    let w = (d_tid / 64) as usize;
                    let mbit = 1u64 << (d_tid & 63) as u64;
                    if (cur_bv[w] & mbit) != 0 {
                        cur_bv[w] &= ~mbit;
                        if track_fp[d_tid as usize] {
                            cur_fp -= 1;
                        } else {
                            cur_gp -= 1;
                        }
                    }
                }
            }
        }
    }
    if n_gp + n_fp == 0 {
        mf.shrink_split = true;
        return;
    }
    let mut use_m = Vector::<u32>::new();
    let mut def_all = Vector::<u32>::new();
    let mut def_pre_jcc = Vector::<u32>::new();
    let mut jcc_tgt = Vector::<u32>::new();
    let mut in_mask = Vector::<u32>::new();
    fill(&mut use_m, nb, 0u32);
    fill(&mut def_all, nb, 0u32);
    fill(&mut def_pre_jcc, nb, 0u32);
    fill(&mut jcc_tgt, nb, m::NONE_BLK);
    fill(&mut in_mask, nb, 0u32);
    // Phase 3: run liveness across `MBF_AFTER` to find minimal entry edges for
    // split copies, inserting bridge blocks where warm and cold edges merge.
    for b in first_after..nb {
        let bk = mf.blocks[b];
        let mut um: u32 = 0;
        let mut dm: u32 = 0;
        let mut dpre: u32 = 0;
        let mut jt: u32 = m::NONE_BLK;
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            let rds: [u32; 4] = [ins.src0, ins.src1, ins.base, ins.idx];
            for k in 0..4usize {
                if is_vreg(rds[k]) {
                    let sid = split_id[(rds[k] - m::VREG_BASE) as usize];
                    if sid != 255u8 && (dm & 1u32 << sid) == 0 {
                        um |= 1u32 << sid;
                    }
                }
            }
            if ins.op == m::MI_JCC && jt == m::NONE_BLK {
                jt = ins.disp as u32;
                dpre = dm;
            }
            if is_vreg(ins.dst) {
                let sid = split_id[(ins.dst - m::VREG_BASE) as usize];
                if sid != 255u8 {
                    dm |= 1u32 << sid;
                }
            }
        }
        if jt == m::NONE_BLK {
            dpre = dm;
        }
        use_m[b] = um;
        def_all[b] = dm;
        def_pre_jcc[b] = dpre;
        jcc_tgt[b] = jt;
        in_mask[b] = um;
    }
    for _iter in 0..nb + 1 {
        let mut chg = false;
        let mut b = nb;
        while b > first_after {
            b -= 1;
            let s0 = mf.blocks[b].succ0;
            let s1 = mf.blocks[b].succ1;
            let mut out_live: u32 = 0;
            if s0 != m::NONE_BLK && s0 as usize >= first_after {
                let kill = if s0 == jcc_tgt[b] {
                    def_pre_jcc[b]
                } else {
                    def_all[b]
                };
                out_live |= in_mask[s0 as usize] & ~kill;
            }
            if s1 != m::NONE_BLK && s1 as usize >= first_after {
                let kill = if s1 == jcc_tgt[b] {
                    def_pre_jcc[b]
                } else {
                    def_all[b]
                };
                out_live |= in_mask[s1 as usize] & ~kill;
            }
            if blk_jtbl[b] != m::NONE_BLK {
                let jt = mf.jtbls[blk_jtbl[b] as usize];
                let mut jt_live: u32 = 0;
                if jt.def_blk != m::NONE_BLK && jt.def_blk as usize >= first_after {
                    jt_live |= in_mask[jt.def_blk as usize];
                }
                for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
                    let t = mf.jt_targets[k as usize] as usize;
                    if t >= first_after {
                        jt_live |= in_mask[t];
                    }
                }
                out_live |= jt_live & ~def_all[b];
            }
            let ni_m = use_m[b] | out_live;
            if ni_m != in_mask[b] {
                in_mask[b] = ni_m;
                chg = true;
            }
        }
        if !chg {
            break;
        }
    }
    let mut place_mask = Vector::<u32>::new();
    fill(&mut place_mask, nb, 0u32);
    let mut n_place: usize = 0;
    let mut pre_of = Vector::<u32>::new();
    fill(&mut pre_of, nb, m::NONE_BLK);
    let mut need_pre = false;
    for b in first_after..nb {
        if is_entry[b] && in_mask[b] != 0 {
            if has_after_pred[b] {
                need_pre = true;
            } else {
                place_mask[b] = in_mask[b];
            }
            n_place += 1;
        }
    }
    if n_place == 0 {
        return;
    }
    let mut wb_jmp = Vector::<u32>::new();
    fill(&mut wb_jmp, first_after, m::NONE_BLK);
    if need_pre {
        for b in first_after..nb {
            if is_entry[b] && in_mask[b] != 0 && has_after_pred[b] {
                let p_lo = mf.insts.len() as u32;
                let mut jmp = m::minit(m::MI_JMP, 0);
                jmp.disp = b as i32;
                mf.insts.push(jmp);
                let p_hi = mf.insts.len() as u32;
                let pidx = mf.blocks.len() as u32;
                mf.blocks.push(
                    m::MBlock {
                        lo: p_lo,
                        hi: p_hi,
                        succ0: b as u32,
                        succ1: m::NONE_BLK,
                        lir_blk: mf.blocks[b].lir_blk,
                        freq: mf.blocks[b].freq,
                        loop_depth: 0,
                        flags: m::MBF_AFTER,
                    },
                );
                place_mask.push(in_mask[b]);
                pre_of[b] = pidx;
            }
        }
        for wb in 0..first_after {
            let s0 = mf.blocks[wb].succ0;
            let s1 = mf.blocks[wb].succ1;
            if s0 != m::NONE_BLK && s0 as usize < pre_of.len() && pre_of[s0 as usize] != m::NONE_BLK {
                let np = pre_of[s0 as usize];
                mf.blocks.index_mut(wb).succ0 = np;
                let blo = mf.blocks[wb].lo as usize;
                let bhi = mf.blocks[wb].hi as usize;
                let mut patched = false;
                for bi in blo..bhi {
                    let bins = mf.insts[bi];
                    if (bins.fl & m::MIF_DEAD) == 0 && (bins.op == m::MI_JMP || bins.op == m::MI_JCC) && bins.disp == s0 as i32 {
                        mf.insts.index_mut(bi).disp = np as i32;
                        patched = true;
                    }
                }
                if !patched && wb + 1 == s0 as usize {
                    wb_jmp[wb] = np;
                }
            }
            if s1 != m::NONE_BLK && s1 as usize < pre_of.len() && pre_of[s1 as usize] != m::NONE_BLK {
                let np = pre_of[s1 as usize];
                mf.blocks.index_mut(wb).succ1 = np;
                let blo = mf.blocks[wb].lo as usize;
                let bhi = mf.blocks[wb].hi as usize;
                let mut patched = false;
                for bi in blo..bhi {
                    let bins = mf.insts[bi];
                    if (bins.fl & m::MIF_DEAD) == 0 && (bins.op == m::MI_JMP || bins.op == m::MI_JCC) && bins.disp == s1 as i32 {
                        mf.insts.index_mut(bi).disp = np as i32;
                        patched = true;
                    }
                }
                if !patched && wb + 1 == s1 as usize {
                    wb_jmp[wb] = np;
                }
            }
        }
        for q in 0..mf.jtbls.len() {
            let jb = jtbl_blk[q];
            if jb != m::NONE_BLK && jb as usize < first_after {
                let jt = mf.jtbls[q];
                if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < pre_of.len() && pre_of[jt.def_blk as usize] != m::NONE_BLK {
                    mf.jtbls.index_mut(q).def_blk = pre_of[jt.def_blk as usize];
                }
                for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
                    let t = mf.jt_targets[k as usize] as usize;
                    if t < pre_of.len() && pre_of[t] != m::NONE_BLK {
                        mf.jt_targets[k as usize] = pre_of[t];
                    }
                }
            }
        }
        nb = mf.blocks.len();
    }
    let mut split_map = Vector::<u32>::new();
    fill(&mut split_map, nv, m::NO_REG);
    let mut splits = Vector::<(u32, u32)>::new();
    // Phase 4: allocate split vregs, rewrite uses in `MBF_AFTER`, and emit entry copies.
    for s in 0..split_vregs.len() {
        let v = split_vregs[s] as usize;
        let vsz = if v < mf.vreg_vec_sz.len() {
            mf.vreg_vec_sz[v]
        } else {
            0u8
        };
        let vc = if vsz > 0 {
            mf.new_vec_vreg(vsz)
        } else {
            mf.new_vreg(mf.vreg_fp[v])
        };
        split_map[v] = vc;
        splits.push((m::VREG_BASE + v as u32, vc));
    }
    let mut new_insts = Vector::<m::MInst>::with_capacity(mf.insts.len() + splits.len() * n_place);
    for b in 0..nb {
        let bk = mf.blocks[b];
        let new_lo = new_insts.len() as u32;
        if place_mask[b] != 0 {
            let pm = place_mask[b];
            let line0 = if bk.lo < bk.hi {
                mf.insts[bk.lo as usize].line_idx
            } else {
                0u16
            };
            for s in 0..splits.len() {
                if (pm & 1u32 << s as u32) == 0 {
                    continue;
                }
                let (vw, vc) = splits[s];
                let vi = (vw - m::VREG_BASE) as usize;
                let fp = mf.vreg_fp[vi];
                let csz: u8 = if !fp {
                    8u8
                } else if vi < mf.vreg_vec_sz.len() && mf.vreg_vec_sz[vi] > 16 {
                    mf.vreg_vec_sz[vi]
                } else {
                    16u8
                };
                let mut cp = m::minit(m::MI_COPY, csz);
                cp.dst = vc;
                cp.src0 = vw;
                cp.line_idx = line0;
                cp.fl = if fp {
                    m::MIF_FP
                } else {
                    0u16
                } | m::MIF_NO_COALESCE;
                new_insts.push(cp);
            }
        }
        let is_a = b >= first_after;
        for i in bk.lo as usize..bk.hi as usize {
            let mut ins = mf.insts[i];
            if is_a && (ins.fl & m::MIF_DEAD) == 0 {
                if is_vreg(ins.dst) && (ins.dst - m::VREG_BASE) as usize < nv && split_map[(ins.dst - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.dst = split_map[(ins.dst - m::VREG_BASE) as usize];
                }
                if is_vreg(ins.src0) && (ins.src0 - m::VREG_BASE) as usize < nv && split_map[(ins.src0 - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.src0 = split_map[(ins.src0 - m::VREG_BASE) as usize];
                }
                if is_vreg(ins.src1) && (ins.src1 - m::VREG_BASE) as usize < nv && split_map[(ins.src1 - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.src1 = split_map[(ins.src1 - m::VREG_BASE) as usize];
                }
                if is_vreg(ins.base) && (ins.base - m::VREG_BASE) as usize < nv && split_map[(ins.base - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.base = split_map[(ins.base - m::VREG_BASE) as usize];
                }
                if is_vreg(ins.idx) && (ins.idx - m::VREG_BASE) as usize < nv && split_map[(ins.idx - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.idx = split_map[(ins.idx - m::VREG_BASE) as usize];
                }
            }
            new_insts.push(ins);
        }
        if b < first_after && wb_jmp[b] != m::NONE_BLK {
            let mut jmp = m::minit(m::MI_JMP, 0);
            jmp.disp = wb_jmp[b] as i32;
            new_insts.push(jmp);
        }
        let new_hi = new_insts.len() as u32;
        mf.blocks.index_mut(b).lo = new_lo;
        mf.blocks.index_mut(b).hi = new_hi;
    }
    mf.insts = new_insts;
    mf.shrink_split = true;
    rebuild_vreg_defs(mf);
}

// Forward single-def virtual-to-virtual `MI_COPY` instructions within a block
// (or globally when the source is single-def and non-overlapping) before RA to
// shrink the copy graph and expose better coalescing/rematerialization.
fn pre_ra_copy_prop(mf: &mut m::MirFn) {
    let nv = mf.nvregs as usize;
    let ni = mf.insts.len();
    if nv == 0 || ni == 0 {
        return;
    }
    let mut def_cnt = Vector::<u32>::new();
    let mut def_idx = Vector::<u32>::new();
    let mut use_blk = Vector::<u32>::new();
    let mut first_use = Vector::<u32>::new();
    let mut last_use = Vector::<u32>::new();
    let mut copy_used = Vector::<bool>::new();
    fill(&mut def_cnt, nv, 0);
    fill(&mut def_idx, nv, m::NO_REG);
    fill(&mut use_blk, nv, m::NONE_BLK);
    fill(&mut first_use, nv, m::NO_REG);
    fill(&mut last_use, nv, 0);
    fill(&mut copy_used, nv, false);
    let multi_blk: u32 = m::NONE_BLK - 1;
    for b in 0..mf.blocks.len() {
        let bk = mf.blocks[b];
        let bu = b as u32;
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if is_vreg(ins.dst) {
                let v = (ins.dst - m::VREG_BASE) as usize;
                def_cnt[v] += 1;
                def_idx[v] = i as u32;
            }
            if ins.op == m::MI_COPY && is_vreg(ins.src0) {
                copy_used[(ins.src0 - m::VREG_BASE) as usize] = true;
            }
            let rds: [u32; 4] = [ins.src0, ins.src1, ins.base, ins.idx];
            for k in 0..4usize {
                let r = rds[k];
                if !is_vreg(r) {
                    continue;
                }
                let v = (r - m::VREG_BASE) as usize;
                if use_blk[v] == m::NONE_BLK {
                    use_blk[v] = bu;
                    first_use[v] = i as u32;
                } else if use_blk[v] != bu {
                    use_blk[v] = multi_blk;
                }
                last_use[v] = i as u32;
            }
        }
    }
    let mut alias = Vector::<u32>::new();
    fill(&mut alias, nv, m::NO_REG);
    let mut any = false;
    let mut folded_ext = false;
    for b in 0..mf.blocks.len() {
        let bk = mf.blocks[b];
        let bu = b as u32;
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if (ins.op == m::MI_MOVZX || ins.op == m::MI_MOVSX) && is_vreg(ins.src0) && (ins.sub == 1 || ins.sub == 2 || ins.sub == 4) {
                let vs = (ins.src0 - m::VREG_BASE) as usize;
                if def_cnt[vs] == 1 && def_idx[vs] != m::NO_REG {
                    let di = mf.insts[def_idx[vs] as usize];
                    if di.op == m::MI_MOVI && di.imm_idx as usize < mf.imm_pool.len() {
                        let raw = mf.imm_pool[di.imm_idx as usize] as u64;
                        let ext_u64 = if ins.op == m::MI_MOVZX {
                            if ins.sub == 1 {
                                raw & 0xFFu64
                            } else if ins.sub == 2 {
                                raw & 0xFFFFu64
                            } else {
                                raw & 0xFFFFFFFFu64
                            }
                        } else {
                            let se: i64 = if ins.sub == 1 {
                                raw as i8
                            } else if ins.sub == 2 {
                                raw as i16
                            } else {
                                raw as i32
                            };
                            if ins.sz <= 4 {
                                (se as u32) as u64
                            } else {
                                se as u64
                            }
                        };
                        let ext_i64 = ext_u64 as i64;
                        let mut mi = m::minit(m::MI_MOVI, ast::pick(ins.sz <= 4, 4u8, 8u8));
                        mi.dst = ins.dst;
                        mi.imm_idx = mf.push_imm(ext_i64);
                        if ext_i64 >= -2147483648 && ext_i64 <= 2147483647 {
                            mi.disp = ext_i64 as i32;
                        }
                        mi.line_idx = ins.line_idx;
                        if is_vreg(ins.dst) {
                            let dv = (ins.dst - m::VREG_BASE) as usize;
                            if def_cnt[dv] == 1 {
                                mi.fl |= m::MIF_REMAT;
                                mf.vreg_remat[dv] = true;
                            }
                        }
                        mf.insts[i] = mi;
                        folded_ext = true;
                        continue;
                    }
                }
            }
            if ins.op != m::MI_COPY || (ins.fl & m::MIF_NO_COALESCE) != 0 {
                continue;
            }
            if !is_vreg(ins.dst) || !is_vreg(ins.src0) || ins.dst == ins.src0 {
                continue;
            }
            let vd = (ins.dst - m::VREG_BASE) as usize;
            let vs = (ins.src0 - m::VREG_BASE) as usize;
            if def_cnt[vd] != 1 || mf.vreg_fp[vd] != mf.vreg_fp[vs] {
                continue;
            }
            if def_cnt[vs] == 1 {
                if !mf.vreg_fp[vd] && ins.sz != 8 {
                    if ins.sz != 4 || def_idx[vs] == m::NO_REG {
                        continue;
                    }
                    let di = mf.insts[def_idx[vs] as usize];
                    let zext32_def = di.sz == 4 && (di.op == m::MI_MOVI || di.op == m::MI_LOAD || di.op == m::MI_ALU_RR || di.op == m::MI_ALU_RI || di.op == m::MI_ALU_RM || di.op == m::MI_SHIFT_RI || di.op == m::MI_SHIFT_CL || di.op == m::MI_SHX || di.op == m::MI_IMUL_RR || di.op == m::MI_IMUL_RRI || di.op == m::MI_IMUL_RM || di.op == m::MI_UNARY || di.op == m::MI_BIT || di.op == m::MI_CMOV_RR || di.op == m::MI_CMOV_RM || di.op == m::MI_LEA || di.op == m::MI_MOVZX || di.op == m::MI_MOVZX_M || di.op == m::MI_MOVSX || di.op == m::MI_MOVSX_M) || di.op == m::MI_SETCC;
                    if !zext32_def {
                        continue;
                    }
                }
            } else if def_cnt[vs] > 1 {
                if copy_used[vd] || !mf.vreg_fp[vd] && ins.sz != 8 {
                    continue;
                }
                if use_blk[vd] != bu || first_use[vd] <= i as u32 {
                    continue;
                }
                let mut clob = false;
                for k in i + 1..last_use[vd] as usize {
                    let ki = mf.insts[k];
                    if (ki.fl & m::MIF_DEAD) == 0 && (ki.dst == ins.src0 || ki.op == m::MI_ASM) {
                        clob = true;
                        break;
                    }
                }
                if clob {
                    continue;
                }
            } else {
                continue;
            }
            alias[vd] = ins.src0;
            mf.insts.index_mut(i).fl |= m::MIF_DEAD;
            any = true;
        }
    }
    if !any {
        if folded_ext {
            pre_ra_dce(mf);
        }
        return;
    }
    for v in 0..nv {
        if alias[v] == m::NO_REG {
            continue;
        }
        let mut cur = alias[v];
        for _ in 0..16 {
            if !is_vreg(cur) {
                break;
            }
            let nxt = alias[(cur - m::VREG_BASE) as usize];
            if nxt == m::NO_REG || nxt == m::VREG_BASE + v as u32 {
                break;
            }
            cur = nxt;
        }
        alias[v] = cur;
    }
    for i in 0..ni {
        let mut ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        let mut chg = false;
        if is_vreg(ins.src0) && alias[(ins.src0 - m::VREG_BASE) as usize] != m::NO_REG {
            ins.src0 = alias[(ins.src0 - m::VREG_BASE) as usize];
            chg = true;
        }
        if is_vreg(ins.src1) && alias[(ins.src1 - m::VREG_BASE) as usize] != m::NO_REG {
            ins.src1 = alias[(ins.src1 - m::VREG_BASE) as usize];
            chg = true;
        }
        if is_vreg(ins.base) && alias[(ins.base - m::VREG_BASE) as usize] != m::NO_REG {
            ins.base = alias[(ins.base - m::VREG_BASE) as usize];
            chg = true;
        }
        if is_vreg(ins.idx) && alias[(ins.idx - m::VREG_BASE) as usize] != m::NO_REG {
            ins.idx = alias[(ins.idx - m::VREG_BASE) as usize];
            chg = true;
        }
        if chg {
            mf.insts[i] = ins;
        }
    }
    if folded_ext {
        pre_ra_dce(mf);
    }
    rebuild_vreg_defs(mf);
}

fn pre_ra_commute_swap(mf: &mut m::MirFn) {
    let nv = mf.nvregs as usize;
    let nb = mf.blocks.len();
    if nv == 0 || nb == 0 {
        return;
    }
    let mut use_blk = Vector::<u32>::new();
    let mut last_use = Vector::<u32>::new();
    let mut multi_blk = Vector::<bool>::new();
    let mut use_multi_blk = Vector::<bool>::new();
    let mut blk_redef = Vector::<u32>::new();
    fill(&mut use_blk, nv, m::NONE_BLK);
    fill(&mut last_use, nv, 0);
    fill(&mut multi_blk, nv, false);
    fill(&mut use_multi_blk, nv, false);
    fill(&mut blk_redef, nv, 0);
    for b in 0..nb {
        let bk = mf.blocks[b];
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            let rds: [u32; 4] = [ins.src0, ins.src1, ins.base, ins.idx];
            for k in 0..4usize {
                let r = rds[k];
                if is_vreg(r) {
                    let v = (r - m::VREG_BASE) as usize;
                    if use_blk[v] == m::NONE_BLK {
                        use_blk[v] = b as u32;
                    } else if use_blk[v] != b as u32 {
                        multi_blk[v] = true;
                        use_multi_blk[v] = true;
                    }
                    if i as u32 > last_use[v] {
                        last_use[v] = i as u32;
                    }
                }
            }
        }
    }
    let mut def_blk = Vector::<u32>::new();
    let mut def_cnt = Vector::<u8>::new();
    fill(&mut def_blk, nv, m::NONE_BLK);
    fill(&mut def_cnt, nv, 0);
    for b in 0..nb {
        let bk = mf.blocks[b];
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 || !is_vreg(ins.dst) {
                continue;
            }
            let v = (ins.dst - m::VREG_BASE) as usize;
            if def_blk[v] == m::NONE_BLK {
                def_blk[v] = b as u32;
            } else {
                multi_blk[v] = true;
            }
            if def_cnt[v] < 2 {
                def_cnt[v] += 1;
            }
            if ins.op == m::MI_COPY && is_vreg(ins.src0) && (ins.fl & m::MIF_NO_COALESCE) == 0 && use_blk[v] == b as u32 {
                blk_redef[v] = i as u32 + 1;
            }
        }
    }
    for b in 0..nb {
        let bk = mf.blocks[b];
        for i in bk.lo as usize..bk.hi as usize {
            let mut ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 || (ins.fl & m::MIF_TIED) == 0 || !is_vreg(ins.src0) || !is_vreg(ins.src1) || ins.src0 == ins.src1 {
                continue;
            }
            let comm = ins.op == m::MI_ALU_RR && is_comm_alu_sub(ins.sub) || ins.op == m::MI_IMUL_RR || ins.op == m::MI_FP_ALU_RR && (ins.sub == m::FP_ADD || ins.sub == m::FP_MUL || ins.sub == m::FP_PAND || ins.sub == m::FP_POR || ins.sub == m::FP_PXOR || ins.sub == m::FP_ANDPS || ins.sub == m::FP_ORPS || ins.sub == m::FP_PADDB || ins.sub == m::FP_PADDW || ins.sub == m::FP_PADDD || ins.sub == m::FP_PADDQ);
            if !comm {
                continue;
            }
            let v0 = (ins.src0 - m::VREG_BASE) as usize;
            let v1 = (ins.src1 - m::VREG_BASE) as usize;
            let v0_phi_dies = !use_multi_blk[v0] && use_blk[v0] == b as u32 && last_use[v0] == i as u32 && (blk_redef[v0] > i as u32 + 1 || def_cnt[v0] >= 2);
            let v1_phi_dies = !use_multi_blk[v1] && use_blk[v1] == b as u32 && last_use[v1] == i as u32 && (blk_redef[v1] > i as u32 + 1 || def_cnt[v1] >= 2);
            let v0_dies = v0_phi_dies || !multi_blk[v0] && def_blk[v0] == b as u32 && use_blk[v0] == b as u32 && last_use[v0] == i as u32;
            let v1_dies = v1_phi_dies || !multi_blk[v1] && def_blk[v1] == b as u32 && use_blk[v1] == b as u32 && last_use[v1] == i as u32;
            if !v0_dies && v1_dies || !v0_phi_dies && v1_phi_dies {
                let tmp = ins.src0;
                ins.src0 = ins.src1;
                ins.src1 = tmp;
                mf.insts[i] = ins;
            }
        }
    }
}

// Eliminate redundant narrow-width alias copies (`MI_MOVZX`/`MI_MOVSX` or narrow
// `MI_COPY` of a single-def GP vreg) when every consumer of both vregs only
// inspects bits preserved by the original definition (or can hoist/clone the
// narrow read), reducing live-range interference before greedy RA.
@noinline
fn pre_ra_kill_narrow_alias(mf: &mut m::MirFn) {
    // Phase 1: identify single-def GP vregs and candidate narrow-alias definitions.
    let nv = mf.nvregs as usize;
    let nb = mf.blocks.len();
    if nv == 0 || nb == 0 {
        return;
    }
    let mut def_cnt = Vector::<u32>::new();
    let mut def_blk = Vector::<u32>::new();
    let mut def_idx = Vector::<u32>::new();
    let mut alias_v = Vector::<u32>::new();
    let mut alias_i = Vector::<u32>::new();
    let mut alias_b = Vector::<u32>::new();
    let mut alias_sub = Vector::<u8>::new();
    fill(&mut def_cnt, nv, 0u32);
    fill(&mut def_blk, nv, NONE);
    fill(&mut def_idx, nv, NONE);
    fill(&mut alias_v, nv, NONE);
    fill(&mut alias_i, nv, NONE);
    fill(&mut alias_b, nv, NONE);
    fill(&mut alias_sub, nv, 0u8);
    let mut any_cand = false;
    for b in 0..nb {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        for i in lo..hi {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if is_vreg(ins.dst) {
                let dv = (ins.dst - m::VREG_BASE) as usize;
                if dv < nv {
                    def_cnt[dv] += 1;
                    def_blk[dv] = b as u32;
                    def_idx[dv] = i as u32;
                }
            }
            if ins.op == m::MI_MOVZX && (ins.sub == 1 || ins.sub == 2 || ins.sub == 4) && is_vreg(ins.dst) && is_vreg(
                ins.src0,
            ) && ins.dst != ins.src0 {
                let s = (ins.src0 - m::VREG_BASE) as usize;
                let d = (ins.dst - m::VREG_BASE) as usize;
                if s < nv && d < nv && !mf.vreg_fp[s] && !mf.vreg_fp[d] && alias_v[s] == NONE {
                    alias_v[s] = d as u32;
                    alias_i[s] = i as u32;
                    alias_b[s] = b as u32;
                    alias_sub[s] = ins.sub;
                    any_cand = true;
                }
            }
        }
    }
    if !any_cand {
        return;
    }
    // Convert redundant `MI_MOVZX(sub=4, sz=8)` of any GP vreg whose every
    // definition already zero-extends bits 32..63 into a coalescible `MI_COPY(8)`.
    let mut vreg_zext32 = Vector::<bool>::new();
    fill(&mut vreg_zext32, nv, false);
    for v in 0..nv {
        if def_cnt[v] > 0 && !mf.vreg_fp[v] {
            vreg_zext32[v] = true;
        }
    }
    let mut z_conv = false;
    for _zi in 0..8usize {
        let mut chg = false;
        for b in 0..nb {
            let lo = mf.blocks[b].lo as usize;
            let hi = mf.blocks[b].hi as usize;
            for i in lo..hi {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 || !is_vreg(ins.dst) {
                    continue;
                }
                let dv = (ins.dst - m::VREG_BASE) as usize;
                if dv >= nv || !vreg_zext32[dv] {
                    continue;
                }
                let ok_z = ins.op == m::MI_SETCC || ins.op == m::MI_MOVZX && ins.sub <= 4 || ins.sz == 4 && (ins.op == m::MI_MOVI || ins.op == m::MI_LOAD || ins.op == m::MI_ALU_RR || ins.op == m::MI_ALU_RI || ins.op == m::MI_ALU_RM || ins.op == m::MI_SHIFT_RI || ins.op == m::MI_SHIFT_CL || ins.op == m::MI_SHX || ins.op == m::MI_IMUL_RR || ins.op == m::MI_IMUL_RRI || ins.op == m::MI_IMUL_RM || ins.op == m::MI_UNARY || ins.op == m::MI_BIT || ins.op == m::MI_CMOV_RR || ins.op == m::MI_CMOV_RM || ins.op == m::MI_LEA || ins.op == m::MI_MOVZX_M || ins.op == m::MI_MOVSX || ins.op == m::MI_MOVSX_M) || ins.op == m::MI_COPY && (ins.sz == 4 || ins.sz == 8) && is_vreg(
                    ins.src0,
                ) && (ins.src0 - m::VREG_BASE) as usize < nv && vreg_zext32[(ins.src0 - m::VREG_BASE) as usize];
                if !ok_z {
                    vreg_zext32[dv] = false;
                    chg = true;
                }
            }
        }
        if !chg {
            z_conv = true;
            break;
        }
    }
    if z_conv {
        let mut still_any = false;
        for s in 0..nv {
            if alias_v[s] == NONE {
                continue;
            }
            let ai = alias_i[s] as usize;
            if alias_sub[s] == 4 && mf.insts[ai].sz == 8 && vreg_zext32[s] {
                mf.insts.index_mut(ai).op = m::MI_COPY;
                mf.insts.index_mut(ai).sub = 0;
                alias_v[s] = NONE;
            } else {
                still_any = true;
            }
        }
        if !still_any {
            return;
        }
    }
    let mut ok = Vector::<bool>::new();
    let mut dom_out = Vector::<bool>::new();
    let mut need_hoist = Vector::<bool>::new();
    let mut is_alias_dst = Vector::<bool>::new();
    let mut other_uses = Vector::<u32>::new();
    let mut redef_after = Vector::<u32>::new();
    fill(&mut ok, nv, false);
    fill(&mut dom_out, nv, false);
    fill(&mut need_hoist, nv, false);
    fill(&mut is_alias_dst, nv, false);
    fill(&mut other_uses, nv, 0u32);
    fill(&mut redef_after, nv, NONE);
    for s in 0..nv {
        let d = alias_v[s];
        if d != NONE && d as usize < nv {
            is_alias_dst[d as usize] = true;
        }
    }
    for s in 0..nv {
        let d = alias_v[s];
        if d != NONE && def_cnt[s] >= 1 && def_cnt[d as usize] == 1 {
            if def_cnt[s] > 1 {
                let ab = alias_b[s] as usize;
                let hi = mf.blocks[ab].hi as usize;
                let mut ra = hi as u32;
                for q in alias_i[s] as usize + 1..hi {
                    let qins = mf.insts[q];
                    if (qins.fl & m::MIF_DEAD) == 0 && qins.dst == m::VREG_BASE + s as u32 {
                        ra = q as u32;
                        break;
                    }
                }
                ok[s] = true;
                redef_after[s] = ra;
                continue;
            }
            let def_ins = mf.insts[def_idx[s] as usize];
            let hoistable_def = !is_alias_dst[s] && def_ins.op != m::MI_JMP && def_ins.op != m::MI_JCC && def_ins.op != m::MI_JTBL && def_ins.op != m::MI_RET && def_ins.op != m::MI_TRAP && def_ins.op != m::MI_TAILCALL && def_ins.op != m::MI_CALL && def_ins.op != m::MI_ASM;
            if def_blk[s] == alias_b[s] && def_idx[s] < alias_i[s] || def_blk[s] == 0 && alias_b[s] != 0 || hoistable_def {
                ok[s] = true;
                if alias_b[s] == 0 {
                    dom_out[s] = true;
                } else if def_blk[s] == alias_b[s] && def_idx[s] < alias_i[s] {
                    let mut no_br = true;
                    for q in def_idx[s] as usize + 1..alias_i[s] as usize {
                        let qins = mf.insts[q];
                        if (qins.fl & m::MIF_DEAD) != 0 {
                            continue;
                        }
                        if qins.op == m::MI_JCC || qins.op == m::MI_JMP || qins.op == m::MI_JTBL || qins.op == m::MI_RET || qins.op == m::MI_TRAP || qins.op == m::MI_TAILCALL {
                            no_br = false;
                            break;
                        }
                    }
                    dom_out[s] = no_br;
                }
            }
        }
    }
    let ni = mf.insts.len();
    let mut alu_flags_used = Vector::<bool>::new();
    let mut fl_live_before = Vector::<bool>::new();
    fill(&mut alu_flags_used, ni, false);
    fill(&mut fl_live_before, ni, false);
    for b in 0..nb {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        let mut fl_live = false;
        let mut i = hi;
        while i > lo {
            i -= 1;
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if (ins.op == m::MI_ALU_RI || ins.op == m::MI_ALU_RR) && fl_live {
                alu_flags_used[i] = true;
            }
            let r_fl = (ins.fl & m::MIF_RFLAGS) != 0 || ins.op == m::MI_JCC || ins.op == m::MI_SETCC || ins.op == m::MI_CMOV_RR || ins.op == m::MI_CMOV_RM || (ins.op == m::MI_ALU_RR || ins.op == m::MI_ALU_RI || ins.op == m::MI_ALU_RM) && (ins.sub == x::ADC as u8 || ins.sub == x::SBB as u8) || ins.op == m::MI_ASM;
            let w_fl = (ins.fl & m::MIF_WFLAGS) != 0 || ins.op == m::MI_CMP_RI || ins.op == m::MI_CMP_RR || ins.op == m::MI_CMP_RM || ins.op == m::MI_TEST_RI || ins.op == m::MI_TEST_RR || ins.op == m::MI_TEST_RM || ins.op == m::MI_ALU_RI || ins.op == m::MI_ALU_RR || ins.op == m::MI_ALU_RM || ins.op == m::MI_SHIFT_RI || ins.op == m::MI_SHIFT_CL || ins.op == m::MI_BT_RI || ins.op == m::MI_BT_RR || ins.op == m::MI_CALL || ins.op == m::MI_TAILCALL || ins.op == m::MI_ASM;
            if w_fl {
                fl_live = false;
            }
            if r_fl {
                fl_live = true;
            }
            fl_live_before[i] = fl_live;
        }
    }
    let mut max_rd_sz = Vector::<u8>::new();
    fill(&mut max_rd_sz, nv, 0u8);
    // Phase 2: fixed-point demand-width propagation across copies/ops to prove
    // maximum read width of every candidate source and alias vreg.
    let mut converged = false;
    for _iter in 0..8usize {
        let mut chg = false;
        for b in 0..nb {
            let lo = mf.blocks[b].lo as usize;
            let hi = mf.blocks[b].hi as usize;
            for i in lo..hi {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if is_vreg(ins.base) {
                    let v = (ins.base - m::VREG_BASE) as usize;
                    if v < nv && max_rd_sz[v] < 8u8 {
                        max_rd_sz[v] = 8u8;
                        chg = true;
                    }
                }
                if is_vreg(ins.idx) {
                    let v = (ins.idx - m::VREG_BASE) as usize;
                    if v < nv && max_rd_sz[v] < 8u8 {
                        max_rd_sz[v] = 8u8;
                        chg = true;
                    }
                }
                let ops: [u32; 2] = [ins.src0, ins.src1];
                for oi in 0..2usize {
                    let r = ops[oi];
                    if !is_vreg(r) {
                        continue;
                    }
                    let v = (r - m::VREG_BASE) as usize;
                    if v >= nv {
                        continue;
                    }
                    let rsz: u8 = if (ins.op == m::MI_CMP_RI || ins.op == m::MI_CMP_RR || ins.op == m::MI_CMP_RM || ins.op == m::MI_TEST_RI || ins.op == m::MI_TEST_RR || ins.op == m::MI_TEST_RM) && ins.sz >= 1 {
                        if ins.op == m::MI_TEST_RI && ins.imm_idx as usize < mf.imm_pool.len() {
                            let iv = mf.imm_pool[ins.imm_idx as usize];
                            if iv >= 0 && iv <= 0xFF {
                                1u8
                            } else if iv >= 0 && iv <= 0xFFFF {
                                2u8
                            } else {
                                ins.sz
                            }
                        } else {
                            ins.sz
                        }
                    } else if ins.op == m::MI_ALU_RI && ins.sub == x::AND as u8 && ins.imm_idx as usize < mf.imm_pool.len() && mf.imm_pool[ins.imm_idx as usize] >= 0 && mf.imm_pool[ins.imm_idx as usize] <= 0xFF {
                        1u8
                    } else if ins.op == m::MI_ALU_RI && ins.sub == x::AND as u8 && ins.imm_idx as usize < mf.imm_pool.len() && mf.imm_pool[ins.imm_idx as usize] >= 0 && mf.imm_pool[ins.imm_idx as usize] <= 0xFFFF {
                        2u8
                    } else if ins.op == m::MI_STORE && oi == 0 && ins.sz >= 1 {
                        ins.sz
                    } else if (ins.op == m::MI_MOVZX || ins.op == m::MI_MOVSX) && oi == 0 && ins.sub >= 1 {
                        ins.sub
                    } else if ins.op == m::MI_COPY && oi == 0 {
                        if is_vreg(ins.dst) {
                            let dv = (ins.dst - m::VREG_BASE) as usize;
                            if dv < nv {
                                let dsz = max_rd_sz[dv];
                                if ins.sz >= 1 && ins.sz < dsz {
                                    ins.sz
                                } else {
                                    dsz
                                }
                            } else {
                                8u8
                            }
                        } else if ins.sz >= 1 {
                            ins.sz
                        } else {
                            8u8
                        }
                    } else if (ins.op == m::MI_ALU_RI || ins.op == m::MI_ALU_RR) && !alu_flags_used[i] && (ins.sub == x::OR as u8 || ins.sub == x::AND as u8 || ins.sub == x::XOR as u8 || ins.sub == x::ADD as u8 || ins.sub == x::SUB as u8) && is_vreg(
                        ins.dst,
                    ) {
                        let dv = (ins.dst - m::VREG_BASE) as usize;
                        if dv < nv {
                            let dsz = max_rd_sz[dv];
                            if ins.sz >= 1 && ins.sz < dsz {
                                ins.sz
                            } else {
                                dsz
                            }
                        } else {
                            8u8
                        }
                    } else {
                        8u8
                    };
                    if rsz > max_rd_sz[v] {
                        max_rd_sz[v] = rsz;
                        chg = true;
                    }
                }
            }
        }
        if !chg {
            converged = true;
            break;
        }
    }
    if !converged {
        return;
    }
    let mut wide_uses = Vector::<u32>::new();
    let mut wide_inst = Vector::<u32>::new();
    let mut wide_blk = Vector::<u32>::new();
    let mut wide_oi = Vector::<u8>::new();
    fill(&mut wide_uses, nv, 0u32);
    fill(&mut wide_inst, nv, NONE);
    fill(&mut wide_blk, nv, NONE);
    fill(&mut wide_oi, nv, 255u8);
    for b in 0..nb {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        for i in lo..hi {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if is_vreg(ins.base) {
                let v = (ins.base - m::VREG_BASE) as usize;
                if v < nv {
                    wide_uses[v] += 1;
                    wide_oi[v] = 255u8;
                }
            }
            if is_vreg(ins.idx) {
                let v = (ins.idx - m::VREG_BASE) as usize;
                if v < nv {
                    wide_uses[v] += 1;
                    wide_oi[v] = 255u8;
                }
            }
            let ops: [u32; 2] = [ins.src0, ins.src1];
            for oi in 0..2usize {
                let r = ops[oi];
                if !is_vreg(r) {
                    continue;
                }
                let v = (r - m::VREG_BASE) as usize;
                if v >= nv || !ok[v] {
                    continue;
                }
                if i as u32 == alias_i[v] && oi == 0 {
                    continue;
                }
                let ab = alias_b[v] as usize;
                if def_cnt[v] > 1 {
                    if b != ab || i as u32 <= alias_i[v] || i as u32 >= redef_after[v] {
                        wide_uses[v] += 1;
                        wide_oi[v] = 255u8;
                        continue;
                    }
                } else {
                    let dom_ok = b == ab && i as u32 > alias_i[v] || dom_out[v] && b != ab;
                    if !dom_ok {
                        let def_ins = mf.insts[def_idx[v] as usize];
                        let hoistable = !is_alias_dst[v] && def_ins.op != m::MI_JMP && def_ins.op != m::MI_JCC && def_ins.op != m::MI_JTBL && def_ins.op != m::MI_RET && def_ins.op != m::MI_TRAP && def_ins.op != m::MI_TAILCALL && def_ins.op != m::MI_CALL && def_ins.op != m::MI_ASM && !(b as u32 == def_blk[v] && i as u32 <= def_idx[v]);
                        if hoistable {
                            need_hoist[v] = true;
                        } else {
                            wide_uses[v] += 1;
                            wide_oi[v] = 255u8;
                            continue;
                        }
                    }
                }
                let sub = alias_sub[v];
                let and_mask_ok = ins.op == m::MI_ALU_RI && ins.sub == x::AND as u8 && ins.imm_idx as usize < mf.imm_pool.len() && mf.imm_pool[ins.imm_idx as usize] >= 0 && (sub >= 1 && mf.imm_pool[ins.imm_idx as usize] <= 0xFF || sub >= 2 && mf.imm_pool[ins.imm_idx as usize] <= 0xFFFF);
                let test_mask_ok = ins.op == m::MI_TEST_RI && ins.imm_idx as usize < mf.imm_pool.len() && mf.imm_pool[ins.imm_idx as usize] >= 0 && (sub >= 1 && mf.imm_pool[ins.imm_idx as usize] <= 0xFF || sub >= 2 && mf.imm_pool[ins.imm_idx as usize] <= 0xFFFF);
                let alu_low_ok = (ins.op == m::MI_ALU_RI || ins.op == m::MI_ALU_RR) && !alu_flags_used[i] && (ins.sub == x::OR as u8 || ins.sub == x::AND as u8 || ins.sub == x::XOR as u8 || ins.sub == x::ADD as u8 || ins.sub == x::SUB as u8) && is_vreg(
                    ins.dst,
                ) && {
                    let dv = (ins.dst - m::VREG_BASE) as usize;
                    dv < nv && max_rd_sz[dv] <= sub
                };
                let copy_low_ok = ins.op == m::MI_COPY && oi == 0 && (ins.sz >= 1 && ins.sz <= sub || is_vreg(ins.dst) && {
                    let dv = (ins.dst - m::VREG_BASE) as usize;
                    dv < nv && max_rd_sz[dv] <= sub
                });
                let narrow_ok = (ins.op == m::MI_CMP_RI || ins.op == m::MI_CMP_RR || ins.op == m::MI_CMP_RM || ins.op == m::MI_TEST_RI || ins.op == m::MI_TEST_RR || ins.op == m::MI_TEST_RM || ins.op == m::MI_ALU_RI || ins.op == m::MI_ALU_RR || ins.op == m::MI_ALU_RM) && ins.sz >= 1 && ins.sz <= sub || and_mask_ok || test_mask_ok || alu_low_ok || copy_low_ok || ins.op == m::MI_STORE && oi == 0 && ins.sz >= 1 && ins.sz <= sub || (ins.op == m::MI_MOVZX || ins.op == m::MI_MOVSX) && oi == 0 && ins.sub >= 1 && ins.sub <= sub;
                if !narrow_ok {
                    wide_uses[v] += 1;
                    if wide_uses[v] == 1 {
                        wide_inst[v] = i as u32;
                        wide_blk[v] = b as u32;
                        wide_oi[v] = oi as u8;
                    } else {
                        wide_oi[v] = 255u8;
                    }
                    continue;
                }
                other_uses[v] += 1;
            }
        }
    }
    let mut any_rw = false;
    let mut any_hoist = false;
    let mut any_clone = false;
    let mut clone_shift = Vector::<bool>::new();
    fill(&mut clone_shift, nv, false);
    for s in 0..nv {
        if ok[s] && wide_uses[s] == 0 && other_uses[s] > 0 {
            any_rw = true;
            if need_hoist[s] {
                any_hoist = true;
            }
        } else if ok[s] && def_cnt[s] == 1 && wide_uses[s] == 1 && wide_oi[s] < 2 && other_uses[s] >= 4 && wide_inst[s] != NONE && wide_inst[s] != alias_i[s] && !fl_live_before[wide_inst[s] as usize] {
            let def_ins = mf.insts[def_idx[s] as usize];
            if def_ins.op == m::MI_SHIFT_RI && (def_ins.sub == x::SHR as u8 || def_ins.sub == x::SAR as u8) && is_vreg(
                def_ins.src0,
            ) {
                let bv = (def_ins.src0 - m::VREG_BASE) as usize;
                let wi = wide_inst[s];
                let wb = wide_blk[s];
                if bv < nv && def_cnt[bv] == 1 && !mf.vreg_fp[bv] && (def_blk[bv] == 0 || def_blk[bv] == def_blk[s] && def_idx[bv] < def_idx[s]) && !(wb == def_blk[bv] && wi <= def_idx[bv]) {
                    clone_shift[s] = true;
                    any_rw = true;
                    any_clone = true;
                    if need_hoist[s] {
                        any_hoist = true;
                    }
                } else {
                    ok[s] = false;
                    need_hoist[s] = false;
                }
            } else {
                ok[s] = false;
                need_hoist[s] = false;
            }
        } else {
            ok[s] = false;
            need_hoist[s] = false;
        }
    }
    if !any_rw {
        return;
    }
    // Phase 3: rewrite alias uses back to their source vreg (cloning or hoisting
    // where needed) and kill now-dead narrow alias instructions.
    let mut clone_before = Vector::<u32>::new();
    let mut clone_vreg = Vector::<u32>::new();
    if any_clone {
        fill(&mut clone_before, ni, NONE);
        fill(&mut clone_vreg, nv, NONE);
        for s in 0..nv {
            if clone_shift[s] {
                let wi = wide_inst[s] as usize;
                if wi < ni && clone_before[wi] == NONE {
                    let nv_r = mf.new_vreg(false);
                    clone_before[wi] = s as u32;
                    clone_vreg[s] = nv_r;
                } else {
                    ok[s] = false;
                    need_hoist[s] = false;
                    clone_shift[s] = false;
                }
            }
        }
    }
    for b in 0..nb {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        for i in lo..hi {
            let mut ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            let mut chg = false;
            let ops: [u32; 2] = [ins.src0, ins.src1];
            for oi in 0..2usize {
                let r = ops[oi];
                if !is_vreg(r) {
                    continue;
                }
                let v = (r - m::VREG_BASE) as usize;
                if v >= nv || !ok[v] || i as u32 == alias_i[v] && oi == 0 {
                    continue;
                }
                let rep = if clone_shift[v] && i as u32 == wide_inst[v] && oi as u8 == wide_oi[v] {
                    clone_vreg[v]
                } else {
                    m::VREG_BASE + alias_v[v]
                };
                if oi == 0 {
                    ins.src0 = rep;
                } else {
                    ins.src1 = rep;
                }
                chg = true;
            }
            if chg {
                mf.insts[i] = ins;
            }
        }
    }
    if any_hoist || any_clone {
        let mut insert_after = Vector::<u32>::new();
        let mut kill_old = Vector::<bool>::new();
        fill(&mut insert_after, ni, NONE);
        fill(&mut kill_old, ni, false);
        for s in 0..nv {
            if need_hoist[s] {
                let di = def_idx[s] as usize;
                let ai = alias_i[s] as usize;
                if di < ni && ai < ni && insert_after[di] == NONE {
                    insert_after[di] = ai as u32;
                    kill_old[ai] = true;
                }
            }
        }
        let mut out = Vector::<m::MInst>::new();
        out.reserve(ni + 16);
        for b in 0..nb {
            let lo = mf.blocks[b].lo as usize;
            let hi = mf.blocks[b].hi as usize;
            let nlo = out.len() as u32;
            for i in lo..hi {
                if any_clone && clone_before[i] != NONE {
                    let s = clone_before[i] as usize;
                    let mut sh = mf.insts[def_idx[s] as usize];
                    sh.dst = clone_vreg[s];
                    out.push(sh);
                }
                if !kill_old[i] {
                    out.push(mf.insts[i]);
                }
                if insert_after[i] != NONE {
                    out.push(mf.insts[insert_after[i] as usize]);
                }
            }
            mf.blocks.index_mut(b).lo = nlo;
            mf.blocks.index_mut(b).hi = out.len() as u32;
        }
        mf.insts = out;
        rebuild_vreg_defs(mf);
    }
}

// Rewrite outgoing stack-argument stores (`MEM_OUT`) preceding `MI_TAILCALL` to target
// the caller's incoming stack parameter area (`MEM_FB + 16 + off`), and disable `vreg_remat`
// on incoming `MEM_FB` loads so no read is ever sunk/rematerialized after a tail store.
fn rewrite_tail_stack_args(mf: &mut m::MirFn) {
    let mut rewrote = false;
    for b in 0..mf.blocks.len() {
        let bk = mf.blocks[b];
        let mut tail_i = m::NO_REG;
        let mut i = bk.hi as usize;
        while i > bk.lo as usize {
            i -= 1;
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::MI_TAILCALL {
                tail_i = i as u32;
            }
            break;
        }
        if tail_i == m::NO_REG {
            continue;
        }
        let mut j = tail_i as usize;
        while j > bk.lo as usize {
            j -= 1;
            let ins = mf.insts[j];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::MI_CALL || ins.op == m::MI_TAILCALL || ins.op == m::MI_ASM || ins.op == m::MI_SYS {
                break;
            }
            if (ins.op == m::MI_STORE || ins.op == m::MI_STOREI || ins.op == m::MI_FP_STORE) && ins.base == m::MEM_OUT {
                mf.insts.index_mut(j).base = m::MEM_FB;
                mf.insts.index_mut(j).disp += 16;
                rewrote = true;
            }
        }
    }
    if rewrote {
        for i in 0..mf.insts.len() {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 || ins.base != m::MEM_FB {
                continue;
            }
            if ins.op == m::MI_LOAD || ins.op == m::MI_FP_LOAD || ins.op == m::MI_MOVSX_M || ins.op == m::MI_MOVZX_M {
                mf.insts.index_mut(i).fl &= ~m::MIF_REMAT;
                if is_vreg(ins.dst) {
                    let dv = (ins.dst - m::VREG_BASE) as usize;
                    if dv < mf.vreg_remat.len() {
                        mf.vreg_remat[dv] = false;
                    }
                }
            }
        }
    }
}

// Move warm-only pure `noreturn` panic/trap blocks in `MBF_AFTER` to the tail of `mf.blocks`
// so `x64gen::finish_in` can emit them with minimal frame setup (zero CSR saves).
fn partition_shrink_noret(mf: &mut m::MirFn, cfg: &m::MirCfg) {
    let nb = mf.blocks.len();
    if nb < 2 {
        return;
    }
    let mut first_after: usize = nb;
    for b in 0..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) != 0 {
            first_after = b;
            break;
        }
    }
    if first_after == 0 || first_after >= nb {
        return;
    }
    for b in first_after..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) == 0 {
            return;
        }
    }
    let gp_cal: u64 = if cfg.win {
        0x0F07u64
    } else {
        0x0FC7u64
    };
    let mut has_warm_pred = Vector::<bool>::new();
    let mut has_after_pred = Vector::<bool>::new();
    let mut has_jtbl_tgt = Vector::<bool>::new();
    fill(&mut has_warm_pred, nb, false);
    fill(&mut has_after_pred, nb, false);
    fill(&mut has_jtbl_tgt, nb, false);
    for b in 0..nb {
        let bk = mf.blocks[b];
        let is_a = b >= first_after;
        let s0 = bk.succ0 as usize;
        let s1 = bk.succ1 as usize;
        if s0 < nb {
            if is_a {
                has_after_pred[s0] = true;
            } else {
                has_warm_pred[s0] = true;
            }
        }
        if s1 < nb {
            if is_a {
                has_after_pred[s1] = true;
            } else {
                has_warm_pred[s1] = true;
            }
        }
    }
    for q in 0..mf.jtbls.len() {
        let jt = mf.jtbls[q];
        if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nb {
            has_jtbl_tgt[jt.def_blk as usize] = true;
        }
        for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
            let t = mf.jt_targets[k as usize] as usize;
            if t < nb {
                has_jtbl_tgt[t] = true;
            }
        }
    }
    let mut is_noret_blk = Vector::<bool>::new();
    fill(&mut is_noret_blk, nb, false);
    let mut n_noret: usize = 0;
    for b in first_after..nb {
        let bk = mf.blocks[b];
        if !has_warm_pred[b] || has_after_pred[b] || has_jtbl_tgt[b] || bk.succ0 != m::NONE_BLK || bk.succ1 != m::NONE_BLK {
            continue;
        }
        let mut ok = true;
        let mut n_calls: u32 = 0;
        let mut saw_call = false;
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if saw_call {
                if ins.op != m::MI_TRAP {
                    ok = false;
                    break;
                }
                continue;
            }
            if ins.op == m::MI_CALL {
                if ins.imm_idx as usize >= mf.calls.len() {
                    ok = false;
                    break;
                }
                let mc = mf.calls[ins.imm_idx as usize];
                if !mc.is_noret || mc.is_indirect {
                    ok = false;
                    break;
                }
                n_calls += 1;
                saw_call = true;
                continue;
            }
            if (ins.fl & m::MIF_FP) != 0 || ins.base == m::MEM_RSP || ins.base == m::MEM_FB || ins.base == m::MEM_SPILL || ins.base == m::MEM_OUT {
                ok = false;
                break;
            }
            if is_vreg(ins.dst) || is_vreg(ins.src0) || is_vreg(ins.src1) || is_vreg(ins.base) || is_vreg(ins.idx) {
                ok = false;
                break;
            }
            let pure_setup = ins.op == m::MI_MOVI || ins.op == m::MI_SYMADDR && (ins.sub == 0 || ins.sub == 3);
            if !pure_setup || ins.dst >= 16 || (gp_cal >> ins.dst & 1u64) == 0 {
                ok = false;
                break;
            }
        }
        if ok && n_calls == 1 {
            is_noret_blk[b] = true;
            n_noret += 1;
        }
    }
    if n_noret == 0 {
        return;
    }
    let mut need_reorder = false;
    let mut seen_noret = false;
    for b in first_after..nb {
        if is_noret_blk[b] {
            seen_noret = true;
        } else if seen_noret {
            need_reorder = true;
            break;
        }
    }
    if !need_reorder {
        return;
    }
    let mut order = Vector::<u32>::with_capacity(nb);
    let mut remap = Vector::<u32>::new();
    fill(&mut remap, nb, m::NONE_BLK);
    for b in 0..first_after {
        remap[b] = order.len() as u32;
        order.push(b as u32);
    }
    for b in first_after..nb {
        if !is_noret_blk[b] {
            remap[b] = order.len() as u32;
            order.push(b as u32);
        }
    }
    for b in first_after..nb {
        if is_noret_blk[b] {
            remap[b] = order.len() as u32;
            order.push(b as u32);
        }
    }
    let mut new_blocks = Vector::<m::MBlock>::with_capacity(nb);
    let mut new_insts = Vector::<m::MInst>::with_capacity(mf.insts.len() + 8);
    for ni in 0..nb {
        let ob_idx = order[ni] as usize;
        let ob = mf.blocks[ob_idx];
        let lo = new_insts.len() as u32;
        let mut last_op: u8 = m::MI_NOP;
        for i in ob.lo as usize..ob.hi as usize {
            let mut ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) == 0 {
                last_op = ins.op;
                if (ins.op == m::MI_JMP || ins.op == m::MI_JCC) && ins.disp >= 0 && ins.disp as usize < nb {
                    ins.disp = remap[ins.disp as usize] as i32;
                }
            }
            new_insts.push(ins);
        }
        let s0 = if ob.succ0 as usize < nb {
            remap[ob.succ0 as usize]
        } else {
            ob.succ0
        };
        let s1 = if ob.succ1 as usize < nb {
            remap[ob.succ1 as usize]
        } else {
            ob.succ1
        };
        // Preserve implicit fallthrough if moving blocks separated `ob_idx` from `ob_idx + 1`.
        if s0 != m::NONE_BLK && s0 != (ni + 1) as u32 && last_op != m::MI_JMP && last_op != m::MI_RET && last_op != m::MI_TAILCALL && last_op != m::MI_TRAP && last_op != m::MI_JTBL {
            let mut jmp = m::minit(m::MI_JMP, 0);
            jmp.disp = s0 as i32;
            new_insts.push(jmp);
        }
        let hi = new_insts.len() as u32;
        new_blocks.push(
            m::MBlock {
                lo: lo,
                hi: hi,
                succ0: s0,
                succ1: s1,
                lir_blk: ob.lir_blk,
                freq: ob.freq,
                loop_depth: ob.loop_depth,
                flags: ob.flags,
            },
        );
    }
    for q in 0..mf.jtbls.len() {
        let jt = mf.jtbls[q];
        if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nb {
            mf.jtbls.index_mut(q).def_blk = remap[jt.def_blk as usize];
        }
        for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
            let t = mf.jt_targets[k as usize] as usize;
            if t < nb {
                mf.jt_targets[k as usize] = remap[t];
            }
        }
    }
    mf.blocks = new_blocks;
    mf.insts = new_insts;
    rebuild_vreg_defs(mf);
}

/// Run pre-RA virtual-register passes on `mf` (DCE, copy propagation, CSE, remat sinking, pressure-bounded LICM, local scheduling, commute swap, two-address copies, and shrink-wrap split).
fn pre_ra_fold_bitcast_roundtrip(mf: &mut m::MirFn) {
    let nv = mf.nvregs as usize;
    let ni = mf.insts.len();
    if nv == 0 || ni == 0 {
        return;
    }
    let mut defs = Vector::<u32>::new();
    defs.resize_default(nv);
    let mut def_at = Vector::<u32>::new();
    fill(&mut def_at, nv, m::NO_REG);
    for i in 0..ni {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        if is_vreg(ins.dst) {
            let v = (ins.dst - m::VREG_BASE) as usize;
            defs[v] += 1;
            def_at[v] = i as u32;
        }
    }
    for i in 0..ni {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 || ins.op != m::MI_FP_CVT || ins.sub != m::CVT_GP_XMM && ins.sub != m::CVT_XMM_GP {
            continue;
        }
        if !is_vreg(ins.dst) || !is_vreg(ins.src0) {
            continue;
        }
        let sv = (ins.src0 - m::VREG_BASE) as usize;
        if defs[sv] != 1 || def_at[sv] == m::NO_REG {
            continue;
        }
        let d_ins = mf.insts[def_at[sv] as usize];
        if (d_ins.fl & m::MIF_DEAD) != 0 || d_ins.op != m::MI_FP_CVT || !is_vreg(d_ins.src0) {
            continue;
        }
        let ov = (d_ins.src0 - m::VREG_BASE) as usize;
        if defs[ov] != 1 || d_ins.sz != ins.sz {
            continue;
        }
        let want_dsub = ast::pick(ins.sub == m::CVT_GP_XMM, m::CVT_XMM_GP, m::CVT_GP_XMM);
        if d_ins.sub != want_dsub {
            continue;
        }
        let dv = (ins.dst - m::VREG_BASE) as usize;
        let to_fp = ins.sub == m::CVT_GP_XMM;
        if to_fp && (mf.vreg_vec_sz[dv] > 16 || mf.vreg_vec_sz[ov] > 16) {
            continue;
        }
        let mut cp = m::minit(m::MI_COPY, ins.sz);
        cp.dst = ins.dst;
        cp.src0 = d_ins.src0;
        cp.fl = ast::pick(to_fp, m::MIF_FP, 0u16);
        cp.line_idx = ins.line_idx;
        mf.insts[i] = cp;
    }
}

pub(package) fn pre_ra_opt(mf: &mut m::MirFn, cfg: &m::MirCfg) {
    rewrite_tail_stack_args(mf);
    if mf.uses_ymm {
        if cfg.win {
            for k in 0..mf.calls.len() {
                mf.calls.index_mut(k).clob_mask |= 0xFFFFFFFF0000u64;
            }
        } else {
            for i in 0..mf.insts.len() {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) == 0 && ins.op == m::MI_CALL && (ins.fl & m::MIF_YMM_CALL) == 0 && ins.imm_idx as usize < mf.calls.len() {
                    mf.calls.index_mut(ins.imm_idx as usize).clob_mask |= 0xFFFFFFFF0000u64;
                }
            }
        }
    }
    pre_ra_fold_bitcast_roundtrip(mf);
    pre_ra_dce(mf);
    pre_ra_copy_prop(mf);
    if pre_ra_cse(mf) {
        pre_ra_copy_prop(mf);
    }
    pre_ra_kill_narrow_alias(mf);
    let nb = mf.blocks.len();
    let nv = mf.nvregs;
    let mut has_loop = false;
    let mut has_after = false;
    for b in 0..nb {
        if mf.blocks[b].loop_depth > 0 {
            has_loop = true;
        }
        if (mf.blocks[b].flags & m::MBF_AFTER) != 0 {
            has_after = true;
        }
    }
    if nb > 1 && nv > 0 {
        pre_ra_sink_remat(mf);
    }
    if has_loop && nb >= 2 && nv > 0 {
        pre_ra_licm(mf);
    }
    pre_ra_schedule(mf);
    pre_ra_commute_swap(mf);
    pre_ra_two_addr(mf);
    if has_after && nb >= 2 && nv > 0 {
        pre_ra_shrink_split(mf, cfg);
    }
    if has_after && mf.blocks.len() >= 2 {
        partition_shrink_noret(mf, cfg);
    }
}

const fn push_rd(ri: &mut gra::RaInst, r: u32) {
    if is_reg_op(r) && ri.nrd < 4 {
        ri.rd[ri.nrd as usize] = r;
        ri.nrd += 1;
    }
}

const fn push_wr(ri: &mut gra::RaInst, r: u32) {
    if is_reg_op(r) && ri.nwr < 2 {
        ri.wr[ri.nwr as usize] = r;
        ri.nwr += 1;
    }
}

/// Extract `gra::RaFunc` constraints and CFG edges (including jump-table `extra_succs`) from `mf` for `greedy_ra::solve`.
/// Populates vreg sizes (YMM/ZMM vs. 16-byte), shrink-split warm-region preferences,
/// per-block weights, and per-instruction operand/tie/clobber/copy-hint descriptors.
const fn fp_movi_is_rodata(mf: &m::MirFn, ins: m::MInst) bool {
    if ins.imm_idx == m::NO_REG || ins.imm_idx as usize >= mf.imm_pool.len() {
        return false;
    }
    let base_i = ins.imm_idx as usize;
    let nwords: usize = if ins.sz == 64 {
        8
    } else if ins.sz == 32 {
        4
    } else if ins.sz == 16 {
        2
    } else {
        1
    };
    if base_i + nwords > mf.imm_pool.len() {
        return false;
    }
    let mut all_z = true;
    let mut all_1 = nwords >= 2;
    for k in 0..nwords {
        let w = mf.imm_pool[base_i + k] as u64;
        all_z = all_z && w == 0;
        all_1 = all_1 && w == ~0u64;
    }
    return !all_z && !all_1;
}

pub(package) fn build_ra_func(mf: &m::MirFn, ra: &mut gra::RaFunc) {
    // Phase 1: populate vreg metadata, spill-slot widths, and shrink-split preferences.
    ra.clear();
    ra.nvregs = mf.nvregs;
    ra.vreg_fp.extend_copy(&mf.vreg_fp);
    ra.vreg_remat.extend_copy(&mf.vreg_remat);
    ra.vreg_def.extend_copy(&mf.vreg_def);
    if mf.has_fp && mf.nvregs > 0 {
        let nv_sz = mf.nvregs as usize;
        let has_vs = mf.vreg_vec_sz.len() == nv_sz;
        ra.vreg_size.reserve(nv_sz);
        for v in 0..nv_sz {
            if mf.vreg_fp[v] {
                let vs = if has_vs {
                    mf.vreg_vec_sz[v]
                } else {
                    0u8
                };
                ra.vreg_size.push(
                    if vs > 8 {
                        vs
                    } else {
                        8u8
                    },
                );
            } else {
                ra.vreg_size.push(8u8);
            }
        }
        // Promote any FP vreg touched by a vector/128-bit/asm instruction to >= 16 bytes
        // so scalar f32/f64 vregs safely spill at 8 bytes (`movq`) while vectors keep 16/32/64 B.
        for i in 0..mf.insts.len() {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            let wide_op = ins.op == m::MI_SIMD || ins.op == m::MI_ASM || ins.sz == 0 || ins.sz > 8 || (ins.op == m::MI_FP_ALU_RR || ins.op == m::MI_FP_ALU_RM) && ins.sub >= m::FP_PCMPEQB || ins.op == m::MI_FP_CVT && ins.sub == m::CVT_SPLAT_FP;
            if !wide_op {
                continue;
            }
            let req = if ins.sz > 16 {
                ins.sz
            } else {
                16u8
            };
            let ops: [u32; 5] = [ins.dst, ins.src0, ins.src1, ins.base, ins.idx];
            for oi in 0..5 {
                let r = ops[oi];
                if is_vreg(r) {
                    let v = (r - m::VREG_BASE) as usize;
                    if v < nv_sz && mf.vreg_fp[v] && ra.vreg_size[v] < req {
                        ra.vreg_size[v] = req;
                    }
                }
            }
        }
        for _ in 0..4 {
            let mut chg = false;
            for i in 0..mf.insts.len() {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 || ins.op != m::MI_COPY {
                    continue;
                }
                if is_vreg(ins.dst) && is_vreg(ins.src0) {
                    let vd = (ins.dst - m::VREG_BASE) as usize;
                    let vs = (ins.src0 - m::VREG_BASE) as usize;
                    if vd < nv_sz && vs < nv_sz && mf.vreg_fp[vd] && mf.vreg_fp[vs] {
                        let mx = ra.vreg_size[vd].max(ra.vreg_size[vs]);
                        if ra.vreg_size[vd] != mx {
                            ra.vreg_size[vd] = mx;
                            chg = true;
                        }
                        if ra.vreg_size[vs] != mx {
                            ra.vreg_size[vs] = mx;
                            chg = true;
                        }
                    }
                }
            }
            if !chg {
                break;
            }
        }
    }
    if mf.shrink_split && mf.nvregs > 0 {
        let nb = mf.blocks.len();
        let nv = mf.nvregs as usize;
        fill(&mut ra.vreg_no_csr, nv, false);
        let mut first_after: usize = nb;
        for b in 0..nb {
            let bk = mf.blocks[b];
            if (bk.flags & m::MBF_AFTER) != 0 {
                first_after = b;
                break;
            }
            for i in bk.lo as usize..bk.hi as usize {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if is_vreg(ins.dst) {
                    ra.vreg_no_csr[(ins.dst - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.src0) {
                    ra.vreg_no_csr[(ins.src0 - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.src1) {
                    ra.vreg_no_csr[(ins.src1 - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.base) {
                    ra.vreg_no_csr[(ins.base - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.idx) {
                    ra.vreg_no_csr[(ins.idx - m::VREG_BASE) as usize] = true;
                }
            }
        }
        // Any vreg live-in at an `after -> warm` merge target must avoid CSRs so
        // `f.leave` cannot overwrite a value carried from `after` through warm code.
        if first_after > 0 && first_after < nb {
            let mut has_after_to_warm = false;
            let mut blk_jtbl = Vector::<u32>::new();
            for b in first_after..nb {
                let bk = mf.blocks[b];
                if bk.succ0 != m::NONE_BLK && bk.succ0 as usize < first_after || bk.succ1 != m::NONE_BLK && bk.succ1 as usize < first_after {
                    has_after_to_warm = true;
                    break;
                }
            }
            if mf.jtbls.len() > 0 {
                fill(&mut blk_jtbl, nb, m::NONE_BLK);
                for b in 0..nb {
                    let bk = mf.blocks[b];
                    let mut bi = bk.hi as usize;
                    while bi > bk.lo as usize {
                        bi -= 1;
                        let ins = mf.insts[bi];
                        if (ins.fl & m::MIF_DEAD) != 0 {
                            continue;
                        }
                        if ins.op == m::MI_JTBL && ins.imm_idx as usize < mf.jtbls.len() {
                            blk_jtbl[b] = ins.imm_idx;
                            if b >= first_after {
                                let jt = mf.jtbls[ins.imm_idx as usize];
                                if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < first_after {
                                    has_after_to_warm = true;
                                } else {
                                    for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
                                        if mf.jt_targets[k as usize] as usize < first_after {
                                            has_after_to_warm = true;
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                        break;
                    }
                }
            }
            if has_after_to_warm {
                let mut cand_id = Vector::<u32>::new();
                fill(&mut cand_id, nv, m::NO_REG);
                let mut nc: usize = 0;
                for v in 0..nv {
                    if !ra.vreg_no_csr[v] {
                        cand_id[v] = nc as u32;
                        nc += 1;
                    }
                }
                if nc > 0 {
                    let words = (nc + 63) / 64;
                    if nb * words <= 16384 {
                        let mut use_bv = Vector::<u64>::new();
                        let mut def_bv = Vector::<u64>::new();
                        let mut in_bv = Vector::<u64>::new();
                        fill(&mut use_bv, nb * words, 0u64);
                        fill(&mut def_bv, nb * words, 0u64);
                        fill(&mut in_bv, nb * words, 0u64);
                        for b in 0..nb {
                            let bk = mf.blocks[b];
                            let base = b * words;
                            for i in bk.lo as usize..bk.hi as usize {
                                let ins = mf.insts[i];
                                if (ins.fl & m::MIF_DEAD) != 0 {
                                    continue;
                                }
                                let rds: [u32; 4] = [ins.src0, ins.src1, ins.base, ins.idx];
                                for rk in 0..4usize {
                                    if is_vreg(rds[rk]) {
                                        let cid = cand_id[(rds[rk] - m::VREG_BASE) as usize];
                                        if cid != m::NO_REG {
                                            let w = (cid / 64) as usize;
                                            let mbit = 1u64 << (cid & 63) as u64;
                                            if (def_bv[base + w] & mbit) == 0 {
                                                use_bv[base + w] |= mbit;
                                            }
                                        }
                                    }
                                }
                                if is_vreg(ins.dst) {
                                    let cid = cand_id[(ins.dst - m::VREG_BASE) as usize];
                                    if cid != m::NO_REG {
                                        def_bv[base + (cid / 64) as usize] |= 1u64 << (cid & 63) as u64;
                                    }
                                }
                            }
                            for w in 0..words {
                                in_bv[base + w] = use_bv[base + w];
                            }
                        }
                        for _iter in 0..nb + 2 {
                            let mut chg = false;
                            let mut b = nb;
                            while b > 0 {
                                b -= 1;
                                let base = b * words;
                                let bk = mf.blocks[b];
                                let s0 = bk.succ0;
                                let s1 = bk.succ1;
                                let jt_idx = if blk_jtbl.len() == nb {
                                    blk_jtbl[b]
                                } else {
                                    m::NONE_BLK
                                };
                                for w in 0..words {
                                    let mut out_w: u64 = 0;
                                    if s0 != m::NONE_BLK && s0 as usize < nb {
                                        out_w |= in_bv[s0 as usize * words + w];
                                    }
                                    if s1 != m::NONE_BLK && s1 as usize < nb {
                                        out_w |= in_bv[s1 as usize * words + w];
                                    }
                                    if jt_idx != m::NONE_BLK {
                                        let jt = mf.jtbls[jt_idx as usize];
                                        if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nb {
                                            out_w |= in_bv[jt.def_blk as usize * words + w];
                                        }
                                        for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
                                            let t = mf.jt_targets[k as usize] as usize;
                                            if t < nb {
                                                out_w |= in_bv[t * words + w];
                                            }
                                        }
                                    }
                                    let ni_w = use_bv[base + w] | out_w & ~def_bv[base + w];
                                    if ni_w != in_bv[base + w] {
                                        in_bv[base + w] = ni_w;
                                        chg = true;
                                    }
                                }
                            }
                            if !chg {
                                break;
                            }
                        }
                        let mut live_w = Vector::<u64>::new();
                        fill(&mut live_w, words, 0u64);
                        for b in first_after..nb {
                            let bk = mf.blocks[b];
                            if bk.succ0 != m::NONE_BLK && bk.succ0 as usize < first_after {
                                for w in 0..words {
                                    live_w[w] |= in_bv[bk.succ0 as usize * words + w];
                                }
                            }
                            if bk.succ1 != m::NONE_BLK && bk.succ1 as usize < first_after {
                                for w in 0..words {
                                    live_w[w] |= in_bv[bk.succ1 as usize * words + w];
                                }
                            }
                            if blk_jtbl.len() == nb && blk_jtbl[b] != m::NONE_BLK {
                                let jt = mf.jtbls[blk_jtbl[b] as usize];
                                if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < first_after {
                                    for w in 0..words {
                                        live_w[w] |= in_bv[jt.def_blk as usize * words + w];
                                    }
                                }
                                for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
                                    let t = mf.jt_targets[k as usize] as usize;
                                    if t < first_after {
                                        for w in 0..words {
                                            live_w[w] |= in_bv[t * words + w];
                                        }
                                    }
                                }
                            }
                        }
                        for v in 0..nv {
                            let cid = cand_id[v];
                            if cid != m::NO_REG && (live_w[(cid / 64) as usize] >> (cid & 63) as u64 & 1u64) != 0 {
                                ra.vreg_no_csr[v] = true;
                            }
                        }
                    } else {
                        for b in first_after..nb {
                            let bk = mf.blocks[b];
                            for i in bk.lo as usize..bk.hi as usize {
                                let ins = mf.insts[i];
                                if (ins.fl & m::MIF_DEAD) != 0 {
                                    continue;
                                }
                                if is_vreg(ins.dst) {
                                    ra.vreg_no_csr[(ins.dst - m::VREG_BASE) as usize] = true;
                                }
                                if is_vreg(ins.src0) {
                                    ra.vreg_no_csr[(ins.src0 - m::VREG_BASE) as usize] = true;
                                }
                                if is_vreg(ins.src1) {
                                    ra.vreg_no_csr[(ins.src1 - m::VREG_BASE) as usize] = true;
                                }
                                if is_vreg(ins.base) {
                                    ra.vreg_no_csr[(ins.base - m::VREG_BASE) as usize] = true;
                                }
                                if is_vreg(ins.idx) {
                                    ra.vreg_no_csr[(ins.idx - m::VREG_BASE) as usize] = true;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if mf.nvregs > 0 {
        let mut any_no_upper = false;
        for i in 0..mf.insts.len() {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if m::inst_forbids_upper_xmm(mf, &ins) {
                if !any_no_upper {
                    fill(&mut ra.vreg_no_upper, mf.nvregs as usize, false);
                    any_no_upper = true;
                }
                if is_vreg(ins.dst) {
                    ra.vreg_no_upper[(ins.dst - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.src0) {
                    ra.vreg_no_upper[(ins.src0 - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.src1) {
                    ra.vreg_no_upper[(ins.src1 - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.base) {
                    ra.vreg_no_upper[(ins.base - m::VREG_BASE) as usize] = true;
                }
                if is_vreg(ins.idx) {
                    ra.vreg_no_upper[(ins.idx - m::VREG_BASE) as usize] = true;
                }
            }
        }
    }
    // Phase 2: translate MIR blocks and per-instruction register reads/writes,
    // two-address operand ties, fixed-register constraints, and call clobbers.
    for b in 0..mf.blocks.len() {
        let bk = mf.blocks[b];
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
        if (ins.fl & m::MIF_TIED) != 0 {
            ri.fl |= gra::RAF_TIED;
        }
        if (ins.fl & m::MIF_FP) != 0 {
            ri.fl |= gra::RAF_FP;
        }
        if (ins.fl & m::MIF_REMAT) != 0 {
            ri.fl |= gra::RAF_REMAT;
        }
        if (ins.fl & m::MIF_DEAD) != 0 {
            ri.fl |= gra::RAF_DEAD;
        }
        if (ins.fl & m::MIF_VOLATILE) != 0 {
            ri.fl |= gra::RAF_VOLATILE;
        }
        if (ins.fl & m::MIF_WFLAGS) != 0 {
            ri.fl |= gra::RAF_WFLAGS;
        }
        if (ins.fl & m::MIF_RFLAGS) != 0 {
            ri.fl |= gra::RAF_RFLAGS;
        }
        if (ins.fl & m::MIF_NO_COALESCE) != 0 {
            ri.fl |= gra::RAF_NO_COALESCE;
        }
        if (ins.fl & m::MIF_EARLY_CLOB) != 0 {
            ri.fl |= gra::RAF_EARLY_CLOB;
        }
        switch ins.op {
            m::MI_NOP | m::MI_TRAP | m::MI_JMP | m::MI_JCC => {
                if ins.op != m::MI_NOP {
                    ri.fl |= gra::RAF_BRANCH;
                }
            },
            m::MI_COPY => {
                ri.fl |= gra::RAF_COPY;
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                if ri.nrd == 1 && is_vreg(ri.rd[0]) {
                    ri.fold_idx = 0;
                }
            },
            m::MI_MOVI | m::MI_FP_MOVI | m::MI_SETCC | m::MI_SPILL_LD => {
                push_wr(&mut ri, ins.dst);
                if ins.op == m::MI_MOVI && (ins.fl & m::MIF_REMAT) != 0 && ins.sz == 8 && ins.imm_idx as usize < mf.imm_pool.len() {
                    let v64 = mf.imm_pool[ins.imm_idx as usize];
                    if v64 < -2147483648i64 || v64 > 4294967295i64 {
                        ri.fl |= gra::RAF_REMAT_HEAVY;
                    }
                } else if ins.op == m::MI_FP_MOVI && (ins.fl & m::MIF_REMAT) != 0 && fp_movi_is_rodata(mf, ins) {
                    ri.fl |= gra::RAF_REMAT_HEAVY;
                }
            },
            m::MI_SYMADDR => {
                push_wr(&mut ri, ins.dst);
                if (ins.fl & m::MIF_REMAT) != 0 {
                    ri.fl |= gra::RAF_REMAT_HEAVY;
                }
                if ins.sub == 1 {
                    ri.clob |= 1u64 << x::R10 as u64;
                }
            },
            m::MI_MOVSX | m::MI_MOVZX => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                if (ri.fl & gra::RAF_TIED) == 0 && ri.nrd == 1 && is_vreg(ri.rd[0]) {
                    ri.fold_idx = 0;
                }
            },
            m::MI_MOVSX_M | m::MI_MOVZX_M | m::MI_LOAD | m::MI_FP_LOAD | m::MI_LEA => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.base);
                push_rd(&mut ri, ins.idx);
                if (ins.fl & m::MIF_REMAT) != 0 && ins.base == m::MEM_FB && (ins.op == m::MI_LOAD || ins.op == m::MI_FP_LOAD) {
                    ri.fl |= gra::RAF_REMAT_HEAVY;
                }
            },
            m::MI_STORE | m::MI_FP_STORE => {
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.base);
                push_rd(&mut ri, ins.idx);
            },
            m::MI_STOREI | m::MI_RMW_MI => {
                push_rd(&mut ri, ins.base);
                push_rd(&mut ri, ins.idx);
            },
            m::MI_RMW_MR => {
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.base);
                push_rd(&mut ri, ins.idx);
            },
            m::MI_SPILL_ST => {
                push_rd(&mut ri, ins.src0);
            },
            m::MI_ALU_RR => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
                if ri.nrd >= 2 && is_vreg(ri.rd[1]) {
                    ri.fold_idx = 1;
                } else if (ri.fl & gra::RAF_TIED) == 0 && is_comm_alu_sub(ins.sub) && ri.nrd >= 1 && is_vreg(ri.rd[0]) {
                    ri.fold_idx = 0;
                }
            },
            m::MI_ALU_RI | m::MI_UNARY | m::MI_SHIFT_RI | m::MI_IMUL_RRI => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
            },
            m::MI_BIT => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                if ins.sub == m::BIT_POPCNT && (ins.fl & m::MIF_EARLY_CLOB) != 0 {
                    ri.clob |= bit(x::R10) | bit(x::R11);
                    ri.fl |= gra::RAF_EARLY_CLOB;
                }
            },
            m::MI_FP_CVT => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                if (ins.sub == m::CVT_F2SI || ins.sub == m::CVT_F2UI) && ins.disp != 0 {
                    ri.clob |= 1u64 << x::R11 as u64;
                }
                if ins.sub == m::CVT_SI2F && ins.scale < 4 || ins.sub == m::CVT_UI2F && ins.scale < 8 {
                    ri.clob |= bit(x::R10);
                } else if ins.sub == m::CVT_UI2F && ins.scale == 8 {
                    ri.clob |= bit(x::R10) | bit(x::R11);
                    ri.fl |= gra::RAF_EARLY_CLOB;
                } else if ins.sub == m::CVT_F2UI && ins.sz == 8 {
                    ri.clob |= 1u64 << (m::FP_BASE + xsimd::SV0) as u64;
                    ri.fl |= gra::RAF_EARLY_CLOB;
                }
            },
            m::MI_SHX => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
            },
            m::MI_ALU_RM | m::MI_IMUL_RM | m::MI_CMOV_RM | m::MI_FP_ALU_RM => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.base);
                push_rd(&mut ri, ins.idx);
            },
            m::MI_CMP_RR => {
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
                if ri.nrd >= 2 && is_vreg(ri.rd[1]) {
                    ri.fold_idx = 1;
                }
            },
            m::MI_TEST_RR => {
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
                if ri.nrd >= 2 && ins.src0 != ins.src1 && is_vreg(ri.rd[1]) {
                    ri.fold_idx = 1;
                }
            },
            m::MI_CMP_RI | m::MI_TEST_RI => {
                push_rd(&mut ri, ins.src0);
                if ri.nrd >= 1 && is_vreg(ri.rd[0]) && ins.imm_idx != m::NO_REG {
                    ri.fold_idx = 0;
                }
            },
            m::MI_BT_RR => {
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
            },
            m::MI_BT_RI => {
                push_rd(&mut ri, ins.src0);
            },
            m::MI_CMP_RM | m::MI_TEST_RM | m::MI_FP_CMP_RM => {
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.base);
                push_rd(&mut ri, ins.idx);
            },
            m::MI_SHIFT_CL => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, x::RCX);
            },
            m::MI_IMUL_RR | m::MI_CMOV_RR => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
                if ri.nrd >= 2 && is_vreg(ri.rd[1]) {
                    ri.fold_idx = 1;
                }
            },
            m::MI_IDIV => {
                if ins.src0 != m::NO_REG {
                    push_rd(&mut ri, ins.src0);
                } else {
                    push_rd(&mut ri, ins.base);
                    push_rd(&mut ri, ins.idx);
                }
                ri.fix_rd |= bit(x::RAX);
                ri.fix_wr |= bit(x::RAX) | bit(x::RDX);
                ri.clob = bit(x::RAX) | bit(x::RDX);
                if ins.sub != m::DIV_UMUL && ins.sub != m::DIV_SMUL {
                    ri.fl |= gra::RAF_EARLY_CLOB;
                }
            },
            m::MI_FP_ALU_RR => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
                if ins.sub == m::FP_ROUND {
                    ri.clob |= 1u64 << (m::FP_BASE + xsimd::SV0) as u64;
                } else if ins.sub <= m::FP_DIV && ri.nrd >= 2 && is_vreg(ri.rd[1]) {
                    ri.fold_idx = 1;
                } else if ins.sub == m::FP_SQRT && (ri.fl & gra::RAF_TIED) == 0 && ri.nrd >= 1 && is_vreg(ri.rd[0]) {
                    ri.fold_idx = 0;
                }
            },
            m::MI_FP_CMP_RR => {
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
                if ri.nrd >= 2 && is_vreg(ri.rd[1]) {
                    ri.fold_idx = 1;
                }
            },
            m::MI_CALL | m::MI_TAILCALL => {
                ri.fl |= gra::RAF_CALL;
                if ins.op == m::MI_TAILCALL {
                    ri.fl |= gra::RAF_BRANCH;
                }
                let mc = mf.calls[ins.imm_idx as usize];
                if mc.is_indirect {
                    push_rd(&mut ri, ins.src0);
                }
                ri.fix_rd = mc.arg_mask & gra::PHYS_MASK;
                ri.fix_wr = mc.ret_mask & gra::PHYS_MASK;
                ri.clob = mc.clob_mask | mc.arg_mask | mc.ret_mask;
            },
            m::MI_JTBL => {
                ri.fl |= gra::RAF_BRANCH;
                push_rd(&mut ri, ins.src0);
                ri.clob = bit(x::R10) | bit(x::R11);
            },
            m::MI_FENCE => {
                ri.fl |= gra::RAF_VOLATILE;
            },
            m::MI_FMA => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
                push_rd(&mut ri, ins.base);
            },
            m::MI_CANARY_ST => {
                ri.fl |= gra::RAF_VOLATILE;
                ri.clob = bit(x::R11);
            },
            m::MI_ASM => {
                if ins.sub == 1 {
                    push_wr(&mut ri, ins.dst);
                    push_rd(&mut ri, ins.src0);
                    push_rd(&mut ri, ins.src1);
                } else {
                    ri.fl |= gra::RAF_VOLATILE;
                    let ma = &mf.asms[ins.imm_idx as usize];
                    ri.fix_rd = ma.in_mask & gra::PHYS_MASK;
                    ri.fix_wr = ma.out_mask & gra::PHYS_MASK;
                    ri.clob = ma.clob_mask | ma.in_mask | ma.out_mask;
                }
            },
            m::MI_SIMD => {
                push_wr(&mut ri, ins.dst);
                push_rd(&mut ri, ins.src0);
                push_rd(&mut ri, ins.src1);
                push_rd(&mut ri, ins.base);
                push_rd(&mut ri, ins.idx);
                let ms = &mf.simds[ins.imm_idx as usize];
                ri.clob = ms.clob;
                if ms.clob != 0 && (ins.fl & m::MIF_TIED) == 0 {
                    ri.fl |= gra::RAF_EARLY_CLOB;
                }
            },
            m::MI_SYS => {
                ri.fl |= gra::RAF_VOLATILE;
                let s = ins.sub as u16;
                if sys_is_prefetch(s) || s == SYS_FPSAVE {
                    push_rd(&mut ri, ins.src0);
                } else if s == SYS_GSLOAD {
                    push_wr(&mut ri, ins.dst);
                    push_rd(&mut ri, ins.src0);
                } else if s == SYS_GSSTORE {
                    push_rd(&mut ri, ins.src0);
                    push_rd(&mut ri, ins.src1);
                } else if s == SYS_CYCLES || s == SYS_XGETBV {
                    if s == SYS_XGETBV {
                        ri.fix_rd = bit(x::RCX);
                    }
                    ri.fix_wr = bit(x::RDX);
                    ri.clob = bit(x::RAX) | bit(x::RDX);
                } else if s == SYS_CPUID {
                    push_rd(&mut ri, ins.src0);
                    ri.fix_rd = bit(x::RAX) | bit(x::RCX);
                    ri.clob = bit(x::RAX) | bit(x::RCX) | bit(x::RDX) | bit(x::R10) | bit(x::R11);
                }
            },
            m::MI_ATOMIC => {
                ri.fl |= gra::RAF_VOLATILE;
                if ins.sub == m::AT_XCHG || ins.sub == m::AT_XADD {
                    push_wr(&mut ri, ins.dst);
                    push_rd(&mut ri, ins.src0);
                    push_rd(&mut ri, ins.base);
                    push_rd(&mut ri, ins.idx);
                } else if ins.sub == m::AT_CAS {
                    push_rd(&mut ri, ins.src0);
                    push_rd(&mut ri, ins.base);
                    push_rd(&mut ri, ins.idx);
                    ri.fix_rd = bit(x::RAX);
                    ri.fix_wr = bit(x::RAX);
                    ri.clob = bit(x::RAX);
                } else {
                    push_rd(&mut ri, ins.src0);
                    push_rd(&mut ri, ins.base);
                    push_rd(&mut ri, ins.idx);
                }
            },
            m::MI_RET => {
                ri.fl |= gra::RAF_BRANCH;
                ri.fix_rd = mf.ret_mask & gra::PHYS_MASK;
                ri.clob = mf.ret_mask;
            },
            _ => {},
        }
        // Two-address tied operand 0 must never spill-fold because `dst` writes back to it.
        if (ri.fl & gra::RAF_TIED) != 0 && ri.fold_idx == 0 {
            ri.fold_idx = -1;
        }
        ra.insts.push(ri);
    }
    // Phase 3: attach indirect jump-table targets as `extra_succs` for liveness.
    if mf.jtbls.len() != 0 {
        let nb = mf.blocks.len();
        ra.extra_succ_off.reserve(nb);
        ra.extra_succ_len.reserve(nb);
        let mut seen = Vector::<bool>::new();
        seen.resize_default(nb);
        for bi in 0..nb {
            let off = ra.extra_succs.len() as u32;
            let bk = mf.blocks[bi];
            if bk.hi > bk.lo {
                let last = mf.insts[bk.hi as usize - 1];
                if last.op == m::MI_JTBL && last.imm_idx as usize < mf.jtbls.len() {
                    let jt = mf.jtbls[last.imm_idx as usize];
                    let lo = jt.tgt_lo as usize;
                    let hi = lo + jt.tgt_len as usize;
                    for k in lo..hi {
                        let t = mf.jt_targets[k];
                        if t != m::NONE_BLK && t as usize < nb && !seen[t as usize] {
                            seen[t as usize] = true;
                            ra.extra_succs.push(t);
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
