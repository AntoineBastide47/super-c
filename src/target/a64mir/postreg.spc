// ARM64 MIR load/store pairing, local scheduling, postreg CSE, shrink-wrap analysis, and outliner.
import ast::ast as ast;
import codegen::postreg as pr;
import target::a64 as a;
import target::a64mir::core as *;
import target::a64mir::peephole as *;

const fn try_fold_ldst_off(w: u32, x_d: u32, x_base: u32, imm1: i32, fp_delta: i32) (bool, u32, bool) {
    let (sok, sm, sload, srt, srn, soff) = decode_single_ldst(w);
    if sok && srn == x_d && (sload || sm >= a::M_VB || srt != x_d) {
        let noff = imm1 as i64 + soff as i64;
        if a::uimm_fits(sm, noff) {
            return (true, a::ldst_uimm(sm, sload, srt, x_base, noff as u32), false);
        }
        if noff >= -256 && noff <= 255 {
            return (true, a::ldst_unscaled(sm, sload, srt, x_base, noff as i32), false);
        }
        if x_base == a::SP && fp_delta > 0 {
            let foff = noff - fp_delta as i64;
            if foff >= -256 && foff <= 255 {
                return (true, a::ldst_unscaled(sm, sload, srt, a::FP, foff as i32), true);
            }
        }
        return (false, 0, false);
    }
    let (pok, pm, pload, prt1, prt2, prn, poff) = decode_pair_ldst(w);
    if pok && prn == x_d && (pload || pm >= a::M_VB || prt1 != x_d && prt2 != x_d) {
        let noff = imm1 as i64 + poff as i64;
        let sc = 1i64 << a::msize(pm) as i64;
        if noff % sc == 0 && noff / sc >= -64 && noff / sc <= 63 {
            return (true, a::ldstp(pm, pload, 2, prt1, prt2, x_base, noff as i32), false);
        }
        if x_base == a::SP && fp_delta > 0 {
            let foff = noff - fp_delta as i64;
            if foff % sc == 0 && foff / sc >= -64 && foff / sc <= 63 && (!pload || pm >= a::M_VB || prt1 != a::FP && prt2 != a::FP) {
                return (true, a::ldstp(pm, pload, 2, prt1, prt2, a::FP, foff as i32), true);
            }
        }
    }
    let is_add2 = (w & 0xFF800000) == 0x91000000;
    let is_sub2 = (w & 0xFF800000) == 0xD1000000;
    if (is_add2 || is_sub2) && (w >> 5 & 31) == x_d && (w & 31) < 31 {
        let sh2 = (w >> 22 & 1) != 0;
        let mag2 = ((w >> 10 & 0xFFF) << ast::pick(sh2, 12u32, 0u32)) as i64;
        let imm2 = ast::pick(is_sub2, -mag2, mag2);
        let sum = imm1 as i64 + imm2;
        let rd2 = w & 31;
        if sum == 0 {
            if x_base == a::SP {
                return (true, a::mov_sp(rd2, a::SP), false);
            }
            return (true, a::mov_reg(true, rd2, x_base), false);
        }
        if sum > 0 && sum <= 0xFFF {
            return (true, a::add_imm(true, rd2, x_base, sum as u32), false);
        }
        if sum > 0 && (sum & 0xFFF) == 0 && sum >> 12 <= 0xFFF {
            return (true, a::addsub_imm(true, 0, false, rd2, x_base, (sum >> 12) as u32, true), false);
        }
        if sum < 0 && -sum <= 0xFFF && x_base < 31 {
            return (true, a::sub_imm(true, rd2, x_base, (-sum) as u32), false);
        }
        if sum < 0 && (-sum & 0xFFF) == 0 && -sum >> 12 <= 0xFFF && x_base < 31 {
            return (true, a::addsub_imm(true, 1, false, rd2, x_base, (-sum >> 12) as u32, true), false);
        }
    }
    return (false, 0, false);
}

// Fold dead `add reg, base, #imm` address computations into immediate offsets
// of subsequent loads/stores within `[lo, hi)` (or rebase out-of-range SP
// offsets via `FP` when `fp_delta != 0`). Kills the address `add` once every
// consumer within the segment is rewritten and `reg` is dead at `hi`.
fn pass4_fold_add_ldst(
    insts: &mut Vector<MInst>,
    lo: usize,
    hi: usize,
    live_at_hi: u64,
    fp_delta: i32,
    used_fp: &mut bool,
    stats: &mut MirStats,
) bool {
    let mut changed = false;
    for i in lo..hi {
        let mi = insts[i];
        if (mi.fl & (MF_DEAD | MF_PIN)) != 0 {
            continue;
        }
        if fp_delta > 0 && mi.op == MO_MOVK && mi.sub == 2 && mi.dst < 31 {
            let x_d = mi.dst as u32;
            let hw = mi.w >> 21 & 3;
            if hw > 1 {
                continue;
            }
            let off_u = (mi.w >> 5 & 0xFFFF) as u64 << (hw * 16) as u64;
            let foff = off_u as i64 - fp_delta as i64;
            if foff >= -256 && foff <= 255 {
                let dbit = gbit(x_d, false);
                let mut folded_any = false;
                let mut any_unfolded = false;
                let mut d_ovw = false;
                for j in i + 1..hi {
                    let mj = insts[j];
                    if (mj.fl & MF_DEAD) != 0 {
                        continue;
                    }
                    if (mj.wr & SP_BIT) != 0 {
                        for k in j..hi {
                            let mk = insts[k];
                            if (mk.fl & MF_DEAD) != 0 {
                                continue;
                            }
                            if (mk.rd & dbit) != 0 {
                                any_unfolded = true;
                                break;
                            }
                            if (mk.wr & dbit) != 0 {
                                d_ovw = true;
                                break;
                            }
                        }
                        break;
                    }
                    if (mj.rd & dbit) != 0 {
                        let is_reg_sp = (mj.fl & (MF_PIN | MF_WB)) == 0 && (mj.op == MO_LDR || mj.op == MO_STR) && mj.sub == MS_REG && (mj.w & 0x3B20FC00) == 0x38206800 && mj.rn == a::SP as u8 && mj.rm == x_d as u8 && (mj.op == MO_LDR || mj.sz >= a::M_VB as u8 || mj.dst as u32 != x_d);
                        if is_reg_sp {
                            let nw = a::ldst_unscaled(mj.sz, mj.op == MO_LDR, mj.dst, a::FP, foff as i32);
                            insts[j] = decode_minst(nw, mj.src, false);
                            *used_fp = true;
                            folded_any = true;
                            changed = true;
                            if (insts[j].wr & dbit) != 0 {
                                d_ovw = true;
                                break;
                            }
                            continue;
                        }
                        any_unfolded = true;
                    }
                    if (mj.wr & dbit) != 0 {
                        d_ovw = true;
                        break;
                    }
                }
                if folded_any && !any_unfolded && (d_ovw || (live_at_hi & dbit) == 0) {
                    insts.index_mut(i).fl |= MF_DEAD;
                    stats.idx_fold += 1;
                    changed = true;
                }
            }
            continue;
        }
        let is_add = (mi.w & 0xFF800000) == 0x91000000;
        let is_sub = (mi.w & 0xFF800000) == 0xD1000000;
        if !is_add && !is_sub {
            continue;
        }
        let x_d = mi.w & 31;
        let x_base = mi.w >> 5 & 31;
        let sh = (mi.w >> 22 & 1) != 0;
        let mag = ((mi.w >> 10 & 0xFFF) << ast::pick(sh, 12u32, 0u32)) as i32;
        let imm1 = ast::pick(is_sub, -mag, mag);
        if x_d >= 31 || imm1 == 0 {
            continue;
        }
        let dbit = gbit(x_d, false);
        let bbit = gbit(x_base, true);
        if x_d != x_base {
            let mut folded_any = false;
            let mut any_unfolded = false;
            let mut d_ovw = false;
            for j in i + 1..hi {
                let mj = insts[j];
                if (mj.fl & MF_DEAD) != 0 {
                    continue;
                }
                if (mj.wr & bbit) != 0 {
                    for k in j..hi {
                        let mk = insts[k];
                        if (mk.fl & MF_DEAD) != 0 {
                            continue;
                        }
                        if (mk.rd & dbit) != 0 {
                            any_unfolded = true;
                            break;
                        }
                        if (mk.wr & dbit) != 0 {
                            d_ovw = true;
                            break;
                        }
                    }
                    break;
                }
                if (mj.rd & dbit) != 0 {
                    if (mj.fl & (MF_PIN | MF_WB)) == 0 {
                        let (fok, nw, ffp) = try_fold_ldst_off(mj.w, x_d, x_base, imm1, fp_delta);
                        if fok {
                            insts[j] = decode_minst(nw, mj.src, false);
                            if ffp {
                                *used_fp = true;
                            }
                            folded_any = true;
                            changed = true;
                            if (insts[j].wr & dbit) != 0 {
                                d_ovw = true;
                                break;
                            }
                            continue;
                        }
                    }
                    any_unfolded = true;
                }
                if (mj.wr & dbit) != 0 {
                    d_ovw = true;
                    break;
                }
            }
            if folded_any && !any_unfolded && (d_ovw || (live_at_hi & dbit) == 0) {
                insts.index_mut(i).fl |= MF_DEAD;
                stats.idx_fold += 1;
                changed = true;
            }
        } else {
            let mut can = true;
            let mut count: u32 = 0;
            let mut d_ovw = false;
            let mut stop = hi;
            for j in i + 1..hi {
                let mj = insts[j];
                if (mj.fl & MF_DEAD) != 0 {
                    continue;
                }
                if (mj.rd & dbit) != 0 {
                    if (mj.fl & (MF_PIN | MF_WB)) != 0 {
                        can = false;
                        break;
                    }
                    let (fok, _, _) = try_fold_ldst_off(mj.w, x_d, x_base, imm1, fp_delta);
                    if !fok {
                        can = false;
                        break;
                    }
                    count += 1;
                }
                if (mj.wr & dbit) != 0 {
                    d_ovw = true;
                    stop = j + 1;
                    break;
                }
            }
            if can && count != 0 && (d_ovw || (live_at_hi & dbit) == 0) {
                for j in i + 1..stop {
                    let mj = insts[j];
                    if (mj.fl & MF_DEAD) != 0 || (mj.rd & dbit) == 0 {
                        continue;
                    }
                    let (_, nw, ffp) = try_fold_ldst_off(mj.w, x_d, x_base, imm1, fp_delta);
                    insts[j] = decode_minst(nw, mj.src, false);
                    if ffp {
                        *used_fp = true;
                    }
                }
                insts.index_mut(i).fl |= MF_DEAD;
                stats.idx_fold += 1;
                changed = true;
            }
        }
    }
    return changed;
}

fn pass4_zero_runs(insts: &mut Vector<MInst>, lo: usize, hi: usize, live_at_hi: u64, stats: &mut MirStats) bool {
    let mut changed = false;
    let mut i = lo;
    while i < hi {
        let mi = insts[i];
        if (mi.fl & (MF_PIN | MF_DEAD | MF_WB | MF_STORE)) != MF_STORE {
            i += 1;
            continue;
        }
        let (ok0, m0, ld0, r0, rn0, off0) = decode_single_ldst(mi.w);
        if !ok0 || ld0 || m0 != a::M_X || r0 != 31 {
            i += 1;
            continue;
        }
        let mut idxs: [usize; 32] = [0; 32];
        idxs[0] = i;
        let mut cnt: usize = 1;
        let mut step: i32 = 0;
        let mut j = i + 1;
        while j < hi && cnt < 32 {
            let mj = insts[j];
            if (mj.fl & MF_DEAD) != 0 {
                j += 1;
                continue;
            }
            if (mj.fl & (MF_PIN | MF_WB | MF_STORE)) != MF_STORE {
                break;
            }
            let (ok1, m1, ld1, r1, rn1, off1) = decode_single_ldst(mj.w);
            if !ok1 || ld1 || m1 != a::M_X || r1 != 31 || rn1 != rn0 {
                break;
            }
            let prev_off = off0 + step * (cnt as i32 - 1);
            if cnt == 1 {
                if off1 == off0 + 8 {
                    step = 8;
                } else if off1 == off0 - 8 {
                    step = -8;
                } else {
                    break;
                }
            } else if off1 != prev_off + step {
                break;
            }
            idxs[cnt] = j;
            cnt += 1;
            j += 1;
        }
        if cnt < 4 {
            i += 1;
            continue;
        }
        let desc = step < 0;
        let min_off = ast::pick(desc, off0 - 8 * (cnt as i32 - 1), off0);
        let skip_first = (min_off & 15) == 8;
        let start_k: usize = ast::pick(skip_first && !desc, 1usize, 0usize);
        let rem = cnt - skip_first as usize;
        let quads = rem / 4;
        if quads == 0 {
            i = j;
            continue;
        }
        let q_off = min_off + ast::pick(skip_first, 8i32, 0i32);
        let mut v31_read = false;
        let mut v31_ovw = false;
        let v31b = vbit(31);
        for k in j..hi {
            let mk = insts[k];
            if (mk.fl & MF_DEAD) == 0 {
                if (mk.rd & v31b) != 0 {
                    v31_read = true;
                    break;
                }
                if (mk.wr & v31b) != 0 {
                    v31_ovw = true;
                    break;
                }
            }
        }
        if v31_read || !v31_ovw && (live_at_hi & v31b) != 0 {
            i = j;
            continue;
        }
        let near = (q_off & 15) == 0 && q_off >= -1024 && q_off + 32 * (quads as i32 - 1) <= 1008;
        let mut use_rebase = false;
        if !near && quads >= 2 && rn0 != a::IP1 && q_off >= 0 && q_off < 4096 {
            let ip1b = gbit(a::IP1, false);
            let mut ip1_used = false;
            let mut ip1_ovw = false;
            for k in j..hi {
                let mk = insts[k];
                if (mk.fl & MF_DEAD) != 0 {
                    continue;
                }
                if (mk.rd & ip1b) != 0 {
                    ip1_used = true;
                    break;
                }
                if (mk.wr & ip1b) != 0 {
                    ip1_ovw = true;
                    break;
                }
            }
            use_rebase = !ip1_used && (ip1_ovw || (live_at_hi & ip1b) == 0);
        }
        if !near && !use_rebase {
            i = j;
            continue;
        }
        let used_start = if desc {
            cnt - skip_first as usize - quads * 4
        } else {
            start_k
        };
        let used_end = used_start + quads * 4;
        let mut wpos = used_start;
        let (qb, qo) = if near {
            (rn0, q_off)
        } else {
            let s0 = idxs[wpos];
            insts[s0] = decode_minst(a::add_imm(true, a::IP1, rn0, q_off as u32), insts[s0].src, false);
            wpos += 1;
            (a::IP1, 0i32)
        };
        let sv = idxs[wpos];
        insts[sv] = decode_minst(0x6F00E41F, insts[sv].src, false);
        wpos += 1;
        for q in 0..quads {
            let sq = idxs[wpos];
            insts[sq] = decode_minst(a::ldstp(a::M_VQ, false, 2, 31, 31, qb, qo + 32 * q as i32), insts[sq].src, false);
            wpos += 1;
        }
        while wpos < used_end {
            insts.index_mut(idxs[wpos]).fl |= MF_DEAD;
            wpos += 1;
        }
        stats.ldp_pair += quads as u64 * 2;
        changed = true;
        i = j;
    }
    return changed;
}

// Hoist repeated out-of-range `SP`-relative address materializations
// (`add tmp, sp, #imm` + load/store) in `[lo, hi)` so adjacent accesses within
// one 4 KiB window share a single base register instead of recomputing it per access.
fn pass4_hoist_sp_oob(
    insts: &mut Vector<MInst>,
    lo: usize,
    hi: usize,
    live_at_hi: u64,
    fp_delta: i32,
    stats: &mut MirStats,
) bool {
    let mut changed = false;
    let mut pi: [usize; 16] = [0; 16];
    let mut pj: [usize; 16] = [0; 16];
    let mut pld: [bool; 16] = [false; 16];
    let mut pr1: [u32; 16] = [0; 16];
    let mut pr2: [u32; 16] = [0; 16];
    let mut poff: [i32; 16] = [0; 16];
    let mut pmode: [u8; 16] = [0; 16];
    let mut np: usize = 0;

    let mut i = lo;
    while i < hi && np < 16 {
        let mi = insts[i];
        if (mi.fl & (MF_PIN | MF_DEAD | MF_WB)) != 0 {
            i += 1;
            continue;
        }
        let (ok1, m1, load1, r1, rn1, off1) = decode_single_ldst(mi.w);
        if !ok1 || m1 != a::M_X || rn1 != a::SP || off1 <= 504 || (off1 & 7) != 0 {
            i += 1;
            continue;
        }
        let r1b = gbit(r1, false);
        let mut found_j = false;
        let mut live_seen: u32 = 0;
        let mut j = i + 1;
        while j < hi && live_seen < 12 {
            if (insts[j].fl & MF_DEAD) != 0 {
                j += 1;
                continue;
            }
            live_seen += 1;
            if (insts[j].fl & MF_PIN) != 0 {
                break;
            }
            if (insts[j].fl & MF_WB) == 0 {
                let (ok2, m2, load2, r2, rn2, off2) = decode_single_ldst(insts[j].w);
                if ok2 && m2 == a::M_X && load2 == load1 && rn2 == a::SP && (off2 == off1 + 8 || off2 == off1 - 8) {
                    let lo_off = ast::pick(off1 < off2, off1, off2);
                    let load_ok = !load1 || r1 != r2 && r1 < 31 && r2 < 31;
                    if load_ok && lo_off > 504 {
                        let r2b = gbit(r2, false);
                        let (rt1, rt2) = if off1 < off2 {
                            (r1, r2)
                        } else {
                            (r2, r1)
                        };
                        let mut mode: u8 = 0;
                        let mut can_sink = true;
                        for k in i + 1..j {
                            let mk = insts[k];
                            if (mk.fl & MF_DEAD) != 0 {
                                continue;
                            }
                            if (mk.wr & SP_BIT) != 0 || load1 && ((mk.rd | mk.wr) & r1b) != 0 || !load1 && (mk.wr & r1b) != 0 {
                                can_sink = false;
                                break;
                            }
                            let mem_f = ast::pick(load1, MF_STORE, MF_LOAD | MF_STORE);
                            if (mk.fl & mem_f) != 0 && !mem_disjoint_fp(mk.w, insts[i].w, fp_delta) {
                                can_sink = false;
                                break;
                            }
                        }
                        if can_sink {
                            mode = 1;
                        } else if np != 0 {
                            let mut can_hoist = true;
                            for k in i + 1..j {
                                let mk = insts[k];
                                if (mk.fl & MF_DEAD) != 0 {
                                    continue;
                                }
                                if (mk.wr & SP_BIT) != 0 || load1 && ((mk.rd | mk.wr) & r2b) != 0 || !load1 && (mk.wr & r2b) != 0 {
                                    can_hoist = false;
                                    break;
                                }
                                let mem_f = ast::pick(load1, MF_STORE, MF_LOAD | MF_STORE);
                                if (mk.fl & mem_f) != 0 && !mem_disjoint_fp(mk.w, insts[j].w, fp_delta) {
                                    can_hoist = false;
                                    break;
                                }
                            }
                            if can_hoist {
                                mode = 2;
                            }
                        }
                        if mode != 0 {
                            pi[np] = i;
                            pj[np] = j;
                            pld[np] = load1;
                            pr1[np] = rt1;
                            pr2[np] = rt2;
                            poff[np] = lo_off;
                            pmode[np] = mode;
                            np += 1;
                            i = j + 1;
                            found_j = true;
                            break;
                        }
                    }
                }
            }
            if (insts[j].wr & SP_BIT) != 0 {
                break;
            }
            j += 1;
        }
        if !found_j {
            i += 1;
        }
    }
    if np < 2 {
        return false;
    }

    let mut used: [bool; 16] = [false; 16];
    for a in 0..np {
        if used[a] || pmode[a] != 1 {
            continue;
        }
        let mut min_o = poff[a];
        let mut cl: [usize; 16] = [0; 16];
        let mut nc: usize = 0;
        cl[0] = a;
        nc = 1;
        for b in a + 1..np {
            if used[b] {
                continue;
            }
            let nmin = ast::pick(poff[b] < min_o, poff[b], min_o);
            let mut nmax = poff[b];
            for c in 0..nc {
                if poff[cl[c]] > nmax {
                    nmax = poff[cl[c]];
                }
            }
            if nmax - nmin <= 504 {
                let mut base_ok = nmin <= 4095 || (nmin & 0xFFF) == 0 && nmin <= 0xFFF000;
                if !base_ok {
                    let page_base = nmin & ~0xFFFi32;
                    if page_base > 0 && page_base <= 0xFFF000 && nmax - page_base <= 504 {
                        base_ok = true;
                    }
                }
                if base_ok {
                    min_o = nmin;
                    cl[nc] = b;
                    nc += 1;
                }
            }
        }
        if nc < 2 {
            continue;
        }
        let mut base = min_o;
        let mut max_o = poff[cl[0]];
        for c in 1..nc {
            if poff[cl[c]] > max_o {
                max_o = poff[cl[c]];
            }
        }
        let mut shifted = false;
        if base <= 4095 {
            shifted = false;
        } else if (base & 0xFFF) == 0 && base <= 0xFFF000 {
            shifted = true;
        } else {
            let pb = base & ~0xFFFi32;
            if pb > 0 && pb <= 0xFFF000 && max_o - pb <= 504 {
                base = pb;
                shifted = true;
            } else {
                continue;
            }
        }
        let span_lo = pi[cl[0]];
        let span_hi = pj[cl[nc - 1]];
        let mut live = live_at_hi;
        let mut k = hi;
        while k > span_hi + 1 {
            k -= 1;
            let mk = insts[k];
            if (mk.fl & MF_DEAD) != 0 {
                continue;
            }
            live = live & ~mk.wr | mk.rd;
        }
        let mut busy = live;
        for q in span_lo..span_hi + 1 {
            let mq = insts[q];
            if (mq.fl & MF_DEAD) != 0 {
                continue;
            }
            busy |= mq.rd | mq.wr;
        }
        let mut xt: u32 = 31;
        let cands: [u32; 10] = [17, 16, 15, 14, 13, 12, 11, 10, 9, 8];
        for ci in 0..10usize {
            let r = cands[ci];
            if (busy & 1u64 << r as u64) == 0 {
                xt = r;
                break;
            }
        }
        if xt >= 31 {
            continue;
        }
        let add_w = if shifted {
            a::addsub_imm(true, 0, false, xt, a::SP, (base >> 12) as u32, true)
        } else {
            a::add_imm(true, xt, a::SP, base as u32)
        };
        insts[pi[cl[0]]] = decode_minst(add_w, insts[pi[cl[0]]].src, false);
        let d0 = poff[cl[0]] - base;
        insts[pj[cl[0]]] = decode_minst(
            a::ldstp(a::M_X, pld[cl[0]], 2, pr1[cl[0]], pr2[cl[0]], xt, d0),
            insts[pj[cl[0]]].src,
            false,
        );
        used[cl[0]] = true;
        stats.ldp_pair += 1;
        for c in 1..nc {
            let idx = cl[c];
            let dc = poff[idx] - base;
            let nw = a::ldstp(a::M_X, pld[idx], 2, pr1[idx], pr2[idx], xt, dc);
            if pmode[idx] == 1 {
                insts[pj[idx]] = decode_minst(nw, insts[pj[idx]].src, false);
                insts.index_mut(pi[idx]).fl |= MF_DEAD;
            } else {
                insts[pi[idx]] = decode_minst(nw, insts[pi[idx]].src, false);
                insts.index_mut(pj[idx]).fl |= MF_DEAD;
            }
            used[idx] = true;
            stats.ldp_pair += 1;
        }
        changed = true;
    }
    return changed;
}

const fn mir_store_fwd_hazard(
    insts: &Vector<MInst>,
    lo: usize,
    at: usize,
    rn: u32,
    off_lo: i32,
    pair_size: i32,
    fp_delta: i32,
) bool {
    let sp_fp = fp_delta > 0 && (rn == a::SP || rn == a::FP);
    let base = ast::pick(sp_fp, a::SP, rn);
    let base_lo = if fp_delta > 0 && rn == a::FP {
        off_lo + fp_delta
    } else {
        off_lo
    };
    let hi = base_lo + pair_size;
    let bbit = if sp_fp {
        gbit(a::SP, true) | gbit(a::FP, true)
    } else {
        gbit(rn, true)
    };
    let mut k = at;
    let mut budget: u32 = 16;
    while k > lo && budget != 0 {
        k -= 1;
        let mk = insts[k];
        if (mk.fl & MF_DEAD) != 0 {
            continue;
        }
        budget -= 1;
        if (mk.fl & (MF_CALL | MF_VOL)) != 0 || (mk.wr & bbit) != 0 {
            return false;
        }
        if (mk.fl & MF_STORE) != 0 {
            let (sok, sm, sload, _, srn, soff0) = decode_single_ldst(mk.w);
            if sok && !sload {
                let sbase = ast::pick(fp_delta > 0 && srn == a::FP, a::SP, srn);
                let soff = if fp_delta > 0 && srn == a::FP {
                    soff0 + fp_delta
                } else {
                    soff0
                };
                if sbase == base {
                    let ssz = 1i32 << a::msize(sm) as i32;
                    if soff < hi && base_lo < soff + ssz {
                        return !(soff == base_lo && ssz == pair_size);
                    }
                }
                continue;
            }
            let (pok, pm, pload, _, _, prn, poff0) = decode_pair_ldst(mk.w);
            if pok && !pload {
                let pbase = ast::pick(fp_delta > 0 && prn == a::FP, a::SP, prn);
                let poff = if fp_delta > 0 && prn == a::FP {
                    poff0 + fp_delta
                } else {
                    poff0
                };
                if pbase == base {
                    let psz = 2 * (1i32 << a::msize(pm) as i32);
                    if poff < hi && base_lo < poff + psz {
                        return !(poff == base_lo && psz == pair_size);
                    }
                }
            }
        }
    }
    return false;
}

// Merge adjacent or nearby single-register loads/stores targeting consecutive
// offsets from the same base register inside `[lo, hi)` into 64-bit or 128-bit
// `ldp`/`stp` pairs (up to a 24-instruction lookahead), preserving memory
// ordering, register dependencies, and signed 7-bit scaled-offset limits.
fn pass4_pair_segment(
    insts: &mut Vector<MInst>,
    lo: usize,
    hi: usize,
    live_at_hi: u64,
    is_pm: bool,
    fp_delta: i32,
    used_fp: &mut bool,
    stats: &mut MirStats,
) bool {
    let mut changed = false;
    let mut i = lo;
    while i < hi {
        if (insts[i].fl & (MF_PIN | MF_DEAD | MF_WB)) != 0 {
            i += 1;
            continue;
        }
        let (ok1, m1, load1, r1, rn1, off1) = decode_single_ldst(insts[i].w);
        if !ok1 || !pairable_kind(m1) || load1 && (insts[i].fl & MF_NO_LDP) != 0 {
            i += 1;
            continue;
        }
        let scale = 1i32 << a::msize(m1) as i32;
        let fp = m1 >= a::M_VB;
        let r1b = if fp {
            vbit(r1)
        } else {
            gbit(r1, false)
        };
        let bbit = gbit(rn1, true);
        let mut live_seen: u32 = 0;
        let mut j = i + 1;
        while j < hi && live_seen < 24 {
            if (insts[j].fl & MF_DEAD) != 0 {
                j += 1;
                continue;
            }
            live_seen += 1;
            if (insts[j].fl & MF_PIN) != 0 {
                break;
            }
            if (insts[j].fl & MF_WB) == 0 {
                let (ok2, m2, load2, r2, rn2, off2) = decode_single_ldst(insts[j].w);
                if ok2 && m2 == m1 && load2 == load1 && rn2 == rn1 && (off2 == off1 + scale || off2 == off1 - scale) {
                    let lo_off = ast::pick(off1 < off2, off1, off2);
                    let mut use_rn = rn1;
                    let mut use_off = lo_off;
                    let mut off_ok = lo_off % scale == 0 && lo_off >= -64 * scale && lo_off <= 63 * scale;
                    if !off_ok && rn1 == a::SP && fp_delta > 0 {
                        let foff = lo_off - fp_delta;
                        if foff % scale == 0 && foff >= -64 * scale && foff <= 63 * scale {
                            use_rn = a::FP;
                            use_off = foff;
                            off_ok = true;
                        }
                    }
                    let mut paired = false;
                    let load_ok = !load1 || (insts[j].fl & MF_NO_LDP) == 0 && r1 != r2 && (fp || r1 != use_rn && r2 != use_rn && r1 != rn1 && r1 < 31 && r2 < 31);
                    if load_ok && off_ok {
                        let r2b = if fp {
                            vbit(r2)
                        } else {
                            gbit(r2, false)
                        };
                        let (rt1, rt2) = if off1 < off2 {
                            (r1, r2)
                        } else {
                            (r2, r1)
                        };
                        if load1 {
                            let mut can_hoist = true;
                            for k in i + 1..j {
                                let mk = insts[k];
                                if (mk.fl & MF_DEAD) != 0 {
                                    continue;
                                }
                                if (mk.wr & bbit) != 0 || ((mk.rd | mk.wr) & r2b) != 0 {
                                    can_hoist = false;
                                    break;
                                }
                                if (mk.fl & MF_STORE) != 0 && !mem_disjoint_fp(mk.w, insts[j].w, fp_delta) {
                                    can_hoist = false;
                                    break;
                                }
                            }
                            if can_hoist && !mir_store_fwd_hazard(insts, lo, i, use_rn, use_off, 2 * scale, fp_delta) {
                                let nw = a::ldstp(m1, true, 2, rt1, rt2, use_rn, use_off);
                                insts[i] = decode_minst(nw, insts[i].src, false);
                                insts.index_mut(j).fl |= MF_DEAD;
                                if use_rn == a::FP {
                                    *used_fp = true;
                                }
                                stats.ldp_pair += 1;
                                changed = true;
                                paired = true;
                                break;
                            }
                            let mut can_sink = true;
                            for k in i + 1..j {
                                let mk = insts[k];
                                if (mk.fl & MF_DEAD) != 0 {
                                    continue;
                                }
                                if (mk.wr & bbit) != 0 || ((mk.rd | mk.wr) & r1b) != 0 {
                                    can_sink = false;
                                    break;
                                }
                                if (mk.fl & MF_STORE) != 0 && !mem_disjoint_fp(mk.w, insts[i].w, fp_delta) {
                                    can_sink = false;
                                    break;
                                }
                            }
                            if can_sink && !mir_store_fwd_hazard(insts, lo, j, use_rn, use_off, 2 * scale, fp_delta) {
                                let nw = a::ldstp(m1, true, 2, rt1, rt2, use_rn, use_off);
                                insts[j] = decode_minst(nw, insts[j].src, false);
                                insts.index_mut(i).fl |= MF_DEAD;
                                if use_rn == a::FP {
                                    *used_fp = true;
                                }
                                stats.ldp_pair += 1;
                                changed = true;
                                paired = true;
                                break;
                            }
                        } else {
                            let mut can_sink = true;
                            for k in i + 1..j {
                                let mk = insts[k];
                                if (mk.fl & MF_DEAD) != 0 {
                                    continue;
                                }
                                if (mk.wr & (bbit | r1b)) != 0 {
                                    can_sink = false;
                                    break;
                                }
                                if (mk.fl & (MF_LOAD | MF_STORE)) != 0 && !mem_disjoint_fp(mk.w, insts[i].w, fp_delta) {
                                    can_sink = false;
                                    break;
                                }
                            }
                            if can_sink {
                                let nw = a::ldstp(m1, false, 2, rt1, rt2, use_rn, use_off);
                                insts[j] = decode_minst(nw, insts[j].src, false);
                                insts.index_mut(i).fl |= MF_DEAD;
                                if use_rn == a::FP {
                                    *used_fp = true;
                                }
                                stats.ldp_pair += 1;
                                changed = true;
                                paired = true;
                                break;
                            }
                            let mut can_hoist = true;
                            for k in i + 1..j {
                                let mk = insts[k];
                                if (mk.fl & MF_DEAD) != 0 {
                                    continue;
                                }
                                if (mk.wr & (bbit | r2b)) != 0 {
                                    can_hoist = false;
                                    break;
                                }
                                if (mk.fl & (MF_LOAD | MF_STORE)) != 0 && !mem_disjoint_fp(mk.w, insts[j].w, fp_delta) {
                                    can_hoist = false;
                                    break;
                                }
                            }
                            if can_hoist {
                                let nw = a::ldstp(m1, false, 2, rt1, rt2, use_rn, use_off);
                                insts[i] = decode_minst(nw, insts[i].src, false);
                                insts.index_mut(j).fl |= MF_DEAD;
                                if use_rn == a::FP {
                                    *used_fp = true;
                                }
                                stats.ldp_pair += 1;
                                changed = true;
                                paired = true;
                                break;
                            }
                        }
                    }
                    let ren_regs_ok = if fp {
                        !is_pm && r1 < 32 && r2 < 32
                    } else {
                        r1 < 31 && r2 < 31 && r1 != use_rn && r1 != rn1
                    };
                    if !paired && load1 && off_ok && ren_regs_ok && (insts[j].fl & MF_NO_LDP) == 0 && !mir_store_fwd_hazard(
                        insts,
                        lo,
                        i,
                        use_rn,
                        use_off,
                        2 * scale,
                        fp_delta,
                    ) {
                        let mut mem_ok = true;
                        for k in i + 1..j {
                            let mk = insts[k];
                            if (mk.fl & MF_DEAD) != 0 {
                                continue;
                            }
                            if (mk.wr & bbit) != 0 || (mk.fl & MF_STORE) != 0 && !mem_disjoint_fp(
                                mk.w,
                                insts[j].w,
                                fp_delta,
                            ) {
                                mem_ok = false;
                                break;
                            }
                        }
                        if mem_ok {
                            let r2b = ast::pick(fp, vbit(r2), gbit(r2, false));
                            let mut use_idx: [usize; 16] = [0; 16];
                            let mut use_nw: [u32; 16] = [0; 16];
                            let mut nuse: usize = 0;
                            let mut kill_k: usize = hi;
                            let mut chain_ok = true;
                            for k in j + 1..hi {
                                let mk = insts[k];
                                if (mk.fl & MF_DEAD) != 0 {
                                    continue;
                                }
                                let reads = (mk.rd & r2b) != 0;
                                let writes = (mk.wr & r2b) != 0;
                                if (mk.fl & (MF_PIN | MF_CALL | MF_BRANCH | MF_VOL)) != 0 {
                                    chain_ok = false;
                                    break;
                                }
                                if reads {
                                    if nuse >= 16 {
                                        chain_ok = false;
                                        break;
                                    }
                                    use_idx[nuse] = k;
                                    nuse += 1;
                                }
                                if writes {
                                    if (mk.fl & MF_WB) != 0 || !fp && (mk.op == MO_MOVK || mk.op == MO_BITF && (mk.w & 0x7F800000) == 0x33000000) {
                                        chain_ok = false;
                                    } else {
                                        kill_k = k;
                                    }
                                    break;
                                }
                            }
                            let dead_at_end = kill_k < hi || (live_at_hi & r2b) == 0;
                            if chain_ok && dead_at_end && nuse > 0 {
                                let end_k = ast::pick(kill_k < hi, kill_k, hi - 1);
                                let mut live_after = live_at_hi;
                                let mut bk = hi;
                                while bk > end_k + 1 {
                                    bk -= 1;
                                    let mk = insts[bk];
                                    if (mk.fl & MF_DEAD) != 0 {
                                        continue;
                                    }
                                    live_after = live_after & ~mk.wr | mk.rd;
                                }
                                let mut busy = live_after | bbit | r1b | gbit(use_rn, true);
                                for k in i..end_k + 1 {
                                    let mk = insts[k];
                                    if (mk.fl & MF_DEAD) != 0 {
                                        continue;
                                    }
                                    busy |= mk.rd | mk.wr;
                                }
                                let mut xt: u32 = 32;
                                if fp {
                                    let fcands: [u32; 24] = [
                                        16,
                                        17,
                                        18,
                                        19,
                                        20,
                                        21,
                                        22,
                                        23,
                                        24,
                                        25,
                                        26,
                                        27,
                                        28,
                                        29,
                                        30,
                                        31,
                                        0,
                                        1,
                                        2,
                                        3,
                                        4,
                                        5,
                                        6,
                                        7,
                                    ];
                                    for ci in 0..24usize {
                                        let r = fcands[ci];
                                        if r != r1 && (busy & vbit(r)) == 0 {
                                            xt = r;
                                            break;
                                        }
                                    }
                                } else {
                                    let gcands: [u32; 17] = [
                                        a::IP0,
                                        a::IP1,
                                        9,
                                        10,
                                        11,
                                        12,
                                        13,
                                        14,
                                        15,
                                        0,
                                        1,
                                        2,
                                        3,
                                        4,
                                        5,
                                        6,
                                        7,
                                    ];
                                    let glim: usize = ast::pick(is_pm, 2usize, 17usize);
                                    for ci in 0..glim {
                                        let r = gcands[ci];
                                        if r != r1 && r != rn1 && r != use_rn && (busy & gbit(r, false)) == 0 {
                                            xt = r;
                                            break;
                                        }
                                    }
                                }
                                if xt < 32 {
                                    let mut rw_ok = true;
                                    for ui in 0..nuse {
                                        let (ok_r, nw_r) = if fp {
                                            rewrite_fp_reg_reads(insts[use_idx[ui]], r2, xt)
                                        } else {
                                            rewrite_reg_reads(insts[use_idx[ui]], r2, xt)
                                        };
                                        if !ok_r {
                                            rw_ok = false;
                                            break;
                                        }
                                        use_nw[ui] = nw_r;
                                    }
                                    if rw_ok {
                                        for ui in 0..nuse {
                                            let uk = use_idx[ui];
                                            insts[uk] = decode_minst(use_nw[ui], insts[uk].src, false);
                                        }
                                        let (rt1, rt2) = if off1 < off2 {
                                            (r1, xt)
                                        } else {
                                            (xt, r1)
                                        };
                                        let nw = a::ldstp(m1, true, 2, rt1, rt2, use_rn, use_off);
                                        insts[i] = decode_minst(nw, insts[i].src, false);
                                        insts.index_mut(j).fl |= MF_DEAD;
                                        if use_rn == a::FP {
                                            *used_fp = true;
                                        }
                                        stats.ldp_pair += 1;
                                        changed = true;
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if (insts[j].wr & bbit) != 0 {
                break;
            }
            j += 1;
        }
        i += 1;
    }
    return changed;
}

// Fold a base-register increment/decrement (`add`/`sub rn, rn, #imm`) paired
// with a load or store in `[lo, hi)` into a single pre-indexed or post-indexed
// ARM64 addressing mode (`[rn, #imm]!` / `[rn], #imm`), verifying that no
// intervening instruction reads the old base or aliases the memory access.
fn pass4_fold_index_segment(
    insts: &mut Vector<MInst>,
    flags: []u8,
    fix_tgt: []u32,
    lo: usize,
    hi: usize,
    dead_at_ret: u64,
    stats: &mut MirStats,
) bool {
    let mut changed = false;
    let mut i = lo;
    while i < hi {
        if (insts[i].fl & (MF_PIN | MF_DEAD | MF_WB)) != 0 {
            i += 1;
            continue;
        }
        let (sok, sm, sload, srt, srn, soff) = decode_single_ldst(insts[i].w);
        if sok && srn < 31 && (sm >= a::M_VB || srt != srn) && (soff == 0 || soff >= -256 && soff <= 255) {
            let bbit = gbit(srn, false);
            let lim = (i + 11).min(hi);
            for j in i + 1..lim {
                let mj = insts[j];
                if (mj.fl & MF_DEAD) != 0 {
                    continue;
                }
                if (mj.fl & MF_PIN) != 0 {
                    break;
                }
                let (aok, arn, delta) = decode_step_imm64(mj.w);
                if aok && arn == srn && delta >= -256 && delta <= 255 {
                    if soff == 0 {
                        let nw = a::ldst_post(sm, sload, srt, srn, delta);
                        insts[i] = decode_minst(nw, insts[i].src, false);
                        insts.index_mut(j).fl |= MF_DEAD;
                        stats.idx_fold += 1;
                        changed = true;
                        break;
                    } else if soff == delta {
                        let nw = a::ldst_pre(sm, sload, srt, srn, delta);
                        insts[i] = decode_minst(nw, insts[i].src, false);
                        insts.index_mut(j).fl |= MF_DEAD;
                        stats.idx_fold += 1;
                        changed = true;
                        break;
                    }
                }
                if ((mj.rd | mj.wr) & bbit) != 0 {
                    break;
                }
            }
            i += 1;
            continue;
        }
        let (pok, pm, pload, prt1, prt2, prn, poff) = decode_pair_ldst(insts[i].w);
        if pok && prn < 31 && (pm >= a::M_VB || prt1 != prn && prt2 != prn) {
            let scale = 1i32 << a::msize(pm) as i32;
            let bbit = gbit(prn, false);
            let lim = (i + 11).min(hi);
            for j in i + 1..lim {
                let mj = insts[j];
                if (mj.fl & MF_DEAD) != 0 {
                    continue;
                }
                if (mj.fl & MF_PIN) != 0 {
                    break;
                }
                let (aok, arn, delta) = decode_step_imm64(mj.w);
                if aok && arn == prn && delta % scale == 0 && delta >= -64 * scale && delta <= 63 * scale {
                    if poff == 0 {
                        let nw = a::ldstp(pm, pload, 1, prt1, prt2, prn, delta);
                        insts[i] = decode_minst(nw, insts[i].src, false);
                        insts.index_mut(j).fl |= MF_DEAD;
                        stats.idx_fold += 1;
                        changed = true;
                        break;
                    } else if poff == delta {
                        let nw = a::ldstp(pm, pload, 3, prt1, prt2, prn, delta);
                        insts[i] = decode_minst(nw, insts[i].src, false);
                        insts.index_mut(j).fl |= MF_DEAD;
                        stats.idx_fold += 1;
                        changed = true;
                        break;
                    }
                }
                if ((mj.rd | mj.wr) & bbit) != 0 {
                    break;
                }
            }
            i += 1;
            continue;
        }
        let (aok, arn, delta) = decode_step_imm64(insts[i].w);
        if aok {
            let bbit = gbit(arn, false);
            let lim = (i + 11).min(hi);
            for j in i + 1..lim {
                let mj = insts[j];
                if (mj.fl & MF_DEAD) != 0 {
                    continue;
                }
                if (mj.fl & MF_PIN) != 0 {
                    break;
                }
                if (mj.fl & MF_WB) == 0 {
                    let (ok2, m2, l2, rt2, rn2, off2) = decode_single_ldst(mj.w);
                    if ok2 && rn2 == arn && off2 == 0 && delta >= -256 && delta <= 255 && (m2 >= a::M_VB || rt2 != arn) {
                        let nw = a::ldst_pre(m2, l2, rt2, arn, delta);
                        insts[j] = decode_minst(nw, mj.src, false);
                        insts.index_mut(i).fl |= MF_DEAD;
                        stats.idx_fold += 1;
                        changed = true;
                        break;
                    }
                    let (pk2, pm2, pl2, pr1, pr2, prn2, poff2) = decode_pair_ldst(mj.w);
                    if pk2 && prn2 == arn && poff2 == 0 && (pm2 >= a::M_VB || pr1 != arn && pr2 != arn) {
                        let scale = 1i32 << a::msize(pm2) as i32;
                        if delta % scale == 0 && delta >= -64 * scale && delta <= 63 * scale {
                            let nw = a::ldstp(pm2, pl2, 3, pr1, pr2, arn, delta);
                            insts[j] = decode_minst(nw, mj.src, false);
                            insts.index_mut(i).fl |= MF_DEAD;
                            stats.idx_fold += 1;
                            changed = true;
                            break;
                        }
                    }
                }
                if ((mj.rd | mj.wr) & bbit) != 0 {
                    break;
                }
            }
        }
        let w = insts[i].w;
        let is_sadd = (w & 0xFFE00000) == 0x8B000000;
        let is_xadd = (w & 0xFFE00000) == 0x8B200000;
        if is_sadd || is_xadd {
            let xd = w & 31;
            let xn = w >> 5 & 31;
            let xm = w >> 16 & 31;
            let opt = ast::pick(is_sadd, 3u32, w >> 13 & 7);
            let s = ast::pick(is_sadd, w >> 10 & 63, w >> 10 & 7);
            let valid_base = is_xadd || xn < 31;
            let valid_opt = opt == 2 || opt == 3 || opt == 6;
            if xd < 31 && xm < 31 && valid_base && valid_opt && s <= 4 {
                let dbit = gbit(xd, false);
                let nbit = gbit(xn, is_xadd);
                let mbit = gbit(xm, false);
                let mut hits: [u32; 4] = [0; 4];
                let mut nhits: usize = 0;
                let mut xd_overwritten = false;
                let mut has_other_use = false;
                let mut first_load: usize = hi;
                let lim = (i + 17).min(hi);
                for j in i + 1..lim {
                    let mj = insts[j];
                    if (mj.fl & MF_DEAD) != 0 {
                        continue;
                    }
                    if (mj.fl & MF_PIN) != 0 {
                        break;
                    }
                    let (ok2, m2, l2, rt2, rn2, off2) = decode_single_ldst(mj.w);
                    if (mj.fl & MF_WB) == 0 && ok2 && rn2 == xd && off2 == 0 && (s == 0 || s == a::msize(m2)) && (l2 || m2 >= a::M_VB || rt2 != xd) {
                        if nhits < 4 {
                            hits[nhits] = j as u32;
                            nhits += 1;
                            if l2 && first_load == hi && !has_other_use {
                                first_load = j;
                            }
                        } else {
                            has_other_use = true;
                            break;
                        }
                        if l2 && m2 < a::M_VB && rt2 == xd {
                            xd_overwritten = true;
                            break;
                        }
                        if (mj.wr & (nbit | mbit)) != 0 {
                            break;
                        }
                        continue;
                    }
                    if (mj.rd & dbit) != 0 {
                        has_other_use = true;
                        break;
                    }
                    if (mj.wr & dbit) != 0 {
                        xd_overwritten = true;
                        break;
                    }
                    if (mj.wr & (nbit | mbit)) != 0 {
                        break;
                    }
                }
                if nhits != 0 {
                    let last_j = hits[nhits - 1] as usize;
                    let xd_dead = !has_other_use && (xd_overwritten || reg_dead_from(
                        insts,
                        flags,
                        fix_tgt,
                        last_j + 1,
                        dbit,
                        dead_at_ret,
                    ));
                    if xd_dead {
                        for k in 0..nhits {
                            let hj = hits[k] as usize;
                            let (_, m2, l2, rt2, _, _) = decode_single_ldst(insts[hj].w);
                            let nw = a::ldst_ext(m2, l2, rt2, xn, xm, s != 0, opt);
                            insts[hj] = decode_minst(nw, insts[hj].src, false);
                        }
                        insts.index_mut(i).fl |= MF_DEAD;
                        stats.idx_fold += 1;
                        changed = true;
                    } else if first_load < hi && xd != xn && xd != xm {
                        let (_, m2, l2, rt2, _, _) = decode_single_ldst(insts[first_load].w);
                        let nw = a::ldst_ext(m2, l2, rt2, xn, xm, s != 0, opt);
                        insts[first_load] = decode_minst(nw, insts[first_load].src, false);
                        stats.idx_fold += 1;
                        changed = true;
                    }
                }
            }
        }
        i += 1;
    }
    return changed;
}

const fn is_macro_fused(a: MInst, b: MInst) bool {
    if (a.fl & MF_WFLAGS) != 0 && (b.fl & MF_RFLAGS) != 0 {
        return true;
    }
    if a.op == MO_MOVK && b.op == MO_MOVK && b.sub == 3 && a.dst == b.dst && a.dst < 31 {
        return true;
    }
    return false;
}

fn sched_add_edge(buf: &mut MirBuf, u: usize, v: usize, lat: u8) {
    let ei = buf.s_eto.len() as i32;
    buf.s_eto.push(v as u16);
    buf.s_elat.push(lat);
    buf.s_enext.push(buf.s_ehead[u]);
    buf.s_ehead[u] = ei;
    buf.s_indeg[v] += 1;
}

const fn units_mem_disjoint(buf: &MirBuf, ua: usize, ub: usize, wr_between: u64) bool {
    let ha = buf.s_uhead[ua] as usize;
    let la = buf.s_ulen[ua] as usize;
    let hb = buf.s_uhead[ub] as usize;
    let lb = buf.s_ulen[ub] as usize;
    for ia in ha..ha + la {
        let ma = buf.insts[buf.s_live[ia] as usize];
        if (ma.fl & (MF_LOAD | MF_STORE)) == 0 {
            continue;
        }
        if (ma.fl & MF_WB) != 0 {
            return false;
        }
        let (oa, rna, offa, sza) = decode_mem_span(ma.w);
        if !oa {
            return false;
        }
        let bbit = gbit(rna, true);
        if (wr_between & bbit) != 0 {
            return false;
        }
        for ib in hb..hb + lb {
            let mb = buf.insts[buf.s_live[ib] as usize];
            if (mb.fl & (MF_LOAD | MF_STORE)) == 0 {
                continue;
            }
            if (ma.fl & MF_LOAD) != 0 && (mb.fl & MF_LOAD) != 0 {
                continue;
            }
            if (mb.fl & MF_WB) != 0 {
                return false;
            }
            let (ob, rnb, offb, szb) = decode_mem_span(mb.w);
            if !ob || rnb != rna {
                return false;
            }
            if !(offa + sza <= offb || offb + szb <= offa) {
                return false;
            }
        }
    }
    return true;
}

// Latency-aware list scheduler operating on up to `SCHED_CHUNK` (64) live
// instructions in a straight-line segment. Builds a register/memory/flag DAG,
// prioritizes critical-path and high-latency (`lat >= 3`) producers (loads,
// multiplies, FP ops), and leaves `tail_bcond` flag-setting pairs pinned together.
fn schedule_chunk(buf: &mut MirBuf, live_lo: usize, live_hi: usize, tail_bcond: bool) bool {
    let count = live_hi - live_lo;
    if count < 3 {
        return false;
    }
    let mut has_high_lat = false;
    for p in live_lo..live_hi {
        if buf.insts[buf.s_live[p] as usize].lat >= 3 {
            has_high_lat = true;
            break;
        }
    }
    if !has_high_lat {
        return false;
    }

    buf.s_uhead.truncate(0);
    buf.s_ulen.truncate(0);
    buf.s_urd.truncate(0);
    buf.s_uwr.truncate(0);
    buf.s_ufl.truncate(0);
    buf.s_ulat.truncate(0);

    let mut p = live_lo;
    while p < live_hi {
        let h = p;
        let first = buf.insts[buf.s_live[p] as usize];
        let mut urd = first.rd;
        let mut uwr = first.wr;
        let mut ufl = first.fl;
        let mut ulat = first.lat;
        p += 1;
        while p < live_hi && p - h < 4 {
            let prev = buf.insts[buf.s_live[p - 1] as usize];
            let cur = buf.insts[buf.s_live[p] as usize];
            if !is_macro_fused(prev, cur) {
                break;
            }
            urd |= cur.rd;
            uwr |= cur.wr;
            ufl |= cur.fl;
            if cur.lat > ulat {
                ulat = cur.lat;
            }
            p += 1;
        }
        buf.s_uhead.push(h as u32);
        buf.s_ulen.push((p - h) as u8);
        buf.s_urd.push(urd);
        buf.s_uwr.push(uwr);
        buf.s_ufl.push(ufl);
        buf.s_ulat.push(ulat);
    }

    let m = buf.s_uhead.len();
    if m < 3 {
        return false;
    }

    // Hold back the final flag-setter before a trailing `b.cond` so ARM64 macro-op fusion stays intact.
    let mut tail_flag_u: usize = m;
    if tail_bcond {
        let mut u = m;
        while u > 0 {
            u -= 1;
            if (buf.s_ufl[u] & MF_WFLAGS) != 0 {
                tail_flag_u = u;
                break;
            }
        }
    }

    buf.s_indeg.truncate(0);
    buf.s_prio.truncate(0);
    buf.s_est.truncate(0);
    buf.s_ehead.truncate(0);
    buf.s_eto.truncate(0);
    buf.s_elat.truncate(0);
    buf.s_enext.truncate(0);
    for _ in 0..m {
        buf.s_indeg.push(0);
        buf.s_prio.push(0);
        buf.s_est.push(0);
        buf.s_ehead.push(-1);
    }

    for a_i in 0..m {
        let awr = buf.s_uwr[a_i];
        let ard = buf.s_urd[a_i];
        let afl = buf.s_ufl[a_i];
        let alat = buf.s_ulat[a_i];
        let a_mem = (afl & (MF_LOAD | MF_STORE)) != 0;
        let a_st = (afl & MF_STORE) != 0;
        let mut wr_between: u64 = awr;
        for b_i in a_i + 1..m {
            let bwr = buf.s_uwr[b_i];
            let brd = buf.s_urd[b_i];
            let bfl = buf.s_ufl[b_i];
            let mut dep = false;
            let mut elat: u8 = 0;

            if (awr & brd) != 0 {
                dep = true;
                elat = alat;
            }
            if (awr & bwr) != 0 {
                dep = true;
                if elat < 1 {
                    elat = 1;
                }
            }
            if (ard & bwr) != 0 {
                dep = true;
            }
            if (afl & MF_WFLAGS) != 0 && (bfl & (MF_RFLAGS | MF_WFLAGS)) != 0 {
                dep = true;
                if elat < 1 {
                    elat = 1;
                }
            }
            if (afl & MF_RFLAGS) != 0 && (bfl & MF_WFLAGS) != 0 {
                dep = true;
            }
            if a_mem && (bfl & (MF_LOAD | MF_STORE)) != 0 && (a_st || (bfl & MF_STORE) != 0) {
                if !units_mem_disjoint(buf, a_i, b_i, wr_between) {
                    dep = true;
                    if a_st && (bfl & MF_LOAD) != 0 && elat < 1 {
                        elat = 1;
                    }
                }
            }
            if dep {
                sched_add_edge(buf, a_i, b_i, elat);
            }
            wr_between |= bwr;
        }
    }

    let mut u = m;
    while u > 0 {
        u -= 1;
        let mut best: u16 = buf.s_ulat[u];
        let mut e = buf.s_ehead[u];
        while e != -1 {
            let v = buf.s_eto[e as usize] as usize;
            let cand = buf.s_elat[e as usize] as u16 + buf.s_prio[v];
            if cand > best {
                best = cand;
            }
            e = buf.s_enext[e as usize];
        }
        buf.s_prio[u] = best;
    }

    buf.s_ready.truncate(0);
    for q in 0..m {
        if buf.s_indeg[q] == 0 {
            buf.s_ready.push(q as u16);
        }
    }
    buf.s_out.truncate(0);
    let mut cur_cyc: u16 = 0;
    let mut reordered = false;
    let mut expected_u: usize = 0;

    for _ in 0..m {
        let rlen = buf.s_ready.len();
        if rlen == 0 {
            return false;
        }
        let defer_tail = tail_flag_u < m && rlen > 1 && buf.s_ehead[tail_flag_u] == -1;
        let mut min_est: u16 = 0xFFFF;
        for r in 0..rlen {
            let cand = buf.s_ready[r] as usize;
            if defer_tail && cand == tail_flag_u {
                continue;
            }
            if buf.s_est[cand] < min_est {
                min_est = buf.s_est[cand];
            }
        }
        if min_est > cur_cyc {
            cur_cyc = min_est;
        }
        let mut pick_pos: usize = 0;
        let mut found = false;
        for r in 0..rlen {
            let cand = buf.s_ready[r] as usize;
            if defer_tail && cand == tail_flag_u {
                continue;
            }
            if buf.s_est[cand] > cur_cyc {
                continue;
            }
            if !found {
                pick_pos = r;
                found = true;
                continue;
            }
            let best = buf.s_ready[pick_pos] as usize;
            if best == tail_flag_u && cand != tail_flag_u {
                pick_pos = r;
                continue;
            }
            if cand == tail_flag_u && best != tail_flag_u {
                continue;
            }
            let cp = buf.s_prio[cand];
            let bp = buf.s_prio[best];
            if cp > bp {
                pick_pos = r;
            } else if cp == bp {
                let c_ld = (buf.s_ufl[cand] & MF_LOAD) != 0;
                let b_ld = (buf.s_ufl[best] & MF_LOAD) != 0;
                if c_ld && !b_ld {
                    pick_pos = r;
                } else if c_ld == b_ld && cand < best {
                    pick_pos = r;
                }
            }
        }

        let picked = buf.s_ready[pick_pos] as usize;
        let last_r = buf.s_ready[rlen - 1];
        buf.s_ready[pick_pos] = last_r;
        let _ = buf.s_ready.pop();

        if picked != expected_u {
            reordered = true;
        }
        expected_u += 1;

        let uh = buf.s_uhead[picked] as usize;
        let ul = buf.s_ulen[picked] as usize;
        for t in uh..uh + ul {
            buf.s_out.push(buf.insts[buf.s_live[t] as usize]);
        }

        let mut e = buf.s_ehead[picked];
        while e != -1 {
            let v = buf.s_eto[e as usize] as usize;
            let ready_at = cur_cyc + buf.s_elat[e as usize] as u16;
            if ready_at > buf.s_est[v] {
                buf.s_est[v] = ready_at;
            }
            buf.s_indeg[v] -= 1;
            if buf.s_indeg[v] == 0 {
                buf.s_ready.push(v as u16);
            }
            e = buf.s_enext[e as usize];
        }
        cur_cyc += ul as u16;
    }

    if !reordered {
        return false;
    }

    let mut moved: u64 = 0;
    for q in 0..count {
        let slot = buf.s_live[live_lo + q] as usize;
        if buf.insts[slot].src != buf.s_out[q].src {
            moved += 1;
        }
        buf.insts[slot] = buf.s_out[q];
    }
    buf.stats.sched_moves += moved;
    return true;
}

fn pass5_schedule_segment(buf: &mut MirBuf, flags: []u8, lo: usize, hi: usize) bool {
    buf.s_live.truncate(0);
    for i in lo..hi {
        if (buf.insts[i].fl & (MF_DEAD | MF_PIN)) == 0 {
            buf.s_live.push(i as u32);
        }
    }
    let total = buf.s_live.len();
    if total < 3 {
        return false;
    }
    let has_tail_bcond = hi < buf.insts.len() && (flags[hi] & 1) == 0 && buf.insts[hi].op == MO_BR && buf.insts[hi].sub == 1;

    let mut changed = false;
    let mut pos: usize = 0;
    while pos < total {
        let mut end = (pos + SCHED_CHUNK).min(total);
        if end < total && is_macro_fused(buf.insts[buf.s_live[end - 1] as usize], buf.insts[buf.s_live[end] as usize]) {
            end -= 1;
        }
        if end > pos + 2 {
            let is_last = end == total;
            if schedule_chunk(buf, pos, end, is_last && has_tail_bcond) {
                changed = true;
            }
        }
        pos = end;
    }
    return changed;
}
const fn spill_slot_mask(off: i32, span: i32, lo: i32, hi: i32) u64 {
    if span <= 0 || off + span <= lo || off >= hi {
        return 0;
    }
    let a0 = ast::pick(off < lo, lo, off);
    let a1 = ast::pick(off + span > hi, hi, off + span);
    let s0 = a0 - lo >> 3;
    let s1 = a1 - 1 - lo >> 3;
    if s0 < 0 || s1 >= 64 || s1 < s0 {
        return 0;
    }
    let w = (s1 - s0 + 1) as u32;
    let bits: u64 = if w >= 64 {
        ~0u64
    } else {
        (1u64 << w as u64) - 1
    };
    return bits << s0 as u64;
}

const fn decode_mov_imm_head(w: u32) (bool, bool, u32, u64) {
    let op = w & 0x7F800000;
    if op != 0x52800000 && op != 0x12800000 {
        return (false, false, 0, 0);
    }
    let rd = w & 31;
    if rd >= 31 {
        return (false, false, 0, 0);
    }
    let sf = (w >> 31 & 1) != 0;
    let hw = (w >> 21 & 3) as u64;
    if !sf && hw >= 2 {
        return (false, false, 0, 0);
    }
    let imm16 = (w >> 5 & 0xFFFF) as u64;
    let shifted = imm16 << hw * 16;
    let val = if op == 0x52800000 {
        shifted
    } else if sf {
        ~shifted
    } else {
        ~shifted & 0xFFFFFFFFu64
    };
    return (true, sf, rd, val);
}

const fn decode_movk_step(w: u32, sf: bool, rd: u32, val: u64) (bool, u64) {
    if (w & 0x7F800000) != 0x72800000 || (w & 31) != rd || (w >> 31 & 1) != 0 != sf {
        return (false, val);
    }
    let hw = (w >> 21 & 3) as u64;
    if !sf && hw >= 2 {
        return (false, val);
    }
    let imm16 = (w >> 5 & 0xFFFF) as u64;
    let sh = hw * 16;
    let nv = val & ~(0xFFFFu64 << sh) | imm16 << sh;
    return (true, ast::pick(sf, nv, nv & 0xFFFFFFFFu64));
}

// Whole-function non-escaped spill-slot and constant/symbol CSE via `codegen::postreg::solve`.
// Verifies no SP mutation or address escape into `[lo..hi)` before patching words in place.
fn pass3_postreg(buf: &mut MirBuf, flags: []u8, allow_promo: bool, record_cleared: bool) bool {
    let n = buf.insts.len();
    let nb = buf.z_blo.len();
    if n < 2 || nb == 0 {
        return false;
    }
    let has_local_win = buf.local_hi > buf.local_lo && buf.local_lo >= 0;
    let mut lo = ast::pick(has_local_win, buf.local_lo, buf.spill_lo);
    let mut hi = ast::pick(has_local_win, buf.local_hi, buf.spill_hi);
    let pre_bad = ast::pick(has_local_win, buf.local_bad, 0u64);
    let call_bad = ast::pick(has_local_win, buf.local_call_bad, 0u64);
    let mut sp_win_ok = lo >= 0 && hi > lo;
    if sp_win_ok {
        if (lo & 7) != 0 {
            lo = lo + 7 & ~7i32;
        }
        if hi > lo + 512 {
            hi = lo + 512;
        }
        sp_win_ok = hi > lo;
    }
    let has_spill_area = sp_win_ok && buf.spill_hi > buf.spill_lo && buf.spill_lo >= 0;
    let mut full_spill_range = has_spill_area && lo <= buf.spill_lo && hi >= buf.spill_hi;
    let spill_mask = if has_spill_area && buf.spill_lo >= lo && buf.spill_lo < hi {
        spill_slot_mask(buf.spill_lo, (buf.spill_hi.min(hi) - buf.spill_lo).max(0), lo, hi)
    } else {
        0u64
    };
    let mut bad_slots: u64 = pre_bad;
    // Phase 1: scan `buf.insts` to verify the stack window `[lo..hi)` has no
    // SP mutation or escaped slot address, and collect candidate spill/const ops.
    if sp_win_ok {
        for i in 0..n {
            let mi = buf.insts[i];
            if (mi.fl & MF_DEAD) != 0 {
                continue;
            }
            if (mi.wr & SP_BIT) != 0 {
                sp_win_ok = false;
                break;
            }
            if (mi.rd & SP_BIT) != 0 && (mi.fl & (MF_LOAD | MF_STORE)) == 0 {
                if (mi.w & 0xFF800000) == 0x91000000 && (mi.w >> 5 & 31) == a::SP {
                    let rd = mi.w & 31;
                    let sh = (mi.w >> 22 & 1) != 0;
                    if sh {
                        let page_off = (mi.w >> 10 & 0xFFF) as i32 << 12;
                        if page_off >= hi || page_off + 4095 < lo {
                            continue;
                        }
                        if i + 1 < n {
                            let m1 = buf.insts[i + 1];
                            if (m1.fl & MF_DEAD) == 0 && (m1.w & 0xFFC00000) == 0x91000000 && (m1.w & 31) == rd && (m1.w >> 5 & 31) == rd {
                                let full_off = page_off + (m1.w >> 10 & 0xFFF) as i32;
                                if full_off >= hi || full_off < lo {
                                    continue;
                                }
                                let bit = 1u64 << (full_off - lo >> 3) as u64;
                                if (pre_bad & bit) != 0 {
                                    continue;
                                }
                                if (call_bad & bit) != 0 {
                                    let rdb = gbit(rd, false);
                                    let mut call_only = false;
                                    for k in i + 2..n {
                                        let mk = buf.insts[k];
                                        if (mk.fl & MF_DEAD) != 0 {
                                            continue;
                                        }
                                        if (mk.fl & MF_CALL) != 0 {
                                            if rd <= 7 && (k >= buf.call_clob.len() || buf.call_clob[k] == 0 || (buf.call_clob[k] & rdb) != 0) {
                                                call_only = true;
                                            }
                                            break;
                                        }
                                        if (mk.fl & (MF_BRANCH | MF_PIN)) != 0 || (mk.rd & rdb) != 0 {
                                            break;
                                        }
                                        if (mk.wr & rdb) != 0 {
                                            call_only = true;
                                            break;
                                        }
                                    }
                                    if call_only {
                                        continue;
                                    }
                                }
                            }
                        }
                        sp_win_ok = false;
                        break;
                    }
                    let imm = (mi.w >> 10 & 0xFFF) as i32;
                    if imm >= hi || imm < lo {
                        continue;
                    }
                    let sbit = 1u64 << (imm - lo >> 3) as u64;
                    if (pre_bad & sbit) != 0 {
                        continue;
                    }
                    if (call_bad & sbit) != 0 {
                        let rdb = gbit(rd, false);
                        let mut call_only = false;
                        for k in i + 1..n {
                            let mk = buf.insts[k];
                            if (mk.fl & MF_DEAD) != 0 {
                                continue;
                            }
                            if (mk.fl & MF_CALL) != 0 {
                                if rd <= 7 && (k >= buf.call_clob.len() || buf.call_clob[k] == 0 || (buf.call_clob[k] & rdb) != 0) {
                                    call_only = true;
                                }
                                break;
                            }
                            if (mk.fl & (MF_BRANCH | MF_PIN)) != 0 || (mk.rd & rdb) != 0 {
                                break;
                            }
                            if (mk.wr & rdb) != 0 {
                                call_only = true;
                                break;
                            }
                        }
                        if call_only {
                            continue;
                        }
                    }
                    if has_spill_area && imm < buf.spill_lo {
                        bad_slots |= spill_slot_mask(imm, buf.spill_lo - imm, lo, hi);
                    } else {
                        bad_slots |= spill_slot_mask(imm, hi - imm, lo, hi);
                        full_spill_range = false;
                    }
                    continue;
                }
                sp_win_ok = false;
                break;
            }
        }
    }
    let mut has_spills = false;
    let mut slot_sz: [u8; 64] = [0; 64];
    if sp_win_ok {
        for i in 0..n {
            let mi = buf.insts[i];
            if (mi.fl & MF_DEAD) != 0 || (mi.rd & SP_BIT) == 0 || (mi.fl & (MF_LOAD | MF_STORE)) == 0 {
                continue;
            }
            if (mi.fl & MF_WB) != 0 {
                sp_win_ok = false;
                break;
            }
            let (sok, sm, _, _, srn, soff) = decode_single_ldst(mi.w);
            if sok && srn == a::SP {
                let sz = 1i32 << a::msize(sm) as i32;
                if soff < lo && soff + sz > lo || soff < hi && soff + sz > hi {
                    bad_slots |= spill_slot_mask(soff.max(lo), (soff + sz).min(hi) - soff.max(lo), lo, hi);
                    continue;
                }
                if soff >= lo && soff < hi {
                    let smk = spill_slot_mask(soff, sz, lo, hi);
                    if (smk & bad_slots) == 0 {
                        has_spills = true;
                    }
                    if (mi.fl & (MF_PIN | MF_VOL)) != 0 || (soff - lo & 7) != 0 {
                        bad_slots |= smk;
                    } else if sz <= 16 {
                        let s0 = (soff - lo >> 3 & 63) as usize;
                        if slot_sz[s0] == 0 {
                            slot_sz[s0] = sz as u8;
                        } else if slot_sz[s0] != sz as u8 {
                            bad_slots |= smk;
                        }
                        if sz == 16 && s0 + 1 < 64 {
                            if slot_sz[s0 + 1] == 0 {
                                slot_sz[s0 + 1] = 16;
                            } else if slot_sz[s0 + 1] != 16 {
                                bad_slots |= smk;
                            }
                        }
                    }
                }
                continue;
            }
            let (pok, pm, _, _, _, prn, poff) = decode_pair_ldst(mi.w);
            if pok && prn == a::SP {
                let esz = 1i32 << a::msize(pm) as i32;
                let sz = esz * 2;
                if poff < lo && poff + sz > lo || poff < hi && poff + sz > hi {
                    bad_slots |= spill_slot_mask(poff.max(lo), (poff + sz).min(hi) - poff.max(lo), lo, hi);
                    continue;
                }
                if poff >= lo && poff < hi {
                    let smk = spill_slot_mask(poff, sz, lo, hi);
                    if (smk & bad_slots) == 0 {
                        has_spills = true;
                    }
                    if (mi.fl & (MF_PIN | MF_VOL)) != 0 || (poff - lo & 7) != 0 || esz < 8 {
                        bad_slots |= smk;
                    } else {
                        let s0 = (poff - lo >> 3) as usize;
                        let nslots = (sz >> 3) as usize;
                        for q in 0..nslots {
                            if s0 + q < 64 {
                                if slot_sz[s0 + q] == 0 {
                                    slot_sz[s0 + q] = esz as u8;
                                } else if slot_sz[s0 + q] != esz as u8 {
                                    bad_slots |= smk;
                                }
                            }
                        }
                    }
                }
                continue;
            }
            if mi.sub == MS_REG && mi.rn == a::SP as u8 && mi.rm < 31 {
                let opt = mi.w >> 13 & 7;
                if opt == 2 || opt == 3 || opt == 6 {
                    let (kok, kval0) = decode_sp_reg_off(&buf.insts, flags, i, mi.rm);
                    if kok {
                        let ext_v: i64 = if opt == 6 {
                            (kval0 as u32) as i32
                        } else if opt == 2 {
                            kval0 as u32
                        } else {
                            kval0
                        };
                        let sh = if (mi.w & 0x1000) != 0 {
                            a::msize(mi.sz) as i64
                        } else {
                            0i64
                        };
                        let sc = ext_v << sh;
                        let sz = 1i32 << a::msize(mi.sz) as i32;
                        if sc >= -0x40000000 && sc <= 0x40000000 {
                            let kval = sc as i32;
                            if kval >= hi || kval + sz <= lo {
                                continue;
                            }
                            bad_slots |= spill_slot_mask(kval.max(lo), (kval + sz).min(hi) - kval.max(lo), lo, hi);
                            continue;
                        }
                    }
                }
            }
            sp_win_ok = false;
            break;
        }
    }
    if !sp_win_ok {
        has_spills = false;
        full_spill_range = false;
    }
    let mut mat_cnt: u32 = 0;
    if allow_promo {
        let mut i_m: usize = 0;
        while i_m < n && mat_cnt < 2 {
            let mi = buf.insts[i_m];
            if (mi.fl & MF_DEAD) == 0 {
                if i_m < buf.sym_mat_key.len() && buf.sym_mat_key[i_m] != 0 && i_m + 1 < n && (buf.insts[i_m + 1].fl & MF_DEAD) == 0 && (mi.w & 0x9F000000) == 0x90000000 {
                    mat_cnt += 1;
                    i_m += 2;
                    continue;
                }
                if (mi.fl & MF_PIN) == 0 {
                    let (mok, _, _, _) = decode_mov_imm_head(mi.w);
                    if mok {
                        mat_cnt += 1;
                    }
                }
            }
            i_m += 1;
        }
    }
    let has_mats = mat_cnt >= 2;
    if !has_spills && !has_mats {
        if record_cleared && sp_win_ok && full_spill_range && spill_mask != 0 && (bad_slots & spill_mask) == 0 {
            buf.spill_cleared = true;
            buf.new_spill_top = 0;
        }
        return false;
    }

    buf.post.clear();
    // Phase 2: build `postreg::Op` stream and run `codegen::postreg::solve`.
    build_postreg_blocks(buf, flags);
    buf.post.ops.reserve(n);
    for i in 0..n {
        let mi = buf.insts[i];
        let fl_i = flags[i];
        let mut rfl: u16 = 0;
        let mut rd: u64 = mi.rd;
        let mut wr: u64 = mi.wr;
        let mut clob: u64 = 0;
        let mut smask: u64 = 0;
        let mut slot: i16 = pr::NO_SLOT;
        let mut reg: u8 = pr::NO_REG;
        let mut src: u8 = pr::NO_REG;
        let mut width: u8 = 0;
        if (mi.fl & MF_DEAD) != 0 {
            rfl |= pr::RF_DEAD;
        } else if (fl_i & 32) != 0 {
            rfl |= pr::RF_NORET;
            if (mi.fl & MF_CALL) != 0 {
                let crd = if i < buf.call_rd.len() {
                    buf.call_rd[i] | SP_BIT
                } else {
                    CALL_ALL_RD
                };
                rd |= crd;
            }
        } else if (mi.fl & MF_CALL) != 0 {
            rfl |= pr::RF_CALL;
            let crd = if i < buf.call_rd.len() {
                buf.call_rd[i] | SP_BIT
            } else {
                CALL_ALL_RD
            };
            let raw_clob = if i < buf.call_clob.len() {
                buf.call_clob[i]
            } else {
                0u64
            };
            rd |= crd;
            wr = 0;
            if raw_clob != 0 {
                clob = raw_clob | 0x40030000u64;
            } else {
                // Unknown/unannotated call: keep all caller-saved registers live across it in backward
                // liveness (`rd`) while still blocking forward propagation and spill promotion (`clob`).
                let unk_clob = 0x4007FFFFu64 | CALL_FP_CLOB;
                rd |= unk_clob;
                clob = unk_clob;
            }
        } else if mi.op == MO_BR {
            if mi.sub == 6 {
                rfl |= pr::RF_RET;
                rd = 0;
                wr = 0;
            } else {
                wr = 0;
            }
        } else if (mi.fl & MF_PIN) != 0 && mi.op == MO_OTHER {
            rfl |= pr::RF_UNKNOWN_MEM;
            rd = ~0u64;
            wr = 0;
        } else if (mi.rd & SP_BIT) != 0 && (mi.fl & (MF_LOAD | MF_STORE)) != 0 {
            let (sok, sm, sload, srt, srn, soff) = decode_single_ldst(mi.w);
            if sp_win_ok && sok && srn == a::SP && soff >= lo && soff < hi {
                let sz = 1i32 << a::msize(sm) as i32;
                smask = spill_slot_mask(soff, sz, lo, hi);
                let fp = sm >= a::M_VB;
                rfl |= ast::pick(sload, pr::RF_SPILL_LD, pr::RF_SPILL_ST);
                if fp {
                    rfl |= pr::RF_FP;
                }
                if (mi.fl & (MF_PIN | MF_WB | MF_VOL)) != 0 {
                    rfl |= pr::RF_PIN;
                } else if sload {
                    rfl |= pr::RF_PURE;
                }
                if (soff - lo & 7) == 0 && (sz <= 8 || fp && sm == a::M_VQ && soff + 16 <= hi) {
                    slot = (soff - lo >> 3) as i16;
                    width = sz as u8;
                    if !fp {
                        reg = if sload {
                            ast::pick(srt < 31, srt as u8, pr::NO_REG)
                        } else {
                            ast::pick(srt < 31, srt as u8, pr::ZERO_REG)
                        };
                        if sm == a::M_B || sm == a::M_H || sm == a::M_W || sm == a::M_X {
                            rfl |= pr::RF_FWD_OK;
                        }
                        if sm == a::M_W || sm == a::M_X {
                            rfl |= pr::RF_PROMOTE_OK;
                        }
                    } else if sm == a::M_VS || sm == a::M_VD || sm == a::M_VQ {
                        reg = (32 + (srt & 31)) as u8;
                        rfl |= pr::RF_FWD_OK | pr::RF_PROMOTE_OK;
                    }
                }
            } else {
                let (pok, pm, pload, pr1, pr2, prn, poff) = decode_pair_ldst(mi.w);
                if sp_win_ok && pok && prn == a::SP && poff >= lo && poff < hi {
                    let esz = 1i32 << a::msize(pm) as i32;
                    smask = spill_slot_mask(poff, esz * 2, lo, hi);
                    let fp = pm >= a::M_VB;
                    rfl |= pr::RF_PAIR | ast::pick(pload, pr::RF_SPILL_LD, pr::RF_SPILL_ST);
                    if fp {
                        rfl |= pr::RF_FP;
                    }
                    if (mi.fl & (MF_PIN | MF_WB | MF_VOL)) != 0 {
                        rfl |= pr::RF_PIN;
                    } else if pload {
                        rfl |= pr::RF_PURE;
                    }
                    if (poff - lo & 7) == 0 && esz == 8 {
                        slot = (poff - lo >> 3) as i16;
                        width = esz as u8;
                        if !fp && pm == a::M_X {
                            reg = if pload {
                                ast::pick(pr1 < 31, pr1 as u8, pr::NO_REG)
                            } else {
                                ast::pick(pr1 < 31, pr1 as u8, pr::ZERO_REG)
                            };
                            src = if pload {
                                ast::pick(pr2 < 31, pr2 as u8, pr::NO_REG)
                            } else {
                                ast::pick(pr2 < 31, pr2 as u8, pr::ZERO_REG)
                            };
                        } else if fp && pm == a::M_VD {
                            reg = (32 + (pr1 & 31)) as u8;
                            src = (32 + (pr2 & 31)) as u8;
                        }
                    }
                }
            }
        } else if mi.op == MO_MOV && (mi.fl & (MF_PIN | MF_WFLAGS)) == 0 {
            if (mi.fl & MF_FP) == 0 && (mi.w & 0xFFE0FFE0) == 0xAA0003E0 {
                let mrd = mi.w & 31;
                let mrm = mi.w >> 16 & 31;
                if mrd < 31 && mrm < 31 && mrd != mrm {
                    rfl |= pr::RF_COPY | pr::RF_FULL_COPY | pr::RF_PURE;
                    reg = mrd as u8;
                    src = mrm as u8;
                }
            } else if (mi.fl & MF_FP) != 0 && mi.dst < 32 && mi.rn < 32 && mi.dst != mi.rn {
                if mi.sub == 2 && (mi.fl & MF_SF64) != 0 {
                    rfl |= pr::RF_COPY | pr::RF_FULL_COPY | pr::RF_FP | pr::RF_PURE;
                    reg = 32 + mi.dst;
                    src = 32 + mi.rn;
                } else if mi.sub == 1 {
                    rfl |= pr::RF_COPY | pr::RF_FP | pr::RF_PURE;
                    reg = 32 + mi.dst;
                    src = 32 + mi.rn;
                }
            }
        }
        buf.post.ops.push(
            pr::RegOp {
                rd: rd,
                wr: wr,
                clob: clob,
                smask: smask,
                fl: rfl,
                slot: slot,
                reg: reg,
                src: src,
                width: width,
                _pad: 0,
            },
        );
    }

    if has_mats {
        buf.post.mat_key.resize_default(n);
        buf.post.mat_cost.resize_default(n);
        buf.post.mat_span.resize_default(n);
        for b in 0..nb {
            let bk = buf.post.blocks[b];
            let mut i = bk.lo as usize;
            let bhi = bk.hi as usize;
            while i < bhi {
                let mi = buf.insts[i];
                if (mi.fl & MF_DEAD) != 0 {
                    i += 1;
                    continue;
                }
                if i < buf.sym_mat_key.len() && buf.sym_mat_key[i] != 0 && i + 1 < bhi && (flags[i + 1] & 1) == 0 && (buf.insts[i + 1].fl & MF_DEAD) == 0 && (mi.w & 0x9F000000) == 0x90000000 {
                    let rd = mi.w & 31;
                    if rd < 31 {
                        let p0 = buf.post.ops.index_mut(i);
                        p0.fl = pr::RF_MAT;
                        p0.rd = 0;
                        p0.wr = 1u64 << rd as u64;
                        p0.clob = 0;
                        p0.reg = rd as u8;
                        let p1 = buf.post.ops.index_mut(i + 1);
                        p1.fl &= ~(pr::RF_PIN | pr::RF_PURE | pr::RF_UNKNOWN_MEM);
                        buf.post.mat_key[i] = buf.sym_mat_key[i];
                        buf.post.mat_cost[i] = 2;
                        buf.post.mat_span[i] = 2;
                        i += 2;
                        continue;
                    }
                }
                if (mi.fl & MF_PIN) == 0 {
                    let (mok, sf, rd, mut val) = decode_mov_imm_head(mi.w);
                    if mok {
                        let mut span: usize = 1;
                        while i + span < bhi && span < 4 && (flags[i + span] & 1) == 0 {
                            let mj = buf.insts[i + span];
                            if (mj.fl & (MF_DEAD | MF_PIN)) != 0 {
                                break;
                            }
                            let (kok, nv) = decode_movk_step(mj.w, sf, rd, val);
                            if !kok {
                                break;
                            }
                            val = nv;
                            span += 1;
                        }
                        let p0 = buf.post.ops.index_mut(i);
                        p0.fl |= pr::RF_MAT;
                        p0.reg = rd as u8;
                        buf.post.mat_key[i] = pr::mat_const_key(val);
                        buf.post.mat_cost[i] = span as u8;
                        buf.post.mat_span[i] = span as u8;
                        i += span;
                        continue;
                    }
                }
                i += 1;
            }
        }
    }

    let x18_bit = ast::pick(buf.is_linux_x18, 1u64 << 18, 0u64);
    let gp_cs = ast::pick(buf.is_pm, 0x3u64, 0xFFFFu64 | x18_bit);
    let gp_pool = ast::pick(buf.is_pm, 0x1FF80003u64, 0x1FF8FFFFu64 | x18_bit);
    let cfg = pr::Cfg {
        all_regs: ~0u64,
        ret_live: ~buf.dead_at_ret,
        gp_promo_pool: gp_pool,
        fp_promo_pool: 0x3FFFFFFFu64 << 32,
        fp16_call_clob: 0xFFu64 << 40,
        caller_saved: gp_cs | CALL_FP_CLOB,
        saved_csr: pair_round_csr(buf.saved_csr),
        avoid_mask: buf.avoid_mask,
        bad_slots: bad_slots,
        call_bad: call_bad & ~bad_slots,
        has_spills: has_spills,
        has_copies: true,
        has_mats: has_mats,
        want_liveness: false,
        allow_promote: allow_promo,
        allow_dead_pure: true,
    };
    let solved = pr::solve(&mut buf.post, cfg);
    let mut changed = false;
    let mut unapplied = false;
    // Phase 3: apply solver actions (remat/copy/CSE rewrites and dead-store kills),
    // track dropped relocations, and record completely eliminated spill slots.
    if solved {
        for i in 0..n {
            let a_k = buf.post.act[i];
            if a_k == pr::ACT_NONE {
                continue;
            }
            let mi = buf.insts[i];
            if a_k == pr::ACT_DEL {
                buf.insts.index_mut(i).fl = buf.insts[i].fl & ~MF_PIN | MF_DEAD;
                if i < buf.sym_mat_key.len() && (buf.sym_mat_key[i] != 0 || i > 0 && buf.sym_mat_key[i - 1] != 0) {
                    buf.drop_rel_at.push(i as u32);
                }
                changed = true;
            } else if a_k == pr::ACT_CSE_MAT {
                let src_r = buf.post.act_reg[i] as u32;
                let dst_r = buf.post.ops[i].reg as u32;
                if src_r < 31 && dst_r < 31 {
                    if src_r == dst_r {
                        buf.insts.index_mut(i).fl = buf.insts[i].fl & ~MF_PIN | MF_DEAD;
                    } else {
                        buf.insts[i] = decode_minst(a::mov_reg(true, dst_r, src_r), mi.src, false);
                    }
                    if i < buf.sym_mat_key.len() && buf.sym_mat_key[i] != 0 {
                        buf.drop_rel_at.push(i as u32);
                    }
                    changed = true;
                } else {
                    unapplied = true;
                }
            } else if a_k == pr::ACT_FWD_ST || a_k == pr::ACT_FWD_LD {
                let (sok, sm, sload, srt, _, _) = decode_single_ldst(mi.w);
                if sok && sload {
                    let ar = buf.post.act_reg[i];
                    let is_fp = sm >= a::M_VB;
                    let r1 = if is_fp {
                        if ar >= 32 && ar < 64 {
                            (ar - 32) as u32
                        } else {
                            0xFFFFFFFFu32
                        }
                    } else if ar == pr::ZERO_REG {
                        31u32
                    } else if ar < 31 {
                        ar as u32
                    } else {
                        0xFFFFFFFFu32
                    };
                    let fw = if r1 == 0xFFFFFFFFu32 {
                        0xFFFFFFFFu32
                    } else if a_k == pr::ACT_FWD_LD {
                        cse_load_word(sm, r1, srt)
                    } else {
                        fwd_store_word(sm, r1, srt)
                    };
                    if fw == 0 {
                        buf.insts.index_mut(i).fl |= MF_DEAD;
                        changed = true;
                    } else if fw != 0xFFFFFFFF {
                        buf.insts[i] = decode_minst(fw, mi.src, false);
                        changed = true;
                    } else {
                        unapplied = true;
                    }
                } else {
                    unapplied = true;
                }
            } else if a_k == pr::ACT_HALF_ST1 || a_k == pr::ACT_HALF_ST2 {
                let (pok, pm, pload, pr1, pr2, _, poff) = decode_pair_ldst(mi.w);
                if pok && !pload {
                    let esz = 1i32 << a::msize(pm) as i32;
                    let (rt, off) = if a_k == pr::ACT_HALF_ST1 {
                        (pr1, poff)
                    } else {
                        (pr2, poff + esz)
                    };
                    if a::uimm_fits(pm, off) {
                        buf.insts[i] = decode_minst(a::ldst_uimm(pm, false, rt, a::SP, off as u32), mi.src, false);
                        changed = true;
                    } else {
                        unapplied = true;
                    }
                } else {
                    unapplied = true;
                }
            } else if a_k == pr::ACT_PROMO_ST {
                let (sok, sm, sload, srt, _, _) = decode_single_ldst(mi.w);
                let rk = buf.post.act_reg[i] as u32;
                if sok && !sload {
                    if sm >= a::M_VB && rk >= 32 && rk < 64 {
                        let vrk = rk - 32;
                        if vrk == srt {
                            buf.insts.index_mut(i).fl |= MF_DEAD;
                            changed = true;
                        } else if sm == a::M_VQ {
                            buf.insts[i] = decode_minst(a::vmov(true, vrk, srt), mi.src, false);
                            changed = true;
                        } else if sm == a::M_VD {
                            buf.insts[i] = decode_minst(a::fmov(true, vrk, srt), mi.src, false);
                            changed = true;
                        } else if sm == a::M_VS {
                            buf.insts[i] = decode_minst(a::fmov(false, vrk, srt), mi.src, false);
                            changed = true;
                        } else {
                            unapplied = true;
                        }
                    } else if sm < a::M_VB && rk < 31 {
                        let rsrc = ast::pick(srt == 31, a::ZR, srt);
                        if sm == a::M_X && rk == rsrc {
                            buf.insts.index_mut(i).fl |= MF_DEAD;
                        } else {
                            buf.insts[i] = decode_minst(a::mov_reg(sm == a::M_X, rk, rsrc), mi.src, false);
                        }
                        changed = true;
                    } else {
                        unapplied = true;
                    }
                } else {
                    unapplied = true;
                }
            } else if a_k == pr::ACT_PROMO_LD {
                let (sok, sm, sload, srt, _, _) = decode_single_ldst(mi.w);
                let rk = buf.post.act_reg[i] as u32;
                if sok && sload {
                    if sm >= a::M_VB && rk >= 32 && rk < 64 {
                        let vrk = rk - 32;
                        if srt == vrk {
                            buf.insts.index_mut(i).fl |= MF_DEAD;
                            changed = true;
                        } else if sm == a::M_VQ {
                            buf.insts[i] = decode_minst(a::vmov(true, srt, vrk), mi.src, false);
                            changed = true;
                        } else if sm == a::M_VD {
                            buf.insts[i] = decode_minst(a::fmov(true, srt, vrk), mi.src, false);
                            changed = true;
                        } else if sm == a::M_VS {
                            buf.insts[i] = decode_minst(a::fmov(false, srt, vrk), mi.src, false);
                            changed = true;
                        } else {
                            unapplied = true;
                        }
                    } else if sm < a::M_VB && srt < 31 && rk < 31 {
                        if sm == a::M_X && srt == rk {
                            buf.insts.index_mut(i).fl |= MF_DEAD;
                        } else {
                            buf.insts[i] = decode_minst(a::mov_reg(sm == a::M_X, srt, rk), mi.src, false);
                        }
                        changed = true;
                    } else {
                        unapplied = true;
                    }
                } else {
                    unapplied = true;
                }
            }
        }
        buf.stats.st_ld_fwd += buf.post.st_ld_fwd;
        buf.stats.dead_store += buf.post.dead_store;
    }
    if buf.post.sp_out.len() == nb {
        let mut bounced = false;
        for b in 0..nb {
            let bk = buf.post.blocks[b];
            let mut cur_sp = buf.post.sp_out[b];
            let mut k = bk.hi as usize;
            while k > bk.lo as usize {
                k -= 1;
                let op = buf.post.ops[k];
                if (op.fl & pr::RF_DEAD) != 0 || (buf.insts[k].fl & MF_DEAD) != 0 {
                    continue;
                }
                if (op.fl & (pr::RF_RET | pr::RF_NORET)) != 0 {
                    cur_sp = 0;
                    continue;
                }
                if (op.fl & pr::RF_UNKNOWN_MEM) != 0 {
                    cur_sp = ~0u64;
                    continue;
                }
                if (op.fl & pr::RF_CALL) != 0 {
                    cur_sp |= cfg.call_bad;
                }
                if (op.fl & (pr::RF_PAIR | pr::RF_SPILL_LD | pr::RF_PIN)) == (pr::RF_PAIR | pr::RF_SPILL_LD) && (op.smask & bad_slots) == 0 && (cur_sp & op.smask) == 0 {
                    let mj = buf.insts[k];
                    let (pok2, pm2, pload2, d1, d2, rn2, off2) = decode_pair_ldst(mj.w);
                    if pok2 && pload2 && rn2 == a::SP && d1 != d2 && (pm2 == a::M_X || pm2 == a::M_VD || pm2 == a::M_VQ) {
                        let mut p = k;
                        let mut found_p = false;
                        while p > bk.lo as usize {
                            p -= 1;
                            if (buf.insts[p].fl & MF_DEAD) != 0 {
                                continue;
                            }
                            found_p = true;
                            break;
                        }
                        if found_p && (buf.insts[p].fl & (MF_PIN | MF_WB | MF_VOL | MF_STORE)) == MF_STORE {
                            let mp = buf.insts[p];
                            let (pok1, pm1, pload1, r1a, r1b, rn1, off1) = decode_pair_ldst(mp.w);
                            if pok1 && !pload1 && pm1 == pm2 && rn1 == a::SP && off1 == off2 && !(d1 == r1b && d2 == r1a) {
                                let fw1 = fwd_store_word(pm1, r1a, d1);
                                let fw2 = fwd_store_word(pm1, r1b, d2);
                                if fw1 != 0xFFFFFFFF && fw2 != 0xFFFFFFFF {
                                    let (w_first, w_second) = if d1 != r1b {
                                        (fw1, fw2)
                                    } else {
                                        (fw2, fw1)
                                    };
                                    if w_first == 0 {
                                        buf.insts.index_mut(p).fl |= MF_DEAD;
                                    } else {
                                        buf.insts[p] = decode_minst(w_first, mp.src, false);
                                    }
                                    if w_second == 0 {
                                        buf.insts.index_mut(k).fl |= MF_DEAD;
                                    } else {
                                        buf.insts[k] = decode_minst(w_second, mj.src, false);
                                    }
                                    buf.post.ops.index_mut(p).fl |= pr::RF_DEAD;
                                    buf.post.ops.index_mut(k).fl |= pr::RF_DEAD;
                                    buf.stats.st_ld_fwd += 1;
                                    buf.stats.dead_store += 1;
                                    changed = true;
                                    bounced = true;
                                    continue;
                                }
                            }
                        }
                    }
                }
                if (op.fl & pr::RF_SPILL_LD) != 0 {
                    cur_sp |= op.smask;
                } else if (op.fl & pr::RF_SPILL_ST) != 0 && (op.smask & bad_slots) == 0 && op.slot >= 0 {
                    cur_sp &= ~op.smask;
                }
            }
        }
        if bounced {
            let mut rem: u64 = 0;
            for i in 0..n {
                let op = buf.post.ops[i];
                if (op.fl & pr::RF_DEAD) == 0 && (op.fl & (pr::RF_SPILL_LD | pr::RF_SPILL_ST)) != 0 {
                    rem |= op.smask;
                }
            }
            buf.post.live_slots = rem;
        }
    }
    if buf.drop_rel_at.len() != 0 && buf.sym_mat_key.len() != 0 {
        for q in 0..buf.drop_rel_at.len() {
            let at = buf.drop_rel_at[q] as usize;
            if at < buf.sym_mat_key.len() {
                buf.sym_mat_key[at] = 0;
            }
        }
    }
    if record_cleared && full_spill_range && spill_mask != 0 && (bad_slots & spill_mask) == 0 && !unapplied {
        let mut live_sp = buf.post.live_slots & spill_mask;
        if live_sp == 0 {
            buf.spill_cleared = true;
            buf.new_spill_top = 0;
        } else if buf.spill_hi > buf.spill_lo {
            let spill_top = (buf.spill_hi - buf.spill_lo) as u32;
            let mut link_next: u64 = 0;
            let mut align16: u64 = 0;
            let mut can_compact = true;
            for i in 0..n {
                let mi = buf.insts[i];
                if (mi.fl & MF_DEAD) != 0 || (mi.rd & SP_BIT) == 0 || (mi.fl & (MF_LOAD | MF_STORE)) == 0 {
                    continue;
                }
                let (sok, sm, _, _, srn, soff) = decode_single_ldst(mi.w);
                if sok && srn == a::SP {
                    let span = 1i32 << a::msize(sm) as i32;
                    if soff + span > buf.spill_lo && soff < buf.spill_hi {
                        if soff < buf.spill_lo || soff + span > buf.spill_hi || (soff - lo & 7) != 0 || span > 16 {
                            can_compact = false;
                            break;
                        }
                        live_sp |= spill_slot_mask(soff, span, lo, hi) & spill_mask;
                        let s0 = (soff - lo >> 3) as u64;
                        if span == 16 {
                            align16 |= 1u64 << s0;
                            link_next |= 1u64 << s0;
                        }
                    }
                    continue;
                }
                let (pok, pm, _, _, _, prn, poff) = decode_pair_ldst(mi.w);
                if pok && prn == a::SP {
                    let span = 2i32 << a::msize(pm) as i32;
                    if poff + span > buf.spill_lo && poff < buf.spill_hi {
                        if poff < buf.spill_lo || poff + span > buf.spill_hi || (poff - lo & 7) != 0 {
                            can_compact = false;
                            break;
                        }
                        live_sp |= spill_slot_mask(poff, span, lo, hi) & spill_mask;
                        let s0 = (poff - lo >> 3) as u64;
                        let nslots = (span + 7 >> 3) as u64;
                        if a::msize(pm) >= 4 {
                            align16 |= 1u64 << s0;
                        }
                        for k in 0..nslots - 1 {
                            link_next |= 1u64 << s0 + k;
                        }
                    }
                    continue;
                }
                can_compact = false;
                break;
            }
            if can_compact && live_sp != 0 && live_sp != spill_mask {
                let mut remap: [i32; 64] = [-1; 64];
                let (shrinks, new_top) = pr::plan_spill_compact(
                    live_sp,
                    link_next,
                    align16,
                    lo,
                    buf.spill_lo,
                    spill_top,
                    &mut remap,
                );
                if shrinks {
                    let mut all_ok = true;
                    for i in 0..n {
                        let mi = buf.insts[i];
                        if (mi.fl & MF_DEAD) != 0 || (mi.rd & SP_BIT) == 0 || (mi.fl & (MF_LOAD | MF_STORE)) == 0 {
                            continue;
                        }
                        let (sok, _, _, _, srn, soff) = decode_single_ldst(mi.w);
                        if sok && srn == a::SP && soff >= buf.spill_lo && soff < buf.spill_hi {
                            let noff = remap[(soff - lo >> 3 & 63) as usize];
                            let (ok, _) = rewrite_sp_off(mi.w, noff);
                            if noff < 0 || !ok {
                                all_ok = false;
                                break;
                            }
                            continue;
                        }
                        let (pok, _, _, _, _, prn, poff) = decode_pair_ldst(mi.w);
                        if pok && prn == a::SP && poff >= buf.spill_lo && poff < buf.spill_hi {
                            let noff = remap[(poff - lo >> 3 & 63) as usize];
                            let (ok, _) = rewrite_sp_off(mi.w, noff);
                            if noff < 0 || !ok {
                                all_ok = false;
                                break;
                            }
                        }
                    }
                    if all_ok {
                        for i in 0..n {
                            let mi = buf.insts[i];
                            if (mi.fl & MF_DEAD) != 0 || (mi.rd & SP_BIT) == 0 || (mi.fl & (MF_LOAD | MF_STORE)) == 0 {
                                continue;
                            }
                            let (sok, _, _, _, srn, soff) = decode_single_ldst(mi.w);
                            if sok && srn == a::SP && soff >= buf.spill_lo && soff < buf.spill_hi {
                                let noff = remap[(soff - lo >> 3 & 63) as usize];
                                if noff != soff {
                                    let (_, nw) = rewrite_sp_off(mi.w, noff);
                                    buf.insts.index_mut(i).w = nw;
                                    changed = true;
                                }
                                continue;
                            }
                            let (pok, _, _, _, _, prn, poff) = decode_pair_ldst(mi.w);
                            if pok && prn == a::SP && poff >= buf.spill_lo && poff < buf.spill_hi {
                                let noff = remap[(poff - lo >> 3 & 63) as usize];
                                if noff != poff {
                                    let (_, nw) = rewrite_sp_off(mi.w, noff);
                                    buf.insts.index_mut(i).w = nw;
                                    changed = true;
                                }
                            }
                        }
                        buf.new_spill_top = new_top;
                    }
                }
            }
        }
    }
    return changed;
}

fn pass4_pair_bounce_fold(insts: &mut Vector<MInst>, lo: usize, hi: usize, live_at_hi: u64, stats: &mut MirStats) bool {
    let mut changed = false;
    for i in lo..hi {
        let mi = insts[i];
        if (mi.fl & (MF_DEAD | MF_PIN | MF_WB | MF_VOL | MF_STORE)) != MF_STORE || mi.op != MO_STP {
            continue;
        }
        let (pok1, m1, pload1, r1a, r1b, rn1, off1) = decode_pair_ldst(mi.w);
        if !pok1 || pload1 {
            continue;
        }
        let fp = m1 == a::M_VS || m1 == a::M_VD || m1 == a::M_VQ;
        let sz1 = 1i32 << a::msize(m1) as i32;
        let bbit = gbit(rn1, true);
        let ra_bit = if fp {
            vbit(r1a)
        } else if r1a < 31 {
            gbit(r1a, false)
        } else {
            0u64
        };
        let rb_bit = if fp {
            vbit(r1b)
        } else if r1b < 31 {
            gbit(r1b, false)
        } else {
            0u64
        };
        let src_bits = ra_bit | rb_bit;
        let mut j = i + 1;
        let mut s1: u32 = 0;
        while j < hi && s1 < 16 {
            let mj = insts[j];
            if (mj.fl & MF_DEAD) != 0 {
                j += 1;
                continue;
            }
            if (mj.fl & (MF_PIN | MF_WB | MF_VOL | MF_LOAD)) == MF_LOAD && mj.op == MO_LDP {
                let (pok2, pm2, pload2, d1, d2, rn2, off2) = decode_pair_ldst(mj.w);
                if pok2 && pload2 && pm2 == m1 && rn2 == rn1 && off2 == off1 && d1 != d2 {
                    let d1_bit = ast::pick(fp, vbit(d1), gbit(d1, false));
                    let d2_bit = ast::pick(fp, vbit(d2), gbit(d2, false));
                    let dst_bits = d1_bit | d2_bit;
                    let mut nk = j + 1;
                    let mut s2: u32 = 0;
                    while nk < hi && s2 < 16 {
                        let mk = insts[nk];
                        if (mk.fl & MF_DEAD) != 0 {
                            nk += 1;
                            continue;
                        }
                        if (mk.fl & (MF_PIN | MF_WB | MF_VOL | MF_STORE)) == MF_STORE && mk.op == MO_STP {
                            let (pok3, pm3, pload3, pr1, pr2, prn3, _) = decode_pair_ldst(mk.w);
                            if pok3 && !pload3 && pm3 == m1 && pr1 == d1 && pr2 == d2 && (fp || prn3 != d1 && prn3 != d2) {
                                let mut d1_dead = false;
                                let mut d2_dead = false;
                                let mut d_used = false;
                                for m in nk + 1..hi {
                                    let mm = insts[m];
                                    if (mm.fl & MF_DEAD) != 0 {
                                        continue;
                                    }
                                    if !d1_dead && (mm.rd & d1_bit) != 0 || !d2_dead && (mm.rd & d2_bit) != 0 {
                                        d_used = true;
                                        break;
                                    }
                                    if (mm.wr & d1_bit) != 0 {
                                        d1_dead = true;
                                    }
                                    if (mm.wr & d2_bit) != 0 {
                                        d2_dead = true;
                                    }
                                    if d1_dead && d2_dead {
                                        break;
                                    }
                                }
                                if !d_used && (d1_dead || (live_at_hi & d1_bit) == 0) && (d2_dead || (live_at_hi & d2_bit) == 0) {
                                    let nw = mk.w & ~(31u32 | 31u32 << 10) | r1a | r1b << 10;
                                    insts[nk] = decode_minst(nw, mk.src, false);
                                    insts.index_mut(j).fl |= MF_DEAD;
                                    stats.st_ld_fwd += 1;
                                    changed = true;
                                }
                                break;
                            }
                        }
                        if (mk.fl & (MF_PIN | MF_CALL | MF_BRANCH | MF_VOL)) != 0 || (mk.wr & (src_bits | dst_bits)) != 0 || (mk.rd & dst_bits) != 0 {
                            break;
                        }
                        s2 += 1;
                        nk += 1;
                    }
                    if (insts[j].fl & MF_DEAD) != 0 {
                        j += 1;
                        continue;
                    }
                }
            }
            if (mj.fl & (MF_PIN | MF_CALL | MF_BRANCH | MF_VOL)) != 0 || (mj.wr & (bbit | src_bits)) != 0 {
                break;
            }
            if (mj.fl & MF_STORE) != 0 {
                if rn1 != a::SP {
                    break;
                }
                let (sok, sm, sload, _, srn, soff) = decode_single_ldst(mj.w);
                if sok && !sload && srn == a::SP && (soff + (1i32 << a::msize(sm) as i32) <= off1 || soff >= off1 + sz1 * 2) {
                    s1 += 1;
                    j += 1;
                    continue;
                }
                let (pok, pm, pload, _, _, prn, poff) = decode_pair_ldst(mj.w);
                if pok && !pload && prn == a::SP && (poff + (2i32 << a::msize(pm) as i32) <= off1 || poff >= off1 + sz1 * 2) {
                    s1 += 1;
                    j += 1;
                    continue;
                }
                break;
            }
            s1 += 1;
            j += 1;
        }
    }
    return changed;
}
/// Optimize `code` under per-word barrier/pin `flags`, writing surviving words into `out` and
/// a monotone old-to-new index map into `remap` (`remap[code.len()] == out.len()`).
pub(package) fn optimize(buf: &mut MirBuf, code: []u32, flags: []u8, out: &mut Vector<u32>, remap: &mut Vector<u32>) bool {
    let n = code.len();
    if n < 2 {
        return false;
    }
    buf.insts.truncate(0);
    buf.insts.reserve(n);
    let mut sp_or_fp_wr = false;
    for i in 0..n {
        let pinned = (flags[i] & 2) != 0;
        let mut mi = decode_minst(code[i], i as u32, pinned);
        if (flags[i] & 64) != 0 {
            mi.fl |= MF_NO_LDP;
        }
        if (flags[i] & 128) != 0 {
            mi.fl |= MF_VOL;
        }
        if (mi.wr & (SP_BIT | 1u64 << a::FP as u64)) != 0 {
            sp_or_fp_wr = true;
        }
        buf.insts.push(mi);
    }
    let fp_delta = if sp_or_fp_wr {
        0i32
    } else {
        buf.fp_delta
    };
    buf.used_fp_frame = false;
    buf.used_regs = ~0u64;
    buf.spill_cleared = false;
    buf.new_spill_top = pr::NONE;
    buf.drop_rel_at.truncate(0);

    compute_cfg_zbits(buf, flags);
    let mut changed = pass0_fallthrough_copy_prop(buf, flags);
    // Phase 1: CFG liveness, cross-block copy coalescing, and initial whole-function `pass3_postreg`.
    compute_cfg_liveness(buf, flags);
    let mut pre_ch = pass1_cross_block_coalesce(buf, flags, false);
    if pass3_postreg(buf, flags, false, false) {
        pre_ch = true;
    }
    if pre_ch {
        changed = true;
        compute_cfg_zbits(buf, flags);
        compute_cfg_liveness(buf, flags);
    }
    let mut zbits_carry: [u8; 32] = [0; 32];
    let mut i: usize = 0;
    while i < n {
        if (buf.insts[i].fl & MF_PIN) != 0 {
            let mi = buf.insts[i];
            if (flags[i] & 1) != 0 {
                let base = buf.z_iblk[i] as usize * 32;
                for r in 0..31usize {
                    zbits_carry[r] = buf.z_in[base + r];
                }
                zbits_carry[31] = 0;
            }
            zbits_step(mi, &mut zbits_carry);
            i += 1;
            continue;
        }
        let lo = i;
        if (flags[lo] & 1) != 0 || lo == buf.z_blo[buf.z_iblk[lo] as usize] as usize {
            let base = buf.z_iblk[lo] as usize * 32;
            for r in 0..31usize {
                zbits_carry[r] = buf.z_in[base + r];
            }
            zbits_carry[31] = 0;
        }
        i += 1;
        while i < n && (flags[i] & 1) == 0 && (buf.insts[i].fl & MF_PIN) == 0 {
            i += 1;
        }
        let hi = i;
        let zbits_in = zbits_carry;
        let mut live_at_hi = seg_live_at(buf, flags, hi);
        let mut live_after_br = if hi < n && hi + 1 == buf.z_bhi[buf.z_iblk[hi] as usize] as usize {
            buf.l_out[buf.z_iblk[hi] as usize]
        } else {
            live_at_hi
        };
        let c1 = if hi - lo >= 1 {
            pass1_segment(
                &mut buf.insts,
                flags,
                &buf.fix_tgt,
                lo,
                hi,
                buf.dead_at_ret,
                live_at_hi,
                live_after_br,
                &mut zbits_carry,
                &mut buf.stats,
            )
        } else {
            false
        };
        if c1 {
            live_at_hi = seg_live_at(buf, flags, hi);
        }
        let c2 = pass2_segment(
            &mut buf.insts,
            flags,
            &buf.fix_tgt,
            lo,
            hi,
            n,
            buf.dead_at_ret,
            live_at_hi,
            live_after_br,
            &zbits_in,
            &buf.l_in,
            &buf.l_out,
            &buf.z_iblk,
            &buf.z_bhi,
            &mut buf.stats,
        );
        if c2 {
            live_at_hi = seg_live_at(buf, flags, hi);
        }
        let (c3, c3_live) = if hi - lo >= 1 {
            pass3_segment(
                &mut buf.insts,
                flags,
                &mut buf.l_in,
                &mut buf.l_out,
                &mut buf.z_in,
                &buf.z_iblk,
                lo,
                hi,
                live_at_hi,
                &mut buf.stats,
            )
        } else {
            (false, 0u64)
        };
        if c3_live != 0 {
            live_at_hi |= c3_live;
            live_after_br |= c3_live;
        }
        let c3b = if c3 {
            zbits_carry = zbits_in;
            pass1_segment(
                &mut buf.insts,
                flags,
                &buf.fix_tgt,
                lo,
                hi,
                buf.dead_at_ret,
                live_at_hi,
                live_after_br,
                &mut zbits_carry,
                &mut buf.stats,
            )
        } else {
            false
        };
        if c3b {
            live_at_hi = seg_live_at(buf, flags, hi);
        }
        let c40 = if hi - lo >= 2 {
            pass4_fold_add_ldst(&mut buf.insts, lo, hi, live_at_hi, 0i32, &mut buf.used_fp_frame, &mut buf.stats)
        } else {
            false
        };
        let c4z = if hi - lo >= 4 {
            pass4_zero_runs(&mut buf.insts, lo, hi, live_at_hi, &mut buf.stats)
        } else {
            false
        };
        let c4a = if hi - lo >= 2 {
            pass4_pair_segment(
                &mut buf.insts,
                lo,
                hi,
                live_at_hi,
                buf.is_pm,
                0i32,
                &mut buf.used_fp_frame,
                &mut buf.stats,
            )
        } else {
            false
        };
        let c4ab = if c4a && hi - lo >= 3 {
            pass4_pair_bounce_fold(&mut buf.insts, lo, hi, live_at_hi, &mut buf.stats)
        } else {
            false
        };
        let c4b = if hi - lo >= 2 {
            pass4_fold_index_segment(&mut buf.insts, flags, &buf.fix_tgt, lo, hi, buf.dead_at_ret, &mut buf.stats)
        } else {
            false
        };
        let c5 = if hi - lo >= 3 {
            pass5_schedule_segment(buf, flags, lo, hi)
        } else {
            false
        };
        if c1 || c2 || c3 || c3b || c40 || c4z || c4a || c4ab || c4b || c5 {
            changed = true;
            zbits_carry = zbits_in;
            for k in lo..hi {
                zbits_step(buf.insts[k], &mut zbits_carry);
            }
        }
    }

    // Phase 2: post-peephole `pass3_postreg`, cross-block coalescing, `ldp`/`stp`
    // pairing, address/index folding, and `schedule_chunk` list scheduling.
    let mut post_spill = false;
    if pass3_postreg(buf, flags, true, true) {
        changed = true;
        post_spill = true;
    }
    if changed {
        compute_cfg_liveness(buf, flags);
    }
    if pass1_cross_block_coalesce(buf, flags, true) {
        changed = true;
    }
    if fp_delta > 0 || post_spill || !sp_or_fp_wr {
        let mut pi: usize = 0;
        while pi < n {
            if (buf.insts[pi].fl & MF_PIN) != 0 {
                pi += 1;
                continue;
            }
            let plo = pi;
            pi += 1;
            while pi < n && (flags[pi] & 1) == 0 && (buf.insts[pi].fl & MF_PIN) == 0 {
                pi += 1;
            }
            let phi = pi;
            if phi - plo >= 2 {
                let mut plive: u64 = 0;
                let mut have_plive = false;
                if fp_delta > 0 {
                    plive = seg_live_at(buf, flags, phi);
                    have_plive = true;
                    if pass4_fold_add_ldst(
                        &mut buf.insts,
                        plo,
                        phi,
                        plive,
                        fp_delta,
                        &mut buf.used_fp_frame,
                        &mut buf.stats,
                    ) {
                        changed = true;
                    }
                }
                if fp_delta > 0 || post_spill {
                    if !have_plive {
                        plive = seg_live_at(buf, flags, phi);
                        have_plive = true;
                    }
                    if pass4_pair_segment(
                        &mut buf.insts,
                        plo,
                        phi,
                        plive,
                        buf.is_pm,
                        fp_delta,
                        &mut buf.used_fp_frame,
                        &mut buf.stats,
                    ) {
                        changed = true;
                        if phi - plo >= 3 {
                            if pass4_pair_bounce_fold(&mut buf.insts, plo, phi, plive, &mut buf.stats) {
                                changed = true;
                            }
                        }
                    }
                }
                if !sp_or_fp_wr && phi - plo >= 4 {
                    if !have_plive {
                        plive = seg_live_at(buf, flags, phi);
                    }
                    if pass4_hoist_sp_oob(&mut buf.insts, plo, phi, plive, fp_delta, &mut buf.stats) {
                        changed = true;
                    }
                }
            }
        }
    }

    let mut final_used: u64 = 0;
    for ui in 0..n {
        let mu = buf.insts[ui];
        if (mu.fl & MF_DEAD) != 0 {
            continue;
        }
        if mu.op == MO_OTHER && (mu.fl & MF_PIN) != 0 {
            final_used = ~0u64;
            break;
        }
        final_used |= mu.rd | mu.wr;
    }
    buf.used_regs = final_used;

    if !changed {
        return false;
    }

    out.truncate(0);
    // Phase 3: compact surviving words into `out` and build the monotone `remap` table.
    out.reserve(n);
    let mut k: usize = 0;
    while k < n {
        if (buf.insts[k].fl & MF_PIN) != 0 {
            remap[k] = out.len() as u32;
            out.push(buf.insts[k].w);
            k += 1;
            continue;
        }
        let lo = k;
        let out_lo = out.len() as u32;
        k += 1;
        while k < n && (flags[k] & 1) == 0 && (buf.insts[k].fl & MF_PIN) == 0 {
            k += 1;
        }
        let hi = k;
        for q in lo..hi {
            let mq = buf.insts[q];
            if (mq.fl & MF_DEAD) != 0 {
                continue;
            }
            out.push(mq.w);
        }
        let out_hi = out.len() as u32;
        let mut cur = out_lo;
        for s in lo..hi {
            remap[s] = cur;
            if cur + 1 < out_hi {
                cur += 1;
            }
        }
    }
    remap[n] = out.len() as u32;
    return true;
}

const CSR_GP_MASK: u64 = 0x1FF80000u64;
const CSR_FP_MASK: u64 = 0xFF00u64 << 32;
const FP_BIT: u64 = 1u64 << 29;

/// Per-CSR shrink-wrap partition in libunwind order (`x19/x20..x27/x28`, `d8/d9..d14/d15`).
/// Warm pairs form a contiguous prefix (`0..warm_pairs`) so Apple compact unwind encodings stay bit-exact;
/// cold pairs (`warm_pairs..`) save and restore only across the warm/cold boundary `ra`.
pub(package) struct PerCsrPlan {
    pub(package) warm_xs: StaticVector<u32, 5>,
    pub(package) warm_vs: StaticVector<u32, 4>,
    pub(package) cold_xs: StaticVector<u32, 5>,
    pub(package) cold_vs: StaticVector<u32, 4>,
    pub(package) warm_mask: u64,
    pub(package) cold_mask: u64,
    pub(package) warm_enc: u32,
    pub(package) profitable: bool,
}

/// Partition `csr_mask` across warm `[0..ra)` and cold `[ra..code.len())` regions.
pub(package) fn analyze_per_csr_shrink(code: []u32, ra: u32, csr_mask: u64) PerCsrPlan {
    let mut plan = PerCsrPlan {
        warm_xs: StaticVector::<u32, 5>::new(),
        warm_vs: StaticVector::<u32, 4>::new(),
        cold_xs: StaticVector::<u32, 5>::new(),
        cold_vs: StaticVector::<u32, 4>::new(),
        warm_mask: 0,
        cold_mask: 0,
        warm_enc: 0x04000000,
        profitable: false,
    };
    let n = code.len();
    let split = (ra as usize).min(n);
    if split == 0 || split >= n || (csr_mask & (CSR_GP_MASK | CSR_FP_MASK)) == 0 {
        return plan;
    }

    let mut warm_used: u64 = 0;
    for i in 0..split {
        let mi = decode_minst(code[i], i as u32, false);
        // Unrecognized opcode in warm code: bail so all CSRs stay saved at entry.
        if mi.op == MO_OTHER && (mi.fl & MF_PIN) != 0 && (code[i] & 0x1F000000) != 0x10000000 {
            return plan;
        }
        warm_used |= (mi.rd | mi.wr) & (CSR_GP_MASK | CSR_FP_MASK);
    }

    // Extend the warm prefix to the highest libunwind pair touched in `[0..split)` for compact unwind exactness.
    let mut last_warm: i32 = -1;
    for q in 0..5u32 {
        let pbits = 3u64 << (19 + 2 * q) as u64;
        if (csr_mask & pbits) != 0 && (warm_used & pbits) != 0 {
            last_warm = q as i32;
        }
    }
    for q in 0..4u32 {
        let pbits = 3u64 << (40 + 2 * q) as u64;
        if (csr_mask & pbits) != 0 && (warm_used & pbits) != 0 {
            last_warm = (5 + q) as i32;
        }
    }

    for q in 0..5u32 {
        let pbits = 3u64 << (19 + 2 * q) as u64;
        if (csr_mask & pbits) != 0 {
            if q as i32 <= last_warm {
                plan.warm_xs.push(19 + 2 * q);
                plan.warm_mask |= pbits;
                plan.warm_enc |= 1u32 << q;
            } else {
                plan.cold_xs.push(19 + 2 * q);
                plan.cold_mask |= pbits;
            }
        }
    }
    for q in 0..4u32 {
        let pbits = 3u64 << (40 + 2 * q) as u64;
        if (csr_mask & pbits) != 0 {
            if (5 + q) as i32 <= last_warm {
                plan.warm_vs.push(8 + 2 * q);
                plan.warm_mask |= pbits;
                plan.warm_enc |= 0x100u32 << q;
            } else {
                plan.cold_vs.push(8 + 2 * q);
                plan.cold_mask |= pbits;
            }
        }
    }
    plan.profitable = plan.cold_xs.len() + plan.cold_vs.len() > 0;
    return plan;
}

const fn csr_pair_at(xs: &StaticVector<u32, 5>, vs: &StaticVector<u32, 4>, j: u32) (u32, u32) {
    if j as usize < xs.len() {
        return (a::M_X, xs[j as usize]);
    }
    return (a::M_VD, vs[j as usize - xs.len()]);
}

extend PerCsrPlan {
    pub(package) const fn warm_pairs(self: &Self) u32 {
        return (self.warm_xs.len() + self.warm_vs.len()) as u32;
    }

    pub(package) const fn cold_pairs(self: &Self) u32 {
        return (self.cold_xs.len() + self.cold_vs.len()) as u32;
    }

    /// Emit warm CSR saves at `[x29, #-16*(j+1)]` in libunwind pair order.
    pub(package) fn emit_fp_warm_save(self: &Self, out: &mut Vector<u32>) {
        let np = self.warm_pairs();
        for j in 0..np {
            let (m, r) = csr_pair_at(&self.warm_xs, &self.warm_vs, j);
            out.push(a::ldstp(m, false, 2, r + 1, r, a::FP, -(16 * (j + 1) as i32)));
        }
    }

    /// Emit warm CSR restores from `[x29, #-16*(j+1)]` in libunwind pair order.
    pub(package) fn emit_fp_warm_restore(self: &Self, out: &mut Vector<u32>) {
        let np = self.warm_pairs();
        for j in 0..np {
            let (m, r) = csr_pair_at(&self.warm_xs, &self.warm_vs, j);
            out.push(a::ldstp(m, true, 2, r + 1, r, a::FP, -(16 * (j + 1) as i32)));
        }
    }

    /// Emit cold CSR saves at `[x29, #-16*(warm_pairs + j + 1)]` in libunwind pair order.
    pub(package) fn emit_fp_cold_save(self: &Self, out: &mut Vector<u32>) {
        let w = self.warm_pairs();
        let nc = self.cold_pairs();
        for j in 0..nc {
            let (m, r) = csr_pair_at(&self.cold_xs, &self.cold_vs, j);
            out.push(a::ldstp(m, false, 2, r + 1, r, a::FP, -(16 * (w + j + 1) as i32)));
        }
    }

    /// Emit cold CSR restores from `[x29, #-16*(warm_pairs + j + 1)]` in libunwind pair order.
    pub(package) fn emit_fp_cold_restore(self: &Self, out: &mut Vector<u32>) {
        let w = self.warm_pairs();
        let nc = self.cold_pairs();
        for j in 0..nc {
            let (m, r) = csr_pair_at(&self.cold_xs, &self.cold_vs, j);
            out.push(a::ldstp(m, true, 2, r + 1, r, a::FP, -(16 * (w + j + 1) as i32)));
        }
    }
}

pub(package) const OUT_NONE: u32 = 0xFFFFFFFF;

// Result of querying `Outliner` for a candidate epilogue, cold sequence, or tick stub.
pub(package) struct OutlineHit {
    pub(package) matched: bool, // True when an existing or newly registered stub can replace the sequence
    pub(package) stub_id: u32, // Index into `Outliner::starts`/`syms` (`OUT_NONE` on miss)
    pub(package) sym: u32, // Object symbol index of the shared stub
    pub(package) need_emit: bool, // True on the first hit; caller must emit the stub body into the object
    pub(package) is_tail: bool, // True when the stub ends in `ret` and should be entered via `b` instead of `bl`
}

/// Per-object cross-function outliner for repeated epilogues, cold sequences, and tick stubs.
pub(package) struct Outliner {
    pub(package) pool: Vector<u32>,
    pub(package) starts: Vector<u32>,
    pub(package) lens: Vector<u32>,
    pub(package) syms: Vector<u32>,
    pub(package) clobs: Vector<u64>,
    pub(package) kinds: Vector<u8>, /// 0 = tail/epilogue (`b`), 1 = framed call stub (`bl` + `ret`), 2 = tick stub
    pub(package) seen: Map<u64, u32>,
    pub(package) outlined_epilogues: u64,
    pub(package) epi_stubs: u64,
    pub(package) outlined_seqs: u64,
    pub(package) seq_stubs: u64,
    pub(package) words_saved: i64,
    pub(package) per_csr_funcs: u64,
    pub(package) per_csr_pairs: u64,
}

const fn fnv_words(words: []u32, tag: u64) u64 {
    let mut h: u64 = 14695981039346656037u64 ^ tag;
    for i in 0..words.len() {
        h = (h ^ words[i] as u64).wrapping_mul(1099511628211u64);
    }
    return (h ^ words.len() as u64).wrapping_mul(1099511628211u64);
}

/// Return whether `words` is position-independent and relocation-free to outline.
/// Tail sequences require `ret` at the end; non-tail sequences (`bl` + `ret`) forbid SP/FP writes and LR access
/// so compact unwind CFA stays exact.
pub(package) const fn is_outlineable_seq(words: []u32, is_tail: bool) bool {
    let n = words.len();
    if is_tail {
        if n < 3 || words[n - 1] != a::RET {
            return false;
        }
        for i in 0..n - 1 {
            let mi = decode_minst(words[i], i as u32, false);
            if (mi.fl & (MF_PIN | MF_BRANCH | MF_CALL | MF_VOL)) != 0 {
                return false;
            }
        }
        return true;
    }
    if n < 4 {
        return false;
    }
    for i in 0..n {
        let mi = decode_minst(words[i], i as u32, false);
        if (mi.fl & (MF_PIN | MF_BRANCH | MF_CALL | MF_VOL)) != 0 {
            return false;
        }
        if (mi.wr & (SP_BIT | FP_BIT)) != 0 || ((mi.rd | mi.wr) & LR_BIT) != 0 {
            return false;
        }
    }
    return true;
}

const fn seq_clob_mask(words: []u32) u64 {
    let mut m: u64 = LR_BIT;
    for i in 0..words.len() {
        let mi = decode_minst(words[i], i as u32, false);
        m |= mi.wr;
    }
    return m;
}

extend Outliner {
    pub(package) fn new() Outliner {
        return Outliner {
            pool: Vector::<u32>::new(),
            starts: Vector::<u32>::new(),
            lens: Vector::<u32>::new(),
            syms: Vector::<u32>::new(),
            clobs: Vector::<u64>::new(),
            kinds: Vector::<u8>::new(),
            seen: Map::<u64, u32>::new(),
            outlined_epilogues: 0,
            epi_stubs: 0,
            outlined_seqs: 0,
            seq_stubs: 0,
            words_saved: 0,
            per_csr_funcs: 0,
            per_csr_pairs: 0,
        };
    }

    pub(package) fn clear(self: &mut Self) {
        self.pool.truncate(0);
        self.starts.truncate(0);
        self.lens.truncate(0);
        self.syms.truncate(0);
        self.clobs.truncate(0);
        self.kinds.truncate(0);
        self.seen.clear();
        self.outlined_epilogues = 0;
        self.epi_stubs = 0;
        self.outlined_seqs = 0;
        self.seq_stubs = 0;
        self.words_saved = 0;
        self.per_csr_funcs = 0;
        self.per_csr_pairs = 0;
    }

    pub(package) const fn clob_of(self: &Self, stub_id: u32) u64 {
        if stub_id as usize < self.clobs.len() {
            return self.clobs[stub_id as usize];
        }
        return ~0u64;
    }

    fn lookup_or_insert(self: &mut Self, words: []u32, kind: u8, cold_sec: bool) OutlineHit {
        let tag = kind as u64 << 1 | cold_sec as u64;
        let h = fnv_words(words, tag);
        switch self.seen.get(&h) {
            Some(idp) => {
                let id = (*idp) as usize;
                let st = self.starts[id] as usize;
                let ln = self.lens[id] as usize;
                if ln == words.len() && self.kinds[id] == kind {
                    let mut same = true;
                    for k in 0..ln {
                        if self.pool[st + k] != words[k] {
                            same = false;
                            break;
                        }
                    }
                    if same {
                        let sym = self.syms[id];
                        let need_emit = sym == OUT_NONE;
                        if kind == 0 {
                            self.outlined_epilogues += 1;
                            self.words_saved += (ln - 1) as i64;
                            if need_emit {
                                self.epi_stubs += 1;
                                self.words_saved -= ln as i64;
                            }
                        } else {
                            self.outlined_seqs += 1;
                            self.words_saved += (ln - 1) as i64;
                            if need_emit {
                                self.seq_stubs += 1;
                                self.words_saved -= (ln + 1) as i64;
                            }
                        }
                        return OutlineHit {
                            matched: true,
                            stub_id: id as u32,
                            sym: sym,
                            need_emit: need_emit,
                            is_tail: kind == 0,
                        };
                    }
                }
            },
            None => {
                let id = self.starts.len() as u32;
                let st = self.pool.len() as u32;
                for k in 0..words.len() {
                    self.pool.push(words[k]);
                }
                self.starts.push(st);
                self.lens.push(words.len() as u32);
                self.syms.push(OUT_NONE);
                self.clobs.push(seq_clob_mask(words));
                self.kinds.push(kind);
                self.seen.insert(h, id);
            },
        }
        return OutlineHit { matched: false, stub_id: OUT_NONE, sym: OUT_NONE, need_emit: false, is_tail: kind == 0 };
    }

    pub(package) const fn bind_sym(self: &mut Self, stub_id: u32, sym: u32) {
        self.syms[stub_id as usize] = sym;
    }

    /// Try outlining an epilogue (`>= 4` words, or `>= 3` in `cold_fn`) into `__sc_out.epi.<id>`.
    /// Caller must ensure `!debug && !sw && !pm && !stub`.
    pub(package) fn try_outline_epilogue(self: &mut Self, epi: []u32, cold_fn: bool) OutlineHit {
        let min_len: usize = ast::pick(cold_fn, 3, 4);
        if epi.len() < min_len || !is_outlineable_seq(epi, true) {
            return OutlineHit { matched: false, stub_id: OUT_NONE, sym: OUT_NONE, need_emit: false, is_tail: true };
        }
        return self.lookup_or_insert(epi, 0, cold_fn);
    }

    /// Try outlining a cold slice (`>= 3` tail words or `>= 4` non-tail words) into `__sc_out.seq.<id>`.
    /// For `is_tail == false`, caller must ensure the enclosing function is framed (`!leaf`) so LR is saved.
    pub(package) fn try_outline_cold_seq(self: &mut Self, words: []u32, is_tail: bool, cold_sec: bool) OutlineHit {
        if !is_outlineable_seq(words, is_tail) {
            return OutlineHit { matched: false, stub_id: OUT_NONE, sym: OUT_NONE, need_emit: false, is_tail: is_tail };
        }
        return self.lookup_or_insert(words, ast::pick(is_tail, 0u8, 1u8), cold_sec);
    }

    /// Deduplicate a safepoint tick sequence into `__sc_out.tk.<id>`, returning `matched: true` on first sight.
    pub(package) fn try_outline_tick(self: &mut Self, key0: u32, key1: u32, clob: u64) OutlineHit {
        let words: [u32; 2] = [key0, key1];
        let h = fnv_words(words[0..2], 5u64);
        switch self.seen.get(&h) {
            Some(idp) => {
                let id = (*idp) as usize;
                let st = self.starts[id] as usize;
                let ln = self.lens[id] as usize;
                if ln == 2 && self.kinds[id] == 2 && self.pool[st] == key0 && self.pool[st + 1] == key1 {
                    return OutlineHit {
                        matched: true,
                        stub_id: id as u32,
                        sym: self.syms[id],
                        need_emit: self.syms[id] == OUT_NONE,
                        is_tail: false,
                    };
                }
                return OutlineHit { matched: false, stub_id: OUT_NONE, sym: OUT_NONE, need_emit: false, is_tail: false };
            },
            None => {
                let id = self.starts.len() as u32;
                let st = self.pool.len() as u32;
                self.pool.push(key0);
                self.pool.push(key1);
                self.starts.push(st);
                self.lens.push(2);
                self.syms.push(OUT_NONE);
                self.clobs.push(clob);
                self.kinds.push(2);
                self.seen.insert(h, id);
                self.seq_stubs += 1;
                return OutlineHit { matched: true, stub_id: id, sym: OUT_NONE, need_emit: true, is_tail: false };
            },
        }
    }
}
