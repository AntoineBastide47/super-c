// ARM64 MIR intra-block and cross-block peephole optimization passes (passes 0-3).
import ast::ast as ast;
import target::a64 as a;
import target::a64mir::core as *;

pub(module) fn pass1_segment(
    insts: &mut Vector<MInst>,
    flags: []u8,
    fix_tgt: []u32,
    lo: usize,
    hi: usize,
    dead_at_ret: u64,
    live_at_hi0: u64,
    live_after_br: u64,
    zbits_io: &mut [u8; 32],
    stats: &mut MirStats,
) bool {
    let mut live_at_hi = live_at_hi0;
    let mut changed = false;
    let mut copy_of: [u8; 32] = [NO_REG; 32];
    let mut copy32: [u8; 32] = [NO_REG; 32];
    let mut copy_roots: u32 = 0;
    let mut copy32_srcs: u32 = 0;
    let mut vcopy_of: [u8; 32] = [NO_REG; 32];
    let mut vcopy_w: [u8; 32] = [0; 32];
    let mut zbits: [u8; 32] = *zbits_io;
    let mut zero_mask: u32 = 0;
    let mut k_mask: u32 = 0;
    let mut k_val: [u64; 32] = [0; 32];
    let mut sp_mask: u32 = 0;
    let mut sp_off: [i32; 32] = [0; 32];
    let mut v31_zero = false;

    for i in lo..hi {
        let mut mi = insts[i];
        if (mi.fl & (MF_DEAD | MF_PIN)) != 0 {
            continue;
        }
        let w = mi.w;

        if w == 0x6F00E41F {
            if v31_zero {
                insts.index_mut(i).fl |= MF_DEAD;
                stats.mov_elim += 1;
                changed = true;
                continue;
            }
            v31_zero = true;
            kill_vcopy_reg(&mut vcopy_of, &mut vcopy_w, 31);
            continue;
        }
        if (mi.wr & vbit(31)) != 0 {
            v31_zero = false;
        }

        if mi.op == MO_MOV {
            if (mi.fl & MF_FP) != 0 {
                if mi.sub == 2 && (mi.fl & MF_SF64) != 0 && (mi.dst == mi.rn || mi.dst < 32 && mi.rn < 32 && vsub_reg(
                    &vcopy_of,
                    &vcopy_w,
                    mi.dst,
                    3,
                ) == vsub_reg(&vcopy_of, &vcopy_w, mi.rn, 3)) {
                    insts.index_mut(i).fl |= MF_DEAD;
                    stats.mov_elim += 1;
                    changed = true;
                    continue;
                }
                if mi.sub == 1 && mi.dst < 32 && mi.rn < 32 {
                    let mw: u8 = ast::pick((mi.fl & MF_SF64) != 0, 2u8, 1u8);
                    if vcopy_of[mi.dst as usize] == mi.rn && vcopy_w[mi.dst as usize] == mw {
                        insts.index_mut(i).fl |= MF_DEAD;
                        stats.mov_elim += 1;
                        changed = true;
                        continue;
                    }
                }
            } else if (w & 0x7FE0FFE0) == 0x2A0003E0 {
                let rd = w & 31;
                let rm = w >> 16 & 31;
                let sf = (mi.fl & MF_SF64) != 0;
                if rd < 31 {
                    if rm == 31 && (zero_mask & 1u32 << rd) != 0 {
                        insts.index_mut(i).fl |= MF_DEAD;
                        stats.mov_elim += 1;
                        changed = true;
                        continue;
                    }
                    if rm < 31 {
                        let same64 = root_of(&copy_of, rd) == root_of(&copy_of, rm);
                        if sf && same64 {
                            insts.index_mut(i).fl |= MF_DEAD;
                            stats.mov_elim += 1;
                            changed = true;
                            continue;
                        }
                        if !sf && same64 && zbits[rm as usize] != 0 && zbits[rm as usize] <= 32 {
                            insts.index_mut(i).fl |= MF_DEAD;
                            stats.mov_elim += 1;
                            changed = true;
                            continue;
                        }
                    }
                }
            } else if (w & 0xFFC00000) == 0x91000000 && mi.imm == 0 && mi.dst == mi.rn {
                insts.index_mut(i).fl |= MF_DEAD;
                stats.mov_elim += 1;
                changed = true;
                continue;
            }
        } else if mi.op == MO_MOVK && mi.sub == 2 && (w >> 5 & 0xFFFF) == 0 && mi.dst < 31 && (zero_mask & 1u32 << mi.dst as u32) != 0 {
            insts.index_mut(i).fl |= MF_DEAD;
            stats.mov_elim += 1;
            changed = true;
            continue;
        } else if mi.op == MO_BITF && mi.sub == 2 && (mi.fl & MF_SF64) == 0 && mi.dst < 31 && mi.rn < 31 {
            let immr = w >> 16 & 31;
            let imms = w >> 10 & 31;
            let zn = zbits[mi.rn as usize];
            if immr == 0 && (imms == 7 && zn != 0 && zn <= 8 || imms == 15 && zn != 0 && zn <= 16) {
                if (zero_mask & 1u32 << mi.rn as u32) != 0 {
                    if (zero_mask & 1u32 << mi.dst as u32) != 0 {
                        insts.index_mut(i).fl |= MF_DEAD;
                        stats.mov_elim += 1;
                        changed = true;
                        continue;
                    }
                    let nw = a::mov_reg(false, mi.dst, a::ZR);
                    mi = decode_minst(nw, mi.src, false);
                    insts[i] = mi;
                    stats.mov_elim += 1;
                    changed = true;
                } else if root_of(&copy_of, mi.dst) == root_of(&copy_of, mi.rn) {
                    insts.index_mut(i).fl |= MF_DEAD;
                    stats.mov_elim += 1;
                    changed = true;
                    continue;
                } else {
                    let src_r = root_of(&copy_of, mi.rn);
                    let nw = a::mov_reg(true, mi.dst, src_r);
                    mi = decode_minst(nw, mi.src, false);
                    insts[i] = mi;
                    stats.mov_elim += 1;
                    changed = true;
                }
            } else if immr == 0 && (imms == 7 || imms == 15) {
                let width = imms + 1;
                let tbit = gbit(mi.rn, false);
                let mut p = i;
                let mut psteps: u32 = 0;
                let mut wr_bt: u64 = 0;
                let mut rd_bt: u64 = 0;
                while p > lo && psteps < 5 {
                    p -= 1;
                    let mp = insts[p];
                    if (mp.fl & MF_DEAD) != 0 {
                        continue;
                    }
                    if (mp.fl & MF_PIN) != 0 {
                        break;
                    }
                    if (mp.wr & tbit) != 0 {
                        if mp.wr == tbit && mp.dst == mi.rn {
                            if mp.op == MO_BITF && mp.sub == 2 && mp.rn < 31 {
                                let psf = (mp.fl & MF_SF64) != 0;
                                let pimmr = mp.w >> 16 & 63;
                                let pimms = mp.w >> 10 & 63;
                                let max_s: u32 = ast::pick(psf, 63u32, 31u32);
                                let nbit = gbit(mp.rn, false);
                                if pimms == max_s && pimmr > 0 && pimmr + width <= max_s + 1 && (wr_bt & nbit) == 0 {
                                    if mp.rn != mp.dst {
                                        let nw = a::bitfield(psf, 2, mi.dst, mp.rn, pimmr, pimmr + width - 1);
                                        mi = decode_minst(nw, mi.src, false);
                                        insts[i] = mi;
                                        stats.mov_elim += 1;
                                        changed = true;
                                    } else if mp.dst == mi.dst && (rd_bt & tbit) == 0 {
                                        let nw = a::bitfield(psf, 2, mp.dst, mp.rn, pimmr, pimmr + width - 1);
                                        insts[p] = decode_minst(nw, mp.src, false);
                                        insts.index_mut(i).fl |= MF_DEAD;
                                        zbits[mi.dst as usize] = width as u8;
                                        stats.mov_elim += 1;
                                        changed = true;
                                    }
                                }
                            } else if imms == 7 && mp.op == MO_ALU_IMM && mp.sub == 2 && mp.sz == 1 && (mp.fl & MF_SF64) != 0 && mp.rn < 31 && mp.rn != mp.dst {
                                let nbit = gbit(mp.rn, false);
                                let zn2 = zbits[mp.rn as usize];
                                if (wr_bt & nbit) == 0 && zn2 != 0 && zn2 <= 8 {
                                    let (lok, mask) = a::logical_imm_value(mp.w >> 10 & 0x1FFF, true);
                                    if lok && (mask & 0xFF) != 0 {
                                        let nrs = a::logical_imm(mask & 0xFF, false);
                                        if nrs != 0xFFFFFFFF {
                                            let nw = a::logic_imm(false, 1, mi.dst, mp.rn, nrs);
                                            mi = decode_minst(nw, mi.src, false);
                                            insts[i] = mi;
                                            stats.mov_elim += 1;
                                            changed = true;
                                        }
                                    }
                                }
                            }
                        }
                        break;
                    }
                    wr_bt |= mp.wr;
                    rd_bt |= mp.rd;
                    psteps += 1;
                }
                if (insts[i].fl & MF_DEAD) != 0 {
                    continue;
                }
            }
        } else if mi.op == MO_ALU_IMM && mi.sub == 2 && mi.sz == 0 && mi.dst < 31 && mi.rn < 31 {
            let sf = (mi.fl & MF_SF64) != 0;
            let zn = zbits[mi.rn as usize];
            let (ok, mask) = a::logical_imm_value(w >> 10 & 0x1FFF, sf);
            if ok && mask_covers_zbits(zn, mask) {
                if root_of(&copy_of, mi.dst) == root_of(&copy_of, mi.rn) {
                    insts.index_mut(i).fl |= MF_DEAD;
                    stats.mov_elim += 1;
                    changed = true;
                    continue;
                }
                let src_r = root_of(&copy_of, mi.rn);
                let nw = a::mov_reg(true, mi.dst, src_r);
                mi = decode_minst(nw, mi.src, false);
                insts[i] = mi;
                stats.mov_elim += 1;
                changed = true;
            } else if ok && sf && mask == 0xFFFFFFFF {
                let nw = a::mov_reg(false, mi.dst, mi.rn);
                mi = decode_minst(nw, mi.src, false);
                insts[i] = mi;
                stats.mov_elim += 1;
                changed = true;
            }
        } else if mi.op == MO_ALU_IMM && mi.sub == 2 && mi.sz == 3 && (w & 31) == 31 && mi.rn < 31 {
            let sf = (mi.fl & MF_SF64) != 0;
            let zn = zbits[mi.rn as usize];
            let (ok, mask) = a::logical_imm_value(w >> 10 & 0x1FFF, sf);
            if ok && mask_covers_zbits(zn, mask) {
                let (cok, cc_mask) = collect_flag_consumers(insts, flags, i, hi);
                if cok && cc_mask != 0 && (cc_mask & ~(1u32 << a::EQ | 1u32 << a::NE)) == 0 {
                    let nw = a::cmp_imm(sf, mi.rn, 0);
                    mi = decode_minst(nw, mi.src, false);
                    insts[i] = mi;
                    stats.flag_fuse += 1;
                    changed = true;
                }
            }
        }

        let (ck, cv, csh) = decode_mov_const(mi);
        if ck == 1 {
            let rd = mi.dst as u32;
            if (k_mask & 1u32 << rd) != 0 && k_val[rd as usize] == cv {
                insts.index_mut(i).fl |= MF_DEAD;
                stats.mov_elim += 1;
                changed = true;
                continue;
            }
        } else if ck == 2 {
            let rd = mi.dst as u32;
            if (k_mask & 1u32 << rd) != 0 {
                let mut nv = k_val[rd as usize] & ~(0xFFFFu64 << csh as u64) | cv << csh as u64;
                if (mi.fl & MF_SF64) == 0 {
                    nv &= 0xFFFFFFFFu64;
                }
                if nv == k_val[rd as usize] {
                    insts.index_mut(i).fl |= MF_DEAD;
                    stats.mov_elim += 1;
                    changed = true;
                    continue;
                }
            }
        } else if mi.op == MO_ALU_IMM && mi.sub == 0 && (mi.fl & (MF_PIN | MF_SF64 | MF_WFLAGS)) == MF_SF64 && mi.dst < 31 {
            let rd = mi.dst as u32;
            let mut has_sp = false;
            let mut tgt_off: i32 = 0;
            if mi.rn == 31 {
                has_sp = true;
                tgt_off = mi.imm;
            } else if mi.rn < 31 && (sp_mask & 1u32 << mi.rn as u32) != 0 {
                has_sp = true;
                tgt_off = sp_off[mi.rn as usize].wrapping_add(mi.imm);
            }
            if has_sp && (sp_mask & 1u32 << rd) != 0 && sp_off[rd as usize] == tgt_off {
                insts.index_mut(i).fl |= MF_DEAD;
                stats.mov_elim += 1;
                changed = true;
                continue;
            }
        }

        let (fwd, fw) = forward_operands(mi, &copy_of, &copy32, zero_mask);
        if fwd {
            mi = decode_minst(fw, mi.src, false);
            insts[i] = mi;
            stats.copy_prop += 1;
            changed = true;
            if mi.op == MO_MOV && (mi.fl & MF_FP) == 0 && (fw & 0x7FE0FFE0) == 0x2A0003E0 {
                let rd = fw & 31;
                let rm = fw >> 16 & 31;
                if rd < 31 && rd == rm && ((mi.fl & MF_SF64) != 0 || zbits[rd as usize] != 0 && zbits[rd as usize] <= 32) {
                    insts.index_mut(i).fl |= MF_DEAD;
                    stats.mov_elim += 1;
                    continue;
                }
            }
        }
        if mi.rd >> 32 != 0 {
            let (vfwd, vfw) = forward_fp_operands(mi, &vcopy_of, &vcopy_w);
            if vfwd {
                mi = decode_minst(vfw, mi.src, false);
                insts[i] = mi;
                stats.copy_prop += 1;
                changed = true;
                if mi.op == MO_MOV && (mi.fl & MF_FP) != 0 && mi.sub == 2 && (mi.fl & MF_SF64) != 0 && mi.dst == mi.rn {
                    insts.index_mut(i).fl |= MF_DEAD;
                    stats.mov_elim += 1;
                    continue;
                }
            }
        }

        if (mi.wr & SP_BIT) != 0 {
            sp_mask = 0;
        }
        let gp_wr = (mi.wr & 0x7FFFFFFFu64) as u32;
        if gp_wr != 0 {
            let is_mov_gp = mi.op == MO_MOV && (mi.fl & MF_FP) == 0 && mi.dst < 31;
            if is_mov_gp {
                let rd = mi.dst as u32;
                let src_r = if (mi.w & 0x7FE0FFE0) == 0x2A0003E0 {
                    mi.w >> 16 & 31
                } else {
                    mi.w >> 5 & 31
                };
                let sf = (mi.fl & MF_SF64) != 0;
                let src_z = ast::pick(src_r < 31, zbits[src_r as usize], 8u8);
                let src_is_zero = src_r == 31 || src_r < 31 && (zero_mask & 1u32 << src_r) != 0;
                let src_k = src_r < 31 && (k_mask & 1u32 << src_r) != 0;
                let src_kv = ast::pick(src_k, k_val[src_r as usize], 0u64);
                let src_sp = sf && src_r < 31 && (sp_mask & 1u32 << src_r) != 0;
                let src_spo = ast::pick(src_sp, sp_off[src_r as usize], 0i32);
                copy_of[rd as usize] = NO_REG;
                if (copy_roots & 1u32 << rd) != 0 {
                    kill_copy_reg(&mut copy_of, &mut copy_roots, rd);
                }
                copy32[rd as usize] = NO_REG;
                if (copy32_srcs & 1u32 << rd) != 0 {
                    kill_copy32_reg(&mut copy32, &mut copy32_srcs, rd);
                }
                if src_r < 31 && src_r != rd {
                    if sf || src_z != 0 && src_z <= 32 {
                        let rt = root_of(&copy_of, src_r);
                        if rt != rd {
                            copy_of[rd as usize] = rt as u8;
                            copy_roots |= 1u32 << rt;
                        }
                    } else {
                        copy32[rd as usize] = src_r as u8;
                        copy32_srcs |= 1u32 << src_r;
                    }
                }
                zbits[rd as usize] = ast::pick(sf, src_z, ast::pick(src_z != 0 && src_z < 32, src_z, 32u8));
                if src_is_zero {
                    zero_mask |= 1u32 << rd;
                    k_mask |= 1u32 << rd;
                    k_val[rd as usize] = 0;
                } else {
                    zero_mask &= ~(1u32 << rd);
                    if src_k {
                        k_mask |= 1u32 << rd;
                        k_val[rd as usize] = ast::pick(sf, src_kv, src_kv & 0xFFFFFFFFu64);
                    } else {
                        k_mask &= ~(1u32 << rd);
                    }
                }
                if src_sp {
                    sp_mask |= 1u32 << rd;
                    sp_off[rd as usize] = src_spo;
                } else {
                    sp_mask &= ~(1u32 << rd);
                }
            } else {
                let (ck2, cv2, csh2) = decode_mov_const(mi);
                let mut sp_new = false;
                let mut sp_val: i32 = 0;
                if mi.op == MO_ALU_IMM && mi.sub == 0 && (mi.fl & (MF_PIN | MF_SF64 | MF_WFLAGS)) == MF_SF64 && mi.dst < 31 {
                    if mi.rn == 31 {
                        sp_new = true;
                        sp_val = mi.imm;
                    } else if mi.rn < 31 && (sp_mask & 1u32 << mi.rn as u32) != 0 {
                        sp_new = true;
                        sp_val = sp_off[mi.rn as usize].wrapping_add(mi.imm);
                    }
                }
                let mut m = gp_wr;
                let nz = inst_zbits(mi, &zbits);
                let wz = writes_zero64(mi, zero_mask);
                while m != 0 {
                    let r = m.trailing_zeros() as u32;
                    m &= m - 1;
                    copy_of[r as usize] = NO_REG;
                    if (copy_roots & 1u32 << r) != 0 {
                        kill_copy_reg(&mut copy_of, &mut copy_roots, r);
                    }
                    copy32[r as usize] = NO_REG;
                    if (copy32_srcs & 1u32 << r) != 0 {
                        kill_copy32_reg(&mut copy32, &mut copy32_srcs, r);
                    }
                    zbits[r as usize] = ast::pick((mi.fl & MF_WB) != 0 && r == mi.rn as u32, 0u8, nz);
                    if wz && r == mi.dst as u32 {
                        zero_mask |= 1u32 << r;
                        k_mask |= 1u32 << r;
                        k_val[r as usize] = 0;
                    } else {
                        zero_mask &= ~(1u32 << r);
                        if ck2 == 1 && r == mi.dst as u32 {
                            k_mask |= 1u32 << r;
                            k_val[r as usize] = cv2;
                        } else if ck2 == 2 && r == mi.dst as u32 && (k_mask & 1u32 << r) != 0 {
                            let mut nv = k_val[r as usize] & ~(0xFFFFu64 << csh2 as u64) | cv2 << csh2 as u64;
                            if (mi.fl & MF_SF64) == 0 {
                                nv &= 0xFFFFFFFFu64;
                            }
                            k_val[r as usize] = nv;
                        } else {
                            k_mask &= ~(1u32 << r);
                        }
                    }
                    if sp_new && r == mi.dst as u32 {
                        sp_mask |= 1u32 << r;
                        sp_off[r as usize] = sp_val;
                    } else {
                        sp_mask &= ~(1u32 << r);
                    }
                }
            }
        }
        let fp_wr = (mi.wr >> 32) as u32;
        if fp_wr != 0 {
            if mi.op == MO_MOV && (mi.fl & MF_FP) != 0 && (mi.sub == 1 || mi.sub == 2) && mi.dst < 32 && mi.rn < 32 {
                let rd = mi.dst as u32;
                let rn = mi.rn as u32;
                let mw: u8 = if mi.sub == 2 {
                    ast::pick((mi.fl & MF_SF64) != 0, 3u8, 2u8)
                } else {
                    ast::pick((mi.fl & MF_SF64) != 0, 2u8, 1u8)
                };
                let root = vsub_reg(&vcopy_of, &vcopy_w, rn, mw);
                kill_vcopy_reg(&mut vcopy_of, &mut vcopy_w, rd);
                if root != rd {
                    vcopy_of[rd as usize] = root as u8;
                    vcopy_w[rd as usize] = mw;
                }
            } else {
                let mut vm = fp_wr;
                while vm != 0 {
                    let vr = vm.trailing_zeros() as u32;
                    vm &= vm - 1;
                    kill_vcopy_reg(&mut vcopy_of, &mut vcopy_w, vr);
                }
            }
        }
    }

    for i in lo..hi {
        let mi = insts[i];
        if (mi.fl & (MF_DEAD | MF_PIN | MF_FP | MF_SF64)) != 0 || mi.op != MO_MOV || (mi.w & 0xFFE0FFE0) != 0x2A0003E0 {
            continue;
        }
        let rd = mi.w & 31;
        let rm = mi.w >> 16 & 31;
        if rd >= 31 || rd != rm {
            continue;
        }
        let bit_a = gbit(rd, false);
        let mut ok32 = true;
        let mut killed = false;
        for k in i + 1..hi {
            let mk = insts[k];
            if (mk.fl & MF_DEAD) != 0 {
                continue;
            }
            if (mk.rd & bit_a) != 0 {
                let alu32 = (mk.fl & (MF_SF64 | MF_LOAD | MF_STORE | MF_CALL | MF_PIN | MF_FP)) == 0 && (mk.op == MO_MOV || mk.op == MO_ALU_IMM || mk.op == MO_ALU_REG || mk.op == MO_BITF || mk.op == MO_CSEL || mk.op == MO_MUL || mk.op == MO_DP1 || mk.op == MO_DP2);
                let str32 = mk.op == MO_STR && (mk.fl & (MF_FP | MF_WB | MF_PIN)) == 0 && (mk.sz == a::M_B as u8 || mk.sz == a::M_H as u8 || mk.sz == a::M_W as u8) && mk.rn != rd as u8 && mk.rm != rd as u8;
                if !alu32 && !str32 {
                    ok32 = false;
                    break;
                }
            }
            if (mk.wr & bit_a) != 0 {
                killed = true;
                break;
            }
        }
        if ok32 && !killed {
            if (live_at_hi & bit_a) == 0 {
                killed = true;
            } else if hi < insts.len() && (flags[hi] & 1) == 0 {
                let mh = insts[hi];
                if mh.op == MO_BR && (mh.sub == 2 || mh.sub == 3) && (mh.fl & MF_SF64) == 0 && mh.dst == rd as u8 && (live_after_br & bit_a) == 0 {
                    killed = true;
                }
            }
        }
        if ok32 && killed {
            insts.index_mut(i).fl |= MF_DEAD;
            stats.mov_elim += 1;
            changed = true;
        }
    }

    if hi < insts.len() && (flags[hi] & 1) == 0 {
        let mh = insts[hi];
        if mh.op == MO_BR && (mh.sub == 2 || mh.sub == 3) && mh.dst < 31 {
            let rt = mh.dst as u32;
            let only32 = (mh.fl & MF_SF64) == 0;
            let nr = sub_reg(&copy_of, &copy32, rt, only32);
            if nr != rt {
                let nw = mh.w & ~0x1Fu32 | nr;
                insts[hi] = decode_minst(nw, mh.src, true);
                live_at_hi = live_after_br | insts[hi].rd;
                stats.copy_prop += 1;
                changed = true;
            }
        }
    }

    let mut overwritten: u64 = 0;
    let mut live_rd: u64 = 0;
    let mut flags_dead = false;
    if hi < insts.len() && (flags[hi] & 1) == 0 {
        let mh = insts[hi];
        if (mh.fl & MF_RFLAGS) == 0 && (mh.fl & (MF_WFLAGS | MF_CALL)) != 0 {
            flags_dead = true;
        }
    }
    let mut j = hi;
    while j > lo {
        j -= 1;
        let mj = insts[j];
        if (mj.fl & MF_DEAD) != 0 {
            continue;
        }
        let pure = (mj.fl & (MF_PIN | MF_LOAD | MF_STORE | MF_WB | MF_BRANCH | MF_CALL | MF_VOL)) == 0;
        let dead_sp_load = (mj.fl & (MF_PIN | MF_LOAD | MF_STORE | MF_WB | MF_BRANCH | MF_CALL | MF_VOL | MF_WFLAGS)) == MF_LOAD && (mj.op == MO_LDR || mj.op == MO_LDP) && (mj.sub == MS_UIMM || mj.sub == MS_UNSC) && mj.rn == a::SP as u8 && mj.wr != 0 && (mj.wr & SP_BIT) == 0;
        let writes_reg = mj.wr != 0;
        let writes_fl = (mj.fl & MF_WFLAGS) != 0;
        let mut reg_dead = !writes_reg || (mj.wr & ~overwritten) == 0;
        if !reg_dead && (pure || dead_sp_load) && !writes_fl && (mj.wr & SP_BIT) == 0 && (mj.wr & live_rd) == 0 {
            let single_wr = (mj.wr & mj.wr - 1) == 0;
            reg_dead = (mj.wr & live_at_hi) == 0 || pure && single_wr && (mj.wr & ~0x7FFFFFFFu64) == 0 && (mj.op == MO_CSEL || mj.op == MO_MOV || mj.op == MO_MOVK) && reg_dead_from(
                insts,
                flags,
                fix_tgt,
                hi,
                mj.wr,
                dead_at_ret,
            );
        }
        let fl_ok = !writes_fl || flags_dead;
        if (pure || dead_sp_load) && (mj.wr & SP_BIT) == 0 && (writes_reg || writes_fl) && reg_dead && fl_ok && (!writes_fl || (mj.fl & MF_RFLAGS) == 0) {
            insts.index_mut(j).fl |= MF_DEAD;
            let mut dm = (mj.wr & 0x7FFFFFFFu64) as u32;
            while dm != 0 {
                let dr = dm.trailing_zeros();
                dm &= dm - 1;
                zbits[dr] = 0;
            }
            stats.dead_write += 1;
            changed = true;
            continue;
        }
        if (mj.fl & MF_PIN) != 0 && mj.op == MO_OTHER {
            overwritten = 0;
            live_rd = ~0u64;
        } else {
            overwritten = (overwritten | mj.wr) & ~mj.rd;
            live_rd = live_rd & ~mj.wr | mj.rd;
        }
        if (mj.fl & MF_RFLAGS) != 0 {
            flags_dead = false;
        } else if (mj.fl & MF_WFLAGS) != 0 {
            flags_dead = true;
        }
    }

    for i in lo..hi {
        let mi = insts[i];
        if (mi.fl & (MF_DEAD | MF_PIN | MF_FP)) != 0 || mi.op != MO_MOV || (mi.w & 0x7FE0FFE0) != 0x2A0003E0 {
            continue;
        }
        let rd = mi.w & 31;
        let rs = mi.w >> 16 & 31;
        let mov_sf = (mi.fl & MF_SF64) != 0;
        if rd >= 31 || rs >= 31 || rd == rs {
            continue;
        }
        let rbit = gbit(rs, false);
        let dbit = gbit(rd, false);
        let mut rs_dead = false;
        let mut rs_used = false;
        for k in i + 1..hi {
            let mk = insts[k];
            if (mk.fl & MF_DEAD) != 0 {
                continue;
            }
            if (mk.rd & rbit) != 0 {
                rs_used = true;
                break;
            }
            if (mk.wr & rbit) != 0 {
                rs_dead = true;
                break;
            }
        }
        if rs_used || !rs_dead && (live_at_hi & rbit) != 0 {
            continue;
        }
        let mut p = i;
        let mut steps: u32 = 0;
        let mut patches: [usize; 4] = [0; 4];
        let mut np: usize = 0;
        while p > lo && steps < 20 {
            p -= 1;
            let mp = insts[p];
            if (mp.fl & MF_DEAD) != 0 {
                continue;
            }
            if (mp.fl & MF_PIN) != 0 {
                if mp.op == MO_ADR && (mp.wr & (rbit | dbit)) == 0 {
                    steps += 1;
                    continue;
                }
                break;
            }
            if (mp.wr & rbit) != 0 {
                if (mp.fl & (MF_FP | MF_WB | MF_STORE | MF_BRANCH | MF_CALL | MF_VOL)) != 0 {
                    break;
                }
                if mp.op == MO_LDP {
                    let (pok, pm, pload, prt1, prt2, _, _) = decode_pair_ldst(mp.w);
                    if pok && pload && prt1 != prt2 && (mov_sf || pm == a::M_W) {
                        if prt1 == rs && prt2 != rd {
                            for pk in 0..np {
                                let idx = patches[pk];
                                let (_, pw) = rewrite_reg_reads(insts[idx], rs, rd);
                                insts[idx] = decode_minst(pw, insts[idx].src, false);
                            }
                            let nw = mp.w & ~31u32 | rd;
                            insts[p] = decode_minst(nw, mp.src, false);
                            insts.index_mut(i).fl |= MF_DEAD;
                            stats.mov_elim += 1;
                            changed = true;
                        } else if prt2 == rs && prt1 != rd {
                            for pk in 0..np {
                                let idx = patches[pk];
                                let (_, pw) = rewrite_reg_reads(insts[idx], rs, rd);
                                insts[idx] = decode_minst(pw, insts[idx].src, false);
                            }
                            let nw = mp.w & ~(31u32 << 10) | rd << 10;
                            insts[p] = decode_minst(nw, mp.src, false);
                            insts.index_mut(i).fl |= MF_DEAD;
                            stats.mov_elim += 1;
                            changed = true;
                        }
                    }
                    break;
                }
                if mp.wr == rbit && (mp.w & 31) == rs && (mov_sf || (mp.fl & MF_SF64) == 0) {
                    if mp.op == MO_MOVK && mp.sub != 2 {
                        let mut q = p;
                        let mut qsteps: u32 = 0;
                        let mut chain_ok = false;
                        while q > lo && qsteps < 4 {
                            q -= 1;
                            let mq = insts[q];
                            if (mq.fl & MF_DEAD) != 0 {
                                continue;
                            }
                            if (mq.fl & MF_PIN) != 0 || ((mq.rd | mq.wr) & dbit) != 0 {
                                break;
                            }
                            if (mq.wr & rbit) != 0 {
                                if mq.op == MO_MOVK && (mq.w & 31) == rs && (mov_sf || (mq.fl & MF_SF64) == 0) {
                                    if mq.sub == 2 {
                                        chain_ok = true;
                                        break;
                                    }
                                    qsteps += 1;
                                    continue;
                                }
                                break;
                            }
                            if (mq.rd & rbit) != 0 {
                                break;
                            }
                            qsteps += 1;
                        }
                        if chain_ok {
                            for pk in 0..np {
                                let idx = patches[pk];
                                let (_, pw) = rewrite_reg_reads(insts[idx], rs, rd);
                                insts[idx] = decode_minst(pw, insts[idx].src, false);
                            }
                            for k in q..p + 1 {
                                let mk = insts[k];
                                if (mk.fl & MF_DEAD) == 0 && mk.op == MO_MOVK && (mk.w & 31) == rs {
                                    insts[k] = decode_minst(mk.w & ~31u32 | rd, mk.src, false);
                                }
                            }
                            insts.index_mut(i).fl |= MF_DEAD;
                            stats.mov_elim += 1;
                            changed = true;
                        }
                        break;
                    }
                    let single_dst = mp.op == MO_LDR || mp.op == MO_ALU_IMM || mp.op == MO_ALU_REG || mp.op == MO_ALU_EXT || mp.op == MO_BITF && mp.sub != 1 || mp.op == MO_EXTR || mp.op == MO_CSEL || mp.op == MO_MOV || mp.op == MO_MOVK && mp.sub == 2 || mp.op == MO_MUL || mp.op == MO_DP2 || mp.op == MO_DP1;
                    if single_dst {
                        for pk in 0..np {
                            let idx = patches[pk];
                            let (_, pw) = rewrite_reg_reads(insts[idx], rs, rd);
                            insts[idx] = decode_minst(pw, insts[idx].src, false);
                        }
                        let nw = mp.w & ~31u32 | rd;
                        insts[p] = decode_minst(nw, mp.src, false);
                        insts.index_mut(i).fl |= MF_DEAD;
                        stats.mov_elim += 1;
                        changed = true;
                    }
                }
                break;
            }
            if ((mp.rd | mp.wr) & dbit) != 0 {
                break;
            }
            if (mp.rd & rbit) != 0 {
                if np >= 4 {
                    break;
                }
                let (rok, _) = rewrite_reg_reads(mp, rs, rd);
                if !rok {
                    break;
                }
                patches[np] = p;
                np += 1;
            }
            steps += 1;
        }
    }

    *zbits_io = zbits;
    return changed;
}
pub(module) fn pass2_segment(
    insts: &mut Vector<MInst>,
    flags: []u8,
    fix_tgt: []u32,
    lo: usize,
    hi: usize,
    n: usize,
    dead_at_ret: u64,
    live_at_hi: u64,
    live_after_br: u64,
    zbits_in: &[u8; 32],
    l_in: []u64,
    l_out: []u64,
    z_iblk: []u32,
    z_bhi: []u32,
    stats: &mut MirStats,
) bool {
    let mut changed = false;

    let mut last_cmp_w: u32 = 0;
    let mut last_cmp_rd: u64 = 0;
    if lo > 0 && (flags[lo] & 1) == 0 {
        let mut wr_seen: u64 = 0;
        let mut bk = lo;
        for _ in 0..16u32 {
            if bk == 0 || (flags[bk] & 1) != 0 {
                break;
            }
            bk -= 1;
            let mb = insts[bk];
            if (mb.fl & MF_DEAD) != 0 {
                continue;
            }
            if (mb.fl & (MF_CALL | MF_VOL)) != 0 {
                break;
            }
            if mb.op == MO_BR {
                if mb.sub == 1 || mb.sub == 2 || mb.sub == 3 {
                    continue;
                }
                break;
            }
            let is_pure_cmp = (mb.fl & (MF_PIN | MF_RFLAGS | MF_WFLAGS | MF_LOAD | MF_STORE)) == MF_WFLAGS && mb.wr == 0;
            if is_pure_cmp {
                if (wr_seen & mb.rd) == 0 {
                    last_cmp_w = mb.w;
                    last_cmp_rd = mb.rd;
                }
                break;
            }
            if (mb.fl & MF_WFLAGS) != 0 || (mb.fl & MF_PIN) != 0 && mb.op == MO_OTHER {
                break;
            }
            wr_seen |= mb.wr;
        }
    }
    for i in lo..hi {
        let mi = insts[i];
        if (mi.fl & MF_DEAD) != 0 {
            continue;
        }
        let is_pure_cmp = (mi.fl & (MF_PIN | MF_RFLAGS | MF_WFLAGS | MF_LOAD | MF_STORE)) == MF_WFLAGS && mi.wr == 0;
        if is_pure_cmp {
            if last_cmp_w != 0 && mi.w == last_cmp_w {
                insts.index_mut(i).fl |= MF_DEAD;
                stats.dup_cmp += 1;
                changed = true;
                continue;
            }
            last_cmp_w = mi.w;
            last_cmp_rd = mi.rd;
            continue;
        }
        if (mi.fl & MF_WFLAGS) != 0 || (mi.wr & last_cmp_rd) != 0 {
            last_cmp_w = 0;
            last_cmp_rd = 0;
        }
    }

    for j in lo..hi {
        let mj = insts[j];
        if (mj.fl & (MF_DEAD | MF_PIN)) != 0 {
            continue;
        }
        let (cz_ok, sf, rn) = decode_cmp_zero(mj.w);
        if !cz_ok {
            continue;
        }
        let (cok, cc_mask) = collect_flag_consumers(insts, flags, j, hi);
        if !cok || cc_mask == 0 {
            continue;
        }
        let rbit = gbit(rn, false);
        let mut p = j;
        while p > lo {
            p -= 1;
            let mp = insts[p];
            if (mp.fl & MF_DEAD) != 0 {
                continue;
            }
            if (mp.fl & MF_PIN) != 0 {
                if mp.op == MO_ADR && (mp.wr & rbit) == 0 {
                    continue;
                }
                break;
            }
            if (mp.wr & rbit) != 0 {
                if (mp.fl & MF_RFLAGS) == 0 {
                    let (uok, nw) = try_upgrade_flag_producer(mp.w, rn, sf, cc_mask);
                    if uok {
                        if nw != mp.w {
                            insts[p] = decode_minst(nw, mp.src, false);
                        }
                        insts.index_mut(j).fl |= MF_DEAD;
                        stats.flag_fuse += 1;
                        changed = true;
                    }
                }
                break;
            }
            if (mp.fl & (MF_RFLAGS | MF_WFLAGS)) != 0 {
                break;
            }
        }
    }

    // Fuse `sub rD, rA, #imm; ...; cmp rA, #imm; csel/b.cc` (and matching `add`/`cmn`, `and`/`tst`)
    // into `subs rD, rA, #imm; ...; csel/b.cc` when flags are untouched and `rA` is not overwritten
    // (including by `mp` itself, e.g. `rD == rA`).
    for j in lo..hi {
        let mj = insts[j];
        if (mj.fl & (MF_PIN | MF_DEAD | MF_RFLAGS | MF_WFLAGS | MF_LOAD | MF_STORE)) != MF_WFLAGS || (mj.w & 31) != 31 {
            continue;
        }
        let (cok, cc_mask) = collect_flag_consumers(insts, flags, j, hi);
        if !cok || cc_mask == 0 {
            continue;
        }
        let mut wr_between: u64 = 0;
        let mut p = j;
        while p > lo {
            p -= 1;
            let mp = insts[p];
            if (mp.fl & MF_DEAD) != 0 {
                continue;
            }
            if (mp.fl & MF_PIN) != 0 {
                if mp.op == MO_ADR && (mp.wr & mj.rd) == 0 {
                    wr_between |= mp.wr;
                    continue;
                }
                break;
            }
            if (mp.fl & MF_RFLAGS) == 0 && (mp.wr & mj.rd) == 0 && (wr_between & mj.rd) == 0 {
                let (mok, nw) = try_upgrade_matching_cmp(mp.w, mj.w);
                if mok {
                    insts[p] = decode_minst(nw, mp.src, false);
                    insts.index_mut(j).fl |= MF_DEAD;
                    stats.flag_fuse += 1;
                    changed = true;
                    break;
                }
            }
            if (mp.fl & (MF_RFLAGS | MF_WFLAGS)) != 0 {
                break;
            }
            wr_between |= mp.wr;
            if (wr_between & mj.rd) != 0 {
                break;
            }
        }
    }

    for j in lo..hi {
        let mj = insts[j];
        if (mj.fl & (MF_DEAD | MF_PIN)) != 0 {
            continue;
        }
        let mut test_rn: u32 = 31;
        let (cz_ok, _, cz_rn) = decode_cmp_zero(mj.w);
        if cz_ok {
            test_rn = cz_rn;
        } else if (mj.w & 0x7F80001F) == 0x7200001F {
            let sf = (mj.w & 0x80000000) != 0;
            let (lok, mask) = a::logical_imm_value(mj.w >> 10 & 0x1FFF, sf);
            if lok && (mask & 1) != 0 {
                test_rn = mj.w >> 5 & 31;
            }
        }
        if test_rn >= 31 {
            continue;
        }
        let (cok, cc_mask) = collect_flag_consumers(insts, flags, j, hi);
        if !cok || cc_mask == 0 || (cc_mask & ~(1u32 << a::EQ | 1u32 << a::NE)) != 0 {
            continue;
        }
        let mut all_csel = true;
        let mut ck = j + 1;
        while ck < hi {
            let mk = insts[ck];
            if (mk.fl & MF_DEAD) != 0 {
                ck += 1;
                continue;
            }
            if (mk.fl & MF_RFLAGS) != 0 && mk.op != MO_CSEL && !(mk.op == MO_CCMP && mk.sub == 0) {
                all_csel = false;
                break;
            }
            if (mk.fl & MF_WFLAGS) != 0 {
                break;
            }
            ck += 1;
        }
        if !all_csel {
            continue;
        }
        let mut cur_r = test_rn;
        let mut cur_bit = gbit(cur_r, false);
        let mut flip = false;
        let mut eor_idx: usize = n;
        let mut eor_read = false;
        let mut cset_read = false;
        let mut p = j;
        let mut steps: u32 = 0;
        while p > lo && steps < 8 {
            p -= 1;
            let mp = insts[p];
            if (mp.fl & MF_DEAD) != 0 {
                continue;
            }
            if (mp.fl & (MF_PIN | MF_WFLAGS)) != 0 {
                break;
            }
            if (mp.wr & cur_bit) != 0 {
                if mp.op == MO_CSEL && (mp.w & 0x7FFF0FE0) == 0x1A9F07E0 && (mp.w & 31) == cur_r {
                    let mut cc1 = a::invert(mp.w >> 12 & 15);
                    if flip {
                        cc1 = a::invert(cc1);
                    }
                    let mut u = j + 1;
                    while u < hi {
                        let mu = insts[u];
                        if (mu.fl & MF_DEAD) != 0 {
                            u += 1;
                            continue;
                        }
                        if (mu.fl & MF_RFLAGS) != 0 && (mu.op == MO_CSEL || mu.op == MO_CCMP && mu.sub == 0) {
                            let new_cc = ast::pick(mu.sz == a::NE as u8, cc1, a::invert(cc1));
                            let nw = mu.w & ~(0xFu32 << 12) | new_cc << 12;
                            insts[u] = decode_minst(nw, mu.src, false);
                        }
                        if (mu.fl & MF_WFLAGS) != 0 {
                            break;
                        }
                        u += 1;
                    }
                    if u == hi && hi < n && (flags[hi] & 1) == 0 && insts[hi].op == MO_BR && insts[hi].sub == 1 {
                        let mh = insts[hi];
                        let old_off = sext(mh.w >> 5 & 0x7FFFF, 19) * 4;
                        let new_cc = ast::pick(mh.sz == a::NE as u8, cc1, a::invert(cc1));
                        insts[hi] = decode_minst(a::bcond(new_cc, old_off), mh.src, true);
                    }
                    insts.index_mut(j).fl |= MF_DEAD;
                    if eor_idx < n && !eor_read && reg_dead_from(
                        insts,
                        flags,
                        fix_tgt,
                        j + 1,
                        gbit(test_rn, false),
                        dead_at_ret,
                    ) {
                        insts.index_mut(eor_idx).fl |= MF_DEAD;
                        stats.dead_write += 1;
                    }
                    let eor_dead = eor_idx == n || (insts[eor_idx].fl & MF_DEAD) != 0;
                    if eor_dead && !cset_read && reg_dead_from(
                        insts,
                        flags,
                        fix_tgt,
                        ast::pick(eor_idx < n, eor_idx + 1, j + 1),
                        cur_bit,
                        dead_at_ret,
                    ) {
                        insts.index_mut(p).fl |= MF_DEAD;
                        stats.dead_write += 1;
                    }
                    stats.flag_fuse += 1;
                    changed = true;
                    break;
                }
                if eor_idx == n && (mp.w & 0x7FE0FFE0) == 0x2A0003E0 && (mp.w & 31) == cur_r {
                    let src_r = mp.w >> 16 & 31;
                    if src_r < 31 {
                        eor_idx = p;
                        eor_read = cset_read;
                        cset_read = false;
                        cur_r = src_r;
                        cur_bit = gbit(cur_r, false);
                        steps += 1;
                        continue;
                    }
                }
                if eor_idx == n && (mp.w & 0x7F800000) == 0x52000000 && (mp.w & 31) == cur_r {
                    let sf = (mp.w & 0x80000000) != 0;
                    let (lok, mask) = a::logical_imm_value(mp.w >> 10 & 0x1FFF, sf);
                    let src_r = mp.w >> 5 & 31;
                    if lok && mask == 1 && src_r < 31 {
                        eor_idx = p;
                        eor_read = cset_read;
                        cset_read = false;
                        cur_r = src_r;
                        cur_bit = gbit(cur_r, false);
                        flip = true;
                        steps += 1;
                        continue;
                    }
                }
                break;
            }
            cset_read = cset_read || (mp.rd & cur_bit) != 0;
            steps += 1;
        }
    }

    for j in lo..hi {
        let mj = insts[j];
        if (mj.fl & (MF_DEAD | MF_PIN)) != 0 {
            continue;
        }
        let (cz_ok, _, test_rn) = decode_cmp_zero(mj.w);
        if !cz_ok || test_rn >= 31 {
            continue;
        }
        let (cok, cc_mask) = collect_flag_consumers(insts, flags, j, hi);
        if !cok || cc_mask == 0 || (cc_mask & ~(1u32 << a::EQ | 1u32 << a::NE)) != 0 {
            continue;
        }
        let test_bit = gbit(test_rn, false);
        let mut all_cset = true;
        let mut rn_clob = false;
        let mut n_cons: u32 = 0;
        let mut last_u: usize = j;
        let mut ck = j + 1;
        while ck < hi {
            let mk = insts[ck];
            if (mk.fl & MF_DEAD) != 0 {
                ck += 1;
                continue;
            }
            if (mk.fl & MF_RFLAGS) != 0 {
                if mk.op != MO_CSEL || (mk.w & 0x7FFF0FE0) != 0x1A9F07E0 || rn_clob {
                    all_cset = false;
                    break;
                }
                n_cons += 1;
                last_u = ck;
            }
            if (mk.fl & MF_WFLAGS) != 0 {
                break;
            }
            if (mk.wr & test_bit) != 0 {
                rn_clob = true;
            }
            ck += 1;
        }
        if !all_cset || n_cons == 0 || ck == hi && hi < n && (flags[hi] & 1) == 0 && insts[hi].op == MO_BR && insts[hi].sub == 1 {
            continue;
        }
        let mut prod_idx: usize = n;
        let mut prod_can_retarget = false;
        let mut rn_read_between = false;
        let mut steps: u32 = 0;
        let mut p = j;
        while p > lo && steps < 8 {
            p -= 1;
            let mp = insts[p];
            if (mp.fl & MF_DEAD) != 0 {
                continue;
            }
            if (mp.wr & test_bit) != 0 {
                if (mp.fl & MF_PIN) == 0 && mp.dst as u32 == test_rn {
                    let pw = mp.w;
                    let is_bool_prod = if mp.op == MO_BITF && mp.sub == 2 {
                        let sf = (mp.fl & MF_SF64) != 0;
                        let mask: u32 = ast::pick(sf, 63u32, 31u32);
                        let immr = pw >> 16 & mask;
                        let imms = pw >> 10 & mask;
                        imms == immr
                    } else if mp.op == MO_ALU_IMM && mp.sub == 2 && (mp.sz == 0 || mp.sz == 3) {
                        let sf = (mp.fl & MF_SF64) != 0;
                        let (lok, mask) = a::logical_imm_value(pw >> 10 & 0x1FFF, sf);
                        lok && mask == 1
                    } else {
                        false
                    };
                    if is_bool_prod {
                        prod_idx = p;
                        prod_can_retarget = (mp.fl & MF_WFLAGS) == 0;
                    }
                }
                break;
            }
            if (mp.rd & test_bit) != 0 {
                rn_read_between = true;
            }
            steps += 1;
        }
        if prod_idx == n {
            continue;
        }
        insts.index_mut(j).fl |= MF_DEAD;
        let mut u = j + 1;
        while u <= last_u {
            let mu = insts[u];
            if (mu.fl & MF_DEAD) != 0 {
                u += 1;
                continue;
            }
            if (mu.fl & MF_RFLAGS) != 0 && mu.op == MO_CSEL && (mu.w & 0x7FFF0FE0) == 0x1A9F07E0 {
                let rd = mu.w & 31;
                if mu.sz == a::EQ as u8 {
                    if rd == test_rn {
                        insts.index_mut(u).fl |= MF_DEAD;
                    } else {
                        let mut retargeted = false;
                        if n_cons == 1 && prod_can_retarget && !rn_read_between && rd < 31 {
                            let rd_bit = gbit(rd, false);
                            let mut safe = true;
                            for mid in prod_idx + 1..u {
                                let mm = insts[mid];
                                if (mm.fl & MF_DEAD) != 0 {
                                    continue;
                                }
                                if ((mm.rd | mm.wr) & rd_bit) != 0 || (mm.rd & test_bit) != 0 {
                                    safe = false;
                                    break;
                                }
                            }
                            if safe && reg_dead_from(insts, flags, fix_tgt, u + 1, test_bit, dead_at_ret) {
                                let mp = insts[prod_idx];
                                let nw = mp.w & ~31u32 | rd;
                                insts[prod_idx] = decode_minst(nw, mp.src, false);
                                insts.index_mut(u).fl |= MF_DEAD;
                                stats.dead_write += 1;
                                retargeted = true;
                            }
                        }
                        if !retargeted {
                            insts[u] = decode_minst(a::mov_reg(false, rd, test_rn), mu.src, false);
                        }
                    }
                } else {
                    insts[u] = decode_minst(
                        a::logic_imm(false, 2, rd, test_rn, a::logical_imm(1, false)),
                        mu.src,
                        false,
                    );
                }
            }
            u += 1;
        }
        stats.flag_fuse += 1;
        changed = true;
    }

    {
        let mut zb: [u8; 32] = *zbits_in;
        for j in lo..hi {
            let mj = insts[j];
            if (mj.fl & MF_DEAD) != 0 {
                continue;
            }
            if (mj.fl & MF_PIN) != 0 {
                zbits_step(mj, &mut zb);
                continue;
            }
            if (mj.w & 0x7FE0FC00) == 0x2A000000 {
                let rd = mj.w & 31;
                let rn = mj.w >> 5 & 31;
                let rm = mj.w >> 16 & 31;
                let w_sf = (mj.w & 0x80000000) != 0;
                if rd < 31 && rn < 31 && rm < 31 && rn != rm {
                    let mut p = j;
                    let mut psteps: u32 = 0;
                    let mut wr_bt: u64 = 0;
                    let mut rd_bt: u64 = 0;
                    while p > lo && psteps < 6 {
                        p -= 1;
                        let mp = insts[p];
                        if (mp.fl & MF_DEAD) != 0 {
                            continue;
                        }
                        if (mp.fl & (MF_PIN | MF_WFLAGS)) != 0 {
                            break;
                        }
                        if mp.op == MO_CSEL && (mp.w & 0x7FFF0FE0) == 0x1A9F07E0 {
                            let r_t = mp.w & 31;
                            let tbit = gbit(r_t, false);
                            if (r_t == rn || r_t == rm) && (wr_bt & tbit) == 0 && (rd_bt & tbit) == 0 {
                                let r_a = ast::pick(r_t == rn, rm, rn);
                                let dbit_o = gbit(rd, false);
                                let cbz_tail = hi < n && (flags[hi] & 1) == 0 && insts[hi].op == MO_BR && insts[hi].sub == 2 && (insts[hi].w & 31) == rd && (insts[hi].w & 0x80000000) != 0 == w_sf && (live_after_br & dbit_o) == 0;
                                let mut val_ok = !cbz_tail && zb[r_a as usize] == 1;
                                if !val_ok && !cbz_tail {
                                    let mut n_rd: u32 = 0;
                                    let mut only_nz = true;
                                    let mut rd_ovw = false;
                                    for k in j + 1..hi {
                                        let mk = insts[k];
                                        if (mk.fl & MF_DEAD) != 0 {
                                            continue;
                                        }
                                        if (mk.rd & dbit_o) != 0 {
                                            let (cz_o, cz_sf, cz_rn) = decode_cmp_zero(mk.w);
                                            if cz_o && cz_rn == rd && cz_sf == w_sf {
                                                let (cok_o, ccm_o) = collect_flag_consumers(insts, flags, k, hi);
                                                if cok_o && ccm_o != 0 && (ccm_o & ~(1u32 << a::EQ | 1u32 << a::NE)) == 0 {
                                                    n_rd += 1;
                                                } else {
                                                    only_nz = false;
                                                    break;
                                                }
                                            } else {
                                                only_nz = false;
                                                break;
                                            }
                                        }
                                        if (mk.wr & dbit_o) != 0 {
                                            rd_ovw = true;
                                            break;
                                        }
                                    }
                                    if only_nz && !rd_ovw && (live_at_hi & dbit_o) != 0 {
                                        only_nz = false;
                                    }
                                    val_ok = only_nz && n_rd != 0;
                                }
                                if val_ok {
                                    let mut t_dead = r_t == rd;
                                    if !t_dead {
                                        let mut used = false;
                                        let mut ovw = false;
                                        for k in j + 1..hi {
                                            let mk = insts[k];
                                            if (mk.fl & MF_DEAD) != 0 {
                                                continue;
                                            }
                                            if (mk.rd & tbit) != 0 {
                                                used = true;
                                                break;
                                            }
                                            if (mk.wr & tbit) != 0 {
                                                ovw = true;
                                                break;
                                            }
                                        }
                                        t_dead = !used && (ovw || (live_at_hi & tbit) == 0);
                                    }
                                    if t_dead {
                                        let raw_cond = mp.w >> 12 & 15;
                                        let nw = a::csel(w_sf, 0, 1, rd, r_a, a::ZR, raw_cond);
                                        insts.index_mut(p).fl |= MF_DEAD;
                                        insts[j] = decode_minst(nw, mj.src, false);
                                        stats.flag_fuse += 1;
                                        changed = true;
                                        break;
                                    }
                                }
                            }
                        }
                        wr_bt |= mp.wr;
                        rd_bt |= mp.rd;
                        psteps += 1;
                    }
                }
            }
            if insts[j].op == MO_BITF && insts[j].sub == 2 && (insts[j].fl & MF_SF64) == 0 {
                let wj = insts[j].w;
                let immr = wj >> 16 & 31;
                let imms = wj >> 10 & 31;
                let rd = wj & 31;
                let rn = wj >> 5 & 31;
                if immr == 0 && (imms == 7 || imms == 15) && rd < 31 && rn < 31 {
                    let rbit = gbit(rn, false);
                    let mut p = j;
                    let mut psteps: u32 = 0;
                    let mut rn_read = false;
                    let mut d_touch = false;
                    let dbit_u = gbit(rd, false);
                    while p > lo && psteps < 12 {
                        p -= 1;
                        let mp = insts[p];
                        if (mp.fl & MF_DEAD) != 0 {
                            continue;
                        }
                        if (mp.fl & MF_PIN) != 0 {
                            break;
                        }
                        if (mp.wr & rbit) != 0 {
                            if mp.op == MO_BITF && mp.sub == 2 && (mp.w & 31) == rn {
                                let psf = (mp.fl & MF_SF64) != 0;
                                let pmask: u32 = ast::pick(psf, 63u32, 31u32);
                                let pimmr = mp.w >> 16 & pmask;
                                let pimms = mp.w >> 10 & pmask;
                                let ps = mp.w >> 5 & 31;
                                let sbit = gbit(ps, false);
                                if pimms == pmask && pimmr > 0 && pimmr + imms <= pmask && ps < 31 && !rn_read {
                                    let mut s_clob = false;
                                    for k in p + 1..j {
                                        if (insts[k].fl & MF_DEAD) == 0 && (insts[k].wr & sbit) != 0 {
                                            s_clob = true;
                                            break;
                                        }
                                    }
                                    let rn_dead = rn == rd || reg_dead_after(insts, j, hi, rbit, live_at_hi);
                                    if !s_clob && rn_dead {
                                        let nw = a::bitfield(psf, 2, rd, ps, pimmr, pimmr + imms);
                                        insts.index_mut(p).fl |= MF_DEAD;
                                        insts[j] = decode_minst(nw, insts[j].src, false);
                                        stats.mov_elim += 1;
                                        changed = true;
                                    }
                                }
                            } else if (mp.fl & (MF_LOAD | MF_WB | MF_VOL | MF_FP)) == MF_LOAD && !rn_read {
                                let (sok, sm, sload, srt, srn, soff) = decode_single_ldst(mp.w);
                                let new_m = ast::pick(imms == 7, a::M_B, a::M_H);
                                let wide_enough = sm == a::M_W || sm == a::M_X || imms == 7 && sm == a::M_H;
                                if sok && sload && srt == rn && wide_enough {
                                    let rn_dead = rn == rd || reg_dead_after(insts, j, hi, rbit, live_at_hi);
                                    if rn_dead {
                                        let can_direct = rn == rd || !d_touch;
                                        let dst_r = ast::pick(can_direct, rd, rn);
                                        let mut nw: u32 = 0;
                                        if a::uimm_fits(new_m, soff) {
                                            nw = a::ldst_uimm(new_m, true, dst_r, srn, soff as u32);
                                        } else if soff >= -256 && soff <= 255 {
                                            nw = a::ldst_unscaled(new_m, true, dst_r, srn, soff);
                                        }
                                        if nw != 0 {
                                            insts[p] = decode_minst(nw, mp.src, false);
                                            if can_direct {
                                                insts.index_mut(j).fl |= MF_DEAD;
                                            } else {
                                                insts[j] = decode_minst(a::mov_reg(true, rd, rn), insts[j].src, false);
                                            }
                                            stats.mov_elim += 1;
                                            changed = true;
                                        }
                                    }
                                }
                            } else if imms == 7 && mp.op == MO_ALU_IMM && mp.sub == 1 && (mp.fl & (MF_PIN | MF_WFLAGS)) == 0 && mp.dst as u32 == rn && mp.rn < 31 && mp.imm >= 0 && mp.imm < 256 {
                                let mut zx = reg_zbits_before(insts, flags, p, mp.rn);
                                if zx == 0 {
                                    let z0 = zbits_in[mp.rn as usize];
                                    if z0 != 0 && z0 <= 8 {
                                        let xbit = gbit(mp.rn, false);
                                        let mut clob = false;
                                        for k in lo..p {
                                            if (insts[k].fl & MF_DEAD) == 0 && (insts[k].wr & xbit) != 0 {
                                                clob = true;
                                                break;
                                            }
                                        }
                                        if !clob {
                                            zx = z0;
                                        }
                                    }
                                }
                                if zx != 0 && zx <= 8 {
                                    let qend = (j + 5).min(hi);
                                    let mut q = j + 1;
                                    while q < qend {
                                        let mq = insts[q];
                                        if (mq.fl & MF_DEAD) != 0 {
                                            q += 1;
                                            continue;
                                        }
                                        if (mq.fl & MF_PIN) != 0 {
                                            break;
                                        }
                                        if (mq.w & 0xFFC0001F) == 0x7100001F && mq.rn as u32 == rd {
                                            let span = (mq.w >> 10 & 0xFFF) as i32;
                                            let (cok, ccm) = collect_flag_consumers(insts, flags, q, hi);
                                            let u_mask = 1u32 << a::LO | 1u32 << a::HS | 1u32 << a::LS | 1u32 << a::HI;
                                            let incl = (ccm & (1u32 << a::LS | 1u32 << a::HI)) != 0;
                                            let lim_ok = ast::pick(incl, mp.imm + span < 256, mp.imm + span <= 256);
                                            if cok && ccm != 0 && (ccm & ~u_mask) == 0 && lim_ok {
                                                let mut t_used = false;
                                                let mut t_ovw = false;
                                                for k in q + 1..hi {
                                                    let mk = insts[k];
                                                    if (mk.fl & MF_DEAD) != 0 {
                                                        continue;
                                                    }
                                                    if (mk.rd & dbit_u) != 0 {
                                                        t_used = true;
                                                        break;
                                                    }
                                                    if (mk.wr & dbit_u) != 0 {
                                                        t_ovw = true;
                                                        break;
                                                    }
                                                }
                                                let t_dead = !t_used && (t_ovw || (live_at_hi & dbit_u) == 0);
                                                if t_dead {
                                                    insts[q] = decode_minst(
                                                        a::cmp_imm(false, rn, span as u32),
                                                        mq.src,
                                                        false,
                                                    );
                                                    insts.index_mut(j).fl |= MF_DEAD;
                                                    stats.mov_elim += 1;
                                                    changed = true;
                                                }
                                            }
                                            break;
                                        }
                                        if ((mq.rd | mq.wr) & dbit_u) != 0 || (mq.wr & rbit) != 0 {
                                            break;
                                        }
                                        q += 1;
                                    }
                                }
                            }
                            break;
                        }
                        rn_read = rn_read || (mp.rd & rbit) != 0;
                        d_touch = d_touch || ((mp.rd | mp.wr) & dbit_u) != 0;
                        psteps += 1;
                    }
                }
            }
            let wj6 = insts[j].w;
            let is_cmp_reg = (wj6 & 0x7FE0FC1F) == 0x6B00001F;
            let is_cmp_zero = (wj6 & 0x7FFFFC1F) == 0x7100001F;
            if is_cmp_reg || is_cmp_zero {
                let csf = (wj6 & 0x80000000) != 0;
                let cn = wj6 >> 5 & 31;
                let cm: u32 = ast::pick(is_cmp_reg, wj6 >> 16 & 31, 31u32);
                if cn < 31 && (is_cmp_zero || cm < 31 && cn != cm) {
                    let mut p = j;
                    let mut psteps: u32 = 0;
                    let mut wr_bt: u64 = 0;
                    let mut rd_bt: u64 = 0;
                    while p > lo && psteps < 6 {
                        p -= 1;
                        let mp = insts[p];
                        if (mp.fl & MF_DEAD) != 0 {
                            continue;
                        }
                        if (mp.fl & (MF_PIN | MF_WFLAGS)) != 0 {
                            break;
                        }
                        if mp.op == MO_CSEL && (mp.w & 0x7FE00C00) == 0x1A800000 {
                            let ssf = (mp.w & 0x80000000) != 0;
                            let sd = mp.w & 31;
                            let sa = mp.w >> 5 & 31;
                            let sb = mp.w >> 16 & 31;
                            let scc = mp.w >> 12 & 15;
                            let dbit = gbit(sd, false);
                            if ssf == csf && (sd == cn || is_cmp_reg && sd == cm) && (wr_bt & dbit) == 0 && (rd_bt & dbit) == 0 {
                                let other = ast::pick(sd == cn, cm, cn);
                                if other == sa || other == sb {
                                    let alt = ast::pick(other == sa, sb, sa);
                                    if alt < 31 {
                                        let abit = gbit(alt, false);
                                        let obit = if other < 31 {
                                            gbit(other, false)
                                        } else {
                                            0u64
                                        };
                                        if (wr_bt & (abit | obit)) == 0 {
                                            let mut used = false;
                                            let mut ovw = false;
                                            let mut wfl_after = false;
                                            let mut alt_ovw_bt = false;
                                            for k in j + 1..hi {
                                                let mk = insts[k];
                                                if (mk.fl & MF_DEAD) != 0 {
                                                    continue;
                                                }
                                                if (mk.fl & MF_WFLAGS) != 0 {
                                                    wfl_after = true;
                                                }
                                                if (mk.wr & abit) != 0 || (mk.fl & MF_CALL) != 0 && alt < 19 {
                                                    alt_ovw_bt = true;
                                                }
                                                if !used && !ovw {
                                                    if (mk.rd & dbit) != 0 {
                                                        used = true;
                                                    } else if (mk.wr & dbit) != 0 {
                                                        ovw = true;
                                                    }
                                                }
                                            }
                                            let keep_cc = ast::pick(other == sa, a::invert(scc), scc);
                                            let nw = if is_cmp_zero {
                                                a::ccmp(csf, false, true, alt, 0, 6, keep_cc)
                                            } else if sd == cn {
                                                a::ccmp(csf, false, false, alt, other, 6, keep_cc)
                                            } else {
                                                a::ccmp(csf, false, false, other, alt, 6, keep_cc)
                                            };
                                            let mut fire = !used && (ovw || (live_at_hi & dbit) == 0);
                                            let mut fpatches: [usize; 8] = [0; 8];
                                            let mut nfp: usize = 0;
                                            let mut alt_z32 = csf;
                                            if !alt_z32 && !fire && !used && !ovw && !wfl_after {
                                                if sd != alt {
                                                    alt_z32 = zb[alt as usize] != 0 && zb[alt as usize] <= 32;
                                                } else {
                                                    let za = reg_zbits_before_d(insts, flags, p, alt, 4);
                                                    if za != 0 && za <= 32 {
                                                        alt_z32 = true;
                                                    } else if zbits_in[alt as usize] != 0 && zbits_in[alt as usize] <= 32 {
                                                        let mut clob_before_p = false;
                                                        let mut bk = p;
                                                        while bk > lo {
                                                            bk -= 1;
                                                            let mbk = insts[bk];
                                                            if (mbk.fl & MF_DEAD) != 0 {
                                                                continue;
                                                            }
                                                            if (mbk.wr & abit) != 0 || (mbk.fl & MF_CALL) != 0 && alt < 19 {
                                                                clob_before_p = true;
                                                                break;
                                                            }
                                                        }
                                                        alt_z32 = !clob_before_p;
                                                    }
                                                }
                                            }
                                            if !fire && !used && !ovw && !wfl_after && alt_z32 && hi < n && (flags[hi] & 1) == 0 && insts[hi].op == MO_BR && insts[hi].sub == 1 {
                                                let b_cc = insts[hi].sz as u32;
                                                let taken_on_eq = b_cc == 0 || b_cc == 2 || b_cc == 5 || b_cc == 7 || b_cc == 9 || b_cc == 10 || b_cc == 13;
                                                let tgt = branch_target(insts, flags, fix_tgt, hi);
                                                let live_tgt = if tgt < n {
                                                    l_in[z_iblk[tgt] as usize]
                                                } else {
                                                    0xFFFFFFFFu64
                                                };
                                                let live_fall = if hi + 1 < n {
                                                    l_in[z_iblk[hi + 1] as usize]
                                                } else {
                                                    0xFFFFFFFFu64
                                                };
                                                if taken_on_eq && (live_tgt & dbit) == 0 {
                                                    if sd == alt {
                                                        fire = true;
                                                    } else if !alt_ovw_bt && hi + 1 < n && (flags[hi + 1] & 1) == 0 {
                                                        let fblk = z_iblk[hi + 1] as usize;
                                                        let fhi = z_bhi[fblk] as usize;
                                                        let mut fok = true;
                                                        let mut sd_ovw = false;
                                                        for fk in hi + 1..fhi {
                                                            let mfk = insts[fk];
                                                            if (mfk.fl & MF_DEAD) != 0 {
                                                                continue;
                                                            }
                                                            if (mfk.fl & MF_CALL) != 0 {
                                                                if (CALL_GP_RD & dbit) != 0 {
                                                                    fok = false;
                                                                    break;
                                                                }
                                                                if alt < 19 {
                                                                    fok = false;
                                                                    break;
                                                                }
                                                                continue;
                                                            }
                                                            if (mfk.rd & dbit) != 0 {
                                                                if nfp >= 8 {
                                                                    fok = false;
                                                                    break;
                                                                }
                                                                let (rok, _) = rewrite_reg_reads(mfk, sd, alt);
                                                                if !rok {
                                                                    fok = false;
                                                                    break;
                                                                }
                                                                fpatches[nfp] = fk;
                                                                nfp += 1;
                                                            }
                                                            if (mfk.wr & dbit) != 0 {
                                                                sd_ovw = true;
                                                                break;
                                                            }
                                                            if (mfk.wr & abit) != 0 {
                                                                fok = false;
                                                                break;
                                                            }
                                                        }
                                                        if fok && (sd_ovw || (l_out[fblk] & dbit) == 0) {
                                                            fire = true;
                                                        }
                                                    }
                                                } else if !taken_on_eq && (live_fall & dbit) == 0 && sd == alt {
                                                    fire = true;
                                                }
                                            }
                                            if fire {
                                                for pk in 0..nfp {
                                                    let idx = fpatches[pk];
                                                    let (_, pw) = rewrite_reg_reads(insts[idx], sd, alt);
                                                    insts[idx] = decode_minst(pw, insts[idx].src, (flags[idx] & 2) != 0);
                                                }
                                                insts.index_mut(p).fl |= MF_DEAD;
                                                insts[j] = decode_minst(nw, insts[j].src, false);
                                                stats.flag_fuse += 1;
                                                changed = true;
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        wr_bt |= mp.wr;
                        rd_bt |= mp.rd;
                        psteps += 1;
                    }
                }
            }
            zbits_step(insts[j], &mut zb);
        }
        if hi < n && (flags[hi] & 1) == 0 && insts[hi].op == MO_BR && insts[hi].sub == 1 && flags_dead_after_bcond(
            insts,
            flags,
            hi,
        ) {
            let b_cc = insts[hi].sz as u32;
            let mut j = hi;
            let mut found_j = false;
            while j > lo {
                j -= 1;
                if (insts[j].fl & MF_DEAD) == 0 {
                    found_j = true;
                    break;
                }
            }
            if found_j && (insts[j].fl & MF_PIN) == 0 {
                let wj = insts[j].w;
                let is_creg = (wj & 0x7FE0FC1F) == 0x6B00001F;
                let is_cimm = (wj & 0x7FC0001F) == 0x7100001F && (wj >> 10 & 0xFFF) <= 31;
                if is_creg || is_cimm {
                    let csf = (wj & 0x80000000) != 0;
                    let cn = wj >> 5 & 31;
                    let cm: u32 = ast::pick(is_creg, wj >> 16 & 31, 31u32);
                    let cimm: u32 = ast::pick(is_cimm, wj >> 10 & 31, 0u32);
                    let mut p = j;
                    let mut found_p = false;
                    while p > lo {
                        p -= 1;
                        if (insts[p].fl & MF_DEAD) == 0 {
                            found_p = true;
                            break;
                        }
                    }
                    let mut q = p;
                    let mut found_q = false;
                    if found_p {
                        while q > lo {
                            q -= 1;
                            if (insts[q].fl & MF_DEAD) == 0 {
                                found_q = true;
                                break;
                            }
                        }
                    }
                    if found_p && found_q && (insts[p].fl & MF_PIN) == 0 && (insts[q].fl & MF_PIN) == 0 && insts[p].op == MO_CSEL && (insts[p].w & 0x7FE00C00) == 0x1A800000 && (insts[q].w & 0x7FE0FC1F) == 0x6B00001F {
                        let wp = insts[p].w;
                        let wq = insts[q].w;
                        let ssf = (wp & 0x80000000) != 0;
                        let qsf = (wq & 0x80000000) != 0;
                        let sd = wp & 31;
                        let s1 = wp >> 5 & 31;
                        let s2 = wp >> 16 & 31;
                        let scc = wp >> 12 & 15;
                        let qa = wq >> 5 & 31;
                        let qb = wq >> 16 & 31;
                        if ssf == csf && qsf == csf && sd < 31 && s1 < 31 && s2 < 31 && s1 != s2 && (s1 == qa && s2 == qb || s1 == qb && s2 == qa) {
                            let d_is_lhs = sd == cn && (is_cimm || sd != cm);
                            let d_is_rhs = is_creg && sd == cm && sd != cn;
                            let dbit = gbit(sd, false);
                            let d_dead = (live_at_hi & dbit) == 0;
                            if (d_is_lhs || d_is_rhs) && d_dead {
                                let s1_is_a = s1 == qa;
                                let mm: u32 = if s1_is_a && (scc == 3 || scc == 9) || !s1_is_a && (scc == 2 || scc == 8) {
                                    1
                                } else if s1_is_a && (scc == 2 || scc == 8) || !s1_is_a && (scc == 3 || scc == 9) {
                                    2
                                } else if s1_is_a && (scc == 11 || scc == 13) || !s1_is_a && (scc == 10 || scc == 12) {
                                    3
                                } else if s1_is_a && (scc == 10 || scc == 12) || !s1_is_a && (scc == 11 || scc == 13) {
                                    4
                                } else {
                                    0
                                };
                                let mut keep_cc: u32 = 16;
                                let mut nzcv: u32 = 0;
                                if d_is_rhs {
                                    if mm == 2 && (b_cc == 8 || b_cc == 9) {
                                        keep_cc = 8;
                                        nzcv = 0;
                                    } else if mm == 2 && (b_cc == 2 || b_cc == 3) {
                                        keep_cc = 2;
                                        nzcv = 0;
                                    } else if mm == 1 && (b_cc == 3 || b_cc == 2) {
                                        keep_cc = 3;
                                        nzcv = 2;
                                    } else if mm == 1 && (b_cc == 9 || b_cc == 8) {
                                        keep_cc = 9;
                                        nzcv = 2;
                                    } else if mm == 4 && (b_cc == 12 || b_cc == 13) {
                                        keep_cc = 12;
                                        nzcv = 4;
                                    } else if mm == 4 && (b_cc == 10 || b_cc == 11) {
                                        keep_cc = 10;
                                        nzcv = 8;
                                    } else if mm == 3 && (b_cc == 11 || b_cc == 10) {
                                        keep_cc = 11;
                                        nzcv = 0;
                                    } else if mm == 3 && (b_cc == 13 || b_cc == 12) {
                                        keep_cc = 13;
                                        nzcv = 0;
                                    }
                                } else {
                                    if mm == 2 && (b_cc == 3 || b_cc == 2) {
                                        keep_cc = 3;
                                        nzcv = 2;
                                    } else if mm == 2 && (b_cc == 9 || b_cc == 8) {
                                        keep_cc = 9;
                                        nzcv = 2;
                                    } else if mm == 1 && (b_cc == 8 || b_cc == 9) {
                                        keep_cc = 8;
                                        nzcv = 0;
                                    } else if mm == 1 && (b_cc == 2 || b_cc == 3) {
                                        keep_cc = 2;
                                        nzcv = 0;
                                    } else if mm == 4 && (b_cc == 11 || b_cc == 10) {
                                        keep_cc = 11;
                                        nzcv = 0;
                                    } else if mm == 4 && (b_cc == 13 || b_cc == 12) {
                                        keep_cc = 13;
                                        nzcv = 0;
                                    } else if mm == 3 && (b_cc == 12 || b_cc == 13) {
                                        keep_cc = 12;
                                        nzcv = 4;
                                    } else if mm == 3 && (b_cc == 10 || b_cc == 11) {
                                        keep_cc = 10;
                                        nzcv = 8;
                                    }
                                }
                                if keep_cc < 14 {
                                    let w_cmp1 = if d_is_rhs {
                                        a::addsub_reg(csf, 1, true, a::ZR, cn, qa, 0, 0)
                                    } else if is_creg {
                                        a::addsub_reg(csf, 1, true, a::ZR, qa, cm, 0, 0)
                                    } else {
                                        a::cmp_imm(csf, qa, cimm)
                                    };
                                    let w_ccmp = if d_is_rhs {
                                        a::ccmp(csf, false, false, cn, qb, nzcv, keep_cc)
                                    } else if is_creg {
                                        a::ccmp(csf, false, false, qb, cm, nzcv, keep_cc)
                                    } else {
                                        a::ccmp(csf, false, true, qb, cimm, nzcv, keep_cc)
                                    };
                                    insts.index_mut(q).fl |= MF_DEAD;
                                    insts[p] = decode_minst(w_cmp1, insts[p].src, false);
                                    insts[j] = decode_minst(w_ccmp, insts[j].src, false);
                                    stats.flag_fuse += 1;
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
        }
        if hi < n && (flags[hi] & 1) == 0 && insts[hi].op == MO_BR && insts[hi].sub == 2 && flags_dead_after_bcond(
            insts,
            flags,
            hi,
        ) {
            let mh_w = insts[hi].w;
            let hi_sf = (mh_w & 0x80000000) != 0;
            let hi_nz = (mh_w & 0x01000000) != 0;
            let hi_rt = mh_w & 31;
            let tgt = branch_target(insts, flags, fix_tgt, hi);
            let live_after_hi = if tgt < n {
                l_in[z_iblk[tgt] as usize]
            } else {
                0xFFFFFFFFu64
            } | if hi + 1 < n {
                l_in[z_iblk[hi + 1] as usize]
            } else {
                0xFFFFFFFFu64
            };
            if hi_rt < 31 && (live_after_hi & gbit(hi_rt, false)) == 0 {
                let hbit = gbit(hi_rt, false);
                let mut p = hi;
                let mut found_p = false;
                let mut psteps: u32 = 0;
                while p > lo && psteps < 5 {
                    p -= 1;
                    let mp = insts[p];
                    if (mp.fl & MF_DEAD) != 0 {
                        continue;
                    }
                    if (mp.fl & MF_PIN) != 0 {
                        break;
                    }
                    if mp.op == MO_CSEL && (mp.wr & hbit) != 0 {
                        found_p = true;
                        break;
                    }
                    if (mp.fl & (MF_WFLAGS | MF_RFLAGS)) != 0 || ((mp.rd | mp.wr) & hbit) != 0 {
                        break;
                    }
                    psteps += 1;
                }
                if found_p && (insts[p].fl & MF_PIN) == 0 && insts[p].op == MO_CSEL {
                    let wp = insts[p].w;
                    let is_csel_p = (wp & 0x7FE00C00) == 0x1A800000;
                    let is_csinc_p = (wp & 0x7FE00C00) == 0x1A800400;
                    let psf = (wp & 0x80000000) != 0;
                    let pd = wp & 31;
                    let ps1 = wp >> 5 & 31;
                    let ps2 = wp >> 16 & 31;
                    let pcc = wp >> 12 & 15;
                    if (is_csel_p || is_csinc_p) && psf == hi_sf && pd == hi_rt {
                        let mut has_zr = is_csel_p && (ps1 == 31 || ps2 == 31) && ps1 != ps2 || is_csinc_p && ps2 == 31 && ps1 < 31;
                        let mut r_arm = ast::pick(ps2 == 31, ps1, ps2);
                        let mut eff_cc = ast::pick(ps2 == 31, pcc, a::invert(pcc));
                        if !has_zr && is_csel_p && ps1 < 31 && ps2 < 31 && ps1 != ps2 && (pcc == a::NE || pcc == a::EQ) {
                            let mut qz = p;
                            let mut found_qz = false;
                            while qz > lo {
                                qz -= 1;
                                if (insts[qz].fl & MF_DEAD) == 0 {
                                    found_qz = true;
                                    break;
                                }
                            }
                            if found_qz && (insts[qz].fl & MF_PIN) == 0 {
                                let (cz_ok, cz_sf, cz_rn) = decode_cmp_zero(insts[qz].w);
                                if cz_ok && cz_sf == psf {
                                    if pcc == a::NE && cz_rn == ps2 {
                                        has_zr = true;
                                        r_arm = ps1;
                                        eff_cc = a::NE;
                                    } else if pcc == a::EQ && cz_rn == ps1 {
                                        has_zr = true;
                                        r_arm = ps2;
                                        eff_cc = a::NE;
                                    }
                                }
                            }
                        }
                        if has_zr {
                            let mut did_2b8 = false;
                            let mut r_arm_dead = r_arm == hi_rt;
                            if !psf && !r_arm_dead && r_arm < 31 {
                                let rbit = gbit(r_arm, false);
                                let mut r_used = false;
                                let mut r_ovw = false;
                                for k in p + 1..hi {
                                    let mk = insts[k];
                                    if (mk.fl & MF_DEAD) != 0 {
                                        continue;
                                    }
                                    if (mk.rd & rbit) != 0 {
                                        r_used = true;
                                        break;
                                    }
                                    if (mk.wr & rbit) != 0 {
                                        r_ovw = true;
                                        break;
                                    }
                                }
                                r_arm_dead = !r_used && (r_ovw || (live_after_hi & rbit) == 0);
                            }
                            if !psf && r_arm_dead {
                                let mut q = p;
                                let mut found_q = false;
                                while q > lo {
                                    q -= 1;
                                    if (insts[q].fl & MF_DEAD) == 0 {
                                        found_q = true;
                                        break;
                                    }
                                }
                                let mut r0 = q;
                                let mut found_r0 = false;
                                if found_q {
                                    while r0 > lo {
                                        r0 -= 1;
                                        if (insts[r0].fl & MF_DEAD) == 0 {
                                            found_r0 = true;
                                            break;
                                        }
                                    }
                                }
                                if found_q && found_r0 && (insts[q].fl & MF_PIN) == 0 && (insts[r0].fl & MF_PIN) == 0 {
                                    let wq = insts[q].w;
                                    let wr0 = insts[r0].w;
                                    let is_cset0 = (wr0 & 0x7FFF0FE0) == 0x1A9F07E0 && (wr0 & 31) == r_arm && (wr0 >> 12 & 15) < 14;
                                    let q_creg = (wq & 0x7FE0FC1F) == 0x6B00001F;
                                    let q_cimm = (wq & 0x7FC0001F) == 0x7100001F && (wq >> 10 & 0xFFF) <= 31;
                                    let qn = wq >> 5 & 31;
                                    if is_cset0 && (q_creg || q_cimm) && qn < 31 && eff_cc < 14 && (insts[q].rd & gbit(
                                        r_arm,
                                        false,
                                    )) == 0 {
                                        let cc0 = a::invert(wr0 >> 12 & 15);
                                        let qsf = (wq & 0x80000000) != 0;
                                        let qm: u32 = ast::pick(q_creg, wq >> 16 & 31, wq >> 10 & 31);
                                        let keep_cc = ast::pick(is_csel_p, cc0, a::invert(cc0));
                                        let nzcv = nzcv_fail(eff_cc);
                                        let br_cc = if is_csel_p {
                                            ast::pick(hi_nz, eff_cc, a::invert(eff_cc))
                                        } else {
                                            ast::pick(hi_nz, a::invert(eff_cc), eff_cc)
                                        };
                                        let w_ccmp = a::ccmp(qsf, false, q_cimm, qn, qm, nzcv, keep_cc);
                                        let w_br = 0x54000000u32 | mh_w & 0x00FFFFE0u32 | br_cc;
                                        insts.index_mut(r0).fl |= MF_DEAD;
                                        insts[q] = decode_minst(w_ccmp, insts[q].src, false);
                                        insts.index_mut(p).fl |= MF_DEAD;
                                        insts[hi] = decode_minst(w_br, insts[hi].src, true);
                                        stats.flag_fuse += 1;
                                        changed = true;
                                        did_2b8 = true;
                                    }
                                }
                            }
                            if !did_2b8 && r_arm < 31 {
                                let nzcv: u32 = ast::pick(is_csel_p, 4u32, 0u32);
                                let w_ccmp = a::ccmp(psf, false, true, r_arm, 0, nzcv, eff_cc);
                                let br_cc: u32 = ast::pick(hi_nz, 1u32, 0u32);
                                let w_br = 0x54000000u32 | mh_w & 0x00FFFFE0u32 | br_cc;
                                insts[p] = decode_minst(w_ccmp, insts[p].src, false);
                                insts[hi] = decode_minst(w_br, insts[hi].src, true);
                                stats.flag_fuse += 1;
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        if hi < n && (flags[hi] & 1) == 0 && insts[hi].op == MO_BR && insts[hi].sub == 2 {
            let mh_w = insts[hi].w;
            let hi_sf = (mh_w & 0x80000000) != 0;
            let hi_nz = (mh_w & 0x01000000) != 0;
            let hi_rt = mh_w & 31;
            let tgt = branch_target(insts, flags, fix_tgt, hi);
            let live_after_hi = if tgt < n {
                l_in[z_iblk[tgt] as usize]
            } else {
                0xFFFFFFFFu64
            } | if hi + 1 < n {
                l_in[z_iblk[hi + 1] as usize]
            } else {
                0xFFFFFFFFu64
            };
            if hi_rt < 31 && (live_after_hi & gbit(hi_rt, false)) == 0 && tbz_fits(flags, fix_tgt, hi, n, mh_w) {
                let hbit = gbit(hi_rt, false);
                let mut wr_bt: u64 = 0;
                let mut p = hi;
                let mut psteps: u32 = 0;
                while p > lo && psteps < 5 {
                    p -= 1;
                    let mp = insts[p];
                    if (mp.fl & MF_DEAD) != 0 {
                        continue;
                    }
                    if (mp.fl & MF_PIN) != 0 {
                        break;
                    }
                    if (mp.wr & hbit) != 0 {
                        if mp.wr == hbit && mp.dst as u32 == hi_rt && mp.rn < 31 && (wr_bt & gbit(mp.rn, false)) == 0 {
                            let mut bit_ok = false;
                            let mut bit_pos: u32 = 0;
                            if mp.op == MO_BITF && mp.sub == 2 {
                                let psf = (mp.fl & MF_SF64) != 0;
                                let pimmr = mp.w >> 16 & 63;
                                let pimms = mp.w >> 10 & 63;
                                if pimmr == pimms && (psf || pimmr < 32) {
                                    bit_ok = true;
                                    bit_pos = pimmr;
                                }
                            } else if mp.op == MO_ALU_IMM && mp.sub == 2 && mp.sz == 0 {
                                let psf = (mp.fl & MF_SF64) != 0;
                                let (lok, mask) = a::logical_imm_value(mp.w >> 10 & 0x1FFF, psf);
                                if lok && mask != 0 && (mask & mask - 1) == 0 {
                                    let bp = mask.trailing_zeros() as u32;
                                    if hi_sf || bp < 32 {
                                        bit_ok = true;
                                        bit_pos = bp;
                                    }
                                }
                            }
                            if bit_ok {
                                let old_off = sext(mh_w >> 5 & 0x7FFFF, 19) * 4;
                                let nw = a::tbz(hi_nz, mp.rn, bit_pos, old_off);
                                insts.index_mut(p).fl |= MF_DEAD;
                                insts[hi] = decode_minst(nw, insts[hi].src, true);
                                stats.br_fuse += 1;
                                changed = true;
                            }
                        }
                        break;
                    }
                    if (mp.rd & hbit) != 0 {
                        break;
                    }
                    wr_bt |= mp.wr;
                    psteps += 1;
                }
            }
        }
    }

    if hi < n && (flags[hi] & 1) == 0 {
        let mut mh = insts[hi];
        if mh.op == MO_BR && mh.sub == 1 && (mh.sz == a::EQ as u8 || mh.sz == a::NE as u8) {
            if flags_dead_after_bcond(insts, flags, hi) {
                let nz = mh.sz == a::NE as u8;
                let bw = mh.w;
                let old_off = sext(bw >> 5 & 0x7FFFF, 19) * 4;
                let mut written_after: u64 = 0;
                let mut read_after: u64 = 0;
                let mut overwritten_after: u64 = 0;
                let mut steps: u32 = 0;
                let mut p = hi;
                while p > lo && steps < 5 {
                    p -= 1;
                    let mp = insts[p];
                    if (mp.fl & MF_DEAD) != 0 {
                        continue;
                    }
                    if (mp.fl & MF_PIN) != 0 {
                        break;
                    }
                    if (mp.fl & MF_RFLAGS) != 0 {
                        break;
                    }
                    if (mp.fl & MF_WFLAGS) != 0 {
                        let (cz_ok, cz_sf, cz_rn) = decode_cmp_zero(mp.w);
                        if cz_ok {
                            if (written_after & gbit(cz_rn, false)) == 0 {
                                let nw = a::cbz(cz_sf, nz, cz_rn, old_off);
                                insts.index_mut(p).fl |= MF_DEAD;
                                insts[hi] = decode_minst(nw, mh.src, true);
                                stats.br_fuse += 1;
                                changed = true;
                            }
                        } else if (mp.w & 0x7F800000) == 0x72000000 {
                            let rd = mp.w & 31;
                            let rn = mp.w >> 5 & 31;
                            let rd_dead = if rd == 31 {
                                true
                            } else {
                                let rdbit = gbit(rd, false);
                                (overwritten_after & rdbit) != 0 || (read_after & rdbit) == 0 && reg_dead_after_br(
                                    insts,
                                    flags,
                                    fix_tgt,
                                    hi,
                                    rdbit,
                                    dead_at_ret,
                                )
                            };
                            if rn < 31 && (written_after & gbit(rn, false)) == 0 && rd_dead {
                                let sf = (mp.w & 0x80000000) != 0;
                                let (lok, mask) = a::logical_imm_value(mp.w >> 10 & 0x1FFF, sf);
                                if lok && mask != 0 {
                                    if (mask & mask - 1) == 0 {
                                        let bit = mask.trailing_zeros() as u32;
                                        if tbz_fits(flags, fix_tgt, hi, n, bw) {
                                            let nw = a::tbz(nz, rn, bit, old_off);
                                            insts.index_mut(p).fl |= MF_DEAD;
                                            insts[hi] = decode_minst(nw, mh.src, true);
                                            stats.br_fuse += 1;
                                            changed = true;
                                        }
                                    } else {
                                        let mut zb: [u8; 32] = *zbits_in;
                                        for zi in lo..p {
                                            let mzi = insts[zi];
                                            if (mzi.fl & MF_DEAD) != 0 {
                                                continue;
                                            }
                                            let gwr = (mzi.wr & 0x7FFFFFFFu64) as u32;
                                            if gwr != 0 {
                                                let nz = inst_zbits(mzi, &zb);
                                                let mut gm = gwr;
                                                while gm != 0 {
                                                    let gr = gm.trailing_zeros() as u32;
                                                    gm &= gm - 1;
                                                    zb[gr as usize] = ast::pick(
                                                        (mzi.fl & MF_WB) != 0 && gr == mzi.rn as u32,
                                                        0u8,
                                                        nz,
                                                    );
                                                }
                                            }
                                        }
                                        let z_cfg = zb[rn as usize];
                                        let z_loc = reg_zbits_before(insts, flags, p, rn);
                                        let z = if z_cfg != 0 && (z_loc == 0 || z_cfg < z_loc) {
                                            z_cfg
                                        } else {
                                            z_loc
                                        };
                                        if mask_covers_zbits(z, mask) {
                                            let nw = a::cbz(sf, nz, rn, old_off);
                                            insts.index_mut(p).fl |= MF_DEAD;
                                            insts[hi] = decode_minst(nw, mh.src, true);
                                            stats.br_fuse += 1;
                                            changed = true;
                                        }
                                    }
                                }
                            }
                        }
                        break;
                    }
                    written_after |= mp.wr;
                    overwritten_after = (overwritten_after | mp.wr) & ~mp.rd;
                    read_after |= mp.rd;
                    steps += 1;
                }
            }
        } else if mh.op == MO_BR && mh.sub == 1 && (mh.sz == a::LT as u8 || mh.sz == a::GE as u8 || mh.sz == a::MI as u8 || mh.sz == a::PL as u8) {
            if flags_dead_after_bcond(insts, flags, hi) {
                let is_neg = mh.sz == a::LT as u8 || mh.sz == a::MI as u8;
                let bw = mh.w;
                let old_off = sext(bw >> 5 & 0x7FFFF, 19) * 4;
                let mut written_after: u64 = 0;
                let mut steps: u32 = 0;
                let mut p = hi;
                while p > lo && steps < 5 {
                    p -= 1;
                    let mp = insts[p];
                    if (mp.fl & MF_DEAD) != 0 {
                        continue;
                    }
                    if (mp.fl & (MF_PIN | MF_RFLAGS)) != 0 {
                        break;
                    }
                    if (mp.fl & MF_WFLAGS) != 0 {
                        let (cz_ok, cz_sf, cz_rn) = decode_cmp_zero(mp.w);
                        if cz_ok && (written_after & gbit(cz_rn, false)) == 0 && tbz_fits(flags, fix_tgt, hi, n, bw) {
                            let bit: u32 = ast::pick(cz_sf, 63u32, 31u32);
                            let nw = a::tbz(is_neg, cz_rn, bit, old_off);
                            insts.index_mut(p).fl |= MF_DEAD;
                            insts[hi] = decode_minst(nw, mh.src, true);
                            stats.br_fuse += 1;
                            changed = true;
                        }
                        break;
                    }
                    written_after |= mp.wr;
                    steps += 1;
                }
            }
        }
        mh = insts[hi];
        if mh.op == MO_BR && (mh.sub == 2 || mh.sub == 3 && mh.sz == 0) && mh.dst < 31 {
            let rt = mh.dst as u32;
            let rbit = gbit(rt, false);
            let nz = (mh.w & 0x01000000) != 0;
            let old_off = if mh.sub == 2 {
                sext(mh.w >> 5 & 0x7FFFF, 19) * 4
            } else {
                sext(mh.w >> 5 & 0x3FFF, 14) * 4
            };
            let mut fused = false;
            let mut rt_read_after = false;
            let mut steps: u32 = 0;
            let mut p = hi;
            while p > lo && steps < 8 {
                p -= 1;
                let mp = insts[p];
                if (mp.fl & MF_DEAD) != 0 {
                    continue;
                }
                if (mp.fl & (MF_PIN | MF_WFLAGS)) != 0 {
                    break;
                }
                if (mp.wr & rbit) != 0 {
                    if mp.op == MO_CSEL && (mp.w & 0x7FFF0FE0) == 0x1A9F07E0 && (mp.w & 31) == rt {
                        let cc = a::invert(mp.w >> 12 & 15);
                        let new_cc = ast::pick(nz, cc, a::invert(cc));
                        insts[hi] = decode_minst(a::bcond(new_cc, old_off), mh.src, true);
                        if !rt_read_after && ((live_after_br & rbit) == 0 || reg_dead_after_br(
                            insts,
                            flags,
                            fix_tgt,
                            hi,
                            rbit,
                            dead_at_ret,
                        )) {
                            insts.index_mut(p).fl |= MF_DEAD;
                            stats.dead_write += 1;
                        }
                        stats.br_fuse += 1;
                        changed = true;
                        fused = true;
                    }
                    break;
                }
                rt_read_after = rt_read_after || (mp.rd & rbit) != 0;
                steps += 1;
            }
            if !fused && mh.sub == 2 {
                let sf = (mh.fl & MF_SF64) != 0;
                let mut written_after: u64 = 0;
                let mut rt_read = false;
                let mut qsteps: u32 = 0;
                let mut q = hi;
                while q > lo && qsteps < 5 {
                    q -= 1;
                    let mq = insts[q];
                    if (mq.fl & MF_DEAD) != 0 {
                        continue;
                    }
                    if (mq.fl & MF_PIN) != 0 {
                        break;
                    }
                    if (mq.wr & rbit) != 0 {
                        if (mq.w & 0x7F800000) == 0x12000000 && (mq.w & 31) == rt {
                            let rn = mq.w >> 5 & 31;
                            let w_sf = (mq.w & 0x80000000) != 0;
                            if rn < 31 && (written_after & gbit(rn, false)) == 0 && !rt_read && (live_after_br & rbit) == 0 {
                                let (lok, mask) = a::logical_imm_value(mq.w >> 10 & 0x1FFF, w_sf);
                                if lok && mask != 0 {
                                    if (mask & mask - 1) == 0 {
                                        let bit = mask.trailing_zeros() as u32;
                                        if (!w_sf || sf || bit < 32) && tbz_fits(flags, fix_tgt, hi, n, mh.w) {
                                            insts.index_mut(q).fl |= MF_DEAD;
                                            insts[hi] = decode_minst(a::tbz(nz, rn, bit, old_off), mh.src, true);
                                            stats.br_fuse += 1;
                                            changed = true;
                                            fused = true;
                                        }
                                    } else if !w_sf || sf {
                                        let z = reg_zbits_before(insts, flags, q, rn);
                                        if mask_covers_zbits(z, mask) {
                                            insts.index_mut(q).fl |= MF_DEAD;
                                            insts[hi] = decode_minst(a::cbz(w_sf, nz, rn, old_off), mh.src, true);
                                            stats.br_fuse += 1;
                                            changed = true;
                                            fused = true;
                                        }
                                    }
                                }
                            }
                        }
                        break;
                    }
                    written_after |= mq.wr;
                    rt_read = rt_read || (mq.rd & rbit) != 0;
                    qsteps += 1;
                }
            }
            if !fused && mh.sub == 3 && mh.sz == 0 {
                let mut written_after: u64 = 0;
                let mut rt_read = false;
                let mut qsteps: u32 = 0;
                let mut q = hi;
                while q > lo && qsteps < 5 {
                    q -= 1;
                    let mq = insts[q];
                    if (mq.fl & MF_DEAD) != 0 {
                        continue;
                    }
                    if (mq.fl & MF_PIN) != 0 {
                        break;
                    }
                    if (mq.wr & rbit) != 0 {
                        if (mq.w & 0x7F800000) == 0x52000000 && (mq.w & 31) == rt {
                            let rn = mq.w >> 5 & 31;
                            let w_sf = (mq.w & 0x80000000) != 0;
                            let (lok, mask) = a::logical_imm_value(mq.w >> 10 & 0x1FFF, w_sf);
                            if lok && mask == 1 && rn < 31 && (written_after & gbit(rn, false)) == 0 && !rt_read && reg_dead_after_br(
                                insts,
                                flags,
                                fix_tgt,
                                hi,
                                rbit,
                                dead_at_ret,
                            ) {
                                insts.index_mut(q).fl |= MF_DEAD;
                                insts[hi] = decode_minst(a::tbz(!nz, rn, 0, old_off), mh.src, true);
                                stats.br_fuse += 1;
                                changed = true;
                                fused = true;
                            }
                        }
                        break;
                    }
                    written_after |= mq.wr;
                    rt_read = rt_read || (mq.rd & rbit) != 0;
                    qsteps += 1;
                }
            }
            if !fused && mh.sub == 2 && flags_dead_after_bcond(insts, flags, hi) {
                let sf_br = (mh.fl & MF_SF64) != 0;
                let mut rt_read = false;
                let mut qsteps: u32 = 0;
                let mut q = hi;
                while q > lo && qsteps < 6 {
                    q -= 1;
                    let mq = insts[q];
                    if (mq.fl & MF_DEAD) != 0 {
                        continue;
                    }
                    if (mq.fl & (MF_PIN | MF_WFLAGS | MF_RFLAGS)) != 0 {
                        break;
                    }
                    if (mq.wr & rbit) != 0 {
                        let is_orr = (mq.w & 0x7FE0FC00) == 0x2A000000;
                        let is_and = (mq.w & 0x7FE0FC00) == 0x0A000000;
                        let w_sf = (mq.w & 0x80000000) != 0;
                        if (is_orr || is_and) && (mq.w & 31) == rt && (!w_sf || sf_br) && !rt_read {
                            let rn = mq.w >> 5 & 31;
                            let rm = mq.w >> 16 & 31;
                            if rn < 31 && rm < 31 && rn != rm && ((live_after_br & rbit) == 0 || reg_dead_after_br(
                                insts,
                                flags,
                                fix_tgt,
                                hi,
                                rbit,
                                dead_at_ret,
                            )) {
                                let mut p = q;
                                let mut psteps: u32 = 0;
                                let mut read_between: u64 = 0;
                                let mut wr_between: u64 = 0;
                                while p > lo && psteps < 6 {
                                    p -= 1;
                                    let mp = insts[p];
                                    if (mp.fl & MF_DEAD) != 0 {
                                        continue;
                                    }
                                    if (mp.fl & (MF_PIN | MF_WFLAGS)) != 0 {
                                        break;
                                    }
                                    if mp.op == MO_CSEL && (mp.w & 0x7FFF0FE0) == 0x1A9F07E0 {
                                        let r_t = mp.w & 31;
                                        let tbit = gbit(r_t, false);
                                        if (r_t == rn || r_t == rm) && (wr_between & tbit) == 0 && (read_between & tbit) == 0 {
                                            let r_a = ast::pick(r_t == rn, rm, rn);
                                            let mut t_used_after = false;
                                            let mut t_overwritten = false;
                                            for k in q + 1..hi {
                                                let mk = insts[k];
                                                if (mk.fl & MF_DEAD) != 0 {
                                                    continue;
                                                }
                                                if (mk.rd & tbit) != 0 {
                                                    t_used_after = true;
                                                    break;
                                                }
                                                if (mk.wr & tbit) != 0 {
                                                    t_overwritten = true;
                                                    break;
                                                }
                                            }
                                            let t_dead = r_t == rt || !t_used_after && (t_overwritten || (live_after_br & tbit) == 0 || reg_dead_after_br(
                                                insts,
                                                flags,
                                                fix_tgt,
                                                hi,
                                                tbit,
                                                dead_at_ret,
                                            ));
                                            if t_dead && (is_orr || reg_bool_before(insts, flags, q, r_a)) {
                                                let cc = a::invert(mp.w >> 12 & 15);
                                                let cw = if is_orr {
                                                    a::ccmp(w_sf, false, true, r_a, 0, 0, a::invert(cc))
                                                } else {
                                                    a::ccmp(w_sf, false, true, r_a, 0, 4, cc)
                                                };
                                                insts.index_mut(p).fl |= MF_DEAD;
                                                insts[q] = decode_minst(cw, mq.src, false);
                                                insts[hi] = decode_minst(
                                                    a::bcond(ast::pick(nz, a::NE, a::EQ), old_off),
                                                    mh.src,
                                                    true,
                                                );
                                                stats.dead_write += 1;
                                                stats.br_fuse += 1;
                                                changed = true;
                                                fused = true;
                                                break;
                                            }
                                        }
                                    }
                                    read_between |= mp.rd;
                                    wr_between |= mp.wr;
                                    psteps += 1;
                                }
                            }
                        }
                        break;
                    }
                    rt_read = rt_read || (mq.rd & rbit) != 0;
                    qsteps += 1;
                }
            }
            if !fused && mh.sub == 2 && flags_dead_from(insts, flags, hi + 1, true) {
                let sf = (mh.fl & MF_SF64) != 0;
                let tgt = branch_target(insts, flags, fix_tgt, hi);
                let tgt_dead = (flags[hi] & 4) != 0 || tgt < n && flags_dead_from(insts, flags, tgt, false);
                let mut q = hi;
                let mut qsteps: u32 = 0;
                while q > lo && qsteps < 5 {
                    q -= 1;
                    let mq = insts[q];
                    if (mq.fl & MF_DEAD) != 0 {
                        continue;
                    }
                    if (mq.fl & (MF_PIN | MF_RFLAGS)) != 0 {
                        break;
                    }
                    if (mq.wr & rbit) != 0 {
                        if tgt_dead || tgt == q {
                            let (uok, nw) = try_upgrade_flag_producer(mq.w, rt, sf, 1u32 << a::EQ);
                            if uok {
                                if nw != mq.w {
                                    insts[q] = decode_minst(nw, mq.src, false);
                                }
                                let bnw = a::bcond(ast::pick(nz, a::NE, a::EQ), old_off);
                                insts[hi] = decode_minst(bnw, mh.src, true);
                                stats.br_fuse += 1;
                                changed = true;
                            }
                        }
                        break;
                    }
                    if (mq.fl & MF_WFLAGS) != 0 {
                        break;
                    }
                    qsteps += 1;
                }
            }
        }
    }

    return changed;
}
const fn extend_live_cross(
    l_in: &mut Vector<u64>,
    l_out: &mut Vector<u64>,
    z_in: &mut Vector<u8>,
    z_iblk: []u32,
    hi: usize,
    j: usize,
    rbit: u64,
) {
    if rbit == 0 || j < hi {
        return;
    }
    let b0 = z_iblk[hi] as usize;
    let b1 = z_iblk[j] as usize;
    let gp_m = (rbit & 0x7FFFFFFFu64) as u32;
    for bk in b0..b1 {
        l_out[bk] |= rbit;
        l_in[bk + 1] |= rbit;
        if gp_m != 0 {
            let base = bk + 1 << 5;
            if base + 32 <= z_in.len() {
                let mut m = gp_m;
                while m != 0 {
                    let r = m.trailing_zeros();
                    m &= m - 1;
                    z_in[base + r] = 0;
                }
            }
        }
    }
}

// Run intra-segment memory optimizations on straight-line range `[lo, hi)`:
// store-to-load forwarding (rewriting redundant loads into `mov`/`fmov`),
// load CSE (reusing an already-loaded register across non-aliasing ops), and
// dead-store elimination for overwritten stack slots. Returns `(changed, live_in)`.
pub(module) fn pass3_segment(
    insts: &mut Vector<MInst>,
    flags: []u8,
    l_in: &mut Vector<u64>,
    l_out: &mut Vector<u64>,
    z_in: &mut Vector<u8>,
    z_iblk: []u32,
    lo: usize,
    hi: usize,
    live_at_hi: u64,
    stats: &mut MirStats,
) (bool, u64) {
    let mut changed = false;
    let mut extra_live: u64 = 0;
    let n = insts.len();

    // Phase 1: store-to-load forwarding within `[lo, hi)`.
    let mut i = lo;
    while i < hi {
        let mi = insts[i];
        if (mi.fl & (MF_PIN | MF_DEAD | MF_WB | MF_STORE)) != MF_STORE {
            i += 1;
            continue;
        }
        let mut is_pair = false;
        let mut m1: u32 = 0;
        let mut rn1: u32 = 0;
        let mut off1: i32 = 0;
        let mut r1a: u32 = 0;
        let mut r1b: u32 = 0;
        let (sok, sm, sload, srt, srn, soff) = decode_single_ldst(mi.w);
        if sok && !sload {
            m1 = sm;
            rn1 = srn;
            off1 = soff;
            r1a = srt;
        } else {
            let (pok, pm, pload, prt1, prt2, prn, poff) = decode_pair_ldst(mi.w);
            if pok && !pload {
                is_pair = true;
                m1 = pm;
                rn1 = prn;
                off1 = poff;
                r1a = prt1;
                r1b = prt2;
            } else {
                i += 1;
                continue;
            }
        }
        let fp = m1 >= a::M_VB;
        let sz1 = 1i32 << a::msize(m1) as i32;
        let bbit = gbit(rn1, true);
        let ra_bit = if fp {
            vbit(r1a)
        } else {
            gbit(r1a, false)
        };
        let rb_bit = if fp {
            vbit(r1b)
        } else {
            gbit(r1b, false)
        };
        let mut alive_a = true;
        let mut alive_b = is_pair;
        let lim = (i + 25).min(n);
        for j in i + 1..lim {
            if !alive_a && !alive_b {
                break;
            }
            if (flags[j] & 1) != 0 {
                break;
            }
            let mj = insts[j];
            if (mj.fl & MF_DEAD) != 0 {
                continue;
            }
            if mj.op == MO_BR && (mj.sub == 1 || mj.sub == 2 || mj.sub == 3) {
                continue;
            }
            if (mj.fl & MF_PIN) != 0 && mj.op != MO_ADR {
                break;
            }
            if (mj.fl & (MF_LOAD | MF_WB)) == MF_LOAD {
                let (ok2, m2, load2, r2, rn2, off2) = decode_single_ldst(mj.w);
                if ok2 && load2 && rn2 == rn1 && (m2 == m1 || m1 == a::M_X && (m2 == a::M_VD || m2 == a::M_VS) || m1 == a::M_W && m2 == a::M_VS || m1 == a::M_VD && m2 == a::M_X || m1 == a::M_VS && m2 == a::M_W) {
                    let mut hit = false;
                    let mut src_r: u32 = 0;
                    let mut xbank_zero_vs = false;
                    if m2 == m1 || m1 == a::M_X && m2 == a::M_VD || m1 == a::M_W && m2 == a::M_VS || m1 == a::M_VD && m2 == a::M_X || m1 == a::M_VS && m2 == a::M_W {
                        if alive_a && off2 == off1 {
                            hit = true;
                            src_r = r1a;
                        } else if alive_b && off2 == off1 + sz1 {
                            hit = true;
                            src_r = r1b;
                        }
                    } else if m1 == a::M_X && m2 == a::M_VS {
                        if alive_a && r1a == 31 && (off2 == off1 || off2 == off1 + 4) {
                            hit = true;
                            src_r = 31;
                            xbank_zero_vs = true;
                        } else if alive_b && r1b == 31 && (off2 == off1 + 8 || off2 == off1 + 12) {
                            hit = true;
                            src_r = 31;
                            xbank_zero_vs = true;
                        }
                    }
                    if hit {
                        let fw = if m2 == m1 {
                            fwd_store_word(m1, src_r, r2)
                        } else if xbank_zero_vs {
                            a::fmov_gv(false, true, r2, a::ZR)
                        } else if m1 == a::M_X && m2 == a::M_VD {
                            a::fmov_gv(true, true, r2, src_r)
                        } else if m1 == a::M_W && m2 == a::M_VS {
                            a::fmov_gv(false, true, r2, src_r)
                        } else if m1 == a::M_VD && m2 == a::M_X && r2 < 31 {
                            a::fmov_gv(true, false, r2, src_r)
                        } else if m1 == a::M_VS && m2 == a::M_W && r2 < 31 {
                            a::fmov_gv(false, false, r2, src_r)
                        } else {
                            0xFFFFFFFFu32
                        };
                        let src_bit = if fp {
                            vbit(src_r)
                        } else if src_r < 31 {
                            gbit(src_r, false)
                        } else {
                            0u64
                        };
                        if fw == 0 {
                            insts.index_mut(j).fl |= MF_DEAD;
                            if j >= hi && src_bit != 0 {
                                extra_live |= src_bit;
                                extend_live_cross(l_in, l_out, z_in, z_iblk, hi, j, src_bit);
                            }
                            stats.st_ld_fwd += 1;
                            changed = true;
                            continue;
                        } else if fw != 0xFFFFFFFF {
                            insts[j] = decode_minst(fw, mj.src, false);
                            if j >= hi && src_bit != 0 {
                                extra_live |= src_bit;
                                extend_live_cross(l_in, l_out, z_in, z_iblk, hi, j, src_bit);
                            }
                            stats.st_ld_fwd += 1;
                            changed = true;
                            let nw_wr = insts[j].wr;
                            if (nw_wr & bbit) != 0 {
                                break;
                            }
                            if (nw_wr & ra_bit) != 0 {
                                alive_a = false;
                            }
                            if (nw_wr & rb_bit) != 0 {
                                alive_b = false;
                            }
                            continue;
                        }
                    }
                } else if is_pair && alive_a && alive_b {
                    let (pok2, pm2, pload2, d1, d2, rn2, off2) = decode_pair_ldst(mj.w);
                    if pok2 && pload2 && pm2 == m1 && rn2 == rn1 && off2 == off1 {
                        let fw1 = fwd_store_word(m1, r1a, d1);
                        let fw2 = fwd_store_word(m1, r1b, d2);
                        let pair_bits = if fp {
                            vbit(r1a)
                        } else if r1a < 31 {
                            gbit(r1a, false)
                        } else {
                            0u64
                        } | if fp {
                            vbit(r1b)
                        } else if r1b < 31 {
                            gbit(r1b, false)
                        } else {
                            0u64
                        };
                        if fw1 == 0 && fw2 == 0 {
                            insts.index_mut(j).fl |= MF_DEAD;
                            if j >= hi && pair_bits != 0 {
                                extra_live |= pair_bits;
                                extend_live_cross(l_in, l_out, z_in, z_iblk, hi, j, pair_bits);
                            }
                            stats.st_ld_fwd += 1;
                            changed = true;
                            continue;
                        } else if fw1 == 0 && fw2 != 0xFFFFFFFF || fw2 == 0 && fw1 != 0xFFFFFFFF {
                            let fw = ast::pick(fw1 == 0, fw2, fw1);
                            insts[j] = decode_minst(fw, mj.src, false);
                            if j >= hi && pair_bits != 0 {
                                extra_live |= pair_bits;
                                extend_live_cross(l_in, l_out, z_in, z_iblk, hi, j, pair_bits);
                            }
                            stats.st_ld_fwd += 1;
                            changed = true;
                            let nw_wr = insts[j].wr;
                            if (nw_wr & bbit) != 0 {
                                break;
                            }
                            if (nw_wr & ra_bit) != 0 {
                                alive_a = false;
                            }
                            if (nw_wr & rb_bit) != 0 {
                                alive_b = false;
                            }
                            continue;
                        } else if j < hi {
                            let d1_bit = ast::pick(fp, vbit(d1), gbit(d1, false));
                            let d2_bit = ast::pick(fp, vbit(d2), gbit(d2, false));
                            let src_bits = ra_bit | rb_bit;
                            let dst_bits = d1_bit | d2_bit;
                            let mut nk = j + 1;
                            let mut steps: u32 = 0;
                            while nk < hi && steps < 16 {
                                let mk = insts[nk];
                                if (mk.fl & MF_DEAD) != 0 {
                                    nk += 1;
                                    continue;
                                }
                                if (mk.fl & (MF_PIN | MF_WB | MF_VOL | MF_STORE)) == MF_STORE {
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
                                steps += 1;
                                nk += 1;
                            }
                            if (insts[j].fl & MF_DEAD) != 0 {
                                continue;
                            }
                        }
                    }
                }
            }
            if (mj.wr & bbit) != 0 {
                break;
            }
            if (mj.wr & ra_bit) != 0 {
                alive_a = false;
            }
            if (mj.wr & rb_bit) != 0 {
                alive_b = false;
            }
            if is_redundant_same_store(mj, is_pair, m1, rn1, off1, sz1, r1a, r1b, alive_a, alive_b) {
                insts.index_mut(j).fl |= MF_DEAD;
                stats.dead_store += 1;
                changed = true;
                continue;
            }
            if (mj.fl & MF_STORE) != 0 {
                if alive_a && !span_disjoint(rn1, off1, sz1, mj.w) {
                    alive_a = false;
                }
                if alive_b && !span_disjoint(rn1, off1 + sz1, sz1, mj.w) {
                    alive_b = false;
                }
            }
        }
        i += 1;
    }

    // Phase 2: redundant load CSE within `[lo, hi)`.
    i = lo;
    while i < hi {
        let mi = insts[i];
        if (mi.fl & (MF_PIN | MF_DEAD | MF_WB | MF_LOAD)) != MF_LOAD {
            i += 1;
            continue;
        }
        let mut is_pair = false;
        let mut m1: u32 = 0;
        let mut rn1: u32 = 0;
        let mut off1: i32 = 0;
        let mut r1a: u32 = 0;
        let mut r1b: u32 = 0;
        let (sok, sm, sload, srt, srn, soff) = decode_single_ldst(mi.w);
        if sok && sload {
            m1 = sm;
            rn1 = srn;
            off1 = soff;
            r1a = srt;
        } else {
            let (pok, pm, pload, prt1, prt2, prn, poff) = decode_pair_ldst(mi.w);
            if pok && pload {
                is_pair = true;
                m1 = pm;
                rn1 = prn;
                off1 = poff;
                r1a = prt1;
                r1b = prt2;
            } else {
                i += 1;
                continue;
            }
        }
        let fp = m1 >= a::M_VB;
        let bbit = gbit(rn1, true);
        if (mi.wr & bbit) != 0 {
            i += 1;
            continue;
        }
        let sz1 = 1i32 << a::msize(m1) as i32;
        let ra_bit = if fp {
            vbit(r1a)
        } else {
            gbit(r1a, false)
        };
        let rb_bit = if fp {
            vbit(r1b)
        } else {
            gbit(r1b, false)
        };
        let mut alive_a = fp || r1a < 31;
        let mut alive_b = is_pair && (fp || r1b < 31);
        let lim = (i + 25).min(n);
        for j in i + 1..lim {
            if !alive_a && !alive_b {
                break;
            }
            if (flags[j] & 1) != 0 {
                break;
            }
            let mj = insts[j];
            if (mj.fl & MF_DEAD) != 0 {
                continue;
            }
            if mj.op == MO_BR && (mj.sub == 1 || mj.sub == 2 || mj.sub == 3) {
                continue;
            }
            if (mj.fl & MF_PIN) != 0 && mj.op != MO_ADR {
                break;
            }
            if (mj.fl & (MF_LOAD | MF_WB)) == MF_LOAD {
                let (ok2, m2, load2, r2, rn2, off2) = decode_single_ldst(mj.w);
                if ok2 && load2 && m2 == m1 && rn2 == rn1 {
                    let mut hit = false;
                    let mut src_r: u32 = 0;
                    if alive_a && off2 == off1 {
                        hit = true;
                        src_r = r1a;
                    } else if alive_b && off2 == off1 + sz1 {
                        hit = true;
                        src_r = r1b;
                    }
                    if hit {
                        let fw = cse_load_word(m1, src_r, r2);
                        let src_bit = if fp {
                            vbit(src_r)
                        } else if src_r < 31 {
                            gbit(src_r, false)
                        } else {
                            0u64
                        };
                        if fw == 0 {
                            insts.index_mut(j).fl |= MF_DEAD;
                            if j >= hi && src_bit != 0 {
                                extra_live |= src_bit;
                                extend_live_cross(l_in, l_out, z_in, z_iblk, hi, j, src_bit);
                            }
                            stats.ld_cse += 1;
                            changed = true;
                            continue;
                        } else if fw != 0xFFFFFFFF {
                            insts[j] = decode_minst(fw, mj.src, false);
                            if j >= hi && src_bit != 0 {
                                extra_live |= src_bit;
                                extend_live_cross(l_in, l_out, z_in, z_iblk, hi, j, src_bit);
                            }
                            stats.ld_cse += 1;
                            changed = true;
                            let nw_wr = insts[j].wr;
                            if (nw_wr & bbit) != 0 {
                                break;
                            }
                            if (nw_wr & ra_bit) != 0 {
                                alive_a = false;
                            }
                            if (nw_wr & rb_bit) != 0 {
                                alive_b = false;
                            }
                            continue;
                        }
                    }
                } else if is_pair && alive_a && alive_b {
                    let (pok2, pm2, pload2, d1, d2, rn2, off2) = decode_pair_ldst(mj.w);
                    if pok2 && pload2 && pm2 == m1 && rn2 == rn1 && off2 == off1 {
                        let fw1 = cse_load_word(m1, r1a, d1);
                        let fw2 = cse_load_word(m1, r1b, d2);
                        let pair_bits = if fp {
                            vbit(r1a)
                        } else if r1a < 31 {
                            gbit(r1a, false)
                        } else {
                            0u64
                        } | if fp {
                            vbit(r1b)
                        } else if r1b < 31 {
                            gbit(r1b, false)
                        } else {
                            0u64
                        };
                        if fw1 == 0 && fw2 == 0 {
                            insts.index_mut(j).fl |= MF_DEAD;
                            if j >= hi && pair_bits != 0 {
                                extra_live |= pair_bits;
                                extend_live_cross(l_in, l_out, z_in, z_iblk, hi, j, pair_bits);
                            }
                            stats.ld_cse += 1;
                            changed = true;
                            continue;
                        } else if fw1 == 0 && fw2 != 0xFFFFFFFF || fw2 == 0 && fw1 != 0xFFFFFFFF {
                            let fw = ast::pick(fw1 == 0, fw2, fw1);
                            insts[j] = decode_minst(fw, mj.src, false);
                            if j >= hi && pair_bits != 0 {
                                extra_live |= pair_bits;
                                extend_live_cross(l_in, l_out, z_in, z_iblk, hi, j, pair_bits);
                            }
                            stats.ld_cse += 1;
                            changed = true;
                            let nw_wr = insts[j].wr;
                            if (nw_wr & bbit) != 0 {
                                break;
                            }
                            if (nw_wr & ra_bit) != 0 {
                                alive_a = false;
                            }
                            if (nw_wr & rb_bit) != 0 {
                                alive_b = false;
                            }
                            continue;
                        }
                    }
                }
            }
            if (mj.wr & bbit) != 0 {
                break;
            }
            if (mj.wr & ra_bit) != 0 {
                alive_a = false;
            }
            if (mj.wr & rb_bit) != 0 {
                alive_b = false;
            }
            if is_redundant_same_store(mj, is_pair, m1, rn1, off1, sz1, r1a, r1b, alive_a, alive_b) {
                insts.index_mut(j).fl |= MF_DEAD;
                stats.dead_store += 1;
                changed = true;
                continue;
            }
            if (mj.fl & MF_STORE) != 0 {
                if alive_a && !span_disjoint(rn1, off1, sz1, mj.w) {
                    alive_a = false;
                }
                if alive_b && !span_disjoint(rn1, off1 + sz1, sz1, mj.w) {
                    alive_b = false;
                }
            }
        }
        i += 1;
    }

    // Phase 3: dead-store elimination when a later store overwrites the exact same address.
    i = lo;
    while i < hi {
        let mi = insts[i];
        if (mi.fl & (MF_PIN | MF_DEAD | MF_WB | MF_STORE)) != MF_STORE {
            i += 1;
            continue;
        }
        let (sok, sm, sload, _, rn1, off1) = decode_single_ldst(mi.w);
        if !sok || sload {
            i += 1;
            continue;
        }
        let is_stack = rn1 == a::SP || rn1 == a::FP;
        let sz1 = 1i32 << a::msize(sm) as i32;
        let bbit = gbit(rn1, true);
        let lim = (i + 25).min(hi);
        for j in i + 1..lim {
            let mj = insts[j];
            if (mj.fl & MF_DEAD) != 0 {
                continue;
            }
            if (mj.fl & MF_PIN) != 0 {
                break;
            }
            if (mj.fl & (MF_STORE | MF_WB)) == MF_STORE {
                let (ob, rnb, offb, szb) = decode_mem_span(mj.w);
                if ob && rnb == rn1 && offb <= off1 && offb + szb >= off1 + sz1 {
                    insts.index_mut(i).fl |= MF_DEAD;
                    stats.dead_store += 1;
                    changed = true;
                    break;
                }
            }
            if (mj.wr & bbit) != 0 {
                break;
            }
            if (mj.fl & MF_LOAD) != 0 && !span_disjoint(rn1, off1, sz1, mj.w) {
                break;
            }
            if !is_stack && (mj.fl & (MF_LOAD | MF_STORE)) != 0 {
                let (ob, rnb, _, _) = decode_mem_span(mj.w);
                if !ob || rnb != a::SP && rnb != a::FP {
                    break;
                }
            }
        }
        i += 1;
    }

    return (changed, extra_live);
}

// Forward copy, zero-extension, and small-constant propagation across fall-through
// basic-block boundaries (resetting state at multi-predecessor merge points or
// pinned barriers) to eliminate redundant `mov`/`uxtw`/`movz` sequences early.
pub(module) fn pass0_fallthrough_copy_prop(buf: &mut MirBuf, flags: []u8) bool {
    let n = buf.insts.len();
    let mut changed = false;
    let mut copy_of: [u8; 32] = [NO_REG; 32];
    let mut copy32: [u8; 32] = [NO_REG; 32];
    let mut copy_roots: u32 = 0;
    let mut copy32_srcs: u32 = 0;
    let mut zbits: [u8; 32] = [0; 32];
    let mut zero_mask: u32 = 0;
    let mut k_mask: u32 = 0;
    let mut k_val: [u64; 32] = [0; 32];
    let mut sp_mask: u32 = 0;
    let mut sp_off: [i32; 32] = [0; 32];
    for i in 0..n {
        if (flags[i] & 1) != 0 {
            copy_of = [NO_REG; 32];
            copy32 = [NO_REG; 32];
            copy_roots = 0;
            copy32_srcs = 0;
            zero_mask = 0;
            k_mask = 0;
            sp_mask = 0;
            let base = buf.z_iblk[i] as usize * 32;
            for r in 0..31usize {
                zbits[r] = buf.z_in[base + r];
            }
            zbits[31] = 0;
        }
        let mut mi = buf.insts[i];
        if (mi.fl & MF_DEAD) != 0 {
            continue;
        }
        if (mi.fl & MF_PIN) != 0 {
            if mi.op == MO_BR && (mi.sub == 2 || mi.sub == 3) && mi.dst < 31 {
                let rt = mi.dst as u32;
                let only32 = (mi.fl & MF_SF64) == 0;
                let nr = sub_reg(&copy_of, &copy32, rt, only32);
                if nr != rt {
                    let nw = mi.w & ~0x1Fu32 | nr;
                    buf.insts[i] = decode_minst(nw, mi.src, true);
                    buf.stats.copy_prop += 1;
                    changed = true;
                }
                continue;
            }
            if mi.op == MO_BR && mi.sub == 1 {
                continue;
            }
            if (mi.fl & MF_CALL) != 0 && (flags[i] & 32) == 0 {
                let raw_clob = if i < buf.call_clob.len() {
                    buf.call_clob[i] as u32
                } else {
                    0u32
                };
                let mut cm = ast::pick(raw_clob != 0, raw_clob | 0x40030000u32, 0x4007FFFFu32);
                zero_mask &= ~cm;
                k_mask &= ~cm;
                sp_mask &= ~cm;
                while cm != 0 {
                    let r = cm.trailing_zeros() as u32;
                    cm &= cm - 1;
                    copy_of[r as usize] = NO_REG;
                    if (copy_roots & 1u32 << r) != 0 {
                        kill_copy_reg(&mut copy_of, &mut copy_roots, r);
                    }
                    copy32[r as usize] = NO_REG;
                    if (copy32_srcs & 1u32 << r) != 0 {
                        kill_copy32_reg(&mut copy32, &mut copy32_srcs, r);
                    }
                }
                zbits_step(mi, &mut zbits);
                continue;
            }
            copy_of = [NO_REG; 32];
            copy32 = [NO_REG; 32];
            copy_roots = 0;
            copy32_srcs = 0;
            zero_mask = 0;
            k_mask = 0;
            sp_mask = 0;
            zbits_step(mi, &mut zbits);
            continue;
        }
        let (ck0, cv0, csh0) = decode_mov_const(mi);
        if ck0 == 1 {
            let rd = mi.dst as u32;
            if (k_mask & 1u32 << rd) != 0 && k_val[rd as usize] == cv0 {
                buf.insts.index_mut(i).fl |= MF_DEAD;
                buf.stats.mov_elim += 1;
                changed = true;
                continue;
            }
        } else if ck0 == 2 {
            let rd = mi.dst as u32;
            if (k_mask & 1u32 << rd) != 0 {
                let mut nv = k_val[rd as usize] & ~(0xFFFFu64 << csh0 as u64) | cv0 << csh0 as u64;
                if (mi.fl & MF_SF64) == 0 {
                    nv &= 0xFFFFFFFFu64;
                }
                if nv == k_val[rd as usize] {
                    buf.insts.index_mut(i).fl |= MF_DEAD;
                    buf.stats.mov_elim += 1;
                    changed = true;
                    continue;
                }
            }
        } else if mi.op == MO_ALU_IMM && mi.sub == 0 && (mi.fl & (MF_PIN | MF_SF64 | MF_WFLAGS)) == MF_SF64 && mi.dst < 31 {
            let rd = mi.dst as u32;
            let mut has_sp = false;
            let mut tgt_off: i32 = 0;
            if mi.rn == 31 {
                has_sp = true;
                tgt_off = mi.imm;
            } else if mi.rn < 31 && (sp_mask & 1u32 << mi.rn as u32) != 0 {
                has_sp = true;
                tgt_off = sp_off[mi.rn as usize].wrapping_add(mi.imm);
            }
            if has_sp && (sp_mask & 1u32 << rd) != 0 && sp_off[rd as usize] == tgt_off {
                buf.insts.index_mut(i).fl |= MF_DEAD;
                buf.stats.mov_elim += 1;
                changed = true;
                continue;
            }
        }
        let (fwd, fw) = forward_operands(mi, &copy_of, &copy32, zero_mask);
        if fwd {
            mi = decode_minst(fw, mi.src, false);
            buf.insts[i] = mi;
            buf.stats.copy_prop += 1;
            changed = true;
        }
        if (mi.wr & SP_BIT) != 0 {
            sp_mask = 0;
        }
        let gp_wr = (mi.wr & 0x7FFFFFFFu64) as u32;
        if gp_wr != 0 {
            let is_mov_gp = mi.op == MO_MOV && (mi.fl & MF_FP) == 0 && mi.dst < 31;
            if is_mov_gp {
                let rd = mi.dst as u32;
                let src_r = if (mi.w & 0x7FE0FFE0) == 0x2A0003E0 {
                    mi.w >> 16 & 31
                } else {
                    mi.w >> 5 & 31
                };
                let sf = (mi.fl & MF_SF64) != 0;
                let src_z = ast::pick(src_r < 31, zbits[src_r as usize], 1u8);
                let src_is_zero = src_r == 31 || src_r < 31 && (zero_mask & 1u32 << src_r) != 0;
                let src_k = src_r < 31 && (k_mask & 1u32 << src_r) != 0;
                let src_kv = ast::pick(src_k, k_val[src_r as usize], 0u64);
                let src_sp = sf && src_r < 31 && (sp_mask & 1u32 << src_r) != 0;
                let src_spo = ast::pick(src_sp, sp_off[src_r as usize], 0i32);
                copy_of[rd as usize] = NO_REG;
                if (copy_roots & 1u32 << rd) != 0 {
                    kill_copy_reg(&mut copy_of, &mut copy_roots, rd);
                }
                copy32[rd as usize] = NO_REG;
                if (copy32_srcs & 1u32 << rd) != 0 {
                    kill_copy32_reg(&mut copy32, &mut copy32_srcs, rd);
                }
                if src_r < 31 && src_r != rd {
                    if sf || src_z != 0 && src_z <= 32 {
                        let rt = root_of(&copy_of, src_r);
                        if rt != rd {
                            copy_of[rd as usize] = rt as u8;
                            copy_roots |= 1u32 << rt;
                        }
                    } else {
                        copy32[rd as usize] = src_r as u8;
                        copy32_srcs |= 1u32 << src_r;
                    }
                }
                zbits[rd as usize] = ast::pick(sf, src_z, ast::pick(src_z != 0 && src_z < 32, src_z, 32u8));
                if src_is_zero {
                    zero_mask |= 1u32 << rd;
                    k_mask |= 1u32 << rd;
                    k_val[rd as usize] = 0;
                } else {
                    zero_mask &= ~(1u32 << rd);
                    if src_k {
                        k_mask |= 1u32 << rd;
                        k_val[rd as usize] = ast::pick(sf, src_kv, src_kv & 0xFFFFFFFFu64);
                    } else {
                        k_mask &= ~(1u32 << rd);
                    }
                }
                if src_sp {
                    sp_mask |= 1u32 << rd;
                    sp_off[rd as usize] = src_spo;
                } else {
                    sp_mask &= ~(1u32 << rd);
                }
            } else {
                let (ck2, cv2, csh2) = decode_mov_const(mi);
                let mut sp_new = false;
                let mut sp_val: i32 = 0;
                if mi.op == MO_ALU_IMM && mi.sub == 0 && (mi.fl & (MF_PIN | MF_SF64 | MF_WFLAGS)) == MF_SF64 && mi.dst < 31 {
                    if mi.rn == 31 {
                        sp_new = true;
                        sp_val = mi.imm;
                    } else if mi.rn < 31 && (sp_mask & 1u32 << mi.rn as u32) != 0 {
                        sp_new = true;
                        sp_val = sp_off[mi.rn as usize].wrapping_add(mi.imm);
                    }
                }
                let mut m = gp_wr;
                let nz = inst_zbits(mi, &zbits);
                let wz = writes_zero64(mi, zero_mask);
                while m != 0 {
                    let r = m.trailing_zeros() as u32;
                    m &= m - 1;
                    copy_of[r as usize] = NO_REG;
                    if (copy_roots & 1u32 << r) != 0 {
                        kill_copy_reg(&mut copy_of, &mut copy_roots, r);
                    }
                    copy32[r as usize] = NO_REG;
                    if (copy32_srcs & 1u32 << r) != 0 {
                        kill_copy32_reg(&mut copy32, &mut copy32_srcs, r);
                    }
                    zbits[r as usize] = ast::pick((mi.fl & MF_WB) != 0 && r == mi.rn as u32, 0u8, nz);
                    if wz && r == mi.dst as u32 {
                        zero_mask |= 1u32 << r;
                        k_mask |= 1u32 << r;
                        k_val[r as usize] = 0;
                    } else {
                        zero_mask &= ~(1u32 << r);
                        if ck2 == 1 && r == mi.dst as u32 {
                            k_mask |= 1u32 << r;
                            k_val[r as usize] = cv2;
                        } else if ck2 == 2 && r == mi.dst as u32 && (k_mask & 1u32 << r) != 0 {
                            let mut nv = k_val[r as usize] & ~(0xFFFFu64 << csh2 as u64) | cv2 << csh2 as u64;
                            if (mi.fl & MF_SF64) == 0 {
                                nv &= 0xFFFFFFFFu64;
                            }
                            k_val[r as usize] = nv;
                        } else {
                            k_mask &= ~(1u32 << r);
                        }
                    }
                    if sp_new && r == mi.dst as u32 {
                        sp_mask |= 1u32 << r;
                        sp_off[r as usize] = sp_val;
                    } else {
                        sp_mask &= ~(1u32 << r);
                    }
                }
            }
        }
    }
    return changed;
}

pub(module) fn pass1_cross_block_coalesce(buf: &mut MirBuf, flags: []u8, allow_local: bool) bool {
    let n = buf.insts.len();
    let nb = buf.z_blo.len();
    let mut changed = false;
    for b in 0..nb {
        let blo = buf.z_blo[b] as usize;
        let bhi = buf.z_bhi[b] as usize;
        for i in blo..bhi {
            let mi = buf.insts[i];
            if (mi.fl & (MF_DEAD | MF_PIN | MF_FP)) != 0 || mi.op != MO_MOV || (mi.w & 0x7FE0FFE0) != 0x2A0003E0 {
                continue;
            }
            let rd = mi.w & 31;
            let rs = mi.w >> 16 & 31;
            let mov_sf = (mi.fl & MF_SF64) != 0;
            if rd >= 31 || rs >= 31 || rd == rs {
                continue;
            }
            let rbit = gbit(rs, false);
            let dbit = gbit(rd, false);
            let live_after = if i + 1 < bhi {
                seg_live_at(buf, flags, i + 1)
            } else {
                buf.l_out[b]
            };
            if (live_after & rbit) != 0 {
                continue;
            }
            let mut p = i;
            let mut steps: u32 = 0;
            let mut patches: [usize; 8] = [0; 8];
            let mut np: usize = 0;
            let mut crossed_br = false;
            let mut crossed_adr = false;
            while p > 0 && steps < 28 {
                if (flags[p] & 1) != 0 {
                    break;
                }
                p -= 1;
                let mp = buf.insts[p];
                if (mp.fl & MF_DEAD) != 0 {
                    continue;
                }
                if mp.op == MO_BR && (mp.sub == 1 || mp.sub == 2 || mp.sub == 3) {
                    let tgt = branch_target(&buf.insts, flags, &buf.fix_tgt, p);
                    if tgt >= n || (buf.l_in[buf.z_iblk[tgt] as usize] & (rbit | dbit)) != 0 {
                        break;
                    }
                    if (mp.rd & dbit) != 0 {
                        break;
                    }
                    if (mp.rd & rbit) != 0 {
                        if np >= 8 {
                            break;
                        }
                        let (rok, _) = rewrite_reg_reads(mp, rs, rd);
                        if !rok {
                            break;
                        }
                        patches[np] = p;
                        np += 1;
                    }
                    crossed_br = true;
                    steps += 1;
                    continue;
                }
                if (mp.fl & MF_PIN) != 0 {
                    if (mp.fl & (MF_CALL | MF_BRANCH | MF_VOL)) != 0 || mp.op == MO_BR || mp.op == MO_OTHER || ((mp.rd | mp.wr) & (rbit | dbit)) != 0 {
                        break;
                    }
                    crossed_adr = true;
                    steps += 1;
                    continue;
                }
                if (mp.fl & MF_CALL) != 0 || mp.op == MO_BR {
                    break;
                }
                if (mp.wr & rbit) != 0 {
                    if !crossed_br && !crossed_adr && !allow_local {
                        break;
                    }
                    if (mp.fl & (MF_FP | MF_WB | MF_STORE | MF_BRANCH | MF_CALL | MF_VOL)) != 0 {
                        break;
                    }
                    let mut did = false;
                    if mp.op == MO_LDP {
                        let (pok, pm, pload, prt1, prt2, _, _) = decode_pair_ldst(mp.w);
                        if pok && pload && prt1 != prt2 && (mov_sf || pm == a::M_W) {
                            if prt1 == rs && prt2 != rd {
                                let nw = mp.w & ~31u32 | rd;
                                buf.insts[p] = decode_minst(nw, mp.src, false);
                                did = true;
                            } else if prt2 == rs && prt1 != rd {
                                let nw = mp.w & ~(31u32 << 10) | rd << 10;
                                buf.insts[p] = decode_minst(nw, mp.src, false);
                                did = true;
                            }
                        }
                    } else if mp.wr == rbit && (mp.w & 31) == rs && (mov_sf || (mp.fl & MF_SF64) == 0) {
                        let single_dst = mp.op == MO_LDR || mp.op == MO_ALU_IMM || mp.op == MO_ALU_REG || mp.op == MO_ALU_EXT || mp.op == MO_BITF && mp.sub != 1 || mp.op == MO_EXTR || mp.op == MO_CSEL || mp.op == MO_MOV || mp.op == MO_MOVK && mp.sub == 2 || mp.op == MO_MUL || mp.op == MO_DP2 || mp.op == MO_DP1;
                        if single_dst {
                            let nw = mp.w & ~31u32 | rd;
                            buf.insts[p] = decode_minst(nw, mp.src, false);
                            did = true;
                        }
                    }
                    if did {
                        for pk in 0..np {
                            let idx = patches[pk];
                            let (_, pw) = rewrite_reg_reads(buf.insts[idx], rs, rd);
                            buf.insts[idx] = decode_minst(pw, buf.insts[idx].src, (flags[idx] & 2) != 0);
                        }
                        buf.insts.index_mut(i).fl |= MF_DEAD;
                        let pb = buf.z_iblk[p] as usize;
                        for bk in pb..b {
                            buf.l_out[bk] = buf.l_out[bk] & ~rbit | dbit;
                            buf.l_in[bk + 1] = buf.l_in[bk + 1] & ~rbit | dbit;
                        }
                        buf.stats.mov_elim += 1;
                        changed = true;
                    }
                    break;
                }
                if ((mp.rd | mp.wr) & dbit) != 0 {
                    break;
                }
                if (mp.rd & rbit) != 0 {
                    if np >= 8 {
                        break;
                    }
                    let (rok, _) = rewrite_reg_reads(mp, rs, rd);
                    if !rok {
                        break;
                    }
                    patches[np] = p;
                    np += 1;
                }
                steps += 1;
            }
        }
    }
    return changed;
}
