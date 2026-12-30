// ARM64 MIR record types, instruction decoder, and operand/liveness/zbits analyses.
import ast::ast as ast;
import codegen::postreg as pr;
import target::a64 as a;
import std::simd;
import target::a64mir::postreg as *;

pub(package) const MO_OTHER: u8 = 0;
pub(package) const MO_MOV: u8 = 1;
pub(package) const MO_MOVK: u8 = 2;
pub(package) const MO_ALU_IMM: u8 = 3;
pub(package) const MO_ALU_REG: u8 = 4;
pub(package) const MO_ALU_EXT: u8 = 5;
pub(package) const MO_BITF: u8 = 6;
pub(package) const MO_EXTR: u8 = 7;
pub(package) const MO_CSEL: u8 = 8;
pub(package) const MO_CCMP: u8 = 9;
pub(package) const MO_DP1: u8 = 10;
pub(package) const MO_DP2: u8 = 11;
pub(package) const MO_MUL: u8 = 12;
pub(package) const MO_LDR: u8 = 13;
pub(package) const MO_STR: u8 = 14;
pub(package) const MO_LDP: u8 = 15;
pub(package) const MO_STP: u8 = 16;
pub(package) const MO_FP: u8 = 17;
pub(package) const MO_BR: u8 = 18;
pub(package) const MO_ADR: u8 = 19;
pub(package) const MO_SYS: u8 = 20;

pub(module) const MF_PIN: u16 = 1;
pub(module) const MF_LOAD: u16 = 2;
pub(module) const MF_STORE: u16 = 4;
pub(module) const MF_RFLAGS: u16 = 8;
pub(module) const MF_WFLAGS: u16 = 16;
pub(package) const MF_WB: u16 = 32;
pub(package) const MF_DEAD: u16 = 64;
pub(package) const MF_BRANCH: u16 = 128;
pub(package) const MF_CALL: u16 = 256;
pub(package) const MF_VOL: u16 = 512;
pub(module) const MF_FP: u16 = 1024;
pub(module) const MF_SF64: u16 = 2048;
pub(module) const MF_NO_LDP: u16 = 4096;

pub(module) const MS_UIMM: u8 = 0;
pub(module) const MS_UNSC: u8 = 1;
const MS_PRE: u8 = 2;
const MS_POST: u8 = 3;
pub(module) const MS_REG: u8 = 4;
const MS_PAIR: u8 = 5;

pub(module) const NO_REG: u8 = 0xFF;
pub(module) const SP_BIT: u64 = 1u64 << 31;
pub(module) const LR_BIT: u64 = 1u64 << 30;
pub(module) const SCHED_CHUNK: usize = 64;

// Decoded ARM64 machine instruction in `MirBuf::insts`.
// Mirrors the raw 32-bit instruction word alongside decoded register masks,
// latency, and classification flags so post-emission MIR passes operate without
// re-decoding bitfields on every scan.
pub(package) struct MInst {
    pub(package) w: u32, // Raw encoded ARM64 instruction word
    pub(package) src: u32, // Original index in input `code` slice before compaction
    pub(package) rd: u64, // Bitmask of registers read (0..31=GP/SP, 32..63=V0..V31)
    pub(package) wr: u64, // Bitmask of registers written (0..31=GP/SP, 32..63=V0..V31)
    pub(package) imm: i32, // Decoded signed immediate or byte offset
    pub(package) fl: u16, // `MF_*` flags (pinned, dead, load/store, writeback, 64-bit, flags)
    pub(package) op: u8, // Coarse opcode class (`MO_*`)
    pub(package) lat: u8, // Estimated issue-to-use cycle latency for `schedule_chunk`
    pub(package) dst: u8, // Primary destination register (`NO_REG` if none)
    pub(package) dst2: u8, // Second register for `ldp`/`stp` pairs (`NO_REG` if none)
    pub(package) rn: u8, // First source / base-address register (`NO_REG` if none)
    pub(package) rm: u8, // Second source / index register (`NO_REG` if none)
    pub(package) sz: u8, // Memory access width in bytes (`1`, `2`, `4`, `8`, `16`)
    pub(package) sub: u8, // Opcode-specific subkind (condition code, shift type, FP width)
}

// Cumulative counters of ARM64 MIR peephole and scheduling rewrites collected
// across functions for diagnostics and benchmarking.
pub(package) struct MirStats {
    pub(package) mov_elim: u64, // Redundant `mov` instructions deleted
    pub(package) copy_prop: u64, // Operands rewritten via copy propagation
    pub(package) dead_write: u64, // Dead register definitions eliminated
    pub(package) flag_fuse: u64, // Separate `cmp #0` folded into flag-setting ALU ops
    pub(package) br_fuse: u64, // `cmp`+`b.cond` folded into `cbz`/`cbnz`/`tbz`/`tbnz`
    pub(package) dup_cmp: u64, // Redundant duplicate compares eliminated
    pub(package) st_ld_fwd: u64, // Store-to-load forwards converting loads into `mov`
    pub(package) ld_cse: u64, // Redundant loads eliminated via CSE
    pub(package) dead_store: u64, // Overwritten dead stack stores eliminated
    pub(package) ldp_pair: u64, // Adjacent single loads/stores merged into `ldp`/`stp`
    pub(package) idx_fold: u64, // Base-address `add`/`sub` folded into pre/post-indexed load/store
    pub(package) sched_moves: u64, // Instructions reordered by `schedule_chunk`
}

/// Reusable per-generator scratch buffers (all fields are zero-valid for zero-init on `a64gen::Gen`).
pub(package) struct MirBuf {
    pub(package) insts: Vector<MInst>,
    pub(package) fix_tgt: Vector<u32>,
    pub(package) dead_at_ret: u64, /// caller-saved GP mask dead on return (default `x4..x15`)
    pub(package) stats: MirStats,
    pub(package) s_live: Vector<u32>,
    pub(package) s_uhead: Vector<u32>,
    pub(package) s_ulen: Vector<u8>,
    pub(package) s_urd: Vector<u64>,
    pub(package) s_uwr: Vector<u64>,
    pub(package) s_ufl: Vector<u16>,
    pub(package) s_ulat: Vector<u8>,
    pub(package) s_indeg: Vector<u16>,
    pub(package) s_prio: Vector<u16>,
    pub(package) s_est: Vector<u16>,
    pub(package) s_ready: Vector<u16>,
    pub(package) s_ehead: Vector<i32>,
    pub(package) s_eto: Vector<u16>,
    pub(package) s_elat: Vector<u8>,
    pub(package) s_enext: Vector<i32>,
    pub(package) s_out: Vector<MInst>,
    pub(package) z_blo: Vector<u32>,
    pub(package) z_bhi: Vector<u32>,
    pub(package) z_iblk: Vector<u32>,
    pub(package) z_in: Vector<u8>,
    pub(package) z_dirty: Vector<bool>,
    pub(package) l_in: Vector<u64>,
    pub(package) l_out: Vector<u64>,
    pub(package) call_rd: Vector<u64>,
    pub(package) call_clob: Vector<u64>,
    pub(package) spill_lo: i32,
    pub(package) spill_hi: i32,
    pub(package) local_lo: i32,
    pub(package) local_hi: i32,
    pub(package) local_bad: u64,
    pub(package) local_call_bad: u64,
    pub(package) is_pm: bool,
    pub(package) is_linux_x18: bool,
    pub(package) fp_delta: i32,
    pub(package) used_fp_frame: bool,
    pub(package) post: pr::PostBuf,
    pub(package) saved_csr: u64,
    pub(package) avoid_mask: u64,
    pub(package) used_regs: u64,
    pub(package) spill_cleared: bool,
    pub(package) new_spill_top: u32,
    pub(package) sym_mat_key: Vector<u64>,
    pub(package) drop_rel_at: Vector<u32>,
}

extend MirStats {
    pub(package) const fn zero() MirStats {
        return MirStats {
            mov_elim: 0,
            copy_prop: 0,
            dead_write: 0,
            flag_fuse: 0,
            br_fuse: 0,
            dup_cmp: 0,
            st_ld_fwd: 0,
            ld_cse: 0,
            dead_store: 0,
            ldp_pair: 0,
            idx_fold: 0,
            sched_moves: 0,
        };
    }
}

extend MirBuf {
    pub(package) fn new() MirBuf {
        return MirBuf {
            insts: Vector::<MInst>::new(),
            fix_tgt: Vector::<u32>::new(),
            dead_at_ret: 0xFFF0u64,
            stats: MirStats::zero(),
            s_live: Vector::<u32>::new(),
            s_uhead: Vector::<u32>::new(),
            s_ulen: Vector::<u8>::new(),
            s_urd: Vector::<u64>::new(),
            s_uwr: Vector::<u64>::new(),
            s_ufl: Vector::<u16>::new(),
            s_ulat: Vector::<u8>::new(),
            s_indeg: Vector::<u16>::new(),
            s_prio: Vector::<u16>::new(),
            s_est: Vector::<u16>::new(),
            s_ready: Vector::<u16>::new(),
            s_ehead: Vector::<i32>::new(),
            s_eto: Vector::<u16>::new(),
            s_elat: Vector::<u8>::new(),
            s_enext: Vector::<i32>::new(),
            s_out: Vector::<MInst>::new(),
            z_blo: Vector::<u32>::new(),
            z_bhi: Vector::<u32>::new(),
            z_iblk: Vector::<u32>::new(),
            z_in: Vector::<u8>::new(),
            z_dirty: Vector::<bool>::new(),
            l_in: Vector::<u64>::new(),
            l_out: Vector::<u64>::new(),
            call_rd: Vector::<u64>::new(),
            call_clob: Vector::<u64>::new(),
            spill_lo: 0,
            spill_hi: 0,
            local_lo: 0,
            local_hi: 0,
            local_bad: ~0u64,
            local_call_bad: 0u64,
            is_pm: false,
            is_linux_x18: false,
            fp_delta: 0,
            used_fp_frame: false,
            post: pr::PostBuf::new(),
            saved_csr: 0,
            avoid_mask: 0,
            used_regs: ~0u64,
            spill_cleared: false,
            new_spill_top: pr::NONE,
            sym_mat_key: Vector::<u64>::new(),
            drop_rel_at: Vector::<u32>::new(),
        };
    }
}

pub(module) const fn gbit(r: u32, sp_ok: bool) u64 {
    if r < 31 {
        return 1u64 << r as u64;
    }
    return ast::pick(sp_ok, SP_BIT, 0u64);
}

pub(module) const fn vbit(r: u32) u64 {
    return 1u64 << (32 + (r & 31)) as u64;
}

pub(module) const fn sext(v: u32, bits: u32) i32 {
    let sh = 32 - bits;
    return (v << sh) as i32 >> sh as i32;
}

pub(module) const fn pairable_kind(m: u32) bool {
    return m == a::M_W || m == a::M_X || m == a::M_VS || m == a::M_VD || m == a::M_VQ;
}

const fn make_inst(
    w: u32,
    src: u32,
    rd: u64,
    wr: u64,
    imm: i32,
    fl: u16,
    op: u8,
    lat: u8,
    dst: u8,
    dst2: u8,
    rn: u8,
    rm: u8,
    sz: u8,
    sub: u8,
) MInst {
    return MInst {
        w: w,
        src: src,
        rd: rd,
        wr: wr,
        imm: imm,
        fl: fl,
        op: op,
        lat: lat,
        dst: dst,
        dst2: dst2,
        rn: rn,
        rm: rm,
        sz: sz,
        sub: sub,
    };
}

@noinline
const fn decode_single_ldst_packed(w: u32) u64 {
    let uimm = (w & 0x3B000000) == 0x39000000;
    let fp = (w & 0x04000000) != 0;
    let sz = w >> 30 & 3;
    let opc = w >> 22 & 3;
    let rt = w & 31;
    let rn = w >> 5 & 31;
    let mut m: u32 = 0;
    let mut load: u32 = 0;
    if fp {
        if sz == 0 && (opc & 2) != 0 {
            m = a::M_VQ;
            load = opc & 1;
        } else if (opc & 2) == 0 {
            m = a::M_VB + sz;
            load = opc & 1;
        } else {
            return 0;
        }
    } else {
        if opc == 0 {
            m = sz;
        } else if opc == 1 {
            m = sz;
            load = 1;
        } else if opc == 2 {
            if sz == 3 {
                return 0;
            }
            m = a::M_SB + sz;
            load = 1;
        } else {
            return 0;
        }
    }
    let off = if uimm {
        ((w >> 10 & 0xFFF) << (a::msize(m) & 7)) as i32
    } else {
        sext(w >> 12 & 0x1FF, 9)
    };
    return 1u64 | m as u64 << 1 | load as u64 << 5 | rt as u64 << 6 | rn as u64 << 11 | (off as u32) as u64 << 32;
}

@always_inline
pub(package) const fn decode_single_ldst(w: u32) (bool, u32, bool, u32, u32, i32) {
    if (w & 0x3B000000) != 0x39000000 && (w & 0x3B200C00) != 0x38000000 {
        return (false, 0, false, 0, 0, 0);
    }
    let pk = decode_single_ldst_packed(w);
    return (
        (pk & 1) != 0,
        (pk >> 1 & 15) as u32,
        (pk >> 5 & 1) != 0,
        (pk >> 6 & 31) as u32,
        (pk >> 11 & 31) as u32,
        ((pk >> 32) as u32) as i32
    );
}

@noinline
const fn decode_pair_ldst_packed(w: u32) u64 {
    let fp = (w & 0x04000000) != 0;
    let opc = w >> 30 & 3;
    let load: u32 = w >> 22 & 1;
    let mut m: u32 = 0;
    if fp {
        if opc == 0 {
            m = a::M_VS;
        } else if opc == 1 {
            m = a::M_VD;
        } else if opc == 2 {
            m = a::M_VQ;
        } else {
            return 0;
        }
    } else {
        if opc == 0 {
            m = a::M_W;
        } else if opc == 2 {
            m = a::M_X;
        } else {
            return 0;
        }
    }
    let rt1 = w & 31;
    let rn = w >> 5 & 31;
    let rt2 = w >> 10 & 31;
    let imm7 = sext(w >> 15 & 0x7F, 7);
    let off = (imm7 as u32 << (a::msize(m) & 7)) as i32;
    return 1u64 | m as u64 << 1 | load as u64 << 5 | rt1 as u64 << 6 | rt2 as u64 << 11 | rn as u64 << 16 | (off as u32) as u64 << 32;
}

@always_inline
pub(module) const fn decode_pair_ldst(w: u32) (bool, u32, bool, u32, u32, u32, i32) {
    if (w & 0x3B800000) != 0x29000000 {
        return (false, 0, false, 0, 0, 0, 0);
    }
    let pk = decode_pair_ldst_packed(w);
    return (
        (pk & 1) != 0,
        (pk >> 1 & 15) as u32,
        (pk >> 5 & 1) != 0,
        (pk >> 6 & 31) as u32,
        (pk >> 11 & 31) as u32,
        (pk >> 16 & 31) as u32,
        ((pk >> 32) as u32) as i32
    );
}

pub(module) const fn rewrite_sp_off(w: u32, new_off: i32) (bool, u32) {
    let (sok, sm, _, _, srn, _) = decode_single_ldst(w);
    if sok && srn == a::SP {
        if (w & 0x3B000000) == 0x39000000 {
            let sh = a::msize(sm) as i32;
            let mask = (1i32 << sh) - 1;
            if new_off < 0 || (new_off & mask) != 0 {
                return (false, w);
            }
            let imm = new_off >> sh;
            if imm > 0xFFF {
                return (false, w);
            }
            return (true, w & ~(0xFFFu32 << 10) | (imm as u32 & 0xFFF) << 10);
        }
        if (w & 0x3B200C00) == 0x38000000 {
            if new_off < -256 || new_off > 255 {
                return (false, w);
            }
            return (true, w & ~(0x1FFu32 << 12) | (new_off as u32 & 0x1FF) << 12);
        }
        return (false, w);
    }
    let (pok, pm, _, _, _, prn, _) = decode_pair_ldst(w);
    if pok && prn == a::SP {
        let sh = a::msize(pm) as i32;
        let mask = (1i32 << sh) - 1;
        if (new_off & mask) != 0 {
            return (false, w);
        }
        let imm7 = new_off >> sh;
        if imm7 < -64 || imm7 > 63 {
            return (false, w);
        }
        return (true, w & ~(0x7Fu32 << 15) | (imm7 as u32 & 0x7F) << 15);
    }
    return (false, w);
}

pub(module) const fn decode_mem_span(w: u32) (bool, u32, i32, i32) {
    let (sok, sm, _, _, srn, soff) = decode_single_ldst(w);
    if sok {
        return (true, srn, soff, 1i32 << a::msize(sm) as i32);
    }
    let (pok, pm, _, _, _, prn, poff) = decode_pair_ldst(w);
    if pok {
        return (true, prn, poff, 2i32 << a::msize(pm) as i32);
    }
    return (false, 0, 0, 0);
}

pub(module) const fn decode_step_imm64(w: u32) (bool, u32, i32) {
    let add = (w & 0xFFC00000) == 0x91000000;
    let sub = (w & 0xFFC00000) == 0xD1000000;
    if !add && !sub {
        return (false, 0, 0);
    }
    let rd = w & 31;
    let rn = w >> 5 & 31;
    if rd != rn || rd >= 31 {
        return (false, 0, 0);
    }
    let imm = (w >> 10 & 0xFFF) as i32;
    if imm == 0 {
        return (false, 0, 0);
    }
    return (true, rd, ast::pick(sub, -imm, imm));
}

/// Decode one ARM64 word into `MInst`; pinned words retain decoded metadata plus `MF_PIN`.
/// Dispatches by the top-level A64 encoding groups (branches/system, loads/stores,
/// immediate data-processing, register data-processing, scalar FP, and AdvSIMD);
/// unrecognized words fall back to a pinned `MO_OTHER` barrier.
pub(package) const fn decode_minst(w: u32, src: u32, pinned: bool) MInst {
    let pin_fl: u16 = ast::pick(pinned, MF_PIN, 0u16);
    let fallback = make_inst(w, src, 0, 0, 0, MF_PIN, MO_OTHER, 1, NO_REG, NO_REG, NO_REG, NO_REG, 0, 0);

    // Group 1: branches (`b.cond`, `b`/`bl`, `cbz`/`cbnz`, `tbz`/`tbnz`, `br`/`blr`/`ret`) and system/barriers.
    if (w & 0x1C000000) == 0x14000000 {
        if (w & 0xFF000010) == 0x54000000 {
            let off = sext(w >> 5 & 0x7FFFF, 19);
            return make_inst(
                w,
                src,
                0,
                0,
                off,
                MF_PIN | MF_BRANCH | MF_RFLAGS,
                MO_BR,
                1,
                NO_REG,
                NO_REG,
                NO_REG,
                NO_REG,
                (w & 15) as u8,
                1,
            );
        }
        if (w & 0x7E000000) == 0x34000000 {
            let rt = w & 31;
            let sf = (w & 0x80000000) != 0;
            let off = sext(w >> 5 & 0x7FFFF, 19);
            return make_inst(
                w,
                src,
                gbit(rt, false),
                0,
                off,
                MF_PIN | MF_BRANCH | ast::pick(sf, MF_SF64, 0u16),
                MO_BR,
                1,
                rt as u8,
                NO_REG,
                NO_REG,
                NO_REG,
                0,
                2,
            );
        }
        if (w & 0x7E000000) == 0x36000000 {
            let rt = w & 31;
            let bit = (w >> 31 & 1) << 5 | w >> 19 & 31;
            let off = sext(w >> 5 & 0x3FFF, 14);
            return make_inst(
                w,
                src,
                gbit(rt, false),
                0,
                off,
                MF_PIN | MF_BRANCH | ast::pick(bit >= 32, MF_SF64, 0u16),
                MO_BR,
                1,
                rt as u8,
                NO_REG,
                NO_REG,
                NO_REG,
                bit as u8,
                3,
            );
        }
        if (w & 0xFC000000) == 0x14000000 {
            let off = sext(w & 0x3FFFFFF, 26);
            return make_inst(w, src, 0, 0, off, MF_PIN | MF_BRANCH, MO_BR, 1, NO_REG, NO_REG, NO_REG, NO_REG, 0, 0);
        }
        if (w & 0xFC000000) == 0x94000000 {
            return make_inst(
                w,
                src,
                0,
                LR_BIT,
                0,
                MF_PIN | MF_BRANCH | MF_CALL | MF_WFLAGS,
                MO_BR,
                1,
                NO_REG,
                NO_REG,
                NO_REG,
                NO_REG,
                0,
                4,
            );
        }
        if (w & 0xFFFFFC1F) == 0xD63F0000 {
            let rn = w >> 5 & 31;
            return make_inst(
                w,
                src,
                gbit(rn, false),
                LR_BIT,
                0,
                MF_PIN | MF_BRANCH | MF_CALL | MF_WFLAGS,
                MO_BR,
                1,
                NO_REG,
                NO_REG,
                rn as u8,
                NO_REG,
                0,
                5,
            );
        }
        if w == a::RET {
            return make_inst(
                w,
                src,
                LR_BIT,
                0,
                0,
                MF_PIN | MF_BRANCH,
                MO_BR,
                1,
                NO_REG,
                NO_REG,
                a::LR as u8,
                NO_REG,
                0,
                6,
            );
        }
        if (w & 0xFFFFFC1F) == 0xD61F0000 {
            let rn = w >> 5 & 31;
            return make_inst(
                w,
                src,
                gbit(rn, false),
                0,
                0,
                MF_PIN | MF_BRANCH,
                MO_BR,
                1,
                NO_REG,
                NO_REG,
                rn as u8,
                NO_REG,
                0,
                7,
            );
        }
        if (w & 0xFFF00000) == 0xD5300000 {
            let rt = w & 31;
            return make_inst(
                w,
                src,
                0,
                gbit(rt, false),
                0,
                MF_PIN | MF_VOL,
                MO_SYS,
                2,
                rt as u8,
                NO_REG,
                NO_REG,
                NO_REG,
                0,
                0,
            );
        }
        return make_inst(w, src, 0, 0, 0, MF_PIN | MF_VOL, MO_OTHER, 1, NO_REG, NO_REG, NO_REG, NO_REG, 0, 0);
    }

    // Group 2: loads and stores (`ldp`/`stp`, unsigned-offset, unscaled, register-offset, atomics).
    if (w & 0x0A000000) == 0x08000000 {
        let fp = (w & 0x04000000) != 0;
        if (w & 0x38000000) == 0x28000000 {
            let mode = w >> 23 & 3;
            let wb = mode == 1 || mode == 3;
            let load = (w & 0x00400000) != 0;
            let rt1 = w & 31;
            let rn = w >> 5 & 31;
            let rt2 = w >> 10 & 31;
            let opc = w >> 30 & 3;
            let tbits = if fp {
                vbit(rt1) | vbit(rt2)
            } else {
                gbit(rt1, false) | gbit(rt2, false)
            };
            let bbit = gbit(rn, true);
            let mut rd = bbit;
            let mut wr: u64 = 0;
            if load {
                wr |= tbits;
            } else {
                rd |= tbits;
            }
            if wb {
                wr |= bbit;
            }
            let (pok, pm, _, _, _, _, poff) = decode_pair_ldst(w);
            let mkind = if pok {
                pm as u8
            } else if fp {
                if opc == 0 {
                    a::M_VS as u8
                } else if opc == 1 {
                    a::M_VD as u8
                } else {
                    a::M_VQ as u8
                }
            } else if opc == 0 {
                a::M_W as u8
            } else if opc == 1 {
                a::M_SW as u8
            } else {
                a::M_X as u8
            };
            let sf64 = opc >= 1;
            let sub = if mode == 1 {
                MS_POST
            } else if mode == 3 {
                MS_PRE
            } else {
                MS_PAIR
            };
            let fl = pin_fl | ast::pick(load, MF_LOAD, MF_STORE) | ast::pick(wb, MF_WB, 0u16) | ast::pick(
                fp,
                MF_FP,
                0u16,
            ) | ast::pick(sf64, MF_SF64, 0u16);
            return make_inst(
                w,
                src,
                rd,
                wr,
                poff,
                fl,
                ast::pick(load, MO_LDP, MO_STP),
                ast::pick(load, 4u8, 1u8),
                rt1 as u8,
                rt2 as u8,
                rn as u8,
                NO_REG,
                mkind,
                sub,
            );
        }
        let is_uimm = (w & 0x3B000000) == 0x39000000;
        let is_unsc = (w & 0x3B200C00) == 0x38000000;
        let is_wb = (w & 0x3B200400) == 0x38000400;
        let is_reg = (w & 0x3B200C00) == 0x38200800;
        if is_uimm || is_unsc || is_wb || is_reg {
            let sz = w >> 30 & 3;
            let opc = w >> 22 & 3;
            if !fp && sz == 3 && opc == 2 {
                return fallback;
            }
            let load = if fp {
                (opc & 1) != 0
            } else {
                opc != 0
            };
            let rt = w & 31;
            let rn = w >> 5 & 31;
            let rm_reg = ast::pick(is_reg, (w >> 16 & 31) as u8, NO_REG);
            let tbit = if fp {
                vbit(rt)
            } else {
                gbit(rt, false)
            };
            let bbit = gbit(rn, true);
            let mut rd = bbit;
            let mut wr: u64 = 0;
            if is_reg {
                rd |= gbit(w >> 16 & 31, false);
            }
            if load {
                wr |= tbit;
            } else {
                rd |= tbit;
            }
            if is_wb {
                wr |= bbit;
            }
            let (sok, sm, _, _, _, soff) = decode_single_ldst(w);
            let mkind = if sok {
                sm as u8
            } else if fp {
                if sz == 0 && (opc & 2) != 0 {
                    a::M_VQ as u8
                } else {
                    (a::M_VB + sz) as u8
                }
            } else if opc == 2 {
                (a::M_SB + sz) as u8
            } else if opc == 3 {
                a::M_W as u8
            } else {
                sz as u8
            };
            let imm = if sok {
                soff
            } else if is_wb {
                sext(w >> 12 & 0x1FF, 9)
            } else {
                0i32
            };
            let sub = if is_uimm {
                MS_UIMM
            } else if is_unsc {
                MS_UNSC
            } else if is_wb {
                ast::pick((w & 0x800) != 0, MS_PRE, MS_POST)
            } else {
                MS_REG
            };
            let sf64 = if fp {
                mkind >= a::M_VD as u8
            } else {
                mkind == a::M_X as u8 || mkind >= a::M_SB as u8 && mkind <= a::M_SW as u8
            };
            let fl = pin_fl | ast::pick(load, MF_LOAD, MF_STORE) | ast::pick(is_wb, MF_WB, 0u16) | ast::pick(
                fp,
                MF_FP,
                0u16,
            ) | ast::pick(sf64, MF_SF64, 0u16);
            return make_inst(
                w,
                src,
                rd,
                wr,
                imm,
                fl,
                ast::pick(load, MO_LDR, MO_STR),
                ast::pick(load, 4u8, 1u8),
                rt as u8,
                NO_REG,
                rn as u8,
                rm_reg,
                mkind,
                sub,
            );
        }
        if (w & 0x3FFFFC00) == 0x38BFC000 || (w & 0x3FFFFC00) == 0x08DFFC00 {
            let rt = w & 31;
            let rn = w >> 5 & 31;
            let sz = w >> 30 & 3;
            return make_inst(
                w,
                src,
                gbit(rn, true),
                gbit(rt, false),
                0,
                MF_PIN | MF_LOAD | MF_VOL | ast::pick(sz == 3, MF_SF64, 0u16),
                MO_LDR,
                4,
                rt as u8,
                NO_REG,
                rn as u8,
                NO_REG,
                sz as u8,
                6,
            );
        }
        if (w & 0x3FFFFC00) == 0x089FFC00 {
            let rt = w & 31;
            let rn = w >> 5 & 31;
            let sz = w >> 30 & 3;
            return make_inst(
                w,
                src,
                gbit(rn, true) | gbit(rt, false),
                0,
                0,
                MF_PIN | MF_STORE | MF_VOL | ast::pick(sz == 3, MF_SF64, 0u16),
                MO_STR,
                1,
                rt as u8,
                NO_REG,
                rn as u8,
                NO_REG,
                sz as u8,
                6,
            );
        }
        return make_inst(w, src, 0, 0, 0, MF_PIN | MF_VOL, MO_OTHER, 4, NO_REG, NO_REG, NO_REG, NO_REG, 0, 0);
    }

    // Group 3: data processing — immediate (`adr`/`adrp`, `add`/`sub`, logical, `movn`/`movz`/`movk`, bitfield).
    if (w & 0x1C000000) == 0x10000000 {
        let rd = w & 31;
        let rn = w >> 5 & 31;
        let sf = (w & 0x80000000) != 0;
        let sf_fl: u16 = ast::pick(sf, MF_SF64, 0u16);
        if (w & 0x1F000000) == 0x10000000 {
            return make_inst(
                w,
                src,
                0,
                gbit(rd, false),
                0,
                MF_PIN | MF_SF64,
                MO_ADR,
                1,
                rd as u8,
                NO_REG,
                NO_REG,
                NO_REG,
                0,
                0,
            );
        }
        if (w & 0x1F800000) == 0x11000000 {
            let s = (w & 0x20000000) != 0;
            let op_sub = (w & 0x40000000) != 0;
            let sh = (w & 0x00400000) != 0;
            let raw_imm = (w >> 10 & 0xFFF) as i32;
            let imm = ast::pick(sh, raw_imm << 12, raw_imm);
            let is_mov0 = !s && !op_sub && imm == 0 && sf && rd < 31 && rn < 31;
            return make_inst(
                w,
                src,
                gbit(rn, true),
                gbit(rd, !s),
                imm,
                pin_fl | sf_fl | ast::pick(s, MF_WFLAGS, 0u16),
                ast::pick(is_mov0, MO_MOV, MO_ALU_IMM),
                1,
                rd as u8,
                NO_REG,
                rn as u8,
                NO_REG,
                0,
                ast::pick(op_sub, 1u8, 0u8),
            );
        }
        if (w & 0x7FF00000) == 0x11C00000 {
            return make_inst(
                w,
                src,
                gbit(rn, false),
                gbit(rd, false),
                (w >> 10 & 0xFF) as i32,
                pin_fl | sf_fl,
                MO_ALU_IMM,
                1,
                rd as u8,
                NO_REG,
                rn as u8,
                NO_REG,
                0,
                3,
            );
        }
        if (w & 0x1F800000) == 0x12000000 {
            let opc = w >> 29 & 3;
            let s = opc == 3;
            return make_inst(
                w,
                src,
                gbit(rn, false),
                gbit(rd, !s),
                (w >> 10 & 0x1FFF) as i32,
                pin_fl | sf_fl | ast::pick(s, MF_WFLAGS, 0u16),
                MO_ALU_IMM,
                1,
                rd as u8,
                NO_REG,
                rn as u8,
                NO_REG,
                opc as u8,
                2,
            );
        }
        if (w & 0x1F800000) == 0x12800000 {
            let opc = w >> 29 & 3;
            if opc == 1 {
                return fallback;
            }
            return make_inst(
                w,
                src,
                ast::pick(opc == 3, gbit(rd, false), 0u64),
                gbit(rd, false),
                (w >> 5 & 0xFFFF) as i32,
                pin_fl | sf_fl,
                MO_MOVK,
                1,
                rd as u8,
                NO_REG,
                NO_REG,
                NO_REG,
                (w >> 21 & 3) as u8,
                opc as u8,
            );
        }
        if (w & 0x1F800000) == 0x13000000 {
            let opc = w >> 29 & 3;
            if opc == 3 {
                return fallback;
            }
            return make_inst(
                w,
                src,
                gbit(rn, false) | ast::pick(opc == 1, gbit(rd, false), 0u64),
                gbit(rd, false),
                (w >> 10 & 0xFFF) as i32,
                pin_fl | sf_fl,
                MO_BITF,
                1,
                rd as u8,
                NO_REG,
                rn as u8,
                NO_REG,
                0,
                opc as u8,
            );
        }
        if (w & 0x1F800000) == 0x13800000 {
            let rm = w >> 16 & 31;
            return make_inst(
                w,
                src,
                gbit(rn, false) | gbit(rm, false),
                gbit(rd, false),
                (w >> 10 & 63) as i32,
                pin_fl | sf_fl,
                MO_EXTR,
                1,
                rd as u8,
                NO_REG,
                rn as u8,
                rm as u8,
                0,
                0,
            );
        }
        return fallback;
    }

    // Group 4: data processing — register (logical, `add`/`sub`, `adc`/`sbc`, `csel`, multiply/divide, shifts).
    if (w & 0x0E000000) == 0x0A000000 {
        let rd = w & 31;
        let rn = w >> 5 & 31;
        let rm = w >> 16 & 31;
        let sf = (w & 0x80000000) != 0;
        let sf_fl: u16 = ast::pick(sf, MF_SF64, 0u16);
        if (w & 0x1F000000) == 0x0A000000 {
            let opc = w >> 29 & 3;
            let s = opc == 3;
            let is_mov = (w & 0x7FE0FFE0) == 0x2A0003E0;
            return make_inst(
                w,
                src,
                gbit(rn, false) | gbit(rm, false),
                gbit(rd, false),
                (w >> 10 & 63) as i32,
                pin_fl | sf_fl | ast::pick(s, MF_WFLAGS, 0u16),
                ast::pick(is_mov, MO_MOV, MO_ALU_REG),
                1,
                rd as u8,
                NO_REG,
                rn as u8,
                rm as u8,
                opc as u8,
                ast::pick((w & 0x00200000) != 0, 1u8, 0u8),
            );
        }
        if (w & 0x1F200000) == 0x0B000000 {
            let s = (w & 0x20000000) != 0;
            return make_inst(
                w,
                src,
                gbit(rn, false) | gbit(rm, false),
                gbit(rd, false),
                (w >> 10 & 63) as i32,
                pin_fl | sf_fl | ast::pick(s, MF_WFLAGS, 0u16),
                MO_ALU_REG,
                1,
                rd as u8,
                NO_REG,
                rn as u8,
                rm as u8,
                ast::pick((w & 0x40000000) != 0, 1u8, 0u8),
                2,
            );
        }
        if (w & 0x1F200000) == 0x0B200000 {
            let s = (w & 0x20000000) != 0;
            return make_inst(
                w,
                src,
                gbit(rn, true) | gbit(rm, false),
                gbit(rd, !s),
                (w >> 10 & 7) as i32,
                pin_fl | sf_fl | ast::pick(s, MF_WFLAGS, 0u16),
                MO_ALU_EXT,
                1,
                rd as u8,
                NO_REG,
                rn as u8,
                rm as u8,
                ast::pick((w & 0x40000000) != 0, 1u8, 0u8),
                (w >> 13 & 7) as u8,
            );
        }
        if (w & 0x1FE0FC00) == 0x1A000000 {
            let s = (w & 0x20000000) != 0;
            return make_inst(
                w,
                src,
                gbit(rn, false) | gbit(rm, false),
                gbit(rd, false),
                0,
                pin_fl | sf_fl | MF_RFLAGS | ast::pick(s, MF_WFLAGS, 0u16),
                MO_CCMP,
                1,
                rd as u8,
                NO_REG,
                rn as u8,
                rm as u8,
                0,
                1,
            );
        }
        if (w & 0x1FE00410) == 0x1A400000 {
            let imm_f = (w & 0x800) != 0;
            return make_inst(
                w,
                src,
                gbit(rn, false) | ast::pick(imm_f, 0u64, gbit(rm, false)),
                0,
                0,
                pin_fl | sf_fl | MF_RFLAGS | MF_WFLAGS,
                MO_CCMP,
                1,
                NO_REG,
                NO_REG,
                rn as u8,
                ast::pick(imm_f, NO_REG, rm as u8),
                (w >> 12 & 15) as u8,
                0,
            );
        }
        if (w & 0x1FE00800) == 0x1A800000 {
            return make_inst(
                w,
                src,
                gbit(rn, false) | gbit(rm, false),
                gbit(rd, false),
                0,
                pin_fl | sf_fl | MF_RFLAGS,
                MO_CSEL,
                1,
                rd as u8,
                NO_REG,
                rn as u8,
                rm as u8,
                (w >> 12 & 15) as u8,
                0,
            );
        }
        if (w & 0x5FE00000) == 0x1AC00000 {
            let opc = w >> 10 & 63;
            return make_inst(
                w,
                src,
                gbit(rn, false) | gbit(rm, false),
                gbit(rd, false),
                0,
                pin_fl | sf_fl,
                MO_DP2,
                ast::pick(opc <= 3, 7u8, 1u8),
                rd as u8,
                NO_REG,
                rn as u8,
                rm as u8,
                opc as u8,
                0,
            );
        }
        if (w & 0x5FE00000) == 0x5AC00000 {
            return make_inst(
                w,
                src,
                gbit(rn, false),
                gbit(rd, false),
                0,
                pin_fl | sf_fl,
                MO_DP1,
                1,
                rd as u8,
                NO_REG,
                rn as u8,
                NO_REG,
                (w >> 10 & 63) as u8,
                0,
            );
        }
        if (w & 0x1F000000) == 0x1B000000 {
            let ra = w >> 10 & 31;
            let op31 = w >> 21 & 7;
            let has_ra = op31 == 0 || op31 == 1 || op31 == 5;
            return make_inst(
                w,
                src,
                gbit(rn, false) | gbit(rm, false) | ast::pick(has_ra, gbit(ra, false), 0u64),
                gbit(rd, false),
                0,
                pin_fl | sf_fl,
                MO_MUL,
                3,
                rd as u8,
                ast::pick(has_ra, ra as u8, NO_REG),
                rn as u8,
                rm as u8,
                op31 as u8,
                0,
            );
        }
        return fallback;
    }

    // Group 5: scalar floating-point arithmetic, compares, conversions, and GP<->FP moves.
    if (w & 0x1E000000) == 0x1E000000 {
        let rd = w & 31;
        let rn = w >> 5 & 31;
        let rm = w >> 16 & 31;
        let fty = w >> 22 & 3;
        if (w & 0xFF3FFC00) == 0x1E204000 && fty <= 1 {
            return make_inst(
                w,
                src,
                vbit(rn),
                vbit(rd),
                0,
                pin_fl | MF_FP | ast::pick(fty == 1, MF_SF64, 0u16),
                MO_MOV,
                1,
                rd as u8,
                NO_REG,
                rn as u8,
                NO_REG,
                fty as u8,
                1,
            );
        }
        if (w & 0xFF207C00) == 0x1E204000 && fty != 2 {
            let opc = w >> 15 & 63;
            return make_inst(
                w,
                src,
                vbit(rn),
                vbit(rd),
                0,
                pin_fl | MF_FP,
                MO_FP,
                ast::pick(opc == 3, 7u8, 2u8),
                rd as u8,
                NO_REG,
                rn as u8,
                NO_REG,
                fty as u8,
                0,
            );
        }
        if (w & 0xFF201FE0) == 0x1E201000 && fty <= 1 {
            return make_inst(
                w,
                src,
                0,
                vbit(rd),
                0,
                pin_fl | MF_FP,
                MO_FP,
                1,
                rd as u8,
                NO_REG,
                NO_REG,
                NO_REG,
                fty as u8,
                1,
            );
        }
        if (w & 0xFF200C00) == 0x1E200800 && fty != 2 {
            let opc = w >> 12 & 15;
            return make_inst(
                w,
                src,
                vbit(rn) | vbit(rm),
                vbit(rd),
                0,
                pin_fl | MF_FP,
                MO_FP,
                ast::pick(opc == 1, 8u8, 3u8),
                rd as u8,
                NO_REG,
                rn as u8,
                rm as u8,
                fty as u8,
                2,
            );
        }
        if (w & 0xFF20FC17) == 0x1E202000 && fty != 2 {
            let is_z = (w & 8) != 0;
            return make_inst(
                w,
                src,
                vbit(rn) | ast::pick(is_z, 0u64, vbit(rm)),
                0,
                0,
                pin_fl | MF_FP | MF_WFLAGS,
                MO_FP,
                2,
                NO_REG,
                NO_REG,
                rn as u8,
                ast::pick(is_z, NO_REG, rm as u8),
                fty as u8,
                3,
            );
        }
        if (w & 0xFF200C00) == 0x1E200C00 && fty != 2 {
            return make_inst(
                w,
                src,
                vbit(rn) | vbit(rm),
                vbit(rd),
                0,
                pin_fl | MF_FP | MF_RFLAGS,
                MO_CSEL,
                2,
                rd as u8,
                NO_REG,
                rn as u8,
                rm as u8,
                (w >> 12 & 15) as u8,
                1,
            );
        }
        if (w & 0xFF000000) == 0x1F000000 && fty != 2 {
            let ra = w >> 10 & 31;
            return make_inst(
                w,
                src,
                vbit(rn) | vbit(rm) | vbit(ra),
                vbit(rd),
                0,
                pin_fl | MF_FP,
                MO_FP,
                4,
                rd as u8,
                ra as u8,
                rn as u8,
                rm as u8,
                fty as u8,
                4,
            );
        }
        if (w & 0x7F3EFC00) == 0x1E260000 && fty <= 1 {
            let to_v = (w & 0x10000) != 0;
            let sf = (w & 0x80000000) != 0;
            if to_v {
                return make_inst(
                    w,
                    src,
                    gbit(rn, false),
                    vbit(rd),
                    0,
                    pin_fl | MF_FP | ast::pick(sf, MF_SF64, 0u16),
                    MO_FP,
                    2,
                    rd as u8,
                    NO_REG,
                    rn as u8,
                    NO_REG,
                    fty as u8,
                    5,
                );
            }
            return make_inst(
                w,
                src,
                vbit(rn),
                gbit(rd, false),
                0,
                pin_fl | ast::pick(sf, MF_SF64, 0u16),
                MO_FP,
                2,
                rd as u8,
                NO_REG,
                rn as u8,
                NO_REG,
                fty as u8,
                6,
            );
        }
        if (w & 0x7F3EFC00) == 0x1E220000 && fty <= 1 {
            let sf = (w & 0x80000000) != 0;
            return make_inst(
                w,
                src,
                gbit(rn, false),
                vbit(rd),
                0,
                pin_fl | MF_FP | ast::pick(sf, MF_SF64, 0u16),
                MO_FP,
                3,
                rd as u8,
                NO_REG,
                rn as u8,
                NO_REG,
                fty as u8,
                5,
            );
        }
        if (w & 0x7F3EFC00) == 0x1E380000 && fty <= 1 {
            let sf = (w & 0x80000000) != 0;
            return make_inst(
                w,
                src,
                vbit(rn),
                gbit(rd, false),
                0,
                pin_fl | ast::pick(sf, MF_SF64, 0u16),
                MO_FP,
                3,
                rd as u8,
                NO_REG,
                rn as u8,
                NO_REG,
                fty as u8,
                6,
            );
        }
        return fallback;
    }

    // Group 6: Advanced SIMD (NEON) vector arithmetic, permutes, and lane moves.
    if (w & 0x1E000000) == 0x0E000000 {
        let rd = w & 31;
        let rn = w >> 5 & 31;
        let rm = w >> 16 & 31;
        let q = (w & 0x40000000) != 0;
        if (w & 0xBFE0FC00) == 0x0EA01C00 && rn == rm {
            return make_inst(
                w,
                src,
                vbit(rn),
                vbit(rd),
                0,
                pin_fl | MF_FP | ast::pick(q, MF_SF64, 0u16),
                MO_MOV,
                1,
                rd as u8,
                NO_REG,
                rn as u8,
                NO_REG,
                0,
                2,
            );
        }
        if (w & 0x9F200400) == 0x0E200400 {
            let opc = w >> 11 & 31;
            let u = (w & 0x20000000) != 0;
            let sz = w >> 22 & 3;
            // MLA/MLS, FMLA/FMLS, SABA/UABA, and BSL/BIT/BIF read `rd` as an input.
            let reads_rd = opc == 0x0F || opc == 0x12 || opc == 0x19 || u && opc == 0x03 && sz != 0;
            return make_inst(
                w,
                src,
                vbit(rn) | vbit(rm) | ast::pick(reads_rd, vbit(rd), 0u64),
                vbit(rd),
                0,
                pin_fl | MF_FP | ast::pick(q, MF_SF64, 0u16),
                MO_FP,
                3,
                rd as u8,
                NO_REG,
                rn as u8,
                rm as u8,
                0,
                7,
            );
        }
        if (w & 0x9F3E0C00) == 0x0E200800 {
            let opc = w >> 12 & 31;
            // `sadalp`/`uadalp` accumulate into `rd`; `Q=1` narrowing `*2` variants preserve low 64 bits of `rd`.
            let reads_rd = opc == 0x06 || q && (opc == 0x12 || opc == 0x14 || opc == 0x16);
            return make_inst(
                w,
                src,
                vbit(rn) | ast::pick(reads_rd, vbit(rd), 0u64),
                vbit(rd),
                0,
                pin_fl | MF_FP | ast::pick(q, MF_SF64, 0u16),
                MO_FP,
                2,
                rd as u8,
                NO_REG,
                rn as u8,
                NO_REG,
                0,
                8,
            );
        }
        if (w & 0xBF3FFC00) == 0x0E31B800 {
            return make_inst(
                w,
                src,
                vbit(rn),
                vbit(rd),
                0,
                pin_fl | MF_FP,
                MO_FP,
                3,
                rd as u8,
                NO_REG,
                rn as u8,
                NO_REG,
                0,
                8,
            );
        }
        if (w & 0xFFF8FC00) == 0x6F00E400 {
            return make_inst(
                w,
                src,
                0,
                vbit(rd),
                0,
                pin_fl | MF_FP | MF_SF64,
                MO_FP,
                1,
                rd as u8,
                NO_REG,
                NO_REG,
                NO_REG,
                0,
                9,
            );
        }
        return fallback;
    }

    return fallback;
}

pub(module) const fn mem_disjoint_fp(a: u32, b: u32, fp_delta: i32) bool {
    let (oa, rna, offa, sza) = decode_mem_span(a);
    if !oa {
        return false;
    }
    let (ob, rnb, offb, szb) = decode_mem_span(b);
    if !ob {
        return false;
    }
    if rna == rnb {
        return offa + sza <= offb || offb + szb <= offa;
    }
    if fp_delta > 0 {
        if rna == a::FP && rnb == a::SP {
            let sa = offa + fp_delta;
            return sa + sza <= offb || offb + szb <= sa;
        }
        if rna == a::SP && rnb == a::FP {
            let sb = offb + fp_delta;
            return offa + sza <= sb || sb + szb <= offa;
        }
    }
    return false;
}

pub(module) const fn span_disjoint(rn1: u32, off1: i32, sz1: i32, w2: u32) bool {
    let (ob, rnb, offb, szb) = decode_mem_span(w2);
    if !ob || rnb != rn1 {
        return false;
    }
    return off1 + sz1 <= offb || offb + szb <= off1;
}

pub(module) const fn kill_copy_reg(copy_of: &mut [u8; 32], copy_roots: &mut u32, r: u32) {
    if r >= 31 {
        return;
    }
    copy_of[r as usize] = NO_REG;
    let bit = 1u32 << r;
    if (*copy_roots & bit) == 0 {
        return;
    }
    *copy_roots &= ~bit;
    let mut new_root: u8 = NO_REG;
    let mut has_child = false;
    for k in 0..31usize {
        if copy_of[k] == r as u8 {
            if new_root == NO_REG {
                new_root = k as u8;
                copy_of[k] = NO_REG;
            } else {
                copy_of[k] = new_root;
                has_child = true;
            }
        }
    }
    if has_child {
        *copy_roots |= 1u32 << new_root as u32;
    }
}

pub(module) const fn root_of(copy_of: &[u8; 32], r: u32) u32 {
    if r >= 31 {
        return r;
    }
    let c = copy_of[r as usize];
    return ast::pick(c != NO_REG, c, r);
}

pub(module) const fn kill_copy32_reg(copy32: &mut [u8; 32], copy32_srcs: &mut u32, r: u32) {
    if r >= 31 {
        return;
    }
    copy32[r as usize] = NO_REG;
    let bit = 1u32 << r;
    if (*copy32_srcs & bit) == 0 {
        return;
    }
    *copy32_srcs &= ~bit;
    for k in 0..31usize {
        if copy32[k] == r as u8 {
            copy32[k] = NO_REG;
        }
    }
}

pub(module) const fn reg_dead_after(insts: &Vector<MInst>, j: usize, hi: usize, rbit: u64, live_at_hi: u64) bool {
    let mut used = false;
    let mut ovw = false;
    for k in j + 1..hi {
        let mk = insts[k];
        if (mk.fl & MF_DEAD) != 0 {
            continue;
        }
        if (mk.rd & rbit) != 0 {
            used = true;
            break;
        }
        if (mk.wr & rbit) != 0 {
            ovw = true;
            break;
        }
    }
    return !used && (ovw || (live_at_hi & rbit) == 0);
}

pub(module) const fn is_redundant_same_store(
    mj: MInst,
    is_pair: bool,
    m1: u32,
    rn1: u32,
    off1: i32,
    sz1: i32,
    r1a: u32,
    r1b: u32,
    alive_a: bool,
    alive_b: bool,
) bool {
    if (mj.fl & (MF_STORE | MF_WB | MF_VOL)) != MF_STORE {
        return false;
    }
    let (sok2, sm2, sload2, srt2, srn2, soff2) = decode_single_ldst(mj.w);
    if sok2 && !sload2 && sm2 == m1 && srn2 == rn1 && (alive_a && soff2 == off1 && srt2 == r1a || alive_b && soff2 == off1 + sz1 && srt2 == r1b) {
        return true;
    }
    if is_pair && alive_a && alive_b {
        let (pok2, pm2, pload2, pr1, pr2, prn2, poff2) = decode_pair_ldst(mj.w);
        if pok2 && !pload2 && pm2 == m1 && prn2 == rn1 && poff2 == off1 && pr1 == r1a && pr2 == r1b {
            return true;
        }
    }
    return false;
}

const fn movz_imm_zbits(w: u32) u8 {
    let v = w >> 5 & 0xFFFF;
    if v <= 1 {
        return 1;
    }
    if v <= 0xFF {
        return 8;
    }
    return 16;
}

const fn orr_eor_imm_zbits(w: u32, zn: u8, sf64: bool) u8 {
    if zn != 0 && zn <= 16 {
        let (ok, mask) = a::logical_imm_value(w >> 10 & 0x1FFF, sf64);
        if ok {
            if zn == 1 && mask <= 1 {
                return 1;
            }
            if zn <= 8 && mask <= 0xFF {
                return 8;
            }
            if zn <= 16 && mask <= 0xFFFF {
                return 16;
            }
        }
    }
    return 0;
}

pub(module) const fn inst_zbits(mi: MInst, zbits: &[u8; 32]) u8 {
    let w = mi.w;
    if mi.op == MO_LDR || mi.op == MO_LDP {
        if (mi.fl & MF_FP) != 0 {
            return 0;
        }
        if mi.sz == a::M_B as u8 {
            return 8;
        }
        if mi.sz == a::M_H as u8 {
            return 16;
        }
        if mi.sz == a::M_W as u8 {
            return 32;
        }
        return 0;
    }
    if (mi.fl & MF_FP) != 0 {
        return 0;
    }
    if (mi.fl & MF_SF64) == 0 {
        if mi.op == MO_BITF && mi.sub == 2 {
            let immr = w >> 16 & 31;
            let imms = w >> 10 & 31;
            if imms >= immr {
                let ew = imms - immr + 1;
                if ew == 1 {
                    return 1;
                }
                if ew <= 8 {
                    return 8;
                }
                if ew <= 16 {
                    return 16;
                }
            }
        }
        if mi.op == MO_MOVK && mi.sub == 2 && mi.sz == 0 {
            return movz_imm_zbits(w);
        }
        if mi.op == MO_CSEL {
            if (w & 0x7FFF0FE0) == 0x1A9F07E0 {
                return 1;
            }
            if (w & 0x7FE00C00) == 0x1A800000 {
                let rn = w >> 5 & 31;
                let rm = w >> 16 & 31;
                let zn = if rn == 31 {
                    1u8
                } else {
                    zbits[rn as usize]
                };
                let zm = if rm == 31 {
                    1u8
                } else {
                    zbits[rm as usize]
                };
                if zn != 0 && zm != 0 && zn <= 32 && zm <= 32 {
                    return ast::pick(zn > zm, zn, zm);
                }
            }
            if (w & 0x7FE00C00) == 0x1A800400 {
                let rn = w >> 5 & 31;
                let rm = w >> 16 & 31;
                if rm == 31 {
                    let zn = if rn == 31 {
                        1u8
                    } else {
                        zbits[rn as usize]
                    };
                    if zn != 0 && zn <= 32 {
                        return zn;
                    }
                }
            }
        }
        if mi.op == MO_ALU_REG && (w & 0x9F20FC00) == 0x0A000000 {
            let opc = w >> 29 & 3;
            let rn = w >> 5 & 31;
            let rm = w >> 16 & 31;
            let zn = if rn == 31 {
                1u8
            } else {
                zbits[rn as usize]
            };
            let zm = if rm == 31 {
                1u8
            } else {
                zbits[rm as usize]
            };
            if opc == 0 {
                if zn != 0 && zm != 0 {
                    return ast::pick(zn < zm, zn, zm);
                }
                if zn != 0 && zn <= 16 {
                    return zn;
                }
                if zm != 0 && zm <= 16 {
                    return zm;
                }
            } else if (opc == 1 || opc == 2) && zn != 0 && zm != 0 && zn <= 16 && zm <= 16 {
                return ast::pick(zn > zm, zn, zm);
            }
        }
        if mi.op == MO_ALU_IMM && mi.sub == 2 && (mi.sz == 0 || mi.sz == 3) {
            let (ok, mask) = a::logical_imm_value(w >> 10 & 0x1FFF, false);
            if ok {
                if mask <= 1 {
                    return 1;
                }
                if mask <= 0xFF {
                    return 8;
                }
                if mask <= 0xFFFF {
                    return 16;
                }
            }
        }
        if mi.op == MO_ALU_IMM && mi.sub == 2 && (mi.sz == 1 || mi.sz == 2) && mi.rn < 31 {
            let z = orr_eor_imm_zbits(w, zbits[mi.rn as usize], false);
            if z != 0 {
                return z;
            }
        }
        if mi.op == MO_MOV {
            if mi.rm == 31 {
                return 1;
            }
            if mi.rm < 31 {
                let z = zbits[mi.rm as usize];
                if z != 0 && z <= 32 {
                    return z;
                }
            }
        }
        return 32;
    }
    if mi.op == MO_CSEL && (w & 0xFFFF0FE0) == 0x9A9F07E0 {
        return 1;
    }
    if mi.op == MO_MOV && mi.rm < 31 {
        return zbits[mi.rm as usize];
    }
    if mi.op == MO_MOV && mi.rm == 31 {
        return 1;
    }
    if mi.op == MO_MOVK && mi.sub == 2 && mi.sz == 0 {
        return movz_imm_zbits(w);
    }
    if mi.op == MO_ALU_IMM && mi.sub == 2 && (mi.sz == 0 || mi.sz == 3) {
        let (ok, mask) = a::logical_imm_value(w >> 10 & 0x1FFF, true);
        if ok {
            if mask <= 1 {
                return 1;
            }
            if mask <= 0xFF {
                return 8;
            }
            if mask <= 0xFFFF {
                return 16;
            }
            if mask <= 0xFFFFFFFF {
                return 32;
            }
        }
    }
    if mi.op == MO_ALU_IMM && mi.sub == 2 && (mi.sz == 1 || mi.sz == 2) && mi.rn < 31 {
        let z = orr_eor_imm_zbits(w, zbits[mi.rn as usize], true);
        if z != 0 {
            return z;
        }
    }
    if mi.op == MO_BITF && mi.sub == 2 {
        let immr = w >> 16 & 63;
        let imms = w >> 10 & 63;
        if imms >= immr {
            let ew = imms - immr + 1;
            if ew == 1 {
                return 1;
            }
            if ew <= 8 {
                return 8;
            }
            if ew <= 16 {
                return 16;
            }
            if ew <= 32 {
                return 32;
            }
        }
    }
    if mi.op == MO_CSEL {
        if (w & 0x7FE00C00) == 0x1A800000 {
            let rn = w >> 5 & 31;
            let rm = w >> 16 & 31;
            let zn = if rn == 31 {
                1u8
            } else {
                zbits[rn as usize]
            };
            let zm = if rm == 31 {
                1u8
            } else {
                zbits[rm as usize]
            };
            if zn != 0 && zm != 0 {
                return ast::pick(zn > zm, zn, zm);
            }
        }
    }
    if mi.op == MO_DP1 && (mi.sz == a::DP1_CLZ as u8 || mi.sz == a::DP1_CTZ as u8 || mi.sz == a::DP1_CNT as u8) {
        return 8;
    }
    return 0;
}

pub(module) const fn writes_zero64(mi: MInst, zero_mask: u32) bool {
    if (mi.fl & MF_FP) != 0 || mi.dst >= 31 {
        return false;
    }
    let w = mi.w;
    if mi.op == MO_MOVK && mi.sub == 2 && (w >> 5 & 0xFFFF) == 0 {
        return true;
    }
    if mi.op == MO_MOV && (w & 0x7FE0FFE0) == 0x2A0003E0 {
        let rm = w >> 16 & 31;
        return rm == 31 || (zero_mask & 1u32 << rm) != 0;
    }
    if mi.op == MO_ALU_REG && mi.sub == 0 && mi.sz == 2 && mi.rn == mi.rm && mi.imm == 0 && (w >> 22 & 3) == 0 {
        return true;
    }
    return false;
}

pub(module) const fn sub_reg(copy_of: &[u8; 32], copy32: &[u8; 32], r: u32, only32: bool) u32 {
    if r >= 31 {
        return r;
    }
    let c64 = copy_of[r as usize];
    if c64 != NO_REG {
        return c64;
    }
    if only32 {
        let c32 = copy32[r as usize];
        if c32 != NO_REG {
            return c32;
        }
    }
    return r;
}

pub(module) const fn forward_operands(mi: MInst, copy_of: &[u8; 32], copy32: &[u8; 32], zero_mask: u32) (bool, u32) {
    if (mi.fl & (MF_PIN | MF_WB)) != 0 {
        return (false, mi.w);
    }
    let mut w = mi.w;
    let sf64 = (mi.fl & MF_SF64) != 0;
    let only32 = !sf64;
    let op = mi.op;

    if op == MO_MOV && (mi.fl & MF_FP) == 0 {
        if (w & 0x7FE0FFE0) == 0x2A0003E0 {
            let rm = w >> 16 & 31;
            let mut nr = sub_reg(copy_of, copy32, rm, only32);
            if nr < 31 && (zero_mask & 1u32 << nr) != 0 {
                nr = a::ZR;
            }
            if nr != rm {
                w = w & ~(0x1Fu32 << 16) | nr << 16;
                return (true, w);
            }
        } else if (w & 0x7FC00000) == 0x11000000 {
            let rn = w >> 5 & 31;
            let nr = sub_reg(copy_of, copy32, rn, false);
            if nr != rn {
                w = w & ~(0x1Fu32 << 5) | nr << 5;
                return (true, w);
            }
        }
        return (false, w);
    }

    if op == MO_ALU_IMM {
        let rn = w >> 5 & 31;
        let nr = sub_reg(copy_of, copy32, rn, only32);
        if nr != rn {
            w = w & ~(0x1Fu32 << 5) | nr << 5;
            return (true, w);
        }
        return (false, w);
    }

    if op == MO_ALU_REG {
        let rn = w >> 5 & 31;
        let rm = w >> 16 & 31;
        let mut nrn = sub_reg(copy_of, copy32, rn, only32);
        let mut nrm = sub_reg(copy_of, copy32, rm, only32);
        if nrn < 31 && (zero_mask & 1u32 << nrn) != 0 {
            nrn = a::ZR;
        }
        if nrm < 31 && (zero_mask & 1u32 << nrm) != 0 {
            nrm = a::ZR;
        }
        if nrn != rn || nrm != rm {
            w = w & ~(0x1Fu32 << 5) & ~(0x1Fu32 << 16) | nrn << 5 | nrm << 16;
            return (true, w);
        }
        return (false, w);
    }

    if op == MO_ALU_EXT {
        let rn = w >> 5 & 31;
        let rm = w >> 16 & 31;
        let nrn = sub_reg(copy_of, copy32, rn, only32);
        let opt3 = mi.sub & 3;
        let nrm = sub_reg(copy_of, copy32, rm, opt3 <= 2);
        if nrn != rn || nrm != rm {
            w = w & ~(0x1Fu32 << 5) & ~(0x1Fu32 << 16) | nrn << 5 | nrm << 16;
            return (true, w);
        }
        return (false, w);
    }

    if op == MO_BITF && mi.sub != 1 {
        let rn = w >> 5 & 31;
        let nr = sub_reg(copy_of, copy32, rn, only32);
        if nr != rn {
            w = w & ~(0x1Fu32 << 5) | nr << 5;
            return (true, w);
        }
        return (false, w);
    }

    if op == MO_EXTR || op == MO_DP2 || op == MO_CSEL && (mi.fl & MF_FP) == 0 {
        let rn = w >> 5 & 31;
        let rm = w >> 16 & 31;
        let nrn = sub_reg(copy_of, copy32, rn, only32);
        let nrm = sub_reg(copy_of, copy32, rm, only32);
        if nrn != rn || nrm != rm {
            w = w & ~(0x1Fu32 << 5) & ~(0x1Fu32 << 16) | nrn << 5 | nrm << 16;
            return (true, w);
        }
        return (false, w);
    }

    if op == MO_CCMP {
        let rn = w >> 5 & 31;
        let nrn = sub_reg(copy_of, copy32, rn, only32);
        let mut ch = nrn != rn;
        w = w & ~(0x1Fu32 << 5) | nrn << 5;
        if mi.rm != NO_REG {
            let rm = w >> 16 & 31;
            let nrm = sub_reg(copy_of, copy32, rm, only32);
            if nrm != rm {
                w = w & ~(0x1Fu32 << 16) | nrm << 16;
                ch = true;
            }
        }
        return (ch, w);
    }

    if op == MO_DP1 {
        let rn = w >> 5 & 31;
        let nr = sub_reg(copy_of, copy32, rn, only32);
        if nr != rn {
            w = w & ~(0x1Fu32 << 5) | nr << 5;
            return (true, w);
        }
        return (false, w);
    }

    if op == MO_MUL {
        let rn = w >> 5 & 31;
        let rm = w >> 16 & 31;
        let mul32 = !sf64 && mi.sz == 0;
        let nrn = sub_reg(copy_of, copy32, rn, mul32);
        let nrm = sub_reg(copy_of, copy32, rm, mul32);
        let mut ch = nrn != rn || nrm != rm;
        w = w & ~(0x1Fu32 << 5) & ~(0x1Fu32 << 16) | nrn << 5 | nrm << 16;
        if mi.dst2 != NO_REG && mi.dst2 < 31 {
            let ra = mi.dst2 as u32;
            let nra = sub_reg(copy_of, copy32, ra, mul32);
            if nra != ra {
                w = w & ~(0x1Fu32 << 10) | nra << 10;
                ch = true;
            }
        }
        return (ch, w);
    }

    if op == MO_LDR {
        let rn = w >> 5 & 31;
        let nrn = sub_reg(copy_of, copy32, rn, false);
        let mut ch = nrn != rn;
        w = w & ~(0x1Fu32 << 5) | nrn << 5;
        if mi.sub == MS_REG {
            let rm = w >> 16 & 31;
            let nrm = sub_reg(copy_of, copy32, rm, false);
            if nrm != rm {
                w = w & ~(0x1Fu32 << 16) | nrm << 16;
                ch = true;
            }
        }
        return (ch, w);
    }

    if op == MO_STR {
        let rn = w >> 5 & 31;
        let nrn = sub_reg(copy_of, copy32, rn, false);
        let mut ch = nrn != rn;
        w = w & ~(0x1Fu32 << 5) | nrn << 5;
        if (mi.fl & MF_FP) == 0 {
            let rt = w & 31;
            let st32 = mi.sz <= a::M_W as u8;
            let mut nrt = sub_reg(copy_of, copy32, rt, st32);
            if nrt < 31 && (zero_mask & 1u32 << nrt) != 0 {
                nrt = a::ZR;
            }
            if nrt != rt {
                w = w & ~0x1Fu32 | nrt;
                ch = true;
            }
        }
        if mi.sub == MS_REG {
            let rm = w >> 16 & 31;
            let nrm = sub_reg(copy_of, copy32, rm, false);
            if nrm != rm {
                w = w & ~(0x1Fu32 << 16) | nrm << 16;
                ch = true;
            }
        }
        return (ch, w);
    }

    if op == MO_LDP {
        let rn = w >> 5 & 31;
        let nrn = sub_reg(copy_of, copy32, rn, false);
        if nrn != rn {
            w = w & ~(0x1Fu32 << 5) | nrn << 5;
            return (true, w);
        }
        return (false, w);
    }

    if op == MO_STP {
        let rn = w >> 5 & 31;
        let nrn = sub_reg(copy_of, copy32, rn, false);
        let mut ch = nrn != rn;
        w = w & ~(0x1Fu32 << 5) | nrn << 5;
        if (mi.fl & MF_FP) == 0 {
            let st32 = mi.sz == a::M_W as u8;
            let rt1 = w & 31;
            let rt2 = w >> 10 & 31;
            let mut nr1 = sub_reg(copy_of, copy32, rt1, st32);
            let mut nr2 = sub_reg(copy_of, copy32, rt2, st32);
            if nr1 < 31 && (zero_mask & 1u32 << nr1) != 0 {
                nr1 = a::ZR;
            }
            if nr2 < 31 && (zero_mask & 1u32 << nr2) != 0 {
                nr2 = a::ZR;
            }
            if nr1 != rt1 || nr2 != rt2 {
                w = w & ~0x1Fu32 & ~(0x1Fu32 << 10) | nr1 | nr2 << 10;
                ch = true;
            }
        }
        return (ch, w);
    }

    if op == MO_FP && mi.sub == 5 {
        let rn = w >> 5 & 31;
        let nr = sub_reg(copy_of, copy32, rn, only32);
        if nr != rn {
            w = w & ~(0x1Fu32 << 5) | nr << 5;
            return (true, w);
        }
    }

    return (false, w);
}

pub(module) const fn rewrite_reg_reads(mk: MInst, from_r: u32, to_r: u32) (bool, u32) {
    if from_r >= 31 || to_r >= 31 || from_r == to_r {
        return (false, mk.w);
    }
    let fbit = gbit(from_r, false);
    if (mk.rd & fbit) == 0 {
        return (false, mk.w);
    }
    if mk.op == MO_BR {
        if (mk.sub == 2 || mk.sub == 3) && (mk.w & 31) == from_r {
            return (true, mk.w & ~31u32 | to_r);
        }
        return (false, mk.w);
    }
    if (mk.fl & (MF_PIN | MF_CALL | MF_WB)) != 0 {
        return (false, mk.w);
    }
    let mut co: [u8; 32] = [NO_REG; 32];
    let c32: [u8; 32] = [NO_REG; 32];
    co[from_r as usize] = to_r as u8;
    let (fwd, fw) = forward_operands(mk, &co, &c32, 0);
    if !fwd {
        return (false, mk.w);
    }
    if (decode_minst(fw, mk.src, false).rd & fbit) != 0 {
        return (false, mk.w);
    }
    return (true, fw);
}

pub(module) const fn rewrite_fp_reg_reads(mk: MInst, from_v: u32, to_v: u32) (bool, u32) {
    if from_v >= 32 || to_v >= 32 || from_v == to_v {
        return (false, mk.w);
    }
    let fbit = vbit(from_v);
    if (mk.rd & fbit) == 0 || (mk.fl & (MF_PIN | MF_CALL | MF_WB)) != 0 {
        return (false, mk.w);
    }
    let mut w = mk.w;
    if mk.op == MO_STR && (mk.fl & MF_FP) != 0 {
        if (w & 31) == from_v {
            w = w & ~31u32 | to_v;
        }
    } else if mk.op == MO_STP && (mk.fl & MF_FP) != 0 {
        if (w & 31) == from_v {
            w = w & ~31u32 | to_v;
        }
        if (w >> 10 & 31) == from_v {
            w = w & ~(31u32 << 10) | to_v << 10;
        }
    } else if mk.op == MO_MOV && (mk.fl & MF_FP) != 0 {
        if (w >> 5 & 31) == from_v {
            w = w & ~(31u32 << 5) | to_v << 5;
        }
        if (w & 0xBFE0FC00) == 0x0EA01C00 && (w >> 16 & 31) == from_v {
            w = w & ~(31u32 << 16) | to_v << 16;
        }
    } else if mk.op == MO_FP && mk.sub != 5 {
        if (w >> 5 & 31) == from_v {
            w = w & ~(31u32 << 5) | to_v << 5;
        }
        if mk.rm != NO_REG && (w >> 16 & 31) == from_v {
            w = w & ~(31u32 << 16) | to_v << 16;
        }
        if mk.dst2 != NO_REG && (w >> 10 & 31) == from_v {
            w = w & ~(31u32 << 10) | to_v << 10;
        }
    } else {
        return (false, mk.w);
    }
    if w == mk.w {
        return (false, mk.w);
    }
    let dec = decode_minst(w, mk.src, false);
    if (dec.rd & fbit) != 0 || (dec.rd & vbit(to_v)) == 0 || dec.wr != mk.wr {
        return (false, mk.w);
    }
    return (true, w);
}

pub(module) const fn decode_mov_const(mi: MInst) (u8, u64, u32) {
    if (mi.fl & (MF_PIN | MF_FP | MF_WFLAGS)) != 0 || mi.dst >= 31 {
        return (0, 0, 0);
    }
    let sf = (mi.fl & MF_SF64) != 0;
    if mi.op == MO_MOVK {
        let imm16 = (mi.w >> 5 & 0xFFFF) as u64;
        let hw = mi.w >> 21 & 3;
        if !sf && hw >= 2 {
            return (0, 0, 0);
        }
        let sh = hw * 16;
        if mi.sub == 2 {
            return (1, imm16 << sh as u64, sh);
        }
        if mi.sub == 0 {
            let mut v = ~(imm16 << sh as u64);
            if !sf {
                v &= 0xFFFFFFFFu64;
            }
            return (1, v, sh);
        }
        if mi.sub == 3 {
            return (2, imm16, sh);
        }
    } else if mi.op == MO_ALU_IMM && mi.sub == 2 && mi.sz == 1 && mi.rn == 31 {
        let (ok, mut v) = a::logical_imm_value(mi.w >> 10 & 0x1FFF, sf);
        if ok {
            if !sf {
                v &= 0xFFFFFFFFu64;
            }
            return (1, v, 0);
        }
    }
    return (0, 0, 0);
}

pub(module) const fn kill_vcopy_reg(vcopy_of: &mut [u8; 32], vcopy_w: &mut [u8; 32], r: u32) {
    vcopy_of[r as usize] = NO_REG;
    vcopy_w[r as usize] = 0;
    for k in 0..32usize {
        if vcopy_of[k] == r as u8 {
            vcopy_of[k] = NO_REG;
            vcopy_w[k] = 0;
        }
    }
}

pub(module) const fn vsub_reg(vcopy_of: &[u8; 32], vcopy_w: &[u8; 32], r: u32, req_w: u8) u32 {
    let mut cur = r;
    for _ in 0..4u32 {
        let p = vcopy_of[cur as usize];
        if p >= 32 || vcopy_w[cur as usize] < req_w {
            break;
        }
        cur = p;
    }
    return cur;
}

pub(module) const fn forward_fp_operands(mi: MInst, vcopy_of: &[u8; 32], vcopy_w: &[u8; 32]) (bool, u32) {
    let mut w = mi.w;
    let mut ch = false;
    if mi.op == MO_MOV && (mi.fl & MF_FP) != 0 {
        if mi.sub == 1 {
            let rn = w >> 5 & 31;
            let req_w: u8 = ast::pick((mi.fl & MF_SF64) != 0, 2u8, 1u8);
            let nr = vsub_reg(vcopy_of, vcopy_w, rn, req_w);
            if nr != rn {
                w = w & ~(31u32 << 5) | nr << 5;
                ch = true;
            }
        } else if mi.sub == 2 {
            let rn = w >> 5 & 31;
            let req_w: u8 = ast::pick((mi.fl & MF_SF64) != 0, 3u8, 2u8);
            let nr = vsub_reg(vcopy_of, vcopy_w, rn, req_w);
            if nr != rn {
                w = w & ~(31u32 << 5) & ~(31u32 << 16) | nr << 5 | nr << 16;
                ch = true;
            }
        }
        return (ch, w);
    }
    if mi.op == MO_FP {
        if (mi.sub == 0 || mi.sub == 6) && mi.sz <= 1 {
            let rn = w >> 5 & 31;
            let req_w: u8 = ast::pick(mi.sz == 1, 2u8, 1u8);
            let nr = vsub_reg(vcopy_of, vcopy_w, rn, req_w);
            if nr != rn {
                w = w & ~(31u32 << 5) | nr << 5;
                ch = true;
            }
        } else if (mi.sub == 2 || mi.sub == 3) && mi.sz <= 1 {
            let req_w: u8 = ast::pick(mi.sz == 1, 2u8, 1u8);
            let rn = w >> 5 & 31;
            let nr = vsub_reg(vcopy_of, vcopy_w, rn, req_w);
            if nr != rn {
                w = w & ~(31u32 << 5) | nr << 5;
                ch = true;
            }
            if mi.rm != NO_REG {
                let rm = w >> 16 & 31;
                let nm = vsub_reg(vcopy_of, vcopy_w, rm, req_w);
                if nm != rm {
                    w = w & ~(31u32 << 16) | nm << 16;
                    ch = true;
                }
            }
        } else if mi.sub == 4 && mi.sz <= 1 {
            let req_w: u8 = ast::pick(mi.sz == 1, 2u8, 1u8);
            let rn = w >> 5 & 31;
            let nr = vsub_reg(vcopy_of, vcopy_w, rn, req_w);
            if nr != rn {
                w = w & ~(31u32 << 5) | nr << 5;
                ch = true;
            }
            let rm = w >> 16 & 31;
            let nm = vsub_reg(vcopy_of, vcopy_w, rm, req_w);
            if nm != rm {
                w = w & ~(31u32 << 16) | nm << 16;
                ch = true;
            }
            let ra = w >> 10 & 31;
            let na = vsub_reg(vcopy_of, vcopy_w, ra, req_w);
            if na != ra {
                w = w & ~(31u32 << 10) | na << 10;
                ch = true;
            }
        } else if mi.sub == 7 {
            let rn = w >> 5 & 31;
            let nr = vsub_reg(vcopy_of, vcopy_w, rn, 3u8);
            if nr != rn {
                w = w & ~(31u32 << 5) | nr << 5;
                ch = true;
            }
            let rm = w >> 16 & 31;
            let nm = vsub_reg(vcopy_of, vcopy_w, rm, 3u8);
            if nm != rm {
                w = w & ~(31u32 << 16) | nm << 16;
                ch = true;
            }
        } else if mi.sub == 8 {
            let rn = w >> 5 & 31;
            let nr = vsub_reg(vcopy_of, vcopy_w, rn, 3u8);
            if nr != rn {
                w = w & ~(31u32 << 5) | nr << 5;
                ch = true;
            }
        }
        return (ch, w);
    }
    if mi.op == MO_CSEL && (mi.fl & MF_FP) != 0 {
        let fty = w >> 22 & 3;
        if fty <= 1 {
            let req_w: u8 = ast::pick(fty == 1, 2u8, 1u8);
            let rn = w >> 5 & 31;
            let nr = vsub_reg(vcopy_of, vcopy_w, rn, req_w);
            if nr != rn {
                w = w & ~(31u32 << 5) | nr << 5;
                ch = true;
            }
            let rm = w >> 16 & 31;
            let nm = vsub_reg(vcopy_of, vcopy_w, rm, req_w);
            if nm != rm {
                w = w & ~(31u32 << 16) | nm << 16;
                ch = true;
            }
        }
        return (ch, w);
    }
    if (mi.op == MO_STR || mi.op == MO_STP) && (mi.fl & MF_FP) != 0 {
        let req_w: u8 = if mi.sz == a::M_VS as u8 {
            1u8
        } else if mi.sz == a::M_VD as u8 {
            2u8
        } else if mi.sz == a::M_VQ as u8 {
            3u8
        } else {
            4u8
        };
        if req_w <= 3 {
            let rt1 = w & 31;
            let n1 = vsub_reg(vcopy_of, vcopy_w, rt1, req_w);
            if n1 != rt1 {
                w = w & ~31u32 | n1;
                ch = true;
            }
            if mi.op == MO_STP {
                let rt2 = w >> 10 & 31;
                let n2 = vsub_reg(vcopy_of, vcopy_w, rt2, req_w);
                if n2 != rt2 {
                    w = w & ~(31u32 << 10) | n2 << 10;
                    ch = true;
                }
            }
        }
    }
    return (ch, w);
}

pub(module) const fn flags_dead_from(insts: &Vector<MInst>, flags: []u8, start: usize, allow_target_end: bool) bool {
    let n = insts.len();
    let lim = (start + 32).min(n);
    let mut k = start;
    while k < lim {
        let mk = insts[k];
        if (mk.fl & MF_DEAD) != 0 {
            k += 1;
            continue;
        }
        if (flags[k] & 32) != 0 {
            return true;
        }
        if (mk.fl & MF_RFLAGS) != 0 {
            return false;
        }
        if (mk.fl & (MF_WFLAGS | MF_CALL)) != 0 {
            return true;
        }
        if mk.op == MO_BR {
            if mk.sub == 0 || mk.sub == 6 || mk.sub == 7 {
                return true;
            }
            if (mk.sub == 2 || mk.sub == 3) && (flags[k] & 4) != 0 {
                k += 1;
                continue;
            }
            return false;
        }
        if (mk.fl & MF_PIN) != 0 && mk.op == MO_OTHER {
            return false;
        }
        k += 1;
    }
    return k == n && allow_target_end;
}

pub(module) const fn flags_dead_after_bcond(insts: &Vector<MInst>, flags: []u8, br_idx: usize) bool {
    if !flags_dead_from(insts, flags, br_idx + 1, true) {
        return false;
    }
    if (flags[br_idx] & 4) != 0 {
        return true;
    }
    let bw = insts[br_idx].w;
    let off_w = sext(bw >> 5 & 0x7FFFF, 19) as i64;
    let tgt = br_idx as i64 + off_w;
    if tgt < 0 || tgt >= insts.len() as i64 {
        return false;
    }
    return flags_dead_from(insts, flags, tgt as usize, false);
}

pub(module) const fn branch_target(insts: &Vector<MInst>, flags: []u8, fix_tgt: []u32, br_idx: usize) usize {
    let n = insts.len();
    if (flags[br_idx] & 4) != 0 {
        if br_idx < fix_tgt.len() {
            let t = fix_tgt[br_idx] as usize;
            if t <= n {
                return t;
            }
        }
        return 0xFFFFFFFF;
    }
    let m = insts[br_idx];
    let w = m.w;
    let off_w: i64 = if m.sub == 0 {
        sext(w & 0x3FFFFFF, 26)
    } else if m.sub == 1 || m.sub == 2 {
        sext(w >> 5 & 0x7FFFF, 19)
    } else if m.sub == 3 {
        sext(w >> 5 & 0x3FFF, 14)
    } else {
        return 0xFFFFFFFF;
    };
    let tgt = br_idx as i64 + off_w;
    if tgt < 0 || tgt >= n as i64 {
        return 0xFFFFFFFF;
    }
    return tgt as usize;
}

const fn reg_dead_from_d(
    insts: &Vector<MInst>,
    flags: []u8,
    fix_tgt: []u32,
    start: usize,
    rbit: u64,
    dead_at_ret: u64,
    can_fork: bool,
) bool {
    let n = insts.len();
    let mut k = start;
    let mut hops: u32 = 0;
    let lim: u32 = ast::pick(can_fork, 32u32, 16u32);
    for _ in 0..lim {
        if k >= n {
            return (rbit & dead_at_ret) != 0;
        }
        let mk = insts[k];
        if (mk.fl & MF_DEAD) != 0 {
            k += 1;
            continue;
        }
        if (flags[k] & 32) != 0 {
            return true;
        }
        if (mk.rd & rbit) != 0 {
            return false;
        }
        if (mk.wr & rbit) != 0 {
            return true;
        }
        if (mk.fl & MF_CALL) != 0 {
            return false;
        }
        if mk.op == MO_BR {
            if mk.sub == 6 {
                return (rbit & dead_at_ret) != 0;
            }
            if mk.sub == 0 && hops < 2 {
                let tgt = branch_target(insts, flags, fix_tgt, k);
                if tgt <= n {
                    k = tgt;
                    hops += 1;
                    continue;
                }
            }
            if mk.sub == 1 || mk.sub == 2 || mk.sub == 3 {
                let tgt = branch_target(insts, flags, fix_tgt, k);
                if tgt <= n {
                    if can_fork {
                        return reg_dead_from_d(insts, flags, fix_tgt, k + 1, rbit, dead_at_ret, false) && reg_dead_from_d(
                            insts,
                            flags,
                            fix_tgt,
                            tgt,
                            rbit,
                            dead_at_ret,
                            false,
                        );
                    }
                    if tgt < n && (flags[tgt] & 32) != 0 {
                        k += 1;
                        continue;
                    }
                }
            }
            return false;
        }
        if (mk.fl & MF_PIN) != 0 && mk.op == MO_OTHER {
            return false;
        }
        k += 1;
    }
    return false;
}

pub(module) const fn reg_dead_from(
    insts: &Vector<MInst>,
    flags: []u8,
    fix_tgt: []u32,
    start: usize,
    rbit: u64,
    dead_at_ret: u64,
) bool {
    return reg_dead_from_d(insts, flags, fix_tgt, start, rbit, dead_at_ret, true);
}

pub(package) const fn reg_dead_at(
    insts: &Vector<MInst>,
    flags: []u8,
    fix_tgt: []u32,
    start: usize,
    reg: u32,
    dead_at_ret: u64,
) bool {
    return reg_dead_from_d(insts, flags, fix_tgt, start, gbit(reg, false), dead_at_ret, true);
}

pub(module) const fn reg_dead_after_br(
    insts: &Vector<MInst>,
    flags: []u8,
    fix_tgt: []u32,
    br_idx: usize,
    rbit: u64,
    dead_at_ret: u64,
) bool {
    if !reg_dead_from(insts, flags, fix_tgt, br_idx + 1, rbit, dead_at_ret) {
        return false;
    }
    let tgt = branch_target(insts, flags, fix_tgt, br_idx);
    if tgt > insts.len() {
        return false;
    }
    return reg_dead_from(insts, flags, fix_tgt, tgt, rbit, dead_at_ret);
}

pub(module) const fn collect_flag_consumers(insts: &Vector<MInst>, flags: []u8, cmp_idx: usize, hi: usize) (bool, u32) {
    let mut cc_mask: u32 = 0;
    let mut k = cmp_idx + 1;
    while k < hi {
        let mk = insts[k];
        if (mk.fl & MF_DEAD) != 0 {
            k += 1;
            continue;
        }
        if (mk.fl & MF_RFLAGS) != 0 {
            if mk.op == MO_CSEL || mk.op == MO_CCMP && mk.sub == 0 {
                cc_mask |= 1u32 << mk.sz as u32;
            } else {
                return (false, 0);
            }
        }
        if (mk.fl & MF_WFLAGS) != 0 {
            return (cc_mask != 0, cc_mask);
        }
        k += 1;
    }
    if hi < insts.len() {
        let mh = insts[hi];
        if (flags[hi] & 1) == 0 && mh.op == MO_BR && mh.sub == 1 {
            cc_mask |= 1u32 << mh.sz as u32;
            if !flags_dead_after_bcond(insts, flags, hi) {
                return (false, 0);
            }
            return (true, cc_mask);
        }
        if (mh.fl & MF_RFLAGS) == 0 && (mh.fl & (MF_WFLAGS | MF_CALL)) != 0 {
            return (cc_mask != 0, cc_mask);
        }
        if (flags[hi] & 1) != 0 {
            if flags_dead_from(insts, flags, hi, true) {
                return (cc_mask != 0, cc_mask);
            }
            return (false, 0);
        }
        if mh.op == MO_BR && (mh.sub == 0 || mh.sub == 6 || mh.sub == 7) {
            return (cc_mask != 0, cc_mask);
        }
        if mh.op == MO_BR && (mh.sub == 2 || mh.sub == 3) && flags_dead_from(insts, flags, hi, true) {
            return (cc_mask != 0, cc_mask);
        }
    } else {
        return (cc_mask != 0, cc_mask);
    }
    return (false, 0);
}

const CC_NZ_ONLY: u32 = 1u32 << 0 | 1u32 << 1 | 1u32 << 4 | 1u32 << 5;
const CC_NZV0_ONLY: u32 = CC_NZ_ONLY | 1u32 << 10 | 1u32 << 11 | 1u32 << 12 | 1u32 << 13;

pub(module) const fn reg_zbits_before_d(insts: &Vector<MInst>, flags: []u8, p: usize, reg: u32, depth: u8) u8 {
    let mut cur = reg;
    let mut cap: u8 = 0;
    let mut min_z: u8 = 0;
    let mut k = p;
    for _ in 0..32u32 {
        if k == 0 || (flags[k] & 1) != 0 {
            break;
        }
        k -= 1;
        let mk = insts[k];
        if (mk.fl & MF_DEAD) != 0 {
            continue;
        }
        if (mk.fl & (MF_CALL | MF_VOL)) != 0 {
            break;
        }
        if mk.op == MO_BR {
            if mk.sub == 1 || mk.sub == 2 || mk.sub == 3 {
                continue;
            }
            break;
        }
        if (mk.fl & MF_PIN) != 0 && mk.op == MO_OTHER {
            break;
        }
        let bit = gbit(cur, false);
        if (mk.wr & bit) == 0 {
            continue;
        }
        if (mk.fl & MF_WB) != 0 && cur == mk.rn as u32 {
            return cap;
        }
        if mk.op == MO_MOV && (mk.fl & MF_FP) == 0 && cur == mk.dst as u32 {
            let src_r = if (mk.w & 0x7FE0FFE0) == 0x2A0003E0 {
                mk.w >> 16 & 31
            } else {
                mk.w >> 5 & 31
            };
            if src_r == 31 {
                let z0 = ast::pick(min_z > 8, min_z, 8u8);
                return if cap != 0 && cap < z0 {
                    cap
                } else {
                    z0
                };
            }
            if (mk.fl & MF_SF64) == 0 {
                cap = 32;
            }
            cur = src_r;
            continue;
        }
        if mk.op == MO_ALU_IMM && mk.sub == 2 && (mk.sz == 1 || mk.sz == 2) && cur == mk.dst as u32 && mk.rn < 31 {
            let sf = (mk.fl & MF_SF64) != 0;
            let (ok, mask) = a::logical_imm_value(mk.w >> 10 & 0x1FFF, sf);
            if ok && mask <= 0xFFFF {
                let mw: u8 = if mask <= 1 {
                    1u8
                } else if mask <= 0xFF {
                    8u8
                } else {
                    16u8
                };
                if mw > min_z {
                    min_z = mw;
                }
                if !sf && (cap == 0 || 32 < cap) {
                    cap = 32;
                }
                cur = mk.rn;
                continue;
            }
        }
        if depth > 0 && cur == mk.dst as u32 && mk.op == MO_CSEL && (mk.w & 0x7FE00C00) == 0x1A800000 && (mk.w & 0x7FFF0FE0) != 0x1A9F07E0 {
            let rn = mk.w >> 5 & 31;
            let rm = mk.w >> 16 & 31;
            let zn = if rn == 31 {
                8u8
            } else {
                reg_zbits_before_d(insts, flags, k, rn, depth - 1)
            };
            let zm = if rm == 31 {
                8u8
            } else {
                reg_zbits_before_d(insts, flags, k, rm, depth - 1)
            };
            if zn != 0 && zm != 0 {
                let mut z = ast::pick(zn > zm, zn, zm);
                if min_z > z {
                    z = min_z;
                }
                if cap == 0 || z < cap {
                    return z;
                }
            }
            return cap;
        }
        if depth > 0 && cur == mk.dst as u32 && mk.op == MO_ALU_REG && (mk.w & 0x9F20FC00) == 0x0A000000 {
            let opc = mk.w >> 29 & 3;
            let rn = mk.w >> 5 & 31;
            let rm = mk.w >> 16 & 31;
            let zn = if rn == 31 {
                8u8
            } else {
                reg_zbits_before_d(insts, flags, k, rn, depth - 1)
            };
            let zm = if rm == 31 {
                8u8
            } else {
                reg_zbits_before_d(insts, flags, k, rm, depth - 1)
            };
            let mut z = if opc == 0 {
                if zn != 0 && zm != 0 {
                    ast::pick(zn < zm, zn, zm)
                } else if zn != 0 {
                    zn
                } else {
                    zm
                }
            } else if (opc == 1 || opc == 2) && zn != 0 && zm != 0 {
                ast::pick(zn > zm, zn, zm)
            } else {
                0u8
            };
            if z != 0 {
                if min_z > z {
                    z = min_z;
                }
                if cap == 0 || z < cap {
                    return z;
                }
            }
            return cap;
        }
        let empty_z: [u8; 32] = [0; 32];
        let mut z = inst_zbits(mk, &empty_z);
        if z != 0 {
            if min_z > z {
                z = min_z;
            }
            if cap == 0 || z < cap {
                return z;
            }
        }
        return cap;
    }
    return cap;
}

pub(module) const fn reg_bool_before(insts: &Vector<MInst>, flags: []u8, p: usize, reg: u32) bool {
    let mut cur = reg;
    let mut k = p;
    for _ in 0..16u32 {
        if k == 0 || (flags[k] & 1) != 0 {
            return false;
        }
        k -= 1;
        let mk = insts[k];
        if (mk.fl & MF_DEAD) != 0 {
            continue;
        }
        let bit = gbit(cur, false);
        if (mk.wr & bit) == 0 {
            if (mk.fl & MF_CALL) != 0 && cur < 19 || mk.op == MO_BR {
                return false;
            }
            continue;
        }
        let w = mk.w;
        if mk.op == MO_CSEL && (w & 0x7FFF0FE0) == 0x1A9F07E0 {
            return true;
        }
        if mk.op == MO_MOV && (w & 0x7FE0FFE0) == 0x2A0003E0 {
            let rm = w >> 16 & 31;
            if rm == 31 {
                return true;
            }
            cur = rm;
            continue;
        }
        if mk.op == MO_MOVK && mk.sub == 2 && mk.sz == 0 {
            return (w >> 5 & 0xFFFF) <= 1;
        }
        if (w & 0x7F800000) == 0x12000000 || (w & 0x7F800000) == 0x72000000 {
            let sf = (w & 0x80000000) != 0;
            let (ok, mask) = a::logical_imm_value(w >> 10 & 0x1FFF, sf);
            return ok && mask == 1;
        }
        return false;
    }
    return false;
}

pub(module) const fn reg_zbits_before(insts: &Vector<MInst>, flags: []u8, p: usize, reg: u32) u8 {
    return reg_zbits_before_d(insts, flags, p, reg, 1);
}

pub(module) const fn mask_covers_zbits(z: u8, mask: u64) bool {
    return z != 0 && (z == 1 && (mask & 1) == 1 || z <= 8 && (mask & 0xFF) == 0xFF || z <= 16 && (mask & 0xFFFF) == 0xFFFF || z <= 32 && (mask & 0xFFFFFFFF) == 0xFFFFFFFF);
}

pub(module) const fn tbz_fits(flags: []u8, fix_tgt: []u32, hi: usize, n: usize, bw: u32) bool {
    if (flags[hi] & 4) != 0 {
        if hi < fix_tgt.len() && fix_tgt[hi] != 0xFFFFFFFF {
            let d = fix_tgt[hi] as i64 - hi as i64;
            return d >= -7000 && d <= 7000;
        }
        return n <= 6000;
    }
    let ow = sext(bw >> 5 & 0x7FFFF, 19);
    return ow >= -8000 && ow <= 8000;
}

pub(module) const fn decode_cmp_zero(w: u32) (bool, bool, u32) {
    let sf = (w & 0x80000000) != 0;
    if (w & 0x7FFFFC1F) == 0x7100001F || (w & 0x7FFFFC1F) == 0x6B1F001F {
        let rn = w >> 5 & 31;
        return (rn < 31, sf, rn);
    }
    if (w & 0x7FE0FC1F) == 0x6A00001F {
        let rn = w >> 5 & 31;
        let rm = w >> 16 & 31;
        return (rn < 31 && rn == rm, sf, rn);
    }
    return (false, false, 0);
}

pub(module) const fn try_upgrade_flag_producer(w: u32, rd: u32, sf: bool, cc_mask: u32) (bool, u32) {
    let w_sf = (w & 0x80000000) != 0;
    if w_sf != sf || (w & 31) != rd || rd >= 31 {
        return (false, 0);
    }
    let is_addsub_imm = (w & 0x1F800000) == 0x11000000;
    let is_addsub_reg = (w & 0x1F200000) == 0x0B000000;
    let is_addsub_ext = (w & 0x1F200000) == 0x0B200000;
    if is_addsub_imm || is_addsub_reg || is_addsub_ext {
        // `adds`/`subs` may set V, so only N and Z match `cmp #0`.
        if (cc_mask & ~CC_NZ_ONLY) != 0 {
            return (false, 0);
        }
        return (true, w | 0x20000000);
    }
    // `ands`/`bics` always clear V, matching `cmp #0` for all signed and N/Z conditions.
    let is_and_imm = (w & 0x1F800000) == 0x12000000 && ((w >> 29 & 3) == 0 || (w >> 29 & 3) == 3);
    let is_and_reg = (w & 0x1F000000) == 0x0A000000 && ((w >> 29 & 3) == 0 || (w >> 29 & 3) == 3);
    if is_and_imm || is_and_reg {
        if (cc_mask & ~CC_NZV0_ONLY) != 0 {
            return (false, 0);
        }
        return (true, w | 0x60000000);
    }
    return (false, 0);
}

/// Upgrade a non-flag-setting ALU op `pw` (`sub`/`add`/`and`/`bic`) to its flag-setting
/// counterpart (`subs`/`adds`/`ands`/`bics`) when its inputs exactly match compare word `cw`.
/// Because `cmp` is `subs wzr/xzr, ...`, `cmn` is `adds wzr/xzr, ...`, and `tst` is `ands wzr/xzr, ...`,
/// all four N/Z/C/V flags match identically across signed and unsigned conditions.
pub(module) const fn try_upgrade_matching_cmp(pw: u32, cw: u32) (bool, u32) {
    if (pw & 31) >= 31 || (cw & 31) != 31 {
        return (false, 0);
    }
    if (cw & 0x3F80001F) == 0x3100001F && (pw & 0x3F800000) == 0x11000000 && (pw | 0x2000001F) == cw {
        return (true, pw | 0x20000000);
    }
    if (cw & 0x3F20001F) == 0x2B00001F && (pw & 0x3F200000) == 0x0B000000 && (pw | 0x2000001F) == cw {
        return (true, pw | 0x20000000);
    }
    if (cw & 0x3F20001F) == 0x2B20001F && (pw & 0x3F200000) == 0x0B200000 && (pw | 0x2000001F) == cw {
        return (true, pw | 0x20000000);
    }
    if (cw & 0x7F80001F) == 0x7200001F && (pw & 0x7F800000) == 0x12000000 && (pw | 0x6000001F) == cw {
        return (true, pw | 0x60000000);
    }
    if (cw & 0x7F00001F) == 0x6A00001F && (pw & 0x7F000000) == 0x0A000000 && (pw | 0x6000001F) == cw {
        return (true, pw | 0x60000000);
    }
    return (false, 0);
}

pub(module) const fn fwd_store_word(m1: u32, r1: u32, r2: u32) u32 {
    if m1 == a::M_X && r2 < 31 {
        return ast::pick(r1 == r2, 0u32, a::mov_reg(true, r2, r1));
    }
    if m1 == a::M_W && r2 < 31 {
        return a::mov_reg(false, r2, r1);
    }
    if m1 == a::M_H && r2 < 31 {
        return ast::pick(r1 == 31, a::mov_reg(false, r2, a::ZR), a::uxt(r2, r1, 16));
    }
    if m1 == a::M_B && r2 < 31 {
        return ast::pick(r1 == 31, a::mov_reg(false, r2, a::ZR), a::uxt(r2, r1, 8));
    }
    if m1 == a::M_VQ {
        return ast::pick(r1 == r2, 0u32, a::vmov(true, r2, r1));
    }
    if m1 == a::M_VD {
        return a::fmov(true, r2, r1);
    }
    if m1 == a::M_VS {
        return a::fmov(false, r2, r1);
    }
    return 0xFFFFFFFF;
}

pub(module) const fn cse_load_word(m1: u32, r1: u32, r2: u32) u32 {
    if m1 <= a::M_SW && r1 < 31 && r2 < 31 {
        return ast::pick(r1 == r2, 0u32, a::mov_reg(true, r2, r1));
    }
    if m1 == a::M_VQ {
        return ast::pick(r1 == r2, 0u32, a::vmov(true, r2, r1));
    }
    if m1 == a::M_VD {
        return a::fmov(true, r2, r1);
    }
    if m1 == a::M_VS {
        return a::fmov(false, r2, r1);
    }
    return 0xFFFFFFFF;
}

pub(module) const fn zbits_step(mi: MInst, z: &mut [u8; 32]) {
    if (mi.fl & MF_DEAD) != 0 {
        return;
    }
    if (mi.fl & MF_CALL) != 0 {
        let z0 = Simd::<u8, 16>::splat(0u8);
        let hi_keep = Simd::<u8, 16>::from_array(
            [0u8, 0u8, 0u8, 255u8, 255u8, 255u8, 255u8, 255u8, 255u8, 255u8, 255u8, 255u8, 255u8, 0u8, 0u8, 0u8],
        );
        let cur_hi = simd::load::<u8, 16>((*z)[0..32], 16);
        let zm: []mut u8 = (*z)[0..32];
        simd::store::<u8, 16>(zm, 0, z0);
        simd::store::<u8, 16>(zm, 16, cur_hi & hi_keep);
        return;
    }
    if (mi.fl & MF_PIN) != 0 && mi.op == MO_OTHER {
        *z = [0; 32];
        return;
    }
    let gp_wr = (mi.wr & 0x7FFFFFFFu64) as u32;
    if gp_wr == 0 {
        return;
    }
    let nz = inst_zbits(mi, z);
    let mut m = gp_wr;
    while m != 0 {
        let r = m.trailing_zeros() as u32;
        m &= m - 1;
        z[r as usize] = ast::pick((mi.fl & MF_WB) != 0 && r == mi.rn as u32, 0u8, nz);
    }
}

@always_inline
const fn zbits_meet16(cur: Simd<u8, 16>, s: Simd<u8, 16>) Simd<u8, 16> {
    let v0 = Simd::<u8, 16>::splat(0u8);
    let v255 = Simd::<u8, 16>::splat(255u8);
    let cur2 = cur.equal(v255).choose(s, cur);
    let mx = cur2.max(s);
    let has_zero = cur.equal(v0) | s.equal(v0);
    return has_zero.choose(v0, mx);
}

const fn zbits_meet_into(mut z_in: []mut u8, dst_blk: usize, src: &[u8; 32]) bool {
    let base = dst_blk << 5;
    if unlikely(base + 32 > z_in.len()) {
        return false;
    }
    let dst = z_in.index_range_mut(base..base + 32);
    let ss: []u8 = (*src)[0..32];
    let c0 = simd::load::<u8, 16>(dst.as_slice(), 0);
    let s0 = simd::load::<u8, 16>(ss, 0);
    let n0 = zbits_meet16(c0, s0);
    let c1 = simd::load::<u8, 16>(dst.as_slice(), 16);
    let s1 = simd::load::<u8, 16>(ss, 16);
    let n1 = zbits_meet16(c1, s1).replace::<15>(c1.extract::<15>());
    let diff = (n0 ^ c0).bitcast::<u64, 2>() | (n1 ^ c1).bitcast::<u64, 2>();
    if simd::reduce_or(diff) != 0 {
        simd::store::<u8, 16>(dst, 0, n0);
        simd::store::<u8, 16>(dst, 16, n1);
        return true;
    }
    return false;
}

pub(module) const fn nzcv_fail(cc: u32) u32 {
    if cc == 1 || cc == 12 {
        return 4;
    }
    if cc == 3 || cc == 9 {
        return 2;
    }
    if cc == 5 || cc == 10 {
        return 8;
    }
    if cc == 7 {
        return 1;
    }
    return 0;
}

// Partition `buf.insts` into CFG basic blocks (`z_blo`, `z_bhi`, `z_iblk`) and
// run forward known-zero-upper-bits dataflow across GP registers (`x0..x30`) so
// later passes can prove redundant `uxtw`/`and #0xFF..` zero-extensions dead.
pub(module) fn compute_cfg_zbits(buf: &mut MirBuf, flags: []u8) {
    let n = buf.insts.len();
    buf.z_blo.truncate(0);
    buf.z_bhi.truncate(0);
    buf.z_iblk.truncate(0);
    buf.z_iblk.resize_default(n);
    let mut has_ind = false;
    let mut i: usize = 0;
    while i < n {
        let b = buf.z_blo.len() as u32;
        buf.z_blo.push(i as u32);
        buf.z_iblk[i] = b;
        let m0 = buf.insts[i];
        if m0.op == MO_BR && m0.sub == 7 || (m0.w & 0x9F000000) == 0x10000000 {
            has_ind = true;
        }
        i += 1;
        let ends0 = m0.op == MO_BR && m0.sub != 4 && m0.sub != 5 || (flags[i - 1] & 32) != 0;
        if !ends0 {
            while i < n && (flags[i] & 1) == 0 {
                buf.z_iblk[i] = b;
                let mi = buf.insts[i];
                if mi.op == MO_BR && mi.sub == 7 || (mi.w & 0x9F000000) == 0x10000000 {
                    has_ind = true;
                }
                i += 1;
                if mi.op == MO_BR && mi.sub != 4 && mi.sub != 5 || (flags[i - 1] & 32) != 0 {
                    break;
                }
            }
        }
        buf.z_bhi.push(i as u32);
    }
    let nb = buf.z_blo.len();
    buf.z_in.truncate(0);
    buf.z_in.resize_default(nb * 32);
    if nb <= 1 {
        return;
    }
    buf.z_dirty.truncate(0);
    buf.z_dirty.resize_default(nb);
    let insts_v = &buf.insts;
    let insts = insts_v.as_slice();
    let blo = buf.z_blo.as_slice();
    let bhi = buf.z_bhi.as_slice();
    let iblk = buf.z_iblk.as_slice();
    let fix_tgt = buf.fix_tgt.as_slice();
    let z_in = buf.z_in.as_mut_slice();
    let z_dirty = buf.z_dirty.as_mut_slice();
    let v0 = Simd::<u8, 16>::splat(0u8);
    let v255 = Simd::<u8, 16>::splat(255u8);
    for b in 0..nb {
        let lo = blo[b] as usize;
        let is_entry = b == 0 || has_ind && (flags[lo] & 1) != 0;
        let v_init = ast::pick(is_entry, v0, v255);
        z_dirty[b] = is_entry;
        let base = b << 5;
        if base + 32 <= z_in.len() {
            simd::store::<u8, 16>(z_in, base, v_init);
            simd::store::<u8, 16>(z_in, base + 16, v_init);
        }
    }
    let mut z: [u8; 32] = [0; 32];
    let mut converged = false;
    for _ in 0..32u32 {
        let mut any = false;
        for b in 0..nb {
            if !z_dirty[b] {
                continue;
            }
            z_dirty[b] = false;
            let base = b << 5;
            if base + 32 > z_in.len() || z_in[base] == 255 {
                continue;
            }
            let zm: []mut u8 = z[0..32];
            simd::store::<u8, 16>(zm, 0, simd::load::<u8, 16>(z_in.as_slice(), base));
            simd::store::<u8, 16>(zm, 16, simd::load::<u8, 16>(z_in.as_slice(), base + 16));
            z[31] = 0;
            let lo = blo[b] as usize;
            let hi = bhi[b] as usize;
            if lo < hi && hi <= insts.len() {
                let blk_insts = insts[lo..hi];
                for k in 0..blk_insts.len() {
                    zbits_step(blk_insts[k], &mut z);
                }
            }
            let last_i = hi - 1;
            if (flags[last_i] & 32) != 0 {
                continue;
            }
            let ml = insts[last_i];
            if ml.op == MO_BR && ml.sub != 4 && ml.sub != 5 {
                if ml.sub == 6 || ml.sub == 7 {
                    continue;
                }
                if ml.sub == 0 {
                    let tgt = branch_target(insts_v, flags, fix_tgt, last_i);
                    if tgt < n {
                        let tb = iblk[tgt] as usize;
                        if zbits_meet_into(z_in, tb, &z) {
                            z_dirty[tb] = true;
                            any = true;
                        }
                    }
                    continue;
                }
                let mut z_fall = z;
                let mut z_taken = z;
                if ml.sub == 1 {
                    let mut p = last_i;
                    let mut wr_mask: u64 = 0;
                    while p > lo {
                        p -= 1;
                        let mp = insts[p];
                        if (mp.fl & MF_DEAD) != 0 {
                            continue;
                        }
                        if (mp.fl & MF_WFLAGS) != 0 {
                            let wp = mp.w;
                            let bcc = ml.sz as u32;
                            if (wp & 0xFFE01C1F) == 0x6B20001F {
                                let opt = wp >> 13 & 7;
                                let rn = wp >> 5 & 31;
                                let rm = wp >> 16 & 31;
                                if rn == rm && rn < 31 && (wr_mask & 1u64 << rn as u64) == 0 && (opt == 0 || opt == 1) && z[rn as usize] != 0 && z[rn as usize] <= 32 {
                                    let nw: u8 = ast::pick(opt == 0, 8u8, 16u8);
                                    if bcc == 1 && z_fall[rn as usize] > nw {
                                        z_fall[rn as usize] = nw;
                                    } else if bcc == 0 && z_taken[rn as usize] > nw {
                                        z_taken[rn as usize] = nw;
                                    }
                                }
                            } else if (wp & 0x7FC0001F) == 0x7100001F {
                                let sf64 = (wp & 0x80000000) != 0;
                                let rn = wp >> 5 & 31;
                                let imm = wp >> 10 & 0xFFF;
                                if rn < 31 && (wr_mask & 1u64 << rn as u64) == 0 && (sf64 || z[rn as usize] != 0 && z[rn as usize] <= 32) {
                                    let mut nw: u8 = 0;
                                    let mut on_taken = false;
                                    let mut on_fall = false;
                                    if bcc == 2 || bcc == 3 {
                                        nw = ast::pick(imm <= 256, 8u8, 16u8);
                                        on_fall = bcc == 2;
                                        on_taken = bcc == 3;
                                    } else if bcc == 8 || bcc == 9 {
                                        nw = ast::pick(imm <= 255, 8u8, 16u8);
                                        on_fall = bcc == 8;
                                        on_taken = bcc == 9;
                                    }
                                    if nw != 0 {
                                        if on_fall && (z_fall[rn as usize] == 0 || z_fall[rn as usize] > nw) {
                                            z_fall[rn as usize] = nw;
                                        }
                                        if on_taken && (z_taken[rn as usize] == 0 || z_taken[rn as usize] > nw) {
                                            z_taken[rn as usize] = nw;
                                        }
                                    }
                                }
                            }
                            break;
                        }
                        wr_mask |= mp.wr;
                        if (mp.fl & MF_CALL) != 0 {
                            wr_mask |= 0x4007FFFFu64;
                        }
                    }
                }
                if b + 1 < nb {
                    if zbits_meet_into(z_in, b + 1, &z_fall) {
                        z_dirty[b + 1] = true;
                        any = true;
                    }
                }
                let tgt = branch_target(insts_v, flags, fix_tgt, last_i);
                if tgt < n {
                    let tb = iblk[tgt] as usize;
                    if zbits_meet_into(z_in, tb, &z_taken) {
                        z_dirty[tb] = true;
                        any = true;
                    }
                }
            } else if b + 1 < nb {
                if zbits_meet_into(z_in, b + 1, &z) {
                    z_dirty[b + 1] = true;
                    any = true;
                }
            }
        }
        if !any {
            converged = true;
            break;
        }
    }
    for b in 0..nb {
        let base = b << 5;
        if base + 32 <= z_in.len() && (!converged || z_in[base] == 255) {
            simd::store::<u8, 16>(z_in, base, v0);
            simd::store::<u8, 16>(z_in, base + 16, v0);
        }
    }
}

// Conservative call read/clobber masks so `preserve_most`, IPRA, and tick calls never lose live registers.
pub(module) const CALL_GP_RD: u64 = 0x600701FFu64 | SP_BIT;
pub(module) const CALL_ALL_RD: u64 = 0x600701FFu64 | SP_BIT | 0xFFu64 << 32;
pub(module) const CALL_FP_CLOB: u64 = 0xFFFF00FFu64 << 32;

pub(module) const fn pair_round_csr(m: u64) u64 {
    let mut out: u64 = 0;
    for q in 0..5u32 {
        let p = 3u64 << (19 + 2 * q) as u64;
        if (m & p) != 0 {
            out |= p;
        }
    }
    for q in 0..4u32 {
        let p = 3u64 << (40 + 2 * q) as u64;
        if (m & p) != 0 {
            out |= p;
        }
    }
    return out;
}

pub(module) const fn decode_sp_reg_off(insts: &Vector<MInst>, flags: []u8, i: usize, rm: u32) (bool, i64) {
    if i == 0 || rm >= 31 || (flags[i] & 1) != 0 {
        return (false, 0);
    }
    let mut p = i;
    while p > 0 {
        p -= 1;
        let mp = insts[p];
        if (mp.fl & MF_DEAD) != 0 {
            if (flags[p] & 1) != 0 {
                break;
            }
            continue;
        }
        let (ck, cv, csh) = decode_mov_const(mp);
        if ck == 1 && mp.dst == rm as u8 {
            if cv <= 0x7FFFFFFFu64 {
                return (true, cv as i64);
            }
            return (false, 0);
        }
        if ck == 2 && mp.dst == rm as u8 && csh == 16 && p > 0 && (flags[p] & 1) == 0 {
            let mut q = p;
            while q > 0 {
                q -= 1;
                let mq = insts[q];
                if (mq.fl & MF_DEAD) != 0 {
                    if (flags[q] & 1) != 0 {
                        break;
                    }
                    continue;
                }
                let (ck0, cv0, _) = decode_mov_const(mq);
                if ck0 == 1 && mq.dst == rm as u8 {
                    let full = cv0 & ~(0xFFFFu64 << 16) | cv << 16;
                    if full <= 0x7FFFFFFFu64 {
                        return (true, full as i64);
                    }
                }
                break;
            }
        }
        break;
    }
    return (false, 0);
}

const fn live_step_back(mi: MInst, fl: u8, live: u64, dead_at_ret: u64, crd: u64, cclob: u64) u64 {
    if (mi.fl & MF_DEAD) != 0 {
        return live;
    }
    if (fl & 32) != 0 {
        if (mi.fl & MF_CALL) != 0 {
            return crd | mi.rd;
        }
        return mi.rd;
    }
    if (mi.fl & MF_CALL) != 0 {
        return live & ~cclob | crd | mi.rd;
    }
    if mi.op == MO_BR {
        if mi.sub == 6 {
            return ~dead_at_ret;
        }
        return live | mi.rd;
    }
    if (mi.fl & MF_PIN) != 0 && mi.op == MO_OTHER {
        return ~0u64;
    }
    return live & ~mi.wr | mi.rd;
}

pub(module) fn build_postreg_blocks(buf: &mut MirBuf, flags: []u8) {
    let n = buf.insts.len();
    let nb = buf.z_blo.len();
    let mut has_ind = false;
    for i in 0..n {
        let mi = buf.insts[i];
        if mi.op == MO_BR && mi.sub == 7 || (mi.w & 0x9F000000) == 0x10000000 {
            has_ind = true;
            break;
        }
    }
    buf.post.blocks.truncate(0);
    buf.post.ind_succs.truncate(0);
    buf.post.blocks.reserve(nb);
    for b in 0..nb {
        let blo = buf.z_blo[b];
        let bhi = buf.z_bhi[b];
        let last_i = bhi as usize - 1;
        let ind_entry = has_ind && (flags[blo as usize] & 1) != 0;
        let mut term: u8 = pr::TERM_FALL;
        let mut succ0: u32 = pr::NONE;
        let mut succ1: u32 = pr::NONE;
        if (flags[last_i] & 32) != 0 {
            term = pr::TERM_NORET;
        } else {
            let ml = buf.insts[last_i];
            if ml.op == MO_BR && ml.sub != 4 && ml.sub != 5 {
                if ml.sub == 6 {
                    term = pr::TERM_RET;
                } else if ml.sub == 7 {
                    term = pr::TERM_IND;
                    let is_jt = last_i >= 2 && ml.w == (0xD61F0000u32 | a::IP0 << 5) && buf.insts[last_i - 2].w == a::adr(
                        false,
                        a::IP0,
                        12,
                    ) && last_i + 1 < n && buf.insts[last_i + 1].op == MO_BR && buf.insts[last_i + 1].sub == 0;
                    if is_jt {
                        let s0 = buf.post.ind_succs.len() as u32;
                        let mut jt_ok = true;
                        let mut jk = last_i + 1;
                        while jk < n && (flags[jk] & 1) == 0 {
                            let mjk = buf.insts[jk];
                            if mjk.op != MO_BR || mjk.sub != 0 {
                                break;
                            }
                            let tgt = branch_target(&buf.insts, flags, &buf.fix_tgt, jk);
                            if tgt < n {
                                buf.post.ind_succs.push(buf.z_iblk[tgt]);
                            } else if tgt == n {
                                buf.post.ind_succs.push(pr::NONE);
                            } else {
                                jt_ok = false;
                                break;
                            }
                            jk += 1;
                        }
                        if jt_ok && jk > last_i + 1 {
                            succ0 = s0;
                            succ1 = buf.post.ind_succs.len() as u32;
                        } else {
                            buf.post.ind_succs.truncate(s0 as usize);
                            succ0 = pr::NONE;
                            succ1 = pr::NONE;
                        }
                    }
                } else if ml.sub == 0 {
                    term = pr::TERM_JMP;
                    let tgt = branch_target(&buf.insts, flags, &buf.fix_tgt, last_i);
                    succ0 = if tgt < n {
                        buf.z_iblk[tgt]
                    } else if tgt == n {
                        pr::NONE
                    } else {
                        nb as u32
                    };
                } else {
                    term = pr::TERM_COND;
                    let tgt = branch_target(&buf.insts, flags, &buf.fix_tgt, last_i);
                    succ0 = if tgt < n {
                        buf.z_iblk[tgt]
                    } else if tgt == n {
                        pr::NONE
                    } else {
                        nb as u32
                    };
                }
            }
        }
        buf.post.blocks.push(
            pr::CfgBlock { lo: blo, hi: bhi, succ0: succ0, succ1: succ1, term: term, ind_entry: ind_entry },
        );
    }
}

pub(module) fn compute_cfg_liveness(buf: &mut MirBuf, flags: []u8) {
    let n = buf.insts.len();
    let nb = buf.z_blo.len();
    buf.post.clear();
    build_postreg_blocks(buf, flags);
    buf.post.ops.reserve(n);
    for k in 0..n {
        let mi = buf.insts[k];
        let fl_k = flags[k];
        let mut rfl: u16 = 0;
        let mut rd: u64 = mi.rd;
        let mut wr: u64 = mi.wr;
        let mut clob: u64 = 0;
        if (mi.fl & MF_DEAD) != 0 {
            rfl |= pr::RF_DEAD;
        } else if (fl_k & 32) != 0 {
            rfl |= pr::RF_NORET;
            if (mi.fl & MF_CALL) != 0 {
                let crd = if k < buf.call_rd.len() {
                    buf.call_rd[k] | SP_BIT
                } else {
                    CALL_ALL_RD
                };
                rd |= crd;
            }
        } else if (mi.fl & MF_CALL) != 0 {
            rfl |= pr::RF_CALL;
            let crd = if k < buf.call_rd.len() {
                buf.call_rd[k] | SP_BIT
            } else {
                CALL_ALL_RD
            };
            let cclob = if k < buf.call_clob.len() {
                buf.call_clob[k]
            } else {
                0u64
            };
            rd |= crd;
            wr = 0;
            clob = cclob;
        } else if mi.op == MO_BR {
            if mi.sub == 6 {
                rfl |= pr::RF_RET;
                rd = 0;
                wr = 0;
            } else {
                wr = 0;
            }
        } else if (mi.fl & MF_PIN) != 0 && mi.op == MO_OTHER {
            rd = ~0u64;
            wr = 0;
        }
        buf.post.ops.push(
            pr::RegOp {
                rd: rd,
                wr: wr,
                clob: clob,
                smask: 0,
                fl: rfl,
                slot: pr::NO_SLOT,
                reg: pr::NO_REG,
                src: pr::NO_REG,
                width: 0,
                _pad: 0,
            },
        );
    }
    let ret_live = ~buf.dead_at_ret;
    pr::compute_reg_liveness(&mut buf.post, ~0u64, ret_live);
    buf.l_in.truncate(0);
    buf.l_out.truncate(0);
    buf.l_in.reserve(nb);
    buf.l_out.reserve(nb);
    for b in 0..nb {
        buf.l_in.push(buf.post.l_in[b]);
        buf.l_out.push(buf.post.l_out[b]);
    }
}

pub(module) const fn seg_live_at(buf: &MirBuf, flags: []u8, idx: usize) u64 {
    let n = buf.insts.len();
    if idx >= n {
        return ~buf.dead_at_ret;
    }
    let b = buf.z_iblk[idx] as usize;
    let bhi = buf.z_bhi[b] as usize;
    let mut cur = buf.l_out[b];
    let mut k = bhi;
    while k > idx {
        k -= 1;
        let crd = if k < buf.call_rd.len() {
            buf.call_rd[k] | SP_BIT
        } else {
            CALL_ALL_RD
        };
        let cclob = if k < buf.call_clob.len() {
            buf.call_clob[k]
        } else {
            0u64
        };
        cur = live_step_back(buf.insts[k], flags[k], cur, buf.dead_at_ret, crd, cclob);
    }
    return cur;
}
