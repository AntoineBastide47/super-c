// Release-only (`opt >= 2`) flat-array MIR optimizer for ARM64.
// Decodes emitted 32-bit ARM64 words into a flat `Vector<MInst>` with exact register, flag,
// memory, and latency metadata, running six composable passes:
//   1. Local redundant move, copy propagation, zero-reg propagation, zero-ext & dead-write elim
//   2. Flag reuse (`add`/`sub`/`and`/`bic` + `cmp #0` -> `adds`/`subs`/`ands`/`bics`),
//      duplicate compare elim, and compare-branch fusion (`cbz`/`cbnz`/`tbz`/`tbnz`)
//   3. Store-to-load forwarding (`str`/`stp` -> `ldr`), redundant load CSE, dead stack-store elim
//   4. Windowed `ldp`/`stp` pairing (window 12, hoist + sink) & pre/post-index addressing folding
//   5. ARM64 macro-op-fusion-safe critical-path local list scheduler
//   6. Per-CSR shrink-wrap analysis & cross-function machine outlining helpers (Phase-2 hooks)
import ast::ast as ast;
import codegen::postreg as pr;
import target::a64 as a;
import std::simd;

// Instruction operation classes (`MInst.op`).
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

// Instruction property flags (`MInst.fl`).
const MF_PIN: u16 = 1;
const MF_LOAD: u16 = 2;
const MF_STORE: u16 = 4;
const MF_RFLAGS: u16 = 8;
const MF_WFLAGS: u16 = 16;
pub(package) const MF_WB: u16 = 32;
pub(package) const MF_DEAD: u16 = 64;
pub(package) const MF_BRANCH: u16 = 128;
pub(package) const MF_CALL: u16 = 256;
pub(package) const MF_VOL: u16 = 512;
const MF_FP: u16 = 1024;
const MF_SF64: u16 = 2048;
const MF_NO_LDP: u16 = 4096;

// Memory addressing sub-kinds (`MInst.sub` for MO_LDR/MO_STR/MO_LDP/MO_STP).
const MS_UIMM: u8 = 0;
const MS_UNSC: u8 = 1;
const MS_PRE: u8 = 2;
const MS_POST: u8 = 3;
const MS_REG: u8 = 4;
const MS_PAIR: u8 = 5;

const NO_REG: u8 = 0xFF;
const SP_BIT: u64 = 1u64 << 31;
const LR_BIT: u64 = 1u64 << 30;
const SCHED_CHUNK: usize = 64;

/// One decoded flat-array MIR instruction.
pub(package) struct MInst {
    pub(package) w: u32,
    pub(package) src: u32,
    pub(package) rd: u64,
    pub(package) wr: u64,
    pub(package) imm: i32,
    pub(package) fl: u16,
    pub(package) op: u8,
    pub(package) lat: u8,
    pub(package) dst: u8,
    pub(package) dst2: u8,
    pub(package) rn: u8,
    pub(package) rm: u8,
    pub(package) sz: u8,
    pub(package) sub: u8,
}

/// Cumulative pass counters across a compilation unit (for diagnostics and benchmarking).
pub(package) struct MirStats {
    pub(package) mov_elim: u64,
    pub(package) copy_prop: u64,
    pub(package) dead_write: u64,
    pub(package) flag_fuse: u64,
    pub(package) br_fuse: u64,
    pub(package) dup_cmp: u64,
    pub(package) st_ld_fwd: u64,
    pub(package) ld_cse: u64,
    pub(package) dead_store: u64,
    pub(package) ldp_pair: u64,
    pub(package) idx_fold: u64,
    pub(package) sched_moves: u64,
}

/// Reusable scratch buffers held on `a64gen::Gen` so MIR optimization allocates nothing per function.
/// All fields are `pub(package)` and zero-valid so `Gen` may default-initialize `MirBuf` by zero-fill.
pub(package) struct MirBuf {
    pub(package) insts: Vector<MInst>,
    pub(package) fix_tgt: Vector<u32>,
    // Mask of caller-saved GP registers known dead on function return (default `x4..x15` = `0xFFF0`).
    pub(package) dead_at_ret: u64,
    pub(package) stats: MirStats,
    // Reusable list-scheduler scratch buffers.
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

// ---- Bitmask & instruction decoding helpers ----

const fn gbit(r: u32, sp_ok: bool) u64 {
    if r < 31 {
        return 1u64 << r as u64;
    }
    return ast::pick(sp_ok, SP_BIT, 0u64);
}

const fn vbit(r: u32) u64 {
    return 1u64 << (32 + (r & 31)) as u64;
}

const fn sext(v: u32, bits: u32) i32 {
    let sh = 32 - bits;
    return (v << sh) as i32 >> sh as i32;
}

const fn pairable_kind(m: u32) bool {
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

// Packed decode for non-writeback single-register `ldr`/`str` (`uimm` or `unscaled`).
// Bits: 0=ok, 1..4=m, 5=load, 6..10=rt, 11..15=rn, 32..63=off(i32).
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
                return 0; // prfm
            }
            m = a::M_SB + sz;
            load = 1;
        } else {
            return 0; // ldrsb/ldrsh into w
        }
    }
    let off = if uimm {
        ((w >> 10 & 0xFFF) << (a::msize(m) & 7)) as i32
    } else {
        sext(w >> 12 & 0x1FF, 9)
    };
    return 1u64 | m as u64 << 1 | load as u64 << 5 | rt as u64 << 6 | rn as u64 << 11 | (off as u32) as u64 << 32;
}

// Decode a non-writeback single-register `ldr`/`str` (`uimm` or `unscaled`) into `(ok, m, load, rt, rn, off)`.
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

// Packed decode for signed-offset (`mode == 2`) `ldp`/`stp`.
// Bits: 0=ok, 1..4=m, 5=load, 6..10=rt1, 11..15=rt2, 16..20=rn, 32..63=off(i32).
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

// Decode a signed-offset (`mode == 2`) `ldp`/`stp` into `(ok, m, load, rt1, rt2, rn, off)`.
@always_inline
const fn decode_pair_ldst(w: u32) (bool, u32, bool, u32, u32, u32, i32) {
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

// Rewrite the byte offset of a single (`ldr`/`str`/`ldur`/`stur`) or signed-offset pair (`ldp`/`stp`)
// instruction word `w` to `new_off`. Returns `(ok, new_word)`.
const fn rewrite_sp_off(w: u32, new_off: i32) (bool, u32) {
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

// Decode a non-writeback memory access base + byte span `(ok, rn, off, size)` for exact disjoint-offset checks.
const fn decode_mem_span(w: u32) (bool, u32, i32, i32) {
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

// Decode 64-bit `add xR, xR, #imm12` or `sub xR, xR, #imm12` (unshifted, non-flag-setting, `R < 31`).
const fn decode_step_imm64(w: u32) (bool, u32, i32) {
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

/// Decode one encoded ARM64 word into a flat `MInst` with exact register/flag/memory/latency metadata.
/// Pinned words retain their decoded metadata plus `MF_PIN` so cross-boundary analyses stay exact.
pub(package) const fn decode_minst(w: u32, src: u32, pinned: bool) MInst {
    let pin_fl: u16 = ast::pick(pinned, MF_PIN, 0u16);
    let fallback = make_inst(w, src, 0, 0, 0, MF_PIN, MO_OTHER, 1, NO_REG, NO_REG, NO_REG, NO_REG, 0, 0);

    // Branches, calls, returns, and system instructions (always segment barriers).
    if (w & 0x1C000000) == 0x14000000 {
        if (w & 0xFF000010) == 0x54000000 {
            // b.cond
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
            // cbz / cbnz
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
            // tbz / tbnz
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
            // b
            let off = sext(w & 0x3FFFFFF, 26);
            return make_inst(w, src, 0, 0, off, MF_PIN | MF_BRANCH, MO_BR, 1, NO_REG, NO_REG, NO_REG, NO_REG, 0, 0);
        }
        if (w & 0xFC000000) == 0x94000000 {
            // bl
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
            // blr rn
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
            // br rn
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
            // mrs rt, sysreg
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

    // Loads and stores.
    if (w & 0x0A000000) == 0x08000000 {
        let fp = (w & 0x04000000) != 0;
        // `ldp` / `stp` / `ldnp` / `stnp`.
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
            let sf64 = if fp {
                opc >= 1
            } else {
                opc >= 1
            };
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
        // Single-register `ldr`/`str` (`uimm`, `unscaled`, `pre`/`post`, `reg`).
        let is_uimm = (w & 0x3B000000) == 0x39000000;
        let is_unsc = (w & 0x3B200C00) == 0x38000000;
        let is_wb = (w & 0x3B200400) == 0x38000400;
        let is_reg = (w & 0x3B200C00) == 0x38200800;
        if is_uimm || is_unsc || is_wb || is_reg {
            let sz = w >> 30 & 3;
            let opc = w >> 22 & 3;
            if !fp && sz == 3 && opc == 2 {
                return fallback; // prfm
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
        // Acquire/release atomic loads (`ldapr`, `ldar`) and store (`stlr`).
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

    // Data Processing -- Immediate.
    if (w & 0x1C000000) == 0x10000000 {
        let rd = w & 31;
        let rn = w >> 5 & 31;
        let sf = (w & 0x80000000) != 0;
        let sf_fl: u16 = ast::pick(sf, MF_SF64, 0u16);
        // `adr` / `adrp` (always pinned, pure GP reg-def without unknown-mem barrier).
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
        // `add`/`sub`/`adds`/`subs` immediate (bits 23..22 = 00 or 01).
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
        // FEAT_CSSC `smax`/`umax`/`smin`/`umin` immediate.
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
        // `and`/`orr`/`eor`/`ands` immediate.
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
        // `movn`/`movz`/`movk`.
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
        // `sbfm`/`bfm`/`ubfm`.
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
        // `extr`.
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

    // Data Processing -- Register.
    if (w & 0x0E000000) == 0x0A000000 {
        let rd = w & 31;
        let rn = w >> 5 & 31;
        let rm = w >> 16 & 31;
        let sf = (w & 0x80000000) != 0;
        let sf_fl: u16 = ast::pick(sf, MF_SF64, 0u16);
        // Logical shifted register (`and`/`orr`/`eor`/`ands`/`bic`/`orn`/`eon`/`bics`).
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
        // Add/sub shifted register.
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
        // Add/sub extended register (`rn` and non-S `rd` may be SP).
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
        // `adc`/`adcs`/`sbc`/`sbcs`.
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
        // `ccmp`/`ccmn` (register or immediate).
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
        // `csel`/`csinc`/`csinv`/`csneg`.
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
        // 2-source (`udiv`/`sdiv`/`lslv`/`lsrv`/`asrv`/`rorv`/`smax`/`umax`...).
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
        // 1-source (`rbit`/`rev`/`clz`/`ctz`/`cnt`/`abs`).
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
        // 3-source (`madd`/`msub`/`smaddl`/`umaddl`/`smulh`/`umulh`).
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

    // Scalar Floating-Point (`bits 28..25 == 1111`).
    if (w & 0x1E000000) == 0x1E000000 {
        let rd = w & 31;
        let rn = w >> 5 & 31;
        let rm = w >> 16 & 31;
        let fty = w >> 22 & 3;
        // `fmov` register (S/D).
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
        // `fp1` / `fcvt` (1-source FP).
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
        // `fmov_imm`.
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
        // `fp2` (`fmul`/`fdiv`/`fadd`/`fsub`/`fmax`/`fmin`...).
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
        // `fcmp` / `fcmp_zero`.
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
        // `fcsel`.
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
        // `fmadd`/`fmsub`/`fnmadd`/`fnmsub`.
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
        // `fmov_gv` (GP <-> V).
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
        // `scvtf`/`ucvtf` (GP -> V).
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
        // `fcvtzs`/`fcvtzu` (V -> GP).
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

    // Advanced SIMD (`bits 28..25 == 0111`).
    if (w & 0x1E000000) == 0x0E000000 {
        let rd = w & 31;
        let rn = w >> 5 & 31;
        let rm = w >> 16 & 31;
        let q = (w & 0x40000000) != 0;
        // `vmov` (`orr vd, vn, vn`).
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
        // SIMD 3-same (`v3`): note MLA/MLS/FMLA/FMLS/SABA/UABA/BSL/BIT/BIF also read `rd`.
        if (w & 0x9F200400) == 0x0E200400 {
            let opc = w >> 11 & 31;
            let u = (w & 0x20000000) != 0;
            let sz = w >> 22 & 3;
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
        // SIMD 2-reg misc (`v2`, includes `cnt8b`). Narrowing `2`-variants (`Q=1`, `xtn2`/`sqxtun2`/
        // `sqxtn2`/`uqxtn2`/`fcvtn2`/`fcvtxn2`) preserve low 64 bits of `rd`, and `sadalp`/`uadalp`
        // accumulate into `rd`: all read `rd`.
        if (w & 0x9F3E0C00) == 0x0E200800 {
            let opc = w >> 12 & 31;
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
        // `addv8b`.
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
        // `movi vd.2d, #imm` (e.g. `movi v31.2d, #0`).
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

// Whether two memory accesses `a` and `b` are provably disjoint (same base register, unchanged in between,
// non-overlapping byte ranges), also relating `[x29, #off]` to `[sp, #(off + fp_delta)]` when `fp_delta > 0`.
const fn mem_disjoint_fp(a: u32, b: u32, fp_delta: i32) bool {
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

const fn span_disjoint(rn1: u32, off1: i32, sz1: i32, w2: u32) bool {
    let (ob, rnb, offb, szb) = decode_mem_span(w2);
    if !ob || rnb != rn1 {
        return false;
    }
    return off1 + sz1 <= offb || offb + szb <= off1;
}

// ---- Pass 1: Local Redundant Move, Copy Propagation, Zero-Reg Prop, Zero-Ext & Dead-Write Elim ----

const fn kill_copy_reg(copy_of: &mut [u8; 32], copy_roots: &mut u32, r: u32) {
    if r >= 31 {
        return;
    }
    copy_of[r as usize] = NO_REG;
    let bit = 1u32 << r;
    if (*copy_roots & bit) == 0 {
        return;
    }
    *copy_roots &= ~bit;
    // If `r` is the root of an equivalence class, promote its first member to be the new root.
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

const fn root_of(copy_of: &[u8; 32], r: u32) u32 {
    if r >= 31 {
        return r;
    }
    let c = copy_of[r as usize];
    return ast::pick(c != NO_REG, c, r);
}

const fn kill_copy32_reg(copy32: &mut [u8; 32], copy32_srcs: &mut u32, r: u32) {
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

// Compute the known upper-zero bit width (1, 8, 16, 32, or 0 for 64/unknown) written into `rd` by `mi`.
const fn inst_zbits(mi: MInst, zbits: &[u8; 32]) u8 {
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
        // Every 32-bit GP write clears bits 63..32 on ARM64.
        if mi.op == MO_BITF && mi.sub == 2 {
            // ubfm wD, wN, #immr, #imms (`ubfx` / `lsr` / `uxtb` / `uxth`).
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
            let v = w >> 5 & 0xFFFF;
            if v <= 1 {
                return 1;
            }
            if v <= 0xFF {
                return 8;
            }
            return 16;
        }
        if mi.op == MO_CSEL {
            if (w & 0x7FFF0FE0) == 0x1A9F07E0 {
                // cset wD, cond (csinc wD, wzr, wzr, inv)
                return 1;
            }
            if (w & 0x7FE00C00) == 0x1A800000 {
                // csel wD, wN, wM, cond preserves narrow upper-zero width when both inputs fit.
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
                // csinc wD, wN, wzr, cond -> wN or 1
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
            // Unshifted 32-bit `and`/`orr`/`eor` register.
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
            // and/ands wD, wN, #imm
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
            // orr/eor wD, wN, #imm preserves narrow upper-zero width when mask fits.
            let zn = zbits[mi.rn as usize];
            if zn != 0 && zn <= 16 {
                let (ok, mask) = a::logical_imm_value(w >> 10 & 0x1FFF, false);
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
    // 64-bit writes that still guarantee tight upper-zero bounds.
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
        let v = w >> 5 & 0xFFFF;
        if v <= 1 {
            return 1;
        }
        if v <= 0xFF {
            return 8;
        }
        return 16;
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
        let zn = zbits[mi.rn as usize];
        if zn != 0 && zn <= 16 {
            let (ok, mask) = a::logical_imm_value(w >> 10 & 0x1FFF, true);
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
    if (mi.op == MO_OTHER || mi.op == MO_LDR && mi.sub == 6) && ((w & 0x3FFFFC00) == 0x38BFC000 || (w & 0x3FFFFC00) == 0x08DFFC00) {
        // `ldapr` / `ldar` unsigned atomic loads zero-extend narrow widths.
        let sz = w >> 30;
        if sz == 0 {
            return 8;
        }
        if sz == 1 {
            return 16;
        }
        if sz == 2 {
            return 32;
        }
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

// Whether instruction `mi` produces exact zero (all 64 bits 0) in its GP destination `dst < 31`.
const fn writes_zero64(mi: MInst, zero_mask: u32) bool {
    if (mi.fl & MF_FP) != 0 || mi.dst >= 31 {
        return false;
    }
    let w = mi.w;
    if mi.op == MO_MOVK && mi.sub == 2 && (w >> 5 & 0xFFFF) == 0 {
        // movz xD/wD, #0
        return true;
    }
    if mi.op == MO_MOV && (w & 0x7FE0FFE0) == 0x2A0003E0 {
        let rm = w >> 16 & 31;
        return rm == 31 || (zero_mask & 1u32 << rm) != 0;
    }
    if mi.op == MO_ALU_REG && mi.sub == 0 && mi.sz == 2 && mi.rn == mi.rm && mi.imm == 0 && (w >> 22 & 3) == 0 {
        // eor rd, r, r
        return true;
    }
    return false;
}

// Rewrite a source GP register field in `w` from `r` to `s` (both `< 31`, or `s == 31` when `zr_ok`).
const fn sub_reg(copy_of: &[u8; 32], copy32: &[u8; 32], r: u32, only32: bool) u32 {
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

const fn forward_operands(mi: MInst, copy_of: &[u8; 32], copy32: &[u8; 32], zero_mask: u32) (bool, u32) {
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
        // GP -> V (`fmov_gv` to_v, `scvtf`, `ucvtf`): reads GP `rn`.
        let rn = w >> 5 & 31;
        let nr = sub_reg(copy_of, copy32, rn, only32);
        if nr != rn {
            w = w & ~(0x1Fu32 << 5) | nr << 5;
            return (true, w);
        }
    }

    return (false, w);
}

// Rewrite every GP read of `from_r` in `mk` to `to_r`. Returns `(true, nw)` only when every read of
// `from_r` in `mk` is rewritten (verified by re-decoding `nw`).
const fn rewrite_reg_reads(mk: MInst, from_r: u32, to_r: u32) (bool, u32) {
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

// Rewrite every FP/SIMD read of `from_v` in `mk` to `to_v`. Returns `(true, nw)` only when every read
// of `from_v` was rewritten cleanly and `mk`'s write mask is unchanged.
const fn rewrite_fp_reg_reads(mk: MInst, from_v: u32, to_v: u32) (bool, u32) {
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

// Decode a constant-materializing instruction:
//   kind=1: full constant write (`movz`, `movn`, or `orr rd, zr, #imm`) with value `val`
//   kind=2: `movk` with 16-bit slice `val` at bit shift `sh` (0/16/32/48)
//   kind=0: not a constant move.
const fn decode_mov_const(mi: MInst) (u8, u64, u32) {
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

const fn kill_vcopy_reg(vcopy_of: &mut [u8; 32], vcopy_w: &mut [u8; 32], r: u32) {
    vcopy_of[r as usize] = NO_REG;
    vcopy_w[r as usize] = 0;
    for k in 0..32usize {
        if vcopy_of[k] == r as u8 {
            vcopy_of[k] = NO_REG;
            vcopy_w[k] = 0;
        }
    }
}

const fn vsub_reg(vcopy_of: &[u8; 32], vcopy_w: &[u8; 32], r: u32, req_w: u8) u32 {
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

const fn forward_fp_operands(mi: MInst, vcopy_of: &[u8; 32], vcopy_w: &[u8; 32]) (bool, u32) {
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

fn pass1_segment(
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

    // 1A: Forward pass — redundant move/zero-ext elimination + copy/zero propagation.
    for i in lo..hi {
        let mut mi = insts[i];
        if (mi.fl & (MF_DEAD | MF_PIN)) != 0 {
            continue;
        }
        let w = mi.w;

        // Deduplicate `movi.2d v31, #0` (0x6F00E41F) within a segment.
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

        // Check redundant self-move / redundant zero-ext / redundant zero-load before rewriting.
        if mi.op == MO_MOV {
            if (mi.fl & MF_FP) != 0 {
                // 128-bit `vmov vR.16b, vR.16b` is a pure no-op; also eliminate exact duplicate `vmov`/`fmov`.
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
            // `movz xD/wD, #0` when `D` is already 0.
            insts.index_mut(i).fl |= MF_DEAD;
            stats.mov_elim += 1;
            changed = true;
            continue;
        } else if mi.op == MO_BITF && mi.sub == 2 && (mi.fl & MF_SF64) == 0 && mi.dst < 31 && mi.rn < 31 {
            // `uxtb` / `uxth` (`ubfm wD, wN, #0, #7/#15`).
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
                // Fuse `lsr rT, rN, #k; uxtb/uxth wD, wT` -> `ubfx rD, rN, #k, #8/#16`, and
                // `orr xT, xN, #imm; uxtb wD, wT` -> `orr wD, wN, #(imm & 0xFF)` (1B kills dead `rT`).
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
            // Redundant `and rd, rn, #0xFF/#0xFFFF/#0xFFFFFFFF` when `zbits[rn]` already fits,
            // or `and xD, xS, #0xFFFFFFFF` -> `mov wD, wS` (0-cycle rename on Apple Silicon).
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
            // `tst rn, #mask` when `mask` covers all known active bits of `rn` and only EQ/NE consume flags
            // -> `cmp rn, #0` (lets pass2 2B fold into `adds`/`subs`/`ands` and 2C fuse into `cbz`/`cbnz`).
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

        // Redundant constant materialization or `add xD, sp, #imm` when `dst` already holds exact value.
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

        // Forward copies and known-zero registers into `mi`'s operands (GP and FP/SIMD).
        let (fwd, fw) = forward_operands(mi, &copy_of, &copy32, zero_mask);
        if fwd {
            mi = decode_minst(fw, mi.src, false);
            insts[i] = mi;
            stats.copy_prop += 1;
            changed = true;
            // Re-check self-move after operand forwarding (e.g. `mov x1, x0; mov x0, x1` -> `mov x0, x0`).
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

        // Update register tracking tables for every GP register written by `mi`.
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

    // Demand-driven `mov wA, wA` elimination: delete 32-bit zero-extension self-moves whose upper
    // 32 bits are never observed before `A` is overwritten or dead.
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

    // Also forward copies into a trailing `cbz`/`cbnz`/`tbz`/`tbnz` at `hi` if it is not a branch target.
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

    // 1B: Backward pass — local dead-write and dead-flag elimination within `[lo..hi)`, plus cross-branch
    // dead elimination of pure `cset`/`csel`/`mov`/`movk` writes proved dead at `hi`.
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

    // 1C: Local backward copy coalescing — for `mov rd, rs` where `rs` is dead after `i`,
    // retarget `rs`'s producer in `[lo..i)` directly to `rd` when `rd` is untouched in `(p..i)`.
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
        // Check `rs` is dead after `i`.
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
        // Scan backward to find `rs`'s producer with no intervening use/def of `rd`;
        // intervening reads of `rs` are rewritten to `rd` when `p` produces exact 64-bit value.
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
                        // `movz rs, #imm` + chain of `movk rs, #imm` -> retarget entire chain to `rd`.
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

// ---- Pass 2: Flag Reuse, Duplicate Compare Elim & Compare-Branch Fusion ----

// Whether NZCV is provably dead starting at index `start` (overwritten before any read, or reaches
// the function epilogue / an unconditional branch/call/return without reading flags).
const fn flags_dead_from(insts: &Vector<MInst>, flags: []u8, start: usize, allow_target_end: bool) bool {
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
            // `b`, `ret`, `br`: unconditional control transfer (flags not live across blocks).
            if mk.sub == 0 || mk.sub == 6 || mk.sub == 7 {
                return true;
            }
            // `PF_FIXUP` `cbz`/`tbz` jumps to a LIR block (flags dead there); keep scanning fallthrough.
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

// Verify NZCV is dead on BOTH fallthrough and target of `b.cond` at `br_idx`.
const fn flags_dead_after_bcond(insts: &Vector<MInst>, flags: []u8, br_idx: usize) bool {
    if !flags_dead_from(insts, flags, br_idx + 1, true) {
        return false;
    }
    // `PF_FIXUP` (bit 2): jumps to a LIR `blk_at` target where flags are never live across blocks.
    if (flags[br_idx] & 4) != 0 {
        return true;
    }
    // Already-patched internal `b.cond`: check its exact target instruction stream too (e.g. CAS loops
    // where `b.ne` jumps to `cset`).
    let bw = insts[br_idx].w;
    let off_w = sext(bw >> 5 & 0x7FFFF, 19) as i64;
    let tgt = br_idx as i64 + off_w;
    if tgt < 0 || tgt >= insts.len() as i64 {
        return false;
    }
    return flags_dead_from(insts, flags, tgt as usize, false);
}

// Resolve the target instruction index of branch `br_idx` (`insts.len()` for function epilogue,
// `0xFFFFFFFF` if unknown/external).
const fn branch_target(insts: &Vector<MInst>, flags: []u8, fix_tgt: []u32, br_idx: usize) usize {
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

// Whether GP register `rbit` is provably dead starting at `start` (overwritten before any read, or
// reaches function return/epilogue for non-return caller-saved `x4..x15`), following at most 1 hop
// across an unconditional branch `b` and (when `can_fork`) checking both paths of 1 conditional branch.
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

const fn reg_dead_from(insts: &Vector<MInst>, flags: []u8, fix_tgt: []u32, start: usize, rbit: u64, dead_at_ret: u64) bool {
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

// Verify GP register `rbit` is provably dead on BOTH fallthrough and taken target of branch `br_idx`.
const fn reg_dead_after_br(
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

// Collect the condition-code bitmask read by all flag consumers of `insts[cmp_idx]`, returning
// `(ok, cc_mask)` where `ok` is true iff every consumer is a known conditional op and NZCV is dead after.
const fn collect_flag_consumers(insts: &Vector<MInst>, flags: []u8, cmp_idx: usize, hi: usize) (bool, u32) {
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
                return (false, 0); // adc/sbc or unknown flag reader
            }
        }
        if (mk.fl & MF_WFLAGS) != 0 {
            return (cc_mask != 0, cc_mask);
        }
        k += 1;
    }
    // Check segment-end instruction at `hi`.
    if hi < insts.len() {
        let mh = insts[hi];
        if (flags[hi] & 1) == 0 && mh.op == MO_BR && mh.sub == 1 {
            // Trailing `b.cond`.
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
            // Target boundary: verify NZCV is dead from `hi` (guards internal merges like CAS `cset`).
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
        // Segment reaches end of function body (falls into epilogue / `ret`): NZCV is dead.
        return (cc_mask != 0, cc_mask);
    }
    return (false, 0);
}

// Mask of condition codes depending only on N and Z: EQ(0), NE(1), MI(4), PL(5).
const CC_NZ_ONLY: u32 = 1u32 << 0 | 1u32 << 1 | 1u32 << 4 | 1u32 << 5;
// Mask of condition codes valid when V == 0 (ands/bics): EQ, NE, MI, PL, GE(10), LT(11), GT(12), LE(13).
const CC_NZV0_ONLY: u32 = CC_NZ_ONLY | 1u32 << 10 | 1u32 << 11 | 1u32 << 12 | 1u32 << 13;

// Known upper-zero bit width (8, 16, 32, or 0 for unknown) of GP register `reg` immediately before
// instruction `p`, scanning backward within the dominating straight-line fallthrough (never crossing
// a branch target, call, unconditional control transfer, or volatile barrier).
const fn reg_zbits_before_d(insts: &Vector<MInst>, flags: []u8, p: usize, reg: u32, depth: u8) u8 {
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
            // `orr`/`eor rD, rN, #mask`: if `mask` fits in 8/16 bits, preserve narrow width of `rN`,
            // floored by the mask's own active bit width (`min_z`).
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
            // Plain `csel`: narrow width is the max of both selected inputs.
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
            // Unshifted 32-bit `and`/`orr`/`eor` register.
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

// Whether GP register `reg` is provably 0 or 1 immediately before `p` in the straight-line block.
const fn reg_bool_before(insts: &Vector<MInst>, flags: []u8, p: usize, reg: u32) bool {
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

const fn reg_zbits_before(insts: &Vector<MInst>, flags: []u8, p: usize, reg: u32) u8 {
    return reg_zbits_before_d(insts, flags, p, reg, 1);
}

// Whether `mask` covers every bit below known upper-zero bound `z` (`z != 0`), so `(r & mask) == r`.
const fn mask_covers_zbits(z: u8, mask: u64) bool {
    return z != 0 && (z == 1 && (mask & 1) == 1 || z <= 8 && (mask & 0xFF) == 0xFF || z <= 16 && (mask & 0xFFFF) == 0xFFFF || z <= 32 && (mask & 0xFFFFFFFF) == 0xFFFFFFFF);
}

// Whether a 19-bit conditional branch at `hi` fits within `tbz`/`tbnz`'s 14-bit signed offset.
const fn tbz_fits(flags: []u8, fix_tgt: []u32, hi: usize, n: usize, bw: u32) bool {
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

// Decode a zero-comparison (`cmp rn, #0`, `cmp rn, wzr/xzr`, or `tst rn, rn`) into `(ok, sf, rn)`.
const fn decode_cmp_zero(w: u32) (bool, bool, u32) {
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

// Try upgrading producer `w` (writing `rd < 31` with width `sf`) to set NZCV identically for `cc_mask`.
// Returns `(ok, new_word)` (where `new_word == w` if `w` ALREADY sets compatible flags).
const fn try_upgrade_flag_producer(w: u32, rd: u32, sf: bool, cc_mask: u32) (bool, u32) {
    let w_sf = (w & 0x80000000) != 0;
    if w_sf != sf || (w & 31) != rd || rd >= 31 {
        return (false, 0);
    }
    // `add`/`sub`/`adds`/`subs` immediate, shifted reg, or extended reg -> ONLY N and Z match `cmp #0`!
    let is_addsub_imm = (w & 0x1F800000) == 0x11000000;
    let is_addsub_reg = (w & 0x1F200000) == 0x0B000000;
    let is_addsub_ext = (w & 0x1F200000) == 0x0B200000;
    if is_addsub_imm || is_addsub_reg || is_addsub_ext {
        if (cc_mask & ~CC_NZ_ONLY) != 0 {
            return (false, 0);
        }
        return (true, w | 0x20000000);
    }
    // `and`/`ands` immediate (opc 0 -> 3) or `and`/`bic`/`ands`/`bics` shifted reg (opc 0 -> 3):
    // N, Z, and V(=0) all match `cmp #0`!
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

fn pass2_segment(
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

    // 2A: Duplicate `cmp`/`cmn`/`tst` elimination within `[lo..hi)`, seeding from a dominating
    // fallthrough compare across conditional branches when `lo` is not a branch target.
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

    // 2B: Flag reuse — upgrade `add`/`sub`/`and`/`bic` + `cmp rd, #0` -> `adds`/`subs`/`ands`/`bics` + delete `cmp`.
    for j in lo..hi {
        let mj = insts[j];
        if (mj.fl & (MF_DEAD | MF_PIN)) != 0 {
            continue;
        }
        // Match `cmp rn, #0`, `cmp rn, xzr/wzr`, or `tst rn, rn`.
        let (cz_ok, sf, rn) = decode_cmp_zero(mj.w);
        if !cz_ok {
            continue;
        }
        let (cok, cc_mask) = collect_flag_consumers(insts, flags, j, hi);
        if !cok || cc_mask == 0 {
            continue;
        }
        let rbit = gbit(rn, false);
        // Scan backward to find the defining instruction of `rn` with no intervening NZCV/reg hazards.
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

    // 2B2: `cset wD, cc1` (+ optional `eor wD, wD, #1`) + `cmp wD, #0` / `tst wD, #mask` (bit 0 set)
    // feeding EQ/NE `csel` (and/or trailing `b.eq`/`b.ne`) -> rewrite consumers to `cc1` and delete test
    // (and dead `cset`).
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
        // Verify every in-segment consumer of `j` is `MO_CSEL` or a final `MO_CCMP` (`sub == 0`).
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
                    // Rewrite every `MO_CSEL`/`MO_CCMP` consumer in `(j..hi)` and optional trailing `b.eq`/`b.ne`.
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

    // 2B3: 0/1-producing op (`lsr xD, xS, #63`, `lsr wD, wS, #31`, 1-bit `ubfx`, `and rD, rS, #1`)
    // + `cmp rD, #0` feeding only `cset rE, ne/eq` -> delete `cmp`, replace `cset ne` with `mov`
    // (or retarget producer directly to `rE` when `rD` is dead), replace `cset eq` with `eor #1`.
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
        // Reject if a trailing `b.cond` at `hi` reads these flags.
        if !all_cset || n_cons == 0 || ck == hi && hi < n && (flags[hi] & 1) == 0 && insts[hi].op == MO_BR && insts[hi].sub == 1 {
            continue;
        }
        // Scan backward in `[lo..j)` for the producer of `test_rn` and verify it strictly yields 0 or 1.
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
        // Delete `cmp test_rn, #0` and rewrite every `cset` consumer.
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
                // Raw `csinc` cond `EQ` encodes `cset rd, ne` (`test_rn != 0`); `NE` encodes `cset rd, eq` (`test_rn == 0`).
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

    // 2B4: `cset rT, cc; ...; orr rD, rA, rT` -> `csinc rD, rA, wzr, raw_cond` when `rA` is 0/1
    // (`zbits[rA] == 1`), NZCV is unmodified between `cset` and `orr`, and `rT` is dead after `orr`.
    // Also `lsr xD, xS, #k; uxtb/uxth wD, wD` -> `ubfx`, and `csel rD, rA, rB, cc; cmp rD, rA/rB`
    // -> `ccmp` with `#6` when `rD` is dead after `cmp`.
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
            // 2B4: `orr rD, rA, rT` after `cset rT, cc` when `rA` is 0/1.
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
                                // Defer to `2C` (`ccmp + b.eq/b.ne`, no register write) when `rd` feeds a trailing `cbz`/`cbnz` and dies there.
                                let dbit_o = gbit(rd, false);
                                let cbz_tail = hi < n && (flags[hi] & 1) == 0 && insts[hi].op == MO_BR && insts[hi].sub == 2 && (insts[hi].w & 31) == rd && (insts[hi].w & 0x80000000) != 0 == w_sf && (live_after_br & dbit_o) == 0;
                                let mut val_ok = !cbz_tail && zb[r_a as usize] == 1;
                                if !val_ok && !cbz_tail {
                                    // Also exact when `rd` is ONLY tested by `cmp #0 (EQ/NE)` and dead afterward:
                                    // `(rA | 1) != 0` iff `1 != 0`.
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
                                    // Verify `r_t` is dead after `j` (or overwritten by `rd == r_t`).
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
            // 2B5: `lsr xD/wD, xS/wS, #k; ...; uxtb/uxth wD2, wD` -> `ubfx` when `xD` dead (or `wD2 == wD`).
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
                                    // Check `ps` unmodified in `(p..j)` and `rn` dead after `j` (or `rn == rd`).
                                    let mut s_clob = false;
                                    for k in p + 1..j {
                                        if (insts[k].fl & MF_DEAD) == 0 && (insts[k].wr & sbit) != 0 {
                                            s_clob = true;
                                            break;
                                        }
                                    }
                                    let mut rn_dead = rn == rd;
                                    if !rn_dead {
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
                                        rn_dead = !used && (ovw || (live_at_hi & rbit) == 0);
                                    }
                                    if !s_clob && rn_dead {
                                        let nw = a::bitfield(psf, 2, rd, ps, pimmr, pimmr + imms);
                                        insts.index_mut(p).fl |= MF_DEAD;
                                        insts[j] = decode_minst(nw, insts[j].src, false);
                                        stats.mov_elim += 1;
                                        changed = true;
                                    }
                                }
                            } else if (mp.fl & (MF_LOAD | MF_WB | MF_VOL | MF_FP)) == MF_LOAD && !rn_read {
                                // 2B5b: `ldr wS/xS, [base, #off]; ...; uxtb/uxth wD, wS` -> `ldrb/ldrh wD, [base, #off]`
                                // on little-endian ARM64 when `wS` is dead after `j` (or `wD == wS`).
                                let (sok, sm, sload, srt, srn, soff) = decode_single_ldst(mp.w);
                                let new_m = ast::pick(imms == 7, a::M_B, a::M_H);
                                let wide_enough = sm == a::M_W || sm == a::M_X || imms == 7 && sm == a::M_H;
                                if sok && sload && srt == rn && wide_enough {
                                    let mut rn_dead = rn == rd;
                                    if !rn_dead {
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
                                        rn_dead = !used && (ovw || (live_at_hi & rbit) == 0);
                                    }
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
                                // 2B5c: `sub wD/xD, wX/xX, #lo; ...; uxtb wT, wD; ...; cmp wT, #span; b.ls/lo/hi/hs`
                                // When `zbits[X] <= 8` and `lo + span < 256` (or `<= 256` for `lo`/`hs`), 32-bit unsigned
                                // `cmp wD, #span` agrees with `cmp uxtb(wD), #span` for all `X in 0..255`.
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
                                                // Check `rd` (`wT`) is dead after `q`.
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
            // 2B6: `csel rD, rA, rB, cc; cmp rD, rA/rB/#0` -> `ccmp ..., #6, ...`
            // Fires when:
            //   (a) `rD` is dead after `cmp`, OR
            //   (b) `hi` is `b.CC tgt`, `rD` is dead on the `rD == other` side, and `rD == alt`, OR
            //   (c) `hi` is `b.CC tgt` (`taken_on_eq`), `rD` is dead on `tgt`, and all fallthrough reads
            //       of `rD` can be rewritten to `alt` (with `rD` dead leaving fallthrough block).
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
        // 2B7: `cmp a, b; csel d, a/b, b/a, cc (min/max); cmp x, d (or d, x); b.CC` -> `cmp x, a; ccmp x, b, #nzcv, keep; b.CC`
        // Eliminates `csel` and 1 `cmp` (4 insns -> 3 insns) when `d` is dead after `cmp`.
        if hi < n && (flags[hi] & 1) == 0 && insts[hi].op == MO_BR && insts[hi].sub == 1 && flags_dead_after_bcond(
            insts,
            flags,
            hi,
        ) {
            let b_cc = insts[hi].sz as u32;
            // Locate last live instruction `j` before `hi`: must be `cmp`.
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
                                // kind: 1=umin, 2=umax, 3=smin, 4=smax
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
                                // Determine whether `b_cc` matches a pure conjunction/disjunction over (x rel qa) and (x rel qb).
                                let mut keep_cc: u32 = 16;
                                let mut nzcv: u32 = 0;
                                if d_is_rhs {
                                    // `cmp x, mm(qa, qb); b.CC`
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
                                    // `cmp mm(qa, qb), x/#imm; b.CC`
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
        // 2B8 & 2B9: Trailing `cbz`/`cbnz rD, L` fed by `csel`/`csinc` with zero arm:
        //   2B8: `cset rT, cc0; cmp a, b; csel/csinc rD, rT, zr, cc1; cbz/cbnz rD, L` -> `ccmp a, b, #nzcv, cc; b.cc L` (4 -> 2 insns)
        //   2B9: `csel/csinc rD, rA, zr, cc; cbz/cbnz rD, L` -> `ccmp rA, #0, #nzcv, cc; b.eq/b.ne L`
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
                        // Also recognize `cmp rZ, #0; csel rD, rArm, rZ, ne` / `csel rD, rZ, rArm, eq`
                        // where `rZ` is proven 0 on the false arm (`eq`).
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
                            // Try 2B8 first: `cset r_arm, cc0; cmp a, b; csel/csinc hi_rt, r_arm, zr, eff_cc; cbz/cbnz hi_rt`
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
        // 2B10: Trailing `cbz`/`cbnz rD, L` fed by single-bit extract (`lsr #63/#31`, `ubfx #bit, #1`)
        // or single-bit mask (`and rD, rN, #(1 << bit)`) with `rD` dead after `hi` -> `tbz`/`tbnz rN, #bit, L`.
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

    // 2C: Compare-branch fusion at segment end `hi` (`b.eq` / `b.ne` / `b.lt` / `b.ge` / `b.mi` / `b.pl` not a branch target).
    if hi < n && (flags[hi] & 1) == 0 {
        let mut mh = insts[hi];
        if mh.op == MO_BR && mh.sub == 1 && (mh.sz == a::EQ as u8 || mh.sz == a::NE as u8) {
            if flags_dead_after_bcond(insts, flags, hi) {
                let nz = mh.sz == a::NE as u8;
                let bw = mh.w;
                let old_off = sext(bw >> 5 & 0x7FFFF, 19) * 4;
                // Scan backward past up to 4 live flag-independent instructions to locate the flag setter.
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
                        // Case 1: `cmp rn, #0` / `cmp rn, xzr` / `tst rn, rn` -> `cbz`/`cbnz`.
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
                            // Case 2: `tst rn, #mask` or dead-dest `ands rd, rn, #mask` ->
                            // `tbz`/`tbnz` for a single power-of-2 bit (within 14-bit range), or
                            // `cbz`/`cbnz` when `mask` covers all known non-zero bits of `rn`.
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
            // Case 3: `cset wD, cc; ...; cbz/cbnz/tbz#0/tbnz#0 wD, tgt` (with NZCV unmodified) ->
            // `b.!cc`/`b.cc tgt`, deleting `cset` when `wD` is provably dead after the branch.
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
                        if !rt_read_after && (live_after_br & rbit) == 0 {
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
            // Case 3b: dead-dest `and rt, rn, #mask; ...; cbz/cbnz rt, tgt` -> `tbz`/`tbnz` (single bit,
            // within 14-bit range) or `cbz`/`cbnz rn, tgt` (when `mask` covers all known non-zero bits).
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
            // Case 3c: dead-dest `eor rt, rn, #1; ...; tbz#0/tbnz#0 rt, tgt` -> `tbnz#0/tbz#0 rn, tgt`.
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
            // Case 3d: `cset rT, cc; ...; orr/and rD, rA, rT; ...; cbz/cbnz rD, tgt` ->
            // `ccmp rA, #0, #0, !cc; b.eq/b.ne tgt` (for `orr`, or `ccmp rA, #0, #4, cc` for `and` when
            // `rA` is 0/1) when `rD`, `rT`, and NZCV are dead after the branch.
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
            // Case 4: `add`/`sub`/`and`/`bic` + (up to 4 flag-independent insts) + `cbz`/`cbnz` ->
            // `adds`/`subs`/`ands`/`bics` + `b.eq`/`b.ne` (enables 1-uop macro-op fusion on Apple
            // Silicon / ARM Neoverse) when NZCV is provably dead after the branch.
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

// ---- Pass 3: Store-to-Load Forwarding, Redundant Load CSE & Dead Stack-Store Elim ----

// Emit a replacement instruction word (or 0 to delete, `0xFFFFFFFF` if unsupported) forwarding stored
// register `r1` of kind `m1` into a load of `r2`.
const fn fwd_store_word(m1: u32, r1: u32, r2: u32) u32 {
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

// Emit a replacement word (or 0 to delete, `0xFFFFFFFF` if unsupported) for CSE'ing an already-loaded
// register `r1` of kind `m1` into a duplicate load of `r2` (same exact kind `m1`).
const fn cse_load_word(m1: u32, r1: u32, r2: u32) u32 {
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

const fn extend_live_cross(
    l_in: &mut Vector<u64>,
    l_out: &mut Vector<u64>,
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
    for bk in b0..b1 {
        l_out[bk] |= rbit;
        l_in[bk + 1] |= rbit;
    }
}

fn pass3_segment(
    insts: &mut Vector<MInst>,
    flags: []u8,
    l_in: &mut Vector<u64>,
    l_out: &mut Vector<u64>,
    z_iblk: []u32,
    lo: usize,
    hi: usize,
    live_at_hi: u64,
    stats: &mut MirStats,
) (bool, u64) {
    let mut changed = false;
    let mut extra_live: u64 = 0;
    let n = insts.len();

    // 3A: Store-to-load forwarding from `str` and `stp` (window 24, crossing non-target conditional branches).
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
                                extend_live_cross(l_in, l_out, z_iblk, hi, j, src_bit);
                            }
                            stats.st_ld_fwd += 1;
                            changed = true;
                            continue;
                        } else if fw != 0xFFFFFFFF {
                            insts[j] = decode_minst(fw, mj.src, false);
                            if j >= hi && src_bit != 0 {
                                extra_live |= src_bit;
                                extend_live_cross(l_in, l_out, z_iblk, hi, j, src_bit);
                            }
                            stats.st_ld_fwd += 1;
                            changed = true;
                            // Update live masks for the rewritten `mov` instruction.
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
                                extend_live_cross(l_in, l_out, z_iblk, hi, j, pair_bits);
                            }
                            stats.st_ld_fwd += 1;
                            changed = true;
                            continue;
                        } else if fw1 == 0 && fw2 != 0xFFFFFFFF || fw2 == 0 && fw1 != 0xFFFFFFFF {
                            let fw = ast::pick(fw1 == 0, fw2, fw1);
                            insts[j] = decode_minst(fw, mj.src, false);
                            if j >= hi && pair_bits != 0 {
                                extra_live |= pair_bits;
                                extend_live_cross(l_in, l_out, z_iblk, hi, j, pair_bits);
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
                            // Fold `stp r1a, r1b, [rn1, #off1]; ldp d1, d2, [rn1, #off1]; ...; stp d1, d2, [rn3, #off3]`
                            // across up to 16 non-interfering instructions when `d1, d2` are dead after the second `stp`
                            // (e.g. `q30/q31` aggregate copy bounces).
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
            if (mj.fl & (MF_STORE | MF_WB | MF_VOL)) == MF_STORE {
                // 3D: Redundant store of exact value just loaded from the same address (`ldr`/`ldp` -> `str`/`stp`).
                let (sok2, sm2, sload2, srt2, srn2, soff2) = decode_single_ldst(mj.w);
                if sok2 && !sload2 && sm2 == m1 && srn2 == rn1 && (alive_a && soff2 == off1 && srt2 == r1a || alive_b && soff2 == off1 + sz1 && srt2 == r1b) {
                    insts.index_mut(j).fl |= MF_DEAD;
                    stats.dead_store += 1;
                    changed = true;
                    continue;
                }
                if is_pair && alive_a && alive_b {
                    let (pok2, pm2, pload2, pr1, pr2, prn2, poff2) = decode_pair_ldst(mj.w);
                    if pok2 && !pload2 && pm2 == m1 && prn2 == rn1 && poff2 == off1 && pr1 == r1a && pr2 == r1b {
                        insts.index_mut(j).fl |= MF_DEAD;
                        stats.dead_store += 1;
                        changed = true;
                        continue;
                    }
                }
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

    // 3B: Redundant load elimination (load CSE within BB, window 24).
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
        // If this load clobbered its own base register (`ldr x0, [x0]`), later loads from `rn1` use the new base.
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
                                extend_live_cross(l_in, l_out, z_iblk, hi, j, src_bit);
                            }
                            stats.ld_cse += 1;
                            changed = true;
                            continue;
                        } else if fw != 0xFFFFFFFF {
                            insts[j] = decode_minst(fw, mj.src, false);
                            if j >= hi && src_bit != 0 {
                                extra_live |= src_bit;
                                extend_live_cross(l_in, l_out, z_iblk, hi, j, src_bit);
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
                                extend_live_cross(l_in, l_out, z_iblk, hi, j, pair_bits);
                            }
                            stats.ld_cse += 1;
                            changed = true;
                            continue;
                        } else if fw1 == 0 && fw2 != 0xFFFFFFFF || fw2 == 0 && fw1 != 0xFFFFFFFF {
                            let fw = ast::pick(fw1 == 0, fw2, fw1);
                            insts[j] = decode_minst(fw, mj.src, false);
                            if j >= hi && pair_bits != 0 {
                                extra_live |= pair_bits;
                                extend_live_cross(l_in, l_out, z_iblk, hi, j, pair_bits);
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
            if (mj.fl & (MF_STORE | MF_WB | MF_VOL)) == MF_STORE {
                // 3D: Redundant store of exact value just loaded from the same address (`ldr`/`ldp` -> `str`/`stp`).
                let (sok2, sm2, sload2, srt2, srn2, soff2) = decode_single_ldst(mj.w);
                if sok2 && !sload2 && sm2 == m1 && srn2 == rn1 && (alive_a && soff2 == off1 && srt2 == r1a || alive_b && soff2 == off1 + sz1 && srt2 == r1b) {
                    insts.index_mut(j).fl |= MF_DEAD;
                    stats.dead_store += 1;
                    changed = true;
                    continue;
                }
                if is_pair && alive_a && alive_b {
                    let (pok2, pm2, pload2, pr1, pr2, prn2, poff2) = decode_pair_ldst(mj.w);
                    if pok2 && !pload2 && pm2 == m1 && prn2 == rn1 && poff2 == off1 && pr1 == r1a && pr2 == r1b {
                        insts.index_mut(j).fl |= MF_DEAD;
                        stats.dead_store += 1;
                        changed = true;
                        continue;
                    }
                }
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

    // 3C: Dead store elimination for overwritten stack/frame stores (or trap-free same-base stores).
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
            // For non-stack bases, stop at any potentially trapping non-stack memory access.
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

// ---- Pass 4: Windowed `ldp`/`stp` Pairing (Window 12) & Pre/Post-Index Addressing ----

// Fold `add xD, xBase, #imm1` into following single/pair loads and stores `[xD, #imm2]` -> `[xBase, #(imm1 + imm2)]`
// within `[lo..hi)`, deleting the `add` when `xD` is dead afterward (both `xD != xBase` and `xD == xBase`).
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
    // Chained 64-bit `add`/`sub xE, xD, #imm2` -> `add`/`sub xE, xBase, #(imm1 + imm2)`.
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
        // Fold `movz xD, #off; ldr/str [sp, xD]` -> `ldur/stur [x29, #(off - fp_delta)]` when in range.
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
                    // `x_base` changed; stop folding, check remaining uses of `x_d`.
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
            // In-place `add xD, xD, #imm1`: fold only when every use of `xD` before overwrite/end is
            // foldable and `xD` is overwritten or dead at `hi`, so the `add` itself disappears.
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

// Collapse contiguous runs of 4+ 8-byte `str xzr, [base, #off]` (ascending or descending,
// including offsets 512..1008 above `stp xzr` range!) into `movi.2d v31, #0; stp q31, q31`.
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
        // Verify `v31` is not read in `(j..hi)` or live out at `hi`.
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

// Hoist a shared `add xT, sp, #base` for clusters of >= 2 adjacent `[sp, #>504]` `M_X` load/store pairs
// that were out of both `[sp, #0..504]` and `[x29, #-512..504]` range, folding `2*K` single accesses into
// `1 + K` instructions (net `-(K - 1)` insns) in-place with zero instruction insertions.
fn pass4_hoist_sp_oob(
    insts: &mut Vector<MInst>,
    lo: usize,
    hi: usize,
    live_at_hi: u64,
    fp_delta: i32,
    stats: &mut MirStats,
) bool {
    let mut changed = false;
    // Collect disjoint adjacent `[sp, #>504]` `M_X` pairs `(p_i, p_j, is_load, rt1, rt2, lo_off, mode)`.
    // `mode`: 1 = sink `i` to `j`, 2 = hoist `j` to `i`.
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
                        // Prefer sink (`mode = 1`) so Pair 0 leaves slot `i` free for `add xT, sp, #base`.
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

    // Greedily pick clusters starting from an anchor pair `a` with `pmode[a] == 1` (slot `pi[a]` free for `add`).
    let mut used: [bool; 16] = [false; 16];
    for a in 0..np {
        if used[a] || pmode[a] != 1 {
            continue;
        }
        let mut min_o = poff[a];
        // Collect all unused pairs `b >= a` within 504 bytes of `min_o`.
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
        // Find a dead scratch GP register `xT` (`x0..x17`, preferring `x17`, `x16`, `x9..x15`)
        // untouched in `[span_lo..span_hi]` and dead after `span_hi`.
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

// Whether a live store in the 16 instructions before `at` in `insts[lo..at]` writes part of
// `[off_lo, off_lo + pair_size)` off `rn` without writing the exact same full range (`stp` / wide `str`).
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
                            // Try hoisting load `j` up to `i`.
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
                            // Else try sinking load `i` down to `j`.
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
                            // Try sinking store `i` down to `j`.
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
                            // Else try hoisting store `j` up to `i`.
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
                    // If GP or FP/SIMD `ldp` failed only because `r1 == r2` or an intervening touch of `r2`,
                    // rename `j`'s local def-use chain (either killed before `hi` or dead at `live_at_hi`) to
                    // any caller-saved scratch register `xt` dead across `[i..=end_k]` and hoist `j` into `ldp` at `i`.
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
                                    // Must overwrite full register (not partial `movk`/`bfm`/writeback) so original `r2` dies here.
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
                                // Compute exact register liveness immediately after `end_k` from `live_at_hi`.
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
        // Case 1: Single load/store `[rn, #0]` (post-index) or `[rn, #delta]` (pre-index) + `add/sub rn, rn, #delta`.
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
        // Case 2: Pair load/store `[rn, #0]` (post-index) or `[rn, #delta]` (pre-index) + `add/sub rn, rn, #delta`.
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
        // Case 3: Pre-index — `add/sub rn, rn, #delta` at `i`, followed by `[rn, #0]` at `j`.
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
        // Case 4: Shifted/extended `add xD, xN, xM/wM, {lsl/uxtw/uxtx/sxtw} #s` (`s <= 4`)
        // followed by matching `[xD, #0]` loads/stores -> `ldr/str rt, [xN, xM/wM, opt #s]`.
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
                        // Break the address-generation latency chain on the first load even if `xD` stays live.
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

// ---- Pass 5: ARM64 Macro-Op-Fusion-Safe Local List Scheduler ----

// Whether two consecutive live instructions form an ARM64 macro-op fusion pair that MUST stay adjacent.
const fn is_macro_fused(a: MInst, b: MInst) bool {
    // Flag-setter immediately followed by conditional select / conditional compare.
    if (a.fl & MF_WFLAGS) != 0 && (b.fl & MF_RFLAGS) != 0 {
        return true;
    }
    // `movz`/`movn`/`movk` immediately followed by `movk` to the same register.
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

// Whether every memory access in unit `a` is provably disjoint from every memory access in unit `b`,
// given `wr_between` (registers written by units strictly between `a` and `b`).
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

    // Group adjacent macro-op fusion pairs into indivisible scheduling units.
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

    // Identify the last flag-writing unit when this chunk immediately precedes a `b.cond`.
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

    // Build exact dependency DAG (RAW, WAR, WAW, NZCV, and disjoint-offset-aware memory edges).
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

            // RAW (data dependence): full producer latency.
            if (awr & brd) != 0 {
                dep = true;
                elat = alat;
            }
            // WAW (output dependence).
            if (awr & bwr) != 0 {
                dep = true;
                if elat < 1 {
                    elat = 1;
                }
            }
            // WAR (anti-dependence).
            if (ard & bwr) != 0 {
                dep = true;
            }
            // NZCV flags.
            if (afl & MF_WFLAGS) != 0 && (bfl & (MF_RFLAGS | MF_WFLAGS)) != 0 {
                dep = true;
                if elat < 1 {
                    elat = 1;
                }
            }
            if (afl & MF_RFLAGS) != 0 && (bfl & MF_WFLAGS) != 0 {
                dep = true;
            }
            // Memory ordering (store vs load/store, load vs store).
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

    // Bottom-up critical-path priority computation.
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

    // Forward cycle-based list scheduling.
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
        // Hold back a sink flag-setter feeding a trailing `b.cond` whenever any other ready unit exists
        // so `cmp`/`adds`/`subs`/`ands` stays adjacent to `b.cond` for ARM64 macro-op fusion.
        let defer_tail = tail_flag_u < m && rlen > 1 && buf.s_ehead[tail_flag_u] == -1;
        // First try to pick a ready unit with `est <= cur_cyc`; otherwise advance `cur_cyc`.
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
            // Keep the flag-setter feeding a trailing `b.cond` as late as possible to preserve fusion.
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
        // Remove `pick_pos` from ready list (swap-pop).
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

        // Release dependent successors.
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

    // Write the scheduled instructions back into the live slots in order.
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
        // Never split a macro-op fusion pair across chunk boundaries.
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

// ---- Top-level MIR pipeline entry point ----

/// Optimize `code[0..n]` using `flags` (bit 0 = target, bit 1 = pinned, bit 2 = fixup) into `out` and `remap[0..=n]`.
/// Returns true iff `code` was modified (compacted, rewritten, or scheduled).
// Forward CFG dataflow computing proven upper-zero bit widths (`z_in[b * 32 + r]`) at every
// basic-block entry (`0` = unknown/64-bit, `1`/`8`/`16`/`32` = proven active width). Preserves
// AAPCS64 callee-saved GP registers (`x19..x28`) across `bl`/`blr` calls; stays conservative (`0`)
// at function entry, `MO_OTHER` pinned instructions, and any target in indirect-branch functions.
const fn zbits_step(mi: MInst, z: &mut [u8; 32]) {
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

// Return an NZCV nibble that evaluates ARM64 condition `cc` (0..13) to FALSE.
const fn nzcv_fail(cc: u32) u32 {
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

fn compute_cfg_zbits(buf: &mut MirBuf, flags: []u8) {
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
                    // Narrow proven upper-zero width along edges after `cmp wR, wR, uxtb/uxth` or
                    // `cmp wR/xR, #imm` when upper 32 bits are already known zero.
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

// Backward CFG liveness for GP registers (`0..31`) over basic blocks `z_blo..z_bhi`.
// Conservatively keeps any register live across `MF_CALL` (so `preserve_most`/IPRA/tick calls never
// lose live registers) and marks all AAPCS64 arg/special regs (`x0..x8`, `x16..x18`, `fp`, `lr`, `sp`)
// as read by calls.
const CALL_GP_RD: u64 = 0x600701FFu64 | SP_BIT;
const CALL_ALL_RD: u64 = 0x600701FFu64 | SP_BIT | 0xFFu64 << 32;
const CALL_FP_CLOB: u64 = 0xFFFF00FFu64 << 32;

const fn pair_round_csr(m: u64) u64 {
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

const fn decode_sp_reg_off(insts: &Vector<MInst>, flags: []u8, i: usize, rm: u32) (bool, i64) {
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

// Build shared `postreg::CfgBlock` CFG from `z_blo..z_bhi` and branch targets (including switch jump tables).
fn build_postreg_blocks(buf: &mut MirBuf, flags: []u8) {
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
                    // Switch jump table: `adr x16, +12; add x16, x16, xIdx, uxt* #2; br x16` followed
                    // immediately by contiguous `b L_case` entries -> exact union of case targets.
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

fn compute_cfg_liveness(buf: &mut MirBuf, flags: []u8) {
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

const fn seg_live_at(buf: &MirBuf, flags: []u8, idx: usize) u64 {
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

// Pre-liveness forward copy/zero propagation that carries `copy_of`/`copy32`/`zero_mask` across
// fallthrough conditional branches (`b.cc`/`cbz`/`tbz` into non-target instructions) so `compute_cfg_liveness`
// immediately sees newly-dead moves and deletes them in `pass1_segment`.
fn pass0_fallthrough_copy_prop(buf: &mut MirBuf, flags: []u8) bool {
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
                let mut cm = ast::pick(raw_clob != 0, raw_clob, 0x7FFFFu32);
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

// Decode an ARM64 `movz`/`movn` immediate materialization word `w` into `(ok, is_64, rd, val)`.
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

// Apply an ARM64 `movk` word `w` onto `(sf, rd, val)`. Returns `(ok, new_val)`.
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

// Whole-function non-escaped spill-slot & constant/symbol CSE pass via shared `codegen::postreg::solve`:
//   1. Self-verifying scan proves no instruction modifies `sp` or computes an address into `[lo..hi)`.
//   2. Delegates forward spill->reg tracking, backward dead spill-store elim, free-register
//      spill promotion, and constant/symbol-address CSE to `postreg::solve`.
//   3. Applies ARM64 instruction patches in place (`mov`/`uxt`/`str`/`MF_DEAD`) and records
//      `buf.spill_cleared` / `buf.new_spill_top` when spill slots in `[spill_lo..spill_hi)` are eliminated.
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
    // Step 0a: Inspect SP writes and SP address calculations (`add xD, sp, #imm[, lsl #12]`).
    // Out-of-window addresses and addresses landing in already-marked escaped slots (`pre_bad`) do not bail.
    let mut bad_slots: u64 = pre_bad;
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
                        // Check paired `add xD, xD, #low12` immediately following `add xD, sp, #page, lsl #12`.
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
                                    // Verify `add xD, sp, #off` for a `call_bad` slot only feeds a call arg before overwrite.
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
                    if rd == a::IP0 || rd == a::IP1 {
                        // Unexpected scratch SP address into an unmarked slot: mark tail of local or spill region bad.
                        if has_spill_area && imm < buf.spill_lo {
                            bad_slots |= spill_slot_mask(imm, buf.spill_lo - imm, lo, hi);
                        } else {
                            bad_slots |= spill_slot_mask(imm, hi - imm, lo, hi);
                            full_spill_range = false;
                        }
                        continue;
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
    // Step 0b: Verify all `[sp, #off]` and `[sp, xM]` loads/stores against `[lo..hi)` and collect `bad_slots`.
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
    // Check whether constant/symbol materialization CSE has >= 2 candidates on the first pass (`allow_promo`).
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

    // Build ISA-neutral `postreg` CFG and 64-bit GP+FP instruction stream.
    buf.post.clear();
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
                clob = raw_clob;
            } else {
                // Unknown/unannotated call: keep all caller-saved registers live across it in backward
                // liveness (`rd`) while still blocking forward propagation and spill promotion (`clob`).
                let unk_clob = 0x7FFFFu64 | CALL_FP_CLOB;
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
    // Fold adjacent dead-after-load pair bounces (`stp r1a, r1b, [sp, #off]; ldp d1, d2, [sp, #off]`)
    // into 2 register moves when exact CFG spill liveness proves the pair slot is dead after `ldp`.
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

// Cross-block fallthrough backward copy coalescing using exact CFG liveness (`l_in`/`l_out`).
// Fold `stp r1a, r1b, [rn1, #off1]; ...; ldp d1, d2, [rn1, #off1]; ...; stp d1, d2, [rn3, #off3]`
// after `pass4_pair_segment` forms new pairs (e.g. `str q18; str q17` -> `stp q18, q17` before a
// `q30/q31` aggregate-copy bounce), rewriting the second `stp` directly to `r1a, r1b` and killing the `ldp`.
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

// Walks backward from `mov rd, rs` (with `rs` dead after `i`) across fallthrough conditional branches
// whose taken targets have both `rs` and `rd` dead, rewriting intervening reads of `rs` to `rd` and
// retargeting `rs`'s single producer `p` directly to `rd`.
fn pass1_cross_block_coalesce(buf: &mut MirBuf, flags: []u8, allow_local: bool) bool {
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
                        // Local-only cases before the main loop are handled by `1C` inside `pass1_segment`.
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
    compute_cfg_liveness(buf, flags);
    let mut pre_ch = pass1_cross_block_coalesce(buf, flags, false);
    if pass3_postreg(buf, flags, true, false) {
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
        let live_after_br = if hi < n && hi + 1 == buf.z_bhi[buf.z_iblk[hi] as usize] as usize {
            buf.l_out[buf.z_iblk[hi] as usize]
        } else {
            live_at_hi
        };
        // Even a 1-instruction segment before a `b.cond` can fuse `cmp`/`tst` + `b.eq/b.ne` -> `cbz`/`tbz`.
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
        }
        // Cleanup copies introduced by store-to-load forwarding or load CSE.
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
        }
    }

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
    // Post-spill pairing, `[x29, #-off]` folding, and OOB `[sp]` base-hoist pass:
    // folds `add xT, sp, #>504; ldp/stp [xT]`, pairs `[sp, #>504]` via `[x29, #(off - fp_delta)]`,
    // and hoists `add xT, sp, #base` for clusters of >= 2 remaining OOB `[sp]` pairs.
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

    // Summarize exact live GP (`0..31`) + FP/SIMD (`32..63`) registers used by surviving instructions
    // so `a64gen` can shrink unused callee-saved pairs before `finish()`.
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
    out.reserve(n);
    // Emit live instructions and build exact monotone `remap[old_i] -> new_i`.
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

// ---- Pass 6A: Per-CSR Shrink-Wrap Analysis & Emission Helpers (Phase-2 Hook) ----

const CSR_GP_MASK: u64 = 0x1FF80000u64; // x19..x28
const CSR_FP_MASK: u64 = 0xFF00u64 << 32; // d8..d15
const FP_BIT: u64 = 1u64 << 29;

/// Per-CSR shrink-wrap partition for a function split at `ra` (`[0..ra)` warm fast path, `[ra..n)` slow path).
/// Warm CSR pairs form a contiguous prefix of the function's libunwind pair order (`0..warm_pairs`),
/// saved at function entry and restored on warm returns; cold CSR pairs form the remaining suffix
/// (`warm_pairs..np`), saved/restored ONLY on transitions into/out of `[ra..n)`.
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

/// Analyze `code[0..n]` around warm/cold boundary `ra` to partition callee-saved register pairs
/// into a compact-unwind-exact warm prefix and cold suffix (`x19/x20..x27/x28`, `d8/d9..d14/d15`).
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
        // Unknown/unrecognized instruction in warm region: conservatively assume all CSRs are warm.
        if mi.op == MO_OTHER && (mi.fl & MF_PIN) != 0 && (code[i] & 0x1F000000) != 0x10000000 {
            return plan;
        }
        warm_used |= (mi.rd | mi.wr) & (CSR_GP_MASK | CSR_FP_MASK);
    }

    // Find the highest libunwind pair index (0..4 GP, 5..8 FP) touched in `[0..split)` so that
    // warm pairs form a contiguous prefix (keeping Apple compact unwind encodings bit-exact).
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

    /// Emit saves of `warm_*` CSR pairs relative to `x29` at `[fp, #-16*(j+1)]` (libunwind order).
    pub(package) fn emit_fp_warm_save(self: &Self, out: &mut Vector<u32>) {
        let np = self.warm_pairs();
        for j in 0..np {
            let (m, r) = csr_pair_at(&self.warm_xs, &self.warm_vs, j);
            out.push(a::ldstp(m, false, 2, r + 1, r, a::FP, -(16 * (j + 1) as i32)));
        }
    }

    /// Emit restores of `warm_*` CSR pairs relative to `x29` at `[fp, #-16*(j+1)]`.
    pub(package) fn emit_fp_warm_restore(self: &Self, out: &mut Vector<u32>) {
        let np = self.warm_pairs();
        for j in 0..np {
            let (m, r) = csr_pair_at(&self.warm_xs, &self.warm_vs, j);
            out.push(a::ldstp(m, true, 2, r + 1, r, a::FP, -(16 * (j + 1) as i32)));
        }
    }

    /// Emit saves of `cold_*` CSR pairs relative to `x29` at `[fp, #-16*(warm_pairs + j + 1)]`.
    pub(package) fn emit_fp_cold_save(self: &Self, out: &mut Vector<u32>) {
        let w = self.warm_pairs();
        let nc = self.cold_pairs();
        for j in 0..nc {
            let (m, r) = csr_pair_at(&self.cold_xs, &self.cold_vs, j);
            out.push(a::ldstp(m, false, 2, r + 1, r, a::FP, -(16 * (w + j + 1) as i32)));
        }
    }

    /// Emit restores of `cold_*` CSR pairs relative to `x29` at `[fp, #-16*(warm_pairs + j + 1)]`.
    pub(package) fn emit_fp_cold_restore(self: &Self, out: &mut Vector<u32>) {
        let w = self.warm_pairs();
        let nc = self.cold_pairs();
        for j in 0..nc {
            let (m, r) = csr_pair_at(&self.cold_xs, &self.cold_vs, j);
            out.push(a::ldstp(m, true, 2, r + 1, r, a::FP, -(16 * (w + j + 1) as i32)));
        }
    }
}

// ---- Pass 6B: Cross-Function Epilogue & Cold-Sequence Machine Outliner ----

pub(package) const OUT_NONE: u32 = 0xFFFFFFFF;

/// Result of querying `Outliner` for an epilogue or cold sequence.
pub(package) struct OutlineHit {
    pub(package) matched: bool,
    pub(package) stub_id: u32,
    pub(package) sym: u32,
    pub(package) need_emit: bool,
    pub(package) is_tail: bool,
}

/// Per-object cross-function machine outliner for repeated 4+ word epilogues (`3+` in cold functions)
/// and repeated 4+ word position-independent cold sequences (`__sc_out.epi.<id>` / `__sc_out.seq.<id>`).
/// Stores all sequences flat in `pool` to avoid per-entry heap allocations.
pub(package) struct Outliner {
    pub(package) pool: Vector<u32>,
    pub(package) starts: Vector<u32>,
    pub(package) lens: Vector<u32>,
    pub(package) syms: Vector<u32>,
    pub(package) clobs: Vector<u64>,
    pub(package) kinds: Vector<u8>, // 0 = epilogue/tail (b), 1 = framed call stub (bl + ret)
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

/// Validate that `words` is a position-independent, relocation-free sequence safe to outline:
/// - `is_tail == true`: ends in `ret`, no PC-relative branches/adr/adrp or unknown ops before `ret`.
/// - `is_tail == false`: callable via `bl` from a framed (`!leaf`) function: no `MF_PIN`, no branches,
///   no writes to `SP`/`FP` (preserves compact unwind CFA), and no reads/writes of `LR (x30)`.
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
        // Must not modify SP/FP (preserves CFA / compact unwind) and must not touch LR (clobbered by `bl`).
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

    /// Record the object symbol `sym` after `a64gen` defines `__sc_out.epi.<stub_id>` or `__sc_out.seq.<stub_id>`.
    pub(package) const fn bind_sym(self: &mut Self, stub_id: u32, sym: u32) {
        self.syms[stub_id as usize] = sym;
    }

    /// Try outlining a function epilogue (`epi.len() >= 4`, or `>= 3` in a `cold_fn`) into a shared
    /// `__sc_out.epi.<id>` tail-branched via `b`. Caller must ensure `!debug && !sw && !pm && !stub`.
    pub(package) fn try_outline_epilogue(self: &mut Self, epi: []u32, cold_fn: bool) OutlineHit {
        let min_len: usize = ast::pick(cold_fn, 3, 4);
        if epi.len() < min_len || !is_outlineable_seq(epi, true) {
            return OutlineHit { matched: false, stub_id: OUT_NONE, sym: OUT_NONE, need_emit: false, is_tail: true };
        }
        return self.lookup_or_insert(epi, 0, cold_fn);
    }

    /// Try outlining a cold-function basic-block slice `words` (3+ tail words ending in `ret`, or
    /// 4+ framed non-tail words callable via `bl` + trailing `ret` in the stub).
    /// For non-tail (`is_tail == false`), caller must ensure the enclosing function is framed (`!leaf`)
    /// so `LR` is saved and compact unwind remains exact.
    pub(package) fn try_outline_cold_seq(self: &mut Self, words: []u32, is_tail: bool, cold_sec: bool) OutlineHit {
        if !is_outlineable_seq(words, is_tail) {
            return OutlineHit { matched: false, stub_id: OUT_NONE, sym: OUT_NONE, need_emit: false, is_tail: is_tail };
        }
        return self.lookup_or_insert(words, ast::pick(is_tail, 0u8, 1u8), cold_sec);
    }

    /// Deduplicate and outline a safepoint tick-stub sequence (`bl __sc_tk.<kind>; mov wR0, wS0 [; mov wR1, wS1]`)
    /// into a shared cold-section helper `__sc_out.tk.<id>`, returning `matched: true` on the first sight so
    /// every warm callsite shrinks to a single `bl`.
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
