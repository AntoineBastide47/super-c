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
import target::a64 as a;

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
    pub(package) s_uhead: Vector<u16>,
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
            s_uhead: Vector::<u16>::new(),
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

// Decode a non-writeback single-register `ldr`/`str` (`uimm` or `unscaled`) into `(ok, m, load, rt, rn, off)`.
pub(package) const fn decode_single_ldst(w: u32) (bool, u32, bool, u32, u32, i32) {
    let uimm = (w & 0x3B000000) == 0x39000000;
    let unsc = (w & 0x3B200C00) == 0x38000000;
    if !uimm && !unsc {
        return (false, 0, false, 0, 0, 0);
    }
    let fp = (w & 0x04000000) != 0;
    let sz = w >> 30 & 3;
    let opc = w >> 22 & 3;
    let rt = w & 31;
    let rn = w >> 5 & 31;
    let mut m: u32 = 0;
    let mut load = false;
    if fp {
        if sz == 0 && (opc & 2) != 0 {
            m = a::M_VQ;
            load = (opc & 1) != 0;
        } else if (opc & 2) == 0 {
            m = a::M_VB + sz;
            load = (opc & 1) != 0;
        } else {
            return (false, 0, false, 0, 0, 0);
        }
    } else {
        if opc == 0 {
            m = sz;
            load = false;
        } else if opc == 1 {
            m = sz;
            load = true;
        } else if opc == 2 {
            if sz == 3 {
                return (false, 0, false, 0, 0, 0); // prfm
            }
            m = a::M_SB + sz;
            load = true;
        } else {
            return (false, 0, false, 0, 0, 0); // ldrsb/ldrsh into w
        }
    }
    let off = if uimm {
        ((w >> 10 & 0xFFF) << a::msize(m)) as i32
    } else {
        sext(w >> 12 & 0x1FF, 9)
    };
    return (true, m, load, rt, rn, off);
}

// Decode a signed-offset (`mode == 2`) `ldp`/`stp` into `(ok, m, load, rt1, rt2, rn, off)`.
const fn decode_pair_ldst(w: u32) (bool, u32, bool, u32, u32, u32, i32) {
    if (w & 0x39800000) != 0x29000000 {
        return (false, 0, false, 0, 0, 0, 0);
    }
    let fp = (w & 0x04000000) != 0;
    let opc = w >> 30 & 3;
    let load = (w & 0x00400000) != 0;
    let mut m: u32 = 0;
    if fp {
        if opc == 0 {
            m = a::M_VS;
        } else if opc == 1 {
            m = a::M_VD;
        } else if opc == 2 {
            m = a::M_VQ;
        } else {
            return (false, 0, false, 0, 0, 0, 0);
        }
    } else {
        if opc == 0 {
            m = a::M_W;
        } else if opc == 2 {
            m = a::M_X;
        } else {
            return (false, 0, false, 0, 0, 0, 0);
        }
    }
    let rt1 = w & 31;
    let rn = w >> 5 & 31;
    let rt2 = w >> 10 & 31;
    let imm7 = sext(w >> 15 & 0x7F, 7);
    let off = imm7 << a::msize(m) as i32;
    return (true, m, load, rt1, rt2, rn, off);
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
                MO_OTHER,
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
            let mkind = ast::pick(pok, pm as u8, 0u8);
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
        return make_inst(w, src, 0, 0, 0, MF_PIN | MF_VOL, MO_OTHER, 4, NO_REG, NO_REG, NO_REG, NO_REG, 0, 0);
    }

    // Data Processing -- Immediate.
    if (w & 0x1C000000) == 0x10000000 {
        let rd = w & 31;
        let rn = w >> 5 & 31;
        let sf = (w & 0x80000000) != 0;
        let sf_fl: u16 = ast::pick(sf, MF_SF64, 0u16);
        // `adr` / `adrp` (always pinned).
        if (w & 0x1F000000) == 0x10000000 {
            return make_inst(
                w,
                src,
                0,
                gbit(rd, false),
                0,
                MF_PIN | MF_SF64,
                MO_OTHER,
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
// non-overlapping byte ranges).
const fn mem_disjoint(a: u32, b: u32) bool {
    let (oa, rna, offa, sza) = decode_mem_span(a);
    if !oa {
        return false;
    }
    let (ob, rnb, offb, szb) = decode_mem_span(b);
    if !ob || rna != rnb {
        return false;
    }
    return offa + sza <= offb || offb + szb <= offa;
}

const fn span_disjoint(rn1: u32, off1: i32, sz1: i32, w2: u32) bool {
    let (ob, rnb, offb, szb) = decode_mem_span(w2);
    if !ob || rnb != rn1 {
        return false;
    }
    return off1 + sz1 <= offb || offb + szb <= off1;
}

// ---- Pass 1: Local Redundant Move, Copy Propagation, Zero-Reg Prop, Zero-Ext & Dead-Write Elim ----

const fn kill_copy_reg(copy_of: &mut [u8; 32], r: u32) {
    if r >= 31 {
        return;
    }
    // If `r` is the root of an equivalence class, promote its first member to be the new root.
    let mut new_root: u8 = NO_REG;
    for k in 0..31usize {
        if copy_of[k] == r as u8 {
            if new_root == NO_REG {
                new_root = k as u8;
                copy_of[k] = NO_REG;
            } else {
                copy_of[k] = new_root;
            }
        }
    }
    copy_of[r as usize] = NO_REG;
}

const fn root_of(copy_of: &[u8; 32], r: u32) u32 {
    if r >= 31 {
        return r;
    }
    let c = copy_of[r as usize];
    return ast::pick(c != NO_REG, c, r);
}

const fn kill_copy32_reg(copy32: &mut [u8; 32], r: u32) {
    if r >= 31 {
        return;
    }
    for k in 0..31usize {
        if copy32[k] == r as u8 {
            copy32[k] = NO_REG;
        }
    }
    copy32[r as usize] = NO_REG;
}

// Compute the known upper-zero bit width (8, 16, 32, or 0 for 64/unknown) written into `rd` by `mi`.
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
            if v <= 0xFF {
                return 8;
            }
            return 16;
        }
        if mi.op == MO_CSEL {
            if (w & 0x7FFF0FE0) == 0x1A9F07E0 {
                // cset wD, cond (csinc wD, wzr, wzr, inv)
                return 8;
            }
            if (w & 0x7FE00C00) == 0x1A800000 {
                // csel wD, wN, wM, cond preserves narrow upper-zero width when both inputs fit.
                let rn = w >> 5 & 31;
                let rm = w >> 16 & 31;
                let zn = if rn == 31 {
                    8u8
                } else {
                    zbits[rn as usize]
                };
                let zm = if rm == 31 {
                    8u8
                } else {
                    zbits[rm as usize]
                };
                if zn != 0 && zm != 0 && zn <= 32 && zm <= 32 {
                    return ast::pick(zn > zm, zn, zm);
                }
            }
        }
        if mi.op == MO_ALU_REG && (w & 0x9F20FC00) == 0x0A000000 {
            // Unshifted 32-bit `and`/`orr`/`eor` register.
            let opc = w >> 29 & 3;
            let rn = w >> 5 & 31;
            let rm = w >> 16 & 31;
            let zn = if rn == 31 {
                8u8
            } else {
                zbits[rn as usize]
            };
            let zm = if rm == 31 {
                8u8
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
                return 8;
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
    if mi.op == MO_MOV && mi.rm < 31 {
        return zbits[mi.rm as usize];
    }
    if mi.op == MO_MOV && mi.rm == 31 {
        return 8;
    }
    if mi.op == MO_MOVK && mi.sub == 2 && mi.sz == 0 {
        let v = w >> 5 & 0xFFFF;
        if v <= 0xFF {
            return 8;
        }
        return 16;
    }
    if mi.op == MO_ALU_IMM && mi.sub == 2 && (mi.sz == 0 || mi.sz == 3) {
        let (ok, mask) = a::logical_imm_value(w >> 10 & 0x1FFF, true);
        if ok {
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
    if mi.op == MO_BITF && mi.sub == 2 {
        let immr = w >> 16 & 63;
        let imms = w >> 10 & 63;
        if imms >= immr {
            let ew = imms - immr + 1;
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
    if mi.op == MO_OTHER && ((w & 0x3FFFFC00) == 0x38BFC000 || (w & 0x3FFFFC00) == 0x08DFFC00) {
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
    if mi.op == MO_CSEL && (w & 0x7FFF0FE0) == 0x1A9F07E0 {
        return 8;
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

fn pass1_segment(
    insts: &mut Vector<MInst>,
    flags: []u8,
    fix_tgt: []u32,
    lo: usize,
    hi: usize,
    dead_at_ret: u64,
    zbits_io: &mut [u8; 32],
    stats: &mut MirStats,
) bool {
    let mut changed = false;
    let mut copy_of: [u8; 32] = [NO_REG; 32];
    let mut copy32: [u8; 32] = [NO_REG; 32];
    let mut zbits: [u8; 32] = *zbits_io;
    let mut zero_mask: u32 = 0;

    // 1A: Forward pass — redundant move/zero-ext elimination + copy/zero propagation.
    for i in lo..hi {
        let mut mi = insts[i];
        if (mi.fl & (MF_DEAD | MF_PIN)) != 0 {
            continue;
        }
        let w = mi.w;

        // Check redundant self-move / redundant zero-ext / redundant zero-load before rewriting.
        if mi.op == MO_MOV {
            if (mi.fl & MF_FP) != 0 {
                // 128-bit `vmov vR.16b, vR.16b` is a pure no-op.
                if mi.sub == 2 && (mi.fl & MF_SF64) != 0 && mi.dst == mi.rn {
                    insts.index_mut(i).fl |= MF_DEAD;
                    stats.mov_elim += 1;
                    changed = true;
                    continue;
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
            }
        } else if mi.op == MO_ALU_IMM && mi.sub == 2 && mi.sz == 0 && mi.dst < 31 && mi.rn < 31 {
            // Redundant `and rd, rn, #0xFF/#0xFFFF/#0xFFFFFFFF` when `zbits[rn]` already fits,
            // or `and xD, xS, #0xFFFFFFFF` -> `mov wD, wS` (0-cycle rename on Apple Silicon).
            let sf = (mi.fl & MF_SF64) != 0;
            let zn = zbits[mi.rn as usize];
            let (ok, mask) = a::logical_imm_value(w >> 10 & 0x1FFF, sf);
            if ok && zn != 0 && (zn <= 8 && (mask & 0xFF) == 0xFF || zn <= 16 && (mask & 0xFFFF) == 0xFFFF || zn <= 32 && (mask & 0xFFFFFFFF) == 0xFFFFFFFF) {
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
        }

        // Forward copies and known-zero registers into `mi`'s operands.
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

        // Update register tracking tables for every GP register written by `mi`.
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
                kill_copy_reg(&mut copy_of, rd);
                kill_copy32_reg(&mut copy32, rd);
                if src_r < 31 && src_r != rd {
                    if sf || src_z != 0 && src_z <= 32 {
                        let rt = root_of(&copy_of, src_r);
                        if rt != rd {
                            copy_of[rd as usize] = rt as u8;
                        }
                    } else {
                        copy32[rd as usize] = src_r as u8;
                    }
                }
                zbits[rd as usize] = ast::pick(sf, src_z, ast::pick(src_z != 0 && src_z < 32, src_z, 32u8));
                if src_is_zero {
                    zero_mask |= 1u32 << rd;
                } else {
                    zero_mask &= ~(1u32 << rd);
                }
            } else {
                let mut m = gp_wr;
                let nz = inst_zbits(mi, &zbits);
                let wz = writes_zero64(mi, zero_mask);
                while m != 0 {
                    let r = m.trailing_zeros() as u32;
                    m &= m - 1;
                    kill_copy_reg(&mut copy_of, r);
                    kill_copy32_reg(&mut copy32, r);
                    zbits[r as usize] = ast::pick((mi.fl & MF_WB) != 0 && r == mi.rn as u32, 0u8, nz);
                    if wz && r == mi.dst as u32 {
                        zero_mask |= 1u32 << r;
                    } else {
                        zero_mask &= ~(1u32 << r);
                    }
                }
            }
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
        let writes_reg = mj.wr != 0;
        let writes_fl = (mj.fl & MF_WFLAGS) != 0;
        let mut reg_dead = !writes_reg || (mj.wr & ~overwritten) == 0;
        if !reg_dead && pure && !writes_fl && (mj.wr & SP_BIT) == 0 && (mj.wr & mj.wr - 1) == 0 && (mj.wr & ~0x7FFFFFFFu64) == 0 && (mj.wr & live_rd) == 0 && (mj.op == MO_CSEL || mj.op == MO_MOV || mj.op == MO_MOVK) {
            reg_dead = reg_dead_from(insts, flags, fix_tgt, hi, mj.wr, dead_at_ret);
        }
        let fl_ok = !writes_fl || flags_dead;
        if pure && (mj.wr & SP_BIT) == 0 && (writes_reg || writes_fl) && reg_dead && fl_ok && (!writes_fl || (mj.fl & MF_RFLAGS) == 0) {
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
                return 8;
            }
            if (mk.fl & MF_SF64) == 0 {
                cap = 32;
            }
            cur = src_r;
            continue;
        }
        if mk.op == MO_ALU_IMM && mk.sub == 2 && (mk.sz == 1 || mk.sz == 2) && cur == mk.dst as u32 && mk.rn < 31 {
            // `orr`/`eor rD, rN, #mask`: if `mask` fits in 8/16 bits, preserve narrow width of `rN`.
            let sf = (mk.fl & MF_SF64) != 0;
            let (ok, mask) = a::logical_imm_value(mk.w >> 10 & 0x1FFF, sf);
            if ok && mask <= 0xFF {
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
                let z = ast::pick(zn > zm, zn, zm);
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
            let z = if opc == 0 {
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
            if z != 0 && (cap == 0 || z < cap) {
                return z;
            }
            return cap;
        }
        let empty_z: [u8; 32] = [0; 32];
        let z = inst_zbits(mk, &empty_z);
        if z != 0 && (cap == 0 || z < cap) {
            return z;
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
            if (mk.fl & MF_CALL) != 0 && cur < 18 || mk.op == MO_BR {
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
    return z != 0 && (z <= 8 && (mask & 0xFF) == 0xFF || z <= 16 && (mask & 0xFFFF) == 0xFFFF || z <= 32 && (mask & 0xFFFFFFFF) == 0xFFFFFFFF);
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
        // Verify every in-segment consumer of `j` is a `MO_CSEL` (no `MO_CCMP`).
        let mut all_csel = true;
        let mut ck = j + 1;
        while ck < hi {
            let mk = insts[ck];
            if (mk.fl & MF_DEAD) != 0 {
                ck += 1;
                continue;
            }
            if (mk.fl & MF_RFLAGS) != 0 && mk.op != MO_CSEL {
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
                    // Rewrite every `MO_CSEL` consumer in `(j..hi)` and optional trailing `b.eq`/`b.ne`.
                    let mut u = j + 1;
                    while u < hi {
                        let mu = insts[u];
                        if (mu.fl & MF_DEAD) != 0 {
                            u += 1;
                            continue;
                        }
                        if (mu.fl & MF_RFLAGS) != 0 && mu.op == MO_CSEL {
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
                                        let z = reg_zbits_before(insts, flags, p, rn);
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
                        if !rt_read_after && reg_dead_after_br(insts, flags, fix_tgt, hi, rbit, dead_at_ret) {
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
                            if rn < 31 && (written_after & gbit(rn, false)) == 0 && !rt_read && reg_dead_after_br(
                                insts,
                                flags,
                                fix_tgt,
                                hi,
                                rbit,
                                dead_at_ret,
                            ) {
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
                            if rn < 31 && rm < 31 && rn != rm && reg_dead_after_br(
                                insts,
                                flags,
                                fix_tgt,
                                hi,
                                rbit,
                                dead_at_ret,
                            ) {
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
                                            let t_dead = r_t == rt || !t_used_after && (t_overwritten || reg_dead_after_br(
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
        return ast::pick(r1 == r2, 0u32, a::fmov(true, r2, r1));
    }
    if m1 == a::M_VS {
        return ast::pick(r1 == r2, 0u32, a::fmov(false, r2, r1));
    }
    return 0xFFFFFFFF;
}

fn pass3_segment(insts: &mut Vector<MInst>, flags: []u8, lo: usize, hi: usize, stats: &mut MirStats) bool {
    let mut changed = false;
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
            if (mj.fl & MF_PIN) != 0 {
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
                        let fw = fwd_store_word(m1, src_r, r2);
                        if fw == 0 {
                            insts.index_mut(j).fl |= MF_DEAD;
                            stats.st_ld_fwd += 1;
                            changed = true;
                            continue;
                        } else if fw != 0xFFFFFFFF {
                            insts[j] = decode_minst(fw, mj.src, false);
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
                        if fw1 == 0 && fw2 == 0 {
                            insts.index_mut(j).fl |= MF_DEAD;
                            stats.st_ld_fwd += 1;
                            changed = true;
                            continue;
                        } else if fw1 == 0 && fw2 != 0xFFFFFFFF || fw2 == 0 && fw1 != 0xFFFFFFFF {
                            let fw = ast::pick(fw1 == 0, fw2, fw1);
                            insts[j] = decode_minst(fw, mj.src, false);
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
            if (mj.fl & MF_PIN) != 0 {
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
                        if fw == 0 {
                            insts.index_mut(j).fl |= MF_DEAD;
                            stats.ld_cse += 1;
                            changed = true;
                            continue;
                        } else if fw != 0xFFFFFFFF {
                            insts[j] = decode_minst(fw, mj.src, false);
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
                        if fw1 == 0 && fw2 == 0 {
                            insts.index_mut(j).fl |= MF_DEAD;
                            stats.ld_cse += 1;
                            changed = true;
                            continue;
                        } else if fw1 == 0 && fw2 != 0xFFFFFFFF || fw2 == 0 && fw1 != 0xFFFFFFFF {
                            let fw = ast::pick(fw1 == 0, fw2, fw1);
                            insts[j] = decode_minst(fw, mj.src, false);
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

    return changed;
}

// ---- Pass 4: Windowed `ldp`/`stp` Pairing (Window 12) & Pre/Post-Index Addressing ----

fn pass4_pair_segment(insts: &mut Vector<MInst>, lo: usize, hi: usize, stats: &mut MirStats) bool {
    let mut changed = false;
    let mut i = lo;
    while i < hi {
        if (insts[i].fl & (MF_PIN | MF_DEAD | MF_WB)) != 0 {
            i += 1;
            continue;
        }
        let (ok1, m1, load1, r1, rn1, off1) = decode_single_ldst(insts[i].w);
        if !ok1 || !pairable_kind(m1) {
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
                    let load_ok = !load1 || r1 != r2 && (fp || r1 != rn1 && r1 < 31 && r2 < 31);
                    if load_ok && lo_off % scale == 0 && lo_off >= -64 * scale && lo_off <= 63 * scale {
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
                                if (mk.fl & MF_STORE) != 0 && !mem_disjoint(mk.w, insts[j].w) {
                                    can_hoist = false;
                                    break;
                                }
                            }
                            if can_hoist {
                                let nw = a::ldstp(m1, true, 2, rt1, rt2, rn1, lo_off);
                                insts[i] = decode_minst(nw, insts[i].src, false);
                                insts.index_mut(j).fl |= MF_DEAD;
                                stats.ldp_pair += 1;
                                changed = true;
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
                                if (mk.fl & MF_STORE) != 0 && !mem_disjoint(mk.w, insts[i].w) {
                                    can_sink = false;
                                    break;
                                }
                            }
                            if can_sink {
                                let nw = a::ldstp(m1, true, 2, rt1, rt2, rn1, lo_off);
                                insts[j] = decode_minst(nw, insts[j].src, false);
                                insts.index_mut(i).fl |= MF_DEAD;
                                stats.ldp_pair += 1;
                                changed = true;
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
                                if (mk.fl & (MF_LOAD | MF_STORE)) != 0 && !mem_disjoint(mk.w, insts[i].w) {
                                    can_sink = false;
                                    break;
                                }
                            }
                            if can_sink {
                                let nw = a::ldstp(m1, false, 2, rt1, rt2, rn1, lo_off);
                                insts[j] = decode_minst(nw, insts[j].src, false);
                                insts.index_mut(i).fl |= MF_DEAD;
                                stats.ldp_pair += 1;
                                changed = true;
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
                                if (mk.fl & (MF_LOAD | MF_STORE)) != 0 && !mem_disjoint(mk.w, insts[j].w) {
                                    can_hoist = false;
                                    break;
                                }
                            }
                            if can_hoist {
                                let nw = a::ldstp(m1, false, 2, rt1, rt2, rn1, lo_off);
                                insts[i] = decode_minst(nw, insts[i].src, false);
                                insts.index_mut(j).fl |= MF_DEAD;
                                stats.ldp_pair += 1;
                                changed = true;
                                break;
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
        buf.s_uhead.push(h as u16);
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
pub(package) fn optimize(buf: &mut MirBuf, code: []u32, flags: []u8, out: &mut Vector<u32>, remap: &mut Vector<u32>) bool {
    let n = code.len();
    if n < 2 {
        return false;
    }
    buf.insts.truncate(0);
    buf.insts.reserve(n);
    for i in 0..n {
        let pinned = (flags[i] & 2) != 0;
        buf.insts.push(decode_minst(code[i], i as u32, pinned));
    }

    let mut changed = false;
    let mut zbits_carry: [u8; 32] = [0; 32];
    let mut i: usize = 0;
    while i < n {
        if (buf.insts[i].fl & MF_PIN) != 0 {
            let mi = buf.insts[i];
            if (flags[i] & 1) != 0 || mi.op != MO_BR || mi.sub != 1 && mi.sub != 2 && mi.sub != 3 {
                zbits_carry = [0; 32];
            }
            i += 1;
            continue;
        }
        let lo = i;
        if (flags[lo] & 1) != 0 {
            zbits_carry = [0; 32];
        }
        i += 1;
        while i < n && (flags[i] & 1) == 0 && (buf.insts[i].fl & MF_PIN) == 0 {
            i += 1;
        }
        let hi = i;
        let zbits_in = zbits_carry;
        // Even a 1-instruction segment before a `b.cond` can fuse `cmp`/`tst` + `b.eq/b.ne` -> `cbz`/`tbz`.
        let c1 = if hi - lo >= 1 {
            pass1_segment(
                &mut buf.insts,
                flags,
                &buf.fix_tgt,
                lo,
                hi,
                buf.dead_at_ret,
                &mut zbits_carry,
                &mut buf.stats,
            )
        } else {
            false
        };
        let c2 = pass2_segment(&mut buf.insts, flags, &buf.fix_tgt, lo, hi, n, buf.dead_at_ret, &mut buf.stats);
        let c3 = if hi - lo >= 1 {
            pass3_segment(&mut buf.insts, flags, lo, hi, &mut buf.stats)
        } else {
            false
        };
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
                &mut zbits_carry,
                &mut buf.stats,
            )
        } else {
            false
        };
        let c4a = if hi - lo >= 2 {
            pass4_pair_segment(&mut buf.insts, lo, hi, &mut buf.stats)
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
        if c1 || c2 || c3 || c3b || c4a || c4b || c5 {
            changed = true;
        }
    }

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
