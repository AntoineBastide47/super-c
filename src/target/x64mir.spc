// Release-only (`opt >= 2`) flat-array MIR optimizer for x86-64 (Linux SysV and Windows x64).
// Decodes emitted x86-64 machine bytes into a flat `Vector<MInst>` with exact byte bounds, register,
// flag, and memory metadata, verifies every block/jump/reloc boundary, and runs:
//   Pass 1: copy/zero/zext propagation & CFG-liveness dead-write elimination
//   Pass 2: flag reuse (redundant `test`/`cmp` after ALU ops, duplicate compares, dead flag writes)
//   Pass 3: store-to-load forwarding, redundant load CSE, intra- & cross-block dead spill-store elim
//   Pass 4: branch cleanup, post-RA block layout, latch rotation, and within-function tail merging
import ast::ast as ast;
import target::x64 as x;

// Decoded instruction classes (`MInst.op`).
pub(package) const XO_OTHER: u8 = 0;
pub(package) const XO_MOV_RR: u8 = 1;
pub(package) const XO_XOR_ZERO: u8 = 2;
pub(package) const XO_MOV_IMM: u8 = 3;
pub(package) const XO_ALU_RR: u8 = 4;
pub(package) const XO_ALU_RI: u8 = 5;
pub(package) const XO_LEA: u8 = 6;
pub(package) const XO_LOAD: u8 = 7;
pub(package) const XO_STORE: u8 = 8;
pub(package) const XO_CMP_RR: u8 = 9;
pub(package) const XO_CMP_RI: u8 = 10;
pub(package) const XO_TEST_RR: u8 = 11;
pub(package) const XO_TEST_RI: u8 = 12;
pub(package) const XO_ZEXT: u8 = 13;
pub(package) const XO_SEXT: u8 = 14;
pub(package) const XO_JMP32: u8 = 15;
pub(package) const XO_JCC32: u8 = 16;
pub(package) const XO_JMP8: u8 = 17;
pub(package) const XO_JCC8: u8 = 18;
pub(package) const XO_CALL: u8 = 19;
pub(package) const XO_RET: u8 = 20;
pub(package) const XO_CMOV: u8 = 21;
pub(package) const XO_SETCC: u8 = 22;
pub(package) const XO_SHIFT: u8 = 23;
pub(package) const XO_XMM_MOV: u8 = 24;
pub(package) const XO_XMM_LOAD: u8 = 25;
pub(package) const XO_XMM_STORE: u8 = 26;
pub(package) const XO_STORE_IMM: u8 = 27;

// Instruction property flags (`MInst.fl`).
pub(package) const XF_PIN: u16 = 1;
pub(package) const XF_LOAD: u16 = 2;
pub(package) const XF_STORE: u16 = 4;
pub(package) const XF_RFLAGS: u16 = 8;
pub(package) const XF_WFLAGS: u16 = 16;
pub(package) const XF_DEAD: u16 = 32;
pub(package) const XF_BRANCH: u16 = 64;
pub(package) const XF_CALL: u16 = 128;
pub(package) const XF_VOL: u16 = 256;
pub(package) const XF_W64: u16 = 512;
pub(package) const XF_W32: u16 = 1024;
pub(package) const XF_RIP: u16 = 2048;
pub(package) const XF_RELOC: u16 = 4096;
pub(package) const XF_IN_AT: u16 = 8192;
pub(package) const XF_ALT: u16 = 16384;
pub(package) const XF_VEX: u16 = 32768;

// ALU sub-kinds (`MInst.sub` for `XO_ALU_RR`/`XO_ALU_RI`).
const XALU_ADD: u8 = 0;
const XALU_OR: u8 = 1;
const XALU_ADC: u8 = 2;
const XALU_SBB: u8 = 3;
const XALU_AND: u8 = 4;
const XALU_SUB: u8 = 5;
const XALU_XOR: u8 = 6;
const XALU_CMP: u8 = 7;

const NO_REG: u8 = 0xFF;
const ALL_GP: u64 = 0xFFFFu64;
const ALL_V: u64 = 0xFFFFFFFF0000u64;
pub(package) const ALL_REGS: u64 = ALL_GP | ALL_V;
const RSP_BIT: u64 = 1u64 << 4;

/// One decoded x86-64 MIR instruction.
pub(package) struct MInst {
    pub(package) off: u32,
    pub(package) rd: u64,
    pub(package) wr: u64,
    pub(package) disp: i32,
    pub(package) imm: i32,
    pub(package) fl: u16,
    pub(package) len: u8,
    pub(package) op: u8,
    pub(package) dst: u8,
    pub(package) src: u8,
    pub(package) base: u8,
    pub(package) idx: u8,
    pub(package) scale: u8,
    pub(package) sz: u8,
    pub(package) sub: u8,
    pub(package) alt_len: u8,
    pub(package) alt: [u8; 15],
}

/// Cumulative pass counters across a compilation unit.
pub(package) struct MirStats {
    pub(package) mov_elim: u64,
    pub(package) copy_prop: u64,
    pub(package) dead_write: u64,
    pub(package) flag_reuse: u64,
    pub(package) dup_cmp: u64,
    pub(package) st_ld_fwd: u64,
    pub(package) ld_cse: u64,
    pub(package) dead_store: u64,
    pub(package) br_clean: u64,
    pub(package) blk_reorder: u64,
    pub(package) latch_rot: u64,
    pub(package) tail_merge: u64,
}

/// Reusable scratch buffers held on `x64gen::Gen` so MIR passes avoid per-function allocations.
pub(package) struct MirBuf {
    pub(package) insts: Vector<MInst>,
    pub(package) stats: MirStats,
    // Function-level ABI & stack-spill metadata filled by `x64gen::mir_opt`.
    pub(package) win: bool,
    pub(package) vex: bool,
    pub(package) dead_at_ret: u64,
    pub(package) spill_lo: i32,
    pub(package) spill_hi: i32,
    // Byte-offset -> instruction index lookup (`0xFFFFFFFF` inside multi-byte inst).
    pub(package) off_ix: Vector<u32>,
    // Per-instruction flags: bit 0 = block leader, bit 1 = pinned by reloc/in_at/jump-table/dead,
    // bit 2 = epi jump, bit 3 = tail jump, bit 4 = internal short-jump span member, bit 5 = in `jumps`,
    // bit 6 = in `dead`, bit 7 = noreturn call.
    pub(package) iflag: Vector<u8>,
    // Per-instruction explicit branch target instruction index (`0xFFFFFFFF` if none; `0xFFFFFFFE` if epi; `0xFFFFFFFD` if tail).
    pub(package) br_tgt: Vector<u32>,
    // Per-instruction 32-bit branch record kind: 0=none/short, 1=landed, 2=fix, 3=epi, 4=tail.
    pub(package) br_kind: Vector<u8>,
    // Per-instruction branch auxiliary payload (`bk` for fix, `os` for tail, else `0xFFFFFFFF`).
    pub(package) br_aux: Vector<u32>,
    // Shrink-wrap boundary byte offset (`self.cr.fat` when `self.cr.shrink`, else `0xFFFFFFFF`).
    pub(package) ra_off: u32,
    // Basic-block partitions `[blo[b]..bhi[b])`.
    pub(package) blo: Vector<u32>,
    pub(package) bhi: Vector<u32>,
    pub(package) iblk: Vector<u32>,
    pub(package) b_s0: Vector<u32>,
    pub(package) b_s1: Vector<u32>,
    // Per-block CFG liveness (GP 0..15, XMM 16..47) and 1-bit EFLAGS liveness.
    pub(package) l_in: Vector<u64>,
    pub(package) l_out: Vector<u64>,
    pub(package) l_gen: Vector<u64>,
    pub(package) l_kill: Vector<u64>,
    pub(package) f_in: Vector<bool>,
    pub(package) f_out: Vector<bool>,
    pub(package) f_gen: Vector<bool>,
    pub(package) f_kill: Vector<bool>,
    pub(package) decode_fail_at: u32,
    // Per-block CFG spill-slot liveness (64 8-byte slots from `spill_lo`).
    pub(package) sp_in: Vector<u64>,
    pub(package) sp_out: Vector<u64>,
    pub(package) sp_gen: Vector<u64>,
    pub(package) sp_kill: Vector<u64>,
    // Per-call exact clobber mask (keyed by call opcode byte offset in `call_off`).
    pub(package) call_off: Vector<u32>,
    pub(package) call_clob: Vector<u64>,
    pub(package) call_rd: Vector<u64>,
    // Compacted output bytes, old-byte-offset -> new-byte-offset map, and Pass 4 rebuilt jump metadata.
    pub(package) out_b: Vector<u8>,
    pub(package) remap: Vector<u32>,
    pub(package) new_off: Vector<u32>,
    pub(package) out_jumps: Vector<u32>,
    pub(package) out_fix: Vector<u64>,
    pub(package) out_epi: Vector<u32>,
    pub(package) out_tails: Vector<u64>,
    pub(package) out_dead: Vector<u32>,
    pub(package) out_stop: u32,
    // Pooled Pass 4 scratch buffers reused across functions.
    p4_u32_0: Vector<u32>,
    p4_u32_1: Vector<u32>,
    p4_u32_2: Vector<u32>,
    p4_u64_0: Vector<u64>,
    p4_u64_1: Vector<u64>,
    p4_bool_0: Vector<bool>,
    p4_order: Vector<u32>,
    p4_rot: Vector<u32>,
}

extend MirStats {
    pub(package) const fn zero() MirStats {
        return MirStats {
            mov_elim: 0,
            copy_prop: 0,
            dead_write: 0,
            flag_reuse: 0,
            dup_cmp: 0,
            st_ld_fwd: 0,
            ld_cse: 0,
            dead_store: 0,
            br_clean: 0,
            blk_reorder: 0,
            latch_rot: 0,
            tail_merge: 0,
        };
    }
}

extend MirBuf {
    pub(package) fn new() MirBuf {
        return MirBuf {
            insts: Vector::<MInst>::new(),
            stats: MirStats::zero(),
            win: false,
            vex: false,
            dead_at_ret: 0,
            spill_lo: 0,
            spill_hi: 0,
            off_ix: Vector::<u32>::new(),
            iflag: Vector::<u8>::new(),
            br_tgt: Vector::<u32>::new(),
            br_kind: Vector::<u8>::new(),
            br_aux: Vector::<u32>::new(),
            ra_off: 0xFFFFFFFFu32,
            blo: Vector::<u32>::new(),
            bhi: Vector::<u32>::new(),
            iblk: Vector::<u32>::new(),
            b_s0: Vector::<u32>::new(),
            b_s1: Vector::<u32>::new(),
            l_in: Vector::<u64>::new(),
            l_out: Vector::<u64>::new(),
            l_gen: Vector::<u64>::new(),
            l_kill: Vector::<u64>::new(),
            f_in: Vector::<bool>::new(),
            f_out: Vector::<bool>::new(),
            f_gen: Vector::<bool>::new(),
            f_kill: Vector::<bool>::new(),
            decode_fail_at: 0xFFFFFFFFu32,
            sp_in: Vector::<u64>::new(),
            sp_out: Vector::<u64>::new(),
            sp_gen: Vector::<u64>::new(),
            sp_kill: Vector::<u64>::new(),
            call_off: Vector::<u32>::new(),
            call_clob: Vector::<u64>::new(),
            call_rd: Vector::<u64>::new(),
            out_b: Vector::<u8>::new(),
            remap: Vector::<u32>::new(),
            new_off: Vector::<u32>::new(),
            out_jumps: Vector::<u32>::new(),
            out_fix: Vector::<u64>::new(),
            out_epi: Vector::<u32>::new(),
            out_tails: Vector::<u64>::new(),
            out_dead: Vector::<u32>::new(),
            out_stop: 0xFFFFFFFFu32,
            p4_u32_0: Vector::<u32>::new(),
            p4_u32_1: Vector::<u32>::new(),
            p4_u32_2: Vector::<u32>::new(),
            p4_u64_0: Vector::<u64>::new(),
            p4_u64_1: Vector::<u64>::new(),
            p4_bool_0: Vector::<bool>::new(),
            p4_order: Vector::<u32>::new(),
            p4_rot: Vector::<u32>::new(),
        };
    }
}

// ---- Low-level register and encoding helpers ----

const fn gbit(r: u8) u64 {
    return if r < 16 {
        1u64 << r as u64
    } else {
        0u64
    };
}

const fn vbit(r: u8) u64 {
    return if r < 32 {
        1u64 << (16 + r as u32) as u64
    } else {
        0u64
    };
}

const fn rd32(bs: []u8, at: usize) i32 {
    return (bs[at] as u32 | bs[at + 1] as u32 << 8 | bs[at + 2] as u32 << 16 | bs[at + 3] as u32 << 24) as i32;
}

const fn wr32(bs: &mut Vector<u8>, at: usize, v: i32) {
    let u = v as u32;
    bs[at] = u as u8;
    bs[at + 1] = (u >> 8) as u8;
    bs[at + 2] = (u >> 16) as u8;
    bs[at + 3] = (u >> 24) as u8;
}

const fn default_inst(off: u32) MInst {
    return MInst {
        off: off,
        rd: 0,
        wr: 0,
        disp: 0,
        imm: 0,
        fl: 0,
        len: 0,
        op: XO_OTHER,
        dst: NO_REG,
        src: NO_REG,
        base: NO_REG,
        idx: NO_REG,
        scale: 0,
        sz: 0,
        sub: 0,
        alt_len: 0,
        alt: [0u8; 15],
    };
}

// Encode a 64-bit or 32-bit GP register move `mov dst, src` into `m.alt`.
fn set_alt_mov_rr(m: &mut MInst, w64: bool, dst: u8, src: u8) {
    let mut k: usize = 0;
    let rex: u8 = if w64 {
        0x48u8
    } else {
        0x40u8
    } | (src >> 3 & 1) << 2 | dst >> 3 & 1;
    if w64 || rex != 0x40 {
        m.alt[k] = rex;
        k += 1;
    }
    m.alt[k] = 0x89;
    k += 1;
    m.alt[k] = 0xC0 | (src & 7) << 3 | dst & 7;
    k += 1;
    m.alt_len = k as u8;
    m.fl |= XF_ALT;
    m.op = XO_MOV_RR;
    m.dst = dst;
    m.src = src;
    m.sz = ast::pick(w64, 8u8, 4u8);
    m.rd = gbit(src);
    m.wr = gbit(dst);
    m.fl = m.fl & ~(XF_LOAD | XF_STORE | XF_WFLAGS | XF_RFLAGS | XF_W64 | XF_W32) | ast::pick(w64, XF_W64, XF_W32);
}

// Encode `xor dst32, dst32` into `m.alt` (zeroes full 64-bit `dst`, sets flags).
fn set_alt_xor_zero(m: &mut MInst, dst: u8) {
    let mut k: usize = 0;
    if dst >= 8 {
        m.alt[k] = 0x45;
        k += 1;
    }
    m.alt[k] = 0x31;
    k += 1;
    m.alt[k] = 0xC0 | (dst & 7) << 3 | dst & 7;
    k += 1;
    m.alt_len = k as u8;
    m.fl |= XF_ALT;
    m.op = XO_XOR_ZERO;
    m.dst = dst;
    m.src = dst;
    m.sz = 4;
    m.rd = 0;
    m.wr = gbit(dst);
    m.fl = m.fl & ~(XF_LOAD | XF_STORE | XF_RFLAGS | XF_W64) | XF_WFLAGS | XF_W32;
}

// Encode `vmovaps dst, src` (VEX/EVEX) or `movaps dst, src` (SSE) for 16-byte XMM move into `m.alt`.
fn set_alt_xmm_mov(m: &mut MInst, vex: bool, dst: u8, src: u8) {
    let mut k: usize = 0;
    if dst >= 16 || src >= 16 {
        // EVEX.128.NP.0F.W0 28 /r (vmovaps xmm, xmm)
        let r = if (dst & 8) == 0 {
            1u8
        } else {
            0u8
        };
        let x = if (src & 16) == 0 {
            1u8
        } else {
            0u8
        };
        let b = if (src & 8) == 0 {
            1u8
        } else {
            0u8
        };
        let r2 = if (dst & 16) == 0 {
            1u8
        } else {
            0u8
        };
        m.alt[k] = 0x62;
        k += 1;
        m.alt[k] = r << 7 | x << 6 | b << 5 | r2 << 4 | 1;
        k += 1;
        m.alt[k] = 0x7C; // W=0, vvvv=1111, 1, pp=00
        k += 1;
        m.alt[k] = 0x08; // z=0, L'L=00, b=0, V'=1, aaa=000
        k += 1;
        m.alt[k] = 0x28;
        k += 1;
        m.alt[k] = 0xC0 | (dst & 7) << 3 | src & 7;
        k += 1;
    } else if vex {
        if src >= 8 {
            // 3-byte VEX: C4 R! 1 B! 00001  0 1111 0 00  28 /r
            let r = if (dst & 8) == 0 {
                0x80u8
            } else {
                0u8
            };
            m.alt[k] = 0xC4;
            k += 1;
            m.alt[k] = r | 0x41; // X=1, B=0 (src>=8), m=1
            k += 1;
            m.alt[k] = 0x78;
            k += 1;
        } else {
            // 2-byte VEX: C5 R! 1111 0 00  28 /r
            let r = if (dst & 8) == 0 {
                0x80u8
            } else {
                0u8
            };
            m.alt[k] = 0xC5;
            k += 1;
            m.alt[k] = r | 0x78;
            k += 1;
        }
        m.alt[k] = 0x28;
        k += 1;
        m.alt[k] = 0xC0 | (dst & 7) << 3 | src & 7;
        k += 1;
    } else {
        let rex = 0x40u8 | (dst >> 3 & 1) << 2 | src >> 3 & 1;
        if rex != 0x40 {
            m.alt[k] = rex;
            k += 1;
        }
        m.alt[k] = 0x0F;
        k += 1;
        m.alt[k] = 0x28;
        k += 1;
        m.alt[k] = 0xC0 | (dst & 7) << 3 | src & 7;
        k += 1;
    }
    m.alt_len = k as u8;
    m.fl |= XF_ALT;
    m.op = XO_XMM_MOV;
    m.dst = dst;
    m.src = src;
    m.sz = 16;
    m.rd = vbit(src);
    m.wr = vbit(dst);
    m.fl = m.fl & ~(XF_LOAD | XF_STORE | XF_WFLAGS | XF_RFLAGS);
}

// ---- Exact x86-64 machine-byte decoder ----

// Decode ModRM (+ optional SIB + optional disp8/disp32) starting at `p`. Returns `(next_p, is_mem, reg3, rm_reg,
struct ModRm {
    p: usize,
    is_mem: bool,
    reg: u8,
    rm_r: u8,
    base: u8,
    idx: u8,
    scale: u8,
    disp: i32,
    is_rip: bool,
}

const fn bad_modrm() ModRm {
    return ModRm { p: 0, is_mem: false, reg: 0, rm_r: 0, base: NO_REG, idx: NO_REG, scale: 0, disp: 0, is_rip: false };
}

// Decode ModRM + optional SIB + optional disp8/disp32 starting at `p0`. Returns `p == 0` on out-of-bounds.
// `n8` is the compressed disp8 scale (1 for legacy/VEX, EVEX TupleType N for EVEX).
const fn decode_modrm(bs: []u8, p0: usize, rex_r: u8, rex_x: u8, rex_b: u8, n8: i32) ModRm {
    let n = bs.len();
    if p0 >= n {
        return bad_modrm();
    }
    let m = bs[p0];
    let md = m >> 6;
    let reg = m >> 3 & 7 | rex_r << 3;
    let rm0 = m & 7;
    let mut p = p0 + 1;
    if md == 3 {
        return ModRm {
            p: p,
            is_mem: false,
            reg: reg,
            rm_r: rm0 | rex_b << 3,
            base: NO_REG,
            idx: NO_REG,
            scale: 0,
            disp: 0,
            is_rip: false,
        };
    }
    let mut base: u8 = NO_REG;
    let mut idx: u8 = NO_REG;
    let mut scale: u8 = 0;
    let mut disp: i32 = 0;
    let mut is_rip = false;
    let mut need_d32 = false;
    if rm0 == 4 {
        if p >= n {
            return bad_modrm();
        }
        let sib = bs[p];
        p += 1;
        scale = 1u8 << (sib >> 6);
        let ix = sib >> 3 & 7 | rex_x << 3;
        if ix != 4 {
            idx = ix;
        }
        let b0 = sib & 7;
        if md == 0 && b0 == 5 {
            need_d32 = true;
        } else {
            base = b0 | rex_b << 3;
        }
    } else if md == 0 && rm0 == 5 {
        is_rip = true;
        need_d32 = true;
    } else {
        base = rm0 | rex_b << 3;
    }
    if md == 1 {
        if p >= n {
            return bad_modrm();
        }
        disp = (bs[p] as i8) as i32 * n8;
        p += 1;
    } else if md == 2 || need_d32 {
        if p + 4 > n {
            return bad_modrm();
        }
        disp = rd32(bs, p);
        p += 4;
    }
    return ModRm {
        p: p,
        is_mem: true,
        reg: reg,
        rm_r: rm0 | rex_b << 3,
        base: base,
        idx: idx,
        scale: scale,
        disp: disp,
        is_rip: is_rip,
    };
}

// Whether 2-byte `0F op` has a trailing imm8 after ModRM.
const fn op0f_has_imm8(op: u8) bool {
    return op == 0x70 || op == 0x71 || op == 0x72 || op == 0x73 || op == 0xA4 || op == 0xAC || op == 0xBA || op == 0xC2 || op == 0xC4 || op == 0xC5 || op == 0xC6;
}

// Decode one instruction at `off`. Returns `false` if bytes are unrecognized or truncated.
fn decode_one(bs: []u8, off: usize, out: &mut MInst) bool {
    let n = bs.len();
    if off >= n {
        return false;
    }
    *out = default_inst(off as u32);
    let mut p = off;
    let mut p66 = false;
    let mut pf2 = false;
    let mut pf3 = false;
    let mut has_lock = false;
    let mut has_seg = false;
    let mut has_rex = false;
    let mut rex: u8 = 0;

    // 1. Legacy prefixes (at most 4).
    for _ in 0..5 {
        if p >= n {
            return false;
        }
        let b = bs[p];
        if b == 0x66 {
            p66 = true;
            p += 1;
        } else if b == 0xF2 {
            pf2 = true;
            p += 1;
        } else if b == 0xF3 {
            pf3 = true;
            p += 1;
        } else if b == 0xF0 {
            has_lock = true;
            p += 1;
        } else if b == 0x64 || b == 0x65 || b == 0x2E || b == 0x3E || b == 0x26 || b == 0x36 {
            has_seg = true;
            p += 1;
        } else {
            break;
        }
    }
    if p >= n {
        return false;
    }
    let first = bs[p];

    // 2. VEX / EVEX encoded instructions.
    if !has_lock && !has_seg && !p66 && !pf2 && !pf3 && (first == 0xC5 || first == 0xC4 || first == 0x62) {
        let mut mm: u8 = 1;
        let mut pp: u8 = 0;
        let mut w: bool = false;
        let mut ll: u8 = 0;
        let mut reg_hi: u8 = 0;
        let mut x_hi: u8 = 0;
        let mut b_hi: u8 = 0;
        let mut vreg: u8 = 0;
        let mut evex = false;
        let mut km: u8 = 0;
        if first == 0xC5 {
            if p + 3 > n {
                return false;
            }
            let b1 = bs[p + 1];
            reg_hi = (b1 >> 7 ^ 1) & 1;
            vreg = (b1 >> 3 ^ 0xF) & 0xF;
            ll = b1 >> 2 & 1;
            pp = b1 & 3;
            p += 2;
        } else if first == 0xC4 {
            if p + 4 > n {
                return false;
            }
            let b1 = bs[p + 1];
            let b2 = bs[p + 2];
            reg_hi = (b1 >> 7 ^ 1) & 1;
            x_hi = (b1 >> 6 ^ 1) & 1;
            b_hi = (b1 >> 5 ^ 1) & 1;
            mm = b1 & 0x1F;
            w = (b2 & 0x80) != 0;
            vreg = (b2 >> 3 ^ 0xF) & 0xF;
            ll = b2 >> 2 & 1;
            pp = b2 & 3;
            p += 3;
        } else {
            // 4-byte EVEX: 62 P0 P1 P2 op
            if p + 5 > n {
                return false;
            }
            evex = true;
            let p0 = bs[p + 1];
            let p1 = bs[p + 2];
            let p2 = bs[p + 3];
            let r3 = (p0 >> 7 ^ 1) & 1;
            let r4 = (p0 >> 4 ^ 1) & 1;
            reg_hi = r3 | r4 << 1;
            x_hi = (p0 >> 6 ^ 1) & 1;
            b_hi = (p0 >> 5 ^ 1) & 1;
            mm = p0 & 7;
            w = (p1 & 0x80) != 0;
            let v4 = (p2 >> 3 ^ 1) & 1;
            vreg = (p1 >> 3 ^ 0xF) & 0xF | v4 << 4;
            ll = p2 >> 5 & 3;
            pp = p1 & 3;
            km = p2 & 7;
            p += 4;
        }
        if p >= n {
            return false;
        }
        let op = bs[p];
        p += 1;
        // `vzeroupper` (C5 F8 77) / `vzeroall` (C5 FC 77): no ModRM.
        if !evex && mm == 1 && pp == 0 && op == 0x77 {
            out.len = (p - off) as u8;
            out.fl = XF_PIN | XF_VEX;
            out.rd = ALL_V;
            out.wr = ALL_V;
            return true;
        }
        // Decode ModRM for VEX/EVEX (note: for EVEX disp8*N we use N=1 for length decoding since disp8 is still 1 byte!).
        let mr = decode_modrm(bs, p, reg_hi, x_hi, b_hi, 1);
        if mr.p == 0 {
            return false;
        }
        let is_mem = mr.is_mem;
        let reg = mr.reg;
        let rm_r = mr.rm_r;
        let base = mr.base;
        let idx = mr.idx;
        let disp = mr.disp;
        let is_rip = mr.is_rip;
        p = mr.p;
        // Trailing imm8 for map 3, or map 1 `0x70..0x73`, `0xC2`, `0xC4`, `0xC5`, `0xC6`.
        let has_imm8 = mm == 3 || mm == 1 && op0f_has_imm8(op);
        if has_imm8 {
            if p >= n {
                return false;
            }
            out.imm = bs[p];
            p += 1;
        }
        out.len = (p - off) as u8;
        out.fl = XF_VEX | ast::pick(is_rip, XF_RIP, 0u16);
        // Handle BMI1/BMI2 GP-register VEX instructions cleanly!
        let is_bmi = !evex && (mm == 2 && (op == 0xF2 || op == 0xF3 || op == 0xF5 || op == 0xF6 || op == 0xF7) || mm == 3 && op == 0xF0);
        if is_bmi {
            let mem_rd = gbit(base) | gbit(idx);
            if op == 0xF2 || op == 0xF5 || op == 0xF7 {
                // andn / bzhi / shlx / sarx / shrx: reg = op(vreg, rm)
                out.rd = gbit(vreg) | ast::pick(is_mem, mem_rd, gbit(rm_r));
                out.wr = gbit(reg);
                out.fl |= ast::pick(is_mem, XF_LOAD, 0u16) | ast::pick(op == 0xF2, XF_WFLAGS, 0u16) | ast::pick(
                    w,
                    XF_W64,
                    XF_W32,
                );
            } else if op == 0xF3 {
                // blsr / blsmsk / blsi: vreg = op(rm)
                out.rd = ast::pick(is_mem, mem_rd, gbit(rm_r));
                out.wr = gbit(vreg);
                out.fl |= ast::pick(is_mem, XF_LOAD, 0u16) | XF_WFLAGS | ast::pick(w, XF_W64, XF_W32);
            } else if op == 0xF6 {
                // mulx reg, vreg, rm (reads RDX + rm, writes reg + vreg)
                out.rd = gbit(x::RDX) | ast::pick(is_mem, mem_rd, gbit(rm_r));
                out.wr = gbit(reg) | gbit(vreg);
                out.fl |= ast::pick(is_mem, XF_LOAD, 0u16) | ast::pick(w, XF_W64, XF_W32);
            } else {
                // rorx reg, rm, imm8
                out.rd = ast::pick(is_mem, mem_rd, gbit(rm_r));
                out.wr = gbit(reg);
                out.fl |= ast::pick(is_mem, XF_LOAD, 0u16) | ast::pick(w, XF_W64, XF_W32);
            }
            return true;
        }
        // kmov / opmask VEX (mm=1, op=0x90..0x93)
        if !evex && mm == 1 && (op == 0x90 || op == 0x91 || op == 0x92 || op == 0x93) {
            out.fl |= XF_PIN;
            if op == 0x92 {
                // kmov{b,w,d,q} k, r32/r64
                out.rd = gbit(rm_r);
                out.wr = 0;
            } else if op == 0x93 {
                // kmov{b,w,d,q} r32/r64, k
                out.rd = 0;
                out.wr = gbit(reg);
                out.fl |= ast::pick(w, XF_W64, XF_W32);
            } else {
                out.rd = ast::pick(is_mem, gbit(base) | gbit(idx), 0u64);
                out.wr = 0;
                if is_mem {
                    out.fl |= ast::pick(op == 0x91, XF_STORE, XF_LOAD);
                }
            }
            return true;
        }
        // Exact classification of clean 16-byte XMM moves, loads, and stores (ll == 0, unmasked, non-RIP, no index).
        let mem_rd = gbit(base) | gbit(idx);
        let is_xmm_mov_op = mm == 1 && (op == 0x10 || op == 0x11 || op == 0x28 || op == 0x29 || op == 0x6F || op == 0x7F);
        let is_ld_op = mm == 1 && (op == 0x10 || op == 0x28 || op == 0x6F);
        let is_st_op = mm == 1 && (op == 0x11 || op == 0x29 || op == 0x7F);
        if ll == 0 && km == 0 && is_xmm_mov_op && (pp == 0 || pp == 1 && (op == 0x28 || op == 0x29 || op == 0x6F || op == 0x7F) || pp == 2 && (op == 0x6F || op == 0x7F)) {
            let xrm = rm_r | ast::pick(evex, x_hi << 4, 0u8);
            if !is_mem {
                let (xd, xs) = if is_st_op {
                    (xrm, reg)
                } else {
                    (reg, xrm)
                };
                out.op = XO_XMM_MOV;
                out.dst = xd;
                out.src = xs;
                out.sz = 16;
                out.rd = vbit(xs);
                out.wr = vbit(xd);
                return true;
            }
            // Note: for EVEX disp8, decode_modrm scaled by 1; only classify VEX or disp==0 EVEX in Pass 3.
            let evex_d = evex && disp != 0;
            if is_ld_op && !is_rip && idx == NO_REG && base != NO_REG && !evex_d {
                out.op = XO_XMM_LOAD;
                out.dst = reg;
                out.base = base;
                out.disp = disp;
                out.sz = 16;
                out.rd = mem_rd;
                out.wr = vbit(reg);
                out.fl |= XF_LOAD;
                return true;
            }
            if is_st_op && !is_rip && idx == NO_REG && base != NO_REG && !evex_d {
                out.op = XO_XMM_STORE;
                out.src = reg;
                out.base = base;
                out.disp = disp;
                out.sz = 16;
                out.rd = vbit(reg) | mem_rd;
                out.wr = 0;
                out.fl |= XF_STORE;
                return true;
            }
        }
        // Conservative metadata for all other VEX/EVEX vector instructions (still exact byte length!).
        let is_gp_dst = mm == 1 && (op == 0x2C || op == 0x2D || op == 0x50 || op == 0xD7 || op == 0x7E && pp == 1 || op == 0xC5) || mm == 3 && (op == 0x14 || op == 0x15 || op == 0x16 || op == 0x17);
        let is_cmp_flags = mm == 1 && (op == 0x2E || op == 0x2F);
        let is_vec_st = mm == 1 && (op == 0x11 || op == 0x13 || op == 0x17 || op == 0x29 || op == 0x2B || op == 0x7E && pp == 1 || op == 0x7F || op == 0xD6 || op == 0xE7);
        out.fl |= XF_PIN;
        if is_mem {
            out.fl |= ast::pick(is_vec_st, XF_STORE, XF_LOAD);
        }
        if is_cmp_flags {
            out.fl |= XF_WFLAGS;
        }
        let gp_w = ast::pick(is_gp_dst, ast::pick(is_mem, gbit(reg), gbit(reg) | gbit(rm_r)), 0u64);
        out.rd = ALL_V | ast::pick(is_mem, mem_rd | gp_w, ALL_GP);
        out.wr = ALL_V | gp_w;
        return true;
    }

    // 3. Optional REX prefix (0x40..0x4F).
    if first >= 0x40 && first <= 0x4F {
        has_rex = true;
        rex = first;
        p += 1;
        if p >= n {
            return false;
        }
    }
    let rex_w = (rex & 8) != 0;
    let rex_r = rex >> 2 & 1;
    let rex_x = rex >> 1 & 1;
    let rex_b = rex & 1;
    let op = bs[p];
    p += 1;

    // 4. 2-byte / 3-byte legacy `0F ...` opcodes.
    if op == 0x0F {
        if p >= n {
            return false;
        }
        let op2 = bs[p];
        p += 1;
        // `0F 80..8F rel32` (near conditional jump `jcc32`).
        if op2 >= 0x80 && op2 <= 0x8F {
            if p + 4 > n {
                return false;
            }
            out.imm = rd32(bs, p);
            p += 4;
            out.len = (p - off) as u8;
            out.op = XO_JCC32;
            out.sub = op2 - 0x80;
            out.fl = XF_BRANCH | XF_RFLAGS;
            return true;
        }
        // `0F 0B` (ud2), `0F 31` (rdtsc), `0F A2` (cpuid), `0F 01 D0` (xgetbv), `0F AE F0/E8/F8` (mfence/lfence/sfence).
        if op2 == 0x0B {
            out.len = (p - off) as u8;
            out.fl = XF_PIN | XF_VOL;
            return true;
        }
        if op2 == 0x31 {
            out.len = (p - off) as u8;
            out.fl = XF_PIN | XF_VOL;
            out.wr = gbit(x::RAX) | gbit(x::RDX);
            return true;
        }
        if op2 == 0xA2 {
            out.len = (p - off) as u8;
            out.fl = XF_PIN | XF_VOL;
            out.rd = gbit(x::RAX) | gbit(x::RCX);
            out.wr = gbit(x::RAX) | gbit(x::RBX) | gbit(x::RCX) | gbit(x::RDX);
            return true;
        }
        if op2 == 0x01 && p < n && bs[p] == 0xD0 {
            p += 1;
            out.len = (p - off) as u8;
            out.fl = XF_PIN | XF_VOL;
            out.rd = gbit(x::RCX);
            out.wr = gbit(x::RAX) | gbit(x::RDX);
            return true;
        }
        // `0F 38 xx` and `0F 3A xx` 3-byte opcodes.
        if op2 == 0x38 || op2 == 0x3A {
            if p >= n {
                return false;
            }
            let op3 = bs[p];
            p += 1;
            let mr = decode_modrm(bs, p, rex_r, rex_x, rex_b, 1);
            if mr.p == 0 {
                return false;
            }
            let is_mem = mr.is_mem;
            let reg = mr.reg;
            let rm_r = mr.rm_r;
            let base = mr.base;
            let idx = mr.idx;
            let is_rip = mr.is_rip;
            p = mr.p;
            if op2 == 0x3A {
                if p >= n {
                    return false;
                }
                out.imm = bs[p];
                p += 1;
            }
            out.len = (p - off) as u8;
            out.fl = XF_PIN | ast::pick(is_rip, XF_RIP, 0u16) | ast::pick(has_lock || has_seg, XF_VOL, 0u16);
            let mem_rd = gbit(base) | gbit(idx);
            // `movbe` (`0F 38 F0` load, `0F 38 F1` store)
            if op2 == 0x38 && (op3 == 0xF0 || op3 == 0xF1) {
                if op3 == 0xF0 {
                    out.rd = mem_rd;
                    out.wr = gbit(reg);
                    out.fl |= XF_LOAD | ast::pick(rex_w, XF_W64, ast::pick(p66, 0u16, XF_W32));
                } else {
                    out.rd = gbit(reg) | mem_rd;
                    out.fl |= XF_STORE;
                }
                return true;
            }
            out.rd = ALL_V | ast::pick(is_mem, mem_rd, ALL_GP);
            out.wr = ALL_V | ast::pick(op2 == 0x3A && (op3 >= 0x14 && op3 <= 0x17), gbit(rm_r), 0u64);
            if is_mem {
                out.fl |= XF_LOAD;
            }
            return true;
        }
        // `0F C8..CF` (`bswap r32/r64`): no ModRM.
        if op2 >= 0xC8 && op2 <= 0xCF {
            let r = op2 - 0xC8 | rex_b << 3;
            out.len = (p - off) as u8;
            out.rd = gbit(r);
            out.wr = gbit(r);
            out.fl = ast::pick(rex_w, XF_W64, XF_W32);
            return true;
        }
        // `0F 1F /0` (multi-byte NOP).
        let mr = decode_modrm(bs, p, rex_r, rex_x, rex_b, 1);
        if mr.p == 0 {
            return false;
        }
        let is_mem = mr.is_mem;
        let reg = mr.reg;
        let rm_r = mr.rm_r;
        let base = mr.base;
        let idx = mr.idx;
        let scale = mr.scale;
        let disp = mr.disp;
        let is_rip = mr.is_rip;
        p = mr.p;
        if op0f_has_imm8(op2) {
            if p >= n {
                return false;
            }
            out.imm = bs[p];
            p += 1;
        }
        out.len = (p - off) as u8;
        let mem_rd = gbit(base) | gbit(idx);
        let vol = ast::pick(has_lock || has_seg, XF_VOL | XF_PIN, 0u16);
        let rip_f = ast::pick(is_rip, XF_RIP, 0u16);
        if op2 == 0x1F {
            return true;
        }
        // `0F 40..4F` (`cmovcc r, r/m`).
        if op2 >= 0x40 && op2 <= 0x4F {
            out.op = XO_CMOV;
            out.sub = op2 - 0x40;
            out.dst = reg;
            out.src = ast::pick(is_mem, NO_REG, rm_r);
            out.rd = gbit(reg) | ast::pick(is_mem, mem_rd, gbit(rm_r));
            out.wr = gbit(reg);
            out.fl = XF_RFLAGS | rip_f | vol | ast::pick(is_mem, XF_LOAD, 0u16) | ast::pick(rex_w, XF_W64, XF_W32);
            return true;
        }
        // `0F 90..9F` (`setcc r/m8`).
        if op2 >= 0x90 && op2 <= 0x9F {
            out.op = XO_SETCC;
            out.sub = op2 - 0x90;
            out.dst = ast::pick(is_mem, NO_REG, rm_r);
            out.rd = ast::pick(is_mem, mem_rd, gbit(rm_r)); // partial 8-bit write preserves upper bytes
            out.wr = ast::pick(is_mem, 0u64, gbit(rm_r));
            out.fl = XF_RFLAGS | rip_f | vol | ast::pick(is_mem, XF_STORE, 0u16);
            return true;
        }
        // `0F B6`/`0F B7` (`movzx`), `0F BE`/`0F BF` (`movsx`).
        if op2 == 0xB6 || op2 == 0xB7 || op2 == 0xBE || op2 == 0xBF {
            let is_z = op2 == 0xB6 || op2 == 0xB7;
            let ssz: u8 = ast::pick(op2 == 0xB6 || op2 == 0xBE, 1u8, 2u8);
            // High-byte register (ah/ch/dh/bh) when !has_rex and !is_mem and ssz == 1 and rm_r >= 4: pin!
            let hi8 = !is_mem && ssz == 1 && !has_rex && rm_r >= 4;
            out.op = ast::pick(is_z, XO_ZEXT, XO_SEXT);
            out.dst = reg;
            out.src = ast::pick(is_mem || hi8, NO_REG, rm_r);
            out.base = base;
            out.idx = idx;
            out.scale = scale;
            out.disp = disp;
            out.sz = ssz;
            out.rd = if is_mem {
                mem_rd
            } else if hi8 {
                gbit(rm_r - 4)
            } else {
                gbit(rm_r)
            };
            out.wr = gbit(reg);
            out.fl = rip_f | vol | ast::pick(hi8, XF_PIN, 0u16) | ast::pick(is_mem, XF_LOAD, 0u16) | ast::pick(
                rex_w,
                XF_W64,
                XF_W32,
            );
            return true;
        }
        // `0F AF` (`imul r, r/m`), `0F BC` (`bsf`/`tzcnt`), `0F BD` (`bsr`/`lzcnt`), `0F B8` (`popcnt`).
        if op2 == 0xAF || op2 == 0xBC || op2 == 0xBD || op2 == 0xB8 && pf3 {
            let two = op2 == 0xAF;
            out.dst = reg;
            out.rd = ast::pick(two, gbit(reg), 0u64) | ast::pick(is_mem, mem_rd, gbit(rm_r));
            out.wr = gbit(reg);
            out.fl = XF_WFLAGS | rip_f | vol | ast::pick(is_mem, XF_LOAD, 0u16) | ast::pick(rex_w, XF_W64, XF_W32);
            return true;
        }
        // `0F A3`/`0F AB`/`0F B3`/`0F BB`/`0F BA` (bt/bts/btr/btc).
        if op2 == 0xA3 || op2 == 0xAB || op2 == 0xB3 || op2 == 0xBB || op2 == 0xBA {
            let mod_rm = op2 != 0xA3 && !(op2 == 0xBA && (reg & 7) == 4);
            out.rd = ast::pick(op2 == 0xBA, 0u64, gbit(reg)) | ast::pick(is_mem, mem_rd, gbit(rm_r));
            out.wr = ast::pick(mod_rm && !is_mem, gbit(rm_r), 0u64);
            out.fl = XF_WFLAGS | rip_f | vol | ast::pick(is_mem, XF_LOAD | ast::pick(mod_rm, XF_STORE, 0u16), 0u16) | ast::pick(
                mod_rm && !is_mem,
                ast::pick(rex_w, XF_W64, XF_W32),
                0u16,
            );
            return true;
        }
        // `0F B0`/`0F B1` (`cmpxchg`), `0F C0`/`0F C1` (`xadd`), `0F C7` (`cmpxchg16b`).
        if op2 == 0xB0 || op2 == 0xB1 || op2 == 0xC0 || op2 == 0xC1 || op2 == 0xC7 {
            out.fl = XF_PIN | XF_VOL | XF_LOAD | XF_STORE | XF_WFLAGS | rip_f;
            out.rd = ALL_GP;
            out.wr = ALL_GP;
            return true;
        }
        // `0F A4`/`0F A5`/`0F AC`/`0F AD` (`shld`/`shrd`).
        if op2 == 0xA4 || op2 == 0xA5 || op2 == 0xAC || op2 == 0xAD {
            let cl = op2 == 0xA5 || op2 == 0xAD;
            out.rd = gbit(reg) | ast::pick(cl, gbit(x::RCX), 0u64) | ast::pick(is_mem, mem_rd, gbit(rm_r));
            out.wr = ast::pick(is_mem, 0u64, gbit(rm_r));
            out.fl = XF_WFLAGS | rip_f | vol | ast::pick(is_mem, XF_LOAD | XF_STORE, 0u16) | ast::pick(
                !is_mem,
                ast::pick(rex_w, XF_W64, XF_W32),
                0u16,
            );
            return true;
        }
        // Legacy SSE 16-byte XMM moves/loads/stores (`0F 10/11/28/29/6F/7F`, no F2/F3 scalar prefix on 10/11).
        let sse_16 = op2 == 0x28 || op2 == 0x29 || (op2 == 0x10 || op2 == 0x11) && !pf2 && !pf3 || (op2 == 0x6F || op2 == 0x7F) && (p66 || pf3);
        if sse_16 && !has_lock && !has_seg {
            let is_st = op2 == 0x11 || op2 == 0x29 || op2 == 0x7F;
            if !is_mem {
                let (xd, xs) = if is_st {
                    (rm_r, reg)
                } else {
                    (reg, rm_r)
                };
                out.op = XO_XMM_MOV;
                out.dst = xd;
                out.src = xs;
                out.sz = 16;
                out.rd = vbit(xs);
                out.wr = vbit(xd);
                return true;
            }
            if !is_st && !is_rip && idx == NO_REG && base != NO_REG {
                out.op = XO_XMM_LOAD;
                out.dst = reg;
                out.base = base;
                out.disp = disp;
                out.sz = 16;
                out.rd = mem_rd;
                out.wr = vbit(reg);
                out.fl = XF_LOAD;
                return true;
            }
            if is_st && !is_rip && idx == NO_REG && base != NO_REG {
                out.op = XO_XMM_STORE;
                out.src = reg;
                out.base = base;
                out.disp = disp;
                out.sz = 16;
                out.rd = vbit(reg) | mem_rd;
                out.fl = XF_STORE;
                return true;
            }
        }
        // Other `0F xx` (SSE scalar/packed ops, `movd`/`movq`, `ucomis*`, `cvts*`, `mfence` etc.).
        let is_gp_w = op2 == 0x2C || op2 == 0x2D || op2 == 0x50 || op2 == 0xD7 || op2 == 0xC5 || op2 == 0x7E && p66;
        let is_st = op2 == 0x11 || op2 == 0x13 || op2 == 0x17 || op2 == 0x29 || op2 == 0x2B || op2 == 0x7E && p66 || op2 == 0x7F || op2 == 0xD6 || op2 == 0xE7;
        out.fl = XF_PIN | rip_f | vol | ast::pick(op2 == 0x2E || op2 == 0x2F, XF_WFLAGS, 0u16) | ast::pick(
            is_mem,
            ast::pick(is_st, XF_STORE, XF_LOAD),
            0u16,
        );
        let gp_w = ast::pick(is_gp_w, ast::pick(is_mem, gbit(reg), gbit(reg) | gbit(rm_r)), 0u64);
        out.rd = ALL_V | ast::pick(is_mem, mem_rd | gp_w, ALL_GP);
        out.wr = ALL_V | gp_w;
        return true;
    }

    // 5. 1-byte opcodes without ModRM.
    // `50..57` (`push r64`), `58..5F` (`pop r64`).
    if op >= 0x50 && op <= 0x5F {
        let r = op & 7 | rex_b << 3;
        out.len = (p - off) as u8;
        if op < 0x58 {
            out.rd = gbit(r) | RSP_BIT;
            out.wr = RSP_BIT;
            out.fl = XF_PIN | XF_STORE;
        } else {
            out.rd = RSP_BIT;
            out.wr = gbit(r) | RSP_BIT;
            out.fl = XF_PIN | XF_LOAD | XF_W64;
        }
        return true;
    }
    // `70..7F rel8` (`jcc8`), `EB rel8` (`jmp8`).
    if op >= 0x70 && op <= 0x7F || op == 0xEB {
        if p >= n {
            return false;
        }
        out.imm = bs[p] as i8;
        p += 1;
        out.len = (p - off) as u8;
        out.op = ast::pick(op == 0xEB, XO_JMP8, XO_JCC8);
        out.sub = ast::pick(op == 0xEB, 0u8, op - 0x70);
        out.fl = XF_BRANCH | ast::pick(op == 0xEB, 0u16, XF_RFLAGS);
        return true;
    }
    // `E8 rel32` (`call`), `E9 rel32` (`jmp32`).
    if op == 0xE8 || op == 0xE9 {
        if p + 4 > n {
            return false;
        }
        out.imm = rd32(bs, p);
        p += 4;
        out.len = (p - off) as u8;
        if op == 0xE8 {
            out.op = XO_CALL;
            out.fl = XF_CALL | XF_PIN | XF_WFLAGS;
            out.rd = ALL_REGS;
            out.wr = ALL_REGS;
        } else {
            out.op = XO_JMP32;
            out.fl = XF_BRANCH;
        }
        return true;
    }
    // `B0..B7 imm8` (`mov r8, imm8`), `B8..BF imm32/imm64/imm16` (`mov r, imm`).
    if op >= 0xB0 && op <= 0xBF {
        let r = op & 7 | rex_b << 3;
        if op < 0xB8 {
            if p >= n {
                return false;
            }
            let hi8 = !has_rex && r >= 4;
            out.imm = bs[p];
            p += 1;
            out.len = (p - off) as u8;
            out.rd = gbit(ast::pick(hi8, r - 4, r));
            out.wr = gbit(ast::pick(hi8, r - 4, r));
            out.fl = ast::pick(hi8, XF_PIN, 0u16);
            return true;
        }
        if rex_w {
            if p + 8 > n {
                return false;
            }
            p += 8;
            out.len = (p - off) as u8;
            out.op = XO_MOV_IMM;
            out.dst = r;
            out.sz = 8;
            out.wr = gbit(r);
            out.fl = XF_W64;
            return true;
        }
        if p66 {
            if p + 2 > n {
                return false;
            }
            p += 2;
            out.len = (p - off) as u8;
            out.rd = gbit(r);
            out.wr = gbit(r);
            return true;
        }
        if p + 4 > n {
            return false;
        }
        out.imm = rd32(bs, p);
        p += 4;
        out.len = (p - off) as u8;
        out.op = XO_MOV_IMM;
        out.dst = r;
        out.sz = 4;
        out.wr = gbit(r);
        out.fl = XF_W32;
        return true;
    }
    // `90` (`nop`), `C3` (`ret`), `C9` (`leave`), `CC` (`int3`), `99` (`cdq`/`cqo`), `98` (`cwde`/`cdqe`), `9E`/`9F`.
    if op == 0x90 {
        out.len = (p - off) as u8;
        return true;
    }
    if op == 0xC3 {
        out.len = (p - off) as u8;
        out.op = XO_RET;
        out.fl = XF_PIN | XF_BRANCH;
        out.rd = RSP_BIT;
        return true;
    }
    if op == 0xC9 || op == 0xCC || op == 0xF4 || op == 0xFC || op == 0xFD {
        out.len = (p - off) as u8;
        out.fl = XF_PIN | XF_VOL;
        if op == 0xC9 {
            out.rd = gbit(x::RBP) | RSP_BIT;
            out.wr = gbit(x::RBP) | RSP_BIT;
        }
        return true;
    }
    if op == 0x99 {
        out.len = (p - off) as u8;
        out.rd = gbit(x::RAX);
        out.wr = gbit(x::RDX);
        out.fl = ast::pick(rex_w, XF_W64, XF_W32);
        return true;
    }
    if op == 0x98 {
        out.len = (p - off) as u8;
        out.rd = gbit(x::RAX);
        out.wr = gbit(x::RAX);
        out.fl = ast::pick(rex_w, XF_W64, XF_W32);
        return true;
    }
    // `A4`/`A5`/`AA`/`AB` (`rep movs`/`stos`).
    if op == 0xA4 || op == 0xA5 || op == 0xAA || op == 0xAB {
        out.len = (p - off) as u8;
        out.fl = XF_PIN | XF_LOAD | XF_STORE | XF_VOL;
        out.rd = gbit(x::RDI) | gbit(x::RSI) | gbit(x::RCX) | gbit(x::RAX);
        out.wr = gbit(x::RDI) | gbit(x::RSI) | gbit(x::RCX);
        return true;
    }
    // `A8 imm8` (`test al, imm8`), `A9 imm32` (`test eax/rax, imm32`), `04/0C/14/1C/24/2C/34/3C imm8`,
    // `05/0D/15/1D/25/2D/35/3D imm32` (short accumulator ALU forms).
    if op == 0xA8 || (op & 0xC7) == 0x04 {
        if p >= n {
            return false;
        }
        p += 1;
        out.len = (p - off) as u8;
        out.rd = gbit(x::RAX);
        out.wr = ast::pick(op == 0xA8 || op == 0x3C, 0u64, gbit(x::RAX));
        out.fl = XF_WFLAGS | ast::pick(op == 0x14 || op == 0x1C, XF_RFLAGS, 0u16);
        return true;
    }
    if op == 0xA9 || (op & 0xC7) == 0x05 {
        let isz: usize = ast::pick(p66 && !rex_w, 2usize, 4usize);
        if p + isz > n {
            return false;
        }
        p += isz;
        out.len = (p - off) as u8;
        out.rd = gbit(x::RAX);
        out.wr = ast::pick(op == 0xA9 || op == 0x3D, 0u64, gbit(x::RAX));
        out.fl = XF_WFLAGS | ast::pick(op == 0x15 || op == 0x1D, XF_RFLAGS, 0u16) | ast::pick(
            op != 0xA9 && op != 0x3D,
            ast::pick(rex_w, XF_W64, ast::pick(p66, 0u16, XF_W32)),
            0u16,
        );
        return true;
    }

    // 6. 1-byte opcodes WITH ModRM.
    let mr = decode_modrm(bs, p, rex_r, rex_x, rex_b, 1);
    if mr.p == 0 {
        return false;
    }
    let is_mem = mr.is_mem;
    let reg = mr.reg;
    let rm_r = mr.rm_r;
    let base = mr.base;
    let idx = mr.idx;
    let scale = mr.scale;
    let disp = mr.disp;
    let is_rip = mr.is_rip;
    p = mr.p;
    let mem_rd = gbit(base) | gbit(idx);
    let vol = ast::pick(has_lock || has_seg, XF_VOL | XF_PIN, 0u16);
    let rip_f = ast::pick(is_rip, XF_RIP, 0u16);
    let wbits: u16 = ast::pick(rex_w, XF_W64, ast::pick(p66, 0u16, XF_W32));
    let gsz: u8 = ast::pick(rex_w, 8u8, ast::pick(p66, 2u8, 4u8));

    // `88`/`89` (`mov r/m, r`), `8A`/`8B` (`mov r, r/m`), `63` (`movsxd r, r/m32`).
    if op == 0x88 || op == 0x89 || op == 0x8A || op == 0x8B || op == 0x63 {
        out.len = (p - off) as u8;
        let is8 = op == 0x88 || op == 0x8A;
        let sz = ast::pick(is8, 1u8, ast::pick(op == 0x63, 4u8, gsz));
        let hi8 = is8 && !has_rex && (reg >= 4 || !is_mem && rm_r >= 4);
        if op == 0x89 || op == 0x88 {
            if !is_mem {
                if !is8 && !p66 && !has_lock && !has_seg {
                    out.op = XO_MOV_RR;
                    out.dst = rm_r;
                    out.src = reg;
                    out.sz = sz;
                    out.rd = gbit(reg);
                    out.wr = gbit(rm_r);
                    out.fl = wbits;
                } else {
                    out.rd = ast::pick(hi8, ALL_GP, gbit(reg) | gbit(rm_r));
                    out.wr = ast::pick(hi8, ALL_GP, gbit(rm_r));
                    out.fl = vol | ast::pick(hi8, XF_PIN, 0u16);
                }
                return true;
            }
            out.op = XO_STORE;
            out.src = reg;
            out.base = base;
            out.idx = idx;
            out.scale = scale;
            out.disp = disp;
            out.sz = sz;
            out.rd = ast::pick(hi8, ALL_GP, gbit(reg)) | mem_rd;
            out.fl = XF_STORE | rip_f | vol | ast::pick(hi8, XF_PIN, 0u16);
            return true;
        }
        // `8A`/`8B`/`63`: load or register move.
        if !is_mem {
            if op == 0x63 {
                out.op = XO_SEXT;
                out.dst = reg;
                out.src = rm_r;
                out.sz = 4;
                out.rd = gbit(rm_r);
                out.wr = gbit(reg);
                out.fl = ast::pick(rex_w, XF_W64, XF_W32);
                return true;
            }
            if !is8 && !p66 && !has_lock && !has_seg {
                out.op = XO_MOV_RR;
                out.dst = reg;
                out.src = rm_r;
                out.sz = sz;
                out.rd = gbit(rm_r);
                out.wr = gbit(reg);
                out.fl = wbits;
            } else {
                out.rd = ast::pick(hi8, ALL_GP, gbit(rm_r) | gbit(reg));
                out.wr = ast::pick(hi8, ALL_GP, gbit(reg));
                out.fl = vol | ast::pick(hi8, XF_PIN, 0u16);
            }
            return true;
        }
        out.op = ast::pick(op == 0x63, XO_SEXT, XO_LOAD);
        out.dst = reg;
        out.base = base;
        out.idx = idx;
        out.scale = scale;
        out.disp = disp;
        out.sz = sz;
        out.rd = mem_rd | ast::pick(is8 || p66, gbit(reg), 0u64);
        out.wr = ast::pick(hi8, ALL_GP, gbit(reg));
        out.fl = XF_LOAD | rip_f | vol | ast::pick(hi8, XF_PIN, 0u16) | ast::pick(
            op == 0x63,
            ast::pick(rex_w, XF_W64, XF_W32),
            ast::pick(is8, 0u16, wbits),
        );
        return true;
    }

    // `8D` (`lea r, m`).
    if op == 0x8D {
        out.len = (p - off) as u8;
        out.op = XO_LEA;
        out.dst = reg;
        out.base = base;
        out.idx = idx;
        out.scale = scale;
        out.disp = disp;
        out.sz = gsz;
        out.rd = mem_rd;
        out.wr = gbit(reg);
        out.fl = rip_f | vol | wbits;
        return true;
    }

    // `00..3B` (2-operand ALU: add/or/adc/sbb/and/sub/xor/cmp).
    if op <= 0x3B && (op & 7) <= 3 {
        out.len = (p - off) as u8;
        let alu = op >> 3 & 7;
        let is8 = (op & 1) == 0;
        let dir_reg = (op & 2) != 0; // true: reg = op(reg, r/m); false: r/m = op(r/m, reg)
        let sz = ast::pick(is8, 1u8, gsz);
        let hi8 = is8 && !has_rex && (reg >= 4 || !is_mem && rm_r >= 4);
        let is_cmp = alu == XALU_CMP;
        let uses_cf = alu == XALU_ADC || alu == XALU_SBB;
        let rf = ast::pick(uses_cf, XF_RFLAGS, 0u16);
        if !is_mem {
            let (d, s) = if dir_reg {
                (reg, rm_r)
            } else {
                (rm_r, reg)
            };
            if alu == XALU_XOR && d == s && !is8 && !p66 && !has_lock && !has_seg {
                out.op = XO_XOR_ZERO;
                out.dst = d;
                out.src = s;
                out.sz = sz;
                out.rd = 0;
                out.wr = gbit(d);
                out.fl = XF_WFLAGS | wbits;
                return true;
            }
            if is_cmp && !hi8 && !has_lock && !has_seg {
                out.op = XO_CMP_RR;
                out.dst = d;
                out.src = s;
                out.sz = sz;
                out.rd = gbit(d) | gbit(s);
                out.wr = 0;
                out.fl = XF_WFLAGS | ast::pick(rex_w, XF_W64, ast::pick(is8 || p66, 0u16, XF_W32));
                return true;
            }
            if !is_cmp && !is8 && !p66 && !has_lock && !has_seg {
                out.op = XO_ALU_RR;
                out.sub = alu;
                out.dst = d;
                out.src = s;
                out.sz = sz;
                out.rd = gbit(d) | gbit(s);
                out.wr = gbit(d);
                out.fl = XF_WFLAGS | rf | wbits;
                return true;
            }
            out.rd = ast::pick(hi8, ALL_GP, gbit(d) | gbit(s));
            out.wr = ast::pick(is_cmp, 0u64, ast::pick(hi8, ALL_GP, gbit(d)));
            out.fl = XF_WFLAGS | rf | vol | ast::pick(hi8, XF_PIN, 0u16);
            return true;
        }
        // Memory operand.
        out.rd = ast::pick(hi8, ALL_GP, gbit(reg)) | mem_rd;
        if dir_reg {
            out.wr = ast::pick(is_cmp, 0u64, ast::pick(hi8, ALL_GP, gbit(reg)));
            out.fl = XF_LOAD | XF_WFLAGS | rf | rip_f | vol | ast::pick(hi8, XF_PIN, 0u16) | ast::pick(
                !is_cmp && !is8,
                wbits,
                0u16,
            );
        } else {
            out.wr = 0;
            out.fl = XF_LOAD | ast::pick(is_cmp, 0u16, XF_STORE) | XF_WFLAGS | rf | rip_f | vol | ast::pick(
                hi8,
                XF_PIN,
                0u16,
            );
        }
        return true;
    }

    // `80`/`81`/`83` (ALU r/m, imm).
    if op == 0x80 || op == 0x81 || op == 0x83 {
        let is8 = op == 0x80;
        let isz: usize = if op == 0x81 {
            ast::pick(p66 && !rex_w, 2usize, 4usize)
        } else {
            1usize
        };
        if p + isz > n {
            return false;
        }
        let imm: i32 = if isz == 1 {
            bs[p] as i8
        } else if isz == 2 {
            (bs[p] as u16 | bs[p + 1] as u16 << 8) as i16
        } else {
            rd32(bs, p)
        };
        p += isz;
        out.len = (p - off) as u8;
        out.imm = imm;
        let alu = reg & 7;
        let is_cmp = alu == XALU_CMP;
        let uses_cf = alu == XALU_ADC || alu == XALU_SBB;
        let rf = ast::pick(uses_cf, XF_RFLAGS, 0u16);
        let sz = ast::pick(is8, 1u8, gsz);
        let hi8 = is8 && !has_rex && !is_mem && rm_r >= 4;
        if !is_mem {
            if is_cmp && !hi8 && !has_lock && !has_seg {
                out.op = XO_CMP_RI;
                out.dst = rm_r;
                out.sz = sz;
                out.rd = gbit(rm_r);
                out.fl = XF_WFLAGS | ast::pick(rex_w, XF_W64, ast::pick(is8 || p66, 0u16, XF_W32));
                return true;
            }
            if !is_cmp && !is8 && !p66 && !has_lock && !has_seg {
                out.op = XO_ALU_RI;
                out.sub = alu;
                out.dst = rm_r;
                out.sz = sz;
                out.rd = gbit(rm_r);
                out.wr = gbit(rm_r);
                out.fl = XF_WFLAGS | rf | wbits;
                return true;
            }
            out.rd = ast::pick(hi8, ALL_GP, gbit(rm_r));
            out.wr = ast::pick(is_cmp, 0u64, ast::pick(hi8, ALL_GP, gbit(rm_r)));
            out.fl = XF_WFLAGS | rf | vol | ast::pick(hi8, XF_PIN, 0u16);
            return true;
        }
        out.rd = mem_rd;
        out.fl = XF_LOAD | ast::pick(is_cmp, 0u16, XF_STORE) | XF_WFLAGS | rf | rip_f | vol;
        return true;
    }

    // `84`/`85` (`test r/m, r`).
    if op == 0x84 || op == 0x85 {
        out.len = (p - off) as u8;
        let is8 = op == 0x84;
        let sz = ast::pick(is8, 1u8, gsz);
        let hi8 = is8 && !has_rex && (reg >= 4 || !is_mem && rm_r >= 4);
        if !is_mem && !hi8 && !has_lock && !has_seg {
            out.op = XO_TEST_RR;
            out.dst = rm_r;
            out.src = reg;
            out.sz = sz;
            out.rd = gbit(rm_r) | gbit(reg);
            out.fl = XF_WFLAGS | ast::pick(rex_w, XF_W64, ast::pick(is8 || p66, 0u16, XF_W32));
            return true;
        }
        out.rd = ast::pick(hi8, ALL_GP, gbit(reg)) | ast::pick(is_mem, mem_rd, ast::pick(hi8, ALL_GP, gbit(rm_r)));
        out.fl = XF_WFLAGS | rip_f | vol | ast::pick(is_mem, XF_LOAD, 0u16) | ast::pick(hi8, XF_PIN, 0u16);
        return true;
    }

    // `C6`/`C7` (`mov r/m, imm`).
    if op == 0xC6 || op == 0xC7 {
        let is8 = op == 0xC6;
        let isz: usize = if is8 {
            1usize
        } else {
            ast::pick(p66 && !rex_w, 2usize, 4usize)
        };
        if p + isz > n {
            return false;
        }
        let imm: i32 = if isz == 1 {
            bs[p] as i8
        } else if isz == 2 {
            (bs[p] as u16 | bs[p + 1] as u16 << 8) as i16
        } else {
            rd32(bs, p)
        };
        p += isz;
        out.len = (p - off) as u8;
        out.imm = imm;
        let sz = ast::pick(is8, 1u8, gsz);
        if is_mem {
            out.op = XO_STORE_IMM;
            out.base = base;
            out.idx = idx;
            out.scale = scale;
            out.disp = disp;
            out.sz = sz;
            out.rd = mem_rd;
            out.fl = XF_STORE | rip_f | vol;
        } else {
            out.op = XO_MOV_IMM;
            out.dst = rm_r;
            out.sz = sz;
            out.rd = ast::pick(is8 || p66, gbit(rm_r), 0u64);
            out.wr = gbit(rm_r);
            out.fl = vol | ast::pick(is8, 0u16, wbits);
        }
        return true;
    }

    // `69`/`6B` (`imul r, r/m, imm32/imm8`).
    if op == 0x69 || op == 0x6B {
        let isz: usize = if op == 0x6B {
            1usize
        } else {
            ast::pick(p66 && !rex_w, 2usize, 4usize)
        };
        if p + isz > n {
            return false;
        }
        p += isz;
        out.len = (p - off) as u8;
        out.dst = reg;
        out.rd = ast::pick(is_mem, mem_rd, gbit(rm_r));
        out.wr = gbit(reg);
        out.fl = XF_WFLAGS | rip_f | vol | ast::pick(is_mem, XF_LOAD, 0u16) | wbits;
        return true;
    }

    // `C0`/`C1`/`D0`/`D1`/`D2`/`D3` (shifts & rotates).
    if op == 0xC0 || op == 0xC1 || op == 0xD0 || op == 0xD1 || op == 0xD2 || op == 0xD3 {
        let is8 = (op & 1) == 0;
        if op == 0xC0 || op == 0xC1 {
            if p >= n {
                return false;
            }
            out.imm = bs[p];
            p += 1;
        }
        out.len = (p - off) as u8;
        let uses_cl = op == 0xD2 || op == 0xD3;
        let hi8 = is8 && !has_rex && !is_mem && rm_r >= 4;
        if !is_mem && !is8 && !p66 && !has_lock && !has_seg {
            out.op = XO_SHIFT;
            out.sub = reg & 7;
            out.dst = rm_r;
            out.sz = gsz;
            out.rd = gbit(rm_r) | ast::pick(uses_cl, gbit(x::RCX), 0u64);
            out.wr = gbit(rm_r);
            out.fl = XF_WFLAGS | wbits;
            return true;
        }
        out.rd = ast::pick(uses_cl, gbit(x::RCX), 0u64) | ast::pick(is_mem, mem_rd, ast::pick(hi8, ALL_GP, gbit(rm_r)));
        out.wr = ast::pick(is_mem, 0u64, ast::pick(hi8, ALL_GP, gbit(rm_r)));
        out.fl = XF_WFLAGS | rip_f | vol | ast::pick(is_mem, XF_LOAD | XF_STORE, 0u16) | ast::pick(hi8, XF_PIN, 0u16);
        return true;
    }

    // `F6`/`F7` (test/not/neg/mul/imul/div/idiv).
    if op == 0xF6 || op == 0xF7 {
        let is8 = op == 0xF6;
        let sub = reg & 7;
        if sub == 0 || sub == 1 {
            let isz: usize = if is8 {
                1usize
            } else {
                ast::pick(p66 && !rex_w, 2usize, 4usize)
            };
            if p + isz > n {
                return false;
            }
            out.imm = if isz == 1 {
                bs[p]
            } else if isz == 2 {
                (bs[p] as u32 | bs[p + 1] as u32 << 8) as i32
            } else {
                rd32(bs, p)
            };
            p += isz;
            out.len = (p - off) as u8;
            let hi8 = is8 && !has_rex && !is_mem && rm_r >= 4;
            if !is_mem && !hi8 && !has_lock && !has_seg {
                out.op = XO_TEST_RI;
                out.dst = rm_r;
                out.sz = ast::pick(is8, 1u8, gsz);
                out.rd = gbit(rm_r);
                out.fl = XF_WFLAGS;
                return true;
            }
            out.rd = ast::pick(is_mem, mem_rd, ast::pick(hi8, ALL_GP, gbit(rm_r)));
            out.fl = XF_WFLAGS | rip_f | vol | ast::pick(is_mem, XF_LOAD, 0u16) | ast::pick(hi8, XF_PIN, 0u16);
            return true;
        }
        out.len = (p - off) as u8;
        let hi8 = is8 && !has_rex && !is_mem && rm_r >= 4;
        if sub == 2 || sub == 3 {
            // not / neg
            out.rd = ast::pick(is_mem, mem_rd, ast::pick(hi8, ALL_GP, gbit(rm_r)));
            out.wr = ast::pick(is_mem, 0u64, ast::pick(hi8, ALL_GP, gbit(rm_r)));
            out.fl = ast::pick(sub == 3, XF_WFLAGS, 0u16) | rip_f | vol | ast::pick(is_mem, XF_LOAD | XF_STORE, 0u16) | ast::pick(
                !is_mem && !is8,
                wbits,
                0u16,
            ) | ast::pick(hi8, XF_PIN, 0u16);
            return true;
        }
        // mul / imul / div / idiv (div/idiv may trap -> XF_PIN)
        let is_div = sub == 6 || sub == 7;
        out.rd = gbit(x::RAX) | ast::pick(is_div, gbit(x::RDX), 0u64) | ast::pick(
            is_mem,
            mem_rd,
            ast::pick(hi8, ALL_GP, gbit(rm_r)),
        );
        out.wr = gbit(x::RAX) | ast::pick(is8, 0u64, gbit(x::RDX));
        out.fl = XF_WFLAGS | rip_f | vol | ast::pick(is_div, XF_PIN, 0u16) | ast::pick(is_mem, XF_LOAD, 0u16);
        return true;
    }

    // `FE`/`FF` (inc/dec/call/jmp/push).
    if op == 0xFE || op == 0xFF {
        out.len = (p - off) as u8;
        let sub = reg & 7;
        if sub == 0 || sub == 1 {
            out.rd = ast::pick(is_mem, mem_rd, gbit(rm_r));
            out.wr = ast::pick(is_mem, 0u64, gbit(rm_r));
            out.fl = XF_WFLAGS | rip_f | vol | ast::pick(is_mem, XF_LOAD | XF_STORE, 0u16) | ast::pick(
                op == 0xFF && !is_mem,
                wbits,
                0u16,
            );
            return true;
        }
        if op == 0xFF && sub == 2 {
            // indirect call
            out.op = XO_CALL;
            out.fl = XF_CALL | XF_PIN | XF_WFLAGS | rip_f | ast::pick(is_mem, XF_LOAD, 0u16);
            out.rd = ALL_REGS;
            out.wr = ALL_REGS;
            return true;
        }
        if op == 0xFF && sub == 4 {
            // indirect jump (switch table or indirect tail call)
            out.fl = XF_BRANCH | XF_PIN | rip_f | ast::pick(is_mem, XF_LOAD, 0u16);
            out.rd = ALL_REGS;
            return true;
        }
        if op == 0xFF && sub == 6 {
            // push r/m64
            out.rd = RSP_BIT | ast::pick(is_mem, mem_rd, gbit(rm_r));
            out.wr = RSP_BIT;
            out.fl = XF_PIN | XF_STORE | rip_f | ast::pick(is_mem, XF_LOAD, 0u16);
            return true;
        }
        return false;
    }

    // `D8..DF` (x87 FPU escape opcodes such as `fnstcw` `D9 /7`, `fldcw` `D9 /5`): ModRM with no immediate.
    if op >= 0xD8 && op <= 0xDF {
        out.len = (p - off) as u8;
        out.rd = ast::pick(is_mem, mem_rd, 0u64);
        out.fl = XF_PIN | XF_VOL | rip_f | ast::pick(is_mem, XF_LOAD | XF_STORE, 0u16);
        return true;
    }

    // `86`/`87` (`xchg`).
    if op == 0x86 || op == 0x87 {
        out.len = (p - off) as u8;
        out.fl = XF_PIN | XF_VOL | rip_f | ast::pick(is_mem, XF_LOAD | XF_STORE, 0u16);
        out.rd = gbit(reg) | ast::pick(is_mem, mem_rd, gbit(rm_r));
        out.wr = gbit(reg) | ast::pick(is_mem, 0u64, gbit(rm_r));
        return true;
    }

    return false;
}

// Decode all instructions in `bs[0..n]`, populate `mb.insts` and `mb.off_ix`, and verify alignment against
// `blk_at`, `jumps`, `rels`, `in_at`. Returns `false` if any byte fails to decode or misaligns.
pub(package) fn decode_all(
    mb: &mut MirBuf,
    bs: []u8,
    blk_at: []u32,
    jumps: []u32,
    rel_ats: []u32,
    in_ats: []u32,
    extra_leaders: []u32,
) bool {
    let n = bs.len();
    mb.decode_fail_at = 0xFFFFFFFFu32;
    mb.insts.truncate(0);
    mb.off_ix.truncate(0);
    mb.off_ix.reserve(n + 1);
    for _ in 0..n + 1 {
        mb.off_ix.push(0xFFFFFFFFu32);
    }
    let mut p: usize = 0;
    let mut mi = default_inst(0);
    while p < n {
        if !decode_one(bs, p, &mut mi) || mi.len == 0 || p + mi.len as usize > n {
            mb.decode_fail_at = p as u32;
            return false;
        }
        let ix = mb.insts.len() as u32;
        mb.off_ix[p] = ix;
        mb.insts.push(mi);
        p += mi.len as usize;
    }
    mb.off_ix[n] = mb.insts.len() as u32;
    let ni = mb.insts.len();
    mb.iflag.truncate(0);
    mb.iflag.resize_default(ni);
    mb.br_tgt.truncate(0);
    mb.br_tgt.reserve(ni);
    for _ in 0..ni {
        mb.br_tgt.push(0xFFFFFFFFu32);
    }
    // Verify block boundaries & mark block leaders.
    for k in 0..blk_at.len() {
        let a = blk_at[k];
        if a == 0xFFFFFFFFu32 || a as usize > n {
            continue;
        }
        let ix = mb.off_ix[a as usize];
        if ix == 0xFFFFFFFFu32 {
            return false;
        }
        if ix as usize < ni {
            mb.iflag[ix as usize] |= 1;
        }
    }
    if ni > 0 {
        mb.iflag[0] |= 1;
    }
    for k in 0..extra_leaders.len() {
        let a = extra_leaders[k];
        if a == 0xFFFFFFFFu32 || a as usize > n {
            continue;
        }
        let ix = mb.off_ix[a as usize];
        if ix == 0xFFFFFFFFu32 {
            mb.decode_fail_at = a;
            return false;
        }
        if ix as usize < ni {
            mb.iflag[ix as usize] |= 1;
        }
    }
    // Verify jump opcode starts (`jumps[q]` is disp32 offset: `-1` for `E9`, `-2` for `0F 8x`).
    for q in 0..jumps.len() {
        let d = jumps[q] as usize;
        if d == 0 || d + 4 > n {
            return false;
        }
        let op_off = if bs[d - 1] == 0xE9 {
            d - 1
        } else if d >= 2 && bs[d - 2] == 0x0F && bs[d - 1] >= 0x80 && bs[d - 1] <= 0x8F {
            d - 2
        } else {
            return false;
        };
        let jix = mb.off_ix[op_off];
        if jix == 0xFFFFFFFFu32 {
            return false;
        }
        mb.iflag[jix as usize] |= 32;
    }
    // Mark instructions owning a relocation (`XF_RELOC`) or `in_at` (`XF_IN_AT`).
    for q in 0..rel_ats.len() {
        let a = rel_ats[q] as usize;
        if a < n {
            let ix = find_owner(&mb.off_ix, a);
            if ix < ni {
                mb.insts.index_mut(ix).fl |= XF_RELOC | XF_PIN;
                mb.iflag[ix] |= 2;
            }
        }
    }
    for q in 0..in_ats.len() {
        let a = in_ats[q] as usize;
        if a < n {
            let ix = find_owner(&mb.off_ix, a);
            if ix < ni {
                mb.insts.index_mut(ix).fl |= XF_IN_AT | XF_PIN;
                mb.iflag[ix] |= 2;
            }
        }
    }
    // Mark internal short-jump (`JMP8`/`JCC8`) targets as leaders and verify they land on instruction starts.
    for i in 0..ni {
        let op = mb.insts[i].op;
        if op == XO_JMP8 || op == XO_JCC8 {
            let tgt = (mb.insts[i].off as i64 + mb.insts[i].len as i64 + mb.insts[i].imm as i64) as usize;
            if tgt > n || mb.off_ix[tgt] == 0xFFFFFFFFu32 {
                return false;
            }
            let tix = mb.off_ix[tgt];
            mb.br_tgt[i] = tix;
            if tix as usize < ni {
                mb.iflag[tix as usize] |= 1;
            }
            // Mark micro-span members so Pass 4 block layout never splits an intra-instruction rel8 jump.
            let lo = ast::pick(tix < i as u32, tix as usize, i);
            let hi = ast::pick(tix < i as u32, i, (tix as usize).min(ni - 1));
            for m in lo..hi + 1 {
                mb.iflag[m] |= 16;
            }
        }
    }
    return true;
}

const fn find_owner(off_ix: &Vector<u32>, byte_at: usize) usize {
    let mut p = byte_at;
    for _ in 0..16 {
        if off_ix[p] != 0xFFFFFFFFu32 {
            return off_ix[p] as usize;
        }
        if p == 0 {
            break;
        }
        p -= 1;
    }
    return 0xFFFFFFFFusize;
}

// Resolve `fix`, `epi`, `tails`, `dead` and already-landed `JMP32`/`JCC32` targets into `mb.br_tgt` and leaders.
fn wire_branches(mb: &mut MirBuf, bs: []u8, blk_at: []u32, fix: []u64, epi: []u32, tails: []u64, dead: []u32) bool {
    let n = bs.len();
    let ni = mb.insts.len();
    mb.br_kind.truncate(0);
    mb.br_kind.resize_default(ni);
    mb.br_aux.truncate(0);
    mb.br_aux.reserve(ni);
    for _ in 0..ni {
        mb.br_aux.push(0xFFFFFFFFu32);
    }
    for q in 0..dead.len() {
        let d = dead[q] as usize;
        let ix = find_owner(&mb.off_ix, d);
        if ix < ni {
            mb.iflag[ix] |= 2 | 64;
            mb.insts.index_mut(ix).fl |= XF_PIN;
        }
    }
    for q in 0..fix.len() {
        let d = (fix[q] >> 32) as usize;
        let bk = (fix[q] as u32) as usize;
        let ix = find_owner(&mb.off_ix, d);
        if ix >= ni || bk >= blk_at.len() || blk_at[bk] == 0xFFFFFFFFu32 {
            return false;
        }
        let t_off = blk_at[bk] as usize;
        if t_off > n || mb.off_ix[t_off] == 0xFFFFFFFFu32 {
            return false;
        }
        let tix = mb.off_ix[t_off];
        mb.br_tgt[ix] = tix;
        mb.br_kind[ix] = 2;
        mb.br_aux[ix] = bk as u32;
        if tix as usize < ni {
            mb.iflag[tix as usize] |= 1;
        }
    }
    for q in 0..epi.len() {
        let ix = find_owner(&mb.off_ix, epi[q] as usize);
        if ix < ni {
            mb.br_tgt[ix] = 0xFFFFFFFEu32;
            mb.br_kind[ix] = 3;
            mb.iflag[ix] |= 4;
        }
    }
    for q in 0..tails.len() {
        let ix = find_owner(&mb.off_ix, (tails[q] >> 32) as usize);
        if ix < ni {
            mb.br_tgt[ix] = 0xFFFFFFFDu32;
            mb.br_kind[ix] = 4;
            mb.br_aux[ix] = tails[q] as u32;
            mb.iflag[ix] |= 8;
        }
    }
    // Any remaining `JMP32`/`JCC32` with `br_tgt == 0xFFFFFFFF` was already landed via `Code::land` (e.g. back-edge).
    for i in 0..ni {
        let op = mb.insts[i].op;
        if (op == XO_JMP32 || op == XO_JCC32) && mb.br_tgt[i] == 0xFFFFFFFFu32 {
            let tgt = (mb.insts[i].off as i64 + mb.insts[i].len as i64 + mb.insts[i].imm as i64) as usize;
            if tgt > n || mb.off_ix[tgt] == 0xFFFFFFFFu32 {
                return false;
            }
            let tix = mb.off_ix[tgt];
            mb.br_tgt[i] = tix;
            mb.br_kind[i] = 1;
            if tix as usize < ni {
                mb.iflag[tix as usize] |= 1;
            }
        }
        if (mb.insts[i].fl & XF_BRANCH) != 0 && i + 1 < ni {
            mb.iflag[i + 1] |= 1;
        }
    }
    return true;
}

// Build flat basic-block list `[blo[b]..bhi[b])` and successor edges `(b_s0, b_s1)`.
// Special sentinel `0xFFFFFFFE` = epilogue/return, `0xFFFFFFFD` = tail call, `0xFFFFFFFC` = unknown/indirect.
fn build_cfg(mb: &mut MirBuf) {
    let ni = mb.insts.len();
    mb.blo.truncate(0);
    mb.bhi.truncate(0);
    mb.iblk.truncate(0);
    mb.iblk.resize_default(ni);
    for i in 0..ni {
        if i == 0 || (mb.iflag[i] & 1) != 0 {
            if mb.blo.len() != 0 {
                mb.bhi.push(i as u32);
            }
            mb.blo.push(i as u32);
        }
        mb.iblk[i] = (mb.blo.len() - 1) as u32;
    }
    if mb.blo.len() != 0 {
        mb.bhi.push(ni as u32);
    }
    let nb = mb.blo.len();
    mb.b_s0.truncate(0);
    mb.b_s1.truncate(0);
    mb.b_s0.reserve(nb);
    mb.b_s1.reserve(nb);
    for b in 0..nb {
        let last = mb.bhi[b] as usize - 1;
        let m = mb.insts[last];
        let mut s0: u32 = 0xFFFFFFFFu32;
        let mut s1: u32 = 0xFFFFFFFFu32;
        let fall: u32 = if b + 1 < nb {
            b as u32 + 1
        } else {
            0xFFFFFFFEu32
        };
        if m.op == XO_JMP32 || m.op == XO_JMP8 {
            let t = mb.br_tgt[last];
            s0 = if t == 0xFFFFFFFEu32 || t == 0xFFFFFFFDu32 {
                t
            } else if t as usize < ni {
                mb.iblk[t as usize]
            } else {
                0xFFFFFFFEu32
            };
        } else if m.op == XO_JCC32 || m.op == XO_JCC8 {
            let t = mb.br_tgt[last];
            s0 = fall;
            s1 = if t == 0xFFFFFFFEu32 || t == 0xFFFFFFFDu32 {
                t
            } else if t as usize < ni {
                mb.iblk[t as usize]
            } else {
                0xFFFFFFFEu32
            };
        } else if m.op == XO_RET {
            s0 = 0xFFFFFFFEu32;
        } else if (m.fl & XF_BRANCH) != 0 {
            // Indirect jump (switch jump table / indirect tail): conservative all-live exit.
            s0 = 0xFFFFFFFCu32;
        } else {
            s0 = fall;
        }
        mb.b_s0.push(s0);
        mb.b_s1.push(s1);
    }
}

// Compute per-call read/clobber lookup for instruction `i`.
const fn call_masks(mb: &MirBuf, off: u32) (u64, u64) {
    let mut lo: usize = 0;
    let mut hi = mb.call_off.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if mb.call_off[mid] < off {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo < mb.call_off.len() && mb.call_off[lo] == off {
        return (mb.call_rd[lo], mb.call_clob[lo]);
    }
    // Conservative ABI default: SysV vs Win64 caller-saved clobbers.
    let clob = if mb.win {
        0xFFFF003Fu64 << 16 | 0x0F07u64 // rax, rcx, rdx, r8..r11 + xmm0..xmm5, xmm16..xmm31
    } else {
        0xFFFFFFFFu64 << 16 | 0x0FC7u64 // rax, rcx, rdx, rsi, rdi, r8..r11 + xmm0..xmm31
    };
    return (ALL_REGS, clob);
}

// Compute backward CFG register liveness (`l_in[b]`, `l_out[b]`) over all GP (0..15) and XMM (16..47) regs.
fn compute_reg_liveness(mb: &mut MirBuf) {
    let nb = mb.blo.len();
    mb.l_gen.truncate(0);
    mb.l_kill.truncate(0);
    mb.l_in.truncate(0);
    mb.l_out.truncate(0);
    mb.l_gen.resize_default(nb);
    mb.l_kill.resize_default(nb);
    mb.l_in.resize_default(nb);
    mb.l_out.resize_default(nb);
    for b in 0..nb {
        let lo = mb.blo[b] as usize;
        let hi = mb.bhi[b] as usize;
        let mut gen: u64 = 0;
        let mut kill: u64 = 0;
        for i in lo..hi {
            let m = mb.insts[i];
            if (m.fl & XF_DEAD) != 0 {
                continue;
            }
            let (rd, wr) = if m.op == XO_CALL {
                call_masks(mb, m.off)
            } else {
                (m.rd, m.wr)
            };
            gen |= rd & ~kill;
            kill |= wr;
        }
        mb.l_gen[b] = gen;
        mb.l_kill[b] = kill;
        mb.l_in[b] = gen;
    }
    let ret_live = ALL_REGS & ~mb.dead_at_ret;
    for _ in 0..64 {
        let mut changed = false;
        let mut b = nb;
        while b > 0 {
            b -= 1;
            let mut out: u64 = 0;
            for s in [mb.b_s0[b], mb.b_s1[b]] {
                if s == 0xFFFFFFFFu32 {
                    continue;
                }
                if s == 0xFFFFFFFEu32 {
                    out |= ret_live;
                } else if s >= 0xFFFFFFFCu32 {
                    out |= ALL_REGS;
                } else if s as usize < nb {
                    out |= mb.l_in[s as usize];
                }
            }
            let inn = mb.l_gen[b] | out & ~mb.l_kill[b];
            if out != mb.l_out[b] || inn != mb.l_in[b] {
                mb.l_out[b] = out;
                mb.l_in[b] = inn;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

// Compute exact 1-bit CFG EFLAGS liveness (`f_in`, `f_out`) across all blocks (including `JMP8`/`JCC8` micro-blocks).
fn compute_flag_liveness(mb: &mut MirBuf) {
    let nb = mb.blo.len();
    mb.f_gen.truncate(0);
    mb.f_kill.truncate(0);
    mb.f_in.truncate(0);
    mb.f_out.truncate(0);
    mb.f_gen.resize_default(nb);
    mb.f_kill.resize_default(nb);
    mb.f_in.resize_default(nb);
    mb.f_out.resize_default(nb);
    for b in 0..nb {
        let lo = mb.blo[b] as usize;
        let hi = mb.bhi[b] as usize;
        let mut gen = false;
        let mut kill = false;
        for i in lo..hi {
            let m = mb.insts[i];
            if (m.fl & XF_DEAD) != 0 {
                continue;
            }
            if (m.fl & XF_RFLAGS) != 0 && !kill {
                gen = true;
            }
            if (m.fl & XF_WFLAGS) != 0 {
                kill = true;
            }
        }
        mb.f_gen[b] = gen;
        mb.f_kill[b] = kill;
        mb.f_in[b] = gen;
    }
    for _ in 0..32 {
        let mut changed = false;
        let mut b = nb;
        while b > 0 {
            b -= 1;
            let mut out = false;
            for s in [mb.b_s0[b], mb.b_s1[b]] {
                if s == 0xFFFFFFFFu32 || s == 0xFFFFFFFEu32 || s == 0xFFFFFFFDu32 {
                    continue;
                }
                if s == 0xFFFFFFFCu32 {
                    out = true;
                } else if s as usize < nb && mb.f_in[s as usize] {
                    out = true;
                }
            }
            let inn = mb.f_gen[b] || out && !mb.f_kill[b];
            if out != mb.f_out[b] || inn != mb.f_in[b] {
                mb.f_out[b] = out;
                mb.f_in[b] = inn;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

// Disable spill-range non-aliasing if any instruction writes RSP or leaks a pointer into `[spill_lo..spill_hi)`.
fn sanitize_spill_range(mb: &mut MirBuf) {
    if mb.spill_hi <= mb.spill_lo {
        return;
    }
    let ni = mb.insts.len();
    for i in 0..ni {
        let m = mb.insts[i];
        if (m.fl & XF_DEAD) != 0 {
            continue;
        }
        if (m.wr & RSP_BIT) != 0 {
            mb.spill_lo = 0;
            mb.spill_hi = 0;
            return;
        }
        if m.op == XO_LEA && m.base == x::RSP {
            if m.idx != NO_REG || m.disp >= mb.spill_lo && m.disp < mb.spill_hi {
                mb.spill_lo = 0;
                mb.spill_hi = 0;
                return;
            }
        } else if (m.rd & RSP_BIT) != 0 && (m.fl & (XF_LOAD | XF_STORE)) == 0 && m.op != XO_RET {
            // Direct register read of RSP (`mov r, rsp`, `add r, rsp`, etc.): stack pointer escapes.
            mb.spill_lo = 0;
            mb.spill_hi = 0;
            return;
        }
    }
}

// Spill-slot bit index (`0..63`) for `[rsp + disp]` strictly inside `[spill_lo..spill_hi)`, else `0xFF`.
const fn spill_slot(mb: &MirBuf, base: u8, idx: u8, disp: i32, sz: u8) u8 {
    if mb.spill_hi <= mb.spill_lo || base != x::RSP || idx != NO_REG || disp < mb.spill_lo || disp + sz as i32 > mb.spill_hi {
        return 0xFF;
    }
    let rel = disp - mb.spill_lo;
    if (rel & 7) != 0 || sz > 8 {
        return 0xFF;
    }
    let slot = (rel >> 3) as u32;
    return if slot < 64 {
        slot as u8
    } else {
        0xFF
    };
}

// Compute backward CFG spill-slot liveness (`sp_in`, `sp_out`) over up to 64 8-byte spill slots.
// On function return (`0xFFFFFFFE`) or tail call (`0xFFFFFFFD`), all local spill slots are dead (0)!
fn compute_spill_liveness(mb: &mut MirBuf) {
    let nb = mb.blo.len();
    mb.sp_gen.truncate(0);
    mb.sp_kill.truncate(0);
    mb.sp_in.truncate(0);
    mb.sp_out.truncate(0);
    mb.sp_gen.resize_default(nb);
    mb.sp_kill.resize_default(nb);
    mb.sp_in.resize_default(nb);
    mb.sp_out.resize_default(nb);
    if mb.spill_hi <= mb.spill_lo {
        return;
    }
    for b in 0..nb {
        let lo = mb.blo[b] as usize;
        let hi = mb.bhi[b] as usize;
        let mut gen: u64 = 0;
        let mut kill: u64 = 0;
        for i in lo..hi {
            let m = mb.insts[i];
            if (m.fl & XF_DEAD) != 0 {
                continue;
            }
            if (m.fl & XF_LOAD) != 0 {
                if m.op == XO_LOAD || m.op == XO_ZEXT || m.op == XO_SEXT {
                    let s = spill_slot(mb, m.base, m.idx, m.disp, m.sz);
                    if s != 0xFF {
                        gen |= 1u64 << s as u64 & ~kill;
                    } else if m.base == x::RSP {
                        // Wide/unaligned rsp load (e.g. 16B or indexed): mark all overlapping slots live!
                        gen |= ~0u64 & ~kill;
                    }
                } else if m.op == XO_XMM_LOAD && m.base == x::RSP {
                    // 16-byte XMM spill load covers two consecutive 8-byte slots.
                    let s0 = spill_slot(mb, m.base, m.idx, m.disp, 8);
                    let s1 = spill_slot(mb, m.base, m.idx, m.disp + 8, 8);
                    if s0 != 0xFF && s1 != 0xFF {
                        gen |= (1u64 << s0 as u64 | 1u64 << s1 as u64) & ~kill;
                    } else {
                        gen |= ~0u64 & ~kill;
                    }
                } else {
                    // Unknown memory load (e.g. folded `add reg, [rsp+disp]`): conservatively mark all spill slots live.
                    gen |= ~0u64 & ~kill;
                }
            }
            if m.op == XO_LEA && m.base == x::RSP {
                // Address of stack taken inside block -> conservatively keep all spill slots live.
                gen |= ~0u64 & ~kill;
            }
            if (m.fl & XF_STORE) != 0 && (m.fl & (XF_LOAD | XF_VOL)) == 0 {
                if m.op == XO_STORE || m.op == XO_STORE_IMM {
                    let s = spill_slot(mb, m.base, m.idx, m.disp, m.sz);
                    if s != 0xFF && m.sz == 8 {
                        kill |= 1u64 << s as u64;
                    }
                } else if m.op == XO_XMM_STORE {
                    let s0 = spill_slot(mb, m.base, m.idx, m.disp, 8);
                    let s1 = spill_slot(mb, m.base, m.idx, m.disp + 8, 8);
                    if s0 != 0xFF && s1 != 0xFF {
                        kill |= 1u64 << s0 as u64 | 1u64 << s1 as u64;
                    }
                }
            }
        }
        mb.sp_gen[b] = gen;
        mb.sp_kill[b] = kill;
        mb.sp_in[b] = gen;
    }
    for _ in 0..64 {
        let mut changed = false;
        let mut b = nb;
        while b > 0 {
            b -= 1;
            let mut out: u64 = 0;
            for s in [mb.b_s0[b], mb.b_s1[b]] {
                if s == 0xFFFFFFFFu32 || s == 0xFFFFFFFEu32 || s == 0xFFFFFFFDu32 {
                    continue;
                }
                if s == 0xFFFFFFFCu32 {
                    out = ~0u64;
                } else if s as usize < nb {
                    out |= mb.sp_in[s as usize];
                }
            }
            let inn = mb.sp_gen[b] | out & ~mb.sp_kill[b];
            if out != mb.sp_out[b] || inn != mb.sp_in[b] {
                mb.sp_out[b] = out;
                mb.sp_in[b] = inn;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

// ---- Pass 1: Copy, Zero, ZExt Propagation & Dead-Write Elimination ----

// Whether flags are guaranteed overwritten before any flag read starting at `from` within `[lo..hi)` of block `b`.
const fn flags_dead_after(mb: &MirBuf, b: usize, from: usize, hi: usize) bool {
    for j in from..hi {
        let m = mb.insts[j];
        if (m.fl & XF_DEAD) != 0 {
            continue;
        }
        if (m.fl & XF_RFLAGS) != 0 {
            return false;
        }
        if (m.fl & XF_WFLAGS) != 0 || m.op == XO_RET {
            return true;
        }
    }
    return !mb.f_out[b];
}

fn pass_copy_zero_dead(mb: &mut MirBuf) bool {
    let mut changed = false;
    let nb = mb.blo.len();
    // Forward intra-block copy, zero, and z32 propagation.
    for b in 0..nb {
        let lo = mb.blo[b] as usize;
        let hi = mb.bhi[b] as usize;
        let mut csrc: [u8; 16] = [NO_REG; 16];
        let mut cw64: [bool; 16] = [false; 16];
        let mut xsrc: [u8; 32] = [NO_REG; 32];
        let mut zero_m: u16 = 0;
        let mut z32_m: u16 = 0;
        for i in lo..hi {
            let m = mb.insts[i];
            if (m.fl & XF_DEAD) != 0 {
                continue;
            }
            let pinned = (m.fl & (XF_PIN | XF_VOL | XF_RELOC | XF_IN_AT)) != 0 || (mb.iflag[i] & 2) != 0;
            // 1a. Redundant `xor r32, r32` when `r` is already 0 and flags are dead.
            if !pinned && m.op == XO_XOR_ZERO && (zero_m & 1u16 << m.dst as u16) != 0 && flags_dead_after(
                mb,
                b,
                i + 1,
                hi,
            ) {
                mb.insts.index_mut(i).fl |= XF_DEAD;
                mb.stats.mov_elim += 1;
                changed = true;
                continue;
            }
            // 1b. `mov dst, src`: self-move, back-copy, or copy-chain forwarding.
            if !pinned && m.op == XO_MOV_RR && m.dst < 16 && m.src < 16 && m.dst != x::RSP && m.src != x::RSP {
                let d = m.dst as usize;
                let s = m.src as usize;
                let w64 = (m.fl & XF_W64) != 0;
                // Exact self-move: always redundant for 64-bit, or 32-bit when upper 32 bits already zero.
                if d == s && (w64 || (z32_m & 1u16 << d as u16) != 0) {
                    mb.insts.index_mut(i).fl |= XF_DEAD;
                    mb.stats.mov_elim += 1;
                    changed = true;
                    continue;
                }
                // Known-zero propagation: `mov dst, src` where `src` is already 0 and `dst` is already 0!
                if (zero_m & 1u16 << s as u16) != 0 && (zero_m & 1u16 << d as u16) != 0 {
                    mb.insts.index_mut(i).fl |= XF_DEAD;
                    mb.stats.mov_elim += 1;
                    changed = true;
                    continue;
                }
                // Back-copy `mov dst, src` when `dst` already equals `src` (either `csrc[d] == s` or `csrc[s] == d`)!
                let eq = csrc[d] == m.src && (cw64[d] || !w64) || csrc[s] == m.dst && (cw64[s] || !w64);
                if eq && (w64 || (z32_m & 1u16 << d as u16) != 0) {
                    mb.insts.index_mut(i).fl |= XF_DEAD;
                    mb.stats.mov_elim += 1;
                    changed = true;
                    continue;
                }
                // Copy-chain forwarding: `mov d, s` where `s` is a copy of `root` -> `mov d, root`!
                let root = csrc[s];
                if root != NO_REG && root != m.dst && root != m.src && (cw64[s] || !w64) {
                    set_alt_mov_rr(mb.insts.index_mut(i), w64, m.dst, root);
                    mb.stats.copy_prop += 1;
                    changed = true;
                }
            }
            // 1c. XMM register move: self-move, back-copy, or chain forwarding.
            if !pinned && m.op == XO_XMM_MOV && m.dst < 32 && m.src < 32 {
                let d = m.dst as usize;
                let s = m.src as usize;
                if d == s || xsrc[d] == m.src || xsrc[s] == m.dst {
                    mb.insts.index_mut(i).fl |= XF_DEAD;
                    mb.stats.mov_elim += 1;
                    changed = true;
                    continue;
                }
                let root = xsrc[s];
                if root != NO_REG && root != m.dst && root != m.src {
                    set_alt_xmm_mov(mb.insts.index_mut(i), mb.vex, m.dst, root);
                    mb.stats.copy_prop += 1;
                    changed = true;
                }
            }
            // Update tracking state after instruction `i`.
            let cur = mb.insts[i];
            let wr = if cur.op == XO_CALL {
                call_masks(mb, cur.off).1
            } else {
                cur.wr
            };
            let wr_gp = (wr & ALL_GP) as u16;
            if wr_gp != 0 {
                zero_m &= ~wr_gp;
                z32_m &= ~wr_gp;
                for r in 0..16usize {
                    if (wr_gp & 1u16 << r as u16) != 0 || csrc[r] < 16 && (wr_gp & 1u16 << csrc[r] as u16) != 0 {
                        csrc[r] = NO_REG;
                        cw64[r] = false;
                    }
                }
            }
            let wr_v = (wr >> 16) as u32;
            if wr_v != 0 {
                for r in 0..32usize {
                    if (wr_v & 1u32 << r as u32) != 0 || xsrc[r] < 32 && (wr_v & 1u32 << xsrc[r] as u32) != 0 {
                        xsrc[r] = NO_REG;
                    }
                }
            }
            if cur.op == XO_XOR_ZERO && cur.dst < 16 {
                zero_m |= 1u16 << cur.dst as u16;
                z32_m |= 1u16 << cur.dst as u16;
            } else if cur.op == XO_MOV_IMM && cur.dst < 16 && (cur.fl & XF_W32) != 0 {
                z32_m |= 1u16 << cur.dst as u16;
                if cur.imm == 0 {
                    zero_m |= 1u16 << cur.dst as u16;
                }
            } else if cur.op == XO_MOV_RR && cur.dst < 16 && cur.src < 16 {
                let d = cur.dst as usize;
                let s = cur.src as usize;
                let w64 = (cur.fl & XF_W64) != 0;
                csrc[d] = cur.src;
                cw64[d] = w64;
                if !w64 || (z32_m & 1u16 << s as u16) != 0 {
                    z32_m |= 1u16 << d as u16;
                }
                if (zero_m & 1u16 << s as u16) != 0 {
                    zero_m |= 1u16 << d as u16;
                }
            } else if (cur.fl & XF_W32) != 0 && cur.dst < 16 && cur.wr == gbit(cur.dst) {
                z32_m |= 1u16 << cur.dst as u16;
            } else if cur.op == XO_XMM_MOV && cur.dst < 32 && cur.src < 32 {
                xsrc[cur.dst as usize] = cur.src;
            }
        }
    }

    // Backward CFG-liveness dead-write elimination.
    compute_reg_liveness(mb);
    compute_flag_liveness(mb);
    for b in 0..nb {
        let lo = mb.blo[b] as usize;
        let hi = mb.bhi[b] as usize;
        let mut live = mb.l_out[b];
        let mut flive = mb.f_out[b];
        let mut i = hi;
        while i > lo {
            i -= 1;
            let m = mb.insts[i];
            if (m.fl & XF_DEAD) != 0 {
                continue;
            }
            let pinned = (m.fl & (XF_PIN | XF_VOL | XF_STORE | XF_CALL | XF_BRANCH | XF_RELOC | XF_IN_AT)) != 0 || (mb.iflag[i] & 2) != 0;
            // Pure GP/XMM writer (never loads from arbitrary memory — only non-load or safe spill load!):
            let safe_load = (m.fl & XF_LOAD) == 0 || (m.op == XO_LOAD || m.op == XO_ZEXT || m.op == XO_SEXT) && spill_slot(
                mb,
                m.base,
                m.idx,
                m.disp,
                m.sz,
            ) != 0xFF || m.op == XO_XMM_LOAD && spill_slot(mb, m.base, m.idx, m.disp, 8) != 0xFF;
            let flags_ok = (m.fl & XF_WFLAGS) == 0 || !flive;
            if !pinned && safe_load && flags_ok && m.wr != 0 && (m.wr & live) == 0 && (m.wr & RSP_BIT) == 0 {
                mb.insts.index_mut(i).fl |= XF_DEAD;
                mb.stats.dead_write += 1;
                changed = true;
                continue;
            }
            // Dead flag-only compare/test (`cmp`/`test` whose flags are never read before overwrite)!
            if !pinned && (m.fl & XF_LOAD) == 0 && m.wr == 0 && (m.fl & XF_WFLAGS) != 0 && !flive && (m.op == XO_CMP_RR || m.op == XO_CMP_RI || m.op == XO_TEST_RR || m.op == XO_TEST_RI) {
                mb.insts.index_mut(i).fl |= XF_DEAD;
                mb.stats.flag_reuse += 1;
                changed = true;
                continue;
            }
            let (rd, wr) = if m.op == XO_CALL {
                call_masks(mb, m.off)
            } else {
                (m.rd, m.wr)
            };
            live = live & ~wr | rd;
            if (m.fl & XF_WFLAGS) != 0 {
                flive = false;
            }
            if (m.fl & XF_RFLAGS) != 0 {
                flive = true;
            }
        }
    }
    return changed;
}

// ---- Pass 2: Flag Reuse & Duplicate Compare/Test Elimination ----

// Whether x86-64 condition code `cc` (0..15) reads ONLY `ZF` and/or `SF` (never `CF` or `OF`).
// 0x4=E/Z, 0x5=NE/NZ, 0x8=S, 0x9=NS.
const fn cc_zf_sf_only(cc: u8) bool {
    return cc == 4 || cc == 5 || cc == 8 || cc == 9;
}

// Whether every flag consumer starting at `from` before the next flag write (in `[lo..hi)`) reads only ZF/SF.
const fn next_flag_users_zf_sf_only(mb: &MirBuf, b: usize, from: usize, hi: usize) bool {
    for j in from..hi {
        let m = mb.insts[j];
        if (m.fl & XF_DEAD) != 0 {
            continue;
        }
        if (m.fl & XF_RFLAGS) != 0 {
            if m.op == XO_JCC32 || m.op == XO_JCC8 || m.op == XO_CMOV || m.op == XO_SETCC {
                if !cc_zf_sf_only(m.sub) {
                    return false;
                }
            } else {
                return false;
            }
        }
        if (m.fl & XF_WFLAGS) != 0 || m.op == XO_RET {
            return true;
        }
    }
    return !mb.f_out[b];
}

fn pass_flag_reuse(mb: &mut MirBuf) bool {
    let mut changed = false;
    let nb = mb.blo.len();
    for b in 0..nb {
        let lo = mb.blo[b] as usize;
        let hi = mb.bhi[b] as usize;
        // Track last flag producer:
        // `fkind`: 0=none, 1=logic ALU (sets ZF/SF, clears CF/OF), 2=arith ADD/SUB (sets ZF/SF, arbitrary CF/OF),
        //          3=CMP_RR, 4=CMP_RI, 5=TEST_RR, 6=TEST_RI.
        let mut fkind: u8 = 0;
        let mut fa: u8 = NO_REG;
        let mut fb: u8 = NO_REG;
        let mut fsz: u8 = 0;
        let mut fimm: i32 = 0;
        for i in lo..hi {
            let m = mb.insts[i];
            if (m.fl & XF_DEAD) != 0 {
                continue;
            }
            let pinned = (m.fl & (XF_PIN | XF_VOL | XF_RELOC | XF_IN_AT)) != 0 || (mb.iflag[i] & 2) != 0;
            if !pinned && (m.fl & XF_LOAD) == 0 {
                // 2a. Redundant `test r, r` or `cmp r, 0` after logic/arith ALU producing `r` of exact same size.
                let is_test_self = m.op == XO_TEST_RR && m.dst == m.src;
                let is_cmp_zero = m.op == XO_CMP_RI && m.imm == 0;
                if (is_test_self || is_cmp_zero) && m.dst == fa && m.sz == fsz {
                    if fkind == 1 || fkind == 2 && next_flag_users_zf_sf_only(mb, b, i + 1, hi) {
                        mb.insts.index_mut(i).fl |= XF_DEAD;
                        mb.stats.flag_reuse += 1;
                        changed = true;
                        continue;
                    }
                }
                // 2b. Duplicate `cmp`/`test` with identical operands & size while flags and operands are untouched.
                let dup = fkind == 3 && m.op == XO_CMP_RR && m.dst == fa && m.src == fb && m.sz == fsz || fkind == 4 && m.op == XO_CMP_RI && m.dst == fa && m.imm == fimm && m.sz == fsz || fkind == 5 && m.op == XO_TEST_RR && (m.dst == fa && m.src == fb || m.dst == fb && m.src == fa) && m.sz == fsz || fkind == 6 && m.op == XO_TEST_RI && m.dst == fa && m.imm == fimm && m.sz == fsz;
                if dup {
                    mb.insts.index_mut(i).fl |= XF_DEAD;
                    mb.stats.dup_cmp += 1;
                    changed = true;
                    continue;
                }
            }
            // Invalidate tracked operand registers if overwritten, or update flag producer if `XF_WFLAGS`.
            let wr = if m.op == XO_CALL {
                call_masks(mb, m.off).1
            } else {
                m.wr
            };
            if (m.fl & XF_WFLAGS) != 0 {
                fkind = 0;
                fa = NO_REG;
                fb = NO_REG;
                fsz = 0;
                fimm = 0;
                if (m.fl & (XF_LOAD | XF_STORE)) == 0 && m.dst < 16 {
                    if m.op == XO_ALU_RR || m.op == XO_ALU_RI {
                        if m.sub == XALU_AND || m.sub == XALU_OR || m.sub == XALU_XOR {
                            fkind = 1;
                            fa = m.dst;
                            fsz = m.sz;
                        } else if m.sub == XALU_ADD || m.sub == XALU_SUB {
                            fkind = 2;
                            fa = m.dst;
                            fsz = m.sz;
                        }
                    } else if m.op == XO_XOR_ZERO {
                        fkind = 1;
                        fa = m.dst;
                        fsz = m.sz;
                    } else if m.op == XO_CMP_RR {
                        fkind = 3;
                        fa = m.dst;
                        fb = m.src;
                        fsz = m.sz;
                    } else if m.op == XO_CMP_RI {
                        fkind = 4;
                        fa = m.dst;
                        fimm = m.imm;
                        fsz = m.sz;
                    } else if m.op == XO_TEST_RR {
                        fkind = 5;
                        fa = m.dst;
                        fb = m.src;
                        fsz = m.sz;
                    } else if m.op == XO_TEST_RI {
                        fkind = 6;
                        fa = m.dst;
                        fimm = m.imm;
                        fsz = m.sz;
                    }
                }
            } else if fkind != 0 && (fa < 16 && (wr & gbit(fa)) != 0 || fb < 16 && (wr & gbit(fb)) != 0) {
                fkind = 0;
            }
        }
    }
    return changed;
}

// ---- Pass 3: Store-to-Load Forwarding, Redundant Load CSE, & Dead Stack-Store Elimination ----

struct MemEnt {
    pub valid: bool,
    pub is_spill: bool,
    pub is_xmm: bool,
    pub is_zero: bool,
    pub base: u8,
    pub sz: u8,
    pub disp: i32,
    pub reg: u8,
    pub store_ix: u32,
}

const fn mem_ent_empty() MemEnt {
    return MemEnt {
        valid: false,
        is_spill: false,
        is_xmm: false,
        is_zero: false,
        base: NO_REG,
        sz: 0,
        disp: 0,
        reg: NO_REG,
        store_ix: 0xFFFFFFFFu32,
    };
}

const fn ranges_overlap(d1: i32, s1: u8, d2: i32, s2: u8) bool {
    let a0 = d1 as i64;
    let a1 = a0 + s1 as i64;
    let b0 = d2 as i64;
    let b1 = b0 + s2 as i64;
    return a0 < b1 && b0 < a1;
}

fn pass_mem_opt(mb: &mut MirBuf) bool {
    let mut changed = false;
    let nb = mb.blo.len();
    for b in 0..nb {
        let lo = mb.blo[b] as usize;
        let hi = mb.bhi[b] as usize;
        let mut tab: [MemEnt; 32] = [mem_ent_empty(); 32];
        let mut ntab: usize = 0;
        let mut z32_m: u16 = 0;
        let mut zero_m: u16 = 0;
        for i in lo..hi {
            let m = mb.insts[i];
            if (m.fl & XF_DEAD) != 0 {
                continue;
            }
            let pinned = (m.fl & (XF_PIN | XF_VOL | XF_RELOC | XF_IN_AT)) != 0 || (mb.iflag[i] & 2) != 0;
            // 3a. Forward/CSE on simple `[base + disp]` GP or 16B XMM loads.
            let simple_gp_ld = m.op == XO_LOAD && (m.sz == 4 || m.sz == 8) && m.base < 16 && m.idx == NO_REG && (m.fl & XF_RIP) == 0;
            let simple_xmm_ld = m.op == XO_XMM_LOAD && m.sz == 16 && m.base < 16 && m.idx == NO_REG && (m.fl & XF_RIP) == 0;
            if !pinned && (simple_gp_ld || simple_xmm_ld) {
                let mut hit: usize = 32;
                for k in 0..ntab {
                    let e = tab[k];
                    if e.valid && e.is_xmm == simple_xmm_ld && e.base == m.base && e.disp == m.disp && e.sz == m.sz {
                        hit = k;
                        break;
                    }
                }
                if hit < 32 {
                    let e = tab[hit];
                    if !simple_xmm_ld {
                        let w64 = m.sz == 8;
                        if e.reg < 16 {
                            if e.reg == m.dst && (w64 || (z32_m & 1u16 << m.dst as u16) != 0) {
                                mb.insts.index_mut(i).fl |= XF_DEAD;
                                if e.store_ix != 0xFFFFFFFFu32 {
                                    mb.stats.st_ld_fwd += 1;
                                } else {
                                    mb.stats.ld_cse += 1;
                                }
                                changed = true;
                                continue;
                            }
                            set_alt_mov_rr(mb.insts.index_mut(i), w64, m.dst, e.reg);
                            if e.store_ix != 0xFFFFFFFFu32 {
                                mb.stats.st_ld_fwd += 1;
                            } else {
                                mb.stats.ld_cse += 1;
                            }
                            changed = true;
                        } else if e.is_zero && flags_dead_after(mb, b, i + 1, hi) {
                            set_alt_xor_zero(mb.insts.index_mut(i), m.dst);
                            mb.stats.st_ld_fwd += 1;
                            changed = true;
                        }
                    } else if e.reg < 32 {
                        if e.reg == m.dst {
                            mb.insts.index_mut(i).fl |= XF_DEAD;
                            if e.store_ix != 0xFFFFFFFFu32 {
                                mb.stats.st_ld_fwd += 1;
                            } else {
                                mb.stats.ld_cse += 1;
                            }
                            changed = true;
                            continue;
                        }
                        set_alt_xmm_mov(mb.insts.index_mut(i), mb.vex, m.dst, e.reg);
                        if e.store_ix != 0xFFFFFFFFu32 {
                            mb.stats.st_ld_fwd += 1;
                        } else {
                            mb.stats.ld_cse += 1;
                        }
                        changed = true;
                    }
                }
            }
            // Reload `cur` in case it was rewritten into a move/xor above.
            let cur = mb.insts[i];
            let cur_wr = if cur.op == XO_CALL {
                call_masks(mb, cur.off).1
            } else {
                cur.wr
            };
            // Invalidate table entries whose base register or cached value register was clobbered.
            let wr_gp = (cur_wr & ALL_GP) as u16;
            let wr_v = (cur_wr >> 16) as u32;
            if wr_gp != 0 {
                zero_m &= ~wr_gp;
                z32_m &= ~wr_gp;
            }
            for k in 0..ntab {
                if !tab[k].valid {
                    continue;
                }
                if tab[k].base < 16 && (wr_gp & 1u16 << tab[k].base as u16) != 0 {
                    tab[k].valid = false;
                    continue;
                }
                if !tab[k].is_xmm && tab[k].reg < 16 && (wr_gp & 1u16 << tab[k].reg as u16) != 0 {
                    tab[k].reg = NO_REG;
                    if !tab[k].is_zero && tab[k].store_ix == 0xFFFFFFFFu32 {
                        tab[k].valid = false;
                    }
                } else if tab[k].is_xmm && tab[k].reg < 32 && (wr_v & 1u32 << tab[k].reg as u32) != 0 {
                    tab[k].reg = NO_REG;
                    if tab[k].store_ix == 0xFFFFFFFFu32 {
                        tab[k].valid = false;
                    }
                }
            }
            // Calls and volatile ops invalidate all non-spill entries and drop intra-block dead-store tracking.
            if cur.op == XO_CALL || (cur.fl & XF_VOL) != 0 {
                for k in 0..ntab {
                    if tab[k].valid {
                        if !tab[k].is_spill {
                            tab[k].valid = false;
                        } else {
                            tab[k].store_ix = 0xFFFFFFFFu32;
                        }
                    }
                }
            }
            // Any load reads memory -> cannot retroactively kill an earlier store to an overlapping address.
            if (cur.fl & XF_LOAD) != 0 {
                let is_sp_ld = (cur.op == XO_LOAD || cur.op == XO_ZEXT || cur.op == XO_SEXT) && spill_slot(
                    mb,
                    cur.base,
                    cur.idx,
                    cur.disp,
                    cur.sz,
                ) != 0xFF || cur.op == XO_XMM_LOAD && spill_slot(mb, cur.base, cur.idx, cur.disp, 8) != 0xFF;
                for k in 0..ntab {
                    if !tab[k].valid || tab[k].store_ix == 0xFFFFFFFFu32 {
                        continue;
                    }
                    if is_sp_ld && tab[k].is_spill {
                        if ranges_overlap(tab[k].disp, tab[k].sz, cur.disp, cur.sz) {
                            tab[k].store_ix = 0xFFFFFFFFu32;
                        }
                    } else if !is_sp_ld {
                        tab[k].store_ix = 0xFFFFFFFFu32;
                    }
                }
            }
            // Any LEA of RSP conservatively prevents killing prior stack stores.
            if cur.op == XO_LEA && cur.base == x::RSP {
                for k in 0..ntab {
                    tab[k].store_ix = 0xFFFFFFFFu32;
                }
            }
            // Handle stores: intra-block dead spill-store elim + alias invalidation + insert into table.
            if (cur.fl & XF_STORE) != 0 {
                let simple_st = (cur.op == XO_STORE || cur.op == XO_STORE_IMM || cur.op == XO_XMM_STORE) && cur.base < 16 && cur.idx == NO_REG && (cur.fl & (XF_RIP | XF_VOL | XF_RELOC | XF_IN_AT)) == 0;
                let sp_st = simple_st && (cur.op != XO_XMM_STORE && spill_slot(mb, cur.base, cur.idx, cur.disp, cur.sz) != 0xFF || cur.op == XO_XMM_STORE && spill_slot(
                    mb,
                    cur.base,
                    cur.idx,
                    cur.disp,
                    8,
                ) != 0xFF && spill_slot(mb, cur.base, cur.idx, cur.disp + 8, 8) != 0xFF);
                for k in 0..ntab {
                    if !tab[k].valid {
                        continue;
                    }
                    if sp_st {
                        if tab[k].is_spill && ranges_overlap(tab[k].disp, tab[k].sz, cur.disp, cur.sz) {
                            // Exact overwrite of an un-read prior spill store -> kill prior store!
                            if tab[k].store_ix != 0xFFFFFFFFu32 && tab[k].disp == cur.disp && tab[k].sz <= cur.sz {
                                let prev_ix = tab[k].store_ix as usize;
                                if (mb.insts[prev_ix].fl & (XF_PIN | XF_VOL | XF_RELOC | XF_IN_AT)) == 0 && (mb.iflag[prev_ix] & 2) == 0 {
                                    mb.insts.index_mut(prev_ix).fl |= XF_DEAD;
                                    mb.stats.dead_store += 1;
                                    changed = true;
                                }
                            }
                            tab[k].valid = false;
                        }
                    } else if simple_st && cur.base == x::RSP {
                        if tab[k].base == x::RSP && ranges_overlap(tab[k].disp, tab[k].sz, cur.disp, cur.sz) || !tab[k].is_spill {
                            tab[k].valid = false;
                        }
                    } else if simple_st {
                        // Simple store to non-RSP base: spill entries stay valid, all non-spill entries invalidate.
                        if !tab[k].is_spill {
                            tab[k].valid = false;
                        }
                    } else {
                        // Non-simple store (indexed, 32B/64B YMM/ZMM, rep stos, atomic): conservatively invalidate all entries.
                        tab[k].valid = false;
                    }
                }
                if simple_st {
                    let is_z = cur.op == XO_STORE_IMM && cur.imm == 0 || cur.op == XO_STORE && cur.src < 16 && (zero_m & 1u16 << cur.src as u16) != 0;
                    let ent = MemEnt {
                        valid: true,
                        is_spill: sp_st,
                        is_xmm: cur.op == XO_XMM_STORE,
                        is_zero: is_z,
                        base: cur.base,
                        sz: cur.sz,
                        disp: cur.disp,
                        reg: if cur.op == XO_STORE_IMM {
                            NO_REG
                        } else {
                            cur.src
                        },
                        store_ix: ast::pick(sp_st, i as u32, 0xFFFFFFFFu32),
                    };
                    mem_tab_insert(&mut tab, &mut ntab, ent);
                }
            } else if cur.op == XO_LOAD && (cur.sz == 4 || cur.sz == 8) && cur.base < 16 && cur.idx == NO_REG && cur.dst != cur.base && (cur.fl & (XF_RIP | XF_VOL | XF_RELOC | XF_IN_AT)) == 0 {
                let sp = spill_slot(mb, cur.base, cur.idx, cur.disp, cur.sz) != 0xFF;
                let ent = MemEnt {
                    valid: true,
                    is_spill: sp,
                    is_xmm: false,
                    is_zero: false,
                    base: cur.base,
                    sz: cur.sz,
                    disp: cur.disp,
                    reg: cur.dst,
                    store_ix: 0xFFFFFFFFu32,
                };
                mem_tab_insert(&mut tab, &mut ntab, ent);
            } else if cur.op == XO_XMM_LOAD && cur.sz == 16 && cur.base < 16 && cur.idx == NO_REG && (cur.fl & (XF_RIP | XF_VOL | XF_RELOC | XF_IN_AT)) == 0 {
                let sp = spill_slot(mb, cur.base, cur.idx, cur.disp, 8) != 0xFF && spill_slot(
                    mb,
                    cur.base,
                    cur.idx,
                    cur.disp + 8,
                    8,
                ) != 0xFF;
                let ent = MemEnt {
                    valid: true,
                    is_spill: sp,
                    is_xmm: true,
                    is_zero: false,
                    base: cur.base,
                    sz: 16,
                    disp: cur.disp,
                    reg: cur.dst,
                    store_ix: 0xFFFFFFFFu32,
                };
                mem_tab_insert(&mut tab, &mut ntab, ent);
            }
            // Update `zero_m` and `z32_m` for next instruction.
            if cur.op == XO_XOR_ZERO && cur.dst < 16 {
                zero_m |= 1u16 << cur.dst as u16;
                z32_m |= 1u16 << cur.dst as u16;
            } else if cur.op == XO_MOV_IMM && cur.dst < 16 && (cur.fl & XF_W32) != 0 {
                z32_m |= 1u16 << cur.dst as u16;
                if cur.imm == 0 {
                    zero_m |= 1u16 << cur.dst as u16;
                }
            } else if (cur.fl & XF_W32) != 0 && cur.dst < 16 && cur.wr == gbit(cur.dst) {
                z32_m |= 1u16 << cur.dst as u16;
            }
        }
    }

    // Cross-block dead spill-store elimination using CFG spill-slot liveness (`sp_out`).
    if mb.spill_hi > mb.spill_lo {
        compute_spill_liveness(mb);
        for b in 0..nb {
            let lo = mb.blo[b] as usize;
            let hi = mb.bhi[b] as usize;
            let mut splive = mb.sp_out[b];
            let mut i = hi;
            while i > lo {
                i -= 1;
                let m = mb.insts[i];
                if (m.fl & XF_DEAD) != 0 {
                    continue;
                }
                let pinned = (m.fl & (XF_PIN | XF_VOL | XF_RELOC | XF_IN_AT)) != 0 || (mb.iflag[i] & 2) != 0;
                if !pinned && (m.fl & XF_STORE) != 0 && (m.fl & XF_LOAD) == 0 {
                    if m.op == XO_STORE || m.op == XO_STORE_IMM {
                        let s = spill_slot(mb, m.base, m.idx, m.disp, m.sz);
                        if s != 0xFF {
                            let sb = 1u64 << s as u64;
                            if (splive & sb) == 0 {
                                mb.insts.index_mut(i).fl |= XF_DEAD;
                                mb.stats.dead_store += 1;
                                changed = true;
                                continue;
                            }
                            if m.sz == 8 {
                                splive &= ~sb;
                            }
                        }
                    } else if m.op == XO_XMM_STORE {
                        let s0 = spill_slot(mb, m.base, m.idx, m.disp, 8);
                        let s1 = spill_slot(mb, m.base, m.idx, m.disp + 8, 8);
                        if s0 != 0xFF && s1 != 0xFF {
                            let sb = 1u64 << s0 as u64 | 1u64 << s1 as u64;
                            if (splive & sb) == 0 {
                                mb.insts.index_mut(i).fl |= XF_DEAD;
                                mb.stats.dead_store += 1;
                                changed = true;
                                continue;
                            }
                            splive &= ~sb;
                        }
                    }
                }
                if (m.fl & XF_LOAD) != 0 {
                    if m.op == XO_LOAD || m.op == XO_ZEXT || m.op == XO_SEXT {
                        let s = spill_slot(mb, m.base, m.idx, m.disp, m.sz);
                        if s != 0xFF {
                            splive |= 1u64 << s as u64;
                        } else if m.base == x::RSP {
                            splive = ~0u64;
                        }
                    } else if m.op == XO_XMM_LOAD && m.base == x::RSP {
                        let s0 = spill_slot(mb, m.base, m.idx, m.disp, 8);
                        let s1 = spill_slot(mb, m.base, m.idx, m.disp + 8, 8);
                        if s0 != 0xFF && s1 != 0xFF {
                            splive |= 1u64 << s0 as u64 | 1u64 << s1 as u64;
                        } else {
                            splive = ~0u64;
                        }
                    } else {
                        splive = ~0u64;
                    }
                }
                if m.op == XO_LEA && m.base == x::RSP {
                    splive = ~0u64;
                }
            }
        }
    }
    return changed;
}

fn mem_tab_insert(tab: &mut [MemEnt; 32], ntab: &mut usize, ent: MemEnt) {
    for k in 0..*ntab {
        if !tab[k].valid {
            tab[k] = ent;
            return;
        }
    }
    if *ntab < 32 {
        tab[*ntab] = ent;
        *ntab += 1;
    } else {
        tab[0] = ent;
    }
}

// ---- Compaction & Byte-Offset Remap Emission ----

// Emit surviving/rewritten instructions into `mb.out_b`, fill `mb.remap[0..=old_n]`, and re-patch all
// intra-function `JMP8`/`JCC8` and already-landed `JMP32`/`JCC32` displacements.
fn compact_bytes(mb: &mut MirBuf, bs: []u8) bool {
    let n = bs.len();
    let ni = mb.insts.len();
    mb.out_b.truncate(0);
    mb.out_b.reserve(n);
    mb.new_off.truncate(0);
    mb.new_off.reserve(ni + 1);
    for i in 0..ni {
        mb.new_off.push(mb.out_b.len() as u32);
        let m = mb.insts[i];
        if (m.fl & XF_DEAD) != 0 {
            continue;
        }
        if (m.fl & XF_ALT) != 0 {
            for k in 0..m.alt_len as usize {
                mb.out_b.push(m.alt[k]);
            }
        } else {
            let a = m.off as usize;
            mb.out_b.extend_from_slice(bs[a..a + m.len as usize]);
        }
    }
    mb.new_off.push(mb.out_b.len() as u32);
    // Re-patch `JMP8`/`JCC8` and landed `JMP32`/`JCC32` displacements against `mb.new_off`.
    for i in 0..ni {
        let m = mb.insts[i];
        if (m.fl & XF_DEAD) != 0 {
            continue;
        }
        let op = m.op;
        if op == XO_JMP8 || op == XO_JCC8 {
            let tix = mb.br_tgt[i] as usize;
            let no = mb.new_off[i] as usize;
            let d = mb.new_off[tix] as i64 - (no as i64 + 2);
            if d < -128 || d > 127 {
                return false;
            }
            mb.out_b[no + 1] = (d as i8) as u8;
        } else if (op == XO_JMP32 || op == XO_JCC32) && (mb.iflag[i] & (4 | 8)) == 0 && mb.br_tgt[i] < 0xFFFFFFFCu32 {
            // Landed intra-body jump (`Code::land` or `fix` — note `fix` gets overwritten in `finish`, keeping it accurate too).
            let tix = mb.br_tgt[i] as usize;
            let no = mb.new_off[i] as usize;
            let disp_at = no + ast::pick(op == XO_JMP32, 1usize, 2usize);
            let d = (mb.new_off[tix] as i64 - (disp_at as i64 + 4)) as i32;
            wr32(&mut mb.out_b, disp_at, d);
        }
    }
    // Build byte-level `remap[0..=n]`.
    mb.remap.truncate(0);
    mb.remap.reserve(n + 1);
    for _ in 0..n + 1 {
        mb.remap.push(0);
    }
    for i in 0..ni {
        let m = mb.insts[i];
        let a = m.off as usize;
        let no = mb.new_off[i];
        if (m.fl & XF_DEAD) != 0 {
            for k in 0..m.len as usize {
                mb.remap[a + k] = no;
            }
        } else {
            let nl: u32 = ast::pick((m.fl & XF_ALT) != 0, m.alt_len, m.len);
            for k in 0..m.len as usize {
                let off_in = if k as u32 < nl {
                    k as u32
                } else {
                    nl
                };
                mb.remap[a + k] = no + off_in;
            }
        }
    }
    mb.remap[n] = mb.out_b.len() as u32;
    return true;
}

/// Run Passes 1-3 (`copy/zero/dead`, `flag_reuse`, `mem_opt`) on `bs`.
/// Returns `true` if `mb.out_b` and `mb.remap` contain a transformed byte stream to apply.
pub(package) fn optimize_peephole(
    mb: &mut MirBuf,
    bs: []u8,
    blk_at: []u32,
    jumps: []u32,
    fix: []u64,
    epi: []u32,
    tails: []u64,
    dead: []u32,
    rel_ats: []u32,
    in_ats: []u32,
    extra_leaders: []u32,
) bool {
    if !decode_all(mb, bs, blk_at, jumps, rel_ats, in_ats, extra_leaders) {
        return false;
    }
    if !wire_branches(mb, bs, blk_at, fix, epi, tails, dead) {
        return false;
    }
    build_cfg(mb);
    sanitize_spill_range(mb);
    compute_flag_liveness(mb);
    let mut any = false;
    if pass_copy_zero_dead(mb) {
        any = true;
    }
    if pass_flag_reuse(mb) {
        any = true;
    }
    if pass_mem_opt(mb) {
        any = true;
        // Re-run dead-write + copy cleanup after store-to-load forwarding exposes dead moves/loads.
        if pass_copy_zero_dead(mb) {
            any = true;
        }
    }
    if !any {
        return false;
    }
    return compact_bytes(mb, bs);
}

// ---- Pass 4: Post-RA CFG Passes (Branch Cleanup, Tail Merging, Block Layout, Latch Rotation) ----

const fn zone_of_ix(mb: &MirBuf, ix: usize) u8 {
    if mb.ra_off == 0xFFFFFFFFu32 {
        return 0;
    }
    if ix >= mb.insts.len() {
        return 1;
    }
    return (mb.insts[ix].off >= mb.ra_off) as u8;
}

const fn first_live_in(mb: &MirBuf, b: usize) usize {
    let lo = mb.blo[b] as usize;
    let hi = mb.bhi[b] as usize;
    for i in lo..hi {
        if (mb.insts[i].fl & XF_DEAD) == 0 {
            return i;
        }
    }
    return 0xFFFFFFFFusize;
}

const fn last_live_in(mb: &MirBuf, b: usize) usize {
    let lo = mb.blo[b] as usize;
    let mut i = mb.bhi[b] as usize;
    while i > lo {
        i -= 1;
        if (mb.insts[i].fl & XF_DEAD) == 0 {
            return i;
        }
    }
    return 0xFFFFFFFFusize;
}

const fn count_live_in(mb: &MirBuf, b: usize) usize {
    let lo = mb.blo[b] as usize;
    let hi = mb.bhi[b] as usize;
    let mut c: usize = 0;
    for i in lo..hi {
        if (mb.insts[i].fl & XF_DEAD) == 0 {
            c += 1;
        }
    }
    return c;
}

const fn next_live_after(mb: &MirBuf, from: usize) usize {
    let ni = mb.insts.len();
    for i in from..ni {
        if (mb.insts[i].fl & XF_DEAD) == 0 {
            return i;
        }
    }
    return ni;
}

const fn inst_is_nofall(mb: &MirBuf, ix: usize) bool {
    let m = mb.insts[ix];
    if m.op == XO_JMP32 || m.op == XO_JMP8 || m.op == XO_RET {
        return true;
    }
    if (m.fl & XF_BRANCH) != 0 && m.op != XO_JCC32 && m.op != XO_JCC8 {
        return true;
    }
    if (mb.iflag[ix] & 128) != 0 {
        return true;
    }
    return false;
}

const fn inst_raw_len(m: MInst) usize {
    return if (m.fl & XF_ALT) != 0 {
        m.alt_len as usize
    } else {
        m.len as usize
    };
}

const fn inst_raw_byte(m: MInst, bs: []u8, k: usize) u8 {
    return if (m.fl & XF_ALT) != 0 {
        m.alt[k]
    } else {
        bs[m.off as usize + k]
    };
}

const fn inst_bytes_eq(mb: &MirBuf, bs: []u8, i1: usize, i2: usize) bool {
    let m1 = mb.insts[i1];
    let m2 = mb.insts[i2];
    let l1 = inst_raw_len(m1);
    if l1 != inst_raw_len(m2) {
        return false;
    }
    for k in 0..l1 {
        if inst_raw_byte(m1, bs, k) != inst_raw_byte(m2, bs, k) {
            return false;
        }
    }
    return true;
}

// Pass 4a: Branch cleanup — jump-to-jump threading, `jcc T1; jmp T2; T1:` inversion, fallthrough drop,
// and unreachable block elimination.
fn pass_cleanup_branches(mb: &mut MirBuf) bool {
    let ni = mb.insts.len();
    let nb = mb.blo.len();
    if nb < 2 || ni == 0 {
        return false;
    }
    let sw = mb.ra_off != 0xFFFFFFFFu32;
    let mut changed = false;

    // 1. Jump-to-jump threading through single-`JMP32` trampoline blocks in the same shrink zone.
    for i in 0..ni {
        let m = mb.insts[i];
        if (m.fl & XF_DEAD) != 0 || m.op != XO_JMP32 && m.op != XO_JCC32 {
            continue;
        }
        if (m.fl & (XF_PIN | XF_RELOC | XF_IN_AT)) != 0 || (mb.iflag[i] & (2 | 16 | 64)) != 0 {
            continue;
        }
        if mb.br_kind[i] != 1 && mb.br_kind[i] != 2 {
            continue;
        }
        let z0 = zone_of_ix(mb, i);
        let mut cur = mb.br_tgt[i];
        let mut cur_kind = mb.br_kind[i];
        let mut cur_aux = mb.br_aux[i];
        let mut hopped = false;
        for _ in 0..8 {
            if cur as usize >= ni {
                break;
            }
            let tb = mb.iblk[cur as usize] as usize;
            if count_live_in(mb, tb) != 1 {
                break;
            }
            let tix = first_live_in(mb, tb);
            if tix != cur as usize || tix == i {
                break;
            }
            let tm = mb.insts[tix];
            if tm.op != XO_JMP32 || (tm.fl & (XF_PIN | XF_RELOC | XF_IN_AT)) != 0 || (mb.iflag[tix] & (2 | 16 | 64)) != 0 {
                break;
            }
            if zone_of_ix(mb, tix) != z0 {
                break;
            }
            let tk = mb.br_kind[tix];
            let nt = mb.br_tgt[tix];
            if tk == 4 && m.op == XO_JCC32 {
                break;
            }
            if tk == 3 && (sw || m.op == XO_JCC32) {
                break;
            }
            if tk == 1 || tk == 2 {
                if nt as usize <= ni && zone_of_ix(mb, nt as usize) != z0 {
                    break;
                }
                if nt == cur || nt == i as u32 {
                    break;
                }
                cur = nt;
                if tk == 2 {
                    cur_kind = 2;
                    cur_aux = mb.br_aux[tix];
                } else {
                    cur_kind = 1;
                    cur_aux = 0xFFFFFFFFu32;
                }
                hopped = true;
            } else if tk == 3 || tk == 4 {
                cur = nt;
                cur_kind = tk;
                cur_aux = mb.br_aux[tix];
                hopped = true;
                break;
            } else {
                break;
            }
        }
        if hopped && cur != mb.br_tgt[i] {
            mb.br_tgt[i] = cur;
            mb.br_kind[i] = cur_kind;
            mb.br_aux[i] = cur_aux;
            if cur_kind == 3 {
                mb.iflag[i] |= 4;
            } else if cur_kind == 4 {
                mb.iflag[i] |= 8;
            }
            mb.stats.br_clean += 1;
            changed = true;
        }
    }

    // Compute block predecessor counts for safe branch inversion.
    let mut pred_cnt = replace(&mut mb.p4_u32_0, Vector::<u32>::new());
    pred_cnt.truncate(0);
    pred_cnt.resize_default(nb);
    if nb > 0 {
        pred_cnt[0] = 1;
    }
    for b in 0..nb {
        let last = last_live_in(mb, b);
        if last == 0xFFFFFFFFusize {
            if b + 1 < nb {
                pred_cnt[b + 1] += 1;
            }
            continue;
        }
        if !inst_is_nofall(mb, last) && b + 1 < nb {
            pred_cnt[b + 1] += 1;
        }
        let op = mb.insts[last].op;
        if op == XO_JMP32 || op == XO_JCC32 || op == XO_JMP8 || op == XO_JCC8 {
            let t = mb.br_tgt[last] as usize;
            if t < ni {
                pred_cnt[mb.iblk[t] as usize] += 1;
            }
        }
    }

    // 2. Branch inversion: `jcc32 T1; jmp32 T2; T1:` -> `j!cc32 T2`.
    for b in 0..nb {
        let last = last_live_in(mb, b);
        if last == 0xFFFFFFFFusize {
            continue;
        }
        let m = mb.insts[last];
        if m.op != XO_JCC32 || (m.fl & (XF_PIN | XF_RELOC | XF_IN_AT)) != 0 || (mb.iflag[last] & (2 | 4 | 8 | 16 | 64)) != 0 {
            continue;
        }
        if mb.br_kind[last] != 1 && mb.br_kind[last] != 2 {
            continue;
        }
        if b + 1 >= nb {
            continue;
        }
        let b1 = b + 1;
        if pred_cnt[b1] != 1 || count_live_in(mb, b1) != 1 {
            continue;
        }
        let jix = first_live_in(mb, b1);
        if jix == 0xFFFFFFFFusize {
            continue;
        }
        if sw && mb.insts[jix].off == mb.ra_off {
            continue;
        }
        let jm = mb.insts[jix];
        if jm.op != XO_JMP32 || (jm.fl & (XF_PIN | XF_RELOC | XF_IN_AT)) != 0 || (mb.iflag[jix] & (2 | 4 | 8 | 16 | 64)) != 0 {
            continue;
        }
        if mb.br_kind[jix] != 1 && mb.br_kind[jix] != 2 {
            continue;
        }
        if zone_of_ix(mb, last) != zone_of_ix(mb, jix) {
            continue;
        }
        let after_b1 = next_live_after(mb, jix + 1);
        if mb.br_tgt[last] as usize != after_b1 {
            continue;
        }
        if zone_of_ix(mb, last) != zone_of_ix(mb, after_b1) {
            continue;
        }
        if mb.br_tgt[jix] as usize == jix {
            continue;
        }
        let cc2 = m.sub ^ 1;
        let mi = mb.insts.index_mut(last);
        mi.sub = cc2;
        mi.alt_len = 6;
        mi.alt[0] = 0x0F;
        mi.alt[1] = 0x80 | cc2;
        mi.alt[2] = 0;
        mi.alt[3] = 0;
        mi.alt[4] = 0;
        mi.alt[5] = 0;
        mi.fl |= XF_ALT;
        mb.br_tgt[last] = mb.br_tgt[jix];
        mb.br_kind[last] = mb.br_kind[jix];
        mb.br_aux[last] = mb.br_aux[jix];
        mb.insts.index_mut(jix).fl |= XF_DEAD;
        mb.stats.br_clean += 1;
        changed = true;
    }

    // 3. Fallthrough `JMP32` drop.
    for b in 0..nb {
        let last = last_live_in(mb, b);
        if last == 0xFFFFFFFFusize {
            continue;
        }
        let m = mb.insts[last];
        if m.op != XO_JMP32 || (m.fl & (XF_PIN | XF_RELOC | XF_IN_AT)) != 0 || (mb.iflag[last] & (2 | 4 | 8 | 16 | 64)) != 0 {
            continue;
        }
        if mb.br_kind[last] != 1 && mb.br_kind[last] != 2 {
            continue;
        }
        let nxt = next_live_after(mb, last + 1);
        if mb.br_tgt[last] as usize == nxt && zone_of_ix(mb, last) == zone_of_ix(mb, nxt) {
            mb.insts.index_mut(last).fl |= XF_DEAD;
            mb.stats.br_clean += 1;
            changed = true;
        }
    }

    // 4. Unreachable block elimination (preserving block 0, `ra_off`, reloc/`in_at`/`dead`/short-span blocks).
    mb.p4_u32_0 = pred_cnt;
    let mut reach = replace(&mut mb.p4_bool_0, Vector::<bool>::new());
    reach.truncate(0);
    reach.resize_default(nb);
    let mut work = replace(&mut mb.p4_u32_1, Vector::<u32>::new());
    work.truncate(0);
    reach[0] = true;
    work.push(0);
    for b in 1..nb {
        let lo = mb.blo[b] as usize;
        let hi = mb.bhi[b] as usize;
        let mut keep = false;
        for i in lo..hi {
            let m = mb.insts[i];
            if (m.fl & XF_DEAD) != 0 {
                continue;
            }
            if (m.fl & (XF_RELOC | XF_IN_AT)) != 0 || (mb.iflag[i] & (2 | 16 | 64)) != 0 || sw && m.off == mb.ra_off {
                keep = true;
                break;
            }
        }
        if keep && !reach[b] {
            reach[b] = true;
            work.push(b as u32);
        }
    }
    let mut wi: usize = 0;
    while wi < work.len() {
        let b = work[wi] as usize;
        wi += 1;
        let last = last_live_in(mb, b);
        if last == 0xFFFFFFFFusize {
            if b + 1 < nb && !reach[b + 1] {
                reach[b + 1] = true;
                work.push(b as u32 + 1);
            }
            continue;
        }
        if !inst_is_nofall(mb, last) && b + 1 < nb && !reach[b + 1] {
            reach[b + 1] = true;
            work.push(b as u32 + 1);
        }
        let op = mb.insts[last].op;
        if op == XO_JMP32 || op == XO_JCC32 || op == XO_JMP8 || op == XO_JCC8 {
            let t = mb.br_tgt[last] as usize;
            if t < ni {
                let tb = mb.iblk[t] as usize;
                if !reach[tb] {
                    reach[tb] = true;
                    work.push(tb as u32);
                }
            }
        }
    }
    for b in 1..nb {
        if reach[b] {
            continue;
        }
        let lo = mb.blo[b] as usize;
        let hi = mb.bhi[b] as usize;
        for i in lo..hi {
            if (mb.insts[i].fl & XF_DEAD) == 0 {
                mb.insts.index_mut(i).fl |= XF_DEAD;
                mb.stats.br_clean += 1;
                changed = true;
            }
        }
    }
    mb.p4_bool_0 = reach;
    mb.p4_u32_1 = work;
    return changed;
}

// Pass 4d: Within-function tail merging — deduplicate identical position-independent suffixes (>= 7 bytes)
// across blocks in the same shrink zone ending in `ret`, `epi`, identical `tail`, or identical `jmp32`.
fn pass_merge_tails(mb: &mut MirBuf, bs: []u8) bool {
    let nb = mb.blo.len();
    let ni = mb.insts.len();
    if nb < 2 || ni < 4 || nb >= 0x100000usize {
        return false;
    }
    let sw = mb.ra_off != 0xFFFFFFFFu32;
    let mut tkeys = replace(&mut mb.p4_u64_0, Vector::<u64>::new());
    tkeys.truncate(0);
    tkeys.resize_default(nb);
    let mut b_last = replace(&mut mb.p4_u32_0, Vector::<u32>::new());
    b_last.truncate(0);
    b_last.reserve(nb);
    let mut order = replace(&mut mb.p4_u64_1, Vector::<u64>::new());
    order.truncate(0);
    for b in 0..nb {
        let last = last_live_in(mb, b);
        b_last.push(last as u32);
        if last == 0xFFFFFFFFusize {
            continue;
        }
        let m = mb.insts[last];
        if (m.fl & (XF_RELOC | XF_IN_AT | XF_RIP | XF_VOL)) != 0 || (mb.iflag[last] & (2 | 16 | 64)) != 0 {
            continue;
        }
        let z = zone_of_ix(mb, last) as u64;
        let mut tk: u64 = 0;
        if m.op == XO_RET {
            tk = z << 56 | 1u64;
        } else if m.op == XO_JMP32 && mb.br_kind[last] == 3 {
            tk = z << 56 | 2u64;
        } else if m.op == XO_JMP32 && mb.br_kind[last] == 4 {
            tk = z << 56 | 3u64 | mb.br_aux[last] as u64 << 4;
        } else if m.op == XO_JMP32 && (mb.br_kind[last] == 1 || mb.br_kind[last] == 2) && mb.br_tgt[last] as usize < ni && zone_of_ix(
            mb,
            mb.br_tgt[last] as usize,
        ) as u64 == z {
            tk = z << 56 | 4u64 | mb.br_tgt[last] as u64 << 4;
        }
        if tk != 0 {
            tkeys[b] = tk;
            // Pack `(zone:1 | kind:3 | payload_lo40:40 | b:20)` for O(nb log nb) grouping in ascending block order.
            let h = z << 63 | (tk & 7u64) << 60 | (tk >> 4 & 0xFFFFFFFFFFu64) << 20 | b as u64;
            order.push(h);
        }
    }
    if order.len() < 2 {
        mb.p4_u64_0 = tkeys;
        mb.p4_u32_0 = b_last;
        mb.p4_u64_1 = order;
        return false;
    }
    order.sort();
    let mut merged_blk = replace(&mut mb.p4_bool_0, Vector::<bool>::new());
    merged_blk.truncate(0);
    merged_blk.resize_default(nb);
    let mut changed = false;
    let no = order.len();
    let mut g0: usize = 0;
    while g0 < no {
        let gk = order[g0] >> 20;
        let mut g1 = g0 + 1;
        while g1 < no && order[g1] >> 20 == gk {
            g1 += 1;
        }
        let mut ci = g0;
        let mut canons: usize = 0;
        while ci < g1 && canons < 16 {
            let b1 = (order[ci] & 0xFFFFFu64) as usize;
            ci += 1;
            if merged_blk[b1] {
                continue;
            }
            let k1 = tkeys[b1];
            let l1 = b_last[b1] as usize;
            if l1 == 0xFFFFFFFFusize || (mb.insts[l1].fl & XF_DEAD) != 0 {
                continue;
            }
            canons += 1;
            let lo1 = mb.blo[b1] as usize;
            let mut cj = ci;
            while cj < g1 {
                let b2 = (order[cj] & 0xFFFFFu64) as usize;
                cj += 1;
                if tkeys[b2] != k1 || merged_blk[b2] {
                    continue;
                }
                let l2 = b_last[b2] as usize;
                if l2 == 0xFFFFFFFFusize || (mb.insts[l2].fl & XF_DEAD) != 0 {
                    continue;
                }
                let lo2 = mb.blo[b2] as usize;
                // Walk backward matching live instructions (starting from `l1`/`l2`).
                let mut p1 = l1;
                let mut p2 = l2;
                let mut match_bytes: usize = 0;
                let mut match_cnt: usize = 0;
                let mut c_start = l1;
                let mut d_start = l2;
                for _ in 0..64 {
                    let m1 = mb.insts[p1];
                    let m2 = mb.insts[p2];
                    // Never include `ra_off`, relocs, `in_at`, RIP-relative, volatile, short-spans, or non-terminal branches.
                    let is_term = match_cnt == 0;
                    if sw && (m1.off == mb.ra_off || m2.off == mb.ra_off) {
                        break;
                    }
                    if (m1.fl & (XF_RELOC | XF_IN_AT | XF_RIP | XF_VOL)) != 0 || (m2.fl & (XF_RELOC | XF_IN_AT | XF_RIP | XF_VOL)) != 0 {
                        break;
                    }
                    if (mb.iflag[p1] & (2 | 16 | 64)) != 0 || (mb.iflag[p2] & (2 | 16 | 64)) != 0 {
                        break;
                    }
                    if !is_term && ((m1.fl & (XF_BRANCH | XF_CALL | XF_PIN)) != 0 || (m2.fl & (XF_BRANCH | XF_CALL | XF_PIN)) != 0) {
                        break;
                    }
                    if is_term {
                        if m1.op != m2.op || mb.br_kind[p1] != mb.br_kind[p2] || mb.br_tgt[p1] != mb.br_tgt[p2] || mb.br_aux[p1] != mb.br_aux[p2] {
                            break;
                        }
                    } else if !inst_bytes_eq(mb, bs, p1, p2) {
                        break;
                    }
                    match_bytes += inst_raw_len(m2);
                    match_cnt += 1;
                    c_start = p1;
                    d_start = p2;
                    if p1 == lo1 || p2 == lo2 {
                        break;
                    }
                    // Step backward to previous live instruction in each block.
                    let mut np1 = p1;
                    while np1 > lo1 {
                        np1 -= 1;
                        if (mb.insts[np1].fl & XF_DEAD) == 0 {
                            break;
                        }
                    }
                    let mut np2 = p2;
                    while np2 > lo2 {
                        np2 -= 1;
                        if (mb.insts[np2].fl & XF_DEAD) == 0 {
                            break;
                        }
                    }
                    if (mb.insts[np1].fl & XF_DEAD) != 0 || (mb.insts[np2].fl & XF_DEAD) != 0 || np1 == p1 || np2 == p2 {
                        break;
                    }
                    p1 = np1;
                    p2 = np2;
                }
                // Require >= 7 bytes matched (strictly beats 5-byte `E9 rel32`) and >= 2 instructions (avoid jumping to a lone jump).
                if match_cnt >= 2 && match_bytes >= 7 && c_start != d_start && zone_of_ix(mb, c_start) == zone_of_ix(
                    mb,
                    d_start,
                ) {
                    let dmi = mb.insts.index_mut(d_start);
                    dmi.op = XO_JMP32;
                    dmi.fl = XF_BRANCH | XF_ALT;
                    dmi.alt_len = 5;
                    dmi.alt[0] = 0xE9;
                    dmi.alt[1] = 0;
                    dmi.alt[2] = 0;
                    dmi.alt[3] = 0;
                    dmi.alt[4] = 0;
                    mb.br_tgt[d_start] = c_start as u32;
                    mb.br_kind[d_start] = 1;
                    mb.br_aux[d_start] = 0xFFFFFFFFu32;
                    mb.iflag[d_start] = mb.iflag[d_start] & ~(4u8 | 8u8) | 32u8;
                    mb.iflag[c_start] |= 1;
                    for k in d_start + 1..l2 + 1 {
                        mb.insts.index_mut(k).fl |= XF_DEAD;
                    }
                    merged_blk[b2] = true;
                    mb.stats.tail_merge += 1;
                    changed = true;
                }
            }
        }
        g0 = g1;
    }
    mb.p4_u64_0 = tkeys;
    mb.p4_u32_0 = b_last;
    mb.p4_u64_1 = order;
    mb.p4_bool_0 = merged_blk;
    return changed;
}

// Pass 4c: Zone-preserving cold-trap sinking post-RA block layout.
// Sinks genuine cold noreturn/panic/trap blocks (`iflag & 128`) out of hot fallthroughs without undoing
// `place.spc`'s Ext-TSP ordering on normal returns or tail calls.
fn plan_block_order(mb: &mut MirBuf, blk_order: &mut Vector<u32>) bool {
    let nb = mb.blo.len();
    let ni = mb.insts.len();
    blk_order.truncate(0);
    for b in 0..nb {
        blk_order.push(b as u32);
    }
    if nb < 3 || ni < 4 {
        return false;
    }
    let mut any_noret = false;
    for i in 0..ni {
        if (mb.insts[i].fl & XF_DEAD) == 0 && (mb.iflag[i] & 128) != 0 {
            any_noret = true;
            break;
        }
    }
    if !any_noret {
        return false;
    }
    let sw = mb.ra_off != 0xFFFFFFFFu32;
    compute_flag_liveness(mb);

    // Mark block boundaries that must stay glued (`JMP8`/`JCC8` micro-span straddling boundary or live EFLAGS).
    let mut glue = Vector::<bool>::new();
    glue.resize_default(nb);
    for i in 0..ni {
        let m = mb.insts[i];
        if (m.fl & XF_DEAD) != 0 {
            continue;
        }
        if m.op == XO_JMP8 || m.op == XO_JCC8 {
            let t = mb.br_tgt[i] as usize;
            let b_lo = mb.iblk[ast::pick(t < i, t, i)] as usize;
            let b_hi = mb.iblk[ast::pick(t < i, i, t.min(ni - 1))] as usize;
            for b in b_lo..b_hi {
                glue[b] = true;
            }
        }
    }
    for b in 0..nb - 1 {
        let fl_cur = first_live_in(mb, b);
        let fl_next = first_live_in(mb, b + 1);
        let z_cur = zone_of_ix(mb, mb.blo[b] as usize);
        let z_next = zone_of_ix(mb, mb.blo[b + 1] as usize);
        let cross_z = sw && z_cur != z_next;
        if cross_z {
            let lx = last_live_in(mb, b);
            if lx != 0xFFFFFFFFusize && !inst_is_nofall(mb, lx) {
                // Warm block falls through directly across `ra_off`: keep original layout.
                return false;
            }
            glue[b] = false;
        } else if mb.f_out[b] || fl_cur == 0xFFFFFFFFusize || fl_next == 0xFFFFFFFFusize {
            glue[b] = true;
        }
    }

    // Build atomic units `[u_lo[u]..u_hi[u])` over block indices.
    let mut u_lo = Vector::<u32>::new();
    let mut u_hi = Vector::<u32>::new();
    let mut b: usize = 0;
    while b < nb {
        u_lo.push(b as u32);
        while b + 1 < nb && glue[b] {
            b += 1;
        }
        b += 1;
        u_hi.push(b as u32);
    }
    let nu = u_lo.len();
    if nu < 3 {
        return false;
    }

    // Classify each unit: zone and whether it is a sinkable cold noreturn/trap unit.
    // Preserves `place.spc`'s Ext-TSP order for all non-cold units and only sinks cold traps when
    // doing so does not introduce an extra unconditional `E9` jump.
    let mut u_zone = Vector::<u8>::new();
    let mut u_cold = Vector::<bool>::new();
    let mut u_last = replace(&mut mb.p4_u32_0, Vector::<u32>::new());
    u_zone.resize_default(nu);
    u_cold.resize_default(nu);
    u_last.truncate(0);
    u_last.reserve(nu);
    let mut max_z: u8 = 0;
    for u in 0..nu {
        let b0 = u_lo[u] as usize;
        let b1 = u_hi[u] as usize - 1;
        let mut z: u8 = if sw && mb.insts[mb.blo[b0] as usize].off >= mb.ra_off {
            1u8
        } else {
            0u8
        };
        let mut has_noret = false;
        for bk in b0..b1 + 1 {
            let lo = mb.blo[bk] as usize;
            let hi = mb.bhi[bk] as usize;
            for i in lo..hi {
                if (mb.insts[i].fl & XF_DEAD) != 0 {
                    continue;
                }
                if sw && mb.insts[i].off >= mb.ra_off {
                    z = 1;
                }
                if (mb.iflag[i] & 128) != 0 {
                    has_noret = true;
                }
            }
        }
        u_zone[u] = z;
        if z > max_z {
            max_z = z;
        }
        let mut last = 0xFFFFFFFFusize;
        let mut bk = b1 + 1;
        while bk > b0 {
            bk -= 1;
            let lx = last_live_in(mb, bk);
            if lx != 0xFFFFFFFFusize {
                last = lx;
                break;
            }
        }
        u_last.push(last as u32);
        u_cold[u] = has_noret;
    }
    // Pin zone entry units and units whose predecessor falls through without an invertible `JCC32` to `u + 1`.
    for z in 0..max_z + 1 {
        for u in 0..nu {
            if u_zone[u] == z {
                u_cold[u] = false;
                break;
            }
        }
    }
    for u in 1..nu {
        if !u_cold[u] || u_zone[u - 1] != u_zone[u] {
            continue;
        }
        let pl = u_last[u - 1] as usize;
        if pl == 0xFFFFFFFFusize || inst_is_nofall(mb, pl) {
            continue;
        }
        // Allow sinking when `u - 1` ends in a `JCC32` targeting the next hot unit `u + 1` (inverted cleanly).
        let pm = mb.insts[pl];
        let mut can_inv = false;
        if pm.op == XO_JCC32 && (pm.fl & (XF_PIN | XF_RELOC | XF_IN_AT)) == 0 && (mb.iflag[pl] & (2 | 4 | 8 | 16 | 64)) == 0 && (mb.br_kind[pl] == 1 || mb.br_kind[pl] == 2) && u + 1 < nu && u_zone[u + 1] == u_zone[u] && !u_cold[u + 1] {
            let nxt_ix = first_live_in(mb, u_lo[u + 1] as usize);
            if nxt_ix != 0xFFFFFFFFusize && mb.br_tgt[pl] as usize == nxt_ix {
                can_inv = true;
            }
        }
        if !can_inv {
            u_cold[u] = false;
        }
    }
    mb.p4_u32_0 = u_last;

    // Stable-partition each zone: non-cold units in exact `place.spc` Ext-TSP order, then cold traps.
    let mut u_order = replace(&mut mb.p4_u32_1, Vector::<u32>::new());
    u_order.truncate(0);
    u_order.reserve(nu);
    for z in 0..max_z + 1 {
        for u in 0..nu {
            if u_zone[u] == z && !u_cold[u] {
                u_order.push(u as u32);
            }
        }
        for u in 0..nu {
            if u_zone[u] == z && u_cold[u] {
                u_order.push(u as u32);
            }
        }
    }
    if u_order.len() != nu {
        mb.p4_u32_1 = u_order;
        return false;
    }
    let mut diff = false;
    for k in 0..nu {
        if u_order[k] != k as u32 {
            diff = true;
            break;
        }
    }
    if !diff {
        mb.p4_u32_1 = u_order;
        return false;
    }
    blk_order.truncate(0);
    for k in 0..nu {
        let u = u_order[k] as usize;
        for bk in u_lo[u]..u_hi[u] {
            blk_order.push(bk);
        }
    }
    mb.p4_u32_1 = u_order;
    mb.stats.blk_reorder += 1;
    return true;
}

// Pass 4b: Latch rotation — duplicate a small top-tested loop header `[hlo..hhi-1)` + inverted `j!cc32 h_body`
// onto an unconditional back-edge latch `jmp32 header`, turning a 2-branch loop into a 1-branch loop.
fn plan_latch_rotation(mb: &mut MirBuf, blk_order: []u32, rot_hdr: &mut Vector<u32>) bool {
    let nb = mb.blo.len();
    let ni = mb.insts.len();
    let sw = mb.ra_off != 0xFFFFFFFFu32;
    rot_hdr.truncate(0);
    rot_hdr.reserve(nb);
    for _ in 0..nb {
        rot_hdr.push(0xFFFFFFFFu32);
    }
    if nb < 2 || ni < 4 || blk_order.len() != nb {
        return false;
    }
    let mut pos_of = replace(&mut mb.p4_u32_0, Vector::<u32>::new());
    pos_of.truncate(0);
    pos_of.resize_default(nb);
    for p in 0..nb {
        pos_of[blk_order[p] as usize] = p as u32;
    }
    let mut any = false;
    for lpos in 0..nb {
        let lb = blk_order[lpos] as usize;
        let jix = last_live_in(mb, lb);
        if jix == 0xFFFFFFFFusize {
            continue;
        }
        let jm = mb.insts[jix];
        if jm.op != XO_JMP32 || (jm.fl & (XF_PIN | XF_RELOC | XF_IN_AT)) != 0 || (mb.iflag[jix] & (2 | 4 | 8 | 16 | 64)) != 0 {
            continue;
        }
        if mb.br_kind[jix] != 1 && mb.br_kind[jix] != 2 {
            continue;
        }
        let tgt = mb.br_tgt[jix] as usize;
        if tgt >= ni {
            continue;
        }
        let hb = mb.iblk[tgt] as usize;
        if hb == lb || first_live_in(mb, hb) != tgt {
            continue;
        }
        let hpos = pos_of[hb] as usize;
        // Must be a backward jump (`hpos < lpos`) in the same shrink zone, and `hb` must fall through to `hb + 1`.
        if hpos >= lpos || hpos + 1 >= nb || blk_order[hpos + 1] as usize != hb + 1 {
            continue;
        }
        if zone_of_ix(mb, jix) != zone_of_ix(mb, tgt) {
            continue;
        }
        let hbr = last_live_in(mb, hb);
        if hbr == 0xFFFFFFFFusize || hbr == tgt {
            continue;
        }
        let hm = mb.insts[hbr];
        if hm.op != XO_JCC32 || (hm.fl & (XF_PIN | XF_RELOC | XF_IN_AT)) != 0 || (mb.iflag[hbr] & (2 | 4 | 8 | 16 | 64)) != 0 {
            continue;
        }
        if mb.br_kind[hbr] != 1 && mb.br_kind[hbr] != 2 {
            continue;
        }
        let exit_ix = mb.br_tgt[hbr] as usize;
        if exit_ix > ni || zone_of_ix(mb, exit_ix) != zone_of_ix(mb, tgt) {
            continue;
        }
        if exit_ix < ni && mb.iblk[exit_ix] as usize == hb {
            continue;
        }
        let h_body_ix = first_live_in(mb, hb + 1);
        if h_body_ix == 0xFFFFFFFFusize || zone_of_ix(mb, h_body_ix) != zone_of_ix(mb, tgt) {
            continue;
        }
        // Check header body `[blo[hb]..hbr)` is small, pure position-independent, and has no internal leaders.
        let hlo = mb.blo[hb] as usize;
        let mut hcnt: usize = 0;
        let mut hbytes: usize = 0;
        let mut ok = true;
        for k in hlo..hbr {
            let m = mb.insts[k];
            if (m.fl & XF_DEAD) != 0 {
                continue;
            }
            if k != tgt && (mb.iflag[k] & 1) != 0 {
                ok = false;
                break;
            }
            if sw && m.off == mb.ra_off {
                ok = false;
                break;
            }
            if (m.fl & (XF_BRANCH | XF_CALL | XF_RELOC | XF_IN_AT | XF_RIP | XF_VOL | XF_PIN)) != 0 || (mb.iflag[k] & (2 | 16 | 64)) != 0 {
                ok = false;
                break;
            }
            hcnt += 1;
            hbytes += inst_raw_len(m);
        }
        if !ok || hcnt == 0 || hcnt > 3 || hbytes > 12 {
            continue;
        }
        let next_is_exit = lpos + 1 < nb && exit_ix < ni && first_live_in(mb, blk_order[lpos + 1] as usize) == exit_ix || lpos + 1 == nb && exit_ix == ni;
        if !next_is_exit {
            continue;
        }
        rot_hdr[lb] = hb as u32;
        mb.stats.latch_rot += 1;
        any = true;
    }
    mb.p4_u32_0 = pos_of;
    return any;
}

// Tracked emitted 32-bit jump awaiting displacement patching in `emit_cfg_layout`.
struct EmitBr {
    disp_off: u32,
    tgt_ix: u32, // instruction index `0..=ni` (or `0xFFFFFFFE`/`0xFFFFFFFD`)
    kind: u8, // 1=landed, 2=fix, 3=epi, 4=tail
    aux: u32,
    is_dead: bool,
}

// Unified Pass 4 emitter: materializes `blk_order` + `rot_hdr` into `mb.out_b`, `mb.remap`, and `mb.out_*`.
fn emit_cfg_layout(mb: &mut MirBuf, bs: []u8, blk_order: []u32, rot_hdr: []u32, old_stop: u32) bool {
    let n = bs.len();
    let ni = mb.insts.len();
    let nb = mb.blo.len();
    let sw = mb.ra_off != 0xFFFFFFFFu32;

    mb.out_b.truncate(0);
    mb.out_b.reserve(n + 64);
    mb.new_off.truncate(0);
    mb.new_off.reserve(ni + 1);
    for _ in 0..ni + 1 {
        mb.new_off.push(0xFFFFFFFFu32);
    }
    mb.out_jumps.truncate(0);
    mb.out_fix.truncate(0);
    mb.out_epi.truncate(0);
    mb.out_tails.truncate(0);
    mb.out_dead.truncate(0);
    let mut ebrs = Vector::<EmitBr>::new();
    let mut short_ix = Vector::<u32>::new();
    let mut last_emitted_ix: usize = 0xFFFFFFFFusize;

    for pos in 0..blk_order.len() {
        let b = blk_order[pos] as usize;
        let lo = mb.blo[b] as usize;
        let hi = mb.bhi[b] as usize;
        let b_start = mb.out_b.len() as u32;
        let last = last_live_in(mb, b);
        let next_blk = if pos + 1 < blk_order.len() {
            blk_order[pos + 1] as usize
        } else {
            0xFFFFFFFFusize
        };
        let next_ix = if next_blk != 0xFFFFFFFFusize {
            let fl = first_live_in(mb, next_blk);
            if fl != 0xFFFFFFFFusize {
                fl
            } else {
                mb.blo[next_blk] as usize
            }
        } else {
            ni
        };
        let orig_fall_ix = if b + 1 < nb {
            let fl = first_live_in(mb, b + 1);
            if fl != 0xFFFFFFFFusize {
                fl
            } else {
                mb.blo[b + 1] as usize
            }
        } else {
            ni
        };
        let rh = rot_hdr[b];
        let mut inverted_jcc = false;

        for i in lo..hi {
            mb.new_off[i] = mb.out_b.len() as u32;
            let m = mb.insts[i];
            if (m.fl & XF_DEAD) != 0 {
                continue;
            }
            // Latch rotation replaces `b`'s trailing `JMP32 header` with header body + `J!CC32 h_body` (+ optional `JMP32 exit`).
            if i == last && rh != 0xFFFFFFFFu32 {
                let hb = rh as usize;
                let hlo = mb.blo[hb] as usize;
                let hbr = last_live_in(mb, hb);
                for k in hlo..hbr {
                    let hm = mb.insts[k];
                    if (hm.fl & XF_DEAD) != 0 {
                        continue;
                    }
                    let l = inst_raw_len(hm);
                    for q in 0..l {
                        mb.out_b.push(inst_raw_byte(hm, bs, q));
                    }
                }
                let h_body_ix = first_live_in(mb, hb + 1) as u32;
                let cc2 = mb.insts[hbr].sub ^ 1;
                mb.out_b.push(0x0F);
                mb.out_b.push(0x80 | cc2);
                let d1 = mb.out_b.len() as u32;
                for _ in 0..4 {
                    mb.out_b.push(0);
                }
                ebrs.push(EmitBr { disp_off: d1, tgt_ix: h_body_ix, kind: 1, aux: 0xFFFFFFFFu32, is_dead: false });
                let exit_ix = mb.br_tgt[hbr];
                if exit_ix as usize != next_ix {
                    mb.out_b.push(0xE9);
                    let d2 = mb.out_b.len() as u32;
                    for _ in 0..4 {
                        mb.out_b.push(0);
                    }
                    let ek = if exit_ix as usize == ni && mb.br_kind[hbr] == 2 {
                        2u8
                    } else {
                        1u8
                    };
                    let ea = ast::pick(ek == 2, mb.br_aux[hbr], 0xFFFFFFFFu32);
                    ebrs.push(EmitBr { disp_off: d2, tgt_ix: exit_ix, kind: ek, aux: ea, is_dead: false });
                }
                last_emitted_ix = i;
                continue;
            }
            // Drop trailing `JMP32` if reordering placed its target immediately next (same shrink zone).
            if i == last && m.op == XO_JMP32 && (m.fl & (XF_PIN | XF_RELOC | XF_IN_AT)) == 0 && (mb.iflag[i] & (2 | 4 | 8 | 16 | 64)) == 0 && (mb.br_kind[i] == 1 || mb.br_kind[i] == 2) && mb.br_tgt[i] as usize == next_ix && zone_of_ix(
                mb,
                i,
            ) == zone_of_ix(mb, next_ix) {
                continue;
            }
            // Invert trailing `JCC32` if reordering moved its taken target immediately next and moved fallthrough away!
            if i == last && m.op == XO_JCC32 && (m.fl & (XF_PIN | XF_RELOC | XF_IN_AT)) == 0 && (mb.iflag[i] & (2 | 4 | 8 | 16 | 64)) == 0 && (mb.br_kind[i] == 1 || mb.br_kind[i] == 2) && mb.br_tgt[i] as usize == next_ix && orig_fall_ix != next_ix && orig_fall_ix < ni && zone_of_ix(
                mb,
                i,
            ) == zone_of_ix(mb, next_ix) && zone_of_ix(mb, i) == zone_of_ix(mb, orig_fall_ix) {
                let cc2 = m.sub ^ 1;
                mb.out_b.push(0x0F);
                mb.out_b.push(0x80 | cc2);
                let disp_off = mb.out_b.len() as u32;
                for _ in 0..4 {
                    mb.out_b.push(0);
                }
                ebrs.push(
                    EmitBr {
                        disp_off: disp_off,
                        tgt_ix: orig_fall_ix as u32,
                        kind: 1,
                        aux: 0xFFFFFFFFu32,
                        is_dead: false,
                    },
                );
                inverted_jcc = true;
                last_emitted_ix = i;
                continue;
            }
            let emit_at = mb.out_b.len() as u32;
            let l = inst_raw_len(m);
            for q in 0..l {
                mb.out_b.push(inst_raw_byte(m, bs, q));
            }
            last_emitted_ix = i;
            if m.op == XO_JMP8 || m.op == XO_JCC8 {
                short_ix.push(i as u32);
            } else if (m.op == XO_JMP32 || m.op == XO_JCC32) && (mb.iflag[i] & 32) != 0 {
                let disp_off = emit_at + ast::pick(m.op == XO_JMP32, 1u32, 2u32);
                ebrs.push(
                    EmitBr {
                        disp_off: disp_off,
                        tgt_ix: mb.br_tgt[i],
                        kind: mb.br_kind[i],
                        aux: mb.br_aux[i],
                        is_dead: (mb.iflag[i] & 64) != 0,
                    },
                );
            }
        }
        // If `b` fell through to `b + 1` originally, and reordering placed a different block next, emit `E9 rel32`.
        let fell_originally = last == 0xFFFFFFFFusize || !inst_is_nofall(mb, last);
        if fell_originally && !inverted_jcc && orig_fall_ix != next_ix && orig_fall_ix <= ni {
            if orig_fall_ix < ni && zone_of_ix(
                mb,
                if last != 0xFFFFFFFFusize {
                    last
                } else {
                    lo
                },
            ) == zone_of_ix(mb, orig_fall_ix) {
                mb.out_b.push(0xE9);
                let disp_off = mb.out_b.len() as u32;
                for _ in 0..4 {
                    mb.out_b.push(0);
                }
                ebrs.push(
                    EmitBr {
                        disp_off: disp_off,
                        tgt_ix: orig_fall_ix as u32,
                        kind: 1,
                        aux: 0xFFFFFFFFu32,
                        is_dead: false,
                    },
                );
            } else if orig_fall_ix == ni && !sw {
                mb.out_b.push(0xE9);
                let disp_off = mb.out_b.len() as u32;
                for _ in 0..4 {
                    mb.out_b.push(0);
                }
                ebrs.push(
                    EmitBr { disp_off: disp_off, tgt_ix: 0xFFFFFFFEu32, kind: 3, aux: 0xFFFFFFFFu32, is_dead: false },
                );
            } else {
                return false;
            }
        }
        // If the entire block was empty, make sure every instruction slot inside `[lo..hi)` points to `b_start`.
        if mb.out_b.len() as u32 == b_start {
            for i in lo..hi {
                mb.new_off[i] = b_start;
            }
        }
    }
    mb.new_off[ni] = mb.out_b.len() as u32;
    // Patch short `JMP8`/`JCC8` jumps.
    for q in 0..short_ix.len() {
        let i = short_ix[q] as usize;
        let tix = mb.br_tgt[i] as usize;
        let no = mb.new_off[i] as usize;
        let to = mb.new_off[tix] as usize;
        if no == 0xFFFFFFFFusize || to == 0xFFFFFFFFusize {
            return false;
        }
        let d = to as i64 - (no as i64 + 2);
        if d < -128 || d > 127 {
            return false;
        }
        mb.out_b[no + 1] = (d as i8) as u8;
    }
    // Patch 32-bit jumps and rebuild `out_jumps`, `out_fix`, `out_epi`, `out_tails`, `out_dead`.
    for q in 0..ebrs.len() {
        let eb = ebrs[q];
        mb.out_jumps.push(eb.disp_off);
        if eb.is_dead {
            mb.out_dead.push(eb.disp_off);
        }
        if eb.kind == 1 {
            if eb.tgt_ix as usize > ni || mb.new_off[eb.tgt_ix as usize] == 0xFFFFFFFFu32 {
                return false;
            }
            let d = (mb.new_off[eb.tgt_ix as usize] as i64 - (eb.disp_off as i64 + 4)) as i32;
            wr32(&mut mb.out_b, eb.disp_off as usize, d);
        } else if eb.kind == 2 {
            if eb.tgt_ix as usize <= ni && mb.new_off[eb.tgt_ix as usize] != 0xFFFFFFFFu32 {
                let d = (mb.new_off[eb.tgt_ix as usize] as i64 - (eb.disp_off as i64 + 4)) as i32;
                wr32(&mut mb.out_b, eb.disp_off as usize, d);
            }
            mb.out_fix.push(eb.disp_off as u64 << 32 | eb.aux as u64);
        } else if eb.kind == 3 {
            mb.out_epi.push(eb.disp_off);
        } else if eb.kind == 4 {
            mb.out_tails.push(eb.disp_off as u64 << 32 | eb.aux as u64);
        }
    }
    mb.out_jumps.sort();
    mb.out_epi.sort();
    mb.out_tails.sort();
    mb.out_dead.sort();

    // Build byte-level `remap[0..=n]`.
    mb.remap.truncate(0);
    mb.remap.reserve(n + 1);
    for _ in 0..n + 1 {
        mb.remap.push(mb.out_b.len() as u32);
    }
    for i in 0..ni {
        let m = mb.insts[i];
        let a = m.off as usize;
        let no = mb.new_off[i];
        if no == 0xFFFFFFFFu32 {
            continue;
        }
        if (m.fl & XF_DEAD) != 0 {
            for k in 0..m.len as usize {
                mb.remap[a + k] = no;
            }
        } else {
            let nl: u32 = ast::pick((m.fl & XF_ALT) != 0, m.alt_len, m.len);
            for k in 0..m.len as usize {
                let off_in = if k as u32 < nl {
                    k as u32
                } else {
                    nl
                };
                mb.remap[a + k] = no + off_in;
            }
        }
    }
    mb.remap[n] = mb.out_b.len() as u32;
    // Update `out_stop`: `out_b.len()` iff the very last emitted instruction is a noreturn stop.
    mb.out_stop = 0xFFFFFFFFu32;
    if last_emitted_ix != 0xFFFFFFFFusize {
        let lm = mb.insts[last_emitted_ix];
        let was_stop = old_stop != 0xFFFFFFFFu32 && lm.off + lm.len as u32 == old_stop;
        if was_stop || (mb.iflag[last_emitted_ix] & 128) != 0 {
            mb.out_stop = mb.out_b.len() as u32;
        }
    }
    return true;
}

/// Run Pass 4 post-RA CFG optimizations (`cleanup_branches`, `merge_tails`, `reorder_blocks`, `rotate_latches`)
/// on `bs`. Returns `true` if `mb.out_b`, `mb.remap`, and `mb.out_*` hold a transformed function body.
pub(package) fn optimize_cfg(
    mb: &mut MirBuf,
    bs: []u8,
    blk_at: []u32,
    jumps: []u32,
    fix: []u64,
    epi: []u32,
    tails: []u64,
    dead: []u32,
    rel_ats: []u32,
    in_ats: []u32,
    extra_leaders: []u32,
    noret_ats: []u32,
    old_stop: u32,
) bool {
    if !decode_all(mb, bs, blk_at, jumps, rel_ats, in_ats, extra_leaders) {
        return false;
    }
    if !wire_branches(mb, bs, blk_at, fix, epi, tails, dead) {
        return false;
    }
    let ni = mb.insts.len();
    for i in 0..ni {
        let m = mb.insts[i];
        let a = m.off as usize;
        // Mark `ud2` (`0F 0B`) and `int3` (`CC`) as noreturn traps.
        if m.len == 2 && bs[a] == 0x0Fu8 && bs[a + 1] == 0x0Bu8 || m.len == 1 && bs[a] == 0xCCu8 {
            mb.iflag[i] |= 128;
        }
    }
    for q in 0..noret_ats.len() {
        let a = noret_ats[q] as usize;
        if a < bs.len() {
            let ix = find_owner(&mb.off_ix, a);
            if ix < ni {
                mb.iflag[ix] |= 128;
            }
        }
    }
    build_cfg(mb);
    return run_cfg_passes(mb, bs, old_stop);
}

fn mark_noret(mb: &mut MirBuf, bs: []u8, noret_ats: []u32) {
    let ni = mb.insts.len();
    for i in 0..ni {
        let m = mb.insts[i];
        let a = m.off as usize;
        if m.len == 2 && bs[a] == 0x0Fu8 && bs[a + 1] == 0x0Bu8 || m.len == 1 && bs[a] == 0xCCu8 {
            mb.iflag[i] |= 128;
        }
    }
    for q in 0..noret_ats.len() {
        let a = noret_ats[q] as usize;
        if a < bs.len() {
            let ix = find_owner(&mb.off_ix, a);
            if ix < ni {
                mb.iflag[ix] |= 128;
            }
        }
    }
}

fn run_cfg_passes(mb: &mut MirBuf, bs: []u8, old_stop: u32) bool {
    let nb = mb.blo.len();
    if nb < 2 {
        return false;
    }
    let mut any = false;
    if pass_cleanup_branches(mb) {
        any = true;
    }
    if pass_merge_tails(mb, bs) {
        any = true;
        if pass_cleanup_branches(mb) {
            any = true;
        }
    }
    let mut blk_order = replace(&mut mb.p4_order, Vector::<u32>::new());
    if plan_block_order(mb, &mut blk_order) {
        any = true;
    }
    let mut rot_hdr = replace(&mut mb.p4_rot, Vector::<u32>::new());
    if plan_latch_rotation(mb, &blk_order, &mut rot_hdr) {
        any = true;
    }
    let ok = if any {
        emit_cfg_layout(mb, bs, &blk_order, &rot_hdr, old_stop)
    } else {
        false
    };
    mb.p4_order = blk_order;
    mb.p4_rot = rot_hdr;
    return ok;
}

/// Unified single-decode entry point for `x64gen::mir_opt`: decodes once, runs Passes 1–3, and when
/// `allow_cfg` is true also runs Pass 4 on the same `MirBuf` without a second decode.
/// Returns `0` (unchanged), `1` (peephole-only -> `apply_byte_remap`), or `2` (CFG -> `apply_cfg_result`).
pub(package) fn optimize_all(
    mb: &mut MirBuf,
    bs: []u8,
    blk_at: []u32,
    jumps: []u32,
    fix: []u64,
    epi: []u32,
    tails: []u64,
    dead: []u32,
    rel_ats: []u32,
    in_ats: []u32,
    extra_leaders: []u32,
    allow_cfg: bool,
    noret_ats: []u32,
    old_stop: u32,
) u8 {
    if !decode_all(mb, bs, blk_at, jumps, rel_ats, in_ats, extra_leaders) {
        return 0;
    }
    if !wire_branches(mb, bs, blk_at, fix, epi, tails, dead) {
        return 0;
    }
    build_cfg(mb);
    sanitize_spill_range(mb);
    compute_flag_liveness(mb);
    let mut peep = false;
    if pass_copy_zero_dead(mb) {
        peep = true;
    }
    if pass_flag_reuse(mb) {
        peep = true;
    }
    if pass_mem_opt(mb) {
        peep = true;
        if pass_copy_zero_dead(mb) {
            peep = true;
        }
    }
    if allow_cfg && mb.blo.len() >= 2 {
        mark_noret(mb, bs, noret_ats);
        if run_cfg_passes(mb, bs, old_stop) {
            return 2;
        }
    }
    if !peep {
        return 0;
    }
    return ast::pick(compact_bytes(mb, bs), 1u8, 0u8);
}
