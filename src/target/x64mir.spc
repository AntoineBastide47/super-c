// Frozen shared x86-64 MIR contract consumed by `x64mir_isel`, `codegen::greedy_ra`,
// `x64mir_simd`, `x64mir_emit`, and `x64mir_test`. Physical registers occupy `0..15` (GP) and
// `16..47` (XMM0..31); virtual registers start at `VREG_BASE` (`32`). Special `MEM_*` sentinels
// in `MInst.base` designate local stack, incoming frame, RIP-symbol, spill, const-pool, and arg bases.
import lir::ir as *;
import codegen::greedy_ra as gra;

pub(package) const NO_REG: u32 = gra::NO_REG;
pub(package) const VREG_BASE: u32 = gra::VREG_BASE;
pub(package) const FP_BASE: u32 = 16;
pub(package) const NONE_BLK: u32 = 0xFFFFFFFF;

pub(package) const MEM_RSP: u32 = 0xFFFFFFFE; /// local stack slot `[rsp + disp]`
pub(package) const MEM_FB: u32 = 0xFFFFFFFD; /// incoming stack arg `[cfg.fb + disp]`, rebased by `finish_in`
pub(package) const MEM_RIP: u32 = 0xFFFFFFFC; /// symbol address `[rip + syms[disp]]`
pub(package) const MEM_SPILL: u32 = 0xFFFFFFFB; /// RA spill slot `[rsp + spill_base + slot_off[disp]]`
pub(package) const MEM_CONST: u32 = 0xFFFFFFFA; /// RIP-relative const pool from `imm_pool[imm_idx..]`
pub(package) const MEM_OUT: u32 = 0xFFFFFFF9; /// outgoing call arg `[rsp + disp]` in `[0..out_size)`

pub(package) const MI_NOP: u8 = 0;
pub(package) const MI_COPY: u8 = 1;
pub(package) const MI_MOVI: u8 = 2;
pub(package) const MI_MOVSX: u8 = 3;
pub(package) const MI_MOVZX: u8 = 4;
pub(package) const MI_MOVSX_M: u8 = 5;
pub(package) const MI_MOVZX_M: u8 = 6;
pub(package) const MI_LEA: u8 = 7;
pub(package) const MI_SYMADDR: u8 = 8;
pub(package) const MI_LOAD: u8 = 9;
pub(package) const MI_STORE: u8 = 10;
pub(package) const MI_STOREI: u8 = 11;

pub(package) const MI_ALU_RR: u8 = 12;
pub(package) const MI_ALU_RI: u8 = 13;
pub(package) const MI_ALU_RM: u8 = 14;
pub(package) const MI_CMP_RR: u8 = 15;
pub(package) const MI_CMP_RI: u8 = 16;
pub(package) const MI_CMP_RM: u8 = 17;
pub(package) const MI_TEST_RR: u8 = 18;
pub(package) const MI_TEST_RI: u8 = 19;
pub(package) const MI_TEST_RM: u8 = 20;

pub(package) const MI_UNARY: u8 = 21;
pub(package) const MI_SHIFT_RI: u8 = 22;
pub(package) const MI_SHIFT_CL: u8 = 23;
pub(package) const MI_IMUL_RR: u8 = 24;
pub(package) const MI_IMUL_RM: u8 = 25;
pub(package) const MI_IMUL_RRI: u8 = 26;
pub(package) const MI_IDIV: u8 = 27;
pub(package) const MI_BIT: u8 = 28;

pub(package) const MI_CMOV_RR: u8 = 29;
pub(package) const MI_CMOV_RM: u8 = 30;
pub(package) const MI_SETCC: u8 = 31;

pub(package) const MI_FP_LOAD: u8 = 32;
pub(package) const MI_FP_STORE: u8 = 33;
pub(package) const MI_FP_MOVI: u8 = 34;
pub(package) const MI_FP_ALU_RR: u8 = 35;
pub(package) const MI_FP_ALU_RM: u8 = 36;
pub(package) const MI_FP_CMP_RR: u8 = 37;
pub(package) const MI_FP_CMP_RM: u8 = 38;
pub(package) const MI_FP_CVT: u8 = 39;

pub(package) const MI_CALL: u8 = 40;
pub(package) const MI_JMP: u8 = 41;
pub(package) const MI_JCC: u8 = 42;
pub(package) const MI_JTBL: u8 = 43;
pub(package) const MI_RET: u8 = 44;
pub(package) const MI_TAILCALL: u8 = 45;
pub(package) const MI_TRAP: u8 = 46;

pub(package) const MI_SPILL_ST: u8 = 47;
pub(package) const MI_SPILL_LD: u8 = 48;

pub(package) const MI_FENCE: u8 = 49;
pub(package) const MI_ATOMIC: u8 = 50;

pub(package) const MI_SHX: u8 = 51;
pub(package) const SHX_ANDN: u8 = 10;

pub(package) const MI_BT_RR: u8 = 52;
pub(package) const MI_BT_RI: u8 = 53;

pub(package) const MI_FMA: u8 = 54;
pub(package) const MI_SYS: u8 = 55;
pub(package) const MI_CANARY_ST: u8 = 56;
pub(package) const MI_ASM: u8 = 57;
pub(package) const MI_SIMD: u8 = 58;
pub(package) const MI_RMW_MR: u8 = 59;
pub(package) const MI_RMW_MI: u8 = 60;

pub(package) const MS_VEC_BIN: u8 = 1;
pub(package) const MS_VEC_FMA: u8 = 2;
pub(package) const MS_VCMP: u8 = 3;
pub(package) const MS_VSEL: u8 = 4;
pub(package) const MS_SPLAT: u8 = 5;
pub(package) const MS_VINSERT: u8 = 6;
pub(package) const MS_VEXTRACT: u8 = 7;
pub(package) const MS_VZIP: u8 = 8;
pub(package) const MS_VUNZIP: u8 = 9;
pub(package) const MS_VCONV: u8 = 10;
pub(package) const MS_VSUMW: u8 = 11;
pub(package) const MS_VMULW: u8 = 12;
pub(package) const MS_VDOT: u8 = 13;
pub(package) const MS_VOP_MASK: u8 = 14;
pub(package) const MS_VOP_CHOOSE: u8 = 15;
pub(package) const MS_VOP_REDUCE: u8 = 16;
pub(package) const MS_VOP_HALF: u8 = 17;
pub(package) const MS_VOP_IDIOM: u8 = 18;
pub(package) const MS_VOP_MASKED_MEM: u8 = 19;
pub(package) const MS_VEC_BIN_MEM: u8 = 20;
pub(package) const MS_PTEST: u8 = 21;
pub(package) const MS_VCMP_MEM: u8 = 22;
pub(package) const MS_SPLAT_MEM: u8 = 23;
pub(package) const MS_VEC_BIN_BCST: u8 = 24;
pub(package) const MS_K1_CMP: u8 = 25;

pub(package) const AT_XCHG: u8 = 0;
pub(package) const AT_XADD: u8 = 1;
pub(package) const AT_CAS: u8 = 2;
pub(package) const AT_LOCK_ADD: u8 = 3;
pub(package) const AT_LOCK_SUB: u8 = 4;
pub(package) const AT_LOCK_AND: u8 = 5;
pub(package) const AT_LOCK_OR: u8 = 6;
pub(package) const AT_LOCK_XOR: u8 = 7;

pub(package) const BIT_CLZ: u8 = 0;
pub(package) const BIT_CTZ: u8 = 1;
pub(package) const BIT_POPCNT: u8 = 2;
pub(package) const BIT_BSWAP: u8 = 3;
pub(package) const BIT_BLSR: u8 = 4;
pub(package) const BIT_BLSMSK: u8 = 5;
pub(package) const BIT_BLSI: u8 = 6;
pub(package) const BIT_RORX: u8 = 7;
pub(package) const BIT_BSF: u8 = 8;
pub(package) const BIT_BSR: u8 = 9;
pub(package) const BIT_CLZ_NZ: u8 = 10;
pub(package) const BIT_HI8: u8 = 11;
pub(package) const BIT_BTC_RI: u8 = 12;

pub(package) const DIV_UDIV: u8 = 0;
pub(package) const DIV_SDIV: u8 = 1;
pub(package) const DIV_UREM: u8 = 2;
pub(package) const DIV_SREM: u8 = 3;
pub(package) const DIV_UMUL: u8 = 4;
pub(package) const DIV_SMUL: u8 = 5;

pub(package) const FP_ADD: u8 = 0;
pub(package) const FP_SUB: u8 = 1;
pub(package) const FP_MUL: u8 = 2;
pub(package) const FP_DIV: u8 = 3;
pub(package) const FP_SQRT: u8 = 4;
pub(package) const FP_NEG: u8 = 5;
pub(package) const FP_PCMPEQB: u8 = 6;
pub(package) const FP_PMINUB: u8 = 7;
pub(package) const FP_PAND: u8 = 8;
pub(package) const FP_POR: u8 = 9;
pub(package) const FP_PXOR: u8 = 10;
pub(package) const FP_PANDN: u8 = 11;
pub(package) const FP_PADDB: u8 = 12;
pub(package) const FP_PADDW: u8 = 13;
pub(package) const FP_PADDD: u8 = 14;
pub(package) const FP_PADDQ: u8 = 15;
pub(package) const FP_PSUBB: u8 = 16;
pub(package) const FP_PSUBW: u8 = 17;
pub(package) const FP_PSUBD: u8 = 18;
pub(package) const FP_PSUBQ: u8 = 19;
pub(package) const FP_PCMPEQW: u8 = 20;
pub(package) const FP_PCMPEQD: u8 = 21;
pub(package) const FP_PCMPGTB: u8 = 22;
pub(package) const FP_PCMPGTW: u8 = 23;
pub(package) const FP_PCMPGTD: u8 = 24;
pub(package) const FP_PMAXUB: u8 = 25;
pub(package) const FP_PMINSW: u8 = 26;
pub(package) const FP_PMAXSW: u8 = 27;
pub(package) const FP_PACKSSWB: u8 = 28;
pub(package) const FP_PSLLW_I: u8 = 29;
pub(package) const FP_PSRLW_I: u8 = 30;
pub(package) const FP_PSRAW_I: u8 = 31;
pub(package) const FP_PSLLD_I: u8 = 32;
pub(package) const FP_PSRLD_I: u8 = 33;
pub(package) const FP_PSRAD_I: u8 = 34;
pub(package) const FP_PSLLQ_I: u8 = 35;
pub(package) const FP_PSRLQ_I: u8 = 36;
pub(package) const FP_PSHUFD: u8 = 37;
pub(package) const FP_PSHUFLW: u8 = 38;
pub(package) const FP_PINSR: u8 = 39;
pub(package) const FP_ABS: u8 = 40;
pub(package) const FP_ROUND: u8 = 41;
pub(package) const FP_PUNPCKLQDQ: u8 = 42;
pub(package) const FP_PSRLDQ_I: u8 = 43;
pub(package) const FP_ANDPS: u8 = 44;
pub(package) const FP_ANDNPS: u8 = 45;
pub(package) const FP_ORPS: u8 = 46;

pub(package) const CVT_SI2F: u8 = 0;
pub(package) const CVT_UI2F: u8 = 1;
pub(package) const CVT_F2SI: u8 = 2;
pub(package) const CVT_F2UI: u8 = 3;
pub(package) const CVT_F32_F64: u8 = 4;
pub(package) const CVT_F64_F32: u8 = 5;
pub(package) const CVT_GP_XMM: u8 = 6;
pub(package) const CVT_XMM_GP: u8 = 7;
pub(package) const CVT_SPLAT_GP: u8 = 8;
pub(package) const CVT_SPLAT_FP: u8 = 9;
pub(package) const CVT_PMOVMSKB: u8 = 10;
pub(package) const CVT_MOVMSKPS: u8 = 11;
pub(package) const CVT_MOVMSKPD: u8 = 12;
pub(package) const CVT_VEXTRACT: u8 = 13;
pub(package) const CVT_HTOF: u8 = 14;
pub(package) const CVT_FTOH: u8 = 15;

pub(package) const MIF_TIED: u16 = 1; /// two-address: `dst` must equal `src0`
pub(package) const MIF_FP: u16 = 2; /// operates on XMM/YMM/ZMM register bank
pub(package) const MIF_REMAT: u16 = 4; /// pure rematerializable definition
pub(package) const MIF_DEAD: u16 = 8; /// deleted by optimization
pub(package) const MIF_VOLATILE: u16 = 16; /// memory barrier or volatile access
pub(package) const MIF_WFLAGS: u16 = 32; /// writes EFLAGS
pub(package) const MIF_RFLAGS: u16 = 64; /// reads EFLAGS
pub(package) const MIF_GOT: u16 = 128; /// `MI_SYMADDR` loads via GOT (`R_REX_GOTPCRELX`)
pub(package) const MIF_UNSIGNED: u16 = 256; /// unsigned overflow or width hint
pub(package) const MIF_SPILL_FOLDED: u16 = 512; /// memory operand came from RA spill folding
pub(package) const MIF_NO_COALESCE: u16 = 1024; /// shrink-wrap boundary copy; RA must not coalesce
pub(package) const MIF_EARLY_CLOB: u16 = 2048; /// reads interfere with `dst` and `clob`
pub(package) const MIF_YMM_CALL: u16 = 4096; /// call passes/returns YMM/ZMM; skip pre-call `vzeroupper`
pub(package) const MBF_AFTER: u16 = 0x8000; /// `MBlock` lies in post-prologue shrink-wrap region
pub(package) const MBF_FLAGS_OUT: u16 = 0x4000; /// EFLAGS live out of `MBlock` to a successor

/// Compact x86-64 MIR instruction (`sz` in 1/2/4/8/16; `scale` is SIB shift 0..3 or source width for `MI_FP_CVT`; `disp` is mem disp, jump target `MBlock`, spill slot, or `syms` idx; `imm_idx` indexes `imm_pool`/`calls`/`jtbls`/`asms`/`simds`).
pub(package) struct MInst {
    pub(package) op: u8,
    pub(package) sz: u8,
    pub(package) sub: u8,
    pub(package) scale: u8,
    pub(package) fl: u16,
    pub(package) line_idx: u16,
    pub(package) dst: u32,
    pub(package) src0: u32,
    pub(package) src1: u32,
    pub(package) base: u32,
    pub(package) idx: u32,
    pub(package) disp: i32,
    pub(package) imm_idx: u32,
}

extend MInst as Copy {}

@always_inline
pub(package) const fn minit(op: u8, sz: u8) MInst {
    return MInst {
        op: op,
        sz: sz,
        sub: 0,
        scale: 0,
        fl: 0,
        line_idx: 0,
        dst: NO_REG,
        src0: NO_REG,
        src1: NO_REG,
        base: NO_REG,
        idx: NO_REG,
        disp: 0,
        imm_idx: 0,
    };
}

/// Basic block in `MirFn` owning instruction range `insts[lo..hi]` and up to two successor block ids (`NO_BLK` if absent).
pub(package) struct MBlock {
    pub(package) lo: u32,
    pub(package) hi: u32,
    pub(package) succ0: u32, // fallthrough or unconditional target block, or `NO_BLK`
    pub(package) succ1: u32, // taken conditional branch target block, or `NO_BLK`
    pub(package) lir_blk: u32,
    pub(package) freq: u32,
    pub(package) loop_depth: u16,
    pub(package) flags: u16,
}

extend MBlock as Copy {}

/// Side-table call descriptor referenced by `MI_CALL*` instructions carrying ABI argument, return, and clobber register masks.
pub(package) struct MirCall {
    pub(package) sym: u32, // package/object symbol index for direct calls
    pub(package) ext_kind: u8,
    pub(package) is_indirect: bool,
    pub(package) is_tail: bool,
    pub(package) is_noret: bool,
    pub(package) has_al: bool, // SysV variadic call: emit `al = al_count` SSE-arg count
    pub(package) al_count: u8,
    pub(package) arg_mask: u64, // 48-bit physical register mask read by callee
    pub(package) ret_mask: u64, // 48-bit physical register mask defined on return
    pub(package) clob_mask: u64, // 48-bit caller-saved register clobber mask
}

extend MirCall as Copy {}

/// Jump-table descriptor referenced by `MI_JTBL` pointing into `MirFn.jt_targets[tgt_lo..tgt_lo + tgt_len]`.
pub(package) struct MirJtbl {
    pub(package) tgt_lo: u32,
    pub(package) tgt_len: u32,
    pub(package) def_blk: u32,
}

extend MirJtbl as Copy {}

/// Symbol/addend reference stored in `MirFn.syms` for RIP-relative address loads and GOT-indirect accesses.
pub(package) struct MirSym {
    pub(package) lir_sym: u32,
    pub(package) addend: i32,
    pub(package) is_got: bool,
}

extend MirSym as Copy {}

/// Inline-assembly side-table record carrying rendered AT&T text and 48-bit physical input/output/clobber masks.
pub(package) struct MirAsm {
    pub(package) text: String,
    pub(package) in_mask: u64,
    pub(package) out_mask: u64,
    pub(package) clob_mask: u64,
}

/// Side-table payload for complex `MI_SIMD` operations lowered in `x64mir_simd` after register allocation.
pub(package) struct MirSimd {
    pub(package) kind: u8,
    pub(package) ty: u8,
    pub(package) src_ty: u8,
    pub(package) src_ty2: u8,
    pub(package) aux: u32,
    pub(package) clob: u64, // extra scratch register clobber mask enforced during RA
    pub(package) imm0: u64,
    pub(package) imm1: u64,
    pub(package) w_lo: u32, // start index in `MirFn.imm_pool` for multi-word shuffle/constant data
    pub(package) w_len: u16,
}

extend MirSimd as Copy {}

/// Complete x86-64 Machine IR function built by `x64mir_isel`, allocated by `greedy_ra`, and emitted by `x64mir_emit`.
/// Virtual registers are numbered `VREG_BASE + id` (physical GP 0..15, XMM/YMM/ZMM 16..47); cleared and reused via `MirScratch`.
pub(package) struct MirFn {
    pub(package) insts: Vector<MInst>,
    pub(package) blocks: Vector<MBlock>,
    pub(package) imm_pool: Vector<i64>,
    pub(package) calls: Vector<MirCall>,
    pub(package) jtbls: Vector<MirJtbl>,
    pub(package) jt_targets: Vector<u32>,
    pub(package) syms: Vector<MirSym>,
    pub(package) asms: Vector<MirAsm>,
    pub(package) simds: Vector<MirSimd>,
    pub(package) nvregs: u32,
    pub(package) vreg_fp: Vector<bool>,
    pub(package) vreg_vec_sz: Vector<u8>, /// 0=scalar, 8/16/32/64=vector bytes
    pub(package) vreg_remat: Vector<bool>,
    pub(package) vreg_def: Vector<u32>, /// defining `MInst` index, or `NO_REG` if multi-def
    pub(package) ret_mask: u64,
    pub(package) called: bool,
    pub(package) has_fp: bool,
    pub(package) uses_ymm: bool,
    pub(package) uses_zmm: bool,
    pub(package) va_save_off: i32, /// SysV variadic register save area offset from `rsp`, or `-1`
    pub(package) spill_base: u32,
    pub(package) spill_bytes: u32,
    pub(package) frame_bytes: u32, /// total local+spill bytes when spills precede locals, else `0`
    pub(package) slot_off: Vector<u32>,
    pub(package) used_csr: u64,
    pub(package) shrink_split: bool,
    pub(package) max_slot_align: u32,
}

extend MirFn {
    pub(package) fn new() Self {
        return Self {
            insts: Vector::<MInst>::new(),
            blocks: Vector::<MBlock>::new(),
            imm_pool: Vector::<i64>::new(),
            calls: Vector::<MirCall>::new(),
            jtbls: Vector::<MirJtbl>::new(),
            jt_targets: Vector::<u32>::new(),
            syms: Vector::<MirSym>::new(),
            asms: Vector::<MirAsm>::new(),
            simds: Vector::<MirSimd>::new(),
            nvregs: 0,
            vreg_fp: Vector::<bool>::new(),
            vreg_vec_sz: Vector::<u8>::new(),
            vreg_remat: Vector::<bool>::new(),
            vreg_def: Vector::<u32>::new(),
            ret_mask: 0,
            called: false,
            has_fp: false,
            uses_ymm: false,
            uses_zmm: false,
            va_save_off: -1,
            spill_base: 0,
            spill_bytes: 0,
            frame_bytes: 0,
            slot_off: Vector::<u32>::new(),
            used_csr: 0,
            shrink_split: false,
            max_slot_align: 8,
        };
    }

    pub(package) fn clear(self: &mut Self) {
        self.insts.truncate(0);
        self.blocks.truncate(0);
        self.imm_pool.truncate(0);
        self.calls.truncate(0);
        self.jtbls.truncate(0);
        self.jt_targets.truncate(0);
        self.syms.truncate(0);
        self.asms.truncate(0);
        self.simds.truncate(0);
        self.nvregs = 0;
        self.vreg_fp.truncate(0);
        self.vreg_vec_sz.truncate(0);
        self.vreg_remat.truncate(0);
        self.vreg_def.truncate(0);
        self.ret_mask = 0;
        self.called = false;
        self.has_fp = false;
        self.uses_ymm = false;
        self.uses_zmm = false;
        self.va_save_off = -1;
        self.spill_base = 0;
        self.spill_bytes = 0;
        self.frame_bytes = 0;
        self.slot_off.truncate(0);
        self.used_csr = 0;
        self.shrink_split = false;
        self.max_slot_align = 8;
    }

    @inline
    pub(package) fn new_vreg(self: &mut Self, is_fp: bool) u32 {
        let id = self.nvregs;
        self.nvregs += 1;
        self.vreg_fp.push(is_fp);
        self.vreg_vec_sz.push(0);
        self.vreg_remat.push(false);
        self.vreg_def.push(NO_REG);
        if is_fp {
            self.has_fp = true;
        }
        return VREG_BASE + id;
    }

    @inline
    pub(package) fn new_vec_vreg(self: &mut Self, sz: u8) u32 {
        let id = self.nvregs;
        self.nvregs += 1;
        self.vreg_fp.push(true);
        self.vreg_vec_sz.push(sz);
        self.vreg_remat.push(false);
        self.vreg_def.push(NO_REG);
        self.has_fp = true;
        if sz >= 32 {
            self.uses_ymm = true;
        }
        if sz >= 64 {
            self.uses_zmm = true;
        }
        return VREG_BASE + id;
    }

    @inline
    pub(package) fn push_imm(self: &mut Self, val: i64) u32 {
        let idx = self.imm_pool.len() as u32;
        self.imm_pool.push(val);
        return idx;
    }

    pub(package) fn push_sym(self: &mut Self, lir_sym: u32, addend: i32, is_got: bool) u32 {
        let idx = self.syms.len() as u32;
        self.syms.push(MirSym { lir_sym: lir_sym, addend: addend, is_got: is_got });
        return idx;
    }
}

/// Immutable per-function compilation configuration passed from `x64gen` into `x64mir_isel` and `x64mir_emit`.
pub(package) struct MirCfg {
    pub(package) sym: u32,
    pub(package) win: bool,
    pub(package) sc_self: bool,
    pub(package) sc_wide_self: bool,
    pub(package) pm: bool,
    pub(package) omit_fp: bool,
    pub(package) avx: bool,
    pub(package) cpu: Cpu,
    pub(package) fb: u8, // frame-base physical register (`x::RSP` or `x::RBP`)
    pub(package) max_align: u32,
    pub(package) out_size: u32, // outgoing call stack argument area in bytes
    pub(package) tail_ok: bool,
    pub(package) opt_tail: bool,
    pub(package) verify: bool,
}

extend MirCfg as Copy {}

/// Frame, callee-saved register, and shrink-wrap summary returned by `x64mir_emit` to `x64gen::finish_in`.
pub(package) struct MirOut {
    pub(package) called: bool,
    pub(package) has_ind_call: bool,
    pub(package) uses_ymm: bool,
    pub(package) warm_fall: bool,
    pub(package) stop: u32, // warm/cold shrink-wrap split byte offset in `Code.b`
    pub(package) used_csr: u64, // 48-bit mask of callee-saved registers clobbered in the body
    pub(package) warm_csr: u64, // subset of `used_csr` needed before the shrink-wrap split
    pub(package) spill_top: u32,
    pub(package) frame_bytes: u32,
    pub(package) max_slot_align: u32,
}

extend MirOut as Copy {}

/// Reusable per-function MIR + greedy-RA arenas held by `x64gen::Gen` to avoid per-function allocations.
pub(package) struct MirScratch {
    pub(package) mf: MirFn,
    pub(package) ra_fn: gra::RaFunc,
    pub(package) ra_res: gra::RaResult,
    pub(package) ra_sc: gra::RaScratch,
}

extend MirScratch {
    pub(package) fn new() Self {
        return Self {
            mf: MirFn::new(),
            ra_fn: gra::RaFunc::new(),
            ra_res: gra::RaResult::new(),
            ra_sc: gra::RaScratch::new(),
        };
    }
}

/// Build `gra::RaConfig` for x86-64 with `csr_cost` scaled to `mf.blocks[0].freq`.
pub(package) const fn build_ra_config(mf: &MirFn, cfg: &MirCfg) gra::RaConfig {
    let entry_freq: u32 = if mf.blocks.len() > 0 && mf.blocks[0].freq > 0 {
        mf.blocks[0].freq
    } else {
        1u32
    };
    let csr_cost: u32 = if mf.called {
        entry_freq.max(1)
    } else {
        (entry_freq as u64 * 7u64 / 4u64).min(0xFFFFFFFFu64) as u32
    };
    let no_rsp: u64 = 0xFFFFu64 & ~(1u64 << 4);
    let mut gp_alloc = if cfg.omit_fp {
        no_rsp
    } else {
        no_rsp & ~(1u64 << 5)
    };
    if cfg.win && (cfg.max_align > 16 || mf.asms.len() != 0) {
        gp_alloc &= ~(1u64 << 15);
    }
    let gp_caller: u64 = if cfg.win {
        0x0F07u64
    } else {
        0x0FC7u64
    } & gp_alloc;
    let gp_callee: u64 = gp_alloc & ~gp_caller;
    let fp_hi: u64 = if cfg.cpu.vector >= 64 && mf.asms.len() == 0 {
        0xFFFF00000000u64
    } else {
        0u64
    };
    let fp_alloc: u64 = 0xFFFF0000u64 | fp_hi;
    let fp_caller: u64 = if cfg.win {
        0x003F0000u64 | fp_hi
    } else {
        fp_alloc
    };
    // Win64 requires saving low 128 bits of `xmm6..xmm15` even when `mf.uses_ymm` is true; calls inside `uses_ymm` functions separately clobber all vector regs so wide values never cross calls.
    let fp_callee: u64 = fp_alloc & ~fp_caller;
    return gra::RaConfig {
        gp_alloc: gp_alloc,
        gp_caller: gp_caller,
        gp_callee: gp_callee,
        fp_alloc: fp_alloc,
        fp_caller: fp_caller,
        fp_callee: fp_callee,
        fp_base: FP_BASE as u8,
        csr_cost: csr_cost,
        csr_pair_free: false,
        allow_split: true,
        allow_remat: true,
        allow_fold: true,
    };
}

/// True when `ins` may emit a VEX-only (non-EVEX) opcode that cannot encode `xmm16..xmm31`.
pub(package) const fn inst_forbids_upper_xmm(mf: &MirFn, ins: &MInst) bool {
    if ins.op == MI_ASM {
        return true;
    }
    if ins.op == MI_FP_ALU_RR {
        let s = ins.sub;
        return s == FP_ROUND || s == FP_PINSR || s == FP_PSHUFD || s == FP_PSHUFLW || s == FP_PCMPEQB || s == FP_PCMPEQW || s == FP_PCMPEQD || s == FP_PCMPGTB || s == FP_PCMPGTW || s == FP_PCMPGTD;
    }
    if ins.op == MI_FP_ALU_RM {
        return ins.sub == FP_PCMPEQB;
    }
    if ins.op == MI_FP_CVT {
        return ins.sub == CVT_PMOVMSKB || ins.sub == CVT_MOVMSKPS || ins.sub == CVT_MOVMSKPD;
    }
    if ins.op == MI_SIMD {
        if ins.imm_idx as usize >= mf.simds.len() {
            return true;
        }
        let ms = mf.simds[ins.imm_idx as usize];
        let k = ms.kind;
        if k == MS_VEC_FMA || k == MS_SPLAT || k == MS_SPLAT_MEM || k == MS_VEC_BIN_BCST {
            return false;
        }
        if k == MS_VEC_BIN || k == MS_VEC_BIN_MEM {
            if (ms.aux & 0x400) != 0 || ms.aux == 0x101 || ms.aux == 0x102 || ms.aux == 0x103 {
                return false;
            }
            if (ms.aux & ~0x200u32) >= 0x100 {
                return true;
            }
            let eb = type_bytes(lane_type(ms.ty), 8);
            let vop = (ms.aux & 0xFF) as u8;
            let ok = vop == O_ADD || vop == O_SUB || vop == O_AND || vop == O_OR || vop == O_XOR || vop == O_FADD || vop == O_FSUB || vop == O_FMUL || vop == O_FDIV || eb >= 2 && (vop == O_MUL || vop == O_SHL || vop == O_LSHR || vop == O_ASHR);
            return !ok;
        }
        return true;
    }
    return false;
}
