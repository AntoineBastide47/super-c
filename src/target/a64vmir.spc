// Frozen shared data contract for the pre-RA virtual-register ARM64 MIR (`target::a64vmir`).
// Consumed by:
//   - `target::a64vmir_isel` (LIR -> virtual-register MirFn + pre-RA opt + RaFunc builder)
//   - `codegen::greedy_ra`   (instruction-granular 64-reg Greedy RA + coalescing + splitting + coloring)
//   - `target::a64vmir_emit` (RA edit application + post-RA MIR peepholes + AArch64 word emitter)
//   - `target::a64gen`       (driver + post-encode `a64mir` pairing/scheduling + `finish` prologue/unwind)
import lir::ir as *;
import codegen::greedy_ra as gra;

pub(package) const NO_REG: u32 = gra::NO_REG; // 0xFFFFFFFF
pub(package) const FP_BASE: u32 = 32; // physical GP x0..x30 = 0..30 (31=sp/xzr), FP v0..v31 = 32..63
pub(package) const VREG_BASE: u32 = gra::VREG_BASE; // 64 (>= 64 virtual regs)
pub(package) const NONE_BLK: u32 = 0xFFFFFFFF;

// Special memory base sentinels (`MInst.base`).
pub(package) const MEM_SP_SLOT: u32 = 0xFFFFFFFE; // `[sp + disp]` (local stack slot; shifted by spill layout)
pub(package) const MEM_ARG: u32 = 0xFFFFFFFD; // `[fp/sp + disp]` (incoming stack argument)
pub(package) const MEM_SPILL: u32 = 0xFFFFFFFC; // `[sp + spill_base + slot_off[disp]]` (RA spill slot)
pub(package) const MEM_OUT: u32 = 0xFFFFFFFB; // `[sp + disp]` (outgoing call stack arg in `[0..out_size)`)

// Machine instruction opcodes (`MInst.op`).
pub(package) const AI_NOP: u8 = 0;
pub(package) const AI_COPY: u8 = 1; // pure reg-reg copy (GP or FP/V via AIF_FP, sz = 4/8/16); coalescable
pub(package) const AI_MOVI: u8 = 2; // GP dst = imm_pool[imm_idx] (or disp if imm_idx == NO_REG); remat
pub(package) const AI_FMOVI: u8 = 3; // FP/V dst = imm_pool[imm_idx..+1] (sz = 2/4/8/16); remat
pub(package) const AI_ADROFF: u8 = 4; // GP dst = base_sentinel(MEM_SP_SLOT/MEM_ARG) + disp; remat
pub(package) const AI_SYMADDR: u8 = 5; // GP dst = address of syms[disp] (sub: 0=ADRP+ADD, 1=GOT, 2=TLV, 3=TLSDESC, 4=rodata); remat if sub in {0,1,4}
pub(package) const AI_RAW: u8 = 6; // single 32-bit AArch64 template word `imm_idx` patched with dst/src0/src1/src2 per `sub` (RAW_*)

// Memory loads & stores.
pub(package) const AI_LOAD: u8 = 7; // dst = [base + disp] (sz = 1/2/4/8/16, AIF_FP, AIF_SIGNED, AIF_VOLATILE)
pub(package) const AI_LOAD_IX: u8 = 8; // dst = [base, idx, ext/lsl] (sub = IX_*)
pub(package) const AI_STORE: u8 = 9; // [base + disp] = src0 (sz = 1/2/4/8/16, AIF_FP, AIF_VOLATILE)
pub(package) const AI_STORE_IX: u8 = 10; // [base, idx, ext/lsl] = src0 (sub = IX_*)
pub(package) const AI_LOAD_SYM: u8 = 11; // dst = [syms[disp]] (ADRP x16 + LDR rt, [x16, lo12])
pub(package) const AI_STORE_SYM: u8 = 12; // [syms[disp]] = src0 (ADRP x16 + STR rt, [x16, lo12])
pub(package) const AI_SPILL_LD: u8 = 13; // dst = [sp + spill_base + slot_off[disp]] (sz = 8/16, AIF_FP)
pub(package) const AI_SPILL_ST: u8 = 14; // [sp + spill_base + slot_off[disp]] = src0 (sz = 8/16, AIF_FP)
pub(package) const AI_LDP: u8 = 15; // (dst, dst2) = [base + disp] (sz = 8/16, AIF_FP)
pub(package) const AI_STP: u8 = 16; // [base + disp] = (src0, src1) (sz = 8/16, AIF_FP)

// Control flow.
pub(package) const AI_JMP: u8 = 17; // b block[disp]
pub(package) const AI_BCC: u8 = 18; // b.<sub=cond> block[disp] (AIF_RFLAGS)
pub(package) const AI_CBZ: u8 = 19; // cbz/cbnz (sub: 0=cbz, 1=cbnz; AIF_64=sf) src0 -> block[disp]
pub(package) const AI_TBZ: u8 = 20; // tbz/tbnz (sub: bit 0..63; imm_idx: 0=tbz, 1=tbnz) src0 -> block[disp]
pub(package) const AI_JTBL: u8 = 21; // switch jump table `jtbls[imm_idx]` on index `src0`
pub(package) const AI_CALL: u8 = 22; // direct/indirect/const-thunk/tick call `calls[imm_idx]` (src0 = target if indirect)
pub(package) const AI_TAILCALL: u8 = 23; // sibling tail call `calls[imm_idx]` (src0 = target if indirect)
pub(package) const AI_RET: u8 = 24; // function return (reads `mf.ret_mask`)
pub(package) const AI_TRAP: u8 = 25; // brk #1

// Multi-instruction / runtime / atomic / asm / intrinsic ops.
pub(package) const AI_MEMCPY: u8 = 26; // copy `disp` bytes from `src0` (or base2) to `base` (`sub` = flags)
pub(package) const AI_MEMSET: u8 = 27; // fill `disp` bytes at `base` with `src0` (`sub` = flags)
pub(package) const AI_ATOMIC: u8 = 28; // atomic load/store/rmw/cas (`atomics[imm_idx]`)
pub(package) const AI_FENCE: u8 = 29; // memory barrier (`sub` = LIR ordering)
pub(package) const AI_ASM: u8 = 30; // inline assembly (`asms[imm_idx]`)
pub(package) const AI_INTRIN: u8 = 31; // AArch64 `@intrinsic` template (`intrins[imm_idx]`)
pub(package) const AI_SYS: u8 = 32; // `O_SYS` (`sub` = sys kind; dst/src0/src1)
pub(package) const AI_RETADDR: u8 = 33; // `O_RETADDR` (dst = x30 or [x29, #8]; sub: 0=x30, 1=fp)
pub(package) const AI_VASTART: u8 = 34; // `O_VASTART` (base = ap ptr, disp = va_save off)
pub(package) const AI_VAARG: u8 = 35; // `O_VAARG` (`vaargs[imm_idx]`)
pub(package) const AI_CANARY_ST: u8 = 36; // store stack guard to `[MEM_SP_SLOT + disp]`
pub(package) const AI_CANARY_CHK: u8 = 37; // check stack guard at `[MEM_SP_SLOT + disp]`
pub(package) const AI_DIT_ON: u8 = 38; // save PSTATE.DIT to `[MEM_SP_SLOT + disp]` and enable DIT
pub(package) const AI_DIT_OFF: u8 = 39; // restore PSTATE.DIT from `[MEM_SP_SLOT + disp]`
pub(package) const AI_LD3: u8 = 40; // NEON `ld3` (base = ptr; writes fixed v0..v2 or dst; sub = eb/q)
pub(package) const AI_MEM_COPY_SLOTS: u8 = 41; // copy `disp` bytes from `[src0 + disp2]` (or MEM_SP_SLOT/MEM_ARG) to `[base + imm_idx]`
pub(package) const AI_MASKED_MEM: u8 = 42; // dynamic-mask NEON masked load/store or unchecked gather

// `AI_RAW.sub` operand-field patching bitmask:
pub(package) const RAW_RD: u8 = 1; // patch `dst` (low 5 bits) into bits [4:0]
pub(package) const RAW_RN: u8 = 2; // patch `src0` into bits [9:5]
pub(package) const RAW_RM: u8 = 4; // patch `src1` into bits [20:16]
pub(package) const RAW_RA: u8 = 8; // patch `src2` into bits [14:10]
pub(package) const RAW_RD_TIED: u8 = 16; // `dst` tied to `src0` at [4:0], `src1` at [9:5] (Rn), `src2` at [20:16] (Rm)
pub(package) const RAW_RM_AS_RN: u8 = 32; // duplicate `src0` into both [9:5] and [20:16] (e.g. ROR/EXTR/ORR-copy)
pub(package) const RAW_NO_WR: u8 = 64; // instruction does not write `dst` (e.g. CMP/CMN/TST/FCMP/CCMP)
pub(package) const RAW_DST_RT2: u8 = 128; // also patch `dst2` into bits [14:10]

// `AI_LOAD_IX` / `AI_STORE_IX` `sub` index-extend mode:
pub(package) const IX_LSL0: u8 = 0; // [base, xIdx, lsl #0]
pub(package) const IX_LSLS: u8 = 1; // [base, xIdx, lsl #scale]
pub(package) const IX_UXTW0: u8 = 2; // [base, wIdx, uxtw #0]
pub(package) const IX_UXTWS: u8 = 3; // [base, wIdx, uxtw #scale]
pub(package) const IX_SXTW0: u8 = 4; // [base, wIdx, sxtw #0]
pub(package) const IX_SXTWS: u8 = 5; // [base, wIdx, sxtw #scale]

// `AI_SYMADDR.sub` modes:
pub(package) const SYM_DIRECT: u8 = 0; // ADRP + ADD (local/direct)
pub(package) const SYM_GOT: u8 = 1; // ADRP + LDR [GOT]
pub(package) const SYM_TLV_MACHO: u8 = 2; // Darwin TLV: ADRP+LDR x0, [x0]; LDR x16, [x0]; BLR x16 (reads/writes x0, clobbers x16,x17,x30)
pub(package) const SYM_TLSDESC_ELF: u8 = 3; // ELF TLSDESC: ADRP+LDR+ADD+BLR (writes x0, clobbers x16,x17,x30)
pub(package) const SYM_RODATA: u8 = 4; // ADRP + ADD to internal rodata symbol

// Instruction flags (`MInst.fl`).
pub(package) const AIF_DEAD: u16 = 1;
pub(package) const AIF_FP: u16 = 2; // dst (or store src0) is FP/V register
pub(package) const AIF_VOLATILE: u16 = 4;
pub(package) const AIF_WFLAGS: u16 = 8; // writes NZCV
pub(package) const AIF_RFLAGS: u16 = 16; // reads NZCV
pub(package) const AIF_TIED: u16 = 32; // dst tied to src0
pub(package) const AIF_REMAT: u16 = 64; // pure rematerializable def
pub(package) const AIF_NO_COALESCE: u16 = 128; // copy across shrink-wrap boundary
pub(package) const AIF_EARLY_CLOB: u16 = 256; // reads interfere with dst and clob
pub(package) const AIF_SIGNED: u16 = 512; // sign-extending load (`ldrsb/ldrsh/ldrsw`)
pub(package) const AIF_64: u16 = 1024; // 64-bit GP (`sf=1`) or 128-bit Q vector
pub(package) const AIF_NO_LDP: u16 = 2048; // mark emitted load/store in `no_ldp`
pub(package) const AIF_POST_IDX: u16 = 4096; // post-indexed `AI_LOAD` / `AI_LDP` (`disp` = base increment)

// Block flags (`MBlock.flags`).
pub(package) const MBF_COLD: u16 = 1;
pub(package) const MBF_AFTER: u16 = 2; // shrink-wrap framed region (`cr.lv.after[lir_blk]`)
pub(package) const MBF_FLAGS_OUT: u16 = 4; // NZCV live out of block

/// A single pre-RA or post-RA ARM64 machine instruction.
pub(package) struct MInst {
    pub(package) op: u8,
    pub(package) sub: u8,
    pub(package) sz: u8, // byte width: 1/2/4/8/16
    pub(package) fl: u16,
    pub(package) dst: u32,
    pub(package) dst2: u32, // second write (for AI_LDP, etc.)
    pub(package) src0: u32,
    pub(package) src1: u32,
    pub(package) src2: u32,
    pub(package) base: u32, // memory base reg or MEM_* sentinel
    pub(package) idx: u32, // memory index reg
    pub(package) disp: i32, // byte offset / target block / sym idx / spill slot / len
    pub(package) imm_idx: u32, // template word (AI_RAW), imm_pool index, or side-table index
    pub(package) line_idx: u32, // debug line index (0 = none)
}

extend MInst as Copy {}

pub(package) const fn minit(op: u8, sz: u8) MInst {
    return MInst {
        op: op,
        sub: 0,
        sz: sz,
        fl: 0,
        dst: NO_REG,
        dst2: NO_REG,
        src0: NO_REG,
        src1: NO_REG,
        src2: NO_REG,
        base: NO_REG,
        idx: NO_REG,
        disp: 0,
        imm_idx: NO_REG,
        line_idx: 0,
    };
}

/// A basic block of `MirFn.insts[lo..hi]`.
pub(package) struct MBlock {
    pub(package) lo: u32,
    pub(package) hi: u32,
    pub(package) succ0: u32,
    pub(package) succ1: u32,
    pub(package) lir_blk: u32, // original LIR block index (NONE_BLK for split edge trampoline)
    pub(package) freq: u32,
    pub(package) loop_depth: u16,
    pub(package) flags: u16,
}

extend MBlock as Copy {}

/// Call / tailcall / const-thunk / tick-thunk side payload (`MirFn.calls[imm_idx]`).
pub(package) struct MirCall {
    pub(package) lir_sym: u32, // LIR Body.syms index (NONE if indirect or obj_sym direct)
    pub(package) obj_sym: u32, // pre-resolved ob::Obj symbol (NONE if resolve from lir_sym)
    pub(package) arg_mask: u64, // physical regs read as ABI arguments
    pub(package) ret_mask: u64, // physical regs written as ABI return values
    pub(package) clob_mask: u64, // exact physical regs clobbered (IPRA / preserve_most / ABI)
    pub(package) is_indirect: bool,
    pub(package) is_noret: bool,
    pub(package) is_term_noret: bool, // followed by O_UNREACHABLE or known noreturn name
    pub(package) is_pm: bool, // preserve_most call
    pub(package) is_const_thunk: bool, // returning const_call thunk (record in const_rels)
    pub(package) is_tick: bool, // safepoint tick thunk
    pub(package) got_ind: bool, // ELF -fno-plt external call via GOT
    pub(package) pkg_sym: u32, // Package symbol index for const_rels / IPRA
}

extend MirCall as Copy {}

/// Symbol reference payload (`MirFn.syms[disp]`).
pub(package) struct MirSym {
    pub(package) lir_sym: u32, // LIR Body.syms index (NONE when obj_sym is direct rodata)
    pub(package) obj_sym: u32, // direct ob::Obj symbol when lir_sym == NONE
    pub(package) addend: i32,
}

extend MirSym as Copy {}

/// Jump table payload (`MirFn.jtbls[imm_idx]`).
pub(package) struct MirJtbl {
    pub(package) lo_val: i64, // minimum case value (already subtracted if needed)
    pub(package) tgt_off: u32, // offset into `MirFn.jt_targets`
    pub(package) tgt_len: u32, // number of entries (`span`)
    pub(package) def_blk: u32, // default block index
}

extend MirJtbl as Copy {}

/// Atomic operation payload (`MirFn.atomics[imm_idx]`).
pub(package) struct MirAtomic {
    pub(package) op: u8, // O_ALOAD / O_ASTORE / O_ARMW / O_ACAS
    pub(package) rmw_op: u8, // ARMW_* sub-op
    pub(package) ord: u8, // memory ordering
    pub(package) ord_fail: u8, // CAS failure ordering
    pub(package) bytes: u8, // 1 / 2 / 4 / 8
    pub(package) has_lse: bool, // CPU has LSE (`ldadd`/`cas`/`swp`)
}

extend MirAtomic as Copy {}

/// Inline assembly payload (`MirFn.asms[imm_idx]`).
pub(package) struct MirAsm {
    pub(package) inst_id: u32,
    pub(package) nout: u32,
    pub(package) text_off: u32,
    pub(package) text_len: u32,
    pub(package) op_off: u32, // slice into `MirFn.asm_ops`
    pub(package) op_len: u32,
    pub(package) clob_mask: u64,
    pub(package) volatile: bool,
    pub(package) goto_off: u32, // slice into `MirFn.jt_targets` for asm goto labels
    pub(package) goto_len: u32,
}

extend MirAsm as Copy {}

/// Single inline-asm operand binding (`MirFn.asm_ops`).
pub(package) struct MirAsmOp {
    pub(package) kind: u8, // 0=reg-in, 1=reg-out, 2=reg-inout(tied), 3=imm, 4=mem
    pub(package) cls: u8, // gc::AK_GP / AK_FP / AK_MEM / AK_IMM
    pub(package) reg: u32, // virtual or fixed physical register (for kind 0/1/2/4)
    pub(package) ty: u8, // LIR type
    pub(package) mod_ch: u8, // modifier ('w'/'x'/'b'/'h'/'s'/'d'/'q'/0)
    pub(package) early_clob: bool,
    pub(package) imm: i64, // constant value (kind 3)
}

extend MirAsmOp as Copy {}

/// `@intrinsic` template payload (`MirFn.intrins[imm_idx]`).
pub(package) struct MirIntrin {
    pub(package) text_off: u32,
    pub(package) text_len: u32,
    pub(package) arg_mask: u64,
    pub(package) ret_mask: u64,
    pub(package) clob_mask: u64,
}

extend MirIntrin as Copy {}

/// `O_VAARG` payload (`MirFn.vaargs[imm_idx]`).
pub(package) struct MirVaArg {
    pub(package) bytes: u32,
    pub(package) align: u32,
    pub(package) is_fp: bool,
    pub(package) is_hfa: bool,
    pub(package) hfa_n: u8,
    pub(package) hfa_sz: u8,
    pub(package) ret_slot: i32, // stack slot offset if aggregate/in-mem (-1 if reg)
}

extend MirVaArg as Copy {}

/// Complete ARM64 virtual-register (and post-RA) MIR function.
pub(package) struct MirFn {
    pub(package) insts: Vector<MInst>,
    pub(package) blocks: Vector<MBlock>,
    pub(package) imm_pool: Vector<i64>,
    pub(package) calls: Vector<MirCall>,
    pub(package) syms: Vector<MirSym>,
    pub(package) jtbls: Vector<MirJtbl>,
    pub(package) jt_targets: Vector<u32>,
    pub(package) atomics: Vector<MirAtomic>,
    pub(package) asms: Vector<MirAsm>,
    pub(package) asm_ops: Vector<MirAsmOp>,
    pub(package) asm_text: String,
    pub(package) intrins: Vector<MirIntrin>,
    pub(package) vaargs: Vector<MirVaArg>,
    pub(package) nvregs: u32,
    pub(package) vreg_fp: Vector<bool>,
    pub(package) vreg_remat: Vector<bool>,
    pub(package) vreg_def: Vector<u32>,
    pub(package) vreg_size: Vector<u8>, // 8 or 16 bytes
    pub(package) vreg_no_csr: Vector<bool>, // shrink-wrap warm or 128-bit vec across calls
    pub(package) ret_mask: u64,
    pub(package) entry_mask: u64, // physical regs live-in at block 0
    pub(package) has_call: bool,
    pub(package) shrink_split: bool,
    pub(package) num_slots: u32,
    pub(package) slot_size: Vector<u8>,
    pub(package) slot_off: Vector<u32>,
    pub(package) spill_bytes: u32,
    pub(package) used_csr: u64,
}

extend MirFn {
    pub(package) fn new() Self {
        return Self {
            insts: Vector::<MInst>::new(),
            blocks: Vector::<MBlock>::new(),
            imm_pool: Vector::<i64>::new(),
            calls: Vector::<MirCall>::new(),
            syms: Vector::<MirSym>::new(),
            jtbls: Vector::<MirJtbl>::new(),
            jt_targets: Vector::<u32>::new(),
            atomics: Vector::<MirAtomic>::new(),
            asms: Vector::<MirAsm>::new(),
            asm_ops: Vector::<MirAsmOp>::new(),
            asm_text: String::new(),
            intrins: Vector::<MirIntrin>::new(),
            vaargs: Vector::<MirVaArg>::new(),
            nvregs: 0,
            vreg_fp: Vector::<bool>::new(),
            vreg_remat: Vector::<bool>::new(),
            vreg_def: Vector::<u32>::new(),
            vreg_size: Vector::<u8>::new(),
            vreg_no_csr: Vector::<bool>::new(),
            ret_mask: 0,
            entry_mask: 0,
            has_call: false,
            shrink_split: false,
            num_slots: 0,
            slot_size: Vector::<u8>::new(),
            slot_off: Vector::<u32>::new(),
            spill_bytes: 0,
            used_csr: 0,
        };
    }

    pub(package) fn clear(self: &mut Self) {
        self.insts.truncate(0);
        self.blocks.truncate(0);
        self.imm_pool.truncate(0);
        self.calls.truncate(0);
        self.syms.truncate(0);
        self.jtbls.truncate(0);
        self.jt_targets.truncate(0);
        self.atomics.truncate(0);
        self.asms.truncate(0);
        self.asm_ops.truncate(0);
        self.asm_text.truncate(0);
        self.intrins.truncate(0);
        self.vaargs.truncate(0);
        self.nvregs = 0;
        self.vreg_fp.truncate(0);
        self.vreg_remat.truncate(0);
        self.vreg_def.truncate(0);
        self.vreg_size.truncate(0);
        self.vreg_no_csr.truncate(0);
        self.ret_mask = 0;
        self.entry_mask = 0;
        self.has_call = false;
        self.shrink_split = false;
        self.num_slots = 0;
        self.slot_size.truncate(0);
        self.slot_off.truncate(0);
        self.spill_bytes = 0;
        self.used_csr = 0;
    }

    pub(package) fn new_vreg(self: &mut Self, fp: bool, sz: u8) u32 {
        let id = self.nvregs;
        self.nvregs += 1;
        self.vreg_fp.push(fp);
        self.vreg_remat.push(false);
        self.vreg_def.push(NO_REG);
        self.vreg_size.push(sz);
        self.vreg_no_csr.push(false);
        return VREG_BASE + id;
    }

    pub(package) fn add_imm(self: &mut Self, v: i64) u32 {
        let idx = self.imm_pool.len() as u32;
        self.imm_pool.push(v);
        return idx;
    }

    pub(package) fn add_sym(self: &mut Self, lir_sym: u32, obj_sym: u32, addend: i32) u32 {
        let idx = self.syms.len() as u32;
        self.syms.push(MirSym { lir_sym: lir_sym, obj_sym: obj_sym, addend: addend });
        return idx;
    }
}

/// Configuration passed from `a64gen::Gen` into `a64vmir_isel`, `greedy_ra`, and `a64vmir_emit`.
pub(package) struct MirCfg {
    pub(package) sym: u32,
    pub(package) apple: bool,
    pub(package) elf: bool,
    pub(package) pm: bool,
    pub(package) cold_fn: bool,
    pub(package) frameless: bool,
    pub(package) sp_args: bool,
    pub(package) sc_wide_self: bool,
    pub(package) cpu: Cpu,
    pub(package) max_align: u32,
    pub(package) out_size: u32,
    pub(package) tail_ok: bool,
    pub(package) opt_tail: bool,
    pub(package) far: bool,
    pub(package) wide_jt: bool,
    pub(package) verify: bool,
    pub(package) dit_on: bool,
    pub(package) va_save: u32,
}

extend MirCfg as Copy {}

/// Summary outputs from `a64vmir_emit::emit` consumed by `a64gen::Gen::finish`.
pub(package) struct MirOut {
    pub(package) called: bool,
    pub(package) warm_fall: bool,
    pub(package) used_fp_retaddr: bool,
    pub(package) used_csr: u64,
    pub(package) warm_csr: u64,
    pub(package) warm_uses_stack: bool,
    pub(package) spill_top: u32,
    pub(package) frame_bytes: u32,
}

extend MirOut as Copy {}

/// Reusable per-`Gen` scratch buffers for the ARM64 MIR + greedy RA pipeline.
pub(package) struct MirState {
    pub(package) mf: MirFn,
    pub(package) ra_fn: gra::RaFunc,
    pub(package) ra_res: gra::RaResult,
    pub(package) ra_sc: gra::RaScratch,
}

extend MirState {
    pub(package) fn new() Self {
        return Self {
            mf: MirFn::new(),
            ra_fn: gra::RaFunc::new(),
            ra_res: gra::RaResult::new(),
            ra_sc: gra::RaScratch::new(),
        };
    }
}

// ---- Physical/virtual register predicates ----

pub(package) const fn is_vreg(r: u32) bool {
    return r >= VREG_BASE && r < MEM_OUT;
}

pub(package) const fn is_phys(r: u32) bool {
    return r < VREG_BASE;
}

pub(package) const fn is_gp(r: u32) bool {
    return r < FP_BASE;
}

pub(package) const fn is_fp(r: u32) bool {
    return r >= FP_BASE && r < VREG_BASE;
}

pub(package) const fn is_reg_op(r: u32) bool {
    return r < MEM_OUT;
}

pub(package) const fn rbit(r: u32) u64 {
    return if r < VREG_BASE {
        1u64 << r as u64
    } else {
        0u64
    };
}

/// AAPCS64 GP callee-saved mask (`x19..x28`, bits 19..28).
pub(package) const GP_CALLEE: u64 = 0x1FF80000u64;
/// AAPCS64 FP callee-saved mask (`v8..v15`, bits 40..47 — low 64 bits preserved across calls).
pub(package) const FP_CALLEE: u64 = 0xFFu64 << 40;
/// Full 32-register NEON/FP pool (`v0..v31`, bits 32..63).
pub(package) const FP_ALL: u64 = 0xFFFFFFFF00000000u64;

/// Build `gra::RaConfig` for ARM64 scaled to `mf`'s entry (or shrink-wrap `after`) block frequency.
pub(package) const fn build_ra_config(mf: &MirFn, cfg: &MirCfg) gra::RaConfig {
    let mut base_freq: u32 = if mf.blocks.len() > 0 && mf.blocks[0].freq > 0 {
        mf.blocks[0].freq
    } else {
        1u32
    };
    if mf.shrink_split {
        for b in 0..mf.blocks.len() {
            if (mf.blocks[b].flags & MBF_AFTER) != 0 {
                let f = mf.blocks[b].freq;
                if f > 0 && f < base_freq {
                    base_freq = f;
                }
                break;
            }
        }
    }
    let csr_cost: u32 = if mf.has_call {
        base_freq.max(1)
    } else {
        (base_freq as u64 * 7u64 / 4u64).min(0xFFFFFFFFu64) as u32
    };
    // GP caller-saved: x0..x15 (+ x18 on non-Apple ELF). Never x16/x17 (IP0/IP1), x29 (FP), x30 (LR), x31 (SP).
    let gp_caller: u64 = 0xFFFFu64 | if cfg.elf && !cfg.apple {
        1u64 << 18
    } else {
        0u64
    };
    let gp_callee: u64 = GP_CALLEE;
    let gp_alloc: u64 = gp_caller | gp_callee;
    // FP/SIMD: all 32 registers v0..v31; v8..v15 are low-64b callee-saved (128-bit vregs crossing calls
    // are restricted to `fp_caller` via `vreg_no_csr`).
    let fp_alloc: u64 = FP_ALL;
    let fp_callee: u64 = FP_CALLEE;
    let fp_caller: u64 = fp_alloc & ~fp_callee;
    return gra::RaConfig {
        gp_alloc: gp_alloc,
        gp_caller: gp_caller,
        gp_callee: gp_callee,
        fp_alloc: fp_alloc,
        fp_caller: fp_caller,
        fp_callee: fp_callee,
        fp_base: FP_BASE as u8,
        csr_cost: csr_cost,
        csr_pair_free: true,
        allow_split: true,
        allow_remat: true,
        allow_fold: false,
    };
}
