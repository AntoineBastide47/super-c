// Frozen shared data contract for the pre-RA virtual-register x86-64 MIR (`target::x64mir`).
// Consumed by:
//   - `target::x64mir_isel`  (LIR -> virtual-register MirFn + pre-RA MachineLICM & scheduling)
//   - `codegen::greedy_ra`   (instruction-granular Greedy RA + coalescing + splitting + coloring)
//   - `target::x64mir_emit`  (RA edit application + post-RA MIR peepholes + `x64::Code` encoder)
//   - `tests::codegen::x64mir_test` (MIR semantic simulator oracle + x64asm decode checks)
import lir::ir as *;
import codegen::greedy_ra as gra;

pub(package) const NO_REG: u32 = gra::NO_REG; // 0xFFFFFFFF
pub(package) const VREG_BASE: u32 = gra::VREG_BASE; // 32 (0..15 GP, 16..31 XMM, 32+ vreg)
pub(package) const FP_BASE: u32 = 16; // physical XMM0..XMM15 = 16..31
pub(package) const NONE_BLK: u32 = 0xFFFFFFFF;

// Special memory base sentinels (`MInst.base`).
pub(package) const MEM_RSP: u32 = 0xFFFFFFFE; // `[rsp + disp]` (local stack slot; shifted if spills move below slots)
pub(package) const MEM_FB: u32 = 0xFFFFFFFD; // `[cfg.fb + disp]` (incoming stack arg, rebased by finish_in)
pub(package) const MEM_RIP: u32 = 0xFFFFFFFC; // `[rip + sym_pool[disp]]`
pub(package) const MEM_SPILL: u32 = 0xFFFFFFFB; // `[rsp + spill_base + slot_off[disp]]`
pub(package) const MEM_CONST: u32 = 0xFFFFFFFA; // `[rip + const_pool(imm_pool[imm_idx..])]`
pub(package) const MEM_OUT: u32 = 0xFFFFFFF9; // `[rsp + disp]` (outgoing call stack arg in `[0..out_size)`)

// Machine instruction opcodes (`MInst.op`).
pub(package) const MI_NOP: u8 = 0;
pub(package) const MI_COPY: u8 = 1; // pure reg-reg copy (GP or FP via MIF_FP); coalescable
pub(package) const MI_MOVI: u8 = 2; // dst = imm_pool[imm_idx] (or sign-ext disp); rematerializable
pub(package) const MI_MOVSX: u8 = 3; // dst = sign-extend src0 from sub bytes (1/2/4) to sz bytes
pub(package) const MI_MOVZX: u8 = 4; // dst = zero-extend src0 from sub bytes (1/2/4) to sz bytes
pub(package) const MI_MOVSX_M: u8 = 5; // dst = sign-extend [mem] from sub bytes to sz bytes
pub(package) const MI_MOVZX_M: u8 = 6; // dst = zero-extend [mem] from sub bytes to sz bytes
pub(package) const MI_LEA: u8 = 7; // dst = &[base + idx*scale + disp]; remat if base in {RSP,FB,RIP}
pub(package) const MI_SYMADDR: u8 = 8; // dst = address of sym_pool[disp] (RIP-rel or GOT); remat
pub(package) const MI_LOAD: u8 = 9; // dst = [mem] (sz bytes: 1/2/4/8; zero-ext for 1/2/4)
pub(package) const MI_STORE: u8 = 10; // [mem] = src0 (sz bytes: 1/2/4/8)
pub(package) const MI_STOREI: u8 = 11; // [mem] = imm32 (disp2 / imm_idx, sz bytes: 1/2/4/8)

// Two-address GP ALU (`sub` = x64::ADD/OR/ADC/SBB/AND/SUB/XOR/CMP).
pub(package) const MI_ALU_RR: u8 = 12; // dst(tied=src0) op= src1
pub(package) const MI_ALU_RI: u8 = 13; // dst(tied=src0) op= imm32 (from imm_idx)
pub(package) const MI_ALU_RM: u8 = 14; // dst(tied=src0) op= [mem]
pub(package) const MI_CMP_RR: u8 = 15; // flags = cmp(src0, src1)
pub(package) const MI_CMP_RI: u8 = 16; // flags = cmp(src0, imm32)
pub(package) const MI_CMP_RM: u8 = 17; // flags = cmp(src0, [mem])
pub(package) const MI_TEST_RR: u8 = 18; // flags = test(src0, src1)
pub(package) const MI_TEST_RI: u8 = 19; // flags = test(src0, imm32)
pub(package) const MI_TEST_RM: u8 = 20; // flags = test([mem], src0) (or imm32 if src0==NO_REG)

// Unary / Shifts / Mul / Div / Bit ops.
pub(package) const MI_UNARY: u8 = 21; // dst(tied=src0) = neg/not(src0) (`sub` = x64::NEG or x64::NOT)
pub(package) const MI_SHIFT_RI: u8 = 22; // dst(tied=src0) = shift(src0, imm8) (`sub` = x64::SHL/SHR/SAR/ROL/ROR)
pub(package) const MI_SHIFT_CL: u8 = 23; // dst(tied=src0) = shift(src0, rcx) (`sub` = x64::SHL/SHR/SAR/ROL/ROR)
pub(package) const MI_IMUL_RR: u8 = 24; // dst(tied=src0) *= src1
pub(package) const MI_IMUL_RM: u8 = 25; // dst(tied=src0) *= [mem]
pub(package) const MI_IMUL_RRI: u8 = 26; // dst = src0 * imm32 (3-address! NOT tied!)
pub(package) const MI_IDIV: u8 = 27; // fixed rax/rdx div/rem by src0 (`sub`: 0=udiv,1=sdiv,2=urem,3=srem)
pub(package) const MI_BIT: u8 = 28; // dst = bitop(src0) (`sub`: 0=clz,1=ctz,2=popcnt,3=bswap)

// Conditional ops.
pub(package) const MI_CMOV_RR: u8 = 29; // dst(tied=src0) = cc ? src1 : src0 (`sub` = x64::CC_*)
pub(package) const MI_CMOV_RM: u8 = 30; // dst(tied=src0) = cc ? [mem] : src0 (`sub` = x64::CC_*)
pub(package) const MI_SETCC: u8 = 31; // dst(u8/zero-ext u32) = cc (`sub` = x64::CC_*)

// Scalar Floating-point (XMM, `sz` = 4 for f32, 8 for f64).
pub(package) const MI_FP_LOAD: u8 = 32; // xmm dst = [mem] (4 or 8 bytes)
pub(package) const MI_FP_STORE: u8 = 33; // [mem] = xmm src0 (4 or 8 bytes)
pub(package) const MI_FP_MOVI: u8 = 34; // xmm dst = fp const from imm_pool[imm_idx] (4/8 bytes); remat
pub(package) const MI_FP_ALU_RR: u8 = 35; // xmm dst(tied=src0) op= xmm src1 (`sub`: 0=add,1=sub,2=mul,3=div,4=sqrt,5=neg)
pub(package) const MI_FP_ALU_RM: u8 = 36; // xmm dst(tied=src0) op= [mem] (`sub`: 0=add,1=sub,2=mul,3=div,4=sqrt)
pub(package) const MI_FP_CMP_RR: u8 = 37; // flags = ucomis{s,d}(src0, src1)
pub(package) const MI_FP_CMP_RM: u8 = 38; // flags = ucomis{s,d}(src0, [mem])
pub(package) const MI_FP_CVT: u8 = 39; // convert (`sub`: 0=si2f,1=ui2f,2=f2si,3=f2ui,4=f32to64,5=f64to32,6=gp2xmm,7=xmm2gp)

// Control flow & Calls.
pub(package) const MI_CALL: u8 = 40; // call calls[imm_idx] (src0 = indirect target if indirect, else NO_REG)
pub(package) const MI_JMP: u8 = 41; // unconditional jump to MBlock `disp`
pub(package) const MI_JCC: u8 = 42; // conditional jump `sub` (x64::CC_*) to MBlock `disp`
pub(package) const MI_JTBL: u8 = 43; // indexed jump table jtbls[imm_idx] via src0
pub(package) const MI_RET: u8 = 44; // jump to epilogue (or fallthrough); reads ABI return regs in `clob` field
pub(package) const MI_TAILCALL: u8 = 45; // sibling tail call calls[imm_idx] (src0 = indirect target if indirect)
pub(package) const MI_TRAP: u8 = 46; // ud2

// Explicit spill load/store inserted during RA edit application.
pub(package) const MI_SPILL_ST: u8 = 47; // [rsp + spill_base + slot_off[disp]] = src0 (GP or FP via MIF_FP)
pub(package) const MI_SPILL_LD: u8 = 48; // dst = [rsp + spill_base + slot_off[disp]] (GP or FP via MIF_FP)

// Atomics & memory barriers.
pub(package) const MI_FENCE: u8 = 49; // mfence
pub(package) const MI_ATOMIC: u8 = 50; // atomic RMW/CAS (`sub`: AT_*)

// 3-address BMI1/BMI2 GP ops (NOT tied!): `dst = op(src0, src1)`.
// `sub`: x64::SHL (shlx), x64::SHR (shrx), x64::SAR (sarx), or SHX_ANDN (`~src0 & src1`).
pub(package) const MI_SHX: u8 = 51;
pub(package) const SHX_ANDN: u8 = 10;

// Bit test (`CF = bit(src0, bit)`; register-only, non-destructive, no fixed `%rcx`).
pub(package) const MI_BT_RR: u8 = 52; // flags(CF) = bt(src0, src1)
pub(package) const MI_BT_RI: u8 = 53; // flags(CF) = bt(src0, imm8)

// Scalar FMA, system ops, stack canary store, and inline asm / intrinsics.
pub(package) const MI_FMA: u8 = 54; // xmm dst(tied=src0) = src1 * base + src0 (`sz`: 4=f32, 8=f64)
pub(package) const MI_SYS: u8 = 55; // system instruction (`sub` = ir::SYS_*)
pub(package) const MI_CANARY_ST: u8 = 56; // [rsp + disp] = stack canary guard (clobbers R11)
pub(package) const MI_ASM: u8 = 57; // inline asm / intrinsic (`imm_idx` -> `asms[imm_idx]`)
pub(package) const MI_SIMD: u8 = 58; // hardware SSE/AVX2/AVX-512 SIMD op (`imm_idx` -> `simds[imm_idx]`)
pub(package) const MI_RMW_MR: u8 = 59; // `[mem] op= src0` (`sub` = x64::ADD/OR/AND/SUB/XOR)
pub(package) const MI_RMW_MI: u8 = 60; // `[mem] op= imm32` (`sub` = x64::ADD/OR/AND/SUB/XOR)

// Structured hardware SIMD sub-kinds (`MirSimd.kind`).
pub(package) const MS_VEC_BIN: u8 = 1; // register vector arith/bitwise/shift/mul/mulh (8/16/32/64B)
pub(package) const MS_VEC_FMA: u8 = 2; // register vector FMA (f32/f64, 8/16/32/64B)
pub(package) const MS_VCMP: u8 = 3; // register vector compare -> vector mask (8/16/32/64B)
pub(package) const MS_VSEL: u8 = 4; // register vector select by vector mask (8/16/32/64B)
pub(package) const MS_SPLAT: u8 = 5; // scalar -> vector splat (8/16/32/64B)
pub(package) const MS_VINSERT: u8 = 6; // vector lane insert (8/16/32/64B, int/float)
pub(package) const MS_VEXTRACT: u8 = 7; // vector lane extract (8/16/32/64B, int/float)
pub(package) const MS_VZIP: u8 = 8; // O_VZIPLO / O_VZIPHI (8/16/32/64B)
pub(package) const MS_VUNZIP: u8 = 9; // O_VUNZIP (8/16/32/64B)
pub(package) const MS_VCONV: u8 = 10; // vector conversions (sext/zext/trunc/i2f/f2i/fext/ftrunc)
pub(package) const MS_VSUMW: u8 = 11; // O_VSUMW widening sum (16/32/64B)
pub(package) const MS_VMULW: u8 = 12; // O_VMULW widening mul (16/32/64B)
pub(package) const MS_VDOT: u8 = 13; // O_VDOT dot product (16/32/64B)
pub(package) const MS_VOP_MASK: u8 = 14; // O_VOP SR_MASK -> GP bitmask (8/16/32/64B)
pub(package) const MS_VOP_CHOOSE: u8 = 15; // O_VOP SR_CHOOSE by GP bitmask (8/16/32/64B)
pub(package) const MS_VOP_REDUCE: u8 = 16; // O_VOP SR_REDUCE -> scalar GP/FP (8/16/32/64B)
pub(package) const MS_VOP_HALF: u8 = 17; // O_VOP SR_HALF / SR_CONCAT (16B<->32B, 32B<->64B)
pub(package) const MS_VOP_IDIOM: u8 = 18; // O_VOP idioms (min/max/sat/absd/abs/round/bswap/clz/tbl/perm/slide)
pub(package) const MS_VOP_MASKED_MEM: u8 = 19; // O_VOP masked load/store/gather (AVX-512, front_*, mask_const, gather)
pub(package) const MS_VEC_BIN_MEM: u8 = 20; // vector binary op with memory or RIP-const RHS (`[mem]` / `MEM_CONST`)
pub(package) const MS_PTEST: u8 = 21; // SSE4.1 `ptest` / AVX `vptest` setting ZF iff vector is all-zero
pub(package) const MS_VCMP_MEM: u8 = 22; // vector float compare with memory RHS (`vcmpps`/`vcmppd`/`cmpps`/`cmppd`)
pub(package) const MS_SPLAT_MEM: u8 = 23; // AVX2/AVX-512 memory-source `vbroadcastss`/`vbroadcastsd`
pub(package) const MS_VEC_BIN_BCST: u8 = 24; // AVX-512 EVEX `{1to16}`/`{1to8}` broadcast-folded float binary op
pub(package) const MS_K1_CMP: u8 = 25; // AVX-512 `vpcmp*`/`vcmp*` setting opmask `k1` for reuse across masked ops

// Atomic sub-codes (`MI_ATOMIC.sub`).
pub(package) const AT_XCHG: u8 = 0; // xchg [mem], dst (tied=src0)
pub(package) const AT_XADD: u8 = 1; // lock xadd [mem], dst (tied=src0)
pub(package) const AT_CAS: u8 = 2; // lock cmpxchg [mem], src0 (fixed RAX in/out, sets ZF)
pub(package) const AT_LOCK_ADD: u8 = 3; // lock add [mem], src0 (dead old value)
pub(package) const AT_LOCK_SUB: u8 = 4; // lock sub [mem], src0 (dead old value)
pub(package) const AT_LOCK_AND: u8 = 5; // lock and [mem], src0 (dead old value)
pub(package) const AT_LOCK_OR: u8 = 6; // lock or [mem], src0 (dead old value)
pub(package) const AT_LOCK_XOR: u8 = 7; // lock xor [mem], src0 (dead old value)

// Bit op sub-codes (`MI_BIT.sub`).
pub(package) const BIT_CLZ: u8 = 0;
pub(package) const BIT_CTZ: u8 = 1;
pub(package) const BIT_POPCNT: u8 = 2;
pub(package) const BIT_BSWAP: u8 = 3;
pub(package) const BIT_BLSR: u8 = 4; // BMI1 blsr: dst = src0 & (src0 - 1)
pub(package) const BIT_BLSMSK: u8 = 5; // BMI1 blsmsk: dst = src0 ^ (src0 - 1)
pub(package) const BIT_BLSI: u8 = 6; // BMI1 blsi: dst = src0 & -src0
pub(package) const BIT_RORX: u8 = 7; // BMI2 rorx: dst = ror(src0, disp) (no flags)
pub(package) const BIT_BSF: u8 = 8; // bsf: dst = lowest set bit index of nonzero src0
pub(package) const BIT_BSR: u8 = 9; // bsr: dst = highest set bit index of nonzero src0
pub(package) const BIT_CLZ_NZ: u8 = 10; // bsr + xor (bits-1): clz of nonzero src0 without zero check
pub(package) const BIT_HI8: u8 = 11; // (src0 >> 8) & 0xFF (`movzx dst, rh` when src0 < 4)
pub(package) const BIT_BTC_RI: u8 = 12; // btc dst, imm8 (flip single bit `disp`, tied dst == src0)

// Div/rem/wide-mul sub-codes (`MI_IDIV.sub`).
pub(package) const DIV_UDIV: u8 = 0;
pub(package) const DIV_SDIV: u8 = 1;
pub(package) const DIV_UREM: u8 = 2;
pub(package) const DIV_SREM: u8 = 3;
pub(package) const DIV_UMUL: u8 = 4; // unsigned `mul r64`: RDX:RAX = RAX * src0, CF=OF=(RDX!=0)
pub(package) const DIV_SMUL: u8 = 5; // signed `imul r64`: RDX:RAX = sext(RAX) * sext(src0), sets CF/OF

// FP ALU sub-codes (`MI_FP_ALU_*.sub`).
pub(package) const FP_ADD: u8 = 0;
pub(package) const FP_SUB: u8 = 1;
pub(package) const FP_MUL: u8 = 2;
pub(package) const FP_DIV: u8 = 3;
pub(package) const FP_SQRT: u8 = 4;
pub(package) const FP_NEG: u8 = 5;
pub(package) const FP_PCMPEQB: u8 = 6; // SSE2 pcmpeqb xmm_dst, xmm_src1 (16B u8x16 lane equality)
pub(package) const FP_PMINUB: u8 = 7; // SSE2 pminub xmm_dst, xmm_src1 (16B u8x16 unsigned min)
pub(package) const FP_PAND: u8 = 8; // SSE2 pand xmm_dst, xmm_src1 (16B bitwise AND)
pub(package) const FP_POR: u8 = 9; // SSE2 por xmm_dst, xmm_src1 (16B bitwise OR)
pub(package) const FP_PXOR: u8 = 10; // SSE2 pxor xmm_dst, xmm_src1 (16B bitwise XOR)
pub(package) const FP_PANDN: u8 = 11; // SSE2 pandn xmm_dst, xmm_src1 (~dst & src1)
pub(package) const FP_PADDB: u8 = 12; // SSE2 paddb xmm_dst, xmm_src1
pub(package) const FP_PADDW: u8 = 13; // SSE2 paddw xmm_dst, xmm_src1
pub(package) const FP_PADDD: u8 = 14; // SSE2 paddd xmm_dst, xmm_src1
pub(package) const FP_PADDQ: u8 = 15; // SSE2 paddq xmm_dst, xmm_src1
pub(package) const FP_PSUBB: u8 = 16; // SSE2 psubb xmm_dst, xmm_src1
pub(package) const FP_PSUBW: u8 = 17; // SSE2 psubw xmm_dst, xmm_src1
pub(package) const FP_PSUBD: u8 = 18; // SSE2 psubd xmm_dst, xmm_src1
pub(package) const FP_PSUBQ: u8 = 19; // SSE2 psubq xmm_dst, xmm_src1
pub(package) const FP_PCMPEQW: u8 = 20; // SSE2 pcmpeqw xmm_dst, xmm_src1
pub(package) const FP_PCMPEQD: u8 = 21; // SSE2 pcmpeqd xmm_dst, xmm_src1
pub(package) const FP_PCMPGTB: u8 = 22; // SSE2 pcmpgtb xmm_dst, xmm_src1
pub(package) const FP_PCMPGTW: u8 = 23; // SSE2 pcmpgtw xmm_dst, xmm_src1
pub(package) const FP_PCMPGTD: u8 = 24; // SSE2 pcmpgtd xmm_dst, xmm_src1
pub(package) const FP_PMAXUB: u8 = 25; // SSE2 pmaxub xmm_dst, xmm_src1
pub(package) const FP_PMINSW: u8 = 26; // SSE2 pminsw xmm_dst, xmm_src1
pub(package) const FP_PMAXSW: u8 = 27; // SSE2 pmaxsw xmm_dst, xmm_src1
pub(package) const FP_PACKSSWB: u8 = 28; // SSE2 packsswb xmm_dst, xmm_src1
pub(package) const FP_PSLLW_I: u8 = 29; // SSE2 psllw xmm_dst, imm8 (`disp`)
pub(package) const FP_PSRLW_I: u8 = 30; // SSE2 psrlw xmm_dst, imm8 (`disp`)
pub(package) const FP_PSRAW_I: u8 = 31; // SSE2 psraw xmm_dst, imm8 (`disp`)
pub(package) const FP_PSLLD_I: u8 = 32; // SSE2 pslld xmm_dst, imm8 (`disp`)
pub(package) const FP_PSRLD_I: u8 = 33; // SSE2 psrld xmm_dst, imm8 (`disp`)
pub(package) const FP_PSRAD_I: u8 = 34; // SSE2 psrad xmm_dst, imm8 (`disp`)
pub(package) const FP_PSLLQ_I: u8 = 35; // SSE2 psllq xmm_dst, imm8 (`disp`)
pub(package) const FP_PSRLQ_I: u8 = 36; // SSE2 psrlq xmm_dst, imm8 (`disp`)
pub(package) const FP_PSHUFD: u8 = 37; // SSE2 pshufd xmm_dst, xmm_src0, imm8 (`disp`, non-tied)
pub(package) const FP_PSHUFLW: u8 = 38; // SSE2 pshuflw xmm_dst, xmm_src0, imm8 (`disp`, non-tied)
pub(package) const FP_PINSR: u8 = 39; // pinsrb/w/d/q xmm_dst(tied src0), gp_src1, imm8 (`disp`, lane bytes `sz`)
pub(package) const FP_ABS: u8 = 40; // scalar fabs/fabsf (clear sign bit, tied src0)
pub(package) const FP_ROUND: u8 = 41; // scalar round/roundf (SSE4.1 roundss/roundsd away-from-zero, tied src0)
pub(package) const FP_PUNPCKLQDQ: u8 = 42; // SSE2 punpcklqdq xmm_dst, xmm_src1 (lo64 | hi64<<64)
pub(package) const FP_PSRLDQ_I: u8 = 43; // SSE2 psrldq xmm_dst(tied src0), imm8 (byte shift right)

// FP Convert sub-codes (`MI_FP_CVT.sub`).
pub(package) const CVT_SI2F: u8 = 0; // GP (src_sz in `scale`) -> XMM (`sz`)
pub(package) const CVT_UI2F: u8 = 1; // unsigned GP (`scale`) -> XMM (`sz`)
pub(package) const CVT_F2SI: u8 = 2; // XMM (`scale`) -> signed GP (`sz`)
pub(package) const CVT_F2UI: u8 = 3; // XMM (`scale`) -> unsigned GP (`sz`)
pub(package) const CVT_F32_F64: u8 = 4;
pub(package) const CVT_F64_F32: u8 = 5;
pub(package) const CVT_GP_XMM: u8 = 6; // bitcast GP -> XMM (4/8 bytes)
pub(package) const CVT_XMM_GP: u8 = 7; // bitcast XMM -> GP (4/8 bytes)
pub(package) const CVT_SPLAT_GP: u8 = 8; // splat GP (1/2/4/8-byte lane in `sz`/`scale`) -> 16B XMM
pub(package) const CVT_SPLAT_FP: u8 = 9; // splat XMM (4/8-byte lane in `sz`/`scale`) -> 16B XMM
pub(package) const CVT_PMOVMSKB: u8 = 10; // SSE2 pmovmskb dst_gp, src0_xmm (16-bit byte sign mask)
pub(package) const CVT_MOVMSKPS: u8 = 11; // SSE2 movmskps dst_gp, src0_xmm (4-bit dword sign mask)
pub(package) const CVT_MOVMSKPD: u8 = 12; // SSE2 movmskpd dst_gp, src0_xmm (2-bit qword sign mask)
pub(package) const CVT_VEXTRACT: u8 = 13; // pextrb/w/d/q dst_gp, src0_xmm, imm8 (`disp`, lane bytes `sz`)
pub(package) const CVT_HTOF: u8 = 14; // F16C vcvtph2ps: GP u16 (`src0`) -> XMM f32 (`dst`)
pub(package) const CVT_FTOH: u8 = 15; // F16C vcvtps2ph: XMM f32 (`src0`) -> GP u16 (`dst`)

// Instruction flags (`MInst.fl`).
pub(package) const MIF_TIED: u16 = 1; // dst tied to src0 (two-address)
pub(package) const MIF_FP: u16 = 2; // operates on XMM registers (16..31)
pub(package) const MIF_REMAT: u16 = 4; // pure rematerializable definition
pub(package) const MIF_DEAD: u16 = 8; // deleted by optimization
pub(package) const MIF_VOLATILE: u16 = 16; // memory barrier / volatile load or store
pub(package) const MIF_WFLAGS: u16 = 32; // writes EFLAGS
pub(package) const MIF_RFLAGS: u16 = 64; // reads EFLAGS
pub(package) const MIF_GOT: u16 = 128; // MI_SYMADDR loads through GOT (`R_REX_GOTPCRELX`)
pub(package) const MIF_UNSIGNED: u16 = 256; // unsigned overflow/check hint
pub(package) const MIF_SPILL_FOLDED: u16 = 512; // memory operand came from RA spill folding
pub(package) const MIF_NO_COALESCE: u16 = 1024; // copy across shrink-wrap boundary; do not coalesce in RA
pub(package) const MIF_EARLY_CLOB: u16 = 2048; // reads interfere with dst and clob (early-clobber)
pub(package) const MIF_YMM_CALL: u16 = 4096; // call passes/returns YMM/ZMM; skip pre-call vzeroupper
pub(package) const MBF_AFTER: u16 = 0x8000; // MBlock in shrink-wrap `after` region (post-prologue)
pub(package) const MBF_FLAGS_OUT: u16 = 0x4000; // EFLAGS live out of MBlock to a successor

/// Compact x86-64 MIR instruction (virtual or physical registers).
pub(package) struct MInst {
    pub(package) op: u8,
    pub(package) sz: u8, // operand byte width: 1, 2, 4, 8, 16
    pub(package) sub: u8, // sub-opcode (x64::ADD.., x64::CC_*, FP_*, CVT_*, BIT_*, DIV_*)
    pub(package) scale: u8, // index shift 0..3 (or source width for MI_FP_CVT)
    pub(package) fl: u16, // MIF_* bitmask
    pub(package) line_idx: u16, // optional debug line index (0 = none)
    pub(package) dst: u32, // destination reg (0..31 phys, 32+ vreg, NO_REG none)
    pub(package) src0: u32, // source 0 reg (or store value, or call indirect target)
    pub(package) src1: u32, // source 1 reg
    pub(package) base: u32, // memory base reg (or MEM_RSP / MEM_FB / MEM_RIP / MEM_SPILL / NO_REG)
    pub(package) idx: u32, // memory index reg (or NO_REG)
    pub(package) disp: i32, // memory displacement / jump target MBlock / spill slot / sym_pool idx
    pub(package) imm_idx: u32, // index into imm_pool / calls / jtbls (or inline u32)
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

/// One basic block in `MirFn` (instructions live in `insts[lo..hi]`).
pub(package) struct MBlock {
    pub(package) lo: u32,
    pub(package) hi: u32,
    pub(package) succ0: u32, // primary successor MBlock (or NONE_BLK)
    pub(package) succ1: u32, // secondary/fallthrough successor MBlock (or NONE_BLK)
    pub(package) lir_blk: u32, // originating LIR block index (or NONE_BLK for split trampoline)
    pub(package) freq: u32, // execution weight from Live::freq
    pub(package) loop_depth: u16,
    pub(package) flags: u16,
}

extend MBlock as Copy {}

/// Call-site metadata (`MirFn.calls[imm_idx]`).
pub(package) struct MirCall {
    pub(package) sym: u32, // LIR body sym index (NONE if indirect or ext_kind != 0)
    pub(package) ext_kind: u8, // 0=LIR sym, 1=memcpy, 2=memset, 3=memmove, 4=__sc_panic, 5..8=__sc_tk.{pre_gp,both_gp,pre,both}
    pub(package) is_indirect: bool,
    pub(package) is_tail: bool,
    pub(package) is_noret: bool,
    pub(package) has_al: bool,
    pub(package) al_count: u8,
    pub(package) arg_mask: u64, // physical regs read as call args (0..15 GP, 16..31 XMM)
    pub(package) ret_mask: u64, // physical regs written as call returns
    pub(package) clob_mask: u64, // physical regs clobbered across call
}

extend MirCall as Copy {}

/// Jump-table metadata (`MirFn.jtbls[imm_idx]`).
pub(package) struct MirJtbl {
    pub(package) tgt_lo: u32,
    pub(package) tgt_len: u32,
    pub(package) def_blk: u32,
}

extend MirJtbl as Copy {}

/// Symbol reference entry (`MirFn.syms[idx]`).
pub(package) struct MirSym {
    pub(package) lir_sym: u32, // index into LIR Body.syms (or NONE for rodata/internal)
    pub(package) addend: i32,
    pub(package) is_got: bool,
}

extend MirSym as Copy {}

/// Inline assembly / `@intrinsic` payload (`MirFn.asms[imm_idx]`).
pub(package) struct MirAsm {
    pub(package) text: String,
    pub(package) in_mask: u64,
    pub(package) out_mask: u64,
    pub(package) clob_mask: u64,
}

/// Hardware SSE/AVX2/AVX-512 SIMD operation payload (`MirFn.simds[imm_idx]`).
pub(package) struct MirSimd {
    pub(package) kind: u8, // MS_*
    pub(package) ty: u8, // result LIR type
    pub(package) src_ty: u8, // primary operand LIR type
    pub(package) src_ty2: u8, // secondary operand LIR type
    pub(package) aux: u32, // LIR op / condition / lane / vop code + flags
    pub(package) clob: u64, // physical scratch registers clobbered during emission
    pub(package) imm0: u64, // constant payload 0 (mask / shift / perm / word0)
    pub(package) imm1: u64, // constant payload 1 (perm / word1)
    pub(package) w_lo: u32, // optional index into `MirFn.imm_pool`
    pub(package) w_len: u16, // word count in `MirFn.imm_pool`
}

extend MirSimd as Copy {}

/// Complete x86-64 MIR function (reusable across bodies via `clear()`).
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
    pub(package) vreg_vec_sz: Vector<u8>, // 0=scalar, 8/16/32/64=vector reg bytes
    pub(package) vreg_remat: Vector<bool>,
    pub(package) vreg_def: Vector<u32>, // defining MInst index (NO_REG if multi-def)
    pub(package) ret_mask: u64, // physical regs live on MI_RET
    pub(package) called: bool, // body contains any call
    pub(package) has_fp: bool,
    pub(package) uses_ymm: bool, // body holds 32B/64B YMM/ZMM register (needs vzeroupper)
    pub(package) uses_zmm: bool, // body holds 64B ZMM register
    pub(package) va_save_off: i32, // SysV variadic register save area offset from rsp (-1 if none)
    pub(package) spill_base: u32, // start offset of RA spill slots from rsp
    pub(package) spill_bytes: u32, // total spill bytes assigned by RA
    pub(package) frame_bytes: u32, // total local+spill frame bytes when spills precede locals (0 = spill_base + spill_bytes)
    pub(package) slot_off: Vector<u32>, // per RA spill slot, byte offset from spill_base
    pub(package) used_csr: u64, // callee-saved regs written by RA
    pub(package) shrink_split: bool, // warm/after partition split for CSR-free warm region
    pub(package) max_slot_align: u32, // max alignment requested by ISel/RA stack slots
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

/// Target/function configuration passed from `x64gen::Gen::func_body`.
pub(package) struct MirCfg {
    pub(package) sym: u32,
    pub(package) win: bool,
    pub(package) sc_self: bool,
    pub(package) sc_wide_self: bool,
    pub(package) pm: bool,
    pub(package) omit_fp: bool,
    pub(package) avx: bool,
    pub(package) cpu: Cpu,
    pub(package) fb: u8,
    pub(package) max_align: u32,
    pub(package) out_size: u32,
    pub(package) tail_ok: bool,
    pub(package) opt_tail: bool,
    pub(package) verify: bool,
}

extend MirCfg as Copy {}

/// Output summary populated when MIR compilation succeeds.
pub(package) struct MirOut {
    pub(package) called: bool,
    pub(package) has_ind_call: bool,
    pub(package) uses_ymm: bool,
    pub(package) warm_fall: bool,
    pub(package) stop: u32,
    pub(package) used_csr: u64,
    pub(package) warm_csr: u64,
    pub(package) spill_top: u32,
    pub(package) frame_bytes: u32,
    pub(package) max_slot_align: u32,
}

extend MirOut as Copy {}

/// Reusable scratch buffers kept on `x64gen::Gen` across bodies.
pub(package) struct MirScratch {
    pub(package) mf: MirFn,
    pub(package) ra_fn: gra::RaFunc,
    pub(package) ra_res: gra::RaResult,
}

extend MirScratch {
    pub(package) fn new() Self {
        return Self { mf: MirFn::new(), ra_fn: gra::RaFunc::new(), ra_res: gra::RaResult::new() };
    }
}

/// Build `gra::RaConfig` for x86-64 scaled to `mf`'s entry block frequency.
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
    // All 14-15 GP registers allocatable (rax..r15 minus rsp, minus rbp when !omit_fp, minus r15 on Win64 when max_align > 16).
    let no_rsp: u64 = 0xFFFFu64 & ~(1u64 << 4); // bits 0..15 except rsp(4)
    let mut gp_alloc = if cfg.omit_fp {
        no_rsp
    } else {
        no_rsp & ~(1u64 << 5) // exclude rbp(5)
    };
    if cfg.win && (cfg.max_align > 16 || mf.asms.len() != 0) {
        gp_alloc &= ~(1u64 << 15);
    }
    // Win64: caller-saved GP = rax(0), rcx(1), rdx(2), r8(8), r9(9), r10(10), r11(11) = 7 regs.
    // SysV:  caller-saved GP = rax(0), rcx(1), rdx(2), rsi(6), rdi(7), r8..r11(8..11) = 9 regs.
    let gp_caller: u64 = if cfg.win {
        0x0F07u64
    } else {
        0x0FC7u64
    } & gp_alloc;
    let gp_callee: u64 = gp_alloc & ~gp_caller;
    // All 16 XMM registers (bits 16..31), plus upper 16 XMM16..XMM31 (bits 32..47) under AVX-512
    // when no inline asm constrains encodings to low 16.
    let fp_hi: u64 = if cfg.cpu.vector >= 64 && mf.asms.len() == 0 {
        0xFFFF00000000u64
    } else {
        0u64
    };
    let fp_alloc: u64 = 0xFFFF0000u64 | fp_hi;
    // Win64: xmm0..xmm5 and xmm16..xmm31 caller-saved, xmm6..xmm15 callee-saved (bits 22..31).
    // Even when `mf.uses_ymm` is true, Win64 functions MUST save/restore the low 128 bits of
    // xmm6..xmm15 in prologue/epilogue (`fp_callee = 0xFFC00000`); calls inside `uses_ymm`
    // functions separately clobber `0xFFFFFFFF0000` so YMM/ZMM values are never live across calls.
    // SysV:  all xmm0..xmm31 caller-saved.
    let fp_caller: u64 = if cfg.win {
        0x003F0000u64 | fp_hi
    } else {
        fp_alloc
    };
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
        allow_split: true,
        allow_remat: true,
        allow_fold: true,
    };
}
