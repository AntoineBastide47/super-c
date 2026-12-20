// The x86-64 instruction encoder: one function per instruction form, each appending its bytes to a code
// buffer. Registers are numbers: rax 0, rcx 1, rdx 2, rbx 3, rsp 4, rbp 5, rsi 6, rdi 7, r8..r15 8..15;
// xmm0..xmm15 are 0..15 in the vector forms. `sz` is an operand size in bytes: 1, 2, 4 or 8. A memory
// operand is a base register (or RIP), an optional index scaled by 1, 2, 4 or 8, and a 32-bit
// displacement; a RIP-relative one leaves its displacement for a relocation (`Mem::rip`, `Code.rip_at`).

import ast::ast as ast;

/// Relocation kinds (`codegen::obj::ORel.kind`): a 32-bit PC-relative field (its addend counts from the
/// field: -4 and less), a call through the PLT, the address slot of a symbol in the GOT (relaxable), the
/// thread-local general-dynamic descriptor, a 64-bit absolute address, (COFF) a 32-bit offset from
/// the start of the target's section (a thread-local's offset in the thread's block), and (ELF) a
/// thread-local's 32-bit offset from the thread pointer (local-exec).
pub(package) const R_PC32: u8 = 1;
pub(package) const R_PLT32: u8 = 2;
pub(package) const R_GOTPCRELX: u8 = 3;
pub(package) const R_REX_GOTPCRELX: u8 = 4;
pub(package) const R_TLSGD: u8 = 5;
pub(package) const R_ABS64: u8 = 6;
pub(package) const R_SECREL: u8 = 7;
pub(package) const R_TPOFF32: u8 = 8;

pub(package) const RAX: u8 = 0;
pub(package) const RCX: u8 = 1;
pub(package) const RDX: u8 = 2;
pub(package) const RBX: u8 = 3;
pub(package) const RSP: u8 = 4;
pub(package) const RBP: u8 = 5;
pub(package) const RSI: u8 = 6;
pub(package) const RDI: u8 = 7;
pub(package) const R8: u8 = 8;
pub(package) const R9: u8 = 9;
pub(package) const R10: u8 = 10;
pub(package) const R11: u8 = 11;
pub(package) const R12: u8 = 12;
pub(package) const R13: u8 = 13;

/// No register (a memory operand without an index), and the RIP base.
pub(package) const NOREG: u8 = 0xFF;
pub(package) const RIP: u8 = 0xFE;
/// The incoming frame as a base: rsp plus a distance the frame's size gives once known. Its operands encode
/// as rsp + a 32-bit displacement, whose positions `Code.in_at` lists for `Code::rebase`.
pub(package) const IN: u8 = 0xF4;

// Condition codes (the low nibble of Jcc, SETcc, CMOVcc).
pub(package) const CC_O: u32 = 0;
pub(package) const CC_NO: u32 = 1;
pub(package) const CC_B: u32 = 2; // below (CF)
pub(package) const CC_AE: u32 = 3;
pub(package) const CC_E: u32 = 4;
pub(package) const CC_NE: u32 = 5;
pub(package) const CC_BE: u32 = 6;
pub(package) const CC_A: u32 = 7;
pub(package) const CC_S: u32 = 8;
pub(package) const CC_NS: u32 = 9;
pub(package) const CC_P: u32 = 10;
pub(package) const CC_NP: u32 = 11;
pub(package) const CC_L: u32 = 12;
pub(package) const CC_GE: u32 = 13;
pub(package) const CC_LE: u32 = 14;
pub(package) const CC_G: u32 = 15;

/// The opposite condition.
pub(package) const fn invert(cc: u32) u32 {
    return cc ^ 1;
}

// ALU operations of the `00..3F` group: the ModRM reg field of `81 /n` and `83 /n`.
pub(package) const ADD: u32 = 0;
pub(package) const OR: u32 = 1;
pub(package) const ADC: u32 = 2;
pub(package) const SBB: u32 = 3;
pub(package) const AND: u32 = 4;
pub(package) const SUB: u32 = 5;
pub(package) const XOR: u32 = 6;
pub(package) const CMP: u32 = 7;

// The `F7` group: the ModRM reg field.
pub(package) const NOT: u32 = 2;
pub(package) const NEG: u32 = 3;
pub(package) const MUL: u32 = 4;
pub(package) const IMUL1: u32 = 5;
pub(package) const DIV: u32 = 6;
pub(package) const IDIV: u32 = 7;

// Shifts: the ModRM reg field of `C1`, `D3`.
pub(package) const ROL: u32 = 0;
pub(package) const ROR: u32 = 1;
pub(package) const SHL: u32 = 4;
pub(package) const SHR: u32 = 5;
pub(package) const SAR: u32 = 7;
/// The BMI1 `bls` kinds (the ModRM.reg digit).
pub(package) const BLSR: u8 = 1;
pub(package) const BLSMSK: u8 = 2;
pub(package) const BLSI: u8 = 3;

/// A memory operand: `base` + `index` << `scale` + `disp`; `base` RIP for a RIP-relative one.
pub(package) struct Mem {
    pub(package) base: u8,
    pub(package) index: u8,
    pub(package) scale: u8,
    pub(package) disp: i32,
}

extend Mem as Copy {}

/// `base` + `disp`.
pub(package) const fn at(base: u8, disp: i32) Mem {
    return Mem { base: base, index: NOREG, scale: 0, disp: disp };
}

/// `base` + `index` << `scale` + `disp`.
pub(package) const fn ix(base: u8, index: u8, scale: u8, disp: i32) Mem {
    return Mem { base: base, index: index, scale: scale, disp: disp };
}

/// RIP-relative, its displacement 0 for a relocation.
pub(package) const fn rip() Mem {
    return Mem { base: RIP, index: NOREG, scale: 0, disp: 0 };
}

/// Absolute 32-bit displacement (`[disp32]` via SIB base=5, index=none), 0 for a relocation (e.g. `fs:[TPOFF32]`).
pub(package) const fn abs32() Mem {
    return Mem { base: NOREG, index: NOREG, scale: 0, disp: 0 };
}

/// `base` + forced 32-bit displacement 0 for a relocation (e.g. `[base + SECREL]`).
pub(package) const fn at_rel(base: u8) Mem {
    return Mem { base: base, index: NOREG, scale: 4, disp: 0 };
}

/// `Code::relax`'s position of no inserted bytes.
pub(package) const NO_INS: u32 = 0xFFFFFFFF;

/// The code position of the displacement of the last RIP-relative operand an encoder wrote: the
/// caller's relocation goes there. Set by every form that takes a `Mem`. `jumps`: the positions of the
/// 32-bit displacements of the jumps, ascending, for `relax`; `dead`: those of the jumps nothing reaches, which
/// `relax` drops, ascending; `in_at`: the positions of the displacements of
/// the operands based on `IN`; `stack_at`: the first position in an instruction that uses the stack (a
/// memory operand based on rsp, rbp or `IN`, a push, a pop, a call), 0xFFFFFFFF before
/// one; `landed`: the position the last jump `land` patched goes to (0xFFFFFFFF: none).
// Per-instruction metadata recorded by `Code` when `rec_ops == true` (`opt >= 2`) for shared `postreg::solve`.
pub(package) const XOP_SP_LD: u16 = 1;
pub(package) const XOP_SP_ST: u16 = 2;
pub(package) const XOP_SP_ADDR: u16 = 4;
pub(package) const XOP_COPY: u16 = 8;
pub(package) const XOP_PURE: u16 = 16;
pub(package) const XOP_FP: u16 = 32;
pub(package) const XOP_CALL: u16 = 64;
pub(package) const XOP_JMP: u16 = 128;
pub(package) const XOP_JCC: u16 = 256;
pub(package) const XOP_RET: u16 = 512;
pub(package) const XOP_NORET: u16 = 1024;
pub(package) const XOP_UNK: u16 = 2048;
pub(package) const XOP_SX: u16 = 4096;
pub(package) const XOP_JBACK: u16 = 8192;

pub(package) const XALL_REGS: u64 = 0x0000FFFFFFFFFFFFu64;

pub(package) struct XOp {
    pub(package) at: u32,
    pub(package) end: u32,
    pub(package) rd: u64,
    pub(package) wr: u64,
    pub(package) clob: u64,
    pub(package) disp: i32,
    pub(package) fl: u16,
    pub(package) reg: u8,
    pub(package) src: u8,
    pub(package) width: u8,
    pub(package) _pad: u8,
}

extend XOp as Copy {}

const fn gbit(r: u8) u64 {
    return 1u64 << (r as u64 & 15);
}

const fn vbit(r: u8) u64 {
    return 1u64 << 16 + (r as u64 & 31);
}

const fn mem_rd(m: Mem) u64 {
    let mut r: u64 = 0;
    if m.base < 16 {
        r |= 1u64 << m.base as u64;
    }
    if m.index < 16 {
        r |= 1u64 << m.index as u64;
    }
    return r;
}

pub(package) struct Code {
    pub(package) b: Vector<u8>,
    pub(package) rip_at: u32,
    pub(package) jumps: Vector<u32>,
    pub(package) dead: Vector<u32>,
    pub(package) in_at: Vector<u32>,
    pub(package) stack_at: u32,
    pub(package) call_at: u32,
    pub(package) rbp_at: u32,
    pub(package) landed: u32,
    /// Bitmask of GP (bits 0..15) and XMM/YMM/ZMM (bits 16..47) registers written by emitted instructions.
    pub(package) written: u64,
    /// The SSE operations take their VEX forms: a body compiled for AVX, whose ymm registers' upper halves
    /// hold values (the legacy encoding beside them costs a state transition or a false dependency).
    pub(package) vex: bool,
    pub(package) rec_ops: bool,
    pub(package) rec_imm: bool,
    pub(package) rec_pos: u32,
    pub(package) ops: Vector<XOp>,
    rs: Relax,
}

// `Code::relax`'s vectors, kept across functions (the names are relax's), the buffer the next function's
// code is relaxed into (`nb`: the previous function's buffer), and `unreached`'s jump targets (`tos`).
struct Relax {
    hs: Vector<u32>,
    al: Vector<bool>,
    bound: Vector<u32>,
    op: Vector<u32>,
    to: Vector<u32>,
    jcc: Vector<bool>,
    pre: Vector<bool>,
    save: Vector<u32>,
    cut: Vector<u32>,
    pad_at: Vector<u32>,
    nb: Vector<u8>,
    tos: Vector<u32>,
}

extend Relax {
    const fn new() Relax {
        return Relax {};
    }

    fn clear(self: &mut Self) {
        self.hs.truncate(0);
        self.al.truncate(0);
        self.bound.truncate(0);
        self.op.truncate(0);
        self.to.truncate(0);
        self.jcc.truncate(0);
        self.pre.truncate(0);
        self.save.truncate(0);
        self.cut.truncate(0);
        self.pad_at.truncate(0);
        self.nb.truncate(0);
    }
}

extend Code {
    pub(package) fn new() Code {
        return Code {
            b: Vector::<u8>::new(),
            rip_at: 0,
            jumps: Vector::<u32>::new(),
            dead: Vector::<u32>::new(),
            in_at: Vector::<u32>::new(),
            stack_at: 0xFFFFFFFF,
            call_at: 0xFFFFFFFF,
            rbp_at: 0xFFFFFFFF,
            landed: 0xFFFFFFFF,
            written: 0,
            vex: false,
            rec_ops: false,
            rec_imm: false,
            rec_pos: 0,
            ops: Vector::<XOp>::new(),
            rs: Relax::new(),
        };
    }

    /// Empty the code for the next function.
    pub(package) fn clear(self: &mut Self) {
        self.b.truncate(0);
        self.jumps.truncate(0);
        self.dead.truncate(0);
        self.in_at.truncate(0);
        self.stack_at = 0xFFFFFFFF;
        self.call_at = 0xFFFFFFFF;
        self.rbp_at = 0xFFFFFFFF;
        self.landed = 0xFFFFFFFF;
        self.written = 0;
        self.rec_imm = false;
        self.rec_pos = 0;
        self.ops.truncate(0);
    }

    /// Flush any uninstrumented bytes in `[rec_pos .. upto)` as a conservative unknown barrier op.
    pub(package) fn rec_flush(self: &mut Self, upto: u32) {
        self.rec_imm = false;
        if self.rec_ops && upto > self.rec_pos {
            self.ops.push(
                XOp {
                    at: self.rec_pos,
                    end: upto,
                    rd: XALL_REGS,
                    wr: 0,
                    clob: 0,
                    disp: 0,
                    fl: XOP_UNK,
                    reg: 0xFF,
                    src: 0xFF,
                    width: 0,
                    _pad: 0,
                },
            );
            self.rec_pos = upto;
        }
    }

    fn rec_push(self: &mut Self, at: u32, rd: u64, wr: u64, clob: u64, disp: i32, fl: u16, reg: u8, src: u8, width: u8) {
        if !self.rec_ops {
            return;
        }
        self.rec_imm = false;
        let mut start = at;
        let mut op_fl = fl;
        if self.rec_pos < at && at - self.rec_pos <= 4 {
            let mut all_pfx = true;
            for p in self.rec_pos as usize..at as usize {
                let b = self.b[p];
                if b != 0xF0 && b != 0x64 && b != 0x65 && b != 0x66 && b != 0x48 {
                    all_pfx = false;
                    break;
                }
            }
            if all_pfx {
                start = self.rec_pos;
                if (op_fl & (XOP_CALL | XOP_JMP | XOP_JCC | XOP_RET | XOP_NORET)) == 0 {
                    op_fl = XOP_UNK;
                }
            }
        }
        self.rec_flush(start);
        let end = self.len();
        self.ops.push(
            XOp {
                at: start,
                end: end,
                rd: rd,
                wr: wr,
                clob: clob,
                disp: disp,
                fl: op_fl,
                reg: reg,
                src: src,
                width: width,
                _pad: 0,
            },
        );
        self.rec_pos = end;
    }

    /// Drop any recorded ops extending past truncated code offset `n`.
    pub(package) fn rec_cut(self: &mut Self, n: u32) {
        self.rec_imm = false;
        if !self.rec_ops {
            return;
        }
        while self.ops.len() != 0 && self.ops[self.ops.len() - 1].end > n {
            let _ = self.ops.pop();
        }
        self.rec_pos = if self.ops.len() != 0 {
            self.ops[self.ops.len() - 1].end
        } else {
            0
        };
    }

    /// Attach exact caller-side read/clobber masks to the most recently recorded call instruction.
    pub(package) fn set_last_call(self: &mut Self, rd: u64, clob: u64) {
        if self.rec_ops && self.ops.len() != 0 {
            let idx = self.ops.len() - 1;
            if (self.ops[idx].fl & XOP_CALL) != 0 {
                self.ops.index_mut(idx).rd |= rd;
                self.ops.index_mut(idx).clob = clob;
            }
        }
    }

    /// Fill `self.b[at..end]` with canonical multi-byte x86-64 NOP instructions.
    pub(package) const fn patch_nop(self: &mut Self, at: u32, end: u32) {
        let forms: [u64; 9] = [
            0,
            0x90,
            0x9066,
            0x001F0F,
            0x00401F0F,
            0x0000441F0F,
            0x0000441F0F66,
            0x00000000801F0F,
            0x0000000000841F0F,
        ];
        let mut p = at;
        while p < end {
            let k = (end - p).min(8);
            for q in 0..k {
                self.b[(p + q) as usize] = (forms[k as usize] >> 8 * q as u64) as u8;
            }
            p += k;
        }
    }

    /// Overwrite `self.b[at..end]` with `src` (padding the tail with NOPs); fails if `src` does not fit.
    pub(package) const fn patch_bytes(self: &mut Self, at: u32, end: u32, src: []u8) bool {
        let slen = src.len() as u32;
        if slen > end - at {
            return false;
        }
        for q in 0..src.len() {
            self.b[at as usize + q] = src[q];
        }
        if at + slen < end {
            self.patch_nop(at + slen, end);
        }
        return true;
    }

    /// Record additional written register bits (GP 0..15, XMM/YMM/ZMM 16..47) from raw byte sequences.
    pub(package) const fn mark_written(self: &mut Self, m: u64) {
        self.written |= m;
    }

    const fn wgp(self: &mut Self, r: u8) {
        self.written |= 1u64 << (r as u64 & 15);
    }

    const fn wvec(self: &mut Self, r: u8) {
        self.written |= 1u64 << 16 + (r as u64 & 31);
    }

    /// Add the code of `o` at the end, with its jumps and its operands based on `IN`: its first position
    /// here.
    pub(package) fn append(self: &mut Self, o: &Code) u32 {
        let base = self.len();
        self.b.extend_from_slice(o.b[0..o.b.len()]);
        self.written |= o.written;
        for k in 0..o.jumps.len() {
            self.jumps.push(base + o.jumps[k]);
        }
        for k in 0..o.in_at.len() {
            self.in_at.push(base + o.in_at[k]);
        }
        if self.stack_at == 0xFFFFFFFF && o.stack_at != 0xFFFFFFFF {
            self.stack_at = base + o.stack_at;
        }
        if self.call_at == 0xFFFFFFFF && o.call_at != 0xFFFFFFFF {
            self.call_at = base + o.call_at;
        }
        if self.rbp_at == 0xFFFFFFFF && o.rbp_at != 0xFFFFFFFF {
            self.rbp_at = base + o.rbp_at;
        }
        return base;
    }

    // An instruction that uses the stack is being written (`stack_at`).
    const fn stack_use(self: &mut Self) {
        if self.stack_at == 0xFFFFFFFF {
            self.stack_at = self.len();
        }
    }

    const fn call_use(self: &mut Self) {
        self.stack_use();
        if self.call_at == 0xFFFFFFFF {
            self.call_at = self.len();
        }
    }

    const fn rbp_use(self: &mut Self) {
        if self.rbp_at == 0xFFFFFFFF {
            self.rbp_at = self.len();
        }
    }

    /// Add `d` to the displacement of every operand based on `IN`: the distance from rsp to the incoming
    /// frame, once the frame's size is known.
    pub(package) const fn rebase(self: &mut Self, d: i32) {
        for k in 0..self.in_at.len() {
            let at = self.in_at[k] as usize;
            let mut v: u32 = 0;
            for q in 0..4usize {
                v |= self.b[at + q] as u32 << 8 * q as u32;
            }
            v = (v as i32 + d) as u32;
            for q in 0..4usize {
                self.b[at + q] = (v >> 8 * q as u32) as u8;
            }
        }
    }

    /// Give every jump whose target an 8-bit displacement reaches its 2-byte form, drop the jumps `dead` names
    /// and each one whose target follows it, every target and the positions `at` (none inside a jump) moved
    /// with the code. A shorter or dropped jump never lengthens another's distance, so the passes stop once
    /// one changes none: at most one pass per jump, plus one. Bytes `ins` go before position `ins_at` (NO_INS:
    /// none; a jump from before it to it lands at them, one from past it past them). Each of the positions
    /// `heads` (ascending, none inside a jump) then starts at a 16-byte boundary of the function, whose code
    /// is `lead` bytes in, behind no-ops: a jump is short only when its displacement fits with 15 bytes of
    /// them before each such position it spans, and the inserted bytes.
    pub(package) fn relax(self: &mut Self, at: &mut Vector<u32>, heads: &Vector<u32>, lead: u32, ins_at: u32, ins: []u8) {
        let nj = self.jumps.len();
        let mut r = replace(&mut self.rs, Relax::new());
        r.clear();
        // The positions with bytes before them: the heads and `ins_at`, ascending; whether each is a head; the
        // most bytes before the ones below each (15 a head, `ins` at `ins_at`).
        r.hs.reserve(heads.len() + 1);
        r.al.reserve(heads.len() + 1);
        r.bound.reserve(heads.len() + 2);
        r.bound.push(0);
        let mut put_ins = ins_at == NO_INS;
        for h in 0..heads.len() + 1 {
            if !put_ins && (h == heads.len() || heads[h] >= ins_at) {
                put_ins = true;
                r.hs.push(ins_at);
                r.al.push(h < heads.len() && heads[h] == ins_at);
                r.bound.push(r.bound[r.bound.len() - 1] + ins.len() as u32 + 15 * r.al[r.al.len() - 1] as u32);
                if r.al[r.al.len() - 1] {
                    continue;
                }
            }
            if h < heads.len() {
                r.hs.push(heads[h]);
                r.al.push(true);
                r.bound.push(r.bound[r.bound.len() - 1] + 15);
            }
        }
        if nj == 0 && r.hs.len() == 0 {
            self.rs = r;
            return;
        }
        // Per jump: its first byte, its target, whether a `jcc`, whether it lands before the inserted bytes, its
        // saving (3 for a short `jmp`, 4 for a short `jcc`, its 5 or 6 bytes dropped).
        r.op.reserve(nj);
        r.to.reserve(nj);
        r.jcc.reserve(nj);
        r.pre.reserve(nj);
        r.save.resize_default(nj);
        let mut l: usize = 0;
        for k in 0..nj {
            let d = self.jumps[k];
            let c = self.b[d as usize - 1] != 0xE9;
            r.op.push(d - 1 - c as u32);
            r.to.push((d as i64 + 4 + (read32(&self.b, d) as i32) as i64) as u32);
            r.jcc.push(c);
            r.pre.push(ins_at != NO_INS && r.to[k] == ins_at && r.op[k] < ins_at);
            while l < self.dead.len() && self.dead[l] < d {
                l += 1;
            }
            if l < self.dead.len() && self.dead[l] == d {
                r.save[k] = 5 + c as u32;
            }
        }
        // `cut[k]`: the bytes the jumps before jump k save; `cut[nj]` all of them.
        r.cut.resize_default(nj + 1);
        for _ in 0..nj + 1 {
            for k in 0..nj {
                r.cut[k + 1] = r.cut[k] + r.save[k];
            }
            let mut changed = false;
            for k in 0..nj {
                let full = 5 + r.jcc[k] as u32;
                if r.save[k] == full {
                    continue;
                }
                let d = moved(&r.op, &r.cut, r.to[k]) as i64 - (moved(&r.op, &r.cut, r.op[k]) as i64 + (full - r.save[k]) as i64);
                // The bytes before the positions in (lo, hi] (in (lo, hi) to land before them) move the jump
                // and its target apart.
                let (lo, hi) = if r.to[k] > r.op[k] {
                    (r.op[k], r.to[k] + 1 - r.pre[k] as u32)
                } else {
                    (r.to[k], r.op[k] + 1)
                };
                let pad = (r.bound[upto(&r.hs, hi) as usize] - r.bound[upto(&r.hs, lo + 1) as usize]) as i64;
                if d == 0 && pad == 0 {
                    r.save[k] = full;
                    changed = true;
                } else if r.save[k] == 0 && d + (full - 2) as i64 - pad >= -128 && d + (full - 2) as i64 + pad <= 127 {
                    r.save[k] = full - 2;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for k in 0..nj {
            r.cut[k + 1] = r.cut[k] + r.save[k];
        }
        // The bytes before each of `hs`, in order, from its position past the shorter jumps and the bytes before
        // it: the inserted ones, then a head's no-ops; `pad_at[h]`: those before `hs[h]`.
        let nh = r.hs.len();
        r.pad_at.reserve(nh + 1);
        r.pad_at.push(0);
        for h in 0..nh {
            let mut n = if r.hs[h] == ins_at {
                ins.len() as u32
            } else {
                0
            };
            if r.al[h] {
                let p = lead + moved(&r.op, &r.cut, r.hs[h]) + r.pad_at[h] + n;
                n += (16 - p % 16) % 16;
            }
            r.pad_at.push(r.pad_at[h] + n);
        }
        r.nb.reserve(self.b.len() - r.cut[nj] as usize + r.pad_at[nh] as usize);
        let mut from: u32 = 0;
        let mut h: usize = 0;
        for k in 0..nj + 1 {
            let end = if k < nj {
                r.op[k]
            } else {
                self.b.len() as u32
            };
            for q in from..end + 1 {
                while h < nh && r.hs[h] == q {
                    let mut n = r.pad_at[h + 1] - r.pad_at[h];
                    if q == ins_at {
                        r.nb.extend_from_slice(ins);
                        n -= ins.len() as u32;
                    }
                    nops(&mut r.nb, n);
                    h += 1;
                }
                if q < end {
                    r.nb.push(self.b[q as usize]);
                }
            }
            if k == nj {
                break;
            }
            let full = 5 + r.jcc[k] as u32;
            from = r.op[k] + full;
            if r.save[k] == full {
                continue;
            }
            let cc = if r.jcc[k] {
                self.b[r.op[k] as usize + 1] as u32 & 15
            } else {
                0
            };
            let here = r.nb.len() as i64;
            let tgt = if r.pre[k] {
                moved(&r.op, &r.cut, r.to[k]) + r.pad_at[upto(&r.hs, r.to[k]) as usize]
            } else {
                placed(&r.op, &r.cut, &r.hs, &r.pad_at, r.to[k])
            } as i64;
            if r.save[k] != 0 {
                r.nb.push(
                    if r.jcc[k] {
                        (0x70 + cc) as u8
                    } else {
                        0xEB
                    },
                );
                r.nb.push((tgt - (here + 2)) as u8);
            } else {
                if r.jcc[k] {
                    r.nb.push(0x0F);
                    r.nb.push((0x80 + cc) as u8);
                } else {
                    r.nb.push(0xE9);
                }
                let d = (tgt - (r.nb.len() as i64 + 4)) as u32;
                for q in 0..4u32 {
                    r.nb.push((d >> 8 * q & 0xFF) as u8);
                }
            }
        }
        for k in 0..at.len() {
            at[k] = placed(&r.op, &r.cut, &r.hs, &r.pad_at, at[k]);
        }
        let nb = replace(&mut r.nb, Vector::<u8>::new());
        r.nb = replace(&mut self.b, nb);
        self.rs = r;
        self.jumps.truncate(0);
        self.dead.truncate(0);
    }

    pub(package) const fn len(self: &Self) u32 {
        return self.b.len() as u32;
    }

    pub(package) fn byte(self: &mut Self, x: u32) {
        self.b.push((x & 0xFF) as u8);
        if self.rec_imm {
            self.rec_imm = false;
            let end = self.b.len() as u32;
            if self.ops.len() != 0 {
                let n = self.ops.len() - 1;
                self.ops.index_mut(n).end = end;
            }
            self.rec_pos = end;
        }
    }

    pub(package) fn d32(self: &mut Self, x: u32) {
        self.byte(x);
        self.byte(x >> 8);
        self.byte(x >> 16);
        self.byte(x >> 24);
    }

    pub(package) fn d64(self: &mut Self, x: u64) {
        self.d32(x as u32);
        self.d32((x >> 32) as u32);
    }

    /// Overwrite the 32-bit field at `at` with `x`.
    pub(package) const fn patch32(self: &mut Self, at: u32, x: u32)
        panics if at as int + 4 > self.b.len() as int
        ensures self.b.view().len() == old(self.b.view()).len()
    {
        let p = at as usize;
        for k in 0..4u32
            invariant self.b.view().len() == old(self.b.view()).len()
        {
            self.b[p + k as usize] = (x >> 8 * k & 0xFF) as u8;
        }
    }

    // ---- Prefixes, ModRM, SIB ----

    // The operand-size prefix of a 2-byte operation.
    fn osize(self: &mut Self, sz: u32) {
        if sz == 2 {
            self.byte(0x66);
        }
    }

    // REX for a register-direct form: `reg` in ModRM.reg, `rm` in ModRM.rm. A byte operation on spl, bpl,
    // sil or dil needs one even with no bit (`byte`).
    fn rex_rr(self: &mut Self, w: bool, reg: u8, rm: u8, breg: bool, brm: bool) {
        let r = w as u32 << 3 | (reg as u32 >> 3 & 1) << 2 | rm as u32 >> 3 & 1;
        if r != 0 || breg && reg >= 4 && reg < 8 || brm && rm >= 4 && rm < 8 {
            self.byte(0x40 | r);
        }
    }

    // REX for a memory form.
    fn rex_m(self: &mut Self, w: bool, reg: u8, m: Mem, byte: bool) {
        let x = if m.index != NOREG {
            m.index as u32 >> 3 & 1
        } else {
            0u32
        };
        let b = if m.base != RIP && m.base != NOREG {
            m.base as u32 >> 3 & 1
        } else {
            0u32
        };
        let r = w as u32 << 3 | (reg as u32 >> 3 & 1) << 2 | x << 1 | b;
        if r != 0 || byte && reg >= 4 && reg < 8 {
            self.byte(0x40 | r);
        }
    }

    // An opcode of 1, 2 or 3 bytes (`0F xx`, `0F 38 xx`, `0F 3A xx`).
    fn opc(self: &mut Self, op: u32) {
        if op > 0xFFFF {
            self.byte(op >> 16);
        }
        if op > 0xFF {
            self.byte(op >> 8);
        }
        self.byte(op);
    }

    // ModRM of a register-direct form.
    fn modrm_rr(self: &mut Self, reg: u8, rm: u8) {
        self.byte(0xC0 | (reg as u32 & 7) << 3 | rm as u32 & 7);
    }

    // ModRM, SIB and displacement of memory operand `m`. A RIP displacement counts from the instruction's
    // end, which the relocation's addend covers.
    fn modrm_m(self: &mut Self, reg: u8, m: Mem) {
        self.modrm_n(reg, m, 1);
    }

    // `modrm_m` with 8-bit displacements counted in `n8`-byte units (EVEX's compressed displacement).
    fn modrm_n(self: &mut Self, reg: u8, m: Mem, n8: i32) {
        if m.base == RSP || m.base == RBP || m.base == IN {
            self.stack_use();
            if m.base == RBP {
                self.rbp_use();
            }
        }
        let rg = (reg as u32 & 7) << 3;
        if m.base == RIP {
            self.byte(rg | 5);
            self.rip_at = self.len();
            self.d32(m.disp as u32);
            return;
        }
        if m.base == IN {
            // rsp with a SIB byte and a 32-bit displacement, which `rebase` adjusts.
            let idx = if m.index == NOREG {
                4u32
            } else {
                m.index as u32 & 7
            };
            self.byte(2 << 6 | rg | 4);
            self.byte(m.scale as u32 << 6 | idx << 3 | 4);
            self.in_at.push(self.len());
            self.d32(m.disp as u32);
            return;
        }
        if m.base == NOREG {
            // No base: a SIB byte with base 101 under mod 00, then a 32-bit displacement.
            let idx = if m.index == NOREG {
                4u32
            } else {
                m.index as u32 & 7
            };
            self.byte(rg | 4);
            self.byte(m.scale as u32 << 6 | idx << 3 | 5);
            self.rip_at = self.len();
            self.d32(m.disp as u32);
            return;
        }
        let base = m.base as u32 & 7;
        let rel32 = m.index == NOREG && m.scale == 4;
        let md = if rel32 {
            2u32
        } else {
            disp_mod(m.disp, base, n8)
        };
        if m.index == NOREG && base != 4 {
            self.byte(md << 6 | rg | base);
        } else {
            // A SIB byte: an index, or rsp and r12 as a base (index 100: none).
            let idx = if m.index == NOREG {
                4u32
            } else {
                m.index as u32 & 7
            };
            self.byte(md << 6 | rg | 4);
            self.byte(m.scale as u32 << 6 | idx << 3 | base);
        }
        if md == 1 {
            self.byte((m.disp / n8) as u32);
        } else if md == 2 {
            if rel32 {
                self.rip_at = self.len();
            }
            self.d32(m.disp as u32);
        }
    }

    /// `op reg, rm` (register direct) with mandatory prefix `pfx` (0: none) and REX.W `w`; `byte` when `rm`
    /// is a byte register (`reg` is an opcode digit or a wider register). An SSE operation on xmm16..xmm31
    /// takes its EVEX form (`sse_evex`).
    fn rr_raw(self: &mut Self, pfx: u32, op: u32, w: bool, reg: u8, rm: u8, byte: bool) {
        if (reg | rm) >= 16 {
            self.sse_evex(pfx, op, w, reg, rm, rip(), false);
            return;
        }
        if self.vex && sse_op(op) {
            self.sse_vex(pfx, op, w, reg, rm, rip(), false);
            return;
        }
        if pfx != 0 {
            self.byte(pfx);
        }
        self.rex_rr(w, reg, rm, false, byte);
        self.opc(op);
        self.modrm_rr(reg, rm);
    }

    /// `op reg, rm` with mandatory prefix `pfx` and REX.W `w`.
    pub(package) fn rr(self: &mut Self, pfx: u32, op: u32, w: bool, reg: u8, rm: u8, byte: bool) {
        if op == 0x0FA3 {
            // bt: flags only
        } else if op == 0x0F3A20 || op == 0x0F3A22 || op == 0x0FC4 {
            self.wvec(reg);
        } else if op == 0x0F3A14 || op == 0x0F3A16 {
            self.wgp(rm);
        } else if op == 0x0FC5 || op == 0x0FD7 || op == 0x0F50 || op == 0x0FB8 || op == 0x0FBC || op == 0x0FBD {
            self.wgp(reg);
        } else {
            self.wgp(reg);
            self.wvec(reg);
        }
        self.rr_raw(pfx, op, w, reg, rm, byte);
    }

    fn rm_raw(self: &mut Self, pfx: u32, op: u32, w: bool, reg: u8, m: Mem, byte: bool) {
        if reg >= 16 {
            self.sse_evex(pfx, op, w, reg, 0, m, true);
            return;
        }
        if self.vex && sse_op(op) {
            self.sse_vex(pfx, op, w, reg, 0, m, true);
            return;
        }
        if op == 0xFF && reg == 2 {
            self.call_use();
        }
        if pfx != 0 {
            self.byte(pfx);
        }
        self.rex_m(w, reg, m, byte);
        self.opc(op);
        self.modrm_m(reg, m);
    }

    /// `op reg, [m]` with mandatory prefix `pfx` and REX.W `w`.
    pub(package) fn rm(self: &mut Self, pfx: u32, op: u32, w: bool, reg: u8, m: Mem, byte: bool) {
        if op == 0x89 || op == 0x0FAE || op == 0xD9 || op == 0xFF {
            // store / stmxcsr / fnstcw / indirect call or jmp
        } else if op == 0xF7 {
            if reg >= 4 {
                self.wgp(RAX);
                self.wgp(RDX);
            } else {
                self.wgp(reg);
            }
        } else if op == 0x8B || op == 0x8D || op == 0x63 || op == 0x33 || op == 0x0FAF {
            self.wgp(reg);
        } else if op == 0x0F54 || op == 0x0F55 || op == 0x0F56 || op == 0x0F57 || op == 0x0F58 || op == 0x0F59 || op == 0x0F5C || op == 0x0F5D || op == 0x0F5E || op == 0x0F5F || op == 0x0F3840 || op == 0x0F3800 {
            self.wvec(reg);
        } else {
            self.wgp(reg);
            self.wvec(reg);
        }
        self.rm_raw(pfx, op, w, reg, m, byte);
    }

    // ---- Moves ----

    /// `dst` = `src` (`sz` 4 zero-extends, 8 copies all).
    pub(package) fn mov_rr(self: &mut Self, sz: u32, dst: u8, src: u8) {
        let at = self.len();
        self.wgp(dst);
        self.rr_raw(0, 0x89, sz == 8, src, dst, false);
        if self.rec_ops {
            let fl = XOP_COPY | ast::pick(sz == 8, XOP_PURE, 0u16);
            self.rec_push(at, gbit(src), gbit(dst), 0, 0, fl, dst, src, sz as u8);
        }
    }

    /// `dst` = `v`: a 32-bit immediate zero-extends, a negative 32-bit one sign-extends, else 10 bytes.
    pub(package) fn mov_ri(self: &mut Self, dst: u8, v: u64) {
        let at = self.len();
        self.wgp(dst);
        if v <= 0xFFFFFFFF {
            if dst >= 8 {
                self.byte(0x41);
            }
            self.byte(0xB8 + (dst as u32 & 7));
            self.d32(v as u32);
        } else if v >= 0xFFFFFFFF80000000 {
            self.rex_rr(true, 0, dst, false, false);
            self.byte(0xC7);
            self.modrm_rr(0, dst);
            self.d32(v as u32);
        } else {
            self.byte(0x48 | dst as u32 >> 3 & 1);
            self.byte(0xB8 + (dst as u32 & 7));
            self.d64(v);
        }
        if self.rec_ops {
            self.rec_push(at, 0, gbit(dst), 0, 0, XOP_PURE, dst, 0xFF, 8);
        }
    }

    /// `dst` = the `sz` bytes at `m`, zero-extended (`sx`: sign-extended) to 64 bits; 4 bytes
    /// zero-extend unless `sx`.
    pub(package) fn load(self: &mut Self, sz: u32, sx: bool, dst: u8, m: Mem) {
        let at = self.len();
        self.wgp(dst);
        if sz == 1 {
            self.rm_raw(0, ast::pick(sx, 0x0FBEu32, 0x0FB6), sx, dst, m, false);
        } else if sz == 2 {
            self.rm_raw(0, ast::pick(sx, 0x0FBFu32, 0x0FB7), sx, dst, m, false);
        } else if sz == 4 && sx {
            self.rm_raw(0, 0x63, true, dst, m, false);
        } else {
            self.rm_raw(0, 0x8B, sz == 8, dst, m, false);
        }
        if self.rec_ops {
            let is_sp = m.base == RSP && m.index == NOREG;
            let fl = ast::pick(is_sp, XOP_SP_LD | ast::pick(sx, XOP_SX, 0u16), 0u16);
            self.rec_push(at, mem_rd(m), gbit(dst), 0, m.disp, fl, dst, 0xFF, sz as u8);
        }
    }

    /// The low `sz` bytes of `src` to `m`.
    pub(package) fn store(self: &mut Self, sz: u32, src: u8, m: Mem) {
        let at = self.len();
        self.osize(sz);
        self.rm_raw(0, ast::pick(sz == 1, 0x88u32, 0x89u32), sz == 8, src, m, sz == 1);
        if self.rec_ops {
            let is_sp = m.base == RSP && m.index == NOREG;
            let fl = ast::pick(is_sp, XOP_SP_ST, 0u16);
            self.rec_push(at, mem_rd(m) | gbit(src), 0, 0, m.disp, fl, src, 0xFF, sz as u8);
        }
    }

    /// `sz` bytes of immediate `v` (sign-extended from 32 bits for 8) to `m`.
    pub(package) fn store_i(self: &mut Self, sz: u32, v: i32, m: Mem) {
        let at = self.len();
        self.osize(sz);
        self.rm_raw(0, ast::pick(sz == 1, 0xC6u32, 0xC7u32), sz == 8, 0, m, false);
        if sz == 1 {
            self.byte(v as u32);
        } else if sz == 2 {
            self.byte(v as u32);
            self.byte(v as u32 >> 8);
        } else {
            self.d32(v as u32);
        }
        if self.rec_ops {
            let is_sp = m.base == RSP && m.index == NOREG;
            let fl = ast::pick(is_sp, XOP_SP_ST, 0u16);
            self.rec_push(at, mem_rd(m), 0, 0, m.disp, fl, 0xFF, 0xFF, sz as u8);
        }
    }

    /// `dst` = the address of `m`.
    pub(package) fn lea(self: &mut Self, dst: u8, m: Mem) {
        let at = self.len();
        self.wgp(dst);
        self.rm_raw(0, 0x8D, true, dst, m, false);
        if self.rec_ops {
            let fl = XOP_PURE | ast::pick(m.base == RSP, XOP_SP_ADDR, 0u16);
            let disp = ast::pick(m.index == NOREG, m.disp, i32::MIN);
            self.rec_push(at, mem_rd(m), gbit(dst), 0, disp, fl, dst, 0xFF, 8);
        }
    }

    pub(package) fn lea32(self: &mut Self, dst: u8, m: Mem) {
        let at = self.len();
        self.wgp(dst);
        self.rm_raw(0, 0x8D, false, dst, m, false);
        if self.rec_ops {
            let disp = ast::pick(m.index == NOREG, m.disp, i32::MIN);
            self.rec_push(at, mem_rd(m), gbit(dst), 0, disp, XOP_PURE, dst, 0xFF, 4);
        }
    }

    /// `dst` = `src`'s low `from` bytes (1, 2 or 4) extended to `to` bytes (4 or 8), signed `sx`.
    pub(package) fn ext(self: &mut Self, from: u32, to: u32, sx: bool, dst: u8, src: u8) {
        if from == 4 && !sx {
            self.mov_rr(4, dst, src);
            return;
        }
        let at = self.len();
        self.wgp(dst);
        if from == 4 {
            self.rr_raw(0, 0x63, true, dst, src, false);
        } else {
            let op = if from == 1 && sx {
                0x0FBEu32
            } else if from == 1 {
                0x0FB6u32
            } else if sx {
                0x0FBFu32
            } else {
                0x0FB7u32
            };
            self.rr_raw(0, op, sx && to == 8, dst, src, from == 1);
        }
        if self.rec_ops {
            self.rec_push(at, gbit(src), gbit(dst), 0, 0, XOP_PURE, dst, src, to as u8);
        }
    }

    // ---- Integer operations ----

    /// `dst` = `dst` op `src` (`ADD` .. `CMP`).
    pub(package) fn alu_rr(self: &mut Self, op: u32, sz: u32, dst: u8, src: u8) {
        let at = self.len();
        if op != CMP {
            self.wgp(dst);
        }
        self.osize(sz);
        self.rr_both((op << 3) + ast::pick(sz == 1, 0u32, 1u32), sz, src, dst);
        if self.rec_ops {
            let rd = ast::pick(op == XOR && dst == src && sz >= 4, 0u64, gbit(dst) | gbit(src));
            let wr = ast::pick(op == CMP, 0u64, gbit(dst));
            self.rec_push(at, rd, wr, 0, 0, 0, dst, src, sz as u8);
        }
    }

    // `op r/m, reg` of `sz` bytes where both registers are operands of that size: a byte register
    // past bl needs a REX.
    fn rr_both(self: &mut Self, op: u32, sz: u32, reg: u8, rm: u8) {
        self.rex_rr(sz == 8, reg, rm, sz == 1, sz == 1);
        self.opc(op);
        self.modrm_rr(reg, rm);
    }

    /// `dst` = `dst` op `[m]`.
    pub(package) fn alu_rm(self: &mut Self, op: u32, sz: u32, dst: u8, m: Mem) {
        let at = self.len();
        if op != CMP {
            self.wgp(dst);
        }
        self.osize(sz);
        self.rm_raw(0, (op << 3) + ast::pick(sz == 1, 2u32, 3u32), sz == 8, dst, m, sz == 1);
        if self.rec_ops {
            let is_sp = m.base == RSP && m.index == NOREG;
            let fl = ast::pick(is_sp, XOP_SP_LD, 0u16);
            let wr = ast::pick(op == CMP, 0u64, gbit(dst));
            self.rec_push(at, gbit(dst) | mem_rd(m), wr, 0, m.disp, fl, 0xFF, 0xFF, sz as u8);
        }
    }

    /// `dst` = `dst` op `k` (a sign-extended 32-bit immediate; 8 bits when it fits).
    pub(package) fn alu_ri(self: &mut Self, op: u32, sz0: u32, dst: u8, k: i32) {
        let at = self.len();
        if op != CMP {
            self.wgp(dst);
        }
        // 32-bit `and` with a non-negative immediate zero-extends to 64 bits and sets the same flags (`and_ri_32_equiv_64`).
        let sz = ast::pick(op == AND && sz0 == 8 && k >= 0, 4u32, sz0);
        self.osize(sz);
        // The accumulator has forms without ModRM (`op` * 8 + 4 and + 5).
        if sz == 1 {
            if dst == RAX {
                self.byte(op * 8 + 4);
            } else {
                self.rr_raw(0, 0x80, false, op as u8, dst, true);
            }
            self.byte(k as u32);
        } else if k >= -128 && k < 128 {
            self.rr_raw(0, 0x83, sz == 8, op as u8, dst, false);
            self.byte(k as u32);
        } else {
            if dst == RAX {
                if sz == 8 {
                    self.byte(0x48);
                }
                self.byte(op * 8 + 5);
            } else {
                self.rr_raw(0, 0x81, sz == 8, op as u8, dst, false);
            }
            if sz == 2 {
                self.byte(k as u32);
                self.byte(k as u32 >> 8);
            } else {
                self.d32(k as u32);
            }
        }
        if self.rec_ops {
            let wr = ast::pick(op == CMP, 0u64, gbit(dst));
            self.rec_push(at, gbit(dst), wr, 0, 0, 0, dst, 0xFF, sz as u8);
        }
    }

    /// `[m]` = `k`, `sz` bytes (a 32-bit immediate sign-extended to 8 bytes).
    pub(package) fn mov_mi(self: &mut Self, sz: u32, m: Mem, k: i32) {
        let at = self.len();
        self.osize(sz);
        if sz == 1 {
            self.rm_raw(0, 0xC6, false, 0, m, false);
            self.byte(k as u32);
        } else {
            self.rm_raw(0, 0xC7, sz == 8, 0, m, false);
            if sz == 2 {
                self.byte(k as u32);
                self.byte(k as u32 >> 8);
            } else {
                self.d32(k as u32);
            }
        }
        if self.rec_ops {
            let is_sp = m.base == RSP && m.index == NOREG;
            let fl = ast::pick(is_sp, XOP_SP_ST, 0u16);
            self.rec_push(at, mem_rd(m), 0, 0, m.disp, fl, 0xFF, 0xFF, sz as u8);
        }
    }

    /// `[m]` op= `src`.
    pub(package) fn alu_mr(self: &mut Self, op: u32, sz: u32, m: Mem, src: u8) {
        let at = self.len();
        self.osize(sz);
        self.rm_raw(0, (op << 3) + ast::pick(sz == 1, 0u32, 1u32), sz == 8, src, m, sz == 1);
        if self.rec_ops {
            let is_sp = m.base == RSP && m.index == NOREG;
            let fl = ast::pick(is_sp, XOP_SP_LD | ast::pick(op == CMP, 0u16, XOP_SP_ST), 0u16);
            self.rec_push(at, mem_rd(m) | gbit(src), 0, 0, m.disp, fl, 0xFF, 0xFF, sz as u8);
        }
    }

    /// `[m]` op= `k` (`CMP` compares).
    pub(package) fn alu_mi(self: &mut Self, op: u32, sz: u32, m: Mem, k: i32) {
        let at = self.len();
        self.osize(sz);
        if sz == 1 {
            self.rm_raw(0, 0x80, false, op as u8, m, false);
            self.byte(k as u32);
        } else if k >= -128 && k < 128 {
            self.rm_raw(0, 0x83, sz == 8, op as u8, m, false);
            self.byte(k as u32);
        } else {
            self.rm_raw(0, 0x81, sz == 8, op as u8, m, false);
            if sz == 2 {
                self.byte(k as u32);
                self.byte(k as u32 >> 8);
            } else {
                self.d32(k as u32);
            }
        }
        if self.rec_ops {
            let is_sp = m.base == RSP && m.index == NOREG;
            let fl = ast::pick(is_sp, XOP_SP_LD | ast::pick(op == CMP, 0u16, XOP_SP_ST), 0u16);
            self.rec_push(at, mem_rd(m), 0, 0, m.disp, fl, 0xFF, 0xFF, sz as u8);
        }
    }

    /// The flags of `a` & `b`.
    pub(package) fn test_rr(self: &mut Self, sz: u32, a: u8, b: u8) {
        let at = self.len();
        self.osize(sz);
        self.rr_both(ast::pick(sz == 1, 0x84u32, 0x85u32), sz, b, a);
        if self.rec_ops {
            self.rec_push(at, gbit(a) | gbit(b), 0, 0, 0, 0, 0xFF, 0xFF, sz as u8);
        }
    }

    /// The flags of `a` & `k` (`sz` 1: the low byte against 8 bits).
    pub(package) fn test_ri(self: &mut Self, sz0: u32, a: u8, k: u32) {
        let at = self.len();
        // Narrow to 8-bit or 32-bit when the upper immediate bits are zero (`test_ri_narrow_holds`).
        let sz = if sz0 >= 4 && k <= 0x7F {
            1u32
        } else if sz0 == 8 && k <= 0x7FFFFFFF {
            4u32
        } else {
            sz0
        };
        // The accumulator has forms without ModRM (A8, A9).
        if sz == 1 {
            if a == RAX {
                self.byte(0xA8);
            } else {
                self.rr_raw(0, 0xF6, false, 0, a, true);
            }
            self.byte(k);
        } else {
            if a == RAX {
                if sz == 8 {
                    self.byte(0x48);
                }
                self.byte(0xA9);
            } else {
                self.rr_raw(0, 0xF7, sz == 8, 0, a, false);
            }
            self.d32(k);
        }
        if self.rec_ops {
            self.rec_push(at, gbit(a), 0, 0, 0, 0, 0xFF, 0xFF, sz as u8);
        }
    }

    /// The flags of `[m]` & `k` (32-bit zero-extended or sign-extended immediate, narrowed to 1 or 4 bytes when safe).
    pub(package) fn test_mi(self: &mut Self, sz0: u32, m: Mem, k: u32) {
        let at = self.len();
        let sz = if sz0 >= 4 && k <= 0x7F {
            1u32
        } else if sz0 == 8 && k <= 0x7FFFFFFF {
            4u32
        } else {
            sz0
        };
        if sz == 1 {
            self.rm_raw(0, 0xF6, false, 0, m, false);
            self.byte(k);
        } else if sz == 2 {
            self.osize(2);
            self.rm_raw(0, 0xF7, false, 0, m, false);
            self.byte(k);
            self.byte(k >> 8);
        } else {
            self.rm_raw(0, 0xF7, sz == 8, 0, m, false);
            self.d32(k);
        }
        if self.rec_ops {
            let is_sp = m.base == RSP && m.index == NOREG;
            let fl = ast::pick(is_sp, XOP_SP_LD, 0u16);
            self.rec_push(at, mem_rd(m), 0, 0, m.disp, fl, 0xFF, 0xFF, sz as u8);
        }
    }

    /// An `F7` group operation on `r` (`NOT`, `NEG`, `MUL`, `IMUL1`, `DIV`, `IDIV`).
    pub(package) fn unary(self: &mut Self, op: u32, sz: u32, r: u8) {
        let at = self.len();
        if op == NOT || op == NEG {
            self.wgp(r);
        } else {
            self.wgp(RAX);
            self.wgp(RDX);
        }
        self.osize(sz);
        self.rr_raw(0, ast::pick(sz == 1, 0xF6u32, 0xF7u32), sz == 8, op as u8, r, sz == 1);
        if self.rec_ops {
            let (rd, wr) = if op == NOT || op == NEG {
                (gbit(r), gbit(r))
            } else if op == MUL || op == IMUL1 {
                (gbit(r) | gbit(RAX), gbit(RAX) | gbit(RDX))
            } else {
                (gbit(r) | gbit(RAX) | gbit(RDX), gbit(RAX) | gbit(RDX))
            };
            self.rec_push(at, rd, wr, 0, 0, 0, 0xFF, 0xFF, sz as u8);
        }
    }

    /// `dst` = `dst` * `src` (the low `sz` bytes; sz 4 or 8).
    /// `dst` = `dst` << `k` | `src` >> (width - `k`) (SHLD by an immediate).
    pub(package) fn shld_ri(self: &mut Self, sz: u32, dst: u8, src: u8, k: u32) {
        let at = self.len();
        self.wgp(dst);
        self.osize(sz);
        self.rr_raw(0, 0x0FA4, sz == 8, src, dst, false);
        self.byte(k);
        if self.rec_ops {
            self.rec_push(at, gbit(dst) | gbit(src), gbit(dst), 0, 0, 0, dst, src, sz as u8);
        }
    }

    pub(package) fn imul_rr(self: &mut Self, sz: u32, dst: u8, src: u8) {
        let at = self.len();
        self.wgp(dst);
        self.osize(sz);
        self.rr_raw(0, 0x0FAF, sz == 8, dst, src, false);
        if self.rec_ops {
            self.rec_push(at, gbit(dst) | gbit(src), gbit(dst), 0, 0, 0, dst, src, sz as u8);
        }
    }

    /// `dst` = `dst` * the memory at `m`.
    pub(package) fn imul_rm(self: &mut Self, sz: u32, dst: u8, m: Mem) {
        let at = self.len();
        self.wgp(dst);
        self.osize(sz);
        self.rm_raw(0, 0x0FAF, sz == 8, dst, m, false);
        if self.rec_ops {
            let is_sp = m.base == RSP && m.index == NOREG;
            let fl = ast::pick(is_sp, XOP_SP_LD, 0u16);
            self.rec_push(at, gbit(dst) | mem_rd(m), gbit(dst), 0, m.disp, fl, 0xFF, 0xFF, sz as u8);
        }
    }

    /// `dst` = `src` * `k`.
    pub(package) fn imul_ri(self: &mut Self, sz: u32, dst: u8, src: u8, k: i32) {
        let at = self.len();
        self.wgp(dst);
        if k >= -128 && k < 128 {
            self.rr_raw(0, 0x6B, sz == 8, dst, src, false);
            self.byte(k as u32);
        } else {
            self.rr_raw(0, 0x69, sz == 8, dst, src, false);
            self.d32(k as u32);
        }
        if self.rec_ops {
            self.rec_push(at, gbit(src), gbit(dst), 0, 0, 0, dst, src, sz as u8);
        }
    }

    /// Shift `r` by cl (`SHL`, `SHR`, `SAR`, `ROL`, `ROR`).
    pub(package) fn shift_cl(self: &mut Self, op: u32, sz: u32, r: u8) {
        let at = self.len();
        self.wgp(r);
        self.osize(sz);
        self.rr_raw(0, ast::pick(sz == 1, 0xD2u32, 0xD3u32), sz == 8, op as u8, r, sz == 1);
        if self.rec_ops {
            self.rec_push(at, gbit(r) | gbit(RCX), gbit(r), 0, 0, 0, r, 0xFF, sz as u8);
        }
    }

    /// Shift `r` by `k` (below the width).
    pub(package) fn shift_ri(self: &mut Self, op: u32, sz: u32, r: u8, k: u32) {
        let at = self.len();
        self.wgp(r);
        self.osize(sz);
        // A shift by 1 has a form without the immediate.
        let one: u32 = ast::pick(k == 1, 0x10, 0);
        self.rr_raw(
            0,
            if sz == 1 {
                0xC0u32 + one
            } else {
                0xC1u32 + one
            },
            sz == 8,
            op as u8,
            r,
            sz == 1,
        );
        if k != 1 {
            self.byte(k);
        }
        if self.rec_ops {
            self.rec_push(at, gbit(r), gbit(r), 0, 0, 0, r, 0xFF, sz as u8);
        }
    }

    /// shld (`left`) or shrd `dst`, `src`, cl: 64 bits.
    pub(package) fn shd_cl(self: &mut Self, left: bool, dst: u8, src: u8) {
        let at = self.len();
        self.wgp(dst);
        self.rr_raw(0, ast::pick(left, 0x0FA5u32, 0x0FADu32), true, src, dst, false);
        if self.rec_ops {
            self.rec_push(at, gbit(dst) | gbit(src) | gbit(RCX), gbit(dst), 0, 0, 0, dst, src, 8);
        }
    }

    /// rdx:rax = sign extension of rax (`sz` 8: cqo; 4: cdq).
    pub(package) fn cqo(self: &mut Self, sz: u32) {
        let at = self.len();
        self.wgp(RDX);
        if sz == 8 {
            self.byte(0x48);
        }
        self.byte(0x99);
        if self.rec_ops {
            self.rec_push(at, gbit(RAX), gbit(RDX), 0, 0, 0, RDX, RAX, sz as u8);
        }
    }

    /// `dst`'s low byte = condition `cc` (the rest kept).
    pub(package) fn setcc(self: &mut Self, cc: u32, dst: u8) {
        let at = self.len();
        self.wgp(dst);
        self.rr_raw(0, 0x0F90 + cc, false, 0, dst, true);
        if self.rec_ops {
            self.rec_push(at, gbit(dst), gbit(dst), 0, 0, 0, dst, 0xFF, 1);
        }
    }

    /// `dst` = `src` when condition `cc` holds.
    pub(package) fn cmov(self: &mut Self, cc: u32, sz: u32, dst: u8, src: u8) {
        let at = self.len();
        self.wgp(dst);
        self.rr_raw(0, 0x0F40 + cc, sz == 8, dst, src, false);
        if self.rec_ops {
            self.rec_push(at, gbit(dst) | gbit(src), gbit(dst), 0, 0, 0, dst, src, sz as u8);
        }
    }

    /// `dst` = `m` when condition `cc` holds (4 or 8 bytes).
    pub(package) fn cmov_rm(self: &mut Self, cc: u32, sz: u32, dst: u8, m: Mem) {
        self.wgp(dst);
        self.rm_raw(0, 0x0F40 + cc, sz == 8, dst, m, false);
    }

    /// bsr (`rev`) or bsf `dst`, `src`: the index of the highest (lowest) set bit; ZF when `src` is 0.
    pub(package) fn bsx(self: &mut Self, rev: bool, sz: u32, dst: u8, src: u8) {
        let at = self.len();
        self.wgp(dst);
        self.rr_raw(0, ast::pick(rev, 0x0FBDu32, 0x0FBCu32), sz == 8, dst, src, false);
        if self.rec_ops {
            self.rec_push(at, gbit(src), gbit(dst), 0, 0, 0, dst, src, sz as u8);
        }
    }

    /// BT: test bit `bit` of `rm` (4 or 8 bytes; sets CF, non-destructive).
    pub(package) fn bt_rr(self: &mut Self, sz: u32, rm: u8, bit: u8) {
        self.rr_raw(0, 0x0FA3, sz == 8, bit, rm, false);
    }

    /// BT: test constant bit `k` of `rm` (4 or 8 bytes; sets CF, non-destructive).
    pub(package) fn bt_ri(self: &mut Self, sz: u32, rm: u8, k: u32) {
        self.rr_raw(0, 0x0FBA, sz == 8, 4, rm, false);
        self.byte(k);
    }

    /// BTC: flip bit `k` of 64-bit `r`.
    pub(package) fn btc_ri(self: &mut Self, r: u8, k: u32) {
        self.wgp(r);
        self.rr_raw(0, 0x0FBA, true, 7, r, false);
        self.byte(k);
    }

    /// Reverse the bytes of `r` (4 or 8 bytes).
    pub(package) fn bswap(self: &mut Self, sz: u32, r: u8) {
        self.wgp(r);
        self.rex_rr(sz == 8, 0, r, false, false);
        self.byte(0x0F);
        self.byte(0xC8 + (r as u32 & 7));
    }

    /// MOVBE: `r` = the `sz` bytes at `m` reversed (`store`: the bytes of `r` reversed to `m`); 2, 4 or 8
    /// bytes.
    pub(package) fn movbe(self: &mut Self, store: bool, sz: u32, r: u8, m: Mem) {
        if !store {
            self.wgp(r);
        }
        self.osize(sz);
        self.rm_raw(0, ast::pick(store, 0x0F38F1u32, 0x0F38F0u32), sz == 8, r, m, false);
    }

    /// BMI1 ANDN: `dst` = !`a` & `b` (4 or 8 bytes).
    pub(package) fn andn(self: &mut Self, sz: u32, dst: u8, a: u8, b: u8) {
        self.wgp(dst);
        self.vex_rr_raw(0, 2, 0xF2, sz == 8, false, dst, a, b);
    }

    /// BMI1 BLSR (`BLSR`: `src & (src - 1)`), BLSMSK (`src ^ (src - 1)`) or BLSI (`src & -src`) into `dst`
    /// (4 or 8 bytes).
    pub(package) fn bls(self: &mut Self, kind: u8, sz: u32, dst: u8, src: u8) {
        self.wgp(dst);
        self.vex_rr_raw(0, 2, 0xF3, sz == 8, false, kind, dst, src);
    }

    /// BMI2 SHLX, SHRX or SARX (`op`: `SHL`, `SHR`, `SAR`): `dst` = `src` shifted by `cnt` modulo the width,
    /// no flags (4 or 8 bytes).
    pub(package) fn shiftx(self: &mut Self, op: u32, sz: u32, dst: u8, src: u8, cnt: u8) {
        self.wgp(dst);
        let pfx = if op == SHL {
            0x66u32
        } else if op == SAR {
            0xF3u32
        } else {
            0xF2u32
        };
        self.vex_rr_raw(pfx, 2, 0xF7, sz == 8, false, dst, cnt, src);
    }

    /// BMI2 RORX: `dst` = `src` rotated right by `k`, no flags (4 or 8 bytes).
    pub(package) fn rorx(self: &mut Self, sz: u32, dst: u8, src: u8, k: u32) {
        self.wgp(dst);
        self.vex_rr_raw(0xF2, 3, 0xF0, sz == 8, false, dst, 0, src);
        self.byte(k);
    }

    /// BMI2 MULX: `hi`:`lo` = rdx * `src` (64 bits, unsigned), no flags; `hi` the high half when both
    /// name one register.
    pub(package) fn mulx(self: &mut Self, hi: u8, lo: u8, src: u8) {
        self.wgp(hi);
        self.wgp(lo);
        self.vex_rr_raw(0xF2, 2, 0xF6, true, false, hi, lo, src);
    }

    /// `mulx` of the 8 bytes at `m`.
    pub(package) fn mulx_m(self: &mut Self, hi: u8, lo: u8, m: Mem) {
        self.wgp(hi);
        self.wgp(lo);
        self.vex_rm_raw(0xF2, 2, 0xF6, true, false, hi, lo, m);
    }

    /// xchg `r`, `[m]` (locked).
    pub(package) fn xchg_m(self: &mut Self, sz: u32, r: u8, m: Mem) {
        self.wgp(r);
        self.osize(sz);
        self.rm_raw(0, ast::pick(sz == 1, 0x86u32, 0x87u32), sz == 8, r, m, sz == 1);
    }

    /// lock xadd `[m]`, `r`.
    pub(package) fn lock_xadd(self: &mut Self, sz: u32, r: u8, m: Mem) {
        self.wgp(r);
        self.osize(sz);
        self.byte(0xF0);
        self.rm_raw(0, ast::pick(sz == 1, 0x0FC0u32, 0x0FC1u32), sz == 8, r, m, sz == 1);
    }

    /// lock cmpxchg `[m]`, `r` (compares with rax).
    pub(package) fn lock_cmpxchg(self: &mut Self, sz: u32, r: u8, m: Mem) {
        self.wgp(RAX);
        self.osize(sz);
        self.byte(0xF0);
        self.rm_raw(0, ast::pick(sz == 1, 0x0FB0u32, 0x0FB1u32), sz == 8, r, m, sz == 1);
    }

    pub(package) fn mfence(self: &mut Self) {
        self.byte(0x0F);
        self.byte(0xAE);
        self.byte(0xF0);
    }

    pub(package) fn ud2(self: &mut Self) {
        let at = self.len();
        self.byte(0x0F);
        self.byte(0x0B);
        if self.rec_ops {
            self.rec_push(at, 0, 0, 0, 0, XOP_NORET, 0xFF, 0xFF, 0);
        }
    }

    // ---- Control flow ----

    /// A jump of condition `cc` with a 32-bit displacement; the field's position.
    pub(package) fn jcc32(self: &mut Self, cc: u32) u32 {
        let s0 = self.len();
        self.byte(0x0F);
        self.byte(0x80 + cc);
        let at = self.len();
        self.jumps.push(at);
        self.d32(0);
        if self.rec_ops {
            self.rec_push(s0, 0, 0, 0, at as i32, XOP_JCC, 0xFF, 0xFF, 0);
        }
        return at;
    }

    /// A jump of condition `cc` to code position `to` (before it): 2 bytes when it reaches.
    pub(package) fn jcc_back(self: &mut Self, cc: u32, to: u32) {
        let s0 = self.len();
        let d = to as i64 - (s0 as i64 + 2);
        if d >= -128 {
            self.byte(0x70 + cc);
            self.byte(d as u32);
            if self.rec_ops {
                self.rec_push(s0, 0, 0, 0, to as i32, XOP_JCC | XOP_JBACK, 0xFF, 0xFF, 0);
            }
            return;
        }
        self.byte(0x0F);
        self.byte(0x80 + cc);
        let at = self.len();
        self.jumps.push(at);
        self.d32((to as i64 - (at as i64 + 4)) as u32);
        if self.rec_ops {
            self.rec_push(s0, 0, 0, 0, to as i32, XOP_JCC | XOP_JBACK, 0xFF, 0xFF, 0);
        }
    }

    /// A jump with a 32-bit displacement; the field's position.
    pub(package) fn jmp32(self: &mut Self) u32 {
        let s0 = self.len();
        self.byte(0xE9);
        let at = self.len();
        self.jumps.push(at);
        self.d32(0);
        if self.rec_ops {
            self.rec_push(s0, 0, 0, 0, at as i32, XOP_JMP, 0xFF, 0xFF, 0);
        }
        return at;
    }

    /// Of the jumps whose fields are `cands`, mark `dead` each `jmp` right after a `jmp` that no jump and no
    /// position of `also` (a table's entry) reaches: no code runs it.
    pub(package) fn unreached(self: &mut Self, cands: &Vector<u32>, also: &Vector<u32>) {
        let mut tos = replace(&mut self.rs.tos, Vector::<u32>::new());
        tos.truncate(0);
        tos.reserve(self.jumps.len() + also.len());
        for j in 0..self.jumps.len() {
            let d = self.jumps[j];
            tos.push((d as i64 + 4 + (read32(&self.b, d) as i32) as i64) as u32);
        }
        tos.extend_copy(also);
        tos.sort();
        let mut add = Vector::<u32>::new();
        for q in 0..cands.len() {
            let d = cands[q];
            if d >= 6 && self.b[d as usize - 1] == 0xE9 && self.b[d as usize - 6] == 0xE9 && tos.binary_search(&(d - 1)).is_err() && self.jumps.binary_search(
                &(d - 5),
            ).is_ok() && self.jumps.binary_search(&d).is_ok() && self.dead.binary_search(&(d - 5)).is_err() && self.dead.binary_search(
                &d,
            ).is_err() {
                add.push(d);
            }
        }
        if add.len() != 0 {
            self.dead.extend_copy(&add);
            self.dead.sort();
        }
        self.rs.tos = tos;
    }

    /// Point the 32-bit displacement field at `at` to code position `to`.
    pub(package) const fn land(self: &mut Self, at: u32, to: u32) {
        self.patch32(at, (to as i64 - (at as i64 + 4)) as u32);
        self.landed = to;
    }

    /// A call with a 32-bit displacement (for a relocation); the field's position.
    pub(package) fn call32(self: &mut Self) u32 {
        let s0 = self.len();
        self.call_use();
        self.byte(0xE8);
        let at = self.len();
        self.d32(0);
        if self.rec_ops {
            self.rec_push(s0, gbit(RSP), 0, ~0u64, at as i32, XOP_CALL, 0xFF, 0xFF, 0);
        }
        return at;
    }

    /// A call of the address in `r`.
    pub(package) fn call_r(self: &mut Self, r: u8) {
        let s0 = self.len();
        self.call_use();
        self.rr_raw(0, 0xFF, false, 2, r, false);
        if self.rec_ops {
            self.rec_push(s0, gbit(r) | gbit(RSP), 0, ~0u64, 0, XOP_CALL, r, 0xFF, 0);
        }
    }

    pub(package) fn ret(self: &mut Self) {
        let s0 = self.len();
        self.byte(0xC3);
        if self.rec_ops {
            self.rec_push(s0, 0, 0, 0, 0, XOP_RET, 0xFF, 0xFF, 0);
        }
    }

    pub(package) fn push(self: &mut Self, r: u8) {
        self.call_use();
        if r >= 8 {
            self.byte(0x41);
        }
        self.byte(0x50 + (r as u32 & 7));
    }

    pub(package) fn pop(self: &mut Self, r: u8) {
        self.wgp(r);
        self.call_use();
        if r >= 8 {
            self.byte(0x41);
        }
        self.byte(0x58 + (r as u32 & 7));
    }

    // ---- SSE ----

    /// An SSE operation `dst` = `dst` op `src` of mandatory prefix `pfx` (0x66, 0xF2, 0xF3 or 0) and
    /// opcode `op` (`0F xx`).
    pub(package) fn sse_rr(self: &mut Self, pfx: u32, op: u32, dst: u8, src: u8) {
        let at = self.len();
        if op == 0x0F2E || op == 0x0F2F || op == 0x0F3817 {
            // ucomiss/sd, comiss/sd, ptest: flags only
        } else if op == 0x0F71 || op == 0x0F72 || op == 0x0F73 {
            self.wvec(src);
        } else if op == 0x0FC5 {
            self.wgp(dst);
        } else if op == 0x0F3A14 || op == 0x0F3A15 || op == 0x0F3A16 {
            self.wgp(src);
        } else {
            self.wvec(dst);
        }
        self.rr_raw(pfx, op, false, dst, src, false);
        if self.rec_ops {
            let (rd, wr) = if op == 0x0F2E || op == 0x0F2F || op == 0x0F3817 {
                (vbit(dst) | vbit(src), 0u64)
            } else if op == 0x0F71 || op == 0x0F72 || op == 0x0F73 {
                (vbit(src), vbit(src))
            } else if op == 0x0FC5 {
                (vbit(src), gbit(dst))
            } else if op == 0x0F3A14 || op == 0x0F3A15 || op == 0x0F3A16 {
                (vbit(dst), gbit(src))
            } else {
                let zr = (op == 0x0FEF || op == 0x0F57) && dst == src;
                (ast::pick(zr, 0u64, vbit(dst) | vbit(src)), vbit(dst))
            };
            self.rec_push(at, rd, wr, 0, 0, XOP_FP, 0xFF, 0xFF, 16);
            if op == 0x0F70 || op == 0x0F71 || op == 0x0F72 || op == 0x0F73 || op == 0x0FC2 || op == 0x0FC4 || op == 0x0FC5 || op == 0x0FC6 || op >> 8 == 0x0F3A {
                self.rec_imm = true;
            }
        }
    }

    /// Load `n` bytes (4, 8, 16, or 32 into a ymm register, 64 into a zmm one) at `m` into xmm `dst` (the
    /// bytes above zeroed).
    pub(package) fn vload(self: &mut Self, n: u32, dst: u8, m: Mem) {
        let at = self.len();
        self.wvec(dst);
        if n == 64 {
            self.zmov(true, dst, m);
        } else if n == 32 {
            self.ymov(true, dst, m);
        } else if n == 4 {
            self.rm_raw(0xF3, 0x0F10, false, dst, m, false);
        } else if n == 8 {
            self.rm_raw(0xF3, 0x0F7E, false, dst, m, false);
        } else {
            self.rm_raw(0xF3, 0x0F6F, false, dst, m, false);
        }
        if self.rec_ops {
            let is_sp = m.base == RSP && m.index == NOREG;
            let fl = XOP_FP | ast::pick(is_sp, XOP_SP_LD, 0u16);
            self.rec_push(at, mem_rd(m), vbit(dst), 0, m.disp, fl, 16 + dst, 0xFF, n as u8);
        }
    }

    /// Store the low `n` bytes (4, 8, 16, or 32 of a ymm register, 64 of a zmm one) of xmm `src` to `m`.
    pub(package) fn vstore(self: &mut Self, n: u32, src: u8, m: Mem) {
        let at = self.len();
        if n == 64 {
            self.zmov(false, src, m);
        } else if n == 32 {
            self.ymov(false, src, m);
        } else if n == 4 {
            self.rm_raw(0xF3, 0x0F11, false, src, m, false);
        } else if n == 8 {
            self.rm_raw(0x66, 0x0FD6, false, src, m, false);
        } else {
            self.rm_raw(0xF3, 0x0F7F, false, src, m, false);
        }
        if self.rec_ops {
            let is_sp = m.base == RSP && m.index == NOREG;
            let fl = XOP_FP | ast::pick(is_sp, XOP_SP_ST, 0u16);
            self.rec_push(at, mem_rd(m) | vbit(src), 0, 0, m.disp, fl, 16 + src, 0xFF, n as u8);
        }
    }

    /// Non-temporal integer store (`movnti m32/m64, r32/r64`); falls back to `store` for narrower widths.
    pub(package) fn store_nt(self: &mut Self, sz: u32, src: u8, m: Mem) {
        if sz == 4 {
            self.rm_raw(0, 0x0FC3, false, src, m, false);
        } else if sz == 8 {
            self.rm_raw(0, 0x0FC3, true, src, m, false);
        } else {
            self.store(sz, src, m);
        }
    }

    /// Non-temporal vector store (`movntdq`/`vmovntdq`); caller guarantees `m` is `n`-byte aligned.
    pub(package) fn vstore_nt(self: &mut Self, n: u32, src: u8, m: Mem, avx: bool) {
        if n == 64 {
            self.evex_m(0x66, 1, 0xE7, false, 2, src, 0, m, 64);
        } else if n == 32 {
            if src >= 16 {
                self.evex_m(0x66, 1, 0xE7, false, 1, src, 0, m, 32);
            } else {
                self.vex_rm_raw(0x66, 1, 0xE7, false, true, src, 0, m);
            }
        } else if n == 16 {
            if avx && src >= 16 {
                self.evex_m(0x66, 1, 0xE7, false, 0, src, 0, m, 16);
            } else if avx {
                self.vex_rm_raw(0x66, 1, 0xE7, false, false, src, 0, m);
            } else {
                self.rm_raw(0x66, 0x0FE7, false, src, m, false);
            }
        } else {
            self.vstore(n, src, m);
        }
    }

    /// Non-temporal vector load (`movntdqa`/`vmovntdqa`, SSE4.1+/AVX2+); caller guarantees `m` is `n`-byte aligned.
    pub(package) fn vload_nt(self: &mut Self, n: u32, dst: u8, m: Mem, sse41: bool, avx2: bool) {
        self.wvec(dst);
        if n == 64 && avx2 {
            self.evex_m(0x66, 2, 0x2A, false, 2, dst, 0, m, 64);
        } else if n == 32 && avx2 {
            if dst >= 16 {
                self.evex_m(0x66, 2, 0x2A, false, 1, dst, 0, m, 32);
            } else {
                self.vex_rm_raw(0x66, 2, 0x2A, false, true, dst, 0, m);
            }
        } else if n == 16 && sse41 {
            if avx2 && dst >= 16 {
                self.evex_m(0x66, 2, 0x2A, false, 0, dst, 0, m, 16);
            } else if avx2 {
                self.vex_rm_raw(0x66, 2, 0x2A, false, false, dst, 0, m);
            } else {
                self.rm_raw(0x66, 0x0F382A, false, dst, m, false);
            }
        } else {
            self.vload(n, dst, m);
        }
    }

    fn vex_rr_raw(self: &mut Self, pfx: u32, mm: u32, op: u32, w: bool, l: bool, dst: u8, src1: u8, src2: u8) {
        if (dst | src1 | src2) >= 16 {
            let f = evex_form(pfx, map_op(mm, op), dst, w, false);
            assert(f != EV_NONE, "x64: a VEX operation without an EVEX form on xmm16..xmm31");
            self.evex_r_raw(pfx, mm, op, ev_w(f, w), l as u32, dst, src1, src2);
            return;
        }
        let r = inv_bit(dst, 3) << 7;
        let b = inv_bit(src2, 3) << 5;
        let tail = inv_vvvv(src1) << 3 | l as u32 << 2 | pp_of(pfx);
        if mm == 1 && !w && b != 0 {
            self.byte(0xC5);
            self.byte(r | tail);
        } else {
            self.byte(0xC4);
            self.byte(r | 1u32 << 6 | b | mm);
            self.byte(w as u32 << 7 | tail);
        }
        self.byte(op);
        self.modrm_rr(dst, src2);
    }

    /// A VEX instruction on registers: `dst` (ModRM.reg) = `src1` (VEX.vvvv; 0 for none) op `src2`
    /// (ModRM.rm, an xmm or a general register), its legacy prefix `pfx` (0, 0x66, 0xF3 or 0xF2), opcode map
    /// `mm` (1: 0F, 2: 0F38, 3: 0F3A), opcode `op`, VEX.W `w`, 256 bits when `l`.
    pub(package) fn vex_rr(self: &mut Self, pfx: u32, mm: u32, op: u32, w: bool, l: bool, dst: u8, src1: u8, src2: u8) {
        if mm == 1 && (op == 0x2E || op == 0x2F) || mm == 2 && op == 0x17 {
            // flags only
        } else if mm == 1 && (op == 0x71 || op == 0x72 || op == 0x73) {
            self.wvec(src1);
        } else if mm == 1 && (op == 0xD7 || op == 0x50 || op == 0xC5) {
            self.wgp(dst);
        } else if mm == 3 && (op == 0x19 || op == 0x39 || op == 0x3B) {
            self.wvec(src2);
        } else if mm == 3 && (op == 0x14 || op == 0x15 || op == 0x16 || op == 0x17) || mm == 1 && op == 0x7E {
            self.wgp(src2);
        } else {
            self.wvec(dst);
        }
        self.vex_rr_raw(pfx, mm, op, w, l, dst, src1, src2);
    }

    fn vex_rm_raw(self: &mut Self, pfx: u32, mm: u32, op: u32, w: bool, l: bool, dst: u8, src1: u8, m: Mem) {
        if (dst | src1) >= 16 {
            let f = evex_form(pfx, map_op(mm, op), dst, w, true);
            assert(f != EV_NONE, "x64: a VEX operation without an EVEX form on xmm16..xmm31");
            self.evex_m(pfx, mm, op, ev_w(f, w), l as u32, dst, src1, m, ev_n(f, 16u32 << l as u32, w));
            return;
        }
        let r = inv_bit(dst, 3) << 7;
        let x = if m.index != NOREG {
            inv_bit(m.index, 3) << 6
        } else {
            1u32 << 6
        };
        let b = if m.base != RIP && m.base != NOREG {
            inv_bit(m.base, 3) << 5
        } else {
            1u32 << 5
        };
        let tail = inv_vvvv(src1) << 3 | l as u32 << 2 | pp_of(pfx);
        if mm == 1 && !w && x != 0 && b != 0 {
            self.byte(0xC5);
            self.byte(r | tail);
        } else {
            self.byte(0xC4);
            self.byte(r | x | b | mm);
            self.byte(w as u32 << 7 | tail);
        }
        self.byte(op);
        self.modrm_m(dst, m);
    }

    /// `vex_rr` with its second source at `m` (no alignment needed).
    pub(package) fn vex_rm(self: &mut Self, pfx: u32, mm: u32, op: u32, w: bool, l: bool, dst: u8, src1: u8, m: Mem) {
        self.wvec(dst);
        self.vex_rm_raw(pfx, mm, op, w, l, dst, src1, m);
    }

    /// An EVEX.512 instruction on registers, as `vex_rr` on zmm registers (or a mask or general register
    /// where the opcode takes one), unmasked; EVEX.W `w`.
    pub(package) fn evex_rr(self: &mut Self, pfx: u32, mm: u32, op: u32, w: bool, dst: u8, src1: u8, src2: u8) {
        if mm == 1 && (op == 0x71 || op == 0x72 || op == 0x73) {
            self.wvec(src1);
        } else if mm == 3 && (op == 0x19 || op == 0x39 || op == 0x3B) {
            self.wvec(src2);
        } else if mm == 3 && (op == 0x14 || op == 0x15 || op == 0x16 || op == 0x17) {
            self.wgp(src2);
        } else {
            self.wvec(dst);
        }
        self.evex_r_raw(pfx, mm, op, w, 2, dst, src1, src2);
    }

    /// Every bit of the low `n` bytes (16, 32, 64) of xmm `r` set: `vpternlogd r, r, r, 0xFF` (EVEX.66.0F3A.W0
    /// 25), for zmm registers and xmm16..xmm31, which `pcmpeqd` cannot write.
    pub(package) fn vones(self: &mut Self, n: u32, r: u8) {
        self.wvec(r);
        self.evex_r_raw(0x66, 3, 0x25, false, n / 32, r, r, r);
        self.byte(0xFF);
    }

    // The EVEX prefix with opmask `km` (0..7) and zeroing `z`: legacy prefix `pfx`, opcode map `mm`, EVEX.W `w`,
    // vector length `ll` (0: 128 bits, 1: 256, 2: 512), ModRM.reg `reg`, `v` in V'vvvv (0 for none), and the
    // ModRM.rm extension bits `x` and `b` (inverted, as the prefix holds them).
    fn evex_pk(self: &mut Self, pfx: u32, mm: u32, w: bool, ll: u32, reg: u8, v: u8, x: u32, b: u32, km: u8, z: bool) {
        self.byte(0x62);
        // P0: R X B R' 0 m m m.
        self.byte(inv_bit(reg, 3) << 7 | x << 6 | b << 5 | inv_bit(reg, 4) << 4 | mm);
        // P1: W vvvv 1 pp.
        self.byte(w as u32 << 7 | inv_vvvv(v) << 3 | 4 | pp_of(pfx));
        // P2: z L'L b V' aaa.
        self.byte(z as u32 << 7 | ll << 5 | inv_bit(v, 4) << 3 | km as u32 & 7);
    }

    fn evex_p(self: &mut Self, pfx: u32, mm: u32, w: bool, ll: u32, reg: u8, v: u8, x: u32, b: u32) {
        self.evex_pk(pfx, mm, w, ll, reg, v, x, b, 0, false);
    }

    fn evex_r_raw(self: &mut Self, pfx: u32, mm: u32, op: u32, w: bool, ll: u32, reg: u8, v: u8, rm: u8) {
        self.evex_p(pfx, mm, w, ll, reg, v, inv_bit(rm, 4), inv_bit(rm, 3));
        self.byte(op);
        self.modrm_rr(reg, rm);
    }

    /// An EVEX instruction on registers: `reg` (ModRM.reg), `v` (V'vvvv), `rm` (ModRM.rm, an xmm or a general
    /// register: EVEX.X holds its fifth bit), vector length `ll` (0: 128 bits, 1: 256, 2: 512).
    pub(package) fn evex_r(self: &mut Self, pfx: u32, mm: u32, op: u32, w: bool, ll: u32, reg: u8, v: u8, rm: u8) {
        self.wvec(reg);
        self.evex_r_raw(pfx, mm, op, w, ll, reg, v, rm);
    }

    /// Masked EVEX register-register instruction into vector `reg` (`vpblendm{b,w,d,q}` etc.).
    pub(package) fn evex_rk(
        self: &mut Self,
        pfx: u32,
        mm: u32,
        op: u32,
        w: bool,
        ll: u32,
        reg: u8,
        v: u8,
        rm: u8,
        km: u8,
        z: bool,
    ) {
        self.wvec(reg);
        self.evex_pk(pfx, mm, w, ll, reg, v, inv_bit(rm, 4), inv_bit(rm, 3), km, z);
        self.byte(op);
        self.modrm_rr(reg, rm);
    }

    /// EVEX vector compare/test into opmask register `kreg` (1..7) at length `ll` (0: 128, 1: 256, 2: 512).
    pub(package) fn evex_cmp_k(self: &mut Self, pfx: u32, mm: u32, op: u32, w: bool, ll: u32, kreg: u8, v: u8, rm: u8) {
        self.evex_pk(pfx, mm, w, ll, kreg, v, inv_bit(rm, 4), inv_bit(rm, 3), 0, false);
        self.byte(op);
        self.modrm_rr(kreg, rm);
    }

    /// Masked AVX-512 `vmovdqu{8,16,32,64}` load (`!store`, optional zero-masking `z`) or store (`store`, `z`
    /// must be false) at memory `m` with opmask `km` (1..7), lane width `eb` (1, 2, 4, 8), and length `ll`
    /// (0: 128, 1: 256, 2: 512). TupleType = Full Mem (`disp8*N` with `N = 16 << ll`).
    pub(package) fn evex_mk(self: &mut Self, eb: u32, store: bool, ll: u32, reg: u8, m: Mem, km: u8, z: bool) {
        if !store {
            self.wvec(reg);
        }
        let pfx: u32 = if eb <= 2 {
            0xF2u32
        } else {
            0xF3u32
        };
        let w = eb == 2 || eb == 8;
        let op: u32 = if store {
            0x7Fu32
        } else {
            0x6Fu32
        };
        let x = if m.index != NOREG {
            inv_bit(m.index, 3)
        } else {
            1u32
        };
        let b = if m.base != RIP && m.base != NOREG {
            inv_bit(m.base, 3)
        } else {
            1u32
        };
        self.evex_pk(pfx, 1, w, ll, reg, 0, x, b, km, !store && z);
        self.byte(op);
        self.modrm_n(reg, m, (16u32 << ll) as i32);
    }

    /// Move GP register `gp` into AVX-512 opmask `kreg` (`kmov{b,w,d,q} kreg, gp` for `lanes` <= 8/16/32/64).
    pub(package) fn kmov_kr(self: &mut Self, lanes: u32, kreg: u8, gp: u8) {
        let pfx: u32 = if lanes <= 8 {
            0x66u32
        } else if lanes <= 16 {
            0u32
        } else {
            0xF2u32
        };
        let w = lanes > 32;
        self.vex_rr_raw(pfx, 1, 0x92, w, false, kreg, 0, gp);
    }

    /// Move AVX-512 opmask `kreg` into GP register `gp` (`kmov{b,w,d,q} gp, kreg` for `lanes` <= 8/16/32/64).
    pub(package) fn kmov_rk(self: &mut Self, lanes: u32, gp: u8, kreg: u8) {
        self.wgp(gp);
        let pfx: u32 = if lanes <= 8 {
            0x66u32
        } else if lanes <= 16 {
            0u32
        } else {
            0xF2u32
        };
        let w = lanes > 32;
        self.vex_rr_raw(pfx, 1, 0x93, w, false, gp, 0, kreg);
    }

    // `evex_r` with ModRM.rm memory operand `m`, its 8-bit displacement counted in `n`-byte units.
    fn evex_m(self: &mut Self, pfx: u32, mm: u32, op: u32, w: bool, ll: u32, reg: u8, v: u8, m: Mem, n: i32) {
        let x = if m.index != NOREG {
            inv_bit(m.index, 3)
        } else {
            1u32
        };
        let b = if m.base != RIP && m.base != NOREG {
            inv_bit(m.base, 3)
        } else {
            1u32
        };
        self.evex_p(pfx, mm, w, ll, reg, v, x, b);
        self.byte(op);
        self.modrm_n(reg, m, n);
    }

    /// EVEX register-memory instruction into vector `reg` (`vbroadcastss`/`vbroadcastsd` etc.), `disp8*n`.
    pub(package) fn evex_rm(
        self: &mut Self,
        pfx: u32,
        mm: u32,
        op: u32,
        w: bool,
        ll: u32,
        reg: u8,
        v: u8,
        m: Mem,
        n: i32,
    ) {
        self.wvec(reg);
        self.evex_m(pfx, mm, op, w, ll, reg, v, m, n);
    }

    /// EVEX register-memory instruction with embedded broadcast (`EVEX.b = 1`, `{1toN}`), Tuple1 Scalar (`disp8*n`).
    pub(package) fn evex_rm_bcst(
        self: &mut Self,
        pfx: u32,
        mm: u32,
        op: u32,
        w: bool,
        ll: u32,
        reg: u8,
        v: u8,
        m: Mem,
        n: i32,
    ) {
        self.wvec(reg);
        let x = if m.index != NOREG {
            inv_bit(m.index, 3)
        } else {
            1u32
        };
        let b = if m.base != RIP && m.base != NOREG {
            inv_bit(m.base, 3)
        } else {
            1u32
        };
        self.byte(0x62);
        self.byte(inv_bit(reg, 3) << 7 | x << 6 | b << 5 | inv_bit(reg, 4) << 4 | mm);
        self.byte(w as u32 << 7 | inv_vvvv(v) << 3 | 4 | pp_of(pfx));
        self.byte(ll << 5 | 0x10 | inv_bit(v, 4) << 3);
        self.byte(op);
        self.modrm_n(reg, m, n);
    }

    // `rr` (`rm` when `mem`, at `m`) of an SSE operation with a register of xmm16..xmm31: its EVEX.128 form
    // (`evex_form`), the destination its first source too where the legacy form reads it.
    // Legacy SSE operation `op` on xmm0..xmm15 in its VEX form (`vex`): the two-operand forms' destination
    // as the first source too (`vex_shape`). The choices are LLVM's: a register move whose source alone
    // needs VEX.B takes the store form, and a commutative packed operation swaps its sources then (the
    // 2-byte prefix); `blendv`'s implied xmm0 is the fourth operand of another opcode.
    fn sse_vex(self: &mut Self, pfx: u32, op: u32, w: bool, reg: u8, rm: u8, m: Mem, mem: bool) {
        let o = op & 0xFF;
        let esc = op >> 8;
        let map = if esc == 0x0F {
            1u32
        } else if esc == 0x0F38 {
            2u32
        } else {
            3u32
        };
        if map == 2 && (o == 0x10 || o == 0x14 || o == 0x15) {
            assert(!mem, "x64: a blend by xmm0 of a memory operand");
            let vo = if o == 0x10 {
                0x4Cu32
            } else {
                0x4Au32 + (o & 1)
            };
            self.vex_rr_raw(0x66, 3, vo, false, false, reg, reg, rm);
            self.byte(0);
            return;
        }
        // `gf2p8affineqb` and its inverse take W1.
        let vw = w || map == 3 && (o == 0xCE || o == 0xCF);
        let sh = vex_shape(pfx, op, mem);
        let v = if sh == EV_NDS {
            reg
        } else if sh == EV_NDD || sh == EV_NDM {
            rm
        } else {
            0
        };
        if mem {
            self.vex_rm_raw(pfx, map, o, vw, false, reg, v, m);
            return;
        }
        if map == 1 && rm >= 8 && reg < 8 {
            let scalar = pfx == 0xF3 || pfx == 0xF2;
            if o == 0x10 || o == 0x28 || o == 0x6F {
                // The store form: the source in ModRM.reg (a scalar move's first source stays in vvvv).
                self.vex_rr_raw(pfx, 1, ast::pick(o == 0x6F, 0x7Fu32, o + 1), false, false, rm, v, reg);
                return;
            }
            if o == 0x7E && pfx == 0xF3 {
                self.vex_rr_raw(0x66, 1, 0xD6, false, false, rm, 0, reg);
                return;
            }
            if !scalar && !vw && commutes(o) {
                self.vex_rr_raw(pfx, 1, o, false, false, reg, rm, v);
                return;
            }
        }
        self.vex_rr_raw(pfx, map, o, vw, false, reg, v, rm);
    }
    fn sse_evex(self: &mut Self, pfx: u32, op: u32, w: bool, reg: u8, rm: u8, m: Mem, mem: bool) {
        let f = evex_form(pfx, op, reg, w, mem);
        assert(f != EV_NONE, "x64: an SSE operation without an EVEX form on xmm16..xmm31");
        let sh = f & EV_SHAPE;
        let v = if sh == EV_NDS {
            reg
        } else if sh == EV_NDD || sh == EV_NDM {
            rm
        } else {
            0
        };
        let mm = op >> 8 & 0xFF;
        let map = if mm == 0x0F {
            1u32
        } else if mm == 0x38 {
            2u32
        } else {
            3u32
        };
        if mem {
            self.evex_m(pfx, map, op & 0xFF, ev_w(f, w), 0, reg, v, m, ev_n(f, 16, w));
        } else {
            self.evex_r_raw(pfx, map, op & 0xFF, ev_w(f, w), 0, reg, v, rm);
        }
    }

    /// vzeroupper: the ymm registers' upper halves zeroed, before code of the legacy SSE encoding.
    pub(package) fn vzeroupper(self: &mut Self) {
        self.written |= 0xFFFFu64 << 16;
        self.byte(0xC5);
        self.byte(0xF8);
        self.byte(0x77);
    }

    /// xmm `dst` = xmm `src` (all 16 bytes).
    pub(package) fn vmov(self: &mut Self, dst: u8, src: u8) {
        if dst != src {
            let at = self.len();
            self.wvec(dst);
            self.rr_raw(0, 0x0F28, false, dst, src, false);
            if self.rec_ops {
                self.rec_push(at, vbit(src), vbit(dst), 0, 0, XOP_COPY | XOP_FP | XOP_PURE, 16 + dst, 16 + src, 16);
            }
        }
    }

    /// xmm `dst` = the low `sz` bytes (4 or 8) of `src`, the rest zeroed.
    pub(package) fn movd_to_x(self: &mut Self, sz: u32, dst: u8, src: u8) {
        let at = self.len();
        self.wvec(dst);
        self.rr_raw(0x66, 0x0F6E, sz == 8, dst, src, false);
        if self.rec_ops {
            self.rec_push(at, gbit(src), vbit(dst), 0, 0, XOP_FP, 16 + dst, src, sz as u8);
        }
    }

    /// `dst` = the low `sz` bytes (4 or 8) of xmm `src`.
    pub(package) fn movd_from_x(self: &mut Self, sz: u32, dst: u8, src: u8) {
        let at = self.len();
        self.wgp(dst);
        self.rr_raw(0x66, 0x0F7E, sz == 8, src, dst, false);
        if self.rec_ops {
            self.rec_push(at, vbit(src), gbit(dst), 0, 0, XOP_FP, dst, 16 + src, sz as u8);
        }
    }

    /// cvtsi2ss or cvtsi2sd (`d`) xmm `dst` = the signed `sz`-byte (4 or 8) integer in `src`.
    pub(package) fn cvtsi2f(self: &mut Self, d: bool, sz: u32, dst: u8, src: u8) {
        let at = self.len();
        self.wvec(dst);
        self.rr_raw(ast::pick(d, 0xF2u32, 0xF3u32), 0x0F2A, sz == 8, dst, src, false);
        if self.rec_ops {
            self.rec_push(at, gbit(src) | vbit(dst), vbit(dst), 0, 0, XOP_FP, 16 + dst, src, sz as u8);
        }
    }

    /// cvttss2si or cvttsd2si (`d`): `dst` = xmm `src` truncated to a signed `sz`-byte integer
    /// (0x80..0 when out of range or NaN).
    pub(package) fn cvtf2si(self: &mut Self, d: bool, sz: u32, dst: u8, src: u8) {
        let at = self.len();
        self.wgp(dst);
        self.rr_raw(ast::pick(d, 0xF2u32, 0xF3u32), 0x0F2C, sz == 8, dst, src, false);
        if self.rec_ops {
            self.rec_push(at, vbit(src), gbit(dst), 0, 0, XOP_FP, dst, 16 + src, sz as u8);
        }
    }

    /// vfmadd231sd (`d`) or vfmadd231ss: xmm `dst` = xmm `a` * xmm `b` + xmm `dst` (VEX.LIG.66.0F38 B9).
    pub(package) fn vfma231(self: &mut Self, d: bool, dst: u8, a: u8, b: u8) {
        let at = self.len();
        self.wvec(dst);
        if (dst | a | b) >= 16 {
            self.evex_r_raw(0x66, 2, 0xB9, d, 0, dst, a, b);
        } else {
            self.byte(0xC4);
            self.byte(inv_bit(dst, 3) << 7 | 1u32 << 6 | inv_bit(b, 3) << 5 | 2);
            self.byte(ast::pick(d, 0x80u32, 0u32) | inv_vvvv(a) << 3 | 1);
            self.byte(0xB9);
            self.modrm_rr(dst, b);
        }
        if self.rec_ops {
            self.rec_push(at, vbit(dst) | vbit(a) | vbit(b), vbit(dst), 0, 0, XOP_FP, 16 + dst, 0xFF, 8);
        }
    }

    // ---- Wide vector moves (the AVX forms the C ABI needs) ----

    /// vmovdqu of 32 bytes (VEX.256): ymm `r` from (`load`) or to `m`.
    pub(package) fn ymov(self: &mut Self, load: bool, r: u8, m: Mem) {
        if load {
            self.wvec(r);
        }
        if r >= 16 {
            // vmovdqu32 (EVEX.256.F3.0F.W0).
            self.evex_m(0xF3, 1, ast::pick(load, 0x6Fu32, 0x7Fu32), false, 1, r, 0, m, 32);
            return;
        }
        // Map 0F, prefix F3, L = 1: the two-byte form unless the index or the base needs its REX bit.
        let rb = inv_bit(r, 3) << 7;
        let xb = if m.index != NOREG {
            inv_bit(m.index, 3) << 6
        } else {
            1u32 << 6
        };
        let bb = if m.base != RIP && m.base != NOREG {
            inv_bit(m.base, 3) << 5
        } else {
            1u32 << 5
        };
        if (xb | bb) == 0x60 {
            self.byte(0xC5);
            self.byte(rb | 0x78 | 4 | 2);
        } else {
            self.byte(0xC4);
            self.byte(rb | xb | bb | 1);
            self.byte(0x78 | 4 | 2);
        }
        self.byte(ast::pick(load, 0x6Fu32, 0x7Fu32));
        self.modrm_m(r, m);
    }

    /// vmovdqu64 of 64 bytes (EVEX.512): zmm `r` from (`load`) or to `m`. Its 8-bit displacement counts
    /// in 64-byte units.
    pub(package) fn zmov(self: &mut Self, load: bool, r: u8, m: Mem) {
        if load {
            self.wvec(r);
        }
        self.evex_m(0xF3, 1, ast::pick(load, 0x6Fu32, 0x7Fu32), true, 2, r, 0, m, 64);
    }
}

// The VEX and EVEX `pp` field of legacy prefix `pfx` (0, 0x66, 0xF3 or 0xF2).
pub(package) const fn pp_of(pfx: u32) u32 {
    return if pfx == 0x66 {
        1
    } else if pfx == 0xF3 {
        2
    } else if pfx == 0xF2 {
        3
    } else {
        0
    };
}

// Bit `k` (3 or 4) of register `r` inverted: VEX's and EVEX's R, X and B (bit 3), EVEX's R', X and V' (bit 4).
const fn inv_bit(r: u32, k: u32) u32 {
    return ~r >> k & 1;
}

// VEX's and EVEX's vvvv of register `v`: its low four bits inverted.
const fn inv_vvvv(v: u32) u32 {
    return ~v & 15;
}

// The ModRM mod of a displacement `disp` from a base whose low bits are `base`: 0 none, 1 eight bits counted in
// `n8`-byte units, 2 thirty-two bits. rbp and r13 as a base (101) take a displacement even when it is 0: mod
// 00 with rm or base 101 reads a 32-bit displacement and no base.
const fn disp_mod(disp: i32, base: u32, n8: i32) u32 {
    if disp == 0 && base != 5 {
        return 0;
    }
    if disp % n8 == 0 && disp / n8 >= -128 && disp / n8 < 128 {
        return 1;
    }
    return 2;
}

// `evex_form`: EVEX.W (0, 1, or the operation's REX.W or VEX.W); the legacy form's operand shape (`EV_MOV`:
// no V'vvvv; `EV_NDS`: the destination, ModRM.reg, is the first source too; `EV_NDD`: the destination,
// ModRM.rm, is V'vvvv, ModRM.reg an opcode digit; `EV_NDM`: the destination, ModRM.rm, is the first
// source too); and the unit of the 8-bit displacement (the tuple's N): the vector's bytes, half, a quarter or
// an eighth of them, 1, 2, 4, 8 or 16 bytes, or 4 bytes with W0 and 8 with W1.
const EV_NONE: u32 = 0xFFFFFFFF;
const EV_W0: u32 = 0;
const EV_W1: u32 = 1;
const EV_WW: u32 = 2;
const EV_SHAPE: u32 = 12;
const EV_MOV: u32 = 0;
const EV_NDS: u32 = 4;
const EV_NDD: u32 = 8;
const EV_NDM: u32 = 12;
const EV_FULL: u32 = 0;
const EV_HALF: u32 = 16;
const EV_QUARTER: u32 = 32;
const EV_EIGHTH: u32 = 48;
const EV_N1: u32 = 64;
const EV_N2: u32 = 80;
const EV_N4: u32 = 96;
const EV_N8: u32 = 112;
const EV_N16: u32 = 128;
const EV_NW: u32 = 144;

// Whether `op` (escapes included) is an SSE operation: one with a VEX form. Not the SHA operations
// (`0F 38 C8`..`CD`, `0F 3A CC`), which have none.
const fn sse_op(op: u32) bool {
    let o = op & 0xFF;
    let esc = op >> 8;
    return if esc == 0x0F {
        o >= 0x10 && o <= 0x17 || o >= 0x28 && o <= 0x2F || o >= 0x50 && o <= 0x7F || o == 0xC2 || o >= 0xC4 && o <= 0xC6 || o >= 0xD0
    } else if esc == 0x0F38 {
        o < 0xF0 && (o < 0xC8 || o > 0xCD)
    } else {
        esc == 0x0F3A && o != 0xCC
    };
}

// The operand shape of the VEX form of legacy SSE operation `op` (`sse_op`; `mem`: on memory): `EV_MOV`,
// `EV_NDS`, `EV_NDD` or `EV_NDM`.
const fn vex_shape(pfx: u32, op: u32, mem: bool) u32 {
    let o = op & 0xFF;
    let esc = op >> 8;
    let scalar = pfx == 0xF3 || pfx == 0xF2;
    if esc == 0x0F {
        // The moves: a scalar one between registers keeps the destination's other lanes.
        if o == 0x10 || o == 0x11 {
            return if !scalar || mem {
                EV_MOV
            } else if o == 0x10 {
                EV_NDS
            } else {
                EV_NDM
            };
        }
        // `movlps`, `movhps`, `movhlps`, `movlhps`; `movddup`, `movsldup`, `movshdup` (F2, F3).
        if o == 0x12 || o == 0x16 {
            return ast::pick(scalar, EV_MOV, EV_NDS);
        }
        // Square roots, reciprocals and float conversions: the scalar ones keep the other lanes.
        if o >= 0x51 && o <= 0x53 || o == 0x5A {
            return ast::pick(scalar, EV_NDS, EV_MOV);
        }
        if o == 0x2A {
            return EV_NDS;
        }
        if o >= 0x71 && o <= 0x73 {
            return EV_NDD;
        }
        let mov = o == 0x13 || o == 0x17 || o >= 0x28 && o <= 0x2F || o == 0x50 || o == 0x5B || o >= 0x6E && o <= 0x70 || o == 0x7E || o == 0x7F || o == 0xC5 || o == 0xD6 || o == 0xD7 || o == 0xE6 || o == 0xE7 || o == 0xF0 || o == 0xF7;
        return ast::pick(mov, EV_MOV, EV_NDS);
    }
    if esc == 0x0F38 {
        // `ptest`, `pabs`, `pmovsx`, `pmovzx`, `movntdqa`, `phminposuw`, `aesimc`.
        let mov = o == 0x17 || o >= 0x1C && o <= 0x1E || o >= 0x20 && o <= 0x25 || o == 0x2A || o >= 0x30 && o <= 0x35 || o == 0x41 || o == 0xDB;
        return ast::pick(mov, EV_MOV, EV_NDS);
    }
    // 0F 3A: the packed `round`, the lane extracts, the string compares, `aeskeygenassist`.
    let mov = o == 0x08 || o == 0x09 || o >= 0x14 && o <= 0x17 || o >= 0x60 && o <= 0x63 || o == 0xDF;
    return ast::pick(mov, EV_MOV, EV_NDS);
}

// The packed operations 0F `o` that commute, a bit each: the float `and`, `or`, `xor`, `add` and `mul`,
// the integer `and`, `or`, `xor`, `add`, saturating `add`, `pcmpeq`, `pavg`, `pmin` and `pmax` (sw, ub),
// `pmull`, `pmulh`, `pmuludq`, `pmaddwd` and `psadbw`.
const COMMUTES: [u64; 4] = [0, 0x0070000003D00000, 0, 0x7070FC397C300000];

// Whether packed operation 0F `o` commutes (LLVM swaps its sources for the 2-byte VEX prefix).
const fn commutes(o: u32) bool {
    return (COMMUTES[(o >> 6) as usize] >> (o & 63) as u64 & 1) != 0;
}

// The opcode `op` of VEX map `mm` (1: 0F, 2: 0F 38, 3: 0F 3A) as `evex_form` takes it.
const fn map_op(mm: u32, op: u32) u32 {
    return if mm == 1 {
        0x0F00 | op
    } else if mm == 2 {
        0x0F3800 | op
    } else {
        0x0F3A00 | op
    };
}

// EVEX.W of form `f` for an operation of REX.W or VEX.W `w`.
const fn ev_w(f: u32, w: bool) bool {
    return (f & 3) == EV_W1 || (f & 3) == EV_WW && w;
}

// The unit of form `f`'s 8-bit displacement on `vl`-byte vectors, W `w`.
const fn ev_n(f: u32, vl: u32, w: bool) i32 {
    let k = f >> 4;
    return if k < 4 {
        (vl >> k) as i32
    } else if k < 9 {
        1i32 << (k - 4) as i32
    } else if w {
        8
    } else {
        4
    };
}

// The EVEX form of SSE or AVX operation `op` (`0F xx`, `0F 38 xx`, `0F 3A xx`) of legacy prefix (VEX.pp) `pfx`,
// ModRM.reg `dg` (an opcode digit), REX.W or VEX.W `w`, on a memory operand when `mem` (`EV_*`). EV_NONE for
// an operation without one of the same result: comparisons into vectors (EVEX's write mask registers),
// blends on vector masks, mask extractions, `ptest`, horizontal sums, `vperm2i128`.
const fn evex_form(pfx: u32, op: u32, dg: u8, w: bool, mem: bool) u32 {
    let o = op & 0xFF;
    let map = op >> 8;
    let p66 = pfx == 0x66;
    let ss = pfx == 0xF3;
    let sd = pfx == 0xF2;
    let n0 = pfx == 0;
    if map == 0x0F {
        // Floats: single (no prefix, F3) W0, double (66, F2) W1; the scalar ones (F3, F2) read 4 or 8 bytes.
        let fw = ast::pick(p66 || sd, EV_W1, EV_W0);
        let fs = if ss {
            EV_N4
        } else if sd {
            EV_N8
        } else {
            EV_FULL
        };
        if o == 0x10 || o == 0x11 {
            return if (ss || sd) && mem {
                fw | fs
            } else if ss || sd {
                fw | fs | ast::pick(o == 0x10, EV_NDS, EV_NDM)
            } else {
                fw
            };
        }
        if (o == 0x12 || o == 0x16) && (n0 || p66 && mem) {
            return fw | EV_NDS | ast::pick(mem, EV_N8, EV_FULL);
        }
        if o == 0x12 && sd {
            return EV_W1 | EV_N8;
        }
        if (o == 0x12 || o == 0x16) && ss {
            return EV_W0;
        }
        if (o == 0x13 || o == 0x17) && (n0 || p66) {
            return fw | EV_N8;
        }
        if (o == 0x14 || o == 0x15 || o >= 0x54 && o <= 0x57 || o == 0xC6) && (n0 || p66) {
            return fw | EV_NDS;
        }
        if (o == 0x28 || o == 0x29) && (n0 || p66) {
            return fw;
        }
        if o == 0x2A && (ss || sd) {
            return EV_WW | EV_NDS | EV_NW;
        }
        if (o == 0x2C || o == 0x2D) && (ss || sd) {
            return EV_WW | fs;
        }
        if (o == 0x2E || o == 0x2F) && (n0 || p66) {
            return fw | ast::pick(p66, EV_N8, EV_N4);
        }
        if o == 0x51 {
            return fw | fs | ast::pick(ss || sd, EV_NDS, EV_MOV);
        }
        if o >= 0x58 && o <= 0x5F && o != 0x5A && o != 0x5B {
            return fw | fs | EV_NDS;
        }
        if o == 0x5A {
            return if n0 {
                EV_W0 | EV_HALF
            } else if p66 {
                EV_W1
            } else {
                fw | fs | EV_NDS
            };
        }
        if o == 0x5B {
            return EV_W0;
        }
        if o == 0xE6 && !n0 {
            return if ss {
                EV_W0 | EV_HALF
            } else {
                EV_W1
            };
        }
        if (o == 0x6E || o == 0x7E) && p66 {
            return EV_WW | EV_NW;
        }
        if o == 0x7E && ss || o == 0xD6 && p66 {
            return EV_W1 | EV_N8;
        }
        if (o == 0x6F || o == 0x7F) && (p66 || ss) {
            return EV_W0;
        }
        if o == 0x70 && !n0 {
            return EV_W0;
        }
        if !p66 {
            return EV_NONE;
        }
        // Shifts by an immediate: `psrlq` and `psllq` (73 /2, /6) take W1.
        if o >= 0x71 && o <= 0x73 && !mem {
            return EV_NDD | ast::pick(o == 0x73 && (dg == 2 || dg == 6), EV_W1, EV_W0);
        }
        if o == 0xC4 {
            return EV_W0 | EV_NDS | EV_N2;
        }
        if o == 0xC5 && !mem {
            return EV_W0;
        }
        // The integer lane operations; those of 64-bit lanes take W1, shifts by a vector read 16 bytes.
        let lane = o >= 0x60 && o <= 0x6D && (o < 0x64 || o > 0x66) || o >= 0xD1 && o <= 0xFE && o != 0xD6 && o != 0xD7 && o != 0xE6 && o != 0xE7 && o != 0xF0 && o != 0xF7;
        if lane {
            let q = o == 0xD4 || o == 0xFB || o == 0xF4 || o == 0x6C || o == 0x6D || o == 0xD3 || o == 0xF3;
            let sh = o == 0xD1 || o == 0xD2 || o == 0xD3 || o == 0xE1 || o == 0xE2 || o == 0xF1 || o == 0xF2 || o == 0xF3;
            return EV_NDS | ast::pick(q, EV_W1, EV_W0) | ast::pick(sh, EV_N16, EV_FULL);
        }
        return EV_NONE;
    }
    if !p66 {
        return EV_NONE;
    }
    if map == 0x0F38 {
        if o == 0x00 || o == 0x04 || o == 0x0B || o == 0x2B || o >= 0x38 && o <= 0x40 || o == 0x16 || o == 0x36 || o == 0x0C || o == 0x50 {
            return EV_W0 | EV_NDS;
        }
        if o == 0x28 || o == 0x0D {
            return EV_W1 | EV_NDS;
        }
        if o == 0x1C || o == 0x1D || o == 0x1E {
            return EV_W0;
        }
        // `pmovsx`, `pmovzx`: from half (bw, wd, dq), a quarter (bd, wq) or an eighth (bq) of the vector.
        if o >= 0x20 && o <= 0x25 || o >= 0x30 && o <= 0x35 {
            let k = o & 0xF;
            return if k == 1 || k == 4 {
                EV_QUARTER
            } else if k == 2 {
                EV_EIGHTH
            } else {
                EV_HALF
            };
        }
        if o == 0x13 {
            return EV_W0 | EV_HALF;
        }
        if o == 0x18 || o == 0x58 {
            return EV_W0 | EV_N4;
        }
        if o == 0x19 || o == 0x59 {
            return EV_W1 | EV_N8;
        }
        if o == 0x78 {
            return EV_W0 | EV_N1;
        }
        if o == 0x79 {
            return EV_W0 | EV_N2;
        }
        if o == 0x1A || o == 0x5A {
            return EV_W0 | EV_N16;
        }
        if o == 0x45 || o == 0x47 {
            return EV_WW | EV_NDS;
        }
        if o == 0x46 && !w {
            return EV_W0 | EV_NDS;
        }
        // The fused multiply-adds (96..9F, A6..AF, B6..BF): single or double by W; the scalar ones (odd, 9 and
        // up) read one lane.
        let lo = o & 0xF;
        if o >= 0x96 && o <= 0xBF && lo >= 6 {
            return EV_WW | EV_NDS | ast::pick(lo >= 9 && (lo & 1) == 1, EV_NW, EV_FULL);
        }
        return EV_NONE;
    }
    // 0F 3A: `round` as `vrndscale` (the same immediate's low bits), lane inserts and extracts, AVX2
    // permutations, 128-bit inserts and extracts (`vinsertf32x4`, `vextracti32x4`), `vcvtps2ph`.
    return if o == 0x08 || o == 0x04 {
        EV_W0
    } else if o == 0x09 || o == 0x00 || o == 0x01 || o == 0x05 {
        EV_W1
    } else if o == 0x0A {
        EV_W0 | EV_NDS | EV_N4
    } else if o == 0x0B {
        EV_W1 | EV_NDS | EV_N8
    } else if o == 0x0F {
        EV_W0 | EV_NDS
    } else if o == 0x14 {
        EV_W0 | EV_N1
    } else if o == 0x15 {
        EV_W0 | EV_N2
    } else if o == 0x16 {
        EV_WW | EV_NW
    } else if o == 0x17 {
        EV_W0 | EV_N4
    } else if o == 0x20 {
        EV_W0 | EV_NDS | EV_N1
    } else if o == 0x21 {
        EV_W0 | EV_NDS | EV_N4
    } else if o == 0x22 {
        EV_WW | EV_NDS | EV_NW
    } else if o == 0x18 || o == 0x38 {
        EV_W0 | EV_NDS | EV_N16
    } else if o == 0x19 || o == 0x39 {
        EV_W0 | EV_N16
    } else if o == 0x1D {
        EV_W0 | EV_HALF
    } else {
        EV_NONE
    };
}

// The little-endian 32 bits of `b` at `at`.
pub(package) const fn read32(b: &Vector<u8>, at: u32) u32 {
    let i = at as usize;
    return b[i] as u32 | b[i + 1] as u32 << 8 | b[i + 2] as u32 << 16 | b[i + 3] as u32 << 24;
}

// The positions of `heads` (ascending) below `x`.
const fn upto(heads: &Vector<u32>, x: u32) u32 {
    let mut lo: usize = 0;
    let mut hi = heads.len();
    while lo < hi {
        let mid = (lo + hi) / 2;
        if heads[mid] < x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo as u32;
}

// Code position `x` after `relax`: `moved`, past the no-ops before each head at or below it (`pad_at`).
const fn placed(op: &Vector<u32>, cut: &Vector<u32>, heads: &Vector<u32>, pad_at: &Vector<u32>, x: u32) u32 {
    let n = upto(heads, x + 1);
    return moved(op, cut, x) + pad_at[n as usize];
}

// `n` (at most 15) bytes of no-ops: the recommended multi-byte `nop` forms, at most 8 bytes each.
fn nops(out: &mut Vector<u8>, n: u32) {
    let forms: [u64; 9] = [
        0,
        0x90,
        0x9066,
        0x001F0F,
        0x00401F0F,
        0x0000441F0F,
        0x0000441F0F66,
        0x00000000801F0F,
        0x0000000000841F0F,
    ];
    let mut left = n;
    while left > 0 {
        let k = left.min(8);
        for q in 0..k {
            out.push((forms[k as usize] >> 8 * q as u64) as u8);
        }
        left -= k;
    }
}

// Code position `x` after `relax` shortens the jumps whose first bytes `op` (ascending) lie before it, by
// `cut` (`cut[k]`: the bytes the jumps before jump k save).
const fn moved(op: &Vector<u32>, cut: &Vector<u32>, x: u32) u32 {
    // The jumps before `x`: the first index whose first byte is at or past it.
    let mut lo: usize = 0;
    let mut hi = op.len();
    while lo < hi {
        let mid = (lo + hi) / 2;
        if op[mid] < x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return x - cut[lo];
}

// ---- The encodings, proved ----

// A register number of 0 to 31 splits into ModRM's three bits (or SIB's), bit 3 (REX's R, X and B as it is,
// VEX's and EVEX's inverted) and bit 4 (EVEX's R', X and V', inverted); EVEX's vvvv holds the low four bits
// inverted. The processor puts each back together.
@prove_exhaustive
lemma reg_fields(r: u32)
    requires r < 32
    ensures ((r >> 3 & 1) << 3 | r & 7) == (r & 15)
    ensures ((inv_bit(r, 3) ^ 1) << 3 | (inv_bit(r, 4) ^ 1) << 4 | r & 7) == r
    ensures (inv_vvvv(r) ^ 15 | (inv_bit(r, 4) ^ 1) << 4) == r
    ensures inv_bit(r, 3) < 2 && inv_bit(r, 4) < 2 && inv_vvvv(r) < 16
{}

// A byte of -128 to 127 is the value once the processor sign-extends it.
lemma byte_holds(q: i32)
    requires q >= -128 && q < 128
    ensures (((q as u32 & 0xFF) as u8) as i8) as i32 == q
{}

// A quotient without remainder times the divisor is the dividend.
lemma exact_quotient(d: i32, n: i32)
    requires n > 0 && n <= 64 && d % n == 0
    ensures d / n * n == d
{}

// `disp_mod`, `modrm_n`: mod 0 holds no displacement and never names base 101 (which reads none and a 32-bit
// displacement); mod 1's byte, the quotient's low eight bits, is the displacement in `n8`-byte units once
// the processor sign-extends it (EVEX's compressed displacement, 1 byte per unit without EVEX).
lemma disp_holds(disp: i32, base: u32, n8: i32)
    requires base < 8 && n8 > 0 && n8 <= 64
    ensures disp_mod(disp, base, n8) < 3
    ensures disp_mod(disp, base, n8) != 0 || disp == 0 && base != 5
    ensures disp_mod(disp, base, n8) != 1 || ((((disp / n8) as u32 & 0xFF) as u8) as i8) as i32 * n8 == disp
{
    if disp_mod(disp, base, n8) == 1 {
        byte_holds(disp / n8);
        exact_quotient(disp, n8);
    }
}

// `mov_ri`: a value of 32 bits is its immediate zero-extended (`mov r32, imm32`), a value of 33 to 64 bits
// whose top 33 bits are ones is its immediate sign-extended (`mov r/m64, imm32`); `movabs` takes the others.
lemma mov_ri_holds(v: u64)
    ensures v > 0xFFFFFFFF || (v as u32) as u64 == v
    ensures v < 0xFFFFFFFF80000000 || (((v as u32) as i32) as i64) as u64 == v
{}

// `alu_ri`: an immediate of -128 to 127 is its byte sign-extended (the `0x83` forms); a 16-bit operation
// reads the low 16 bits of the immediate, its two bytes.
lemma alu_ri_holds(k: i32)
    ensures k < -128 || k >= 128 || (((k as u32 & 0xFF) as u8) as i8) as i32 == k
    ensures (k as u32 & 0xFF | (k as u32 >> 8 & 0xFF) << 8) == (k as u32 & 0xFFFF)
{}

// `jcc_back`: a jump back to `to` from code position `len`. Its 2-byte form's byte, sign-extended, is the
// distance from the next instruction when it reaches (-128 to -2); else the 6-byte form's field, read as
// signed, is the distance from the end of the field, at `len + 2`.
lemma jcc_back_holds(to: i64, len: i64)
    requires to >= 0 && to <= len && len < 0x7FFFFFF0
    ensures to - (len + 2) < -128 || ((((to - (len + 2)) as u32 & 0xFF) as u8) as i8) as i64 + len + 2 == to
    ensures (((to - (len + 2 + 4)) as u32) as i32) as i64 + len + 2 + 4 == to
{}

// A 32-bit displacement field at `at` (`jcc32`, `jmp32`, the RIP-relative operands), patched to reach `to`:
// read as signed from the end of the field, it is `to`; `patch32` writes it as 4 bytes, low first.
lemma rel32_holds(at: i64, to: i64, x: u32)
    requires at >= 0 && to >= 0 && at < 0x7FFFFFF0 && to < 0x7FFFFFF0
    ensures (((to - (at + 4)) as u32) as i32) as i64 + at + 4 == to
    ensures (x & 0xFF | (x >> 8 & 0xFF) << 8 | (x >> 16 & 0xFF) << 16 | (x >> 24 & 0xFF) << 24) == x
{}

// Whether condition `cc` holds on the flags `f` (bit 0 CF, 1 ZF, 2 SF, 3 OF, 4 PF), as the processor tests
// it (Intel SDM, Jcc).
const fn cc_holds(cc: u32, f: u32) bool {
    let cf = (f & 1) != 0;
    let zf = (f & 2) != 0;
    let sf = (f & 4) != 0;
    let of = (f & 8) != 0;
    let pf = (f & 16) != 0;
    let c = cc >> 1;
    let t = if c == 0 {
        of
    } else if c == 1 {
        cf
    } else if c == 2 {
        zf
    } else if c == 3 {
        cf || zf
    } else if c == 4 {
        sf
    } else if c == 5 {
        pf
    } else if c == 6 {
        sf != of
    } else {
        zf || sf != of
    };
    return t != ((cc & 1) != 0);
}

// `invert`: the opposite condition holds where the condition does not, on every flags value.
@prove_exhaustive
lemma invert_holds(cc: u32, f: u32)
    requires cc < 16 && f < 32
    ensures invert(cc) < 16 && cc_holds(invert(cc), f) == !cc_holds(cc, f)
{}

// `pp_of`: the processor reads the prefix back from the `pp` field (00 none, 01 66, 10 F3, 11 F2).
lemma pp_holds(pfx: u32)
    requires pfx == 0 || pfx == 0x66 || pfx == 0xF3 || pfx == 0xF2
    ensures pp_of(pfx) < 4 && if pp_of(pfx) == 0 {
        0u32
    } else if pp_of(pfx) == 1 {
        0x66
    } else if pp_of(pfx) == 2 {
        0xF3
    } else {
        0xF2
    } == pfx
{}

// `ev_n`: the unit of an EVEX 8-bit displacement on 16-, 32- or 64-byte vectors is 1 to 64 bytes, the range
// `disp_holds` takes for `n8`.
lemma ev_n_holds(f: u32, vl: u32, w: bool)
    requires vl == 16 || vl == 32 || vl == 64
    ensures ev_n(f, vl, w) >= 1 && ev_n(f, vl, w) <= 64
{
    let k = f >> 4;
    if k < 4 {
        assert vl >> k >= 2 && vl >> k <= 64 by {
            if k == 0 {} else if k == 1 {} else if k == 2 {} else {}
        };
    } else if k < 9 {
        assert 1i32 << (k - 4) as i32 >= 1 && 1i32 << (k - 4) as i32 <= 16 by {};
    }
}

// `commutes`: the bits of `COMMUTES` are the operations its comment lists: `andps` 54, `orps` 56, `xorps` 57,
// `addps` 58, `mulps` 59, `pcmpeq` 74 to 76, `paddq` D4, `pmullw` D5, `pminub` DA, `pand` DB, `paddus` DC
// and DD, `pmaxub` DE, `pavg` E0 and E3, `pmulh` E4 and E5, `pminsw` EA, `por` EB, `padds` EC and ED,
// `pmaxsw` EE, `pxor` EF, `pmuludq` F4, `pmaddwd` F5, `psadbw` F6 and `padd` FC to FE.
@prove_exhaustive
lemma commutes_holds(o: u32)
    requires o < 256
    ensures commutes(o) == (o == 0x54 || o >= 0x56 && o <= 0x59 || o >= 0x74 && o <= 0x76 || o == 0xD4 || o == 0xD5 || o >= 0xDA && o <= 0xDE || o == 0xE0 || o >= 0xE3 && o <= 0xE5 || o >= 0xEA && o <= 0xEF || o >= 0xF4 && o <= 0xF6 || o >= 0xFC && o <= 0xFE)
{}

// REX prefix byte (`rex_rr`, `rex_m`): top nibble 0100, non-overlapping W/R/X/B bits round-trip cleanly.
@prove_exhaustive
lemma rex_byte_fields(w: bool, r: u32, x: u32, b: u32)
    requires r < 2 && x < 2 && b < 2
    ensures (0x40u32 | w as u32 << 3 | r << 2 | x << 1 | b) >> 4 == 4
    ensures ((0x40u32 | w as u32 << 3 | r << 2 | x << 1 | b) >> 3 & 1) == w as u32
    ensures ((0x40u32 | w as u32 << 3 | r << 2 | x << 1 | b) >> 2 & 1) == r
    ensures ((0x40u32 | w as u32 << 3 | r << 2 | x << 1 | b) >> 1 & 1) == x
    ensures ((0x40u32 | w as u32 << 3 | r << 2 | x << 1 | b) & 1) == b
{}

// ModRM byte (`modrm_rr`, `modrm_n`): non-overlapping mod (2 bits), reg (3 bits), rm (3 bits) round-trip.
@prove_exhaustive
lemma modrm_fields(md: u32, reg: u32, rm: u32)
    requires md < 4 && reg < 8 && rm < 8
    ensures (md << 6 | reg << 3 | rm) < 256
    ensures (md << 6 | reg << 3 | rm) >> 6 == md
    ensures ((md << 6 | reg << 3 | rm) >> 3 & 7) == reg
    ensures ((md << 6 | reg << 3 | rm) & 7) == rm
{}

// SIB byte (`modrm_n`): non-overlapping scale (2 bits, factor 1<<scale), index (3 bits), base (3 bits).
@prove_exhaustive
lemma sib_fields(scale: u32, idx: u32, base: u32)
    requires scale < 4 && idx < 8 && base < 8
    ensures (scale << 6 | idx << 3 | base) < 256
    ensures (scale << 6 | idx << 3 | base) >> 6 == scale
    ensures ((scale << 6 | idx << 3 | base) >> 3 & 7) == idx
    ensures ((scale << 6 | idx << 3 | base) & 7) == base
{}

// VEX 2-byte (`0xC5`) and 3-byte (`0xC4`) prefix packing (`vex_rr`, `vex_rm`): fields do not overlap and
// decode back to the exact registers, map, W, L, and pp; when `mm == 1 && !w && x == 1 && b == 1`, the
// 2-byte form encodes the exact same effective prefix bits as the 3-byte form.
lemma vex_fields(dst: u32, src1: u32, rm: u32, idx: u32, mm: u32, w: bool, l: bool, pfx: u32)
    requires dst < 16 && src1 < 16 && rm < 16 && idx < 16
    requires mm >= 1 && mm <= 3 && (pfx == 0 || pfx == 0x66 || pfx == 0xF3 || pfx == 0xF2)
    ensures (inv_bit(dst, 3) << 7 | inv_bit(idx, 3) << 6 | inv_bit(rm, 3) << 5 | mm) < 256
    ensures (((inv_bit(dst, 3) << 7 | inv_bit(idx, 3) << 6 | inv_bit(rm, 3) << 5 | mm) >> 7 ^ 1) << 3 | dst & 7) == dst
    ensures (((inv_bit(dst, 3) << 7 | inv_bit(idx, 3) << 6 | inv_bit(rm, 3) << 5 | mm) >> 6 & 1 ^ 1) << 3 | idx & 7) == idx
    ensures (((inv_bit(dst, 3) << 7 | inv_bit(idx, 3) << 6 | inv_bit(rm, 3) << 5 | mm) >> 5 & 1 ^ 1) << 3 | rm & 7) == rm
    ensures ((inv_bit(dst, 3) << 7 | inv_bit(idx, 3) << 6 | inv_bit(rm, 3) << 5 | mm) & 31) == mm
    ensures (w as u32 << 7 | inv_vvvv(src1) << 3 | l as u32 << 2 | pp_of(pfx)) < 256
    ensures (w as u32 << 7 | inv_vvvv(src1) << 3 | l as u32 << 2 | pp_of(pfx)) >> 7 == w as u32
    ensures ((w as u32 << 7 | inv_vvvv(src1) << 3 | l as u32 << 2 | pp_of(pfx)) >> 3 & 15 ^ 15) == src1
    ensures ((w as u32 << 7 | inv_vvvv(src1) << 3 | l as u32 << 2 | pp_of(pfx)) >> 2 & 1) == l as u32
    ensures ((w as u32 << 7 | inv_vvvv(src1) << 3 | l as u32 << 2 | pp_of(pfx)) & 3) == pp_of(pfx)
    ensures (inv_bit(dst, 3) << 7 | inv_vvvv(src1) << 3 | l as u32 << 2 | pp_of(pfx)) < 256
    ensures (((inv_bit(dst, 3) << 7 | inv_vvvv(src1) << 3 | l as u32 << 2 | pp_of(pfx)) >> 7 ^ 1) << 3 | dst & 7) == dst
    ensures ((inv_bit(dst, 3) << 7 | inv_vvvv(src1) << 3 | l as u32 << 2 | pp_of(pfx)) >> 3 & 15 ^ 15) == src1
    ensures ((inv_bit(dst, 3) << 7 | inv_vvvv(src1) << 3 | l as u32 << 2 | pp_of(pfx)) >> 2 & 1) == l as u32
    ensures ((inv_bit(dst, 3) << 7 | inv_vvvv(src1) << 3 | l as u32 << 2 | pp_of(pfx)) & 3) == pp_of(pfx)
{
    reg_fields(dst);
    reg_fields(src1);
    reg_fields(rm);
    reg_fields(idx);
    pp_holds(pfx);
}

// EVEX 3-byte payload (`evex_p`, `evex_r`): P0/P1/P2 pack full 5-bit register numbers (0..31), opcode map,
// W, LL, pp, and fixed bits (`P0[3]=0`, `P1[2]=1`, `P2[7]=0`, `P2[4]=0`, `P2[2:0]=0`) without overlap.
lemma evex_fields(reg: u32, v: u32, rm: u32, mm: u32, w: bool, ll: u32, pfx: u32)
    requires reg < 32 && v < 32 && rm < 32 && mm >= 1 && mm <= 3 && ll < 3
    requires pfx == 0 || pfx == 0x66 || pfx == 0xF3 || pfx == 0xF2
    ensures (inv_bit(reg, 3) << 7 | inv_bit(rm, 4) << 6 | inv_bit(rm, 3) << 5 | inv_bit(reg, 4) << 4 | mm) < 256
    ensures ((inv_bit(reg, 3) << 7 | inv_bit(rm, 4) << 6 | inv_bit(rm, 3) << 5 | inv_bit(reg, 4) << 4 | mm) >> 3 & 1) == 0
    ensures ((inv_bit(reg, 3) << 7 | inv_bit(rm, 4) << 6 | inv_bit(rm, 3) << 5 | inv_bit(reg, 4) << 4 | mm) & 7) == mm
    ensures (((inv_bit(reg, 3) << 7 | inv_bit(rm, 4) << 6 | inv_bit(rm, 3) << 5 | inv_bit(reg, 4) << 4 | mm) >> 7 ^ 1) << 3 | ((inv_bit(
        reg,
        3,
    ) << 7 | inv_bit(rm, 4) << 6 | inv_bit(rm, 3) << 5 | inv_bit(reg, 4) << 4 | mm) >> 4 & 1 ^ 1) << 4 | reg & 7) == reg
    ensures (((inv_bit(reg, 3) << 7 | inv_bit(rm, 4) << 6 | inv_bit(rm, 3) << 5 | inv_bit(reg, 4) << 4 | mm) >> 5 & 1 ^ 1) << 3 | ((inv_bit(
        reg,
        3,
    ) << 7 | inv_bit(rm, 4) << 6 | inv_bit(rm, 3) << 5 | inv_bit(reg, 4) << 4 | mm) >> 6 & 1 ^ 1) << 4 | rm & 7) == rm
    ensures (w as u32 << 7 | inv_vvvv(v) << 3 | 4 | pp_of(pfx)) < 256
    ensures ((w as u32 << 7 | inv_vvvv(v) << 3 | 4 | pp_of(pfx)) >> 2 & 1) == 1
    ensures (w as u32 << 7 | inv_vvvv(v) << 3 | 4 | pp_of(pfx)) >> 7 == w as u32
    ensures ((w as u32 << 7 | inv_vvvv(v) << 3 | 4 | pp_of(pfx)) & 3) == pp_of(pfx)
    ensures (ll << 5 | inv_bit(v, 4) << 3) < 256
    ensures ((ll << 5 | inv_bit(v, 4) << 3) >> 5 & 3) == ll
    ensures ((w as u32 << 7 | inv_vvvv(v) << 3 | 4 | pp_of(pfx)) >> 3 & 15 ^ 15 | ((ll << 5 | inv_bit(v, 4) << 3) >> 3 & 1 ^ 1) << 4) == v
{
    reg_fields(reg);
    reg_fields(v);
    reg_fields(rm);
    pp_holds(pfx);
}

// `test_ri` narrowing: when `k <= 0x7F`, 8-bit `test r8, imm8` produces the exact same ZF, SF (= 0), and
// low-byte parity (PF) as 32-bit and 64-bit `test r, imm32`; when `k <= 0x7FFFFFFF`, 32-bit `test r32, imm32`
// produces the exact same ZF, SF (= 0), and PF as 64-bit `test r64, imm32`. (CF = OF = 0 in all widths.)
lemma test_ri_narrow_holds(a: u64, k: u32)
    ensures k > 0x7F || (a as u8 & k as u8) == 0 == ((a & ((k as i32) as i64) as u64) == 0)
    ensures k > 0x7F || (a as u8 & k as u8) == 0 == ((a as u32 & k) == 0)
    ensures k > 0x7F || (a as u8 & k as u8) >> 7 == 0 && (a as u32 & k) >> 31 == 0 && (a & ((k as i32) as i64) as u64) >> 63 == 0
    ensures k > 0x7F || (a as u8 & k as u8) == (a & ((k as i32) as i64) as u64 & 0xFF) as u8
    ensures k > 0x7FFFFFFF || (a as u32 & k) == 0 == ((a & ((k as i32) as i64) as u64) == 0)
    ensures k > 0x7FFFFFFF || (a as u32 & k) >> 31 == 0 && (a & ((k as i32) as i64) as u64) >> 63 == 0
    ensures k > 0x7FFFFFFF || (a as u32 & k & 0xFF) == (a & ((k as i32) as i64) as u64 & 0xFF) as u32
{}

// `alu_ri` with `AND` on 64 bits and `k >= 0`: 32-bit `and r32, imm` zero-extends to the exact 64-bit
// result and sets the exact same ZF, SF (= 0), and low-byte parity (PF) as 64-bit `and r64, imm32`.
lemma and_ri_32_equiv_64(a: u64, k: i32)
    requires k >= 0
    ensures (a as u32 & k as u32) as u64 == (a & (k as i64) as u64)
    ensures (a as u32 & k as u32) == 0 == ((a & (k as i64) as u64) == 0)
    ensures (a as u32 & k as u32) >> 31 == 0 && (a & (k as i64) as u64) >> 63 == 0
    ensures (a as u32 & k as u32 & 0xFF) == (a & (k as i64) as u64 & 0xFF) as u32
{}

// `x & 0xFFFFFFFF` on 64 bits equals zero-extending the low 32 bits (`mov r32, r32`), and `xor r32, r32`
// zeros all 64 bits via implicit 32-bit zero-extension.
lemma and_mask32_mov32_holds(a: u64)
    ensures (a as u32) as u64 == (a & 0xFFFFFFFF)
    ensures (a as u32 ^ a as u32) as u64 == 0
{}

// `push` / `pop` single-byte opcode (`0x50 + rd`, `0x58 + rd`) with REX.B recovers the 4-bit register.
@prove_exhaustive
lemma push_pop_opcode_holds(r: u32)
    requires r < 16
    ensures 0x50u32 + (r & 7) >= 0x50 && 0x50u32 + (r & 7) <= 0x57
    ensures 0x58u32 + (r & 7) >= 0x58 && 0x58u32 + (r & 7) <= 0x5F
    ensures ((r >> 3 & 1) << 3 | 0x50u32 + (r & 7) - 0x50) == r
    ensures ((r >> 3 & 1) << 3 | 0x58u32 + (r & 7) - 0x58) == r
{}

// `imul_ri` (`0x6B` imm8 form): -128..127 sign-extends back to `k`.
lemma imul_ri_holds(k: i32)
    ensures k < -128 || k >= 128 || (((k as u32 & 0xFF) as u8) as i8) as i32 == k
{}

// `d64`: 8-byte little-endian encoding round-trips back to `x`.
lemma d64_le_holds(x: u64)
    ensures (x & 0xFF | (x >> 8 & 0xFF) << 8 | (x >> 16 & 0xFF) << 16 | (x >> 24 & 0xFF) << 24 | (x >> 32 & 0xFF) << 32 | (x >> 40 & 0xFF) << 40 | (x >> 48 & 0xFF) << 48 | (x >> 56 & 0xFF) << 56) == x
{}

// `map_op`: maps VEX/EVEX map number (1..3) and opcode byte to legacy escape-prefixed opcode and round-trips.
@prove_exhaustive
lemma map_op_holds(mm: u32, op: u32)
    requires mm >= 1 && mm <= 3 && op < 256
    ensures (map_op(mm, op) & 0xFF) == op
    ensures map_op(mm, op) >> 8 == if mm == 1 {
        0x0Fu32
    } else if mm == 2 {
        0x0F38u32
    } else {
        0x0F3Au32
    }
{}
