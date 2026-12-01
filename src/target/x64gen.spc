// The x86-64 code generator: LIR bodies to machine code in one pass per body (after TPDE, Schwarz, Kamm
// and Engelke 2025), into an object (`codegen::obj`), under the System V calling convention, with the
// SSE2 baseline every x86-64 processor has.
//
// Values: an integer up to 64 bits or a pointer lives in a general register, a float in an xmm register;
// an i128 or a vector lives in its stack slot. A register's upper bits beyond an i8, i16 or i32 value
// are undefined: an operation that reads them extends first. Registers are allocated greedily as the
// instructions encode; a value dies at its last use in the block that ends its live range, a value live
// past its block is in its home (a stack slot, or a callee-saved register held for its whole range when it
// is defined in a loop) before the block's branch, and a block whose only predecessor falls through to it
// keeps the register state. Constants and symbol and slot addresses rematerialize at each use. A
// two-operand instruction writes its first operand's register when that operand dies there.
//
// Registers: rax, rcx, rdx, rsi, rdi, r8, r9 and xmm0..xmm13 are allocated; rbx, r12..r15 hold loop values
// (SysV keeps no xmm register across a call); r10, r11, xmm14 and xmm15 are scratch; rbp is the frame
// pointer. An instruction that needs a fixed register (a shift count in cl, a division in rdx:rax) moves
// that register's value elsewhere first. Frame (from rsp up): the outgoing stack arguments, the LIR slots,
// the spills and memory values; then the callee-saved registers and rbp, which rbp points at.
import lir::ir as *;
import codegen::live as lv;
import lir::switches as sws;
import lir::inline as inl;
import codegen::place;
import codegen::place as *;
import lir::verify as lver;
import codegen::obj as ob;
import codegen::dwarf as dw;
import codegen::abi as ab;
import target::x64 as x;
import target::x64asm as xa;
import target::sysv as cc;
import target::win64 as w64;
import ir::core as core;
import std::float as fl;
import target::assembler as asmr;
import target::intrin as intrin;
import ast::ast as ast;

const V0: u8 = 16; // register number of xmm0: general registers are 0..15, xmm0..xmm31 16..47

// Where a function of `size` bytes goes, whose loops of at most LINE bytes that hold a call are `loops`
// (start << 32 | end, offsets in it): the log2 of its alignment (16, 32 or 64 bytes) and the fill
// bytes between that boundary and its first byte (a multiple of 16), the least alignment that leaves the
// fewest line boundaries inside those loops and, when it has at most LINE bytes, inside it.
const fn line_fit(size: u32, loops: &Vector<u64>) (u8, u8) {
    let mut bad: [u32; 4] = [0, 0, 0, 0];
    for r in 0..4u32 {
        bad[r as usize] = (size <= LINE && 16 * r + size > LINE) as u32;
        for q in 0..loops.len() {
            let s = (loops[q] >> 32) as u32;
            bad[r as usize] += ((16 * r + s) % LINE + (loops[q] as u32 - s) > LINE) as u32;
        }
    }
    let m = bad[0].min(bad[1]).min(bad[2]).min(bad[3]);
    if bad[0] == m && bad[1] == m && bad[2] == m && bad[3] == m {
        return (4, 0);
    }
    if bad[0] == m && bad[2] == m {
        return (5, 0);
    }
    if bad[1] == m && bad[3] == m {
        return (5, 16);
    }
    for r in 0..4u8 {
        if bad[r as usize] == m {
            return (6, 16 * r);
        }
    }
    return (4, 0);
}

// The register number of part `pa`.
const fn preg(pa: ab::Part) u8 {
    return pa.reg + ast::pick(pa.v, V0, 0);
}

// The in-place operations `Gen::chain_ret` follows to a return.
const CHAIN_STEPS: u32 = 4;
// `over_user` looks this many instructions past a value for the step that writes over it.
const OVER_REACH: u32 = 8;
// The float functions `call` computes in place (`Gen::float_fn`): none, `fabs`, `round`.
const FF_NONE: u8 = 0;
const FF_ABS: u8 = 1;
const FF_ROUND: u8 = 2;
// A line of the instruction cache and of the processor's fetch, in bytes: a boundary between two lines
// inside a function, or a loop with a call, that fits one line costs up to a third of its time
// (`line_fit`).
const LINE: u32 = 64;
// Scratch registers; the vector ones are the ABI's (`Gen.vs0`, `Gen.vs1`).
const S0: u8 = 10; // r10
const S1: u8 = 11; // r11
// A jump table entry's target that is a position in the code, not a block (`Gen.jt`).
const JT_CODE: u32 = 0x80000000;
// A division looks this many instructions ahead for its remainder (`int_op`).
const DIV_REACH: u32 = 8;
// `Gen.over_x`: the emitter at hand reads every operand before it writes its result (`def_read`).
const OVER_ALL: u32 = NONE - 1;
// Whether `Gen::needs` counts the registers of an instruction of operation `op` whose class keeps `class`
// (`Gen::need_class`): one that takes a register per general operand and result and no other, but
// `extra_reg`'s. Measured on the compiler, the test suite, the benchmarks, the vector kernels and a
// generated program per lane type that uses every `std::simd` operation at every lane count, built for
// Windows and Linux at the levels v1, v3 and v4 (129 million instructions): each kind here has at least
// 5000 cases in its class and none took more (a vector operation on xmm registers alone: `counted_vop`).
// A vector operation computed lane by lane (the class of 8) takes up to 8 registers and keeps its
// class's count, as every kind not listed does.
const fn counted_op(op: u8, class: u32) bool {
    if op == O_SELECT {
        return class <= 6;
    }
    if op == O_BR {
        return class <= 5;
    }
    if op == O_VOP {
        return class == 4;
    }
    if class == 8 {
        return op == O_LOAD || op == O_STORE || op == O_VEXTRACT || op == O_VINSERT;
    }
    if class == 5 {
        return op == O_OR;
    }
    return class == 4 && (op >= O_ICONST && op <= O_MUL || op >= O_AND && op <= O_XOR || op == O_ADDO || op == O_SUBO || op >= O_ICMP && op <= O_FNEG || op == O_SEXT || op == O_ZEXT || op == O_TRUNC || op >= O_BITCAST && op <= O_MEMSET || op == O_ALOAD || op == O_CALL || op == O_JMP || op == O_RET || op == O_PANIC || op == O_UNREACHABLE || op >= O_CLZ && op <= O_POPCNT || op == O_SPLAT || op == O_VCMP || op == O_VSEL || op == O_VUNZIP || op == O_FSQRT || op == O_VZIPLO || op == O_VZIPHI || op == O_VINSERT);
}

// Whether `Gen::needs` counts vector operation `t` of the class of 4 (on xmm registers alone): the kinds
// with at least 5000 measured cases: the lane comparisons but `le`, a minimum, a maximum, and the
// reductions by sum, minimum, `and` and `or`.
const fn counted_vop(t: Inst) bool {
    let c = (t.aux & VOP_CODE) as u32;
    if c < core::OP_SIMD || c >= core::OP_CMP_LANES {
        return false;
    }
    let k = (c - core::OP_SIMD) as u8;
    return k == core::SIMD_CMP_EQ || k == core::SIMD_CMP_NE || k == core::SIMD_CMP_LT || k == core::SIMD_CMP_GT || k == core::SIMD_CMP_GE || k == core::SIMD_MIN || k == core::SIMD_MAX || k == core::SIMD_REDUCE_ADD || k == core::SIMD_REDUCE_MIN || k == core::SIMD_REDUCE_AND || k == core::SIMD_REDUCE_OR;
}

// The registers an instruction of operation `op` takes past its operands and result (`Gen::needs`): an
// overflow's flag, a copy's count, a call's target, and one spare for the bit counts and for the
// operations on floats and vectors, whose general registers are an address's.
const fn extra_reg(op: u8) u32 {
    return (op == O_ADDO || op == O_SUBO || op == O_MEMCPY || op == O_CALL || op >= O_FCMP && op <= O_FNEG || op >= O_CLZ && op <= O_POPCNT || op == O_VOP || op >= O_SPLAT && op <= O_VUNZIP || op >= O_FSQRT && op <= O_VINSERT) as u32;
}

// `zero_run` takes runs of ZERO_RUN to ZERO_RUN_MAX stores.
const ZERO_RUN: u32 = 4;
const ZERO_RUN_MAX: u32 = 32;

// Register sets (bit `r` for register number `r`) and vector scratch registers, per ABI: System V
// saves no vector register; Microsoft x64 saves rsi, rdi and xmm6..xmm15, so its scratch ones are xmm4
// and xmm5, and a body that takes one of xmm6..xmm13 saves it.
const XALLOC_SYSV: u64 = 0x3C7; // rax rcx rdx rsi rdi r8 r9
const XFIX_SYSV: u64 = 0xF008; // rbx r12 r13 r14 r15
const VALLOC_SYSV: u64 = 0x3FFF0000; // xmm0..xmm13
const XALLOC_WIN: u64 = 0x307; // rax rcx rdx r8 r9
// The caller-saved registers the plan may give a value (`plan_homes`): no register an
// instruction takes for itself (rax, rcx, rdx).
const XSCR_SYSV: u64 = 0x3C0; // rsi rdi r8 r9
const XSCR_WIN: u64 = 0x300; // r8 r9
const VSCR_SYSV: u64 = 0x3F000000; // xmm8..xmm13
// System V's xmm homes in a body that calls nothing that returns (`plan_homes`): no call's arguments and no
// intrinsic's template take xmm4..xmm7 there.
const VSCR_SYSV_BARE: u64 = 0x3FF00000; // xmm4..xmm13

const XFIX_WIN: u64 = 0xF0C8; // rbx rsi rdi r12 r13 r14 r15
// A sibling call's jump (`tails`) through the register in its low byte rather than to a symbol or r11.
const TAIL_REG: u32 = 0xFFFFFF00;

// `jmp r` (2 or 3 bytes), then `int3` to 5 bytes: the size of the `jmp rel32` it replaces.
const fn jmp_reg(r: u8) [u8; 5] {
    if r >= 8 {
        return [0x41, 0xFF, 0xE0 | r & 7, 0xCC, 0xCC];
    }
    return [0xFF, 0xE0 | r, 0xCC, 0xCC, 0xCC];
}
// The least integer registers the plan leaves an instruction (`Gen::needs`).
const NEED_MIN: u32 = 2;
const VALLOC_WIN: u64 = 0x3FCF0000; // xmm0..xmm3, xmm6..xmm13
// The caller-saved xmm homes of a body that calls nothing that returns (`plan_homes`).
const VSCR_WIN_BARE: u64 = 0xF0000; // xmm0..xmm3
const VSAVE_WIN: u64 = 0xFFC00000; // xmm6..xmm15
// xmm16..xmm31 (AVX-512): caller-saved under both ABIs. Only EVEX encodes them, so they hold homes alone
// (`lv::Sets.vu`), of values whose instructions all have EVEX forms (`Gen.vlow`).
const VUPPER: u64 = 0xFFFF00000000;

// The VEX opcode map and opcode of the minimum of integer lanes of `lb` (8 to 32) bits, signed with `sg`:
// pminsw, pminub (0F EA, DA); pminsb, pminsd, pminuw, pminud (0F38 38..3B). The maximum is 4 above.
const fn pmin_code(sg: bool, lb: u32) (u32, u32) {
    return if lb == 16 && sg {
        (1, 0xEA)
    } else if lb == 8 && !sg {
        (1, 0xDA)
    } else if lb == 8 {
        (2, 0x38)
    } else if lb == 32 && sg {
        (2, 0x39)
    } else if lb == 16 {
        (2, 0x3A)
    } else {
        (2, 0x3B)
    };
}

// `Gen::bytes_only` follows at most this many logic operations.
const BYTES_DEPTH: u32 = 3;

// The DWARF numbers of the general registers: rax, rdx, rcx, rbx, rsi, rdi, rbp, rsp, then r8..r15.
const DWARF_REG: [u8; 16] = [0, 2, 1, 3, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15];

// DW_CFA_advance_loc by `d` code bytes, in the shortest form.
fn cfa_advance(out: &mut Vector<u8>, d: u32) {
    if d < 64 {
        out.push((0x40 | d) as u8);
    } else if d < 256 {
        out.push(0x02);
        out.push(d as u8);
    } else {
        out.push(0x03);
        out.push(d as u8);
        out.push((d >> 8) as u8);
    }
}

// The Microsoft x64 UNWIND_INFO of a prologue of `pl` bytes into `out`: `push rbp` (1 byte; the `mov rbp,
// rsp` after it changes nothing the unwinder restores) when `fpush`, the pushes of `regs` ending at `push_at`, the
// allocation of `local` bytes ending at `alloc_end`, and the saves of xmm `xregs` at rsp + `xsave` +
// 16 j ending at `xsave_at`; with frame register `fp` (NOREG: none), its copy of rsp ending at `fp_at`,
// after which the prologue aligns rsp. The codes run backwards through the prologue.
fn win_unwind(
    out: &mut Vector<u8>,
    pl: u32,
    fpush: bool,
    push_at: &Vector<u32>,
    regs: &Vector<u8>,
    alloc_end: u32,
    local: u32,
    xsave_at: &Vector<u32>,
    xregs: &Vector<u8>,
    xsave: u32,
    fp: u8,
    fp_at: u32,
) {
    let mut codes = Vector::<u8>::new();
    // The frame register (NOREG: none) holds rsp after the allocation: UWOP_SET_FPREG, offset 0.
    if fp != NOREG {
        codes.push(fp_at as u8);
        codes.push(3);
    }
    let mut j = xregs.len();
    while j > 0 {
        j -= 1;
        let off = (xsave + 16 * j as u32) / 16;
        codes.push(xsave_at[j] as u8);
        if off <= 0xFFFF {
            codes.push(xregs[j] << 4 | 8);
            codes.push(off as u8);
            codes.push((off >> 8) as u8);
        } else {
            let b = off * 16;
            codes.push(xregs[j] << 4 | 9);
            for q in 0..4u32 {
                codes.push((b >> 8 * q) as u8);
            }
        }
    }
    if local != 0 {
        codes.push(alloc_end as u8);
        if local <= 128 {
            codes.push((local / 8 - 1 << 4 | 2) as u8);
        } else if local <= 524280 {
            codes.push(1);
            codes.push((local / 8) as u8);
            codes.push((local / 8 >> 8) as u8);
        } else {
            codes.push(1 << 4 | 1);
            for q in 0..4u32 {
                codes.push((local >> 8 * q) as u8);
            }
        }
    }
    let mut k = regs.len();
    while k > 0 {
        k -= 1;
        codes.push(push_at[k] as u8);
        codes.push(regs[k] << 4);
    }
    if fpush {
        codes.push(1);
        codes.push(5 << 4);
    }
    let n = codes.len() / 2;
    out.push(1);
    out.push(pl as u8);
    out.push(n as u8);
    out.push(ast::pick(fp != NOREG, fp, 0u8));
    out.extend_from_slice(&codes);
    if n % 2 != 0 {
        out.push(0);
        out.push(0);
    }
}

// Tick thunk `nm` (`place::tick_calls`), global and hidden, in the cold text: under a frame record it pushes
// the general registers a value may hold (rax, rcx, rdx, rsi, rdi, r8, r9 for System V; rax, rcx, rdx, r8,
// r9 for Microsoft x64, whose callee keeps rsi and rdi), aligns rsp and saves the vector registers the
// callee may write (xmm0..xmm15; xmm0..xmm5 above the 32-byte shadow space), calls `callees` in turn, puts
// the last result in r11d and restores them, so its callers lose r10 and r11 alone.
fn tick_thunk(o: &mut ob::Obj, win: bool, cold: str, nm: str, callees: []str<'static>) {
    let k = o.sym(nm);
    let wregs: []u8 = [0u8, 1, 2, 8, 9];
    let sregs: []u8 = [0u8, 1, 2, 6, 7, 8, 9];
    let regs = ast::pick(win, wregs, sregs);
    let nv: u32 = ast::pick(win, 6u32, 16u32);
    let base: u32 = ast::pick(win, 32u32, 0u32);
    let mut bs = Vector::<u8>::new();
    let mut rl = Vector::<CRel>::new();
    // push rbp; mov rbp, rsp.
    bs.extend_from_slice([0x55u8, 0x48, 0x89, 0xE5]);
    for q in 0..regs.len() {
        if regs[q] >= 8 {
            bs.push(0x41);
        }
        bs.push(0x50 + (regs[q] & 7));
    }
    // sub rsp, imm32; and rsp, -16.
    bs.extend_from_slice([0x48u8, 0x81, 0xEC]);
    let room = base + 16 * nv;
    for q in 0..4u32 {
        bs.push((room >> 8 * q) as u8);
    }
    bs.extend_from_slice([0x48u8, 0x83, 0xE4, 0xF0]);
    for q in 0..nv {
        tick_movups(&mut bs, 0x11, q as u8, base + 16 * q);
    }
    for c in 0..callees.len() {
        // call rel32.
        bs.push(0xE8);
        rl.push(CRel { at: bs.len() as u32, kind: x::R_PLT32, sym: o.sym(callees[c]), addend: -4 });
        bs.extend_from_slice([0u8, 0, 0, 0]);
    }
    // mov r11d, eax.
    bs.extend_from_slice([0x41u8, 0x89, 0xC3]);
    for q in 0..nv {
        tick_movups(&mut bs, 0x10, q as u8, base + 16 * q);
    }
    // lea rsp, [rbp - 8 * pushes]; the pops; pop rbp; ret.
    bs.extend_from_slice([0x48u8, 0x8D, 0x65, (256 - 8 * regs.len()) as u8]);
    let mut q = regs.len();
    while q > 0 {
        q -= 1;
        if regs[q] >= 8 {
            bs.push(0x41);
        }
        bs.push(0x58 + (regs[q] & 7));
    }
    bs.extend_from_slice([0x5Du8, 0xC3]);
    let named = o.named(cold, true);
    let sec = ast::pick(named == ob::NOSEC, ob::S_TEXT, named);
    let size = bs.len() as u32;
    let at = o.define(k, sec, 4, size, ob::SF_FUNC | ob::SF_GLOBAL | ob::SF_HIDDEN);
    o.put(sec, &bs);
    for q in 0..rl.len() {
        o.reloc(sec, rl[q].kind, at as u32 + rl[q].at, rl[q].sym, rl[q].addend);
    }
    // The prologue is `push rbp` and `mov rbp, rsp` (4 bytes); rbp then holds the CFA - 16.
    let c0 = o.cfi.len() as u32;
    if win {
        let none = Vector::<u32>::new();
        let nregs = Vector::<u8>::new();
        win_unwind(&mut o.cfi, 4, true, &none, &nregs, 0, 0, &none, &nregs, 0, 5, 4);
    } else {
        o.cfi.extend_from_slice([0x41u8, 0x0E, 16, 0x86, 2, 0x43, 0x0D, 6]);
    }
    o.frames.push(ob::OFrame { sym: k, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0, compact: 0, off: 0 });
}

// MOVUPS (`op` 0x11 a store, 0x10 a load) of xmm `r` at rsp + `off`.
fn tick_movups(bs: &mut Vector<u8>, op: u8, r: u8, off: u32) {
    if r >= 8 {
        bs.push(0x44);
    }
    bs.push(0x0F);
    bs.push(op);
    let rr = (r & 7) << 3;
    if off == 0 {
        bs.push(0x04 | rr);
        bs.push(0x24);
    } else if off < 128 {
        bs.push(0x44 | rr);
        bs.push(0x24);
        bs.push(off as u8);
    } else {
        bs.push(0x84 | rr);
        bs.push(0x24);
        for q in 0..4u32 {
            bs.push((off >> 8 * q) as u8);
        }
    }
}

// The layout of signature `sig` of body `b` into `out`, by Microsoft x64 (`win`; Super-C's own variant
// when `sc`) or System V.
fn classify(win: bool, sc: bool, b: &Body, sig: u32, ptr: u32, vregs: u32, out: &mut ab::CallLayout) {
    if win {
        w64::classify(b, sig, ptr, sc, out);
    } else {
        cc::classify(b, sig, ptr, vregs, out);
    }
}

// The code bytes of an instruction's code past which `adjoin` moves no comparison.
const ADJOIN_BYTES: u32 = 256;
// `XIns.kind`: a move, a load or a store, which reads and writes no flags; a comparison, which writes the
// flags alone; another instruction.
const XI_MOVE: u8 = 0;
const XI_CMP: u8 = 1;
const XI_OTHER: u8 = 2;

// An instruction `adjoin` reads (`x_inst`): its length (0: a form it does not know), its kind (`XI_*`), the
// registers a move writes and a comparison reads (bit r: general register r, bit 16 + r: vector register r),
// whether it reads or writes memory, whether it addresses memory from the code's address, and for an access
// at rsp plus a displacement alone (`sp`), the displacement and the bytes it may reach.
struct XIns {
    len: u32,
    kind: u8,
    wr: u64,
    rd: u64,
    load: bool,
    store: bool,
    rip: bool,
    sp: bool,
    disp: i32,
    size: u32,
}

// General register `r` as a register bit (`XIns`).
const fn gbit(r: u32) u64 {
    return 1u64 << r as u64;
}

// Byte register `r` as a register bit: without a REX prefix 4 to 7 are ah, ch, dh and bh.
const fn bbit(r: u32, rex: bool) u64 {
    if !rex && r >= 4 && r < 8 {
        return gbit(r - 4);
    }
    return gbit(r);
}

// Vector register `r` as a register bit (`XIns`).
const fn vbit(r: u32) u64 {
    return 1u64 << (16 + r) as u64;
}

// The instruction at code byte `p` of `b` (which ends at `n`) as `adjoin` reads it: the moves `mov`, `movzx`,
// `movsx`, `movsxd`, `lea`, `movd`, `movq`, `movss`, `movsd`, `movaps`, `movups`, `movdqa`, `movdqu` (legacy or
// VEX); the comparisons `cmp`, `test`, `ucomis`, `comis`, `ptest`; other integer operations, `cmov` and `setcc`
// by their length alone. Length 0 for another form.
const fn x_inst(b: &Vector<u8>, p: u32, n: u32) XIns {
    let mut x = XIns {
        len: 0,
        kind: XI_OTHER,
        wr: 0,
        rd: 0,
        load: false,
        store: false,
        rip: false,
        sp: false,
        disp: 0,
        size: 0,
    };
    let mut q = p;
    let mut p66 = false;
    let mut pf3 = false;
    let mut pf2 = false;
    // Each step reads one prefix: at most 3.
    while q < n && q - p < 3 && (b[q as usize] == 0x66 || b[q as usize] == 0xF2 || b[q as usize] == 0xF3) {
        p66 = p66 || b[q as usize] == 0x66;
        pf3 = pf3 || b[q as usize] == 0xF3;
        pf2 = pf2 || b[q as usize] == 0xF2;
        q += 1;
    }
    let mut rex: u32 = 0;
    let mut has_rex = false;
    let mut map: u32 = 0;
    let mut vl = false;
    if q + 2 < n && (b[q as usize] == 0xC5 || b[q as usize] == 0xC4) {
        let v1 = b[q as usize + 1] as u32;
        let (r_, x_, b_, w_, pp) = if b[q as usize] == 0xC5 {
            q += 2;
            (1 - (v1 >> 7), 0u32, 0u32, 0u32, v1 & 3)
        } else {
            let v2 = b[q as usize + 2] as u32;
            if (v1 & 31) < 1 || (v1 & 31) > 3 {
                return x;
            }
            map = (v1 & 31) - 1;
            q += 3;
            (1 - (v1 >> 7), 1 - (v1 >> 6 & 1), 1 - (v1 >> 5 & 1), v2 >> 7, v2 & 3)
        };
        vl = (b[q as usize - 1] >> 2 & 1) == 1;
        map += 1;
        rex = 0x40 | w_ << 3 | r_ << 2 | x_ << 1 | b_;
        has_rex = true;
        p66 = pp == 1;
        pf3 = pp == 2;
        pf2 = pp == 3;
    } else {
        if q < n && (b[q as usize] & 0xF0) == 0x40 {
            rex = b[q as usize];
            has_rex = true;
            q += 1;
        }
        if q + 1 < n && b[q as usize] == 0x0F {
            q += 1;
            map = 1;
            if b[q as usize] == 0x38 || b[q as usize] == 0x3A {
                map = ast::pick(b[q as usize] == 0x38, 2u32, 3u32);
                q += 1;
            }
        }
    }
    if q >= n {
        return x;
    }
    let op = b[q as usize] as u32;
    q += 1;
    let w = (rex >> 3 & 1) == 1;
    let imm_v: u32 = ast::pick(p66, 2u32, 4u32);
    let pfx = p66 || pf3 || pf2;
    // The form: whether a ModRM byte follows, the immediate's bytes; the kind is set below.
    let mut modrm = true;
    let mut imm: u32 = 0;
    let mut form: u32 = 0;
    if map == 0 {
        if op <= 0x3B && (op & 7) <= 3 {
            // add, or, adc, sbb, and, sub, xor, cmp of a register and a register or memory.
            form = ast::pick(op >= 0x38, 2u32, 0u32);
        } else if op == 0x3C || op == 0xA8 {
            modrm = false;
            imm = 1;
            form = 3;
        } else if op == 0x3D || op == 0xA9 {
            modrm = false;
            imm = imm_v;
            form = 3;
        } else if op == 0x84 || op == 0x85 {
            form = 2;
        } else if op == 0x80 || op == 0x83 || op == 0x81 {
            imm = ast::pick(op == 0x81, imm_v, 1u32);
            form = 4;
        } else if op == 0xF6 || op == 0xF7 {
            form = 5;
        } else if op == 0x88 || op == 0x89 || op == 0xC6 || op == 0xC7 {
            imm = ast::pick(op == 0xC6, 1u32, ast::pick(op == 0xC7, imm_v, 0u32));
            form = 6;
        } else if op == 0x8A || op == 0x8B || op == 0x8D || op == 0x63 {
            form = 7;
        } else if op >= 0xB0 && op <= 0xBF {
            modrm = false;
            imm = ast::pick(op < 0xB8, 1u32, ast::pick(w, 8u32, imm_v));
            form = 8;
        } else {
            return x;
        }
    } else if map == 1 {
        if op == 0xB6 || op == 0xB7 || op == 0xBE || op == 0xBF {
            form = 7;
        } else if op >= 0x40 && op <= 0x4F || op >= 0x90 && op <= 0x9F {
            form = 0;
        } else if op == 0x10 || op == 0x28 || op == 0x6F && (p66 || pf3) || op == 0x6E && p66 || op == 0x7E && pf3 {
            form = 9;
        } else if op == 0x11 || op == 0x29 || op == 0x7F && (p66 || pf3) || op == 0xD6 && p66 || op == 0x7E && p66 {
            form = 10;
        } else if (op == 0x2E || op == 0x2F) && !pf3 && !pf2 {
            form = 11;
        } else {
            return x;
        }
    } else if map == 2 && op == 0x17 && p66 {
        form = 11;
    } else {
        return x;
    }
    let _ = pfx;
    let mut reg: u32 = 0;
    let mut rm: u32 = 0;
    let mut mem = false;
    let mut ard: u64 = 0;
    if modrm {
        if q >= n {
            return x;
        }
        let m = b[q as usize] as u32;
        q += 1;
        let md = m >> 6;
        reg = m >> 3 & 7 | (rex >> 2 & 1) << 3;
        rm = m & 7 | (rex & 1) << 3;
        if md != 3 {
            mem = true;
            if (m & 7) == 4 {
                if q >= n {
                    return x;
                }
                let sib = b[q as usize] as u32;
                q += 1;
                let idx = sib >> 3 & 7 | (rex >> 1 & 1) << 3;
                let base = sib & 7 | (rex & 1) << 3;
                if idx != 4 {
                    ard |= gbit(idx);
                }
                if (sib & 7) == 5 && md == 0 {
                    q += 4;
                } else {
                    ard |= gbit(base);
                    x.sp = idx == 4 && base == 4;
                }
            } else if (m & 7) == 5 && md == 0 {
                x.rip = true;
                q += 4;
            } else {
                ard |= gbit(rm);
            }
            let dn = ast::pick(md == 1, 1u32, ast::pick(md == 2, 4u32, 0u32));
            if x.sp && q + dn <= n {
                let mut d: u32 = 0;
                for k in 0..dn {
                    d |= b[(q + k) as usize] as u32 << 8 * k;
                }
                x.disp = if dn == 1 {
                    (d as u8) as i8
                } else {
                    d as i32
                };
            }
            q += dn;
        }
    }
    // The group forms read their operation from the ModRM reg field.
    if form == 5 {
        imm = ast::pick((reg & 7) <= 1, ast::pick(op == 0xF6, 1u32, imm_v), 0u32);
    }
    q += imm;
    if q > n {
        return x;
    }
    x.len = q - p;
    // The bytes an access may reach: a vector register's whole width.
    x.size = if form >= 9 || map == 2 {
        ast::pick(vl, 32u32, 16u32)
    } else if op == 0x38 || op == 0x3A || op == 0x84 || op == 0x80 || op == 0xF6 || op == 0x88 || op == 0x8A || op == 0xC6 {
        1
    } else if w {
        8
    } else {
        imm_v
    };
    let byte = op == 0x38 || op == 0x3A || op == 0x84 || op == 0x80 || op == 0xF6 || op == 0x88 || op == 0x8A || op == 0xC6;
    let rmb = if mem {
        0u64
    } else if byte {
        bbit(rm, has_rex)
    } else if form >= 9 {
        vbit(rm)
    } else {
        gbit(rm)
    };
    let regb = if byte {
        bbit(reg, has_rex)
    } else if form >= 9 && !(op == 0x7E && p66) {
        vbit(reg)
    } else {
        gbit(reg)
    };
    if form == 2 || form == 11 {
        x.kind = XI_CMP;
        x.rd = regb | rmb | ard;
        x.load = mem;
    } else if form == 3 {
        x.kind = XI_CMP;
        x.rd = gbit(0);
    } else if form == 4 && (reg & 7) == 7 || form == 5 && (reg & 7) <= 1 {
        x.kind = XI_CMP;
        x.rd = rmb | ard;
        x.load = mem;
    } else if form == 6 && (op != 0xC6 && op != 0xC7 || (reg & 7) == 0) || form == 10 {
        // A store, or a move into the r/m register (`movd`/`movq` from a vector register into a general one).
        x.kind = XI_MOVE;
        x.store = mem;
        x.wr = if op == 0x7E && p66 && !mem {
            gbit(rm)
        } else {
            rmb
        };
    } else if form == 7 || form == 9 {
        x.kind = XI_MOVE;
        x.wr = regb;
    } else if form == 8 {
        x.kind = XI_MOVE;
        x.wr = ast::pick(op < 0xB8, bbit(op & 7 | (rex & 1) << 3, has_rex), gbit(op & 7 | (rex & 1) << 3));
    }
    return x;
}

// The register an `add`, `sub`, `and`, `or` or `xor` of `sz` bytes wrote last, ending at code byte `at`
// of the block at layout position `pos`: ZF tells whether it is 0 while no other instruction follows.
struct Zf {
    pub(package) reg: u8,
    pub(package) sz: u32,
    pub(package) at: u32,
    pub(package) pos: u32,
}

extend Zf as Copy {}

// A pending condition: the flags hold the result of the instruction before, which a branch or select
// right after reads instead of a value.
struct Cond {
    pub(package) inst: u32, // the instruction whose value (or flag) it stands for, NONE without one
    pub(package) cc: u32,
}

extend Cond as Copy {}

/// The x86-64 generator of one object.
// `Gen.salias`: the slot's bytes are the caller's result memory.
const SLOT_RET: u32 = NONE - 1;

pub(package) struct Gen {
    pub(package) cr: place::Core,
    pkg: *const Package,
    vregs: u32, // the package's `vec_regs`
    win: bool, // Microsoft x64 and COFF, else System V and ELF
    sc_self: bool, // the body takes Super-C's own convention (`sc_conv`)
    cpu: Cpu, // the processor facts of the body compiling (`Package::cpu_of`)
    avx: bool, // AVX2: 32-byte vectors in ymm registers (`Cpu.vector`)
    z512: bool, // AVX-512 (F, BW, DQ, VL): 64-byte vectors in zmm registers too
    ymm: bool, // the body holds a 32-byte vector in a register: `vzeroupper` before each call and return
    xalloc: u64,
    xfix: u64,
    valloc: u64,
    xscr: u64,
    xscr_cap: u32, // the values `xscr` may hold at a time
    xhome: u64, // the body's caller-saved homes: `xscr`, with rax, rcx and rdx in a leaf that allows them
    vscr: u64,
    vfix: u64, // the callee-saved xmm registers a value may hold for its whole range (Microsoft x64)
    vlow: Vector<bool>, // per value index, whether it stays out of xmm16..xmm31 (`upper_marks`)
    vs0: u8, // the vector scratch registers
    vs1: u8,
    entering: bool, // `entry` places the parameters: a planned one is bound as it arrives
    stepping: bool, // the current instruction's result takes the register of the first operand it read (`lv::step_op`)
    over_x: u32, // the operand (a value index) the emitter at hand writes its result over (`def_over`), OVER_ALL for any (`def_read`); NONE outside
    arrm: Vector<u64>, // `plan_homes`: per parameter of the signature, the registers it arrives in
    c: x::Code,
    clob: u64, // the caller-saved registers the current call writes: all, or an intrinsic's
    // The registers of the aggregate parameters a call takes as they arrive (`pass_parts`), held until it;
    // per part of the body's layout, the register that holds it then (`vacate` may move one), NOREG else.
    pin: u64,
    pin_reg: Vector<u8>,
    csr: u64, // callee-saved registers the body uses
    rows: Vector<u64>, // with debug information, per change of location: its code byte << 32 | its `lines` index
    rload: Vector<u32>, // per call, the loads after it its result's registers give (`res_relays`)
    passed: u32, // the first result store of a result the body returns as a call gave it (`passes_halves`)
    rslot: Vector<bool>, // per slot, whether a call's result relays it (`rload`): no memory
    suse: Vector<u32>, // per slot, the uses of its addresses (`place::slot_uses`)
    cur: u32, // the instruction being compiled
    ist: u32, // the code byte where the current instruction's code starts
    ctmp: Vector<u64>, // `place::calls_of`'s scratch
    calls: Vector<ob::OCall>, // the body's calls (`place::calls_of`), taken before `relax` moves the code
    called: bool, // the body's code calls
    taken: Vector<u64>, // the loads of a register-passed aggregate that take its registers (`parts_taken`): part << 32 | load
    // The scratch homes saved around a call (`save_scratch`): the register, its slot, the value it held.
    csave: Vector<(u8, i64, u32)>,
    fused: u32, // the last instruction an earlier one did (`rmw`), NONE
    // The value of a loop step's chain that holds its header parameter's register `chain_r` (`def_over`),
    // NONE.
    chain_x: u32,
    chain_r: u8,
    // The condition value whose flags the block's last test set (a boolean's `test`, `cond_of`; a folded
    // comparison, `folded_cmp`), NONE; the code byte the test ends at, and the condition on its flags.
    btest_x: u32,
    btest_end: u32,
    btest_cc: u32,
    cmp_at: u32, // the code byte the last compare starts at (`reflag`), NONE
    // The operands of the last plain compare and the code length up to which its flags hold (past only a
    // `setcc` and `movzx` of its value), NONE: a compare of the same values there sets nothing.
    held_a: Value,
    held_b: Value,
    held_end: u32,
    // The end of the last register move `move_reg` wrote, and its registers (destination << 8 | source).
    mv_end: u32,
    mv_rs: u32,
    // The register `compare` defined for the value it sets (NOREG: none), and whether it zeroed it before
    // the compare (not an operand's), so `setcc` needs no extension after.
    zeroed: u8,
    zx: bool,
    raw: bool, // the next `cond_value` sets its byte alone (`bytes_only`)
    // Shrink-wrapping (System V): the frame is set up on the edges into the blocks laid out last and taken
    // down on the edges out (`shrinkable`); the warm code, which calls nothing, keeps no value in memory and
    // no callee-saved register, has none. Whether the body is compiled so, whether the warm code wrote a
    // callee-saved register (an edge's moves, a temporary: `saves`), and whether that try failed (that, or
    // the warm code used the stack: the body is compiled again without).
    shrink: bool,
    shrink_bad: bool,
    no_shrink: bool,
    // The moves of the edges into the framed code that need the frame (`entry_code`), each with its jump
    // to the edge's target: their code (`ec`), each edge's first byte (`eat`), their branches and
    // relocations at positions in `ec` (`efix`, `erels`), and whether one is being made (`framing`).
    // They go before the first framed block, where the framed code starts (`fat`, NONE until then).
    ec: x::Code,
    eat: Vector<u32>,
    efix: Vector<u64>,
    erels: Vector<CRel>,
    framing: bool,
    fat: u32,
    // At the start of a block one edge enters with moves that wait for the frame (`entry_code`), the
    // value each of those moves took out of a general register (`left`: block, register, value index):
    // the register still holds it (`arrived`, per register, NONE for none) while the code ends at
    // `arr_at` in block `arr_blk` (no instruction ran since).
    left: Vector<(u32, u8, u32)>,
    arrived: Vector<u32>,
    arr_at: u32,
    arr_blk: u32,
    again: bool, // the next `func` compiles the body it compiled last again (`unshrunk`, `far`)
    /// The run-time copies the body's CPU-level check chooses (`dispatch_of`): per copy, its level << 32 |
    /// its body symbol, the highest first. Empty: no check.
    disp: Vector<u64>,
    disp_lv: u32, // the check's body symbol of the level byte
    disp_body: Body, // the body without the check (`func`)
    base: bool, // `func_body` compiles `disp_body`, under the local name `<name>.base`
    copy_k: u32, // `func_body` compiles the copy of run-time level `copy_k` (`Package.copy_flags`), `<name>.l<k>`
    copies: Vector<u32>, // the levels of the body compiling's scalar copies (`place::copy_levels`)
    disp_os: Vector<u64>, // the stub's branches: level << 32 | object symbol, the highest level first
    prot: bool, // the body has a stack canary (`lver::protected`)
    opf: u8, // the body's `lv::op_flags`
    rarec: Vector<bool>, // per instruction, a call that returns in a rare block (`call_tables`)
    tick: Vector<u8>, // per instruction, how a tick thunk takes it (`place::tick_calls`; `call_tables`)
    tks: (u32, u32), // the package symbols of the tick's runtime functions (`place::tick_syms`)
    cret: Vector<bool>, // per instruction, a call that returns (`clobbers`, not `dead_end`; `call_tables`)
    wparams: Vector<u32>, // the parameters the current terminator's edges write
    want: Vector<u8>, // per value, its request to `Live::plan`
    xneed: Vector<u8>, // per instruction, `need` (`needs`)
    nrem: Vector<u32>, // `needs`: per instruction, the reads of its value its block still has to emit
    nopen: Vector<bool>, // `needs`: per instruction, whether its value is alive in no home
    nuse: Vector<Value>, // `op_uses`' list and scratch
    nuse2: Vector<Value>,
    nedges: Vector<u32>,
    lconst: Vector<bool>, // per instruction, a constant a loop keeps in a register (`Live::loop_consts`)
    vmem: Vector<bool>, // per value, a vector some instruction reads or writes in memory (`vec_homes`)
    vreg: Vector<bool>, // per instruction, one on vectors in vector registers alone (`vec_homes`)
    cpre: Vector<u32>, // per instruction index, the calls that return before it (`call_tables`)
    cpos: Vector<u32>, // per layout position, the blocks before it that hold one
    vpre: Vector<u32>, // `cpre` and `cpos` without the intrinsics, which write no vector scratch home
    vpos: Vector<u32>,
    cond: Cond, // the flags the instruction just compiled left for the next one
    pend: Cond, // the flags the instruction being compiled may read
    keep_flags: bool, // the flags hold a condition the current instruction reads later: no xor zeroing
    zf: Zf,
    // Frame.
    out_size: u32,
    slot_off: Vector<u32>,
    // Per slot, the memory its bytes are (`slot_mem`): NONE its own, a memory parameter's value index
    // (`place::Core::slot_alias`), or SLOT_RET the caller's result memory (`place::Core::result_slot`);
    // `ret_load`: the load of that slot the returns read, which loads nothing.
    salias: Vector<u32>,
    into_store: u32, // the store after a call that put its result in the store's slot (`result_into`)
    sahome: Vector<u64>, // per aliased slot, the parameter's home kind << 32 | its offset, kept past its range
    ret_load: u32,
    // Per slot of the body, whether a C call takes it as a 128-bit integer's copy, which C reads aligned to 16
    // bytes (`by_address`).
    a16: Vector<bool>,
    max_align: u32,
    // The base of the incoming frame (the stack arguments, the return address): rbp, or without a frame
    // pointer `x::IN`, rsp plus the frame's size.
    fb: u8,
    sret_off: i64, // the slot of rdi for a result in memory, -1 when none
    /// The result's pointer stays in the register it arrives in (`kept_sret`), which no value takes
    /// (`resv`): a body that calls nothing. `sret_lost`: an instruction needed that register.
    sret_keep: bool,
    sret_lost: bool,
    no_keep: bool, // `kept_sret` failed: the pointer in its slot
    resv: u64, // registers no value nor temporary takes
    canary: i64, // the stack canary's slot above the LIR slots, -1 when none
    save_off: i64, // a variadic body's register save area, -1 when none
    // Labels.
    /// The parameters of the late edges' targets with their homes as each target starts: value index, home
    /// (`lv::Live::late`); their stubs move into those homes after the ranges ended.
    late_va: Vector<(u32, Va)>,
    stubs_out: bool, // the late edges' stubs are in the code
    blk_at: Vector<u32>, // per block, its first byte, NONE before it is compiled
    fix: Vector<u64>, // displacement field << 32 | block: a branch to patch
    // The jump tables' entries (`jump_table`): the entry's and its table's read-only data offsets, the
    // dispatch's position, the target block (or JT_CODE | a position in the code).
    jt: Vector<(u32, u32, u32, u32)>,
    epi: Vector<u32>, // jumps to the epilogue (their displacement fields)
    stop: u32, // the end of the last terminator that does not fall through (a panic, a trap), NONE before one
    // The sibling calls (`sibling`): each one's jump's displacement field << 32 | its callee's object
    // symbol (NONE: the callee in r11); whether the body may make them; the return they replace.
    tails: Vector<u64>,
    // `call`'s scratch, per argument: an intrinsic's constants (`cimm`, `cknown`), a renamed argument
    // register (`cren`), an aggregate whose stores relay (`crelay`), the moved and clean values.
    cimm: Vector<i64>,
    cknown: Vector<bool>,
    cren: Vector<bool>,
    crelay: Vector<bool>,
    cmoved: Vector<bool>,
    cclean: Vector<bool>,
    late: Vector<bool>, // `plan_homes`'s values a call reads after its argument moves, kept across bodies
    pro: x::Code, // `finish`'s prologue, kept across bodies
    tail_ret: u32,
    // The remainder the division before it computed (`int_op`) and the product it reads, NONE for none.
    div_pair: u32,
    div_mul: u32,
    // The half of a 64-bit product whose other half's `mul` gave it (`twin_product`), NONE for none.
    mul_twin: u32,
    // The stores `zero_run` wrote with the first of their run: instructions `zero_from` to `zero_end` (the
    // layout need not visit blocks in instruction order).
    zero_from: u32,
    zero_end: u32,
    rels: Vector<CRel>,
    kcon: Vector<(u32, u32, u32)>, // the body's read-only constants: first word in `kwords`, words, symbol
    kwords: Vector<u64>, // the words of `kcon`'s constants (`const_sym`)
    osym: place::Osyms, // the object symbols of the package symbols (`place::osym_of`)
    // Per symbol of the body at hand, its intrinsic's instructions (`intrin::of_symbols`); per signature
    // and convention a call of it takes, its layout (`call_layout`: `lays[lay_at[2 * s + c]]` for signature
    // `s` and `sc_conv` `c`, NONE before its first call; the first `nlay`).
    itpl: Vector<str<'static>>,
    lays: Vector<ab::CallLayout>,
    lay_at: Vector<u32>,
    nlay: usize,
    mv: Vector<Mv>,
    local: bool, // the function compiling is a local copy
    cs: ob::CStrs, // the object's C strings
}

extend Gen {
    pub(package) fn new(pkg: &Package, o: &mut ob::Obj, win: bool) Gen {
        return Gen {
            cr: place::Core::new(pkg, o, 48),
            pkg: pkg,
            vregs: pkg.vec_regs,
            win: win,
            sc_self: false,
            cpu: pkg.cpu,
            avx: pkg.cpu.vector >= 32,
            z512: pkg.cpu.vector == 64,
            ymm: false,
            xalloc: ast::pick(win, XALLOC_WIN, XALLOC_SYSV),
            xfix: ast::pick(win, XFIX_WIN, XFIX_SYSV),
            valloc: ast::pick(win, VALLOC_WIN, VALLOC_SYSV),
            xscr: ast::pick(win, XSCR_WIN, XSCR_SYSV),
            xscr_cap: ast::pick(win, 1, 2),
            xhome: 0,
            vscr: ast::pick(win, 0, VSCR_SYSV),
            vlow: Vector::<bool>::new(),
            vfix: ast::pick(win, 0xFF000000, 0),
            vs0: if win {
                V0 + 4
            } else {
                V0 + 14
            },
            vs1: if win {
                V0 + 5
            } else {
                V0 + 15
            },
            entering: false,
            stepping: false,
            over_x: NONE,
            arrm: Vector::<u64>::new(),
            c: x::Code::new(),
            clob: ~0u64,
            pin: 0,
            pin_reg: Vector::<u8>::new(),
            csr: 0,
            rows: Vector::<u64>::new(),
            rload: Vector::<u32>::new(),
            passed: NONE,
            rslot: Vector::<bool>::new(),
            suse: Vector::<u32>::new(),
            cur: 0,
            ist: 0,
            ctmp: Vector::<u64>::new(),
            calls: Vector::<ob::OCall>::new(),
            called: false,
            taken: Vector::<u64>::new(),
            csave: Vector::<(u8, i64, u32)>::new(),
            fused: NONE,
            chain_x: NONE,
            chain_r: NOREG,
            btest_x: NONE,
            btest_end: 0,
            btest_cc: 0,
            cmp_at: NONE,
            held_a: VNONE,
            held_b: VNONE,
            held_end: NONE,
            mv_end: NONE,
            mv_rs: 0,
            zeroed: NOREG,
            zx: false,
            raw: false,
            shrink: false,
            shrink_bad: false,
            no_shrink: false,
            ec: x::Code::new(),
            eat: Vector::<u32>::new(),
            efix: Vector::<u64>::new(),
            erels: Vector::<CRel>::new(),
            framing: false,
            fat: NONE,
            left: Vector::<(u32, u8, u32)>::new(),
            arrived: Vector::<u32>::new(),
            arr_at: NONE,
            arr_blk: 0,
            again: false,
            disp: Vector::<u64>::new(),
            disp_lv: 0,
            disp_body: Body::new(),
            copy_k: 0,
            copies: Vector::<u32>::new(),
            disp_os: Vector::<u64>::new(),
            base: false,
            prot: false,
            opf: 0,
            rarec: Vector::<bool>::new(),
            tick: Vector::<u8>::new(),
            tks: place::tick_syms(pkg),
            cret: Vector::<bool>::new(),
            wparams: Vector::<u32>::new(),
            want: Vector::<u8>::new(),
            xneed: Vector::<u8>::new(),
            nrem: Vector::<u32>::new(),
            nopen: Vector::<bool>::new(),
            nuse: Vector::<Value>::new(),
            nuse2: Vector::<Value>::new(),
            nedges: Vector::<u32>::new(),
            lconst: Vector::<bool>::new(),
            vmem: Vector::<bool>::new(),
            vreg: Vector::<bool>::new(),
            cpre: Vector::<u32>::new(),
            cpos: Vector::<u32>::new(),
            vpre: Vector::<u32>::new(),
            vpos: Vector::<u32>::new(),
            cond: Cond { inst: NONE, cc: 0 },
            pend: Cond { inst: NONE, cc: 0 },
            keep_flags: false,
            zf: Zf { reg: NOREG, sz: 0, at: NONE, pos: NONE },
            out_size: 0,
            slot_off: Vector::<u32>::new(),
            salias: Vector::<u32>::new(),
            into_store: NONE,
            sahome: Vector::<u64>::new(),
            ret_load: NONE,
            a16: Vector::<bool>::new(),
            max_align: 16,
            fb: x::RBP,
            sret_off: -1,
            sret_keep: false,
            sret_lost: false,
            no_keep: false,
            resv: 0,
            canary: -1,
            save_off: -1,
            late_va: Vector::<(u32, Va)>::new(),
            stubs_out: false,
            blk_at: Vector::<u32>::new(),
            fix: Vector::<u64>::new(),
            jt: Vector::<(u32, u32, u32, u32)>::new(),
            epi: Vector::<u32>::new(),
            stop: NONE,
            tails: Vector::<u64>::new(),
            cimm: Vector::<i64>::new(),
            cknown: Vector::<bool>::new(),
            cren: Vector::<bool>::new(),
            crelay: Vector::<bool>::new(),
            cmoved: Vector::<bool>::new(),
            cclean: Vector::<bool>::new(),
            late: Vector::<bool>::new(),
            pro: x::Code::new(),
            tail_ret: NONE,
            div_pair: NONE,
            div_mul: NONE,
            mul_twin: NONE,
            zero_from: 0,
            zero_end: 0,
            rels: Vector::<CRel>::new(),
            kcon: Vector::<(u32, u32, u32)>::new(),
            kwords: Vector::<u64>::new(),
            osym: place::Osyms::new(),
            itpl: Vector::<str<'static>>::new(),
            lays: Vector::<ab::CallLayout>::new(),
            lay_at: Vector::<u32>::new(),
            nlay: 0,
            mv: Vector::<Mv>::new(),
            local: false,
            cs: ob::CStrs::new(),
        };
    }

    /// Use `t`, a cleared table, as the object symbols of the package symbols (`place::Osyms`).
    pub(package) const fn use_osyms(self: &mut Self, t: place::Osyms) {
        self.osym = t;
    }

    /// The table of object symbols, cleared for the next object's generator.
    pub(package) fn take_osyms(self: &mut Self) place::Osyms {
        let mut t = replace(&mut self.osym, place::Osyms::new());
        t.clear();
        return t;
    }

    // ---- Values ----

    // Whether memory value type `t` may be in a vector register: `in_vreg`, or with AVX2 a vector of 32
    // bytes in a ymm register, with AVX-512 one of 64 in a zmm register. Only the instructions with 256-
    // and 512-bit forms read this; the others take such a vector from its home.
    const fn in_reg(self: &Self, t: u8) bool {
        return in_vreg(t) || is_vec(t) && (self.avx && type_bytes(t, 8) == 32 || self.z512 && type_bytes(t, 8) == 64);
    }

    // Whether `v` is an instruction value the generator recomputes at each use.
    // A local-exec thread-local address (`tls_local`) too: two instructions from the thread pointer, no
    // call, so no register or slot holds it.
    const fn remat_inst(self: &Self, v: Value) bool {
        if lv::remat_inst(unsafe &*self.pkg, self.cr.b(), v) {
            return true;
        }
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return false;
        }
        let t = self.cr.b().insts[v as usize];
        return t.op == O_SYMADDR && self.tls_sym(t.a) && !self.win && self.tls_local(t.a);
    }

    // Whether body symbol `s` is a thread-local variable.
    const fn tls_sym(self: &Self, s: u32) bool {
        return lv::tls_sym(unsafe &*self.pkg, self.cr.b(), s);
    }

    // Whether instruction `t` is the address of a thread-local variable that calls `__tls_get_addr`
    // (`tls_addr`): one of a shared library or another object's, on Linux.
    const fn tls_call(self: &Self, t: Inst) bool {
        return t.op == O_SYMADDR && self.tls_sym(t.a) && !self.win && !self.tls_local(t.a);
    }

    // Whether thread-local body symbol `s` is at a fixed offset from the thread pointer the link sets
    // (local-exec): one the package defines, in an executable.
    const fn tls_local(self: &Self, s: u32) bool {
        let p = unsafe &*self.pkg;
        return !p.pic && !p.syms[self.cr.b().syms[s as usize] as usize].ext;
    }

    // Whether `v` is an integer constant that a sign-extended 32-bit immediate holds at `bits` bits;
    // the immediate in `out`.
    const fn imm32_of(self: &Self, v: Value, bits: u32, out: &mut i32) bool {
        let mut k: u64 = 0;
        if !self.cr.const_of(v, &mut k) {
            return false;
        }
        let s = sign_extend(k, bits);
        if s < -2147483648 || s > 2147483647 {
            return false;
        }
        *out = s as i32;
        return true;
    }

    // ---- Registers ----

    // A free register of file `vreg`, evicting another value's when none is.
    fn alloc(self: &mut Self, vreg: bool) u8 {
        let set = ast::pick(vreg, self.valloc, self.xalloc);
        let open = set & ~(self.cr.lock | self.cr.tmps | self.cr.fixed_busy | self.resv) & 0xFFFFFFFFu64;
        // A vector value takes xmm8 and up first under System V: no argument and no intrinsic's template
        // uses them (under Microsoft x64 they are callee-saved).
        let high = open & ~self.cr.held & ~(0xFFu64 << V0 as u64);
        if vreg && !self.win && high != 0 {
            return high.trailing_zeros() as u8;
        }
        if (open & ~self.cr.held) != 0 {
            let r = (open & ~self.cr.held).trailing_zeros() as u32;
            return self.taken(r as u8);
        }
        // In a loop, a callee-saved register that holds nothing, which the prologue saves once, before an
        // eviction, which may store and reload at each iteration.
        let blk = self.cr.lv.order[self.cr.pos as usize] as usize;
        if !vreg && self.cr.lv.inner[blk] != NONE && !self.cr.lv.rare[blk] {
            for r in 0..16u32 {
                if self.fixed_free(r as u8) && (self.cr.held & bit(r as u8)) == 0 {
                    self.saves(bit(r as u8));
                    return r as u8;
                }
            }
        }
        // Else a callee-saved register the body saves already (`csr`) that holds nothing, before an
        // eviction, which stores and reloads; shrink-wrapped, only where the frame is set up.
        if !vreg && (!self.shrink || self.framing || self.cr.lv.after[blk]) {
            for r in 0..16u32 {
                if (self.csr & bit(r as u8)) != 0 && self.fixed_free(r as u8) && (self.cr.held & bit(r as u8)) == 0 {
                    return r as u8;
                }
            }
        }
        let busy = open & self.cr.held;
        if busy != 0 {
            let r = self.cheapest(busy);
            self.evict(r);
            return self.taken(r);
        }
        // Past the caller-saved ones: a callee-saved register no loop value holds, which the prologue
        // then saves (an operation that reads 8 registers, a masked store's).
        for r in 0..16u32 {
            if !vreg && self.fixed_free(r as u8) {
                self.evict(r as u8);
                self.saves(bit(r as u8));
                return r as u8;
            }
        }
        assert(false, "x64gen: every register is locked");
        return 0;
    }

    // Register `r`, which `alloc` takes: a callee-saved vector register (Microsoft x64) the prologue
    // then saves.
    const fn taken(self: &mut Self, r: u8) u8 {
        if self.win {
            self.saves(VSAVE_WIN & bit(r));
        }
        return r;
    }

    // The callee-saved registers `m` hold values the plan did not place (a temporary's, an intrinsic's
    // argument): the prologue saves them. Shrink-wrapped, in a block without the frame, the try fails.
    const fn saves(self: &mut Self, m: u64) {
        self.csr |= m;
        if m != 0 && self.shrink && !self.framing && self.cr.pos as usize < self.cr.lv.order.len() && !self.cr.lv.after[self.cr.lv.order[self.cr.pos as usize] as usize] {
            self.shrink_bad = true;
        }
    }

    // Integer argument register `k` of the calling convention.
    const fn arg(self: &Self, k: u32) u8 {
        if self.win {
            return w64::gp_arg(k);
        }
        return cc::gp_arg(k);
    }

    // Free register `r`: its value moves to its home first when the home lacks it.
    fn evict(self: &mut Self, r: u8) {
        let x = self.cr.owner[r as usize];
        if x == NONE {
            return;
        }
        let va = self.cr.va[x as usize];
        if va.home == H_FIXED {
            return;
        }
        if va.dirty && (self.cr.live_on(x) || self.cr.read_now(x)) {
            self.spill(x);
        }
        self.cr.va.index_mut(x as usize).reg = NOREG;
        self.cr.va.index_mut(x as usize).dirty = false;
        self.cr.set_owner(r, NONE);
    }

    // Whether evicting register `r`'s value stores it (`evict`).
    const fn stores(self: &Self, r: u8) bool {
        let x = self.cr.owner[r as usize];
        return x != NONE && self.cr.va[x as usize].home != H_FIXED && self.cr.va[x as usize].dirty && (self.cr.live_on(
            x,
        ) || self.cr.read_now(x));
    }

    // Prefer no store, then the value whose next use is farthest away.
    const fn cheapest(self: &Self, set: u64) u8 {
        let mut best = NOREG;
        let mut score: u64 = 0;
        let mut left = set;
        while left != 0 {
            let r = left.trailing_zeros() as u8;
            left &= left - 1;
            let x = self.cr.owner[r as usize];
            let cost = (!self.stores(r)) as u64 << 32 | self.cr.lv.next[x as usize] as u64;
            if best == NOREG || cost > score {
                best = r;
                score = cost;
            }
        }
        return best;
    }

    // Whether instruction `i` reads value `v`, through the operands that fold into it too (`lv::uses_of`).
    const fn reads(self: &Self, i: u32, v: Value) bool {
        let us = self.cr.lv.uses_of(i);
        for k in 0..us.len() {
            if us[k] == self.cr.lv.seen(v) {
                return true;
            }
        }
        return false;
    }

    // Free register `r` for the current instruction's own use (a shift count, a division): a value there
    // that lives on or that the instruction reads moves to another register, and `r` is locked.
    fn vacate(self: &mut Self, r: u8) {
        self.cr.lock |= bit(r);
        self.sret_lost = self.sret_lost || (self.resv & bit(r)) != 0;
        if (self.pin & bit(r)) != 0 {
            // A parameter's part a call takes as it arrived (`pass_parts`) moves to another held register.
            let r2 = self.alloc(r >= V0);
            self.c.mov_rr(8, r2, r);
            self.pin = self.pin & ~bit(r) | bit(r2);
            self.cr.fixed_busy = self.cr.fixed_busy & ~bit(r) | bit(r2);
            for p in 0..self.pin_reg.len() {
                if self.pin_reg[p] == r {
                    self.pin_reg[p] = r2;
                }
            }
            return;
        }
        let x = self.cr.owner[r as usize];
        if x == NONE {
            return;
        }
        assert(self.cr.va[x as usize].home != H_FIXED, "x64gen: a fixed home in a caller-saved register");
        if self.cr.live_on(x) || self.cr.read_now(x) {
            let r2 = self.alloc(r >= V0);
            self.move_reg(self.cr.xty(x), r2, r);
            self.cr.set_owner(r2, x);
            self.cr.va.index_mut(x as usize).reg = r2;
            self.cr.lock |= bit(r2);
        } else {
            self.cr.va.index_mut(x as usize).reg = NOREG;
            self.cr.va.index_mut(x as usize).dirty = false;
        }
        self.cr.set_owner(r, NONE);
    }

    // Store value index `x`'s register to its home, giving it a stack slot first.
    fn spill(self: &mut Self, x: u32) {
        let va = self.cr.va[x as usize];
        if va.reg == NOREG || !va.dirty {
            return;
        }
        let t = self.cr.xty(x);
        let n = type_bytes(t, self.cr.ptr);
        if va.home == H_NONE {
            // A step takes the slot of the parameter it replaces (`step_slot`): the one of the two that ends
            // last frees it.
            let px = step_slot(self.cr.b(), &self.cr.lv, &self.cr.va, x);
            let off = if px != NONE {
                self.cr.shared.push(ast::pick(self.cr.lv.end[x as usize] >= self.cr.lv.end[px as usize], px, x));
                self.cr.va[px as usize].off as u32
            } else {
                self.cr.slot_alloc(n, type_align(t, self.cr.ptr))
            };
            self.cr.va.index_mut(x as usize).home = H_SLOT;
            self.cr.va.index_mut(x as usize).off = off as i32;
        }
        let off = self.cr.va[x as usize].off;
        self.st(t, va.reg, x::at(x::RSP, off));
        self.cr.va.index_mut(x as usize).dirty = false;
    }

    // A temporary register of file `vreg` for the current instruction.
    fn tmp(self: &mut Self, vreg: bool) u8 {
        let r = self.alloc(vreg);
        self.cr.tmps |= bit(r);
        return r;
    }

    // A register for the result of value `v`: its fixed register when it has one, else the one the next
    // instruction reads it in (`next_reg`), else a free one.
    // Whether value `v` is the callee of the indirect call right after it in its block, which reads it alone
    // and is not variadic (`al` counts its vector registers): `def`.
    const fn callee_next(self: &Self, v: Value) bool {
        if (v & (VPARAM | VFLAG)) != 0 || self.cr.lv.uses[v as usize] != 1 {
            return false;
        }
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[v as usize] as usize];
        if v + 1 >= bk.start + bk.len {
            return false;
        }
        let t = b.insts[v as usize + 1];
        return t.op == O_CALLIND && t.a == v && (b.pool[t.b as usize + 1] & SIG_VARIADIC) == 0;
    }

    fn def(self: &mut Self, v: Value) u8 {
        let x = self.cr.vx(v);
        let va = self.cr.va[x as usize];
        if va.home == H_FIXED {
            self.cr.lock |= bit(va.reg);
            self.cr.va.index_mut(x as usize).clean = false;
            return va.reg;
        }
        // A loop step the home plan gives its header parameter's register (`lv::step_op`): every emitter
        // of such an instruction reads that operand first.
        if (v & (VPARAM | VFLAG)) == 0 && lv::step_op(self.cr.b().insts[v as usize]) {
            let sr = self.def_shared(v, self.cr.b().insts[v as usize].a);
            if sr != NOREG {
                return sr;
            }
        }
        let vr = is_v(self.cr.vt(v)) || self.in_reg(self.cr.vt(v));
        let r = self.seg_take(x);
        if r != NOREG {
            self.cr.lock |= bit(r);
            return r;
        }
        // The callee of the indirect call next in its block, its only use: in rax, which no argument takes,
        // so the call reads it there (`call`).
        if !vr && self.callee_next(v) && ((self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy) & bit(
            x::RAX,
        )) == 0 {
            self.cr.bind(x, x::RAX);
            return x::RAX;
        }
        let mut n = self.next_reg(v);
        if n != NOREG && !self.up_ok(x, n) {
            n = NOREG;
        }
        if n != NOREG && (self.cr.fixed_busy & bit(n)) != 0 {
            // A jump's parameter home (`jump_reg`): `v` holds it until the jump, which moves nothing; the
            // parameter keeps the register's ownership.
            self.cr.lock |= bit(n);
            let va = self.cr.va.index_mut(x as usize);
            va.reg = n;
            va.dirty = true;
            va.clean = false;
            return n;
        }
        if n != NOREG {
            self.cr.bind(x, n);
            return n;
        }
        let r2 = self.alloc(vr);
        self.cr.bind(x, r2);
        return r2;
    }

    // The register of the result part that the run of result stores before the `ret` of value `v`'s block
    // moves `v` into (`rstore`), when that store is `v`'s only use: `v` is there for it. NOREG else.
    const fn ret_part(self: &Self, v: Value) u8 {
        if (v & (VPARAM | VFLAG)) != 0 || self.cr.rstore.len() == 0 || self.cr.lv.uses[v as usize] != 1 {
            return NOREG;
        }
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[v as usize] as usize];
        let end = bk.start + bk.len - 1;
        if b.insts[end as usize].op != O_RET {
            return NOREG;
        }
        // The run, back from the `ret`: at most the block's instructions.
        let mut j = end;
        while j > v + 1 && self.cr.rstore[j as usize - 1] != 0 {
            j -= 1;
            if b.insts[j as usize].b == v {
                // A half of a vector part (`place::half_part`) goes there through a `movq`.
                let sq = self.cr.rstore[j as usize] - 1;
                if (sq & (place::HALF_LO | place::HALF_HI)) != 0 {
                    return NOREG;
                }
                let pa = self.cr.self_lay.parts[(self.cr.self_lay.ret.p0 + (sq & ~place::SPAN)) as usize];
                return preg(pa);
            }
        }
        return NOREG;
    }

    // Whether commutative instruction `i` should write over its second operand `b` (in `rb`), not its first
    // (in `ra`): `b` dies here, and the plan holds `i` in `rb`, or the return or call after, or the result part the stores before the
    // return move it into (`ret_part`), or the return after a chain of in-place operations (`chain_ret`),
    // takes `i` in `rb` (`next_reg`, `ret_want`; a jump's would place a parameter's home, which may take
    // `rb`).
    fn swaps(self: &mut Self, i: u32, b: Value, ra: u8, rb: u8) bool {
        let xb = self.cr.vx(b);
        // The plan holds `i` in the register `b` ends in.
        if ra != rb && self.planned(i, b, rb) {
            return true;
        }
        let bd = self.cr.b();
        let bk = bd.blocks[self.cr.lv.def_blk[i as usize] as usize];
        let nx = if i + 1 < bk.start + bk.len {
            bd.insts[i as usize + 1].op
        } else {
            O_JMP
        };
        if nx != O_RET && nx != O_CALL && nx != O_CALLIND && self.ret_part(i) == NOREG && !self.chain_ret(bd, bk, i) || ra == rb || self.cr.owner[rb as usize] != xb || self.cr.lv.uses[xb as usize] != 0 || self.cr.lv.end[xb as usize] != self.cr.pos || self.cr.va[xb as usize].home == H_FIXED {
            return false;
        }
        // `b` holds `rb` until the instruction writes it.
        let (held, lock) = (self.cr.held, self.cr.lock);
        self.cr.held &= ~bit(rb);
        self.cr.lock &= ~bit(rb);
        let n = self.next_reg(i);
        self.cr.held = held;
        self.cr.lock = lock;
        return n == rb || self.ret_want(i) == rb;
    }

    // A register for the result of value `v` that holds operand `a`'s bits (in `ra`) for a two-operand
    // instruction: `ra` itself when `a` dies here and `v` takes no fixed home, else a copy of it.
    fn def_from(self: &mut Self, v: Value, a: Value, ra: u8) u8 {
        let rd = self.def_over(v, a, ra);
        if rd != ra {
            self.move_reg(self.cr.vt(v), rd, ra);
        }
        return rd;
    }

    // Product `i` of operand `a` (in `ra`) by constant `k` in one-cycle instructions where they take less
    // time than `imul`'s three cycles (LLVM's x86 lowering): an address (`lea`) by c of 3, 5 or 9; one then
    // a shift by c * 2^s; two by c * d (d also of 3, 5 or 9) and by 1 + c * 2^j (j of 1 to 3); a shift and
    // a sum or difference by 2^s + 1 and 2^s - 1; a negation after the first by -c and after a shift by
    // -2^s. Whether it did.
    fn mul_const(self: &mut Self, i: u32, a: Value, sz: u32, ra: u8, k: i64) bool {
        let tz = if k > 0 {
            k.trailing_zeros() as u32
        } else {
            0u32
        };
        let odd = k >> tz as i64;
        if k > 0 && lea_factor(odd) {
            let rd = self.def(i);
            self.lea_to(sz, rd, x::ix(ra, ra, (odd - 1).trailing_zeros() as u8, 0));
            if tz != 0 {
                self.c.shift_ri(x::SHL, sz, rd, tz);
            }
            return true;
        }
        if k > 0 {
            for q in 0..3u32 {
                let c: i64 = if q == 0 {
                    3
                } else if q == 1 {
                    5
                } else {
                    9
                };
                let sc = (c - 1).trailing_zeros() as u8;
                if k % c == 0 && lea_factor(k / c) {
                    let rd = self.def(i);
                    self.lea_to(sz, rd, x::ix(ra, ra, sc, 0));
                    self.lea_to(sz, rd, x::ix(rd, rd, (k / c - 1).trailing_zeros() as u8, 0));
                    return true;
                }
                for j in 1..4u8 {
                    if k == 1 + (c << j as i64) {
                        // c times the operand in the result's register, unless that is the operand's.
                        let rd = self.def(i);
                        let s = if rd == ra {
                            self.tmp(false)
                        } else {
                            rd
                        };
                        self.lea_to(sz, s, x::ix(ra, ra, sc, 0));
                        self.lea_to(sz, rd, x::ix(ra, s, j, 0));
                        return true;
                    }
                }
            }
        }
        // 2^s + 1 past 9, 2^s - 1 from 7: the operand shifted, then it added or subtracted.
        let plus = k > 9 && (k - 1 & k - 2) == 0;
        if plus || k >= 7 && (k & k + 1) == 0 {
            let sh = if plus {
                (k - 1).trailing_zeros() as u32
            } else {
                (k + 1).trailing_zeros() as u32
            };
            let op = ast::pick(plus, x::ADD, x::SUB);
            let rd = self.def(i);
            let src = if rd == ra {
                let s = self.tmp(false);
                self.c.mov_rr(sz, s, ra);
                s
            } else {
                self.c.mov_rr(sz, rd, ra);
                ra
            };
            self.c.shift_ri(x::SHL, sz, rd, sh);
            self.c.alu_rr(op, sz, rd, src);
            return true;
        }
        if k < 0 && k > -2147483648 {
            let n = -k;
            if lea_factor(n) {
                let rd = self.def(i);
                self.lea_to(sz, rd, x::ix(ra, ra, (n - 1).trailing_zeros() as u8, 0));
                self.c.unary(x::NEG, sz, rd);
                return true;
            }
            if n >= 2 && (n & n - 1) == 0 {
                let rd = self.def_from(i, a, ra);
                self.c.shift_ri(x::SHL, sz, rd, n.trailing_zeros() as u32);
                self.c.unary(x::NEG, sz, rd);
                return true;
            }
        }
        return false;
    }

    // Whether value `v` is an instruction that folds into its use (`lv::FOLD_*`).
    const fn folded(self: &Self, v: Value) bool {
        return v != VNONE && (v & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[v as usize];
    }

    // `rd` = the address `m` computes (`lea`); 32 bits of it for a value narrower than 64 (`sz`), whose
    // upper bits nothing reads.
    fn lea_to(self: &mut Self, sz: u32, rd: u8, m: x::Mem) {
        self.c.rm(0, 0x8D, sz == 8, rd, m, false);
    }

    // Sum `i` as one `lea` of address `f` (`lv::lea_of`; an index alone shifted by at most 1).
    fn lea_sum(self: &mut Self, i: u32, sz: u32, f: lv::Lea) {
        let rb = if f.base == VNONE {
            NOREG
        } else {
            self.reg(f.base)
        };
        let ri = if f.index == VNONE {
            NOREG
        } else {
            self.reg(f.index)
        };
        // The register a return right after wants, when an operand dying here holds it, or the one a step
        // shares (`def_shared`): the `lea` reads its operands before it writes.
        let want = self.ret_want(i);
        let mut rd = if want != NOREG && want == rb && self.dies_here(f.base) {
            self.def_over(i, f.base, rb)
        } else if want != NOREG && want == ri && self.dies_here(f.index) {
            self.def_over(i, f.index, ri)
        } else if f.base != VNONE {
            self.def_shared(i, f.base)
        } else {
            NOREG
        };
        if rd == NOREG && f.index != VNONE {
            rd = self.def_shared(i, f.index);
        }
        if rd == NOREG {
            rd = self.def_read(i);
        }
        let d = f.disp as i32;
        let m = if ri == NOREG {
            x::at(rb, d)
        } else if rb == NOREG && f.sh == 0 {
            x::at(ri, d)
        } else if rb == NOREG {
            x::ix(ri, ri, 0, d)
        } else {
            x::ix(rb, ri, f.sh as u8, d)
        };
        self.lea_to(sz, rd, m);
    }

    // The register `def_from` gives value `v` over operand `a` (in `ra`), without the copy of `a` into it:
    // `ra` when `v` may take it.
    fn def_over(self: &mut Self, v: Value, a: Value, ra: u8) u8 {
        let x = self.cr.vx(v);
        let xa = self.cr.vx(a);
        let t = self.cr.vt(v);
        let sr = self.def_shared(v, a);
        if sr != NOREG {
            return sr;
        }
        let fixed = self.cr.va[x as usize].home == H_FIXED || self.homed(x);
        // A callee-saved register `alloc` gave a loop's temporary (saved, no home) counts as a caller-saved one.
        let temps = self.xalloc | self.valloc | self.xfix & self.csr & ~self.cr.fixed_busy;
        if !fixed && (temps & bit(ra)) != 0 && (is_v(t) || is_vec(t)) == ra >= V0 {
            let own = self.cr.owner[ra as usize];
            let temp = own == NONE && (self.cr.tmps & bit(ra)) != 0;
            // A segment keeps its register to its span's end: its value gives it to no other.
            let seg = self.cr.lv.seg_val(xa);
            // Under a plan the register of an operand that ends here is free of the plan's values until the
            // next instruction's result: a temporary that instruction alone reads takes it.
            let brief = seg && x as usize < self.cr.b().insts.len() && self.cr.lv.uses[x as usize] == 1 && x + 1 < self.cr.b().insts.len() as u32 && self.cr.lv.def_blk[x as usize + 1] == self.cr.lv.def_blk[x as usize] && self.reads(
                x + 1,
                v,
            );
            // Or the plan gives the register to no other value in the block (`lv::Live::solo`).
            let solo = (self.cr.lv.solo[self.cr.pos as usize] & bit(ra)) != 0;
            let dies = own == xa && (!seg || brief || solo) && self.cr.lv.uses[xa as usize] == 0 && self.cr.lv.end[xa as usize] == self.cr.pos;
            // A loop header parameter whose last read this is, which only the back edge writes on, and each
            // value after it on the way to the one that edge passes (`step_chain`): `v` holds the register,
            // which the parameter keeps (owner, home) for that value (`step_reg`), as a jump's parameter home.
            let first = own == xa && !temp && !dies && self.step_chain(x, xa, ra);
            let next = self.chain_x == xa && self.chain_r == ra && self.cr.va[xa as usize].reg == ra && self.cr.lv.uses[xa as usize] == 0 && self.cr.lv.end[xa as usize] == self.cr.pos;
            if first || next {
                if next {
                    self.cr.va.index_mut(xa as usize).reg = NOREG;
                    self.cr.va.index_mut(xa as usize).dirty = false;
                }
                self.chain_x = x;
                self.chain_r = ra;
                self.cr.lock |= bit(ra);
                // The chain's last value read past the loop owns the register there, no longer the
                // parameter's home (its range ends in the block): the calls after spill it, and no other
                // value takes the register while it lives.
                self.cr.set_owner(ra, x);
                let w = self.cr.va.index_mut(x as usize);
                w.reg = ra;
                w.dirty = true;
                w.clean = false;
                return ra;
            }
            if temp || dies {
                if dies {
                    self.cr.va.index_mut(xa as usize).reg = NOREG;
                    self.cr.va.index_mut(xa as usize).dirty = false;
                }
                self.cr.tmps &= ~bit(ra);
                self.cr.bind(x, ra);
                return ra;
            }
        }
        // The plan's register for `v` may be `ra`: the emitter reads `a` before it writes.
        self.over_x = xa;
        let rd = self.def(v);
        self.over_x = NONE;
        return rd;
    }

    // Whether instruction `x`, which reads header parameter value index `xa` (its home `ra`) last in its block,
    // starts a chain that ends in the value its block's back edge passes to `xa`: each value of the chain
    // but that one has one use, the next one's first operand and only operand of it, no folded one, and the
    // chain stays in the block (at most its length) with no call. Only that edge's write of `xa` is left (one
    // use).
    fn step_chain(self: &Self, x: u32, xa: u32, ra: u8) bool {
        let b = self.cr.b();
        let ni = b.insts.len() as u32;
        let va = self.cr.va[xa as usize];
        if xa < ni || va.home != H_FIXED || va.reg != ra || self.cr.lv.uses[xa as usize] != 1 || self.cr.lv.end[xa as usize] != self.cr.pos {
            return false;
        }
        let k = self.cr.lv.def_blk[x as usize];
        let bk = b.blocks[k as usize];
        let last = bk.start + bk.len - 1;
        let mut us = Vector::<Value>::with_capacity(4);
        let mut cur = x;
        for u in x + 1..last {
            let t = b.insts[u as usize];
            // A call between would write the register (a caller-saved one).
            if self.calls(t) {
                return false;
            }
            // A cast that is `cur` itself: no instruction, its reads are `cur`'s.
            if self.cr.lv.seen(u) == cur {
                continue;
            }
            lv::each_use(b, t, &mut us);
            let mut n: u32 = 0;
            for q in 0..us.len() {
                n += (self.cr.lv.seen(us[q]) == cur) as u32;
            }
            if n == 0 {
                continue;
            }
            if n != 1 || t.a != cur || self.cr.lv.uses[cur as usize] != 1 || self.cr.lv.pfold[u as usize] {
                return false;
            }
            cur = u;
        }
        return self.cr.lv.back_param(b, b.insts[last as usize], cur, self.cr.pos) == xa;
    }

    // The fixed register of the header parameter that the chain intrinsic result `i` starts ends in: each
    // value of the chain but the last has one use, the argument a later intrinsic of the block writes its
    // result over (`Live::cover`), no folded one, with no call that returns and no template that names the
    // register between; the block's edges alone read the last one, its back edge passing it to the
    // parameter, which neither `i` nor an instruction after it reads (`step_chain`, `step_reg`: for a chain
    // that starts at a copy, as a two-operand template's of an argument that lives on). `i` made there, the
    // edge's move vanishes. NOREG for none.
    fn chain_home(self: &mut Self, i: u32) u8 {
        let b = self.cr.b();
        let ni = b.insts.len() as u32;
        let k = self.cr.lv.def_blk[i as usize];
        // Only a value that ends in its block, with no register of the plan.
        if self.cr.lv.end[i as usize] != self.cr.pos || self.cr.lv.pos[k as usize] != self.cr.pos || self.cr.va[i as usize].home != H_NONE || self.cr.lv.seg_val(
            i,
        ) || self.vmem[i as usize] {
            return NOREG;
        }
        let bk = b.blocks[k as usize];
        let last = bk.start + bk.len - 1;
        let mut us = Vector::<Value>::with_capacity(4);
        let mut cur = i;
        let mut names: u64 = 0;
        for u in i + 1..last {
            let t = b.insts[u as usize];
            if self.calls(t) {
                return NOREG;
            }
            let tpl = if t.op == O_CALL {
                self.intrinsic(t.a)
            } else {
                ""
            };
            if tpl.len() != 0 {
                names |= self.intrin_clob(t, tpl);
            }
            lv::each_use(b, t, &mut us);
            let mut n: u32 = 0;
            for q in 0..us.len() {
                n += (self.cr.lv.seen(us[q]) == cur) as u32;
            }
            if n == 0 {
                continue;
            }
            let c = if tpl.len() != 0 && u as usize < self.cr.lv.cover.len() {
                self.cr.lv.cover[u as usize]
            } else {
                NONE
            };
            if n != 1 || c == NONE || self.cr.lv.seen(b.pool[(t.c + c) as usize]) != cur || self.cr.lv.uses[cur as usize] != 1 || self.cr.lv.pfold[u as usize] || self.cr.lv.end[u as usize] != self.cr.pos {
                return NOREG;
            }
            cur = u;
        }
        let px = self.cr.lv.back_param(b, b.insts[last as usize], cur, self.cr.pos);
        if px == NONE {
            return NOREG;
        }
        let va = self.cr.va[px as usize];
        let pv = VPARAM | px - ni;
        if va.home != H_FIXED || va.reg == NOREG || va.reg < V0 || self.cr.owner[va.reg as usize] != px || (names & bit(
            va.reg,
        )) != 0 || self.cr.lv.end[px as usize] < self.cr.pos || !self.up_ok(i, va.reg) || self.reads(i, pv) || self.cr.lv.reads_after(
            b,
            k,
            i,
            pv,
        ) {
            return NOREG;
        }
        return va.reg;
    }

    // The register `step_reg` or `fwd_reg` gives value `v`, which reads `a` before it writes, taken for
    // `v`: the edge's move vanishes. NOREG when neither gives one.
    fn def_shared(self: &mut Self, v: Value, a: Value) u8 {
        // A vector an instruction reads in memory (`vec_homes`) takes a slot, not the register.
        if self.vmem[self.cr.vx(v) as usize] {
            return NOREG;
        }
        let mut sr = self.step_reg(v, a);
        if sr == NOREG {
            sr = self.fwd_reg(v, a);
        }
        if sr == NOREG || !self.up_ok(self.cr.vx(v), sr) {
            return NOREG;
        }
        // `v` holds the register from here, as a temporary: a value the plan puts there before the edge
        // moves it out (`vacate_temp`), to its home when it has no other copy.
        self.cr.bind(self.cr.vx(v), sr);
        return sr;
    }

    // `def` of value `v` by one instruction that reads every operand before it writes (a `lea`): the
    // plan's register for `v` may be any operand's.
    fn def_read(self: &mut Self, v: Value) u8 {
        self.over_x = OVER_ALL;
        let rd = self.def(v);
        self.over_x = NONE;
        return rd;
    }

    // `def` of value `v`, which reads `a` before it writes: `def_shared`'s register when it gives one.
    fn def_pass(self: &mut Self, v: Value, a: Value) u8 {
        let mut r = self.def_shared(v, a);
        if r == NOREG {
            self.over_x = self.cr.vx(a);
            r = self.def(v);
            self.over_x = NONE;
        }
        return r;
    }

    // The register the instruction after instruction `v` in its block takes `v` in, when that is `v`'s
    // only use: a call's scalar register argument, or the result; or the result part a store before the
    // return moves it into (`ret_part`); so `v` is there for it. NOREG when not, or when a value or the
    // current instruction holds that register.
    fn next_reg(self: &mut Self, v: Value) u8 {
        if (v & (VPARAM | VFLAG)) != 0 {
            return NOREG;
        }
        // A result part the return takes it in.
        let rp = self.ret_part(v);
        if rp != NOREG {
            return if ((self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy) & bit(rp)) == 0 && ((self.xalloc | self.valloc) & bit(
                rp,
            )) != 0 {
                rp
            } else {
                NOREG
            };
        }
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[v as usize] as usize];
        let bits = type_bits(self.cr.vt(v), self.cr.ptr);
        // A scalar float takes an xmm register, and a vector one whole (`whole_vreg`).
        let vv = in_vreg(self.cr.vt(v));
        let fv = self.cr.vt(v) == T_F32 || self.cr.vt(v) == T_F64 || vv;
        let fb: u8 = ast::pick(fv, V0, 0);
        // A zero extension of `v` alone that the block returns next extends it in the return's register; a
        // narrow value returned next goes there as it is (the caller extends it).
        let ext = zext_returned(b, bk, v);
        let ret = v + 1 < bk.start + bk.len && b.insts[v as usize + 1].op == O_RET;
        if v + 1 >= bk.start + bk.len || self.cr.lv.uses[v as usize] != 1 || self.cr.lv.end[v as usize] != self.cr.pos || !is_int(
            self.cr.vt(v),
        ) && self.cr.vt(v) != T_PTR && !fv || bits < 32 && !ext && !ret && !self.chain_ret(b, bk, v) || bits > 64 && !vv || self.cr.va[v as usize].home != H_NONE {
            return NOREG;
        }
        let t = b.insts[v as usize + 1 + ext as usize];
        let mut r = NOREG;
        // The first of a chain of in-place operations the return takes the last of (`chain_ret`): the
        // return's register.
        let chain = !ext && !fv && self.chain_ret(b, bk, v);
        // A conversion of `v` alone that keeps its bits in its register (an extension in place, a truncation,
        // a cast between a pointer and an integer, a pointer's copy: `PTR_NONNULL`), whose result has a
        // register home: `v` is made in that home, taken now, and the conversion moves nothing.
        let w = v + 1;
        let keeps = t.op == O_ZEXT || t.op == O_SEXT || t.op == O_TRUNC || t.op == O_PTRTOINT || t.op == O_INTTOPTR || t.op == O_BITCAST || t.op == O_PTRADD && t.b == VNONE && t.c == 0;
        if !ext && !chain && keeps && t.a == v && !fv && (is_int(t.ty) || t.ty == T_PTR) && type_bits(t.ty, self.cr.ptr) <= 64 && self.homed(
            w,
        ) {
            let wa = self.cr.va[w as usize];
            let r = if wa.home == H_FIXED {
                wa.reg
            } else if wa.home == H_NONE {
                self.seg_take(w)
            } else {
                NOREG
            };
            return ast::pick(r != NOREG && ((self.cr.lock | self.cr.tmps) & bit(r)) == 0, r, NOREG);
        }
        // The first operand of the step that writes over it, its only use (`over_user`), whose result has a
        // register home: `v` is made in that home, taken now, and the step moves nothing.
        let ws = self.over_user(b, bk, v);
        if !ext && !chain && !fv && ws != NONE && (self.cr.va[ws as usize].home == H_FIXED || self.homed(ws)) {
            let wa = self.cr.va[ws as usize];
            let r = if wa.home == H_FIXED {
                wa.reg
            } else {
                self.seg_take(ws)
            };
            return ast::pick(r != NOREG && ((self.cr.lock | self.cr.tmps) & bit(r)) == 0, r, NOREG);
        }
        if t.op == O_RET || chain {
            let rl = self.cr.self_lay.ret;
            if (t.a == v + ext as u32 || chain) && rl.kind == ab::L_REG && rl.n == 1 && self.cr.self_lay.parts[rl.p0 as usize].v == fv && (!vv || self.cr.self_lay.whole_vreg(
                rl,
                self.cr.vt(v),
            )) {
                r = self.cr.self_lay.parts[rl.p0 as usize].reg + fb;
            }
        } else if t.op == O_CALL && self.intrinsic(t.a).len() == 0 || t.op == O_CALLIND && t.a != v {
            // Not `call_layout`: a call being compiled may define `v` (`relay_result`) and still read `lay`.
            let lay = &self.lays[self.lay_index(t)];
            let np = b.pool[t.b as usize];
            let nops = np + ((b.pool[t.b as usize + 2] & AGG) != 0) as u32;
            for k in 0..nops {
                if b.pool[(t.c + k) as usize] != v {
                    continue;
                }
                if r != NOREG || k == np || lay.locs[k as usize].kind != ab::L_REG || lay.locs[k as usize].n != 1 || (b.pool[(t.b + 3 + k) as usize] & AGG) != 0 {
                    return NOREG;
                }
                let pa = lay.parts[lay.locs[k as usize].p0 as usize];
                if pa.v != fv || vv && !lay.whole_vreg(lay.locs[k as usize], self.cr.vt(v)) {
                    return NOREG;
                }
                r = pa.reg + fb;
            }
        } else if t.op == O_JMP {
            // A later block's parameter takes its home here, at the first edge into it, so `v` is defined
            // there (`def_fwd` does the same).
            let tg = b.edge_target(t.a);
            if self.cr.lv.pos[tg as usize] != NONE && self.cr.lv.pos[tg as usize] > self.cr.pos {
                let tb = b.blocks[tg as usize];
                for q in 0..b.edge_nargs(t.a) {
                    if b.edge_arg(t.a, q) == v {
                        self.param_home(b.insts.len() as u32 + tb.param_start + q);
                    }
                }
            }
            return self.cr.jump_reg(b, t, v);
        }
        if r == NOREG || ((self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy) & bit(r)) != 0 || ((self.xalloc | self.valloc) & bit(
            r,
        )) == 0 {
            return NOREG;
        }
        return r;
    }

    // The instruction of block `bk` after `v`, at most OVER_REACH on and past only instructions that fold into
    // it, that writes its integer result over `v`, its first operand (`lv::over_inst`), or a chain's link over
    // a folded sum's (`lv::FOLD_ADC`, which `adc` writes over its first operand); NONE when none.
    const fn over_user(self: &Self, b: &Body, bk: Block, v: Value) u32 {
        let mut u = v;
        let mut j = v + 1;
        while j < bk.start + bk.len && j <= v + OVER_REACH {
            let t = b.insts[j as usize];
            let link = self.cr.lv.carry[j as usize] == lv::CARRY_ADC || self.cr.lv.carry[j as usize] == lv::CARRY_ADCS;
            if !self.cr.lv.pfold[j as usize] {
                return ast::pick(
                    t.a == u && lv::over_inst(b, t) && (is_int(t.ty) || t.ty == T_PTR) && type_bits(t.ty, self.cr.ptr) <= 64 || link && u != v && (t.a == u || t.b == u),
                    j,
                    NONE,
                );
            }
            if self.cr.lv.carry[j as usize] == lv::CARRY_PART && t.op != O_ZEXT && t.a == u {
                u = j;
            }
            j += 1;
        }
        return NONE;
    }

    // Whether the instructions after `v` in block `bk`, at most CHAIN_STEPS, each read the one before as
    // their first operand alone and write over it (a 32- or 64-bit integer `add`, `sub`, `and`, `or`, `xor`,
    // or shift by a constant; an `add`, `and`, `or`, `xor` or `mul` of it as its second operand alone,
    // which `swaps` writes over; a truncation; or a select of it as its false side, which a `cmov` writes
    // over), past folded instructions, up to a return of the last.
    const fn chain_ret(self: &Self, b: &Body, bk: Block, v: Value) bool {
        let mut w = v;
        let end = bk.start + bk.len;
        for _ in 0..CHAIN_STEPS {
            if self.cr.lv.count[w as usize] != 1 {
                return false;
            }
            // The next instruction that emits code here: a folded one (a select's comparison) comes later.
            let mut j = w + 1;
            while j < end && self.cr.lv.pfold[j as usize] {
                j += 1;
            }
            if j >= end {
                return false;
            }
            let t = b.insts[j as usize];
            if t.op == O_RET {
                return w != v && t.a == w;
            }
            let mut k: u64 = 0;
            let alu = t.op == O_ADD || t.op == O_SUB || t.op == O_AND || t.op == O_OR || t.op == O_XOR;
            let shift = (t.op == O_SHL || t.op == O_LSHR || t.op == O_ASHR) && self.cr.const_of(t.b, &mut k);
            let bits = type_bits(t.ty, self.cr.ptr);
            // A truncation keeps the register.
            let tr = t.op == O_TRUNC && t.a == w && is_int(t.ty);
            let sel = t.op == O_SELECT && t.c == w && t.b != w && t.a != w;
            // A commutative operation of it as its second operand writes over it (`swaps`).
            let comm = (t.op == O_ADD || t.op == O_AND || t.op == O_OR || t.op == O_XOR || t.op == O_MUL) && t.b == w && t.a != w;
            // 8 and 16 bits: the low bits of 32-bit `alu` operations (a narrow result returns as it is).
            if !sel && !comm && !tr && (!alu && !shift || t.a != w || t.b == w) || !is_int(t.ty) || bits != 32 && bits != 64 && (shift || sel || bits > 64) {
                return false;
            }
            w = j;
        }
        return false;
    }

    // The fixed register of a parameter the back edge ending instruction `v`'s block passes `v` to
    // (`Live::back_param`), when nothing in the block reads that parameter after `v`, and `v` reads it as
    // `a` alone, the operand `def_from` moves into the result first (a loop counter's step, an
    // accumulator): `v` defined there makes the edge's move vanish. The parameter's old value is dead
    // from `v` on, and the register is the parameter's over the whole loop. A `v` that outlives its block
    // (a rotated loop's exit reads it) needs the parameter's range to end in this block: it takes the
    // register over (`def_from`). Not for a `v` with a home of its own or that lives across a call (the
    // register may be caller-saved: the parameter's range need not hold the call). NOREG when not.
    fn step_reg(self: &mut Self, v: Value, a: Value) u8 {
        if (v & (VPARAM | VFLAG)) != 0 {
            return NOREG;
        }
        // Only a value that ends in its block, with no register of the plan.
        if self.cr.lv.end[v as usize] != self.cr.pos || self.cr.va[v as usize].home != H_NONE || self.crosses_call(
            v,
            is_v(self.cr.vt(v)),
        ) || self.cr.lv.seg_val(v) {
            return NOREG;
        }
        let b = self.cr.b();
        let k = self.cr.lv.def_blk[v as usize];
        let bk = b.blocks[k as usize];
        let tm = b.insts[(bk.start + bk.len - 1) as usize];
        if self.cr.lv.pos[k as usize] != self.cr.pos {
            return NOREG;
        }
        let px = self.cr.lv.back_param(b, tm, v, self.cr.pos);
        if px == NONE {
            return NOREG;
        }
        let pv = VPARAM | px - b.insts.len() as u32;
        // `v` reads the parameter other than as `a`, maybe through an operand that folds into it.
        let other = self.reads(v, pv) && a != pv;
        if self.cr.va[px as usize].home != H_FIXED || self.cr.lv.end[px as usize] < self.cr.pos || other || self.cr.lv.reads_after(
            b,
            k,
            v,
            pv,
        ) {
            return NOREG;
        }
        return self.cr.va[px as usize].reg;
    }

    // `step_reg` for instruction `v`, which dies in its block, whose block ends in a jump to a later block
    // passing `v` once: the register home of the parameter it passes `v` to (taken now when this is the
    // first edge into that block), when that register holds nothing, or holds the header parameter
    // `back_share` gave it, which `v` reads as `a` alone if at all and nothing after `v` reads, so the
    // jump's move vanishes. NOREG when not.
    fn fwd_reg(self: &mut Self, v: Value, a: Value) u8 {
        if (v & (VPARAM | VFLAG)) != 0 || self.cr.lv.end[v as usize] != self.cr.pos || self.cr.va[v as usize].home != H_NONE || self.homed(
            v,
        ) || self.crosses_call(v, is_v(self.cr.vt(v))) {
            return NOREG;
        }
        let b = self.cr.b();
        let k = self.cr.lv.def_blk[v as usize];
        let bk = b.blocks[k as usize];
        let tm = b.insts[(bk.start + bk.len - 1) as usize];
        if self.cr.lv.pos[k as usize] != self.cr.pos || tm.op != O_JMP {
            return NOREG;
        }
        let j = b.edge_target(tm.a);
        if self.cr.lv.pos[j as usize] == NONE || self.cr.lv.pos[j as usize] <= self.cr.pos {
            return NOREG;
        }
        let ni = b.insts.len() as u32;
        let mut x = NONE;
        for q in 0..b.edge_nargs(tm.a) {
            if b.edge_arg(tm.a, q) == v {
                if x != NONE {
                    return NOREG;
                }
                x = ni + b.blocks[j as usize].param_start + q;
            }
        }
        if x == NONE || self.cr.xty(x) != self.cr.vt(v) || in_mem(self.cr.xty(x)) {
            return NOREG;
        }
        self.param_home(x);
        let va = self.cr.pva(x);
        if va.home != H_FIXED || va.reg == NOREG || (self.cr.tmps & bit(va.reg)) != 0 {
            return NOREG;
        }
        let r = va.reg;
        let ov = self.cr.owner[r as usize];
        if ov != x {
            if ov == NONE || ov < ni {
                return NOREG;
            }
            let pv = VPARAM | ov - ni;
            if self.reads(v, pv) && a != pv || self.cr.lv.reads_after(b, k, v, pv) {
                return NOREG;
            }
            for q in 0..b.edge_nargs(tm.a) {
                if self.cr.lv.arg(b, tm.a, q) == pv {
                    return NOREG;
                }
            }
        }
        return r;
    }

    // Whether value index `x` may take register `r`: one of xmm16..xmm31 only when it may live there (`vlow`).
    const fn up_ok(self: &Self, x: u32, r: u8) bool {
        return r < V0 + 16 || !self.vlow[x as usize];
    }

    // `vlow` over the body's `n` value indexes (AVX-512): a value that an instruction without EVEX forms for
    // its operands and result (`upper_op`) reads (through the operands that fold into it, `lv::uses_of`)
    // or writes stays in xmm0..xmm15.
    fn upper_marks(self: &mut Self, n: usize) {
        fill(&mut self.vlow, n, false);
        if !self.z512 {
            return;
        }
        let ni = self.cr.b().insts.len();
        for i in 0..ni {
            if self.cr.lv.pfold[i] || self.upper_op(i as u32) {
                continue;
            }
            self.vlow[i] = true;
            let us = self.cr.lv.uses_of(i as u32);
            for k in 0..us.len() {
                let x = self.cr.vx(us[k]);
                if x != NONE {
                    self.vlow[x as usize] = true;
                }
            }
        }
    }

    // Whether instruction `i` encodes its operations on the vector-file values it reads and writes with EVEX
    // forms when they are in xmm16..xmm31 (`x::evex_form`): constants, splats, loads, stores, float arithmetic,
    // fused multiply-adds, scalar float comparisons (`ucomis`), integer and lane-wise integer arithmetic,
    // scalar conversions, bit casts, returns and the edges' moves. Not comparisons of vectors, selects, lane
    // inserts and extracts, the other lane-wise operations, calls.
    const fn upper_op(self: &Self, i: u32) bool {
        let t = self.cr.b().insts[i as usize];
        let op = t.op;
        if op >= O_SEXT && op <= O_INTTOPTR {
            return op == O_BITCAST || !is_vec(t.ty) && !is_vec(self.cr.vt(t.a));
        }
        return op == O_FCONST || op == O_ICONST || op == O_WCONST || op == O_SPLAT || op == O_LOAD || op == O_STORE || op == O_FMA || op >= O_FADD && op <= O_FNEG || op == O_FSQRT || op == O_FCMP || op >= O_ADD && op <= O_NOT || op == O_PTRADD || is_terminator(
            op,
        );
    }

    // ---- Register segments (`lv::Live::segments`, `place::Core`) ----

    // The register of the segment that holds value index `x` through its own block; NOREG when none does.
    // A parameter: the first edge into the block, or the entry, opens the segment, which holds `x` from
    // there; a later edge finds the register (`place::Core::pva`) and binds nothing: the segment may have
    // ended since. An instruction: its definition, the one caller, binds it (`seg_block`).
    fn seg_take(self: &mut Self, x: u32) u8 {
        if !self.cr.lv.seg_val(x) {
            return NOREG;
        }
        let s = self.cr.lv.seg_of(x, self.cr.lv.pos[self.cr.lv.def_blk[x as usize] as usize]);
        if s == NONE {
            return NOREG;
        }
        let r = self.cr.seg_reg[s as usize];
        let b = self.cr.b();
        let ni = b.insts.len();
        // A parameter is bound at its block's start (`seg_block`; the entry's as it arrives); the edges
        // write its register.
        if x as usize >= ni && x as usize < ni + b.params.len() {
            if self.entering {
                self.seg_bind(s);
            }
            return r;
        }
        // A flag holds its register from its block's start: the instruction that sets it binds it.
        if x as usize >= ni {
            self.seg_bind(s);
            return r;
        }
        // An operand the instruction reads holds the register: the result is written over it only by
        // an instruction whose every emitter reads its first operand before (`lv::over_inst`), or by an
        // emitter that names that operand (`def_over`, `def_pass`: `over_x`) or reads them all before
        // (`def_read`); another's result moves there after the instruction (`settle`).
        let o = self.cr.owner[r as usize];
        let it = b.insts[x as usize];
        if o != NONE && o != x && self.cr.read_now(o) {
            if o != self.over_x && self.over_x != OVER_ALL && !(lv::over_inst(b, it) && it.a != VNONE && self.cr.vx(
                it.a,
            ) == o) {
                return NOREG;
            }
            self.stepping = true;
        }
        // Made before its own instruction: the register may hold a value that ends in between, so it
        // moves there at its place too.
        if x > self.cur && !self.early(x, r) {
            return NOREG;
        }
        self.seg_bind(s);
        return r;
    }

    // Whether instruction `x`, made at the current instruction, an earlier one of its block, may take the
    // plan's register `r` now: no value holds `r` (but one of the plan with no read left, or none left in
    // the block: the plan gives `x` the register there, so that value leaves the block in another place),
    // and no instruction up to `x` takes `r` by the plan.
    const fn early(self: &Self, x: u32, r: u8) bool {
        let o = self.cr.owner[r as usize];
        if o != NONE && o != x && (self.cr.va[o as usize].home != H_FIXED || self.cr.lv.uses[o as usize] != 0) {
            if !self.cr.lv.seg_val(o) {
                return false;
            }
            let l = self.cr.lv.read_last(o, self.cr.pos);
            if l != NONE && l > self.cur {
                return false;
            }
        }
        for j in self.cur..x {
            if !self.cr.lv.seg_val(j) {
                continue;
            }
            let s = self.cr.lv.seg_of(j, self.cr.pos);
            if s != NONE && self.cr.seg_reg[s as usize] == r {
                return false;
            }
        }
        return true;
    }

    // Segment `s`'s value is in the plan's register from here (`place::Core::seg_in`): a temporary there
    // leaves it first.
    fn seg_bind(self: &mut Self, s: u32) {
        self.vacate_temp(self.cr.seg_reg[s as usize]);
        self.cr.seg_in(s);
    }

    // The plan's register `r` holds a value of the plan from here: a temporary's value there goes to its
    // home; one with no read left, which the current instruction read already (`stepping`), only leaves.
    fn vacate_temp(self: &mut Self, r: u8) {
        let o = self.cr.owner[r as usize];
        if o == NONE || self.cr.va[o as usize].home == H_FIXED {
            return;
        }
        if !self.cr.live_on(o) && (self.stepping || !self.cr.read_now(o)) {
            self.cr.va.index_mut(o as usize).reg = NOREG;
            self.cr.va.index_mut(o as usize).dirty = false;
            self.cr.set_owner(r, NONE);
            return;
        }
        self.evict(r);
    }

    // An edge's move writes the plan's register `r`: a temporary there that lives on goes to its home; one
    // that ends at this terminator stays, as the terminator and its moves still read it.
    fn vacate_live(self: &mut Self, r: u8) {
        let o = self.cr.owner[r as usize];
        if o != NONE && self.cr.va[o as usize].home != H_FIXED && self.cr.live_on(o) {
            self.evict(r);
        }
    }

    // Instruction `i`, whose value is not in the plan's register for its block (`seg_take` refused it, or it
    // arrived in a register: `entry_reg`), moves there.
    fn settle(self: &mut Self, i: u32) {
        if !self.cr.lv.seg_val(i) || self.cr.lv.uses[i as usize] == 0 {
            return;
        }
        let s = self.cr.lv.seg_of(i, self.cr.pos);
        if s == NONE || self.cr.seg_holds(s) {
            return;
        }
        let r = self.cr.seg_reg[s as usize];
        let va = self.cr.va[i as usize];
        // The plan's register may be the one it arrived in: it is there already. Else an operand the
        // instruction read for the last time leaves it (the instruction is emitted: `stepping`).
        if va.reg != r || self.cr.owner[r as usize] != i {
            self.stepping = true;
            self.vacate_temp(r);
            if va.reg != NOREG {
                self.move_reg(self.cr.xty(i), r, va.reg);
            } else {
                self.materialize(i, r);
            }
        }
        self.cr.seg_in(s);
    }

    // At the start of block `k` (layout position `q`), the register state set: the segments' values change
    // places (`place::Core::seg_leave`, `seg_in`). A segment that no edge opened opens here. An instruction
    // of `k` takes its segment's register at its definition (`seg_take`): until then the register holds no
    // value, which an instruction that saves the registers around itself (`save_scratch`) would bring back
    // over the result. A parameter of `k` that keeps a stack home is stored there, once per entry; an entry
    // parameter that arrived in memory is loaded.
    fn seg_block(self: &mut Self, q: u32, k: u32) {
        self.cr.seg_leave(q);
        let ni = self.cr.b().insts.len() as u32;
        for j in self.cr.lv.sin_at[q as usize]..self.cr.lv.sin_at[q as usize + 1] {
            let s = self.cr.lv.sin[j as usize];
            let x = self.cr.lv.seg_x[s as usize];
            let r = self.cr.seg_reg[s as usize];
            let was = self.cr.va[x as usize];
            let own = x >= ni && self.cr.lv.def_blk[x as usize] == k;
            let t = self.cr.xty(x);
            if !self.cr.seg_holds(s) && (x >= ni || self.cr.lv.def_blk[x as usize] != k) {
                self.seg_bind(s);
                if own && was.home == H_ARG && was.reg == NOREG {
                    self.ld(t, r, x::at(self.fb, was.off));
                }
                // An entry parameter whose parts the entry stored into a slot.
                if own && was.home == H_SLOT && was.reg == NOREG {
                    self.ld(t, r, x::at(x::RSP, was.off));
                    continue;
                }
            }
            if own && self.cr.lv.seg_mem[x as usize] && self.cr.sv_home[x as usize] != H_ARG {
                let off = self.cr.seg_slot(x);
                self.st(t, r, x::at(x::RSP, off));
            }
        }
    }

    // After the instruction that defines a segment's value in the segment's register: its stack home,
    // written once, when it keeps one (`lv::Live::seg_mem`).
    fn seg_store(self: &mut Self) {
        let i = self.cur;
        if !self.cr.lv.seg_val(i) || !self.cr.lv.seg_mem[i as usize] {
            return;
        }
        let va = self.cr.va[i as usize];
        if va.home != H_FIXED || va.reg == NOREG {
            return;
        }
        let off = self.cr.seg_slot(i);
        self.st(self.cr.xty(i), va.reg, x::at(x::RSP, off));
    }

    // Before a terminator's branch, for its edge `e`: each segment the edge enters is open, and a value
    // that enters one from a temporary register is in its stack home first when it keeps one.
    fn seg_edge(self: &mut Self, e: u32) {
        if self.cr.lv.segd.len() == 0 {
            return;
        }
        let b = self.cr.b();
        let k = b.edge_target(e);
        let q = self.cr.lv.pos[k as usize] as usize;
        for j in self.cr.lv.sin_at[q]..self.cr.lv.sin_at[q + 1] {
            let s = self.cr.lv.sin[j as usize];
            let x = self.cr.lv.seg_x[s as usize];
            // The target defines it: a parameter opens its segment as it takes its home (`param_home`).
            if self.cr.lv.def_blk[x as usize] == k {
                continue;
            }
            if self.cr.seg_holds(s) {
                continue;
            }
            if self.cr.va[x as usize].dirty && self.cr.lv.seg_mem[x as usize] {
                self.spill(x);
            }
            self.vacate_live(self.cr.seg_reg[s as usize]);
        }
    }

    // Whether the plan holds value index `x` in a register in the current block.
    const fn homed(self: &Self, x: u32) bool {
        return self.cr.lv.seg_val(x) && self.cr.lv.seg_of(x, self.cr.pos) != NONE;
    }

    // Whether the plan holds the result `i` in register `r`, which its operand `v` holds: the plan ends
    // `v` at this read, and an emitter that may write `i` over `v` does.
    const fn planned(self: &Self, i: u32, v: Value, r: u8) bool {
        return r != NOREG && self.plan_reg(i) == r && self.cr.owner[r as usize] == self.cr.vx(v);
    }

    // Whether the result `i` goes over its operand `v` in register `r`: the plan holds `i` there
    // (`planned`), or `v` is the loop header parameter the chain `i` starts ends in (`step_chain`), which
    // `def_over` then gives `i`. An emitter of an operation that commutes writes over that operand.
    fn over_first(self: &mut Self, i: u32, v: Value, r: u8) bool {
        if r == NOREG || v == VNONE {
            return false;
        }
        let x = self.cr.vx(v);
        return self.planned(i, v, r) || self.cr.owner[r as usize] == x && self.step_chain(i, x, r);
    }

    // The register the plan holds value index `x` in in the current block; NOREG for none.
    const fn plan_reg(self: &Self, x: u32) u8 {
        if !self.cr.lv.seg_val(x) {
            return NOREG;
        }
        let s = self.cr.lv.seg_of(x, self.cr.pos);
        return if s == NONE {
            NOREG
        } else {
            self.cr.seg_reg[s as usize]
        };
    }

    // Plan the homes (`Live::plan`) over each value's request: none in memory or rematerialized; an integer a call that
    // returns runs in the range of, a callee-saved register; one that lives past its block or a block
    // parameter, either (a flag: callee-saved only); a float that lives past its block or a block
    // parameter, an xmm register: under Microsoft x64 a callee-saved one (`vfix`), under System V, which
    // keeps no xmm register across a call, a caller-saved one when no call that returns runs in its
    // range; none for the others, which temporaries hold (an entry parameter that dies in the entry
    // block stays in the register it arrives in). A vector of 8 or 16 bytes that lives past its block or is a
    // block parameter and no instruction reads or writes in memory (`vec_homes`: a loop's accumulator, a
    // value splat before the loop) asks an xmm register the same way. The homes leave 8 integer registers
    // to one instruction (a masked store reads 8).
    fn plan_homes(self: &mut Self) {
        let b = self.cr.b();
        let n = self.cr.lv.end.len();
        let ni = b.insts.len();
        let nv = ni + b.params.len();
        // The values a call reads after its argument moves (`call`: the callee of an indirect call, an
        // aggregate's address, the result's): the scratch homes are argument registers, which the moves
        // take.
        let mut late = replace(&mut self.late, Vector::<bool>::new());
        late.truncate(0);
        late.resize_default(n);
        for i in 0..ni {
            let t = b.insts[i];
            if t.op != O_CALL && t.op != O_CALLIND {
                continue;
            }
            if t.op == O_CALLIND {
                late[self.cr.vx(t.a) as usize] = true;
            }
            let np = b.pool[t.b as usize];
            let rt = b.pool[t.b as usize + 2];
            for k in 0..np + ((rt & AGG) != 0) as u32 {
                if k == np || (b.pool[(t.b + 3 + k) as usize] & AGG) != 0 {
                    late[self.cr.vx(b.pool[(t.c + k) as usize]) as usize] = true;
                }
            }
        }
        self.cr.lv.loop_consts(b, &mut self.lconst);
        // An integer a sign-extended 32-bit immediate holds stays an immediate.
        for x in 0..ni {
            let mut imm: i32 = 0;
            if self.lconst[x] && b.insts[x].op == O_ICONST && self.imm32_of(
                x as u32,
                type_bits(b.insts[x].ty, 8),
                &mut imm,
            ) {
                self.lconst[x] = false;
            }
        }
        // A body that calls nothing that returns (no instruction `clobbers` but one before a trap or in a
        // rare block, no thread-local address's getter: `tls_call`) and runs no system operation or
        // variadic access: every register of `xscr` may be a home at once. `bare`: not even in a rare block,
        // and no intrinsic (`calls` skips one that writes vector registers alone, but its template writes
        // xmm0..xmm3 and its arguments' registers, the bare xmm homes).
        let mut leaf = true;
        let mut bare = true;
        // `quiet`: no call that returns writes the vector homes (`vclob`): its intrinsics' registers are
        // `iclob`'s, and a vector operation computed lane by lane writes none.
        let mut quiet = true;
        for x in 0..ni {
            let t = b.insts[x];
            leaf = leaf && !(self.cret[x] && !self.rarec[x]) && t.op != O_SYS && t.op != O_VASTART && t.op != O_VAARG && !self.tls_call(
                t,
            );
            quiet = quiet && !(self.cret[x] && self.vclob(t)) && t.op != O_SYS && t.op != O_VASTART && t.op != O_VAARG && !self.tls_call(
                t,
            );
            bare = bare && !self.cret[x] && !(t.op == O_CALL && self.intrinsic(t.a).len() != 0);
        }
        bare = bare && leaf;
        // The registers the body's intrinsics write (`intrin_clob`): an intrinsic that writes vector
        // registers alone is no call (`calls`), so a body of them alone is bare.
        let mut iclob: u64 = 0;
        for x in 0..ni {
            let t = b.insts[x];
            if t.op == O_CALL && self.intrinsic(t.a).len() != 0 {
                iclob |= self.intrin_clob(t, self.intrinsic(t.a));
            }
        }
        // An xmm home: Microsoft x64's callee-saved ones, but in a body that calls nothing that returns
        // its caller-saved xmm0..xmm3 first (`vscr`); System V's caller-saved ones, xmm4..xmm7 too in a
        // body where no call that returns writes the vector homes (`quiet`). None that an intrinsic
        // writes.
        self.vscr = if self.win && bare {
            VSCR_WIN_BARE
        } else if self.win {
            0
        } else if quiet {
            VSCR_SYSV_BARE
        } else {
            VSCR_SYSV
        } & ~iclob;
        self.vec_homes();
        self.upper_marks(n);
        self.want.truncate(0);
        let vw = lv::WANT_V | if !self.win {
            lv::WANT_SCRATCH
        } else if bare {
            lv::WANT_SCRATCH | lv::WANT_CALLEE
        } else {
            lv::WANT_CALLEE
        };
        for x in 0..n {
            let t = self.cr.xty(x as u32);
            let d = self.cr.lv.def_blk[x];
            let mut w: u8 = 0;
            // A ymm register keeps only its low 16 bytes across a call (Microsoft x64's xmm6..xmm15).
            if self.in_reg(t) && type_bytes(t, 8) >= 8 && x < nv && !self.vmem[x] && d != NONE && self.cr.lv.pos[d as usize] != NONE && (self.cr.lv.end[x] > self.cr.lv.pos[d as usize] || x >= ni && d != 0) && (self.win && type_bytes(
                t,
                8,
            ) == 16 || !self.crosses_call(x as u32, true)) {
                w = vw;
            }
            if !in_mem(t) && d != NONE && self.cr.lv.pos[d as usize] != NONE && !(x < ni && self.remat_inst(x as u32) && !self.lconst[x]) {
                let past = self.cr.lv.end[x] > self.cr.lv.pos[d as usize] || x >= ni && x < nv && d != 0;
                let cross = x < nv && self.crosses_call(x as u32, is_v(t));
                if is_v(t) {
                    // Microsoft x64 keeps only an xmm register's low 16 bytes across a call.
                    if x < nv && past && (self.win && type_bytes(t, 8) <= 16 || !cross) {
                        w = vw;
                    }
                } else if x >= nv && self.cr.lv.end[x] > self.cr.lv.pos[d as usize] || (past || cross) && x < nv && late[x] {
                    w = lv::WANT_CALLEE;
                } else if (past || cross) && x < nv {
                    // A caller-saved register holds a value only in the blocks where no call runs while it
                    // lives (`lv::Live::calm`): a value that lives across a call asks for both classes too.
                    w = lv::WANT_CALLEE | lv::WANT_SCRATCH;
                }
                // A constant a loop keeps in a register is rebuilt elsewhere, and a value a call reads after
                // its argument moves stays out of the registers they write: no segment.
                if x < ni && self.remat_inst(x as u32) || x < nv && late[x] {
                    w |= lv::WANT_WHOLE;
                }
            }
            // Shrink-wrapped, the warm code saves no callee-saved register (the plan gives one in the framed
            // blocks alone): a value that asks for one asks for a scratch one too, but a value a call reads
            // after its argument moves (no home).
            if self.shrink && late[x] {
                w = 0;
            } else if self.shrink && (w & lv::WANT_CALLEE) != 0 {
                w |= lv::WANT_SCRATCH;
            }
            // AVX-512: one of xmm16..xmm31 too, for a value no call's range crosses whose instructions all
            // encode it (`vlow`).
            if self.z512 && (w & lv::WANT_V) != 0 && (w & (lv::WANT_CALLEE | lv::WANT_SCRATCH)) != 0 && !self.vlow[x] && !self.crosses_call(
                x as u32,
                true,
            ) {
                w |= lv::WANT_UPPER;
            }
            self.want.push(w);
        }
        // A value that dies in its block as an edge's argument asks too: in the register of the parameter
        // the edge passes it to, the edge moves nothing.
        for p in 0..self.cr.lv.order.len() {
            let k = self.cr.lv.order[p];
            let bk = b.blocks[k as usize];
            let t = b.insts[(bk.start + bk.len - 1) as usize];
            for e in 0..edge_count(t) {
                let ed = edge_of(b, t, e);
                for j in 0..b.edge_nargs(ed) {
                    let av = b.edge_arg(ed, j);
                    if av == VNONE || (av & VFLAG) != 0 {
                        continue;
                    }
                    let a = self.cr.vx(av);
                    if self.want[a as usize] != 0 || self.cr.lv.def_blk[a as usize] != k || late[a as usize] {
                        continue;
                    }
                    let ty = self.cr.xty(a);
                    if in_mem(ty) || is_v(ty) || a as usize < ni && (self.cr.lv.pfold[a as usize] || self.remat_inst(a)) {
                        continue;
                    }
                    self.want[a as usize] = lv::WANT_CALLEE | lv::WANT_SCRATCH;
                }
            }
        }
        // An aggregate parameter whose memory is the body's (its parts arrive in registers or on the stack;
        // a result no pointer of the caller's holds) is that memory's address, which each use computes.
        let e0 = b.blocks[0].param_start as usize;
        let sn = b.pool[b.sig as usize] as usize;
        for k in 0..sn {
            let kd = self.cr.self_lay.locs[k].kind;
            if (b.pool[b.sig as usize + 3 + k] & AGG) != 0 && kd != ab::L_REF_REG && kd != ab::L_REF_STACK {
                self.want[ni + e0 + k] = 0;
            }
        }
        if (b.pool[b.sig as usize + 2] & AGG) != 0 && self.cr.self_lay.ret.kind != ab::L_SRET {
            self.want[ni + e0 + sn] = 0;
        }
        // The value the one entry into a loop passes a header parameter that asks for a home (`Live::
        // entry_partner`), when that edge is its one use and it asked for none, asks for the parameter's: it
        // shares that register, made there with no move, and a preheader of more such values than temporaries
        // spills none. Not a conversion that keeps its operand's bits, which takes that register (`def_over`).
        for x in ni..nv {
            if (self.want[x] & (lv::WANT_CALLEE | lv::WANT_SCRATCH)) == 0 {
                continue;
            }
            let y = self.cr.lv.entry_partner(b, x as u32);
            if y == NONE || y as usize >= ni || self.cr.lv.count[y as usize] != 1 || lv::free_conv(
                b.insts[y as usize].op,
            ) || self.want[y as usize] != 0 || self.vmem[y as usize] || self.remat_inst(y) && !self.lconst[y as usize] || self.crosses_call(
                y,
                (self.want[x] & lv::WANT_V) != 0,
            ) {
                continue;
            }
            let up = if self.vlow[y as usize] {
                0
            } else {
                self.want[x] & lv::WANT_UPPER
            };
            self.want[y as usize] = self.want[x] & ~lv::WANT_UPPER | up;
        }
        self.needs();
        let mut nd: u32 = NEED_MIN;
        let mut vd: u32 = 3;
        for x in 0..ni {
            nd = nd.max(self.need(x as u32));
            vd = vd.max(self.vneed(x as u32));
        }
        // The registers held for a call that takes parameters' parts as they arrive (`pass_parts`) are not
        // there for the instructions up to it, the first that calls.
        let pins = (self.pin & self.xalloc).count_ones() as u32;
        let e = b.blocks[0];
        for i in e.start..e.start + e.len {
            if pins == 0 {
                break;
            }
            nd = nd.max(self.need(i) + pins);
            if Gen::clobbers(b, b.insts[i as usize]) {
                break;
            }
        }
        let most = self.xfix.count_ones() as u32 + self.xalloc.count_ones() as u32 - nd;
        // Per block, the registers its own largest need leaves (`Live::jcap`) and those its terminator's
        // need leaves (`Live::tcap`), and its first and last call that writes the caller-saved homes (`cpre`;
        // `lv::Live::cfirst`, `clast`).
        self.cr.lv.jcap.truncate(0);
        self.cr.lv.tcap.truncate(0);
        self.cr.lv.cfirst.truncate(0);
        self.cr.lv.rcall.truncate(0);
        self.cr.lv.rat.truncate(0);
        self.cr.lv.clast.truncate(0);
        self.cr.lv.vfirst.truncate(0);
        self.cr.lv.vlast.truncate(0);
        for p in 0..self.cr.lv.order.len() {
            let k = self.cr.lv.order[p] as usize;
            let bk = b.blocks[k];
            let mut bn: u32 = NEED_MIN;
            let mut tn: u32 = NEED_MIN;
            let mut calls = false;
            let mut cf = NONE;
            let mut cl = NONE;
            let mut vf = NONE;
            let mut vl = NONE;
            self.cr.lv.rat.push(self.cr.lv.rcall.len() as u32);
            for i in bk.start..bk.start + bk.len {
                let ni = self.need(i);
                if self.rarec[i as usize] {
                    self.cr.lv.rcall.push(i);
                }
                // The terminator's, the last one.
                tn = NEED_MIN.max(ni + ast::pick(k == 0 && !calls, pins, 0));
                bn = bn.max(tn);
                calls = calls || Gen::clobbers(b, b.insts[i as usize]);
                if self.cpre[i as usize + 1] != self.cpre[i as usize] {
                    cf = ast::pick(cf == NONE, i, cf);
                    cl = i;
                }
                if self.vpre[i as usize + 1] != self.vpre[i as usize] {
                    vf = ast::pick(vf == NONE, i, vf);
                    vl = i;
                }
            }
            self.cr.lv.vfirst.push(vf);
            self.cr.lv.vlast.push(vl);
            self.cr.lv.jcap.push(self.xfix.count_ones() as u32 + self.xalloc.count_ones() as u32 - bn);
            self.cr.lv.tcap.push(self.xfix.count_ones() as u32 + self.xalloc.count_ones() as u32 - tn);
            self.cr.lv.cfirst.push(cf);
            self.cr.lv.clast.push(cl);
        }
        self.cr.lv.rat.push(self.cr.lv.rcall.len() as u32);
        self.cr.lv.ccount.truncate(0);
        self.cr.lv.ccount.extend_copy(&self.cpre);
        self.xhome = self.xscr;
        if leaf {
            self.xhome |= self.homes_free(b);
        }
        let xs = if leaf {
            self.xhome.count_ones() as u32
        } else {
            self.xscr_cap
        };
        // Candidate xmm homes: Microsoft x64's callee-saved xmm8..xmm15 (`vfix`) and, calling nothing,
        // xmm0..xmm3 (`vscr`), or System V's caller-saved xmm8..xmm13, calling nothing xmm4..xmm13.
        // The joint cap leaves `vneed` registers for operands, temporaries and a separate result.
        let (vc, vs) = if self.win {
            (self.vfix.count_ones() as u32, self.vscr.count_ones() as u32)
        } else {
            (0u32, self.vscr.count_ones() as u32)
        };
        let vu: u32 = ast::pick(self.z512, 16, 0);
        // A scalar the body returns from a register: the plan gives it that register when it can.
        fill(&mut self.cr.lv.rhint, n, lv::REG_NONE);
        let rl = self.cr.self_lay.ret;
        if rl.kind == ab::L_REG && rl.n == 1 {
            let pa = self.cr.self_lay.parts[rl.p0 as usize];
            for k in 0..b.blocks.len() {
                let t = term(b, k as u32);
                if self.cr.lv.pos[k] == NONE || t.op != O_RET || t.a == VNONE || (t.a & VFLAG) != 0 {
                    continue;
                }
                let ty = self.cr.vt(t.a);
                if !in_mem(ty) && is_v(ty) == pa.v {
                    self.cr.lv.rhint[self.cr.vx(t.a) as usize] = preg(pa);
                }
            }
        }
        // The registers each parameter of the signature arrives in, and the result pointer's.
        self.arrm.truncate(0);
        fill(&mut self.cr.lv.part_in, n, lv::REG_NONE);
        self.cr.lv.part_quiet = 0;
        for k in 0..sn {
            let loc = self.cr.self_lay.locs[k];
            let mut m: u64 = 0;
            if loc.kind == ab::L_REG || loc.kind == ab::L_REF_REG {
                for q in 0..loc.n as u32 {
                    m |= bit(preg(self.cr.self_lay.parts[(loc.p0 + q) as usize]));
                }
            }
            self.arrm.push(m);
            // The loads that take an aggregate's part registers (`parts_taken`, which the entry decides
            // the same way): each is in its part's register when it is made.
            let mark = self.taken.len();
            if (b.pool[b.sig as usize + 3 + k] & AGG) != 0 && loc.kind == ab::L_REG && place::parts_taken(
                b,
                &self.cr.lv,
                &self.cr.self_lay,
                self.cr.ptr,
                Gen::clobbers,
                (b.insts.len() + e0 + k) as u32,
                loc,
                &mut self.taken,
                &mut self.cr.uses,
            ) {
                for q in mark..self.taken.len() {
                    let i = self.taken[q] as u32;
                    let part = (self.taken[q] >> 32) as u32;
                    if (part & place::SPAN) == 0 {
                        self.cr.lv.part_in[i as usize] = preg(self.cr.self_lay.parts[(loc.p0 + part) as usize]);
                    }
                }
            }
            self.taken.truncate(mark);
        }
        if self.cr.self_lay.ret.kind == ab::L_SRET {
            self.arrm.push(bit(self.arg(0)));
        }
        // An intrinsic whose template writes its result over a vector argument in the register both arrive
        // in: the plan may give them one register (`Live::cover`), which `call` renames the template's to.
        // A call reads its arguments before it returns: its result may take the register of any.
        fill(&mut self.cr.lv.cover, ni, NONE);
        for i in 0..ni {
            let t = b.insts[i];
            if t.op == O_CALL && self.intrinsic(t.a).len() != 0 {
                self.cr.lv.cover[i] = self.call_over(t);
            } else if t.op == O_CALL || t.op == O_CALLIND {
                self.cr.lv.cover[i] = lv::COVER_ALL;
            }
        }
        let sets = lv::Sets {
            xc: self.xfix,
            xs: self.xhome & ~self.resv,
            xw: 0,
            vc: ast::pick(self.win, self.vfix, 0u64),
            vs: self.vscr,
            xa: 0,
            vu: ast::pick(self.z512, VUPPER, 0u64),
            // The callee-saved xmm registers no temporary takes (Microsoft x64's xmm14 and xmm15).
            first: self.vfix & ~self.valloc,
            // Each callee-saved register has a push or a store of its own.
            pair: 0,
        };
        self.cr.lv.assign(
            b,
            &self.want,
            lv::Caps {
                xc: self.xfix.count_ones() as u32,
                xs: xs,
                xj: most,
                vc: vc,
                vs: vs,
                // The upper registers hold only homes: the cap leaves `vd` of the others for operands.
                vj: (vc + vs).min((self.valloc | self.vfix).count_ones() as u32 - vd) + vu,
                vu: vu,
            },
            sets,
            &self.arrm,
            0,
        );
        // The callee-saved registers the plan holds.
        for s in 0..self.cr.lv.seg_r.len() {
            let r = self.cr.lv.seg_r[s];
            let m = bit(r) & (self.xfix | ast::pick(self.win, VSAVE_WIN, 0u64));
            self.csr |= m;
            // Shrink-wrapped, a callee-saved register holds a value in the framed blocks alone.
            assert(
                !self.shrink || m == 0 || self.cr.lv.seg_framed(s as u32),
                "x64gen: a callee-saved home in a block without the frame",
            );
        }
        for x in 0..ni {
            if self.lconst[x] && self.cr.lv.seg_val(x as u32) {
                self.cr.va.index_mut(x).home = H_NONE;
            }
        }
        self.late = late;
    }

    // `need` of instruction `i`, from `needs`' table.
    const fn need(self: &Self, i: u32) u32 {
        return self.xneed[i as usize];
    }

    // The operands instruction `i` reads in registers, onto `nuse`: its own, a folded operand's in its
    // place (VNONE where it was; the list stops growing at 64), then a terminator's edge arguments as the
    // plan reads them (`Live::arg`). The count of the operands (the arguments follow).
    fn op_uses(self: &mut Self, i: u32) usize {
        let b = self.cr.b();
        let t = b.insts[i as usize];
        lver::uses(b, t, &mut self.nuse);
        let mut k: usize = 0;
        // Each step takes one operand, a folded one's operands after the others.
        while k < self.nuse.len() {
            let v = self.nuse[k];
            if self.folded(v) && self.nuse.len() < 64 {
                lver::uses(b, b.insts[v as usize], &mut self.nuse2);
                self.nuse[k] = VNONE;
                for j in 0..self.nuse2.len() {
                    self.nuse.push(self.nuse2[j]);
                }
            }
            k += 1;
        }
        let n = self.nuse.len();
        if is_terminator(t.op) {
            b.succ_edges(t, &mut self.nedges);
            for e in 0..self.nedges.len() {
                for q in 0..b.edge_nargs(self.nedges[e]) {
                    self.nuse.push(self.cr.lv.arg(b, self.nedges[e], q));
                }
            }
        }
        return n;
    }

    // `xneed`: per instruction the integer registers it holds at once besides the homes (`need`): its
    // class's count (`need_class`), and for an instruction of a measured kind (`counted_op`,
    // `counted_vop`, a shift by a constant) the count itself: one register per general operand outside a
    // home and one for a general result, one more for a flag, a copy's count or a call's target
    // (`extra_reg`) and for a value in memory, at least NEED_MIN and at most the class's. The values of
    // its block alive across it in no home (asked for none, `want`; defined before it, read after it) add
    // theirs, so that a home takes no register such a value is in. An instruction folded into its reader
    // keeps none.
    fn needs(self: &mut Self) {
        let b = self.cr.b();
        let ni = b.insts.len();
        self.xneed.truncate(0);
        for i in 0..ni {
            self.xneed.push(self.need_class(i as u32) as u8);
        }
        fill(&mut self.nrem, ni, 0);
        fill(&mut self.nopen, ni, false);
        for p in 0..self.cr.lv.order.len() {
            let bk = b.blocks[self.cr.lv.order[p] as usize];
            // The reads the block emits of each of its values.
            for i in bk.start..bk.start + bk.len {
                if self.folded(i) {
                    continue;
                }
                let _ = self.op_uses(i);
                for q in 0..self.nuse.len() {
                    let v = self.nuse[q];
                    if (v & (VPARAM | VFLAG)) == 0 && v >= bk.start && v < bk.start + bk.len {
                        self.nrem[v as usize] += 1;
                    }
                }
            }
            let mut open: u32 = 0;
            for i in bk.start..bk.start + bk.len {
                // An instruction folded into its reader emits nothing: the reader counts its operands.
                if self.folded(i) {
                    self.xneed[i as usize] = 0;
                    continue;
                }
                let t = b.insts[i as usize];
                let nops = self.op_uses(i);
                let class = self.xneed[i as usize] as u32;
                // A shift by a constant takes no rcx: it is counted as the class of 4 is.
                let shift = t.op >= O_SHL && t.op <= O_ASHR && class == 5 && (t.b & (VPARAM | VFLAG)) == 0 && b.insts[t.b as usize].op == O_ICONST;
                if shift || counted_op(t.op, class) && (t.op != O_VOP || counted_vop(t)) {
                    let mut n = extra_reg(t.op) + (class == 8) as u32 + (t.ty != T_NONE && !is_v(t.ty) && !in_mem(t.ty)) as u32;
                    // The operands among the open values are counted once, as operands.
                    let mut mine: u32 = 0;
                    for q in 0..nops {
                        let v = self.nuse[q];
                        if v == VNONE {
                            continue;
                        }
                        let vt = self.cr.vt(v);
                        n += (!is_v(vt) && !in_mem(vt)) as u32;
                        if (v & (VPARAM | VFLAG)) == 0 && self.nopen[v as usize] {
                            let mut first = true;
                            for j in 0..q {
                                first = first && self.nuse[j] != v;
                            }
                            mine += first as u32;
                        }
                    }
                    self.xneed[i as usize] = (n + open - mine).max(NEED_MIN).min(class) as u8;
                }
                for q in 0..self.nuse.len() {
                    let v = self.nuse[q];
                    if (v & (VPARAM | VFLAG)) == 0 && v >= bk.start && v < bk.start + bk.len {
                        self.nrem[v as usize] -= 1;
                        if self.nrem[v as usize] == 0 && self.nopen[v as usize] {
                            self.nopen[v as usize] = false;
                            open -= 1;
                        }
                    }
                }
                if t.ty != T_NONE && !is_v(t.ty) && !in_mem(t.ty) && self.want[i as usize] == 0 && self.nrem[i as usize] != 0 && !self.remat_inst(
                    i,
                ) {
                    self.nopen[i as usize] = true;
                    open += 1;
                }
            }
        }
    }

    // The integer registers instruction `i` holds at once besides the homes: its operands outside a
    // home, its temporaries and its result (`end_inst` checks it). 8 for one that reads or writes a
    // vector or an i128 (a masked store reads 8), a vector operation, inline assembly and a system
    // operation, but an operation on vectors in xmm registers alone (`vreg`); 8 for an unsigned 64-bit
    // multiplication with overflow (rax and rdx, the values moved out of them, the operands, the flag and
    // the result); 7 for a division and a high multiplication (the same but the flag); 6 for an atomic
    // operation and a select on a folded comparison; 5 for a shift and another select; a branch on two
    // folded comparisons by `conj_need`; 4 for the others, which `needs` counts when it can.
    fn need_class(self: &mut Self, i: u32) u32 {
        let t = self.cr.b().insts[i as usize];
        if t.op == O_BR && self.folded(t.a) && (self.cr.b().insts[t.a as usize].op == O_AND || self.cr.b().insts[t.a as usize].op == O_OR) {
            return self.conj_need(t);
        }
        if !self.vreg[i as usize] {
            if in_mem(t.ty) || t.op == O_VOP || t.op == O_ASM || t.op == O_SYS {
                return 8;
            }
            lv::each_use(self.cr.b(), t, &mut self.cr.uses);
            for k in 0..self.cr.uses.len() {
                if in_mem(self.cr.vt(self.cr.uses[k])) {
                    return 8;
                }
            }
        }
        if t.op == O_MULO && t.aux != OV_SIGNED && type_bits(t.ty, self.cr.ptr) == 64 {
            return 8;
        }
        if t.op >= O_SDIV && t.op <= O_UREM {
            return 7;
        }
        // rdx:rax, the registers the values they held move to (`vacate`) and the two operands; a product with
        // its high half after it takes that half's `mul` (`twin_product`).
        if t.op == O_MULHU || t.op == O_MULHS || t.op == O_MUL && t.ty == T_I64 && self.twin_product(i, t, true) != NONE {
            return 6;
        }
        if t.op == O_ARMW || t.op == O_ACAS {
            return 6;
        }
        // A select on a comparison folded into it: the comparison's two operands, the sides, the result and
        // a constant's temporary.
        if t.op == O_SELECT && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.cr.lv.pfold[t.a as usize] {
            return 6;
        }
        if t.op >= O_SHL && t.op <= O_ASHR || t.op == O_SELECT || self.folds_both(t) {
            return 5;
        }
        // A branch on two comparisons (`lv::FOLD_BRCONJ`) holds their four operands and a constant.
        return ast::pick(
            t.op == O_BR && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && (self.cr.b().insts[t.a as usize].op == O_AND || self.cr.b().insts[t.a as usize].op == O_OR),
            6,
            4,
        );
    }

    // The xmm registers instruction `i` holds at once besides the homes (`end_inst` checks it): 6 for a
    // vector result, a vector operation and a float select (a high product's two operands, three
    // temporaries and result; a folded comparison's four operands, result and temporary); 4 for an FMA
    // and a `memcpy` (an overlapping copy of 64 bytes, in four registers; one of a constant size up to
    // MEM_INLINE, a register per 16 bytes: up to 8); 3 for the others (two operands and a separate
    // result).
    const fn vneed(self: &Self, i: u32) u32 {
        let t = self.cr.b().insts[i as usize];
        if is_vec(t.ty) || t.op == O_VOP || t.op == O_SELECT && is_v(t.ty) {
            return 6;
        }
        let mut n: u64 = 0;
        if t.op == O_MEMCPY && t.aux == MEM_OVERLAP && self.cr.const_of(t.c, &mut n) && n > 64 && n <= MEM_INLINE {
            return ((n + 15) / 16) as u32;
        }
        return ast::pick(t.op == O_FMA || t.op == O_MEMCPY, 4, 3);
    }

    // The integer registers branch `t` on two folded comparisons holds at once (`branch_conj`, which locks
    // the registers of the values it reads): each comparison operand and edge argument but a constant, and
    // one a comparison loads an operand into; 4 to 8.
    fn conj_need(self: &mut Self, t: Inst) u32 {
        let b = self.cr.b();
        let c = b.insts[t.a as usize];
        let ops: [Value; 4] = [
            b.insts[c.a as usize].a,
            b.insts[c.a as usize].b,
            b.insts[c.b as usize].a,
            b.insts[c.b as usize].b,
        ];
        lv::each_use(b, t, &mut self.cr.uses);
        let mut n: u32 = 1;
        let mut k: u64 = 0;
        for q in 0..self.cr.uses.len() {
            if self.cr.uses[q] != t.a && !self.cr.const_of(self.cr.uses[q], &mut k) {
                n += 1;
            }
        }
        for q in 0..4usize {
            if !self.cr.const_of(ops[q], &mut k) {
                n += 1;
            }
        }
        return n.max(4).min(8);
    }

    // Whether both operands of `t` fold into it: a rotation (`lv::FOLD_ROT`), which may take its amount in
    // cl as a shift does.
    const fn folds_both(self: &Self, t: Inst) bool {
        return (t.op == O_OR || t.op == O_XOR || t.op == O_ADD) && (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 && t.a != VNONE && t.b != VNONE && self.cr.lv.pfold[t.a as usize] && self.cr.lv.pfold[t.b as usize];
    }

    // `vmem`: per value, whether it is a vector some instruction defines or reads in memory: any but a
    // vector load, a lane-wise operation with an SSE form (its operands too; a product or high product of
    // 32-bit lanes, `mul_lanes32`, `mulh_lanes32`; an integer minimum or maximum, `ext_reg`; a float lane
    // operation, `float_reg`), a bitcast
    // between register vectors, a reduction in registers (`reduce_reg`), a store of it, and an edge argument
    // (a return reads its vector in memory).
    fn vec_homes(self: &mut Self) {
        let b = self.cr.b();
        let ni = b.insts.len();
        self.vmem.truncate(0);
        self.vmem.resize_default(self.cr.lv.end.len());
        fill(&mut self.vreg, ni, false);
        // Only a vector is read or defined in memory, or computed in a register.
        let scan = ast::pick(lv::has_vectors(b), ni, 0);
        for i in 0..scan {
            let t = b.insts[i];
            let mut un = false;
            let arith = t.op >= O_ADD && t.op <= O_NOT || t.op >= O_FADD && t.op <= O_FNEG || t.op == O_FSQRT || t.op == O_MULHS || t.op == O_MULHU;
            let reg_op = is_vec(t.ty) && arith && sse_of_op(t.op, lane_type(t.ty), &mut un) != NONE || (t.op == O_SPLAT || t.op == O_VSEL || t.op == O_WCONST) && self.in_reg(
                t.ty,
            ) || self.conv_reg(t) || self.shift_reg(t) || self.cr.lv.vshimm(self.cr.b(), t) != NONE || (t.op == O_VEXTRACT || t.op == O_VINSERT) && self.lane_reg(
                t,
            ) || (t.op == O_VZIPLO || t.op == O_VZIPHI) && type_bytes(t.ty, 8) <= 32 && self.in_reg(t.ty) || t.op == O_VUNZIP && type_bytes(
                t.ty,
                8,
            ) >= 16 && self.in_reg(t.ty) || t.op == O_VCMP && self.in_reg(self.cr.vt(t.a)) && (is_float(
                lane_type(self.cr.vt(t.a)),
            ) || type_bytes(lane_type(t.ty), 8) < 8 || self.avx) || self.avx && is_vec(t.ty) && type_bytes(t.ty, 8) == 32 && arith && avx_of_op(
                t.op,
                lane_type(t.ty),
            ) != NONE || self.z512 && is_vec(t.ty) && type_bytes(t.ty, 8) == 64 && arith && evex_of_op(
                t.op,
                lane_type(t.ty),
            ) != NONE || t.op == O_BITCAST && self.in_reg(t.ty) && self.in_reg(self.cr.vt(t.a)) || self.reduce_reg(t) || self.ext_reg(
                t,
            ) || t.op == O_VOP && (self.cr.lv.pfold[i] || self.idiom_reg(t) || self.float_reg(t) || self.vop_reg(t)) || self.sumw_reg(
                t,
            ) || self.dot_reg(t) || self.mulw_reg(t) || t.op == O_MUL && is_vec(t.ty) && type_bytes(lane_type(t.ty), 8) == 4 && type_bytes(
                t.ty,
                8,
            ) == 16 && in_vreg(t.ty) || (t.op == O_MULHS || t.op == O_MULHU) && is_vec(t.ty) && type_bytes(
                lane_type(t.ty),
                8,
            ) == 4 && self.in_reg(t.ty);
            // An intrinsic's template reads its arguments and writes its result in xmm registers when the call
            // passes them whole there (`call` renames them in place).
            let intr = t.op == O_CALL && self.intrinsic(t.a).len() != 0;
            if intr {
                self.call_layout(t);
            }
            let ret_reg = intr && self.cr.lay.whole_vreg(self.cr.lay.ret, t.ty);
            if is_vec(t.ty) && !reg_op && t.op != O_LOAD && !ret_reg {
                self.vmem[i] = true;
            }
            self.vreg[i] = reg_op && is_vec(t.ty) || self.reduce_reg(t) || t.op == O_VOP && self.cr.lv.pfold[i] || self.vop_reg(
                t,
            );
            // A return reads in memory a vector it neither returns in one register nor stores whole.
            let rl = self.cr.self_lay.ret;
            if t.op == O_RET && t.a != VNONE && is_vec(self.cr.vt(t.a)) && !self.cr.self_lay.whole_vreg(
                rl,
                self.cr.vt(t.a),
            ) && !(rl.kind == ab::L_SRET && self.in_reg(self.cr.vt(t.a))) {
                self.vmem[self.cr.vx(t.a) as usize] = true;
            }
            if reg_op || is_terminator(t.op) || lv::lane0_op(b, &self.cr.lv.pfold, t) {
                continue;
            }
            // A call takes a vector argument it passes whole in a register from that register, an intrinsic's
            // template too.
            let call = t.op == O_CALL || t.op == O_CALLIND;
            if call && !intr {
                self.call_layout(t);
            }
            lv::each_use(b, t, &mut self.cr.uses);
            let mut whole = true;
            for k in 0..self.cr.uses.len() {
                let u = self.cr.uses[k];
                if t.op == O_STORE && u == t.b || call && self.cr.whole_arg(t, u) {
                    continue;
                }
                let x = self.cr.vx(u);
                if x != NONE && is_vec(self.cr.xty(x)) {
                    self.vmem[x as usize] = true;
                    whole = false;
                }
            }
            // An intrinsic whose template reads and writes vector registers alone (`calls`), its vectors
            // whole in them: no general register computes it (`need`).
            if intr && whole && (ret_reg || !in_mem(t.ty)) && !self.calls(t) {
                self.vreg[i] = true;
            }
        }
        // A vector load into a register, a store of a vector from one, and a jump or branch that passes vectors
        // in registers alone (`vmem` is final now).
        for i in 0..ni {
            let t = b.insts[i];
            let mut reg = t.op == O_LOAD && is_vec(t.ty) && self.in_reg(t.ty) && !self.vmem[i] || t.op == O_STORE && is_vec(
                self.cr.vt(t.b),
            ) && self.in_reg(self.cr.vt(t.b)) && !self.vmem[self.cr.vx(t.b) as usize];
            if t.op == O_JMP || t.op == O_BR {
                lv::each_use(b, t, &mut self.cr.uses);
                reg = true;
                for k in 0..self.cr.uses.len() {
                    let vt = self.cr.vt(self.cr.uses[k]);
                    reg = reg && (!in_mem(vt) || is_vec(vt) && self.in_reg(vt) && !self.vmem[self.cr.vx(self.cr.uses[k]) as usize]);
                }
            }
            if reg {
                self.vreg[i] = true;
            }
        }
    }

    // Whether a call that returns (`clobbers`) runs while value index `x` (an instruction's or a
    // parameter's) lives: after its definition and before its last use in its own block, or in a block
    // of its range after its own.
    const fn crosses_call(self: &Self, x: u32, v: bool) bool {
        let pre = if v {
            &self.vpre
        } else {
            &self.cpre
        };
        let pos = if v {
            &self.vpos
        } else {
            &self.cpos
        };
        let b = self.cr.b();
        let ni = b.insts.len() as u32;
        let d = self.cr.lv.def_blk[x as usize];
        let dp = self.cr.lv.pos[d as usize];
        let e = self.cr.lv.end[x as usize];
        let bk = b.blocks[d as usize];
        let from = if x < ni {
            x + 1
        } else {
            bk.start
        };
        if e <= dp {
            return pre[self.cr.lv.last[x as usize] as usize] > pre[from as usize];
        }
        // In its last block, up to its last use when its range ends there (`last_read`).
        let l = self.cr.lv.last_read(b, x);
        let tail = if l != NONE {
            pre[l as usize] > pre[b.blocks[self.cr.lv.order[e as usize] as usize].start as usize]
        } else {
            pos[e as usize + 1] > pos[e as usize]
        };
        return pre[(bk.start + bk.len) as usize] > pre[from as usize] || pos[e as usize] > pos[dp as usize + 1] || tail;
    }

    // The code section of a `@cold` function (`Sym.cold`): apart from the other functions', which the
    // linker lays out together (COFF: after `.text`, grouped by the name past `$`).
    const fn cold_text(self: &Self) str<'static> {
        return if self.win {
            ".text$u"
        } else {
            ".text.unlikely"
        };
    }

    // Whether instruction `i` is in a rare block (`Live::rare`): when it calls, the scratch homes that live past
    // it are saved around it (`save_scratch`), so it counts as no call for the homes.
    const fn rare(self: &Self, i: u32) bool {
        return self.cr.lv.rare[self.cr.lv.def_blk[i as usize] as usize];
    }

    // Before instruction `i` of a rare block that calls and returns: each scratch home whose value lives
    // past it into a slot of its own (`csave`). Not a value its range alone keeps (`Live::dead_past`).
    // Before another call that writes the caller-saved homes (`cpre`): the homes the plan holds across
    // calls (`Live::seg_past`) whose values live past it. The count saved. Microsoft x64: also the upper
    // bytes of a vector register the ABI saves, around a rare block's call.
    fn save_scratch(self: &mut Self, i: u32) usize {
        let all = self.rarec[i as usize];
        if !all && (self.cpre[i as usize + 1] == self.cpre[i as usize] || self.cr.lv.seg_past.len() == 0) {
            return 0;
        }
        // A vector register the ABI saves keeps only its low 16 bytes (Microsoft x64's xmm6..xmm15): a wider
        // value in one is saved too around a rare block's call that writes the vector registers (`vclob`;
        // no other call runs while such a value lives: `crosses_call`).
        let wide = ast::pick(all && self.vclob(self.cr.b().insts[i as usize]), self.vsave(), 0u64);
        let mut m = self.cr.held & self.cr.fixed_busy & ~self.xfix & (~self.vsave() | wide);
        // Each step clears one register's bit: at most 48 steps.
        while m != 0 {
            let r = m.trailing_zeros() as u8;
            m &= m - 1;
            let x = self.cr.owner[r as usize];
            let lives = if all {
                self.cr.live_on(x) && !self.cr.lv.dead_past(self.cr.b(), x, i)
            } else {
                self.cr.lv.seg_past[x as usize] && self.cr.seg_lives_past(x, i)
            };
            if !lives || (wide & bit(r)) != 0 && type_bytes(self.cr.xty(x), self.cr.ptr) <= 16 {
                continue;
            }
            let n = self.scratch_bytes(r, x);
            let off = self.cr.slot_alloc(n, 16) as i64;
            self.scratch_reg(r, off, n, true);
            self.csave.push((r, off, x));
        }
        return self.csave.len();
    }

    // The bytes a save of scratch home `r` holding value `x` takes: a vector register's whole value (a 256-
    // or 512-bit one too), at least 16.
    const fn scratch_bytes(self: &Self, r: u8, x: u32) u32 {
        return if r >= V0 {
            type_bytes(self.cr.xty(x), self.cr.ptr).max(16)
        } else {
            16
        };
    }

    // Save (`store`) or restore scratch home `r` at slot `off`: `n` bytes of a vector register.
    fn scratch_reg(self: &mut Self, r: u8, off: i64, n: u32, store: bool) {
        if r < V0 {
            self.save_reg(r, off, store);
        } else if store {
            self.c.vstore(n, r - V0, x::at(x::RSP, off as i32));
        } else {
            self.c.vload(n, r - V0, x::at(x::RSP, off as i32));
        }
    }

    // After the instruction `save_scratch` saved `n` registers around: those registers back, but one that
    // no longer holds its value (the value's segment ended at the instruction, whose result may hold the
    // register now, or the result is there while the parameter keeps the register's ownership: `jump_reg`).
    fn restore_scratch(self: &mut Self, n: usize) {
        for k in 0..n {
            let (r, off, x) = self.csave[k];
            let w = self.scratch_bytes(r, x);
            if self.cr.owner[r as usize] == x && self.cr.va[self.cur as usize].reg != r {
                self.scratch_reg(r, off, w, false);
            }
            self.cr.free_slots.push(w as u64 << 32 | (off as u32) as u64);
        }
        self.csave.truncate(0);
    }

    // Whether instruction `i`, a rare block's call right after one whose saved registers are not back yet,
    // keeps them saved: it reads none of their values, and every scratch home `save_scratch` would save
    // around it is among them with its value. The restore then waits for `i`'s end.
    fn keeps_saved(self: &mut Self, i: u32) bool {
        if !self.rarec[i as usize] {
            return false;
        }
        let us = self.cr.lv.uses_of(i);
        for q in 0..us.len() {
            let x = self.cr.vx(us[q]);
            for k in 0..self.csave.len() {
                if self.csave[k].2 == x {
                    return false;
                }
            }
        }
        let wide = ast::pick(self.vclob(self.cr.b().insts[i as usize]), self.vsave(), 0u64);
        let mut m = self.cr.held & self.cr.fixed_busy & ~self.xfix & (~self.vsave() | wide);
        // Each step clears one register's bit: at most 48 steps.
        while m != 0 {
            let r = m.trailing_zeros() as u8;
            m &= m - 1;
            let x = self.cr.owner[r as usize];
            let lives = self.cr.live_on(x) && !self.cr.lv.dead_past(self.cr.b(), x, i);
            if !lives || (wide & bit(r)) != 0 && type_bytes(self.cr.xty(x), self.cr.ptr) <= 16 {
                continue;
            }
            let mut found = false;
            for k in 0..self.csave.len() {
                found = found || self.csave[k].0 == r && self.csave[k].2 == x;
            }
            if !found {
                return false;
            }
        }
        return true;
    }

    // `cpre` and `cpos`: the calls that return to a use (`clobbers`, not `dead_end`)
    // before each instruction index, and the blocks holding one before each layout position; `vpre` and
    // `vpos` the same for the ones that write the vector homes (`vclob`).
    fn call_tables(self: &mut Self) {
        let b = self.cr.b();
        let ni = b.insts.len();
        fill(&mut self.cpre, ni + 1, 0);
        fill(&mut self.vpre, ni + 1, 0);
        self.rarec.truncate(0);
        self.rarec.resize_default(ni);
        fill(&mut self.cret, ni, false);
        // The thunks keep the low 16 bytes of the vector registers: none in a body with wider vectors.
        let (pre, can) = if self.avx || self.z512 {
            (NONE, NONE)
        } else {
            self.tks
        };
        place::tick_calls(b, &self.cr.lv, pre, can, &mut self.tick);
        for i in 0..ni {
            let t = b.insts[i];
            // A tick call a thunk takes writes no home (`tick_call`).
            if self.tick[i] != 0 {
                continue;
            }
            // A sibling call does not come back: the body around it may be a leaf. A block out of the layout
            // (the run-time copies' dispatch, which `dispatch` emits) has no code here.
            let d = self.cr.lv.def_blk[i];
            let c = self.cr.lv.pos[d as usize] != NONE && self.calls(t) && !lv::dead_end(
                unsafe &*self.pkg,
                b,
                &self.cr.lv,
                i,
                &mut self.cr.uses,
            ) && !(t.op == O_CALL && self.sib_shape(i as u32, t)) && !self.cr.mem_tail(i as u32, t);
            self.cret[i] = c;
            if c && self.rare(i as u32) {
                self.rarec[i] = true;
            } else if c {
                self.cpre[i + 1] = 1;
                self.vpre[i + 1] = self.vclob(t) as u32;
            }
        }
        let nq = self.cr.lv.order.len();
        fill(&mut self.cpos, nq + 1, 0);
        fill(&mut self.vpos, nq + 1, 0);
        for q in 0..nq {
            let bk = b.blocks[self.cr.lv.order[q] as usize];
            let mut c: u32 = 0;
            let mut v: u32 = 0;
            for i in bk.start..bk.start + bk.len {
                c |= self.cpre[i as usize + 1];
                v |= self.vpre[i as usize + 1];
            }
            self.cpos[q + 1] = self.cpos[q] + c;
            self.vpos[q + 1] = self.vpos[q] + v;
        }
        for i in 0..ni {
            self.cpre[i + 1] += self.cpre[i];
            self.vpre[i + 1] += self.vpre[i];
        }
    }

    // Whether portable vector operation `t` is computed in registers and takes none for itself (`calls`,
    // `homes_free`, `vec_homes`): a lane test into a bitmask and a choice by one, of vectors in xmm registers
    // (`mask_reg`, `choose_reg`); a comparison into a bitmask of 32-byte vectors (AVX2: `ymm_mask`); a half
    // of a 32-byte vector and two halves joined (`half_reg`); an access through a pointer under a constant
    // mask of the first lanes (`front_reg`); an unchecked gather of every lane (`gather_reg`).
    const fn vop_reg(self: &Self, t: Inst) bool {
        let code = (t.aux & VOP_CODE) as u32;
        if t.op != O_VOP || code < core::OP_SIMD || code >= core::OP_CMP_LANES {
            return false;
        }
        let c = (code - core::OP_SIMD) as u8;
        let rule = core::simd_op(c).rule;
        if rule == core::SR_HALF || rule == core::SR_CONCAT {
            // Between a 32-byte vector and its 16-byte halves.
            let wt = ast::pick(rule == core::SR_HALF, self.cr.vt(self.cr.b().pool[t.a as usize]), t.ty);
            return self.avx && is_vec(wt) && type_bytes(wt, 8) == 32;
        }
        if rule != core::SR_MASK && rule != core::SR_CHOOSE {
            return self.front_reg(t) != 0 || self.gather_reg(t);
        }
        let vt = self.cr.vt(self.cr.b().pool[(t.a + (rule == core::SR_CHOOSE) as u32) as usize]);
        if !is_vec(vt) || lanes(vt) < 2 {
            return false;
        }
        let lt = lane_type(vt);
        let fl = is_float(lt);
        let cmp = c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE;
        if in_vreg(vt) {
            return rule == core::SR_CHOOSE || cmp && (fl || type_bytes(lt, 8) < 8) || fl && (c == core::SIMD_IS_NAN || c == core::SIMD_IS_INF || c == core::SIMD_IS_FINITE || c == core::SIMD_IS_SIGN_NEG);
        }
        return rule == core::SR_MASK && cmp && self.avx && type_bytes(vt, 8) == 32;
    }

    // The bytes of the first lanes that access `t` through a pointer under a constant mask reads or writes
    // (`SIMD_LOAD_MASKED_PTR`, `SIMD_STORE_MASKED_PTR` of a vector of 16 or 32 bytes in a register; 4 bytes
    // or a multiple, not every lane), which `front_load` and `front_store` compute in registers; 0: none.
    const fn front_reg(self: &Self, t: Inst) u32 {
        let code = (t.aux & VOP_CODE) as u32;
        let ld = code == core::OP_SIMD + core::SIMD_LOAD_MASKED_PTR as u32;
        if t.op != O_VOP || !ld && code != core::OP_SIMD + core::SIMD_STORE_MASKED_PTR as u32 || t.b != 3 {
            return 0;
        }
        let b = self.cr.b();
        let vt = self.cr.vt(b.pool[(t.a + 2) as usize]);
        let mut km: u64 = 0;
        if !is_vec(vt) || !self.in_reg(vt) || type_bytes(vt, 8) != 16 && type_bytes(vt, 8) != 32 || !lv::const_of(
            b,
            b.pool[(t.a + 1) as usize],
            &mut km,
        ) {
            return 0;
        }
        let n = lanes(vt);
        let k = trunc_bits(km, n);
        let lead = (~k).trailing_zeros() as u32;
        let pb = lead * type_bytes(lane_type(vt), 8);
        return ast::pick(lead != 0 && lead < n && k >> lead as u64 == 0 && pb % 4 == 0, pb, 0u32);
    }

    // Whether `t` is an unchecked gather of every lane (a constant mask) that one VGATHER computes (AVX2,
    // in no AVX-512 body): a vector of 16 or 32 bytes of 4- or 8-byte lanes, the indexes of the lanes'
    // width. The optimizer loads a gather's lanes one by one (`lir::opt` `gather_lanes`), so this serves
    // a body it did not run on.
    const fn gather_reg(self: &Self, t: Inst) bool {
        let code = (t.aux & VOP_CODE) as u32;
        if t.op != O_VOP || code != core::OP_SIMD + core::SIMD_GATHER_UNCHECKED as u32 || t.b != 4 || !self.avx || self.z512 || !is_vec(
            t.ty,
        ) {
            return false;
        }
        let b = self.cr.b();
        let it = self.cr.vt(b.pool[(t.a + 1) as usize]);
        let eb = type_bytes(lane_type(t.ty), 8);
        let nb = type_bytes(t.ty, 8);
        let n = lanes(t.ty);
        let mut km: u64 = 0;
        return (nb == 16 || nb == 32) && (eb == 4 || eb == 8) && is_vec(it) && lanes(it) == n && type_bytes(it, 8) == nb && lv::const_of(
            b,
            b.pool[(t.a + 2) as usize],
            &mut km,
        ) && trunc_bits(km, n) == trunc_bits(~0u64, n);
    }

    // Whether call `t` (`calls`) writes the vector homes: not an intrinsic, whose template writes xmm0 to
    // xmm3 and its arguments' registers, and not a portable vector operation the body computes lane by
    // lane, which writes the vector scratch registers and temporaries alone, but one that calls a C
    // function (`vec_call2`: `fmod`, `fma`).
    const fn vclob(self: &Self, t: Inst) bool {
        if t.op == O_VOP {
            let code = (t.aux & VOP_CODE) as u32;
            return code == core::OP_REM || code == core::OP_SIMD + core::SIMD_FMA as u32;
        }
        return !(t.op == O_CALL && self.intrinsic(t.a).len() != 0);
    }

    // `clobbers` of `t` but a vector operation the body computes in registers (`ext_reg`, `idiom_reg`,
    // `float_reg`, `vop_reg`) and an intrinsic that writes vector registers alone (`intrin_clob`), and a
    // thread-local address that calls `__tls_get_addr` (`tls_call`).
    fn calls(self: &Self, t: Inst) bool {
        let vec_intrin = t.op == O_CALL && self.intrinsic(t.a).len() != 0 && (self.intrin_clob(t, self.intrinsic(t.a)) & 0xFFFF) == 0;
        return Gen::clobbers(self.cr.b(), t) && !self.ext_reg(t) && !self.idiom_reg(t) && !self.float_reg(t) && !self.vop_reg(
            t,
        ) && !vec_intrin || self.tls_call(t);
    }

    const fn clobbers(b: &Body, t: Inst) bool {
        let op = t.op;
        if op == O_CALL || op == O_CALLIND || op == O_ASM || op == O_VOP && !lv::reduces(t) || (op == O_MEMCPY || op == O_MEMSET) && !inline_mem(
            b,
            t,
        ) {
            return true;
        }
        if op >= O_SDIV && op <= O_UREM {
            return t.ty == T_I128;
        }
        if op >= O_FPTOSI && op <= O_UITOFP {
            return t.ty == T_I128 || b.type_of(t.a) == T_I128;
        }
        return false;
    }

    // Select `i` (`t`) of scalar floats on a folded float comparison (`lv::FOLD_FSEL`): `mins`/`maxs` when it
    // picks the lesser or greater of the compared values by `<` or `>` (their unordered and equal cases
    // give the second operand, as the select does); else the comparison's mask (`cmps`: equal, less, less
    // or equal, unordered, not equal; greater ones swapped), the true side under it and the false side
    // under its complement. The result takes the register of the operand it starts from when that dies
    // here (`def_over`).
    fn fsel(self: &mut Self, i: u32, t: Inst) {
        let c = self.cr.b().insts[t.a as usize];
        let pf: u32 = ast::pick(t.ty == T_F64, 0xF2, 0xF3);
        // olt(x, 0) ? -x : x = max(-x, x): maxs gives its second operand for equal zeros and for a NaN, as
        // the select gives x (LLVM's lowering of a float absolute value that keeps -0).
        let k = c.b;
        let zero = (k & (VPARAM | VFLAG)) == 0 && self.cr.b().insts[k as usize].op == O_FCONST && self.cr.b().insts[k as usize].a == 0 && (self.cr.b().insts[k as usize].b & 0x7FFFFFFF) == 0;
        let nb = t.b;
        if c.aux == C_OLT && zero && t.c == c.a && (nb & (VPARAM | VFLAG)) == 0 && self.cr.b().insts[nb as usize].op == O_FNEG && self.cr.b().insts[nb as usize].a == c.a {
            let rn = self.reg(nb);
            let ra = self.reg(c.a);
            let rd = self.def_over(i, nb, rn);
            let m = if rd == ra {
                self.tmp(true)
            } else {
                rd
            };
            if m != rn {
                self.c.vmov(m - V0, rn - V0);
            }
            self.c.sse_rr(pf, 0x0F5F, m - V0, ra - V0);
            if m != rd {
                self.c.vmov(rd - V0, m - V0);
            }
            return;
        }
        let ra = self.reg(c.a);
        let rb = self.reg(c.b);
        let ext = c.aux == C_OLT || c.aux == C_OGT;
        if ext && (t.b == c.a && t.c == c.b || t.b == c.b && t.c == c.a) {
            // olt(a, b) ? a : b = min(a, b), ? b : a = max(b, a); ogt the other way.
            let first = t.b == c.a;
            let (x, y) = if first {
                (ra, rb)
            } else {
                (rb, ra)
            };
            let op: u32 = ast::pick(c.aux == C_OLT == first, 0x0F5D, 0x0F5F);
            let rd = self.def_over(i, t.b, x);
            let m = if rd == y {
                self.tmp(true)
            } else {
                rd
            };
            if m != x {
                self.c.vmov(m - V0, x - V0);
            }
            self.c.sse_rr(pf, op, m - V0, y - V0);
            if m != rd {
                self.c.vmov(rd - V0, m - V0);
            }
            return;
        }
        let (p, q, imm) = if c.aux == C_OGT {
            (rb, ra, 1u32)
        } else if c.aux == C_OGE {
            (rb, ra, 2u32)
        } else if c.aux == C_OEQ {
            (ra, rb, 0u32)
        } else if c.aux == C_OLT {
            (ra, rb, 1u32)
        } else if c.aux == C_OLE {
            (ra, rb, 2u32)
        } else if c.aux == C_UNO {
            (ra, rb, 3u32)
        } else {
            (ra, rb, 4u32)
        };
        // A side of +0.0 is the mask's other half alone: `andnps` (the true side) or `andps` (the false side).
        let zt = self.pos_zero(t.b);
        if zt != self.pos_zero(t.c) {
            let ro = self.reg(ast::pick(zt, t.c, t.b));
            let rd = self.def_over(i, ast::pick(p == ra, c.a, c.b), p);
            let m = if rd == q || rd == ro {
                self.tmp(true)
            } else {
                rd
            };
            if m != p {
                self.c.vmov(m - V0, p - V0);
            }
            self.c.sse_rr(pf, 0x0FC2, m - V0, q - V0);
            self.c.byte(imm);
            self.c.sse_rr(0, ast::pick(zt, 0x0F55u32, 0x0F54), m - V0, ro - V0);
            if m != rd {
                self.c.vmov(rd - V0, m - V0);
            }
            return;
        }
        let rt = self.reg(t.b);
        let rf = self.reg(t.c);
        let rd = self.def_over(i, ast::pick(p == ra, c.a, c.b), p);
        let m = if rd == q || rd == rt || rd == rf {
            self.tmp(true)
        } else {
            rd
        };
        let s = self.tmp(true);
        if m != p {
            self.c.vmov(m - V0, p - V0);
        }
        self.c.sse_rr(pf, 0x0FC2, m - V0, q - V0);
        self.c.byte(imm);
        self.c.vmov(s - V0, m - V0);
        self.c.sse_rr(0, 0x0F54, s - V0, rt - V0);
        self.c.sse_rr(0, 0x0F55, m - V0, rf - V0);
        self.c.sse_rr(0, 0x0F56, m - V0, s - V0);
        if m != rd {
            self.c.vmov(rd - V0, m - V0);
        }
    }

    // Whether value `v` is the float constant +0.0 (every bit clear).
    const fn pos_zero(self: &Self, v: Value) bool {
        if (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let k = self.cr.b().insts[v as usize];
        return k.op == O_FCONST && k.a == 0 && k.b == 0;
    }

    // Select `i` (`t`) of a value and that value plus 1 on an integer comparison, the side folded
    // (`lv::FOLD_CARRY`): an unsigned order comparison of 32 or 64 bits as `p <u q` sets CF, then the
    // value plus CF (`adc`), or plus 1 less CF (`sbb -1`) when the side is taken on `!(p <u q)`; another
    // sets the side's condition into a zeroed register the value adds (clang's `setcc`, `add`).
    fn carry_select(self: &mut Self, i: u32, t: Inst) {
        let b = self.cr.b();
        let inc_b = (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.cr.lv.pfold[t.b as usize];
        let other = ast::pick(inc_b, t.c, t.b);
        let c = b.insts[t.a as usize];
        let dz = type_bits(t.ty, self.cr.ptr) / 8;
        let cb = type_bits(b.type_of(c.a), self.cr.ptr);
        // `p == 0` is `p <u 1` (CF after `cmp p, 1`), `p != 0` its inverse (`p` in a register: not folded into
        // the comparison).
        let mut kz: u64 = 0;
        let zb = self.cr.const_of(c.b, &mut kz) && kz == 0;
        let za = !zb && self.cr.const_of(c.a, &mut kz) && kz == 0;
        let p0 = ast::pick(zb, c.a, c.b);
        let folded = (p0 & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[p0 as usize];
        if (c.aux == C_EQ || c.aux == C_NE) && (zb || za) && (cb == 32 || cb == 64) && !self.cr.const_of(p0, &mut kz) && !folded {
            let rp = self.reg(p0);
            let ro = self.reg(other);
            let rd = self.def_over(i, other, ro);
            self.c.alu_ri(x::CMP, cb / 8, rp, 1);
            if rd != ro {
                self.c.mov_rr(dz, rd, ro);
            }
            if c.aux == C_EQ == inc_b {
                self.c.alu_ri(x::ADC, dz, rd, 0);
            } else {
                self.c.alu_ri(x::SBB, dz, rd, -1);
            }
            self.cr.va.index_mut(i as usize).clean = dz == 4;
            return;
        }
        if c.aux != C_ULT && c.aux != C_UGT && c.aux != C_ULE && c.aux != C_UGE || cb != 32 && cb != 64 {
            let ro = self.reg(other);
            let rz = self.tmp(false);
            self.c.alu_rr(x::XOR, 4, rz, rz);
            let cc = self.compare(c, NONE);
            self.c.setcc(
                if inc_b {
                    cc
                } else {
                    x::invert(cc)
                },
                rz,
            );
            let rd = self.def_over(i, other, ro);
            if rd != ro {
                self.c.mov_rr(dz, rd, ro);
            }
            self.c.alu_rr(x::ADD, dz, rd, rz);
            self.cr.va.index_mut(i as usize).clean = dz == 4;
            return;
        }
        // ult(a, b): a < b; ugt(a, b): b < a; uge(a, b): !(a < b); ule(a, b): !(b < a).
        let swap = c.aux == C_UGT || c.aux == C_ULE;
        let lt = (c.aux == C_ULT || c.aux == C_UGT) == inc_b;
        let (p, q) = if swap {
            (c.b, c.a)
        } else {
            (c.a, c.b)
        };
        let sz = type_bits(b.type_of(p), self.cr.ptr) / 8;
        let mut k: i32 = 0;
        let imm = self.imm32_of(q, sz * 8, &mut k);
        let rq = if imm {
            NOREG
        } else {
            self.reg(q)
        };
        let mut kp: i32 = 0;
        let rp = if self.imm32_of(p, sz * 8, &mut kp) {
            self.c.mov_ri(S0, (kp as i64) as u64);
            S0
        } else {
            self.reg(p)
        };
        let ro = self.reg(other);
        let rd = self.def(i);
        if imm {
            self.c.alu_ri(x::CMP, sz, rp, k);
        } else {
            self.c.alu_rr(x::CMP, sz, rp, rq);
        }
        if rd != ro {
            self.c.mov_rr(dz, rd, ro);
        }
        if lt {
            self.c.alu_ri(x::ADC, dz, rd, 0);
        } else {
            self.c.alu_ri(x::SBB, dz, rd, -1);
        }
        self.cr.va.index_mut(i as usize).clean = dz == 4;
    }

    // Which of rax, rcx and rdx body `b` lets be homes (`xhome`): those no instruction takes for itself. A
    // scalar division, product's high half or 64-bit unsigned product with overflow takes rax and rdx, a
    // scalar shift by a register rcx; a signed or narrow overflow check, an atomic, a system operation, inline assembly, a call that comes back (`cret`: not
    // a sibling call or one before a trap), a thread-local address, a 128-bit value, a lane-wise operation
    // but one in xmm registers (`reduce_reg`, `ext_reg`, `idiom_reg`, `float_reg`, `vop_reg`, `FOLD_ANY`), a vector shift by no immediate
    // (`Live::vshimm`) take all three, as does an aggregate or second register return.
    const fn homes_free(self: &Self, b: &Body) u64 {
        let all = bit(x::RAX) | bit(x::RCX) | bit(x::RDX);
        let rl = self.cr.self_lay.ret;
        if (b.pool[b.sig as usize + 2] & AGG) != 0 || rl.kind == ab::L_SRET || rl.kind == ab::L_REG && rl.n > 1 {
            return 0;
        }
        // The entry's parameters: the other blocks' take what instructions define.
        let e = b.blocks[0];
        for q in e.param_start..e.param_start + e.param_len as u32 {
            if b.params[q as usize] == T_I128 || is_vec(b.params[q as usize]) {
                return 0;
            }
        }
        let mut free = all;
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            let op = t.op;
            let mut k: u64 = 0;
            let shift = op == O_SHL || op == O_LSHR || op == O_ASHR;
            if t.ty == T_I128 || (op == O_CALL || op == O_CALLIND) && self.cret[i] || op == O_ASM || op == O_SYS || op == O_VOP && !self.reduce_reg(
                t,
            ) && !self.ext_reg(t) && !self.idiom_reg(t) && !self.float_reg(t) && !self.vop_reg(t) && !self.cr.lv.pfold[i] || op == O_VASTART || op == O_VAARG || op == O_MEMCPY || op == O_MEMSET || is_vec(
                t.ty,
            ) && (op == O_MULHU || op == O_MULHS || op >= O_SDIV && op <= O_UREM) || op >= O_ADDO && op <= O_MULO && (t.aux == OV_SIGNED || type_bits(
                t.ty,
                8,
            ) < 32) || op >= O_ALOAD && op <= O_FENCE || self.tls_call(t) || shift && is_vec(t.ty) && self.cr.lv.vshimm(
                b,
                t,
            ) == NONE {
                return 0;
            }
            if op == O_MULHU && type_bits(t.ty, 8) == 64 && self.cpu.bmi2 && self.twin_product(i as u32, t, false) == NONE {
                // MULX (`mulx_high`), but for the high half of an earlier product's `mul` (below).
                free &= ~bit(x::RDX);
            } else if op == O_MUL && t.ty == T_I64 && !self.cr.lv.pfold[i] && self.twin_product(i as u32, t, true) != NONE {
                // A product whose high half comes later: one `mul` gives both (`int_op`).
                free &= ~(bit(x::RAX) | bit(x::RDX));
            } else if op == O_MULHU || op == O_MULHS || op >= O_SDIV && op <= O_UREM || op == O_MULO && type_bits(
                t.ty,
                8,
            ) == 64 {
                free &= ~(bit(x::RAX) | bit(x::RDX));
            } else if shift && !is_vec(t.ty) && !self.cr.const_of(t.b, &mut k) && (!self.cpu.bmi2 || self.cr.lv.pfold[i] || t.ty == T_I128) {
                // BMI2's shifts take the count anywhere (a folded shift's rotation still takes cl).
                free &= ~bit(x::RCX);
            }
        }
        return free;
    }

    // Whether callee-saved register `r` holds no loop value and the current instruction does not use it.
    const fn fixed_free(self: &Self, r: u8) bool {
        return (self.xfix & ~self.cr.fixed_busy & ~self.cr.lock & ~self.cr.tmps & bit(r)) != 0;
    }

    // Value `v` in a register of its file, locked for the current instruction.
    fn reg(self: &mut Self, v: Value) u8 {
        // Lane 0 of a vector its user reads in the vector's register (`lv::FOLD_LANE0`), a spilled one
        // loaded into a vector temporary.
        if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && self.cr.lv.pfold[v as usize] {
            let w = lv::lane0_of(self.cr.b(), v);
            if w != VNONE {
                let s = if self.cr.va[self.cr.vx(w) as usize].reg != NOREG {
                    NOREG
                } else {
                    self.tmp(true)
                };
                return self.vec_use(w, s);
            }
        }
        let x = self.cr.vx(v);
        let va = self.cr.va[x as usize];
        if va.reg != NOREG {
            self.cr.lock |= bit(va.reg);
            return va.reg;
        }
        // The register holds the whole value `v` is a view of (`lv::FOLD_VIEW`).
        let t = self.cr.vt(self.cr.lv.seen(v));
        if va.home == H_REMAT || va.home == H_SPADDR || va.home == H_FPADDR {
            let r = self.tmp(is_v(t));
            self.materialize(v, r);
            return r;
        }
        let r = self.alloc(is_v(t));
        if va.home == H_SLOT {
            self.ld(t, r, x::at(x::RSP, va.off));
        } else if va.home == H_ARG {
            self.ld(t, r, x::at(self.fb, va.off));
        } else {
            assert(false, "x64gen: a value with no register and no home");
        }
        self.cr.bind(x, r);
        self.cr.va.index_mut(x as usize).dirty = false;
        return r;
    }

    // Value `v`'s bits into register `r` (of its file), without binding `r` to it.
    fn materialize(self: &mut Self, v: Value, r: u8) {
        let x = self.cr.vx(v);
        let va = self.cr.va[x as usize];
        let t = self.cr.vt(v);
        if va.home == H_SPADDR || va.home == H_FPADDR {
            self.c.lea(r, x::at(ast::pick(va.home == H_SPADDR, x::RSP, self.fb), va.off));
            return;
        }
        if va.reg != NOREG {
            self.move_reg(t, r, va.reg);
            return;
        }
        if va.home == H_SLOT || va.home == H_ARG {
            self.ld(t, r, x::at(ast::pick(va.home == H_SLOT, x::RSP, self.fb), va.off));
            return;
        }
        let i = self.cr.b().insts[v as usize];
        if i.op == O_ICONST {
            self.mov_imm(r, i.b as u64 << 32 | i.a as u64, type_bytes(t, self.cr.ptr));
        } else if i.op == O_FCONST {
            self.fconst(r, t == T_F64, i.b as u64 << 32 | i.a as u64);
        } else if i.op == O_SLOTADDR && self.salias[i.a as usize] != NONE {
            let (b, o) = self.slot_mem(i.a, 0);
            self.c.lea(r, x::at(b, o as i32));
        } else if i.op == O_SLOTADDR {
            self.c.lea(r, x::at(x::RSP, self.slot_off[i.a as usize] as i32));
        } else {
            self.sym_addr(r, i.a, i.b as i32);
        }
    }

    // Value `v` (an integer `bits` wide, 8 or 16) into register `r`, extended to 32 bits: a constant as
    // its extension, a value whose upper bits are zero as it is when `signed` is off.
    fn materialize_ext(self: &mut Self, v: Value, r: u8, signed: bool, bits: u32) {
        let mut k: u64 = 0;
        if self.cr.const_of(v, &mut k) {
            let lo = k & (1u64 << bits as u64) - 1;
            let neg = signed && (lo >> (bits - 1) as u64 & 1) != 0;
            self.mov_imm(
                r,
                if neg {
                    lo | 0xFFFFFFFF << bits as u64 & 0xFFFFFFFF
                } else {
                    lo
                },
                4,
            );
            return;
        }
        let x = self.cr.vx(v);
        let va = self.cr.va[x as usize];
        // A narrow load zero-extends.
        let clean = va.reg != NOREG && va.clean && !self.cr.narrow(v) || va.reg == NOREG && (va.home == H_SLOT || va.home == H_ARG) || self.cr.lv.zero_param(
            self.cr.b(),
            v,
        );
        // In a register: extended from there, not copied first.
        if va.reg != NOREG && va.reg < V0 && (signed || !clean) {
            self.c.ext(bits / 8, 4, signed, r, va.reg);
            return;
        }
        self.materialize(v, r);
        if signed {
            self.c.ext(bits / 8, 4, true, r, r);
        } else if !clean {
            self.c.ext(bits / 8, 4, false, r, r);
        }
    }

    // Copy register `src` to `dst` (type `t`'s file).
    // Drop the code from position `n` on, with the record of a register move there (`mv_end`).
    fn cut(self: &mut Self, n: usize) {
        self.c.b.truncate(n);
        if self.mv_end != NONE && self.mv_end as usize > n {
            self.mv_end = NONE;
        }
    }

    fn move_reg(self: &mut Self, t: u8, dst: u8, src: u8) {
        if dst == src {
            return;
        }
        if dst >= V0 && type_bytes(t, self.cr.ptr) == 64 {
            // vmovdqa64 zmm (EVEX.512.66.0F.W1 6F).
            self.c.evex_rr(0x66, 1, 0x6F, true, dst - V0, 0, src - V0);
        } else if dst >= V0 && type_bytes(t, self.cr.ptr) == 32 {
            // vmovaps ymm (VEX.256 0F 28).
            self.c.vex_rr(0, 1, 0x28, false, true, dst - V0, 0, src - V0);
        } else if dst >= V0 {
            assert(src >= V0, "x64gen: a move between register files");
            self.c.vmov(dst - V0, src - V0);
        } else {
            let _ = t;
            // The last instruction copied `dst` into `src` within this code, which nothing enters between:
            // both hold the value already.
            let n = self.c.len();
            // The current block's start (NONE in the entry code, before the blocks).
            let at = if self.cr.pos as usize < self.cr.lv.order.len() {
                self.blk_at[self.cr.lv.order[self.cr.pos as usize] as usize]
            } else {
                NONE
            };
            if n == self.mv_end && self.mv_rs == (src as u32 << 8 | dst as u32) && !self.cr.stubbing && at != NONE && at + 3 <= n && self.c.landed != n {
                return;
            }
            self.c.mov_rr(8, dst, src);
            self.mv_end = self.c.len();
            self.mv_rs = dst as u32 << 8 | src as u32;
        }
    }

    // ---- Memory access ----

    // Load a value of type `t` (a scalar) from `m` into `r`: an integer below 64 bits zero-extended.
    fn ld(self: &mut Self, t: u8, r: u8, m: x::Mem) {
        let n = type_bytes(t, self.cr.ptr);
        if r >= V0 {
            self.c.vload(n, r - V0, m);
        } else {
            self.c.load(n, false, r, m);
        }
    }

    // Store the value of type `t` in `r` to `m`.
    fn st(self: &mut Self, t: u8, r: u8, m: x::Mem) {
        let n = type_bytes(t, self.cr.ptr);
        if r >= V0 {
            self.c.vstore(n, r - V0, m);
        } else {
            self.c.store(n, r, m);
        }
    }

    // ---- Instruction bookkeeping ----

    // Count the uses of instruction `i` and note the values that die at it.
    fn begin_inst(self: &mut Self, i: u32) {
        self.cur = i;
        self.pend = self.cond;
        self.cond = Cond { inst: NONE, cc: 0 };
        // A pending condition is this instruction's to read, or a carry the flags hold passes it
        // (`lv::CARRY_GAP`): nothing may clobber the flags before.
        self.keep_flags = self.pend.inst != NONE || self.cr.lv.carry[i as usize] == lv::CARRY_GAP;
        let t = self.cr.b().insts[i as usize];
        self.cr.uses.truncate(0);
        self.cr.uses.extend_from_slice(self.cr.lv.uses_of(i));
        for k in 0..self.cr.uses.len() {
            let x = self.cr.vx(self.cr.uses[k]);
            self.cr.use_once(x);
        }
        // Code that may branch past a lane reads a vector from its home: a vector in a register reaches
        // it first, but for the instructions with register forms (`vop` and `vec_arith` sync their others;
        // a splat of a lane, `lv::FOLD_LANE`; a comparison of a folded lane `or`, `lv::FOLD_ANY`) and calls
        // (a vector passed in memory goes through `mloc`).
        let any = t.op == O_ICMP && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_VOP;
        let reg_form = any || t.op == O_STORE || t.op == O_SPLAT || t.op == O_VOP || t.op == O_CALL || t.op == O_CALLIND || is_vec(
            t.ty,
        ) && (t.op >= O_ADD && t.op <= O_NOT || t.op >= O_FADD && t.op <= O_FNEG || t.op == O_FSQRT || t.op == O_MULHS || t.op == O_MULHU || t.op == O_VCMP || t.op == O_VSEL || t.op == O_VUNZIP || t.op == O_VZIPLO || t.op == O_VZIPHI || t.op == O_VSUMW || t.op == O_VDOT || t.op == O_VMULW) || t.op == O_VEXTRACT || t.op == O_VINSERT || self.conv_reg(
            t,
        ) || t.op == O_BITCAST && self.in_reg(self.cr.vt(t.a)) && (self.in_reg(t.ty) || in_vreg(self.cr.vt(t.a)) && is_int(
            t.ty,
        ) && type_bytes(t.ty, 8) == 8) || lv::lane0_op(self.cr.b(), &self.cr.lv.pfold, t);
        if !reg_form && !is_terminator(t.op) {
            for k in 0..self.cr.uses.len() {
                self.sync(self.cr.uses[k]);
            }
        }
        if is_terminator(t.op) {
            // Its edges write their targets' parameters, which free after the moves when that was the last.
            lv::each_edge_param(self.cr.b(), t, &mut self.wparams);
            for k in 0..self.wparams.len() {
                self.cr.use_once(self.wparams[k]);
            }
        }
    }

    // End the current instruction: its locks and temporaries end and its dead values free.
    fn end_inst(self: &mut Self) {
        // A value a zero extension is a view of (`lv::Live::wide`) holds zeros above its bits from here on.
        let w = self.cr.va[self.cur as usize];
        if self.cr.lv.wide_at(self.cur) && w.reg != NOREG && !w.clean {
            self.c.ext(type_bytes(self.cr.b().insts[self.cur as usize].ty, self.cr.ptr), 4, false, w.reg, w.reg);
            self.cr.va.index_mut(self.cur as usize).clean = true;
        }
        if self.cr.va[self.cur as usize].home != H_FIXED {
            self.settle(self.cur);
        }
        self.stepping = false;
        self.seg_store();
        self.cr.lv.advance(self.cr.b(), self.cur);
        // `plan_homes` leaves `need` integer and `vneed` xmm registers to each instruction.
        let used = ((self.cr.lock | self.cr.tmps) & ~self.cr.fixed_busy & (self.xalloc | self.xfix)).count_ones() as u32;
        assert(used <= self.need(self.cur), "x64gen: an instruction takes more registers than `need`");
        let vused = ((self.cr.lock | self.cr.tmps) & ~self.cr.fixed_busy & self.valloc).count_ones() as u32;
        assert(vused <= self.vneed(self.cur), "x64gen: an instruction takes more xmm registers than `vneed`");
        self.cr.lock = 0;
        self.cr.tmps = 0;
        self.keep_flags = false;
        for k in 0..self.cr.dying.len() {
            self.cr.release(self.cr.dying[k]);
        }
        self.cr.dying.truncate(0);
    }

    // Whether no block falls into layout position `q`: the code so far ends with a `jmp` (a return's to the
    // epilogue too), which nothing falls past, and the block before `q` has code (an empty one falls through).
    const fn ends_jump(self: &Self, q: u32) bool {
        let n = self.c.len();
        let nj = self.c.jumps.len();
        return q != 0 && self.blk_at[self.cr.lv.order[q as usize - 1] as usize] != n && nj != 0 && self.c.jumps[nj - 1] + 4 == n && self.c.b[(n - 5) as usize] == 0xE9;
    }

    // The late edges' stubs (`lv::Live::late`): each edge's moves into its target's parameter homes as the
    // target started (`late_va`), then a jump to the target. The parameters' state comes back after.
    fn late_stubs(self: &mut Self) {
        self.cr.stubbing = true;
        self.stubs_out = true;
        let nb = self.cr.b().blocks.len();
        let mut cur = Vector::<Va>::with_capacity(self.late_va.len());
        for j in 0..self.late_va.len() {
            let (x, va) = self.late_va[j];
            cur.push(self.cr.va[x as usize]);
            let w = self.cr.va.index_mut(x as usize);
            *w = va;
            w.dirty = false;
            if va.home != H_FIXED {
                w.reg = NOREG;
            }
        }
        for q in 0..self.cr.lv.late.len() {
            let e = self.cr.lv.late[q] as u32;
            // An earlier stub of an edge alike (one target, the same arguments) serves: each is entered with
            // the late homes.
            let mut same = NONE;
            for p in 0..q {
                if same == NONE && same_edge(self.cr.b(), self.cr.lv.late[p] as u32, e) {
                    same = p as u32;
                }
            }
            if same != NONE {
                self.blk_at[nb + q] = self.blk_at[nb + same as usize];
                continue;
            }
            self.blk_at[nb + q] = self.c.len();
            self.edge_moves(e);
            self.goto(self.cr.b().edge_target(e), true);
        }
        for j in 0..self.late_va.len() {
            self.cr.va.set(self.late_va[j].0 as usize, cur[j]);
        }
        self.cr.stubbing = false;
    }

    // ---- Frame ----

    // ---- Encoding helpers ----

    // `rd` = `v` in the fewest bytes; `n` the value's bytes (4 or less: 32 bits). The flags stay when
    // `keep_flags` is set (a pending condition is read after).
    fn mov_imm(self: &mut Self, rd: u8, v: u64, n: u32) {
        let k = if n < 8 {
            v & 0xFFFFFFFF
        } else {
            v
        };
        if k == 0 && !self.keep_flags {
            self.c.alu_rr(x::XOR, 4, rd, rd);
            return;
        }
        self.c.mov_ri(rd, k);
    }

    // xmm register `r` = the float of bits `bits` (`d` double): 0 by `xorps`, else a load of the constant
    // (`const_sym`).
    fn fconst(self: &mut Self, r: u8, d: bool, bits: u64) {
        if bits == 0 {
            self.c.sse_rr(0, 0x0F57, r - V0, r - V0);
            return;
        }
        let n: u32 = ast::pick(d, 8, 4);
        let k = self.const_sym([bits]);
        self.c.vload(n, r - V0, x::rip());
        self.reloc_rip(x::R_PC32, k, 0);
    }

    // Register `r` = the address of body symbol `s` plus `addend`.
    fn sym_addr(self: &mut Self, r: u8, s: u32, addend: i64) {
        let os = self.osym_of(s);
        let p = unsafe &*self.pkg;
        let ps = p.syms[self.cr.b().syms[s as usize] as usize];
        if ps.kind == SK_TLS && self.win {
            self.win_tls_addr(r, os, addend);
            return;
        }
        if ps.kind == SK_TLS && self.tls_local(s) {
            // mov r, fs:[0]; lea r, [r + x@tpoff]
            self.cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
            self.c.byte(0x64);
            self.c.byte(0x48 | r >> 3 << 2);
            self.c.byte(0x8B);
            self.c.byte((r & 7) << 3 | 4);
            self.c.byte(0x25);
            self.c.d32(0);
            self.lea_rel(r, x::R_TPOFF32, os, addend);
            return;
        }
        if ps.kind == SK_TLS {
            self.tls_addr(os);
            if r != x::RAX {
                self.c.mov_rr(8, r, x::RAX);
            }
            self.add_any(r, addend);
            return;
        }
        if ps.ext && self.win {
            // Maybe in a DLL: through the object's address slot, which the linker's import fills.
            let rp = self.refptr(os);
            self.c.rm(0, 0x8B, true, r, x::rip(), false);
            self.reloc_rip(x::R_PC32, rp, 0);
            self.add_any(r, addend);
            return;
        }
        if ps.ext || p.pic && ps.linkage == SL_GLOBAL {
            // Maybe in another shared object: through its address slot.
            self.c.rm(0, 0x8B, true, r, x::rip(), false);
            self.reloc_rip(x::R_REX_GOTPCRELX, os, 0);
            self.add_any(r, addend);
            return;
        }
        self.c.lea(r, x::rip());
        self.reloc_rip(x::R_PC32, os, addend);
    }

    // The object's address slot of external symbol `os` (`.refptr.<name>`, as mingw-w64 gcc names it): a
    // local 8-byte read-only cell the linker fills, defined at the first use.
    fn refptr(self: &mut Self, os: u32) u32 {
        let o = self.cr.obj();
        let nm = format(".refptr.{}", o.name_of(os));
        let k = o.sym(&nm);
        if o.syms[k as usize].sec == ob::NOSEC {
            let at = o.define(k, ob::S_RELRO, 3, 8, 0);
            o.pad_to(ob::S_RELRO, at + 8);
            o.reloc(ob::S_RELRO, x::R_ABS64, at as u32, os, 0);
        }
        return k;
    }

    // `r` (not S0) = the address of thread-local variable `os` plus `addend` on Windows (native TLS, as
    // clang emits it): the thread's block from the TEB's TLS array at the module's `_tls_index`, then
    // the variable's offset in `.tls`. S0 is the scratch.
    fn win_tls_addr(self: &mut Self, r: u8, os: u32, addend: i64) {
        self.cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
        let ti = self.cr.obj().sym("_tls_index");
        self.c.rm(0, 0x8B, false, S0, x::rip(), false);
        self.reloc_rip(x::R_PC32, ti, 0);
        // mov r, gs:[0x58]
        self.c.byte(0x65);
        self.c.byte(0x48 | r >> 3 << 2);
        self.c.byte(0x8B);
        self.c.byte((r & 7) << 3 | 4);
        self.c.byte(0x25);
        self.c.d32(0x58);
        self.c.rm(0, 0x8B, true, r, x::ix(r, S0, 3, 0), false);
        // The displacement: the variable's section offset.
        self.lea_rel(r, x::R_SECREL, os, addend);
    }

    // lea r, [r + disp32], the displacement relocation `kind` of object symbol `os` plus `addend`.
    fn lea_rel(self: &mut Self, r: u8, kind: u8, os: u32, addend: i64) {
        self.c.byte(0x48 | r >> 3 << 2 | r >> 3);
        self.c.byte(0x8D);
        self.c.byte(0x80 | (r & 7) << 3 | r & 7);
        if (r & 7) == 4 {
            self.c.byte(0x24);
        }
        let at = self.c.len();
        self.c.d32(0);
        self.rels.push(CRel { at: at, kind: kind, sym: os, addend: addend });
    }

    // rax = the address of thread-local variable `os` (general dynamic, which the linker relaxes): the
    // sequence calls `__tls_get_addr`, so the caller-saved registers are free first.
    fn tls_addr(self: &mut Self, os: u32) {
        // The reference is thread-local too, also to a variable another object defines.
        self.cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
        // data16 lea rdi, x@tlsgd(%rip); data16 data16 rex.W call __tls_get_addr@PLT
        self.c.byte(0x66);
        self.c.lea(x::RDI, x::rip());
        self.reloc_rip(x::R_TLSGD, os, 0);
        self.c.byte(0x66);
        self.c.byte(0x66);
        self.c.byte(0x48);
        let at = self.c.call32();
        self.called = true;
        let g = self.cr.obj().sym("__tls_get_addr");
        self.rels.push(CRel { at: at, kind: x::R_PLT32, sym: g, addend: -4 });
    }

    // `r` += `k` (any constant), the flags kept.
    fn add_any(self: &mut Self, r: u8, k: i64) {
        if k == 0 {
            return;
        }
        if k >= -2147483648 && k <= 2147483647 {
            self.c.lea(r, x::at(r, k as i32));
            return;
        }
        let t = ast::pick(r == S1, S0, S1);
        self.c.mov_ri(t, k as u64);
        self.c.lea(r, x::ix(r, t, 0, 0));
    }

    // `r` = `base` + `off`.
    fn add_off(self: &mut Self, r: u8, base: u8, off: i64) {
        if off >= -2147483648 && off <= 2147483647 {
            self.c.lea(r, x::at(base, off as i32));
            return;
        }
        self.c.mov_ri(S1, off as u64);
        self.c.lea(r, x::ix(base, S1, 0, 0));
    }

    // A relocation of kind `kind` at the last RIP-relative operand, which ends the instruction just
    // written: the field counts from the instruction's end.
    fn reloc_rip(self: &mut Self, kind: u8, sym: u32, addend: i64) {
        let at = self.c.rip_at;
        let end = self.c.len();
        self.rels.push(CRel { at: at, kind: kind, sym: sym, addend: addend - (end - at) as i64 });
    }

    // `vzeroupper` when the body holds a 32-byte vector in a register (`ymm`): before a call or a return,
    // so code of the legacy SSE encoding runs without the upper halves' state. The body's own SSE
    // operations take their VEX forms (`Code.vex`).
    fn upper_clear(self: &mut Self) {
        if self.ymm {
            self.c.vzeroupper();
        }
    }

    // `upper_clear` before the call `lay` lays out, unless it passes or returns a 32-byte vector in a ymm
    // register (its upper half an argument's; the callee runs the AVX encoding).
    fn call_clear(self: &mut Self) {
        if !ymm_parts(&self.cr.lay) {
            self.upper_clear();
        }
    }

    // A call of C function `name`.
    fn call_sym(self: &mut Self, name: str) {
        self.upper_clear();
        let at = self.c.call32();
        self.called = true;
        let s = self.cr.obj().sym(name);
        self.rels.push(CRel { at: at, kind: x::R_PLT32, sym: s, addend: -4 });
    }

    // The object symbol of body symbol `s`.
    fn osym_of(self: &mut Self, s: u32) u32 {
        return place::osym_of(unsafe &*self.pkg, self.cr.b(), self.cr.obj(), &mut self.osym, s);
    }
}

extend Gen as Mover {
    fn moves(self: &mut Self) &mut Vector<Mv> {
        return &mut self.mv;
    }

    // One move of `bytes` bytes (`v`: a float or memory value) from `src` to `dst`.
    fn do_move(self: &mut Self, src: Lc, dst: Lc, v: bool, bytes: u32) {
        if src.kind == LC_MEM && dst.kind == LC_MEM {
            self.copy_mem(dst.reg, dst.off, src.reg, src.off, bytes);
            return;
        }
        // A vector register's 16 bytes move as an i128's.
        let t = if v && bytes == 4 {
            T_F32
        } else if v && bytes == 8 {
            T_F64
        } else if v && bytes == 16 {
            T_I128
        } else if v && bytes == 32 {
            vec_type(T_I64, 4)
        } else if v && bytes == 64 {
            vec_type(T_I64, 8)
        } else {
            int_type(bytes)
        };
        if dst.kind == LC_REG {
            if src.kind == LC_REG {
                self.move_reg(t, dst.reg, src.reg);
            } else if src.kind == LC_MEM {
                self.ld(t, dst.reg, x::at(src.reg, src.off));
            } else {
                self.materialize(self.xval(src.val), dst.reg);
            }
            return;
        }
        // A constant a 32-bit immediate holds goes into memory as it is.
        let mut k: i32 = 0;
        if src.kind == LC_VAL && !v && bytes <= 8 && self.imm32_of(self.xval(src.val), 8 * bytes, &mut k) {
            self.c.mov_mi(bytes, x::at(dst.reg, dst.off), k);
            return;
        }
        // Into memory through a scratch register.
        let s = ast::pick(v, self.vs0, S0);
        let r = if src.kind == LC_REG {
            src.reg
        } else {
            self.materialize(self.xval(src.val), s);
            s
        };
        self.st(t, r, x::at(dst.reg, dst.off));
    }

    fn scratch(self: &mut Self, m: Mv) Lc {
        // Every allocatable integer register is an argument or result register, which a call may have set
        // outside the moves; the scratch registers are the moves' own. rax, which no argument takes, when
        // it holds nothing, no pending move names it and none rematerializes a value (a thread-local
        // address's comes in rax).
        // r11 (S1) when no pending move copies memory to memory (`copy_mem` takes it) and none names it.
        let mut vals = false;
        let mut mm = false;
        for q in 0..self.mv.len() {
            let p = self.mv[q];
            vals = vals || !p.done && p.src.kind == LC_VAL;
            mm = mm || !p.done && p.src.kind == LC_MEM && p.dst.kind == LC_MEM;
        }
        let busy = self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy | move_regs(&self.mv);
        if !m.v && !vals && (busy & bit(x::RAX)) == 0 {
            return Lc { kind: LC_REG, reg: x::RAX, off: 0, val: NONE };
        }
        if !m.v && !vals && !mm && (busy & bit(S1)) == 0 {
            return Lc { kind: LC_REG, reg: S1, off: 0, val: NONE };
        }
        let s = self.cr.slot_alloc(64, 16) as i32;
        return Lc { kind: LC_MEM, reg: x::RSP, off: s, val: NONE };
    }
}

extend Gen as Relays {
    fn body(self: &Self) &'static Body {
        return self.cr.b();
    }

    fn live(self: &mut Self) &mut lv::Live {
        return &mut self.cr.lv;
    }

    fn lay_call(self: &mut Self, t: Inst) bool {
        if t.op == O_CALL && self.intrinsic(t.a).len() != 0 {
            return false;
        }
        self.call_layout(t);
        return true;
    }

    fn layout(self: &Self) &ab::CallLayout {
        return &self.cr.lay;
    }

    fn ptr(self: &Self) u32 {
        return self.cr.ptr;
    }

    fn source(self: &Self, x: u32) Lc {
        return self.loc_of(x);
    }

    fn vreg0(self: &Self) u8 {
        return V0;
    }
}

// `x`'s low `bits` bits sign-extended.
// Whether `c` is 3, 5 or 9: an address scales an index by `c - 1` and adds it to itself (`mul_const`).
const fn lea_factor(c: i64) bool {
    return c == 3 || c == 5 || c == 9;
}

// ---- Functions ----

// Body `b` without the first `n` steps of its CPU-level check (`lir::inline::dispatch_of`,
// `strip_checks`).
fn strip_dispatch(b: &mut Body, n: usize) {
    let k = inl::strip_checks(b, 0, n);
    // The body's first block, which the entry's jump alone enters and which follows it in the instructions:
    // one block with the entry (the jump a dead constant), so the parameters live in one block in the
    // registers they arrive in; its own place holds a new `unreachable`.
    let e = b.blocks[0];
    let tj = b.insts[(e.start + e.len - 1) as usize];
    if k == 0 || tj.op != O_JMP || b.edge_nargs(tj.a) != 0 || b.edge_target(tj.a) != k {
        return;
    }
    let bk = b.blocks[k as usize];
    if bk.param_len != 0 || bk.start != e.start + e.len {
        return;
    }
    let mut es = Vector::<u32>::new();
    for j in 0..b.blocks.len() {
        let bj = b.blocks[j];
        b.succ_edges(b.insts[(bj.start + bj.len - 1) as usize], &mut es);
        for q in 0..es.len() {
            if b.edge_target(es[q]) == k && j != 0 {
                return;
            }
        }
    }
    b.insts[(e.start + e.len - 1) as usize] = Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: 0 };
    b.blocks.index_mut(0).len = e.len + bk.len;
    b.blocks.index_mut(0).flags = bk.flags;
    let u = b.insts.len() as u32;
    b.insts.push(Inst { op: O_UNREACHABLE, ty: T_NONE, aux: 0, a: VNONE, b: VNONE, c: VNONE });
    b.locs.push(b.locs[(e.start + e.len - 1) as usize]);
    if b.inl.len() != 0 {
        b.inl.push(b.inl[(e.start + e.len - 1) as usize]);
    }
    b.blocks.index_mut(k as usize).start = u;
    b.blocks.index_mut(k as usize).len = 1;
}

// The instructions the scalar flags `f` (`CPU_SCALAR`) save on instruction `t` of body `b`
// (`place::copy_levels`): POPCNT 13 on a count of set bits (the shifts, masks and multiply of the
// count without it), FMA 20 on a fused multiply-add of scalars (the exact sum without it), LZCNT 3 on a
// count of leading zeros and BMI1 2 on one of trailing zeros (BSR or BSF, a move for zero and a flip),
// BMI1 1 on `x & (x - 1)`, `x ^ (x - 1)`, `x & -x` (BLSR, BLSMSK, BLSI) or `!a & b` (ANDN). BMI2's shifts
// and MOVBE change code too, but measured no faster (a bit-field reader, big-endian reads): none
// counted.
const fn copy_differs(b: &Body, t: Inst, f: u32) u32 {
    if is_vec(t.ty) {
        return 0;
    }
    if (f & CPU_POPCNT) != 0 && t.op == O_POPCNT {
        return 13;
    }
    if (f & CPU_FMA) != 0 && t.op == O_FMA {
        return 20;
    }
    if (f & CPU_LZCNT) != 0 && t.op == O_CLZ {
        return 3;
    }
    if (f & CPU_BMI1) == 0 {
        return 0;
    }
    if t.op == O_CTZ {
        return 2;
    }
    if t.op != O_AND && t.op != O_XOR {
        return 0;
    }
    let (kind, _s, _x) = lv::bls_parts(b, t);
    if kind != 0 {
        return 1;
    }
    for q in 0..2u32 {
        let v = ast::pick(q == 0, t.a, t.b);
        if t.op == O_AND && v != VNONE && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_NOT {
            return 1;
        }
    }
    return 0;
}

extend Gen {
    /// Compile the body of package function symbol `s` into the object. False (with `err`) when the
    /// body uses what the generator does not compile. A body that opens with its run-time copies'
    /// CPU-level check (`dispatch_of`) compiles without it under the local name `<name>.base`, and its
    /// symbol is the check that jumps to each copy with the arguments as they arrived (`dispatcher`).
    /// Another body whose code a run-time level's scalar flags change (`place::copy_levels`,
    /// `copy_differs`) compiles once per such level, a local copy `<name>.l<k>` with the level's flags,
    /// then without them as `<name>.base`, under the same check.
    pub(package) fn func(self: &mut Self, s: u32, local: bool) bool {
        let p = unsafe &*self.pkg;
        let b = &p.bodies[p.syms[s as usize].def as usize];
        self.disp_lv = inl::dispatch_of(p, b, true, &mut self.disp);
        self.disp_os.truncate(0);
        if self.disp.len() != 0 {
            self.disp_body = b.compact();
            strip_dispatch(&mut self.disp_body, self.disp.len());
            self.base = true;
            let ok = self.func_body(s, local);
            self.base = false;
            for q in 0..self.disp.len() {
                let d = self.disp[q];
                let os = self.osym_of(d as u32);
                self.disp_os.push(d >> 32 << 32 | os as u64);
            }
            let ly = p.syms[self.cr.b().syms[self.disp_lv as usize] as usize];
            let lo = self.osym_of(self.disp_lv);
            return ok && self.dispatcher(s, local, lo, !ly.ext && !(p.pic && ly.linkage == SL_GLOBAL));
        }
        let mut lv = replace(&mut self.copies, Vector::<u32>::new());
        place::copy_levels(p, b, copy_differs, &mut lv);
        if lv.len() == 0 {
            self.copies = lv;
            return self.func_body(s, local);
        }
        let mut ok = true;
        for q in 0..lv.len() {
            self.copy_k = lv[q];
            ok = ok && self.func_body(s, local);
        }
        self.copy_k = 0;
        self.disp_body = b.compact();
        self.base = true;
        ok = ok && self.func_body(s, local);
        self.base = false;
        let nm = p.spell(p.syms[s as usize].name);
        let mut q = lv.len();
        while q > 0 {
            q -= 1;
            let os = self.cr.obj().sym(format("{}.l{}", nm, lv[q]).as_str());
            self.disp_os.push(lv[q] as u64 << 32 | os as u64);
        }
        self.copies = lv;
        let lo = self.cr.obj().sym("__sc_simd_lv");
        return ok && self.dispatcher(s, local, lo, false);
    }

    // `cmp byte ptr [level], k; jae copy` per run-time copy, the highest first (`disp_os`), then `jmp` the
    // body without the check (`<name>.base`), as function symbol `s`: no frame, no argument moved; on
    // Microsoft x64 a leaf, which needs no unwind information. The level byte is object symbol `lo`, read
    // RIP-relative where `direct`, else through its address slot into r11.
    fn dispatcher(self: &mut Self, s: u32, local: bool, lo: u32, direct: bool) bool {
        self.c.clear();
        self.rels.truncate(0);
        let p = unsafe &*self.pkg;
        if !direct {
            if self.win {
                let rp = self.refptr(lo);
                self.c.rm(0, 0x8B, true, S1, x::rip(), false);
                self.reloc_rip(x::R_PC32, rp, 0);
            } else {
                self.c.rm(0, 0x8B, true, S1, x::rip(), false);
                self.reloc_rip(x::R_REX_GOTPCRELX, lo, 0);
            }
        }
        for q in 0..self.disp_os.len() {
            // cmp byte ptr [rip + level] or [r11], k; jae rel32
            let d = self.disp_os[q];
            if direct {
                self.c.byte(0x80);
                self.c.byte(0x3D);
                let at = self.c.len();
                self.c.d32(0);
                self.rels.push(CRel { at: at, kind: x::R_PC32, sym: lo, addend: -5 });
            } else {
                self.c.byte(0x41);
                self.c.byte(0x80);
                self.c.byte(0x3B);
            }
            self.c.byte((d >> 32) as u8);
            self.c.byte(0x0F);
            self.c.byte(0x83);
            let at = self.c.len();
            self.c.d32(0);
            self.rels.push(CRel { at: at, kind: x::R_PLT32, sym: d as u32, addend: -4 });
        }
        let ps = p.syms[s as usize];
        let base = format("{}.base", p.spell(ps.name));
        let bs = self.cr.obj().sym(&base);
        self.tail_jump(bs);
        let o = self.cr.obj();
        let k2 = o.sym(p.spell(ps.name));
        let sec = place::text_section(o, p, ps, self.cold_text());
        if sec == ob::NOSEC {
            return self.cr.refuse("too many sections");
        }
        let fl = place::func_flags(ps, !local, true);
        let size = self.c.len();
        let at = o.define(k2, sec, 4, size, fl);
        o.put(sec, self.c.b[0..self.c.b.len()]);
        for q in 0..self.rels.len() {
            let r = self.rels[q];
            o.reloc(sec, r.kind, at as u32 + r.at, r.sym, r.addend);
        }
        if !self.win {
            // A leaf's rule: the CFA rsp + 8.
            o.frames.push(ob::OFrame { sym: k2, size: size, cfi_at: o.cfi.len() as u32, cfi_len: 0 });
        }
        return true;
    }

    fn func_body(self: &mut Self, s: u32, local: bool) bool {
        self.local = local;
        self.sc_self = self.sc_conv(s);
        let p = unsafe &*self.pkg;
        let ps = p.syms[s as usize];
        self.cr.bp = if self.base {
            &self.disp_body
        } else {
            &p.bodies[ps.def as usize]
        };
        let b = self.cr.b();
        self.cpu = p.cpu_of(b);
        if self.copy_k != 0 {
            self.cpu = self.cpu.with_flags(p.copy_flags[self.copy_k as usize - 1]);
        }
        self.avx = self.cpu.vector >= 32;
        // A body compiled for AVX takes the VEX form of every SSE operation.
        self.c.vex = self.avx;
        self.ec.vex = self.avx;
        self.pro.vex = self.avx;
        self.z512 = self.cpu.vector == 64;
        self.cr.lv.fold_max = 8;
        // The parameters' places, which the folds read (`lv::Live::mem_params`).
        classify(self.win, self.sc_self, b, b.sig, self.cr.ptr, self.vregs, &mut self.cr.self_lay);
        self.cr.lv.mem_params = 0;
        // No convention of x86-64 returns an aggregate of more than 16 bytes in registers.
        self.cr.lv.ret_regs = 16;
        if !self.cr.self_lay.unknown {
            for k in 0..self.cr.self_lay.locs.len().min(64) {
                let kd = self.cr.self_lay.locs[k].kind;
                if kd == ab::L_STACK || kd == ab::L_REF_REG || kd == ab::L_REF_STACK {
                    self.cr.lv.mem_params |= 1u64 << k as u64;
                }
            }
        }
        self.cr.lv.three = true;
        self.cr.lv.two = true;
        self.cr.lv.fold_ops = lv::FOLD_VIEW | lv::FOLD_ZX32 | lv::FOLD_CMP | lv::FOLD_TST | lv::FOLD_UBFX | lv::FOLD_RMW | lv::FOLD_ROT | lv::FOLD_ROT_NARROW | lv::FOLD_LEA | lv::FOLD_SHAMT | lv::FOLD_SHAMT_EXT | lv::FOLD_BLEN | lv::FOLD_CARRY | lv::FOLD_FSEL | lv::FOLD_LDOP | lv::FOLD_ANY | lv::FOLD_VSHIMM | lv::FOLD_XADDR | lv::FOLD_BRCONJ | lv::FOLD_TRUNC | lv::FOLD_ADC | lv::FOLD_PAIR | lv::FOLD_LANE | lv::FOLD_LANE0 | lv::FOLD_XBFX_EXT | lv::FOLD_ZSHL | lv::FOLD_VSAD | lv::FOLD_VCMEM | lv::FOLD_ZLANE | if self.avx {
            lv::FOLD_ANY_WIDE | lv::FOLD_VSHIMM_WIDE | lv::FOLD_VLDOP
        } else {
            0
        } | if self.cpu.sse41 {
            lv::FOLD_ANY_BITS | lv::FOLD_VMUL
        } else {
            0
        } | if self.cpu.addsub {
            lv::FOLD_ADDSUB | ast::pick(self.avx, lv::FOLD_ADDSUB_WIDE, 0u64)
        } else {
            0
        } | ast::pick(self.cpu.bmi1, lv::FOLD_ANDN | lv::FOLD_BLS, 0u64) | ast::pick(
            self.cpu.movbe,
            lv::FOLD_MOVBE,
            0u64,
        );
        // A compilation again (`again`: without shrink-wrapping, or with far branches) keeps the relays, the
        // canary and the analysis of the body but its layout.
        if self.again {
            self.again = false;
            self.cr.lv.after.truncate(0);
            self.cr.lv.relayout(b);
        } else {
            intrin::of_symbols(unsafe &*self.pkg, b, "x86_64", &mut self.itpl);
            if self.cpu.sse41 {
                intrin::x64_sse41(unsafe &*self.pkg, b, &mut self.itpl);
            }
            fill(&mut self.lay_at, 2 * b.pool.len(), NONE);
            self.nlay = 0;
            arg_relays(self);
            self.prot = lver::protected(unsafe (*self.pkg).protect, b);
            self.opf = lv::op_flags(b);
            self.cr.lv.after.truncate(0);
            self.cr.lv.run(b);
        }
        self.shrink = !self.no_shrink && self.shrinkable();
        self.shrink_bad = false;
        self.ec.clear();
        self.eat.truncate(0);
        self.efix.truncate(0);
        self.erels.truncate(0);
        self.fat = NONE;
        self.left.truncate(0);
        self.arr_at = NONE;
        if self.shrink {
            self.cr.lv.relayout(b);
            // A shrink-wrapped body places no code past its blocks: each late edge moves in place.
            self.cr.lv.late.truncate(0);
        }
        let n = self.cr.lv.end.len();
        self.cr.va.truncate(0);
        self.cr.va.reserve(n);
        for _ in 0..n {
            self.cr.va.push(Va { reg: NOREG, home: H_NONE, dirty: false, clean: false, off: 0 });
        }
        for k in 0..b.insts.len() {
            if self.remat_inst(k as u32) {
                self.cr.va.index_mut(k).home = H_REMAT;
            }
        }
        fill(&mut self.cr.owner, 48, NONE);
        self.cr.held = 0;
        // Past the blocks, one per late edge: its stub (`lv::Live::late`).
        fill(&mut self.blk_at, b.blocks.len() + self.cr.lv.late.len(), NONE);
        self.cr.join_tables();
        self.late_va.truncate(0);
        self.stubs_out = self.cr.lv.late.len() == 0;
        self.c.clear();
        self.zf.at = NONE;
        self.fused = NONE;
        self.cmp_at = NONE;
        self.held_end = NONE;
        self.mv_end = NONE;
        self.fix.truncate(0);
        self.jt.truncate(0);
        self.epi.truncate(0);
        self.stop = NONE;
        self.tails.truncate(0);
        self.tail_ret = NONE;
        self.div_pair = NONE;
        self.div_mul = NONE;
        self.mul_twin = NONE;
        self.zero_from = 0;
        self.zero_end = 0;
        self.rels.truncate(0);
        self.kcon.truncate(0);
        self.kwords.truncate(0);
        self.cr.free_slots.truncate(0);
        self.taken.truncate(0);
        self.cr.shared.truncate(0);
        self.called = false;
        self.sret_lost = false;
        self.resv = if self.sret_keep {
            bit(self.arg(0))
        } else {
            0
        };
        self.ymm = false;
        if self.avx {
            for k in 0..b.blocks.len() {
                let bk = b.blocks[k];
                for i in bk.start..bk.start + bk.len {
                    self.ymm = self.ymm || is_vec(b.insts[i as usize].ty) && type_bytes(b.insts[i as usize].ty, 8) >= 32;
                }
                for q in bk.param_start..bk.param_start + bk.param_len as u32 {
                    self.ymm = self.ymm || is_vec(b.params[q as usize]) && type_bytes(b.params[q as usize], 8) >= 32;
                }
            }
        }
        self.cr.dying.truncate(0);
        self.cr.lock = 0;
        self.cr.tmps = 0;
        self.cr.fixed_busy = 0;
        self.csr = 0;
        self.rows.truncate(0);
        self.cond = Cond { inst: NONE, cc: 0 };
        if b.naked {
            return self.naked(s);
        }
        self.frame_layout();
        // Without a frame pointer rbp holds values; a frame aligned past 16 bytes or inline assembly, which
        // may name rbp, keeps it.
        let omit = p.omit_fp && self.max_align <= 16 && (self.opf & lv::OP_ASM) == 0;
        let va = (self.opf & lv::OP_VASTART) != 0;
        self.fb = ast::pick(omit, x::IN, x::RBP);
        self.xfix = ast::pick(self.win, XFIX_WIN, XFIX_SYSV) | if omit {
            bit(x::RBP)
        } else {
            0
        };
        // Microsoft x64: a frame aligned past 16 bytes keeps its bottom in a callee-saved register the body
        // leaves alone (the unwind information's frame register): no value takes r15.
        if self.win && self.max_align > 16 {
            self.xfix &= ~bit(15);
        }
        if self.cr.self_lay.unknown {
            return self.cr.refuse("the signature passes an aggregate whose C class is unknown");
        }
        // Sibling calls leave the frame first: none with a canary to check, variadic arguments in it, or the
        // address of a slot or of an aggregate parameter that arrives in registers that may outlive it.
        place::held_params(b, &self.cr.self_lay, &mut self.cr.pheld);
        self.cr.tail_ok = p.tail && self.canary < 0 && !va && place::tail_candidate(b) && !lver::frame_escapes(
            b,
            &self.cr.pheld,
        );
        self.pass_parts();
        self.cr.bucket_ends();
        self.call_tables();
        self.plan_homes();
        self.cr.seg_reset();
        if self.shrink && self.cr.lv.homeless(&self.want) {
            return self.unshrunk(s, local);
        }
        self.entry();
        if self.cr.err.len() != 0 {
            return false;
        }
        for q in 0..self.cr.lv.order.len() {
            if self.shrink && self.fat == NONE && self.cr.lv.after[self.cr.lv.order[q] as usize] {
                self.entry_flush(self.cr.lv.order[q]);
            }
            if !self.block(q as u32) {
                return false;
            }
        }
        // The segments whose spans end with the last block give their registers up.
        if self.cr.lv.segd.len() != 0 {
            self.cr.seg_leave(self.cr.lv.order.len() as u32);
        }
        self.cr.fixed_busy &= self.pin;
        assert(self.cr.fixed_busy == 0, "x64gen: a register home outlives its value");
        if !self.stubs_out {
            self.late_stubs();
        }
        if self.shrink && (self.c.stack_at < self.rare_at() || self.shrink_bad) {
            return self.unshrunk(s, local);
        }
        let rt = b.pool[b.sig as usize + 2];
        if self.sret_keep && self.sret_lost {
            return false;
        }
        // No call in the blocks the code lays out (an intrinsic's moves its arguments into their registers too),
        // system call or assembly.
        let mut calls = false;
        for q in 0..self.cr.lv.order.len() {
            let bk = b.blocks[self.cr.lv.order[q] as usize];
            for i in bk.start..bk.start + bk.len {
                calls = calls || b.insts[i as usize].op == O_CALL || b.insts[i as usize].op == O_CALLIND;
            }
        }
        // Nor a C routine's call an instruction makes (`called`: a copy, a lane-by-lane operation).
        if !self.sret_keep && !self.no_keep && self.cr.self_lay.ret.kind == ab::L_SRET && (rt & AGG) == 0 && !calls && !self.called && (self.opf & (lv::OP_ASM | lv::OP_SYS)) == 0 {
            return self.kept_sret(s, local);
        }
        return self.finish(s);
    }

    // The body again with its result's pointer kept in the register it arrives in, which no value takes
    // (`sret_keep`); when an instruction needs that register (`sret_lost`), again with the pointer in its slot.
    fn kept_sret(self: &mut Self, s: u32, local: bool) bool {
        self.sret_keep = true;
        self.again = true;
        let ok = self.func_body(s, local);
        self.sret_keep = false;
        if ok || !self.sret_lost {
            return ok;
        }
        self.cr.err.truncate(0);
        self.no_keep = true;
        self.again = true;
        let ok2 = self.func_body(s, local);
        self.no_keep = false;
        return ok2;
    }

    // The warm code of shrink-wrapped function `s` needs the frame: once more, with the frame set up at the
    // entry.
    fn unshrunk(self: &mut Self, s: u32, local: bool) bool {
        self.no_shrink = true;
        self.again = true;
        let ok = self.func_body(s, local);
        self.no_shrink = false;
        return ok;
    }

    // Whether the body may set its frame up in some blocks alone (`shrink`): every call (one that does not
    // return too, a panic's: it needs the frame's alignment) is in a rare block (`Live::rare`), or the frame
    // on the edges into those blocks costs less than one at the entry: those edges, and the edges back out
    // of those blocks for half, run at most half as often as the entry (`Live::frame_half`; a body of more
    // than WARM_SIZE instructions has at most WARM_CALLS calls outside rare blocks); or, with at most WARM_CALLS such calls, the values live past
    // them are saved around them (`Live::frame_pays`) or hold callee-saved registers there
    // (`Live::frame_keeps`); there is one,
    // and the body reads no return address, variadic
    // argument or inline assembly, runs no system operation, aligns no slot past 16 bytes and has no canary.
    // Those blocks, and the rare blocks connected to one with a call by edges between rare blocks, set the
    // frame up: `Live::after`, which the layout puts after the others. Under Microsoft x64 no edge leaves
    // them for the warm code: its unwinder reads an epilogue only where it ends in `ret` or a jump out of
    // the function.
    fn shrinkable(self: &mut Self) bool {
        let b = self.cr.b();
        if self.prot || self.opf != 0 {
            return false;
        }
        for k in 0..b.slots.len() {
            if b.slots[k].align_log2 > 4 {
                return false;
            }
        }
        let mut framed = Vector::<bool>::new();
        framed.resize_default(b.blocks.len());
        let mut any = false;
        // The calls outside rare blocks: the first WARM_CALLS, and whether there are more.
        let mut warm = Vector::<u32>::new();
        let mut more = false;
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            let d = self.cr.lv.def_blk[i];
            // A copy that may be a sibling call needs no frame (`mem_tail_shape`).
            if d == NONE || self.cr.lv.pos[d as usize] == NONE || !self.calls(t) && t.op != O_PANIC || self.cr.mem_tail_shape(
                i as u32,
                t,
            ) {
                continue;
            }
            if !self.cr.lv.rare[d as usize] {
                if warm.len() as u32 < lv::WARM_CALLS {
                    warm.push(i as u32);
                } else if b.insts.len() as u32 > lv::WARM_SIZE {
                    return false;
                } else {
                    more = true;
                }
            }
            framed[d as usize] = true;
            any = true;
        }
        if !any {
            return false;
        }
        self.cr.lv.set_after(b, &framed);
        if warm.len() != 0 {
            let into = self.cr.lv.after_into(b);
            let out = self.cr.lv.after_out(b);
            let half = self.cr.lv.frame_half(into, out);
            // What those calls save around them (`Live::around_cost`: one register per store), and the most
            // values live past one.
            let mut around: u64 = 0;
            let mut most: u32 = 0;
            if self.cr.lv.frame_pays(into, 0) && !half && !more {
                for q in 0..warm.len() {
                    let d = self.cr.lv.def_blk[warm[q] as usize];
                    let n = self.cr.lv.lives_across(unsafe &*self.pkg, b, d, warm[q]);
                    around += self.cr.lv.around_cost(d, n, 1);
                    most = most.max(n);
                }
            }
            if !half && (more || !self.cr.lv.frame_pays(into, around) && !self.cr.lv.frame_keeps(into, out, most, 1)) {
                self.cr.lv.after.truncate(0);
                return false;
            }
        }
        if self.win {
            let mut es = Vector::<u32>::new();
            for k in 0..b.blocks.len() {
                if !self.cr.lv.after[k] || self.cr.lv.pos[k] == NONE {
                    continue;
                }
                b.succ_edges(b.insts[(b.blocks[k].start + b.blocks[k].len - 1) as usize], &mut es);
                for e in 0..es.len() {
                    if !self.cr.lv.after[b.edge_target(es[e]) as usize] {
                        self.cr.lv.after.truncate(0);
                        return false;
                    }
                }
            }
        }
        return true;
    }

    // The first byte of the framed code: the moves of the edges into it (`entry_flush`), then the blocks
    // that set the frame up, which the layout puts last (`Live::after`); the code's length when there is
    // none.
    const fn rare_at(self: &Self) u32 {
        return ast::pick(self.fat != NONE, self.fat, self.c.len());
    }

    // Before block `k`, the first one that sets the frame up: the framed code starts here, with the moves
    // of the edges into it (`entry_code`). The last one's jump goes when `k` is its target.
    fn entry_flush(self: &mut Self, k: u32) {
        let ne = self.efix.len();
        if ne != 0 && (self.efix[ne - 1] >> 32) as u32 + 4 == self.ec.len() && self.efix[ne - 1] as u32 == k {
            let _ = self.efix.pop();
            let _ = self.ec.jumps.pop();
            let n = self.ec.len();
            self.ec.b.truncate(n as usize - 5);
        }
        let base = self.c.append(&self.ec);
        self.fat = base;
        let nb = self.blk_at.len() - self.eat.len();
        for j in 0..self.eat.len() {
            self.blk_at[nb + j] = base + self.eat[j];
        }
        for j in 0..self.efix.len() {
            self.fix.push(self.efix[j] + (base as u64 << 32));
        }
        for j in 0..self.erels.len() {
            let r = self.erels[j];
            self.rels.push(CRel { at: r.at + base, kind: r.kind, sym: r.sym, addend: r.addend });
        }
    }

    // Whether block `k` is on the other side of the frame's edge from the current one (`shrink`).
    const fn crosses(self: &Self, k: u32) bool {
        return self.shrink && self.cr.lv.after[k as usize] != self.cr.lv.after[self.cr.lv.order[self.cr.pos as usize] as usize];
    }

    // The outgoing argument area (the largest call's stack arguments), then the LIR slots; spills follow.
    fn frame_layout(self: &mut Self) {
        let b = self.cr.b();
        let mut out: u32 = 0;
        fill(&mut self.a16, b.slots.len(), false);
        for k in 0..b.insts.len() {
            let t = b.insts[k];
            if t.op == O_CALL || t.op == O_CALLIND {
                self.call_layout(t);
                if self.cr.lay.unknown {
                    let _ = self.cr.refuse("a call passes an aggregate whose C class is unknown");
                }
                if self.cr.lay.stack_bytes > out {
                    out = self.cr.lay.stack_bytes;
                }
                // A 128-bit integer passed by reference from a slot: the slot is the copy, aligned to 16.
                for q in 0..b.pool[t.b as usize] {
                    let v = b.pool[(t.c + q) as usize];
                    let kd = self.cr.lay.locs[q as usize].kind;
                    let pt = b.pool[(t.b + 3 + q) as usize];
                    if (kd == ab::L_REF_REG || kd == ab::L_REF_STACK) && (pt & AGG) != 0 && ab::int128(
                        b,
                        (pt & ~AGG) as usize,
                    ) && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_SLOTADDR {
                        self.a16[b.insts[v as usize].a as usize] = true;
                    }
                }
            }
        }
        if self.win && out < 32 {
            // The callee's home area for every call, the runtime's too.
            out = 32;
        }
        self.out_size = out;
        self.max_align = 16;
        self.sret_off = -1;
        self.save_off = -1;
        // A slot whose stores relay (`arg_relays`) or that a call's result in registers relays to the loads
        // after it (`res_relays`) has no memory access.
        self.res_relays();
        fill(&mut self.rslot, b.slots.len(), false);
        for i in 0..b.insts.len() {
            if self.rload[i] != 0 {
                let t = b.insts[i];
                self.rslot[b.insts[b.pool[(t.c + b.pool[t.b as usize]) as usize] as usize].a as usize] = true;
            }
        }
        fill(&mut self.cr.lv.slot_al, b.slots.len(), 0);
        for k in 0..b.slots.len() {
            if self.rslot[k] || self.cr.lv.relays_slot(b, k as u32) {
                continue;
            }
            let al = (1u32 << b.slots[k].align_log2 as u32).max(ast::pick(self.a16[k], 16u32, 1u32));
            if al > self.max_align {
                self.max_align = al;
            }
            self.cr.lv.slot_al.set(k, al);
        }
        let mut at = self.cr.lv.place_slots(unsafe &*self.pkg, b, out, &mut self.slot_off);
        // The canary between the slots and the spills and saved registers above them.
        self.canary = -1;
        if self.prot {
            at = at + 7 & ~7u32;
            self.canary = at;
            at += 8;
        }
        self.cr.spill_base = at + 15 & ~15u32;
        self.cr.spill_top = 0;
    }

    // The entry block's parameters where the calling convention passes them.
    fn entry(self: &mut Self) {
        let b = self.cr.b();
        self.entering = true;
        if self.canary >= 0 {
            self.guard(S1);
            self.c.store(8, S1, x::at(x::RSP, self.canary as i32));
        }
        self.ret_stores();
        let np = b.pool[b.sig as usize];
        let ni = b.insts.len() as u32;
        let e0 = b.blocks[0].param_start;
        if (b.pool[b.sig as usize + 1] & SIG_VARIADIC) != 0 && self.win {
            // The four argument registers into their home area, which the stack arguments continue.
            for k in 0..4u32 {
                self.c.store(8, w64::gp_arg(k), x::at(self.fb, 16 + 8 * k as i32));
            }
        } else if (b.pool[b.sig as usize + 1] & SIG_VARIADIC) != 0 {
            // The register save area `va_arg` reads: the six integer argument registers, then xmm0..xmm7.
            let off = self.cr.slot_alloc(176, 16) as i32;
            self.save_off = off;
            for k in 0..6 {
                self.c.store(8, cc::gp_arg(k as u32), x::at(x::RSP, off + 8 * k));
            }
            for k in 0..8u32 {
                self.c.vstore(16, k as u8, x::at(x::RSP, off + 48 + 16 * k as i32));
            }
        }
        // A result in memory: the first argument register's pointer, which the return gives back in rax.
        let rt = b.pool[b.sig as usize + 2];
        if self.cr.self_lay.ret.kind == ab::L_SRET && (rt & AGG) == 0 && !self.sret_keep {
            self.sret_off = self.cr.slot_alloc(8, 8);
            self.c.store(8, self.arg(0), x::at(x::RSP, self.sret_off as i32));
        }
        // No parameter's home takes a register another one arrives in; the argument registers no
        // parameter arrives in may be homes.
        if self.cr.self_lay.ret.kind == ab::L_SRET {
            self.cr.lock |= bit(self.arg(0));
        }
        for k in 0..np {
            let loc = self.cr.self_lay.locs[k as usize];
            if loc.kind == ab::L_REG || loc.kind == ab::L_REF_REG {
                for q in 0..loc.n as u32 {
                    let pa = self.cr.self_lay.parts[(loc.p0 + q) as usize];
                    self.cr.lock |= bit(pa.reg + ast::pick(pa.v, V0, 0));
                }
            }
        }
        for k in 0..np {
            let x = ni + e0 + k;
            let pt = b.pool[(b.sig + 3 + k) as usize];
            let loc = self.cr.self_lay.locs[k as usize];
            let t = self.cr.xty(x);
            let agg = (pt & AGG) != 0;
            if loc.kind == ab::L_STACK {
                // An aggregate's address, or the value (a memory value in place) in the caller's memory.
                let home = ast::pick(agg, H_FPADDR, H_ARG);
                self.cr.va.index_mut(x as usize).home = home;
                self.cr.va.index_mut(x as usize).off = (16 + loc.off) as i32;
            } else if loc.kind == ab::L_REF_STACK || loc.kind == ab::L_REF_REG {
                // A pointer to the caller's copy: an aggregate's address, or a memory value copied into
                // its slot (through r11 when the pointer is on the stack).
                let mut r = S1;
                if loc.kind == ab::L_REF_REG {
                    r = self.cr.self_lay.parts[loc.p0 as usize].reg;
                } else if agg {
                    self.cr.va.index_mut(x as usize).home = H_ARG;
                    self.cr.va.index_mut(x as usize).off = (16 + loc.off) as i32;
                    continue;
                } else {
                    self.c.load(8, false, S1, x::at(self.fb, 16 + loc.off as i32));
                }
                if agg {
                    self.entry_reg(x, r);
                } else if self.in_reg(t) {
                    // A vector loaded into its home, else a register it spills from.
                    if self.cr.lv.uses[x as usize] != 0 {
                        let mut f = self.seg_take(x);
                        if f == NOREG {
                            f = self.alloc(true);
                            self.cr.set_owner(f, x);
                            self.cr.va.index_mut(x as usize).reg = f;
                            self.cr.va.index_mut(x as usize).dirty = true;
                        }
                        self.cr.lock |= bit(f);
                        self.c.vload(type_bytes(t, self.cr.ptr), f - V0, x::at(r, 0));
                    }
                } else if self.cr.stored_only(x) {
                    // In the caller's memory, as whole stores alone read it (`place::Core::stored_only`):
                    // each copies from there; its address in a slot of its own (`H_REF`).
                    let off = self.cr.slot_alloc(8, 8);
                    self.c.store(8, r, x::at(x::RSP, off as i32));
                    self.cr.va.index_mut(x as usize).home = H_REF;
                    self.cr.va.index_mut(x as usize).off = off as i32;
                } else {
                    let sz = type_bytes(t, self.cr.ptr);
                    let off = self.cr.slot_alloc(sz, 16);
                    self.copy_mem(x::RSP, off, r, 0, sz);
                    self.cr.va.index_mut(x as usize).home = H_SLOT;
                    self.cr.va.index_mut(x as usize).off = off as i32;
                }
            } else if agg && (self.cr.va[x as usize].home == H_PASSED || self.parts_taken(x, loc)) {
                continue;
            } else if agg || in_mem(t) && !self.cr.self_lay.whole_vreg(loc, t) {
                // Register parts into a slot: the aggregate's memory, or the memory value.
                let (size, _) = ab::size_align(b, pt, self.cr.ptr);
                let off = self.cr.slot_alloc(size + 7 & ~7u32, 16);
                for q in 0..loc.n as u32 {
                    let pa = self.cr.self_lay.parts[(loc.p0 + q) as usize];
                    self.store_part(pa, x::RSP, off as i64 + pa.off as i64);
                }
                self.cr.va.index_mut(x as usize).home = ast::pick(agg, H_SPADDR, H_SLOT);
                self.cr.va.index_mut(x as usize).off = off as i32;
            } else {
                let pa = self.cr.self_lay.parts[loc.p0 as usize];
                self.entry_reg(x, preg(pa));
            }
        }
        if (rt & AGG) != 0 {
            let x = ni + e0 + np;
            if self.cr.self_lay.ret.kind == ab::L_SRET {
                self.entry_reg(x, self.arg(0));
            } else if !self.cr.ret_moved() {
                let (size, _) = ab::size_align(b, rt, self.cr.ptr);
                let off = self.cr.slot_alloc(size + 7 & ~7u32, 16);
                self.cr.va.index_mut(x as usize).home = H_SPADDR;
                self.cr.va.index_mut(x as usize).off = off as i32;
            }
        }
        self.slot_aliases();
        self.cr.lock = 0;
        self.entering = false;
    }

    // `salias` and `ret_load`, once the entry parameters have their homes.
    fn slot_aliases(self: &mut Self) {
        let b = self.cr.b();
        let ni = b.insts.len() as u32;
        fill(&mut self.salias, b.slots.len(), NONE);
        fill(&mut self.sahome, b.slots.len(), 0);
        self.into_store = NONE;
        self.ret_load = NONE;
        let e0 = b.blocks[0];
        for q in e0.param_start..e0.param_start + e0.param_len as u32 {
            let x = ni + q;
            let h = self.cr.va[x as usize].home;
            if in_mem(self.cr.xty(x)) && !self.in_reg(self.cr.xty(x)) && (h == H_REF || h == H_ARG) {
                let s = self.cr.slot_alias(x);
                if s != NONE && self.salias[s as usize] == NONE {
                    self.salias.set(s as usize, x);
                    self.sahome.set(s as usize, h as u64 << 32 | (self.cr.va[x as usize].off as u32) as u64);
                }
            }
        }
        let rt = b.pool[b.sig as usize + 2];
        if self.cr.self_lay.ret.kind == ab::L_SRET && (rt & AGG) == 0 {
            let (s, l) = self.cr.result_slot();
            if s != NONE && self.salias[s as usize] == NONE && !self.in_reg(b.insts[l as usize].ty) {
                self.salias.set(s as usize, SLOT_RET);
                self.ret_load = l;
            }
        }
    }

    // The base register and offset of byte `off` of slot `s` whose bytes are other memory (`salias`): the
    // parameter's home (through r11 for the caller's memory), or the result memory (its register, else
    // r11 from its slot).
    fn slot_mem(self: &mut Self, s: u32, off: i64) (u8, i64) {
        let x = self.salias[s as usize];
        if x == SLOT_RET {
            if self.sret_keep {
                return (self.arg(0), off);
            }
            self.c.load(8, false, S1, x::at(x::RSP, self.sret_off as i32));
            return (S1, off);
        }
        // The parameter's home as it arrived: its range may have ended (it lends the slot its bytes).
        let h = self.sahome[s as usize];
        let o = ((h as u32) as i32) as i64;
        if (h >> 32) as u8 == H_REF {
            self.c.load(8, false, S1, x::at(x::RSP, o as i32));
            return (S1, off);
        }
        return (self.fb, o + off);
    }

    // Whether the aggregate parameter `x`, passed in registers (`loc`), is read only by loads of the entry
    // block that each read one part whole, before any instruction that may call (which writes the argument
    // registers): each load then takes its part's register (`taken`), and the aggregate needs no memory.
    fn parts_taken(self: &mut Self, x: u32, loc: ab::ALoc) bool {
        let mark = self.taken.len();
        if !place::parts_taken(
            self.cr.b(),
            &self.cr.lv,
            &self.cr.self_lay,
            self.cr.ptr,
            Gen::clobbers,
            x,
            loc,
            &mut self.taken,
            &mut self.cr.uses,
        ) {
            return false;
        }
        for q in mark..self.taken.len() {
            let i = self.taken[q] as u32;
            let part = (self.taken[q] >> 32) as u32;
            let pa = self.cr.self_lay.parts[(loc.p0 + (part & ~place::SPAN)) as usize];
            if (part & place::SPAN) != 0 {
                // Two 8-byte vector parts as one vector in the first's register (`punpcklqdq`).
                let p1 = self.cr.self_lay.parts[(loc.p0 + (part & ~place::SPAN) + 1) as usize];
                self.c.sse_rr(0x66, 0x0F6C, pa.reg, p1.reg);
            }
            self.entry_reg(i, preg(pa));
        }
        return true;
    }

    // The aggregate parameters whose one use is an argument of a call (no intrinsic) that takes it by
    // value in registers of the same parts (`place::parts_passed`): that call takes the parts from the
    // registers they arrive in, held until it (`pin`, in `fixed_busy`; `plan_homes` leaves the
    // instructions before it room), and the parameter (`H_PASSED`) takes no memory.
    fn pass_parts(self: &mut Self) {
        let b = self.cr.b();
        self.pin = 0;
        fill(&mut self.pin_reg, self.cr.self_lay.parts.len(), NOREG);
        let ni = b.insts.len() as u32;
        let e0 = b.blocks[0].param_start;
        for k in 0..b.pool[b.sig as usize] {
            let pl = self.cr.self_lay.locs[k as usize];
            let x = ni + e0 + k;
            if (b.pool[(b.sig + 3 + k) as usize] & AGG) == 0 || pl.kind != ab::L_REG {
                continue;
            }
            let i = place::parts_passed(b, &self.cr.lv, Gen::clobbers, x, &mut self.cr.uses);
            if i == NONE {
                continue;
            }
            let t = b.insts[i as usize];
            if t.op == O_CALL && self.intrinsic(t.a).len() != 0 {
                continue;
            }
            // A thread-local address before it that calls `__tls_get_addr` (`tls_call`) takes the registers too.
            let mut gd = false;
            for q in b.blocks[0].start..i {
                gd = gd || self.tls_call(b.insts[q as usize]);
            }
            if gd {
                continue;
            }
            self.call_layout(t);
            let mut same = false;
            for j in 0..b.pool[t.b as usize] {
                let cl = self.cr.lay.locs[j as usize];
                if b.pool[(t.c + j) as usize] != (VPARAM | e0 + k) || (b.pool[(t.b + 3 + j) as usize] & AGG) == 0 || cl.kind != ab::L_REG || cl.n != pl.n {
                    continue;
                }
                same = true;
                for p in 0..pl.n as u32 {
                    let pa = self.cr.lay.parts[(cl.p0 + p) as usize];
                    let ps = self.cr.self_lay.parts[(pl.p0 + p) as usize];
                    same = same && pa.off == ps.off && pa.size == ps.size && pa.v == ps.v;
                }
            }
            // At most 4 general registers held: an instruction before the call may need 8 of the 12 (`need`).
            let mut gp = (self.pin & self.xalloc).count_ones() as u32;
            for p in pl.p0..pl.p0 + pl.n as u32 {
                gp += (!self.cr.self_lay.parts[p as usize].v) as u32;
            }
            if !same || gp > 4 {
                continue;
            }
            for p in pl.p0..pl.p0 + pl.n as u32 {
                let ps = self.cr.self_lay.parts[p as usize];
                let r = ps.reg + ast::pick(ps.v, V0, 0);
                self.pin_reg[p as usize] = r;
                self.pin |= bit(r);
            }
            self.cr.va.index_mut(x as usize).home = H_PASSED;
            self.cr.va.index_mut(x as usize).off = k as i32;
        }
        self.cr.fixed_busy |= self.pin;
    }

    // Parameter value index `x` arrives in register `r`.
    fn entry_reg(self: &mut Self, x: u32, r: u8) {
        if self.cr.lv.uses[x as usize] == 0 {
            return;
        }
        let t = self.cr.xty(x);
        // A load that takes its part's register moves to the plan's at its place (`settle`): that register
        // may hold another value until then.
        let f = if x as usize < self.cr.b().insts.len() {
            NOREG
        } else {
            self.seg_take(x)
        };
        if f != NOREG {
            self.move_reg(t, f, r);
            return;
        }
        self.cr.set_owner(r, x);
        let va = self.cr.va.index_mut(x as usize);
        va.reg = r;
        va.dirty = true;
    }

    // Compile the block at layout position `q`.
    fn block(self: &mut Self, q: u32) bool {
        // The late edges' stubs at the first place no block falls into, once their targets are compiled.
        if !self.stubs_out && self.ends_jump(q) && self.cr.late_ready(q) {
            self.late_stubs();
        }
        self.cr.pos = q;
        self.chain_x = NONE;
        self.btest_x = NONE;
        let k = self.cr.lv.order[q as usize];
        let b = self.cr.b();
        self.blk_at[k as usize] = self.c.len();
        // The plan's registers of this block are homes through it: no temporary takes one.
        self.cr.fixed_busy = self.cr.fixed_busy & self.pin | self.cr.lv.bmask[q as usize];
        if !self.continues(q) {
            let mut m = self.cr.held;
            // Each step clears one register's bit: at most 64 steps.
            while m != 0 {
                let r = m.trailing_zeros() as u8;
                m &= m - 1;
                let x = self.cr.owner[r as usize];
                if self.cr.va[x as usize].home != H_FIXED {
                    self.cr.va.index_mut(x as usize).reg = NOREG;
                    self.cr.va.index_mut(x as usize).dirty = false;
                    self.cr.set_owner(r, NONE);
                }
            }
            self.cr.join_in(q, k);
        }
        if self.cr.lv.segd.len() != 0 {
            self.seg_block(q, k);
        }
        // A late edge's target: its parameters' homes, for its stub.
        for j in 0..self.cr.lv.late.len() {
            if b.edge_target(self.cr.lv.late[j] as u32) == k {
                let bk = b.blocks[k as usize];
                for p in bk.param_start..bk.param_start + bk.param_len as u32 {
                    let x = b.insts.len() as u32 + p;
                    self.late_va.push((x, self.cr.va[x as usize]));
                }
                break;
            }
        }
        let bk = b.blocks[k as usize];
        // The registers the one edge into the block took values out of (`left`) hold them still, when the
        // block's start left no code.
        if self.c.len() == self.blk_at[k as usize] {
            let mut any = false;
            for j in 0..self.left.len() {
                let (lk, r, x) = self.left[j];
                if lk != k {
                    continue;
                }
                if !any {
                    fill(&mut self.arrived, 16, NONE);
                    any = true;
                }
                self.arrived[r as usize] = x;
            }
            if any {
                self.arr_at = self.c.len();
                self.arr_blk = k;
            }
        }
        let dbg = unsafe (*self.pkg).debug;
        // The registers a rare block's call saved and left saved for the call right after it (`keeps_saved`).
        let mut kept: usize = 0;
        for i in bk.start..bk.start + bk.len {
            if kept != 0 && !self.keeps_saved(i) {
                self.restore_scratch(kept);
                kept = 0;
            }
            if dbg {
                place::row(&mut self.rows, self.c.len(), b.locs[i as usize]);
            }
            self.ist = self.c.len();
            self.begin_inst(i);
            if self.fused != NONE {
                if i == self.fused {
                    self.fused = NONE;
                }
                self.end_inst();
                continue;
            }
            // The saves write no register: what the registers hold stands (`left_in`).
            let fresh = self.c.len() == self.arr_at;
            let saved = if kept != 0 {
                kept
            } else {
                self.save_scratch(i)
            };
            kept = 0;
            if fresh {
                self.arr_at = self.c.len();
            }
            if !self.inst(i) {
                return false;
            }
            if saved != 0 && self.rarec[i as usize] && i + 1 < bk.start + bk.len && self.rarec[i as usize + 1] {
                kept = saved;
            } else {
                self.restore_scratch(saved);
            }
            self.end_inst();
        }
        // The values whose range ends here.
        for j in self.cr.ends_at[q as usize]..self.cr.ends_at[q as usize + 1] {
            let x = self.cr.ends[j as usize];
            if self.cr.va[x as usize].reg != NOREG || self.cr.va[x as usize].home == H_SLOT || self.cr.va[x as usize].home == H_FIXED {
                self.cr.release(x);
            }
        }
        return true;
    }

    // Whether the block at position `q` keeps the register state: its only predecessor is the block
    // before it in the layout.
    const fn continues(self: &Self, q: u32) bool {
        return self.cr.lv.continues(self.cr.b(), q);
    }

    // Before a block's branch: every value live into a successor that does not keep the register state
    // is in its home. A value is live into the block at position `s` when its range holds `s` and starts
    // before it.
    fn spill_live_out(self: &mut Self) {
        let b = self.cr.b();
        let k = self.cr.lv.order[self.cr.pos as usize];
        let t = b.insts[(b.blocks[k as usize].start + b.blocks[k as usize].len - 1) as usize];
        let ne = edge_count(t);
        let mut m = self.cr.held;
        // Each step clears one register's bit: at most 64 steps.
        while m != 0 {
            let r = m.trailing_zeros() as u8;
            m &= m - 1;
            let x = self.cr.owner[r as usize];
            if !self.cr.va[x as usize].dirty || self.cr.lv.end[x as usize] <= self.cr.pos {
                continue;
            }
            let dp = self.cr.lv.pos[self.cr.lv.def_blk[x as usize] as usize];
            let mut need = false;
            for e in 0..ne {
                let sb = b.edge_target(edge_of(b, t, e));
                let sp = self.cr.lv.pos[sb as usize];
                if sp == self.cr.pos + 1 && self.continues(sp) {
                    continue;
                }
                need = need || dp < sp && sp <= self.cr.lv.end[x as usize];
            }
            if need {
                self.spill(x);
            }
        }
    }

    // The homes of the parameters terminator `t`'s edges write, chosen before its branch: what a home's
    // register held moves to its own home on every path.
    fn edge_homes(self: &mut Self, t: Inst) {
        let b = self.cr.b();
        let ni = b.insts.len() as u32;
        let ne = edge_count(t);
        for e in 0..ne {
            let ed = edge_of(b, t, e);
            // A late edge's target takes its homes at an edge after the loop.
            if self.cr.lv.late_index(self.cr.lv.order[self.cr.pos as usize], ed) != NONE {
                continue;
            }
            self.seg_edge(ed);
            let tb = b.blocks[b.edge_target(ed) as usize];
            for q in 0..tb.param_len as u32 {
                let x = ni + tb.param_start + q;
                self.param_home(x);
            }
        }
    }

    // The home of block parameter value index `x`, chosen at the first edge into its block: the plan's
    // register, else a stack slot.
    fn param_home(self: &mut Self, x: u32) {
        // The plan's register, which the edges write: its block's start binds the parameter. A temporary
        // that lives on leaves it first.
        if self.cr.lv.seg_val(x) {
            let s = self.cr.lv.seg_of(x, self.cr.lv.pos[self.cr.lv.def_blk[x as usize] as usize]);
            if s != NONE {
                if !self.cr.stubbing {
                    self.vacate_live(self.cr.seg_reg[s as usize]);
                }
                return;
            }
        }
        if self.cr.va[x as usize].home != H_NONE {
            return;
        }
        let t = self.cr.xty(x);
        let px = back_share(self.cr.b(), &self.cr.lv, &self.cr.va, x);
        if px != NONE {
            // The header parameter keeps the slot: its range holds this block's.
            let pva = self.cr.va[px as usize];
            let va = self.cr.va.index_mut(x as usize);
            va.home = pva.home;
            va.dirty = false;
            va.off = pva.off;
            self.cr.shared.push(x);
            return;
        }
        let n = type_bytes(t, self.cr.ptr);
        let off = self.cr.slot_alloc(n, type_align(t, self.cr.ptr));
        self.cr.va.index_mut(x as usize).home = H_SLOT;
        self.cr.va.index_mut(x as usize).off = off as i32;
    }

    // The location value index `x` is read from now.
    const fn loc_of(self: &Self, x: u32) Lc {
        return place::loc_of(&self.cr.va, x, x::RSP, self.fb);
    }

    // Move edge `e`'s arguments into its target's parameter homes. Shrink-wrapped, moves that write a
    // callee-saved register, from a block without the frame (an edge `entry_code` was not asked for), make
    // the try fail.
    fn edge_moves(self: &mut Self, e: u32) {
        if !self.edge_list(e) {
            return;
        }
        if !self.framing && self.frame_edge(e) && self.frame_moves() {
            self.shrink_bad = true;
        }
        resolve_moves(self);
    }

    // Whether edge `e` goes from a block without the frame into one that sets it up (`shrink`).
    const fn frame_edge(self: &Self, e: u32) bool {
        let k = self.cr.b().edge_target(e);
        return self.crosses(k) && self.cr.lv.after[k as usize];
    }

    // Whether a pending move (`mv`) needs the frame: it writes a callee-saved register, which the frame's
    // setup saves, or reads or writes the stack.
    const fn frame_moves(self: &Self) bool {
        let cs = self.xfix | ast::pick(self.win, VSAVE_WIN, 0u64);
        for i in 0..self.mv.len() {
            let m = self.mv[i];
            if m.src.kind == LC_MEM || m.dst.kind == LC_MEM || m.dst.kind == LC_REG && (bit(m.dst.reg) & cs) != 0 {
                return true;
            }
        }
        return false;
    }

    // Edge `e` into the framed code, when its moves need the frame (`frame_moves`): the moves and the jump
    // to its target, made now for the code that starts the framed code (`ec`, `entry_flush`): the edge's
    // branch goes there, through the frame's setup. That code's place as a block (`blk_at`); NONE when
    // the moves stay with the branch.
    fn entry_code(self: &mut Self, e: u32) u32 {
        if !self.frame_edge(e) || !self.edge_list(e) || !self.frame_moves() {
            return NONE;
        }
        let at = self.blk_at.len() as u32;
        self.blk_at.push(NONE);
        self.eat.push(self.ec.len());
        let code = replace(&mut self.c, replace(&mut self.ec, x::Code::new()));
        let nf = self.fix.len();
        let nr = self.rels.len();
        // The edge alone enters its target: a general register a move reads, and none writes, still
        // holds the moved value when the target starts (`left`).
        let k = self.cr.b().edge_target(e);
        if self.cr.lv.npred[k as usize] == 1 {
            for i in 0..self.mv.len() {
                let m = self.mv[i];
                let mut kept = m.src.kind == LC_REG && m.src.reg < 16 && m.dst.kind == LC_REG && m.dst.val != NONE;
                for j in 0..self.mv.len() {
                    kept = kept && !(self.mv[j].dst.kind == LC_REG && self.mv[j].dst.reg == m.src.reg);
                }
                if kept {
                    self.left.push((k, m.src.reg, m.dst.val));
                }
            }
        }
        self.framing = true;
        // This code runs after the branch read its condition and after the frame's setup: no flags to
        // keep, so a move zeroes by `xor`.
        let kf = self.keep_flags;
        self.keep_flags = false;
        resolve_moves(self);
        self.keep_flags = kf;
        self.goto(k, true);
        self.framing = false;
        for j in nf..self.fix.len() {
            self.efix.push(self.fix[j]);
        }
        self.fix.truncate(nf);
        for j in nr..self.rels.len() {
            self.erels.push(self.rels[j]);
        }
        self.rels.truncate(nr);
        self.ec = replace(&mut self.c, code);
        return at;
    }

    // The code edge `e`'s branch goes to in place of its target, as a block (`blk_at`): a late edge's stub
    // past the blocks (`lv::Live::late`), or the moves that wait for the frame (`entry_code`). NONE: its
    // target.
    fn stub_of(self: &mut Self, e: u32) u32 {
        let li = self.cr.lv.late_index(self.cr.lv.order[self.cr.pos as usize], e);
        if li != NONE {
            return self.cr.b().blocks.len() as u32 + li;
        }
        return self.entry_code(e);
    }

    // Edge `e`'s moves and the jump to its target (`force`: also when the target follows).
    fn edge_jump(self: &mut Self, e: u32, force: bool) {
        let s = self.entry_code(e);
        if s != NONE {
            self.goto(s, true);
            return;
        }
        self.edge_moves(e);
        self.goto(self.cr.b().edge_target(e), force);
    }

    // The pending moves (`mv`) of edge `e`: its arguments into its target's parameter homes, and the values
    // that enter a segment. Whether the edge may move.
    fn edge_list(self: &mut Self, e: u32) bool {
        let b = self.cr.b();
        let n = b.edge_nargs(e);
        if n == 0 && !self.cr.seg_enters(e) {
            return false;
        }
        let tb = b.blocks[b.edge_target(e) as usize];
        let ni = b.insts.len() as u32;
        self.mv.truncate(0);
        for q in 0..n {
            let px = ni + tb.param_start + q;
            self.param_home(px);
            let av = b.edge_arg(e, q);
            let ax = self.cr.vx(av);
            // Passed to itself, it stays, but a parameter with segments that is not where its block holds it.
            if ax == px && !self.cr.seg_moved(px) {
                continue;
            }
            let t = self.cr.xty(px);
            let pva = self.cr.pva(px);
            let dst = if pva.home == H_FIXED {
                Lc { kind: LC_REG, reg: pva.reg, off: 0, val: px }
            } else {
                Lc { kind: LC_MEM, reg: x::RSP, off: pva.off, val: px }
            };
            // A home the argument shares (`back_share`, `step_slot`) already holds it.
            let src = self.loc_of(ax);
            let ava = self.cr.va[ax as usize];
            if src.kind == dst.kind && src.reg == dst.reg && src.off == dst.off && src.kind != LC_VAL || dst.kind == LC_MEM && ava.home == H_SLOT && ava.off == dst.off && !ava.dirty {
                continue;
            }
            self.mv.push(
                Mv { src: src, dst: dst, v: is_v(t) || in_mem(t), bytes: type_bytes(t, self.cr.ptr), done: false },
            );
        }
        self.cr.seg_moves(e, x::RSP, self.fb, &mut self.mv);
        return true;
    }

    // The value of value index `x` (an instruction or a parameter).
    const fn xval(self: &Self, x: u32) Value {
        let ni = self.cr.b().insts.len() as u32;
        if x < ni {
            return x;
        }
        return VPARAM | x - ni;
    }

    // Copy `n` bytes from `sb` + `so` to `db` + `do` through r10 and xmm14.
    fn copy_mem(self: &mut Self, db: u8, do0: i64, sb: u8, so0: i64, n: u32) {
        let mut at: u32 = 0;
        if n > 128 && !self.keep_flags {
            // Past 128 bytes a loop over 16-byte chunks, its index in a scratch register counting up to 0,
            // then the rest.
            let ix = ast::pick(db == S1 || sb == S1, S0, S1);
            assert(ix != db && ix != sb, "x64gen: a copy between the two scratch registers");
            at = n & ~15u32;
            self.c.mov_ri(ix, (at as u64).wrapping_neg());
            let top = self.c.len();
            self.c.vload(16, self.vs0 - V0, x::ix(sb, ix, 0, (so0 + at as i64) as i32));
            self.c.vstore(16, self.vs0 - V0, x::ix(db, ix, 0, (do0 + at as i64) as i32));
            self.c.alu_ri(x::ADD, 8, ix, 16);
            self.c.jcc_back(x::CC_NE, top);
        }
        // Chunks of 16, 8, 4, 2 and 1 bytes: at most 128 / 16 + 4 steps.
        while at < n {
            let left = n - at;
            let step = chunk(left, 16);
            let sm = x::at(sb, (so0 + at as i64) as i32);
            let dm = x::at(db, (do0 + at as i64) as i32);
            if step == 16 {
                self.c.vload(16, self.vs0 - V0, sm);
                self.c.vstore(16, self.vs0 - V0, dm);
            } else {
                self.c.load(step, false, S0, sm);
                self.c.store(step, S0, dm);
            }
            at += step;
        }
    }

    // Store register part `pa` (an argument or result register) to memory at `base` + `off`.
    fn store_part(self: &mut Self, pa: ab::Part, base: u8, off: i64) {
        let m = x::at(base, off as i32);
        if pa.v {
            if pa.size == 32 {
                self.c.ymov(false, pa.reg, m);
            } else if pa.size == 64 {
                self.c.zmov(false, pa.reg, m);
            } else if pa.size <= 4 {
                self.c.vstore(4, pa.reg, m);
            } else if pa.size <= 8 {
                self.c.vstore(8, pa.reg, m);
            } else {
                self.c.vstore(16, pa.reg, m);
            }
            return;
        }
        self.store_bytes(pa.reg, base, off, pa.size);
    }

    // Load register part `pa` from memory at `base` + `off`.
    fn load_part(self: &mut Self, pa: ab::Part, base: u8, off: i64) {
        let m = x::at(base, off as i32);
        if pa.v {
            if pa.size == 32 {
                self.c.ymov(true, pa.reg, m);
            } else if pa.size == 64 {
                self.c.zmov(true, pa.reg, m);
            } else if pa.size <= 4 {
                self.c.vload(4, pa.reg, m);
            } else if pa.size <= 8 {
                self.c.vload(8, pa.reg, m);
            } else {
                self.c.vload(16, pa.reg, m);
            }
            return;
        }
        self.load_bytes(pa.reg, base, off, pa.size);
    }

    // Store the low `n` (1 to 8) bytes of register `r`; r10 holds the shifted pieces of an odd size.
    fn store_bytes(self: &mut Self, r: u8, base: u8, off: i64, n: u32) {
        if n == 1 || n == 2 || n == 4 || n == 8 {
            self.c.store(n, r, x::at(base, off as i32));
            return;
        }
        let mut at: u32 = 0;
        let mut src = r;
        // Pieces of 4, 2, then 1 bytes.
        for _ in 0..3 {
            let left = n - at;
            if left == 0 {
                break;
            }
            let step = chunk(left, 4);
            self.c.store(step, src, x::at(base, (off + at as i64) as i32));
            at += step;
            if at < n {
                if src != S0 {
                    self.c.mov_rr(8, S0, src);
                    src = S0;
                }
                self.c.shift_ri(x::SHR, 8, S0, 8 * step);
            }
        }
    }

    // Load `n` (1 to 8) bytes into register `r`, zero-extended; r10 holds the upper pieces of an odd size.
    fn load_bytes(self: &mut Self, r: u8, base: u8, off: i64, n: u32) {
        if n == 1 || n == 2 || n == 4 || n == 8 {
            self.c.load(n, false, r, x::at(base, off as i32));
            return;
        }
        let mut at: u32 = 0;
        // Pieces of 4, 2, then 1 bytes.
        for _ in 0..3 {
            let left = n - at;
            if left == 0 {
                break;
            }
            let step = chunk(left, 4);
            if at == 0 {
                self.c.load(step, false, r, x::at(base, off as i32));
            } else {
                self.c.load(step, false, S0, x::at(base, (off + at as i64) as i32));
                self.c.shift_ri(x::SHL, 8, S0, 8 * at);
                self.c.alu_rr(x::OR, 8, r, S0);
            }
            at += step;
        }
    }
}

// ---- Instructions ----

// The condition of integer comparison `c`.
const fn icond(c: u16) u32 {
    let cc: [u32; 10] = [x::CC_E, x::CC_NE, x::CC_L, x::CC_LE, x::CC_G, x::CC_GE, x::CC_B, x::CC_BE, x::CC_A, x::CC_AE];
    return cc[(c as usize).min(9)];
}

// The width in bytes of an integer operation on `bits`-bit values: 4 below 64 bits.
const fn wsz(bits: u32) u32 {
    return ast::pick(bits == 64, 8, 4);
}

extend Gen {
    // Compile instruction `i`. False (with `err`) when it is outside what the generator compiles.
    fn inst(self: &mut Self, i: u32) bool {
        let t = self.cr.b().insts[i as usize];
        let op = t.op;
        if self.cr.va[i as usize].home == H_REMAT {
            return true;
        }
        if self.cr.lv.seen(i) != i {
            return true; // its readers read its value (`lv::FOLD_VIEW`)
        }
        if op == O_FCONST {
            let r = self.def(i);
            self.fconst(r, t.ty == T_F64, t.b as u64 << 32 | t.a as u64);
            return true;
        }
        if op == O_ICONST {
            let r = self.def(i);
            self.mov_imm(r, t.b as u64 << 32 | t.a as u64, type_bytes(t.ty, 8));
            return true;
        }
        if (op == O_SPLAT || op == O_WCONST) && self.cr.lv.pfold[i as usize] {
            return true; // its shifts take it as an immediate (`lv::FOLD_VSHIMM`), its users read it (`lv::FOLD_VCMEM`)
        }
        if op == O_VEXTRACT && self.cr.lv.pfold[i as usize] {
            return true; // its splat reads the lane (`lv::FOLD_LANE`)
        }
        if (op == O_FADD || op == O_FSUB) && is_vec(t.ty) && self.cr.lv.pfold[i as usize] {
            return true; // its select computes it (`lv::FOLD_ADDSUB`)
        }
        if op == O_WCONST && self.in_reg(t.ty) {
            self.wconst_reg(i, t);
            return true;
        }
        if op == O_WCONST {
            let off = self.cr.mdef(i) as i32;
            // A word a sign-extended 32-bit immediate holds goes into memory as it is.
            for k in 0..t.b {
                let w = self.cr.b().words[(t.a + k) as usize];
                if w as i64 >= -0x80000000 && w as i64 <= 0x7FFFFFFF {
                    self.c.mov_mi(8, x::at(x::RSP, off + 8 * k as i32), w as i32);
                } else {
                    self.c.mov_ri(S0, w);
                    self.c.store(8, S0, x::at(x::RSP, off + 8 * k as i32));
                }
            }
            return true;
        }
        if op == O_SYMADDR && !self.tls_sym(t.a) {
            // An address a loop keeps in a register (`Live::loop_consts`).
            let rd = self.def(i);
            self.sym_addr(rd, t.a, t.b as i32);
            return true;
        }
        if op == O_SYMADDR && (self.win || self.tls_local(t.a)) {
            // A thread-local variable's address: from the thread's block.
            let rd = self.def(i);
            self.sym_addr(rd, t.a, t.b as i32);
            return true;
        }
        if op == O_SYMADDR {
            // A thread-local variable's address: through a call.
            self.spill_for_call();
            self.sym_addr(x::RAX, t.a, t.b as i32);
            self.result_in(i, x::RAX);
            return true;
        }
        if op == O_SPLAT {
            self.splat(i, t);
            return true;
        }
        if op == O_VCMP {
            self.vcmp(i, t);
            return true;
        }
        if op == O_VSEL {
            let (d, _) = self.cr.lv.addsub_parts(self.cr.b(), t);
            if d != VNONE && self.cr.lv.pfold[d as usize] {
                self.addsub(i, t, self.cr.b().insts[d as usize]);
            } else {
                self.vsel(i, t);
            }
            return true;
        }
        if op == O_VUNZIP {
            self.vunzip(i, t);
            return true;
        }
        if op == O_VZIPLO || op == O_VZIPHI {
            self.vzip(i, t);
            return true;
        }
        if op == O_VEXTRACT || op == O_VINSERT {
            self.vlane(i, t);
            return true;
        }
        if op == O_HTOF || op == O_FTOH {
            self.half_conv(i, t);
            return true;
        }
        // A sum with a carry (`lv::FOLD_ADC`): its folded sum computes nothing; it adds with the carry.
        if self.cr.lv.carry[i as usize] == lv::CARRY_PART {
            return true;
        }
        if self.cr.lv.carry[i as usize] == lv::CARRY_ADC || self.cr.lv.carry[i as usize] == lv::CARRY_ADCS {
            self.adc(i, t);
            return true;
        }
        if self.cr.lv.carry[i as usize] == lv::CARRY_JOIN {
            // Unless the next sum adds with it: the carry the flags hold.
            if !self.cr.lv.pfold[i as usize] {
                self.carry_set(i);
            }
            return true;
        }
        if op >= O_ADD && op <= O_NOT {
            let done = self.int_op(i, t);
            // A 32-bit operation clears the bits above.
            if t.ty == T_I32 && !self.cr.lv.pfold[i as usize] {
                self.cr.va.index_mut(i as usize).clean = true;
            }
            return done;
        }
        if op >= O_ADDO && op <= O_MULO {
            return self.ovf_op(i, t);
        }
        if op >= O_CLZ && op <= O_POPCNT {
            self.bit_count(i, t);
            return true;
        }
        if op == O_BSWAP {
            // 16 bits: the 32-bit reversal moves them to the top half.
            let bits = type_bits(t.ty, self.cr.ptr);
            let sz = wsz(bits.max(32));
            // A store reverses it (`lv::FOLD_MOVBE`).
            if self.cr.lv.pfold[i as usize] {
                return true;
            }
            // A load that folds in (`lv::FOLD_MOVBE`): MOVBE reads the memory.
            if self.ld_folded(t.a) {
                let lt = self.cr.b().insts[t.a as usize];
                let mut rs: u32 = NONE;
                let mut radd: i64 = 0;
                let m = self.mem_at(lt.a, lt.c as i32, &mut rs, &mut radd);
                let rd = self.def(i);
                self.c.movbe(false, sz, rd, m);
                self.mem_rel(rs, radd);
                return true;
            }
            let r = self.reg(t.a);
            let rd = self.def_over(i, t.a, r);
            if rd != r {
                self.c.mov_rr(sz, rd, r);
            }
            self.c.bswap(sz, rd);
            if bits == 16 {
                self.c.shift_ri(x::SHR, 4, rd, 16);
            }
            return true;
        }
        if op == O_ICMP {
            return self.icmp(i, t);
        }
        if op == O_FCMP && self.cr.lv.pfold[i as usize] {
            return true; // each select on it compares (`fsel`)
        }
        if op == O_FCMP {
            assert(!is_vec(self.cr.vt(t.a)), "x64gen: a vector comparison the verifier rejects");
            self.fcmp(i, t);
            return true;
        }
        if op == O_MULHU || op == O_MULHS {
            if is_vec(t.ty) {
                return self.vec_arith(i, t);
            }
            if i == self.mul_twin {
                return true; // the low half's `mul` gave it
            }
            let bits = type_bits(t.ty, self.cr.ptr);
            let sgn = op == O_MULHS;
            // The product commutes: a constant operand second.
            let mut kv: u64 = 0;
            let (va, vb) = if self.cr.const_of(t.a, &mut kv) {
                (t.b, t.a)
            } else {
                (t.a, t.b)
            };
            if bits == 64 && !sgn && self.cpu.bmi2 && self.twin_product(i, t, false) == NONE {
                self.mulx_high(i, va, vb);
                return true;
            }
            if bits == 64 {
                self.wide_mul(i, t, va, vb, NONE);
                let m = self.twin_product(i, t, false);
                if m != NONE {
                    self.result_in(m, x::RAX);
                    self.mul_twin = m;
                }
                return true;
            }
            // Fewer bits: the operands extended to 64 bits, their 64-bit product, shifted down; a constant
            // that a sign-extended 32-bit immediate holds as the immediate.
            let ra = self.reg(va);
            let kc = self.cr.const_of(vb, &mut kv);
            let k = if sgn {
                sign_extend(kv, bits) as u64
            } else {
                kv & (1u64 << bits as u64) - 1
            };
            let imm = kc && k as i64 >= -2147483648 && k as i64 <= 2147483647;
            let mut s: u8 = 0;
            if kc && !imm {
                // An unsigned constant from 2^31: a 32-bit move zero-extends it.
                s = self.tmp(false);
                self.mov_imm(s, k, 4);
            } else if !kc {
                let rb = self.reg(vb);
                s = self.tmp(false);
                self.c.ext(bits / 8, 8, sgn, s, rb);
            }
            let rd = self.def(i);
            self.c.ext(bits / 8, 8, sgn, rd, ra);
            if imm {
                self.c.imul_ri(8, rd, rd, k as i32);
            } else {
                self.c.imul_rr(8, rd, s);
            }
            self.c.shift_ri(ast::pick(sgn, x::SAR, x::SHR), 8, rd, bits);
            return true;
        }
        if op == O_FMA {
            // The addend in the result's register, then `a * b` added (vfmadd231, FMA3): the one instruction
            // reads its operands before it writes.
            let ra = self.reg(t.a);
            let rb = self.reg(t.b);
            let rc = self.reg(t.c);
            let rd = self.def_from(i, t.c, rc);
            self.c.vfma231(t.ty == T_F64, rd - V0, ra - V0, rb - V0);
            return true;
        }
        if op >= O_FADD && op <= O_FNEG || op == O_FSQRT {
            if is_vec(t.ty) {
                return self.vec_arith(i, t);
            }
            let d = t.ty == T_F64;
            let ra = self.reg(t.a);
            if op == O_FNEG {
                let rd = self.def_from(i, t.a, ra);
                self.fsign(d, false, rd);
                return true;
            }
            if op == O_FSQRT {
                let rd = self.def_from(i, t.a, ra);
                self.c.sse_rr(fpfx(d), 0x0F51, rd - V0, rd - V0);
                return true;
            }
            if self.ld_folded(t.b) {
                let lt = self.cr.b().insts[t.b as usize];
                let mut rs = NONE;
                let mut add: i64 = 0;
                let m = self.mem_at(lt.a, lt.c as i32, &mut rs, &mut add);
                let rd = self.def_from(i, t.a, ra);
                self.c.rm(fpfx(d), fop(op), false, rd - V0, m, false);
                self.mem_rel(rs, add);
                return true;
            }
            // A constant second operand in no register: read from its read-only data (`fconst`), no load first.
            if (t.b & (VPARAM | VFLAG)) == 0 && self.cr.b().insts[t.b as usize].op == O_FCONST && self.cr.va[t.b as usize].reg == NOREG {
                let c = self.cr.b().insts[t.b as usize];
                let bits = c.b as u64 << 32 | c.a as u64;
                if bits != 0 {
                    let rd = self.def_from(i, t.a, ra);
                    let k = self.const_sym([bits]);
                    self.c.rm(fpfx(d), fop(op), false, rd - V0, x::rip(), false);
                    self.reloc_rip(x::R_PC32, k, 0);
                    return true;
                }
            }
            let rb = self.reg(t.b);
            let rd = self.def_from(i, t.a, ra);
            self.c.sse_rr(fpfx(d), fop(op), rd - V0, rb - V0);
            return true;
        }
        if op >= O_SEXT && op <= O_INTTOPTR {
            return self.convert(i, t);
        }
        if op == O_PTRADD {
            return self.ptradd(i, t);
        }
        if op == O_LOAD {
            return self.load(i, t);
        }
        if op == O_STORE {
            return self.store(t);
        }
        if op == O_MEMCPY || op == O_MEMSET {
            return self.mem_block(i, t);
        }
        if op >= O_ALOAD && op <= O_FENCE {
            return self.atomic(i, t);
        }
        if op == O_SELECT {
            return self.select_op(i, t);
        }
        if op == O_RETADDR {
            let rd = self.def(i);
            self.c.load(8, false, rd, x::at(self.fb, 8));
            return true;
        }
        if op == O_CALL || op == O_CALLIND {
            return self.call(i, t);
        }
        if op == O_VOP {
            return self.vop(i, t);
        }
        if op == O_VSUMW {
            self.vsumw(i, t);
            return true;
        }
        if op == O_VDOT {
            self.vdot(i, t);
            return true;
        }
        if op == O_VMULW {
            self.vmulw(i, t);
            return true;
        }
        if op == O_VASTART {
            self.va_start(t);
            return true;
        }
        if op == O_VAARG {
            return self.va_arg(i, t);
        }
        if op == O_SYS {
            return self.sys(i, t);
        }
        if op == O_ASM {
            return self.asm_inst(i, t);
        }
        if op == O_VAEND {
            return true;
        }
        return self.terminator(i, t);
    }

    // Instruction `i`'s result arrives in register `r` (after a call or a fixed-register instruction): it
    // binds there, or moves to its callee-saved home.
    fn result_in(self: &mut Self, i: u32, r: u8) {
        let x = self.cr.vx(i);
        if !self.cr.live_on(x) {
            return;
        }
        if self.cr.va[x as usize].home == H_FIXED || self.homed(x) {
            let rd = self.def(i);
            self.move_reg(self.cr.vt(i), rd, r);
            return;
        }
        self.cr.bind(x, r);
    }

    // Store vector `v` to its home when its register holds what the home lacks.
    fn sync(self: &mut Self, v: Value) {
        if self.in_reg(self.cr.vt(v)) {
            self.spill(self.cr.vx(v));
        }
    }

    // Where memory value `v` is: a base register and offset; a vector whose register holds what its home
    // lacks is stored there first.
    fn mloc(self: &mut Self, v: Value) (u8, i64) {
        self.spill(self.cr.vx(v));
        let va = self.cr.va[self.cr.vx(v) as usize];
        if va.home == H_ARG {
            return (self.fb, va.off);
        }
        // In the caller's memory (`H_REF`): only a store reads it, whose address is in no scratch register.
        if va.home == H_REF {
            self.c.load(8, false, S1, x::at(x::RSP, va.off));
            return (S1, 0);
        }
        assert(va.home == H_SLOT, "x64gen: a memory value without a slot");
        return (x::RSP, va.off);
    }

    // The address `v` + `off` as a base register and an offset: a slot or frame address folds in.
    fn addr(self: &mut Self, v: Value, off: i64) (u8, i64) {
        // A slot whose bytes are other memory (`salias`).
        if (v & (VPARAM | VFLAG)) == 0 && self.cr.va[v as usize].home == H_REMAT && self.cr.va[v as usize].reg == NOREG && self.cr.b().insts[v as usize].op == O_SLOTADDR && self.salias[self.cr.b().insts[v as usize].a as usize] != NONE {
            return self.slot_mem(self.cr.b().insts[v as usize].a, off);
        }
        let (fr, base, at) = self.frame_addr(v);
        if fr {
            return (base, at + off);
        }
        return (self.reg(v), off);
    }

    // Whether address `v` is a slot or frame address no register holds (`addr`'s folds), with the frame's
    // register and the offset; else false, r11 and 0 (the caller puts `v` there).
    const fn frame_addr(self: &Self, v: Value) (bool, u8, i64) {
        let va = self.cr.va[self.cr.vx(v) as usize];
        if va.home == H_SPADDR {
            return (true, x::RSP, va.off);
        }
        if va.home == H_FPADDR {
            return (true, self.fb, va.off);
        }
        if va.home == H_REMAT && va.reg == NOREG && (v & (VPARAM | VFLAG)) == 0 {
            let it = self.cr.b().insts[v as usize];
            if it.op == O_SLOTADDR && self.salias[it.a as usize] == NONE {
                return (true, x::RSP, self.slot_off[it.a as usize]);
            }
        }
        return (false, S1, 0);
    }

    // The memory operand of a `bytes`-byte access at `v` + `off`: RIP-relative for a defined data
    // symbol whose address is recomputed at each use (its relocation's symbol and addend in `rs`, `radd`,
    // NONE otherwise), else a base and a displacement.
    fn mem_at(self: &mut Self, v: Value, off: i64, rs: &mut u32, radd: &mut i64) x::Mem {
        *rs = NONE;
        if (v & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[v as usize] {
            // A folded address (`Live::fold`): its base, and its index scaled by 1 or the access's size.
            let p = self.cr.b().insts[v as usize];
            let rb = self.reg(p.a);
            let ri = self.reg(p.b);
            return x::ix(rb, ri, scale_of(p).trailing_zeros() as u8, off as i32);
        }
        if (v & (VPARAM | VFLAG)) == 0 && self.cr.va[v as usize].home == H_REMAT && self.cr.va[v as usize].reg == NOREG {
            let it = self.cr.b().insts[v as usize];
            if it.op == O_SYMADDR {
                let p = unsafe &*self.pkg;
                let ps = p.syms[self.cr.b().syms[it.a as usize] as usize];
                if ps.kind == SK_DATA && !ps.ext && p.defines(self.cr.b().syms[it.a as usize]) && !(p.pic && ps.linkage == SL_GLOBAL) {
                    *rs = self.osym_of(it.a);
                    *radd = (it.b as i32) as i64 + off;
                    return x::rip();
                }
            }
        }
        let (base, o) = self.addr(v, off);
        return x::at(base, o as i32);
    }

    // The relocation a RIP-relative access (`mem_at`) needs, once its instruction is written.
    fn mem_rel(self: &mut Self, rs: u32, radd: i64) {
        if rs != NONE {
            self.reloc_rip(x::R_PC32, rs, radd);
        }
    }

    // Value `v` (an integer of `bits` bits, 8 or 16) in a register extended to 32 bits.
    fn ext(self: &mut Self, v: Value, signed: bool, bits: u32) u8 {
        let r = self.reg(v);
        let xv = self.cr.vx(v);
        if !signed && self.cr.va[xv as usize].clean && !self.cr.narrow(v) {
            return r;
        }
        // A value in the plan's register in the block that defines it is extended in place, once for
        // every reader after this one: each comes through here, and the value stays extended where the
        // plan moves it (`place::Core::seg_in`; its stack home is read back extended).
        let va = self.cr.va[xv as usize];
        if !signed && va.home == H_FIXED && va.reg == r && self.cr.lv.def_blk[xv as usize] == self.cr.lv.order[self.cr.pos as usize] && !self.cr.narrow(
            v,
        ) {
            self.c.ext(bits / 8, 4, false, r, r);
            self.cr.va.index_mut(xv as usize).clean = true;
            return r;
        }
        let d = self.tmp(false);
        self.c.ext(bits / 8, 4, signed, d, r);
        return d;
    }

    // Whether the next instruction of the block reads value `v` (its only use) as a condition: a `br` or
    // a `select`.
    const fn fusable(self: &Self, i: u32, v: Value) bool {
        let xv = self.cr.vx(v);
        if self.cr.lv.uses[xv as usize] != 1 {
            return false;
        }
        return self.cr.next_reads(i, v);
    }

    // The result of comparison instruction `i` is condition `cc` (with `cc2` NONE), or `cc` and (`and2`)
    // or `cc2`: left in the flags for the next instruction, or set into the value's register.
    fn cond_value(self: &mut Self, i: u32, cc: u32, cc2: u32, and2: bool) {
        if cc2 == NONE && self.fusable(i, i) {
            self.cond = Cond { inst: self.cr.vx(i), cc: cc };
            return;
        }
        self.keep_flags = true;
        let raw = self.raw;
        self.raw = false;
        let z = self.zeroed;
        self.zeroed = NOREG;
        let rd = if z != NOREG {
            z
        } else {
            self.def_cmp(i)
        };
        let held = self.held_end == self.c.len();
        self.c.setcc(cc, rd);
        if cc2 != NONE {
            self.c.setcc(cc2, S1);
            self.c.alu_rr(ast::pick(and2, x::AND, x::OR), 1, rd, S1);
        }
        if !raw && (z == NOREG || !self.zx) {
            self.c.ext(1, 4, false, rd, rd);
        }
        self.cr.va.index_mut(i as usize).clean = !raw;
        if held && cc2 == NONE {
            self.held_end = self.c.len();
        }
        if cc2 == NONE && self.cr.next_reads(i, i) {
            // The value has other uses; the branch or select after reads the flags all the same.
            self.cond = Cond { inst: self.cr.vx(i), cc: cc };
        }
    }

    // The register for comparison `i`'s result when none was zeroed before it: the one the next instruction
    // takes it in (`next_reg`, through `def`), else its first operand's, which the comparison read, when
    // that dies here (`def_over`), else `def`'s.
    fn def_cmp(self: &mut Self, i: u32) u8 {
        let t = self.cr.b().insts[i as usize];
        if t.op == O_ICMP && t.a != VNONE && (t.a & VFLAG) == 0 && self.next_reg(i) == NOREG {
            let ra = self.cr.va[self.cr.vx(t.a) as usize].reg;
            if ra != NOREG {
                return self.def_over(i, t.a, ra);
            }
        }
        return self.def(i);
    }

    fn icmp(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true; // each select or branch on it compares (`folded_cmp`)
        }
        let ty = self.cr.vt(t.a);
        assert(!is_vec(ty), "x64gen: a vector comparison the verifier rejects");
        if ty == T_I128 {
            return self.icmp128(i, t);
        }
        // Read as a byte alone (`bytes_only`): `setcc` with no register zeroed nor extension after.
        let raw = !self.fusable(i, i) && self.bytes_only(i, BYTES_DEPTH);
        let zi = ast::pick(self.fusable(i, i) || raw, NONE, i);
        let cc = self.compare(t, zi);
        self.raw = raw;
        self.cond_value(i, cc, NONE, false);
        return true;
    }

    // Whether every read of value `i` is in its block and takes the low byte alone: an 8-bit `and`, `or`
    // or `xor` with a comparison (two zeroings for at most one extension of the result) or whose own reads
    // do so (within `depth` of them), a return, a branch on it, a select's condition, a byte store of it.
    fn bytes_only(self: &Self, i: u32, depth: u32) bool {
        let b = self.cr.b();
        let k = self.cr.lv.def_blk[i as usize];
        if self.cr.lv.end[i as usize] != self.cr.lv.pos[k as usize] {
            return false;
        }
        let bk = b.blocks[k as usize];
        for j in i + 1..bk.start + bk.len {
            let t = b.insts[j as usize];
            let us = self.cr.lv.uses_of(j);
            let mut reads = false;
            for q in 0..us.len() {
                reads = reads || us[q] == i;
            }
            if !reads {
                continue;
            }
            let other = ast::pick(t.a == i, t.b, t.a);
            let logic = (t.op == O_AND || t.op == O_OR || t.op == O_XOR) && t.ty == T_I8;
            let ok = logic && other != i && ((other & (VPARAM | VFLAG)) == 0 && b.insts[other as usize].op == O_ICMP || depth != 0 && self.bytes_only(
                j,
                depth - 1,
            )) || t.op == O_RET || t.op == O_BR && t.a == i && !self.edge_reads(t, i) || t.op == O_SELECT && t.a == i && t.b != i && t.c != i || t.op == O_STORE && t.b == i && t.a != i;
            if !ok {
                return false;
            }
        }
        return true;
    }

    // Whether an edge of branch `t` passes value `v`.
    const fn edge_reads(self: &Self, t: Inst, v: u32) bool {
        let b = self.cr.b();
        for e in [t.b, t.c] {
            for q in 0..b.edge_nargs(e) {
                if self.cr.lv.arg(b, e, q) == v {
                    return true;
                }
            }
        }
        return false;
    }

    // The flags of the comparison condition value `v` folds into its select or branch (`lv::FOLD_CMP`),
    // set here and kept; NONE when it does not fold. A comparison an earlier select of the block made,
    // with no write of the flags since, is not made again.
    fn folded_cmp(self: &mut Self, v: Value) u32 {
        if (v & (VPARAM | VFLAG)) != 0 || !self.cr.lv.pfold[v as usize] {
            return NONE;
        }
        if self.btest_x != self.cr.vx(v) || !self.flags_kept() {
            self.btest_cc = self.compare(self.cr.b().insts[v as usize], NONE);
            self.btest_x = self.cr.vx(v);
            self.btest_end = self.c.len();
        }
        self.keep_flags = true;
        return self.btest_cc;
    }

    // Comparison `t` of integers of at most 64 bits into the flags: its condition. A folded `and` compared
    // with 0 is a test (`lv::FOLD_TST`; a narrow one's mask is within its width, so 32 bits test it). For
    // value `zi` (NONE: none) the register it is set in is zeroed before the compare (`zeroed`): `setcc`
    // then writes its low byte with no extension after.
    fn compare(self: &mut Self, t: Inst, zi: u32) u32 {
        self.zeroed = NOREG;
        if self.ld_folded(t.a) || self.ld_folded(t.b) {
            return self.compare_mem(t, zi);
        }
        let ty = self.cr.vt(t.a);
        let bits = type_bits(ty, self.cr.ptr);
        let sz = bits / 8;
        if (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_VOP {
            // The `or` of a lane mask's lanes is 0 when no byte's sign bit is set: `pmovmskb`, `test`; of
            // another vector's when no bit is (`lv::FOLD_ANY_BITS`): `ptest`.
            let n = self.cr.b().insts[t.a as usize];
            let v = self.cr.b().pool[n.a as usize];
            let rv = self.vec_use(v, self.vs0) - V0;
            self.zero_for(zi, S0, NOREG);
            if !lane_mask(self.cr.b(), v, lv::MASK_DEPTH) {
                if type_bytes(self.cr.vt(v), 8) == 32 {
                    self.c.vex_rr(0x66, 2, 0x17, false, true, rv, 0, rv);
                } else {
                    self.c.sse_rr(0x66, 0x0F3817, rv, rv);
                }
                return icond(t.aux);
            }
            if type_bytes(self.cr.vt(v), 8) == 32 {
                self.c.vex_rr(0x66, 1, 0xD7, false, true, S0, 0, rv);
            } else {
                self.c.rr(0x66, 0x0FD7, false, S0, rv, false);
            }
            self.c.test_rr(4, S0, S0);
            return icond(t.aux);
        }
        if (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_AND {
            let n = self.cr.b().insts[t.a as usize];
            // `x & (x - 1)` or `x & -x` with the inner value folded (`lv::FOLD_BLS`): BLSR or BLSI into a
            // scratch register, whose zero flag the equality reads.
            let (kind, s, xv) = lv::bls_parts(self.cr.b(), n);
            if kind != 0 && self.folded(s) {
                let rx = self.reg(xv);
                self.zero_for(zi, rx, NOREG);
                let s0 = self.c.len();
                self.c.bls(kind, sz, S0, rx);
                self.reflag(s0);
                return icond(t.aux);
            }
            let ra = self.reg(n.a);
            let tz = ast::pick(bits < 32, 4u32, sz);
            let mut k: i32 = 0;
            let imm = self.imm32_of(n.b, bits.max(32), &mut k);
            let rb = if imm {
                NOREG
            } else {
                self.reg(n.b)
            };
            self.zero_for(zi, ra, rb);
            let s0 = self.c.len();
            if imm {
                self.c.test_ri(tz, ra, k as u32);
            } else {
                self.c.test_rr(tz, ra, rb);
            }
            self.reflag(s0);
            return icond(t.aux);
        }
        // A folded truncation's low bits are its source's (`lv::FOLD_TRUNC`), which the sized compare reads.
        let na = self.cr.narrow_src(t.a);
        let nb = self.cr.narrow_src(t.b);
        let mut k: i32 = 0;
        let imm = self.imm32_of(t.b, bits, &mut k);
        // An operand of 32 or 64 bits that only memory holds (a stack parameter, a spilled value): the
        // compare reads it there, as an operation does (`int_op`), and no register takes it.
        let mb = !imm && bits >= 32 && self.mem_home(nb) && !self.mem_home(na);
        if mb || !imm && bits >= 32 && self.mem_home(na) && !self.mem_home(nb) {
            let (m, o) = if mb {
                (nb, na)
            } else {
                (na, nb)
            };
            let ro = self.reg(o);
            let mv = self.cr.va[self.cr.vx(m) as usize];
            let at = x::at(ast::pick(mv.home == H_SLOT, x::RSP, self.fb), mv.off);
            self.zero_for(zi, ro, NOREG);
            if mb {
                self.c.alu_rm(x::CMP, sz, ro, at);
            } else {
                self.c.alu_mr(x::CMP, sz, at, ro);
            }
            self.cmp_at = NONE;
            self.held_end = NONE;
            return icond(t.aux);
        }
        let ra = self.reg(na);
        let rb = if imm {
            NOREG
        } else {
            self.reg(nb)
        };
        // The `add`, `sub`, `and`, `or` or `xor` just emitted set ZF from this register.
        let z = self.zf;
        if imm && k == 0 && (t.aux == C_EQ || t.aux == C_NE) && z.at == self.c.len() && z.pos == self.cr.pos && z.reg == ra && z.sz == sz {
            return icond(t.aux);
        }
        if self.held_end == self.c.len() && self.blk_at[self.cr.lv.order[self.cr.pos as usize] as usize] < self.held_end {
            if self.held_a == t.a && self.held_b == t.b {
                return icond(t.aux);
            }
            // The flags of the operands the other way.
            if self.held_a == t.b && self.held_b == t.a {
                return icond(mirror(t.aux));
            }
        }
        self.zero_for(zi, ra, rb);
        let s0 = self.c.len();
        if imm && k == 0 {
            self.c.test_rr(sz, ra, ra);
        } else if imm {
            self.c.alu_ri(x::CMP, sz, ra, k);
        } else {
            self.c.alu_rr(x::CMP, sz, ra, rb);
        }
        self.reflag(s0);
        self.held_a = t.a;
        self.held_b = t.b;
        self.held_end = self.c.len();
        return icond(t.aux);
    }

    // Whether only its home in memory holds scalar integer value `v`: a stack parameter or a spilled value.
    const fn mem_home(self: &Self, v: Value) bool {
        if (v & VFLAG) != 0 || v == VNONE {
            return false;
        }
        let va = self.cr.va[self.cr.vx(v) as usize];
        return va.reg == NOREG && (va.home == H_ARG || va.home == H_SLOT) && is_int(self.cr.vt(v)) && !in_mem(
            self.cr.vt(v),
        );
    }

    // Whether `v` is a load its use reads in memory (`lv::FOLD_LDOP`).
    const fn ld_folded(self: &Self, v: Value) bool {
        return (v & (VPARAM | VFLAG)) == 0 && v != VNONE && self.cr.lv.pfold[v as usize] && self.cr.b().insts[v as usize].op == O_LOAD;
    }

    // `compare` of `t` with an operand load folded (`lv::FOLD_LDOP`): the memory against the other operand
    // (an immediate or a register), or a register against the memory.
    fn compare_mem(self: &mut Self, t: Inst, zi: u32) u32 {
        let bits = type_bits(self.cr.vt(t.a), self.cr.ptr);
        let sz = bits / 8;
        let fa = self.ld_folded(t.a);
        let (l, o) = if fa {
            (t.a, t.b)
        } else {
            (t.b, t.a)
        };
        let lt = self.cr.b().insts[l as usize];
        let mut k: i32 = 0;
        let imm = fa && self.imm32_of(o, bits, &mut k);
        let ro = if imm {
            NOREG
        } else {
            self.reg(o)
        };
        let mut rs: u32 = NONE;
        let mut radd: i64 = 0;
        let m = self.mem_at(lt.a, lt.c as i32, &mut rs, &mut radd);
        self.zero_for(zi, m.base, ro);
        if imm {
            self.c.alu_mi(x::CMP, sz, m, k);
        } else if fa {
            self.c.alu_mr(x::CMP, sz, m, ro);
        } else {
            self.c.alu_rm(x::CMP, sz, ro, m);
        }
        self.mem_rel(rs, radd);
        // No later compare reuses these flags by its bytes (`reflag`): a relocation may differ.
        self.cmp_at = NONE;
        self.held_end = NONE;
        return icond(t.aux);
    }

    // Value `zi`'s register (NONE: none), defined before the compare that sets it, its operands in `ra`
    // and `rb` already: zeroed when it holds neither (`zeroed`, `zx`).
    fn zero_for(self: &mut Self, zi: u32, ra: u8, rb: u8) {
        if zi != NONE {
            let rd = self.def(zi);
            self.zx = rd != ra && rd != rb;
            if self.zx {
                self.c.alu_rr(x::XOR, 4, rd, rd);
            }
            self.zeroed = rd;
        }
    }

    // The compare just written from code byte `s0` on, at the start of a block whose one predecessor ends
    // with the same compare and a conditional jump (to elsewhere, falling through here): the flags hold its
    // result already, so it goes.
    fn reflag(self: &mut Self, s0: u32) {
        let k = self.cr.lv.order[self.cr.pos as usize];
        let n = self.c.len() - s0;
        let nf = self.fix.len();
        let last = self.cmp_at;
        self.cmp_at = s0;
        if self.blk_at[k as usize] != s0 || self.cr.lv.npred[k as usize] != 1 || nf == 0 || (self.fix[nf - 1] >> 32) as u32 + 4 != s0 || last == NONE || last + n + 6 != s0 {
            return;
        }
        if self.c.b[s0 as usize - 6] != 0x0F || (self.c.b[s0 as usize - 5] & 0xF0) != 0x80 {
            return;
        }
        for q in 0..n {
            if self.c.b[(s0 - 6 - n + q) as usize] != self.c.b[(s0 + q) as usize] {
                return;
            }
        }
        self.cut(s0 as usize);
    }

    // A float comparison: `ucomis` sets ZF, PF and CF; `<` and `<=` compare the operands swapped.
    fn fcmp(self: &mut Self, i: u32, t: Inst) {
        let d = self.cr.vt(t.a) == T_F64;
        let ra = self.reg(t.a);
        let rb = self.reg(t.b);
        let c = t.aux;
        let swap = c == C_OLT || c == C_OLE;
        let (p, q) = if swap {
            (rb, ra)
        } else {
            (ra, rb)
        };
        self.c.sse_rr(ast::pick(d, 0x66u32, 0u32), 0x0F2E, p - V0, q - V0);
        if c == C_OEQ {
            self.cond_value(i, x::CC_E, x::CC_NP, true);
        } else if c == C_UNE {
            self.cond_value(i, x::CC_NE, x::CC_P, false);
        } else if c == C_OGT || c == C_OLT {
            self.cond_value(i, x::CC_A, NONE, false);
        } else if c == C_OGE || c == C_OLE {
            self.cond_value(i, x::CC_AE, NONE, false);
        } else if c == C_UNO {
            self.cond_value(i, x::CC_P, NONE, false);
        } else if c == C_ONE {
            self.cond_value(i, x::CC_NE, NONE, false);
        } else {
            self.cond_value(i, x::CC_E, NONE, false);
        }
    }

    // An i128 comparison: equality by XOR, order by a 128-bit subtraction (operands swapped for `>` and
    // `<=`).
    fn icmp128(self: &mut Self, i: u32, t: Inst) bool {
        let c = t.aux;
        let (lo_a, hi_a) = self.load128(t.a);
        let (bb, bo) = self.mloc(t.b);
        if c == C_EQ || c == C_NE {
            self.c.alu_rm(x::XOR, 8, lo_a, x::at(bb, bo as i32));
            self.c.alu_rm(x::XOR, 8, hi_a, x::at(bb, bo as i32 + 8));
            self.c.alu_rr(x::OR, 8, lo_a, hi_a);
            self.cond_value(i, icond(c), NONE, false);
            return true;
        }
        let swap = c == C_SGT || c == C_SLE || c == C_UGT || c == C_ULE;
        if swap {
            let (lo_b, hi_b) = self.load128(t.b);
            let (ab, ao) = self.mloc(t.a);
            self.c.alu_rm(x::CMP, 8, lo_b, x::at(ab, ao as i32));
            self.c.alu_rm(x::SBB, 8, hi_b, x::at(ab, ao as i32 + 8));
        } else {
            self.c.alu_rm(x::CMP, 8, lo_a, x::at(bb, bo as i32));
            self.c.alu_rm(x::SBB, 8, hi_a, x::at(bb, bo as i32 + 8));
        }
        let cc = if c == C_SLT || c == C_SGT {
            x::CC_L
        } else if c == C_SGE || c == C_SLE {
            x::CC_GE
        } else if c == C_ULT || c == C_UGT {
            x::CC_B
        } else {
            x::CC_AE
        };
        self.cond_value(i, cc, NONE, false);
        return true;
    }

    // Memory value `v` (an i128) into two temporaries: its low and high words.
    fn load128(self: &mut Self, v: Value) (u8, u8) {
        let lo = self.tmp(false);
        let hi = self.tmp(false);
        let (base, off) = self.mloc(v);
        self.c.load(8, false, lo, x::at(base, off as i32));
        self.c.load(8, false, hi, x::at(base, off as i32 + 8));
        return (lo, hi);
    }

    // Store two words as i128 instruction `i`'s value.
    fn store128(self: &mut Self, i: u32, lo: u8, hi: u8) {
        let off = self.cr.mdef(i) as i32;
        self.c.store(8, lo, x::at(x::RSP, off));
        self.c.store(8, hi, x::at(x::RSP, off + 8));
    }

    // clz: `lzcnt`, or the highest set bit's index (bsr), 0 counting the width; ctz: bsf, a bit set at the
    // width making 0 count it; popcnt: the bits summed in parallel (SSE2 has no POPCNT).
    fn bit_count(self: &mut Self, i: u32, t: Inst) {
        if self.cr.lv.pfold[i as usize] {
            return; // the bit length or top bit's index that reads it computes it (`lv::FOLD_BLEN`)
        }
        let bits = type_bits(t.ty, self.cr.ptr);
        let sz = wsz(bits);
        // ctz's bit set at the width hides the bits above it: no extension.
        let r = if bits < 32 && t.op != O_CTZ {
            self.ext(t.a, false, bits)
        } else {
            self.reg(t.a)
        };
        // A clz or popcnt reads its operand before it writes: the result may take a dying operand's register,
        // unless the next instruction takes it in one (`next_reg`). ctz's `tzcnt` presets a register of its
        // own.
        let rd = if t.op == O_CTZ || self.next_reg(i) != NOREG {
            self.def(i)
        } else {
            self.def_over(i, t.a, r)
        };
        // The count, at most the width, is `clean`.
        self.cr.va.index_mut(i as usize).clean = true;
        if t.op == O_POPCNT && self.cpu.popcnt {
            self.c.rr(0xF3, 0x0FB8, sz == 8, rd, r, false);
            return;
        }
        if t.op == O_POPCNT {
            self.popcount(rd, r, sz);
            return;
        }
        // An operand not 0 (`CNT_NONZERO`): bsf, or bsr and the flip to a count of zeros.
        if t.aux == CNT_NONZERO {
            self.c.bsx(t.op == O_CLZ, sz, rd, r);
            if t.op == O_CLZ {
                self.c.alu_ri(x::XOR, 4, rd, (bits - 1) as i32);
            }
            return;
        }
        // `tzcnt` (bsf with F3) into the width preset: the count where the processor has it, else bsf,
        // which every x86-64 processor makes keep the destination for 0 (as clang relies on).
        if t.op == O_CTZ && bits >= 32 && rd != r {
            self.c.mov_ri(rd, bits);
            self.c.rr(0xF3, 0x0FBC, sz == 8, rd, r, false);
            return;
        }
        if t.op == O_CTZ {
            let mut src = r;
            if bits < 32 {
                self.c.mov_rr(4, S0, r);
                self.c.alu_ri(x::OR, 4, S0, (1u32 << bits) as i32);
                src = S0;
            }
            self.c.bsx(false, sz, rd, src);
            if bits >= 32 {
                self.c.mov_ri(S1, bits);
                self.c.cmov(x::CC_E, sz, rd, S1);
            }
            return;
        }
        // `lzcnt` (F3 0F BD) where the processor has it (`Package.lzcnt`): of a narrow operand zero-extended
        // to 32 bits, less the bits above its width.
        if t.op == O_CLZ && self.cpu.lzcnt {
            self.c.rr(0xF3, 0x0FBD, sz == 8, rd, r, false);
            if bits < 32 {
                self.c.alu_ri(x::SUB, 4, rd, (32 - bits) as i32);
            }
            return;
        }
        // clz = (w - 1) ^ bsr for width w (a narrow operand zero-extended, its bsr below w), with bsr taken
        // as 2w - 1 for 0 (giving w).
        self.c.bsx(true, sz, rd, r);
        self.c.mov_ri(S1, 2 * bits - 1);
        self.c.cmov(x::CC_E, sz, rd, S1);
        self.c.alu_ri(x::XOR, 4, rd, (bits - 1) as i32);
    }

    // `rd` = the set bits of `r` (its low `sz` bytes, the upper zero for 4), through r10 and r11.
    fn popcount(self: &mut Self, rd: u8, r: u8, sz: u32) {
        if rd != r || sz < 8 {
            self.c.mov_rr(sz, rd, r);
        }
        self.c.mov_rr(8, S0, rd);
        self.c.shift_ri(x::SHR, 8, S0, 1);
        self.c.mov_ri(S1, 0x5555555555555555);
        self.c.alu_rr(x::AND, 8, S0, S1);
        self.c.alu_rr(x::SUB, 8, rd, S0);
        self.c.mov_ri(S1, 0x3333333333333333);
        self.c.mov_rr(8, S0, rd);
        self.c.alu_rr(x::AND, 8, S0, S1);
        self.c.shift_ri(x::SHR, 8, rd, 2);
        self.c.alu_rr(x::AND, 8, rd, S1);
        self.c.alu_rr(x::ADD, 8, rd, S0);
        self.c.mov_rr(8, S0, rd);
        self.c.shift_ri(x::SHR, 8, S0, 4);
        self.c.alu_rr(x::ADD, 8, rd, S0);
        self.c.mov_ri(S1, 0x0F0F0F0F0F0F0F0F);
        self.c.alu_rr(x::AND, 8, rd, S1);
        self.c.mov_ri(S1, 0x0101010101010101);
        self.c.imul_rr(8, rd, S1);
        self.c.shift_ri(x::SHR, 8, rd, 56);
    }

    fn int_op(self: &mut Self, i: u32, t: Inst) bool {
        let ty = t.ty;
        let op = t.op;
        if is_vec(ty) {
            return self.vec_arith(i, t);
        }
        if i == self.div_pair || i == self.div_mul || i == self.mul_twin {
            return true; // the division before it gave the remainder; the high half's `mul`, the product
        }
        // A 64-bit product whose high half comes later in the block: one `mul` gives both (rax, rdx).
        if op == O_MUL && ty == T_I64 && !self.cr.lv.pfold[i as usize] {
            let h = self.twin_product(i, t, true);
            if h != NONE {
                self.wide_mul(h, self.cr.b().insts[h as usize], t.a, t.b, i);
                self.result_in(i, x::RAX);
                self.mul_twin = h;
                return true;
            }
        }
        if self.cr.lv.pfold[i as usize] {
            return true; // its use computes it (`lv::FOLD_*`)
        }
        if ty == T_I128 {
            return self.int128(i, t);
        }
        let bits = type_bits(ty, self.cr.ptr);
        let sz = wsz(bits);
        let small = bits < 32;
        // The bit length, `width - clz(x)` with the count folded (`lv::FOLD_BLEN`): bsr + 1, or 0 for 0.
        if op == O_SUB && (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.cr.lv.pfold[t.b as usize] && self.cr.b().insts[t.b as usize].op == O_CLZ {
            let rx = self.reg(self.cr.b().insts[t.b as usize].a);
            let rd = self.def(i);
            if self.cr.b().insts[t.b as usize].aux == CNT_NONZERO {
                self.c.bsx(true, sz, rd, rx);
                self.c.alu_ri(x::ADD, 4, rd, 1);
                self.cr.va.index_mut(i as usize).clean = true;
                return true;
            }
            let src = if rd == rx {
                self.c.mov_rr(sz, S0, rx);
                S0
            } else {
                rx
            };
            self.c.bsx(true, sz, rd, src);
            self.c.alu_ri(x::ADD, 4, rd, 1);
            self.c.test_rr(sz, src, src);
            self.c.cmov(x::CC_E, sz, rd, src);
            self.cr.va.index_mut(i as usize).clean = true;
            return true;
        }
        // The top bit's index, `clz(x) ^ (width - 1)` with the count folded (`lv::FOLD_BLEN`): bsr, or
        // 2 * width - 1 for 0 (`bit_count`'s count of 0 xor `width - 1`).
        if op == O_XOR && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_CLZ {
            let rx = self.reg(self.cr.b().insts[t.a as usize].a);
            let rd = self.def(i);
            self.c.bsx(true, sz, rd, rx);
            if self.cr.b().insts[t.a as usize].aux != CNT_NONZERO {
                self.c.mov_ri(S1, 2 * bits - 1);
                self.c.cmov(x::CC_E, sz, rd, S1);
            }
            self.cr.va.index_mut(i as usize).clean = true;
            return true;
        }
        if op == O_NEG || op == O_NOT {
            let ra = self.reg(t.a);
            let rd = self.def_from(i, t.a, ra);
            self.c.unary(ast::pick(op == O_NEG, x::NEG, x::NOT), sz, rd);
            if op == O_NEG {
                self.zf = Zf { reg: rd, sz: sz, at: self.c.len(), pos: self.cr.pos };
            }
            return true;
        }
        // BMI1: `x & (x - 1)` BLSR, `x ^ (x - 1)` BLSMSK, `x & -x` BLSI with the inner value folded
        // (`lv::FOLD_BLS`); `!a & b` ANDN with the inversion folded (`lv::FOLD_ANDN`). The 32-bit forms for
        // narrower types: the bits above are no part of the value.
        // The result takes the source's register where a two-operand form would (`def_over`: the source's
        // last read, a loop's step), with no copy; ZF and SF follow the result, as after `and`.
        if self.cpu.bmi1 && (op == O_AND || op == O_XOR) {
            let (kind, s, xv) = lv::bls_parts(self.cr.b(), t);
            if kind != 0 && self.folded(s) {
                let rx = self.reg(xv);
                let rd = self.def_over(i, xv, rx);
                self.c.bls(kind, sz.max(4), rd, rx);
                if sz >= 4 {
                    self.zf = Zf { reg: rd, sz: sz, at: self.c.len(), pos: self.cr.pos };
                }
                return true;
            }
            let nv = lv::not_side(self.cr.b(), &self.cr.lv.pfold, t);
            if op == O_AND && nv != VNONE {
                let other = ast::pick(t.a == nv, t.b, t.a);
                let rn = self.reg(lv::inversion(self.cr.b(), nv));
                let ro = self.reg(other);
                let rd = self.def_over(i, other, ro);
                self.c.andn(sz.max(4), rd, rn, ro);
                if sz >= 4 {
                    self.zf = Zf { reg: rd, sz: sz, at: self.c.len(), pos: self.cr.pos };
                }
                return true;
            }
        }
        // A rotation whose shifts fold into it (`lv::FOLD_ROT`): ROL or ROR by an immediate or by cl, at the
        // type's own width (a narrow rotation reads the low bits alone).
        let rot = if self.folds_both(t) {
            lv::rotate_of(self.cr.b(), i)
        } else {
            lv::Rotation { x: VNONE, y: VNONE, amt: VNONE, src: VNONE, k: 0, right: false }
        };
        if rot.x != VNONE {
            let xv = rot.x;
            let amt = rot.amt;
            let kr = rot.k;
            let right = rot.right;
            if amt == VNONE && rot.y != xv {
                // A funnel shift: SHLD of `x` by `y`'s high bits.
                let ry = self.reg(rot.y);
                let ra = self.reg(xv);
                let rd = self.def_from(i, xv, ra);
                let src = if rd == ry {
                    self.c.mov_rr(bits / 8, S0, ry);
                    S0
                } else {
                    ry
                };
                self.c.shld_ri(bits / 8, rd, src, kr);
                return true;
            }
            if amt == VNONE && self.cpu.bmi2 && bits >= 32 {
                // BMI2 RORX: any destination, no flags; a left rotation by k is a right one by the rest.
                let ra = self.reg(xv);
                let rd = self.def(i);
                self.c.rorx(bits / 8, rd, ra, (bits - kr) % bits);
                return true;
            }
            if amt == VNONE {
                let ra = self.reg(xv);
                let rd = self.def_from(i, xv, ra);
                self.c.shift_ri(x::ROL, bits / 8, rd, kr);
                return true;
            }
            let n = lv::rot_amount(self.cr.b(), &self.cr.lv.pfold, rot);
            self.vacate(x::RCX);
            let ra = self.reg(xv);
            let rn = self.reg(n);
            self.c.mov_rr(4, x::RCX, rn);
            let rd = self.def_from(i, xv, ra);
            self.c.shift_cl(ast::pick(right, x::ROR, x::ROL), bits / 8, rd);
            return true;
        }
        // An operand load that folds into the operation (`lv::FOLD_LDOP`): the operation reads the memory
        // (the load second for a `sub`).
        if self.ld_folded(t.a) || self.ld_folded(t.b) {
            let (l, o) = if self.ld_folded(t.b) {
                (t.b, t.a)
            } else {
                (t.a, t.b)
            };
            let lt = self.cr.b().insts[l as usize];
            let ro = self.reg(o);
            let mut rs: u32 = NONE;
            let mut radd: i64 = 0;
            let m = self.mem_at(lt.a, lt.c as i32, &mut rs, &mut radd);
            let rd = self.def_over(i, o, ro);
            if rd != ro {
                self.move_reg(t.ty, rd, ro);
            }
            if op == O_MUL {
                self.c.imul_rm(sz, rd, m);
                self.mem_rel(rs, radd);
                return true;
            }
            self.c.alu_rm(alu_of(op), sz, rd, m);
            self.mem_rel(rs, radd);
            self.zf = Zf { reg: rd, sz: sz, at: self.c.len(), pos: self.cr.pos };
            return true;
        }
        // A sum (an `or` of disjoint bits too) whose shifted index or inner sum folds into it
        // (`lv::FOLD_LEA`): one `lea`.
        if (op == O_ADD || op == O_SUB || lv::is_sum_or(self.cr.b(), t)) && (self.folded(t.a) || self.folded(t.b)) {
            let f = lv::lea_of(self.cr.b(), &self.cr.lv.pfold, i);
            self.lea_sum(i, sz, f);
            return true;
        }
        // A field of a folded right shift (`lv::FOLD_UBFX`): bits 8 to 15 of rax..rbx by `movzx` of the
        // high byte register (no REX prefix, so into one of the first 8 registers); else a copy shifted
        // down, masked by `and` (a 32-bit immediate) or by a shift up and down. Before the memory operand
        // forms below: the shift has no register.
        if op == O_AND && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_LSHR {
            let s = self.cr.b().insts[t.a as usize];
            let mut sh: u64 = 0;
            let _ = self.cr.const_of(s.b, &mut sh);
            let mut km: u64 = 0;
            let _ = self.cr.const_of(t.b, &mut km);
            let m = if bits >= 64 {
                km
            } else {
                km & (1u64 << bits as u64) - 1
            };
            let w = (m + 1).trailing_zeros() as u32;
            let fz = bits.max(32) / 8;
            let rs = self.reg(s.a);
            if sh == 8 && w == 8 && rs < 4 {
                let rd = self.def(i);
                if rd < 8 {
                    self.c.byte(0x0F);
                    self.c.byte(0xB6);
                    self.c.byte(0xC0 | rd as u32 << 3 | rs as u32 + 4);
                    self.cr.va.index_mut(i as usize).clean = true;
                    return true;
                }
                self.move_reg(t.ty, rd, rs);
                self.c.shift_ri(x::SHR, fz, rd, 8);
                self.c.ext(1, 4, false, rd, rd);
                self.cr.va.index_mut(i as usize).clean = true;
                return true;
            }
            let rd = self.def_from(i, s.a, rs);
            if w < 32 {
                self.c.shift_ri(x::SHR, fz, rd, sh as u32);
                self.c.alu_ri(x::AND, 4, rd, m as i32);
            } else {
                self.c.shift_ri(x::SHL, fz, rd, fz * 8 - sh as u32 - w);
                self.c.shift_ri(x::SHR, fz, rd, fz * 8 - w);
            }
            self.cr.va.index_mut(i as usize).clean = true;
            return true;
        }
        let alu = op == O_ADD || op == O_SUB || op == O_AND || op == O_OR || op == O_XOR;
        let mut k: i32 = 0;
        let kc = self.imm32_of(t.b, bits, &mut k);
        let mut z: u64 = 0;
        if op == O_SUB && self.cr.const_of(t.a, &mut z) && z == 0 {
            // 0 - x: a negation.
            let rx = self.reg(t.b);
            let rd = self.def_from(i, t.b, rx);
            self.c.unary(x::NEG, sz, rd);
            self.zf = Zf { reg: rd, sz: sz, at: self.c.len(), pos: self.cr.pos };
            return true;
        }
        // The top bit of 64 added, subtracted or flipped, which no 32-bit immediate holds: `btc` flips it
        // (LLVM's lowering), no move of the constant.
        if (op == O_ADD || op == O_SUB || op == O_XOR) && bits == 64 && self.cr.const_of(t.b, &mut z) && z == 1u64 << 63 {
            let ra = self.reg(t.a);
            let rd = self.def_over(i, t.a, ra);
            if rd != ra {
                self.move_reg(t.ty, rd, ra);
            }
            self.c.btc_ri(rd, 63);
            self.cr.va.index_mut(i as usize).clean = false;
            return true;
        }
        if alu {
            let aop = alu_of(op);
            // An operand that only memory holds (a stack parameter, a spilled value): the operation reads it
            // there (the second one of a `sub`).
            let mb = !kc && !small && self.mem_home(t.b);
            if mb || !kc && !small && op != O_SUB && self.mem_home(t.a) {
                let (m, o) = if mb {
                    (t.b, t.a)
                } else {
                    (t.a, t.b)
                };
                let ro = self.reg(o);
                let rd = self.def_over(i, o, ro);
                if rd != ro {
                    self.move_reg(t.ty, rd, ro);
                }
                let mv = self.cr.va[self.cr.vx(m) as usize];
                self.c.alu_rm(aop, sz, rd, x::at(ast::pick(mv.home == H_SLOT, x::RSP, self.fb), mv.off));
                self.zf = Zf { reg: rd, sz: sz, at: self.c.len(), pos: self.cr.pos };
                self.cr.va.index_mut(i as usize).clean = bits == 32;
                return true;
            }
            let mut ra = self.reg(t.a);
            // A sum whose first operand stays live, or whose result the next instruction wants in another
            // register (a return's, an argument's, a jump's parameter's, `next_reg`): `lea` writes that
            // register, where `add` would take a copy first or after.
            if kc {
                let sum = op == O_ADD || op == O_SUB && k != -2147483648;
                // An `and` of the low 8 or 16 bits is a `movzx`, which writes any register too.
                let zx = op == O_AND && (k == 0xFF || k == 0xFFFF);
                let n = if sum || zx {
                    self.next_reg(i)
                } else {
                    NOREG
                };
                let rd = if n != NOREG && n != ra {
                    self.def(i)
                } else {
                    self.def_over(i, t.a, ra)
                };
                if rd != ra && zx {
                    let w: u32 = ast::pick(k == 0xFF, 1, 2);
                    self.c.ext(w, 4, false, rd, ra);
                    self.cr.va.index_mut(i as usize).clean = true;
                    return true;
                }
                // A 32-bit operation clears the bits above (`lv::FOLD_ZX32`).
                if rd != ra && sum {
                    self.lea_to(
                        sz,
                        rd,
                        x::at(
                            ra,
                            if op == O_SUB {
                                -k
                            } else {
                                k
                            },
                        ),
                    );
                    self.cr.va.index_mut(i as usize).clean = bits == 32;
                    return true;
                }
                if rd != ra {
                    self.move_reg(t.ty, rd, ra);
                }
                self.c.alu_ri(aop, sz, rd, k);
                self.zf = Zf { reg: rd, sz: sz, at: self.c.len(), pos: self.cr.pos };
                self.cr.va.index_mut(i as usize).clean = bits == 32;
                return true;
            }
            let mut rb = self.reg(t.b);
            // An `and` of a value whose bits above the type are 0, an `or` or `xor` of two: so are the
            // result's.
            let ca = self.cr.va[self.cr.vx(t.a) as usize].clean && !self.cr.narrow(t.a);
            let cb = self.cr.va[self.cr.vx(t.b) as usize].clean && !self.cr.narrow(t.b);
            let mut a = t.a;
            if op != O_SUB && self.swaps(i, t.b, ra, rb) {
                a = t.b;
                rb = ra;
                ra = self.reg(t.b);
            }
            // A sum the next instruction wants in a register of neither operand (`next_reg`): `lea` there.
            let n = if op == O_ADD {
                self.next_reg(i)
            } else {
                NOREG
            };
            let rd = if n != NOREG && n != ra && n != rb {
                self.def(i)
            } else {
                self.def_over(i, a, ra)
            };
            if rd != ra && op == O_ADD {
                self.lea_to(sz, rd, x::ix(ra, rb, 0, 0));
                self.cr.va.index_mut(i as usize).clean = bits == 32;
                return true;
            }
            if rd != ra {
                self.move_reg(t.ty, rd, ra);
            }
            self.c.alu_rr(aop, sz, rd, rb);
            self.zf = Zf { reg: rd, sz: sz, at: self.c.len(), pos: self.cr.pos };
            self.cr.va.index_mut(i as usize).clean = bits == 32;
            if op == O_SUB && !small {
                // Its flags are a compare's of its operands (`compare`).
                self.held_a = t.a;
                self.held_b = t.b;
                self.held_end = self.c.len();
            }
            if small && (op == O_AND && (ca || cb) || (op == O_OR || op == O_XOR) && ca && cb) {
                self.cr.va.index_mut(i as usize).clean = true;
            }
            return true;
        }
        if op == O_MUL {
            let mut ra = self.reg(t.a);
            if kc && self.mul_const(i, t.a, sz, ra, k) {
                return true;
            }
            if kc {
                let rd = self.def(i);
                self.c.imul_ri(sz, rd, ra, k);
                return true;
            }
            let mut rb = self.reg(t.b);
            let mut a = t.a;
            if self.swaps(i, t.b, ra, rb) {
                a = t.b;
                rb = ra;
                ra = self.reg(t.b);
            }
            let rd = self.def_from(i, a, ra);
            self.c.imul_rr(sz, rd, rb);
            return true;
        }
        if op == O_SHL || op == O_LSHR || op == O_ASHR {
            let sop = if op == O_SHL {
                x::SHL
            } else if op == O_LSHR {
                x::SHR
            } else {
                x::SAR
            };
            let mut kk: u64 = 0;
            if self.cr.const_of(t.b, &mut kk) && kk < bits as u64 {
                // A field of 8, 16 or 32 bits that a folded left shift by `l` and this shift extract
                // (`lv::FOLD_XBFX_EXT`): `shr` by `kk - l`, then `movsx`/`movzx` into the register the next
                // instruction wants.
                let ta = t.a;
                if op != O_SHL && (ta & (VPARAM | VFLAG)) == 0 && ta != VNONE && self.cr.lv.pfold[ta as usize] && self.cr.b().insts[ta as usize].op == O_SHL {
                    let s = self.cr.b().insts[ta as usize];
                    let mut l: u64 = 0;
                    let _ = self.cr.const_of(s.b, &mut l);
                    let w = bits - kk as u32;
                    let rs = self.reg(s.a);
                    let n = self.next_reg(i);
                    let rd = if n != NOREG && n != rs {
                        self.def(i)
                    } else {
                        self.def_over(i, s.a, rs)
                    };
                    // The shift over a source that dies here, else over the result's register.
                    let mut from = rs;
                    if kk > l {
                        if rd != rs && !self.dies_here(s.a) {
                            self.move_reg(t.ty, rd, rs);
                            from = rd;
                        }
                        self.c.shift_ri(x::SHR, sz, from, (kk - l) as u32);
                    }
                    if w == 32 && op == O_LSHR {
                        self.c.mov_rr(4, rd, from);
                    } else {
                        self.c.ext(w / 8, sz, op == O_ASHR, rd, from);
                    }
                    return true;
                }
                let src = lv::shl_source(self.cr.b(), &self.cr.lv.pfold, t.a);
                let ra = self.reg(src);
                // The bits above a narrow type stay 0 after a right shift of the value extended by zeros, and
                // after a left shift of a zero extension that fits the type (`lv::shl_fits`).
                let fits = op == O_SHL && self.cr.va[self.cr.vx(src) as usize].clean && !self.cr.narrow(src) && lv::shl_fits(
                    self.cr.b(),
                    t,
                    kk,
                );
                let rd = if small && op != O_SHL {
                    let r = self.def(i);
                    self.c.ext(bits / 8, 4, op == O_ASHR, r, ra);
                    r
                } else {
                    self.def_from(i, src, ra)
                };
                self.c.shift_ri(sop, sz, rd, kk as u32);
                if small && (op == O_LSHR || fits) {
                    self.cr.va.index_mut(i as usize).clean = true;
                }
                return true;
            }
            let amt = lv::shift_amount(self.cr.b(), &self.cr.lv.pfold, t.b);
            // BMI2: SHLX, SHRX, SARX take the count in any register and write no flags; a narrow value
            // extends first, as for cl.
            if self.cpu.bmi2 {
                let ra = self.reg(t.a);
                let rb = self.reg(amt);
                let rd = self.def(i);
                let src = if small && op != O_SHL {
                    self.c.ext(bits / 8, 4, op == O_ASHR, S0, ra);
                    S0
                } else {
                    ra
                };
                self.c.shiftx(sop, sz.max(4), rd, src, rb);
                return true;
            }
            // A count in rcx already stays there.
            if self.cr.owner[x::RCX as usize] == self.cr.vx(amt) {
                self.cr.lock |= bit(x::RCX);
            } else {
                self.vacate(x::RCX);
            }
            let ra = self.reg(t.a);
            let rb = self.reg(amt);
            if rb != x::RCX {
                self.c.mov_rr(4, x::RCX, rb);
            }
            let rd = if small && op != O_SHL {
                let r = self.def(i);
                self.c.ext(bits / 8, 4, op == O_ASHR, r, ra);
                r
            } else {
                self.def_from(i, t.a, ra)
            };
            self.c.shift_cl(sop, sz, rd);
            return true;
        }
        // Division and remainder: rdx:rax by a register; a narrow dividend extends into rax, a narrow
        // divisor into S1.
        let sgn = op == O_SDIV || op == O_SREM;
        self.vacate(x::RAX);
        self.vacate(x::RDX);
        let ra = self.reg(t.a);
        let mut rb = self.reg(t.b);
        if small {
            self.c.ext(bits / 8, 4, sgn, x::RAX, ra);
            self.c.ext(bits / 8, 4, sgn, S1, rb);
            rb = S1;
        } else {
            self.c.mov_rr(sz, x::RAX, ra);
        }
        if sgn {
            self.c.cqo(sz);
        } else {
            self.c.alu_rr(x::XOR, 4, x::RDX, x::RDX);
        }
        self.c.unary(ast::pick(sgn, x::IDIV, x::DIV), sz, rb);
        let quot = op == O_SDIV || op == O_UDIV;
        self.result_in(i, ast::pick(quot, x::RAX, x::RDX));
        // The remainder `a - q * b` (`lir::opt`'s form of `a % b` beside `a / b`) later in the block, its
        // product read by the difference alone: rdx, which the division gave (its product is no code).
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
        let end = (bk.start + bk.len - 1).min(i + 1 + DIV_REACH);
        if quot {
            for m in i + 1..end {
                let u = b.insts[m as usize];
                if u.op != O_MUL || u.ty != t.ty || !(u.a == i && u.b == t.b || u.b == i && u.a == t.b) || self.cr.lv.uses[self.cr.vx(
                    m,
                ) as usize] != 1 || self.cr.lv.pfold[m as usize] {
                    continue;
                }
                for s in m + 1..end {
                    let w = b.insts[s as usize];
                    if w.op == O_SUB && w.a == t.a && w.b == m && !self.cr.lv.pfold[s as usize] {
                        self.result_in(s, x::RDX);
                        self.div_mul = m;
                        self.div_pair = s;
                        break;
                    }
                }
                break;
            }
        }
        return true;
    }

    // rdx:rax = the 128-bit product of `va0` and `vb0` (`t`: signed for O_MULHS), its high half instruction
    // `i`'s, in rdx, at the low half `lo` when not NONE (`twin_product`: `i` comes later, no code).
    fn wide_mul(self: &mut Self, i: u32, t: Inst, va0: Value, vb0: Value, lo: u32) {
        let sgn = t.op == O_MULHS;
        // MUL or IMUL: rdx:rax = rax * the operand, the second operand put in rax; an operand rax
        // holds is that one, and stays there when it dies here (at `lo`: `i`'s reads alone are left). A load
        // that folds into it (`lv::Live::wide_load`) is the operand, read in memory.
        let folded = self.ld_folded(va0) || self.ld_folded(vb0);
        let (va, vb) = if folded && self.ld_folded(va0) {
            (va0, vb0)
        } else if folded {
            (vb0, va0)
        } else if self.cr.va[self.cr.vx(va0) as usize].reg == x::RAX {
            (vb0, va0)
        } else {
            (va0, vb0)
        };
        let xb = self.cr.vx(vb);
        let left = (t.a == vb) as u32 + (t.b == vb) as u32;
        let stays = self.cr.va[xb as usize].reg == x::RAX && (!self.cr.live_on(xb) || lo != NONE && self.cr.lv.uses[xb as usize] == left);
        if stays {
            self.cr.lock |= bit(x::RAX);
        } else {
            self.vacate(x::RAX);
        }
        self.vacate(x::RDX);
        let ext = ast::pick(sgn, x::IMUL1, x::MUL);
        if folded {
            if !stays {
                self.materialize(vb, x::RAX);
                self.cr.lock |= bit(x::RAX) | bit(x::RDX);
            }
            let lt = self.cr.b().insts[va as usize];
            let mut rs: u32 = NONE;
            let mut radd: i64 = 0;
            let m = self.mem_at(lt.a, lt.c as i32, &mut rs, &mut radd);
            self.c.rm(0, 0xF7, true, ext as u8, m, false);
            self.mem_rel(rs, radd);
        } else {
            let ra = self.reg(va);
            if !stays {
                self.materialize(vb, x::RAX);
            }
            self.c.unary(ext, 8, ra);
        }
        if stays {
            self.cr.va.index_mut(xb as usize).reg = NOREG;
            self.cr.va.index_mut(xb as usize).dirty = false;
            self.cr.set_owner(x::RAX, NONE);
        }
        self.result_in(i, x::RDX);
    }

    // BMI2 MULX: the high half of 64-bit unsigned product `i` of `va0` and `vb0` without its low half: rdx
    // takes one operand (one rdx holds already), the other is a register or a load that folds in
    // (`lv::Live::wide_load`); the result in any register, no flags, rax untouched.
    fn mulx_high(self: &mut Self, i: u32, va0: Value, vb0: Value) {
        let (vm, vd) = if self.ld_folded(va0) {
            (va0, vb0)
        } else if self.ld_folded(vb0) || self.cr.va[self.cr.vx(vb0) as usize].reg == x::RDX {
            (vb0, va0)
        } else {
            (va0, vb0)
        };
        if self.cr.va[self.cr.vx(vd) as usize].reg == x::RDX {
            self.cr.lock |= bit(x::RDX);
        } else {
            self.vacate(x::RDX);
            self.materialize(vd, x::RDX);
            self.cr.lock |= bit(x::RDX);
        }
        if self.ld_folded(vm) {
            let lt = self.cr.b().insts[vm as usize];
            let mut rs: u32 = NONE;
            let mut radd: i64 = 0;
            let m = self.mem_at(lt.a, lt.c as i32, &mut rs, &mut radd);
            let rd = self.def(i);
            self.c.mulx_m(rd, rd, m);
            self.mem_rel(rs, radd);
            return;
        }
        let rm = self.reg(vm);
        let rd = self.def(i);
        self.c.mulx(rd, rd, rm);
    }

    // The other half of 64-bit product `i` (`t`) later in its block, within DIV_REACH instructions: its high
    // half (`O_MULHU` or `O_MULHS`) when `high`, else its low half (`O_MUL`), of the same operands, computed
    // on its own (no fold) and read. NONE for none.
    const fn twin_product(self: &Self, i: u32, t: Inst, high: bool) u32 {
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
        let end = (bk.start + bk.len - 1).min(i + 1 + DIV_REACH);
        for m in i + 1..end {
            let u = b.insts[m as usize];
            let kind = if high {
                u.op == O_MULHU || u.op == O_MULHS
            } else {
                u.op == O_MUL
            };
            if kind && u.ty == T_I64 && (u.a == t.a && u.b == t.b || u.a == t.b && u.b == t.a) && !self.cr.lv.pfold[m as usize] && self.cr.lv.uses[self.cr.vx(
                m,
            ) as usize] != 0 {
                return m;
            }
        }
        return NONE;
    }

    // i128 arithmetic on two-word memory values; division and remainder call compiler-rt. A join of two
    // words (`lv::FOLD_PAIR`) stores them.
    fn int128(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        let (wl, wh) = lv::pair_join(self.cr.b(), &self.cr.lv.pfold, i);
        if wl != VNONE {
            let rl = self.reg(wl);
            let rh = self.reg(wh);
            self.store128(i, rl, rh);
            return true;
        }
        if op >= O_SDIV && op <= O_UREM {
            let name = if op == O_SDIV {
                "__divti3"
            } else if op == O_UDIV {
                "__udivti3"
            } else if op == O_SREM {
                "__modti3"
            } else {
                "__umodti3"
            };
            return self.rt_call128(i, name, t.a, t.b);
        }
        if op == O_MUL {
            // lo = low(al * bl); hi = high(al * bl) + al * bh + ah * bl.
            self.vacate(x::RAX);
            self.vacate(x::RDX);
            let (ab, ao) = self.mloc(t.a);
            let (bb, bo) = self.mloc(t.b);
            let h = self.tmp(false);
            self.c.load(8, false, x::RAX, x::at(ab, ao as i32));
            self.c.load(8, false, h, x::at(bb, bo as i32 + 8));
            self.c.imul_rr(8, h, x::RAX);
            self.c.load(8, false, S0, x::at(ab, ao as i32 + 8));
            self.c.rm(0, 0x0FAF, true, S0, x::at(bb, bo as i32), false);
            self.c.alu_rr(x::ADD, 8, h, S0);
            self.c.rm(0, 0xF7, true, x::MUL as u8, x::at(bb, bo as i32), false);
            self.c.alu_rr(x::ADD, 8, x::RDX, h);
            self.store128(i, x::RAX, x::RDX);
            return true;
        }
        if op == O_SHL || op == O_LSHR || op == O_ASHR {
            self.vacate(x::RCX);
            let (al, ah) = self.load128(t.a);
            let (nb, no) = self.mloc(t.b);
            self.c.load(4, false, x::RCX, x::at(nb, no as i32));
            self.shift128(op, al, ah);
            self.store128(i, al, ah);
            return true;
        }
        let (al, ah) = self.load128(t.a);
        if op == O_NEG {
            self.c.unary(x::NEG, 8, al);
            self.c.alu_ri(x::ADC, 8, ah, 0);
            self.c.unary(x::NEG, 8, ah);
            self.store128(i, al, ah);
            return true;
        }
        if op == O_NOT {
            self.c.unary(x::NOT, 8, al);
            self.c.unary(x::NOT, 8, ah);
            self.store128(i, al, ah);
            return true;
        }
        let (bb, bo) = self.mloc(t.b);
        let (lo_op, hi_op) = if op == O_ADD {
            (x::ADD, x::ADC)
        } else if op == O_SUB {
            (x::SUB, x::SBB)
        } else {
            let a = alu_of(op);
            (a, a)
        };
        self.c.alu_rm(lo_op, 8, al, x::at(bb, bo as i32));
        self.c.alu_rm(hi_op, 8, ah, x::at(bb, bo as i32 + 8));
        self.store128(i, al, ah);
        return true;
    }

    // Shift the i128 in `lo`, `hi` by cl (below 128) in place; r10 holds the fill of a count past 63.
    fn shift128(self: &mut Self, op: u8, lo: u8, hi: u8) {
        if op == O_SHL {
            // hi = hi << n | lo >> (64 - n); lo <<= n; past 64 the low word moves up.
            self.c.shd_cl(true, hi, lo);
            self.c.shift_cl(x::SHL, 8, lo);
            self.c.alu_rr(x::XOR, 4, S0, S0);
            self.c.test_ri(1, x::RCX, 64);
            self.c.cmov(x::CC_NE, 8, hi, lo);
            self.c.cmov(x::CC_NE, 8, lo, S0);
            return;
        }
        // lo = lo >> n | hi << (64 - n); hi >>= n; past 64 the high word moves down and the fill is the
        // sign (an arithmetic shift) or 0.
        self.c.shd_cl(false, lo, hi);
        self.c.shift_cl(ast::pick(op == O_ASHR, x::SAR, x::SHR), 8, hi);
        if op == O_ASHR {
            self.c.mov_rr(8, S0, hi);
            self.c.shift_ri(x::SAR, 8, S0, 63);
        } else {
            self.c.alu_rr(x::XOR, 4, S0, S0);
        }
        self.c.test_ri(1, x::RCX, 64);
        self.c.cmov(x::CC_NE, 8, lo, hi);
        self.c.cmov(x::CC_NE, 8, hi, S0);
    }

    fn ovf_op(self: &mut Self, i: u32, t: Inst) bool {
        let ty = t.ty;
        let op = t.op;
        let signed = t.aux == OV_SIGNED;
        let bits = type_bits(ty, self.cr.ptr);
        let sz = wsz(bits);
        let mut cc = x::CC_NE;
        if bits < 32 {
            // The operands extended to 32 bits: `a` into the result, `b` into S1.
            let ra = self.reg(t.a);
            let rb = self.reg(t.b);
            let rd = self.def(i);
            self.c.ext(bits / 8, 4, signed, rd, ra);
            self.c.ext(bits / 8, 4, signed, S1, rb);
            if op == O_ADDO {
                self.c.alu_rr(x::ADD, 4, rd, S1);
            } else if op == O_SUBO {
                self.c.alu_rr(x::SUB, 4, rd, S1);
            } else {
                self.c.imul_rr(4, rd, S1);
            }
            // Overflow: the 32-bit result differs from its own extension of the low bits.
            self.c.ext(bits / 8, 4, signed, S1, rd);
            self.c.alu_rr(x::CMP, 4, S1, rd);
        } else if op == O_MULO && !signed && sz == 8 {
            self.vacate(x::RAX);
            self.vacate(x::RDX);
            let ra = self.reg(t.a);
            let rb = self.reg(t.b);
            self.c.mov_rr(8, x::RAX, ra);
            self.c.unary(x::MUL, 8, rb);
            cc = x::CC_O;
            self.flag_of(i, cc);
            self.result_in(i, x::RAX);
            return true;
        } else if op == O_MULO && !signed {
            // 32 bits: the product of the zero-extended operands, its high half not 0.
            let ra = self.reg(t.a);
            let rb = self.reg(t.b);
            let rd = self.def(i);
            self.c.mov_rr(4, rd, ra);
            self.c.mov_rr(4, S1, rb);
            self.c.imul_rr(8, rd, S1);
            self.c.mov_rr(8, S1, rd);
            self.c.shift_ri(x::SHR, 8, S1, 32);
        } else if op != O_MULO && (self.ld_folded(t.b) || op == O_ADDO && self.ld_folded(t.a)) {
            // An operand load that folds into the sum or difference (`lv::Live::carry_load`): it reads the
            // memory.
            let (l, o) = if self.ld_folded(t.b) {
                (t.b, t.a)
            } else {
                (t.a, t.b)
            };
            let lt = self.cr.b().insts[l as usize];
            let ro = self.reg(o);
            let mut rs: u32 = NONE;
            let mut radd: i64 = 0;
            let m = self.mem_at(lt.a, lt.c as i32, &mut rs, &mut radd);
            let rd = self.def_from(i, o, ro);
            self.c.alu_rm(ast::pick(op == O_ADDO, x::ADD, x::SUB), sz, rd, m);
            self.mem_rel(rs, radd);
            cc = ast::pick(signed, x::CC_O, x::CC_B);
        } else {
            let ra = self.reg(t.a);
            let mut k: i32 = 0;
            let imm = op != O_MULO && self.imm32_of(t.b, bits, &mut k);
            let rb = if imm {
                NOREG
            } else {
                self.reg(t.b)
            };
            let rd = self.def_from(i, t.a, ra);
            if op == O_MULO {
                self.c.imul_rr(sz, rd, rb);
                cc = x::CC_O;
            } else {
                let a = ast::pick(op == O_ADDO, x::ADD, x::SUB);
                if imm {
                    self.c.alu_ri(a, sz, rd, k);
                } else {
                    self.c.alu_rr(a, sz, rd, rb);
                }
                cc = ast::pick(signed, x::CC_O, x::CC_B);
            }
        }
        self.flag_of(i, cc);
        return true;
    }

    // Sum or difference `i` (`t`) with the carry or borrow of the `addo` or `subo` before it, which the
    // flags hold (`lv::FOLD_ADC`): `adc` or `sbb` of its folded sum's or difference's operands, or of a word
    // and 0 (`lv::adc_word`); nothing before it may zero a register by `xor`.
    fn adc(self: &mut Self, i: u32, t: Inst) {
        let b = self.cr.b();
        let sub = t.op == O_SUB || t.op == O_SUBO;
        let h = ast::pick(
            (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.carry[t.a as usize] == lv::CARRY_PART && b.insts[t.a as usize].op != O_ZEXT,
            t.a,
            t.b,
        );
        let bits = type_bits(t.ty, self.cr.ptr);
        self.keep_flags = true;
        let op = ast::pick(sub, x::SBB, x::ADC);
        let w = lv::adc_word(b, &self.cr.lv.carry, i);
        if w != VNONE {
            // A word with the carry alone (`lv::adc_word`): `adc` or `sbb` of 0. A link's carry that no next
            // link takes: set into its register.
            let rw = self.reg(w);
            let rd = self.def_from(i, w, rw);
            self.c.alu_ri(op, wsz(bits), rd, 0);
            if self.cr.lv.carry[i as usize] == lv::CARRY_ADCS && self.cr.lv.carry[i as usize + 1] != lv::CARRY_PART {
                self.flag_of(i, x::CC_B);
            }
            return;
        }
        let s = b.insts[h as usize];
        // An operand load that folds into it (`lv::Live::carry_load`): it reads the memory.
        if self.ld_folded(s.b) || !sub && self.ld_folded(s.a) {
            let (l, o) = if self.ld_folded(s.b) {
                (s.b, s.a)
            } else {
                (s.a, s.b)
            };
            let lt = b.insts[l as usize];
            let ro = self.reg(o);
            let mut rs: u32 = NONE;
            let mut radd: i64 = 0;
            let m = self.mem_at(lt.a, lt.c as i32, &mut rs, &mut radd);
            let rd = self.def_from(i, o, ro);
            self.c.alu_rm(op, wsz(bits), rd, m);
            self.mem_rel(rs, radd);
            return;
        }
        let ra = self.reg(s.a);
        let mut k: i32 = 0;
        let imm = self.imm32_of(s.b, bits, &mut k);
        let rb = if imm {
            NOREG
        } else {
            self.reg(s.b)
        };
        let rd = self.def_from(i, s.a, ra);
        if imm {
            self.c.alu_ri(op, wsz(bits), rd, k);
        } else {
            self.c.alu_rr(op, wsz(bits), rd, rb);
        }
    }

    // The join `i` of a chain's carries that no sum takes, or its test against 0 (`lv::CARRY_JOIN`): the
    // carry, or the borrow, of the sum before it, which the flags hold.
    fn carry_set(self: &mut Self, i: u32) {
        let eq = lv::join_link(self.cr.b(), i).1;
        self.cond_value(i, ast::pick(eq, x::CC_AE, x::CC_B), NONE, false);
    }

    // The overflow flag of instruction `i` is condition `cc`: for the branch right after, or set into its
    // own register.
    fn flag_of(self: &mut Self, i: u32, cc: u32) {
        let f = self.cr.lv.flag_of[i as usize];
        if f != NONE {
            if self.cr.lv.carry[i as usize] == lv::CARRY_LO {
                // The flags keep it for the sum with it (`lv::FOLD_ADC`).
            } else if self.fusable(i, VFLAG | i) {
                self.cond = Cond { inst: f, cc: cc };
            } else if self.cr.lv.uses[f as usize] != 0 {
                self.keep_flags = true;
                // The plan's register for it, else a temporary.
                let mut r = NOREG;
                if self.cr.lv.seg_val(f) {
                    r = self.seg_take(f);
                }
                if r == NOREG {
                    r = self.alloc(false);
                    self.cr.bind(f, r);
                }
                self.c.setcc(cc, r);
                self.c.ext(1, 4, false, r, r);
                self.cr.va.index_mut(f as usize).clean = true;
            }
        }
    }

    // `r` (an xmm register) with its sign bit cleared (`abs`) or flipped.
    fn fsign(self: &mut Self, d: bool, abs: bool, r: u8) {
        let sb = ast::pick(d, 0x8000000000000000u64, 0x80000000u64);
        // `andps` or `xorps` with the mask in every lane (`const_sym`).
        let m = if abs {
            ~sb & ast_mask(d)
        } else {
            sb
        };
        let w = if d {
            m
        } else {
            m | m << 32
        };
        let k = self.const_sym([w, w]);
        self.c.rm(0, ast::pick(abs, 0x0F54u32, 0x0F57u32), false, r - V0, x::rip(), false);
        self.reloc_rip(x::R_PC32, k, 0);
    }

    fn convert(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true; // its use computes it (`lv::FOLD_ROT`: a rotation's amount)
        }
        let op = t.op;
        let from = self.cr.vt(t.a);
        let to = t.ty;
        if is_vec(from) || is_vec(to) {
            if self.conv_reg(t) {
                self.vconv_reg(i, t);
                return true;
            }
            // Vectors of one size in registers: the bits stay in the register.
            if op == O_BITCAST && self.in_reg(from) && self.in_reg(to) {
                let ra = self.vec_use(t.a, self.vs0);
                let rd = self.def_over(i, t.a, ra);
                self.move_reg(to, rd, ra);
                return true;
            }
            if op == O_BITCAST && in_mem(from) && in_mem(to) {
                let (base, off) = self.mloc(t.a);
                let d = self.cr.mdef(i);
                self.copy_mem(x::RSP, d, base, off, type_bytes(to, self.cr.ptr));
                return true;
            }
            if op == O_BITCAST && in_vreg(from) && type_bytes(from, 8) == 8 && is_int(to) && type_bytes(to, 8) == 8 && self.cr.va[self.cr.vx(
                t.a,
            ) as usize].reg != NOREG {
                // An 8-byte vector in an xmm register as an integer: MOVQ. One in memory loads below.
                let ra = self.vec_use(t.a, self.vs0);
                let rd = self.def(i);
                self.c.movd_from_x(8, rd, ra - V0);
                return true;
            }
            if op == O_BITCAST {
                // A vector and a scalar of one size: through memory.
                if in_mem(from) {
                    let (base, off) = self.mloc(t.a);
                    let rd = self.def(i);
                    self.ld(to, rd, x::at(base, off as i32));
                } else {
                    let ra = self.reg(t.a);
                    let d = self.cr.mdef(i);
                    self.st(from, ra, x::at(x::RSP, d as i32));
                }
                return true;
            }
            self.vec_convert(i, t);
            return true;
        }
        if from == T_I128 || to == T_I128 {
            return self.convert128(i, t);
        }
        let fb = type_bits(from, self.cr.ptr);
        let tb = type_bits(to, self.cr.ptr);
        if op == O_SEXT || op == O_ZEXT {
            let ra = self.reg(t.a);
            // A zero extension of a value whose register holds nothing above its bits (a byte load's, say)
            // gives it another type.
            if op == O_ZEXT && self.cr.va[self.cr.vx(t.a) as usize].clean && !self.cr.narrow(t.a) {
                let _ = self.def_from(i, t.a, ra);
                self.cr.va.index_mut(i as usize).clean = true;
                return true;
            }
            // `movsx`/`movzx` write any register: the one the next instruction wants (`next_reg`).
            let n = self.next_reg(i);
            let rd = if n != NOREG && n != ra {
                self.def(i)
            } else {
                self.def_over(i, t.a, ra)
            };
            if op == O_SEXT {
                self.c.ext(fb / 8, wsz(tb), true, rd, ra);
            } else {
                self.c.ext(fb / 8, 4, false, rd, ra);
            }
            self.cr.va.index_mut(i as usize).clean = op == O_ZEXT;
            return true;
        }
        if op == O_TRUNC || op == O_PTRTOINT || op == O_INTTOPTR || op == O_BITCAST && !is_v(from) && !is_v(to) {
            let ra = self.reg(t.a);
            let _ = self.def_from(i, t.a, ra);
            return true;
        }
        if op == O_BITCAST {
            let ra = self.reg(t.a);
            let rd = self.def(i);
            if is_v(from) {
                self.c.movd_from_x(fb / 8, rd, ra - V0);
            } else {
                self.c.movd_to_x(tb / 8, rd - V0, ra);
            }
            return true;
        }
        if op == O_FPEXT || op == O_FPTRUNC {
            let ra = self.reg(t.a);
            let rd = self.def_over(i, t.a, ra);
            self.c.sse_rr(ast::pick(op == O_FPEXT, 0xF3u32, 0xF2u32), 0x0F5A, rd - V0, ra - V0);
            return true;
        }
        if op == O_SITOFP || op == O_UITOFP {
            let d = to == T_F64;
            let ra = self.reg(t.a);
            let rd = self.def(i);
            if op == O_SITOFP {
                let mut r = ra;
                if fb < 32 {
                    self.c.ext(fb / 8, 4, true, S1, ra);
                    r = S1;
                }
                self.c.cvtsi2f(d, wsz(fb), rd - V0, r);
                return true;
            }
            if fb < 64 {
                // Zero-extended to 64 bits, it converts exactly as a signed value.
                self.c.ext(
                    if fb == 32 {
                        4u32
                    } else {
                        fb / 8
                    },
                    4,
                    false,
                    S1,
                    ra,
                );
                self.c.cvtsi2f(d, 8, rd - V0, S1);
                return true;
            }
            self.u2f(d, rd, ra);
            return true;
        }
        let ra = self.reg(t.a);
        let rd = self.def(i);
        self.f2i(from == T_F64, op == O_FPTOSI, tb, t.aux != CV_UNCHECKED, rd, ra);
        return true;
    }

    // xmm `rd` = the unsigned 64-bit integer in `ra` as a float (`d` double), through r10 and r11: above
    // 2^63, half of it with its low bit kept for the rounding, converted and doubled.
    fn u2f(self: &mut Self, d: bool, rd: u8, ra: u8) {
        self.c.test_rr(8, ra, ra);
        let neg = self.c.jcc32(x::CC_S);
        self.c.cvtsi2f(d, 8, rd - V0, ra);
        let done = self.c.jmp32();
        self.c.land(neg, self.c.len());
        self.c.mov_rr(8, S1, ra);
        self.c.shift_ri(x::SHR, 8, S1, 1);
        self.c.mov_rr(4, S0, ra);
        self.c.alu_ri(x::AND, 4, S0, 1);
        self.c.alu_rr(x::OR, 8, S1, S0);
        self.c.cvtsi2f(d, 8, rd - V0, S1);
        self.c.sse_rr(fpfx(d), 0x0F58, rd - V0, rd - V0);
        self.c.land(done, self.c.len());
    }

    // `rd` = float `ra` (`d` double) as an integer of `tb` bits (signed `signed`): truncated, saturating
    // (NaN is 0) when `checked`, as the evaluator's `scalar_convert`; through r11 and xmm14, xmm15.
    fn f2i(self: &mut Self, d: bool, signed: bool, tb: u32, checked: bool, rd: u8, ra: u8) {
        if signed && tb >= 32 {
            self.c.cvtf2si(d, tb / 8, rd, ra - V0);
            if checked {
                self.saturate_indefinite(d, tb / 8, rd, ra);
            }
            return;
        }
        if signed || tb < 64 {
            // Through the 64-bit conversion, exact for the range, then clamped.
            self.c.cvtf2si(d, 8, rd, ra - V0);
            if !checked {
                return;
            }
            self.saturate_indefinite(d, 8, rd, ra);
            let (lo, hi) = if signed {
                ((1u64 << (tb - 1) as u64).wrapping_neg(), (1u64 << (tb - 1) as u64) - 1)
            } else {
                (0u64, trunc_bits(~0u64, tb))
            };
            self.c.mov_ri(S1, hi);
            self.c.alu_rr(x::CMP, 8, rd, S1);
            self.c.cmov(x::CC_G, 8, rd, S1);
            self.c.mov_ri(S1, lo);
            self.c.alu_rr(x::CMP, 8, rd, S1);
            self.c.cmov(x::CC_L, 8, rd, S1);
            return;
        }
        // To u64: below 2^63 directly; at and above it, 2^63 less, then the top bit set.
        let two63 = ast::pick(d, 0x43E0000000000000u64, 0x5F000000u64);
        self.fconst(self.vs1, d, two63);
        self.c.sse_rr(ast::pick(d, 0x66u32, 0u32), 0x0F2E, ra - V0, self.vs1 - V0);
        let big = self.c.jcc32(x::CC_AE);
        // Below 2^63 or NaN: a negative result (NaN, or at most -1) is 0.
        self.c.cvtf2si(d, 8, rd, ra - V0);
        if checked {
            self.c.alu_rr(x::XOR, 4, S1, S1);
            self.c.test_rr(8, rd, rd);
            self.c.cmov(x::CC_S, 8, rd, S1);
        }
        let done = self.c.jmp32();
        self.c.land(big, self.c.len());
        self.c.vmov(self.vs0 - V0, ra - V0);
        self.c.sse_rr(fpfx(d), 0x0F5C, self.vs0 - V0, self.vs1 - V0);
        self.c.cvtf2si(d, 8, rd, self.vs0 - V0);
        if checked {
            // At or past 2^64 the conversion is indefinite: all ones.
            self.c.alu_ri(x::CMP, 8, rd, 1);
            let ok = self.c.jcc32(x::CC_NO);
            self.c.mov_ri(rd, 0xFFFFFFFFFFFFFFFF);
            let out = self.c.jmp32();
            self.c.land(ok, self.c.len());
            self.c.mov_ri(S1, 0x8000000000000000);
            self.c.alu_rr(x::XOR, 8, rd, S1);
            self.c.land(out, self.c.len());
        } else {
            self.c.mov_ri(S1, 0x8000000000000000);
            self.c.alu_rr(x::XOR, 8, rd, S1);
        }
        self.c.land(done, self.c.len());
    }

    // After a truncating conversion of float `ra` into `rd` (`sz` bytes): the indefinite result (the
    // lowest value) of a NaN becomes 0 and of a positive value past the range the highest.
    fn saturate_indefinite(self: &mut Self, d: bool, sz: u32, rd: u8, ra: u8) {
        // The lowest value less 1 overflows; no other does.
        self.c.alu_ri(x::CMP, sz, rd, 1);
        let ok = self.c.jcc32(x::CC_NO);
        self.c.sse_rr(ast::pick(d, 0x66u32, 0u32), 0x0F2E, ra - V0, ra - V0);
        let nan = self.c.jcc32(x::CC_P);
        // The sign of the float: negative keeps the lowest value, positive takes the highest. Its bits in
        // S1 (`movd`/`movq`, which EVEX encodes on xmm16..xmm31, unlike `movmskps`).
        let fb: u32 = ast::pick(d, 8, 4);
        self.c.movd_from_x(fb, S1, ra - V0);
        self.c.test_rr(fb, S1, S1);
        let neg = self.c.jcc32(x::CC_S);
        self.c.alu_ri(x::SUB, sz, rd, 1);
        let out = self.c.jmp32();
        self.c.land(nan, self.c.len());
        self.c.alu_rr(x::XOR, 4, rd, rd);
        self.c.land(ok, self.c.len());
        self.c.land(neg, self.c.len());
        self.c.land(out, self.c.len());
    }

    // Conversions to and from i128: extensions and truncation inline, floats through compiler-rt.
    fn convert128(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        let from = self.cr.vt(t.a);
        let to = t.ty;
        if op == O_SEXT || op == O_ZEXT {
            let fb = type_bits(from, self.cr.ptr);
            let ra = self.reg(t.a);
            let lo = self.tmp(false);
            let hi = self.tmp(false);
            if op == O_SEXT {
                if fb == 64 {
                    self.c.mov_rr(8, lo, ra);
                } else {
                    self.c.ext(fb / 8, 8, true, lo, ra);
                }
                self.c.mov_rr(8, hi, lo);
                self.c.shift_ri(x::SAR, 8, hi, 63);
            } else {
                if fb == 64 {
                    self.c.mov_rr(8, lo, ra);
                } else {
                    self.c.ext(fb / 8, 4, false, lo, ra);
                }
                self.c.alu_rr(x::XOR, 4, hi, hi);
            }
            self.store128(i, lo, hi);
            return true;
        }
        if op == O_TRUNC {
            // The low word, or the high one (`lv::FOLD_PAIR`).
            let h = lv::pair_high(self.cr.b(), &self.cr.lv.pfold, i);
            let (base, off) = self.mloc(ast::pick(h == VNONE, t.a, h));
            let rd = self.def(i);
            self.c.load(8, false, rd, x::at(base, off as i32 + ast::pick(h == VNONE, 0i32, 8i32)));
            return true;
        }
        if op == O_BITCAST {
            let (base, off) = self.mloc(t.a);
            let d = self.cr.mdef(i);
            self.copy_mem(x::RSP, d, base, off, 16);
            return true;
        }
        let d = to == T_F64;
        let fd = from == T_F64;
        let name = if op == O_SITOFP && d {
            "__floattidf"
        } else if op == O_SITOFP {
            "__floattisf"
        } else if op == O_UITOFP && d {
            "__floatuntidf"
        } else if op == O_UITOFP {
            "__floatuntisf"
        } else if op == O_FPTOSI && fd {
            "__fixdfti"
        } else if op == O_FPTOSI {
            "__fixsfti"
        } else if fd {
            "__fixunsdfti"
        } else {
            "__fixunssfti"
        };
        return self.rt_call128(i, name, t.a, VNONE);
    }

    fn ptradd(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true; // its one load or store addresses through its operands
        }
        let off = (t.c as i32) as i64;
        if t.b == VNONE && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.va[t.a as usize].home == H_REMAT && self.cr.va[t.a as usize].reg == NOREG {
            let it = self.cr.b().insts[t.a as usize];
            let p = unsafe &*self.pkg;
            if it.op == O_SYMADDR && !self.tls_sym(it.a) && !p.syms[self.cr.b().syms[it.a as usize] as usize].ext {
                // The offset joins the symbol's in its relocation.
                let rd = self.def_pass(i, t.a);
                self.sym_addr(rd, it.a, (it.b as i32) as i64 + off);
                return true;
            }
        }
        let (base, boff) = self.addr(t.a, 0);
        if t.b == VNONE && off + boff == 0 && !self.frame_addr(t.a).0 {
            // The pointer itself (a reference's copy of it, `PTR_NONNULL`): its register when it dies here.
            let _ = self.def_from(i, t.a, base);
            return true;
        }
        if t.b == VNONE {
            let rd = self.def_pass(i, t.a);
            self.add_off(rd, base, boff + off);
            return true;
        }
        let ity = self.cr.vt(t.b);
        let ib = type_bits(ity, self.cr.ptr);
        let ri = self.reg(t.b);
        let scale = scale_of(t);
        // The `lea` reads the base and the index (or its copy in the scratch register) before it writes.
        let mut rd = self.def_shared(i, t.a);
        if rd == NOREG {
            rd = self.def_read(i);
        }
        // The index sign-extended to 64 bits, scaled.
        let mut idx = ri;
        if ib < 64 {
            self.c.ext(ib / 8, 8, true, S0, ri);
            idx = S0;
        }
        let mut sc: u8 = 0;
        if scale == 1 || scale == 2 || scale == 4 || scale == 8 {
            sc = scale.trailing_zeros() as u8;
        } else if (scale & scale - 1) == 0 {
            // A power of two past 8: the index shifted by the rest, scaled by 8.
            if idx != S0 {
                self.c.mov_rr(8, S0, idx);
            }
            self.c.shift_ri(x::SHL, 8, S0, scale.trailing_zeros() as u32 - 3);
            idx = S0;
            sc = 3;
        } else {
            self.c.imul_ri(8, S0, idx, scale as i32);
            idx = S0;
        }
        let disp = boff + off;
        if disp >= -2147483648 && disp <= 2147483647 {
            self.c.lea(rd, x::ix(base, idx, sc, disp as i32));
        } else {
            self.c.lea(rd, x::ix(base, idx, sc, 0));
            self.add_any(rd, disp);
        }
        return true;
    }

    fn load(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true; // its use reads the memory (`lv::FOLD_LDOP`)
        }
        let ty = t.ty;
        // A part of a register-passed aggregate: its register already.
        for q in 0..self.taken.len() {
            if self.taken[q] as u32 == i {
                self.settle(i);
                return true;
            }
        }
        if self.rmw(i, t) {
            return true;
        }
        let mut rs: u32 = NONE;
        let mut radd: i64 = 0;
        if in_mem(ty) && !self.in_reg(ty) {
            // The result in the caller's memory already (`ret_load`).
            if i == self.ret_load {
                return true;
            }
            let (base, off) = self.addr(t.a, t.c as i32);
            // Read in place when nothing writes the bytes while the value lives (`load_in_place`).
            if base == x::RSP && self.cr.load_in_place(i, off) {
                return true;
            }
            let d = self.cr.mdef(i);
            self.copy_mem(x::RSP, d, base, off, type_bytes(ty, self.cr.ptr));
            return true;
        }
        // The register the next instruction takes the value in stays out of the address's temporaries.
        let nr = if self.in_reg(ty) {
            NOREG
        } else {
            self.next_reg(i)
        };
        let saved = self.cr.lock;
        if nr != NOREG {
            self.cr.lock |= bit(nr);
        }
        let m = self.mem_at(t.a, t.c as i32, &mut rs, &mut radd);
        self.cr.lock = saved;
        // A scalar over its address when the address dies here (`mov r8, [r8 + 8]`), unless the next
        // instruction takes it in another register (a return's).
        let ra = self.cr.va[self.cr.vx(t.a) as usize].reg;
        let rd = if self.in_reg(ty) {
            self.vec_def(i)
        } else if ra != NOREG && ra < V0 && !is_v(ty) && (nr == NOREG || nr == ra) {
            self.def_over(i, t.a, ra)
        } else {
            self.def_pass(i, t.a)
        };
        self.ld(ty, rd, m);
        self.mem_rel(rs, radd);
        self.cr.va.index_mut(i as usize).clean = !is_v(ty) && type_bits(ty, self.cr.ptr) < 64;
        return true;
    }

    // `rload`: per call of an aggregate result in registers, the loads right after it that its parts
    // give (`place::result_loads`), else 0.
    fn res_relays(self: &mut Self) {
        let b = self.cr.b();
        fill(&mut self.rload, b.insts.len(), 0);
        self.passed = NONE;
        if b.slots.len() == 0 {
            return;
        }
        place::slot_uses(b, &self.cr.lv, &mut self.suse);
        for i in 0..b.insts.len() as u32 {
            let t = b.insts[i as usize];
            if (t.op == O_CALL || t.op == O_CALLIND) && (b.pool[t.b as usize + 2] & AGG) != 0 {
                self.call_layout(t);
                self.rload[i as usize] = place::result_loads(b, &self.cr.lv, &self.cr.lay, self.cr.ptr, &self.suse, i);
            }
        }
    }

    // Call `i` (`lay` its layout) of an aggregate result whose parts the loads after it read (`rload`):
    // each load's value in its part's register, which the result's memory never holds; the loads emit
    // nothing (`taken`). A load with a fixed home moves there; one without takes its part's register, or a
    // free one when a fixed home or another load of that part has it (`rdx`, say); the moves are one
    // parallel move.
    fn relay_result(self: &mut Self, i: u32) {
        let b = self.cr.b();
        let rl = self.cr.lay.ret;
        for q in 0..rl.n as u32 {
            let pa = self.cr.lay.parts[(rl.p0 + q) as usize];
            self.cr.lock |= bit(preg(pa));
        }
        if self.relay_halves(i) {
            return;
        }
        self.mv.truncate(0);
        let mut homes: u64 = 0;
        // The part registers a load took; a second load of that part takes a register of its own.
        let mut bound: u64 = 0;
        for pass in 0..2u32 {
            for k in 1..self.rload[i as usize] + 1 {
                let j = i + k;
                let pa = self.cr.lay.parts[(rl.p0 + place::result_part(&self.cr.lay, self.cr.ptr, b.insts[j as usize])) as usize];
                let r = preg(pa);
                let x = self.cr.vx(j);
                if pass == 0 {
                    self.taken.push(j);
                }
                if !self.cr.live_on(x) {
                    continue;
                }
                let fixed = self.cr.va[x as usize].home == H_FIXED || self.homed(x);
                if fixed != (pass == 0) {
                    continue;
                }
                if !fixed && ((homes | bound) & bit(r)) == 0 {
                    self.cr.bind(x, r);
                    bound |= bit(r);
                    continue;
                }
                let rd = self.def(j);
                homes |= bit(rd);
                self.mv.push(
                    Mv {
                        src: Lc { kind: LC_REG, reg: r, off: 0, val: NONE },
                        dst: Lc { kind: LC_REG, reg: rd, off: 0, val: NONE },
                        v: pa.v,
                        bytes: 8,
                        done: false,
                    },
                );
            }
        }
        resolve_moves(self);
    }

    // Call `i`'s result loads (`rload`) when they read the 8-byte halves of a 16-byte vector part, the
    // result's only part (Microsoft x64's xmm0 of a 128-bit integer, `place::half_part`): each value from
    // the part's register, the low halves by a `movq`, the high ones by a `movq` after a byte shift
    // (`psrldq`) of the register; the loads emit nothing (`taken`). Whether they did.
    fn relay_halves(self: &mut Self, i: u32) bool {
        let b = self.cr.b();
        let n = self.rload[i as usize];
        let first = place::result_part(&self.cr.lay, self.cr.ptr, b.insts[i as usize + 1]);
        if (first & (place::HALF_LO | place::HALF_HI)) == 0 {
            return false;
        }
        let pa = self.cr.lay.parts[self.cr.lay.ret.p0 as usize];
        if self.passes_halves(i) {
            for k in 1..n + 1 {
                self.taken.push(i + k);
            }
            self.passed = i + n + 1;
            return true;
        }
        let mut shifted = false;
        for hi in 0..2u32 {
            for k in 1..n + 1 {
                let j = i + k;
                if hi == 0 {
                    self.taken.push(j);
                }
                let high = (place::result_part(&self.cr.lay, self.cr.ptr, b.insts[j as usize]) & place::HALF_HI) != 0;
                let x = self.cr.vx(j);
                if high != (hi == 1) || !self.cr.live_on(x) {
                    continue;
                }
                if high && !shifted {
                    self.c.sse_rr(0x66, 0x0F73, 3, pa.reg);
                    self.c.byte(8);
                    shifted = true;
                }
                let rd = self.def(j);
                self.c.movd_from_x(8, rd, pa.reg);
            }
        }
        return true;
    }

    // Whether call `i`'s result halves (`relay_halves`) are each read once, by the run of result stores right
    // after their loads (`rstore`), into the same half of the body's result, which the `ret` after returns in
    // the call's register: the body returns the result as the call gave it (Microsoft x64's xmm0 of a
    // 128-bit integer), and nothing moves (`ret_moves`).
    const fn passes_halves(self: &Self, i: u32) bool {
        let b = self.cr.b();
        let n = self.rload[i as usize];
        let end = i + 2 * n + 1;
        let halves = place::HALF_LO | place::HALF_HI;
        let sl = self.cr.self_lay.ret;
        if n != 2 || end as usize >= b.insts.len() || b.insts[end as usize].op != O_RET || sl.kind != ab::L_REG || sl.n != 1 || self.cr.self_lay.parts[sl.p0 as usize].reg != self.cr.lay.parts[self.cr.lay.ret.p0 as usize].reg {
            return false;
        }
        let mut seen: u32 = 0;
        for k in 0..n {
            let s = i + 1 + n + k;
            let j = b.insts[s as usize].b;
            if self.cr.rstore[s as usize] == 0 || (j & (VPARAM | VFLAG)) != 0 || j <= i || j > i + n || self.cr.lv.uses[j as usize] != 1 {
                return false;
            }
            let h = self.cr.rstore[s as usize] - 1 & halves;
            if h == 0 || h != (place::result_part(&self.cr.lay, self.cr.ptr, b.insts[j as usize]) & halves) || (seen & h) != 0 {
                return false;
            }
            seen |= h;
        }
        return true;
    }

    // `rstore`: when the result (an aggregate in registers) is written only by stores that end blocks
    // which return, each a whole part and only such stores between it and the `ret`, 1 + each one's part:
    // the first of each run moves the run's values into the part registers (`ret_moves`), and the return
    // reads no memory. All 0 when not.
    fn ret_stores(self: &mut Self) {
        let b = self.cr.b();
        let ni = b.insts.len();
        fill(&mut self.cr.rstore, ni, 0);
        let rt = b.pool[b.sig as usize + 2];
        if self.cr.self_lay.ret.kind != ab::L_REG || (rt & AGG) == 0 {
            return;
        }
        let pv = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            let end = bk.start + bk.len - 1;
            // The run of result stores right before a `ret`.
            let mut run = end;
            if b.insts[end as usize].op == O_RET {
                while run > bk.start && self.part_store(b.insts[run as usize - 1], pv) != NONE {
                    run -= 1;
                }
            }
            for i in bk.start..end + 1 {
                let t = b.insts[i as usize];
                lv::each_use(b, t, &mut self.cr.uses);
                let mut reads = false;
                for q in 0..self.cr.uses.len() {
                    reads = reads || self.cr.lv.seen(self.cr.uses[q]) == pv;
                }
                if !reads {
                    continue;
                }
                // The `ret` reads the result's memory: the stores before it, which become its moves.
                if i == end && t.op == O_RET {
                    continue;
                }
                if i < run || i == end {
                    fill(&mut self.cr.rstore, ni, 0);
                    return;
                }
                self.cr.rstore[i as usize] = self.part_store(t, pv) + 1;
            }
        }
    }

    // The result part store `t` writes whole through the result's address `pv` (two for a 16-byte vector
    // of two 8-byte vector parts: `place::span_part`), or a half of (`place::half_part`), else NONE.
    const fn part_store(self: &Self, t: Inst, pv: Value) u32 {
        if t.op != O_STORE || t.a != pv || t.b == pv || (t.aux & MEM_VOLATILE) != 0 {
            return NONE;
        }
        let ty = self.cr.vt(t.b);
        let rl = self.cr.self_lay.ret;
        let sp = place::span_part(&self.cr.self_lay, self.cr.ptr, rl, ty, t.c);
        if sp != NONE {
            return sp;
        }
        for q in 0..rl.n as u32 {
            let pa = self.cr.self_lay.parts[(rl.p0 + q) as usize];
            if pa.off == t.c && pa.size as u32 == type_bytes(ty, self.cr.ptr) && pa.v == is_v(ty) && !in_mem(ty) {
                return q;
            }
        }
        return place::half_part(&self.cr.self_lay, self.cr.ptr, rl, ty, t.c);
    }

    // Result store `i`, the first of its run (`ret_stores`): the values of the run's stores into their
    // parts' registers as one parallel move (the last store of a part wins), constants after.
    fn ret_moves(self: &mut Self, i: u32) {
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
        let end = bk.start + bk.len - 1;
        let rl = self.cr.self_lay.ret;
        self.mv.truncate(0);
        let mut seen: u32 = 0;
        let mut vals = Vector::<u64>::new();
        // The values of a vector part's low and high halves (`place::half_part`), the last store of each.
        let mut halves = [VNONE, VNONE];
        // Each step goes back one store of the run.
        let mut j = end;
        while j > i {
            j -= 1;
            let sq = self.cr.rstore[j as usize] - 1;
            let q = sq & ~place::SPAN;
            let v = b.insts[j as usize].b;
            if (sq & (place::HALF_LO | place::HALF_HI)) != 0 {
                let h = ((sq & place::HALF_HI) != 0) as usize;
                if halves[h] == VNONE {
                    halves[h] = v;
                }
                continue;
            }
            // A vector over two parts: its high half into a vector temporary for the second (`pshufd`).
            if (sq & place::SPAN) != 0 && (seen >> q + 1 & 1) == 0 {
                seen |= 1u32 << q + 1;
                let p1 = self.cr.self_lay.parts[(rl.p0 + q + 1) as usize];
                // A vector that has no register loads from its slot (`reg` gives a memory value a
                // general register).
                let rv = self.vec_use(v, self.vs0);
                // Into the part's register itself when nothing holds it.
                let pr = p1.reg + V0;
                let free = ((self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy | move_regs(&self.mv)) & bit(
                    pr,
                )) == 0;
                let th = if free {
                    pr
                } else {
                    self.tmp(true)
                };
                self.c.sse_rr(0x66, 0x0F70, th - V0, rv - V0);
                self.c.byte(0xEE);
                if free {
                    self.cr.lock |= bit(pr);
                } else {
                    self.mv.push(
                        Mv {
                            src: Lc { kind: LC_REG, reg: th, off: 0, val: NONE },
                            dst: Lc { kind: LC_REG, reg: pr, off: 0, val: NONE },
                            v: true,
                            bytes: 8,
                            done: false,
                        },
                    );
                }
            }
            if (seen >> q & 1) != 0 {
                continue;
            }
            seen |= 1u32 << q;
            let pa = self.cr.self_lay.parts[(rl.p0 + q) as usize];
            let r = preg(pa);
            let src = self.loc_of(self.cr.vx(v));
            if src.kind == LC_VAL {
                vals.push(r as u64 << 32 | v as u64);
                continue;
            }
            self.mv.push(
                Mv {
                    src: src,
                    dst: Lc { kind: LC_REG, reg: r, off: 0, val: NONE },
                    v: pa.v,
                    bytes: pa.size,
                    done: false,
                },
            );
        }
        resolve_moves(self);
        for k in 0..vals.len() {
            self.materialize(vals[k] as u32, (vals[k] >> 32) as u8);
        }
        // The halves into the part's register: the low by a `movq`, the high by a `movq` into a temporary
        // and an unpack (`punpcklqdq`), unless the call before gave them there (`passed`). A half no store
        // writes holds no value.
        if i != self.passed && (halves[0] != VNONE || halves[1] != VNONE) {
            let pr = self.cr.self_lay.parts[rl.p0 as usize].reg;
            self.cr.lock |= bit(pr + V0);
            if halves[0] != VNONE {
                let r = self.reg(halves[0]);
                self.c.movd_to_x(8, pr, r);
            }
            if halves[1] != VNONE {
                let r = self.reg(halves[1]);
                let th = self.tmp(true) - V0;
                self.c.movd_to_x(8, th, r);
                self.c.sse_rr(0x66, 0x0F6C, pr, th);
            }
        }
    }

    // Load `i`, then an `add`, `sub`, `and`, `or` or `xor` of its value alone, then a store of the result
    // to the same place, each value read once: one operation on memory (`add [m], k`), the next two
    // instructions done (`fused`). Whether it was.
    fn rmw(self: &mut Self, i: u32, t: Inst) bool {
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
        if i + 2 >= bk.start + bk.len - 1 || (t.aux & MEM_VOLATILE) != 0 || !is_int(t.ty) || t.ty == T_I128 || self.cr.lv.fold[i as usize] {
            return false;
        }
        let o = b.insts[i as usize + 1];
        let st = b.insts[i as usize + 2];
        let alu = o.op == O_ADD || o.op == O_SUB || o.op == O_AND || o.op == O_OR || o.op == O_XOR;
        let swap = o.op != O_SUB && o.b == i && o.a != i;
        let k = ast::pick(swap, o.a, o.b);
        // An operand folded into the operation (`lv::FOLD_LEA`, `lv::FOLD_ROT`) has no register.
        if !alu || o.ty != t.ty || !swap && (o.a != i || o.b == i) || self.cr.lv.pfold[i as usize + 1] || self.folded(k) {
            return false;
        }
        if st.op != O_STORE || st.b != i + 1 || st.a != t.a || st.c != t.c || (st.aux & MEM_VOLATILE) != 0 || self.cr.lv.fold[i as usize + 2] {
            return false;
        }
        if self.cr.lv.uses[i as usize] != 1 || self.cr.lv.uses[i as usize + 1] != 1 || self.cr.lv.end[i as usize] != self.cr.pos || self.cr.lv.end[i as usize + 1] != self.cr.pos {
            return false;
        }
        let sz = type_bytes(t.ty, self.cr.ptr);
        let mut imm: i32 = 0;
        let kc = self.imm32_of(k, type_bits(t.ty, self.cr.ptr), &mut imm);
        let rk = if kc {
            NOREG
        } else {
            self.reg(k)
        };
        let mut rs: u32 = NONE;
        let mut radd: i64 = 0;
        let m = self.mem_at(t.a, t.c as i32, &mut rs, &mut radd);
        if kc {
            self.c.alu_mi(alu_of(o.op), sz, m, imm);
        } else {
            self.c.alu_mr(alu_of(o.op), sz, m, rk);
        }
        self.mem_rel(rs, radd);
        self.fused = i + 2;
        return true;
    }

    fn store(self: &mut Self, t: Inst) bool {
        if self.cur >= self.zero_from && self.cur < self.zero_end {
            return true; // the run of zero stores before it wrote its bytes (`zero_run`)
        }
        let ty = self.cr.vt(t.b);
        // A store a call takes the value of (`arg_relays`) writes nothing.
        if self.cr.lv.relay.len() != 0 && self.cr.lv.relay[self.cur as usize] != NONE {
            return true;
        }
        // A call's result store into the slot the call wrote it to (`into_store`) writes nothing.
        if self.cur == self.into_store {
            return true;
        }
        // A parameter's store into the slot whose bytes are its own (`salias`) writes nothing.
        if (t.a & (VPARAM | VFLAG)) == 0 && self.cr.b().insts[t.a as usize].op == O_SLOTADDR {
            let x = self.salias[self.cr.b().insts[t.a as usize].a as usize];
            if x != NONE && x != SLOT_RET && x == self.cr.vx(t.b) {
                return true;
            }
        }
        // A store of the result's part: its run's first moves the run into the part registers.
        let c = self.cur;
        if self.cr.rstore[c as usize] != 0 {
            if c == self.cr.b().blocks[self.cr.lv.def_blk[c as usize] as usize].start || self.cr.rstore[c as usize - 1] == 0 {
                self.ret_moves(c);
            }
            return true;
        }
        let mut rs: u32 = NONE;
        let mut radd: i64 = 0;
        if self.in_reg(ty) {
            let r = self.vec_use(t.b, self.vs0);
            let m = self.mem_at(t.a, t.c as i32, &mut rs, &mut radd);
            self.st(ty, r, m);
            self.mem_rel(rs, radd);
            return true;
        }
        if in_mem(ty) {
            let (base, off) = self.addr(t.a, t.c as i32);
            let (sb, so) = self.mloc(t.b);
            self.copy_mem(base, off, sb, so, type_bytes(ty, self.cr.ptr));
            return true;
        }
        let n = type_bytes(ty, self.cr.ptr);
        let mut k: i32 = 0;
        // A folded read-modify-write (`lv::FOLD_RMW`): the operation on the memory.
        if (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.cr.lv.pfold[t.b as usize] && lv::rmw_load(
            self.cr.b(),
            &self.cr.lv.pfold,
            t,
        ) != VNONE {
            let o = self.cr.b().insts[t.b as usize];
            let l = lv::rmw_load(self.cr.b(), &self.cr.lv.pfold, t);
            let other = ast::pick(o.a == l, o.b, o.a);
            let imm = self.imm32_of(other, n * 8, &mut k);
            let r = if imm {
                NOREG
            } else {
                self.reg(other)
            };
            let m = self.mem_at(t.a, t.c as i32, &mut rs, &mut radd);
            if imm {
                self.c.alu_mi(alu_of(o.op), n, m, k);
            } else {
                self.c.alu_mr(alu_of(o.op), n, m, r);
            }
            self.mem_rel(rs, radd);
            return true;
        }
        // A byte reversal that folds in (`lv::FOLD_MOVBE`): MOVBE writes the reversed bytes.
        if (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.cr.lv.pfold[t.b as usize] && self.cr.b().insts[t.b as usize].op == O_BSWAP {
            let r = self.reg(self.cr.b().insts[t.b as usize].a);
            let m = self.mem_at(t.a, t.c as i32, &mut rs, &mut radd);
            self.c.movbe(true, n, r, m);
            self.mem_rel(rs, radd);
            return true;
        }
        if !is_v(ty) && self.imm32_of(t.b, n * 8, &mut k) {
            if n == 8 && k == 0 && (t.aux & MEM_VOLATILE) == 0 && self.zero_run(t) {
                return true;
            }
            let m = self.mem_at(t.a, t.c as i32, &mut rs, &mut radd);
            self.c.store_i(n, k, m);
            self.mem_rel(rs, radd);
            return true;
        }
        let r = self.reg(t.b);
        let m = self.mem_at(t.a, t.c as i32, &mut rs, &mut radd);
        self.st(ty, r, m);
        self.mem_rel(rs, radd);
        return true;
    }

    // A run of at least ZERO_RUN 8-byte stores of 0 from store `t` (the current instruction) on, one after
    // another at consecutive offsets of one address: a zeroed xmm register stored 16 bytes at a time (clang's
    // `xorps` and `movups`), the odd last 8 bytes as a store of 0. The run's other stores then write
    // nothing (`zero_from`, `zero_end`). Whether it was one.
    fn zero_run(self: &mut Self, t: Inst) bool {
        let b = self.cr.b();
        let c = self.cur;
        let bk = b.blocks[self.cr.lv.def_blk[c as usize] as usize];
        let last = (bk.start + bk.len - 1).min(c + ZERO_RUN_MAX);
        let mut j = c + 1;
        while j < last {
            let u = b.insts[j as usize];
            let mut k: i32 = 0;
            if u.op != O_STORE || u.a != t.a || u.c as i32 != t.c as i32 + 8 * (j - c) as i32 || (u.aux & MEM_VOLATILE) != 0 || self.cr.vt(
                u.b,
            ) != self.cr.vt(t.b) || !self.imm32_of(u.b, 64, &mut k) || k != 0 || self.cr.rstore[j as usize] != 0 || self.cr.lv.relay.len() != 0 && self.cr.lv.relay[j as usize] != NONE {
                break;
            }
            j += 1;
        }
        let len = j - c;
        if len < ZERO_RUN {
            return false;
        }
        let z = self.tmp(true);
        self.c.sse_rr(0, 0x0F57, z - V0, z - V0);
        let mut rs: u32 = NONE;
        let mut radd: i64 = 0;
        for p in 0..len / 2 {
            let m = self.mem_at(t.a, t.c as i32 + 16 * p as i32, &mut rs, &mut radd);
            self.c.vstore(16, z - V0, m);
            self.mem_rel(rs, radd);
        }
        if len % 2 != 0 {
            let m = self.mem_at(t.a, t.c as i32 + 8 * (len - 1) as i32, &mut rs, &mut radd);
            self.c.store_i(8, 0, m);
            self.mem_rel(rs, radd);
        }
        self.zero_from = c + 1;
        self.zero_end = j;
        return true;
    }

    // `memcpy` and `memset`: inline for a constant size up to MEM_INLINE bytes (an overlapping copy loads
    // every chunk before storing one), else a call of the C library's routine.
    fn mem_block(self: &mut Self, i: u32, t: Inst) bool {
        let mut n: u64 = 0;
        let known = self.cr.const_of(t.c, &mut n);
        let overlap = t.op == O_MEMCPY && t.aux == MEM_OVERLAP;
        if known && n == 0 {
            return true; // no byte to write
        }
        if known && n <= MEM_INLINE {
            let (db, doff) = self.addr(t.a, 0);
            if t.op == O_MEMSET {
                let mut k: u64 = 0;
                let known = self.cr.const_of(t.b, &mut k);
                let pat = (k & 0xFF) * 0x0101010101010101;
                let vs = self.vs0 - V0;
                // A zero fill of whole 16-byte chunks needs no general register.
                if known && (pat != 0 || n % 16 != 0 || n < 16) {
                    self.c.mov_ri(S1, pat);
                } else if !known {
                    // Replicate the byte into every byte of r11.
                    let rb = self.reg(t.b);
                    self.c.ext(1, 4, false, S1, rb);
                    self.c.mov_ri(S0, 0x0101010101010101);
                    self.c.imul_rr(8, S1, S0);
                }
                let mut at: u32 = 0;
                // 16-byte chunks by one store of the vector scratch register holding the byte in each lane
                // (`pxor`, or r11 moved in and its low half doubled by `punpcklqdq`).
                if n >= 16 {
                    if known && pat == 0 {
                        self.c.sse_rr(0x66, 0x0FEF, vs, vs);
                    } else {
                        self.c.movd_to_x(8, vs, S1);
                        self.c.sse_rr(0x66, 0x0F6C, vs, vs);
                    }
                    while n as u32 - at >= 16 {
                        self.c.vstore(16, vs, x::at(db, (doff + at as i64) as i32));
                        at += 16;
                    }
                }
                // Then chunks of 8, 4, 2, 1 bytes.
                while at as u64 < n {
                    let left = n as u32 - at;
                    let step = chunk(left, 8);
                    self.c.store(step, S1, x::at(db, (doff + at as i64) as i32));
                    at += step;
                }
                return true;
            }
            let (sb, soff) = self.addr(t.b, 0);
            if !overlap || n <= 16 && (n & n - 1) == 0 {
                self.copy_mem(db, doff, sb, soff, n as u32);
                return true;
            }
            // Every chunk into a register first.
            let mut regs = Vector::<u8>::new();
            let mut at: u32 = 0;
            while at as u64 < n {
                let left = n as u32 - at;
                let step = chunk(left, 16);
                let r = self.tmp(step == 16);
                if step == 16 {
                    self.c.vload(16, r - V0, x::at(sb, (soff + at as i64) as i32));
                } else {
                    self.c.load(step, false, r, x::at(sb, (soff + at as i64) as i32));
                }
                regs.push(r);
                at += step;
            }
            at = 0;
            for q in 0..regs.len() {
                let left = n as u32 - at;
                let step = chunk(left, 16);
                if step == 16 {
                    self.c.vstore(16, regs[q] - V0, x::at(db, (doff + at as i64) as i32));
                } else {
                    self.c.store(step, regs[q], x::at(db, (doff + at as i64) as i32));
                }
                at += step;
            }
            return true;
        }
        let name = if t.op == O_MEMSET {
            "memset"
        } else if overlap {
            "memmove"
        } else {
            "memcpy"
        };
        let vs: [Value; 3] = [t.a, t.b, t.c];
        if self.cr.mem_tail(i, t) {
            // Through a copy of the epilogue (`finish`): a jump to the routine.
            self.rt_args(vs);
            let at = self.c.jmp32();
            let os = self.cr.obj().sym(name);
            self.tails.push(at as u64 << 32 | os as u64);
            self.tail_ret = i + 1;
            return true;
        }
        self.rt_call(name, vs);
        return true;
    }

    // The condition a `br` or `select` reads from boolean `v` (index `cx`): the flags an instruction left,
    // else its low byte tested.
    fn cond_of(self: &mut Self, cx: u32, v: Value) u32 {
        let fc = self.folded_cmp(v);
        if fc != NONE {
            return fc;
        }
        if self.pend.inst == cx && self.pend.inst != NONE {
            self.keep_flags = true;
            return self.pend.cc;
        }
        // An earlier `test` of it in the block, and nothing since wrote the flags.
        if self.btest_x == cx && self.flags_kept() {
            self.keep_flags = true;
            return self.btest_cc;
        }
        let r = self.reg(v);
        self.c.test_ri(1, r, 0xFF);
        self.btest_x = cx;
        self.btest_end = self.c.len();
        self.btest_cc = x::CC_NE;
        self.keep_flags = true;
        return x::CC_NE;
    }

    // Whether the flags of the test the block noted last (`btest_end`) still hold: each instruction after it
    // writes no flags, as it is a `mov` of an immediate, a `mov` between registers or from memory, a
    // `movzx`, or a `cmov`. Code goes back only at a block's end, so the test's bytes are there.
    const fn flags_kept(self: &Self) bool {
        let n = self.c.len();
        if self.btest_end > n {
            return false;
        }
        let mut p = self.btest_end;
        // Each step passes one instruction of at least 2 bytes.
        while p < n {
            let rex = self.c.b[p as usize] >= 0x40 && self.c.b[p as usize] <= 0x4F;
            let w = rex && (self.c.b[p as usize] & 8) != 0;
            let q = p + rex as u32;
            if q >= n {
                return false;
            }
            let op = self.c.b[q as usize];
            let m = if q + 1 < n {
                self.c.b[q as usize + 1]
            } else {
                0
            };
            let len: u32 = if op >= 0xB8 && op <= 0xBF {
                if w {
                    9
                } else {
                    5
                }
            } else if op == 0xC7 && m >= 0xC0 && (m & 0x38) == 0 {
                6
            } else if op == 0x89 && m >= 0xC0 {
                2
            } else if op == 0x8B {
                1 + self.modrm_len(q + 1)
            } else if op == 0x0F && ((m & 0xF0) == 0x40 || m == 0xB6 || m == 0xB7) {
                2 + self.modrm_len(q + 2)
            } else {
                return false;
            };
            p = q + len;
        }
        return p == n;
    }

    // The bytes the ModRM byte at code byte `p` takes with its SIB byte and displacement; past the code's
    // end when `p` is.
    const fn modrm_len(self: &Self, p: u32) u32 {
        let n = self.c.len();
        if p >= n {
            return n;
        }
        let m = self.c.b[p as usize];
        let (md, rm) = (m >> 6, m & 7);
        if md == 3 {
            return 1;
        }
        let sib = rm == 4;
        let base5 = sib && p + 1 < n && (self.c.b[p as usize + 1] & 7) == 5;
        let disp: u32 = if md == 1 {
            1
        } else if md == 2 || rm == 5 || base5 {
            4
        } else {
            0
        };
        return 1 + sib as u32 + disp;
    }

    fn select_op(self: &mut Self, i: u32, t: Inst) bool {
        let ty = t.ty;
        if (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.cr.lv.pfold[t.b as usize] && lv::cs_kind(
            self.cr.b(),
            t.b,
            t.c,
        ) == lv::CS_INC || (t.c & (VPARAM | VFLAG)) == 0 && t.c != VNONE && self.cr.lv.pfold[t.c as usize] && lv::cs_kind(
            self.cr.b(),
            t.c,
            t.b,
        ) == lv::CS_INC {
            self.carry_select(i, t);
            return true;
        }
        if (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_FCMP {
            self.fsel(i, t);
            return true;
        }
        if self.abs_select(i, t) || self.bool_lea(i, t) {
            return true;
        }
        let cx = self.cr.vx(t.a);
        // The condition first: a folded comparison loads its operands, which the values' registers survive.
        let cc = self.cond_of(cx, t.a);
        if in_mem(ty) {
            // The chosen value's address, then a copy.
            let (b1, o1) = self.mloc(t.b);
            let (b2, o2) = self.mloc(t.c);
            let ra = self.tmp(false);
            let rb = self.tmp(false);
            self.c.lea(ra, x::at(b1, o1 as i32));
            self.c.lea(rb, x::at(b2, o2 as i32));
            self.c.cmov(cc, 8, rb, ra);
            let d = self.cr.mdef(i);
            self.copy_mem(x::RSP, d, rb, 0, type_bytes(ty, self.cr.ptr));
            return true;
        }
        if is_v(ty) {
            let rb = self.reg(t.b);
            let rc = self.reg(t.c);
            let rd = self.def(i);
            self.c.vmov(rd - V0, rb - V0);
            let skip = self.c.jcc32(cc);
            self.c.vmov(rd - V0, rc - V0);
            self.c.land(skip, self.c.len());
            return true;
        }
        // A constant true side (the false side not one, nor dying here in the register a return right after
        // wants): the constant into the result's register, the false side moved in with the condition inverted.
        let mut kc: u64 = 0;
        let rcw = self.cr.va[self.cr.vx(t.c) as usize].reg;
        // The register the result is wanted in: a return's right after, else the plan's.
        let want = if self.ret_want(i) != NOREG {
            self.ret_want(i)
        } else {
            self.plan_reg(i)
        };
        if t.b != t.c && self.cr.const_of(t.b, &mut kc) && !self.cr.const_of(t.c, &mut kc) && rcw != NOREG && !(self.dies_here(
            t.c,
        ) && want == rcw) && !self.planned(i, t.c, rcw) {
            let rc = self.reg(t.c);
            let rd = self.def(i);
            self.materialize(t.b, rd);
            self.c.cmov(x::invert(cc), 8, rd, rc);
            return true;
        }
        // The false side straight into the result's register: a constant or a spilled value takes no
        // register of its own.
        let rb = self.reg(t.b);
        // A constant false side when the true side's register, which dies here, is the one wanted: the
        // result takes it, and the constant moves in with the condition inverted.
        if t.b != t.c && self.cr.const_of(t.c, &mut kc) && (self.dies_here(t.b) && want == rb || self.planned(
            i,
            t.b,
            rb,
        )) {
            let rk = self.tmp(false);
            self.materialize(t.c, rk);
            let rd = self.def_over(i, t.b, rb);
            if rd != rb {
                self.c.mov_rr(8, rd, rb);
            }
            self.c.cmov(x::invert(cc), 8, rd, rk);
            return true;
        }
        if t.b == t.c || self.cr.const_of(t.c, &mut kc) || self.cr.va[self.cr.vx(t.c) as usize].reg == NOREG {
            let rd = self.def(i);
            self.materialize(t.c, rd);
            self.c.cmov(cc, 8, rd, rb);
            return true;
        }
        // Both in registers: the result takes the register of a side that dies here when that one is
        // wanted, or none is and the result has no home (the true side's with the condition inverted).
        let rc = self.reg(t.c);
        let free = want == NOREG && !self.homed(self.cr.vx(i));
        let dc = self.dies_here(t.c) || self.planned(i, t.c, rc);
        let db = self.dies_here(t.b) || self.planned(i, t.b, rb);
        let tb = db && (want == rb || free && !dc);
        if !tb && !(dc && (want == rc || free)) {
            let rd = self.def(i);
            self.materialize(t.c, rd);
            self.c.cmov(cc, 8, rd, rb);
            return true;
        }
        let (s, rs, ro, c1) = if tb {
            (t.b, rb, rc, x::invert(cc))
        } else {
            (t.c, rc, rb, cc)
        };
        let rd = self.def_over(i, s, rs);
        if rd != rs {
            self.c.mov_rr(8, rd, rs);
        }
        self.c.cmov(c1, 8, rd, ro);
        return true;
    }

    // Select `i` (`t`) of 32 or 64 bits on a boolean in a register, whose flags no instruction left, between
    // constants `k1` (true) and `k0` (false), `k1 - k0` 1, 2, 3, 4, 5, 8 or 9 and `k0` within a sign-extended
    // 32 bits: `k0 + b * (k1 - k0)` by `movzx` and `lea`, no test nor `cmov`. Whether it did.
    fn bool_lea(self: &mut Self, i: u32, t: Inst) bool {
        let ty = t.ty;
        let mut k1: u64 = 0;
        let mut k0: u64 = 0;
        let folded = (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize];
        if ty != T_I32 && ty != T_I64 || folded || self.pend.inst == self.cr.vx(t.a) && self.pend.inst != NONE || !self.cr.const_of(
            t.b,
            &mut k1,
        ) || !self.cr.const_of(t.c, &mut k0) {
            return false;
        }
        let w = ty == T_I64;
        let m = ast::pick(w, u64::MAX, 0xFFFFFFFFu64);
        // `k1 - k0` modulo the type's width, with no overflow (`k1 < k0` wraps).
        let (a1, a0) = (k1 & m, k0 & m);
        let d = if a1 >= a0 {
            a1 - a0
        } else {
            a1 + (m - a0) + 1
        };
        let k = if w {
            k0 as i64
        } else {
            ((k0 as u32) as i32) as i64
        };
        if k < -2147483648 || k > 2147483647 || d == 0 || d > 9 || d == 6 || d == 7 {
            return false;
        }
        let rb = self.reg(t.a);
        let rd = self.def(i);
        self.c.ext(1, 4, false, rd, rb);
        if d == 1 && k == 0 {
            return true;
        }
        let mem = if d == 1 {
            x::at(rd, k as i32)
        } else if d == 4 || d == 8 {
            x::ix(NOREG, rd, d.trailing_zeros() as u8, k as i32)
        } else {
            x::ix(rd, rd, (d - 1).trailing_zeros() as u8, k as i32)
        };
        self.lea_to(ast::pick(w, 8u32, 4), rd, mem);
        return true;
    }

    // Select `i` (`t`) on a folded signed comparison of `x` with 0 between `x` and its negation, which the
    // instruction just emitted computed: the sign that negation set picks `x` (`cmovs` for the absolute
    // value, `cmovns` for its negation), with no comparison. Whether it did.
    fn abs_select(self: &mut Self, i: u32, t: Inst) bool {
        let b = self.cr.b();
        if (t.a & (VPARAM | VFLAG)) != 0 || !self.cr.lv.pfold[t.a as usize] || b.insts[t.a as usize].op != O_ICMP {
            return false;
        }
        let (n, x, neg_true) = if lv::cs_kind(b, t.b, t.c) == lv::CS_NEG {
            (t.b, t.c, true)
        } else if lv::cs_kind(b, t.c, t.b) == lv::CS_NEG {
            (t.c, t.b, false)
        } else {
            return false;
        };
        let c = b.insts[t.a as usize];
        let mut k: u64 = 0;
        let zb = c.a == x && self.cr.const_of(c.b, &mut k) && k == 0;
        if !zb && !(c.b == x && self.cr.const_of(c.a, &mut k) && k == 0) {
            return false;
        }
        let cc = if zb {
            c.aux
        } else {
            mirror(c.aux)
        };
        let below = cc == C_SLT || cc == C_SLE;
        if !below && cc != C_SGT && cc != C_SGE {
            return false;
        }
        let z = self.zf;
        let rn = self.cr.va[self.cr.vx(n) as usize].reg;
        if z.at != self.c.len() || z.pos != self.cr.pos || rn == NOREG || z.reg != rn || z.sz != type_bytes(
            self.cr.vt(x),
            self.cr.ptr,
        ) || self.cr.const_of(x, &mut k) {
            return false;
        }
        let rx = self.reg(x);
        let rd = self.def_over(i, n, rn);
        if rd != rn {
            self.c.mov_rr(8, rd, rn);
        }
        self.c.cmov(ast::pick(below == neg_true, x::CC_S, x::CC_NS), 8, rd, rx);
        return true;
    }

    // The register a return right after value `v` takes it in; NOREG when no such return follows.
    const fn ret_want(self: &Self, v: Value) u8 {
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[v as usize] as usize];
        let rl = self.cr.self_lay.ret;
        if v + 1 >= bk.start + bk.len || b.insts[v as usize + 1].op != O_RET || b.insts[v as usize + 1].a != v || rl.kind != ab::L_REG || rl.n != 1 || self.cr.self_lay.parts[rl.p0 as usize].v {
            return NOREG;
        }
        return self.cr.self_lay.parts[rl.p0 as usize].reg;
    }

    // Whether value `v`, in a register it owns, dies at this instruction (`def_over` may take that
    // register).
    const fn dies_here(self: &Self, v: Value) bool {
        let x = self.cr.vx(v);
        let r = self.cr.va[x as usize].reg;
        return r != NOREG && self.cr.owner[r as usize] == x && ((self.xalloc | self.valloc) & bit(r)) != 0 && self.cr.lv.uses[x as usize] == 0 && self.cr.lv.end[x as usize] == self.cr.pos;
    }

    // `va_start`: the `va_list` at `t.a` takes the offsets of the first variadic register in the save area
    // (integer, then vector), the first stack one's address and the save area's address.
    fn va_start(self: &mut Self, t: Inst) {
        let ra = self.reg(t.a);
        if self.win {
            // The address of the first variadic argument's position.
            self.c.lea(S0, x::at(self.fb, 16 + self.cr.self_lay.named_bytes as i32));
            self.c.store(8, S0, x::at(ra, 0));
            return;
        }
        let gp = 8 * self.cr.self_lay.named_gp as i32;
        let fp = 48 + 16 * self.cr.self_lay.named_vr as i32;
        let ov = 16 + (self.cr.self_lay.named_bytes + 7 & ~7u32) as i32;
        self.c.store_i(4, gp, x::at(ra, 0));
        self.c.store_i(4, fp, x::at(ra, 4));
        self.c.lea(S0, x::at(self.fb, ov));
        self.c.store(8, S0, x::at(ra, 8));
        self.c.lea(S0, x::at(x::RSP, self.save_off as i32));
        self.c.store(8, S0, x::at(ra, 16));
    }

    // `va_arg`: the next variadic argument from the `va_list` at `t.a`: from the save area while its
    // registers last (integer ones up to 48 bytes, vector ones up to 176), else from the stack.
    fn va_arg(self: &mut Self, i: u32, t: Inst) bool {
        let ra = self.reg(t.a);
        let ty = t.ty;
        let sz = type_bytes(ty, self.cr.ptr);
        if self.win {
            // r10 = the position's address; a value past 8 bytes (or of another size) is behind a pointer.
            self.c.load(8, false, S0, x::at(ra, 0));
            self.c.lea(S1, x::at(S0, 8));
            self.c.store(8, S1, x::at(ra, 0));
            if ty == T_I128 || is_vec(ty) && sz != 1 && sz != 2 && sz != 4 && sz != 8 {
                self.c.load(8, false, S0, x::at(S0, 0));
            }
            if in_mem(ty) {
                let d = self.cr.mdef(i);
                self.copy_mem(x::RSP, d, S0, 0, sz);
            } else {
                let rd = self.def(i);
                self.ld(ty, rd, x::at(S0, 0));
            }
            return true;
        }
        let mut ngp: u32 = 0;
        let mut nvr: u32 = 0;
        let regs = cc::va_regs(ty, self.cr.ptr, self.vregs, &mut ngp, &mut nvr);
        // r10 = the argument's address.
        let mut out: u32 = NONE;
        if regs {
            let (field, lim, step) = if ngp != 0 {
                (0i32, 48 - 8 * ngp as i32, 8 * ngp as i32)
            } else {
                (4i32, 176 - 16 * nvr as i32, 16 * nvr as i32)
            };
            self.c.load(4, false, S1, x::at(ra, field));
            self.c.alu_ri(x::CMP, 4, S1, lim);
            let over = self.c.jcc32(x::CC_A);
            self.c.load(8, false, S0, x::at(ra, 16));
            self.c.alu_rr(x::ADD, 8, S0, S1);
            self.c.alu_ri(x::ADD, 4, S1, step);
            self.c.store(4, S1, x::at(ra, field));
            out = self.c.jmp32();
            self.c.land(over, self.c.len());
        }
        self.c.load(8, false, S0, x::at(ra, 8));
        if type_align(ty, self.cr.ptr) == 16 {
            self.c.alu_ri(x::ADD, 8, S0, 15);
            self.c.alu_ri(x::AND, 8, S0, -16);
        }
        self.c.lea(S1, x::at(S0, (sz + 7 & ~7u32) as i32));
        self.c.store(8, S1, x::at(ra, 8));
        if out != NONE {
            self.c.land(out, self.c.len());
        }
        if in_mem(ty) {
            let d = self.cr.mdef(i);
            self.copy_mem(x::RSP, d, S0, 0, sz);
        } else {
            let rd = self.def(i);
            self.ld(ty, rd, x::at(S0, 0));
        }
        return true;
    }

    // Atomic loads, stores, read-modify-writes, compare-and-swaps and fences: x86-64 orders plain loads and
    // stores as acquire and release; a sequentially consistent store and every read-modify-write are
    // locked.
    fn atomic(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        if op == O_FENCE {
            if (t.aux & 7) == MO_SEQ_CST {
                self.c.mfence();
            }
            return true;
        }
        let ty = if op == O_ALOAD || op == O_ARMW {
            t.ty
        } else {
            self.cr.vt(t.b)
        };
        assert(!in_mem(ty) && !is_v(ty), "x64gen: an atomic access of a type the verifier rejects");
        let sz = type_bytes(ty, self.cr.ptr);
        let ord = t.aux & 7;
        let rmw_or = op == O_ARMW && (t.aux >> 4 == RMW_AND || t.aux >> 4 == RMW_OR || t.aux >> 4 == RMW_XOR);
        if op == O_ACAS || rmw_or {
            self.vacate(x::RAX);
        }
        let (base, off) = self.addr(
            t.a,
            if op == O_ACAS {
                0
            } else {
                t.c as i32
            },
        );
        let m = x::at(base, off as i32);
        if op == O_ALOAD {
            let rd = self.def(i);
            self.c.load(sz, false, rd, m);
            self.cr.va.index_mut(i as usize).clean = sz < 8;
            return true;
        }
        if op == O_ASTORE {
            let rv = self.reg(t.b);
            if ord == MO_SEQ_CST {
                self.c.mov_rr(8, S1, rv);
                self.c.xchg_m(sz, S1, m);
            } else {
                self.c.store(sz, rv, m);
            }
            return true;
        }
        if op == O_ARMW {
            let r = t.aux >> 4;
            // A sum, difference, and, or or xor whose old value nothing reads: one locked operation on the
            // memory (`lock or [m], 4`), every order's (a locked instruction is a full barrier).
            if r != RMW_XCHG && !self.cr.live_on(self.cr.vx(i)) {
                let alu = if r == RMW_ADD {
                    x::ADD
                } else if r == RMW_SUB {
                    x::SUB
                } else if r == RMW_AND {
                    x::AND
                } else if r == RMW_OR {
                    x::OR
                } else {
                    x::XOR
                };
                let mut k: i32 = 0;
                if self.imm32_of(t.b, sz * 8, &mut k) {
                    self.c.byte(0xF0);
                    self.c.alu_mi(alu, sz, m, k);
                } else {
                    let rv = self.reg(t.b);
                    self.c.byte(0xF0);
                    self.c.alu_mr(alu, sz, m, rv);
                }
                return true;
            }
            let rv = self.reg(t.b);
            if r == RMW_XCHG || r == RMW_ADD || r == RMW_SUB {
                // The old value replaces the operand in its register when the operand dies here.
                let rd = self.def_from(i, t.b, rv);
                if r == RMW_XCHG {
                    self.c.xchg_m(sz, rd, m);
                } else {
                    if r == RMW_SUB {
                        self.c.unary(x::NEG, 8, rd);
                    }
                    self.c.lock_xadd(sz, rd, m);
                }
                return true;
            }
            // and, or, xor: a compare-and-swap loop from the current value.
            self.c.load(sz, false, x::RAX, m);
            let top = self.c.len();
            self.c.mov_rr(8, S1, x::RAX);
            self.c.alu_rr(
                if r == RMW_AND {
                    x::AND
                } else if r == RMW_OR {
                    x::OR
                } else {
                    x::XOR
                },
                8,
                S1,
                rv,
            );
            self.c.lock_cmpxchg(sz, S1, m);
            self.c.jcc_back(x::CC_NE, top);
            self.result_in(i, x::RAX);
            return true;
        }
        // Compare and swap: rax takes the expected value; ZF tells the success.
        let re = self.reg(t.b);
        let rn = self.reg(t.c);
        self.c.mov_rr(8, x::RAX, re);
        self.c.lock_cmpxchg(sz, rn, m);
        // The value rax got back is no result: the flag may take rax.
        self.cr.lock &= ~bit(x::RAX);
        self.cond_value(i, x::CC_E, NONE, false);
        return true;
    }
}

// The ALU operation of integer LIR operation `op`.
const fn alu_of(op: u8) u32 {
    if op == O_ADD {
        return x::ADD;
    }
    if op == O_SUB {
        return x::SUB;
    }
    if op == O_AND {
        return x::AND;
    }
    return ast::pick(op == O_OR, x::OR, x::XOR);
}

// The scalar SSE prefix of a double (`d`) or single operation.
const fn fpfx(d: bool) u32 {
    return ast::pick(d, 0xF2, 0xF3);
}

// The SSE opcode of float operation `op` (O_FADD .. O_FDIV).
const fn fop(op: u8) u32 {
    if op == O_FADD {
        return 0x0F58;
    }
    if op == O_FSUB {
        return 0x0F5C;
    }
    return ast::pick(op == O_FMUL, 0x0F59, 0x0F5E);
}

// The bits of a double (`d`) or single.
const fn ast_mask(d: bool) u64 {
    return ast::pick(d, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFF);
}

// ---- Calls and control flow ----

extend Gen {
    // Before a call: every value in a caller-saved register that lives on or that the call reads goes to
    // its home, and those registers hold nothing after.
    fn spill_for_call(self: &mut Self) {
        let none = Vector::<u32>::new();
        self.clob = ~0u64;
        self.spill_around_call(&none, true);
        self.forget_caller_saved();
    }

    // Before a call: every value in a caller-saved register that the call reads, or that lives past a call
    // that comes `back` (not a sibling call, after which no code of the body runs), is in its home, and
    // only the values `keep` (the register arguments' sources) keep their registers, until
    // `forget_caller_saved`.
    fn spill_around_call(self: &mut Self, keep: &Vector<u32>, back: bool) {
        let mut m = self.cr.held & ~self.xfix & self.clob;
        // Each step clears one register's bit: at most 48 steps.
        while m != 0 {
            let r = m.trailing_zeros() as u8;
            m &= m - 1;
            let xv = self.cr.owner[r as usize];
            if self.cr.va[xv as usize].home == H_FIXED {
                continue;
            }
            let mut kept = false;
            for k in 0..keep.len() {
                kept = kept || keep[k] == xv;
            }
            if back && self.cr.live_on(xv) || self.cr.read_now(xv) && !kept {
                self.spill(xv);
            }
            if !kept {
                self.cr.va.index_mut(xv as usize).reg = NOREG;
                self.cr.va.index_mut(xv as usize).dirty = false;
                self.cr.set_owner(r, NONE);
            }
        }
        self.cr.lock = 0;
        self.cr.tmps = 0;
    }

    // After a call: the caller-saved registers hold no value.
    fn forget_caller_saved(self: &mut Self) {
        let mut m = self.cr.held & ~self.xfix & self.clob;
        // Each step clears one register's bit: at most 48 steps.
        while m != 0 {
            let r = m.trailing_zeros() as u8;
            m &= m - 1;
            let xv = self.cr.owner[r as usize];
            if self.cr.va[xv as usize].home == H_FIXED {
                continue;
            }
            self.cr.va.index_mut(xv as usize).reg = NOREG;
            self.cr.va.index_mut(xv as usize).dirty = false;
            self.cr.set_owner(r, NONE);
        }
    }

    // The argument registers intrinsic call `t`'s instructions `tx` read only as addresses, when every
    // general register they name is one (`intrin::gp_addresses`) of an argument of 8 bytes: `call` reads
    // each such argument where it is, or from a temporary it puts it in, under that register's name
    // (`intrin::grename`), so the instructions write no general register. 0 for none.
    const fn gp_renamed(self: &Self, t: Inst, tx: str, lay: &ab::CallLayout) u64 {
        let ga = intrin::gp_addresses(tx);
        if ga == 0 || ga == ~0u64 {
            return 0;
        }
        let b = self.cr.b();
        let mut m: u64 = 0;
        for k in 0..b.pool[t.b as usize] {
            let loc = lay.locs[k as usize];
            if loc.kind != ab::L_REG || loc.n != 1 || loc.ext != 0 || lay.parts[loc.p0 as usize].v || type_bytes(
                self.cr.vt(b.pool[(t.c + k) as usize]),
                self.cr.ptr,
            ) != 8 {
                continue;
            }
            m |= bit(lay.parts[loc.p0 as usize].reg) & ga;
        }
        return ast::pick(m == ga, m, 0u64);
    }

    // The registers intrinsic call `t` writes when its instructions are `tx`: its vector arguments' and
    // its result's (`ab::intrinsic_layout`) and those `tx` names but the addresses `call` renames
    // (`gp_renamed`). An integer argument whose register `tx` does not name is an immediate of the
    // instructions (`@k`): its register keeps its value (`imm_arg`).
    fn intrin_clob(self: &Self, t: Inst, tx: str) u64 {
        let gp: [u8; 8] = [x::RDI, x::RSI, x::RDX, x::RCX, x::R8, x::R9, x::R10, x::R11];
        let ret: [u8; 2] = [x::RAX, x::RDX];
        let mut lay = ab::CallLayout::new();
        ab::intrinsic_layout(self.cr.b(), t.b, self.cr.ptr, gp[0..8], ret[0..2], &mut lay);
        let na = lay.nargs();
        let addr = self.gp_renamed(t, tx, &lay);
        let mut m: u64 = 0;
        for q in 0..lay.parts.len() {
            let pa = lay.parts[q];
            if pa.v || q >= na {
                m |= bit(preg(pa));
            }
        }
        let mut j: usize = 0;
        while j < tx.len() {
            if tx.byte_at(j) != b'%' {
                j += 1;
                continue;
            }
            let st = j + 1;
            j = st;
            while j < tx.len() {
                let ch = tx.byte_at(j);
                if !(ch >= b'a' && ch <= b'z' || ch >= b'0' && ch <= b'9') {
                    break;
                }
                j += 1;
            }
            let r = x64_clobber(tx.slice(st, j));
            if r != NOREG && (addr & bit(r)) == 0 {
                m |= bit(r);
            }
        }
        return m;
    }

    fn call_layout(self: &mut Self, t: Inst) {
        let b = self.cr.b();
        if t.op == O_CALL && self.intrinsic(t.a).len() != 0 {
            let gp: [u8; 8] = [x::RDI, x::RSI, x::RDX, x::RCX, x::R8, x::R9, x::R10, x::R11];
            let ret: [u8; 2] = [x::RAX, x::RDX];
            ab::intrinsic_layout(b, t.b, self.cr.ptr, gp[0..8], ret[0..2], &mut self.cr.lay);
            // A template names registers of the body's width: a vector that wide stays in its register.
            self.cr.lay.wide = self.cpu.vector.max(16);
            return;
        }
        let q = self.lay_index(t);
        self.cr.lay.copy_from(&self.lays[q]);
    }

    // The index in `lays` of the layout of call `t` (no intrinsic), `self.cr.lay` unchanged: once per
    // signature and convention in the body, which give the layout.
    fn lay_index(self: &mut Self, t: Inst) usize {
        let b = self.cr.b();
        let sc = t.op == O_CALL && self.sc_conv(b.syms[t.a as usize]);
        let key = (2 * t.b + sc as u32) as usize;
        if self.lay_at[key] != NONE {
            return self.lay_at[key] as usize;
        }
        let q = self.nlay;
        self.nlay += 1;
        self.lay_at[key] = q as u32;
        if q == self.lays.len() {
            self.lays.push(ab::CallLayout::new());
        }
        classify(self.win, sc, b, t.b, self.cr.ptr, self.vregs, self.lays.index_mut(q));
        return q;
    }

    // Whether a call of package function symbol `s` takes Super-C's own convention (`w64::classify`'s
    // `sc`): under Microsoft x64, a function of the program no C code reaches by name (not an extern
    // binding, not `@export` or `@used`). C reaches the others through `w64::thunks`.
    const fn sc_conv(self: &Self, s: u32) bool {
        let y = unsafe (*self.pkg).syms[s as usize];
        return self.win && y.kind == SK_FUNC && !y.ext && !y.used;
    }

    // The float function intrinsic body symbol `s` is (`FF_*`) and its float's bytes: `fabs` and `round` 8,
    // `fabsf` and `roundf` 4; FF_NONE for another.
    const fn float_fn(self: &Self, s: u32) (u8, u32) {
        let p = unsafe &*self.pkg;
        let nm = p.spell(p.syms[self.cr.b().syms[s as usize] as usize].name);
        let n = if nm.starts_with("__sc_x_") {
            nm.slice(7, nm.len())
        } else {
            nm
        };
        return if n == "fabs" {
            (FF_ABS, 8)
        } else if n == "fabsf" {
            (FF_ABS, 4)
        } else if n == "round" {
            (FF_ROUND, 8)
        } else if n == "roundf" {
            (FF_ROUND, 4)
        } else {
            (FF_NONE, 0u32)
        };
    }

    // The argument of intrinsic call `t` whose register its template writes the result into, both whole
    // vectors in that register, NONE for none (`Live::cover`).
    fn call_over(self: &mut Self, t: Inst) u32 {
        let b = self.cr.b();
        let tpl = self.intrinsic(t.a);
        let np = b.pool[t.b as usize];
        self.call_layout(t);
        let rl = self.cr.lay.ret;
        if !self.cr.lay.whole_vreg(rl, t.ty) {
            return NONE;
        }
        let pr = self.cr.lay.parts[rl.p0 as usize].reg as u32;
        if !intrin::vwrites(false, tpl, pr) {
            return NONE;
        }
        for k in 0..np {
            let loc = self.cr.lay.locs[k as usize];
            let v = b.pool[(t.c + k) as usize];
            if self.cr.lay.whole_vreg(loc, self.cr.vt(v)) && self.cr.lay.parts[loc.p0 as usize].reg as u32 == pr {
                return k;
            }
        }
        return NONE;
    }

    // The instructions of the intrinsic body symbol `s` names (`target::intrin`, `itpl`); empty for another
    // function.
    const fn intrinsic(self: &Self, s: u32) str<'static> {
        return self.itpl[s as usize];
    }

    // Whether call `t`, instruction `i`, is a sibling call (`Package.tail`, `tail_ok`): its block returns
    // its result (or nothing) right after it, its result's code is the body's, it passes every argument in
    // registers and no aggregate but one in the registers it arrived in (`pass_parts`; else a copy in this
    // frame), its aggregate result, from a body that returns nothing, in memory outside this frame, and it
    // is no variadic call (System V's al),
    // no intrinsic and no call through the address slot (`-fno-plt`); then its return is not emitted
    // (`tail_ret`).
    fn sibling(self: &mut Self, i: u32, t: Inst) bool {
        if !self.sib_shape(i, t) {
            return false;
        }
        self.tail_ret = i + 1;
        return true;
    }

    // `sibling`'s test, without marking the return: the call's shape, then its layout (`call_layout`).
    fn sib_shape(self: &mut Self, i: u32, t: Inst) bool {
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
        if !self.cr.tail_ok || i + 2 != bk.start + bk.len || (b.pool[t.b as usize + 1] & SIG_VARIADIC) != 0 {
            return false;
        }
        let r = b.insts[i as usize + 1];
        let rt = b.pool[t.b as usize + 2];
        // An aggregate result into memory its address operand names, from a body that returns nothing; or
        // into this body's own result memory, of the body's result code (`fwd`), both in memory: the callee
        // writes it and returns as this body would.
        let into0 = (rt & AGG) != 0 && b.pool[b.sig as usize + 2] == T_NONE as u32 && t.ty == T_NONE;
        let own = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
        let fwd = (rt & AGG) != 0 && rt == b.pool[b.sig as usize + 2] && t.ty == T_NONE && b.pool[(t.c + b.pool[t.b as usize]) as usize] == own && self.cr.self_lay.ret.kind == ab::L_SRET;
        let into = into0 || fwd;
        if r.op != O_RET || !(r.a == i && t.ty != T_NONE || r.a == VNONE && t.ty == T_NONE) || (((rt ^ b.pool[b.sig as usize + 2]) & ~SIG_BOOL) != 0 || (rt & AGG) != 0) && !into {
            return false;
        }
        self.call_layout(t);
        if self.cr.lay.ret.kind == ab::L_SRET != into {
            return false;
        }
        // That memory is not an aggregate parameter's that arrives in registers, which this frame holds.
        let v = if into {
            b.pool[(t.c + b.pool[t.b as usize]) as usize]
        } else {
            VNONE
        };
        let e0 = b.blocks[0].param_start;
        if into && (v & VPARAM) != 0 && (v & ~VPARAM) >= e0 && (v & ~VPARAM) - e0 < b.pool[b.sig as usize] {
            let p = (v & ~VPARAM) - e0;
            if (b.pool[(b.sig + 3 + p) as usize] & AGG) != 0 && self.cr.self_lay.locs[p as usize].kind == ab::L_REG {
                return false;
            }
        }
        let p = unsafe &*self.pkg;
        if t.op == O_CALL && (self.intrinsic(t.a).len() != 0 || p.no_plt && !self.win && p.syms[b.syms[t.a as usize] as usize].ext) {
            return false;
        }
        for k in 0..b.pool[t.b as usize] {
            let a = b.pool[(t.c + k) as usize];
            let passed = self.cr.va[self.cr.vx(a) as usize].home == H_PASSED;
            // An aggregate passed by reference whose address is the caller's (an entry parameter but an
            // aggregate that arrives in registers, which this frame holds) outlives the frame.
            let q = if (a & VPARAM) != 0 && (a & ~VPARAM) >= e0 && (a & ~VPARAM) - e0 < b.pool[b.sig as usize] {
                (a & ~VPARAM) - e0
            } else {
                NONE
            };
            let theirs = q != NONE && !((b.pool[(b.sig + 3 + q) as usize] & AGG) != 0 && self.cr.self_lay.locs[q as usize].kind == ab::L_REG);
            if self.cr.lay.locs[k as usize].kind == ab::L_REF_REG && self.by_address(t, k) && theirs {
                continue;
            }
            if (b.pool[(t.b + 3 + k) as usize] & AGG) != 0 && !passed || self.cr.lay.locs[k as usize].kind != ab::L_REG {
                return false;
            }
        }
        // The epilogue's `vzeroupper` would clear a 32-byte argument's upper half.
        return ast::pick(self.ymm && ymm_parts(&self.cr.lay), false, true);
    }

    fn call(self: &mut Self, i: u32, t: Inst) bool {
        let b = self.cr.b();
        let sig = t.b;
        let np = b.pool[sig as usize];
        let rt = b.pool[sig as usize + 2];
        // A call of a failure path of constant arguments: one call of the object's thunk for them.
        if self.const_call(i, t) {
            return true;
        }
        if self.tick[i as usize] != 0 {
            return self.tick_call(i);
        }
        let tpl = if t.op == O_CALL {
            self.intrinsic(t.a)
        } else {
            ""
        };
        // `fabs`, `fabsf`, `round` and `roundf` in any registers, their masks read from the body's constants:
        // no template's fixed registers.
        let (fk, fw) = if tpl.len() != 0 {
            self.float_fn(t.a)
        } else {
            (FF_NONE, 0u32)
        };
        if fk != FF_NONE {
            let d = fw == 8;
            let a = b.pool[t.c as usize];
            let ra = self.reg(a);
            if fk == FF_ABS {
                let rd = self.def_from(i, a, ra);
                self.fsign(d, true, rd);
                return true;
            }
            // Half away from 0: the integer part of `x + copysign(0.5 - ulp, x)` (`roundsd` 11).
            let sb = ast::pick(d, 0x8000000000000000u64, 0x8000000080000000u64);
            let half = ast::pick(d, 0x3FDFFFFFFFFFFFFFu64, 0x3EFFFFFF3EFFFFFFu64);
            let pfx: u32 = ast::pick(d, 0x66, 0);
            let s = self.tmp(true);
            let ks = self.const_sym([sb, sb]);
            self.c.vload(16, s - V0, x::rip());
            self.reloc_rip(x::R_PC32, ks, 0);
            self.c.sse_rr(pfx, 0x0F54, s - V0, ra - V0);
            let kh = self.const_sym([half, half]);
            self.c.rm(pfx, 0x0F56, false, s - V0, x::rip(), false);
            self.reloc_rip(x::R_PC32, kh, 0);
            self.c.sse_rr(fpfx(d), 0x0F58, s - V0, ra - V0);
            let rd = self.def_over(i, a, ra);
            self.c.sse_rr(0x66, ast::pick(d, 0x0F3A0Bu32, 0x0F3A0A), rd - V0, s - V0);
            self.c.byte(11);
            return true;
        }
        self.call_layout(t);
        self.clob = ~0u64;
        // An intrinsic's instructions, its constant arguments in place.
        let mut text = String::new();
        if tpl.len() != 0 {
            self.cimm.truncate(0);
            self.cknown.truncate(0);
            for k in 0..np {
                let mut u: u64 = 0;
                self.cknown.push(self.cr.const_of(b.pool[(t.c + k) as usize], &mut u));
                self.cimm.push(u as i64);
            }
            if !intrin::expand(tpl, self.cimm[0..self.cimm.len()], self.cknown[0..self.cknown.len()], &mut text) {
                return self.cr.refuse("an intrinsic's immediate argument of no constant value");
            }
        }
        let tx = text.as_str();
        if tpl.len() != 0 {
            // An intrinsic writes the registers it names and its arguments' and result's: the others
            // keep their values.
            self.clob = self.intrin_clob(t, tx);
        }
        let addr = if tpl.len() != 0 {
            self.gp_renamed(t, tx, &self.cr.lay)
        } else {
            0u64
        };
        // A vector argument a register holds whole stays there: the template reads it under that
        // register's name in place of its argument register (`ren`), which it must not write and no part
        // or other name may be, nor an instruction's fixed operand (`intrin::vfixed`). A written one is
        // renamed only when it is the result's and the argument dies here, or is a loop header parameter
        // the result's chain ends in (`step_chain`: the back edge alone writes it on): the result is then in
        // the argument's register (`rres`). An argument in the register another argument's name stands for
        // waits for the others (`wait`): one of them that stays in its own register frees that name, and the
        // argument then stays too.
        fill(&mut self.cren, np as usize, false);
        let mut wait = Vector::<bool>::new();
        fill(&mut wait, np as usize, false);
        let mut from = Vector::<u32>::new();
        let mut to = Vector::<u32>::new();
        let mut rres = NOREG;
        let mut stepped = false;
        // An argument a one-instruction three-operand template reads and overwrites, which lives on: its
        // sources read it in its register, the destination stays (`intrin::vsplit_dest`).
        let mut src: (u32, u32) = (99, 99);
        for round in 0..2u32 {
            for k in 0..np {
                let loc = self.cr.lay.locs[k as usize];
                let v = b.pool[(t.c + k) as usize];
                let x = self.cr.vx(v);
                let vr = self.cr.va[x as usize].reg;
                let mut ok = tpl.len() != 0 && self.cr.lay.whole_vreg(loc, self.cr.vt(v)) && vr != NOREG && vr >= V0;
                // Free of the template, or already in its own argument register.
                let named = ok && (self.clob & bit(vr)) != 0 && vr != V0 + self.cr.lay.parts[loc.p0 as usize].reg;
                if round == 0 && named {
                    wait[k as usize] = true;
                    continue;
                }
                if round == 1 && !wait[k as usize] {
                    continue;
                }
                ok = ok && !named && !intrin::vfixed(tx, self.cr.lay.parts[loc.p0 as usize].reg);
                for j in 0..to.len() {
                    ok = ok && to[j] != (vr - V0) as u32;
                }
                let pr = if ok {
                    self.cr.lay.parts[loc.p0 as usize].reg as u32
                } else {
                    0u32
                };
                let mut split = false;
                if ok && intrin::vwrites(false, tx, pr) {
                    let rl = self.cr.lay.ret;
                    let whole = rres == NOREG && self.cr.lay.whole_vreg(rl, t.ty);
                    let over = whole && self.cr.lay.parts[rl.p0 as usize].reg as u32 == pr;
                    if over && self.cr.dies(x) {
                        rres = vr;
                    } else if over && self.cr.owner[vr as usize] == x && self.step_chain(i, x, vr) {
                        rres = vr;
                        stepped = true;
                    } else {
                        split = src.0 == 99 && vr != V0 + pr as u8 && intrin::vsplit_dest(false, tx, pr);
                        ok = split;
                    }
                }
                // An immediate of the template's instructions is in no register.
                self.cren[k as usize] = ok || self.cr.lay.imm_arg(loc, self.clob);
                if split {
                    src = (pr, (vr - V0) as u32);
                } else if ok {
                    from.push(pr);
                    to.push(vr - V0);
                    self.clob &= ~bit(V0 + pr as u8);
                }
            }
        }
        // A result that lives on gets a register no later template names, when none is renamed yet: the
        // template's result register takes its name, and an argument there moves to it instead.
        let mut rmov = NONE;
        // The result in the register of the header parameter its chain ends in (`chain_home`).
        let mut chained = false;
        let rl = self.cr.lay.ret;
        if tpl.len() != 0 && rres == NOREG && self.cr.lay.whole_vreg(rl, t.ty) && self.cr.live_on(self.cr.vx(i)) && !intrin::vfixed(
            tx,
            self.cr.lay.parts[rl.p0 as usize].reg,
        ) {
            let mut taken = self.clob | self.cr.lock | self.cr.tmps;
            for j in 0..to.len() {
                taken |= bit(V0 + to[j] as u8);
            }
            // A register no value holds: a scratch home may live across the template. The plan's register for
            // the result first (`seg_take`), then one of xmm8 and up under System V, which no template names
            // (`alloc`).
            let free = self.valloc & ~taken & ~self.cr.held;
            if free != 0 {
                let x = self.cr.vx(i);
                let mut f = NOREG;
                if self.cr.lv.seg_val(x) {
                    let s = self.cr.lv.seg_of(x, self.cr.lv.pos[self.cr.lv.def_blk[x as usize] as usize]);
                    if s != NONE && (free & bit(self.cr.seg_reg[s as usize])) != 0 {
                        f = self.seg_take(x);
                    }
                }
                if f == NOREG {
                    let sr = self.chain_home(i);
                    if sr != NOREG && (taken & bit(sr)) == 0 {
                        f = sr;
                        chained = true;
                    }
                }
                if f == NOREG {
                    let high = ast::pick(self.win, 0u64, free & ~(0xFFu64 << V0 as u64));
                    // Under Microsoft x64 one of xmm6..xmm13, which the prologue then saves.
                    f = self.taken(ast::pick(high != 0, high, free).trailing_zeros() as u8);
                }
                let pr = self.cr.lay.parts[rl.p0 as usize].reg as u32;
                rmov = pr;
                rres = f;
                from.push(pr);
                to.push(f - V0);
                self.clob &= ~bit(V0 + pr as u8);
                self.clob |= bit(f);
            }
        }
        // An argument the result's template register holds, which the result left (`rmov`; a two-operand
        // SSE template writes its first argument's register): the template reads it there, under that name.
        if rmov != NONE {
            for k in 0..np {
                let loc = self.cr.lay.locs[k as usize];
                let v = b.pool[(t.c + k) as usize];
                let vr = self.cr.va[self.cr.vx(v) as usize].reg;
                if self.cren[k as usize] || vr != V0 + rmov as u8 || !self.cr.lay.whole_vreg(loc, self.cr.vt(v)) {
                    continue;
                }
                let pa = self.cr.lay.parts[loc.p0 as usize].reg as u32;
                let mut named = pa == rmov || intrin::vwrites(false, tx, pa);
                for j in 0..from.len() {
                    named = named || from[j] == pa;
                }
                if !named {
                    self.cren[k as usize] = true;
                    from.push(pa);
                    to.push(rmov);
                    self.clob &= ~bit(V0 + pa as u8);
                }
            }
        }
        if from.len() != 0 || src.0 != 99 {
            let mut renamed = String::new();
            intrin::vrename(false, tx, from[0..from.len()], to[0..to.len()], src, &mut renamed);
            text = renamed;
            if rres != NOREG {
                self.clob |= bit(rres);
            }
        }
        // The scalar register arguments in registers stay there: one parallel move takes them to the
        // argument registers.
        // A value the call also reads otherwise (an aggregate's address, the callee, the result's address)
        // is read from its home after the move, which may take its register.
        let mut other = Vector::<u32>::new();
        let nops = np + ((rt & AGG) != 0) as u32;
        for k in 0..nops {
            let v = b.pool[(t.c + k) as usize];
            let ref_agg = k < np && self.cr.lay.locs[k as usize].kind == ab::L_REF_REG && self.by_address(t, k);
            if !ref_agg && (k == np || self.cr.lay.locs[k as usize].kind != ab::L_REG || (b.pool[(sig + 3 + k) as usize] & AGG) != 0) {
                other.push(self.cr.vx(v));
            }
        }
        if t.op == O_CALLIND {
            other.push(self.cr.vx(t.a));
        }
        // The values read after the move: a memory value passed by reference, the callee, the result's
        // address. (An aggregate's address passed by reference moves with the scalars.)
        let mut late = Vector::<u32>::new();
        for k in 0..nops {
            if k == np || self.cr.lay.locs[k as usize].kind == ab::L_REF_REG && !self.by_address(t, k) {
                late.push(self.cr.vx(b.pool[(t.c + k) as usize]));
            }
        }
        if t.op == O_CALLIND {
            late.push(self.cr.vx(t.a));
        }
        let mut keep = Vector::<u32>::new();
        // An indirect call's callee that no argument is and that dies at the call, in a register no
        // argument, result address or `al` takes: kept there (not saved around the call, locked after the
        // moves), and the call reads it there (`ctarget`). Not when an argument is a thread-local address,
        // whose code writes rax or calls.
        let mut ctarget = NOREG;
        if t.op == O_CALLIND {
            let x = self.cr.vx(t.a);
            let r = self.cr.va[x as usize].reg;
            let mut dests: u64 = ast::pick((b.pool[sig as usize + 1] & SIG_VARIADIC) != 0, bit(x::RAX), 0);
            let mut ok = r != NOREG && r < V0 && !self.cr.live_on(x) && self.cr.va[x as usize].home != H_FIXED;
            for k in 0..nops {
                let v = b.pool[(t.c + k) as usize];
                ok = ok && self.cr.vx(v) != x;
                if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && b.insts[v as usize].op == O_SYMADDR {
                    ok = ok && unsafe (*self.pkg).syms[b.syms[b.insts[v as usize].a as usize] as usize].kind != SK_TLS;
                }
            }
            for k in 0..np {
                let loc = self.cr.lay.locs[k as usize];
                for q in 0..loc.n as u32 {
                    dests |= bit(preg(self.cr.lay.parts[(loc.p0 + q) as usize]));
                }
            }
            if self.cr.lay.ret.kind == ab::L_SRET {
                dests |= bit(self.arg(0));
            }
            if ok && (dests & bit(r)) == 0 {
                ctarget = r;
                keep.push(x);
            }
        }
        // The result's address that a register holds and no other operand is moves with the scalars.
        let mut resmv = false;
        if tpl.len() == 0 && nops > np && self.cr.lay.ret.kind == ab::L_SRET {
            let x = self.cr.vx(b.pool[(t.c + np) as usize]);
            let mut n = (t.op == O_CALLIND && self.cr.vx(t.a) == x) as u32;
            for q in 0..nops {
                n += (self.cr.vx(b.pool[(t.c + q) as usize]) == x) as u32;
            }
            resmv = n == 1 && self.cr.va[x as usize].reg != NOREG;
            if resmv {
                keep.push(x);
            }
        }
        for k in 0..np {
            let v = b.pool[(t.c + k) as usize];
            let x = self.cr.vx(v);
            let mut shared = false;
            for q in 0..other.len() {
                shared = shared || other[q] == x;
            }
            let vty = self.cr.vt(v);
            let loc = self.cr.lay.locs[k as usize];
            // A stack argument reads its register before the move, which may write it (so not when the call
            // reads the value after the move too).
            let mut after = false;
            for q in 0..late.len() {
                after = after || late[q] == x;
            }
            if tpl.len() == 0 && (b.pool[(sig + 3 + k) as usize] & AGG) != 0 && self.parts_moved(v, loc, &late) || loc.kind == ab::L_STACK && !after && self.cr.va[x as usize].reg != NOREG {
                keep.push(x);
                continue;
            }
            let ref_agg = loc.kind == ab::L_REF_REG && self.by_address(t, k);
            if !shared && (ref_agg || loc.kind == ab::L_REG && (b.pool[(sig + 3 + k) as usize] & AGG) == 0 && (!in_mem(
                vty,
            ) || self.cr.lay.whole_vreg(loc, vty))) && self.cr.va[x as usize].reg != NOREG {
                keep.push(x);
            }
        }
        // The values of the stores this call takes in place of its aggregates' memory (`arg_relays`).
        let (lo, hi) = self.cr.lv.relayed_of(i);
        for q in lo..hi {
            let x = self.cr.vx(b.insts[(self.cr.lv.relayed[q as usize] & 0xFFFFFFFF) as usize].b);
            if self.cr.va[x as usize].reg != NOREG {
                keep.push(x);
            }
        }
        // A sibling call's return is not emitted: only its arguments read the values after it.
        let back = !((t.op == O_CALL || !self.win) && self.sib_shape(i, t));
        self.spill_around_call(&keep, back);
        let mut rvals = Vector::<u64>::new();
        // The registers the template reads in place of its argument registers hold no temporary.
        for j in 0..to.len() {
            self.cr.lock |= bit(V0 + to[j] as u8);
        }
        // The addresses the template reads (`gp_renamed`): each argument's register when one holds it, else a
        // temporary it is put in after the other arguments; the template names those registers.
        let mut gfrom = Vector::<u8>::new();
        let mut gto = Vector::<u8>::new();
        let mut gmat = Vector::<(Value, u8)>::new();
        for pass in 0..2u32 {
            for k in 0..np {
                let loc = self.cr.lay.locs[k as usize];
                if addr == 0 || loc.kind != ab::L_REG || loc.n != 1 || self.cr.lay.parts[loc.p0 as usize].v {
                    continue;
                }
                let pr = self.cr.lay.parts[loc.p0 as usize].reg;
                let mut done = (addr & bit(pr)) == 0;
                for j in 0..gfrom.len() {
                    done = done || gfrom[j] == pr;
                }
                let v = b.pool[(t.c + k) as usize];
                let vr = self.cr.va[self.cr.vx(v) as usize].reg;
                let held = vr != NOREG && vr < V0;
                // The held ones first: no temporary takes their registers.
                if done || held != (pass == 0) {
                    continue;
                }
                let r = if held {
                    vr
                } else {
                    self.tmp(false)
                };
                if !held {
                    gmat.push((v, r));
                }
                self.cr.lock |= bit(r);
                gfrom.push(pr);
                gto.push(r);
            }
        }
        // An intrinsic's arguments in rdi and rsi, which Microsoft x64 saves: the values there go to
        // slots of their own around it. The scratch registers r10 and r11 take arguments of integer
        // intrinsics only: no argument's materializing needs them.
        let mut saved = Vector::<(u8, i64)>::new();
        if tpl.len() != 0 {
            let na = if self.cr.lay.ret.kind == ab::L_REG {
                self.cr.lay.ret.p0 as usize
            } else {
                self.cr.lay.parts.len()
            };
            let mut args: u64 = 0;
            let mut vec = false;
            for q in 0..na {
                let pa = self.cr.lay.parts[q];
                if pa.v {
                    vec = true;
                } else {
                    args |= bit(pa.reg);
                }
            }
            assert(
                !vec || (args & (bit(S0) | bit(S1))) == 0,
                "x64: an intrinsic with arguments in r10 or r11 takes integers alone",
            );
            let keep_cs = args & (bit(x::RDI) | bit(x::RSI)) & self.xfix & self.clob;
            self.saves(keep_cs);
            let mut m = keep_cs & self.cr.held;
            // Each step clears one register's bit: at most 2 steps.
            while m != 0 {
                let cr = m.trailing_zeros() as u8;
                m &= m - 1;
                let off = self.cr.slot_alloc(16, 16) as i64;
                self.save_reg(cr, off, true);
                saved.push((cr, off));
            }
        }
        // Stack arguments first, through the scratch registers.
        for k in 0..np {
            let loc = self.cr.lay.locs[k as usize];
            if loc.kind == ab::L_REF_STACK {
                if self.by_address(t, k) {
                    // An aggregate's address as it is (`L_REF_REG`'s rule).
                    self.materialize(b.pool[(t.c + k) as usize], S0);
                } else {
                    let at = self.ref_copy(b.pool[(t.c + k) as usize], b.pool[(sig + 3 + k) as usize]);
                    self.c.lea(S0, x::at(x::RSP, at));
                }
                self.c.store(8, S0, x::at(x::RSP, loc.off as i32));
                continue;
            }
            if loc.kind != ab::L_STACK {
                continue;
            }
            let v = b.pool[(t.c + k) as usize];
            let pt = b.pool[(sig + 3 + k) as usize];
            let vty = self.cr.vt(v);
            if (pt & AGG) != 0 {
                // From the address's register when one holds it, a slot or frame address as its offset.
                let rv = self.cr.va[self.cr.vx(v) as usize].reg;
                let (fr, fb, at) = self.frame_addr(v);
                if fr {
                    self.copy_mem(x::RSP, loc.off, fb, at, loc.size);
                    continue;
                }
                if rv == NOREG {
                    self.materialize(v, S1);
                }
                self.copy_mem(x::RSP, loc.off, ast::pick(rv == NOREG, S1, rv), 0, loc.size);
            } else if in_mem(vty) {
                let (base, off) = self.mloc(v);
                self.copy_mem(x::RSP, loc.off, base, off, loc.size);
            } else {
                // A constant a 32-bit immediate holds goes into memory as it is, a value in a register from
                // there.
                let mut k: i32 = 0;
                let rv = self.cr.va[self.cr.vx(v) as usize].reg;
                if rv != NOREG {
                    self.st(vty, rv, x::at(x::RSP, loc.off as i32));
                } else if !is_v(vty) && self.imm32_of(v, type_bits(vty, self.cr.ptr), &mut k) {
                    self.c.mov_mi(type_bytes(vty, self.cr.ptr), x::at(x::RSP, loc.off as i32), k);
                } else {
                    let r = ast::pick(is_v(vty), self.vs0, S0);
                    self.materialize(v, r);
                    self.st(vty, r, x::at(x::RSP, loc.off as i32));
                }
            }
        }
        // The scalars from registers and homes as one parallel move; a narrow one then extends in place. An
        // aggregate whose stores relay (`arg_relays`) takes their values.
        self.mv.truncate(0);
        self.crelay.truncate(0);
        for k in 0..np {
            let loc = self.cr.lay.locs[k as usize];
            let v = b.pool[(t.c + k) as usize];
            let vty = self.cr.vt(v);
            let va = self.cr.va[self.cr.vx(v) as usize];
            if va.home == H_PASSED {
                // Each part from the register it arrived in (`pass_parts`), whole.
                let pl = self.cr.self_lay.locs[va.off as usize];
                for q in 0..loc.n as u32 {
                    let pa = self.cr.lay.parts[(loc.p0 + q) as usize];
                    self.mv.push(
                        Mv {
                            src: Lc { kind: LC_REG, reg: self.pin_reg[(pl.p0 + q) as usize], off: 0, val: NONE },
                            dst: Lc { kind: LC_REG, reg: pa.reg + ast::pick(pa.v, V0, 0), off: 0, val: NONE },
                            v: pa.v,
                            bytes: ast::pick(pa.v && pa.size > 8, 16, 8),
                            done: false,
                        },
                    );
                }
                self.crelay.push(true);
                continue;
            }
            self.crelay.push(
                loc.kind == ab::L_REG && (b.pool[(sig + 3 + k) as usize] & AGG) != 0 && relay_parts(
                    self,
                    i,
                    v,
                    loc,
                    &mut rvals,
                ),
            );
            if tpl.len() == 0 && !self.crelay[k as usize] && (b.pool[(sig + 3 + k) as usize] & AGG) != 0 && self.parts_moved(
                v,
                loc,
                &late,
            ) {
                // Each part loads through the address's register in the parallel move.
                let ar = self.cr.va[self.cr.vx(v) as usize].reg;
                for q in 0..loc.n as u32 {
                    let pa = self.cr.lay.parts[(loc.p0 + q) as usize];
                    self.mv.push(
                        Mv {
                            src: Lc { kind: LC_MEM, reg: ar, off: pa.off as i32, val: NONE },
                            dst: Lc { kind: LC_REG, reg: preg(pa), off: 0, val: NONE },
                            v: pa.v,
                            bytes: pa.size,
                            done: false,
                        },
                    );
                }
                self.crelay[k as usize] = true;
                continue;
            }
            if loc.kind == ab::L_REF_REG && self.by_address(t, k) {
                // An aggregate's address passed by reference: a scalar of the move, but a frame address,
                // which the argument loop makes.
                let src = self.loc_of(self.cr.vx(v));
                if src.kind != LC_VAL {
                    let pa = self.cr.lay.parts[loc.p0 as usize];
                    self.mv.push(
                        Mv {
                            src: src,
                            dst: Lc { kind: LC_REG, reg: pa.reg, off: 0, val: NONE },
                            v: false,
                            bytes: 8,
                            done: false,
                        },
                    );
                    self.crelay[k as usize] = true;
                }
                continue;
            }
            if loc.kind != ab::L_REG || (b.pool[(sig + 3 + k) as usize] & AGG) != 0 || in_mem(vty) && !self.cr.lay.whole_vreg(
                loc,
                vty,
            ) || self.cren[k as usize] {
                continue;
            }
            let src = self.loc_of(self.cr.vx(v));
            if src.kind == LC_VAL {
                continue;
            }
            let pa = self.cr.lay.parts[loc.p0 as usize];
            let r = if pa.v && pa.reg as u32 == rmov {
                rres
            } else {
                preg(pa)
            };
            // The register still holds the value the edge into the block moved out of it.
            if !pa.v && self.left_in(self.cr.vx(v), r) {
                continue;
            }
            self.mv.push(
                Mv {
                    src: src,
                    dst: Lc { kind: LC_REG, reg: r, off: 0, val: NONE },
                    v: pa.v,
                    bytes: type_bytes(vty, self.cr.ptr),
                    done: false,
                },
            );
        }
        if resmv {
            let src = self.loc_of(self.cr.vx(b.pool[(t.c + np) as usize]));
            self.mv.push(
                Mv {
                    src: src,
                    dst: Lc { kind: LC_REG, reg: self.arg(0), off: 0, val: NONE },
                    v: false,
                    bytes: 8,
                    done: false,
                },
            );
        }
        // Per argument: whether the move took it, and whether its register then holds it zero-extended.
        self.cmoved.truncate(0);
        self.cclean.truncate(0);
        for k in 0..np {
            let v = b.pool[(t.c + k) as usize];
            let x = self.cr.vx(v);
            let va = self.cr.va[x as usize];
            let vty = self.cr.vt(v);
            let loc = self.cr.lay.locs[k as usize];
            // A renamed argument is read where it is.
            self.cmoved.push(
                loc.kind == ab::L_REG && (b.pool[(sig + 3 + k) as usize] & AGG) == 0 && (!in_mem(vty) || self.cr.lay.whole_vreg(
                    loc,
                    vty,
                )) && self.loc_of(x).kind != LC_VAL || self.cren[k as usize] || self.crelay[k as usize],
            );
            self.cclean.push(
                va.reg != NOREG && va.clean && !self.cr.narrow(v) || va.reg == NOREG && (va.home == H_SLOT || va.home == H_ARG),
            );
        }
        resolve_moves(self);
        // The moved values' registers now hold arguments; the parts passed on are in theirs.
        self.forget_caller_saved();
        self.cr.fixed_busy &= ~self.pin;
        self.pin = 0;
        if ctarget != NOREG {
            self.cr.lock |= bit(ctarget);
        }
        // The relayed aggregate parts' constants and addresses (`relay_parts`).
        for q in 0..rvals.len() {
            self.materialize(rvals[q] as u32, (rvals[q] >> 32) as u8);
        }
        for k in 0..np {
            let loc = self.cr.lay.locs[k as usize];
            if self.crelay[k as usize] {
                continue;
            }
            if loc.kind == ab::L_REF_REG && self.by_address(t, k) {
                // An aggregate's address passes as it is: the LIR copies a by-value argument that the callee
                // may write (as `a64gen::ref_arg`).
                self.materialize(b.pool[(t.c + k) as usize], self.cr.lay.parts[loc.p0 as usize].reg);
                continue;
            }
            if loc.kind == ab::L_REF_REG {
                let at = self.ref_copy(b.pool[(t.c + k) as usize], b.pool[(sig + 3 + k) as usize]);
                self.c.lea(self.cr.lay.parts[loc.p0 as usize].reg, x::at(x::RSP, at));
                continue;
            }
            if loc.kind != ab::L_REG {
                continue;
            }
            let v = b.pool[(t.c + k) as usize];
            let pt = b.pool[(sig + 3 + k) as usize];
            let vty = self.cr.vt(v);
            if (pt & AGG) == 0 && loc.n == 2 && !self.cr.lay.parts[loc.p0 as usize + 1].v && self.cr.lay.parts[loc.p0 as usize].v {
                // A variadic float (Microsoft x64): its vector register, then its bits in the integer one. (An
                // aggregate's float and integer halves under System V are two parts too.)
                let pv = self.cr.lay.parts[loc.p0 as usize];
                if !self.cmoved[k as usize] {
                    self.materialize(v, V0 + pv.reg);
                }
                self.c.movd_from_x(8, self.cr.lay.parts[loc.p0 as usize + 1].reg, pv.reg);
                continue;
            }
            if self.cmoved[k as usize] {
                // Moved: only a narrow integer's extension is left.
                let pa = self.cr.lay.parts[loc.p0 as usize];
                if loc.ext == 2 {
                    self.c.ext(type_bits(vty, self.cr.ptr) / 8, 4, true, pa.reg, pa.reg);
                } else if loc.ext != 0 && !self.cclean[k as usize] {
                    self.c.ext(type_bits(vty, self.cr.ptr) / 8, 4, false, pa.reg, pa.reg);
                }
                continue;
            }
            if (pt & AGG) != 0 {
                // A frame address loads its parts through the frame's register.
                let (fr, base, off) = self.frame_addr(v);
                if !fr {
                    self.materialize(v, S1);
                }
                for q in 0..loc.n as u32 {
                    let pa = self.cr.lay.parts[(loc.p0 + q) as usize];
                    self.load_part(pa, base, off + pa.off as i64);
                }
            } else if in_mem(vty) {
                let (base, off) = self.mloc(v);
                for q in 0..loc.n as u32 {
                    let mut pa = self.cr.lay.parts[(loc.p0 + q) as usize];
                    // The template's result register renamed (`rmov`): its argument goes to the new name.
                    if pa.v && pa.reg as u32 == rmov {
                        pa.reg = rres - V0;
                    }
                    self.load_part(pa, base, off + pa.off as i64);
                }
            } else {
                let pa = self.cr.lay.parts[loc.p0 as usize];
                let r = if pa.v && pa.reg as u32 == rmov {
                    rres
                } else {
                    preg(pa)
                };
                if loc.ext != 0 {
                    self.materialize_ext(v, r, loc.ext == 2, type_bits(vty, self.cr.ptr));
                } else {
                    self.materialize(v, r);
                }
            }
        }
        if self.cr.lay.ret.kind == ab::L_SRET && !resmv {
            if (rt & AGG) != 0 {
                self.materialize(b.pool[(t.c + np) as usize], self.arg(0));
            } else {
                // Into the slot the store after the call puts it in (`place::Core::result_into`).
                let (j, s) = self.cr.result_into(i);
                let d = if s != NONE {
                    self.into_store = j;
                    let x = self.cr.vx(i);
                    self.cr.va.index_mut(x as usize).home = H_SLOT;
                    self.cr.va.index_mut(x as usize).off = self.slot_off[s as usize] as i32;
                    self.cr.shared.push(x);
                    self.slot_off[s as usize] as i64
                } else {
                    self.cr.mdef(i)
                };
                self.c.lea(self.arg(0), x::at(x::RSP, d as i32));
            }
        }
        // `sibling` marks the return it replaces: only a call of code (no template) asks.
        let sib = tpl.len() == 0 && (t.op == O_CALL || !self.win) && self.sibling(i, t);
        // The kept callee is still in `ctarget` (the moves wrote none of its register; `forget_caller_saved`
        // only forgot it): a sibling's jump reads it in r11.
        // A caller-saved one, which the epilogue leaves, is the jump's own (`TAIL_REG`).
        let creg = ctarget != NOREG && (ast::pick(self.win, XFIX_WIN, XFIX_SYSV) & bit(ctarget)) == 0;
        if t.op == O_CALLIND && ctarget == NOREG {
            self.materialize(t.a, S1);
        } else if t.op == O_CALLIND && sib && !creg {
            self.c.mov_rr(8, S1, ctarget);
        }
        if (b.pool[sig as usize + 1] & SIG_VARIADIC) != 0 && !self.win {
            // al: an upper bound of the vector registers the arguments take.
            self.c.mov_ri(x::RAX, self.cr.lay.vr_used);
        }
        if tpl.len() != 0 && gfrom.len() != 0 {
            for q in 0..gmat.len() {
                self.materialize(gmat[q].0, gmat[q].1);
            }
            let mut renamed = String::new();
            intrin::grename(&text, gfrom[0..gfrom.len()], gto[0..gto.len()], &mut renamed);
            text = renamed;
        }
        if tpl.len() != 0 {
            // An intrinsic: its instructions in place of the call, over the same registers.
            let mut rels = Vector::<asmr::InlRel>::new();
            let mut e = String::new();
            if !asmr::Asm::inline_x64(&text, self.avx, &mut self.c.b, &mut rels, &mut e) {
                self.cr.err.format_into("intrinsic: {}", e.as_str());
                return false;
            }
            assert(rels.len() == 0, "x64: an intrinsic's instructions name no symbol");
            for k in 0..saved.len() {
                let (cr, off) = saved[k];
                self.save_reg(cr, off, false);
                self.cr.free_slots.push(16u64 << 32 | (off as u32) as u64);
            }
        } else if sib {
            // Through a copy of the epilogue (`finish`): a jump to the callee, or to the address in r11.
            let at = self.c.jmp32();
            let os = if t.op == O_CALL {
                self.osym_of(t.a)
            } else if creg {
                TAIL_REG | ctarget as u32
            } else {
                NONE
            };
            self.tails.push(at as u64 << 32 | os as u64);
            return true;
        } else if t.op == O_CALL {
            let os = self.osym_of(t.a);
            let p = unsafe &*self.pkg;
            if p.no_plt && !self.win && p.syms[b.syms[t.a as usize] as usize].ext {
                // `call *x@GOTPCREL(%rip)`: through the address slot (`-fno-plt`).
                self.call_clear();
                self.c.rm(0, 0xFF, false, 2, x::rip(), false);
                self.reloc_rip(x::R_GOTPCRELX, os, 0);
            } else {
                self.call_clear();
                let at = self.c.call32();
                self.rels.push(CRel { at: at, kind: x::R_PLT32, sym: os, addend: -4 });
            }
        } else {
            self.call_clear();
            self.c.call_r(ast::pick(ctarget == NOREG, S1, ctarget));
        }
        // An intrinsic's instructions call nothing: the frame stays a leaf's.
        self.called = self.called || tpl.len() == 0;
        if rl.kind != ab::L_REG {
            return true;
        }
        if (rt & AGG) != 0 && self.rload[i as usize] != 0 {
            self.relay_result(i);
            return true;
        }
        if (rt & AGG) != 0 {
            self.materialize(b.pool[(t.c + np) as usize], S1);
            for q in 0..rl.n as u32 {
                let pa = self.cr.lay.parts[(rl.p0 + q) as usize];
                self.store_part(pa, S1, pa.off);
            }
            return true;
        }
        if stepped {
            // The result holds the parameter's register from here (`def_over`): the edge's move vanishes.
            self.chain_x = i;
            self.chain_r = rres;
            self.cr.lock |= bit(rres);
            self.cr.set_owner(rres, i);
            let w = self.cr.va.index_mut(i as usize);
            w.reg = rres;
            w.dirty = true;
            w.clean = false;
            return true;
        }
        if chained {
            // The result holds the parameter's register from here, as a temporary (`def_shared`): the
            // edge's move vanishes.
            self.cr.lock |= bit(rres);
            self.cr.set_owner(rres, i);
            let w = self.cr.va.index_mut(i as usize);
            w.reg = rres;
            w.dirty = false;
            w.clean = false;
            return true;
        }
        if self.cr.lay.whole_vreg(rl, t.ty) {
            self.result_in(
                i,
                if rres != NOREG {
                    rres
                } else {
                    self.cr.lay.parts[rl.p0 as usize].reg + V0
                },
            );
            return true;
        }
        if in_mem(t.ty) {
            let d = self.cr.mdef(i);
            for q in 0..rl.n as u32 {
                let pa = self.cr.lay.parts[(rl.p0 + q) as usize];
                self.store_part(pa, x::RSP, d + pa.off as i64);
            }
            return true;
        }
        let pa = self.cr.lay.parts[rl.p0 as usize];
        self.result_in(i, preg(pa));
        return true;
    }

    // A copy of argument `v` of signature type `pt` (an aggregate's address, or a memory value) that a
    // by-reference argument points to: its slot's offset from rsp. Through r11 and the copy's scratch
    // registers.
    fn ref_copy(self: &mut Self, v: Value, pt: u32) i32 {
        let mut sz = type_bytes(self.cr.vt(v), self.cr.ptr);
        let mut base = S1;
        let mut off: i64 = 0;
        if (pt & AGG) != 0 {
            // A frame address in place, any other through r11: once the argument registers hold
            // arguments, no register may be allocated.
            let va = self.cr.va[self.cr.vx(v) as usize];
            sz = self.cr.b().pool[(pt & ~AGG) as usize];
            if va.home == H_SPADDR || va.home == H_FPADDR {
                base = ast::pick(va.home == H_SPADDR, x::RSP, self.fb);
                off = va.off;
            } else if va.home == H_REMAT && va.reg == NOREG && self.cr.b().insts[v as usize].op == O_SLOTADDR {
                base = x::RSP;
                off = self.slot_off[self.cr.b().insts[v as usize].a as usize];
            } else {
                self.materialize(v, S1);
            }
        } else {
            // Its own slot when the call is its last use (`place::Core::lends_home`).
            let x = self.cr.vx(v);
            if self.cr.lends_home(x, v, self.cur, &self.slot_off) {
                return self.cr.va[x as usize].off;
            }
            let (b0, o0) = self.mloc(v);
            base = b0;
            off = o0;
        }
        let at = self.cr.slot_alloc(sz, 16);
        self.copy_mem(x::RSP, at, base, off, sz);
        return at as i32;
    }

    // Whether argument `k` of a call of signature `sig` passes as an aggregate's address as it is: one
    // larger than the backend copies (`Package.arg_copy`), which the LIR copies when the callee may write
    // it, and Microsoft x64 passes by reference. C's 128-bit integer passes as a copy aligned to 16 bytes,
    // which C reads with `movaps` (`ref_copy`).
    const fn by_address(self: &Self, t: Inst, k: u32) bool {
        let b = self.cr.b();
        let pt = b.pool[(t.b + 3 + k) as usize];
        let kd = self.cr.lay.locs[k as usize].kind;
        let l = (pt & ~AGG) as usize;
        if (pt & AGG) == 0 || kd != ab::L_REF_REG && kd != ab::L_REF_STACK || b.pool[l] <= unsafe (*self.pkg).arg_copy {
            return false;
        }
        // A 128-bit integer from a slot that `frame_layout` aligns (`a16`); another's copy is `ref_copy`'s.
        let v = b.pool[(t.c + k) as usize];
        return !ab::int128(b, l) || (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_SLOTADDR && self.a16[b.insts[v as usize].a as usize];
    }

    // A call of C function `name` with the integer or pointer values `vs` in the argument registers and
    // no result.
    fn rt_call(self: &mut Self, name: str, vs: []Value) {
        self.rt_args(vs);
        self.call_sym(name);
    }

    // The arguments `vs` of a call of a C routine in its argument registers (`rt_call`): the operands in
    // registers stay there for the parallel move, as a call's arguments do; one that lives on is in its
    // home too.
    fn rt_args(self: &mut Self, vs: []Value) {
        let mut keep = Vector::<u32>::with_capacity(vs.len());
        let mut rs = Vector::<u8>::with_capacity(vs.len());
        for k in 0..vs.len() {
            let x = self.cr.vx(vs[k]);
            if self.cr.va[x as usize].reg != NOREG {
                keep.push(x);
            }
            rs.push(self.arg(k as u32));
        }
        self.clob = ~0u64;
        self.spill_around_call(&keep, true);
        self.args_to(vs, rs[0..rs.len()]);
        // A narrow integer (a 32-bit size, a fill byte) extends to the register's width, as C reads it.
        for k in 0..vs.len() {
            let n = type_bytes(self.cr.vt(vs[k]), self.cr.ptr);
            if n < 8 {
                self.c.ext(n, 8, false, rs[k], rs[k]);
            }
        }
        self.forget_caller_saved();
    }

    // Values `vs` into registers `rs`: the ones in a register or a home as one parallel move (a scratch
    // home is an argument register another value may go to), then the others.
    fn args_to(self: &mut Self, vs: []Value, rs: []u8) {
        self.mv.truncate(0);
        for k in 0..vs.len() {
            let src = self.loc_of(self.cr.vx(vs[k]));
            if src.kind != LC_VAL {
                self.mv.push(
                    Mv {
                        src: src,
                        dst: Lc { kind: LC_REG, reg: rs[k], off: 0, val: NONE },
                        v: rs[k] >= V0,
                        bytes: type_bytes(self.cr.vt(vs[k]), self.cr.ptr),
                        done: false,
                    },
                );
            }
        }
        resolve_moves(self);
        for k in 0..vs.len() {
            if self.loc_of(self.cr.vx(vs[k])).kind == LC_VAL {
                self.materialize(vs[k], rs[k]);
            }
        }
    }

    // A call of compiler-rt routine `name` for instruction `i`: the i128 or float values `xa` and `ya`
    // (VNONE: none) in the integer argument registers or xmm0; an i128 result from rax and rdx into its
    // slot, a float one from xmm0.
    fn rt_call128(self: &mut Self, i: u32, name: str, xa: Value, ya: Value) bool {
        self.spill_for_call();
        if self.win {
            return self.rt_call128_win(i, name, xa, ya);
        }
        // The registers first (`args_to`), then the i128 halves from memory: a scalar's home may be an
        // argument register a half goes to.
        let mut gr: usize = 0;
        let mut vs = Vector::<Value>::with_capacity(2);
        let mut rs = Vector::<u8>::with_capacity(2);
        for k in 0..2 {
            let v = ast::pick(k == 0, xa, ya);
            if v == VNONE {
                continue;
            }
            let ty = self.cr.vt(v);
            if ty == T_I128 {
                gr += 2;
            } else {
                vs.push(v);
                rs.push(
                    if is_v(ty) {
                        V0
                    } else {
                        cc::gp_arg(gr as u32)
                    },
                );
                gr += (!is_v(ty)) as usize;
            }
        }
        self.args_to(vs[0..vs.len()], rs[0..rs.len()]);
        gr = 0;
        for k in 0..2 {
            let v = ast::pick(k == 0, xa, ya);
            if v == VNONE {
                continue;
            }
            let ty = self.cr.vt(v);
            if ty == T_I128 {
                let (base, off) = self.mloc(v);
                self.c.load(8, false, cc::gp_arg(gr as u32), x::at(base, off as i32));
                self.c.load(8, false, cc::gp_arg(gr as u32 + 1), x::at(base, off as i32 + 8));
                gr += 2;
            } else if !is_v(ty) {
                gr += 1;
            }
        }
        self.call_sym(name);
        let ty = self.cr.b().insts[i as usize].ty;
        if ty == T_I128 {
            let d = self.cr.mdef(i) as i32;
            self.c.store(8, x::RAX, x::at(x::RSP, d));
            self.c.store(8, x::RDX, x::at(x::RSP, d + 8));
        } else {
            self.result_in(i, ast::pick(is_v(ty), V0, x::RAX));
        }
        return true;
    }

    // `rt_call128` under Microsoft x64: an i128 passes as a pointer to a copy; a float takes the vector
    // register of its position, any other value the integer one. An i128 result comes back through a
    // pointer in the first position, from the runtime's `__sc_<name>` (`std::rt::builtins`): compiler-rt's
    // own returns it in xmm0, which no Super-C function can.
    fn rt_call128_win(self: &mut Self, i: u32, name: str, xa: Value, ya: Value) bool {
        let wide = self.cr.b().insts[i as usize].ty == T_I128;
        let mut k: u32 = ast::pick(wide, 1, 0);
        for q in 0..2 {
            let v = ast::pick(q == 0, xa, ya);
            if v == VNONE {
                continue;
            }
            let ty = self.cr.vt(v);
            if ty == T_I128 {
                let (base, off) = self.mloc(v);
                let at = self.cr.slot_alloc(16, 16);
                self.copy_mem(x::RSP, at, base, off, 16);
                self.c.lea(w64::gp_arg(k), x::at(x::RSP, at as i32));
            } else if is_v(ty) {
                self.materialize(v, V0 + k as u8);
            } else {
                self.materialize(v, w64::gp_arg(k));
            }
            k += 1;
        }
        let ty = self.cr.b().insts[i as usize].ty;
        if wide {
            let d = self.cr.mdef(i) as i32;
            self.c.lea(w64::gp_arg(0), x::at(x::RSP, d));
            self.call_sym(format("__sc_{}", name.slice(2, name.len())).as_str());
        } else {
            self.call_sym(name);
            self.result_in(i, ast::pick(is_v(ty), V0, x::RAX));
        }
        return true;
    }

    // The condition of a branch on boolean `v` (index `cx`): the flags an instruction left for it, else
    // its low byte tested.
    fn cond_test(self: &mut Self, cx: u32, v: Value) u32 {
        let fc = self.folded_cmp(v);
        if fc != NONE {
            return fc;
        }
        if self.pend.inst == cx && self.pend.inst != NONE {
            return self.pend.cc;
        }
        let r = self.reg(v);
        self.c.test_rr(1, r, r);
        self.keep_flags = true;
        return x::CC_NE;
    }

    // A conditional jump on condition `cc` to block `k`.
    fn cbranch(self: &mut Self, cc: u32, k: u32) {
        self.cr.join_note(k);
        self.adjoin();
        let at = self.c.jcc32(cc);
        self.fix.push(at as u64 << 32 | k as u64);
    }

    // Before a conditional jump: the comparison that set the flags moves past the instructions the current
    // instruction emitted after it (a block's edge moves, the stores of values that live on) when those are
    // moves, loads and stores (`x_inst`) that write none of its registers, store nothing when it reads memory,
    // and carry no relocation, jump or operand the frame's size adjusts, so that the comparison and the jump
    // are adjacent (cores fuse the two).
    const fn adjoin(self: &mut Self) {
        let n = self.c.len();
        let nj = self.c.jumps.len();
        if n - self.ist > ADJOIN_BYTES || nj != 0 && self.c.jumps[nj - 1] >= self.ist {
            return;
        }
        let mut p = self.ist;
        let mut s0 = NONE;
        let mut sx = XIns { len: 0, kind: XI_OTHER, wr: 0, rd: 0, load: false, store: false, rip: false };
        let mut wr: u64 = 0;
        let mut store = false;
        let mut rip = false;
        // The stores' bytes at rsp: lowest, past the highest; whether one is elsewhere.
        let mut lo: i64 = i64::MAX;
        let mut hi: i64 = i64::MIN;
        let mut other = false;
        // Each step passes one instruction of at least one byte: at most ADJOIN_BYTES steps.
        while p < n {
            let x = x_inst(&self.c.b, p, n);
            if x.len == 0 {
                return;
            }
            if x.kind != XI_MOVE {
                s0 = p;
                sx = x;
                wr = 0;
                store = false;
                rip = x.rip;
                lo = i64::MAX;
                hi = i64::MIN;
                other = false;
            } else {
                wr |= x.wr;
                store = store || x.store;
                rip = rip || x.rip;
                if x.store && x.sp {
                    lo = lo.min(x.disp);
                    hi = hi.max(x.disp as i64 + x.size as i64);
                } else {
                    other = other || x.store;
                }
            }
            p += x.len;
        }
        let nr = self.rels.len();
        let ni = self.c.in_at.len();
        if s0 == NONE || sx.kind != XI_CMP || rip || s0 + sx.len == n || (sx.rd & wr) != 0 {
            return;
        }
        // A comparison that reads memory passes stores at rsp of other bytes: those it reads at rsp, or, when it
        // reads through another register, the spill homes, whose address nothing takes.
        if sx.load && store && (other || sx.sp && sx.disp as i64 < hi && lo < sx.disp as i64 + sx.size as i64 || !sx.sp && lo < self.cr.spill_base as i64) {
            return;
        }
        if nr != 0 && self.rels[nr - 1].at >= s0 || ni != 0 && self.c.in_at[ni - 1] >= s0 {
            return;
        }
        let s1 = s0 + sx.len;
        let mut w: [u8; 16] = [0; 16];
        for q in 0..sx.len {
            w[q as usize] = self.c.b[(s0 + q) as usize];
        }
        for q in s1..n {
            self.c.b[(q - sx.len) as usize] = self.c.b[q as usize];
        }
        for q in 0..sx.len {
            self.c.b[(n - sx.len + q) as usize] = w[q as usize];
        }
        // The first use of the stack stays within the moved bytes, where only its order to the framed code
        // counts (`rare_at`).
        if self.c.stack_at != 0xFFFFFFFF && self.c.stack_at > s0 {
            self.c.stack_at = s0;
        }
        if self.cmp_at == s0 {
            self.cmp_at = n - sx.len;
        }
        // The moved bytes end with the comparison: no register move ends there.
        self.mv_end = NONE;
        if self.btest_end == s1 {
            self.btest_end = n;
        }
        if self.held_end == s1 {
            self.held_end = n;
        }
    }

    // Whether block `k` follows the current one.
    const fn next_is(self: &Self, k: u32) bool {
        let q = self.cr.pos as usize + 1;
        return q < self.cr.lv.order.len() && self.cr.lv.order[q] == k && !self.crosses(k);
    }

    // Jump to block `k` (nothing when it follows, unless `force`).
    fn goto(self: &mut Self, k: u32, force: bool) {
        self.cr.join_note(k);
        let q = self.cr.pos as usize + 1;
        if !force && q < self.cr.lv.order.len() && self.cr.lv.order[q] == k && !self.crosses(k) {
            return;
        }
        let at = self.c.jmp32();
        self.fix.push(at as u64 << 32 | k as u64);
    }

    // S0 = switch value `r` (`sz` bytes) minus `min`, wrapped at its width (when the `span` entries from `min`
    // pass it) and zero-extended.
    fn switch_index(self: &mut Self, r: u8, sz: u32, min: u64, span: u32) {
        if sz == 8 {
            self.c.mov_rr(8, S0, r);
            let s = min as i64;
            if s >= -2147483648 && s <= 2147483647 {
                if s != 0 {
                    self.c.alu_ri(x::SUB, 8, S0, s as i32);
                }
            } else {
                self.c.mov_ri(S1, min);
                self.c.alu_rr(x::SUB, 8, S0, S1);
            }
            return;
        }
        self.c.ext(sz, 4, false, S0, r);
        if min != 0 {
            self.c.alu_ri(x::SUB, 4, S0, (min as u32) as i32);
            if sz < 4 && min + span as u64 > 1u64 << 8 * sz as u64 {
                self.c.alu_ri(x::AND, 4, S0, ((1u32 << 8 * sz) - 1) as i32);
            }
        }
    }

    // A branch on condition `cc` to the default edge `d` of a switch: to its block, or to its moves past
    // the switch (`stubs`, the displacements to land) when it has some.
    fn to_default(self: &mut Self, cc: u32, d: u32, stubs: &mut Vector<u32>) {
        if self.cr.moves_needed(d) {
            stubs.push(self.c.jcc32(cc));
        } else {
            self.cbranch(cc, self.cr.b().edge_target(d));
        }
    }

    // A switch whose cases all pass constants to one block (`sws::switch_lookup`): the bound and hole tests
    // to the default, then each parameter from its column of a read-only table (memory homes first: a
    // narrow one goes through S0, which the value then gives again). Whether it did.
    fn lookup(self: &mut Self, t: Inst, r: u8, sz: u32) bool {
        let b = self.cr.b();
        let mut lk = sws::Lookup::new();
        // Its cases' edges move through the table alone: none may enter a segment.
        if !sws::switch_lookup(b, t, 8 * sz, self.cr.ptr, false, &mut lk) || self.cr.seg_enters(b.switch_edge(t, 0)) {
            return false;
        }
        let d = b.switch_edge(t, t.aux);
        let to = b.edge_target(b.switch_edge(t, 0));
        self.switch_index(r, sz, lk.min, lk.span);
        let mut stubs = Vector::<u32>::new();
        self.c.alu_ri(x::CMP, ast::pick(sz == 8, 8u32, 4), S0, (lk.span - 1) as i32);
        self.to_default(x::CC_A, d, &mut stubs);
        if lk.holes != 0 {
            // bt S1, S0 (0F A3): a hole's bit sets the carry.
            self.c.mov_ri(S1, lk.holes);
            self.c.rr(0, 0x0FA3, true, S0, S1, false);
            self.to_default(x::CC_B, d, &mut stubs);
        }
        let k = self.table_sym(&lk);
        self.c.lea(S1, x::rip());
        self.reloc_rip(x::R_PC32, k, 0);
        let tb = b.blocks[to as usize];
        let ni = b.insts.len() as u32;
        for pass in 0..2u32 {
            for q in 0..tb.param_len as u32 {
                let px = ni + tb.param_start + q;
                self.param_home(px);
                let ty = self.cr.xty(px);
                let e = type_bytes(ty, self.cr.ptr);
                let m = x::ix(S1, S0, e.trailing_zeros() as u8, lk.off[q as usize] as i32);
                let pva = self.cr.pva(px);
                if pva.home == H_FIXED {
                    if pass == 1 {
                        self.ld(ty, pva.reg, m);
                    }
                } else if pass == 0 {
                    let dst = x::at(x::RSP, pva.off);
                    if e >= 4 {
                        self.ld(ty, self.vs0, m);
                        self.st(ty, self.vs0, dst);
                    } else {
                        self.ld(ty, S0, m);
                        self.st(ty, S0, dst);
                        self.switch_index(r, sz, lk.min, lk.span);
                        self.c.lea(S1, x::rip());
                        self.reloc_rip(x::R_PC32, k, 0);
                    }
                }
            }
        }
        self.goto(to, stubs.len() != 0);
        if stubs.len() != 0 {
            for q in 0..stubs.len() {
                self.c.land(stubs[q], self.c.len());
            }
            self.edge_jump(d, false);
        }
        return true;
    }

    // A dense switch (`sws::switch_span`) of at least TABLE_MIN cases that go elsewhere than the default: the
    // bound test to the default, then a jump through a read-only table of 32-bit offsets from the table, one
    // per entry (clang's): to its case's block, or its moves past the dispatch; an entry no case takes to the
    // default's. `finish` writes the entries as relocations (`jt`). Whether it did.
    fn jump_table(self: &mut Self, t: Inst, r: u8, sz: u32) bool {
        let b = self.cr.b();
        let n = t.aux as u32;
        let d = b.switch_edge(t, n);
        let mut own: u32 = 0;
        for k in 0..n {
            let e = b.switch_edge(t, k);
            if b.edge_nargs(e) != 0 || b.edge_target(e) != b.edge_target(d) || b.edge_nargs(d) != 0 {
                own += 1;
            }
        }
        let mut min: u64 = 0;
        let mut span: u32 = 0;
        if own < sws::TABLE_MIN || !sws::switch_span(b, t, 8 * sz, &mut min, &mut span) {
            return false;
        }
        // A table that holds every value the switched one takes needs no bound test.
        let cover = sws::covering_span(b, t, 8 * sz, 8, min, span);
        if cover != 0 {
            span = cover;
        }
        let m = if sz == 8 {
            ~0u64
        } else {
            (1u64 << 8 * sz as u64) - 1
        };
        // The edge of each entry.
        let mut es = Vector::<u32>::with_capacity(span as usize);
        for _ in 0..span {
            es.push(d);
        }
        for k in 0..n {
            es[(b.words[(t.b + k) as usize].wrapping_sub(min) & m) as usize] = b.switch_edge(t, k);
        }
        self.switch_index(r, sz, min, span);
        // Per edge with moves (the default first), the jumps to land at them.
        let mut ds = Vector::<u32>::new();
        if cover == 0 {
            self.c.alu_ri(x::CMP, ast::pick(sz == 8, 8u32, 4), S0, (span - 1) as i32);
            self.to_default(x::CC_A, d, &mut ds);
        }
        // lea r11, [rip + table]; movsxd r10, [r11 + 4*r10]; add r10, r11; jmp r10
        let mut zs = Vector::<u8>::new();
        zs.resize_default(4 * span as usize);
        let tk = self.rodata_sym(&zs, 2);
        let tat = self.cr.obj().syms[tk as usize].off as u32;
        self.c.lea(S1, x::rip());
        self.reloc_rip(x::R_PC32, tk, 0);
        let from = self.c.len();
        self.c.rm(0, 0x63, true, S0, x::ix(S1, S0, 2, 0), false);
        self.c.alu_rr(x::ADD, 8, S0, S1);
        self.c.byte(0x41);
        self.c.byte(0xFF);
        self.c.byte(0xE2);
        // Per edge with moves (the default first), the entries that go to them.
        let mut cs = Vector::<u64>::new();
        let mut dx = Vector::<u32>::new();
        for x in 0..span {
            let e = es[x as usize];
            if !self.cr.moves_needed(e) {
                self.jt.push((tat + 4 * x, tat, from, b.edge_target(e)));
            } else if e == d {
                dx.push(x);
            } else {
                cs.push(x as u64 << 32 | e as u64);
            }
        }
        let total = cs.len() + ast::pick(ds.len() + dx.len() != 0, 1usize, 0);
        let mut done: usize = 0;
        if ds.len() + dx.len() != 0 {
            for q in 0..ds.len() {
                self.c.land(ds[q], self.c.len());
            }
            for q in 0..dx.len() {
                self.jt.push((tat + 4 * dx[q], tat, from, JT_CODE | self.c.len()));
            }
            done += 1;
            self.edge_jump(d, done < total);
        }
        for q in 0..cs.len() {
            let x = (cs[q] >> 32) as u32;
            self.jt.push((tat + 4 * x, tat, from, JT_CODE | self.c.len()));
            let e = cs[q] as u32;
            done += 1;
            self.edge_jump(e, done < total);
        }
        return true;
    }

    // A local read-only symbol of the object holding table `lk`'s bytes.
    fn table_sym(self: &mut Self, lk: &sws::Lookup) u32 {
        return self.rodata_sym(lk.bytes[0..lk.bytes.len()], lk.align_log2);
    }

    // A local read-only symbol of the object holding `bytes`, aligned to `1 << align_log2`.
    fn rodata_sym(self: &mut Self, bytes: []u8, align_log2: u8) u32 {
        let o = self.cr.obj();
        let nm = format("__sc_tab.{}", o.syms.len());
        let k = o.sym(&nm);
        let n = bytes.len() as u64;
        let at = o.define(k, ob::S_RODATA, align_log2, n, 0);
        o.put(ob::S_RODATA, bytes);
        o.pad_to(ob::S_RODATA, at + n);
        return k;
    }

    // The read-only symbol holding words `ws` (little-endian), aligned to their size up to 64 bytes: one per
    // contents in a body (`kcon`), as clang's constant pool.
    fn const_sym(self: &mut Self, ws: []u64) u32 {
        for q in 0..self.kcon.len() {
            let (at, n, ks) = self.kcon[q];
            if n as usize == ws.len() && self.kwords[at as usize..(at + n) as usize] == ws {
                return ks;
            }
        }
        let mut bs = Vector::<u8>::with_capacity(8 * ws.len());
        for q in 0..ws.len() {
            for k in 0..8u64 {
                bs.push((ws[q] >> 8 * k) as u8);
            }
        }
        let k = self.rodata_sym(&bs, (8 * ws.len() as u32).min(64).trailing_zeros() as u8);
        self.kcon.push((self.kwords.len() as u32, ws.len() as u32, k));
        self.kwords.extend_from_slice(ws);
        return k;
    }

    // Whether edge `e`'s moves may run before the branch whose other edge is `o`: every parameter of `e`'s
    // target (a loop header, its back edge) ends its range in this block and no argument of `o` is in a
    // register they write, so the other path reads none of the homes they write. The moves keep the flags
    // (`keep_flags`). One branch then takes the edge.
    const fn early_moves(self: &Self, e: u32, o: u32) bool {
        // An edge into a segment loads its value on that edge alone.
        if self.cr.seg_enters(e) {
            return false;
        }
        let b = self.cr.b();
        let tb = b.blocks[b.edge_target(e) as usize];
        let ni = b.insts.len() as u32;
        for q in 0..tb.param_len as u32 {
            let px = ni + tb.param_start + q;
            if self.cr.lv.end[px as usize] > self.cr.pos {
                return false;
            }
            // A segment that ended gave its register up: another value that lives on may hold it.
            let pva = self.cr.pva(px);
            if self.cr.lv.seg_val(px) && pva.home == H_FIXED && (self.cr.held & bit(pva.reg)) != 0 {
                let y = self.cr.owner[pva.reg as usize];
                if y != px && self.cr.live_on(y) {
                    return false;
                }
            }
        }
        // No argument of `o` is in a register home the moves write.
        for q in 0..b.edge_nargs(e) {
            let px = ni + tb.param_start + q;
            let ax = self.cr.vx(b.edge_arg(e, q));
            let pva = self.cr.pva(px);
            if ax == px && !self.cr.seg_moved(px) || pva.home != H_FIXED || self.cr.va[ax as usize].reg == pva.reg {
                continue;
            }
            for j in 0..b.edge_nargs(o) {
                let l = self.loc_of(self.cr.vx(b.edge_arg(o, j)));
                if l.kind == LC_REG && l.reg == pva.reg {
                    return false;
                }
            }
        }
        return true;
    }

    // Whether edge `e`'s moves may run before the branch whose other edge is `o`: `early_moves`, or each
    // writes a register home that no argument of `o` is in and that holds its parameter of a later block
    // (`edge_homes`), a value that dies in this block, or a copy (its home elsewhere) that `o`'s target
    // does not keep.
    const fn early_ok(self: &Self, e: u32, o: u32) bool {
        return self.early_moves(e, o) || self.moves_free(e, o, false);
    }

    // Whether the register homes edge `e`'s moves write hold no value the path of edge `o` reads: each holds
    // `e`'s parameter of a later block (`edge_homes`), a value that dies in this block, or a copy (its home
    // elsewhere) that `o`'s target does not keep; and, unless `o`'s moves are among `e`'s (`within`: those
    // moves then serve `o` too), no argument of `o` is in one.
    const fn moves_free(self: &Self, e: u32, o: u32, within: bool) bool {
        if self.cr.seg_enters(e) {
            return false;
        }
        let b = self.cr.b();
        let sp = self.cr.lv.pos[b.edge_target(o) as usize];
        let kept = sp == self.cr.pos + 1 && self.continues(sp);
        // A later target's parameters are not live yet: their homes are only reserved (`edge_homes`).
        let fwd = self.cr.lv.pos[b.edge_target(e) as usize] > self.cr.pos;
        let tb = b.blocks[b.edge_target(e) as usize];
        let ni = b.insts.len() as u32;
        for q in 0..b.edge_nargs(e) {
            let px = ni + tb.param_start + q;
            let ax = self.cr.vx(b.edge_arg(e, q));
            let pva = self.cr.pva(px);
            if ax == px && !self.cr.seg_moved(px) || ax != px && pva.home == H_FIXED && self.cr.va[ax as usize].reg == pva.reg {
                continue;
            }
            if pva.home != H_FIXED {
                return false;
            }
            let r = pva.reg;
            if (self.cr.held & bit(r)) != 0 {
                let y = self.cr.owner[r as usize];
                if !(fwd && y == px) && self.cr.lv.end[y as usize] > self.cr.pos && (kept || self.cr.va[y as usize].home == H_FIXED) {
                    return false;
                }
            }
            for j in 0..b.edge_nargs(o) {
                let l = self.loc_of(self.cr.vx(b.edge_arg(o, j)));
                if !within && l.kind == LC_REG && l.reg == r {
                    return false;
                }
            }
        }
        return true;
    }

    // Whether edges `e` and `o` need the same moves: each argument either passes into a register home
    // the other edge fills with the same value (a loop's parameter and the one after the loop that shares
    // its register, `lv::Live::share`); and each such register holds no other value that lives on. The
    // moves then run once, before the branch.
    const fn same_moves(self: &Self, e: u32, o: u32) bool {
        return self.cr.moves_within(e, o) && self.cr.moves_within(o, e);
    }

    // Whether register aggregate argument `v` (layout `loc`), at an address in a register that no value read
    // after the call's parallel move is (`late`), loads its parts in that move: each of 1, 2, 4 or 8 bytes
    // (a vector one of 4, 8 or 16). The register stays live until the move reads it.
    const fn parts_moved(self: &Self, v: Value, loc: ab::ALoc, late: &Vector<u32>) bool {
        let x = self.cr.vx(v);
        if loc.kind != ab::L_REG || self.cr.va[x as usize].reg == NOREG || self.cr.va[x as usize].reg >= V0 || self.frame_addr(
            v,
        ).0 {
            return false;
        }
        for q in 0..late.len() {
            if late[q] == x {
                return false;
            }
        }
        for q in 0..loc.n as u32 {
            let n = self.cr.lay.parts[(loc.p0 + q) as usize].size as u32;
            let ok = if self.cr.lay.parts[(loc.p0 + q) as usize].v {
                n == 4 || n == 8 || n == 16
            } else {
                n == 1 || n == 2 || n == 4 || n == 8
            };
            if !ok {
                return false;
            }
        }
        return true;
    }

    // Edge `e`'s moves before a branch: the flags stay.
    fn flag_moves(self: &mut Self, e: u32) {
        let kf = self.keep_flags;
        self.keep_flags = true;
        self.edge_moves(e);
        self.keep_flags = kf;
    }

    // Whether branch `t`'s conditions read `v`: the branch's uses hold it more times than its edges pass it
    // (an argument that is a view, as its read reads it: `lv::Live::arg`).
    const fn cond_reads(self: &Self, v: Value, t: Inst) bool {
        let b = self.cr.b();
        let mut n: u32 = 0;
        for k in 0..self.cr.uses.len() {
            n += (self.cr.uses[k] == v) as u32;
        }
        for e in [t.b, t.c] {
            for q in 0..b.edge_nargs(e) {
                n -= (self.cr.lv.arg(b, e, q) == v && n > 0) as u32;
            }
        }
        return n > 0;
    }

    // Branch `t` on an `and` or `or` of two comparisons (`lv::FOLD_BRCONJ`): the first compared, then a jump
    // to the edge it settles (the false one of an `and`, the true one of an `or`), then the second and
    // `branch2`. When that edge moves values or is late: both conditions set in bytes and combined, then
    // `branch2` on the result.
    fn branch_conj(self: &mut Self, t: Inst) {
        let b = self.cr.b();
        let c = b.insts[t.a as usize];
        let (c1, c2) = (b.insts[c.a as usize], b.insts[c.b as usize]);
        let and = c.op == O_AND;
        let e = ast::pick(and, t.c, t.b);
        // The second comparison's operands stay in their registers while the first one compares: their
        // uses are counted at the branch already, so nothing else keeps them. Not the edges' arguments
        // (a value the uses hold no more times than the edges pass it), which the first comparison may
        // evict as a plain branch's does: the eviction stores what the branch reads.
        for k in 0..self.cr.uses.len() {
            let v = self.cr.uses[k];
            let r = self.cr.va[self.cr.vx(v) as usize].reg;
            if r != NOREG && self.cond_reads(v, t) {
                self.cr.lock |= bit(r);
            }
        }
        let cc1 = self.compare(c1, NONE);
        self.keep_flags = true;
        // After the first comparison, which may have taken a register an argument of `e` was in. Not into
        // the next block when it continues this one: it takes the registers as the second comparison
        // leaves them.
        let sp = self.cr.lv.pos[b.edge_target(e) as usize];
        let early = self.cr.lv.late_index(self.cr.lv.order[self.cr.pos as usize], e) == NONE && !self.cr.moves_needed(e) && !(sp == self.cr.pos + 1 && self.continues(
            sp,
        ));
        if early {
            self.spill_live_out();
            self.cbranch(
                if and {
                    x::invert(cc1)
                } else {
                    cc1
                },
                b.edge_target(e),
            );
            let cc2 = self.compare(c2, NONE);
            self.keep_flags = true;
            self.branch2(cc2, t.b, t.c);
            return;
        }
        self.c.setcc(cc1, S0);
        let cc2 = self.compare(c2, NONE);
        self.c.setcc(cc2, S1);
        self.c.alu_rr(ast::pick(and, x::AND, x::OR), 1, S0, S1);
        self.keep_flags = true;
        self.spill_live_out();
        self.branch2(x::CC_NE, t.b, t.c);
    }

    // A two-way branch: condition `cc` takes edge `et`, else `ef`; each edge's moves on its own path, or
    // before the branch (`early_moves`).
    fn branch2(self: &mut Self, cc: u32, et: u32, ef: u32) {
        let b = self.cr.b();
        // A late edge goes to its stub past the blocks, which moves (`lv::Live::late`); an edge whose moves
        // need the frame, to those moves (`entry_code`).
        let st = self.stub_of(et);
        let sf = self.stub_of(ef);
        let mt = st == NONE && self.cr.moves_needed(et);
        let mf = sf == NONE && self.cr.moves_needed(ef);
        let tt = ast::pick(st != NONE, st, b.edge_target(et));
        let tf = ast::pick(sf != NONE, sf, b.edge_target(ef));
        let q = self.cr.pos as usize + 1;
        let next = if q < self.cr.lv.order.len() && !self.crosses(self.cr.lv.order[q]) {
            self.cr.lv.order[q]
        } else {
            NONE
        };
        if !mt && !mf {
            if tt == next {
                self.cr.join_note(tt);
                self.cbranch(x::invert(cc), tf);
            } else if tf != next && self.cr.colder(et, ef) {
                self.cbranch(x::invert(cc), tf);
                self.goto(tt, false);
            } else {
                self.cbranch(cc, tt);
                self.goto(tf, false);
            }
        } else if mt && mf && self.same_moves(et, ef) {
            self.flag_moves(et);
            if tt == next {
                self.cr.join_note(tt);
                self.cbranch(x::invert(cc), tf);
            } else if tf != next && self.cr.colder(et, ef) {
                self.cbranch(x::invert(cc), tf);
                self.goto(tt, false);
            } else {
                self.cbranch(cc, tt);
                self.goto(tf, false);
            }
        } else if mt && mf && (self.cr.moves_within(et, ef) && self.moves_free(ef, et, true) || self.cr.moves_within(
            ef,
            et,
        ) && self.moves_free(et, ef, true)) {
            // One edge's moves are among the other's: those before the branch serve both (a loop's exit that
            // takes a value its back edge also passes on).
            self.flag_moves(ast::pick(self.cr.moves_within(et, ef), ef, et));
            if tt == next {
                self.cr.join_note(tt);
                self.cbranch(x::invert(cc), tf);
            } else if tf != next && self.cr.colder(et, ef) {
                self.cbranch(x::invert(cc), tf);
                self.goto(tt, false);
            } else {
                self.cbranch(cc, tt);
                self.goto(tf, false);
            }
        } else if mt && !mf && !self.cr.colder(et, ef) && (tt != next && self.early_ok(et, ef) || self.early_moves(
            et,
            ef,
        )) {
            // Into the block that follows, the other edge alone branches.
            self.flag_moves(et);
            if tt == next {
                self.cr.join_note(tt);
                self.cbranch(x::invert(cc), tf);
            } else {
                self.cbranch(cc, tt);
                self.goto(tf, false);
            }
        } else if !mt && mf && !self.cr.colder(ef, et) && (tf != next && self.early_ok(ef, et) || self.early_moves(
            ef,
            et,
        )) {
            self.flag_moves(ef);
            if tf == next {
                self.cr.join_note(tf);
                self.cbranch(cc, tt);
            } else {
                self.cbranch(x::invert(cc), tf);
                self.goto(tt, false);
            }
        } else if mt && mf && tt != next && !self.cr.colder(et, ef) && self.early_ok(et, ef) {
            // The edge to the block that does not follow first: the other's moves fall through.
            self.flag_moves(et);
            self.branch_over(cc, tt, ef);
        } else if mt && mf && tf != next && !self.cr.colder(ef, et) && self.early_ok(ef, et) {
            self.flag_moves(ef);
            self.branch_over(x::invert(cc), tf, et);
        } else if mt && !mf {
            self.branch_over(x::invert(cc), tf, et);
        } else if !mt && mf {
            self.branch_over(cc, tt, ef);
        } else {
            self.adjoin();
            let at = self.c.jcc32(cc);
            // The jump read the condition: the moves may zero by `xor`. A jump that comes back below reads
            // flags no move changed, for those moves left no code.
            self.keep_flags = false;
            self.edge_moves(ef);
            // No move of `ef` left code (its arguments were in place): its jump alone, inverted.
            if self.c.len() == at + 4 {
                let _ = self.c.jumps.pop();
                self.cut(at as usize - 2);
                self.cbranch(x::invert(cc), tf);
            } else {
                self.goto(tf, true);
                self.c.land(at, self.c.len());
            }
            self.edge_moves(et);
            self.goto(tt, false);
        }
    }

    // A branch on `cc` to block `k`, then the moves of edge `e` and a jump to its target. When the moves
    // leave no code (their arguments were in place), the branch inverted to that target alone.
    fn branch_over(self: &mut Self, cc: u32, k: u32, e: u32) {
        self.cr.join_note(k);
        self.adjoin();
        let at = self.c.jcc32(cc);
        // The jump read the condition (`keep_flags`), as the one that comes back below would.
        self.keep_flags = false;
        self.edge_moves(e);
        let te = self.cr.b().edge_target(e);
        if self.c.len() == at + 4 {
            let _ = self.c.jumps.pop();
            self.cut(at as usize - 2);
            self.cbranch(x::invert(cc), te);
            self.goto(k, false);
        } else {
            self.fix.push(at as u64 << 32 | k as u64);
            self.goto(te, false);
        }
    }

    fn terminator(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        let b = self.cr.b();
        self.edge_homes(t);
        if op == O_JMP {
            self.spill_live_out();
            let st = self.stub_of(t.a);
            if st != NONE {
                // Its moves wait in its stub past the blocks (`lv::Live::late`), or for the frame.
                self.goto(st, true);
                return true;
            }
            self.edge_moves(t.a);
            self.goto(b.edge_target(t.a), false);
            return true;
        }
        if op == O_BR && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && (b.insts[t.a as usize].op == O_AND || b.insts[t.a as usize].op == O_OR) {
            self.branch_conj(t);
            return true;
        }
        if op == O_BR {
            let cx = self.cr.vx(t.a);
            let cc = self.cond_test(cx, t.a);
            self.spill_live_out();
            self.branch2(cc, t.b, t.c);
            return true;
        }
        if op == O_SWITCH {
            let ty = self.cr.vt(t.a);
            let bits = type_bits(ty, self.cr.ptr);
            let sz = bits / 8;
            let r = self.reg(t.a);
            self.spill_live_out();
            if self.lookup(t, r, sz) || self.jump_table(t, r, sz) {
                return true;
            }
            let n = t.aux as u32;
            let mut stubs = Vector::<u64>::new();
            // A case that goes where the default goes, neither passing arguments, needs no test.
            let d = b.switch_edge(t, n);
            let mut last = NONE;
            for k in 0..n {
                let e = b.switch_edge(t, k);
                if b.edge_nargs(e) == 0 && b.edge_nargs(d) == 0 && b.edge_target(e) == b.edge_target(d) {
                    continue;
                }
                last = e;
                let c = b.words[(t.b + k) as usize];
                let sv = sign_extend(c, bits);
                if sv >= -2147483648 && sv <= 2147483647 {
                    self.c.alu_ri(x::CMP, sz, r, sv as i32);
                } else {
                    self.c.mov_ri(S1, c);
                    self.c.alu_rr(x::CMP, sz, r, S1);
                }
                if b.edge_nargs(e) == 0 && !self.cr.seg_enters(e) {
                    self.cbranch(x::CC_E, b.edge_target(e));
                } else {
                    stubs.push(self.c.jcc32(x::CC_E) as u64 << 32 | e as u64);
                }
            }
            if last != NONE && stubs.len() == 0 && self.next_is(b.edge_target(last)) && b.edge_nargs(last) == 0 && !self.cr.moves_needed(
                d,
            ) {
                // The last case's block follows: its branch inverted to the default.
                let _ = self.fix.pop();
                let _ = self.c.jumps.pop();
                let nc = self.c.len();
                self.cut(nc as usize - 6);
                self.cbranch(x::CC_NE, b.edge_target(d));
                return true;
            }
            self.edge_jump(d, stubs.len() != 0);
            for k in 0..stubs.len() {
                self.c.land((stubs[k] >> 32) as u32, self.c.len());
                let e = stubs[k] as u32;
                self.edge_jump(e, k + 1 < stubs.len());
            }
            return true;
        }
        if op == O_RET {
            if i != self.tail_ret {
                self.ret(t);
            }
            return true;
        }
        if op == O_PANIC {
            let p = unsafe &*self.pkg;
            let m = p.spell(p.msgs[b.msgs[t.a as usize] as usize]);
            if t.b == VNONE {
                self.panic_text(m);
            } else {
                // The lowest set lane of the mask.
                let r = self.reg(t.b);
                self.c.bsx(false, 8, self.arg(0), r);
                self.lane_panic_call(m);
            }
            self.stop = self.c.len();
            return true;
        }
        if op == O_UNREACHABLE {
            self.c.ud2();
            self.stop = self.c.len();
            return true;
        }
        let _ = i;
        assert(false, "x64gen: a terminator the verifier rejects");
        return false;
    }

    // Return: the result into its registers, then the epilogue.
    fn ret(self: &mut Self, t: Inst) {
        let b = self.cr.b();
        let rl = self.cr.self_lay.ret;
        let rt = b.pool[b.sig as usize + 2];
        let np = b.pool[b.sig as usize];
        if rl.kind == ab::L_REG {
            let i = self.cur;
            if (rt & AGG) != 0 && i > b.blocks[self.cr.lv.def_blk[i as usize] as usize].start && self.cr.rstore[i as usize - 1] != 0 {
                // In the part registers already (`ret_moves`).
            } else if (rt & AGG) != 0 {
                let pv = VPARAM | b.blocks[0].param_start + np;
                let (base, off) = self.addr(pv, 0);
                for q in 0..rl.n as u32 {
                    let pa = self.cr.self_lay.parts[(rl.p0 + q) as usize];
                    self.load_part(pa, base, off + pa.off as i64);
                }
            } else if self.ret_in_vreg(t.a) {
                // A vector a register holds, returned whole in one xmm register.
                let pa = self.cr.self_lay.parts[rl.p0 as usize];
                let ra = self.cr.va[self.cr.vx(t.a) as usize].reg;
                if ra != V0 + pa.reg {
                    self.c.vmov(pa.reg, ra - V0);
                }
            } else if in_mem(self.cr.vt(t.a)) {
                let (base, off) = self.mloc(t.a);
                for q in 0..rl.n as u32 {
                    let pa = self.cr.self_lay.parts[(rl.p0 + q) as usize];
                    self.load_part(pa, base, off + pa.off as i64);
                }
            } else {
                let pa = self.cr.self_lay.parts[rl.p0 as usize];
                let r = preg(pa);
                // A narrow result's bits above it are the caller's to extend (as clang's callers do).
                self.materialize(t.a, r);
            }
        } else if rl.kind == ab::L_SRET {
            // rax: the memory's pointer, the value copied there first for a memory value.
            if (rt & AGG) != 0 {
                self.materialize(VPARAM | b.blocks[0].param_start + np, x::RAX);
            } else if self.cr.va[self.cr.vx(t.a) as usize].reg != NOREG && self.in_reg(self.cr.vt(t.a)) {
                // A vector a register holds, stored there.
                self.sret_rax();
                let ra = self.cr.va[self.cr.vx(t.a) as usize].reg;
                self.c.vstore(type_bytes(self.cr.vt(t.a), self.cr.ptr), ra - V0, x::at(x::RAX, 0));
            } else {
                self.sret_rax();
                if t.a != self.ret_load {
                    let (base, off) = self.mloc(t.a);
                    self.copy_mem(x::RAX, 0, base, off, type_bytes(self.cr.vt(t.a), self.cr.ptr));
                }
            }
        }
        let at = self.c.jmp32();
        self.epi.push(at);
    }

    // rax = the result's pointer: from the register it arrived in (`sret_keep`), else from its slot.
    fn sret_rax(self: &mut Self) {
        if self.sret_keep {
            self.c.mov_rr(8, x::RAX, self.arg(0));
        } else {
            self.c.load(8, false, x::RAX, x::at(x::RSP, self.sret_off as i32));
        }
    }

    // The object symbol of C string `text`, one per text.
    fn cstr(self: &mut Self, text: str) u32 {
        return self.cs.sym(self.cr.obj(), text);
    }

    // Register `r` = the address of C string `text`.
    fn cstr_addr(self: &mut Self, r: u8, text: str) {
        let os = self.cstr(text);
        self.c.lea(r, x::rip());
        self.reloc_rip(x::R_PC32, os, 0);
    }

    // The stack guard's value into `r`: System V's in the thread block at %fs:0x28, Microsoft x64's (mingw-w64)
    // in `__stack_chk_guard` through the object's address slot.
    fn guard(self: &mut Self, r: u8) {
        if !self.win {
            // mov r, qword fs:[0x28]: an absolute 32-bit address in the fs segment.
            self.c.byte(0x64);
            self.c.byte(0x48 | (r as u32 >> 3 & 1) << 2);
            self.c.byte(0x8B);
            self.c.byte((r as u32 & 7) << 3 | 4);
            self.c.byte(0x25);
            self.c.d32(0x28);
            return;
        }
        let os = self.cr.obj().sym("__stack_chk_guard");
        let rp = self.refptr(os);
        self.c.rm(0, 0x8B, true, r, x::rip(), false);
        self.reloc_rip(x::R_PC32, rp, 0);
        self.c.load(8, false, r, x::at(r, 0));
    }

    // A call of `__sc_panic` with C string `text`.
    fn panic_text(self: &mut Self, text: str) {
        let th = self.panic_thunk(text);
        self.upper_clear();
        let at = self.c.call32();
        self.called = true;
        self.rels.push(CRel { at: at, kind: x::R_PC32, sym: th, addend: -4 });
    }

    // Call `i` (`t`) of no result in a rare block (a failure path), of 1 to the convention's register
    // count of 32- or 64-bit integer or pointer arguments, each a constant or the address of a symbol
    // `sym_addr` reaches by a RIP-relative `lea` (the arguments `panic_parts` and `panic` pass
    // `__sc_panic_str2` and `__sc_panic_str`): one call of the object's thunk of the callee and those
    // arguments (`const_thunk`), as `panic_text`; the callee returns, if it does, to the site. Whether it
    // did.
    fn const_call(self: &mut Self, i: u32, t: Inst) bool {
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
        let np = b.pool[t.b as usize];
        let regs: u32 = ast::pick(self.win, 4u32, 6u32);
        if t.op != O_CALL || b.pool[t.b as usize + 2] != T_NONE as u32 || (bk.flags & BLOCK_RARE) == 0 || np == 0 || np > regs || (b.pool[t.b as usize + 1] & SIG_VARIADIC) != 0 {
            return false;
        }
        let p = unsafe &*self.pkg;
        let mut key = format("__sc_ct.{}", self.osym_of(t.a));
        for k in 0..np {
            let pt = b.pool[(t.b + 3 + k) as usize];
            let v = b.pool[(t.c + k) as usize];
            let mut u: u64 = 0;
            // 32- and 64-bit values: a narrower one takes the ABI's extension.
            if (pt & AGG) != 0 || pt as u8 != T_I32 && pt as u8 != T_I64 && pt as u8 != T_PTR {
                return false;
            }
            if self.cr.const_of(v, &mut u) {
                key.format_into(".k{}", u & mask_of(type_bits(pt as u8, 8)));
                continue;
            }
            if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_SYMADDR {
                return false;
            }
            let st = b.insts[v as usize];
            let ps = p.syms[b.syms[st.a as usize] as usize];
            if ps.kind == SK_TLS || ps.ext || p.pic && ps.linkage == SL_GLOBAL {
                return false;
            }
            key.format_into(".s{}+{}", self.osym_of(st.a), (st.b as i32) as i64);
        }
        let th = self.const_thunk(t, &key);
        self.spill_for_call();
        self.upper_clear();
        let at = self.c.call32();
        self.called = true;
        self.rels.push(CRel { at: at, kind: x::R_PC32, sym: th, addend: -4 });
        return true;
    }

    // The object's thunk `nm` of call `t` (`const_call`), local, in the cold text, made on its first use:
    // each argument register its constant (`mov`) or its symbol's address (`lea`), then a jump to the
    // callee, which keeps the site's return address on the stack.
    fn const_thunk(self: &mut Self, t: Inst, nm: &String) u32 {
        let have = self.cr.obj().sym(nm.as_str());
        if self.cr.obj().syms[have as usize].sec != ob::NOSEC {
            return have;
        }
        let b = self.cr.b();
        let np = b.pool[t.b as usize];
        let callee = self.osym_of(t.a);
        let mut bs = Vector::<u8>::new();
        let mut rl = Vector::<CRel>::new();
        for k in 0..np {
            let pt = b.pool[(t.b + 3 + k) as usize] as u8;
            let v = b.pool[(t.c + k) as usize];
            let r = self.arg(k);
            let mut u: u64 = 0;
            if self.cr.const_of(v, &mut u) {
                let x = u & mask_of(type_bits(pt, 8));
                // mov r32, imm32 (zero-extends), or mov r64, imm64.
                if x <= 0xFFFFFFFF {
                    if r >= 8 {
                        bs.push(0x41);
                    }
                    bs.push(0xB8 + (r & 7));
                    for q in 0..4u64 {
                        bs.push((x >> 8 * q) as u8);
                    }
                } else {
                    bs.push(0x48 | r >> 3);
                    bs.push(0xB8 + (r & 7));
                    for q in 0..8u64 {
                        bs.push((x >> 8 * q) as u8);
                    }
                }
                continue;
            }
            // lea r, [rip + disp32].
            let st = b.insts[v as usize];
            bs.push(0x48 | r >> 3 << 2);
            bs.push(0x8D);
            bs.push((r & 7) << 3 | 5);
            rl.push(
                CRel { at: bs.len() as u32, kind: x::R_PC32, sym: self.osym_of(st.a), addend: (st.b as i32) as i64 - 4 },
            );
            for _ in 0..4 {
                bs.push(0);
            }
        }
        // jmp rel32.
        bs.push(0xE9);
        rl.push(CRel { at: bs.len() as u32, kind: x::R_PLT32, sym: callee, addend: -4 });
        for _ in 0..4 {
            bs.push(0);
        }
        let cold = self.cold_text();
        let o = self.cr.obj();
        let named = o.named(cold, true);
        let sec = ast::pick(named == ob::NOSEC, ob::S_TEXT, named);
        let at = o.define(have, sec, 4, bs.len() as u32, ob::SF_FUNC);
        o.put(sec, &bs);
        for q in 0..rl.len() {
            o.reloc(sec, rl[q].kind, at as u32 + rl[q].at, rl[q].sym, rl[q].addend);
        }
        return have;
    }

    // Tick call `i` (`tick`, `place::tick_calls`): one call of its thunk, which keeps every register but r10
    // and r11 and returns the result (of the second call for a pair, which emits nothing) in r11d.
    fn tick_call(self: &mut Self, i: u32) bool {
        let both = self.tick[i as usize] == place::TK_BOTH;
        let th = self.cr.obj().sym(ast::pick(both, place::TK_BOTH_SYM, place::TK_PRE_SYM));
        let at = self.c.call32();
        self.called = true;
        self.rels.push(CRel { at: at, kind: x::R_PLT32, sym: th, addend: -4 });
        if both {
            self.fused = i + 1;
        }
        let r = ast::pick(both, i + 1, i);
        if self.cr.lv.uses[r as usize] == 0 {
            return true;
        }
        let rd = if both {
            let home = self.seg_take(r);
            let rd = if home != NOREG {
                home
            } else {
                self.alloc(false)
            };
            self.cr.bind(r, rd);
            rd
        } else {
            self.def(i)
        };
        self.c.mov_rr(4, rd, S1);
        return true;
    }

    /// The tick thunks (`place::TK_PRE_SYM`, `TK_BOTH_SYM`) in the object that defines `__sc_preempt_check`.
    pub(package) fn tick_thunks(self: &mut Self) {
        let win = self.win;
        let cold = self.cold_text();
        let pre: []str<'static> = ["__sc_preempt_check"];
        let both: []str<'static> = ["__sc_preempt_check", "__sc_cancel_tick"];
        tick_thunk(self.cr.obj(), win, cold, place::TK_PRE_SYM, pre);
        tick_thunk(self.cr.obj(), win, cold, place::TK_BOTH_SYM, both);
    }

    // The object's thunk of the panic with `text` (`__sc_pk.<the message's symbol>`, local, in the cold
    // text), made on its first use: the first argument register = the message (`lea`), then a jump to
    // `__sc_panic`. Its sites call it, 5 bytes each: the jump keeps their return address on the stack, so
    // `__sc_panic`'s caller is the panicking site itself, as with a direct call.
    fn panic_thunk(self: &mut Self, text: str) u32 {
        let os = self.cstr(text);
        let nm = format("__sc_pk.{}", os);
        let cold = self.cold_text();
        let r = self.arg(0);
        let o = self.cr.obj();
        let k = o.sym(&nm);
        if o.syms[k as usize].sec != ob::NOSEC {
            return k;
        }
        let named = o.named(cold, true);
        let sec = ast::pick(named == ob::NOSEC, ob::S_TEXT, named);
        let at = o.define(k, sec, 4, 12, ob::SF_FUNC);
        let ps = o.sym("__sc_panic");
        // lea r, [rip + disp32]; jmp rel32.
        let bs: [u8; 12] = [0x48 | (r >> 3 & 1) << 2, 0x8D, (r & 7) << 3 | 5, 0, 0, 0, 0, 0xE9, 0, 0, 0, 0];
        o.put(sec, bs);
        o.reloc(sec, x::R_PC32, at as u32 + 3, os, -4);
        o.reloc(sec, x::R_PLT32, at as u32 + 8, ps, -4);
        return k;
    }

    // The call of `__sc_lane_panic(rdi, msg)`: `lane <rdi>: <msg>`.
    fn lane_panic_call(self: &mut Self, msg: str) {
        self.cstr_addr(self.arg(1), msg);
        self.call_sym("__sc_lane_panic");
    }

    // ---- Prologue, epilogue and output ----

    // A sibling call's jump to object symbol `os` (`jmp rel32`, a relocation), or to r11 for NONE.
    fn tail_jump(self: &mut Self, os: u32) {
        if os == NONE || os >= TAIL_REG {
            let jr = jmp_reg(ast::pick(os == NONE, S1, os as u8));
            let n: u32 = ast::pick(jr[0] == 0x41, 3, 2);
            for k in 0..n {
                self.c.byte(jr[k as usize]);
            }
            return;
        }
        self.c.byte(0xE9);
        let at = self.c.len();
        self.c.d32(0);
        self.rels.push(CRel { at: at, kind: x::R_PLT32, sym: os, addend: -4 });
    }

    // Frame the body's code and define function symbol `s` with it, with its unwind rules. Shrink-wrapped
    // (`shrink`), the prologue runs on each edge into the code past `ra` (its bytes before a jump, once per
    // target) and the epilogue on each edge out; the warm code returns with `ret` and its sibling calls jump
    // straight to the callee.
    // Remove the jump whose displacement is at `at` from the jumps `relax` shortens.
    fn drop_jump(self: &mut Self, at: u32) {
        for k in 0..self.c.jumps.len() {
            if self.c.jumps[k] == at {
                let _ = self.c.jumps.remove(k);
                return;
            }
        }
        assert(false, "x64gen: a dropped jump is a jump");
    }

    // Whether a jump reaches the epilogue at `body_n` once `finish` placed its copies (`sw`: shrink-wrapped,
    // the warm code before `ra`; `short`: the epilogue fits a jump's place): a jump to it the warm code's `ret`
    // or the epilogue's copy does not take, or a branch of the framed code to it or past the blocks, through
    // blocks that are one jump alone (at most 8 steps, as `finish`).
    fn epi_reached(self: &Self, sw: bool, ra: u32, body_n: u32, short: bool) bool {
        for q in 0..self.epi.len() {
            if !(sw && self.epi[q] < ra) && !short {
                return true;
            }
        }
        let mut thru = Map::<u32, u32>::new();
        for q in 0..self.fix.len() {
            let at = (self.fix[q] >> 32) as u32;
            if self.c.b[at as usize - 1] == 0xE9 {
                thru.insert(at - 1, self.blk_at[(self.fix[q] as u32) as usize]);
            }
        }
        for q in 0..self.fix.len() + self.jt.len() {
            let (at, k) = self.branch_of(q);
            if sw && at < ra || k == NONE {
                continue;
            }
            let mut to = self.blk_at[k as usize];
            for _ in 0..8 {
                switch thru.get(&to) {
                    Some(x) => {
                        to = *x;
                    },
                    None => {
                        break;
                    },
                }
            }
            if to >= body_n {
                return true;
            }
        }
        return false;
    }

    // Branch `q` of the body: `fix[q]`, then the jump table entries (`jt`): its position (a table entry's: its
    // dispatch's) and target block, NONE for an entry to a position in the code.
    const fn branch_of(self: &Self, q: usize) (u32, u32) {
        if q < self.fix.len() {
            return ((self.fix[q] >> 32) as u32, self.fix[q] as u32);
        }
        let (_, _, from, to) = self.jt[q - self.fix.len()];
        return (from, ast::pick((to & JT_CODE) != 0, NONE, to));
    }

    // Whether general register `r` still holds value index `x`, which the one edge into the current block
    // moved out of it: no instruction ran since the block started (`left`).
    const fn left_in(self: &Self, x: u32, r: u8) bool {
        return r < 16 && self.c.len() == self.arr_at && self.cr.lv.def_blk[self.cur as usize] == self.arr_blk && self.arrived[r as usize] == x;
    }

    // `finish_in` with the prologue's code (`pro`), kept across bodies.
    fn finish(self: &mut Self, s: u32) bool {
        let mut pro = replace(&mut self.pro, x::Code::new());
        pro.clear();
        let ok = self.finish_in(s, &mut pro);
        self.pro = pro;
        return ok;
    }

    fn finish_in(self: &mut Self, s: u32, pro: &mut x::Code) bool {
        let sw = self.shrink;
        let ra = if sw {
            self.rare_at()
        } else {
            0
        };
        // A last jump to the epilogue falls through instead, and so does the one before it when the block
        // between held only that jump: one step per jump.
        while self.epi.len() != 0 && self.epi[self.epi.len() - 1] + 4 == self.c.len() {
            let _ = self.epi.pop();
            let _ = self.c.jumps.pop();
            let nc = self.c.len();
            self.cut(nc as usize - 5);
        }
        if self.cr.err.len() != 0 {
            return false;
        }
        // The body ends with a sibling call's jump, and nothing jumps to the epilogue nor to a block at the
        // body's end (one whose jump to the epilogue went): nothing reaches the epilogue but that call, whose
        // jump goes and whose jump to the callee ends the epilogue instead of its `ret`.
        let mut last = NONE;
        let mut ends = false;
        let nt = self.tails.len();
        let mut reached = false;
        for q in 0..self.fix.len() + self.jt.len() {
            let k = self.branch_of(q).1;
            reached = reached || k != NONE && self.blk_at[k as usize] >= self.c.len();
        }
        if !sw && nt != 0 && !reached && self.epi.len() == 0 && self.canary < 0 && (self.tails[nt - 1] >> 32) as u32 + 4 == self.c.len() {
            ends = true;
            last = self.tails[nt - 1] as u32;
            let _ = self.tails.pop();
            let _ = self.c.jumps.pop();
            let nc = self.c.len();
            self.cut(nc as usize - 5);
        }
        // Microsoft x64 unwinds an rsp the prologue moves by constants only, or one a frame register gives
        // back: an over-aligned frame keeps the allocated frame's bottom in a callee-saved register the body
        // leaves alone (the unwind information's frame register), then aligns rsp.
        let mut fp: u8 = NOREG;
        if self.win && self.max_align > 16 {
            // r15 first, which no value holds (`func_body` keeps it out of `xfix`); an inline assembly
            // statement may name it.
            let free: [u8; 7] = [15, 3, 6, 7, 12, 13, 14];
            for r in free {
                if fp == NOREG && (self.csr & bit(r)) == 0 {
                    fp = r;
                }
            }
            if fp == NOREG {
                return self.cr.refuse("a frame aligned past 16 bytes on Windows that uses every callee-saved register");
            }
            self.csr |= bit(fp);
        }
        let mut regs = Vector::<u8>::new();
        for r in 0..16u32 {
            if (self.csr & bit(r as u8)) != 0 {
                regs.push(r as u8);
            }
        }
        // The vector registers to save (Microsoft x64), as xmm numbers.
        let mut xregs = Vector::<u8>::new();
        for r in V0 as u32..32u32 {
            if (self.csr & bit(r as u8)) != 0 {
                xregs.push(r as u8 - V0);
            }
        }
        let npush = regs.len() as u32;
        let omit = self.fb == x::IN;
        // The call left rsp 8 past a multiple of 16; `push rbp` (with a frame pointer), the pushes and the
        // locals end on one. The vector registers' save area tops the locals, 16-aligned.
        // A System V body that calls nothing (no canary check either) and keeps nothing 16-aligned for
        // other code (no slot aligned past 8, no inline assembly) leaves rsp where it falls.
        // A Microsoft x64 body that calls nothing and keeps nothing on the stack but saved registers (no slot,
        // spill or frame register) needs neither the callees' home area nor an aligned frame.
        let bare = self.win && !self.called && self.canary < 0 && (self.opf & lv::OP_ASM) == 0 && omit && fp == NOREG && self.cr.spill_base == self.out_size && self.cr.spill_top == 0 && self.max_align <= 16;
        let b = self.cr.b();
        let mut leaf = !self.win && !self.called && self.canary < 0 && (self.opf & lv::OP_ASM) == 0 || bare;
        for k in 0..b.slots.len() {
            leaf = leaf && b.slots[k].align_log2 <= 3;
        }
        let mut local = if bare {
            0
        } else if leaf {
            self.cr.spill_base + self.cr.spill_top + 7 & ~7u32
        } else {
            self.cr.spill_base + self.cr.spill_top + 15 & ~15u32
        };
        let xsave = local;
        local += 16 * xregs.len() as u32;
        if npush % 2 != 0 != omit && !leaf {
            local += 8;
        }
        if omit {
            // The incoming frame's operands from rsp: rbp would sit 8 below the return address.
            self.c.rebase((8 * npush + local) as i32 - 8);
        }
        if !omit {
            pro.push(x::RBP);
            pro.mov_rr(8, x::RBP, x::RSP);
        }
        let mut push_at = Vector::<u32>::with_capacity(regs.len());
        for k in 0..regs.len() {
            pro.push(regs[k]);
            push_at.push(pro.len());
        }
        let push_end = pro.len();
        // The locals, a page at a time past 4 KiB so each guard page is touched: in a loop through r11
        // past 4 pages.
        let mut left = local;
        if left >= 4 * 4096 {
            pro.mov_ri(S1, left / 4096);
            let top = pro.len();
            pro.alu_ri(x::SUB, 8, x::RSP, 4096);
            pro.alu_mi(x::OR, 8, x::at(x::RSP, 0), 0);
            pro.alu_ri(x::SUB, 4, S1, 1);
            pro.jcc_back(x::CC_NE, top);
            left = left % 4096;
        }
        while left >= 4096 {
            pro.alu_ri(x::SUB, 8, x::RSP, 4096);
            pro.alu_mi(x::OR, 8, x::at(x::RSP, 0), 0);
            left -= 4096;
        }
        if left != 0 {
            pro.alu_ri(x::SUB, 8, x::RSP, left as i32);
        }
        let alloc_end = pro.len();
        let mut xsave_at = Vector::<u32>::with_capacity(xregs.len());
        for j in 0..xregs.len() {
            pro.vstore(16, xregs[j], x::at(x::RSP, (xsave + 16 * j as u32) as i32));
            xsave_at.push(pro.len());
        }
        let mut fp_at: u32 = 0;
        if fp != NOREG {
            pro.mov_rr(8, fp, x::RSP);
            fp_at = pro.len();
        }
        if self.max_align > 16 {
            pro.alu_ri(x::AND, 8, x::RSP, -(self.max_align as i32));
        }
        let pl = pro.len();
        if self.win && pl > 255 {
            return self.cr.refuse("a prologue past 255 bytes on Windows");
        }
        // The bytes before the body: the prologue, none when shrink-wrapped.
        let lead = ast::pick(sw, 0, pl);
        let body_n = self.c.len();
        // Whether the body's last code falls into the epilogue: not a panic, a trap or a jump.
        let nj = self.c.jumps.len();
        let falls = body_n == 0 || self.stop != body_n && !(nj != 0 && self.c.jumps[nj - 1] + 4 == body_n && self.c.b[body_n as usize - 5] == 0xE9);
        // Before the epilogue proper, which Microsoft x64's unwinder reads instruction by instruction; not
        // when the result is a 32-byte vector in ymm0.
        if !ymm_parts(&self.cr.self_lay) {
            self.upper_clear();
        }
        let core_at = self.c.len();
        // The canary's check: on a mismatch `__stack_chk_fail`, which does not return.
        if self.canary >= 0 {
            self.guard(S0);
            self.c.rm(0, 0x33, true, S0, x::at(x::RSP, self.canary as i32), false);
            self.c.byte(0x74);
            self.c.byte(5);
            self.call_sym("__stack_chk_fail");
        }
        // The epilogue: under Microsoft x64 the vector registers back, then the form its unwinder knows
        // (`add rsp`, or `lea rsp` from the frame register, the pops, `ret`).
        if self.win {
            let base = ast::pick(fp != NOREG, fp, x::RSP);
            for j in 0..xregs.len() {
                self.c.vload(16, xregs[j], x::at(base, (xsave + 16 * j as u32) as i32));
            }
            if fp != NOREG {
                self.c.lea(x::RSP, x::at(fp, local as i32));
            } else if local != 0 {
                self.c.alu_ri(x::ADD, 8, x::RSP, local as i32);
            }
            let mut k = regs.len();
            while k > 0 {
                k -= 1;
                self.c.pop(regs[k]);
            }
            if !omit {
                self.c.pop(x::RBP);
            }
        } else if omit {
            if local != 0 {
                self.c.alu_ri(x::ADD, 8, x::RSP, local as i32);
            }
            let mut k = regs.len();
            while k > 0 {
                k -= 1;
                self.c.pop(regs[k]);
            }
        } else if npush != 0 {
            self.c.lea(x::RSP, x::at(x::RBP, -8 * npush as i32));
            let mut k = regs.len();
            while k > 0 {
                k -= 1;
                self.c.pop(regs[k]);
            }
            self.c.pop(x::RBP);
        } else {
            self.c.byte(0xC9);
        }
        // The epilogue's bytes but its last instruction, which a sibling call's copy replaces by its jump.
        let core_end = self.c.len();
        if ends {
            self.tail_jump(last);
        } else {
            self.c.ret();
        }
        let epi_end = self.c.len();
        // The epilogue's bytes, which its copies (the warm code's `ret`, the sibling calls, the exit stubs, the
        // jumps it replaces) take; it stays at `body_n` only when code reaches it there (`epi_reached`).
        let mut tpl = Vector::<u8>::with_capacity((epi_end - body_n) as usize);
        tpl.extend_from_slice(self.c.b[body_n as usize..epi_end as usize]);
        let en = epi_end - body_n;
        if !(falls || ends || self.canary >= 0 || self.epi_reached(sw, ra, body_n, en <= 5)) {
            self.cut(body_n as usize);
            // Microsoft x64's unwinder looks a frame's return address up as it is: after a last call that does
            // not return, a trap keeps it in the function's code.
            if self.win && self.stop == body_n {
                self.c.byte(0xCC);
            }
        }
        if sw {
            // The warm code's jumps to the epilogue become its `ret`, with the upper halves' clear before.
            let mut keep = Vector::<u32>::with_capacity(self.epi.len());
            for q in 0..self.epi.len() {
                let at = self.epi[q];
                if at >= ra {
                    keep.push(at);
                    continue;
                }
                let n = core_at - body_n;
                for k in 0..5u32 {
                    self.c.b[(at - 1 + k) as usize] = if k < n {
                        tpl[k as usize]
                    } else if k == n {
                        0xC3
                    } else {
                        0xCC
                    };
                }
                self.drop_jump(at);
            }
            self.epi = keep;
        }
        for q in 0..self.tails.len() {
            let at = (self.tails[q] >> 32) as u32;
            let os = self.tails[q] as u32;
            if sw && at < ra || core_end == body_n {
                // From the warm code, which has no frame, or with an epilogue of `ret` alone: the callee's
                // jump in the jump's place.
                self.drop_jump(at);
                if os == NONE || os >= TAIL_REG {
                    let jr = jmp_reg(ast::pick(os == NONE, S1, os as u8));
                    for k in 0..5u32 {
                        self.c.b[(at - 1 + k) as usize] = jr[k as usize];
                    }
                } else {
                    self.rels.push(CRel { at: at, kind: x::R_PLT32, sym: os, addend: -4 });
                }
                continue;
            }
            let to = self.c.len();
            self.c.land(at, to);
            for k in body_n..core_end {
                self.c.byte(tpl[(k - body_n) as usize]);
            }
            self.tail_jump(os);
        }
        // An epilogue no longer than a jump (no canary check) takes each jump's place, the bytes left over
        // traps after its `ret`.
        if en <= 5 && self.canary < 0 && self.epi.len() != 0 {
            let mut keep = Vector::<u32>::with_capacity(self.c.jumps.len());
            let mut q: usize = 0;
            for j in 0..self.c.jumps.len() {
                let at = self.c.jumps[j];
                if q < self.epi.len() && self.epi[q] == at {
                    for k in 0..5u32 {
                        self.c.b[(at - 1 + k) as usize] = if k < en {
                            tpl[k as usize]
                        } else {
                            0xCC
                        };
                    }
                    q += 1;
                } else {
                    keep.push(at);
                }
            }
            assert(q == self.epi.len(), "x64gen: every jump to the epilogue is a jump");
            self.c.jumps = keep;
            self.epi.truncate(0);
        }
        // Branches: through a block that is one jump alone, to that jump's target (at most 8 steps; a
        // jump to the epilogue's start).
        let mut thru = Map::<u32, u32>::new();
        for q in 0..self.fix.len() {
            let at = (self.fix[q] >> 32) as u32;
            if self.c.b[at as usize - 1] == 0xE9 {
                thru.insert(at - 1, self.blk_at[(self.fix[q] as u32) as usize]);
            }
        }
        for q in 0..self.epi.len() {
            thru.insert(self.epi[q] - 1, body_n);
        }
        // Shrink-wrapped: per target, its entry or exit stub; the warm code's `ret`. The framed code's
        // epilogue and sibling calls end here; each entry stub's start and end (Microsoft x64's unwind
        // information covers them apart).
        let tails_end = self.c.len();
        let mut stubs = Vector::<u32>::new();
        let mut enter = Map::<u32, u32>::new();
        let mut leave = Map::<u32, u32>::new();
        let mut wret = NONE;
        // The jumps that became `ret`s.
        let mut rets = Vector::<u32>::new();
        // Whether the prologue goes before the first framed block.
        let mut inl = false;
        // Per jump table entry, its target's position.
        let mut jto = Vector::<u32>::with_capacity(self.jt.len());
        for q in 0..self.fix.len() + self.jt.len() {
            let (at, k) = self.branch_of(q);
            if k == NONE {
                jto.push(self.jt[q - self.fix.len()].3 & ~JT_CODE);
                continue;
            }
            let mut to = self.blk_at[k as usize];
            for _ in 0..8 {
                switch thru.get(&to) {
                    Some(x) => {
                        to = *x;
                    },
                    None => {
                        break;
                    },
                }
            }
            // A block past the end held only branches to the epilogue, which the start of `finish` dropped:
            // the epilogue.
            if to > body_n {
                to = body_n;
            }
            if sw && at < ra && to == body_n {
                // From the warm code to the epilogue: a `ret`.
                if wret == NONE {
                    wret = self.c.len();
                    for k in body_n..core_at {
                        self.c.byte(tpl[(k - body_n) as usize]);
                    }
                    self.c.ret();
                }
                to = wret;
            } else if sw && at < ra && to == ra && q < self.fix.len() {
                // A jump into the first framed block: the prologue goes before it (`relax`), the warm code's
                // jumps land there; a table's entry takes a stub.
                inl = true;
            } else if sw && at < ra && to >= ra {
                to = (switch enter.get(&to) {
                    Some(e) => *e,
                    None => {
                        // Into the framed code: the prologue, then the jump.
                        let e = self.c.len();
                        for k in 0..pl {
                            self.c.byte(pro.b[k as usize]);
                        }
                        let j = self.c.jmp32();
                        self.c.land(j, to);
                        enter.insert(to, e);
                        stubs.push(e);
                        stubs.push(self.c.len());
                        e
                    },
                });
            } else if sw && at >= ra && to < ra {
                to = (switch leave.get(&to) {
                    Some(e) => *e,
                    None => {
                        // Out of the framed code: the epilogue but the upper halves' clear and the `ret`,
                        // then the jump.
                        let e = self.c.len();
                        for k in core_at..core_end {
                            self.c.byte(tpl[(k - body_n) as usize]);
                        }
                        let j = self.c.jmp32();
                        self.c.land(j, to);
                        leave.insert(to, e);
                        e
                    },
                });
            }
            if q >= self.fix.len() {
                jto.push(to);
                continue;
            }
            if !sw && self.c.b[at as usize - 1] == 0xE9 && to < self.c.len() && self.c.b[to as usize] == 0xC3 {
                // A jump to a `ret`: that `ret`, the bytes after it traps.
                self.c.b[at as usize - 1] = 0xC3;
                for k in 0..4u32 {
                    self.c.b[(at + k) as usize] = 0xCC;
                }
                rets.push(at);
                continue;
            }
            self.c.land(at, to);
        }
        if rets.len() != 0 {
            rets.sort();
            let mut keep = Vector::<u32>::with_capacity(self.c.jumps.len());
            let mut q: usize = 0;
            for j in 0..self.c.jumps.len() {
                let at = self.c.jumps[j];
                while q < rets.len() && rets[q] < at {
                    q += 1;
                }
                if q < rets.len() && rets[q] == at {
                    continue;
                }
                keep.push(at);
            }
            self.c.jumps = keep;
        }
        for q in 0..self.epi.len() {
            self.c.land(self.epi[q], body_n);
        }
        // A block of one jump that every branch went past (`thru`): `relax` drops it when nothing reaches it,
        // and then the jump before it when that one reaches what follows.
        let mut cands = Vector::<u32>::new();
        for q in 0..self.fix.len() {
            cands.push((self.fix[q] >> 32) as u32);
        }
        self.c.unreached(&cands, &jto);
        self.calls.truncate(0);
        if (unsafe (*self.pkg).split & ob::SPLIT_FUNCS) != 0 {
            place::calls_of(
                &mut self.calls,
                &self.cr.lv,
                &self.blk_at,
                &self.rels,
                x::R_PLT32,
                body_n,
                0,
                &mut self.ctmp,
            );
        }
        // Every jump that reaches in 2 bytes takes them; the relocations move with the code.
        // The line rows and the epilogue's start move with them.
        let mut ats = Vector::<u32>::with_capacity(self.rels.len() + self.rows.len() + 1);
        for q in 0..self.rels.len() {
            ats.push(self.rels[q].at);
        }
        for q in 0..self.rows.len() {
            ats.push(ast_min((self.rows[q] >> 32) as u32, body_n));
        }
        ats.extend_from_slice(&jto);
        // Each loop that holds a call, in a block that is not rare: its first byte and the end of its last
        // such block of the body, for `line_fit`.
        let lp0 = ats.len();
        if unsafe (*self.pkg).fit_lines {
            let lv = &self.cr.lv;
            let mut starts = Vector::<u32>::with_capacity(self.blk_at.len());
            for q in 0..self.blk_at.len() {
                if self.blk_at[q] != NONE && self.blk_at[q] < body_n {
                    starts.push(self.blk_at[q]);
                }
            }
            starts.sort();
            let mut lend = Vector::<u32>::new();
            lend.resize_default(lv.inner.len());
            let mut calls = Vector::<bool>::new();
            calls.resize_default(lv.inner.len());
            for q in 0..lv.order.len() {
                let j = lv.order[q] as usize;
                if lv.rare[j] || self.blk_at[j] == NONE || self.blk_at[j] >= body_n {
                    continue;
                }
                // The next block's first byte. Each step halves the range: at most 32 steps.
                let mut n: usize = 0;
                let mut hi = starts.len();
                while n < hi {
                    let mid = (n + hi) / 2;
                    if starts[mid] <= self.blk_at[j] {
                        n = mid + 1;
                    } else {
                        hi = mid;
                    }
                }
                let e = if n < starts.len() {
                    starts[n]
                } else {
                    body_n
                };
                let call = self.cpos[q + 1] != self.cpos[q];
                let mut h = lv.inner[j];
                // At most one step per enclosing loop.
                while h != NONE {
                    if lend[h as usize] < e {
                        *lend.index_mut(h as usize) = e;
                    }
                    if call {
                        *calls.index_mut(h as usize) = true;
                    }
                    h = lv.parent[h as usize];
                }
            }
            for q in 1..lv.order.len() {
                let k = lv.order[q] as usize;
                if lv.inner[k] == k as u32 && calls[k] {
                    ats.push(self.blk_at[k]);
                    ats.push(lend[k]);
                }
            }
        }
        let nlp = (ats.len() - lp0) / 2;
        ats.extend_from_slice(&stubs);
        ats.push(tails_end);
        ats.push(ra);
        ats.push(body_n);
        // The loops' first blocks, but rare ones, start at 16-byte boundaries (`Package.align_loops`).
        let mut heads = Vector::<u32>::new();
        if unsafe (*self.pkg).align_loops {
            for q in 1..self.cr.lv.order.len() {
                let k = self.cr.lv.order[q] as usize;
                if self.cr.lv.inner[k] == k as u32 && !self.cr.lv.rare[k] && self.blk_at[k] != NONE && self.blk_at[k] < body_n {
                    heads.push(self.blk_at[k]);
                }
            }
            heads.sort();
            if inl {
                if let Ok(h) = heads.binary_search(&ra) {
                    let _ = heads.remove(h);
                }
            }
        }
        let ins_at = ast::pick(inl, ra, x::NO_INS);
        let ins_n = ast::pick(inl, pl, 0);
        self.c.relax(&mut ats, &heads, lead, ins_at, pro.b[0..ins_n as usize]);
        for q in 0..self.rels.len() {
            self.rels.index_mut(q).at = ats[q];
        }
        let nr = self.rels.len();
        for q in 0..self.rows.len() {
            self.rows[q] = ats[nr + q] as u64 << 32 | self.rows[q] & 0xFFFFFFFF;
        }
        for q in 0..jto.len() {
            jto[q] = ats[nr + self.rows.len() + q];
        }
        let body_end = ats[ats.len() - 1];
        let framed_at = ats[ats.len() - 2];
        let framed_end = ats[ats.len() - 3];
        let ns = stubs.len();
        for q in 0..ns {
            stubs[q] = ats[ats.len() - 3 - ns + q];
        }
        // Into the object.
        let p = unsafe &*self.pkg;
        let ps = p.syms[s as usize];
        let o = self.cr.obj();
        let bn = if self.base {
            format("{}.base", p.spell(ps.name))
        } else if self.copy_k != 0 {
            format("{}.l{}", p.spell(ps.name), self.copy_k)
        } else {
            String::new()
        };
        let k2 = o.sym(
            if self.base || self.copy_k != 0 {
                bn.as_str()
            } else {
                p.spell(ps.name)
            },
        );
        let size = lead + self.c.len();
        let sec = place::text_section(o, p, ps, self.cold_text());
        if sec == ob::NOSEC {
            return self.cr.refuse("too many sections");
        }
        let inner = self.base || self.copy_k != 0;
        let fl = place::func_flags(ps, !self.local && !inner, !inner);
        // The loops with a call that fit a line.
        let mut loops = Vector::<u64>::new();
        for q in 0..nlp {
            let ls = lead + ats[lp0 + 2 * q];
            let le = lead + ats[lp0 + 2 * q + 1];
            if le > ls && le - ls <= LINE {
                loops.push(ls as u64 << 32 | le as u64);
            }
        }
        let (fal, fill) = if unsafe (*self.pkg).fit_lines {
            line_fit(size, &loops)
        } else {
            (4u8, 0u8)
        };
        let at = o.define_led(k2, sec, fal, fill, size, fl);
        o.put(sec, pro.b[0..lead as usize]);
        o.put(sec, self.c.b[0..self.c.b.len()]);
        for q in 0..self.rels.len() {
            let r = self.rels[q];
            o.reloc(sec, r.kind, at as u32 + lead + r.at, r.sym, r.addend);
        }
        for q in 0..self.calls.len() {
            o.calls.push(ob::OCall { from: k2, to: self.calls[q].to, w: self.calls[q].w });
        }
        // Each jump table entry: its target less the table's start.
        for q in 0..jto.len() {
            let (e, t, _, _) = self.jt[q];
            o.reloc_part(ob::S_RODATA, x::R_PC32, e, k2, lead + jto[q] + e - t);
        }
        if p.debug {
            dw::rows(o, self.cr.b(), k2, size, lead, &self.rows, body_end, 1);
        }
        let c0 = o.cfi.len() as u32;
        if self.win && sw {
            // Shrink-wrapped: the warm code, no entry (a leaf's rule: rsp at the return address); the framed
            // code with its epilogue and sibling calls, from the prologue before it when it is there (`inl`),
            // else its prologue done (0 bytes); each entry stub with its prologue.
            if inl {
                win_unwind(
                    &mut o.cfi,
                    pl,
                    !omit,
                    &push_at,
                    &regs,
                    alloc_end,
                    local,
                    &xsave_at,
                    &xregs,
                    xsave,
                    fp,
                    fp_at,
                );
            } else {
                let mut zs = Vector::<u32>::new();
                zs.resize_default(regs.len());
                let mut zx = Vector::<u32>::new();
                zx.resize_default(xregs.len());
                win_unwind(&mut o.cfi, 0, !omit, &zs, &regs, 0, local, &zx, &xregs, xsave, fp, 0);
            }
            let fa = if inl {
                framed_at - pl
            } else {
                framed_at
            };
            o.frames.push(
                ob::OFrame { sym: k2, size: framed_end - fa, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0, off: fa },
            );
            for q in 0..ns / 2 {
                let c1 = o.cfi.len() as u32;
                win_unwind(
                    &mut o.cfi,
                    pl,
                    !omit,
                    &push_at,
                    &regs,
                    alloc_end,
                    local,
                    &xsave_at,
                    &xregs,
                    xsave,
                    fp,
                    fp_at,
                );
                let s0 = stubs[2 * q];
                o.frames.push(
                    ob::OFrame {
                        sym: k2,
                        size: stubs[2 * q + 1] - s0,
                        cfi_at: c1,
                        cfi_len: o.cfi.len() as u32 - c1,
                        off: s0,
                    },
                );
            }
            return true;
        }
        if self.win {
            win_unwind(&mut o.cfi, pl, !omit, &push_at, &regs, alloc_end, local, &xsave_at, &xregs, xsave, fp, fp_at);
            o.frames.push(ob::OFrame { sym: k2, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0 });
            return true;
        }
        if sw {
            // Shrink-wrapped: the entry's rule (the CFA rsp + 8) up to the framed code, then the frame's, with
            // each pushed register below the return address (and rbp).
            cfa_advance(&mut o.cfi, framed_at);
            let dr: []u8 = DWARF_REG;
            if !omit {
                o.cfi.push(0x0E);
                o.cfi.push(16);
                o.cfi.push(0x80 | 6);
                o.cfi.push(2);
                o.cfi.push(0x0D);
                o.cfi.push(6);
            } else if local != 0 || npush != 0 {
                o.cfi.push(0x0E);
                ob::uleb(&mut o.cfi, 8 + 8 * npush + local);
            }
            for k in 0..regs.len() {
                o.cfi.push(0x80 | dr[regs[k] as usize]);
                o.cfi.push((ast::pick(omit, 2u32, 3u32) + k as u32) as u8);
            }
            o.frames.push(ob::OFrame { sym: k2, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0 });
            return true;
        }
        if omit {
            // The CFA from rsp: 8 more past each push, with the register at its new bottom, then past the
            // allocation.
            let dr: []u8 = DWARF_REG;
            let mut was: u32 = 0;
            for k in 0..regs.len() {
                cfa_advance(&mut o.cfi, push_at[k] - was);
                was = push_at[k];
                o.cfi.push(0x0E);
                o.cfi.push((16 + 8 * k) as u8);
                o.cfi.push(0x80 | dr[regs[k] as usize]);
                o.cfi.push((2 + k) as u8);
            }
            if local != 0 {
                cfa_advance(&mut o.cfi, alloc_end - was);
                o.cfi.push(0x0E);
                ob::uleb(&mut o.cfi, 8 + 8 * npush + local);
            }
            o.frames.push(ob::OFrame { sym: k2, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0 });
            return true;
        }
        // The unwind rules: after `push rbp` the CFA is rsp + 16 with rbp at CFA - 16; after `mov rbp, rsp`
        // it is rbp + 16; each pushed register then sits below.
        o.cfi.push(0x40 | 1);
        o.cfi.push(0x0E);
        o.cfi.push(16);
        o.cfi.push(0x80 | 6);
        o.cfi.push(2);
        o.cfi.push(0x40 | 3);
        o.cfi.push(0x0D);
        o.cfi.push(6);
        if npush != 0 {
            o.cfi.push(0x40 | (push_end - 4) as u8);
            for k in 0..regs.len() {
                o.cfi.push(0x80 | regs[k]);
                o.cfi.push((3 + k) as u8);
            }
        }
        o.frames.push(ob::OFrame { sym: k2, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0 });
        return true;
    }

    /// Define package data symbol `s` in the object.
    pub(package) fn data(self: &mut Self, s: u32, local: bool) bool {
        return self.cr.data(unsafe &*self.pkg, s, local, self.win, x::R_ABS64);
    }
}

// ---- Vectors ----
//
// A vector lives in its slot. An element-wise operation SSE2 has runs 16 bytes at a time (8 for a vector
// of 8 bytes) in xmm14 and xmm15; any other runs lane by lane on temporaries: an integer lane
// zero-extended, or sign-extended for a signed rule, to 64 bits, a float lane in an xmm register. Mask
// results gather one bit per lane; a lane that traps sets a failure register tested after the lane.

// The SSE2 operation (prefix << 16 | `0F xx`) of element-wise LIR operation `op` on lanes of `lt`, NONE
// without one; `un` set for one operand (`neg`, `not`, `fneg` through a constant).
const fn sse_of_op(op: u8, lt: u8, un: &mut bool) u32 {
    let eb = type_bytes(lt, 8);
    let f = is_float(lt);
    let pd: u32 = ast::pick(lt == T_F64, 0x660000, 0);
    *un = op == O_NOT || op == O_NEG || op == O_FNEG || op == O_FSQRT;
    if op == O_FADD {
        return pd | 0x0F58;
    }
    if op == O_FSQRT {
        return pd | 0x0F51;
    }
    if op == O_FSUB {
        return pd | 0x0F5C;
    }
    if op == O_FMUL {
        return pd | 0x0F59;
    }
    if op == O_FDIV {
        return pd | 0x0F5E;
    }
    if op == O_FNEG {
        return pd | 0x0F57;
    }
    if f {
        return NONE;
    }
    if op == O_ADD {
        return 0x660000 | padd(eb);
    }
    if op == O_SUB || op == O_NEG {
        return 0x660000 | psub(eb);
    }
    if op == O_MUL && eb == 2 {
        return 0x66_0FD5;
    }
    if (op == O_MULHS || op == O_MULHU) && eb == 2 {
        return if op == O_MULHS {
            0x66_0FE5
        } else {
            0x66_0FE4
        };
    }
    if op == O_AND {
        return 0x66_0FDB;
    }
    if op == O_OR {
        return 0x66_0FEB;
    }
    if op == O_XOR || op == O_NOT {
        return 0x66_0FEF;
    }
    return NONE;
}

// The LIR condition (`C_*`) of lane comparison `c` (`SIMD_CMP_*`) of lanes signed `sg` or of floats `fl`:
// the float ones ordered but `ne`.

// Whether call layout `lay` passes an argument or the result in a ymm or zmm register: a 32- or 64-byte
// vector part.
const fn ymm_parts(lay: &ab::CallLayout) bool {
    for k in 0..lay.parts.len() {
        if lay.parts[k].v && lay.parts[k].size >= 32 {
            return true;
        }
    }
    return false;
}

// The AVX2 form of vector operation `op` on lanes of `lt` (32 bytes): its legacy prefix << 16 | opcode map
// << 8 | opcode, as `sse_of_op`'s plus `vpmulld` (map 0F38); NONE without one.
const fn avx_of_op(op: u8, lt: u8) u32 {
    // The SSE form's prefix and opcode byte in map 1 (0F), and pmulld, which SSE2 lacks.
    if op == O_MUL && type_bytes(lt, 8) == 4 && !is_float(lt) {
        return 0x660240;
    }
    let mut un = false;
    let s = sse_of_op(op, lt, &mut un);
    // SSE also gives a float operation on integer lanes, which these forms leave out.
    let fop = op == O_FADD || op == O_FSUB || op == O_FMUL || op == O_FDIV || op == O_FNEG || op == O_FSQRT;
    return ast::pick(s == NONE || is_float(lt) != fop, NONE, s & 0xFF0000 | 0x100 | s & 0xFF);
}

// The AVX-512 form of vector operation `op` on lanes of `lt` (64 bytes): EVEX.W << 24 | its legacy prefix
// << 16 | opcode map << 8 | opcode, NONE when it has none (a product of bytes). `neg` is a subtraction
// from 0, `not` a `vpternlogd` (`zmm_reg`), `fneg` an xor of the sign bits (`vxorps`/`vxorpd`, DQ).
const fn evex_of_op(op: u8, lt: u8) u32 {
    // The VEX form with W for 8-byte lanes but in the bitwise operations, vpmullq, and vpternlogd for a not.
    let f = is_float(lt);
    let eb = type_bytes(lt, 8);
    if !f && op == O_NOT {
        return 0x660325;
    }
    if !f && op == O_MUL && eb == 8 {
        return 0x1660240;
    }
    let a = avx_of_op(op, lt);
    let bitwise = !f && (op == O_AND || op == O_OR || op == O_XOR);
    return ast::pick(a != NONE && eb == 8 && !bitwise, a | 0x1000000, a);
}

// padd of lanes of `eb` bytes.
const fn padd(eb: u32) u32 {
    if eb == 1 {
        return 0x0FFC;
    }
    if eb == 2 {
        return 0x0FFD;
    }
    return ast::pick(eb == 4, 0x0FFE, 0x0FD4);
}

// psub of lanes of `eb` bytes.
const fn psub(eb: u32) u32 {
    if eb == 1 {
        return 0x0FF8;
    }
    if eb == 2 {
        return 0x0FF9;
    }
    return ast::pick(eb == 4, 0x0FFA, 0x0FFB);
}

// The SSE2 operation (as `sse_of_op`) of lane rule `c` (a `SIMD_*` code) on lanes of `lt`, signed `sg`;
// `un` set for one operand. Float min and max keep a NaN's bits, which the packed instructions do not.
const fn sse_of_simd(c: u8, lt: u8, sg: bool, un: &mut bool) u32 {
    let eb = type_bytes(lt, 8);
    *un = false;
    if is_float(lt) {
        if c == core::SIMD_SQRT {
            *un = true;
            if lt == T_F64 {
                return 0x66_0F51;
            }
            return 0x0F51;
        }
        return NONE;
    }
    if c == core::SIMD_WRAP_ADD {
        return 0x660000 | padd(eb);
    }
    if c == core::SIMD_WRAP_SUB {
        return 0x660000 | psub(eb);
    }
    if c == core::SIMD_WRAP_MUL && eb == 2 {
        return 0x66_0FD5;
    }
    if c == core::SIMD_MIN && eb == 2 && sg {
        return 0x66_0FEA;
    }
    if c == core::SIMD_MAX && eb == 2 && sg {
        return 0x66_0FEE;
    }
    if c == core::SIMD_MIN && eb == 1 && !sg {
        return 0x66_0FDA;
    }
    if c == core::SIMD_MAX && eb == 1 && !sg {
        return 0x66_0FDE;
    }
    if c == core::SIMD_WRAP_NEG {
        *un = true;
        return 0x660000 | psub(eb);
    }
    return NONE;
}

// The condition of integer comparison rule `c` (SIMD_CMP_EQ .. SIMD_CMP_GE) after `cmp`.

const fn ast_min(a: u32, b: u32) u32 {
    return ast::pick(a < b, a, b);
}

extend Gen {
    // Vector value `v`'s lane `k` of `eb` bytes as a memory operand.
    fn lane(self: &mut Self, v: Value, k: u32, eb: u32) x::Mem {
        let (b, o) = self.mloc(v);
        return x::at(b, (o + (k * eb) as i64) as i32);
    }

    // Load lane `k` of vector `v` (lanes of `lt`) into `r`: a float into an xmm register; an integer
    // zero-extended, or sign-extended (`sg`), to 64 bits; with `raw` any lane's bits into a general one.
    fn ld_lane(self: &mut Self, r: u8, v: Value, k: u32, lt: u8, sg: bool, raw: bool) {
        let eb = type_bytes(lt, 8);
        let m = self.lane(v, k, eb);
        if is_float(lt) && !raw {
            self.c.vload(eb, r - V0, m);
        } else {
            self.c.load(eb, sg && !raw, r, m);
        }
    }

    // Store `r` as lane `k` (lanes of `lt`) of the vector in the slot at rsp + `d`.
    fn st_lane(self: &mut Self, r: u8, d: i64, k: u32, lt: u8, raw: bool) {
        let eb = type_bytes(lt, 8);
        let m = x::at(x::RSP, (d + (k * eb) as i64) as i32);
        if is_float(lt) && !raw {
            self.c.vstore(eb, r - V0, m);
        } else {
            self.c.store(eb, r, m);
        }
    }

    // SSE2 operation `w` over the `nb` bytes (8, or a multiple of 16) of vectors `xv` and `yv` (VNONE for one
    // operand: `neg` subtracts from 0, `not` and `fneg` xor a constant) into the slot at rsp + `d`.
    fn sse(self: &mut Self, w: u32, op: u8, lt: u8, d: i64, xv: Value, yv: Value, nb: u32) {
        let step: u32 = ast::pick(nb >= 16, 16, 8);
        let pfx = w >> 16;
        let opc = w & 0xFFFF;
        let a = self.vs0 - V0;
        let b = self.vs1 - V0;
        let mut at: u32 = 0;
        // Chunks of 16 bytes: at most 4.
        while at < nb {
            if op == O_NEG {
                self.c.sse_rr(0x66, 0x0FEF, a, a);
                self.c.vload(step, b, self.lane(xv, at, 1));
                self.c.sse_rr(pfx, opc, a, b);
            } else if op == O_NOT || op == O_FNEG {
                self.c.vload(step, a, self.lane(xv, at, 1));
                self.splat_const(b, op, lt);
                self.c.sse_rr(pfx, opc, a, b);
            } else {
                self.c.vload(step, a, self.lane(xv, at, 1));
                if yv != VNONE {
                    self.c.vload(step, b, self.lane(yv, at, 1));
                    self.c.sse_rr(pfx, opc, a, b);
                } else {
                    self.c.sse_rr(pfx, opc, a, a);
                }
            }
            self.c.vstore(step, a, x::at(x::RSP, (d + at as i64) as i32));
            at += step;
        }
    }

    // AVX2 operation `w` (`avx_of_op`) of 32-byte vectors `xv` and `yv` (VNONE for one operand: `neg`
    // subtracts from 0, `not` xors all ones, `fneg` the sign bits) into `i`: the three-operand VEX.256
    // form.
    fn avx_reg(self: &mut Self, w: u32, op: u8, lt: u8, i: u32, xv: Value, yv: Value) {
        let pfx = w >> 16;
        let mm = w >> 8 & 0xFF;
        let opc = w & 0xFF;
        if yv == VNONE {
            let rx = self.vec_use(xv, self.vs0) - V0;
            let rd = self.vec_def(i) - V0;
            let s = self.vs1 - V0;
            if op == O_NEG {
                self.c.vex_rr(0x66, 1, 0xEF, false, true, s, s, s);
                self.c.vex_rr(pfx, mm, opc, false, true, rd, s, rx);
            } else if op == O_NOT {
                self.c.vex_rr(0x66, 1, 0x76, false, true, s, s, s);
                self.c.vex_rr(pfx, mm, opc, false, true, rd, rx, s);
            } else if op == O_FSQRT {
                self.c.vex_rr(pfx, mm, opc, false, true, rd, 0, rx);
            } else {
                self.ymm_splat64(s, ast::pick(lt == T_F64, 0x8000000000000000u64, 0x8000000080000000u64));
                self.c.vex_rr(pfx, mm, opc, false, true, rd, rx, s);
            }
            return;
        }
        self.vex_op(pfx, mm, opc, true, i, xv, yv);
    }

    // VEX lane operation `i` (`pfx`, `mm`, `opc`; `l`: 32 bytes) of `xv` and `yv` into a register: `yv` read in
    // memory when it is a folded load (`lv::FOLD_VLDOP`). A loop's accumulator takes the back edge's parameter
    // register (three operands: it may be either source's), else the result goes over an operand's register
    // that dies here.
    fn vex_op(self: &mut Self, pfx: u32, mm: u32, opc: u32, l: bool, i: u32, xv0: Value, yv0: Value) {
        // The first operand of an integer operation that commutes may be the folded load.
        let (xv, yv) = if self.ld_folded(xv0) {
            (yv0, xv0)
        } else {
            (xv0, yv0)
        };
        let rx = self.vec_use(xv, self.vs0);
        if self.vc_folded(yv) {
            let mut r = self.def_shared(i, xv);
            if r == NOREG {
                r = self.def_over(i, xv, rx);
            }
            let k = self.vc_sym(yv);
            self.c.vex_rm(pfx, mm, opc, false, l, r - V0, rx - V0, x::rip());
            self.reloc_rip(x::R_PC32, k, 0);
            return;
        }
        if self.ld_folded(yv) {
            let lt = self.cr.b().insts[yv as usize];
            let mut rs: u32 = NONE;
            let mut radd: i64 = 0;
            let m = self.mem_at(lt.a, lt.c as i32, &mut rs, &mut radd);
            let mut r = self.def_shared(i, xv);
            if r == NOREG {
                r = self.def_over(i, xv, rx);
            }
            self.c.vex_rm(pfx, mm, opc, false, l, r - V0, rx - V0, m);
            self.mem_rel(rs, radd);
            return;
        }
        let ry = self.vec_use(yv, self.vs1);
        let mut r = self.def_shared(i, xv);
        if r == NOREG {
            r = self.def_shared(i, yv);
        }
        if r == NOREG {
            // Over the operand the result goes over (`over_first`), else over one that dies here.
            r = if self.over_first(i, yv, ry) || !self.over_first(i, xv, rx) && self.dies_here(yv) && !self.dies_here(
                xv,
            ) {
                self.def_over(i, yv, ry)
            } else {
                self.def_over(i, xv, rx)
            };
        }
        self.c.vex_rr(pfx, mm, opc, false, l, r - V0, rx - V0, ry - V0);
    }

    // AVX-512 operation `w` (`evex_of_op`) of 64-byte vectors `xv` and `yv` (VNONE for one operand: `neg`
    // subtracts from 0, `not` is `vpternlogd` of the operand alone, `fneg` xors the sign bits) into `i`: the
    // three-operand EVEX.512 form.
    fn zmm_reg(self: &mut Self, w: u32, op: u8, lt: u8, i: u32, xv: Value, yv: Value) {
        let ew = w >> 24 != 0;
        let pfx = w >> 16 & 0xFF;
        let mm = w >> 8 & 0xFF;
        let opc = w & 0xFF;
        let rx = self.vec_use(xv, self.vs0) - V0;
        if yv == VNONE {
            let rd = self.vec_def(i) - V0;
            let s = self.vs1 - V0;
            if op == O_NEG {
                self.c.evex_rr(0x66, 1, 0xEF, false, s, s, s);
                self.c.evex_rr(pfx, mm, opc, ew, rd, s, rx);
            } else if op == O_NOT {
                // vpternlogd 0x33: NOT of the second operand.
                self.c.evex_rr(0x66, 3, 0x25, false, rd, rx, rx);
                self.c.byte(0x33);
            } else if op == O_FSQRT {
                self.c.evex_rr(pfx, mm, opc, ew, rd, 0, rx);
            } else {
                self.zmm_splat64(s, ast::pick(lt == T_F64, 0x8000000000000000u64, 0x8000000080000000u64));
                self.c.evex_rr(pfx, mm, opc, ew, rd, rx, s);
            }
            return;
        }
        let ry = self.vec_use(yv, self.vs1) - V0;
        // A loop's accumulator: the result takes the back edge's parameter register (`avx_reg`).
        let mut r = self.def_shared(i, xv);
        if r == NOREG {
            r = self.def_shared(i, yv);
        }
        if r == NOREG {
            r = self.vec_def(i);
        }
        self.c.evex_rr(pfx, mm, opc, ew, r - V0, rx, ry);
    }

    // zmm `r` = every 8-byte lane `x`: through r11, then `vpbroadcastq` (EVEX.512.66.0F38.W1 7C).
    fn zmm_splat64(self: &mut Self, r: u8, x: u64) {
        self.c.mov_ri(S1, x);
        self.c.evex_rr(0x66, 2, 0x7C, true, r, 0, S1);
    }

    // Vector constant `t` into a register for `i`: 0 by `pxor`, all ones by `pcmpeqd` (`vpternlogd` 0xFF
    // for 64 bytes), else a load of its words (`wconst_load`).
    fn wconst_reg(self: &mut Self, i: u32, t: Inst) {
        let b = self.cr.b();
        let mut zero = true;
        let mut ones = true;
        for k in 0..t.b {
            let w = b.words[(t.a + k) as usize];
            zero = zero && w == 0;
            ones = ones && w == ~0u64;
        }
        let nb = type_bytes(t.ty, 8);
        let rd = self.vec_def(i) - V0;
        // Every bit set: `vpternlogd` 0xFF on zmm registers and xmm16..xmm31, which `pcmpeqd` cannot write.
        if ones && (nb == 64 || rd >= 16) {
            self.c.vones(nb, rd);
            return;
        }
        if nb == 64 {
            if zero {
                self.c.evex_rr(0x66, 1, 0xEF, false, rd, rd, rd);
            } else {
                self.wconst_load(rd, t);
            }
            return;
        }
        if nb == 32 {
            if zero || ones {
                self.c.vex_rr(0x66, 1, ast::pick(zero, 0xEFu32, 0x76u32), false, true, rd, rd, rd);
            } else {
                self.wconst_load(rd, t);
            }
            return;
        }
        if zero || ones {
            self.c.sse_rr(0x66, ast::pick(zero, 0x0FEFu32, 0x0F76u32), rd, rd);
            return;
        }
        self.wconst_load(rd, t);
    }

    // xmm, ymm or zmm `rd` (its number in the file) = wide constant `t`, loaded from the body's constants
    // (`const_sym`).
    fn wconst_load(self: &mut Self, rd: u8, t: Inst) {
        let b = self.cr.b();
        let k = self.const_sym(b.words[t.a as usize..(t.a + t.b) as usize]);
        self.c.vload(type_bytes(t.ty, 8), rd, x::rip());
        self.reloc_rip(x::R_PC32, k, 0);
    }

    // ymm `r` = every 8-byte lane `x`: through r11 (`vmovq`), then `vpbroadcastq`.
    fn ymm_splat64(self: &mut Self, r: u8, x: u64) {
        self.c.mov_ri(S1, x);
        self.c.vex_rr(0x66, 1, 0x6E, true, false, r, 0, S1);
        self.c.vex_rr(0x66, 2, 0x59, false, true, r, 0, r);
    }

    // `vpermq` 0xD8 of ymm `r`: its 8-byte quarters in the order 0, 2, 1, 3, which puts the even lanes of
    // two in-lane unzips first.
    fn ymm_quarters(self: &mut Self, r: u8) {
        self.c.vex_rr(0x66, 3, 0x00, true, true, r, 0, r);
        self.c.byte(0xD8);
    }

    // Whether `v` is a vector constant its users read from the constant data (`lv::FOLD_VCMEM`).
    const fn vc_folded(self: &Self, v: Value) bool {
        return v != VNONE && (v & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[v as usize] && self.cr.b().insts[v as usize].op == O_WCONST;
    }

    // The constant data symbol of vector constant `v` (`const_sym`).
    fn vc_sym(self: &mut Self, v: Value) u32 {
        let t = self.cr.b().insts[v as usize];
        let b = self.cr.b();
        return self.const_sym(b.words[t.a as usize..(t.a + t.b) as usize]);
    }

    // `sse` of one register's width on `xv` and `yv` into a register that holds result `i`.
    fn sse_reg(self: &mut Self, w: u32, op: u8, lt: u8, i: u32, xv: Value, yv: Value) {
        let pfx = w >> 16;
        let opc = w & 0xFFFF;
        if op == O_NEG {
            let rb = self.vec_use(xv, self.vs1);
            let rd = self.vec_def(i);
            self.c.sse_rr(0x66, 0x0FEF, rd - V0, rd - V0);
            self.c.sse_rr(pfx, opc, rd - V0, rb - V0);
            return;
        }
        // With AVX the VEX form's three operands (`vaddps rd, rx, ry`, the first operand first, as the two-operand
        // form): no copy of the first operand, the result over either operand's register when it dies here.
        if self.avx && yv != VNONE && op != O_NOT && op != O_FNEG {
            self.vex_op(pfx, 1, opc & 0xFF, false, i, xv, yv);
            return;
        }
        let rx = self.vec_use(xv, self.vs0);
        if self.vc_folded(yv) {
            // The constant read from the constant data (`lv::FOLD_VCMEM`).
            let mut rd = self.def_shared(i, xv);
            if rd == NOREG {
                rd = self.def_over(i, xv, rx);
            }
            self.c.vmov(rd - V0, rx - V0);
            let k = self.vc_sym(yv);
            self.c.rm(pfx, opc, false, rd - V0, x::rip(), false);
            self.reloc_rip(x::R_PC32, k, 0);
            return;
        }
        let ry = if yv != VNONE {
            self.vec_use(yv, self.vs1)
        } else {
            NOREG
        };
        // The result over the register the first operand shares with it (`def_shared`) or frees
        // (`def_over`); of a commutative integer operation, over the second's when the result goes there
        // (`over_first`: the plan's register, a loop's accumulator), or when it alone dies here and the
        // result does not go over the first's.
        let comm = op == O_ADD || op == O_MUL || op == O_AND || op == O_OR || op == O_XOR;
        let mut rd = self.def_shared(i, xv);
        if rd == NOREG {
            rd = if comm && yv != VNONE && (self.over_first(i, yv, ry) || !self.over_first(i, xv, rx) && !self.dies_here(
                xv,
            ) && self.dies_here(yv)) {
                self.def_over(i, yv, ry)
            } else {
                self.def_over(i, xv, rx)
            };
        }
        if yv != VNONE && rd == ry && rd != rx {
            // The result's register holds the second operand.
            if comm {
                self.c.sse_rr(pfx, opc, rd - V0, rx - V0);
            } else {
                let s = self.tmp(true);
                self.c.vmov(s - V0, ry - V0);
                self.c.vmov(rd - V0, rx - V0);
                self.c.sse_rr(pfx, opc, rd - V0, s - V0);
            }
            return;
        }
        self.c.vmov(rd - V0, rx - V0);
        if op == O_NOT || op == O_FNEG {
            self.splat_const(self.vs1 - V0, op, lt);
            self.c.sse_rr(pfx, opc, rd - V0, self.vs1 - V0);
        } else if yv != VNONE {
            self.c.sse_rr(pfx, opc, rd - V0, ry - V0);
        } else {
            self.c.sse_rr(pfx, opc, rd - V0, rd - V0);
        }
    }

    // An xmm register for vector result `i`, which holds it: its home register (`plan_homes`), else a
    // free one (its home, a slot, comes when it spills).
    fn vec_def(self: &mut Self, i: u32) u8 {
        return self.def(i);
    }

    // Whether the body returns vector `v` whole in one xmm register and an xmm register holds it.
    const fn ret_in_vreg(self: &Self, v: Value) bool {
        return self.cr.va[self.cr.vx(v) as usize].reg != NOREG && self.cr.self_lay.whole_vreg(
            self.cr.self_lay.ret,
            self.cr.vt(v),
        );
    }

    // A binary16 conversion (`O_HTOF`, `O_FTOH`, F16C: `Package.half`): the encoding moved into the low
    // word of an xmm register, `vcvtph2ps`; or `vcvtps2ph` rounding to nearest even (immediate 0) into the
    // vector scratch register, then moved out.
    fn half_conv(self: &mut Self, i: u32, t: Inst) {
        if t.op == O_HTOF {
            let ra = self.reg(t.a);
            let rd = self.def(i) - V0;
            self.c.movd_to_x(4, rd, ra);
            self.c.vex_rr(0x66, 2, 0x13, false, false, rd, 0, rd);
            return;
        }
        let ra = self.reg(t.a) - V0;
        let rd = self.def(i);
        let s = self.vs0 - V0;
        self.c.vex_rr(0x66, 3, 0x1D, false, false, ra, 0, s);
        self.c.byte(0);
        self.c.movd_from_x(4, rd, s);
    }

    // Scalar `t.a` into every lane of vector `i` (SSE2): a float's register copied, then `unpcklpd` or
    // `shufps`; an integer moved in by `movd`/`movq`, then `punpcklqdq`, or for narrower lanes `punpcklbw`
    // (bytes) and `pshuflw` (halves) to fill the low dword, which `pshufd` copies. A vector wider than an
    // xmm register stores each lane.
    fn splat(self: &mut Self, i: u32, t: Inst) {
        let lt = lane_type(t.ty);
        let eb = type_bytes(lt, 8);
        if type_bytes(t.ty, 8) == 64 && self.in_reg(t.ty) {
            // AVX-512: `vbroadcastss`/`vbroadcastsd` of a float's register; `vpbroadcastb`/`w`/`d`/`q` of
            // an integer's general register (EVEX.512.66.0F38 18/19 and 7A/7B/7C).
            let rs = self.reg(t.a);
            let rd = self.vec_def(i) - V0;
            if is_float(lt) {
                self.c.evex_rr(0x66, 2, 0x18 + (lt == T_F64) as u32, lt == T_F64, rd, 0, rs - V0);
                return;
            }
            let ops: [u32; 4] = [0x7A, 0x7B, 0x7C, 0x7C];
            self.c.evex_rr(0x66, 2, unsafe ops[eb.trailing_zeros()], eb == 8, rd, 0, rs);
            return;
        }
        if type_bytes(t.ty, 8) == 32 && self.in_reg(t.ty) {
            // AVX2: `vbroadcastss`/`vbroadcastsd` of a float's register; an integer moved in (`vmovd`/
            // `vmovq`), then `vpbroadcastb`/`w`/`d`/`q`.
            let rs = self.reg(t.a);
            let rd = self.vec_def(i) - V0;
            if is_float(lt) {
                self.c.vex_rr(0x66, 2, 0x18 + (lt == T_F64) as u32, false, true, rd, 0, rs - V0);
                return;
            }
            let ops: [u32; 4] = [0x78, 0x79, 0x58, 0x59];
            self.c.vex_rr(0x66, 1, 0x6E, eb == 8, false, rd, 0, rs);
            self.c.vex_rr(0x66, 2, unsafe ops[eb.trailing_zeros()], false, true, rd, 0, rd);
            return;
        }
        if !in_vreg(t.ty) {
            let r = self.reg(t.a);
            let d = self.cr.mdef(i);
            for k in 0..lanes(t.ty) {
                self.st_lane(r, d, k, lt, false);
            }
            return;
        }
        if (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] {
            // A lane of a vector in a register (`lv::FOLD_LANE`): `pshufd` of its dwords, a 4-byte lane's
            // 4 times, an 8-byte lane's pair twice.
            let e = self.cr.b().insts[t.a as usize];
            let rv = self.vec_use(e.a, self.vs0);
            let rd = self.vec_def(i);
            let k = e.aux as u32;
            self.c.sse_rr(0x66, 0x0F70, rd - V0, rv - V0);
            self.c.byte(
                if eb == 4 {
                    (k * 0x55) as u8
                } else {
                    (k * 0xAA + 0x44) as u8
                },
            );
            return;
        }
        let rs = self.reg(t.a);
        if is_float(lt) {
            // Over the scalar's register when it dies here.
            let x = self.def_over(i, t.a, rs) - V0;
            self.c.vmov(x, rs - V0);
            if eb == 8 {
                self.c.sse_rr(0x66, 0x0F14, x, x);
            } else {
                self.c.sse_rr(0, 0x0FC6, x, x);
                self.c.byte(0);
            }
            return;
        }
        let x = self.vec_def(i) - V0;
        self.c.movd_to_x(ast::pick(eb == 8, 8u32, 4u32), x, rs);
        if eb == 8 {
            self.c.sse_rr(0x66, 0x0F6C, x, x);
            return;
        }
        if eb == 1 {
            self.c.sse_rr(0x66, 0x0F60, x, x);
        }
        if eb <= 2 {
            self.c.sse_rr(0xF2, 0x0F70, x, x);
            self.c.byte(0);
        }
        self.c.sse_rr(0x66, 0x0F70, x, x);
        self.c.byte(0);
    }

    // Vector `v` in an xmm register: its own, else loaded into `scratch`.
    fn vec_use(self: &mut Self, v: Value, scratch: u8) u8 {
        let r = self.cr.va[self.cr.vx(v) as usize].reg;
        if r != NOREG {
            self.cr.lock |= bit(r);
            return r;
        }
        let (base, off) = self.mloc(v);
        self.ld(self.cr.vt(v), scratch, x::at(base, off as i32));
        return scratch;
    }

    // `sync` of each operand in `ops` (VNONE: none).
    fn sync_ops(self: &mut Self, ops: &[Value; 4]) {
        for k in 0..4 {
            let v = unsafe ops[k];
            if v != VNONE {
                self.sync(v);
            }
        }
    }

    // Lane-wise comparison `t` into mask `i` (SSE2): `cmpps`/`cmppd`, its operands swapped for `ogt` and
    // `oge`; for integer lanes up to 4 bytes `pcmpeq` or `pcmpgt` (operands swapped for the less-than
    // conditions, an unsigned one over operands whose sign bits are flipped), then NOT for the conditions
    // whose negation it computes. 8-byte integer lanes and a vector outside an xmm register compare each
    // lane.
    fn vcmp(self: &mut Self, i: u32, t: Inst) {
        let vt = self.cr.vt(t.a);
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let c = t.aux;
        let fl = is_float(lt);
        let fswap = c == C_OGT || c == C_OGE;
        let imm: u32 = if c == C_OEQ {
            0
        } else if c == C_OLT || c == C_OGT {
            1
        } else if c == C_OLE || c == C_OGE {
            2
        } else {
            4
        };
        if self.in_reg(vt) && type_bytes(vt, 8) == 64 {
            self.zmm_cmp(i, t, vt);
            return;
        }
        if self.in_reg(vt) && self.avx && (type_bytes(vt, 8) == 32 || !fl && eb == 8) {
            let _ = self.avx_cmp(i, c, t.a, t.b, vt);
            return;
        }
        if in_vreg(vt) && (fl || eb < 8) {
            let _ = self.sse_mask(i, c, t.a, t.b);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let n = lanes(vt);
        if fl {
            let fa = self.tmp(true);
            let fb = self.tmp(true);
            let (xv, yv) = if fswap {
                (t.b, t.a)
            } else {
                (t.a, t.b)
            };
            for k in 0..n {
                self.ld_lane(fa, xv, k, lt, false, false);
                self.ld_lane(fb, yv, k, lt, false, false);
                self.c.sse_rr(0xF3 - (lt == T_F64) as u32, 0x0FC2, fa - V0, fb - V0);
                self.c.byte(imm);
                self.st_lane(fa, d, k, lt, false);
            }
            return;
        }
        let ml = lane_type(mask_type(vt));
        let sg = c >= C_SLT && c <= C_SGE;
        let xr = self.tmp(false);
        let yr = self.tmp(false);
        for k in 0..n {
            self.ld_lane(xr, t.a, k, lt, sg, false);
            self.ld_lane(yr, t.b, k, lt, sg, false);
            self.c.alu_rr(x::CMP, 8, xr, yr);
            self.c.setcc(icond(c), S1);
            self.c.ext(1, 4, false, S1, S1);
            self.c.unary(x::NEG, 8, S1);
            self.st_lane(S1, d, k, ml, false);
        }
    }

    // Lane comparison `c` (a `C_*` condition) of vectors `a` and `b` in xmm registers (float lanes, or
    // integer ones below 8 bytes) into the lane masks of vector `i`, else (`i` NONE) of a temporary register:
    // `cmpps`/`cmppd` (`gt` and `ge` swapped), `pcmpeq`/`pcmpgt` (an unsigned order with the sign bits
    // flipped; `ne`, `ge` and `le` inverted). A `ge` or `le` whose lanes' minimum is one instruction
    // (`lane_ext`: unsigned bytes and signed words, every lane with SSE4.1 or AVX) is that minimum and one
    // `pcmpeq` (`x <= y` is `min(x, y) == x`): no sign flip and no inversion. The register.
    fn sse_mask(self: &mut Self, i: u32, c: u16, a: Value, b: Value) u8 {
        let vt = self.cr.vt(a);
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let fl = is_float(lt);
        let fswap = c == C_OGT || c == C_OGE;
        let imm: u32 = if c == C_OEQ {
            0
        } else if c == C_OLT || c == C_OGT {
            1
        } else if c == C_OLE || c == C_OGE {
            2
        } else {
            4
        };
        let swap = if fl {
            fswap
        } else {
            c == C_SLT || c == C_SGE || c == C_ULT || c == C_UGE
        };
        let (xv, yv) = if swap {
            (b, a)
        } else {
            (a, b)
        };
        let rx = self.vec_use(xv, self.vs0);
        let mut ry = self.vec_use(yv, self.vs1);
        let rd = if i == NONE {
            self.tmp(true)
        } else {
            self.def_over(i, xv, rx)
        };
        if rd == ry && rd != rx {
            // The result's register holds the second operand, which the code reads after it writes it.
            let s = self.tmp(true);
            self.c.vmov(s - V0, ry - V0);
            ry = s;
        }
        if fl {
            self.c.vmov(rd - V0, rx - V0);
            self.c.sse_rr((lt == T_F64) as u32 * 0x66, 0x0FC2, rd - V0, ry - V0);
            self.c.byte(imm);
            return rd;
        }
        let sg = c == C_SGE || c == C_SLE;
        if (sg || c == C_UGE || c == C_ULE) && (self.avx || self.cpu.sse41 || eb == 1 && !sg || eb == 2 && sg) {
            // The operands are `x <= y` (a `ge` changed places). The minimum goes where `x` stays readable.
            let m = if rd == rx {
                self.tmp(true)
            } else {
                rd
            };
            self.c.vmov(m - V0, rx - V0);
            self.lane_ext(true, sg, eb * 8, false, m - V0, m - V0, ry - V0);
            let other = ast::pick(rd == rx, m, rx);
            self.c.sse_rr(0x66, 0x0F74 + eb.trailing_zeros() as u32, rd - V0, other - V0);
            return rd;
        }
        let eq = c == C_EQ || c == C_NE;
        let opc = 0x0F64 + eq as u32 * 0x10 + eb.trailing_zeros() as u32;
        if c >= C_ULT {
            // The sign bits flipped: an unsigned order is the signed one.
            let s = self.tmp(true);
            let sb = if eb == 1 {
                0x8080808080808080u64
            } else if eb == 2 {
                0x8000800080008000u64
            } else {
                0x8000000080000000u64
            };
            self.c.mov_ri(S1, sb);
            self.c.movd_to_x(8, s - V0, S1);
            self.c.sse_rr(0x66, 0x0F6C, s - V0, s - V0);
            self.c.vmov(rd - V0, rx - V0);
            self.c.sse_rr(0x66, 0x0FEF, rd - V0, s - V0);
            self.c.sse_rr(0x66, 0x0FEF, s - V0, ry - V0);
            self.c.sse_rr(0x66, opc, rd - V0, s - V0);
        } else {
            self.c.vmov(rd - V0, rx - V0);
            self.c.sse_rr(0x66, opc, rd - V0, ry - V0);
        }
        if c == C_NE || c == C_SGE || c == C_SLE || c == C_UGE || c == C_ULE {
            self.c.sse_rr(0x66, 0x0F76, self.vs1 - V0, self.vs1 - V0);
            self.c.sse_rr(0x66, 0x0FEF, rd - V0, self.vs1 - V0);
        }
        return rd;
    }

    // Lane test `c` (a comparison, or a float class test: NaN, infinite, finite, sign) of the vectors `ops`
    // in xmm registers (`nb` bytes of lanes of `lt`, signed `sg`) into bitmask `i` (bit k for lane k): the
    // lane masks (`sse_mask`; `nan` as unordered with itself, the magnitude against infinity), then
    // `movmskps`/`movmskpd`/`pmovmskb` (2-byte lanes packed to bytes first; the sign test reads the lanes'
    // sign bits alone), the bits past the lanes cleared.
    fn mask_reg(self: &mut Self, i: u32, c: u8, sg: bool, lt: u8, nb: u32, ops: &[Value; 4]) {
        let eb = type_bytes(lt, 8);
        let fl = is_float(lt);
        let pd = (lt == T_F64) as u32 * 0x66;
        let m = if c == core::SIMD_CMP_LT && sg && !fl && self.zero_vec(ops[1]) && lane_mask(
            self.cr.b(),
            ops[0],
            lv::MASK_DEPTH,
        ) {
            // The lanes of a lane mask below 0: the mask itself.
            self.vec_use(ops[0], self.vs0)
        } else if c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE {
            self.sse_mask(NONE, simd_cond(c, sg, fl), ops[0], ops[1])
        } else if c == core::SIMD_IS_SIGN_NEG {
            self.vec_use(ops[0], self.vs0)
        } else {
            let rx = self.vec_use(ops[0], self.vs0);
            let m = self.tmp(true);
            self.c.vmov(m - V0, rx - V0);
            if c == core::SIMD_IS_NAN {
                // cmpunordps x, x.
                self.c.sse_rr(pd, 0x0FC2, m - V0, rx - V0);
                self.c.byte(3);
            } else {
                // |x| (andps with every bit but the sign), then against infinity: `cmpltps` for finite,
                // `cmpeqps` for infinite.
                let s = self.vs1;
                let (ab, ib) = if pd != 0 {
                    (0x7FFFFFFFFFFFFFFFu64, 0x7FF0000000000000u64)
                } else {
                    (0x7FFFFFFF7FFFFFFFu64, 0x7F8000007F800000u64)
                };
                self.c.mov_ri(S1, ab);
                self.c.movd_to_x(8, s - V0, S1);
                self.c.sse_rr(0x66, 0x0F6C, s - V0, s - V0);
                self.c.sse_rr(0, 0x0F54, m - V0, s - V0);
                self.c.mov_ri(S1, ib);
                self.c.movd_to_x(8, s - V0, S1);
                self.c.sse_rr(0x66, 0x0F6C, s - V0, s - V0);
                self.c.sse_rr(pd, 0x0FC2, m - V0, s - V0);
                self.c.byte(ast::pick(c == core::SIMD_IS_FINITE, 1u32, 0u32));
            }
            m
        };
        let rd = self.def(i);
        if eb == 2 {
            // packsswb: each lane's mask to a byte.
            let s = self.vs1;
            self.c.vmov(s - V0, m - V0);
            self.c.sse_rr(0x66, 0x0F63, s - V0, s - V0);
            self.c.rr(0x66, 0x0FD7, false, rd, s - V0, false);
        } else if eb == 1 {
            self.c.rr(0x66, 0x0FD7, false, rd, m - V0, false);
        } else {
            self.c.rr(ast::pick(eb == 8, 0x66u32, 0u32), 0x0F50, false, rd, m - V0, false);
        }
        let n = nb / eb;
        let all = if eb == 2 {
            8u32
        } else {
            16 / eb
        };
        if n < all {
            self.c.alu_ri(x::AND, 4, rd, ((1u32 << n) - 1) as i32);
        }
        // A bit per lane and zeros above them, but the 8 lanes of 2 bytes packed twice, whose bits repeat
        // above the type's.
        if eb != 2 || n < all {
            self.cr.va.index_mut(i as usize).clean = true;
        }
    }

    // Lane choice `ops[1]` where bitmask `ops[0]` has the lane's bit, else `ops[2]` (vectors in xmm
    // registers, lanes of `lt`): the bitmask in every lane (bytes: its low byte in the low half, its high
    // byte in the high one), ANDed with each lane's bit and compared equal to it (`pcmpeq`; 8-byte lanes
    // compare their low dwords, copied to the high ones), then `y ^ ((x ^ y) & mask)`.
    fn choose_reg(self: &mut Self, i: u32, ops: &[Value; 4], lt: u8) {
        let eb = type_bytes(lt, 8);
        let rx = self.vec_use(ops[1], self.vs0);
        let ry = self.vec_use(ops[2], self.vs1);
        let rm = self.reg(ops[0]);
        let m = self.tmp(true);
        let w = self.tmp(true);
        let mv = m - V0;
        let wv = w - V0;
        self.c.movd_to_x(4, mv, rm);
        if eb == 1 {
            // punpcklbw, punpcklwd: each byte four times; pshufd 0x50: the low one in the low half.
            self.c.sse_rr(0x66, 0x0F60, mv, mv);
            self.c.sse_rr(0x66, 0x0F61, mv, mv);
            self.c.sse_rr(0x66, 0x0F70, mv, mv);
            self.c.byte(0x50);
        } else if eb == 2 {
            // pshuflw 0, then pshufd 0.
            self.c.sse_rr(0xF2, 0x0F70, mv, mv);
            self.c.byte(0);
            self.c.sse_rr(0x66, 0x0F70, mv, mv);
            self.c.byte(0);
        } else {
            self.c.sse_rr(0x66, 0x0F70, mv, mv);
            self.c.byte(0);
        }
        let (w0, w1) = if eb == 8 {
            (1u64, 2u64)
        } else if eb == 4 {
            (0x0000000200000001u64, 0x0000000800000004u64)
        } else if eb == 2 {
            (0x0008000400020001u64, 0x0080004000200010u64)
        } else {
            (0x8040201008040201u64, 0x8040201008040201u64)
        };
        // Each lane's bit: w0 low, w1 high (punpcklqdq of the two).
        self.c.mov_ri(S1, w0);
        self.c.movd_to_x(8, wv, S1);
        let s = self.tmp(true);
        self.c.mov_ri(S1, w1);
        self.c.movd_to_x(8, s - V0, S1);
        self.c.sse_rr(0x66, 0x0F6C, wv, s - V0);
        // pand, then pcmpeqb/w/d (8-byte lanes: pcmpeqd, then each low dword's result to its high one).
        self.c.sse_rr(0x66, 0x0FDB, mv, wv);
        let k = if eb == 8 {
            2u32
        } else {
            eb.trailing_zeros() as u32
        };
        self.c.sse_rr(0x66, 0x0F74 + k, mv, wv);
        if eb == 8 {
            self.c.sse_rr(0x66, 0x0F70, mv, mv);
            self.c.byte(0xA0);
        }
        let rd = self.vec_def(i);
        // rd = y ^ ((x ^ y) & mask).
        self.c.vmov(rd - V0, rx - V0);
        self.c.sse_rr(0x66, 0x0FEF, rd - V0, ry - V0);
        self.c.sse_rr(0x66, 0x0FDB, rd - V0, mv);
        self.c.sse_rr(0x66, 0x0FEF, rd - V0, ry - V0);
    }

    // Lane interleave `t` (`O_VZIPLO`, `O_VZIPHI`) into vector `i`: the unpack of the lanes' width (`punpckl*`,
    // `punpckh*`) on 16 bytes, with AVX its VEX form; on 8 the low unpack, whose high 8 bytes are the high
    // interleave (`psrldq`); on 32 (AVX2) the unpack within each 16-byte half after
    // `vpermq` 0xD8 put the operands' quarters 0, 2, 1, 3; a vector outside a register moves each lane.
    fn vzip(self: &mut Self, i: u32, t: Inst) {
        let lt = lane_type(t.ty);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(t.ty, 8);
        let hi = t.op == O_VZIPHI;
        // punpckl{bw,wd,dq,qdq}: 60, 61, 62, 6C; the high forms 68, 69, 6A, 6D.
        let mut opc: u32 = 0x6C;
        if eb < 8 {
            opc = 0x60 + eb.trailing_zeros() as u32;
        }
        // A vector of 8 bytes takes the low unpack of the registers' low halves: its first 8 bytes are
        // the low interleave, its last 8 the high one, shifted down below (PSRLDQ).
        if hi && nb != 8 {
            opc += ast::pick(eb == 8, 1u32, 8u32);
        }
        if nb == 32 && self.in_reg(t.ty) {
            let ra = self.vec_use(t.a, self.vs0);
            let rx = ra - V0;
            let ry = self.vec_use(t.b, self.vs1) - V0;
            let rd = self.def_over(i, t.a, ra) - V0;
            let s = self.tmp(true) - V0;
            // `b` first: the result's register may be `a`'s.
            self.c.vex_rr(0x66, 3, 0x00, true, true, s, 0, ry);
            self.c.byte(0xD8);
            self.c.vex_rr(0x66, 3, 0x00, true, true, rd, 0, rx);
            self.c.byte(0xD8);
            self.c.vex_rr(0x66, 1, opc, false, true, rd, rd, s);
            return;
        }
        if in_vreg(t.ty) {
            if self.avx && nb == 16 {
                self.vex_op(0x66, 1, opc, false, i, t.a, t.b);
                return;
            }
            let rx = self.vec_use(t.a, self.vs0);
            let ry = self.vec_use(t.b, self.vs1);
            let rd = self.def_over(i, t.a, rx);
            let mut y = ry;
            if rd == ry && rd != rx {
                // The result's register holds the second operand, which the code reads after it writes it.
                self.c.vmov(self.vs1 - V0, ry - V0);
                y = self.vs1;
            }
            self.c.vmov(rd - V0, rx - V0);
            self.c.sse_rr(0x66, 0x0F00 | opc, rd - V0, y - V0);
            if hi && nb == 8 {
                self.c.sse_rr(0x66, 0x0F73, 3, rd - V0);
                self.c.byte(8);
            }
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let n = lanes(t.ty);
        let h = if hi {
            n / 2
        } else {
            0
        };
        let x = self.tmp(false);
        for k in 0..n / 2 {
            self.ld_lane(x, t.a, h + k, lt, false, true);
            self.st_lane(x, d, 2 * k, lt, true);
            self.ld_lane(x, t.b, h + k, lt, false, true);
            self.st_lane(x, d, 2 * k + 1, lt, true);
        }
    }

    // Whether lane access `t` (`O_VEXTRACT`, `O_VINSERT`) has an SSE2 register form (`vlane`): a lane out
    // of an xmm register but a byte; an f32 into lane 0, an f64 into either lane, a 16-bit lane; with SSE4.1
    // a 4- or 8-byte integer lane (PINSRD, PINSRQ); a load that folds into lane 0 of zeros (`lv::FOLD_ZLANE`).
    const fn lane_reg(self: &Self, t: Inst) bool {
        if t.op == O_VEXTRACT {
            return in_vreg(self.cr.vt(t.a)) && type_bytes(t.ty, 8) >= 2;
        }
        let lt = lane_type(t.ty);
        let wide_int = self.cpu.sse41 && is_int(lt) && type_bytes(lt, 8) >= 4 && type_bytes(t.ty, 8) == 16;
        return in_vreg(t.ty) && (lt == T_F32 && t.aux == 0 || lt == T_F64 || type_bytes(lt, 8) == 2 || wide_int || self.ld_folded(
            t.b,
        ));
    }

    // Lane access `t` (lane `t.aux`) into `i`. Out of an xmm register (`lane_reg`): the lane moved to lane 0
    // by `pshufd`, then a float as it is, an integer by `movd`, `movq` or `pextrw`. Into one: the vector's
    // copy (none when it dies here), then `movss` or `movsd` (lane 0), `unpcklpd` (lane 1 of two), `pinsrw`,
    // `pinsrd` or `pinsrq` (SSE4.1). Else through memory: the lane's load, or the vector's bytes copied and
    // the lane stored.
    fn vlane(self: &mut Self, i: u32, t: Inst) {
        let k = t.aux as u32;
        let reg = self.lane_reg(t);
        if t.op == O_VEXTRACT {
            let lt = t.ty;
            let eb = type_bytes(lt, 8);
            if !reg {
                let rd = self.def(i);
                self.ld_lane(rd, t.a, k, lt, false, false);
                return;
            }
            let rv = self.vec_use(t.a, self.vs0) - V0;
            if eb == 2 {
                let rd = self.def(i);
                self.c.sse_rr(0x66, 0x0FC5, rd, rv);
                self.c.byte(k);
                return;
            }
            // pshufd: lane k (of 4 bytes, or the two of an 8-byte lane) to lane 0.
            let imm = if eb == 8 {
                2 * k | 2 * k + 1 << 2
            } else {
                k
            };
            if is_float(lt) {
                // Over the vector's register when it dies here: lane 0 is then its scalar view.
                let rd = self.def_over(i, t.a, rv + V0) - V0;
                if k == 0 {
                    self.c.vmov(rd, rv);
                } else {
                    self.c.sse_rr(0x66, 0x0F70, rd, rv);
                    self.c.byte(imm);
                }
                return;
            }
            let mut s = rv;
            if k != 0 {
                s = self.vs1 - V0;
                self.c.sse_rr(0x66, 0x0F70, s, rv);
                self.c.byte(imm);
            }
            let rd = self.def(i);
            self.c.movd_from_x(eb, rd, s);
            return;
        }
        let lt = lane_type(t.ty);
        let eb = type_bytes(lt, 8);
        if self.ld_folded(t.b) {
            // The lane's load into zeros (`lv::FOLD_ZLANE`): MOVSS or MOVQ from memory clears the other lanes.
            let l = self.cr.b().insts[t.b as usize];
            let mut rs: u32 = NONE;
            let mut radd: i64 = 0;
            let m = self.mem_at(l.a, l.c as i32, &mut rs, &mut radd);
            let rd = self.vec_def(i) - V0;
            self.c.vload(eb, rd, m);
            self.mem_rel(rs, radd);
            return;
        }
        if !reg {
            let (sb, so) = self.mloc(t.a);
            let rs = self.reg(t.b);
            let d = self.cr.mdef(i);
            self.copy_mem(x::RSP, d, sb, so, type_bytes(t.ty, 8));
            self.st_lane(rs, d, k, lt, false);
            return;
        }
        let mut rs = self.reg(t.b);
        let ra0 = self.vec_use(t.a, self.vs0);
        // A vector that dies here takes the lane in place (`def_over`).
        let rd = self.def_over(i, t.a, ra0) - V0;
        let ra = ra0 - V0;
        if is_float(lt) && rs - V0 == rd {
            // The scalar shares the result's register: kept in the second scratch across the copy.
            self.c.vmov(self.vs1 - V0, rd);
            rs = self.vs1;
        }
        if rd != ra {
            self.c.vmov(rd, ra);
        }
        if eb == 2 {
            self.c.sse_rr(0x66, 0x0FC4, rd, rs);
            self.c.byte(k);
        } else if is_int(lt) {
            // PINSRD (66 0F 3A 22 /r ib), PINSRQ with REX.W.
            self.c.rr(0x66, 0x0F3A22, eb == 8, rd, rs, false);
            self.c.byte(k);
        } else if lt == T_F32 {
            self.c.sse_rr(0xF3, 0x0F10, rd, rs - V0);
        } else if k == 0 {
            self.c.sse_rr(0xF2, 0x0F10, rd, rs - V0);
        } else {
            self.c.sse_rr(0x66, 0x0F14, rd, rs - V0);
        }
    }

    // Whether `v` is the unzip of two lane masks of 4-byte lanes in ymm registers (`vunzip`'s pack) whose one
    // reader is their truncation to bytes, the next instruction: the unzip leaves the quarters as its pack made them
    // (no `vpermq`), and the truncation's pack and one `vpermd` put the 16 bytes in order (`vconv_ymm`):
    // three shuffles for the four of the two operations apart.
    const fn mask_pair(self: &Self, v: Value) bool {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let b = self.cr.b();
        let t = b.insts[v as usize];
        if t.op != O_VUNZIP || t.aux != 0 || t.ty != vec_type(T_I16, 16) || !self.in_reg(t.ty) || self.cr.lv.count[v as usize] != 1 || !self.mask_view(
            t.a,
            2,
        ) || !self.mask_view(t.b, 2) {
            return false;
        }
        // The lowering makes the two one after the other; the one use is then in the unzip's block.
        let ut = b.insts[v as usize + 1];
        return ut.op == O_TRUNC && ut.a == v && ut.ty == vec_type(T_I8, 16) && self.conv_reg(ut);
    }

    // Whether vector `v` of `eb`-byte lanes is a lane mask of lanes twice as wide read as its own (a cast):
    // a saturating pack of the wide lanes narrows it.
    const fn mask_view(self: &Self, v: Value, eb: u32) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return false;
        }
        let t = self.cr.b().insts[v as usize];
        if t.op != O_BITCAST || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
            return false;
        }
        let wt = self.cr.vt(t.a);
        return is_vec(wt) && is_int(lane_type(wt)) && type_bytes(lane_type(wt), 8) == 2 * eb && lane_mask(
            self.cr.b(),
            t.a,
            lv::MASK_DEPTH,
        );
    }

    // xmm `rd` = the lanes of xmm `rx` then those of `ry`, each packed with saturation to `eb` bytes
    // (`packsswb`, `packssdw`).
    fn lane_pack(self: &mut Self, eb: u32, rd: u8, rx: u8, ry: u8) {
        let opc: u32 = ast::pick(eb == 1, 0x63, 0x6B);
        if self.avx {
            self.c.vex_rr(0x66, 1, opc, false, false, rd, rx, ry);
        } else if rd == ry && rd != rx {
            let s = self.tmp(true) - V0;
            self.c.vmov(s, ry);
            self.c.vmov(rd, rx);
            self.c.sse_rr(0x66, 0x0F00 | opc, rd, s);
        } else {
            self.c.vmov(rd, rx);
            self.c.sse_rr(0x66, 0x0F00 | opc, rd, ry);
        }
    }

    // The even lanes of `t.a ++ t.b` into vector `i` (the odd ones for `aux` 1): SHUFPS 0x88 (0xDD),
    // PUNPCKLQDQ (PUNPCKHQDQ); 1- and 2-byte lanes shifted into place, sign-extended and packed (the odd
    // ones only shifted down; lane masks of lanes twice as wide packed alone); a vector outside a register
    // moves each lane.
    fn vunzip(self: &mut Self, i: u32, t: Inst) {
        let lt = lane_type(t.ty);
        let eb = type_bytes(lt, 8);
        let n = lanes(t.ty);
        let odd = t.aux != 0;
        let sel: u32 = ast::pick(odd, 0xDD, 0x88);
        if type_bytes(t.ty, 8) == 64 && self.in_reg(t.ty) {
            // AVX-512: as AVX2 in each 16-byte block, which leaves the 8-byte quarters of the result's
            // first operand and second operand alternating; `vpermq` 0xD8 pairs them in each 32-byte half,
            // and `vshufi64x2` 0xD8 puts the blocks in the order 0, 2, 1, 3.
            let rx = self.vec_use(t.a, self.vs0) - V0;
            let ry = self.vec_use(t.b, self.vs1) - V0;
            let rd = self.vec_def(i) - V0;
            if eb == 4 {
                self.c.evex_rr(0, 1, 0xC6, false, rd, rx, ry);
                self.c.byte(sel);
            } else if eb == 8 {
                self.c.evex_rr(0x66, 1, 0x6C + odd as u32, true, rd, rx, ry);
            } else {
                let s = self.tmp(true) - V0;
                let sh: u32 = ast::pick(eb == 1, 0x71, 0x72);
                for (r, a) in [(rd, rx), (s, ry)] {
                    if odd {
                        self.c.evex_rr(0x66, 1, sh, false, 4, r, a);
                    } else {
                        self.c.evex_rr(0x66, 1, sh, false, 6, r, a);
                        self.c.byte(eb * 8);
                        self.c.evex_rr(0x66, 1, sh, false, 4, r, r);
                    }
                    self.c.byte(eb * 8);
                }
                self.c.evex_rr(0x66, 1, ast::pick(eb == 1, 0x63u32, 0x6Bu32), false, rd, rd, s);
            }
            self.c.evex_rr(0x66, 3, 0x00, true, rd, 0, rd);
            self.c.byte(0xD8);
            self.c.evex_rr(0x66, 3, 0x43, true, rd, rd, rd);
            self.c.byte(0xD8);
            return;
        }
        if type_bytes(t.ty, 8) == 32 && self.in_reg(t.ty) {
            // AVX2: the in-lane forms (`vshufps`, `vpunpcklqdq`, shifts and packs) unzip each 16-byte half;
            // `vpermq` then puts the halves' even lanes in order.
            let ra = self.vec_use(t.a, self.vs0);
            let rx = ra - V0;
            let ry = self.vec_use(t.b, self.vs1) - V0;
            let rd = self.def_over(i, t.a, ra) - V0;
            if eb == 4 {
                self.c.vex_rr(0, 1, 0xC6, false, true, rd, rx, ry);
                self.c.byte(sel);
            } else if eb == 8 {
                self.c.vex_rr(0x66, 1, 0x6C + odd as u32, false, true, rd, rx, ry);
            } else if self.mask_view(t.a, eb) && self.mask_view(t.b, eb) {
                // Lane masks of lanes twice as wide: the pack alone narrows them.
                self.c.vex_rr(0x66, 1, ast::pick(eb == 1, 0x63u32, 0x6Bu32), false, true, rd, rx, ry);
                // Its one reader packs again and orders the bytes itself (`mask_pair`).
                if self.mask_pair(i) {
                    return;
                }
            } else {
                let s = self.tmp(true) - V0;
                let sh: u32 = ast::pick(eb == 1, 0x71, 0x72);
                // `b` first: the result's register may be `a`'s, which `b` may share.
                for (r, a) in [(s, ry), (rd, rx)] {
                    if odd {
                        self.c.vex_rr(0x66, 1, sh, false, true, 4, r, a);
                    } else {
                        self.c.vex_rr(0x66, 1, sh, false, true, 6, r, a);
                        self.c.byte(eb * 8);
                        self.c.vex_rr(0x66, 1, sh, false, true, 4, r, r);
                    }
                    self.c.byte(eb * 8);
                }
                self.c.vex_rr(0x66, 1, ast::pick(eb == 1, 0x63u32, 0x6Bu32), false, true, rd, rd, s);
            }
            self.ymm_quarters(rd);
            return;
        }
        if in_vreg(t.ty) && type_bytes(t.ty, 8) == 16 {
            let rx = self.vec_use(t.a, self.vs0);
            let ry = self.vec_use(t.b, self.vs1);
            let rd = self.def_over(i, t.a, rx);
            if eb >= 4 {
                self.c.vmov(rd - V0, rx - V0);
                if eb == 4 {
                    self.c.sse_rr(0, 0x0FC6, rd - V0, ry - V0);
                    self.c.byte(sel);
                } else {
                    self.c.sse_rr(0x66, 0x0F6C + odd as u32, rd - V0, ry - V0);
                }
                return;
            }
            if self.mask_view(t.a, eb) && self.mask_view(t.b, eb) {
                // Lane masks of lanes twice as wide: the pack alone narrows them.
                self.lane_pack(eb, rd - V0, rx - V0, ry - V0);
                return;
            }
            // psllw/pslld and psraw/psrad by the lane's bits (66 0F 71/72 /6 and /4 ib), then the pack.
            let s = self.tmp(true);
            let sh: u32 = ast::pick(eb == 1, 0x0F71, 0x0F72);
            self.c.vmov(rd - V0, rx - V0);
            self.c.vmov(s - V0, ry - V0);
            for r in [rd, s] {
                if !odd {
                    self.c.sse_rr(0x66, sh, 6, r - V0);
                    self.c.byte(eb * 8);
                }
                self.c.sse_rr(0x66, sh, 4, r - V0);
                self.c.byte(eb * 8);
            }
            self.c.sse_rr(0x66, ast::pick(eb == 1, 0x0F63u32, 0x0F6Bu32), rd - V0, s - V0);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let xr = self.tmp(false);
        for k in 0..n {
            let j = 2 * k + t.aux as u32;
            if j < n {
                self.ld_lane(xr, t.a, j, lt, false, true);
            } else {
                self.ld_lane(xr, t.b, j - n, lt, false, true);
            }
            self.st_lane(xr, d, k, lt, true);
        }
    }

    // `vcmp` with AVX-512 of 64-byte vectors: `vcmpps`/`vcmppd` or `vpcmp[u]b`/`w`/`d`/`q` into k1, whose
    // bits `vpmovm2b`/`w`/`d`/`q` turn into lanes of all ones or zeros.
    fn zmm_cmp(self: &mut Self, i: u32, t: Inst, vt: u8) {
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let c = t.aux;
        let rx = self.vec_use(t.a, self.vs0) - V0;
        let ry = self.vec_use(t.b, self.vs1) - V0;
        let rd = self.vec_def(i) - V0;
        if is_float(lt) {
            // EQ_OQ, LT_OS, LE_OS, GT_OS, GE_OS, NEQ_UQ.
            let imm: u32 = if c == C_OEQ {
                0
            } else if c == C_OLT {
                1
            } else if c == C_OLE {
                2
            } else if c == C_OGT {
                0x0E
            } else if c == C_OGE {
                0x0D
            } else {
                4
            };
            let d = lt == T_F64;
            self.c.evex_rr(d as u32 * 0x66, 1, 0xC2, d, 1, rx, ry);
            self.c.byte(imm);
        } else {
            // EQ, LT, LE, NE, NLT, NLE.
            let imm: u32 = if c == C_EQ {
                0
            } else if c == C_NE {
                4
            } else if c == C_SLT || c == C_ULT {
                1
            } else if c == C_SLE || c == C_ULE {
                2
            } else if c == C_SGE || c == C_UGE {
                5
            } else {
                6
            };
            let opc = ast::pick(eb <= 2, 0x3Fu32, 0x1Fu32) - (c >= C_ULT) as u32;
            self.c.evex_rr(0x66, 3, opc, eb == 2 || eb == 8, 1, rx, ry);
            self.c.byte(imm);
        }
        let m = ast::pick(eb <= 2, 0x28u32, 0x38u32);
        self.c.evex_rr(0xF3, 2, m, eb == 2 || eb == 8, rd, 0, 1);
    }

    // `vcmp` with AVX2 (VEX.128 or VEX.256): as the SSE2 form, `vpcmpeqq`/`vpcmpgtq` for 8-byte lanes.
    fn avx_cmp(self: &mut Self, i: u32, c: u16, a: Value, b: Value, vt: u8) u8 {
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let l = type_bytes(vt, 8) == 32;
        let fl = is_float(lt);
        let swap = if fl {
            c == C_OGT || c == C_OGE
        } else {
            c == C_SLT || c == C_SGE || c == C_ULT || c == C_UGE
        };
        let (xv0, yv0) = if swap {
            (b, a)
        } else {
            (a, b)
        };
        // An operand load folded into the comparison (`lv::FOLD_VLDOP`, `lv::vcmp_second`) is the one read
        // in memory, the second: the first one of a condition that commutes changes places.
        let (xv, yv) = if self.ld_folded(xv0) {
            (yv0, xv0)
        } else {
            (xv0, yv0)
        };
        let mem = self.ld_folded(yv);
        let rx = self.vec_use(xv, self.vs0) - V0;
        let ry = if mem {
            0
        } else {
            self.vec_use(yv, self.vs1) - V0
        };
        let rd = if i == NONE {
            self.tmp(true)
        } else {
            self.vec_def(i)
        } - V0;
        let eq = c == C_EQ || c == C_NE;
        let (mm, opc) = if eb == 8 {
            (2u32, ast::pick(eq, 0x29u32, 0x37u32))
        } else {
            (1u32, ast::pick(eq, 0x74u32, 0x64u32) + eb.trailing_zeros() as u32)
        };
        let imm: u32 = if c == C_OEQ {
            0
        } else if c == C_OLT || c == C_OGT {
            1
        } else if c == C_OLE || c == C_OGE {
            2
        } else {
            4
        };
        let sg = c == C_SGE || c == C_SLE;
        if !fl && eb < 8 && (sg || c == C_UGE || c == C_ULE) {
            // The operands are `x <= y` (a `ge` changed places), which is `min(x, y) == x`: one minimum
            // (`pmin_code`) and one equality, no sign flip and no inversion.
            let o = self.vs1 - V0;
            let (em, eo) = pmin_code(sg, eb * 8);
            if mem {
                let ld = self.cr.b().insts[yv as usize];
                let mut rs: u32 = NONE;
                let mut radd: i64 = 0;
                let m = self.mem_at(ld.a, ld.c as i32, &mut rs, &mut radd);
                self.c.vex_rm(0x66, em, eo, false, l, o, rx, m);
                self.mem_rel(rs, radd);
            } else {
                self.c.vex_rr(0x66, em, eo, false, l, o, rx, ry);
            }
            self.c.vex_rr(0x66, 1, 0x74 + eb.trailing_zeros() as u32, false, l, rd, o, rx);
            return rd;
        }
        if mem {
            let ld = self.cr.b().insts[yv as usize];
            let mut rs: u32 = NONE;
            let mut radd: i64 = 0;
            let m = self.mem_at(ld.a, ld.c as i32, &mut rs, &mut radd);
            if fl {
                self.c.vex_rm((lt == T_F64) as u32 * 0x66, 1, 0xC2, false, l, rd, rx, m);
                self.c.byte(imm);
            } else {
                self.c.vex_rm(0x66, mm, opc, false, l, rd, rx, m);
            }
            // After the immediate: the relocation counts from the instruction's end.
            self.mem_rel(rs, radd);
        } else if fl {
            self.c.vex_rr((lt == T_F64) as u32 * 0x66, 1, 0xC2, false, l, rd, rx, ry);
            self.c.byte(imm);
        }
        if fl {
            return rd;
        }
        if c >= C_ULT {
            // The sign bits flipped: an unsigned order is the signed one.
            let s = self.tmp(true) - V0;
            let sb = if eb == 1 {
                0x8080808080808080u64
            } else if eb == 2 {
                0x8000800080008000u64
            } else if eb == 4 {
                0x8000000080000000u64
            } else {
                0x8000000000000000u64
            };
            self.ymm_splat64(s, sb);
            self.c.vex_rr(0x66, 1, 0xEF, false, l, rd, s, rx);
            self.c.vex_rr(0x66, 1, 0xEF, false, l, s, s, ry);
            self.c.vex_rr(0x66, mm, opc, false, l, rd, rd, s);
        } else if !mem {
            self.c.vex_rr(0x66, mm, opc, false, l, rd, rx, ry);
        }
        if c == C_NE || c == C_SGE || c == C_SLE || c == C_UGE || c == C_ULE {
            let o = self.vs1 - V0;
            self.c.vex_rr(0x66, 1, 0x76, false, l, o, o, o);
            self.c.vex_rr(0x66, 1, 0xEF, false, l, rd, rd, o);
        }
        return rd;
    }

    // `mask_reg` of a comparison of 32-byte vectors (AVX2): the lane masks (`avx_cmp`), then `vmovmskps`,
    // `vmovmskpd` or `vpmovmskb`; 2-byte lanes packed to bytes first, the halves' in order (`vextracti128`,
    // `vpacksswb`).
    fn ymm_mask(self: &mut Self, i: u32, c: u8, sg: bool, lt: u8, ops: &[Value; 4]) {
        let eb = type_bytes(lt, 8);
        let m = self.avx_cmp(NONE, simd_cond(c, sg, is_float(lt)), ops[0], ops[1], self.cr.vt(ops[0]));
        let rd = self.def(i);
        if eb == 2 {
            let s = self.vs1 - V0;
            self.c.vex_rr(0x66, 3, 0x39, false, true, m, 0, s);
            self.c.byte(1);
            self.c.vex_rr(0x66, 1, 0x63, false, false, m, m, s);
            self.c.vex_rr(0x66, 1, 0xD7, false, false, rd, 0, m);
        } else if eb == 1 {
            self.c.vex_rr(0x66, 1, 0xD7, false, true, rd, 0, m);
        } else {
            self.c.vex_rr(ast::pick(eb == 8, 0x66u32, 0u32), 1, 0x50, false, true, rd, 0, m);
        }
        // Each form writes a bit per lane and zeros above them.
        self.cr.va.index_mut(i as usize).clean = true;
    }

    // Lane select `t` into vector `i` of difference `d` (`x - y`) and the sum `x + y` in the even and the odd
    // lanes (`lv::FOLD_ADDSUB`): `addsubps` (F2 0F D0) or `addsubpd` (66 0F D0), with AVX the VEX form,
    // also of 32 bytes.
    fn addsub(self: &mut Self, i: u32, t: Inst, d: Inst) {
        let pfx: u32 = ast::pick(lane_type(t.ty) == T_F64, 0x66u32, 0xF2u32);
        let ymm = type_bytes(t.ty, 8) == 32;
        let rx = self.vec_use(d.a, self.vs0) - V0;
        let ry = self.vec_use(d.b, self.vs1) - V0;
        let rd = self.vec_def(i) - V0;
        if self.avx || ymm {
            self.c.vex_rr(pfx, 1, 0xD0, false, ymm, rd, rx, ry);
        } else if rd == ry && rd != rx {
            let s = self.tmp(true) - V0;
            self.c.vmov(s, rx);
            self.c.sse_rr(pfx, 0x0FD0, s, ry);
            self.c.vmov(rd, s);
        } else {
            if rd != rx {
                self.c.vmov(rd, rx);
            }
            self.c.sse_rr(pfx, 0x0FD0, rd, ry);
        }
    }

    // Lane select `t` into vector `i`: `c ^ ((b ^ c) & mask)` (SSE2), the inner part in a temporary when
    // `c` is in a register, so the result may take `c`'s (a loop's accumulator: `def_over`); a vector
    // outside an xmm register selects each lane's bits the same way.
    fn vsel(self: &mut Self, i: u32, t: Inst) {
        if type_bytes(t.ty, 8) == 64 && self.in_reg(t.ty) {
            // AVX-512: the mask copied into the result, then `vpternlogq` 0xCA (the first operand's bit
            // chooses the second's or the third's).
            let rm = self.vec_use(t.a, self.vs0);
            let rx = self.vec_use(t.b, self.vs1) - V0;
            let s = self.tmp(true);
            let ry = self.vec_use(t.c, s) - V0;
            let rd = self.vec_def(i);
            self.move_reg(t.ty, rd, rm);
            self.c.evex_rr(0x66, 3, 0x25, true, rd - V0, rx, ry);
            self.c.byte(0xCA);
            return;
        }
        // A zero side: the other side under the mask (`pand`) or under its complement (`pandn`).
        let zc = self.zero_vec(t.c);
        if (zc || self.zero_vec(t.b)) && (in_vreg(t.ty) || type_bytes(t.ty, 8) == 32 && self.in_reg(t.ty)) {
            let ymm = type_bytes(t.ty, 8) == 32;
            let rm = self.vec_use(t.a, self.vs0) - V0;
            let ro = self.vec_use(ast::pick(zc, t.b, t.c), self.vs1) - V0;
            let rd = self.vec_def(i) - V0;
            let opc: u32 = ast::pick(zc, 0xDB, 0xDF);
            if ymm || self.avx {
                self.c.vex_rr(0x66, 1, opc, false, ymm, rd, rm, ro);
            } else if rd == ro && !zc {
                let s = self.tmp(true) - V0;
                self.c.vmov(s, rm);
                self.c.sse_rr(0x66, 0x0F00 | opc, s, ro);
                self.c.vmov(rd, s);
            } else if rd == ro {
                self.c.sse_rr(0x66, 0x0FDB, rd, rm);
            } else {
                self.c.vmov(rd, rm);
                self.c.sse_rr(0x66, 0x0F00 | opc, rd, ro);
            }
            return;
        }
        // AVX, a lane mask (`lane_mask`): one blend, which takes `b` where the mask's top bit is set, of each
        // lane (`vblendvps`, `vblendvpd`: VEX.66.0F3A 4A, 4B) or of each byte (`vpblendvb`: 4C).
        let wide = type_bytes(t.ty, 8) == 32 && self.in_reg(t.ty);
        if (wide || self.avx && in_vreg(t.ty)) && lane_mask(self.cr.b(), t.a, lv::MASK_DEPTH) {
            let lt = lane_type(t.ty);
            let rm = self.vec_use(t.a, self.vs0) - V0;
            let rx = self.vec_use(t.b, self.vs1) - V0;
            let s = self.tmp(true);
            let ry = self.vec_use(t.c, s) - V0;
            let rd = self.vec_def(i) - V0;
            let opc: u32 = ast::pick(lt == T_F32, 0x4Au32, ast::pick(lt == T_F64, 0x4Bu32, 0x4Cu32));
            self.c.vex_rr(0x66, 3, opc, false, wide, rd, ry, rx);
            self.c.byte((rm as u32 & 15) << 4);
            return;
        }
        if type_bytes(t.ty, 8) == 32 && self.in_reg(t.ty) {
            let rm = self.vec_use(t.a, self.vs0) - V0;
            let rx = self.vec_use(t.b, self.vs1) - V0;
            let s = self.tmp(true);
            let ry = self.vec_use(t.c, s) - V0;
            if ry != s - V0 {
                let rd = self.def_over(i, t.c, ry + V0) - V0;
                self.c.vex_rr(0x66, 1, 0xEF, false, true, s - V0, rx, ry);
                self.c.vex_rr(0x66, 1, 0xDB, false, true, s - V0, s - V0, rm);
                self.c.vex_rr(0x66, 1, 0xEF, false, true, rd, ry, s - V0);
                return;
            }
            let rd = self.vec_def(i) - V0;
            self.c.vex_rr(0x66, 1, 0xEF, false, true, rd, rx, ry);
            self.c.vex_rr(0x66, 1, 0xDB, false, true, rd, rd, rm);
            self.c.vex_rr(0x66, 1, 0xEF, false, true, rd, rd, ry);
            return;
        }
        if in_vreg(t.ty) {
            let rm = self.vec_use(t.a, self.vs0);
            let rx = self.vec_use(t.b, self.vs1);
            let s = self.tmp(true);
            let ry = self.vec_use(t.c, s);
            if ry != s {
                let rd = self.def_over(i, t.c, ry);
                if rd == ry {
                    self.c.vmov(s - V0, rx - V0);
                    self.c.sse_rr(0x66, 0x0FEF, s - V0, ry - V0);
                    self.c.sse_rr(0x66, 0x0FDB, s - V0, rm - V0);
                    self.c.sse_rr(0x66, 0x0FEF, rd - V0, s - V0);
                    return;
                }
                self.c.vmov(rd - V0, rx - V0);
                self.c.sse_rr(0x66, 0x0FEF, rd - V0, ry - V0);
                self.c.sse_rr(0x66, 0x0FDB, rd - V0, rm - V0);
                self.c.sse_rr(0x66, 0x0FEF, rd - V0, ry - V0);
                return;
            }
            let rd = self.vec_def(i);
            self.c.vmov(rd - V0, rx - V0);
            self.c.sse_rr(0x66, 0x0FEF, rd - V0, ry - V0);
            self.c.sse_rr(0x66, 0x0FDB, rd - V0, rm - V0);
            self.c.sse_rr(0x66, 0x0FEF, rd - V0, ry - V0);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        self.sync(t.c);
        let d = self.cr.mdef(i);
        let lt = lane_type(t.ty);
        let m = self.tmp(false);
        let xr = self.tmp(false);
        for k in 0..lanes(t.ty) {
            self.ld_lane(m, t.a, k, lt, false, true);
            self.ld_lane(xr, t.b, k, lt, false, true);
            self.ld_lane(S1, t.c, k, lt, false, true);
            self.c.alu_rr(x::XOR, 8, xr, S1);
            self.c.alu_rr(x::AND, 8, xr, m);
            self.c.alu_rr(x::XOR, 8, xr, S1);
            self.st_lane(xr, d, k, lt, true);
        }
    }

    // xmm `r` = every lane of `lt` holding the constant of `op`: all ones for `not`, the sign bit for
    // `fneg`.
    fn splat_const(self: &mut Self, r: u8, op: u8, lt: u8) {
        if op == O_NOT {
            self.c.sse_rr(0x66, 0x0F76, r, r);
            return;
        }
        let sb = ast::pick(lt == T_F64, 0x8000000000000000u64, 0x8000000080000000u64);
        self.c.mov_ri(S1, sb);
        self.c.movd_to_x(8, r, S1);
        self.c.sse_rr(0x66, 0x0F6C, r, r);
    }

    // `mk` |= 1 << `k` when condition `cc` holds, through r11.
    fn mask_bit(self: &mut Self, mk: u8, cc: u32, k: u32) {
        self.c.setcc(cc, S1);
        self.mask_lane(mk, k);
    }

    // `fr` |= 1 when condition `cc` holds, through r11 (a lane's failure).
    fn fail_if(self: &mut Self, fr: u8, cc: u32) {
        self.c.setcc(cc, S1);
        self.c.ext(1, 4, false, S1, S1);
        self.c.alu_rr(x::OR, 4, fr, S1);
    }

    // Vector arithmetic: O_ADD .. O_NOT, O_FADD .. O_FNEG and O_FSQRT on vectors.
    fn vec_arith(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        let lt = lane_type(t.ty);
        let n = lanes(t.ty);
        let nb = type_bytes(t.ty, 8);
        let mut un = false;
        let w = sse_of_op(op, lt, &mut un);
        let y = ast::pick(un, VNONE, t.b);
        let div = op >= O_SDIV && op <= O_UREM;
        let sh = op == O_SHL || op == O_LSHR || op == O_ASHR;
        if div {
            self.vacate(x::RAX);
            self.vacate(x::RDX);
        }
        let k = self.cr.lv.vshimm(self.cr.b(), t);
        if k != NONE {
            // `psll`, `psrl`, `psra` by an immediate (66 0F 71, 72, 73 by the lanes' bytes; /6, /2, /4).
            let eb = type_bytes(lt, 8);
            let opc: u32 = if eb == 2 {
                0x71
            } else if eb == 4 {
                0x72
            } else {
                0x73
            };
            let dg: u8 = if op == O_SHL {
                6
            } else if op == O_LSHR {
                2
            } else {
                4
            };
            let rx = self.vec_use(t.a, self.vs0);
            if self.avx {
                let rd = self.vec_def(i) - V0;
                self.c.vex_rr(0x66, 1, opc, false, nb == 32, dg, rd, rx - V0);
            } else {
                let rd = self.def_over(i, t.a, rx) - V0;
                self.c.vmov(rd, rx - V0);
                self.c.sse_rr(0x66, 0x0F00 | opc, dg, rd);
            }
            self.c.byte(k);
            return true;
        }
        if self.shift_reg(t) {
            // AVX2: `vpsllv`, `vpsrlv`, `vpsrav` (VEX.66.0F38 47, 45, 46) shift each lane by its own amount.
            let rx = self.vec_use(t.a, self.vs0) - V0;
            let ry = self.vec_use(t.b, self.vs1) - V0;
            let rd = self.vec_def(i) - V0;
            let opc: u32 = if op == O_SHL {
                0x47
            } else if op == O_LSHR {
                0x45
            } else {
                0x46
            };
            self.c.vex_rr(0x66, 2, opc, type_bytes(lt, 8) == 8, nb == 32, rd, rx, ry);
            return true;
        }
        if sh {
            self.vacate(x::RCX);
        }
        if w != NONE && in_vreg(t.ty) {
            self.sse_reg(w, op, lt, i, t.a, y);
            return true;
        }
        if op == O_MUL && type_bytes(lt, 8) == 4 && nb == 16 && in_vreg(t.ty) {
            self.mul_lanes32(i, t);
            return true;
        }
        if (op == O_MULHS || op == O_MULHU) && type_bytes(lt, 8) == 4 && self.in_reg(t.ty) {
            self.mulh_lanes32(i, t, nb);
            return true;
        }
        if nb == 32 && self.in_reg(t.ty) && avx_of_op(op, lt) != NONE {
            self.avx_reg(avx_of_op(op, lt), op, lt, i, t.a, y);
            return true;
        }
        if nb == 64 && self.in_reg(t.ty) && evex_of_op(op, lt) != NONE {
            self.zmm_reg(evex_of_op(op, lt), op, lt, i, t.a, y);
            return true;
        }
        self.sync(t.a);
        if y != VNONE {
            self.sync(y);
        }
        let d = self.cr.mdef(i);
        if w != NONE && nb >= 8 {
            self.sse(w, op, lt, d, t.a, y, nb);
            return true;
        }
        if is_float(lt) {
            let dd = lt == T_F64;
            let fa = self.tmp(true);
            let fb = self.tmp(true);
            for k in 0..n {
                self.ld_lane(fa, t.a, k, lt, false, false);
                if op == O_FNEG {
                    self.fsign(dd, false, fa);
                } else if op == O_FSQRT {
                    self.c.sse_rr(fpfx(dd), 0x0F51, fa - V0, fa - V0);
                } else {
                    self.ld_lane(fb, t.b, k, lt, false, false);
                    self.c.sse_rr(fpfx(dd), fop(op), fa - V0, fb - V0);
                }
                self.st_lane(fa, d, k, lt, false);
            }
            return true;
        }
        let sg = op == O_ASHR || op == O_SDIV || op == O_SREM || op == O_MULHS;
        let xr = self.tmp(false);
        let yr = if sh {
            x::RCX
        } else {
            self.tmp(false)
        };
        for k in 0..n {
            self.ld_lane(xr, t.a, k, lt, sg, false);
            if !un {
                self.ld_lane(yr, t.b, k, lt, sg, false);
            }
            if op == O_MULHS || op == O_MULHU {
                // The extended lanes' 64-bit product, shifted down by the lane's bits.
                self.c.imul_rr(8, xr, yr);
                self.c.shift_ri(ast::pick(sg, x::SAR, x::SHR), 8, xr, type_bits(lt, 8));
            } else {
                self.int_lane(op, xr, yr);
            }
            self.st_lane(xr, d, k, lt, false);
        }
        return true;
    }

    // The high halves of the products of the 32-bit lanes of vectors `t.a` and `t.b` (`O_MULHS`,
    // `O_MULHU`, `nb` bytes in registers) into `i`: the even lanes' 64-bit products (`pmuludq`, signed
    // `pmuldq` from SSE4.1) and the odd lanes' (both operands' odd lanes moved down first; `t.b`'s own when
    // its lanes are all one value, a splat), merged: the even products shifted down 32 and `vpblendd` (AVX2),
    // or under SSE `pshufd` of the even products' high halves and `pblendw` of the odd ones' (SSE4.1), else
    // both `pshufd` to the low lanes and `punpckldq`. Signed without SSE4.1: the unsigned high product less
    // each operand where the other is negative.
    fn mulh_lanes32(self: &mut Self, i: u32, t: Inst, nb: u32) {
        let sg = t.op == O_MULHS;
        let b = self.cr.b();
        let same = (t.b & (VPARAM | VFLAG)) == 0 && b.insts[t.b as usize].op == O_SPLAT || splat_of(b, t.b).is_some();
        let rx = self.vec_use(t.a, self.vs0) - V0;
        let ry = self.vec_use(t.b, self.vs1) - V0;
        let e = self.tmp(true) - V0;
        let ao = self.tmp(true) - V0;
        let bo = if same && nb != 64 {
            ry
        } else {
            self.tmp(true) - V0
        };
        if nb == 64 {
            // EVEX.512.66: `vpmuldq` (0F38.W1 28), `vpmuludq` (0F.W1 F4), `vpsrlq` (0F.W1 73 /2), `vpandq`,
            // `vporq` (0F.W1 DB, EB).
            let (mm, opc) = if sg {
                (2u32, 0x28u32)
            } else {
                (1u32, 0xF4u32)
            };
            self.c.evex_rr(0x66, mm, opc, true, e, rx, ry);
            self.c.evex_rr(0x66, 1, 0x73, true, 2, e, e);
            self.c.byte(32);
            self.c.evex_rr(0x66, 1, 0x73, true, 2, ao, rx);
            self.c.byte(32);
            let yo = if same {
                ry
            } else {
                self.c.evex_rr(0x66, 1, 0x73, true, 2, bo, ry);
                self.c.byte(32);
                bo
            };
            self.c.evex_rr(0x66, mm, opc, true, ao, ao, yo);
            self.zmm_splat64(bo, 0xFFFFFFFF00000000);
            self.c.evex_rr(0x66, 1, 0xDB, true, ao, ao, bo);
            let rd = self.vec_def(i) - V0;
            self.c.evex_rr(0x66, 1, 0xEB, true, rd, ao, e);
            return;
        }
        if self.avx {
            // VEX: `vpmuldq` (66.0F38 28) or `vpmuludq` (66.0F F4), `vpsrlq` (66.0F 73 /2), `vpblendd`
            // (66.0F3A.W0 02) of the odd lanes.
            let l = nb == 32;
            let (mm, opc) = if sg {
                (2u32, 0x28u32)
            } else {
                (1u32, 0xF4u32)
            };
            self.c.vex_rr(0x66, mm, opc, false, l, e, rx, ry);
            self.c.vex_rr(0x66, 1, 0x73, false, l, 2, e, e);
            self.c.byte(32);
            self.c.vex_rr(0x66, 1, 0x73, false, l, 2, ao, rx);
            self.c.byte(32);
            if !same {
                self.c.vex_rr(0x66, 1, 0x73, false, l, 2, bo, ry);
                self.c.byte(32);
            }
            self.c.vex_rr(0x66, mm, opc, false, l, ao, ao, bo);
            let rd = self.vec_def(i) - V0;
            self.c.vex_rr(0x66, 3, 0x02, false, l, rd, e, ao);
            self.c.byte(0xAA);
            return;
        }
        // SSE: `pshufd` (66 0F 70) [1, 1, 3, 3] moves the odd lanes down, `pmuldq` (66 0F 38 28) or `pmuludq`
        // (66 0F F4) multiplies, `pblendw` (66 0F 3A 0E) or `pshufd` [1, 3, 2, 3] and `punpckldq` (66 0F 62)
        // merge.
        let sse41 = self.cpu.sse41;
        let smul = sg && sse41;
        let mo = ast::pick(smul, 0x0F3828u32, 0x0FF4);
        self.c.sse_rr(0x66, 0x0F70, ao, rx);
        self.c.byte(0xF5);
        if !same {
            self.c.sse_rr(0x66, 0x0F70, bo, ry);
            self.c.byte(0xF5);
        }
        self.c.sse_rr(0x66, mo, ao, bo);
        // Over `t.a` when it dies here and no correction reads it after.
        let rd = if sg && !smul {
            self.vec_def(i)
        } else {
            self.def_over(i, t.a, rx + V0)
        } - V0;
        self.c.vmov(rd, rx);
        self.c.sse_rr(0x66, mo, rd, ry);
        if sse41 {
            self.c.sse_rr(0x66, 0x0F70, rd, rd);
            self.c.byte(0xF5);
            self.c.sse_rr(0x66, 0x0F3A0E, rd, ao);
            self.c.byte(0xCC);
        } else {
            self.c.sse_rr(0x66, 0x0F70, rd, rd);
            self.c.byte(0xED);
            self.c.sse_rr(0x66, 0x0F70, ao, ao);
            self.c.byte(0xED);
            self.c.sse_rr(0x66, 0x0F62, rd, ao);
        }
        if sg && !smul {
            // Less `b` where `a` is negative (`psrad` 66 0F 72 /4 by 31, `pand`, `psubd` 66 0F FA), and
            // `a` where `b` is.
            self.c.vmov(e, rx);
            self.c.sse_rr(0x66, 0x0F72, 4, e);
            self.c.byte(31);
            self.c.sse_rr(0x66, 0x0FDB, e, ry);
            self.c.sse_rr(0x66, 0x0FFA, rd, e);
            self.c.vmov(e, ry);
            self.c.sse_rr(0x66, 0x0F72, 4, e);
            self.c.byte(31);
            self.c.sse_rr(0x66, 0x0FDB, e, rx);
            self.c.sse_rr(0x66, 0x0FFA, rd, e);
        }
    }

    // Product `i` (`t`) of two 16-byte vectors of 32-bit lanes in xmm registers: `vpmulld` with AVX2,
    // `pmulld` with SSE4.1; else (SSE2 has no such product) the even lanes' 64-bit products (`pmuludq`),
    // the odd lanes' after `pshufd` moves them down, and the low halves of both interleaved (`pshufd`,
    // `punpckldq`; clang's lowering).
    // The odd lanes take the vector scratch registers the operands leave (a register of its own only when
    // both hold operands): `ta` from the start, `tb` once the operands are read but `y` (which it may
    // overwrite in its scratch register, its last read).
    fn mul_lanes32(self: &mut Self, i: u32, t: Inst) {
        if self.vc_folded(t.b) || self.ld_folded(t.b) {
            // The second operand in memory (`lv::FOLD_VMUL`, with SSE4.1): the constant data or the load's.
            let rx = self.vec_use(t.a, self.vs0);
            let mut rs: u32 = NONE;
            let mut radd: i64 = 0;
            let m = if self.vc_folded(t.b) {
                rs = self.vc_sym(t.b);
                x::rip()
            } else {
                let lt = self.cr.b().insts[t.b as usize];
                self.mem_at(lt.a, lt.c as i32, &mut rs, &mut radd)
            };
            let mut rd = self.def_shared(i, t.a);
            if rd == NOREG {
                rd = self.def_over(i, t.a, rx);
            }
            if self.avx {
                self.c.vex_rm(0x66, 2, 0x40, false, false, rd - V0, rx - V0, m);
            } else {
                self.c.vmov(rd - V0, rx - V0);
                self.c.rm(0x66, 0x0F3840, false, rd - V0, m, false);
            }
            if self.vc_folded(t.b) {
                self.reloc_rip(x::R_PC32, rs, 0);
            } else {
                self.mem_rel(rs, radd);
            }
            return;
        }
        let rx = self.vec_use(t.a, self.vs0) - V0;
        let ry = self.vec_use(t.b, self.vs1) - V0;
        if self.avx {
            let rd = self.vec_def(i) - V0;
            self.c.vex_rr(0x66, 2, 0x40, false, false, rd, rx, ry);
            return;
        }
        if self.cpu.sse41 {
            // `pmulld` (66 0F 38 40), over `t.a` when it dies here.
            let rd = self.def_over(i, t.a, rx + V0) - V0;
            self.c.vmov(rd, rx);
            self.c.sse_rr(0x66, 0x0F3840, rd, ry);
            return;
        }
        let (s0, s1) = (self.vs0 - V0, self.vs1 - V0);
        let ta = if rx != s0 && ry != s0 {
            s0
        } else if rx != s1 && ry != s1 {
            s1
        } else {
            self.tmp(true) - V0
        };
        let tb = if ry == s0 || ry == s1 {
            ry
        } else if ta != s0 {
            s0
        } else {
            s1
        };
        self.c.sse_rr(0x66, 0x0F70, ta, rx);
        self.c.byte(0xF5);
        let rd = self.def_pass(i, t.a) - V0;
        self.c.vmov(rd, rx);
        self.c.sse_rr(0x66, 0x0FF4, rd, ry);
        // A multiplier of one value in every lane (a splat) has its odd lanes in its even ones already.
        let b = self.cr.b();
        let splat = (t.b & (VPARAM | VFLAG)) == 0 && (b.insts[t.b as usize].op == O_SPLAT || splat_of(b, t.b).is_some());
        if splat {
            self.c.sse_rr(0x66, 0x0FF4, ta, ry);
        } else {
            self.c.sse_rr(0x66, 0x0F70, tb, ry);
            self.c.byte(0xF5);
            self.c.sse_rr(0x66, 0x0FF4, ta, tb);
        }
        self.c.sse_rr(0x66, 0x0F70, rd, rd);
        self.c.byte(0xE8);
        self.c.sse_rr(0x66, 0x0F70, ta, ta);
        self.c.byte(0xE8);
        self.c.sse_rr(0x66, 0x0F62, rd, ta);
    }

    // `xr` = `xr` op `yr` on 64-bit registers (integer LIR operation `op`): a division through rdx:rax and
    // a shift by cl (`yr` is rcx), which the caller vacated.
    fn int_lane(self: &mut Self, op: u8, xr: u8, yr: u8) {
        if op == O_ADD || op == O_SUB || op == O_AND || op == O_OR || op == O_XOR {
            self.c.alu_rr(alu_of(op), 8, xr, yr);
        } else if op == O_MUL {
            self.c.imul_rr(8, xr, yr);
        } else if op >= O_SDIV && op <= O_UREM {
            let sgn = op == O_SDIV || op == O_SREM;
            self.c.mov_rr(8, x::RAX, xr);
            if sgn {
                self.c.cqo(8);
            } else {
                self.c.alu_rr(x::XOR, 4, x::RDX, x::RDX);
            }
            self.c.unary(ast::pick(sgn, x::IDIV, x::DIV), 8, yr);
            self.c.mov_rr(8, xr, ast::pick(op == O_SDIV || op == O_UDIV, x::RAX, x::RDX));
        } else if op == O_SHL || op == O_LSHR || op == O_ASHR {
            assert(yr == x::RCX, "x64gen: a lane shift count outside rcx");
            self.c.shift_cl(
                if op == O_SHL {
                    x::SHL
                } else if op == O_LSHR {
                    x::SHR
                } else {
                    x::SAR
                },
                8,
                xr,
            );
        } else if op == O_NEG {
            self.c.unary(x::NEG, 8, xr);
        } else {
            self.c.unary(x::NOT, 8, xr);
        }
    }

    // A lane-wise conversion of vector `v` (lanes of `fl`, signed `fs`) to the lanes of `tl` (signed `ts`)
    // into the slot of instruction `i`; a float to an integer saturates unless `unchecked`.
    fn vec_conv(self: &mut Self, i: u32, v: Value, fl: u8, fs: bool, tl: u8, ts: bool, unchecked: bool) {
        let n = lanes(self.cr.vt(v));
        let d = self.cr.mdef(i);
        let fa = self.tmp(true);
        let xr = self.tmp(false);
        let tb = type_bits(tl, 8);
        for k in 0..n {
            if is_float(fl) {
                self.ld_lane(fa, v, k, fl, false, false);
            } else {
                self.ld_lane(xr, v, k, fl, fs, false);
            }
            if is_float(fl) && is_float(tl) {
                if fl != tl {
                    self.c.sse_rr(ast::pick(fl == T_F32, 0xF3u32, 0xF2u32), 0x0F5A, fa - V0, fa - V0);
                }
                self.st_lane(fa, d, k, tl, false);
            } else if is_float(tl) {
                if !fs && type_bits(fl, 8) == 64 {
                    self.u2f(tl == T_F64, fa, xr);
                } else {
                    self.c.cvtsi2f(tl == T_F64, 8, fa - V0, xr);
                }
                self.st_lane(fa, d, k, tl, false);
            } else if is_float(fl) {
                self.f2i(fl == T_F64, ts, tb, !unchecked, xr, fa);
                self.st_lane(xr, d, k, tl, false);
            } else {
                self.st_lane(xr, d, k, tl, false);
            }
        }
    }

    // Whether vector shift `t` has an AVX2 form in registers (`vec_arith`): lanes of 4 or 8 bytes, but an
    // arithmetic shift of 8-byte lanes.
    const fn shift_reg(self: &Self, t: Inst) bool {
        let eb = type_bytes(lane_type(t.ty), 8);
        return self.avx && is_vec(t.ty) && (t.op == O_SHL || t.op == O_LSHR || t.op == O_ASHR && eb == 4) && (eb == 4 || eb == 8) && type_bytes(
            t.ty,
            8,
        ) <= 32 && self.in_reg(t.ty);
    }

    // Whether vector conversion `t` has a form in vector registers (`vconv_reg`): an integer to twice or
    // half its width, i32 to f32 and back, f32 to f64 and back; SSE2 for vectors of 8 or 16 bytes, AVX2
    // when one is of 32, which also widens 8 bytes to 32 bytes of 4-byte lanes.
    const fn conv_reg(self: &Self, t: Inst) bool {
        let op = t.op;
        if !is_vec(t.ty) || op < O_SEXT || op > O_UITOFP {
            return false;
        }
        let ft = self.cr.vt(t.a);
        let wide = self.avx && type_bytes(t.ty, 8) <= 32 && type_bytes(ft, 8) <= 32 && type_bytes(t.ty, 8) + type_bytes(
            ft,
            8,
        ) >= 48;
        let quad = self.avx && type_bytes(t.ty, 8) == 32 && type_bytes(ft, 8) == 8;
        if !(in_vreg(t.ty) && in_vreg(ft)) && !wide && !quad {
            return false;
        }
        let fl = lane_type(self.cr.vt(t.a));
        let tl = lane_type(t.ty);
        let fb = type_bytes(fl, 8);
        let tb = type_bytes(tl, 8);
        return (op == O_SEXT || op == O_ZEXT) && is_int(fl) && (tb == 2 * fb || quad && tb == 4 * fb) || op == O_TRUNC && is_int(
            fl,
        ) && fb == 2 * tb || op == O_SITOFP && fl == T_I32 && tl == T_F32 || op == O_FPTOSI && fl == T_F32 && tl == T_I32 || op == O_FPEXT && fl == T_F32 && tl == T_F64 || op == O_FPTRUNC && fl == T_F64 && tl == T_F32;
    }

    // Vector conversion `t` (`conv_reg`) in xmm registers. An integer widens from its low half through
    // `punpckl` with zeros or its sign (`pcmpgt` against 0), and narrows through `pshufd` (64-bit lanes) or
    // a shift of each lane's low half to its top and back with its sign, then a signed pack, which is then
    // exact; i32 and f32 through `cvtdq2ps` and `cvttps2dq`, f32 and f64 through `cvtps2pd` and `cvtpd2ps`.
    // A float to an integer saturates unless unchecked: a lane at or above 2^31 (`cmpleps`) flips the
    // indefinite 0x80000000 to 0x7FFFFFFF, a NaN lane (`cmpordps`) is 0.
    fn vconv_reg(self: &mut Self, i: u32, t: Inst) {
        let op = t.op;
        let fb = type_bytes(lane_type(self.cr.vt(t.a)), 8);
        let tb = type_bytes(lane_type(t.ty), 8);
        let rx = self.vec_use(t.a, self.vs0) - V0;
        let rd = self.vec_def(i) - V0;
        let lg = fb.trailing_zeros() as u32;
        if type_bytes(t.ty, 8) == 32 || type_bytes(self.cr.vt(t.a), 8) == 32 {
            self.vconv_ymm(t, fb, tb, rd, rx);
            return;
        }
        if op == O_SEXT && lane_mask(self.cr.b(), t.a, lv::MASK_DEPTH) {
            // A mask's lanes are all ones or 0: each lane beside itself (`punpckl`).
            self.c.vmov(rd, rx);
            self.c.sse_rr(0x66, 0x0F60 + lg, rd, rd);
        } else if (op == O_SEXT || op == O_ZEXT) && self.cpu.sse41 {
            // SSE4.1 `pmovsx`, `pmovzx` (66 0F38 20 bw, 21 bd, 22 bq, 23 wd, 24 wq, 25 dq; + 0x10 for zeros).
            let base: u32 = if fb == 1 {
                0x20 + tb.trailing_zeros() as u32 - 1
            } else if fb == 2 {
                0x23 + tb.trailing_zeros() as u32 - 2
            } else {
                0x25
            };
            let z: u32 = ast::pick(op == O_ZEXT, 0x10, 0);
            self.c.sse_rr(0x66, 0x0F3800 + base + z, rd, rx);
        } else if op == O_SEXT || op == O_ZEXT {
            let s = self.tmp(true) - V0;
            self.c.sse_rr(0x66, 0x0FEF, s, s);
            if op == O_SEXT {
                self.c.sse_rr(0x66, 0x0F64 + lg, s, rx);
            }
            self.c.vmov(rd, rx);
            self.c.sse_rr(0x66, 0x0F60 + lg, rd, s);
        } else if op == O_TRUNC && fb == 8 {
            self.c.sse_rr(0x66, 0x0F70, rd, rx);
            self.c.byte(0x08);
        } else if op == O_TRUNC && lane_mask(self.cr.b(), t.a, lv::MASK_DEPTH) {
            // A lane mask: the pack alone narrows it.
            self.lane_pack(tb, rd, rx, rx);
        } else if op == O_TRUNC {
            let sh: u32 = ast::pick(fb == 2, 0x0F71, 0x0F72);
            self.c.vmov(rd, rx);
            self.c.sse_rr(0x66, sh, 6, rd);
            self.c.byte(tb * 8);
            self.c.sse_rr(0x66, sh, 4, rd);
            self.c.byte(tb * 8);
            self.c.sse_rr(0x66, ast::pick(fb == 2, 0x0F63u32, 0x0F6Bu32), rd, rd);
        } else if op == O_SITOFP {
            self.c.sse_rr(0, 0x0F5B, rd, rx);
        } else if op == O_FPEXT {
            self.c.sse_rr(0, 0x0F5A, rd, rx);
        } else if op == O_FPTRUNC {
            self.c.sse_rr(0x66, 0x0F5A, rd, rx);
        } else {
            self.c.sse_rr(0xF3, 0x0F5B, rd, rx);
            if t.aux != CV_UNCHECKED {
                let s = self.tmp(true) - V0;
                self.c.mov_ri(S1, 0x4F000000);
                self.c.movd_to_x(4, s, S1);
                self.c.sse_rr(0x66, 0x0F70, s, s);
                self.c.byte(0);
                self.c.sse_rr(0, 0x0FC2, s, rx);
                self.c.byte(2);
                self.c.sse_rr(0x66, 0x0FEF, rd, s);
                self.c.vmov(s, rx);
                self.c.sse_rr(0, 0x0FC2, s, s);
                self.c.byte(7);
                self.c.sse_rr(0x66, 0x0FDB, rd, s);
            }
        }
    }

    // `vconv_reg` with AVX2, a vector of 32 bytes in ymm register `rx` or `rd`: an integer widens through
    // `vpmovsx` or `vpmovzx` (VEX.66.0F38 20, 21, 23 or 25 by its bytes, + 0x10 for zeros), narrows as with
    // SSE2 in each 16-byte half, then `vpermq` 0x08 joins the halves' low quarters; the float forms as with
    // SSE2 on ymm registers (`vpbroadcastd` splats 2^31).
    fn vconv_ymm(self: &mut Self, t: Inst, fb: u32, tb: u32, rd: u8, rx: u8) {
        let op = t.op;
        if op == O_SEXT || op == O_ZEXT {
            let z: u32 = ast::pick(op == O_ZEXT, 0x10, 0);
            // bw, bd, wd, dq: 20, 21, 23, 25.
            let w: u32 = if fb == 1 {
                ast::pick(tb == 4, 0x21u32, 0x20u32)
            } else if fb == 2 {
                0x23
            } else {
                0x25
            };
            self.c.vex_rr(0x66, 2, w + z, false, true, rd, 0, rx);
        } else if op == O_TRUNC {
            if fb == 8 {
                self.c.vex_rr(0x66, 1, 0x70, false, true, rd, 0, rx);
                self.c.byte(0x08);
            } else if self.mask_pair(t.a) {
                // The halves of two packed masks, each still in its 16-byte half (`mask_pair`): the second
                // pack leaves the result's 4-byte groups 0, 2, 1, 3 in the low lanes of the two halves, which
                // one `vpermd` puts in order (lanes 0, 4, 1, 5).
                self.c.vex_rr(0x66, 1, 0x63, false, true, rd, rx, rx);
                let s = self.tmp(true) - V0;
                let k = self.const_sym([0x0000000400000000, 0x0000000500000001, 0x0000000600000002, 0x0000000700000003]);
                self.c.vload(32, s, x::rip());
                self.reloc_rip(x::R_PC32, k, 0);
                self.c.vex_rr(0x66, 2, 0x36, false, true, rd, s, rd);
                return;
            } else if lane_mask(self.cr.b(), t.a, lv::MASK_DEPTH) {
                // A lane mask: the pack alone narrows it.
                self.c.vex_rr(0x66, 1, ast::pick(fb == 2, 0x63u32, 0x6Bu32), false, true, rd, rx, rx);
            } else {
                let sh: u32 = ast::pick(fb == 2, 0x71, 0x72);
                self.c.vex_rr(0x66, 1, sh, false, true, 6, rd, rx);
                self.c.byte(tb * 8);
                self.c.vex_rr(0x66, 1, sh, false, true, 4, rd, rd);
                self.c.byte(tb * 8);
                self.c.vex_rr(0x66, 1, ast::pick(fb == 2, 0x63u32, 0x6Bu32), false, true, rd, rd, rd);
            }
            self.c.vex_rr(0x66, 3, 0x00, true, true, rd, 0, rd);
            self.c.byte(0x08);
        } else if op == O_SITOFP {
            self.c.vex_rr(0, 1, 0x5B, false, true, rd, 0, rx);
        } else if op == O_FPEXT {
            self.c.vex_rr(0, 1, 0x5A, false, true, rd, 0, rx);
        } else if op == O_FPTRUNC {
            self.c.vex_rr(0x66, 1, 0x5A, false, true, rd, 0, rx);
        } else {
            self.c.vex_rr(0xF3, 1, 0x5B, false, true, rd, 0, rx);
            if t.aux != CV_UNCHECKED {
                let s = self.tmp(true) - V0;
                self.c.mov_ri(S1, 0x4F000000);
                self.c.movd_to_x(4, s, S1);
                self.c.vex_rr(0x66, 2, 0x58, false, true, s, 0, s);
                self.c.vex_rr(0, 1, 0xC2, false, true, s, s, rx);
                self.c.byte(2);
                self.c.vex_rr(0, 1, 0x57, false, true, rd, rd, s);
                self.c.vex_rr(0, 1, 0xC2, false, true, s, rx, rx);
                self.c.byte(7);
                self.c.vex_rr(0, 1, 0x54, false, true, rd, rd, s);
            }
        }
    }

    // A vector conversion of LIR (O_SEXT .. O_UITOFP on vectors).
    fn vec_convert(self: &mut Self, i: u32, t: Inst) {
        let op = t.op;
        let fl = lane_type(self.cr.vt(t.a));
        let tl = lane_type(t.ty);
        let fs = op == O_SEXT || op == O_SITOFP;
        let ts = op == O_FPTOSI;
        self.vec_conv(i, t.a, fl, fs, tl, ts, t.aux == CV_UNCHECKED);
    }

    // A portable vector operation (`O_VOP`).
    fn vop(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true; // each equality with 0 tests the mask's sign bits (`lv::FOLD_ANY`, `compare`)
        }
        let code = (t.aux & VOP_CODE) as u32;
        let sg = (t.aux & VOP_SIGNED) != 0;
        let dsg = (t.aux & VOP_DSIGNED) != 0;
        let mut ops: [Value; 4] = [VNONE, VNONE, VNONE, VNONE];
        let mut tys: [u8; 4] = [T_NONE, T_NONE, T_NONE, T_NONE];
        for k in 0..ast_min(t.b, 4) {
            let v = self.cr.b().pool[(t.a + k) as usize];
            unsafe ops[k as usize] = v;
            unsafe tys[k as usize] = self.cr.vt(v);
        }
        if swaps_bytes(t) && self.idiom_reg(t) {
            self.swap_lane_bytes(i, t, ops[0]);
            return true;
        }
        if lv::lane_perm(self.cr.b(), t) != 0 && self.idiom_reg(t) {
            self.reverse_lanes(i, t, ops[0]);
            return true;
        }
        if lv::lane_slide(self.cr.b(), t) != 0 && self.idiom_reg(t) {
            self.slide_lanes(i, t, ops[0], ops[1]);
            return true;
        }
        if looks_up_bytes(t) && self.idiom_reg(t) {
            self.shuffle_bytes(i, t, ops[0], ops[1]);
            return true;
        }
        if permutes_lanes(t) && self.idiom_reg(t) {
            // VPERMD (VEX.256.66.0F38.W0 36): lane k is the table's lane at the low 3 bits of index k.
            let rt = self.vec_use(ops[0], self.vs0) - V0;
            let ri = self.vec_use(ops[1], self.vs1) - V0;
            let rd = self.vec_def(i) - V0;
            self.c.vex_rr(0x66, 2, 0x36, false, true, rd, ri, rt);
            return true;
        }
        if counts_zeros(t) && self.idiom_reg(t) {
            // VPLZCNTD or VPLZCNTQ (EVEX.66.0F38.W0 or W1 44) at the vector's length.
            let nb = type_bytes(t.ty, 8);
            let rx = self.vec_use(ops[0], self.vs0) - V0;
            let rd = self.vec_def(i) - V0;
            let ll = ast::pick(nb == 16, 0u32, ast::pick(nb == 32, 1u32, 2u32));
            self.c.evex_r(0x66, 2, 0x44, type_bytes(lane_type(t.ty), 8) == 8, ll, rd, 0, rx);
            return true;
        }
        if self.pshufb_shuffle(t) {
            self.pshufb_lanes(i, t, &ops);
            return true;
        }
        // `vlanes` and `vmem` sync their operands past their register forms; every other form here first.
        let simd = code >= core::OP_SIMD && code < core::OP_CMP_LANES;
        let rule = if simd {
            core::simd_op((code - core::OP_SIMD) as u8).rule
        } else {
            0u8
        };
        if (!simd || rule == core::SR_MLOAD || rule == core::SR_MSTORE || rule == core::SR_REDUCE || rule == core::SR_DOT || rule == core::SR_INDEX || rule == core::SR_RT_INDEX || rule == core::SR_MASKED) && !self.reduce_reg(
            t,
        ) && !self.vop_reg(t) {
            self.sync_ops(&ops);
        }
        if code == core::OP_CAST {
            let fl = lane_type(tys[0]);
            let tl = lane_type(t.ty);
            let fb = type_bits(fl, 8);
            let tb = type_bits(tl, 8);
            // An integer widens by its source's sign; every other integer change keeps the low bits.
            let ext = is_float(fl) || is_float(tl) || fb < tb && sg;
            self.vec_conv(i, ops[0], fl, sg && ext, tl, dsg, (t.aux & VOP_UNCHECKED) != 0);
            return true;
        }
        if code == core::OP_REM {
            self.vec_call2(i, ops[0], ops[1], VNONE, "fmod");
            return true;
        }
        if code == core::OP_SHL_SCALAR || code == core::OP_SHR_SCALAR {
            let lt = lane_type(tys[0]);
            let n = lanes(tys[0]);
            let lb = type_bits(lt, 8);
            self.vacate(x::RCX);
            let cnt = self.reg(ops[1]);
            self.c.mov_rr(4, x::RCX, cnt);
            self.c.alu_ri(x::AND, 4, x::RCX, (lb - 1) as i32);
            let xr = self.tmp(false);
            let d = self.cr.mdef(i);
            let sop = if code == core::OP_SHL_SCALAR {
                x::SHL
            } else if sg {
                x::SAR
            } else {
                x::SHR
            };
            for k in 0..n {
                self.ld_lane(xr, ops[0], k, lt, sg, false);
                self.c.shift_cl(sop, 8, xr);
                self.st_lane(xr, d, k, lt, false);
            }
            return true;
        }
        assert(code >= core::OP_SIMD && code < core::OP_CMP_LANES, "x64gen: a vector operation the verifier rejects");
        let c = (code - core::OP_SIMD) as u8;
        if rule == core::SR_LOAD || rule == core::SR_STORE {
            self.vmem(i, t, c, &ops, &tys);
            return true;
        }
        if rule == core::SR_MLOAD || rule == core::SR_MSTORE {
            self.vmem_masked(i, t, c, &ops, &tys);
            return true;
        }
        if rule == core::SR_REDUCE || rule == core::SR_DOT {
            self.vreduce(i, t, c, sg, &ops, &tys);
            return true;
        }
        if rule == core::SR_INDEX || rule == core::SR_RT_INDEX || rule == core::SR_MASKED {
            self.vrearrange(i, t, c, &ops, &tys);
            return true;
        }
        if self.float_reg(t) {
            self.float_lanes(i, t, c, &ops);
            return true;
        }
        if c == core::SIMD_FMA && is_float(lane_type(tys[0])) {
            self.vec_call2(i, ops[0], ops[1], ops[2], "fma");
            return true;
        }
        self.vlanes(i, t, c, sg, dsg, &ops, &tys);
        return true;
    }

    // Float vectors through C's `<name>` (`fmod`, `fma`; the `f`-suffixed form for f32) lane by lane, the
    // operands `xv`, `yv` and `zv` (VNONE: none) in xmm0..xmm2.
    fn vec_call2(self: &mut Self, i: u32, xv: Value, yv: Value, zv: Value, name: str) {
        let lt = lane_type(self.cr.vt(xv));
        let n = lanes(self.cr.vt(xv));
        let d = self.cr.mdef(i);
        self.spill_for_call();
        let fname = if lt == T_F32 {
            format("{}f", name)
        } else {
            String::from_str(name)
        };
        for k in 0..n {
            self.ld_lane(V0, xv, k, lt, false, false);
            self.ld_lane(V0 + 1, yv, k, lt, false, false);
            if zv != VNONE {
                self.ld_lane(V0 + 2, zv, k, lt, false, false);
            }
            self.call_sym(&fname);
            self.st_lane(V0, d, k, lt, false);
        }
    }

    // The lane rules (`SR_VEC`, `SR_MASK`, `SR_CHOOSE`, `SR_LANES`, `SR_CHANGED`, `SR_BITCAST`, `SR_HALF`,
    // `SR_CONCAT`, `SR_ANY`) of `SIMD_*` code `c`, as the evaluator's `vlanes`.
    fn vlanes(self: &mut Self, i: u32, t: Inst, c: u8, sg: bool, dsg: bool, ops: &[Value; 4], tys: &[u8; 4]) {
        let rule = core::simd_op(c).rule;
        let vt = if rule == core::SR_CHOOSE {
            tys[1]
        } else if rule == core::SR_ANY {
            t.ty
        } else {
            tys[0]
        };
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let lb = eb * 8;
        let n = lanes(vt);
        let nb = n * eb;
        let fl = is_float(lt);
        // A mask (`Mask<N>`, one bit per lane) of vectors in registers, and a choice by one: lane masks.
        if self.vop_reg(t) {
            if rule == core::SR_CHOOSE {
                self.choose_reg(i, ops, lt);
            } else if rule != core::SR_MASK {
                self.half_reg(i, c, ops);
            } else if nb == 32 {
                self.ymm_mask(i, c, sg, lt, ops);
            } else {
                self.mask_reg(i, c, sg, lt, nb, ops);
            }
            return;
        }
        if rule == core::SR_BITCAST || rule == core::SR_HALF || rule == core::SR_CONCAT {
            let d = self.cr.mdef(i);
            let rb = type_bytes(t.ty, 8);
            let (b0, o0) = self.mloc(ops[0]);
            if rule == core::SR_CONCAT {
                let (b1, o1) = self.mloc(ops[1]);
                self.copy_mem(x::RSP, d, b0, o0, nb);
                self.copy_mem(x::RSP, d + nb as i64, b1, o1, nb);
            } else if c == core::SIMD_HIGH_HALF {
                self.copy_mem(x::RSP, d, b0, o0 + rb as i64, rb);
            } else {
                self.copy_mem(x::RSP, d, b0, o0, rb);
            }
            return;
        }
        if self.idiom_reg(t) {
            self.idiom_lanes(i, t, c, sg, ops);
            return;
        }
        if self.ext_reg(t) {
            let lo = c == core::SIMD_MIN;
            let rx = self.vec_use(ops[0], self.vs0) - V0;
            let ry = self.vec_use(ops[1], self.vs1) - V0;
            let zx = self.zero_vec(ops[0]);
            if nb == 16 && sg && (lb == 8 || lb == 32) && !self.avx && !self.cpu.sse41 && (zx || self.zero_vec(ops[1])) {
                // Signed, against zero (no `pmaxsd` or `pmaxsb` before SSE4.1): the other operand's lanes
                // under the mask of those that win, `x > 0` for the maximum, `0 > x` for the minimum.
                let (z, x, xv) = if zx {
                    (rx, ry, ops[1])
                } else {
                    (ry, rx, ops[0])
                };
                let gt: u32 = ast::pick(lb == 8, 0x0F64, 0x0F66);
                let m = self.tmp(true) - V0;
                let rd = self.def_over(i, xv, x + V0) - V0;
                if lo {
                    self.c.vmov(m, z);
                    self.c.sse_rr(0x66, gt, m, x);
                } else {
                    self.c.vmov(m, x);
                    self.c.sse_rr(0x66, gt, m, z);
                }
                if rd != x {
                    self.c.vmov(rd, x);
                }
                self.c.sse_rr(0x66, 0x0FDB, rd, m);
                return;
            }
            if nb == 32 {
                let r = self.vec_def(i) - V0;
                self.lane_ext(lo, sg, lb, true, r, rx, ry);
            } else {
                // The operation commutes: the result may take the register either operand shares with it
                // (a loop's accumulator, `def_shared`) or that dies here, which then holds that operand.
                let mut r = self.def_shared(i, ops[0]);
                if r == NOREG {
                    r = self.def_shared(i, ops[1]);
                }
                if r == NOREG {
                    r = if self.over_first(i, ops[1], ry + V0) || !self.over_first(i, ops[0], rx + V0) && self.dies_here(
                        ops[1],
                    ) && !self.dies_here(ops[0]) {
                        self.def_over(i, ops[1], ry + V0)
                    } else {
                        self.def_over(i, ops[0], rx + V0)
                    };
                }
                let rd = r - V0;
                if rd == ry {
                    self.lane_ext(lo, sg, lb, false, rd, rd, rx);
                } else {
                    self.c.vmov(rd, rx);
                    self.lane_ext(lo, sg, lb, false, rd, rd, ry);
                }
            }
            return;
        }
        let mask = rule == core::SR_MASK || rule == core::SR_CHANGED;
        let mut un = false;
        let w = if mask || rule != core::SR_VEC || nb < 8 {
            NONE
        } else {
            sse_of_simd(c, lt, sg, &mut un)
        };
        // The operation `sse_reg` sees: a negation, a unary one, a difference (which does not commute), or
        // another binary one (which does).
        let o = if un && c == core::SIMD_WRAP_NEG {
            O_NEG
        } else if un {
            O_FADD
        } else if c == core::SIMD_WRAP_SUB {
            O_SUB
        } else {
            O_ADD
        };
        let y = if un {
            VNONE
        } else {
            ops[1]
        };
        if w != NONE && in_vreg(t.ty) {
            self.sse_reg(w, o, lt, i, ops[0], y);
            return;
        }
        self.sync_ops(ops);
        if w != NONE {
            let d = self.cr.mdef(i);
            self.sse(w, o, lt, d, ops[0], y, nb);
            return;
        }
        if !mask && rule == core::SR_VEC && !fl && !sg && (c == core::SIMD_ABS || c == core::SIMD_WRAP_ABS) {
            // The absolute value of an unsigned lane is the lane.
            let d = self.cr.mdef(i);
            let (b0, o0) = self.mloc(ops[0]);
            self.copy_mem(x::RSP, d, b0, o0, nb);
            return;
        }
        let rlt = if mask || !is_vec(t.ty) {
            lt
        } else {
            lane_type(t.ty)
        };
        // The rules that need a fixed register: a shift or rotate count in cl, a 64-bit unsigned product's
        // high half in rdx.
        let shifts = c == core::SIMD_WRAP_SHL || c == core::SIMD_WRAP_SHR || c == core::SIMD_ROTL || c == core::SIMD_ROTR;
        let mulhi = c == core::SIMD_OVF_MUL && lb == 64 && !sg;
        if shifts {
            self.vacate(x::RCX);
        }
        if mulhi {
            self.vacate(x::RAX);
            self.vacate(x::RDX);
        }
        // Results: the mask register, or the vector's slot.
        let mut mk: u8 = NOREG;
        let mut d: i64 = 0;
        if mask {
            mk = self.def(i);
            self.c.alu_rr(x::XOR, 4, mk, mk);
        } else {
            d = self.cr.mdef(i);
        }
        // Operand 1 as one scalar for every lane: a register read once.
        let scalar1 = rule != core::SR_CHOOSE && tys[1] != T_NONE && !is_vec(tys[1]);
        let s1 = if scalar1 {
            self.reg(ops[1])
        } else {
            NOREG
        };
        let cm = if rule == core::SR_CHOOSE {
            self.reg(ops[0])
        } else {
            NOREG
        };
        let xr = self.tmp(false);
        let yr = if shifts {
            x::RCX
        } else {
            self.tmp(false)
        };
        let traps = !fl && sg && c == core::SIMD_ABS || c == core::SIMD_NARROW_CHECKED;
        // The bit rules read a lane's own bits: zero-extended whatever its sign.
        let xsg = sg && c != core::SIMD_CLZ && c != core::SIMD_POPCNT && c != core::SIMD_ROTL && c != core::SIMD_ROTR;
        let fr = if traps {
            self.tmp(false)
        } else {
            NOREG
        };
        if traps {
            self.c.alu_rr(x::XOR, 4, fr, fr);
        }
        let mut fails = Vector::<u64>::new();
        let (fa, fb, fc) = if fl || c == core::SIMD_CAST_CHANGED {
            (self.tmp(true), self.tmp(true), self.tmp(true))
        } else {
            (NOREG, NOREG, NOREG)
        };
        for k in 0..n {
            if c == core::SIMD_IOTA {
                if fl {
                    self.fconst(fa, lt == T_F64, float_bits(lt, k));
                    self.st_lane(fa, d, k, lt, false);
                } else {
                    self.mov_imm(xr, k, 8);
                    self.st_lane(xr, d, k, lt, false);
                }
                continue;
            }
            if rule == core::SR_CHOOSE {
                self.ld_lane(xr, ops[1], k, lt, false, true);
                self.ld_lane(yr, ops[2], k, lt, false, true);
                self.c.bt_ri(cm, k);
                self.c.cmov(x::CC_AE, 8, xr, yr);
                self.st_lane(xr, d, k, lt, true);
                continue;
            }
            if c == core::SIMD_CAST_CHANGED {
                self.lane_changed(mk, k, ops, tys, sg, dsg, xr, yr, fa, fb);
                continue;
            }
            if fl {
                self.float_rule(c, k, ops, lt, mk, d, xr, yr, fa, fb, fc);
                continue;
            }
            self.ld_lane(xr, ops[0], k, lt, xsg, false);
            if scalar1 {
                self.c.mov_rr(8, yr, s1);
            } else if tys[1] != T_NONE {
                self.ld_lane(yr, ops[1], k, lane_type(tys[1]), sg, false);
            }
            if c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE {
                self.c.alu_rr(x::CMP, 8, xr, yr);
                self.mask_bit(mk, icond(simd_cond(c, sg, false)), k);
                continue;
            }
            if c >= core::SIMD_OVF_ADD && c <= core::SIMD_OVF_MUL {
                let cc = self.ovf_lane(c, lb, sg, xr, yr);
                self.mask_bit(mk, cc, k);
                continue;
            }
            self.int_rule(c, lb, sg, rlt, dsg, xr, yr, fr);
            if traps {
                // The first failing lane leaves for its stub.
                self.c.test_rr(4, fr, fr);
                fails.push(self.c.jcc32(x::CC_NE) as u64 << 32 | k as u64);
            }
            self.st_lane(xr, d, k, rlt, false);
        }
        if traps {
            // Past the stubs: each sets its lane and joins the trap.
            let wb = self.c.jmp32();
            let mut joins = Vector::<u32>::with_capacity(fails.len());
            for q in 0..fails.len() {
                self.c.land((fails[q] >> 32) as u32, self.c.len());
                self.c.mov_ri(self.arg(0), fails[q] & 0xFFFFFFFF);
                joins.push(self.c.jmp32());
            }
            for q in 0..joins.len() {
                self.c.land(joins[q], self.c.len());
            }
            self.lane_panic_call(core::lane_trap_msg(core::RV_SIMD, c, false));
            self.c.land(wb, self.c.len());
        }
    }

    // Lane `xr` op `yr` of rule `c` (OVF_ADD .. OVF_MUL, SAT_ADD, SAT_SUB) of `lb`-bit lanes (signed `sg`,
    // extended to 64 bits): the condition that holds when the exact result does not fit the lane; `xr`
    // keeps the wrapped result (the exact one below 64 bits); r11 is spent.
    fn ovf_lane(self: &mut Self, c: u8, lb: u32, sg: bool, xr: u8, yr: u8) u32 {
        let add = c == core::SIMD_OVF_ADD || c == core::SIMD_SAT_ADD;
        let sub = c == core::SIMD_OVF_SUB || c == core::SIMD_SAT_SUB;
        if lb == 64 {
            if add || sub {
                self.c.alu_rr(ast::pick(add, x::ADD, x::SUB), 8, xr, yr);
                return ast::pick(sg, x::CC_O, x::CC_B);
            }
            if sg {
                self.c.imul_rr(8, xr, yr);
                return x::CC_O;
            }
            // rdx:rax, vacated by the caller.
            self.c.mov_rr(8, x::RAX, xr);
            self.c.unary(x::MUL, 8, yr);
            self.c.mov_rr(8, xr, x::RAX);
            return x::CC_O;
        }
        // Narrower lanes: the exact result in 64 bits, compared with its lane's extension.
        if add {
            self.c.alu_rr(x::ADD, 8, xr, yr);
        } else if sub {
            self.c.alu_rr(x::SUB, 8, xr, yr);
        } else {
            self.c.imul_rr(8, xr, yr);
        }
        if sg {
            self.c.ext(lb / 8, 8, true, S1, xr);
            self.c.alu_rr(x::CMP, 8, S1, xr);
        } else {
            self.c.mov_rr(8, S1, xr);
            self.c.shift_ri(x::SHR, 8, S1, lb);
        }
        return x::CC_NE;
    }

    // Integer lane rule `c` on `xr` (and `yr`) of `lb`-bit lanes (signed `sg`, extended to 64 bits): the
    // result lane (of `rlt`, signed `rsg`) in `xr`; a lane that traps sets `fr`. r10 and r11 are spent.
    fn int_rule(self: &mut Self, c: u8, lb: u32, sg: bool, rlt: u8, rsg: bool, xr: u8, yr: u8, fr: u8) {
        if c == core::SIMD_WRAP_ADD || c == core::SIMD_WRAP_SUB || c == core::SIMD_WRAP_MUL {
            let op = if c == core::SIMD_WRAP_ADD {
                O_ADD
            } else if c == core::SIMD_WRAP_SUB {
                O_SUB
            } else {
                O_MUL
            };
            self.int_lane(op, xr, yr);
        } else if c == core::SIMD_WRAP_NEG {
            self.c.unary(x::NEG, 8, xr);
        } else if c == core::SIMD_WRAP_SHL || c == core::SIMD_WRAP_SHR {
            self.c.alu_ri(x::AND, 4, x::RCX, (lb - 1) as i32);
            self.c.shift_cl(
                if c == core::SIMD_WRAP_SHL {
                    x::SHL
                } else if sg {
                    x::SAR
                } else {
                    x::SHR
                },
                8,
                xr,
            );
        } else if c == core::SIMD_SAT_ADD || c == core::SIMD_SAT_SUB {
            let add = c == core::SIMD_SAT_ADD;
            // The limit in r10, before the operation: a signed overflow goes the way of the operand's sign
            // (MAX ^ (y >> 63) for a sum, its complement for a difference), an unsigned one up for a sum.
            let max = if sg {
                (1u64 << (lb - 1) as u64) - 1
            } else {
                trunc_bits(~0u64, lb)
            };
            if sg {
                self.c.mov_rr(8, S0, yr);
                self.c.shift_ri(x::SAR, 8, S0, 63);
                self.c.mov_ri(
                    S1,
                    if add {
                        max
                    } else {
                        ~max
                    },
                );
                self.c.alu_rr(x::XOR, 8, S0, S1);
            } else {
                self.mov_imm(S0, ast::pick(add, max, 0), 8);
            }
            let cc = self.ovf_lane(c, lb, sg, xr, yr);
            self.c.cmov(cc, 8, xr, S0);
        } else if c == core::SIMD_MIN || c == core::SIMD_MAX {
            self.c.alu_rr(x::CMP, 8, xr, yr);
            let lt_c = ast::pick(sg, x::CC_L, x::CC_B);
            self.c.cmov(
                if c == core::SIMD_MIN {
                    x::invert(lt_c)
                } else {
                    lt_c
                },
                8,
                xr,
                yr,
            );
        } else if c == core::SIMD_ABS || c == core::SIMD_WRAP_ABS {
            if c == core::SIMD_ABS {
                // The lowest value has no absolute value in its lane.
                self.c.mov_ri(S0, (1u64 << (lb - 1) as u64).wrapping_neg());
                self.c.alu_rr(x::CMP, 8, xr, S0);
                self.fail_if(fr, x::CC_E);
            }
            self.c.mov_rr(8, S0, xr);
            self.c.unary(x::NEG, 8, S0);
            self.c.cmov(x::CC_NS, 8, xr, S0);
        } else if c == core::SIMD_ABS_DIFF {
            self.c.mov_rr(8, S0, xr);
            self.c.alu_rr(x::SUB, 8, S0, yr);
            self.c.mov_rr(8, S1, yr);
            self.c.alu_rr(x::SUB, 8, S1, xr);
            self.c.alu_rr(x::CMP, 8, xr, yr);
            self.c.mov_rr(8, xr, S1);
            self.c.cmov(ast::pick(sg, x::CC_G, x::CC_A), 8, xr, S0);
        } else if c == core::SIMD_CLZ {
            // 64 - lb fewer than the 64-bit count: (lb - 1) - bsr, bsr taken as -1 for 0.
            self.c.bsx(true, 8, xr, xr);
            self.c.mov_ri(S1, 0xFFFFFFFFFFFFFFFF);
            self.c.cmov(x::CC_E, 8, xr, S1);
            self.c.unary(x::NEG, 8, xr);
            self.c.alu_ri(x::ADD, 8, xr, (lb - 1) as i32);
        } else if c == core::SIMD_CTZ {
            if lb < 64 {
                self.c.mov_ri(S1, 1u64 << lb as u64);
                self.c.alu_rr(x::OR, 8, xr, S1);
                self.c.bsx(false, 8, xr, xr);
            } else {
                self.c.bsx(false, 8, xr, xr);
                self.c.mov_ri(S1, 64);
                self.c.cmov(x::CC_E, 8, xr, S1);
            }
        } else if c == core::SIMD_POPCNT {
            self.c.mov_rr(8, yr, xr);
            self.popcount(xr, yr, 8);
        } else if c == core::SIMD_ROTL || c == core::SIMD_ROTR {
            if lb == 64 {
                self.c.shift_cl(ast::pick(c == core::SIMD_ROTL, x::ROL, x::ROR), 8, xr);
            } else {
                // (u << k | u >> (lb - k) % lb), or the reverse: the store keeps the lane's bits.
                let (s0, s1) = if c == core::SIMD_ROTL {
                    (x::SHL, x::SHR)
                } else {
                    (x::SHR, x::SHL)
                };
                self.c.alu_ri(x::AND, 4, x::RCX, (lb - 1) as i32);
                self.c.mov_rr(8, S0, xr);
                self.c.shift_cl(s0, 8, S0);
                self.c.unary(x::NEG, 4, x::RCX);
                self.c.alu_ri(x::AND, 4, x::RCX, (lb - 1) as i32);
                self.c.shift_cl(s1, 8, xr);
                self.c.alu_rr(x::OR, 8, xr, S0);
            }
        } else if c == core::SIMD_BITREV {
            self.bitrev(xr);
            if lb < 64 {
                self.c.shift_ri(x::SHR, 8, xr, 64 - lb);
            }
        } else if c == core::SIMD_BSWAP {
            if lb > 8 {
                self.c.bswap(8, xr);
                self.c.shift_ri(x::SHR, 8, xr, 64 - lb);
            }
        } else if c == core::SIMD_NARROW_CHECKED || c == core::SIMD_NARROW_SAT {
            self.narrow_lane(c == core::SIMD_NARROW_SAT, lb, sg, type_bits(rlt, 8), rsg, xr, fr);
        }
    }

    // Reverse the 64 bits of `r`: the bits of each byte swapped in pairs, nibbles and halves, then the
    // bytes (through r10 and r11).
    fn bitrev(self: &mut Self, r: u8) {
        let steps: [(u32, u64); 3] = [(1, 0x5555555555555555), (2, 0x3333333333333333), (4, 0x0F0F0F0F0F0F0F0F)];
        for q in 0..3 {
            let (sh, m) = unsafe steps[q];
            self.c.mov_rr(8, S0, r);
            self.c.shift_ri(x::SHR, 8, S0, sh);
            self.c.mov_ri(S1, m);
            self.c.alu_rr(x::AND, 8, S0, S1);
            self.c.alu_rr(x::AND, 8, r, S1);
            self.c.shift_ri(x::SHL, 8, r, sh);
            self.c.alu_rr(x::OR, 8, r, S0);
        }
        self.c.bswap(8, r);
    }

    // A lane `xr` of `lb` bits (signed `sg`, extended) to `rw` bits (signed `rsg`): saturated (`sat`), else
    // kept when it fits and failing `fr` when not. r10 and r11 are spent.
    fn narrow_lane(self: &mut Self, sat: bool, lb: u32, sg: bool, rw: u32, rsg: bool, xr: u8, fr: u8) {
        let rmax = if rsg {
            (1u64 << (rw - 1) as u64) - 1
        } else {
            trunc_bits(~0u64, rw)
        };
        let rmin = if rsg {
            (1u64 << (rw - 1) as u64).wrapping_neg()
        } else {
            0u64
        };
        // `xr` above 2^63 only for an unsigned 64-bit lane: its top bit, taken as a value, is positive.
        let huge_u = !sg && lb == 64;
        if !sat {
            // Fits: the range test in 64 bits, a value above 2^63 only into an unsigned 64-bit lane.
            if rsg {
                if rw < 64 {
                    self.c.ext(rw / 8, 8, true, S0, xr);
                    self.c.alu_rr(x::CMP, 8, S0, xr);
                    self.fail_if(fr, x::CC_NE);
                }
                if huge_u {
                    self.c.test_rr(8, xr, xr);
                    self.fail_if(fr, x::CC_S);
                }
            } else {
                if sg {
                    self.c.test_rr(8, xr, xr);
                    self.fail_if(fr, x::CC_S);
                }
                if rw < 64 {
                    self.c.mov_rr(8, S0, xr);
                    self.c.shift_ri(x::SHR, 8, S0, rw);
                    self.fail_if(fr, x::CC_NE);
                }
            }
            return;
        }
        // Saturate: a negative signed value into an unsigned lane is 0, then the range clamps.
        if sg && !rsg {
            self.c.alu_rr(x::XOR, 4, S0, S0);
            self.c.test_rr(8, xr, xr);
            self.c.cmov(x::CC_S, 8, xr, S0);
        }
        self.c.mov_ri(S0, rmax);
        self.c.alu_rr(x::CMP, 8, xr, S0);
        self.c.cmov(ast::pick(sg, x::CC_G, x::CC_A), 8, xr, S0);
        if sg && rsg {
            self.c.mov_ri(S0, rmin);
            self.c.alu_rr(x::CMP, 8, xr, S0);
            self.c.cmov(x::CC_L, 8, xr, S0);
        }
    }

    // Float lane rule `c` on lane `k` (lanes of `lt`): the result lane stored at rsp + `d`, or a mask bit
    // into `mk`.
    fn float_rule(
        self: &mut Self,
        c: u8,
        k: u32,
        ops: &[Value; 4],
        lt: u8,
        mk: u8,
        d: i64,
        xr: u8,
        yr: u8,
        fa: u8,
        fb: u8,
        fc: u8,
    ) {
        let dd = lt == T_F64;
        let lb = type_bits(lt, 8);
        let sb = 1u64 << (lb - 1) as u64;
        let ucom = ast::pick(dd, 0x66u32, 0u32);
        if c == core::SIMD_COPYSIGN || c == core::SIMD_IS_SIGN_NEG {
            self.ld_lane(xr, ops[0], k, lt, false, true);
            if c == core::SIMD_IS_SIGN_NEG {
                self.c.bt_ri(xr, lb - 1);
                self.mask_bit(mk, x::CC_B, k);
                return;
            }
            self.ld_lane(yr, ops[1], k, lt, false, true);
            self.c.mov_ri(S1, sb - 1);
            self.c.alu_rr(x::AND, 8, xr, S1);
            self.c.mov_ri(S1, sb);
            self.c.alu_rr(x::AND, 8, yr, S1);
            self.c.alu_rr(x::OR, 8, xr, yr);
            self.st_lane(xr, d, k, lt, true);
            return;
        }
        self.ld_lane(fa, ops[0], k, lt, false, false);
        if c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE {
            // Ordered, but `!=` holds for a NaN; `<` and `<=` compare swapped.
            self.ld_lane(fb, ops[1], k, lt, false, false);
            let swap = c == core::SIMD_CMP_LT || c == core::SIMD_CMP_LE;
            let (p, q) = if swap {
                (fb, fa)
            } else {
                (fa, fb)
            };
            self.c.sse_rr(ucom, 0x0F2E, p - V0, q - V0);
            if c == core::SIMD_CMP_EQ {
                self.c.setcc(x::CC_E, S1);
                self.c.setcc(x::CC_NP, S0);
                self.c.alu_rr(x::AND, 1, S1, S0);
            } else if c == core::SIMD_CMP_NE {
                self.c.setcc(x::CC_NE, S1);
                self.c.setcc(x::CC_P, S0);
                self.c.alu_rr(x::OR, 1, S1, S0);
            } else {
                self.c.setcc(ast::pick(c == core::SIMD_CMP_LT || c == core::SIMD_CMP_GT, x::CC_A, x::CC_AE), S1);
            }
            self.mask_lane(mk, k);
            return;
        }
        if c >= core::SIMD_IS_NAN && c <= core::SIMD_IS_SUBNORMAL {
            let minn = ast::pick(dd, 0x0010000000000000u64, 0x00800000u64);
            let maxf = ast::pick(dd, 0x7FEFFFFFFFFFFFFFu64, 0x7F7FFFFFu64);
            if c == core::SIMD_IS_NAN {
                self.c.sse_rr(ucom, 0x0F2E, fa - V0, fa - V0);
                self.mask_bit(mk, x::CC_P, k);
                return;
            }
            self.fsign(dd, true, fa);
            if c == core::SIMD_IS_SUBNORMAL {
                // Not 0 and below the least normal (a NaN compares unordered: neither).
                self.fconst(fb, dd, minn);
                self.c.sse_rr(ucom, 0x0F2E, fb - V0, fa - V0);
                self.c.setcc(x::CC_A, S0);
                self.c.sse_rr(0, 0x0F57, fb - V0, fb - V0);
                self.c.sse_rr(ucom, 0x0F2E, fa - V0, fb - V0);
                self.c.setcc(x::CC_NE, S1);
                self.c.alu_rr(x::AND, 1, S1, S0);
                self.mask_lane(mk, k);
                return;
            }
            self.fconst(fb, dd, maxf);
            if c == core::SIMD_IS_INF {
                self.c.sse_rr(ucom, 0x0F2E, fa - V0, fb - V0);
                self.mask_bit(mk, x::CC_A, k);
                return;
            }
            self.c.sse_rr(ucom, 0x0F2E, fb - V0, fa - V0);
            if c == core::SIMD_IS_FINITE {
                self.mask_bit(mk, x::CC_AE, k);
                return;
            }
            // Normal: at most the greatest finite and at least the least normal.
            self.c.setcc(x::CC_AE, S0);
            self.fconst(fb, dd, minn);
            self.c.sse_rr(ucom, 0x0F2E, fa - V0, fb - V0);
            self.c.setcc(x::CC_AE, S1);
            self.c.alu_rr(x::AND, 1, S1, S0);
            self.mask_lane(mk, k);
            return;
        }
        if c == core::SIMD_MIN || c == core::SIMD_MAX || c == core::SIMD_MINIMUM || c == core::SIMD_MAXIMUM {
            self.ld_lane(fb, ops[1], k, lt, false, false);
            let lo = c == core::SIMD_MIN || c == core::SIMD_MINIMUM;
            self.fminmax(dd, lo, c >= core::SIMD_MINIMUM, true, fa, fa, fb);
        } else if c == core::SIMD_ABS {
            self.fsign(dd, true, fa);
        } else if c == core::SIMD_SQRT {
            self.c.sse_rr(fpfx(dd), 0x0F51, fa - V0, fa - V0);
        } else if c == core::SIMD_CEIL || c == core::SIMD_FLOOR || c == core::SIMD_TRUNC || c == core::SIMD_ROUND_EVEN {
            self.round_lane(c, dd, fa);
        } else {
            self.fsign(dd, false, fa);
        }
        let _ = fc;
        self.st_lane(fa, d, k, lt, false);
    }

    // xmm `r` rounded by rule `c` (CEIL, FLOOR, TRUNC, ROUND_EVEN) without SSE4.1: below 2^52 (2^23 for
    // f32) adding and taking away that power rounds to an integer in the default mode (to nearest, ties
    // to even), the sign copied back so a result of 0 keeps it; at or past it a value is integral already.
    // A NaN goes through the arithmetic and comes out quiet. Through r11, xmm14 and xmm15.
    fn round_lane(self: &mut Self, c: u8, dd: bool, r: u8) {
        let big = ast::pick(dd, 0x4330000000000000u64, 0x4B000000u64);
        let one = ast::pick(dd, 0x3FF0000000000000u64, 0x3F800000u64);
        let ucom = ast::pick(dd, 0x66u32, 0u32);
        let a = self.vs0 - V0;
        let t = self.vs1 - V0;
        let rv = r - V0;
        // a = |r|.
        self.c.vmov(a, rv);
        self.fsign(dd, true, self.vs0);
        self.fconst(self.vs1, dd, big);
        self.c.sse_rr(ucom, 0x0F2E, a, t);
        let keep = self.c.jcc32(x::CC_AE);
        self.c.sse_rr(fpfx(dd), 0x0F58, a, t);
        self.c.sse_rr(fpfx(dd), 0x0F5C, a, t);
        if c == core::SIMD_TRUNC {
            // Rounded up past |r|: one less (t = |r|: the mask, and r).
            self.c.mov_ri(S1, ast::pick(dd, 0x7FFFFFFFFFFFFFFFu64, 0x7FFFFFFFu64));
            self.c.movd_to_x(ast::pick(dd, 8u32, 4u32), t, S1);
            self.c.sse_rr(0, 0x0F54, t, rv);
            self.c.sse_rr(ucom, 0x0F2E, a, t);
            let ok = self.c.jcc32(x::CC_BE);
            self.fconst(self.vs1, dd, one);
            self.c.sse_rr(fpfx(dd), 0x0F5C, a, t);
            self.c.land(ok, self.c.len());
        }
        // The sign back: a | (r & sign).
        let sb = ast::pick(dd, 0x8000000000000000u64, 0x80000000u64);
        self.c.mov_ri(S1, sb);
        self.c.movd_to_x(ast::pick(dd, 8u32, 4u32), t, S1);
        self.c.sse_rr(0, 0x0F54, t, rv);
        self.c.sse_rr(0, 0x0F56, a, t);
        if c == core::SIMD_FLOOR || c == core::SIMD_CEIL {
            // floor: past r, one less; ceil: below r, one more.
            if c == core::SIMD_FLOOR {
                self.c.sse_rr(ucom, 0x0F2E, a, rv);
            } else {
                self.c.sse_rr(ucom, 0x0F2E, rv, a);
            }
            let ok = self.c.jcc32(x::CC_BE);
            self.fconst(self.vs1, dd, one);
            self.c.sse_rr(fpfx(dd), ast::pick(c == core::SIMD_FLOOR, 0x0F5Cu32, 0x0F58u32), a, t);
            self.c.land(ok, self.c.len());
        }
        self.c.vmov(rv, a);
        self.c.land(keep, self.c.len());
    }

    // The float min (`lo`) or max of xmm registers `a` and `b` into `d` (which may be `a`), by the
    // evaluator's `fminmax`, the operands' bits kept: with `nan` a NaN operand is the result (`a` first);
    // else a NaN gives the other operand, and two give `a`, quieted when `quiet`. Through r11 and xmm15.
    fn fminmax(self: &mut Self, dd: bool, lo: bool, nan: bool, quiet: bool, d: u8, a: u8, b: u8) {
        let ucom = ast::pick(dd, 0x66u32, 0u32);
        let (av, bv) = (a - V0, b - V0);
        let mut to_a = Vector::<u32>::new();
        let mut to_b = Vector::<u32>::new();
        let mut to_end = Vector::<u32>::new();
        self.c.sse_rr(ucom, 0x0F2E, av, bv);
        let unord = self.c.jcc32(x::CC_P);
        let differ = self.c.jcc32(x::CC_NE);
        // Equal (two zeros of any sign, or one number): the min keeps a negative `a`, the max a positive one.
        self.c.rr(ucom, 0x0F50, false, S1, av, false);
        self.c.test_ri(1, S1, 1);
        to_a.push(self.c.jcc32(ast::pick(lo, x::CC_NE, x::CC_E)));
        to_b.push(self.c.jmp32());
        self.c.land(differ, self.c.len());
        to_a.push(self.c.jcc32(ast::pick(lo, x::CC_B, x::CC_A)));
        to_b.push(self.c.jmp32());
        self.c.land(unord, self.c.len());
        if nan {
            // A NaN operand is the result: `a` when it is one.
            self.c.sse_rr(ucom, 0x0F2E, av, av);
            to_a.push(self.c.jcc32(x::CC_P));
            to_b.push(self.c.jmp32());
        } else {
            // The other operand: `a` unless it is the NaN; two NaNs give `a`, quieted when `quiet`.
            self.c.sse_rr(ucom, 0x0F2E, av, av);
            to_a.push(self.c.jcc32(x::CC_NP));
            self.c.sse_rr(ucom, 0x0F2E, bv, bv);
            to_b.push(self.c.jcc32(x::CC_NP));
            if quiet {
                self.c.vmov(d - V0, av);
                let qb = ast::pick(dd, 0x0008000000000000u64, 0x00400000u64);
                self.c.mov_ri(S1, qb);
                self.c.movd_to_x(ast::pick(dd, 8u32, 4u32), self.vs1 - V0, S1);
                self.c.sse_rr(0, 0x0F56, d - V0, self.vs1 - V0);
                to_end.push(self.c.jmp32());
            } else {
                to_a.push(self.c.jmp32());
            }
        }
        // b:
        let at_b = self.c.len();
        self.c.vmov(d - V0, bv);
        let out = self.c.jmp32();
        let at_a = self.c.len();
        self.c.vmov(d - V0, av);
        let end = self.c.len();
        self.c.land(out, end);
        for q in 0..to_end.len() {
            self.c.land(to_end[q], end);
        }
        for q in 0..to_b.len() {
            self.c.land(to_b[q], at_b);
        }
        for q in 0..to_a.len() {
            self.c.land(to_a[q], at_a);
        }
    }
}

extend Gen {
    // `cast_changed` lane `k`: whether casting lane `a` of operand 0 (signed `bs`) to lane `d` of operand 1
    // (signed `rs`) changed its value, or `a` is a NaN, as a bit of `mk` (the evaluator's `lane_changed`).
    fn lane_changed(
        self: &mut Self,
        mk: u8,
        k: u32,
        ops: &[Value; 4],
        tys: &[u8; 4],
        bs: bool,
        rs: bool,
        xr: u8,
        yr: u8,
        fa: u8,
        fb: u8,
    ) {
        let bt = lane_type(tys[0]);
        let rt = lane_type(tys[1]);
        let ff = is_float(bt);
        let tf = is_float(rt);
        if ff && tf {
            // Both in f64: unordered or not equal.
            self.ld_lane(fa, ops[0], k, bt, false, false);
            self.ld_lane(fb, ops[1], k, rt, false, false);
            if bt == T_F32 {
                self.c.sse_rr(0xF3, 0x0F5A, fa - V0, fa - V0);
            }
            if rt == T_F32 {
                self.c.sse_rr(0xF3, 0x0F5A, fb - V0, fb - V0);
            }
            self.c.sse_rr(0x66, 0x0F2E, fa - V0, fb - V0);
            self.c.setcc(x::CC_NE, yr);
            self.c.setcc(x::CC_P, S1);
            self.c.alu_rr(x::OR, 1, S1, yr);
            self.mask_lane(mk, k);
            return;
        }
        if !ff && !tf {
            // Integers: the source value does not fit the result lane.
            self.ld_lane(xr, ops[0], k, bt, bs, false);
            self.c.alu_rr(x::XOR, 4, yr, yr);
            self.narrow_lane(false, type_bits(bt, 8), bs, type_bits(rt, 8), rs, xr, yr);
            self.c.test_rr(4, yr, yr);
            self.mask_bit(mk, x::CC_NE, k);
            return;
        }
        // A float and an integer: the integer side's range [lo, hi) as f64 bounds.
        let ib = ast::pick(ff, rt, bt);
        let isg = ast::pick(ff, rs, bs);
        let iw = type_bits(ib, 8) - isg as u32;
        let hi = 1023u64 + iw as u64 << 52;
        let lo = if isg {
            hi | 1u64 << 63
        } else {
            0u64
        };
        if ff {
            self.ld_lane(fa, ops[0], k, bt, false, false);
            if bt == T_F32 {
                self.c.sse_rr(0xF3, 0x0F5A, fa - V0, fa - V0);
            }
        } else {
            self.ld_lane(fa, ops[1], k, rt, false, false);
            if rt == T_F32 {
                self.c.sse_rr(0xF3, 0x0F5A, fa - V0, fa - V0);
            }
        }
        // yr = fa >= lo && fa < hi (false for a NaN).
        self.fconst(fb, true, lo);
        self.c.sse_rr(0x66, 0x0F2E, fa - V0, fb - V0);
        self.c.setcc(x::CC_AE, yr);
        self.fconst(fb, true, hi);
        self.c.sse_rr(0x66, 0x0F2E, fb - V0, fa - V0);
        self.c.setcc(x::CC_A, S1);
        self.c.alu_rr(x::AND, 1, yr, S1);
        if ff {
            // And integral: trunc(x) == x.
            self.c.vmov(fb - V0, fa - V0);
            self.round_lane(core::SIMD_TRUNC, true, fb);
            self.c.sse_rr(0x66, 0x0F2E, fa - V0, fb - V0);
            self.c.setcc(x::CC_E, S1);
        } else {
            // And the integer back equals the source.
            self.ld_lane(xr, ops[0], k, bt, bs, false);
            self.f2i(true, bs, 64, true, S0, fa);
            self.c.alu_rr(x::CMP, 8, S0, xr);
            self.c.setcc(x::CC_E, S1);
        }
        self.c.alu_rr(x::AND, 1, yr, S1);
        // Changed when not (in range and exact).
        self.c.alu_ri(x::XOR, 1, yr, 1);
        self.c.mov_rr(4, S1, yr);
        self.mask_lane(mk, k);
    }

    // `mk` |= (r11's low byte) << `k`.
    fn mask_lane(self: &mut Self, mk: u8, k: u32) {
        self.c.ext(1, 4, false, S1, S1);
        if k != 0 {
            self.c.shift_ri(x::SHL, 8, S1, k);
        }
        self.c.alu_rr(x::OR, 8, mk, S1);
    }

    // `load`, `store` and their raw forms: the vector's bytes from or to the slice's pointer at the
    // checked start, or the pointer.
    fn vmem(self: &mut Self, i: u32, t: Inst, c: u8, ops: &[Value; 4], tys: &[u8; 4]) {
        let raw = c == core::SIMD_LOAD_RAW || c == core::SIMD_STORE_RAW;
        let load = c == core::SIMD_LOAD || c == core::SIMD_LOAD_RAW;
        let vt = if load {
            t.ty
        } else if raw {
            tys[1]
        } else {
            tys[2]
        };
        let eb = type_bytes(lane_type(vt), 8);
        let nb = type_bytes(vt, 8);
        let p = self.tmp(false);
        if raw {
            let r0 = self.reg(ops[0]);
            self.c.mov_rr(8, p, r0);
        } else {
            let mut rs: u32 = NONE;
            let mut radd: i64 = 0;
            let m = self.mem_at(ops[0], 0, &mut rs, &mut radd);
            self.c.load(8, false, p, m);
            self.mem_rel(rs, radd);
            let st = self.reg(ops[1]);
            self.c.lea(p, x::ix(p, st, eb.trailing_zeros() as u8, 0));
        }
        let vv = if raw {
            ops[1]
        } else {
            ops[2]
        };
        if load && in_vreg(vt) {
            let rd = self.vec_def(i);
            self.ld(vt, rd, x::at(p, 0));
        } else if load {
            let d = self.cr.mdef(i);
            self.copy_mem(x::RSP, d, p, 0, nb);
        } else if in_vreg(vt) {
            let r = self.vec_use(vv, self.vs0);
            self.st(vt, r, x::at(p, 0));
        } else {
            let (bv, ov) = self.mloc(vv);
            self.copy_mem(p, 0, bv, ov, nb);
        }
    }

    // The masked, partial and gather forms (the evaluator's `vmem_masked`): every active lane is checked
    // before the first access, the lowest failing one traps; an inactive lane never touches its element.
    // r10 is the element index.
    fn vmem_masked(self: &mut Self, i: u32, t: Inst, c: u8, ops: &[Value; 4], tys: &[u8; 4]) {
        let op = core::simd_op(c);
        let ar = op.arity as usize;
        let store = op.rule == core::SR_MSTORE;
        let vt = unsafe tys[ar - 1];
        let vv = unsafe ops[ar - 1];
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let n = lanes(vt);
        let ptrs = c == core::SIMD_GATHER_PTR || c == core::SIMD_SCATTER_PTR;
        let gat = c == core::SIMD_GATHER || c == core::SIMD_SCATTER || c == core::SIMD_GATHER_UNCHECKED;
        let sl = c < core::SIMD_GATHER_PTR;
        let cs = c == core::SIMD_COMPRESS_STORE;
        let pb = self.front_reg(t);
        if pb != 0 {
            let r0 = self.reg(ops[0]);
            if store {
                self.front_store(r0, pb, vv);
            } else {
                self.front_load(i, r0, pb, vv, vt);
            }
            return;
        }
        if self.gather_reg(t) {
            self.gather_all(i, t, ops);
            return;
        }
        let ix = S0;
        let p = self.tmp(false);
        let len = self.tmp(false);
        let act = self.tmp(false);
        let xr = self.tmp(false);
        let r0 = self.reg(ops[0]);
        let mut km: u64 = 0;
        if (c == core::SIMD_LOAD_MASKED_PTR || c == core::SIMD_STORE_MASKED_PTR) && n * eb <= 32 && lv::const_of(
            self.cr.b(),
            unsafe ops[ar - 2],
            &mut km,
        ) {
            self.mask_const(i, store, r0, trunc_bits(km, n), vv, vt);
            return;
        }
        if sl {
            self.c.load(8, false, p, x::at(r0, 0));
            self.c.load(8, false, len, x::at(r0, 8));
        } else {
            self.c.mov_rr(8, p, r0);
        }
        let st = if sl && !gat {
            self.reg(ops[1])
        } else {
            NOREG
        };
        let all = trunc_bits(~0u64, n);
        if c == core::SIMD_LOAD_OR {
            // The lanes below len - start, none when start is past len.
            self.c.alu_rr(x::XOR, 4, act, act);
            self.c.mov_rr(8, xr, len);
            self.c.alu_rr(x::SUB, 8, xr, st);
            let none = self.c.jcc32(x::CC_B);
            self.c.mov_ri(act, all);
            self.c.alu_ri(x::CMP, 8, xr, n as i32);
            let full = self.c.jcc32(x::CC_AE);
            self.c.alu_rr(x::XOR, 4, act, act);
            // bts act, xr; then one less: the lanes below.
            self.c.rr(0, 0x0FAB, true, xr, act, false);
            self.c.alu_ri(x::SUB, 8, act, 1);
            self.c.land(none, self.c.len());
            self.c.land(full, self.c.len());
        } else {
            let m = self.reg(unsafe ops[ar - 2]);
            self.c.mov_rr(8, act, m);
            if n < 64 {
                self.c.mov_ri(S1, all);
                self.c.alu_rr(x::AND, 8, act, S1);
            }
        }
        if cs && (t.aux & VOP_UNCHECKED) == 0 {
            // The packed lanes must fit from start.
            if self.cpu.popcnt {
                self.c.rr(0xF3, 0x0FB8, true, xr, act, false);
            } else {
                self.popcount(xr, act, 8);
            }
            self.c.mov_rr(8, ix, len);
            self.c.alu_rr(x::SUB, 8, ix, st);
            let fail = self.c.jcc32(x::CC_B);
            self.c.alu_rr(x::CMP, 8, ix, xr);
            let ok = self.c.jcc32(x::CC_AE);
            self.c.land(fail, self.c.len());
            self.c.mov_rr(8, S0, xr);
            self.c.mov_rr(8, S1, st);
            self.c.mov_rr(8, self.arg(2), len);
            self.c.mov_rr(8, self.arg(0), S0);
            self.c.mov_rr(8, self.arg(1), S1);
            self.call_sym("__sc_vec_bounds");
            self.c.land(ok, self.c.len());
        }
        let unchecked = c == core::SIMD_GATHER_UNCHECKED;
        if sl && !cs && !unchecked {
            for k in 0..n {
                self.c.bt_ri(act, k);
                let skip = self.c.jcc32(x::CC_AE);
                if gat {
                    self.ld_lane(ix, ops[1], k, lane_type(tys[1]), false, false);
                    self.c.alu_rr(x::CMP, 8, ix, len);
                    let ok = self.c.jcc32(x::CC_B);
                    self.lane_oob(k, ix, len, false);
                    self.c.land(ok, self.c.len());
                } else {
                    // start + k < len, without overflow: start <= len and k < len - start.
                    self.c.mov_rr(8, ix, len);
                    self.c.alu_rr(x::SUB, 8, ix, st);
                    let fail = self.c.jcc32(x::CC_B);
                    self.c.alu_ri(x::CMP, 8, ix, k as i32);
                    let ok = self.c.jcc32(x::CC_A);
                    self.c.land(fail, self.c.len());
                    self.lane_oob(k, st, len, true);
                    self.c.land(ok, self.c.len());
                }
                self.c.land(skip, self.c.len());
            }
        }
        // A load starts from the fallback lanes.
        let mut d: i64 = 0;
        if !store {
            d = self.cr.mdef(i);
            let (bf, of) = self.mloc(vv);
            self.copy_mem(x::RSP, d, bf, of, type_bytes(vt, 8));
        }
        let s = eb.trailing_zeros() as u8;
        if cs {
            self.c.mov_rr(8, ix, st);
        }
        for k in 0..n {
            self.c.bt_ri(act, k);
            let skip = self.c.jcc32(x::CC_AE);
            // The element's address: p + ix * eb, or for the pointer forms lane k's pointer.
            let m = if ptrs {
                self.c.load(8, false, ix, x::at(p, 8 * k as i32));
                x::at(ix, 0)
            } else {
                if gat {
                    self.ld_lane(ix, ops[1], k, lane_type(tys[1]), false, false);
                } else if !cs {
                    if sl {
                        self.c.lea(ix, x::at(st, k as i32));
                    } else {
                        self.c.mov_ri(ix, k);
                    }
                }
                x::ix(p, ix, s, 0)
            };
            if store {
                self.ld_lane(xr, vv, k, lt, false, true);
                self.c.store(eb, xr, m);
            } else {
                self.c.load(eb, false, xr, m);
                self.st_lane(xr, d, k, lt, true);
            }
            if cs {
                self.c.alu_ri(x::ADD, 8, ix, 1);
            }
            self.c.land(skip, self.c.len());
        }
        if cs && t.ty != T_NONE {
            // The active lane count.
            let rd = self.def(i);
            self.c.mov_rr(8, rd, ix);
            self.c.alu_rr(x::SUB, 8, rd, st);
        }
    }

    // The first `m` bytes (4, 8, 12 or 16) at `base + off` into xmm register `dst`, zeros past them; `tmp`
    // is a second register.
    fn lead_load(self: &mut Self, dst: u8, tmp: u8, base: u8, off: i32, m: u32) {
        self.c.vload(ast::pick(m == 12, 8u32, m), dst, x::at(base, off));
        if m == 12 {
            self.c.vload(4, tmp, x::at(base, off + 8));
            self.c.sse_rr(0x66, 0x0F6C, dst, tmp);
        }
    }

    // A half of a 32-byte vector in a register, or two 16-byte vectors joined into one (`vop_reg`): the low
    // half is the register's xmm part, the high one VEXTRACTF128; VINSERTF128 joins.
    fn half_reg(self: &mut Self, i: u32, c: u8, ops: &[Value; 4]) {
        let rx = self.vec_use(ops[0], self.vs0) - V0;
        if c == core::SIMD_CONCAT {
            let ry = self.vec_use(ops[1], self.vs1) - V0;
            let rd = self.vec_def(i) - V0;
            self.c.vex_rr(0x66, 3, 0x18, false, true, rd, rx, ry);
            self.c.byte(1);
            return;
        }
        let rd = self.vec_def(i) - V0;
        if c == core::SIMD_HIGH_HALF {
            self.c.vex_rr(0x66, 3, 0x19, false, true, rx, 0, rd);
            self.c.byte(1);
        } else {
            self.c.vmov(rd, rx);
        }
    }

    // Masked load `i` of the first `pb` bytes at pointer `r0` (`front_reg`), the lanes past them the
    // fallback `vv`'s: the bytes' parts of 16, 8 and 4 into scratch registers, then VBLENDPS with the
    // fallback into the result's register; SSE2: `movss` or `movsd` of the bytes onto the fallback's copy,
    // or two `shufps` for 12 bytes.
    fn front_load(self: &mut Self, i: u32, r0: u8, pb: u32, vv: Value, vt: u8) {
        let nb = type_bytes(vt, 8);
        let v = self.vs0 - V0;
        let t = self.vs1 - V0;
        let rf = self.cr.va[self.cr.vx(vv) as usize].reg;
        if rf != NOREG {
            self.cr.lock |= bit(rf);
        }
        let (bv, ov) = if rf == NOREG {
            self.mloc(vv)
        } else {
            (x::RSP, 0i64)
        };
        if self.avx {
            if pb > 16 {
                self.lead_load(t, v, r0, 16, pb - 16);
                self.c.vload(16, v, x::at(r0, 0));
                // vinsertf128 $1 (VEX.256.66.0F3A.W0 18).
                self.c.vex_rr(0x66, 3, 0x18, false, true, v, v, t);
                self.c.byte(1);
            } else {
                self.lead_load(v, t, r0, 0, pb);
            }
            let rd = self.vec_def(i) - V0;
            // vblendps (VEX.66.0F3A 0C): a bit per 4 bytes takes the fallback's.
            if rf != NOREG {
                self.c.vex_rr(0x66, 3, 0x0C, false, nb == 32, rd, v, rf - V0);
            } else {
                self.c.vex_rm(0x66, 3, 0x0C, false, nb == 32, rd, v, x::at(bv, ov as i32));
            }
            self.c.byte((1u32 << nb / 4) - (1u32 << pb / 4));
            return;
        }
        if pb == 12 {
            // The fallback's copy first: the result's register may be the fallback's.
            if rf != NOREG {
                self.c.vmov(t, rf - V0);
            } else {
                self.c.vload(16, t, x::at(bv, ov as i32));
            }
            let rd = self.vec_def(i) - V0;
            self.lead_load(rd, v, r0, 0, pb);
            // t = [f3, f3, v2, v2], then rd = [v0, v1, v2, f3].
            self.c.sse_rr(0, 0x0FC6, t, rd);
            self.c.byte(0xAF);
            self.c.sse_rr(0, 0x0FC6, rd, t);
            self.c.byte(0x24);
            return;
        }
        self.lead_load(v, t, r0, 0, pb);
        let rd = self.vec_def(i) - V0;
        if rf != NOREG {
            self.c.vmov(rd, rf - V0);
        } else {
            self.c.vload(16, rd, x::at(bv, ov as i32));
        }
        // The fallback's copy takes the first 4 or 8 bytes: `movss`, `movsd`.
        self.c.sse_rr(ast::pick(pb == 4, 0xF3u32, 0xF2u32), 0x0F10, rd, v);
    }

    // Masked store of the first `pb` bytes of vector `vv` at pointer `r0` (`front_reg`) from its register:
    // the parts of 16, 8 and 4 bytes, the upper half through VEXTRACTF128, the third dword through
    // `pshufd`.
    fn front_store(self: &mut Self, r0: u8, pb: u32, vv: Value) {
        let rv = self.vec_use(vv, self.vs0) - V0;
        let t = self.vs1 - V0;
        let mut src = rv;
        let mut off: i32 = 0;
        let mut m = pb;
        if pb > 16 {
            self.c.vstore(16, rv, x::at(r0, 0));
            self.c.vex_rr(0x66, 3, 0x19, false, true, rv, 0, t);
            self.c.byte(1);
            src = t;
            off = 16;
            m = pb - 16;
        }
        self.c.vstore(ast::pick(m == 12, 8u32, m), src, x::at(r0, off));
        if m == 12 {
            self.shuf(0x66, t, src, 2);
            self.c.vstore(4, t, x::at(r0, off + 8));
        }
    }

    // Gather `i` of `gather_reg` from the slice at `ops[0]`: VGATHERDPS, VPGATHERDD, VGATHERQPD or
    // VPGATHERQQ of every lane (the mask register all ones, the result zeroed first: the instruction
    // merges into it). The instruction extends a 4-byte index by its sign and the index has none: the
    // index with its top bit flipped, from the pointer plus 2^31 elements.
    fn gather_all(self: &mut Self, i: u32, t: Inst, ops: &[Value; 4]) {
        let lt = lane_type(t.ty);
        let wide = type_bytes(lt, 8) == 8;
        let l = type_bytes(t.ty, 8) == 32;
        let r0 = self.reg(ops[0]);
        let p = S0;
        let m = self.vs1 - V0;
        let s = self.vs0 - V0;
        self.c.load(8, false, p, x::at(r0, 0));
        // vpcmpeqd m, m, m.
        self.c.vex_rr(0x66, 1, 0x76, false, l, m, m, m);
        let ri = self.cr.va[self.cr.vx(ops[1]) as usize].reg;
        if ri != NOREG {
            self.cr.lock |= bit(ri);
        }
        let rd = self.vec_def(i) - V0;
        let mut ix = s;
        if !wide {
            // vpslld s, m, 31; vpxor s, s, index.
            self.c.vex_rr(0x66, 1, 0x72, false, l, 6, s, m);
            self.c.byte(31);
            if ri != NOREG {
                self.c.vex_rr(0x66, 1, 0xEF, false, l, s, s, ri - V0);
            } else {
                let (bi, oi) = self.mloc(ops[1]);
                self.c.vex_rm(0x66, 1, 0xEF, false, l, s, s, x::at(bi, oi as i32));
            }
            self.c.mov_ri(S1, 1u64 << 33);
            self.c.alu_rr(x::ADD, 8, p, S1);
        } else if ri == NOREG {
            let (bi, oi) = self.mloc(ops[1]);
            self.c.vload(ast::pick(l, 32u32, 16), s, x::at(bi, oi as i32));
        } else if ri - V0 == rd || ri - V0 == 4 {
            // The index apart from the result, and in no register whose number means no index (VSIB): vpor.
            self.c.vex_rr(0x66, 1, 0xEB, false, l, s, ri - V0, ri - V0);
        } else {
            ix = ri - V0;
        }
        // vpxor rd, rd, rd.
        self.c.vex_rr(0x66, 1, 0xEF, false, false, rd, rd, rd);
        let opc = ast::pick(is_float(lt), 0x92u32, 0x90) + wide as u32;
        self.c.vex_rm(0x66, 2, opc, wide, l, rd, m, x::ix(p, ix, ast::pick(wide, 3u8, 2), 0));
    }

    // `vmem_masked` of an access of at most 32 bytes through pointer `r0` under constant mask `km`, not of
    // the first lanes of a vector in a register (`front_reg`): no lane is tested. A store copies the bytes
    // of each run of active lanes from the value's home, a load copies the runs onto the fallback's copy.
    fn mask_const(self: &mut Self, i: u32, store: bool, r0: u8, km: u64, vv: Value, vt: u8) {
        let eb = type_bytes(lane_type(vt), 8);
        let n = lanes(vt);
        let nb = n * eb;
        let (bv, ov) = self.mloc(vv);
        let mut d: i64 = 0;
        if !store {
            d = self.cr.mdef(i);
            self.copy_mem(x::RSP, d, bv, ov, nb);
        }
        // Each step takes one lane or one run: at most `n` steps.
        let mut k: u32 = 0;
        while k < n {
            if (km >> k as u64 & 1) == 0 {
                k += 1;
                continue;
            }
            let k0 = k;
            while k < n && (km >> k as u64 & 1) != 0 {
                k += 1;
            }
            let at = (k0 * eb) as i64;
            if store {
                self.copy_mem(r0, at, bv, ov + at, (k - k0) * eb);
            } else {
                self.copy_mem(x::RSP, d + at, r0, at, (k - k0) * eb);
            }
        }
    }

    // The bounds trap of lane `k`: element `xv` (+ k from start when `start`) of `len`.
    fn lane_oob(self: &mut Self, k: u32, xv: u8, len: u8, start: bool) {
        self.c.mov_rr(8, S1, len);
        if xv != S0 {
            self.c.mov_rr(8, S0, xv);
        }
        self.c.mov_ri(self.arg(0), k);
        self.c.mov_rr(8, self.arg(1), S0);
        self.c.mov_rr(8, self.arg(2), S1);
        self.c.mov_ri(self.arg(3), start as u64);
        self.call_sym("__sc_lane_bounds");
    }

    // The reductions and `dot` (the evaluator's `vreduce`): a left-to-right fold, the halving tree, the
    // lowest extreme lane, or the exact-result test; the result into instruction `i`'s register.
    fn vreduce(self: &mut Self, i: u32, t: Inst, c: u8, sg: bool, ops: &[Value; 4], tys: &[u8; 4]) {
        let vt = tys[0];
        let lt = lane_type(vt);
        let n = lanes(vt);
        if c == core::SIMD_REDUCE_ADD_OVF || c == core::SIMD_REDUCE_MUL_OVF {
            self.reduce_ovf(i, c == core::SIMD_REDUCE_ADD_OVF, ops[0], lt, sg);
            return;
        }
        if c >= core::SIMD_ARG_MIN && c <= core::SIMD_ARG_MAX_NUM {
            self.reduce_arg(i, c == core::SIMD_ARG_MIN || c == core::SIMD_ARG_MIN_NUM, ops[0], lt, sg);
            return;
        }
        // The accumulator's type: the result's (`dot` widens each product to it).
        let at = t.ty;
        let add = c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_ORD || c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_DOT;
        let mul = c == core::SIMD_REDUCE_MUL || c == core::SIMD_REDUCE_MUL_ORD || c == core::SIMD_REDUCE_MUL_TREE;
        let dot = c == core::SIMD_DOT;
        if is_float(lt) {
            if self.reduce_reg(t) {
                self.reduce_tree(i, ops[0], lt == T_F64);
                return;
            }
            self.reduce_float(i, c, add, mul, dot, at, ops, lt, n);
            return;
        }
        if self.reduce_reg(t) {
            self.reduce_halves(i, c, sg, ops[0], type_bits(lt, self.cr.ptr));
            return;
        }
        let xr = self.tmp(false);
        let yr = self.tmp(false);
        let acc = self.tmp(false);
        if dot {
            self.c.alu_rr(x::XOR, 4, acc, acc);
        } else {
            self.ld_lane(acc, ops[0], 0, lt, sg, false);
        }
        let from: u32 = ast::pick(dot, 0, 1);
        let lt_c = ast::pick(sg, x::CC_L, x::CC_B);
        for k in from..n {
            self.ld_lane(xr, ops[0], k, lt, sg, false);
            if dot {
                self.ld_lane(yr, ops[1], k, lt, sg, false);
                self.c.imul_rr(8, xr, yr);
                self.c.alu_rr(x::ADD, 8, acc, xr);
            } else if c == core::SIMD_REDUCE_AND || c == core::SIMD_REDUCE_OR || c == core::SIMD_REDUCE_XOR {
                self.c.alu_rr(
                    if c == core::SIMD_REDUCE_AND {
                        x::AND
                    } else if c == core::SIMD_REDUCE_OR {
                        x::OR
                    } else {
                        x::XOR
                    },
                    8,
                    acc,
                    xr,
                );
            } else if add {
                self.c.alu_rr(x::ADD, 8, acc, xr);
            } else if mul {
                self.c.imul_rr(8, acc, xr);
            } else {
                // min takes a lane below the accumulator, max one not below: both stay extended.
                self.c.alu_rr(x::CMP, 8, xr, acc);
                self.c.cmov(
                    if c == core::SIMD_REDUCE_MIN {
                        lt_c
                    } else {
                        x::invert(lt_c)
                    },
                    8,
                    acc,
                    xr,
                );
            }
        }
        let rd = self.def(i);
        self.c.mov_rr(8, rd, acc);
    }

    // Whether `O_VOP` `t` is a reduction of a vector of 16 bytes or more in a register that vector registers
    // compute: an integer sum, `and`, `or`, `xor`, minimum or maximum at its lanes' width (`reduce_halves`),
    // or a float sum by halves (`reduce_tree`). A wider vector's halves combine down to 16 bytes first
    // (`reduce_wide`).
    const fn reduce_reg(self: &Self, t: Inst) bool {
        let code = (t.aux & VOP_CODE) as u32;
        if t.op != O_VOP || code < core::OP_SIMD || code >= core::OP_CMP_LANES || t.b != 1 {
            return false;
        }
        let c = (code - core::OP_SIMD) as u8;
        let vt = self.cr.vt(self.cr.b().pool[t.a as usize]);
        let lt = lane_type(vt);
        let ints = c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_AND || c == core::SIMD_REDUCE_OR || c == core::SIMD_REDUCE_XOR || c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX;
        let kind = if is_float(lt) {
            c == core::SIMD_REDUCE_ADD_TREE && t.ty == lt
        } else {
            ints && type_bits(t.ty, self.cr.ptr) == type_bits(lt, self.cr.ptr)
        };
        return kind && is_vec(vt) && type_bytes(vt, self.cr.ptr) >= 16 && self.in_reg(vt);
    }

    // Vector `v` of a reduction of rule `c` (`reduce_reg`; signed lanes with `sg`) as the 16 bytes that
    // reduce to the same value, in a register: `v` itself, or of a wider one its upper half (VEXTRACTF128,
    // VEXTRACTF64X4) combined onto its lower half, the lower lane the first operand, until 16 bytes are
    // left (a minimum or maximum of 8-byte lanes by `lane_ext8`).
    fn reduce_wide(self: &mut Self, v: Value, c: u8, sg: bool) u8 {
        let vt = self.cr.vt(v);
        let lt = lane_type(vt);
        let lb = type_bits(lt, 8);
        let mut nb = type_bytes(vt, 8);
        let mut cur = self.vec_use(v, self.vs0) - V0;
        if nb == 16 {
            return cur;
        }
        let w = self.tmp(true) - V0;
        let h = self.vs1 - V0;
        let ext = c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX;
        // The scratch registers of a minimum or maximum of 8-byte lanes (`lane_ext8`).
        let (s, g) = if ext && lb == 64 {
            (self.tmp(true) - V0, self.tmp(true) - V0)
        } else {
            (NOREG, NOREG)
        };
        // Each step halves `nb`: at most 2 steps.
        while nb > 16 {
            if nb == 64 {
                self.c.evex_rr(0x66, 3, 0x1B, true, cur, 0, h);
            } else {
                self.c.vex_rr(0x66, 3, 0x19, false, true, cur, 0, h);
            }
            self.c.byte(1);
            nb /= 2;
            if is_float(lt) {
                self.fop(nb, lt == T_F64, 0x58, w, cur, h);
            } else if ext && lb == 64 {
                self.lane_ext8(c == core::SIMD_REDUCE_MIN, sg, nb == 32, w, cur, h, s, g);
            } else if ext {
                self.lane_ext(c == core::SIMD_REDUCE_MIN, sg, lb, nb == 32, w, cur, h);
            } else {
                self.c.vex_rr(0x66, 1, reduce_op(c, lb) & 0xFF, false, nb == 32, w, cur, h);
            }
            cur = w;
        }
        return cur;
    }

    // xmm (ymm with `y`) `dst` = the minimum (`lo`) or maximum of the 8-byte lanes of `a` and `b`, signed
    // with `sg` (AVX2): VPCMPGTQ's mask of the lanes where `a` is greater, of operands whose sign bits are
    // flipped when unsigned (the sign bits: VPCMPEQQ's ones shifted left by 63), then VPBLENDVB, which
    // takes `b` there for the minimum and `a` for the maximum. `s` and `g` are scratch; `a` and `b` keep
    // their values unless one is `dst`.
    fn lane_ext8(self: &mut Self, lo: bool, sg: bool, y: bool, dst: u8, a: u8, b: u8, s: u8, g: u8) {
        let mut x = a;
        let mut z = b;
        if !sg {
            self.c.vex_rr(0x66, 2, 0x29, false, y, s, s, s);
            self.c.vex_rr(0x66, 1, 0x73, false, y, 6, s, s);
            self.c.byte(63);
            self.c.vex_rr(0x66, 1, 0xEF, false, y, g, a, s);
            self.c.vex_rr(0x66, 1, 0xEF, false, y, s, b, s);
            x = g;
            z = s;
        }
        self.c.vex_rr(0x66, 2, 0x37, false, y, g, x, z);
        if lo {
            self.c.vex_rr(0x66, 3, 0x4C, false, y, dst, a, b);
        } else {
            self.c.vex_rr(0x66, 3, 0x4C, false, y, dst, b, a);
        }
        self.c.byte((g as u32 & 15) << 4);
    }

    // The float sum by halves of vector `v` (`reduce_reg`; doubles with `dd`) into instruction `i`: of its
    // 16 bytes (`reduce_wide`) the upper half (`pshufd` across the qwords) added onto the lower, then of
    // four lanes lane 1 onto lane 0, each sum's first operand the lower one as the lane loop's.
    fn reduce_tree(self: &mut Self, i: u32, v: Value, dd: bool) {
        let rv = self.reduce_wide(v, core::SIMD_REDUCE_ADD_TREE, false);
        let ta = self.tmp(true) - V0;
        let tb = self.tmp(true) - V0;
        self.shuf(0x66, ta, rv, 0x4E);
        self.fop(16, dd, 0x58, tb, rv, ta);
        if !dd {
            self.shuf(0x66, ta, tb, 0x55);
            self.fop(16, dd, 0x58, tb, tb, ta);
        }
        let rd = self.def(i);
        self.c.vmov(rd - V0, tb);
    }

    // Whether `O_VOP` `t` is the lanes' minimum or maximum of two vectors of integer lanes of at most 4
    // bytes in registers: 16 bytes in xmm registers, or 32 in ymm registers under AVX2 (`lane_ext`).
    const fn ext_reg(self: &Self, t: Inst) bool {
        let code = (t.aux & VOP_CODE) as u32;
        if t.op != O_VOP || code != core::OP_SIMD + core::SIMD_MIN as u32 && code != core::OP_SIMD + core::SIMD_MAX as u32 || t.b != 2 {
            return false;
        }
        let lt = lane_type(t.ty);
        let nb = type_bytes(t.ty, 8);
        return is_vec(t.ty) && is_int(lt) && type_bytes(lt, 8) <= 4 && (nb == 16 && in_vreg(t.ty) || nb == 32 && self.avx && self.in_reg(
            t.ty,
        ));
    }

    // Whether `O_VOP` `t` is a saturating sum or difference, or an absolute difference, of two vectors of
    // integer lanes of 1 or 2 bytes in registers (16 bytes; 32 and 64 with AVX2 and AVX-512), which
    // `idiom_lanes` computes there; or a move of the lanes of 2 to 8 bytes of a vector in an xmm register
    // (`lv::lane_perm`, `reverse_lanes`); or the lanes of two vectors in xmm registers, or ymm registers
    // under AVX2, in a row (`lv::lane_slide`, `slide_lanes`); or the bytes of 2- to 8-byte lanes of an xmm
    // register swapped (`swap_lane_bytes`); or the 4-byte lanes of a ymm register moved by a ymm register
    // of indices below 8 (`permutes_lanes`, AVX2).
    const fn idiom_reg(self: &Self, t: Inst) bool {
        if swaps_bytes(t) {
            return in_vreg(t.ty) && type_bytes(t.ty, 8) == 16 && type_bytes(lane_type(t.ty), 8) >= 2;
        }
        if lv::lane_perm(self.cr.b(), t) != 0 {
            return in_vreg(t.ty) && type_bytes(lane_type(t.ty), 8) >= 2;
        }
        if self.pshufb_shuffle(t) {
            return true;
        }
        if lv::lane_slide(self.cr.b(), t) != 0 {
            return in_vreg(t.ty) || type_bytes(t.ty, 8) == 32 && self.in_reg(t.ty);
        }
        if looks_up_bytes(t) {
            return self.tbl_reg(t);
        }
        if permutes_lanes(t) {
            let b = self.cr.b();
            return self.avx && self.cr.vt(b.pool[t.a as usize]) == t.ty && self.cr.vt(b.pool[(t.a + 1) as usize]) == vec_type(
                T_I32,
                8,
            );
        }
        if counts_zeros(t) {
            // VPLZCNTD, VPLZCNTQ where the build has AVX-512 CD and VL (`Package.vec_bits`).
            let eb = type_bytes(lane_type(t.ty), 8);
            return (self.cpu.vec_bits & eb) != 0 && (in_vreg(t.ty) && type_bytes(t.ty, 8) == 16 || self.in_reg(t.ty) && type_bytes(
                t.ty,
                8,
            ) > 16);
        }
        let code = (t.aux & VOP_CODE) as u32;
        if t.op != O_VOP || t.b != 2 || !is_vec(t.ty) || code < core::OP_SIMD || code >= core::OP_CMP_LANES {
            return false;
        }
        let c = (code - core::OP_SIMD) as u8;
        if c != core::SIMD_SAT_ADD && c != core::SIMD_SAT_SUB && c != core::SIMD_ABS_DIFF {
            return false;
        }
        let lt = lane_type(t.ty);
        let nb = type_bytes(t.ty, 8);
        return is_int(lt) && type_bytes(lt, 8) <= 2 && (nb == 16 && in_vreg(t.ty) || nb > 16 && self.in_reg(t.ty));
    }

    // Whether `O_VOP` `t` is a lane operation of float vectors in registers (8 or 16 bytes; 32 and 64 with
    // AVX2 and AVX-512) that `float_lanes` computes there: the absolute value, floor, ceil and trunc
    // (SSE4.1, which AVX has), the fused multiply-add (the processor's `fma`), C's `fmin` and `fmax`
    // (VOP_NUM).
    const fn float_reg(self: &Self, t: Inst) bool {
        let code = (t.aux & VOP_CODE) as u32;
        if t.op != O_VOP || !is_vec(t.ty) || !is_float(lane_type(t.ty)) || code < core::OP_SIMD || code >= core::OP_CMP_LANES {
            return false;
        }
        let c = (code - core::OP_SIMD) as u8;
        let nb = type_bytes(t.ty, 8);
        let round = c == core::SIMD_FLOOR || c == core::SIMD_CEIL || c == core::SIMD_TRUNC;
        let num = (c == core::SIMD_MIN || c == core::SIMD_MAX) && (t.aux & VOP_NUM) != 0;
        if !(c == core::SIMD_ABS || round && (self.cpu.sse41 || nb > 16) || c == core::SIMD_FMA && self.cpu.fma || num) || !(in_vreg(
            t.ty,
        ) || nb > 16 && self.in_reg(t.ty)) {
            return false;
        }
        for k in 0..t.b {
            if self.cr.vt(self.cr.b().pool[(t.a + k) as usize]) != t.ty {
                return false;
            }
        }
        return true;
    }

    // Float lane operation `t` (`float_reg`: rule `c`) of `ops` into vector `i`: ANDPS of the lanes and their
    // magnitude mask; ROUNDPS (VRNDSCALEPS on 64 bytes); VFMADD213PS or VFMADD231PS; C's `fmax` and `fmin`
    // as their scalar rows' (`target::x64intrin`) packed forms, so each lane gives what the call gives.
    // The PD forms for f64 lanes.
    fn float_lanes(self: &mut Self, i: u32, t: Inst, c: u8, ops: &[Value; 4]) {
        let nb = type_bytes(t.ty, 8);
        let dd = lane_type(t.ty) == T_F64;
        let pfx = dd as u32 * 0x66;
        // SSE4.1's `blendvps` of C's `fmin` and `fmax` takes its mask in xmm0, which no operand holds then;
        // not over a value the plan keeps there (`float_reg`: the operation writes no home).
        let mm = c == core::SIMD_MIN || c == core::SIMD_MAX;
        let o0 = self.cr.owner[V0 as usize];
        let xmm0 = mm && (t.aux & VOP_NUMBER) == 0 && nb == 16 && !self.avx && self.cpu.sse41 && !self.ordinary_lanes(
            ops[1],
        ) && !self.ordinary_lanes(ops[0]) && (o0 == NONE || self.cr.va[o0 as usize].home != H_FIXED);
        if xmm0 {
            self.vacate(V0);
        }
        let rx = self.vec_use(ops[0], self.vs0) - V0;
        if c == core::SIMD_ABS {
            let mut ws = Vector::<u64>::new();
            for _ in 0..(nb / 8).max(2) {
                ws.push(ast::pick(dd, 0x7FFFFFFFFFFFFFFFu64, 0x7FFFFFFF7FFFFFFFu64));
            }
            let k = self.const_sym(&ws);
            let rd = self.def_over(i, ops[0], rx + V0) - V0;
            if nb <= 16 {
                self.c.vmov(rd, rx);
                self.c.rm(pfx, 0x0F54, false, rd, x::rip(), false);
                self.reloc_rip(x::R_PC32, k, 0);
                return;
            }
            let s = self.vs1 - V0;
            self.c.vload(nb, s, x::rip());
            self.reloc_rip(x::R_PC32, k, 0);
            self.fop(nb, dd, 0x54, rd, rx, s);
            return;
        }
        if c == core::SIMD_FLOOR || c == core::SIMD_CEIL || c == core::SIMD_TRUNC {
            let imm: u32 = if c == core::SIMD_FLOOR {
                9
            } else if c == core::SIMD_CEIL {
                10
            } else {
                11
            };
            let rd = self.def_over(i, ops[0], rx + V0) - V0;
            if nb <= 16 && !self.avx {
                self.c.sse_rr(0x66, 0x0F3A08 + dd as u32, rd, rx);
            } else if nb <= 32 {
                self.c.vex_rr(0x66, 3, 0x08 + dd as u32, false, nb == 32, rd, 0, rx);
            } else {
                self.c.evex_rr(0x66, 3, 0x08 + dd as u32, dd, rd, 0, rx);
            }
            self.c.byte(imm);
            return;
        }
        let ry = self.vec_use(ops[1], self.vs1) - V0;
        if c == core::SIMD_FMA {
            // x * y + z: VFMADD213 over a register that holds x or y, VFMADD231 over one that holds z.
            let zs = self.tmp(true);
            let rz = self.vec_use(ops[2], zs) - V0;
            let rd = self.def_over(i, ops[0], rx + V0) - V0;
            let (opc, s1, s2) = if rd == rz && rd != rx && rd != ry {
                (0xB8u32, rx, ry)
            } else if rd == ry && rd != rx {
                (0xA8u32, rx, rz)
            } else {
                (0xA8u32, ry, rz)
            };
            if rd != rx && rd != ry && rd != rz {
                self.fop(nb, dd, 0x28, rd, 0, rx);
            }
            if nb == 64 {
                self.c.evex_rr(0x66, 2, opc, dd, rd, s1, s2);
            } else {
                self.c.vex_rr(0x66, 2, opc, dd, nb == 32, rd, s1, s2);
            }
            return;
        }
        let lo = c == core::SIMD_MIN;
        // A constant operand with no NaN and no zero lane goes second to MINPS/MAXPS: a NaN lane of the
        // other gives it, as C's does, and no two zeros tie.
        let ky = self.ordinary_lanes(ops[1]);
        if ky || self.ordinary_lanes(ops[0]) {
            let (p, q, pv) = if ky {
                (rx, ry, ops[0])
            } else {
                (ry, rx, ops[1])
            };
            let rd = self.def_over(i, pv, p + V0) - V0;
            self.fop(nb, dd, ast::pick(lo, 0x5Du32, 0x5Fu32), rd, p, q);
            return;
        }
        // fmax: (y != x | y) & max(y, x), which keeps +0 over -0; fmin: (y == x & y) | min(y, x), which keeps
        // -0. Then y where x is a NaN.
        let a = self.tmp(true) - V0;
        let b = self.tmp(true) - V0;
        if (t.aux & VOP_NUMBER) != 0 {
            // A number x: min(y, x) or max(y, x) gives it for a NaN y. The comparison (either order) is
            // made in the result's register, over an x that ends here.
            let rd = self.def_over(i, ops[0], rx + V0) - V0;
            let m = ast::pick(rd == ry, a, rd);
            self.fop(nb, dd, ast::pick(lo, 0x5Du32, 0x5Fu32), b, ry, rx);
            self.fop_cmp(nb, dd, ast::pick(lo, 0u32, 4u32), m, rx, ry);
            self.fop(nb, dd, ast::pick(lo, 0x54u32, 0x56u32), m, m, ry);
            self.fop(nb, dd, ast::pick(lo, 0x56u32, 0x54u32), m, m, b);
            if m != rd {
                self.fop(nb, dd, 0x28, rd, 0, m);
            }
            return;
        }
        // The operand a NaN lane of the other gives, `q`, takes the role of y: the second one, or the first
        // for two NaNs to give it (VOP_FIRST).
        let (rp, rq) = if (t.aux & VOP_FIRST) != 0 {
            (ry, rx)
        } else {
            (rx, ry)
        };
        self.fop_cmp(nb, dd, ast::pick(lo, 0u32, 4u32), a, rq, rp);
        self.fop(nb, dd, ast::pick(lo, 0x54u32, 0x56u32), a, a, rq);
        self.fop(nb, dd, ast::pick(lo, 0x5Du32, 0x5Fu32), b, rq, rp);
        self.fop(nb, dd, ast::pick(lo, 0x56u32, 0x54u32), b, b, a);
        // The NaN lanes' mask, then y under it: `vblendvps` (AVX: VEX.66.0F3A 4A, 4B for doubles, the mask's
        // register in the immediate's high bits), `blendvps` (SSE4.1: 66 0F 38 14, 15, the mask in xmm0), else
        // y ^ (~mask & (b ^ y)) (`xorps`, `andnps`, `xorps`), the mask made in the result's register (over
        // an x that ends here: a loop's accumulator keeps its register) unless that one holds y.
        if !xmm0 && (nb > 32 || !self.avx) {
            let rd = self.def_over(i, ops[0], rx + V0) - V0;
            let m = ast::pick(rd == rq, a, rd);
            self.fop_cmp(nb, dd, 3, m, rp, rp);
            self.fop(nb, dd, 0x57, b, b, rq);
            self.fop(nb, dd, 0x55, m, m, b);
            self.fop(nb, dd, 0x57, m, m, rq);
            if m != rd {
                self.fop(nb, dd, 0x28, rd, 0, m);
            }
            return;
        }
        let r = if xmm0 {
            self.fop_cmp(nb, dd, 3, 0, rp, rp);
            self.c.sse_rr(0x66, 0x0F3814 + dd as u32, b, rq);
            b
        } else {
            self.fop_cmp(nb, dd, 3, a, rp, rp);
            self.c.vex_rr(0x66, 3, 0x4A + dd as u32, false, nb == 32, a, b, rq);
            self.c.byte(a << 4);
            a
        };
        // The result takes temporary `r` unless it shares a loop parameter's register.
        let rd = self.def_over(i, ops[0], r + V0) - V0;
        if rd != r {
            self.fop(nb, dd, 0x28, rd, 0, r);
        }
    }

    // Whether value `v` is a constant vector (`wconst`) of zero bits.
    const fn zero_vec(self: &Self, v: Value) bool {
        if (v & (VPARAM | VFLAG)) != 0 || self.cr.b().insts[v as usize].op != O_WCONST {
            return false;
        }
        let t = self.cr.b().insts[v as usize];
        for k in 0..t.b {
            if self.cr.b().words[(t.a + k) as usize] != 0 {
                return false;
            }
        }
        return true;
    }

    // Whether value `v` is a constant float vector (`wconst`) whose lanes are neither NaN nor zero.
    const fn ordinary_lanes(self: &Self, v: Value) bool {
        if (v & (VPARAM | VFLAG)) != 0 || self.cr.b().insts[v as usize].op != O_WCONST {
            return false;
        }
        let t = self.cr.b().insts[v as usize];
        let dd = lane_type(t.ty) == T_F64;
        for k in 0..t.b {
            let w = self.cr.b().words[(t.a + k) as usize];
            for h in 0..2 - dd as u32 {
                let m = if dd {
                    w & 0x7FFFFFFFFFFFFFFF
                } else {
                    w >> (32 * h) as u64 & 0x7FFFFFFF
                };
                let inf = ast::pick(dd, 0x7FF0000000000000u64, 0x7F800000u64);
                if m == 0 || m > inf {
                    return false;
                }
            }
        }
        return true;
    }

    // `rd` = `rx` op `ry` for the float vector instruction `opc` of opcode map 0F (the PS form, PD when
    // `dd`) on `nb` bytes: VEX.256 on 32, EVEX.512 on 64; VEX.128 on 16 or fewer with AVX2, else SSE (`rx`
    // copied into `rd` first, through a temporary when `rd` holds `ry`). `opc` 0x28 (MOVAPS) copies `ry`.
    fn fop(self: &mut Self, nb: u32, dd: bool, opc: u32, rd: u8, rx: u8, ry: u8) {
        let pfx = dd as u32 * 0x66;
        if nb == 64 {
            self.c.evex_rr(pfx, 1, opc, dd, rd, rx, ry);
            return;
        }
        if nb == 32 || self.avx {
            if opc != 0x28 || rd != ry {
                self.c.vex_rr(pfx, 1, opc, false, nb == 32, rd, rx, ry);
            }
            return;
        }
        if opc == 0x28 {
            self.c.vmov(rd, ry);
            return;
        }
        if rd == ry && rd != rx {
            let s = self.tmp(true) - V0;
            self.c.vmov(s, ry);
            self.c.vmov(rd, rx);
            self.c.sse_rr(pfx, 0x0F00 | opc, rd, s);
            return;
        }
        self.c.vmov(rd, rx);
        self.c.sse_rr(pfx, 0x0F00 | opc, rd, ry);
    }

    // `rd` = the lane masks of comparison predicate `imm` (CMPPS's) of `rx` and `ry`, as `fop`; on 64 bytes
    // through mask register k1 (VPMOVM2D, VPMOVM2Q).
    fn fop_cmp(self: &mut Self, nb: u32, dd: bool, imm: u32, rd: u8, rx: u8, ry: u8) {
        if nb == 64 {
            self.c.evex_rr(dd as u32 * 0x66, 1, 0xC2, dd, 1, rx, ry);
            self.c.byte(imm);
            self.c.evex_rr(0xF3, 2, 0x38, dd, rd, 0, 1);
            return;
        }
        self.fop(nb, dd, 0xC2, rd, rx, ry);
        self.c.byte(imm);
    }

    // Vector `i`: the lanes of vectors `a` and `b` in a row from byte `lv::lane_slide` of `a` (`idiom_reg`):
    // with SSE4.1 (SSSE3's) PALIGNR of a copy of `b` by `a`; else `b` shifted up by the bytes `a` keeps or'ed
    // with `a` shifted down (PSLLDQ, PSRLDQ, POR; of 8 bytes PSLLQ and PSRLQ in bits); of 32 bytes (AVX2)
    // VPERM2I128 and VPALIGNR.
    fn slide_lanes(self: &mut Self, i: u32, t: Inst, a: Value, b: Value) {
        let sb = lv::lane_slide(self.cr.b(), t);
        let nb = type_bytes(t.ty, 8);
        let rx = self.vec_use(a, self.vs0) - V0;
        let ry = self.vec_use(b, self.vs1) - V0;
        let ta = self.tmp(true) - V0;
        if nb == 32 {
            // AVX2: `vperm2i128` (66.0F3A.W0 46, 0x21) puts the first's high half below the second's low
            // half; `vpalignr` (66.0F3A 0F) then takes each 16-byte half's bytes in a row from those and
            // the first's (up to 16 bytes on) or the second's and those (past 16).
            self.c.vex_rr(0x66, 3, 0x46, false, true, ta, rx, ry);
            self.c.byte(0x21);
            let rd = self.vec_def(i) - V0;
            if sb <= 16 {
                self.c.vex_rr(0x66, 3, 0x0F, false, true, rd, ta, rx);
                self.c.byte(sb as u8);
            } else {
                self.c.vex_rr(0x66, 3, 0x0F, false, true, rd, ry, ta);
                self.c.byte((sb - 16) as u8);
            }
            return;
        }
        self.c.vmov(ta, ry);
        if nb == 16 && self.cpu.sse41 {
            self.c.sse_rr(0x66, 0x0F3A0F, ta, rx);
            self.c.byte(sb as u8);
        } else {
            let tb = self.tmp(true) - V0;
            self.c.vmov(tb, rx);
            if nb == 16 {
                self.c.sse_rr(0x66, 0x0F73, 7, ta);
                self.c.byte((16 - sb) as u8);
                self.c.sse_rr(0x66, 0x0F73, 3, tb);
                self.c.byte(sb as u8);
            } else {
                self.c.sse_rr(0x66, 0x0F73, 6, ta);
                self.c.byte((8 * (8 - sb)) as u8);
                self.c.sse_rr(0x66, 0x0F73, 2, tb);
                self.c.byte((8 * sb) as u8);
            }
            self.c.sse_rr(0x66, 0x0FEB, ta, tb);
        }
        let rd = self.vec_def(i) - V0;
        self.c.vmov(rd, ta);
    }

    // Vector `i`: the bytes of each lane of vector `v` swapped (`idiom_reg`), in SSE2: a lane's 2-byte words
    // reversed (PSHUFLW, PSHUFHW: 4- and 8-byte lanes), then each word's bytes (PSLLW, PSRLW by 8, POR).
    fn swap_lane_bytes(self: &mut Self, i: u32, t: Inst, v: Value) {
        let eb = type_bytes(lane_type(t.ty), 8);
        let rx = self.vec_use(v, self.vs0) - V0;
        let rd = self.vec_def(i) - V0;
        if eb == 2 {
            self.c.vmov(rd, rx);
        } else {
            let imm = ast::pick(eb == 4, 0xB1u8, 0x1B);
            self.c.sse_rr(0xF2, 0x0F70, rd, rx);
            self.c.byte(imm);
            self.c.sse_rr(0xF3, 0x0F70, rd, rd);
            self.c.byte(imm);
        }
        let s = self.tmp(true) - V0;
        self.c.vmov(s, rd);
        self.c.sse_rr(0x66, 0x0F71, 6, rd);
        self.c.byte(8);
        self.c.sse_rr(0x66, 0x0F71, 2, s);
        self.c.byte(8);
        self.c.sse_rr(0x66, 0x0FEB, rd, s);
    }

    // Whether `vop` `t` is a `shuffle` of two or three vectors of its own type of 8 or 16 bytes by a constant
    // index list that SSSE3's PSHUFB computes (`pshufb_lanes`; `Package.vec_perm3`, set with SSSE3 alone).
    const fn pshufb_shuffle(self: &Self, t: Inst) bool {
        if t.op != O_VOP || (t.aux & VOP_CODE) as u32 != core::OP_SIMD + core::SIMD_SHUFFLE as u32 || t.b < 2 || t.b > 3 || t.c == VNONE || self.cpu.vec_perm3 == 0 || !in_vreg(
            t.ty,
        ) {
            return false;
        }
        let b = self.cr.b();
        let nb = type_bytes(t.ty, 8);
        if nb != 8 && nb != 16 || b.pool[t.c as usize] != lanes(t.ty) {
            return false;
        }
        for o in 0..t.b {
            if self.cr.vt(b.pool[(t.a + o) as usize]) != t.ty {
                return false;
            }
        }
        return true;
    }

    // Shuffle `t` of vectors `ops` into vector `i` (`pshufb_shuffle`): per operand a copy, PSHUFB by a mask of
    // the bytes it gives (0x80, a zero, where another gives them) in the body's constants, then POR of the
    // copies; two temporaries, the operands and the result (`vneed`).
    fn pshufb_lanes(self: &mut Self, i: u32, t: Inst, ops: &[Value; 4]) {
        let nb = type_bytes(t.ty, 8);
        let n = lanes(t.ty);
        let eb = nb / n;
        let acc = self.tmp(true) - V0;
        let tw = self.tmp(true) - V0;
        for o in 0..t.b {
            let mut w: [u64; 2] = [0x8080808080808080, 0x8080808080808080];
            for m in 0..n {
                let j = self.cr.b().pool[(t.c + 1 + m) as usize];
                for y in 0..eb {
                    let at = m * eb + y;
                    let byte = if j / n == o {
                        (j % n * eb + y) as u64
                    } else {
                        0x80
                    };
                    w[(at / 8) as usize] = w[(at / 8) as usize] & ~(0xFFu64 << (at % 8 * 8) as u64) | byte << (at % 8 * 8) as u64;
                }
            }
            let ro = self.vec_use(ops[o as usize], self.vs0) - V0;
            let d = ast::pick(o == 0, acc, tw);
            // The mask in the constants (16-byte aligned, `const_sym`).
            let k = self.const_sym(w[0..2]);
            self.pshufb(16, d, ro, NOREG, k);
            if o != 0 {
                self.c.sse_rr(0x66, 0x0FEB, acc, tw);
            }
        }
        let rd = self.vec_def(i) - V0;
        self.c.vmov(rd, acc);
    }

    // Vector `i`: the lanes of vector `v` moved by `lv::lane_perm` (`idiom_reg`): 2-byte lanes reversed in each
    // qword (PSHUFLW, PSHUFHW); 4-byte ones by PSHUFD of the dwords; the qwords swapped by PSHUFD.
    fn reverse_lanes(self: &mut Self, i: u32, t: Inst, v: Value) {
        let f = lv::lane_perm(self.cr.b(), t);
        let eb = type_bytes(lane_type(t.ty), 8);
        let rx = self.vec_use(v, self.vs0) - V0;
        let rd = self.vec_def(i) - V0;
        let mut src = rx;
        if eb == 2 && (f & lv::PERM_REV8) != 0 {
            self.c.sse_rr(0xF2, 0x0F70, rd, src);
            self.c.byte(0x1B);
            self.c.sse_rr(0xF3, 0x0F70, rd, rd);
            self.c.byte(0x1B);
            if (f & lv::PERM_SWAP8) == 0 {
                return;
            }
            src = rd;
        }
        self.c.sse_rr(0x66, 0x0F70, rd, src);
        self.c.byte(
            if eb == 4 && f == lv::PERM_REV8 {
                0xB1u8
            } else if eb == 4 && f != lv::PERM_SWAP8 {
                0x1Bu8
            } else {
                0x4Eu8
            },
        );
    }

    // Idiom `t` (`idiom_reg`: rule `c`, signed `sg`) of `ops` into vector `i`: PADDUS, PADDS, PSUBUS or PSUBS;
    // an unsigned absolute difference as the `or` of the two saturating differences, a signed one as the
    // larger lane less the smaller (PMAXS, PMINS; bytes without SSE4.1 as the difference, negated where the
    // second is greater: PCMPGT, PXOR, PSUB).
    fn idiom_lanes(self: &mut Self, i: u32, t: Inst, c: u8, sg: bool, ops: &[Value; 4]) {
        let nb = type_bytes(t.ty, 8);
        let wb = (type_bytes(lane_type(t.ty), 8) == 2) as u32;
        let rx = self.vec_use(ops[0], self.vs0) - V0;
        let ry = self.vec_use(ops[1], self.vs1) - V0;
        if c == core::SIMD_SAT_ADD || c == core::SIMD_SAT_SUB {
            let base: u32 = if c == core::SIMD_SAT_ADD && sg {
                0xEC
            } else if c == core::SIMD_SAT_ADD {
                0xDC
            } else if sg {
                0xE8
            } else {
                0xD8
            };
            // Over the first operand's register when it dies here.
            let rd = self.def_over(i, ops[0], rx + V0) - V0;
            self.op3(1, base + wb, false, nb, rd, rx, ry);
            return;
        }
        let ta = self.tmp(true) - V0;
        let tb = self.tmp(true) - V0;
        if !sg {
            self.op3(1, 0xD8 + wb, false, nb, ta, rx, ry);
            self.op3(1, 0xD8 + wb, false, nb, tb, ry, rx);
            let rd = self.vec_def(i) - V0;
            self.op3(1, 0xEB, false, nb, rd, ta, tb);
            return;
        }
        if wb == 1 || nb > 16 || self.cpu.sse41 {
            if wb == 1 {
                self.op3(1, 0xEE, false, nb, ta, rx, ry);
                self.op3(1, 0xEA, false, nb, tb, rx, ry);
            } else {
                self.op3(2, 0x3C, false, nb, ta, rx, ry);
                self.op3(2, 0x38, false, nb, tb, rx, ry);
            }
        } else {
            self.op3(1, 0x64, false, nb, tb, ry, rx);
            self.op3(1, 0xF8, false, nb, ta, rx, ry);
            self.op3(1, 0xEF, false, nb, ta, ta, tb);
        }
        let rd = self.vec_def(i) - V0;
        self.op3(1, 0xF8 + wb, false, nb, rd, ta, tb);
    }

    // `rd` = `rx` op `ry` of the 0x66-prefixed integer vector instruction `opc` of opcode map `mm` (1: 0F, 2:
    // 0F38) on `nb` bytes: SSE on 16 (`rx` copied into `rd` first, through a temporary when `rd` holds `ry`),
    // VEX.256 on 32, EVEX.512 (W `ew`) on 64.
    fn op3(self: &mut Self, mm: u32, opc: u32, ew: bool, nb: u32, rd: u8, rx: u8, ry: u8) {
        if nb == 64 {
            self.c.evex_rr(0x66, mm, opc, ew, rd, rx, ry);
            return;
        }
        if nb == 32 {
            self.c.vex_rr(0x66, mm, opc, false, true, rd, rx, ry);
            return;
        }
        let op = if mm == 1 {
            0x0F00 | opc
        } else {
            0x0F3800 | opc
        };
        if rd == ry && rd != rx {
            let s = self.tmp(true) - V0;
            self.c.vmov(s, rx);
            self.c.sse_rr(0x66, op, s, ry);
            self.c.vmov(rd, s);
            return;
        }
        self.c.vmov(rd, rx);
        self.c.sse_rr(0x66, op, rd, ry);
    }

    // Whether `O_VSUMW` `t` sums bytes into 8-byte lanes of a vector in registers (16 bytes; 32 and 64 with
    // AVX2 and AVX-512), which `vsumw` computes there.
    const fn sumw_reg(self: &Self, t: Inst) bool {
        if t.op != O_VSUMW {
            return false;
        }
        let nb = type_bytes(t.ty, 8);
        return type_bytes(lane_type(t.ty), 8) == 8 && type_bytes(lane_type(self.cr.vt(t.b)), 8) == 1 && (nb == 16 && in_vreg(
            t.ty,
        ) || nb > 16 && self.in_reg(t.ty));
    }

    // Whether `O_VDOT` `t` sums pairs of signed 2-byte products into 4-byte lanes of a vector in registers (16
    // bytes; 32 with AVX2), which `vdot` computes there (PMADDWD).
    const fn dot_reg(self: &Self, t: Inst) bool {
        if t.op != O_VDOT || (t.aux & DOT_SIGNED) == 0 {
            return false;
        }
        let nb = type_bytes(t.ty, 8);
        return type_bytes(lane_type(t.ty), 8) == 4 && type_bytes(lane_type(self.cr.vt(t.b)), 8) == 2 && (nb == 16 && in_vreg(
            t.ty,
        ) || nb == 32 && self.in_reg(t.ty));
    }

    // Dot product `t` (`O_VDOT`) into vector `i`: in registers (`dot_reg`) PMADDWD of the operands, then PADDD
    // over the accumulator; else each lane's products, extended by their signedness.
    fn vdot(self: &mut Self, i: u32, t: Inst) {
        let nb = type_bytes(t.ty, 8);
        if self.dot_reg(t) {
            let s = self.tmp(true) - V0;
            let rb = self.vec_use(t.b, self.vs1) - V0;
            let rc = self.vec_use(t.c, self.vs0) - V0;
            self.op3(1, 0xF5, false, nb, s, rb, rc);
            let ra = self.vec_use(t.a, self.vs0);
            let rd = self.def_over(i, t.a, ra) - V0;
            self.op3(1, 0xFE, false, nb, rd, ra - V0, s);
            return;
        }
        let nt = self.cr.vt(t.b);
        let sg = (t.aux & DOT_SIGNED) != 0;
        self.sync(t.a);
        self.sync(t.b);
        self.sync(t.c);
        let d = self.cr.mdef(i);
        let lt = lane_type(t.ty);
        let n = lanes(t.ty);
        let g = lanes(nt) / n;
        let xr = self.tmp(false);
        let yr = self.tmp(false);
        let zr = self.tmp(false);
        for k in 0..n {
            self.ld_lane(xr, t.a, k, lt, false, false);
            for j in 0..g {
                self.ld_lane(yr, t.b, k * g + j, lane_type(nt), sg, false);
                self.ld_lane(zr, t.c, k * g + j, lane_type(nt), sg, false);
                self.c.imul_rr(8, yr, zr);
                self.c.alu_rr(x::ADD, 8, xr, yr);
            }
            self.st_lane(xr, d, k, lt, false);
        }
    }

    // Whether byte lookup `t` (`looks_up_bytes`) runs in registers (`Package.vtbl`, SSSE3): of 16 bytes;
    // of 32 or 64 (AVX2, AVX-512 BW), whose PSHUFB looks up each 16 bytes' indices in their own 16 bytes of
    // the table, when the table repeats one 16-byte constant and each index is below 16 (`small_bytes`).
    const fn tbl_reg(self: &Self, t: Inst) bool {
        let b = self.cr.b();
        let nb = type_bytes(t.ty, 8);
        let tb = b.pool[t.a as usize];
        let ix = b.pool[(t.a + 1) as usize];
        if !self.cpu.vtbl || self.cr.vt(tb) != t.ty || self.cr.vt(ix) != t.ty {
            return false;
        }
        if nb == 16 {
            return in_vreg(t.ty);
        }
        // Of 8 bytes the table's register holds 8 more bytes PSHUFB would read for indices 8 to 15.
        if nb < 16 || !self.in_reg(t.ty) || !small_bytes(b, ix) || (tb & (VPARAM | VFLAG)) != 0 || b.insts[tb as usize].op != O_WCONST {
            return false;
        }
        let w = b.insts[tb as usize].a as usize;
        for k in 2..nb as usize / 8 {
            if b.words[w + k] != b.words[w + k % 2] {
                return false;
            }
        }
        return true;
    }

    // Byte lookup `t` (`tbl_reg`) of table `tb` by indices `ix` into `i` (`pshufb`): an index that may be 16
    // or more first saturated with 0x70 added (PADDUSB, 66 0F DC), which keeps those below 16 in their low
    // bits and sets bit 7 of the others.
    fn shuffle_bytes(self: &mut Self, i: u32, t: Inst, tb: Value, ix: Value) {
        let nb = type_bytes(t.ty, 8);
        let rt = self.vec_use(tb, self.vs0) - V0;
        let mut ri = self.vec_use(ix, self.vs1) - V0;
        if !small_bytes(self.cr.b(), ix) {
            let k = self.tmp(true) - V0;
            self.c.mov_ri(S1, 0x70707070);
            self.c.movd_to_x(4, k, S1);
            self.c.sse_rr(0x66, 0x0F70, k, k);
            self.c.byte(0);
            self.c.sse_rr(0x66, 0x0FDC, k, ri);
            ri = k;
        }
        let rd = self.vec_def(i) - V0;
        self.pshufb(nb, rd, rt, ri, NONE);
    }

    // `rd` = the bytes of `rt` (`nb` bytes) looked up by byte indices (PSHUFB, 66 0F 38 00; VEX and EVEX
    // `vpshufb` on 32 and 64 bytes, each 16 bytes' indices in their own 16): in register `ri`, else (`ri`
    // NOREG) of 16 bytes in the body's constant `k` (`const_sym`), which `rd` takes `rt`'s copy over.
    // An index's low 4 bits pick the byte, its bit 7 set gives 0.
    fn pshufb(self: &mut Self, nb: u32, rd: u8, rt: u8, ri: u8, k: u32) {
        if ri != NOREG {
            self.op3(2, 0x00, false, nb, rd, rt, ri);
            return;
        }
        self.c.vmov(rd, rt);
        self.c.rm(0x66, 0x0F3800, false, rd, x::rip(), false);
        self.reloc_rip(x::R_PC32, k, 0);
    }

    // Whether `O_VMULW` `t` multiplies 4-byte lanes into 8-byte ones of a vector in registers (16 bytes; 32
    // and 64 with AVX2 and AVX-512), its operands in registers too, which `vmulw` computes there.
    const fn mulw_reg(self: &Self, t: Inst) bool {
        if t.op != O_VMULW {
            return false;
        }
        let nb = type_bytes(t.ty, 8);
        return type_bytes(lane_type(t.ty), 8) == 8 && (nb == 16 && in_vreg(t.ty) || nb > 16 && self.in_reg(t.ty)) && self.in_reg(
            self.cr.vt(t.a),
        );
    }

    // Widening product `t` (`O_VMULW`) into vector `i`: in registers (`mulw_reg`) each operand's lanes moved
    // to the low halves of 8-byte lanes, then PMULUDQ, or signed PMULDQ (SSE4.1), which read those halves.
    // In an xmm register PSHUFD [0, 0, 1, 1] or, of the high lanes, [2, 2, 3, 3]; wider, VPMOVZXDQ of the
    // operand's low half or of its high half extracted first (VEXTRACTI128, VEXTRACTI64X4). Else lane by
    // lane in memory.
    fn vmulw(self: &mut Self, i: u32, t: Inst) {
        let nb = type_bytes(t.ty, 8);
        let lt = lane_type(t.ty);
        let nt = lane_type(self.cr.vt(t.a));
        let sg = (t.aux & MULW_SIGNED) != 0;
        let hi = (t.aux & MULW_HIGH) != 0;
        if self.mulw_reg(t) {
            assert(!sg || self.cpu.sse41, "x64gen: a signed widening product without SSE4.1 (Package.vec_mulw)");
            // The second operand's lanes first: in an xmm register the result's register, which may hold the
            // second operand, takes the first's lanes (PSHUFD), and the product is computed over them.
            let rx = self.vec_use(t.a, self.vs0) - V0;
            let ry = self.vec_use(t.b, self.vs1) - V0;
            let bx = if t.b == t.a {
                NOREG
            } else {
                self.tmp(true) - V0
            };
            let mut ax = NOREG;
            if nb != 16 {
                ax = self.tmp(true) - V0;
            }
            for k in 0..2usize {
                if k == 0 && t.b == t.a {
                    continue;
                }
                let src = ast::pick(k == 0, ry, rx);
                if k == 1 && nb == 16 {
                    ax = self.vec_def(i) - V0;
                }
                let dst = ast::pick(k == 0, bx, ax);
                if nb == 16 {
                    self.c.sse_rr(0x66, 0x0F70, dst, src);
                    self.c.byte(ast::pick(hi, 0xFAu32, 0x50u32));
                    continue;
                }
                let mut from = src;
                if hi && nb == 32 {
                    self.c.vex_rr(0x66, 3, 0x39, false, true, src, 0, dst);
                    self.c.byte(1);
                    from = dst;
                } else if hi {
                    self.c.evex_rr(0x66, 3, 0x3B, true, src, 0, dst);
                    self.c.byte(1);
                    from = dst;
                }
                if nb == 32 {
                    self.c.vex_rr(0x66, 2, 0x35, false, true, dst, 0, from);
                } else {
                    self.c.evex_rr(0x66, 2, 0x35, false, dst, 0, from);
                }
            }
            let by = ast::pick(t.b == t.a, ax, bx);
            let rd = if nb == 16 {
                ax
            } else {
                self.vec_def(i) - V0
            };
            self.op3(ast::pick(sg, 2u32, 1u32), ast::pick(sg, 0x28u32, 0xF4u32), true, nb, rd, ax, by);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let n = lanes(t.ty);
        let h = ast::pick(hi, n, 0u32);
        let xr = self.tmp(false);
        let yr = self.tmp(false);
        for k in 0..n {
            self.ld_lane(xr, t.a, h + k, nt, sg, false);
            self.ld_lane(yr, t.b, h + k, nt, sg, false);
            self.c.imul_rr(8, xr, yr);
            self.st_lane(xr, d, k, lt, false);
        }
    }

    // Widening sum `t` (`O_VSUMW`) into vector `i`: in registers (`sumw_reg`) PSADBW of the bytes and zeros, or
    // of the two vectors of an absolute difference that folds into it (`lv::FOLD_VSAD`), then PADDQ over
    // the accumulator, but a zero one (`zero_vec`, which the sum does not read: the PSADBW writes the
    // result); else lane by lane in memory.
    fn vsumw(self: &mut Self, i: u32, t: Inst) {
        let nt = self.cr.vt(t.b);
        let nb = type_bytes(t.ty, 8);
        let zero = zero_vec(self.cr.b(), t.a);
        if self.sumw_reg(t) {
            let s = self.tmp(true) - V0;
            let p = self.cr.lv.vsad_diff(self.cr.b(), t);
            if p != VNONE && self.cr.lv.pfold[p as usize] {
                let d = self.cr.b().insts[p as usize];
                let rx = self.vec_use(self.cr.b().pool[d.a as usize], self.vs0) - V0;
                let ry = self.vec_use(self.cr.b().pool[(d.a + 1) as usize], self.vs1) - V0;
                let rs = if zero {
                    self.vec_def(i) - V0
                } else {
                    s
                };
                self.op3(1, 0xF6, false, nb, rs, rx, ry);
            } else {
                // The zeros' register takes the sums: |0 - b| is |b - 0|, no copy of the bytes.
                let rb = self.vec_use(t.b, self.vs1) - V0;
                let rs = if zero {
                    self.vec_def(i) - V0
                } else {
                    s
                };
                // The result's register may hold the bytes: the zeros are then the temporary's.
                let rz = ast::pick(rs == rb, s, rs);
                self.op3(1, 0xEF, false, nb, rz, rz, rz);
                self.op3(1, 0xF6, false, nb, rs, rz, rb);
            }
            if zero {
                return;
            }
            let ra = self.vec_use(t.a, self.vs0);
            let rd = self.def_over(i, t.a, ra) - V0;
            self.op3(1, 0xD4, true, nb, rd, ra - V0, s);
            return;
        }
        // A folded absolute difference (`lv::FOLD_VSAD`) of each pair of lanes.
        let p = self.cr.lv.vsad_diff(self.cr.b(), t);
        let (fx, fy) = if p != VNONE && self.cr.lv.pfold[p as usize] {
            let d = self.cr.b().insts[p as usize];
            (self.cr.b().pool[d.a as usize], self.cr.b().pool[(d.a + 1) as usize])
        } else {
            (t.b, VNONE)
        };
        if !zero {
            self.sync(t.a);
        }
        self.sync(fx);
        if fy != VNONE {
            self.sync(fy);
        }
        let d = self.cr.mdef(i);
        let lt = lane_type(t.ty);
        let n = lanes(t.ty);
        let g = lanes(nt) / n;
        let xr = self.tmp(false);
        let yr = self.tmp(false);
        let zr = self.tmp(false);
        for k in 0..n {
            if zero {
                self.c.alu_rr(x::XOR, 4, xr, xr);
            } else {
                self.ld_lane(xr, t.a, k, lt, false, false);
            }
            for j in 0..g {
                self.ld_lane(yr, fx, k * g + j, lane_type(nt), false, false);
                if fy != VNONE {
                    // |y - z| of the zero-extended lanes: the difference, negated when negative.
                    self.ld_lane(zr, fy, k * g + j, lane_type(nt), false, false);
                    self.c.alu_rr(x::SUB, 8, yr, zr);
                    self.c.mov_rr(8, zr, yr);
                    self.c.unary(x::NEG, 8, zr);
                    self.c.cmov(x::CC_G, 8, yr, zr);
                }
                self.c.alu_rr(x::ADD, 8, xr, yr);
            }
            self.st_lane(xr, d, k, lt, false);
        }
    }

    // Integer reduction `c` (a sum, `and`, `or`, `xor`, a minimum or maximum, signed with `sg`) of 16-byte
    // vector `v` (lanes of `lb` bits) into instruction `i`, at the lanes' width: the vector's halves
    // combined in xmm registers until one lane holds the result (`pshufd` across the qwords and dwords,
    // `pshuflw` across the words, `psrlw` across the bytes), then one `movd`, as LLVM's x86 lowering of
    // `vector.reduce`. The minimum or maximum of two 64-bit lanes is one `cmov` of both lanes. A sum of
    // bytes: `psadbw`.
    fn reduce_halves(self: &mut Self, i: u32, c: u8, sg: bool, v: Value, lb: u32) {
        let rv = self.reduce_wide(v, c, sg);
        let ta = self.tmp(true) - V0;
        let ext = c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX;
        let lo = c == core::SIMD_REDUCE_MIN;
        if ext && lb == 64 {
            let rd = self.def(i);
            self.c.movd_from_x(8, rd, rv);
            self.shuf(0x66, ta, rv, 0x4E);
            self.c.movd_from_x(8, S0, ta);
            self.c.alu_rr(x::CMP, 8, S0, rd);
            let below = ast::pick(sg, x::CC_L, x::CC_B);
            let above = ast::pick(sg, x::CC_G, x::CC_A);
            self.c.cmov(ast::pick(lo, below, above), 8, rd, S0);
            return;
        }
        let tb = self.tmp(true) - V0;
        if lb == 8 && (c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_TREE) {
            // The bytes' sum modulo 256: `psadbw` against zeros sums each 8 bytes, then the two sums.
            self.lane_op(0x0FEF, tb, tb);
            self.lane_op(0x0FF6, tb, rv);
            self.shuf(0x66, ta, tb, 0x4E);
            self.lane_op(0x0FFE, ta, tb);
            let rd = self.def(i);
            self.c.movd_from_x(4, rd, ta);
            return;
        }
        let op = reduce_op(c, lb);
        // ta = the qwords swapped, combined with v; each step the lanes' halves in the low half.
        self.shuf(0x66, ta, rv, 0x4E);
        if ext {
            self.lane_ext(lo, sg, lb, false, ta, ta, rv);
        } else {
            self.lane_op(op, ta, rv);
        }
        if lb <= 32 {
            self.shuf(0x66, tb, ta, 0xB1);
            if ext {
                self.lane_ext(lo, sg, lb, false, ta, ta, tb);
            } else {
                self.lane_op(op, ta, tb);
            }
        }
        if lb <= 16 {
            self.shuf(0xF2, tb, ta, 0xB1);
            if ext {
                self.lane_ext(lo, sg, lb, false, ta, ta, tb);
            } else {
                self.lane_op(op, ta, tb);
            }
        }
        if lb == 8 {
            // psrlw tb, ta, 8.
            if self.avx {
                self.c.vex_rr(0x66, 1, 0x71, false, false, 2, tb, ta);
            } else {
                self.c.vmov(tb, ta);
                self.c.sse_rr(0x66, 0x0F71, 2, tb);
            }
            self.c.byte(8);
            if ext {
                self.lane_ext(lo, sg, lb, false, ta, ta, tb);
            } else {
                self.lane_op(op, ta, tb);
            }
        }
        let rd = self.def(i);
        self.c.movd_from_x(ast::pick(lb == 64, 8u32, 4), rd, ta);
    }

    // xmm `dst` = the lanes' minimum (`lo`) or maximum of xmm `a` and `src`, lanes of `lb` (8 to 32) bits,
    // signed with `sg`; ymm registers with `y` (AVX2); `src` kept, `a` too unless it is `dst`, which it is
    // without AVX. One `pmin`/`pmax` where the target has it (SSE2: signed words, unsigned bytes; SSE4.1 and
    // AVX2: all of them); unsigned words through the saturating difference; else a `pcmpgt` mask (of the lanes with
    // the sign bit flipped, unsigned) that picks each lane by `src ^ ((dst ^ src) & mask)`.
    fn lane_ext(self: &mut Self, lo: bool, sg: bool, lb: u32, y: bool, dst: u8, a: u8, src: u8) {
        if self.avx {
            let (mm, base) = pmin_code(sg, lb);
            self.c.vex_rr(0x66, mm, base + ast::pick(lo, 0u32, 4), false, y, dst, a, src);
            return;
        }
        if self.cpu.sse41 && lb <= 32 && !(lb == 16 && sg || lb == 8 && !sg) {
            // SSE4.1: pminsb, pminsd, pminuw, pminud (66 0F38 38..3B); the maximum 4 above.
            let base: u32 = if lb == 8 {
                0x38
            } else if lb == 32 && sg {
                0x39
            } else if lb == 16 {
                0x3A
            } else {
                0x3B
            };
            self.c.sse_rr(0x66, 0x0F3800 + base + (!lo) as u32 * 4, dst, src);
            return;
        }
        if lb == 16 && sg || lb == 8 && !sg {
            // pminsw/pmaxsw, pminub/pmaxub.
            let op: u32 = if lb == 16 {
                if lo {
                    0x0FEA
                } else {
                    0x0FEE
                }
            } else if lo {
                0x0FDA
            } else {
                0x0FDE
            };
            self.c.sse_rr(0x66, op, dst, src);
            return;
        }
        // The temporaries end here: a reduction's later steps reuse them.
        let tmps = self.cr.tmps;
        if lb == 16 {
            // max = (dst -sat src) + src; min = dst - (dst -sat src).
            if lo {
                let d = self.tmp(true) - V0;
                self.c.vmov(d, dst);
                self.c.sse_rr(0x66, 0x0FD9, d, src);
                self.c.sse_rr(0x66, 0x0FF9, dst, d);
                self.cr.tmps = tmps;
            } else {
                self.c.sse_rr(0x66, 0x0FD9, dst, src);
                self.c.sse_rr(0x66, 0x0FFD, dst, src);
            }
            return;
        }
        // mask = (max ? dst : src) > (max ? src : dst): the lanes that keep `dst`.
        let (hi, other) = if lo {
            (src, dst)
        } else {
            (dst, src)
        };
        let gt: u32 = ast::pick(lb == 8, 0x0F64, 0x0F66);
        let m = self.tmp(true) - V0;
        self.c.vmov(m, hi);
        if sg {
            self.c.sse_rr(0x66, gt, m, other);
        } else {
            // Both sides with the sign bit flipped: s = 0x80000000 in each lane (pcmpeqd, pslld 31).
            let s = self.tmp(true) - V0;
            self.c.sse_rr(0x66, 0x0F76, s, s);
            self.c.sse_rr(0x66, 0x0F72, 6, s);
            self.c.byte(31);
            self.c.sse_rr(0x66, 0x0FEF, m, s);
            self.c.sse_rr(0x66, 0x0FEF, s, other);
            self.c.sse_rr(0x66, gt, m, s);
        }
        self.c.sse_rr(0x66, 0x0FEF, dst, src);
        self.c.sse_rr(0x66, 0x0FDB, dst, m);
        self.c.sse_rr(0x66, 0x0FEF, dst, src);
        self.cr.tmps = tmps;
    }

    // xmm `dst` = xmm `src` shuffled by `imm`: `pshufd` (prefix 0x66) or `pshuflw` (0xF2), VEX-encoded
    // under AVX.
    fn shuf(self: &mut Self, pfx: u32, dst: u8, src: u8, imm: u32) {
        if self.avx {
            self.c.vex_rr(pfx, 1, 0x70, false, false, dst, 0, src);
        } else {
            self.c.sse_rr(pfx, 0x0F70, dst, src);
        }
        self.c.byte(imm);
    }

    // xmm `dst` = `dst` op `src` for the 66-prefixed lane operation `op` (`0F xx`), VEX-encoded under AVX.
    fn lane_op(self: &mut Self, op: u32, dst: u8, src: u8) {
        if self.avx {
            self.c.vex_rr(0x66, 1, op & 0xFF, false, false, dst, dst, src);
        } else {
            self.c.sse_rr(0x66, op, dst, src);
        }
    }

    // A float reduction (`vreduce`) of rule `c` into an `at` result over the `n` lanes (of `lt`) of operand 0
    // (and 1 for `dot`).
    fn reduce_float(
        self: &mut Self,
        i: u32,
        c: u8,
        add: bool,
        mul: bool,
        dot: bool,
        at: u8,
        ops: &[Value; 4],
        lt: u8,
        n: u32,
    ) {
        let dd = at == T_F64;
        let acc = self.tmp(true);
        let fa = self.tmp(true);
        let fb = self.tmp(true);
        let fo = ast::pick(add, O_FADD, O_FMUL);
        if c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_MUL_TREE {
            // Halves in a scratch copy: lane j of the lower half with lane j of the upper, to one lane.
            let eb = type_bytes(lt, 8);
            let s = self.cr.slot_alloc(n * eb, 16) as i64;
            let (b0, o0) = self.mloc(ops[0]);
            self.copy_mem(x::RSP, s, b0, o0, n * eb);
            let mut h = n / 2;
            while h != 0 {
                for j in 0..h {
                    self.c.vload(eb, fa - V0, x::at(x::RSP, (s + (j * eb) as i64) as i32));
                    self.c.vload(eb, fb - V0, x::at(x::RSP, (s + ((j + h) * eb) as i64) as i32));
                    self.c.sse_rr(fpfx(dd), fop(fo), fa - V0, fb - V0);
                    self.c.vstore(eb, fa - V0, x::at(x::RSP, (s + (j * eb) as i64) as i32));
                }
                h = h / 2;
            }
            let rd = self.def(i);
            self.c.vload(eb, rd - V0, x::at(x::RSP, s as i32));
            self.cr.free_slots.push((n * eb) as u64 << 32 | (s as u32) as u64);
            return;
        }
        // A sum folds from -0.0, a product from 1.0; the extremes from lane 0.
        let fold = add || mul;
        let neg0 = ast::pick(dd, 0x8000000000000000u64, 0x80000000u64);
        if fold {
            self.fconst(
                acc,
                dd,
                if add {
                    neg0
                } else {
                    float_bits(at, 1)
                },
            );
        } else {
            self.ld_lane(acc, ops[0], 0, lt, false, false);
        }
        let from: u32 = ast::pick(fold, 0, 1);
        let lo = c == core::SIMD_REDUCE_MIN_NUM || c == core::SIMD_REDUCE_MINIMUM;
        for k in from..n {
            self.ld_lane(fa, ops[0], k, lt, false, false);
            if dot {
                // The product in the result's type.
                self.ld_lane(fb, ops[1], k, lt, false, false);
                if at != lt {
                    self.c.sse_rr(0xF3, 0x0F5A, fa - V0, fa - V0);
                    self.c.sse_rr(0xF3, 0x0F5A, fb - V0, fb - V0);
                }
                self.c.sse_rr(fpfx(dd), 0x0F59, fa - V0, fb - V0);
            }
            if fold {
                self.c.sse_rr(fpfx(dd), fop(fo), acc - V0, fa - V0);
            } else {
                // The kept operand itself, as the lane rule's.
                self.fminmax(dd, lo, c >= core::SIMD_REDUCE_MINIMUM, false, acc, acc, fa);
            }
        }
        let rd = self.def(i);
        self.c.vmov(rd - V0, acc - V0);
    }

    // `reduce_add_ovf` (`add`) or `reduce_mul_ovf` of vector `v` (lanes of `lt`, signed `sg`): 1 when the
    // exact sum or product does not fit the lane type (the evaluator's `exact_fits`).
    fn reduce_ovf(self: &mut Self, i: u32, add: bool, v: Value, lt: u8, sg: bool) {
        let lb = type_bits(lt, 8);
        let n = lanes(self.cr.vt(v));
        if add {
            let xr = self.tmp(false);
            let yr = self.tmp(false);
            let lo = self.tmp(false);
            let hi = self.tmp(false);
            // The sum in 128 bits: lo, and hi taking each lane's sign and carry.
            self.c.alu_rr(x::XOR, 4, lo, lo);
            self.c.alu_rr(x::XOR, 4, hi, hi);
            for k in 0..n {
                self.ld_lane(xr, v, k, lt, sg, false);
                if sg {
                    self.c.mov_rr(8, yr, xr);
                    self.c.shift_ri(x::SAR, 8, yr, 63);
                } else {
                    self.c.alu_rr(x::XOR, 4, yr, yr);
                }
                self.c.alu_rr(x::ADD, 8, lo, xr);
                self.c.alu_rr(x::ADC, 8, hi, yr);
            }
            let rd = self.def(i);
            // Not fitting: signed, hi is not lo's sign or lo leaves the lane; unsigned, hi is not 0 or lo
            // leaves the lane.
            if sg {
                self.c.mov_rr(8, S0, lo);
                self.c.shift_ri(x::SAR, 8, S0, 63);
                self.c.alu_rr(x::CMP, 8, hi, S0);
                self.c.setcc(x::CC_NE, rd);
                if lb < 64 {
                    self.c.ext(lb / 8, 8, true, S0, lo);
                    self.c.alu_rr(x::CMP, 8, S0, lo);
                    self.c.setcc(x::CC_NE, S1);
                    self.c.alu_rr(x::OR, 1, rd, S1);
                }
            } else {
                self.c.test_rr(8, hi, hi);
                self.c.setcc(x::CC_NE, rd);
                if lb < 64 {
                    self.c.mov_rr(8, S0, lo);
                    self.c.shift_ri(x::SHR, 8, S0, lb);
                    self.c.setcc(x::CC_NE, S1);
                    self.c.alu_rr(x::OR, 1, rd, S1);
                }
            }
            self.c.ext(1, 4, false, rd, rd);
            self.cr.va.index_mut(i as usize).clean = true;
            return;
        }
        // The product of the magnitudes in rax: `hi` gathers the bits past 64 (rdx), `yr` the sign, `zr` the
        // zero lanes.
        self.vacate(x::RAX);
        self.vacate(x::RDX);
        let xr = self.tmp(false);
        let yr = self.tmp(false);
        let zr = self.tmp(false);
        let hi = self.tmp(false);
        self.c.mov_ri(x::RAX, 1);
        self.c.alu_rr(x::XOR, 4, hi, hi);
        self.c.alu_rr(x::XOR, 4, yr, yr);
        self.c.alu_rr(x::XOR, 4, zr, zr);
        for k in 0..n {
            self.ld_lane(xr, v, k, lt, sg, false);
            if sg {
                self.c.mov_rr(8, S0, xr);
                self.c.shift_ri(x::SAR, 8, S0, 63);
                self.c.alu_rr(x::XOR, 8, yr, S0);
                self.c.mov_rr(8, S0, xr);
                self.c.unary(x::NEG, 8, S0);
                self.c.cmov(x::CC_NS, 8, xr, S0);
            }
            self.c.test_rr(8, xr, xr);
            self.c.setcc(x::CC_E, S1);
            self.c.alu_rr(x::OR, 1, zr, S1);
            self.c.unary(x::MUL, 8, xr);
            self.c.alu_rr(x::OR, 8, hi, x::RDX);
        }
        // The lanes are read: the result may take `xr`.
        self.cr.tmps &= ~bit(xr);
        let rd = self.def(i);
        // Not fitting: past 64 bits, or the magnitude past the limit (the negative limit one more).
        let lim = if sg {
            1u64 << (lb - 1) as u64
        } else {
            trunc_bits(~0u64, lb)
        };
        self.c.mov_ri(S0, lim);
        self.c.alu_rr(x::CMP, 8, x::RAX, S0);
        self.c.setcc(x::CC_A, rd);
        if sg {
            // lo == lim fits only negative (`yr` all ones).
            self.c.setcc(x::CC_E, S1);
            self.c.mov_rr(4, S0, yr);
            self.c.unary(x::NOT, 4, S0);
            self.c.alu_rr(x::AND, 1, S1, S0);
            self.c.alu_rr(x::OR, 1, rd, S1);
        }
        self.c.test_rr(8, hi, hi);
        self.c.setcc(x::CC_NE, S1);
        self.c.alu_rr(x::OR, 1, rd, S1);
        // A zero lane: the product is 0, which fits.
        self.c.test_rr(1, zr, zr);
        self.c.setcc(x::CC_E, S1);
        self.c.alu_rr(x::AND, 1, rd, S1);
        self.c.ext(1, 4, false, rd, rd);
        self.cr.va.index_mut(i as usize).clean = true;
    }

    // `arg_min` (`min`) or `arg_max` and their `_num` forms of vector `v`: the lowest lane whose value beats
    // every lane before it; a NaN lane never does, -0.0 is below +0.0; the lane count when none.
    fn reduce_arg(self: &mut Self, i: u32, min: bool, v: Value, lt: u8, sg: bool) {
        let n = lanes(self.cr.vt(v));
        let lb = type_bits(lt, 8);
        let xr = self.tmp(false);
        let yr = self.tmp(false);
        let rd = self.def(i);
        if !is_float(lt) {
            // The best value in `yr`; a strictly better lane takes over.
            let cc = if min && sg {
                x::CC_L
            } else if min {
                x::CC_B
            } else if sg {
                x::CC_G
            } else {
                x::CC_A
            };
            self.c.alu_rr(x::XOR, 4, rd, rd);
            self.ld_lane(yr, v, 0, lt, sg, false);
            for k in 1..n {
                self.ld_lane(xr, v, k, lt, sg, false);
                self.c.mov_ri(S1, k);
                self.c.alu_rr(x::CMP, 8, xr, yr);
                self.c.cmov(cc, 8, yr, xr);
                self.c.cmov(cc, 8, rd, S1);
            }
            return;
        }
        let dd = lt == T_F64;
        let ucom = ast::pick(dd, 0x66u32, 0u32);
        let fa = self.tmp(true);
        let fb = self.tmp(true);
        self.c.mov_ri(rd, n);
        let mut skips = Vector::<u32>::new();
        let mut takes = Vector::<u32>::new();
        for k in 0..n {
            skips.truncate(0);
            takes.truncate(0);
            self.ld_lane(fa, v, k, lt, false, false);
            self.c.sse_rr(ucom, 0x0F2E, fa - V0, fa - V0);
            skips.push(self.c.jcc32(x::CC_P));
            if k != 0 {
                // No best yet, or strictly beyond the best: take; equal with the lane's sign on the min
                // side: take; else skip.
                self.c.alu_ri(x::CMP, 8, rd, n as i32);
                takes.push(self.c.jcc32(x::CC_E));
                if min {
                    self.c.sse_rr(ucom, 0x0F2E, fb - V0, fa - V0);
                } else {
                    self.c.sse_rr(ucom, 0x0F2E, fa - V0, fb - V0);
                }
                takes.push(self.c.jcc32(x::CC_A));
                skips.push(self.c.jcc32(x::CC_NE));
                self.c.movd_from_x(lb / 8, xr, fa - V0);
                self.c.movd_from_x(lb / 8, yr, fb - V0);
                self.c.alu_rr(x::XOR, 8, yr, xr);
                // Signs that differ (the zeros) and the lane negative for the min, positive for the max.
                self.c.bt_ri(yr, lb - 1);
                skips.push(self.c.jcc32(x::CC_AE));
                self.c.bt_ri(xr, lb - 1);
                skips.push(self.c.jcc32(ast::pick(min, x::CC_AE, x::CC_B)));
            }
            for q in 0..takes.len() {
                self.c.land(takes[q], self.c.len());
            }
            self.c.vmov(fb - V0, fa - V0);
            self.c.mov_ri(rd, k);
            for q in 0..skips.len() {
                self.c.land(skips[q], self.c.len());
            }
        }
    }

    // The index forms (`swizzle`, `shuffle`, `swizzle_or_zero`, `swizzle_oob`) and `compress`, `expand`
    // (the evaluator's `vrearrange`): lane bits move as they are.
    fn vrearrange(self: &mut Self, i: u32, t: Inst, c: u8, ops: &[Value; 4], tys: &[u8; 4]) {
        let rule = core::simd_op(c).rule;
        let vt = if rule == core::SR_MASKED {
            tys[1]
        } else {
            tys[0]
        };
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let n = lanes(vt);
        let s = eb.trailing_zeros() as u8;
        let xr = self.tmp(false);
        let ix = self.tmp(false);
        let ad = self.tmp(false);
        if rule == core::SR_MASKED {
            // From `fill`, then compress: the active lanes of v from position 0; expand: active lane j takes
            // the next packed lane.
            let d = self.cr.mdef(i);
            let (bf, of) = self.mloc(ops[2]);
            self.copy_mem(x::RSP, d, bf, of, n * eb);
            let m = self.reg(ops[0]);
            self.c.alu_rr(x::XOR, 4, ix, ix);
            // The packed side's base address: the result for compress, v for expand.
            if c == core::SIMD_COMPRESS {
                self.c.lea(ad, x::at(x::RSP, d as i32));
            } else {
                let (bv, ov) = self.mloc(ops[1]);
                self.c.lea(ad, x::at(bv, ov as i32));
            }
            for k in 0..n {
                self.c.bt_ri(m, k);
                let skip = self.c.jcc32(x::CC_AE);
                if c == core::SIMD_COMPRESS {
                    self.ld_lane(xr, ops[1], k, lt, false, true);
                    self.c.store(eb, xr, x::ix(ad, ix, s, 0));
                } else {
                    self.c.load(eb, false, xr, x::ix(ad, ix, s, 0));
                    self.st_lane(xr, d, k, lt, true);
                }
                self.c.alu_ri(x::ADD, 8, ix, 1);
                self.c.land(skip, self.c.len());
            }
            return;
        }
        let cnt = if rule == core::SR_INDEX {
            self.cr.b().pool[t.c as usize]
        } else {
            lanes(tys[1])
        };
        if c == core::SIMD_SWIZZLE_OOB {
            // The mask of the lanes whose index is past the lanes.
            let mk = self.def(i);
            self.c.alu_rr(x::XOR, 4, mk, mk);
            let ilt = lane_type(tys[1]);
            for k in 0..cnt {
                self.ld_lane(ix, ops[1], k, ilt, false, false);
                self.c.alu_ri(x::CMP, 8, ix, n as i32);
                self.mask_bit(mk, x::CC_AE, k);
            }
            return;
        }
        let d = self.cr.mdef(i);
        if rule == core::SR_INDEX {
            for k in 0..cnt {
                let j = self.cr.b().pool[(t.c + 1 + k) as usize];
                if j < n {
                    self.ld_lane(xr, ops[0], j, lt, false, true);
                } else if c == core::SIMD_SHUFFLE {
                    // Of the operand `j / n` (a shuffle of two or three vectors).
                    self.ld_lane(xr, ops[(j / n) as usize], j % n, lt, false, true);
                } else {
                    self.c.alu_rr(x::XOR, 4, xr, xr);
                }
                self.st_lane(xr, d, k, lt, true);
            }
            return;
        }
        // `swizzle_or_zero`: lane k is v[idx[k]], or 0 past the lanes (the index clamped before the load).
        let ilt = lane_type(tys[1]);
        let (bv, ov) = self.mloc(ops[0]);
        self.c.lea(ad, x::at(bv, ov as i32));
        self.c.alu_rr(x::XOR, 4, S1, S1);
        for k in 0..cnt {
            self.ld_lane(ix, ops[1], k, ilt, false, false);
            self.c.alu_ri(x::CMP, 8, ix, n as i32);
            self.c.cmov(x::CC_AE, 8, ix, S1);
            // The flags of the comparison stay through the load.
            self.c.load(eb, false, xr, x::ix(ad, ix, s, 0));
            self.c.cmov(x::CC_AE, 8, xr, S1);
            self.st_lane(xr, d, k, lt, true);
        }
    }
}

extend Gen {
    // The text of body message `m`.
    const fn msg_text(self: &Self, m: u32) str {
        let p = unsafe &*self.pkg;
        return p.spell(p.msgs[self.cr.b().msgs[m as usize] as usize]);
    }

    // Assemble template `text` onto the code, its symbols as relocations.
    fn asm_text(self: &mut Self, text: str) bool {
        let mut rels = Vector::<asmr::InlRel>::new();
        let mut e = String::new();
        if !asmr::Asm::inline_x64(text, false, &mut self.c.b, &mut rels, &mut e) {
            self.cr.err.format_into("inline assembly: {}", e.as_str());
            return false;
        }
        for k in 0..rels.len() {
            let s = self.cr.obj().sym(&rels[k].name);
            self.rels.push(CRel { at: rels[k].at, kind: rels[k].kind, sym: s, addend: rels[k].addend });
        }
        return true;
    }

    // System operation `t` (`i`, `O_SYS`): the instructions the inline assembly it replaces held. The
    // ones that write fixed registers take rax, rcx and rdx as a division does; CPUID's rbx, which may be
    // a callee-saved home, goes through r11.
    fn sys(self: &mut Self, i: u32, t: Inst) bool {
        let s = t.aux;
        if s == SYS_BARRIER || s == SYS_KEEP {
            return true;
        }
        if s == SYS_SPIN {
            self.c.byte(0xF3);
            self.c.byte(0x90); // pause
            return true;
        }
        if s == SYS_CYCLES || s == SYS_XGETBV {
            if s == SYS_XGETBV {
                self.vacate(x::RCX);
                let ra = self.reg(t.a);
                self.c.mov_rr(4, x::RCX, ra);
            }
            self.vacate(x::RAX);
            self.vacate(x::RDX);
            self.c.byte(0x0F);
            if s == SYS_CYCLES {
                self.c.byte(0x31); // rdtsc
            } else {
                self.c.byte(0x01);
                self.c.byte(0xD0); // xgetbv
            }
            self.c.shift_ri(x::SHL, 8, x::RDX, 32);
            self.c.alu_rr(x::OR, 8, x::RDX, x::RAX);
            self.result_in(i, x::RDX);
            return true;
        }
        if s == SYS_FPSAVE {
            let ra = self.reg(t.a);
            self.c.rm(0, 0x0FAE, false, 3, x::at(ra, 0), false); // stmxcsr (ra)
            self.c.rm(0, 0xD9, false, 7, x::at(ra, 4), false); // fnstcw 4(ra)
            return true;
        }
        if s == SYS_GSLOAD {
            let ra = self.reg(t.a);
            let rd = self.def(i);
            self.c.rm(0x65, 0x8B, true, rd, x::at(ra, 0), false); // mov %gs:(ra), rd
            return true;
        }
        if s == SYS_GSSTORE {
            let ra = self.reg(t.a);
            let rb = self.reg(t.b);
            self.c.rm(0x65, 0x89, true, rb, x::at(ra, 0), false); // mov rb, %gs:(ra)
            return true;
        }
        if s == SYS_CPUID {
            self.vacate(x::RAX);
            self.vacate(x::RCX);
            self.vacate(x::RDX);
            let rb = self.reg(t.b);
            let rc = self.reg(t.c);
            let mut ra = self.reg(t.a);
            if ra == x::RBX {
                self.c.mov_rr(8, S0, ra);
                ra = S0;
            }
            self.c.mov_rr(4, x::RAX, rb);
            self.c.mov_rr(4, x::RCX, rc);
            self.c.mov_rr(8, S1, x::RBX);
            self.c.byte(0x0F);
            self.c.byte(0xA2); // cpuid
            self.c.rm(0, 0x89, false, x::RAX, x::at(ra, 0), false);
            self.c.rm(0, 0x89, false, x::RBX, x::at(ra, 4), false);
            self.c.rm(0, 0x89, false, x::RCX, x::at(ra, 8), false);
            self.c.rm(0, 0x89, false, x::RDX, x::at(ra, 12), false);
            self.c.mov_rr(8, x::RBX, S1);
            return true;
        }
        return self.cr.refuse("a system operation of another processor");
    }

    // Inline assembly (`O_ASM`), as GCC compiles it: an operand of a named register (`a`, `b`, `c`,
    // `d`, `S`, `D`) takes it, the others take the free caller-saved ones in order, past the clobbered
    // ones (a memory output the register of its address, a memory input its stack slot, a matching input
    // its output's); a value in one of those or in a clobbered register goes to its home first, the
    // others stay. The template's operand references name them, and each output goes to its address
    // after. A clobbered or named callee-saved register
    // is saved by the prologue and, when it holds a value, around the statement. The flags are
    // clobbered, as on every x86-64 asm.
    fn asm_inst(self: &mut Self, i: u32, t: Inst) bool {
        let b = self.cr.b();
        let r = t.c;
        let no = asm_nout(b, r);
        let n = no + asm_nin(b, r);
        let mut clob: u64 = 0;
        for k in 0..asm_nclob(b, r) {
            let cr = x64_clobber(self.msg_text(asm_clob(b, r, k)));
            if cr != NOREG {
                clob |= bit(cr);
            }
        }
        // Per operand: its class (`AK_*`), register (or slot offset for a memory input), type, immediate.
        let mut cls = Vector::<u8>::new();
        let mut reg = Vector::<u8>::new();
        let mut tys = Vector::<u8>::new();
        let mut imm = Vector::<i64>::new();
        let mut plus = Vector::<bool>::new();
        let mut ties = Vector::<u32>::new();
        let mut early = Vector::<bool>::new();
        let mut taken: u64 = clob;
        let mut in_named: u64 = 0;
        // The named registers first.
        for k in 0..n {
            let con = if k < no {
                self.msg_text(asm_out_con(b, r, k))
            } else {
                self.msg_text(asm_in_con(b, r, k - no))
            };
            let v = b.pool[(t.a + k) as usize];
            let ty = if k < no {
                asm_out_ty(b, r, k)
            } else {
                self.cr.vt(v)
            };
            let mut c: u8 = 0xFF;
            let mut rg: u8 = NOREG;
            let mut pl = false;
            let mut ec = false;
            let mut tie: u32 = NONE;
            for j in 0..con.len() {
                let ch = con.byte_at(j);
                let named = switch ch {
                    b'a' => x::RAX,
                    b'b' => x::RBX,
                    b'c' => x::RCX,
                    b'd' => x::RDX,
                    b'S' => x::RSI,
                    b'D' => x::RDI,
                    _ => NOREG,
                };
                if ch == b'+' {
                    pl = true;
                } else if ch == b'&' {
                    ec = true;
                } else if named != NOREG {
                    c = AK_GP;
                    rg = named;
                } else if ch == b'r' || ch == b'q' || ch == b'Q' || ch == b'R' || ch == b'g' {
                    c = AK_GP;
                } else if ch == b'x' || ch == b'v' {
                    c = AK_FP;
                } else if ch == b'm' || ch == b'o' {
                    c = AK_MEM;
                } else if ch == b'i' || ch == b'n' || ch == b'e' || ch >= b'I' && ch <= b'N' {
                    c = AK_IMM;
                } else if ch >= b'0' && ch <= b'9' && k >= no {
                    tie = ch - b'0';
                }
            }
            if tie != NONE {
                if tie >= no || cls[tie as usize] == AK_MEM {
                    return self.cr.refuse("an asm input matches no register output");
                }
                c = cls[tie as usize];
                rg = reg[tie as usize];
            }
            if c == 0xFF {
                return self.cr.refuse("an asm constraint this generator does not take");
            }
            if c == AK_FP && !is_float(ty) || k < no && c == AK_IMM || c == AK_GP && is_float(ty) {
                return self.cr.refuse("an asm operand of the wrong class for its type");
            }
            // An input naming the register of an output that is neither early-clobber nor read shares it, as a
            // matching input does: it is read before the output is written (GCC's rule).
            if rg != NOREG && tie == NONE && k >= no && (taken & ~clob & bit(rg)) != 0 && (in_named & bit(rg)) == 0 {
                for j in 0..no {
                    if reg[j as usize] == rg && !early[j as usize] && !plus[j as usize] {
                        tie = j;
                    }
                }
            }
            if rg != NOREG && tie == NONE {
                if (taken & bit(rg)) != 0 {
                    return self.cr.refuse("two asm operands name one register, or a clobbered one");
                }
                taken |= bit(rg);
                if k >= no {
                    in_named |= bit(rg);
                }
            }
            let mut kv: u64 = 0;
            if c == AK_IMM && !self.cr.const_of(v, &mut kv) {
                return self.cr.refuse("an asm immediate operand of no constant value");
            }
            cls.push(c);
            reg.push(rg);
            tys.push(ty);
            imm.push(kv as i64);
            plus.push(pl);
            ties.push(tie);
            early.push(ec);
        }
        // Then the free caller-saved ones: not the scratch registers r10, r11 and the vector two. A
        // matching input takes its output's, which comes first.
        let gp_pool: u64 = self.xalloc & ~bit(S0) & ~bit(S1);
        let fp_pool: u64 = self.valloc & ~bit(self.vs0) & ~bit(self.vs1);
        for k in 0..n as usize {
            let c = cls[k];
            if ties[k] != NONE {
                reg.set(k, reg[ties[k] as usize]);
                continue;
            }
            if reg[k] != NOREG || c == AK_IMM || c == AK_MEM && k >= no as usize {
                continue;
            }
            let free = ast::pick(c == AK_FP, fp_pool, gp_pool) & ~taken;
            if free == 0 {
                return self.cr.refuse("an asm with more register operands than the free registers");
            }
            let rg = free.trailing_zeros() as u8;
            taken |= bit(rg);
            reg.set(k, rg);
        }
        // The registers the statement writes: the caller-saved ones free, the callee-saved ones kept.
        let mut ev = taken & (self.xalloc | self.valloc);
        // Each step clears one register's bit: at most 64 steps.
        while ev != 0 {
            let er = ev.trailing_zeros() as u8;
            ev &= ev - 1;
            self.evict(er);
        }
        let keep = taken & (self.xfix | self.vsave());
        self.csr |= keep;
        // A callee-saved register that holds a value is saved to a slot of its own around the statement.
        let mut saved = Vector::<(u8, i64)>::new();
        let mut m = keep & self.cr.held;
        // Each step clears one register's bit: at most 64 steps.
        while m != 0 {
            let cr = m.trailing_zeros() as u8;
            m &= m - 1;
            let off = self.cr.slot_alloc(16, 16) as i64;
            self.save_reg(cr, off, true);
            saved.push((cr, off));
        }
        // The operands into their registers, those in callee-saved ones last: a value another operand
        // reads may live in one.
        let mut mem_slots = Vector::<i64>::new();
        for pass in 0..2u32 {
            for k in 0..n {
                let rg = reg[k as usize];
                let late = rg != NOREG && (keep & bit(rg)) != 0;
                if late != (pass == 1) {
                    continue;
                }
                let v = b.pool[(t.a + k) as usize];
                let c = cls[k as usize];
                if k < no {
                    if c == AK_MEM {
                        self.materialize(v, rg);
                    } else if plus[k as usize] {
                        self.materialize(v, S0);
                        self.ld(tys[k as usize], rg, x::at(S0, 0));
                    }
                    continue;
                }
                if c == AK_MEM {
                    let off = self.cr.slot_alloc(16, 16) as i64;
                    let tr = ast::pick(is_float(tys[k as usize]), self.vs0, S0);
                    self.materialize(v, tr);
                    self.st(tys[k as usize], tr, x::at(x::RSP, off as i32));
                    mem_slots.push(off);
                    imm.set(k as usize, off);
                } else if c != AK_IMM {
                    self.materialize(v, rg);
                }
            }
        }
        // The template with its operand references named.
        let tpl = self.msg_text(asm_template(b, r));
        let mut text = String::new();
        let mut j: usize = 0;
        while j < tpl.len() {
            let ch = tpl.byte_at(j);
            j += 1;
            if ch != b'%' || j >= tpl.len() {
                text.push_byte(ch);
                continue;
            }
            let c2 = tpl.byte_at(j);
            if c2 == b'%' {
                text.push_byte(b'%');
                j += 1;
                continue;
            }
            if c2 == b'=' {
                text.push_u64(i);
                j += 1;
                continue;
            }
            let mut md: u8 = 0;
            if c2 >= b'a' && c2 <= b'z' || c2 == b'P' {
                md = c2;
                j += 1;
            }
            let st = j;
            let mut k: u32 = 0;
            while j < tpl.len() && tpl.byte_at(j) >= b'0' && tpl.byte_at(j) <= b'9' {
                k = k * 10 + (tpl.byte_at(j) - b'0');
                j += 1;
            }
            if j == st || k >= n {
                return self.cr.refuse("an asm template names an operand it does not have");
            }
            if !x64_operand_text(
                &mut text,
                cls[k as usize],
                reg[k as usize],
                tys[k as usize],
                imm[k as usize],
                md,
                k < no,
            ) {
                return self.cr.refuse("an asm operand modifier this generator does not take");
            }
        }
        if !self.asm_text(&text) {
            return false;
        }
        for k in 0..mem_slots.len() {
            self.cr.free_slots.push(16u64 << 32 | (mem_slots[k] as u32) as u64);
        }
        // The outputs in callee-saved registers to slots, those registers back, then every output to
        // its address.
        let mut out_slot = Vector::<i64>::new();
        for k in 0..no {
            let rg = reg[k as usize];
            if cls[k as usize] != AK_MEM && (keep & bit(rg)) != 0 {
                let off = self.cr.slot_alloc(16, 16) as i64;
                self.st(tys[k as usize], rg, x::at(x::RSP, off as i32));
                out_slot.push(off);
            } else {
                out_slot.push(-1);
            }
        }
        for k in 0..saved.len() {
            let (cr, off) = saved[k];
            self.save_reg(cr, off, false);
            self.cr.free_slots.push(16u64 << 32 | (off as u32) as u64);
        }
        for k in 0..no {
            if cls[k as usize] == AK_MEM {
                continue;
            }
            let ty = tys[k as usize];
            self.materialize(b.pool[(t.a + k) as usize], S0);
            let mut rg = reg[k as usize];
            let os = out_slot[k as usize];
            if os >= 0 {
                rg = S1;
                self.ld(ty, rg, x::at(x::RSP, os as i32));
                self.cr.free_slots.push(16u64 << 32 | (os as u32) as u64);
            }
            self.st(ty, rg, x::at(S0, 0));
        }
        return true;
    }

    // Save (`store`) or restore callee-saved register `r` at slot `off`, all its bits.
    fn save_reg(self: &mut Self, r: u8, off: i64, store: bool) {
        let m = x::at(x::RSP, off as i32);
        if r >= V0 {
            if store {
                self.c.vstore(16, r - V0, m);
            } else {
                self.c.vload(16, r - V0, m);
            }
        } else if store {
            self.c.store(8, r, m);
        } else {
            self.c.load(8, false, r, m);
        }
    }

    // The vector registers the ABI saves.
    const fn vsave(self: &Self) u64 {
        return ast::pick(self.win, VSAVE_WIN, 0u64);
    }

    // A naked function: its templates' code alone.
    fn naked(self: &mut Self, s: u32) bool {
        let b = self.cr.b();
        for i in 0..b.insts.len() {
            if b.insts[i].op != O_ASM {
                continue;
            }
            let tpl = String::from_str(self.msg_text(asm_template(b, b.insts[i].c)));
            if !self.asm_text(&tpl) {
                return false;
            }
        }
        let p = unsafe &*self.pkg;
        let ps = p.syms[s as usize];
        let o = self.cr.obj();
        let k2 = o.sym(p.spell(ps.name));
        let sec = place::text_section(o, p, ps, self.cold_text());
        if sec == ob::NOSEC {
            return self.cr.refuse("too many sections");
        }
        let fl = place::func_flags(ps, !self.local, true);
        let at = o.define(k2, sec, 4, self.c.len(), fl);
        o.put(sec, self.c.b[0..self.c.b.len()]);
        for q in 0..self.rels.len() {
            let rl = self.rels[q];
            o.reloc(sec, rl.kind, at as u32 + rl.at, rl.sym, rl.addend);
        }
        return true;
    }
}

// Inline assembly operand classes.
const AK_GP: u8 = 0; // a general register
const AK_FP: u8 = 1; // an xmm register
const AK_MEM: u8 = 2; // memory: at the address a register holds (an output), or a stack slot (an input)
const AK_IMM: u8 = 3; // an immediate

// Name operand `k` of class `c` (register `rg`; for a memory input the slot offset `kv`; for an
// immediate its value `kv`) and type `ty` into `o`, under modifier `md` (0: none; `b`, `h`, `w`, `k`,
// `q` for a general register's width, `x`, `t`, `g` for a vector register's, `c` and `P` for a bare
// constant); false for a modifier the class does not take.
fn x64_operand_text(o: &mut String, c: u8, rg: u8, ty: u8, kv: i64, md: u8, out: bool) bool {
    if c == AK_IMM {
        if md == 0 {
            o.push_byte(b'$');
        } else if md != b'c' && md != b'P' {
            return false;
        }
        o.push_i64(kv);
        return true;
    }
    if c == AK_MEM {
        if md != 0 {
            return false;
        }
        if out {
            o.format_into("(%{})", xa::gp_name(rg as usize, 8));
        } else {
            o.format_into("{}(%rsp)", kv);
        }
        return true;
    }
    if c == AK_FP {
        let l = switch md {
            0 | b'x' => "xmm",
            b't' => "ymm",
            b'g' => "zmm",
            _ => "",
        };
        if l.len() == 0 {
            return false;
        }
        o.format_into("%{}{}", l, rg - V0);
        return true;
    }
    let size: u32 = switch md {
        b'b' => 1u32,
        b'h' => 0u32,
        b'w' => 2u32,
        b'k' => 4u32,
        b'q' => 8u32,
        0 => type_bytes(ty, 8),
        _ => 99u32,
    };
    if size == 99 || size == 0 && rg > x::RBX {
        return false;
    }
    // ah, ch, dh and bh follow the 16 byte registers.
    o.push_byte(b'%');
    o.push_str(ast::pick(size == 0, xa::gp_name(16 + rg as usize, 1), xa::gp_name(rg as usize, size as u8)));
    return true;
}

// The register a clobber names (`rax`, `eax`, `ax`, `al`, `r12`, `r12d`, `xmm6`), NOREG for none
// (`memory`, `cc`, `dirflag`, `fpsr`, `flags`).
// The 66-prefixed lane operation (`0F xx`) that combines the lanes of `lb` bits of integer reduction `c`
// (a sum, `and`, `or` or `xor`): paddb/w/d/q, pand, por, pxor.
const fn reduce_op(c: u8, lb: u32) u32 {
    return if c == core::SIMD_REDUCE_AND {
        0x0FDB
    } else if c == core::SIMD_REDUCE_OR {
        0x0FEB
    } else if c == core::SIMD_REDUCE_XOR {
        0x0FEF
    } else if lb == 8 {
        0x0FFC
    } else if lb == 16 {
        0x0FFD
    } else if lb == 32 {
        0x0FFE
    } else {
        0x0FD4
    };
}

const fn x64_clobber(s0: str) u8 {
    let s = if s0.starts_with("%") {
        s0.slice(1, s0.len())
    } else {
        s0
    };
    if s.starts_with("xmm") || s.starts_with("ymm") || s.starts_with("zmm") {
        return switch s.slice(3, s.len()).parse_u32() {
            Some(n) => if n < 16 {
                V0 + n as u8
            } else {
                NOREG
            },
            None => NOREG,
        };
    }
    // Sizes 8, 4, 2 and 1; ah, ch, dh and bh (16..19) are rax, rcx, rdx and rbx.
    let mut size: u8 = 8;
    while size != 0 && s.len() != 0 {
        for r in 0..20u8 {
            if xa::gp_name(r as usize, size) == s {
                return r & 15;
            }
        }
        size /= 2;
    }
    return NOREG;
}

// Whether `t` swaps the bytes of each lane of one integer vector (`swap_lane_bytes`).
const fn swaps_bytes(t: Inst) bool {
    return t.op == O_VOP && (t.aux & VOP_CODE) as u32 == core::OP_SIMD + core::SIMD_BSWAP as u32 && t.b == 1 && t.c == VNONE && is_vec(
        t.ty,
    ) && is_int(lane_type(t.ty));
}

// Whether `t` looks up the bytes of a vector by a vector of byte indices, 0 past the 16 bytes
// (`SIMD_SWIZZLE_ZERO` of two operands of bytes).
const fn looks_up_bytes(t: Inst) bool {
    return t.op == O_VOP && t.b == 2 && (t.aux & VOP_CODE) as u32 == core::OP_SIMD + core::SIMD_SWIZZLE_ZERO as u32 && is_vec(
        t.ty,
    ) && lane_type(t.ty) == T_I8;
}

// Whether `t` moves the 4-byte lanes of a 32-byte vector by a vector of lane indices that are all below 8
// (`SIMD_SWIZZLE_ZERO` of two operands, `VOP_UNCHECKED`).
const fn permutes_lanes(t: Inst) bool {
    return t.op == O_VOP && t.b == 2 && (t.aux & VOP_CODE) as u32 == core::OP_SIMD + core::SIMD_SWIZZLE_ZERO as u32 && (t.aux & VOP_UNCHECKED) != 0 && is_vec(
        t.ty,
    ) && type_bytes(t.ty, 8) == 32 && type_bytes(lane_type(t.ty), 8) == 4;
}

// Whether `t` counts the leading zeros of the integer lanes of one vector (`SIMD_CLZ`).
const fn counts_zeros(t: Inst) bool {
    return t.op == O_VOP && t.b == 1 && (t.aux & VOP_CODE) as u32 == core::OP_SIMD + core::SIMD_CLZ as u32 && is_vec(
        t.ty,
    ) && is_int(lane_type(t.ty));
}

// ---- The immediates, proved ----

// `imm32_of`: a constant whose value at `bits` bits, read as signed, fits 32 bits is the immediate the
// processor sign-extends to 64 bits, at those `bits` bits.
lemma imm32_holds(k: u64, bits: u32)
    requires bits == 8 || bits == 16 || bits == 32 || bits == 64
    requires sign_extend(k, bits) >= -2147483648 && sign_extend(k, bits) <= 2147483647
    ensures (((sign_extend(k, bits) as i32) as i64) as u64 & mask_of(bits)) == (k & mask_of(bits))
{}
