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
import lir::ir as ir;
import codegen::live as lv;
import codegen::postcfg as pcfg;
import codegen::postreg as pr;
import codegen::greedy_ra as gra;
import codegen::verify as cgv;
import lir::switches as sws;
import lir::inline as inl;
import codegen::place;
import codegen::place as *;
import codegen::gen_core as gc;
import lir::verify as lver;
import codegen::obj as ob;
import codegen::dwarf as dw;
import codegen::abi as ab;
import target::x64 as x;
import target::x64asm as xa;
import target::x64mir as xmir;
import target::x64mir_isel as xisel;
import target::x64mir_emit as xemit;
import target::sysv as cc;
import target::win64 as w64;
import ir::core as core;
import std::float as fl;
import stdlib;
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
// Constant-size `O_MEMSET` and non-overlapping `O_MEMCPY` inline up to X64_MEM_INLINE bytes through
// scratch registers alone (overlapping copies stay at `MEM_INLINE`). Variable-size ops call per-object
// shared SSE2 leaf stubs (`__sc_out.m*`) up to MEM_FAST_* bytes that tail-jump to libc above that limit.
const X64_MEM_INLINE: u64 = 256;
const MEM_FAST_SET: u32 = 2048;
const MEM_FAST_CPY: u32 = 512;
const MEM_FAST_MOVE: u32 = 64;

// Scratch registers; the vector ones are the ABI's (`Gen.vs0`, `Gen.vs1`).
const S0: u8 = 10; // r10
const S1: u8 = 11; // r11
// A jump table entry's target that is a position in the code, not a block (`Gen.jt`).
const JT_CODE: u32 = 0x80000000;
// A division looks this many instructions ahead for its remainder (`int_op`).
const DIV_REACH: u32 = 8;
// `Gen.over_x`: the emitter at hand reads every operand before it writes its result (`def_read`).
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
// Extra caller-saved registers saved by an internal `preserve_most` callee (`place::preserve_most`):
// every GP/XMM scratch register except return registers (rax, rdx, xmm0, xmm1) and ABI callee-saved ones.
const PM_X_SYSV: u64 = 0x0FC2; // rcx rsi rdi r8 r9 r10 r11
const PM_X_WIN: u64 = 0x0F02; // rcx r8 r9 r10 r11
const PM_V_SYSV: u64 = 0xFFFC0000; // xmm2..xmm15
const PM_V_WIN: u64 = 0x003C0000; // xmm2..xmm5
// Caller-saved registers clobbered by an unknown ABI call (SysV and Win64) and by an unknown `preserve_most` callee.
const ABI_CLOB_SYSV: u64 = 0xFFFFFFFF0FC7; // rax rcx rdx rsi rdi r8..r11, xmm0..xmm31
const ABI_CLOB_WIN: u64 = 0xFFFF003F0F07; // rax rcx rdx r8..r11, xmm0..xmm5, xmm16..xmm31
const PM_CALLEE_CLOB: u64 = 0xFFFFFFFF0005; // rax rdx + xmm0..xmm31 (conservative for callee vzeroupper)

const fn is_pm_sym(p: &Package, s: u32) bool {
    let y = p.syms[s as usize];
    if y.def != NONE {
        let b = &p.bodies[y.def as usize];
        return !b.naked && b.sig != NONE && place::preserve_most(p, s, b.pool[b.sig as usize + 1]);
    }
    if y.sig != NONE {
        let b = &p.decls[y.sig as usize];
        return !b.naked && b.sig != NONE && place::preserve_most(p, s, b.pool[b.sig as usize + 1]);
    }
    return false;
}

const fn is_noret_name(nm: str) bool {
    return nm == "abort" || nm == "__stack_chk_fail" || nm == "__sc_panic" || nm == "__sc_panic_str" || nm == "__sc_panic_str2" || nm == "__sc_assert_fail";
}
// A sibling call's jump (`tails`) through the register in its low byte rather than to a symbol or r11.
const TAIL_REG: u32 = 0xFFFFFF00;

// `jmp r` (2 or 3 bytes), then `int3` to 5 bytes: the size of the `jmp rel32` it replaces.
// Indirect tail jump through `r`: on Microsoft x64 (`win`), `REX.W jmp r64` (`48/49 FF E0..E7`)
// is the unwinder-recognized epilogue terminator; on SysV, `jmp r64` (`[41] FF E0..E7`).
const fn jmp_reg(r: u8, win: bool) [u8; 5] {
    if win {
        return [0x48 | r >> 3, 0xFF, 0xE0 | r & 7, 0xCC, 0xCC];
    }
    if r >= 8 {
        return [0x41, 0xFF, 0xE0 | r & 7, 0xCC, 0xCC];
    }
    return [0xFF, 0xE0 | r, 0xCC, 0xCC, 0xCC];
}
// The least integer registers the plan leaves an instruction (`Gen::needs`).
const NEED_MIN: u32 = 2;
const VALLOC_WIN: u64 = 0x3FCF0000; // xmm0..xmm3, xmm6..xmm13
// Microsoft x64's caller-saved xmm homes: xmm2..xmm3 in general (never a call return register,
// never vacated by SSE4.1 blendvps, and preserved by `preserve_most` via PM_V_WIN), plus xmm0..xmm1
// in a body that calls nothing that returns (`plan_homes`).
const VSCR_WIN: u64 = 0xC0000; // xmm2..xmm3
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

// Microsoft x64 UNWIND_INFO for CSR-only shrink-wrap (`warm_sp`): entry allocates `total` on rsp,
// and framed prologues save GP CSRs (`UWOP_SAVE_NONVOL`, op 4) and XMM CSRs (`UWOP_SAVE_XMM128`, op 8)
// at fixed offsets without moving rsp.
fn win_unwind_csr(
    out: &mut Vector<u8>,
    pl: u32,
    alloc_at: u32,
    total: u32,
    rbp_at: u32,
    rbp_off: u32,
    save_at: &Vector<u32>,
    regs: &Vector<u8>,
    gp_save: u32,
    xsave_at: &Vector<u32>,
    xregs: &Vector<u8>,
    xsave: u32,
) {
    let mut codes = Vector::<u8>::new();
    let mut j = xregs.len();
    while j > 0 {
        j -= 1;
        let off = (xsave + 16 * j as u32) / 16;
        codes.push(xsave_at[j] as u8);
        codes.push(xregs[j] << 4 | 8);
        codes.push(off as u8);
        codes.push((off >> 8) as u8);
    }
    let mut k = regs.len();
    while k > 0 {
        k -= 1;
        let off = (gp_save + 8 * k as u32) / 8;
        codes.push(save_at[k] as u8);
        codes.push(regs[k] << 4 | 4);
        codes.push(off as u8);
        codes.push((off >> 8) as u8);
    }
    if rbp_off != NONE {
        let off = rbp_off / 8;
        codes.push(rbp_at as u8);
        codes.push(5 << 4 | 4);
        codes.push(off as u8);
        codes.push((off >> 8) as u8);
    }
    if total != 0 {
        codes.push(alloc_at as u8);
        if total <= 128 {
            codes.push((total / 8 - 1 << 4 | 2) as u8);
        } else {
            codes.push(1);
            codes.push((total / 8) as u8);
            codes.push((total / 8 >> 8) as u8);
        }
    }
    let n = codes.len() / 2;
    out.push(1);
    out.push(pl as u8);
    out.push(n as u8);
    out.push(0);
    out.extend_from_slice(&codes);
    if n % 2 != 0 {
        out.push(0);
        out.push(0);
    }
}

// Tick thunk `nm` (`place::tick_calls`), global and hidden, in the cold text: under a frame record it pushes
// the general registers a value may hold (rax, rcx, rdx, rsi, rdi, r8, r9 for System V; rax, rcx, rdx, r8,
// r9 for Microsoft x64, whose callee keeps rsi and rdi), aligns rsp and, unless `gp_only`, saves the vector
// registers the callee may write (xmm0..xmm15; xmm0..xmm5 above the 32-byte shadow space), calls `callees`
// in turn, puts the last result in r11d (and the first result in r10d when calling two callees) and restores
// them, so its callers lose r10 and r11 alone (plus caller-saved xmm registers when `gp_only`).
fn tick_thunk(o: &mut ob::Obj, win: bool, cold: str, nm: str, callees: []str, gp_only: bool) {
    let k = o.sym(nm);
    let wregs: []u8 = [0u8, 1, 2, 8, 9];
    let sregs: []u8 = [0u8, 1, 2, 6, 7, 8, 9];
    let regs = ast::pick(win, wregs, sregs);
    let nv: u32 = ast::pick(gp_only, 0u32, ast::pick(win, 6u32, 16u32));
    let base: u32 = ast::pick(win, 32u32, 0u32);
    let both = callees.len() > 1;
    let res0 = base + 16 * nv;
    let room = res0 + ast::pick(both, 16u32, 0u32);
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
    // sub rsp, imm32 (when room != 0); and rsp, -16.
    if room != 0 {
        bs.extend_from_slice([0x48u8, 0x81, 0xEC]);
        for q in 0..4u32 {
            bs.push((room >> 8 * q) as u8);
        }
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
        if both && c == 0 {
            tick_mov32(&mut bs, 0x89, 0, res0);
        }
    }
    // mov r11d, eax; and for `both`, mov r10d, [rsp + res0].
    bs.extend_from_slice([0x41u8, 0x89, 0xC3]);
    if both {
        tick_mov32(&mut bs, 0x8B, S0, res0);
    }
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

// MOV (`op` 0x89 store `r`, 0x8B load `r`) of 32-bit GP register `r` at rsp + `off`.
fn tick_mov32(bs: &mut Vector<u8>, op: u8, r: u8, off: u32) {
    if r >= 8 {
        bs.push(0x44);
    }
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
// when `sc` / `sc_wide`) or System V (`sc_wide` for 17..32-byte register returns).
fn classify(win: bool, sc: bool, sc_wide: bool, b: &Body, sig: u32, ptr: u32, vregs: u32, out: &mut ab::CallLayout) {
    if win {
        w64::classify(b, sig, ptr, sc, sc_wide, out);
    } else {
        cc::classify(b, sig, ptr, vregs, sc_wide, out);
    }
}

const ADJOIN_BYTES: u32 = 256;
const XI_MOVE: u8 = 0;
const XI_CMP: u8 = 1;
const XI_OTHER: u8 = 2;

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

const fn gbit(r: u32) u64 {
    return 1u64 << r as u64;
}

const fn bbit(r: u32, rex: bool) u64 {
    if !rex && r >= 4 && r < 8 {
        return gbit(r - 4);
    }
    return gbit(r);
}

const fn vbit(r: u32) u64 {
    return 1u64 << (16 + r) as u64;
}

const fn x_inst(b: &Vector<u8>, p: u32, n: u32) XIns {
    let mut x = XIns { kind: XI_OTHER };
    let mut q = p;
    let mut p66 = false;
    let mut pf3 = false;
    let mut pf2 = false;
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
    let mut modrm = true;
    let mut imm: u32 = 0;
    let mut form: u32 = 0;
    if map == 0 {
        if op <= 0x3B && (op & 7) <= 3 {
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
    if form == 5 {
        imm = ast::pick((reg & 7) <= 1, ast::pick(op == 0xF6, 1u32, imm_v), 0u32);
    }
    q += imm;
    if q > n {
        return x;
    }
    x.len = q - p;
    let byte = op == 0x38 || op == 0x3A || op == 0x84 || op == 0x80 || op == 0xF6 || op == 0x88 || op == 0x8A || op == 0xC6;
    x.size = if form >= 9 || map == 2 {
        ast::pick(vl, 32u32, 16u32)
    } else if byte {
        1
    } else if w {
        8
    } else {
        imm_v
    };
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
        x.kind = XI_MOVE;
        x.store = mem;
        x.wr = ast::pick(op == 0x7E && p66 && !mem, gbit(rm), rmb);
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

/// Reusable scratch buffers for `Gen::finish_in`, kept across bodies to avoid per-function heap traffic.
struct FinScratch {
    regs: Vector<u8>,
    xregs: Vector<u8>,
    push_at: Vector<u32>,
    xsave_at: Vector<u32>,
    tpl: Vector<u8>,
    thru: Map<u32, u32>,
    stubs: Vector<u32>,
    enter: Map<u32, u32>,
    leave: Map<u32, u32>,
    rets: Vector<u32>,
    jto: Vector<u32>,
    cands: Vector<u32>,
    ats: Vector<u32>,
    starts: Vector<u32>,
    lend: Vector<u32>,
    lcalls: Vector<bool>,
    heads: Vector<u32>,
    loops: Vector<u64>,
    zs: Vector<u32>,
    zx: Vector<u32>,
}

extend FinScratch {
    const fn new() FinScratch {
        return FinScratch {};
    }

    fn clear(self: &mut Self) {
        self.regs.truncate(0);
        self.xregs.truncate(0);
        self.push_at.truncate(0);
        self.xsave_at.truncate(0);
        self.tpl.truncate(0);
        self.thru.clear();
        self.stubs.truncate(0);
        self.enter.clear();
        self.leave.clear();
        self.rets.truncate(0);
        self.jto.truncate(0);
        self.cands.truncate(0);
        self.ats.truncate(0);
        self.starts.truncate(0);
        self.lend.truncate(0);
        self.lcalls.truncate(0);
        self.heads.truncate(0);
        self.loops.truncate(0);
        self.zs.truncate(0);
        self.zx.truncate(0);
    }
}

/// The x86-64 generator of one object.
pub(package) struct Gen {
    pub(package) cr: place::Core,
    win: bool, // Microsoft x64 and COFF, else System V and ELF
    sc_self: bool, // the body takes Super-C's own convention (`sc_conv`)
    sc_wide_self: bool, // the body returns 17..32-byte aggregates in registers (`place::sc_wide_ret`)
    cpu: Cpu, // the processor facts of the body compiling (`Package::cpu_of`)
    avx: bool, // AVX2: 32-byte vectors in ymm registers (`Cpu.vector`)
    z512: bool, // AVX-512 (F, BW, DQ, VL): 64-byte vectors in zmm registers too
    ymm: bool, // the body holds a 32-byte vector in a register: `vzeroupper` before each call and return
    xalloc: u64,
    xfix: u64,
    valloc: u64,
    xscr: u64,
    xhome: u64, // the body's caller-saved homes: `xscr`, with rax, rcx and rdx in a leaf that allows them
    vscr: u64,
    vfix: u64, // the callee-saved xmm registers a value may hold for its whole range (Microsoft x64)
    vlow: Vector<bool>, // per value index, whether it stays out of xmm16..xmm31 (`upper_marks`)
    vs0: u8, // the vector scratch registers
    vs1: u8,
    entering: bool, // `entry` places the parameters: a planned one is bound as it arrives
    over_x: u32, // the operand (a value index) the emitter at hand writes its result over (`def_over`), OVER_ALL for any (`def_read`); NONE outside
    c: x::Code,
    // The registers of the aggregate parameters a call takes as they arrive (`pass_parts`), held until it;
    // per part of the body's layout, the register that holds it then (`vacate` may move one), NOREG else.
    pin_reg: Vector<u8>,
    passed: u32, // the first result store of a result the body returns as a call gave it (`passes_halves`)
    called: bool, // the body's code calls
    // Per saved scratch home (`cr.csave`/`cr.csown`), its stack slot offset.
    csoff: Vector<i64>,
    ec_kf: bool, // saved `keep_flags` across `entry_code`
    fused: u32, // the last instruction an earlier one did (`rmw`), NONE
    // The value of a loop step's chain that holds its header parameter's register `chain_r` (`def_over`),
    // NONE.
    chain_x: u32,
    chain_r: u8,
    // The condition value whose flags the block's last test set (a boolean's `test`, `cond_of`; a folded
    // comparison, `folded_cmp`), NONE; the code byte the test ends at, and the condition on its flags.
    btest_end: u32,
    cmp_at: u32, // the code byte the last compare starts at (`reflag`), NONE
    // The operands of the last plain compare and the code length up to which its flags hold (past only a
    // `setcc` and `movzx` of its value), NONE: a compare of the same values there sets nothing.
    held_a: Value,
    held_b: Value,
    held_end: u32,
    last_goto: u32,
    mv_end: u32,
    mv_rs: u32,
    calls: Vector<ob::OCall>,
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
    // The moves of the edges into the framed code that need the frame (`entry_code`), each with its jump
    // to the edge's target: their code (`ec`), each edge's first byte (`eat`), their branches and
    // relocations at positions in `ec` (`efix`, `erels`), and whether one is being made (`framing`).
    // They go before the first framed block, where the framed code starts (`fat`, NONE until then).
    ec: x::Code,
    // At the start of a block one edge enters with moves that wait for the frame (`entry_code`), the
    // value each of those moves took out of a general register (`left`: block, register, value index):
    // the register still holds it (`arrived`, per register, NONE for none) while the code ends at
    // `arr_at` in block `arr_blk` (no instruction ran since).
    /// The run-time copies the body's CPU-level check chooses (`dispatch_of`): per copy, its level << 32 |
    /// its body symbol, the highest first. Empty: no check.
    disp: Vector<u64>,
    disp_lv: u32, // the check's body symbol of the level byte
    disp_body: Body, // the body without the check (`func`)
    base: bool, // `func_body` compiles `disp_body`, under the local name `<name>.base`
    copies: Vector<u32>, // the levels of the body compiling's scalar copies (`place::copy_levels`)
    disp_os: Vector<u64>, // the stub's branches: level << 32 | object symbol, the highest level first
    xneed: Vector<u8>, // per instruction, `need` (`needs`)
    nrem: Vector<u32>, // `needs`: per instruction, the reads of its value its block still has to emit
    nopen: Vector<bool>, // `needs`: per instruction, whether its value is alive in no home
    nedges: Vector<u32>,
    vreg: Vector<bool>, // per instruction, one on vectors in vector registers alone (`vec_homes`)
    vpre: Vector<u32>, // `cpre` and `cpos` without the intrinsics, which write no vector scratch home
    vpos: Vector<u32>,
    keep_flags: bool, // the flags hold a condition the current instruction reads later: no xor zeroing
    zf: Zf,
    // Frame.
    out_size: u32,
    // Per slot of the body, whether a C call takes it as a 128-bit integer's copy, which C reads aligned to 16
    // bytes (`by_address`).
    a16: Vector<bool>,
    // The base of the incoming frame (the stack arguments, the return address): rbp, or without a frame
    // pointer `x::IN`, rsp plus the frame's size.
    fb: u8,
    /// The result's pointer stays in the register it arrives in (`kept_sret`), which no value takes
    /// (`resv`): a body that calls nothing. `sret_lost`: an instruction needed that register.
    sret_keep: bool,
    sret_lost: bool,
    no_keep: bool, // `kept_sret` failed: the pointer in its slot
    shrink_tries: u8, // homeless-warm shrink-wrap retries used for the current body
    shrink_preset: bool, // reuse the expanded `cr.lv.after` from `shrink_expand_homeless`
    warm_sp: bool, // CSR-only shrink-wrap: warm code allocates `sub rsp, total` at entry and defers CSR saves
    resv: u64, // registers no value nor temporary takes
    save_off: i64, // a variadic body's register save area, -1 when none
    // Labels.
    /// The parameters of the late edges' targets with their homes as each target starts: value index, home
    /// (`lv::Live::late`); their stubs move into those homes after the ranges ended.
    // The jump tables' entries (`jump_table`): the entry's and its table's read-only data offsets, the
    // dispatch's position, the target block (or JT_CODE | a position in the code).
    jt: Vector<(u32, u32, u32, u32)>,
    // Compact 1-byte / 2-byte / 4-byte rodata offset jump tables (zero `.rodata` relocations):
    // `(jt_start, span, ro_off, movzx_at, lea_disp_at, rel_idx)`.
    cjt: Vector<(u32, u32, u32, u32, u32, u32)>,
    stop: u32, // the end of the last terminator that does not fall through (a panic, a trap), NONE before one
    // The sibling calls (`sibling`): each one's jump's displacement field << 32 | its callee's object
    // symbol (NONE: the callee in r11); whether the body may make them; the return they replace.
    late: Vector<bool>, // `plan_homes`'s values a call reads after its argument moves, kept across bodies
    pro: x::Code, // `finish`'s prologue, kept across bodies
    pro_warm: x::Code, // `finish`'s CSR-only shrink-wrap entry prologue, kept across bodies
    fin: FinScratch, // `finish`'s reusable buffers, kept across bodies
    mem_stubs: [u32; 4], // per-object SSE2 fast-path stub symbols + 1 (`mset0`, `mset`, `mcpy`, `mmov`)
    cold_fn: bool, // current function is cold (`place::cold_abi`)
    // The remainder the division before it computed (`int_op`) and the product it reads, NONE for none.
    div_pair: u32,
    div_mul: u32,
    // The half of a 64-bit product whose other half's `mul` gave it (`twin_product`), NONE for none.
    mul_twin: u32,
    // The stores `zero_run` wrote with the first of their run: instructions `zero_from` to `zero_end` (the
    // layout need not visit blocks in instruction order).
    zero_from: u32,
    zero_end: u32,
    clate: Vector<u32>,
    ckeep: Vector<u32>,
    crefmv: Vector<bool>,
    // Whether the current body uses the internal preserve-most convention (`place::preserve_most`).
    pm: bool,
    // Bottom-up IPRA state: per-package-symbol clobber table (`ipra_clob[0..ipra_len]`, `~0u64` unknown),
    // SCC visibility metadata, current body symbol, indirect-call flag, noreturn/const-thunk reloc records,
    // and the last finished body's computed clobber mask.
    ipra_clob: *const u64,
    ipra_len: usize,
    ipra_owner: *const u32,
    ipra_scc: *const u32,
    ipra_nmods: usize,
    ipra_piece: u32,
    ipra_my_scc: u32,
    self_sym: u32,
    last_ipra: u64,
    has_ind_call: bool,
    noret_rels: Vector<u32>,
    const_rels: Vector<u64>,
    const_argm: Vector<u64>,
    // Cached AVX-512 opmask `k1` predicate within the current block (`k1_blk == cr.pos`):
    // `k1_c == 0xFFFF`: invalid; `k1_c == C_COUNT`: `vptestm*(k1_a)`; else `vpcmp/vcmp(k1_c, k1_a, k1_b)`.
    k1_c: u16,
    k1_a: Value,
    k1_b: Value,
    k1_blk: u32,
    // Reusable scratch for post-RA CFG register & spill-slot optimization (`opt >= 2`).
    post: pr::PostBuf,
    p_leads: Vector<u32>,
    p_lead_op: Vector<u32>,
    // Reusable scratch for x86-64 virtual-register MIR + greedy RA pipeline.
    mir: xmir::MirScratch,
    mir_used: bool,
    no_x64mir: bool,
    cg_verify: bool,
}

extend Gen {
    pub(package) fn new(pkg: &Package, o: &mut ob::Obj, win: bool) Gen {
        return Gen {
            cr: place::Core::new(pkg, o, 48),
            win: win,
            cpu: pkg.cpu,
            avx: pkg.cpu.vector >= 32,
            z512: pkg.cpu.vector == 64,
            xalloc: ast::pick(win, XALLOC_WIN, XALLOC_SYSV),
            xfix: ast::pick(win, XFIX_WIN, XFIX_SYSV),
            valloc: ast::pick(win, VALLOC_WIN, VALLOC_SYSV),
            xscr: ast::pick(win, XSCR_WIN, XSCR_SYSV),
            vscr: ast::pick(win, VSCR_WIN, VSCR_SYSV),
            vfix: ast::pick(win, 0xFF000000, 0),
            vs0: ast::pick(win, V0 + 4, V0 + 14),
            vs1: ast::pick(win, V0 + 5, V0 + 15),
            over_x: NONE,
            c: x::Code::new(),
            passed: NONE,
            fused: NONE,
            chain_x: NONE,
            chain_r: NOREG,
            cmp_at: NONE,
            held_a: VNONE,
            held_b: VNONE,
            held_end: NONE,
            last_goto: NONE,
            mv_end: NONE,
            zeroed: NOREG,
            ec: x::Code::new(),
            disp_body: Body::new(),
            zf: Zf { reg: NOREG, sz: 0, at: NONE, pos: NONE },
            fb: x::RBP,
            save_off: -1,
            stop: NONE,
            pro: x::Code::new(),
            pro_warm: x::Code::new(),
            fin: FinScratch::new(),
            div_pair: NONE,
            div_mul: NONE,
            mul_twin: NONE,
            ipra_piece: NONE,
            self_sym: NONE,
            last_ipra: ~0u64,
            k1_c: 0xFFFFu16,
            k1_a: VNONE,
            k1_b: VNONE,
            k1_blk: NONE,
            mir: xmir::MirScratch::new(),
            mir_used: false,
            no_x64mir: stdlib::getenv("SC_NO_X64MIR") != null,
            cg_verify: stdlib::getenv("SC_CG_VERIFY") != null,
        };
    }

    /// Rebind this pooled generator to a new package and object while keeping allocated buffers.
    pub(package) fn rebind(self: &mut Self, pkg: &Package, o: &mut ob::Obj, win: bool) {
        self.cr.rebind(pkg, o);
        self.win = win;
        self.cpu = pkg.cpu;
        self.avx = pkg.cpu.vector >= 32;
        self.z512 = pkg.cpu.vector == 64;
        self.no_x64mir = stdlib::getenv("SC_NO_X64MIR") != null;
        self.cg_verify = stdlib::getenv("SC_CG_VERIFY") != null;
        self.xalloc = ast::pick(win, XALLOC_WIN, XALLOC_SYSV);
        self.xfix = ast::pick(win, XFIX_WIN, XFIX_SYSV);
        self.valloc = ast::pick(win, VALLOC_WIN, VALLOC_SYSV);
        self.xscr = ast::pick(win, XSCR_WIN, XSCR_SYSV);
        self.vscr = ast::pick(win, VSCR_WIN, VSCR_SYSV);
        self.vfix = ast::pick(win, 0xFF000000, 0);
        self.vs0 = ast::pick(win, V0 + 4, V0 + 14);
        self.vs1 = ast::pick(win, V0 + 5, V0 + 15);
        self.over_x = NONE;
        self.c.clear();
        self.passed = NONE;
        self.fused = NONE;
        self.chain_x = NONE;
        self.chain_r = NOREG;
        self.cmp_at = NONE;
        self.held_a = VNONE;
        self.held_b = VNONE;
        self.held_end = NONE;
        self.last_goto = NONE;
        self.mv_end = NONE;
        self.zeroed = NOREG;
        self.ec.clear();
        self.disp.truncate(0);
        self.disp_os.truncate(0);
        self.disp_lv = 0;
        self.base = false;
        self.copies.truncate(0);
        self.keep_flags = false;
        self.zf = Zf { reg: NOREG, sz: 0, at: NONE, pos: NONE };
        self.out_size = 0;
        self.fb = x::RBP;
        self.sret_keep = false;
        self.sret_lost = false;
        self.no_keep = false;
        self.shrink_tries = 0;
        self.shrink_preset = false;
        self.warm_sp = false;
        self.resv = 0;
        self.save_off = -1;
        self.jt.truncate(0);
        self.cjt.truncate(0);
        self.stop = NONE;
        self.pro.clear();
        self.pro_warm.clear();
        self.mem_stubs = [0; 4];
        self.cold_fn = false;
        self.div_pair = NONE;
        self.div_mul = NONE;
        self.mul_twin = NONE;
        self.zero_from = 0;
        self.zero_end = 0;
        self.pm = false;
        self.ipra_clob = null;
        self.ipra_len = 0;
        self.ipra_owner = null;
        self.ipra_scc = null;
        self.ipra_nmods = 0;
        self.ipra_piece = NONE;
        self.ipra_my_scc = 0;
        self.self_sym = NONE;
        self.last_ipra = ~0u64;
        self.has_ind_call = false;
        self.noret_rels.truncate(0);
        self.const_rels.truncate(0);
        self.const_argm.truncate(0);
        self.k1_c = 0xFFFFu16;
        self.k1_a = VNONE;
        self.k1_b = VNONE;
        self.k1_blk = NONE;
    }

    pub(package) fn unbind(self: &mut Self) {
        self.ipra_clob = null;
        self.ipra_len = 0;
        self.ipra_owner = null;
        self.ipra_scc = null;
        self.ipra_nmods = 0;
        self.cr.unbind();
    }

    pub(package) const fn set_ipra(
        self: &mut Self,
        clob: *const u64,
        len: usize,
        owner: *const u32,
        scc: *const u32,
        nmods: usize,
        piece: u32,
        my_scc: u32,
    ) {
        self.ipra_clob = clob;
        self.ipra_len = len;
        self.ipra_owner = owner;
        self.ipra_scc = scc;
        self.ipra_nmods = nmods;
        self.ipra_piece = piece;
        self.ipra_my_scc = my_scc;
    }

    pub(package) const fn last_clob(self: &Self) u64 {
        return self.last_ipra;
    }

    // Exact transitive clobber mask of package symbol `s` when visible under bottom-up IPRA, else `~0u64`.
    const fn ipra_get(self: &Self, s: u32) u64 {
        if self.ipra_clob == null || s as usize >= self.ipra_len || s == self.self_sym {
            return ~0u64;
        }
        if self.ipra_piece != NONE {
            if self.ipra_owner == null || self.ipra_scc == null || self.ipra_nmods == 0 {
                return ~0u64;
            }
            let ow = unsafe self.ipra_owner[s as usize];
            if ow != self.ipra_piece {
                let nmods = (unsafe self.ipra_scc[self.ipra_nmods - 1]) as usize;
                let rscc = if ow != NONE && nmods + ow as usize + 1 < self.ipra_nmods {
                    unsafe self.ipra_scc[nmods + ow as usize]
                } else {
                    let u = self.cr.p().syms[s as usize].unit;
                    if u == NONE || u as usize >= nmods {
                        return ~0u64;
                    }
                    unsafe self.ipra_scc[u as usize]
                };
                let rmod = rscc >> 16;
                let mmod = self.ipra_my_scc >> 16;
                let pk = self.cr.p();
                let sy = pk.syms[self.self_sym as usize];
                let ry = pk.syms[s as usize];
                let same_part = sy.unit != NONE && ry.unit == sy.unit && ry.own == sy.own;
                if !(rmod < mmod || rmod == mmod && ow != NONE && same_part && rscc < self.ipra_my_scc) {
                    return ~0u64;
                }
            }
        }
        return unsafe self.ipra_clob[s as usize];
    }

    // Registers written by the call site itself (arguments, sret, result, variadic rax, call-setup scratches).
    const fn call_arg_ret_mask(self: &Self, t: Inst) u64 {
        let b = self.cr.b();
        let mut m: u64 = bit(S0) | bit(S1) | bit(self.vs0) | bit(self.vs1);
        if self.ymm {
            m |= 0xFFFF0000u64;
        }
        if !self.win && (b.pool[t.b as usize + 1] & SIG_VARIADIC) != 0 {
            m |= bit(x::RAX);
        }
        if self.cr.lay.ret.kind == ab::L_SRET {
            m |= bit(self.arg(0));
        } else if self.cr.lay.ret.kind == ab::L_REG {
            for q in 0..self.cr.lay.ret.n as u32 {
                m |= bit(preg(self.cr.lay.parts[(self.cr.lay.ret.p0 + q) as usize]));
            }
        }
        for k in 0..self.cr.lay.locs.len() {
            let loc = self.cr.lay.locs[k];
            if loc.kind == ab::L_REG || loc.kind == ab::L_REF_REG {
                for q in 0..loc.n as u32 {
                    m |= bit(preg(self.cr.lay.parts[(loc.p0 + q) as usize]));
                }
            }
        }
        return m;
    }

    // Clobber mask for direct call instruction `t` combining `preserve_most` and bottom-up IPRA.
    fn call_clob(self: &mut Self, t: Inst) u64 {
        if t.op != O_CALL || self.cr.intrinsic(t.a).len() != 0 {
            return ~0u64;
        }
        let b = self.cr.b();
        let sym = b.syms[t.a as usize];
        let pm = self.is_pm_call(t);
        let ig = self.ipra_get(sym);
        if !pm && ig == ~0u64 {
            return ~0u64;
        }
        self.call_layout(t);
        if self.cr.lay.unknown {
            return ~0u64;
        }
        let mut m = if pm {
            self.pm_clob()
        } else {
            ~0u64
        };
        if ig != ~0u64 {
            m &= ig | self.call_arg_ret_mask(t);
        }
        return m;
    }

    // Populate `cr.lv.clob_*` with bottom-up IPRA callee clobber masks for `x64mir_isel::lower_call`.
    fn populate_mir_ipra(self: &mut Self) {
        self.cr.lv.clob_at.truncate(0);
        if self.ipra_clob == null {
            return;
        }
        let b = self.cr.b();
        let ni = b.insts.len();
        let mut any_ipra = false;
        for i in 0..ni {
            let t = b.insts[i];
            if t.op == O_CALL && self.cr.intrinsic(t.a).len() == 0 && self.ipra_get(b.syms[t.a as usize]) != ~0u64 {
                any_ipra = true;
                break;
            }
        }
        if !any_ipra {
            return;
        }
        self.cr.lv.clob_inst.truncate(0);
        self.cr.lv.clob_mask.truncate(0);
        let nq = self.cr.lv.order.len();
        for p in 0..nq {
            let clen = self.cr.lv.clob_inst.len() as u32;
            self.cr.lv.clob_at.push(clen);
            let bk = b.blocks[self.cr.lv.order[p] as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_CALL || self.cr.intrinsic(t.a).len() != 0 {
                    continue;
                }
                let ig = self.ipra_get(b.syms[t.a as usize]);
                if ig == ~0u64 {
                    continue;
                }
                let cm = ig | ast::pick(self.ymm, 0xFFFF0000u64, 0u64);
                self.cr.lv.clob_inst.push(i);
                self.cr.lv.clob_mask.push(cm);
            }
        }
        let clen = self.cr.lv.clob_inst.len() as u32;
        self.cr.lv.clob_at.push(clen);
    }

    // Compute exact transitive clobber mask of the finished body `s` from emitted `written` masks and call relocs.
    const fn compute_ipra(self: &Self, s: u32, csr: u64, has_fp: bool, pro_written: u64, ind_tail: bool) u64 {
        if self.ipra_clob == null {
            return ~0u64;
        }
        let b = self.cr.b();
        if self.base || self.cr.copy_k != 0 || b.naked || (self.cr.opf & (lv::OP_ASM | lv::OP_VASTART)) != 0 {
            return ~0u64;
        }
        let p = self.cr.p();
        let y = p.syms[s as usize];
        if !y.pkg_internal && !(self.ipra_piece == NONE && y.linkage == SL_LOCAL) {
            return ~0u64;
        }
        let abi_clob = ast::pick(self.win, ABI_CLOB_WIN, ABI_CLOB_SYSV);
        let mut cm: u64 = self.c.written | pro_written;
        if self.ymm {
            cm |= 0xFFFF0000u64;
        }
        if self.has_ind_call || ind_tail {
            if !self.pm {
                return ~0u64;
            }
            cm |= abi_clob;
        }
        let o = self.cr.obj();
        for k in 0..self.cr.rels.len() {
            let r = self.cr.rels[k];
            let nm = o.name_of(r.sym);
            let is_ct = r.kind == x::R_PC32 && nm.starts_with("__sc_ct.");
            if r.kind != x::R_PLT32 && !is_ct {
                continue;
            }
            let mut noret = false;
            for j in 0..self.noret_rels.len() {
                if self.noret_rels[j] == k as u32 {
                    noret = true;
                    break;
                }
            }
            if noret {
                continue;
            }
            if nm == place::TK_PRE_GP_SYM || nm == place::TK_BOTH_GP_SYM {
                cm |= bit(S0) | bit(S1) | 0xFFFFFFFFu64 << 16;
                continue;
            }
            if nm.starts_with("__sc_tk.") {
                cm |= bit(S0) | bit(S1);
                continue;
            }
            if nm.starts_with("__sc_pk.") {
                continue;
            }
            if nm == "___chkstk_ms" || nm == "__chkstk" {
                cm |= bit(x::RAX) | bit(S0) | bit(S1);
                continue;
            }
            let mut cs = NONE;
            for j in 0..self.const_rels.len() {
                if (self.const_rels[j] >> 32) as u32 == k as u32 {
                    cs = self.const_rels[j] as u32;
                    cm |= self.const_argm[j];
                    break;
                }
            }
            if cs == NONE {
                cs = p.find_symbol(nm);
            }
            if cs == s {
                continue;
            }
            if is_noret_name(nm) || cs != NONE && is_noret_name(p.spell(p.syms[cs as usize].name)) {
                continue;
            }
            let ig = if cs != NONE {
                self.ipra_get(cs)
            } else {
                ~0u64
            };
            if ig != ~0u64 {
                cm |= ig;
            } else if cs != NONE && is_pm_sym(p, cs) {
                cm |= PM_CALLEE_CLOB;
            } else if self.pm {
                cm |= abi_clob;
            } else {
                return ~0u64;
            }
        }
        let saved = (csr | ast::pick(has_fp, bit(x::RBP), 0u64)) & ~ast::pick(self.ymm, 0xFFFF0000u64, 0u64);
        return cm & ~saved & ~bit(x::RSP);
    }

    /// The table of object symbols, cleared for the next object's generator.
    pub(package) fn take_osyms(self: &mut Self) place::Osyms {
        let mut t = replace(&mut self.cr.osym, place::Osyms::new());
        t.clear();
        return t;
    }

    // ---- Values ----

    // Whether memory value type `t` may be in a vector register: `in_vreg`, or with AVX2 a vector of 32
    // bytes in a ymm register, with AVX-512 one of 64 in a zmm register. Only the instructions with 256-
    // and 512-bit forms read this; the others take such a vector from its home.
    const fn in_reg(self: &Self, t: u8) bool {
        return in_reg_of(self.cpu, t);
    }

    // Whether instruction `t` is the address of a thread-local variable that calls `__tls_get_addr`
    // (`tls_addr`): one of a shared library or another object's, on Linux.
    const fn tls_call(self: &Self, t: Inst) bool {
        return t.op == O_SYMADDR && self.cr.tls_sym(t.a) && !self.win && !self.tls_local(t.a);
    }

    // Whether thread-local body symbol `s` is at a fixed offset from the thread pointer the link sets
    // (local-exec): one the package defines, in an executable.
    const fn tls_local(self: &Self, s: u32) bool {
        let p = self.cr.p();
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
        self.cr.csr |= m;
        if m != 0 && self.cr.shrink && !self.cr.framing && self.cr.pos as usize < self.cr.lv.order.len() && !self.cr.lv.after[self.cr.lv.order[self.cr.pos as usize] as usize] {
            self.cr.shrink_bad = true;
        }
    }

    // Integer argument register `k` of the calling convention.
    const fn arg(self: &Self, k: u32) u8 {
        if self.win {
            return w64::gp_arg(k);
        }
        return cc::gp_arg(k);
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
        if (self.cr.pin & bit(r)) != 0 {
            // A parameter's part a call takes as it arrived (`pass_parts`) moves to another held register.
            let r2 = self.alloc(r >= V0);
            self.c.mov_rr(8, r2, r);
            self.cr.pin = self.cr.pin & ~bit(r) | bit(r2);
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
        if nx != O_RET && nx != O_CALL && nx != O_CALLIND && self.cr.ret_part(i, V0) == NOREG && !self.chain_ret(
            bd,
            bk,
            i,
        ) || ra == rb || self.cr.owner[rb as usize] != xb || self.cr.lv.uses[xb as usize] != 0 || self.cr.lv.end[xb as usize] != self.cr.pos || self.cr.va[xb as usize].home == H_FIXED {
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

    // Emit `rd = ra * k` using 1-2 cycle `lea`/shift/add/sub chains (`tmp != rd && tmp != ra` for chains
    // that need a scratch register; `mul_const` and `ovf_op` share this). Whether it emitted.
    fn emit_mul_const_r(self: &mut Self, sz: u32, rd: u8, ra: u8, k: i64, tmp: u8) bool {
        if k > 0 {
            let tz = k.trailing_zeros() as u32;
            let odd = k >> tz as i64;
            if odd == 1 && tz < sz * 8 {
                if tz == 0 {
                    if rd != ra {
                        self.c.mov_rr(sz, rd, ra);
                    }
                } else if tz == 1 {
                    self.lea_to(sz, rd, x::ix(ra, ra, 0, 0));
                } else {
                    if rd != ra {
                        self.c.mov_rr(sz, rd, ra);
                    }
                    self.c.shift_ri(x::SHL, sz, rd, tz);
                }
                return true;
            }
            if lea_factor(odd) {
                self.lea_to(sz, rd, x::ix(ra, ra, (odd - 1).trailing_zeros() as u8, 0));
                if tz != 0 {
                    self.c.shift_ri(x::SHL, sz, rd, tz);
                }
                return true;
            }
            if tz == 0 {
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
                        self.lea_to(sz, rd, x::ix(ra, ra, sc, 0));
                        self.lea_to(sz, rd, x::ix(rd, rd, (k / c - 1).trailing_zeros() as u8, 0));
                        return true;
                    }
                    for j in 1..4u8 {
                        if k == 1 + (c << j as i64) {
                            let s = if rd == ra {
                                tmp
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
            // (2^s + 1) << tz (s >= 4) and (2^s - 1) << tz (s >= 3): two parallel shifts + add/sub (2 cycles).
            let plus = odd > 9 && (odd - 1 & odd - 2) == 0;
            let minus = !plus && odd >= 7 && odd < 0x4000000000000000 && (odd & odd + 1) == 0;
            if plus || minus {
                let sh = if plus {
                    (odd - 1).trailing_zeros() as u32
                } else {
                    (odd + 1).trailing_zeros() as u32
                };
                if sh + tz < sz * 8 {
                    let op = ast::pick(plus, x::ADD, x::SUB);
                    if tz == 0 {
                        let src = if rd == ra {
                            self.c.mov_rr(sz, tmp, ra);
                            tmp
                        } else {
                            self.c.mov_rr(sz, rd, ra);
                            ra
                        };
                        self.c.shift_ri(x::SHL, sz, rd, sh);
                        self.c.alu_rr(op, sz, rd, src);
                    } else {
                        if tz == 1 {
                            self.lea_to(sz, tmp, x::ix(ra, ra, 0, 0));
                        } else {
                            self.c.mov_rr(sz, tmp, ra);
                            self.c.shift_ri(x::SHL, sz, tmp, tz);
                        }
                        if rd != ra {
                            self.c.mov_rr(sz, rd, ra);
                        }
                        self.c.shift_ri(x::SHL, sz, rd, sh + tz);
                        self.c.alu_rr(op, sz, rd, tmp);
                    }
                    return true;
                }
            }
            return false;
        }
        if k < 0 && k > -2147483648 {
            let n = -k;
            if lea_factor(n) {
                self.lea_to(sz, rd, x::ix(ra, ra, (n - 1).trailing_zeros() as u8, 0));
                self.c.unary(x::NEG, sz, rd);
                return true;
            }
            if n >= 2 && (n & n - 1) == 0 && n.trailing_zeros() as u32 < sz * 8 {
                if rd != ra {
                    self.c.mov_rr(sz, rd, ra);
                }
                self.c.shift_ri(x::SHL, sz, rd, n.trailing_zeros() as u32);
                self.c.unary(x::NEG, sz, rd);
                return true;
            }
        }
        return false;
    }

    // Product `i` of operand `a` (in `ra`) by constant `k` in one-cycle instructions where they take less
    // time than `imul`'s three cycles (LLVM's x86 lowering): an address (`lea`) by c of 3, 5 or 9; one then
    // a shift by c * 2^s; two by c * d (d also of 3, 5 or 9) and by 1 + c * 2^j (j of 1 to 3); shifts and
    // a sum or difference by (2^s +/- 1) * 2^tz; a negation after `lea` or shift by -c or -2^s.
    fn mul_const(self: &mut Self, i: u32, a: Value, sz: u32, ra: u8, k: i64) bool {
        if k > 0 {
            let tz = k.trailing_zeros() as u32;
            let odd = k >> tz as i64;
            let mut ok = odd == 1 && tz < sz * 8 || lea_factor(odd);
            if !ok && tz == 0 {
                for q in 0..3u32 {
                    let c: i64 = if q == 0 {
                        3
                    } else if q == 1 {
                        5
                    } else {
                        9
                    };
                    if k % c == 0 && lea_factor(k / c) {
                        ok = true;
                    }
                    for j in 1..4u8 {
                        if k == 1 + (c << j as i64) {
                            ok = true;
                        }
                    }
                }
            }
            if !ok {
                let plus = odd > 9 && (odd - 1 & odd - 2) == 0;
                let minus = !plus && odd >= 7 && odd < 0x4000000000000000 && (odd & odd + 1) == 0;
                if plus || minus {
                    let sh = if plus {
                        (odd - 1).trailing_zeros() as u32
                    } else {
                        (odd + 1).trailing_zeros() as u32
                    };
                    ok = sh + tz < sz * 8;
                }
            }
            if !ok {
                return false;
            }
            let rd = self.def(i);
            return self.emit_mul_const_r(sz, rd, ra, k, S0);
        }
        if k < 0 && k > -2147483648 {
            let n = -k;
            if lea_factor(n) {
                let rd = self.def(i);
                return self.emit_mul_const_r(sz, rd, ra, k, S0);
            }
            if n >= 2 && (n & n - 1) == 0 && n.trailing_zeros() as u32 < sz * 8 {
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
        let fixed = self.cr.va[x as usize].home == H_FIXED || self.cr.homed(x);
        if !fixed && (is_v(t) || is_vec(t)) == ra >= V0 {
            let own = self.cr.owner[ra as usize];
            let temp = own == NONE && (self.cr.tmps & bit(ra)) != 0;
            // A loop header parameter whose last read this is, which only the back edge writes on, and each
            // value after it on the way to the one that edge passes (`step_chain`): `v` holds the register,
            // which the parameter keeps (owner, home) for that value (`step_reg`), as a jump's parameter home.
            let first = own == xa && !temp && self.step_chain(x, xa, ra);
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
            // A callee-saved register `alloc` gave a loop's temporary (saved, no home) counts as a caller-saved one.
            let temps = self.xalloc | self.valloc | self.xfix & self.cr.csr & ~self.cr.fixed_busy;
            if (temps & bit(ra)) != 0 {
                // A segment keeps its register to its span's end: its value gives it to no other.
                let seg = self.cr.lv.seg_val(xa);
                // Under a plan the register of an operand that ends here is free of the plan's values until the
                // next instruction's result: a temporary that instruction alone reads takes it.
                let brief = seg && x as usize < self.cr.b().insts.len() && self.cr.lv.uses[x as usize] == 1 && x + 1 < self.cr.b().insts.len() as u32 && self.cr.lv.def_blk[x as usize + 1] == self.cr.lv.def_blk[x as usize] && self.reads(
                    x + 1,
                    v,
                );
                // Or no later segment or exit edge in the block needs the register (`lv::Live::releases_reg`).
                let solo = seg && self.cr.lv.releases_reg(self.cr.b(), self.cr.pos, self.cr.cur, xa, ra);
                let vxa = self.cr.va[xa as usize];
                let clean_mem = (vxa.home == H_SLOT || vxa.home == H_ARG) && !vxa.dirty;
                let dies = own == xa && (!seg || brief || solo) && self.cr.lv.uses[xa as usize] == 0 && (self.cr.lv.end[xa as usize] == self.cr.pos || clean_mem);
                if temp || dies {
                    if dies {
                        self.cr.va.index_mut(xa as usize).reg = NOREG;
                        self.cr.va.index_mut(xa as usize).dirty = false;
                        if solo {
                            self.cr.fixed_busy &= ~bit(ra);
                        }
                    }
                    self.cr.tmps &= ~bit(ra);
                    self.cr.bind(x, ra);
                    return ra;
                }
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
        if xa < ni || xa >= ni + b.params.len() as u32 || va.home != H_FIXED || va.reg != ra || self.cr.lv.uses[xa as usize] != 1 || self.cr.lv.end[xa as usize] != self.cr.pos {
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
        let px = gc::chain_home_param(self, i, false, true);
        if px == NONE {
            return NOREG;
        }
        return self.cr.va[px as usize].reg;
    }

    // The register `step_reg` or `fwd_reg` gives value `v`, which reads `a` before it writes, taken for
    // `v`: the edge's move vanishes. NOREG when neither gives one.
    fn def_shared(self: &mut Self, v: Value, a: Value) u8 {
        // A vector an instruction reads in memory (`vec_homes`) takes a slot, not the register.
        if self.cr.vmem[self.cr.vx(v) as usize] {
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
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[v as usize] as usize];
        let tyv = self.cr.vt(v);
        let fv = tyv == T_F32 || tyv == T_F64 || in_vreg(tyv);
        let ext = zext_returned(b, bk, v);
        let ret = v + 1 < bk.start + bk.len && b.insts[v as usize + 1].op == O_RET;
        let chain = !ext && !fv && self.chain_ret(b, bk, v);
        let ws = self.over_user(b, bk, v);
        return gc::next_reg_core(self, v, 0, self.xalloc | self.valloc, false, false, ret, chain, ws);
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
                let over_ty = (is_int(t.ty) || t.ty == T_PTR) && type_bits(t.ty, self.cr.ptr) <= 64 || is_v(t.ty) || !self.avx && in_vreg(
                    t.ty,
                );
                return ast::pick(
                    t.a == u && lv::over_inst(b, t) && over_ty || link && u != v && (t.a == u || t.b == u),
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
            let bits = type_bits(t.ty, self.cr.ptr);
            let shift = (t.op == O_SHL || t.op == O_LSHR || t.op == O_ASHR) && self.cr.const_of(t.b, &mut k) && k < bits as u64;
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
        if (v & (VPARAM | VFLAG)) != 0 || self.cr.lv.end[v as usize] != self.cr.pos || self.cr.va[v as usize].home != H_NONE || self.cr.homed(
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
        place::param_home(self, x);
        let va = self.cr.pva(x);
        if va.home != H_FIXED || va.reg == NOREG || (self.cr.tmps & bit(va.reg)) != 0 {
            return NOREG;
        }
        let r = va.reg;
        let ov = self.cr.owner[r as usize];
        if ov != x {
            if ov == NONE || ov < ni || ov >= ni + b.params.len() as u32 {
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
            if self.cr.lv.pfold[i] {
                let ti = self.cr.b().insts[i];
                if ti.op == O_VOP {
                    let v = self.cr.b().pool[ti.a as usize];
                    let x = self.cr.vx(v);
                    if x != NONE {
                        self.vlow[x as usize] = true;
                    }
                }
                continue;
            }
            if self.upper_op(i as u32) {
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
        return self.cr.plan_reg(x);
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
        self.cr.lv.loop_consts(b, &mut self.cr.lconst);
        // An integer a sign-extended 32-bit immediate holds stays an immediate.
        for x in 0..ni {
            let mut imm: i32 = 0;
            if self.cr.lconst[x] && b.insts[x].op == O_ICONST && self.imm32_of(
                x as u32,
                type_bits(b.insts[x].ty, 8),
                &mut imm,
            ) {
                self.cr.lconst[x] = false;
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
            leaf = leaf && !(self.cr.cret[x] && !self.cr.rarec[x]) && !(t.op == O_SYS && !sys_is_light(t.aux)) && t.op != O_VASTART && t.op != O_VAARG && !self.tls_call(
                t,
            );
            quiet = quiet && !(self.cr.cret[x] && self.vclob(t)) && !(t.op == O_SYS && !sys_is_light(t.aux)) && t.op != O_VASTART && t.op != O_VAARG && !self.tls_call(
                t,
            );
            bare = bare && !self.cr.cret[x] && !(t.op == O_CALL && self.cr.intrinsic(t.a).len() != 0);
        }
        bare = bare && leaf;
        // The registers the body's intrinsics write (`intrin_clob`): an intrinsic that writes vector
        // registers alone is no call (`calls`), so a body of them alone is bare.
        let mut iclob: u64 = 0;
        for x in 0..ni {
            let t = b.insts[x];
            if t.op == O_CALL && self.cr.intrinsic(t.a).len() != 0 {
                iclob |= self.intrin_clob(t, self.cr.intrinsic(t.a));
            }
        }
        // An xmm home: Microsoft x64's callee-saved xmm6..xmm15 (`vfix`) plus caller-saved xmm2..xmm3
        // (`VSCR_WIN`, never a return register and preserved by `preserve_most`), or xmm0..xmm3 in a
        // body that calls nothing that returns (`bare`, since a call's result arrives in xmm0 where
        // `restore_scratch` skips reloading); System V's caller-saved ones, xmm4..xmm7 too in a body
        // where no call that returns writes the vector homes (`quiet`). None that an intrinsic writes.
        self.vscr = if self.win && bare {
            VSCR_WIN_BARE
        } else if self.win {
            VSCR_WIN
        } else if quiet {
            VSCR_SYSV_BARE
        } else {
            VSCR_SYSV
        } & ~iclob;
        self.vec_homes();
        for x in 0..ni {
            if b.insts[x].op != O_WCONST {
                continue;
            }
            let mut zero = false;
            if !self.cr.vmem[x] && self.wconst_imm(x as u32, &mut zero) {
                self.cr.va.index_mut(x).home = H_REMAT;
            } else {
                self.cr.lconst[x] = false;
            }
        }
        // Mark cheap `ptradd(slotaddr, const)` rematerializable via `lea [rsp + off]` so RA
        // folds `[rsp + off]` into addressing modes and never spills it to a stack slot.
        for x in 0..ni {
            if self.cr.va[x].home == H_NONE && self.is_remat_slot_ptradd(x as u32) {
                self.cr.va.index_mut(x).home = H_REMAT;
            }
        }
        for k in 0..b.blocks.len() {
            if self.cr.lv.inner[k] == NONE || self.cr.lv.pos[k] == NONE {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let a = self.cr.lv.ua[i as usize];
                for u in a..a + self.cr.lv.un[i as usize] {
                    let v = self.cr.lv.uv[u as usize];
                    if (v & (VPARAM | VFLAG)) == 0 && v as usize < ni && self.cr.va[v as usize].home == H_REMAT && b.insts[v as usize].op == O_PTRADD && !late[v as usize] {
                        let d = self.cr.lv.def_blk[v as usize];
                        if d != NONE && self.cr.lv.pos[d as usize] != NONE && self.cr.lv.end[v as usize] > self.cr.lv.pos[d as usize] {
                            self.cr.lconst[v as usize] = true;
                        }
                    }
                }
            }
        }
        self.upper_marks(n);
        self.cr.want.truncate(0);
        let vw = lv::WANT_V | if !self.win {
            lv::WANT_SCRATCH
        } else {
            lv::WANT_SCRATCH | lv::WANT_CALLEE
        };
        for x in 0..n {
            let t = self.cr.xty(x as u32);
            let d = self.cr.lv.def_blk[x];
            let mut w: u8 = 0;
            let remat_v = x < ni && self.cr.va[x].home == H_REMAT;
            // A ymm register keeps only its low 16 bytes across a call (Microsoft x64's xmm6..xmm15).
            if self.in_reg(t) && type_bytes(t, 8) >= 8 && x < nv && !self.cr.vmem[x] && !(remat_v && !self.cr.lconst[x]) && d != NONE && self.cr.lv.pos[d as usize] != NONE && (self.cr.lv.end[x] > self.cr.lv.pos[d as usize] || x >= ni && d != 0) {
                w = if self.win && type_bytes(t, 8) == 16 || !self.crosses_call(x as u32, true) {
                    vw
                } else {
                    lv::WANT_V | lv::WANT_SCRATCH
                } | ast::pick(remat_v, lv::WANT_REMAT, 0u8);
            }
            if !in_mem(t) && d != NONE && self.cr.lv.pos[d as usize] != NONE && !(x < ni && (self.remat_inst(x as u32) || remat_v) && !self.cr.lconst[x]) {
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
                // A value a call reads after its argument moves stays out of the registers they write: no segment.
                if x < nv && late[x] {
                    w |= lv::WANT_WHOLE;
                } else if x < ni && (self.remat_inst(x as u32) || remat_v) {
                    let op = b.insts[x].op;
                    w |= ast::pick(
                        op == O_ICONST || op == O_FCONST || op == O_SYMADDR || op == O_PTRADD,
                        lv::WANT_REMAT,
                        lv::WANT_WHOLE,
                    );
                }
            }
            // Shrink-wrapped, the warm code saves no callee-saved register (the plan gives one in the framed
            // blocks alone): a value that asks for one asks for a scratch one too, but a value a call reads
            // after its argument moves (no home).
            if self.cr.shrink && late[x] {
                w = 0;
            } else if self.cr.shrink && (w & lv::WANT_CALLEE) != 0 {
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
            self.cr.want.push(w);
        }
        self.cr.plan_want_edges(false, &late);
        self.cr.plan_agg_params();
        self.cr.plan_entry_partners(&self.vlow, &self.vpre, &self.vpos);
        self.needs();
        let mut nd: u32 = NEED_MIN;
        let mut vd: u32 = 3;
        let vtotal = self.valloc.count_ones() as u32;
        self.cr.lv.vjcap.truncate(0);
        for p in 0..self.cr.lv.order.len() {
            let bk = b.blocks[self.cr.lv.order[p] as usize];
            let mut bvn: u32 = 3;
            for i in bk.start..bk.start + bk.len {
                nd = nd.max(self.need(i));
                bvn = bvn.max(self.vneed(i));
            }
            vd = vd.max(bvn);
            self.cr.lv.vjcap.push(vtotal - bvn.min(vtotal));
        }
        // The registers held for a call that takes parameters' parts as they arrive (`pass_parts`) are not
        // there for the instructions up to it, the first that calls.
        let pins = (self.cr.pin & self.xalloc).count_ones() as u32;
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
        let xtotal = self.xfix.count_ones() as u32 + self.xalloc.count_ones() as u32;
        let most = xtotal - nd;
        gc::plan_block_calls(self, NEED_MIN, pins, xtotal, false, Gen::clobbers);
        self.xhome = self.xscr;
        if leaf {
            self.xhome |= self.homes_free(b) & ~iclob;
        }
        self.cr.lv.clob_at.truncate(0);
        let mut any_ipra = false;
        for i in 0..ni {
            if self.cr.cpre[i + 1] != self.cr.cpre[i] || self.cr.rarec[i] {
                let t = b.insts[i];
                if t.op == O_CALL && self.cr.intrinsic(t.a).len() == 0 && (self.is_pm_call(t) || self.ipra_get(
                    b.syms[t.a as usize],
                ) != ~0u64) {
                    any_ipra = true;
                    break;
                }
            }
        }
        if any_ipra {
            self.cr.lv.clob_inst.truncate(0);
            self.cr.lv.clob_mask.truncate(0);
            let nq = self.cr.lv.order.len();
            for p in 0..nq {
                let clen = self.cr.lv.clob_inst.len() as u32;
                self.cr.lv.clob_at.push(clen);
                let bk = b.blocks[self.cr.lv.order[p] as usize];
                for i in bk.start..bk.start + bk.len {
                    if self.cr.cpre[i as usize + 1] == self.cr.cpre[i as usize] {
                        continue;
                    }
                    let cm = self.call_clob(b.insts[i as usize]);
                    self.cr.lv.clob_inst.push(i);
                    self.cr.lv.clob_mask.push(cm);
                }
            }
            let clen = self.cr.lv.clob_inst.len() as u32;
            self.cr.lv.clob_at.push(clen);
        }
        if self.cr.lv.rcall.len() != 0 {
            let mut w: usize = 0;
            let nq = self.cr.lv.order.len();
            let rc_mask = self.xhome | self.vscr | ast::pick(self.win && self.ymm, VSAVE_WIN, 0u64);
            for p in 0..nq {
                let a = self.cr.lv.rat[p] as usize;
                let e = self.cr.lv.rat[p + 1] as usize;
                self.cr.lv.rat[p] = w as u32;
                for j in a..e {
                    let ci = self.cr.lv.rcall[j];
                    let t = b.insts[ci as usize];
                    let clob = self.call_clob(t);
                    if clob == ~0u64 || (clob & rc_mask) != 0 {
                        self.cr.lv.rcall[w] = ci;
                        w += 1;
                    }
                }
            }
            self.cr.lv.rat[nq] = w as u32;
            self.cr.lv.rcall.truncate(w);
        }
        self.cr.lv.scap.truncate(0);
        let xs = if leaf {
            (self.xhome & ~self.resv).count_ones() as u32
        } else {
            let xalloc_cnt = self.xalloc.count_ones() as u32;
            for p in 0..self.cr.lv.jcap.len() {
                let bn = xtotal - self.cr.lv.jcap[p];
                self.cr.lv.scap.push(xalloc_cnt - bn.min(xalloc_cnt));
            }
            (self.xhome & ~self.resv).count_ones() as u32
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
        let arg_gp_sysv: [u8; 6] = [x::RDI, x::RSI, x::RDX, x::RCX, x::R8, x::R9];
        let arg_gp_win: [u8; 4] = [x::RCX, x::RDX, x::R8, x::R9];
        let arg_fp: [u8; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
        if self.win {
            self.cr.plan_rhint(V0, arg_gp_win[0..4], arg_fp[0..4], true);
        } else {
            self.cr.plan_rhint(V0, arg_gp_sysv[0..6], arg_fp[0..8], false);
        }
        gc::plan_call_hints(self);
        let _ = gc::plan_homes_params(self, Gen::clobbers, false, self.arg(0));
        self.plan_two_addr_rhints();
        gc::plan_cover(self, false);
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
        self.cr.lv.greedy = self.cr.p().tail;
        self.cr.lv.avoid = if self.ipra_clob != null && self.self_sym as usize < self.cr.p().ipra_avoid.len() {
            self.cr.p().ipra_avoid[self.self_sym as usize]
        } else {
            0u64
        };
        self.cr.lv.assign(
            b,
            &self.cr.want,
            lv::Caps {
                xc: self.xfix.count_ones() as u32,
                xs: xs,
                xj: most,
                vc: vc,
                vs: vs,
                // The upper registers hold only homes: the cap leaves `vd` of `valloc` for operands.
                vj: (vc + vs).min(vtotal - vd.min(vtotal)) + vu,
                vu: vu,
            },
            sets,
            &self.cr.arrm,
            0,
        );
        if self.cr.cg_verify {
            let err = cgv::verify_reg_plan_with(b, &self.cr.lv, sets, &mut self.cr.vscratch);
            assert(err.len() == 0, err);
        }
        self.cr.plan_finish_assign(
            self.xfix | ast::pick(self.win, VSAVE_WIN, 0u64),
            "x64gen: a callee-saved home in a block without the frame",
        );
        // Rematerialize spilled `ptradd(base, #imm32)` and `add/sub(base, #imm32)` whose base lives
        // exclusively in a dedicated CSR (defined outside loops or in the same single-block span):
        // avoids a stack slot + spill store + reload, and `ptradd` folds directly into `[br + disp32]`.
        if !self.cr.shrink && (self.cr.opf & lv::OP_ASM) == 0 && self.cr.lv.npred[0] == 0 && self.cr.lv.seg_x.len() != 0 {
            for x in 0..ni {
                if self.cr.lv.seg_val(x as u32) || self.cr.va[x].home != H_NONE || self.cr.lv.pfold[x] || self.cr.lv.seen(
                    x as u32,
                ) != x as u32 {
                    continue;
                }
                let d = self.cr.lv.def_blk[x];
                if d == NONE || self.cr.lv.pos[d as usize] == NONE {
                    continue;
                }
                if self.cr.lv.end[x] <= self.cr.lv.pos[d as usize] && !self.cr.crosses_c(x as u32) {
                    continue;
                }
                let t = b.insts[x];
                let mut base_v: Value = VNONE;
                if t.op == O_PTRADD && t.b == VNONE && t.a != VNONE && (t.a & VFLAG) == 0 {
                    base_v = t.a;
                } else if (t.op == O_ADD || t.op == O_SUB) && (type_bytes(t.ty, self.cr.ptr) == 4 || type_bytes(
                    t.ty,
                    self.cr.ptr,
                ) == 8) {
                    let bits = type_bits(t.ty, self.cr.ptr);
                    let mut imm: i32 = 0;
                    if t.a != VNONE && (t.a & VFLAG) == 0 && self.imm32_of(t.b, bits, &mut imm) && !(t.op == O_SUB && imm == -2147483648) {
                        base_v = t.a;
                    } else if t.op == O_ADD && t.b != VNONE && (t.b & VFLAG) == 0 && self.imm32_of(t.a, bits, &mut imm) {
                        base_v = t.b;
                    }
                }
                if base_v == VNONE {
                    continue;
                }
                let bx = self.cr.vx(base_v);
                let db = self.cr.lv.def_blk[bx as usize];
                if db == NONE || self.cr.lv.pos[db as usize] == NONE || self.cr.lv.seg_mem[bx as usize] || !self.cr.lv.seg_val(
                    bx,
                ) {
                    continue;
                }
                if self.cr.lv.inner[db as usize] != NONE && !(db == d && self.cr.lv.end[x] <= self.cr.lv.pos[d as usize]) {
                    continue;
                }
                if (base_v & VPARAM) == 0 && (self.cr.lv.seen(base_v) != base_v || self.cr.lv.pfold[bx as usize] || self.cr.va[bx as usize].home != H_NONE) {
                    continue;
                }
                let seg = self.cr.lv.vseg[bx as usize];
                if seg == NONE || self.cr.lv.vnext[seg as usize] != NONE || self.cr.lv.seg_a[seg as usize] > self.cr.lv.pos[d as usize] {
                    continue;
                }
                let r = self.cr.lv.seg_r[seg as usize];
                if (bit(r) & self.xfix) == 0 || self.cr.lv.rhead[r as usize] != seg || self.cr.lv.rnext[seg as usize] != NONE {
                    continue;
                }
                self.cr.va.index_mut(x).home = H_REMAT;
            }
        }
        self.late = late;
    }

    // Whether `v` is a cheap `ptradd(slotaddr, const)` into an unaliased local stack slot whose
    // combined displacement fits `lea r, [rsp + disp32]`.
    const fn is_remat_slot_ptradd(self: &Self, v: Value) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return false;
        }
        let b = self.cr.b();
        let x = v as usize;
        if x >= b.insts.len() || self.cr.lv.pfold[x] || self.cr.lv.seen(v) != v {
            return false;
        }
        let t = b.insts[x];
        if t.op != O_PTRADD || t.b != VNONE || t.a == VNONE || (t.a & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let base = b.insts[t.a as usize];
        if base.op != O_SLOTADDR {
            return false;
        }
        let s = base.a as usize;
        if s >= b.slots.len() {
            return false;
        }
        let off = (t.c as i32) as i64;
        return off >= -0x40000000 && off <= 0x40000000;
    }

    // Propagate known register hints across destructive two-address operations (`dst == lhs`, or
    // commutative `dst == rhs` when `rhs` dies) so chains into returns/calls and out of entry
    // parameters share one register without redundant moves.
    const fn plan_two_addr_rhints(self: &mut Self) {
        let b = self.cr.b();
        let ni = b.insts.len() as u32;
        let n = self.cr.lv.end.len() as u32;
        if self.cr.lv.rhint.len() != n as usize || b.blocks.len() == 0 {
            return;
        }
        let e0_start = ni + b.blocks[0].param_start;
        let arrm_len = self.cr.arrm.len() as u32;
        let nq = self.cr.lv.order.len();
        // Forward pass: entry-arg arrival / operand `rhint` -> `dst` when operand dies at `i`.
        for q in 0..nq {
            let k = self.cr.lv.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                if self.cr.lv.rhint[i as usize] != lv::REG_NONE || self.cr.want[i as usize] == 0 {
                    continue;
                }
                let t = b.insts[i as usize];
                if t.ty == T_NONE || in_mem(t.ty) || is_terminator(t.op) {
                    continue;
                }
                let un = self.cr.lv.un[i as usize];
                if un == 0 {
                    continue;
                }
                let dst_fp = is_v(t.ty);
                let form = op_form(t.op);
                let lhs_v = if form == F_BIN || form == F_UN || t.op == O_PTRADD {
                    self.cr.lv.seen(t.a)
                } else if t.op == O_SELECT {
                    self.cr.lv.seen(t.b)
                } else {
                    VNONE
                };
                let ua = self.cr.lv.ua[i as usize];
                let mut picked = lv::REG_NONE;
                for u in ua..ua + un {
                    let uv = self.cr.lv.uv[u as usize];
                    let ox = self.cr.lv.vix(b, uv);
                    if ox >= n || !self.cr.lv.over(b, ox, i) {
                        continue;
                    }
                    let dies = ox as usize < self.cr.lv.count.len() && self.cr.lv.count[ox as usize] == 1;
                    if !dies {
                        continue;
                    }
                    let mut r = self.cr.lv.rhint[ox as usize];
                    if r == lv::REG_NONE && ox >= e0_start && ox - e0_start < arrm_len {
                        let m = self.cr.arrm[(ox - e0_start) as usize];
                        if m != 0 && (m & m - 1) == 0 {
                            r = m.trailing_zeros() as u8;
                        }
                    }
                    if r != lv::REG_NONE && r >= V0 == dst_fp {
                        picked = r;
                        if uv == lhs_v {
                            break;
                        }
                    }
                }
                if picked != lv::REG_NONE {
                    self.cr.lv.rhint.set(i as usize, picked);
                }
            }
        }
        // Backward pass: `dst` `rhint` -> dying `lhs` (or commutative `rhs`) with no hint yet.
        let mut q = nq;
        while q > 0 {
            q -= 1;
            let k = self.cr.lv.order[q];
            let bk = b.blocks[k as usize];
            let mut i = bk.start + bk.len;
            while i > bk.start {
                i -= 1;
                let r = self.cr.lv.rhint[i as usize];
                if r == lv::REG_NONE {
                    continue;
                }
                let t = b.insts[i as usize];
                if t.ty == T_NONE || in_mem(t.ty) || is_terminator(t.op) {
                    continue;
                }
                let un = self.cr.lv.un[i as usize];
                if un == 0 {
                    continue;
                }
                let r_fp = r >= V0;
                let form = op_form(t.op);
                let lhs_v = if form == F_BIN || form == F_UN || t.op == O_PTRADD {
                    self.cr.lv.seen(t.a)
                } else if t.op == O_SELECT {
                    self.cr.lv.seen(t.b)
                } else {
                    VNONE
                };
                let ua = self.cr.lv.ua[i as usize];
                let mut best_ox = NONE;
                for u in ua..ua + un {
                    let uv = self.cr.lv.uv[u as usize];
                    let ox = self.cr.lv.vix(b, uv);
                    if ox >= n || self.cr.lv.rhint[ox as usize] != lv::REG_NONE || self.cr.want[ox as usize] == 0 {
                        continue;
                    }
                    if !self.cr.lv.over(b, ox, i) || is_v(self.cr.xty(ox)) != r_fp {
                        continue;
                    }
                    let dies = ox as usize < self.cr.lv.count.len() && self.cr.lv.count[ox as usize] == 1;
                    if !dies {
                        continue;
                    }
                    best_ox = ox;
                    if uv == lhs_v {
                        break;
                    }
                }
                if best_ox != NONE {
                    self.cr.lv.rhint.set(best_ox as usize, r);
                }
            }
        }
    }

    // The operands instruction `i` reads in registers, onto `nuse`: its own, a folded operand's in its
    // place (VNONE where it was; the list stops growing at 64), then a terminator's edge arguments as the
    // plan reads them (`Live::arg`). The count of the operands (the arguments follow).
    fn op_uses(self: &mut Self, i: u32) usize {
        let b = self.cr.b();
        let t = b.insts[i as usize];
        lver::uses(b, t, &mut self.cr.nuse);
        let mut k: usize = 0;
        // Each step takes one operand, a folded one's operands after the others.
        while k < self.cr.nuse.len() {
            let v = self.cr.nuse[k];
            if self.folded(v) && self.cr.nuse.len() < 64 {
                lver::uses(b, b.insts[v as usize], &mut self.cr.nuse2);
                self.cr.nuse[k] = VNONE;
                for j in 0..self.cr.nuse2.len() {
                    self.cr.nuse.push(self.cr.nuse2[j]);
                }
            }
            k += 1;
        }
        let n = self.cr.nuse.len();
        if is_terminator(t.op) {
            b.succ_edges(t, &mut self.nedges);
            for e in 0..self.nedges.len() {
                for q in 0..b.edge_nargs(self.nedges[e]) {
                    self.cr.nuse.push(self.cr.lv.arg(b, self.nedges[e], q));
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
                for q in 0..self.cr.nuse.len() {
                    let v = self.cr.nuse[q];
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
                // A shift by a constant below the type's width takes no rcx: it is counted as the class of 4 is.
                let mut sk: u64 = 0;
                let shift = t.op >= O_SHL && t.op <= O_ASHR && class == 5 && self.cr.const_of(t.b, &mut sk) && sk < type_bits(
                    t.ty,
                    self.cr.ptr,
                ) as u64;
                if shift || counted_op(t.op, class) && (t.op != O_VOP || counted_vop(t)) {
                    let mut n = extra_reg(t.op) + (class == 8) as u32 + (t.ty != T_NONE && !is_v(t.ty) && !in_mem(t.ty)) as u32;
                    // The operands among the open values are counted once, as operands.
                    let mut mine: u32 = 0;
                    for q in 0..nops {
                        let v = self.cr.nuse[q];
                        if v == VNONE {
                            continue;
                        }
                        let vt = self.cr.vt(v);
                        n += (!is_v(vt) && !in_mem(vt)) as u32;
                        if (v & (VPARAM | VFLAG)) == 0 && self.nopen[v as usize] {
                            let mut first = true;
                            for j in 0..q {
                                first = first && self.cr.nuse[j] != v;
                            }
                            mine += first as u32;
                        }
                    }
                    if t.op == O_CALL && (b.pool[t.b as usize + 2] & AGG) != 0 {
                        let sz = b.pool[(b.pool[t.b as usize + 2] & ~AGG) as usize];
                        if sz > 16 && sz <= 32 {
                            n = n.max((sz + 7) / 8);
                        }
                    }
                    self.xneed[i as usize] = (n + open - mine).max(NEED_MIN).min(class) as u8;
                }
                for q in 0..self.cr.nuse.len() {
                    let v = self.cr.nuse[q];
                    if (v & (VPARAM | VFLAG)) == 0 && v >= bk.start && v < bk.start + bk.len {
                        self.nrem[v as usize] -= 1;
                        if self.nrem[v as usize] == 0 && self.nopen[v as usize] {
                            self.nopen[v as usize] = false;
                            open -= 1;
                        }
                    }
                }
                if t.ty != T_NONE && !is_v(t.ty) && !in_mem(t.ty) && self.cr.want[i as usize] == 0 && self.nrem[i as usize] != 0 && !self.remat_inst(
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
            if in_mem(t.ty) || t.op == O_VOP || t.op == O_ASM || t.op == O_SYS && !sys_is_light(t.aux) {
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
            let mut k: u64 = 0;
            if !self.cr.const_of(t.b, &mut k) && !self.cr.const_of(t.a, &mut k) {
                return 8;
            }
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
        // An inline overlapping `memcpy` loads every <16-byte tail chunk (8, 4, 2, 1) into its own GP
        // temporary while holding both base pointers: up to 2 + popcount(n & 15) <= 6 GP registers.
        if t.op == O_MEMCPY && t.aux == MEM_OVERLAP {
            let mut n: u64 = 0;
            if self.cr.const_of(t.c, &mut n) && n <= MEM_INLINE && !(n <= 16 && (n == 0 || (n & n - 1) == 0)) {
                let tail = (n & 15).count_ones() as u32;
                if tail >= 3 {
                    return 2 + tail;
                }
            }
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
        let b = self.cr.b();
        let t = b.insts[i as usize];
        if is_vec(t.ty) || t.op == O_VOP || t.op == O_SELECT && is_v(t.ty) {
            return 6;
        }
        if t.op == O_CALL && (b.pool[t.b as usize + 2] & AGG) != 0 {
            let sz = b.pool[(b.pool[t.b as usize + 2] & ~AGG) as usize];
            if sz > 16 && sz <= 32 {
                return 4;
            }
        }
        if t.op == O_STORE && self.cr.self_lay.ret.kind == ab::L_REG && self.cr.self_lay.ret.n > 2 && b.sig != NONE && t.a == (VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize]) {
            return 4;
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
        self.cr.vmem.truncate(0);
        self.cr.vmem.resize_default(self.cr.lv.end.len());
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
            ) || type_bytes(lane_type(t.ty), 8) < 8 || self.avx || t.aux == C_EQ || t.aux == C_NE) || self.avx && is_vec(
                t.ty,
            ) && type_bytes(t.ty, 8) == 32 && arith && avx_of_op(t.op, lane_type(t.ty)) != NONE || self.z512 && is_vec(
                t.ty,
            ) && type_bytes(t.ty, 8) == 64 && arith && evex_of_op(t.op, lane_type(t.ty)) != NONE || t.op == O_BITCAST && self.in_reg(
                t.ty,
            ) && self.in_reg(self.cr.vt(t.a)) || self.reduce_reg(t) || self.ext_reg(t) || t.op == O_VOP && (self.cr.lv.pfold[i] || self.idiom_reg(
                t,
            ) || self.float_reg(t) || self.vop_reg(t)) || self.sumw_reg(t) || self.dot_reg(t) || self.mulw_reg(t) || t.op == O_MUL && is_vec(
                t.ty,
            ) && type_bytes(lane_type(t.ty), 8) == 4 && type_bytes(t.ty, 8) == 16 && in_vreg(t.ty) || (t.op == O_MULHS || t.op == O_MULHU) && is_vec(
                t.ty,
            ) && type_bytes(lane_type(t.ty), 8) == 4 && self.in_reg(t.ty);
            // An intrinsic's template reads its arguments and writes its result in xmm registers when the call
            // passes them whole there (`call` renames them in place).
            let intr = t.op == O_CALL && self.cr.intrinsic(t.a).len() != 0;
            if intr {
                self.call_layout(t);
            }
            let ret_reg = intr && self.cr.lay.whole_vreg(self.cr.lay.ret, t.ty);
            if is_vec(t.ty) && !reg_op && t.op != O_LOAD && !ret_reg {
                self.cr.vmem[i] = true;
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
                self.cr.vmem[self.cr.vx(t.a) as usize] = true;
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
            let whole = place::vec_use_mem(&mut self.cr, t, call);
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
            let mut reg = t.op == O_LOAD && is_vec(t.ty) && self.in_reg(t.ty) && !self.cr.vmem[i] || t.op == O_STORE && is_vec(
                self.cr.vt(t.b),
            ) && self.in_reg(self.cr.vt(t.b)) && !self.cr.vmem[self.cr.vx(t.b) as usize];
            if t.op == O_JMP || t.op == O_BR {
                lv::each_use(b, t, &mut self.cr.uses);
                reg = true;
                for k in 0..self.cr.uses.len() {
                    let vt = self.cr.vt(self.cr.uses[k]);
                    reg = reg && (!in_mem(vt) || is_vec(vt) && self.in_reg(vt) && !self.cr.vmem[self.cr.vx(
                        self.cr.uses[k],
                    ) as usize]);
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
        if v {
            return self.cr.crosses_in(x, &self.vpre, &self.vpos);
        }
        return self.cr.crosses_c(x);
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

    // Whether call instruction `t` calls an internal preserve-most callee.
    const fn is_pm_call(self: &Self, t: Inst) bool {
        if t.op != O_CALL {
            return false;
        }
        let b = self.cr.b();
        return place::preserve_most(self.cr.p(), b.syms[t.a as usize], b.pool[t.b as usize + 1]);
    }

    // Registers clobbered by a preserve-most call whose layout is in `self.cr.lay`: return registers
    // (rax, rdx, xmm0, xmm1), AVX-512 upper xmm16..xmm31 (and all xmm/ymm when `self.ymm` runs
    // `vzeroupper`), plus any GP/XMM argument or sret register written by this call.
    const fn pm_clob(self: &Self) u64 {
        let mut m: u64 = bit(x::RAX) | bit(x::RDX) | bit(V0) | bit(V0 + 1) | VUPPER;
        if self.ymm {
            m |= 0xFFFF0000u64;
        }
        if self.cr.lay.ret.kind == ab::L_SRET {
            m |= bit(self.arg(0));
        }
        for k in 0..self.cr.lay.locs.len() {
            let loc = self.cr.lay.locs[k];
            if loc.kind == ab::L_REG || loc.kind == ab::L_REF_REG {
                for q in 0..loc.n as u32 {
                    m |= bit(preg(self.cr.lay.parts[(loc.p0 + q) as usize]));
                }
            }
        }
        return m;
    }

    // Whether call `t` (preserve-most or IPRA) clobbers no scratch home register (or Windows ymm home).
    fn preserves_homes(self: &mut Self, t: Inst) bool {
        let clob = self.call_clob(t);
        let homes = ast::pick(
            self.win,
            XSCR_WIN | VSCR_WIN | ast::pick(self.ymm, VSAVE_WIN, 0u64),
            XSCR_SYSV | VSCR_SYSV,
        );
        return clob != ~0u64 && (clob & homes) == 0;
    }

    // `cpre` and `cpos`: the calls that return to a use (`clobbers`, not `dead_end`)
    // before each instruction index, and the blocks holding one before each layout position; `vpre` and
    // `vpos` the same for the ones that write the vector homes (`vclob`).
    fn call_tables(self: &mut Self) {
        let b = self.cr.b();
        let ni = b.insts.len();
        let (pre, can) = self.cr.tks;
        place::call_tables_init(&mut self.cr, &mut self.vpre, pre, can);
        for i in 0..ni {
            let t = b.insts[i];
            // A tick call a thunk takes writes no GP home (`tick_call`); under AVX/AVX-512 it clobbers
            // non-fixed vector registers (`vpre`) because the thunk saves only GP / 128-bit XMM state.
            if self.cr.tick[i] != 0 {
                if self.avx || self.z512 {
                    self.vpre[i + 1] = 1;
                }
                continue;
            }
            // A sibling call does not come back: the body around it may be a leaf. A block out of the layout
            // (the run-time copies' dispatch, which `dispatch` emits) has no code here.
            let d = self.cr.lv.def_blk[i];
            let intr = t.op == O_CALL && self.cr.intrinsic(t.a).len() != 0;
            let c = self.cr.lv.pos[d as usize] != NONE && self.calls(t) && !lv::dead_end(
                self.cr.p(),
                b,
                &self.cr.lv,
                i,
                &mut self.cr.uses,
            ) && !((t.op == O_CALL || t.op == O_CALLIND && !self.win) && gc::sib_shape(self, i as u32, t, true)) && !self.cr.mem_tail(
                i as u32,
                t,
            );
            self.cr.cret[i] = c;
            if c && (self.cr.rare(i as u32) || !intr && self.preserves_homes(t)) {
                self.cr.rarec[i] = true;
            } else if c {
                self.cr.cpre[i + 1] = 1;
                self.vpre[i + 1] = self.vclob(t) as u32;
            }
        }
        self.cr.call_prefix(&mut self.vpre, &mut self.vpos);
    }

    // Whether portable vector operation `t` is computed in registers and takes none for itself (`calls`,
    // `homes_free`, `vec_homes`): a lane test into a bitmask and a choice by one, of vectors in xmm registers
    // (`mask_reg`, `choose_reg`); a comparison into a bitmask of 32-byte vectors (AVX2: `ymm_mask`); a half
    // of a 32-byte vector and two halves joined (`half_reg`); an access through a pointer under a constant
    // mask of the first lanes (`front_reg`); an unchecked gather of every lane (`gather_reg`).
    const fn vop_reg(self: &Self, t: Inst) bool {
        return vop_reg_of(self.cpu, self.cr.b(), t);
    }

    const fn front_reg(self: &Self, t: Inst) u32 {
        return front_reg_of(self.cpu, self.cr.b(), t);
    }

    const fn gather_reg(self: &Self, t: Inst) bool {
        return gather_reg_of(self.cpu, self.cr.b(), t);
    }

    const fn vclob(self: &Self, t: Inst) bool {
        return !(t.op == O_CALL && self.cr.intrinsic(t.a).len() != 0);
    }

    // `clobbers` of `t` but a vector operation the body computes in registers (`ext_reg`, `idiom_reg`,
    // `float_reg`, `vop_reg`) and an intrinsic that writes vector registers alone (`intrin_clob`), and a
    // thread-local address that calls `__tls_get_addr` (`tls_call`).
    fn calls(self: &Self, t: Inst) bool {
        let vec_intrin = t.op == O_CALL && self.cr.intrinsic(t.a).len() != 0 && (self.intrin_clob(
            t,
            self.cr.intrinsic(t.a),
        ) & 0xFFFF) == 0;
        return Gen::clobbers(self.cr.b(), t) && !self.ext_reg(t) && !self.idiom_reg(t) && !self.float_reg(t) && !self.vop_reg(
            t,
        ) && !vec_intrin || self.tls_call(t);
    }

    const fn clobbers(b: &Body, t: Inst) bool {
        let op = t.op;
        if op == O_CALL || op == O_CALLIND || op == O_ASM || op == O_VOP && !lv::reduces(t) || (op == O_MEMCPY || op == O_MEMSET) && !place::inline_mem(
            b,
            t,
            X64_MEM_INLINE,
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
        if (b.pool[b.sig as usize + 2] & AGG) != 0 || rl.kind == ab::L_SRET {
            return 0;
        }
        // The entry's parameters: the other blocks' take what instructions define.
        let e = b.blocks[0];
        for q in e.param_start..e.param_start + e.param_len as u32 {
            if b.params[q as usize] == T_I128 || is_vec(b.params[q as usize]) {
                return 0;
            }
        }
        let mut free = if rl.kind == ab::L_REG && rl.n > 1 {
            all & ~(bit(x::RAX) | bit(x::RDX))
        } else {
            all
        };
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            let op = t.op;
            let mut k: u64 = 0;
            let shift = op == O_SHL || op == O_LSHR || op == O_ASHR;
            if t.ty == T_I128 || (op == O_CALL || op == O_CALLIND) && self.cr.cret[i] || op == O_ASM || op == O_SYS && !sys_is_light(
                t.aux,
            ) || op == O_VOP && !self.reduce_reg(t) && !self.ext_reg(t) && !self.idiom_reg(t) && !self.float_reg(t) && !self.vop_reg(
                t,
            ) && !self.cr.lv.pfold[i] || op == O_VASTART || op == O_VAARG || op == O_MEMCPY || op == O_MEMSET || is_vec(
                t.ty,
            ) && (op == O_MULHU || op == O_MULHS || op >= O_SDIV && op <= O_UREM) || op >= O_ADDO && op <= O_MULO && (t.aux == OV_SIGNED || type_bits(
                t.ty,
                8,
            ) < 32) || self.tls_call(t) || shift && is_vec(t.ty) && self.cr.lv.vshimm(b, t) == NONE {
                return 0;
            }
            if op == O_ACAS || op == O_ARMW && (t.aux >> 4 == RMW_AND || t.aux >> 4 == RMW_OR || t.aux >> 4 == RMW_XOR) {
                free &= ~bit(x::RAX);
            } else if op == O_MULHU && type_bits(t.ty, 8) == 64 && self.cpu.bmi2 && self.twin_product(
                i as u32,
                t,
                false,
            ) == NONE {
                // MULX (`mulx_high`), but for the high half of an earlier product's `mul` (below).
                free &= ~bit(x::RDX);
            } else if op == O_MUL && t.ty == T_I64 && !self.cr.lv.pfold[i] && self.twin_product(i as u32, t, true) != NONE {
                // A product whose high half comes later: one `mul` gives both (`int_op`).
                free &= ~(bit(x::RAX) | bit(x::RDX));
            } else if op == O_MULHU || op == O_MULHS || op >= O_SDIV && op <= O_UREM || op == O_MULO && type_bits(
                t.ty,
                8,
            ) == 64 && !self.cr.const_of(t.b, &mut k) && !self.cr.const_of(t.a, &mut k) {
                free &= ~(bit(x::RAX) | bit(x::RDX));
            } else if shift && !is_vec(t.ty) && !(self.cr.const_of(t.b, &mut k) && k < type_bits(t.ty, self.cr.ptr) as u64) && (!self.cpu.bmi2 || self.cr.lv.pfold[i] || t.ty == T_I128) {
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
        let k = self.cr.const_sym("__sc_tab.", [bits]);
        self.c.vload(n, r - V0, x::rip());
        self.reloc_rip(x::R_PC32, k, 0);
    }

    // Register `r` = the address of body symbol `s` plus `addend`.
    fn sym_addr(self: &mut Self, r: u8, s: u32, addend: i64) {
        let os = self.cr.osym_of(s);
        let p = self.cr.p();
        let ps = p.syms[self.cr.b().syms[s as usize] as usize];
        if ps.kind == SK_TLS && self.win {
            self.win_tls_addr(r, os, addend);
            return;
        }
        if ps.kind == SK_TLS && self.tls_local(s) {
            // mov r, fs:[0]; lea r, [r + x@tpoff]
            self.cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
            self.c.mark_written(bit(r));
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

    // `r` (not S0) = the base of the thread's `.tls` block on Windows; marks `os` as TLS. S0 is the scratch.
    fn win_tls_base(self: &mut Self, r: u8, os: u32) {
        self.cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
        let ti = self.cr.obj().sym("_tls_index");
        self.c.rm(0, 0x8B, false, S0, x::rip(), false);
        self.reloc_rip(x::R_PC32, ti, 0);
        // mov r, gs:[0x58]
        self.c.mark_written(bit(r));
        self.c.byte(0x65);
        self.c.byte(0x48 | r >> 3 << 2);
        self.c.byte(0x8B);
        self.c.byte((r & 7) << 3 | 4);
        self.c.byte(0x25);
        self.c.d32(0x58);
        self.c.rm(0, 0x8B, true, r, x::ix(r, S0, 3, 0), false);
    }

    // `r` (not S0) = the address of thread-local variable `os` plus `addend` on Windows (native TLS, as
    // clang emits it): the thread's block from the TEB's TLS array at the module's `_tls_index`, then
    // the variable's offset in `.tls`. S0 is the scratch.
    fn win_tls_addr(self: &mut Self, r: u8, os: u32, addend: i64) {
        self.win_tls_base(r, os);
        // The displacement: the variable's section offset.
        self.lea_rel(r, x::R_SECREL, os, addend);
    }

    // lea r, [r + disp32], the displacement relocation `kind` of object symbol `os` plus `addend`.
    fn lea_rel(self: &mut Self, r: u8, kind: u8, os: u32, addend: i64) {
        self.c.mark_written(bit(r));
        self.c.byte(0x48 | r >> 3 << 2 | r >> 3);
        self.c.byte(0x8D);
        self.c.byte(0x80 | (r & 7) << 3 | r & 7);
        if (r & 7) == 4 {
            self.c.byte(0x24);
        }
        let at = self.c.len();
        self.c.d32(0);
        self.cr.rels.push(CRel { at: at, kind: kind, sym: os, addend: addend });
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
        self.cr.rels.push(CRel { at: at, kind: x::R_PLT32, sym: g, addend: -4 });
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
        self.cr.rels.push(CRel { at: at, kind: kind, sym: sym, addend: addend - (end - at) as i64 });
    }

    // `vzeroupper` when the body holds a 32-byte vector in a register (`ymm`): before a call or a return,
    // so code of the legacy SSE encoding runs without the upper halves' state. The body's own SSE
    // operations take their VEX forms (`Code.vex`).
    fn upper_clear(self: &mut Self) {
        self.k1_c = 0xFFFFu16;
        if self.ymm {
            self.c.vzeroupper();
        }
    }

    // `upper_clear` before the call `lay` lays out, unless it passes or returns a 32-byte vector in a ymm
    // register (its upper half an argument's; the callee runs the AVX encoding).
    fn call_clear(self: &mut Self) {
        self.k1_c = 0xFFFFu16;
        if !ymm_parts(&self.cr.lay) {
            self.upper_clear();
        }
    }

    // A call of C function `name`.
    fn call_sym(self: &mut Self, name: str) {
        self.k1_c = 0xFFFFu16;
        self.upper_clear();
        let at = self.c.call32();
        self.called = true;
        let s = self.cr.obj().sym(name);
        self.cr.rels.push(CRel { at: at, kind: x::R_PLT32, sym: s, addend: -4 });
    }
}

extend Gen as Mover {
    fn do_move(self: &mut Self, src: Lc, dst: Lc, v: bool, bytes: u32) {
        let mut k: i32 = 0;
        if dst.kind != LC_REG && src.kind == LC_VAL && !v && bytes <= 8 && self.imm32_of(
            self.cr.xval(src.val),
            8 * bytes,
            &mut k,
        ) {
            self.c.mov_mi(bytes, x::at(dst.reg, dst.off), k);
            return;
        }
        gc::do_move(self, src, dst, v, bytes, self.vs0, S0);
    }

    fn scratch(self: &mut Self, m: Mv) Lc {
        let mut vals = false;
        let mut mm = false;
        for q in 0..self.cr.mv.len() {
            let p = self.cr.mv[q];
            vals = vals || !p.done && p.src.kind == LC_VAL;
            mm = mm || !p.done && p.src.kind == LC_MEM && p.dst.kind == LC_MEM;
        }
        let busy = self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy | move_regs(&self.cr.mv);
        if !m.v && !vals && (busy & bit(x::RAX)) == 0 {
            return lc_reg(x::RAX);
        }
        if !m.v && !vals && !mm && (busy & bit(S1)) == 0 {
            return lc_reg(S1);
        }
        return lc_mem(x::RSP, self.cr.slot_alloc(64, 16) as i32);
    }
}

extend Gen as RegGen {
    fn cr_ref(self: &Self) &Core {
        return &self.cr;
    }

    fn cr_mut(self: &mut Self) &mut Core {
        return &mut self.cr;
    }

    fn move_reg(self: &mut Self, t: u8, dst: u8, src: u8) {
        if dst == src {
            return;
        }
        if dst >= V0 && type_bytes(t, self.cr.ptr) == 64 {
            assert(src >= V0, "x64gen: a move between register files");
            self.c.evex_rr(0x66, 1, 0x6F, true, dst - V0, 0, src - V0);
        } else if dst >= V0 && type_bytes(t, self.cr.ptr) == 32 {
            assert(src >= V0, "x64gen: a move between register files");
            self.c.vex_rr(0, 1, 0x28, false, true, dst - V0, 0, src - V0);
        } else if dst >= V0 {
            assert(src >= V0, "x64gen: a move between register files");
            self.c.vmov(dst - V0, src - V0);
        } else {
            let _ = t;
            let n = self.c.len();
            let at = if !self.cr.stubbing && self.cr.pos as usize < self.cr.lv.order.len() {
                self.cr.blk_at[self.cr.lv.order[self.cr.pos as usize] as usize]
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
        let i = self.cr.b().insts[x as usize];
        if i.op == O_ICONST {
            self.mov_imm(r, i.b as u64 << 32 | i.a as u64, type_bytes(t, self.cr.ptr));
        } else if i.op == O_FCONST {
            self.fconst(r, t == T_F64, i.b as u64 << 32 | i.a as u64);
        } else if i.op == O_WCONST {
            let ok = self.wconst_imm_into(v, r);
            assert(ok, "x64gen: unrematerializable vector constant");
        } else if i.op == O_SLOTADDR && self.cr.salias[i.a as usize] != NONE {
            let (b, o) = self.slot_mem(i.a, 0);
            self.c.lea(r, x::at(b, o as i32));
        } else if i.op == O_SLOTADDR {
            self.c.lea(r, x::at(x::RSP, self.cr.slot_off[i.a as usize] as i32));
        } else if i.op == O_PTRADD {
            let bx = self.cr.vx(i.a);
            if (i.a & (VPARAM | VFLAG)) == 0 && bx as usize < self.cr.b().insts.len() && self.cr.b().insts[bx as usize].op == O_SLOTADDR {
                let s = self.cr.b().insts[bx as usize].a;
                let (breg, boff) = if self.cr.salias[s as usize] != NONE {
                    self.slot_mem(s, i.c as i32)
                } else {
                    (x::RSP, self.cr.slot_off[s as usize] + (i.c as i32) as i64)
                };
                self.c.lea(r, x::at(breg, boff as i32));
            } else {
                let br = self.cr.lv.seg_r[self.cr.lv.vseg[bx as usize] as usize];
                self.c.lea(r, x::at(br, i.c as i32));
            }
        } else if i.op == O_ADD || i.op == O_SUB {
            let sz = type_bytes(i.ty, self.cr.ptr);
            let bits = sz * 8;
            let mut imm: i32 = 0;
            let (base_v, disp) = if self.imm32_of(i.b, bits, &mut imm) {
                (
                    i.a,
                    if i.op == O_SUB {
                        -imm
                    } else {
                        imm
                    }
                )
            } else {
                let _ = self.imm32_of(i.a, bits, &mut imm);
                (i.b, imm)
            };
            let br = self.cr.lv.seg_r[self.cr.lv.vseg[self.cr.vx(base_v) as usize] as usize];
            self.lea_to(sz, r, x::at(br, disp));
        } else {
            self.sym_addr(r, i.a, i.b as i32);
        }
    }

    fn ld_frame_x(self: &mut Self, ty: u8, r: u8, is_arg: bool, off: i32) {
        self.ld(ty, r, x::at(ast::pick(is_arg, self.fb, x::RSP), off));
    }

    fn st_sp_x(self: &mut Self, ty: u8, r: u8, off: i32) {
        self.st(ty, r, x::at(x::RSP, off));
    }

    fn sp_reg(self: &Self) u8 {
        return x::RSP;
    }

    fn fp_reg(self: &Self) u8 {
        return self.fb;
    }

    fn vreg0(self: &Self) u8 {
        return V0;
    }

    fn code_pos(self: &Self) u32 {
        return self.c.len();
    }

    fn lay_call(self: &mut Self, t: Inst) bool {
        if t.op == O_CALL && self.cr.intrinsic(t.a).len() != 0 {
            return false;
        }
        self.call_layout(t);
        return true;
    }

    fn edge_moves(self: &mut Self, e: u32) {
        gc::edge_moves(self, e);
    }

    fn goto(self: &mut Self, k: u32, force: bool) {
        self.cr.join_note(k);
        let q = self.cr.pos as usize + 1;
        if !force && q < self.cr.lv.order.len() && self.cr.lv.order[q] == k && !self.cr.crosses(k) {
            return;
        }
        let at = self.c.jmp32();
        self.cr.fix.push(at as u64 << 32 | k as u64);
        self.last_goto = self.c.len();
    }

    fn free_temp_reg(self: &mut Self, vreg: bool, forbid: u64) u8 {
        let set = ast::pick(vreg, self.valloc, self.xalloc);
        let open = set & ~(self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy | self.resv | forbid) & 0xFFFFFFFFu64;
        let high = open & ~(0xFFu64 << V0 as u64);
        if vreg && !self.win && high != 0 {
            return high.trailing_zeros() as u8;
        }
        if open != 0 {
            return self.taken(open.trailing_zeros() as u8);
        }
        return NOREG;
    }
}

extend Gen as gc::NativeGen {
    fn alloc(self: &mut Self, vreg: bool) u8 {
        let set = ast::pick(vreg, self.valloc, self.xalloc);
        let open = set & ~(self.cr.lock | self.cr.tmps | self.cr.fixed_busy | self.resv) & 0xFFFFFFFFu64;
        let av = self.cr.lv.avoid;
        let high = open & ~self.cr.held & ~(0xFFu64 << V0 as u64);
        if vreg && !self.win && (high & ~av) != 0 {
            return (high & ~av).trailing_zeros() as u8;
        }
        if vreg && !self.win && high != 0 {
            return high.trailing_zeros() as u8;
        }
        if (open & ~self.cr.held & ~av) != 0 {
            return self.taken((open & ~self.cr.held & ~av).trailing_zeros() as u8);
        }
        if (open & ~self.cr.held) != 0 {
            return self.taken((open & ~self.cr.held).trailing_zeros() as u8);
        }
        let blk = self.cr.lv.order[self.cr.pos as usize] as usize;
        if !vreg && self.cr.lv.inner[blk] != NONE && !self.cr.lv.rare[blk] {
            for r in 0..16u32 {
                if self.fixed_free(r as u8) && (self.cr.held & bit(r as u8)) == 0 {
                    self.saves(bit(r as u8));
                    return r as u8;
                }
            }
        }
        if !vreg && (!self.cr.shrink || self.cr.framing || self.cr.lv.after[blk]) {
            for r in 0..16u32 {
                if (self.cr.csr & bit(r as u8)) != 0 && self.fixed_free(r as u8) && (self.cr.held & bit(r as u8)) == 0 {
                    return r as u8;
                }
            }
        }
        let busy = open & self.cr.held;
        if busy != 0 {
            let r = self.cr.cheapest(busy);
            place::evict(self, r);
            return self.taken(r);
        }
        for r in 0..16u32 {
            if !vreg && self.fixed_free(r as u8) {
                place::evict(self, r as u8);
                self.saves(bit(r as u8));
                return r as u8;
            }
        }
        assert(false, "x64gen: every register is locked");
        return 0;
    }

    fn seg_take(self: &mut Self, x: u32) u8 {
        return place::seg_take(self, x, self.entering, self.over_x, true);
    }

    fn def(self: &mut Self, v: Value) u8 {
        let x = self.cr.vx(v);
        let va = self.cr.va[x as usize];
        if va.home == H_FIXED {
            self.cr.lock |= bit(va.reg);
            self.cr.va.index_mut(x as usize).clean = false;
            return va.reg;
        }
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
        if !vr && self.cr.callee_next(v, true) && ((self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy) & bit(
            x::RAX,
        )) == 0 {
            self.cr.bind(x, x::RAX);
            return x::RAX;
        }
        let mut n = self.next_reg(v);
        if n != NOREG && !self.up_ok(x, n) {
            n = NOREG;
        }
        return gc::def_finish(self, x, vr, n);
    }

    fn reg(self: &mut Self, v: Value) u8 {
        return gc::reg(self, v, false, false, "x64gen: a value with no register and no home");
    }

    fn call_layout(self: &mut Self, t: Inst) {
        let b = self.cr.b();
        if t.op == O_CALL && self.cr.intrinsic(t.a).len() != 0 {
            let gp: [u8; 8] = [x::RDI, x::RSI, x::RDX, x::RCX, x::R8, x::R9, x::R10, x::R11];
            let ret: [u8; 2] = [x::RAX, x::RDX];
            ab::intrinsic_layout(b, t.b, self.cr.ptr, gp[0..8], ret[0..2], &mut self.cr.lay);
            self.cr.lay.wide = self.cpu.vector.max(16);
            return;
        }
        let q = self.lay_index(t);
        self.cr.lay.copy_from(&self.cr.lays[q]);
    }

    fn lay_index(self: &mut Self, t: Inst) usize {
        let b = self.cr.b();
        let sc = t.op == O_CALL && self.sc_conv(b.syms[t.a as usize]);
        let sc_wide = t.op == O_CALL && place::sc_wide_ret(self.cr.p(), b.syms[t.a as usize], b.pool[t.b as usize + 1]);
        let key = (4 * t.b + sc as u32 + 2 * sc_wide as u32) as usize;
        if self.cr.lay_at[key] != NONE {
            return self.cr.lay_at[key] as usize;
        }
        let q = self.cr.nlay;
        self.cr.nlay += 1;
        self.cr.lay_at[key] = q as u32;
        if q == self.cr.lays.len() {
            self.cr.lays.push(ab::CallLayout::new());
        }
        classify(self.win, sc, sc_wide, b, t.b, self.cr.ptr, self.cr.vregs, self.cr.lays.index_mut(q));
        return q;
    }

    fn frame_moves(self: &Self) bool {
        return place::frame_moves(&self.cr.mv, self.xfix | ast::pick(self.win, VSAVE_WIN, 0u64));
    }

    fn entry_code(self: &mut Self, e: u32) u32 {
        return gc::entry_code(self, e, 15);
    }

    fn ends_jump(self: &Self, q: u32) bool {
        let n = self.c.len();
        let nj = self.c.jumps.len();
        return q != 0 && self.cr.blk_at[self.cr.lv.order[q as usize - 1] as usize] != n && nj != 0 && self.c.jumps[nj - 1] + 4 == n && self.c.b[(n - 5) as usize] == 0xE9;
    }

    fn begin_inst(self: &mut Self, i: u32) {
        self.cr.cur = i;
        self.cr.pend = self.cr.cond;
        self.cr.cond = Cond { inst: NONE, cc: 0 };
        self.keep_flags = self.cr.pend.inst != NONE || self.cr.lv.carry[i as usize] == lv::CARRY_GAP;
        let t = self.cr.b().insts[i as usize];
        place::begin_uses(&mut self.cr, i);
        let any = t.op == O_ICMP && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_VOP;
        let reg_form = any || t.op == O_STORE || t.op == O_SPLAT || t.op == O_VOP || t.op == O_CALL || t.op == O_CALLIND || is_vec(
            t.ty,
        ) && (t.op >= O_ADD && t.op <= O_NOT || t.op >= O_FADD && t.op <= O_FNEG || t.op == O_FSQRT || t.op == O_MULHS || t.op == O_MULHU || t.op == O_VCMP || t.op == O_VSEL || t.op == O_VUNZIP || t.op == O_VZIPLO || t.op == O_VZIPHI || t.op == O_VSUMW || t.op == O_VDOT || t.op == O_VMULW) || t.op == O_VEXTRACT || t.op == O_VINSERT || self.conv_reg(
            t,
        ) || t.op == O_BITCAST && self.in_reg(self.cr.vt(t.a)) && (self.in_reg(t.ty) || in_vreg(self.cr.vt(t.a)) && is_int(
            t.ty,
        ) && type_bytes(t.ty, 8) == 8) || lv::lane0_op(self.cr.b(), &self.cr.lv.pfold, t);
        if !reg_form && !is_terminator(t.op) {
            let a = self.cr.lv.ua[i as usize];
            let end = a + self.cr.lv.un[i as usize];
            for k in a..end {
                self.sync(self.cr.lv.uv[k as usize]);
            }
        }
    }

    fn end_inst(self: &mut Self) {
        let w = self.cr.va[self.cr.cur as usize];
        if self.cr.lv.wide_at(self.cr.cur) && w.reg != NOREG && !w.clean {
            let bytes = type_bytes(self.cr.b().insts[self.cr.cur as usize].ty, self.cr.ptr);
            if bytes < 8 {
                self.c.ext(bytes, 4, false, w.reg, w.reg);
            }
            self.cr.va.index_mut(self.cr.cur as usize).clean = true;
        }
        gc::end_inst_pre(self);
        let used = ((self.cr.lock | self.cr.tmps) & ~self.cr.fixed_busy & (self.xalloc | self.xfix)).count_ones() as u32;
        assert(used <= self.need(self.cr.cur), "x64gen: an instruction takes more registers than `need`");
        let vused = ((self.cr.lock | self.cr.tmps) & ~self.cr.fixed_busy & self.valloc).count_ones() as u32;
        assert(vused <= self.vneed(self.cr.cur), "x64gen: an instruction takes more xmm registers than `vneed`");
        self.keep_flags = false;
        if (self.c.len() == self.cr.ist || self.cr.zero_emit(self.cr.cur)) && self.cr.cond.inst == NONE && self.cr.pend.inst != NONE && !is_terminator(
            self.cr.b().insts[self.cr.cur as usize].op,
        ) {
            self.cr.cond = self.cr.pend;
        }
        self.cr.release_dying();
    }

    fn inst(self: &mut Self, i: u32) bool {
        let pre = gc::inst_pre(self, i, "x64gen: a terminator the verifier rejects");
        if pre != 2 {
            return pre == 1;
        }
        let t = self.cr.b().insts[i as usize];
        let op = t.op;
        let cy = self.cr.lv.carry[i as usize];
        if cy == lv::CARRY_ADC || cy == lv::CARRY_ADCS {
            self.adc(i, t);
            return true;
        }
        if cy == lv::CARRY_JOIN {
            self.carry_set(i);
            return true;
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
        if (op == O_FADD || op == O_FSUB) && is_vec(t.ty) && self.cr.lv.pfold[i as usize] {
            return true;
        }
        if op == O_WCONST && self.in_reg(t.ty) {
            self.wconst_reg(i, t);
            return true;
        }
        if op == O_WCONST {
            let off = self.cr.mdef(i) as i32;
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
        if op == O_SYMADDR && (!self.cr.tls_sym(t.a) || self.win || self.tls_local(t.a)) {
            let rd = self.def(i);
            self.sym_addr(rd, t.a, t.b as i32);
            return true;
        }
        if op == O_SYMADDR {
            gc::spill_for_call(self);
            self.sym_addr(x::RAX, t.a, t.b as i32);
            self.result_in(i, x::RAX);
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
        if op >= O_ADD && op <= O_NOT {
            let done = self.int_op(i, t);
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
            let bits = type_bits(t.ty, self.cr.ptr);
            let sz = wsz(bits.max(32));
            if self.cr.lv.pfold[i as usize] {
                return true;
            }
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
        if op == O_FCMP {
            if !self.cr.lv.pfold[i as usize] {
                assert(!is_vec(self.cr.vt(t.a)), "x64gen: a vector comparison the verifier rejects");
                self.fcmp(i, t);
            }
            return true;
        }
        if op == O_MULHU || op == O_MULHS {
            if is_vec(t.ty) {
                return self.vec_arith(i, t);
            }
            if i == self.mul_twin {
                return true;
            }
            let bits = type_bits(t.ty, self.cr.ptr);
            let sgn = op == O_MULHS;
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
            let ra = self.reg(va);
            let kc = self.cr.const_of(vb, &mut kv);
            let k = ast::pick(sgn, sign_extend(kv, bits) as u64, kv & (1u64 << bits as u64) - 1);
            let imm = kc && k as i64 >= -2147483648 && k as i64 <= 2147483647;
            let mut s: u8 = 0;
            if kc && !imm {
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
            let (ra, rb, rc) = (self.reg(t.a), self.reg(t.b), self.reg(t.c));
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
            if (t.b & (VPARAM | VFLAG)) == 0 && self.cr.b().insts[t.b as usize].op == O_FCONST && self.cr.va[t.b as usize].reg == NOREG {
                let c = self.cr.b().insts[t.b as usize];
                let bits = c.b as u64 << 32 | c.a as u64;
                if bits != 0 {
                    let rd = self.def_from(i, t.a, ra);
                    let k = self.cr.const_sym("__sc_tab.", [bits]);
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
        if op >= O_ALOAD && op <= O_FENCE {
            return self.atomic(i, t);
        }
        return switch op {
            ir::O_SPLAT => {
                self.splat(i, t);
                true
            },
            ir::O_VCMP => {
                self.vcmp(i, t);
                true
            },
            ir::O_VUNZIP => {
                self.vunzip(i, t);
                true
            },
            ir::O_VZIPLO | ir::O_VZIPHI => {
                self.vzip(i, t);
                true
            },
            ir::O_VEXTRACT | ir::O_VINSERT => {
                self.vlane(i, t);
                true
            },
            ir::O_HTOF | ir::O_FTOH => {
                self.half_conv(i, t);
                true
            },
            ir::O_VSUMW => {
                self.vsumw(i, t);
                true
            },
            ir::O_VDOT => {
                self.vdot(i, t);
                true
            },
            ir::O_VMULW => {
                self.vmulw(i, t);
                true
            },
            ir::O_VASTART => {
                self.va_start(t);
                true
            },
            ir::O_ICMP => self.icmp(i, t),
            ir::O_PTRADD => self.ptradd(i, t),
            ir::O_LOAD => self.load(i, t),
            ir::O_STORE => self.store(t),
            ir::O_MEMCPY | ir::O_MEMSET => self.mem_block(i, t),
            ir::O_SELECT => self.select_op(i, t),
            ir::O_CALL | ir::O_CALLIND => self.call(i, t),
            ir::O_VOP => self.vop(i, t),
            ir::O_VAARG => self.va_arg(i, t),
            ir::O_SYS => self.sys(i, t),
            ir::O_ASM => self.asm_inst(i, t),
            _ => false,
        };
    }

    fn tmp(self: &mut Self, vreg: bool) u8 {
        let r = self.alloc(vreg);
        self.cr.tmps |= bit(r);
        return r;
    }

    fn need(self: &mut Self, i: u32) u32 {
        return self.xneed[i as usize];
    }

    fn remat_inst(self: &Self, v: Value) bool {
        if lv::remat_inst(self.cr.p(), self.cr.b(), v) {
            return true;
        }
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return false;
        }
        let t = self.cr.b().insts[v as usize];
        return t.op == O_SYMADDR && self.cr.tls_sym(t.a) && (self.win && v as usize < self.cr.lv.count.len() && self.cr.lv.count[v as usize] <= 1 || !self.win && self.tls_local(
            t.a,
        ));
    }

    fn keeps_saved(self: &mut Self, i: u32) bool {
        let t = self.cr.b().insts[i as usize];
        let clob = self.call_clob(t);
        let wide = ast::pick(self.vclob(t), self.vsave(), 0u64) & clob;
        let m = self.cr.held & self.cr.fixed_busy & ~self.xfix & (~self.vsave() | wide) & clob;
        return gc::keeps_saved(&mut self.cr, i, m, wide, 16);
    }

    fn save_scratch(self: &mut Self, i: u32) usize {
        let all = self.cr.rarec[i as usize];
        if !all && (self.cr.cpre[i as usize + 1] == self.cr.cpre[i as usize] || self.cr.lv.seg_past.len() == 0) {
            return 0;
        }
        let t = self.cr.b().insts[i as usize];
        let clob = self.call_clob(t);
        let wide = ast::pick(all && self.vclob(t), self.vsave(), 0u64) & clob;
        let m = self.cr.held & self.cr.fixed_busy & ~self.xfix & (~self.vsave() | wide) & clob;
        let _ = gc::save_scratch_collect(self, i, m, wide, all);
        for k in 0..self.cr.csave.len() {
            let r = self.cr.csave[k];
            let n = self.scratch_bytes(r, self.cr.csown[k]);
            let off = self.cr.slot_alloc(n, 16);
            self.scratch_reg(r, off, n, true);
            self.csoff.push(off);
        }
        return self.cr.csave.len() + self.cr.crel_r.len();
    }

    fn restore_scratch(self: &mut Self, n: usize) {
        if n == 0 {
            return;
        }
        let ns = self.cr.csave.len();
        for k in 0..ns {
            let r = self.cr.csave[k];
            let x = self.cr.csown[k];
            let off = self.csoff[k];
            let w = self.scratch_bytes(r, x);
            if self.cr.owner[r as usize] == x && self.cr.va[self.cr.cur as usize].reg != r {
                self.scratch_reg(r, off, w, false);
            }
            self.cr.free_slots.push(w as u64 << 32 | (off as u32) as u64);
        }
        self.cr.csave.truncate(0);
        self.cr.csown.truncate(0);
        self.csoff.truncate(0);
        gc::restore_reloaded(self);
    }

    fn cold_text(self: &Self) str<'static> {
        return ast::pick(self.win, ".text$u", ".text.unlikely");
    }

    fn switch_term(self: &mut Self, t: Inst) {
        let b = self.cr.b();
        let ty = self.cr.vt(t.a);
        let bits = type_bits(ty, self.cr.ptr);
        let sz = bits / 8;
        let r = self.reg(t.a);
        place::spill_live_out(self);
        if self.lookup(t, r, sz) || self.jump_table(t, r, sz) {
            return;
        }
        let n = t.aux as u32;
        let mut stubs = Vector::<u64>::new();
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
        if last != NONE && stubs.len() == 0 && self.cr.next_is(b.edge_target(last)) && b.edge_nargs(last) == 0 && !self.cr.moves_needed(
            d,
        ) {
            let _ = self.cr.fix.pop();
            let _ = self.c.jumps.pop();
            let nc = self.c.len();
            self.cut(nc as usize - 6);
            self.cbranch(x::CC_NE, b.edge_target(d));
            return;
        }
        gc::switch_stubs(self, d, &stubs);
    }

    fn forget_caller_saved(self: &mut Self) {
        self.cr.forget_regs(self.cr.held & ~self.xfix & self.cr.clob);
    }

    fn spill_around_call(self: &mut Self, keep: &Vector<u32>, back: bool) {
        let m = self.cr.held & ~self.xfix & self.cr.clob;
        place::spill_around_call(self, m, keep, back);
    }

    fn relay_result(self: &mut Self, i: u32) {
        if self.relay_halves(i) {
            return;
        }
        gc::relay_result(self, i, true);
    }

    fn entry_flush(self: &mut Self, k: u32) {
        let ne = self.cr.efix.len();
        if ne != 0 && (self.cr.efix[ne - 1] >> 32) as u32 + 4 == self.ec.len() && self.cr.efix[ne - 1] as u32 == k {
            let _ = self.cr.efix.pop();
            let _ = self.ec.jumps.pop();
            let n = self.ec.len();
            self.ec.b.truncate(n as usize - 5);
        }
        let base = self.c.append(&self.ec);
        self.cr.entry_flush_meta(base);
    }

    fn gp_arg_x(self: &Self, k: u32) u8 {
        return self.arg(k);
    }

    fn elide_jump_x(self: &mut Self, q: u32, k: u32) {
        let n = self.c.len();
        let nf = self.cr.fix.len();
        let nj = self.c.jumps.len();
        if n < 5 || nf == 0 || nj == 0 || self.cr.stubbing || self.last_goto != n || self.c.landed == n {
            return;
        }
        if self.cr.shrink && q != 0 && self.cr.lv.after[k as usize] != self.cr.lv.after[self.cr.lv.order[q as usize - 1] as usize] {
            return;
        }
        if self.c.b[n as usize - 5] != 0xE9 || self.c.jumps[nj - 1] != n - 4 || self.cr.fix[nf - 1] != ((n - 4) as u64 << 32 | k as u64) {
            return;
        }
        let _ = self.c.jumps.pop();
        let _ = self.cr.fix.pop();
        self.last_goto = NONE;
        self.cut(n as usize - 5);
        if self.held_end != NONE && self.held_end > n - 5 {
            self.held_end = NONE;
        }
        self.cr.shift_tail(q, n, n - 5);
    }

    fn block_enter_x(self: &mut Self, _k: u32) {
        self.chain_x = NONE;
        if self.c.rec_ops {
            self.c.rec_flush(self.c.len());
        }
    }

    fn skip_inst_x(self: &mut Self, i: u32) bool {
        if self.fused != NONE {
            if i == self.fused {
                self.fused = NONE;
            }
            return true;
        }
        return false;
    }

    fn mov_imm_32_x(self: &mut Self, r: u8, v: u64) {
        self.mov_imm(r, v, 4);
    }

    fn ext_reg_x(self: &mut Self, signed: bool, bits: u32, dst: u8, src: u8) {
        self.c.ext(bits / 8, 4, signed, dst, src);
    }

    fn part_mem_x(self: &mut Self, load: bool, pa: ab::Part, base: u8, off: i64) {
        if pa.v {
            let m = x::at(base, off as i32);
            if pa.size == 32 {
                self.c.ymov(load, pa.reg, m);
            } else if pa.size == 64 {
                self.c.zmov(load, pa.reg, m);
            } else {
                let sz = ast::pick(pa.size <= 4, 4u32, ast::pick(pa.size <= 8, 8u32, 16u32));
                if load {
                    self.c.vload(sz, pa.reg, m);
                } else {
                    self.c.vstore(sz, pa.reg, m);
                }
            }
        } else if load {
            self.load_bytes(pa.reg, base, off, pa.size);
        } else {
            self.store_bytes(pa.reg, base, off, pa.size);
        }
    }

    fn copy_mem_x(self: &mut Self, db: u8, doff: i64, sb: u8, soff: i64, sz: u32) {
        self.copy_mem(db, doff, sb, soff, sz);
    }

    fn addr_x(self: &mut Self, v: Value, off: i32) (u8, i64) {
        return self.addr(v, off);
    }

    fn load_at_x(self: &mut Self, ty: u8, dst: u8, base: u8, off: i64) {
        self.ld(ty, dst, x::at(base, off as i32));
    }

    fn store_at_x(self: &mut Self, ty: u8, src: u8, base: u8, off: i64) {
        self.st(ty, src, x::at(base, off as i32));
    }

    fn save_slot_x(self: &mut Self, r: u8, off: i64, store: bool) {
        self.save_reg(r, off, store);
    }

    fn lea_sp_x(self: &mut Self, dst: u8, off: i64) {
        self.c.lea(dst, x::at(x::RSP, off as i32));
    }

    fn land_stub_x(self: &mut Self, pos: u32) {
        self.c.land(pos, self.c.len());
    }

    fn call_sym_x(self: &mut Self, name: str) {
        self.call_sym(name);
    }

    fn ret_span_hi_x(self: &mut Self, q: u32, v: Value) {
        let rl = self.cr.self_lay.ret;
        let p1 = self.cr.self_lay.parts[(rl.p0 + q + 1) as usize];
        let rv = self.vec_use(v, self.vs0);
        let pr = p1.reg + V0;
        let free = ((self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy | move_regs(&self.cr.mv)) & bit(pr)) == 0;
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
            self.cr.push_mv_reg(lc_reg(th), pr, true, 8);
        }
    }

    fn kept_low_x(self: &Self, _r: u8, _x: u32) bool {
        return false;
    }

    fn block_aux_x(self: &Self, i: u32) bool {
        return self.vpre[i as usize + 1] != self.vpre[i as usize];
    }

    fn swap_ecode_x(self: &mut Self, enter: bool) u32 {
        if enter {
            let p = self.ec.len();
            self.ec_kf = self.keep_flags;
            self.keep_flags = false;
            let code = replace(&mut self.c, replace(&mut self.ec, x::Code::new()));
            self.ec = code;
            return p;
        }
        let ec = replace(&mut self.c, replace(&mut self.ec, x::Code::new()));
        self.ec = ec;
        self.keep_flags = self.ec_kf;
        return 0;
    }

    fn span_join_x(self: &mut Self, r0: u8, r1: u8) {
        self.c.sse_rr(0x66, 0x0F6C, r0, r1);
    }

    fn pin_part_x(self: &mut Self, p: u32, r: u8) {
        self.pin_reg[p as usize] = r;
    }

    fn pass_blocked_x(self: &Self, start: u32, i: u32) bool {
        let b = self.cr.b();
        for q in start..i {
            if self.tls_call(b.insts[q as usize]) {
                return true;
            }
        }
        return false;
    }

    fn invert_btest_x(self: &Self, t: gc::BTest) gc::BTest {
        return gc::BTest { kind: 0, cc: x::invert(t.cc), reg: 0 };
    }

    fn cbranch_x(self: &mut Self, t: gc::BTest, k: u32) {
        self.cbranch(t.cc, k);
    }

    fn branch_over_x(self: &mut Self, t: gc::BTest, k: u32, e: u32) {
        self.branch_over(t.cc, k, e);
    }

    fn branch_both_x(self: &mut Self, t: gc::BTest, tt: u32, tf: u32, et: u32, ef: u32) {
        self.adjoin();
        let at = self.c.jcc32(t.cc);
        self.keep_flags = false;
        self.edge_moves(ef);
        if self.c.len() == at + 4 {
            let _ = self.c.jumps.pop();
            self.cut(at as usize - 2);
            self.cbranch(x::invert(t.cc), tf);
        } else {
            self.goto(tf, true);
            self.c.land(at, self.c.len());
        }
        self.edge_moves(et);
        self.goto(tt, false);
    }

    fn keeps_test_x(self: &Self, _t: gc::BTest, e: u32) bool {
        return !self.cr.seg_enters(e);
    }

    fn early_moves_x(self: &Self, _t: gc::BTest, e: u32, o: u32) bool {
        return self.early_moves(e, o);
    }

    fn early_ok_x(self: &Self, _t: gc::BTest, e: u32, o: u32) bool {
        return self.early_ok(e, o);
    }

    fn moves_before_x(self: &mut Self, _t: gc::BTest, e: u32) {
        self.flag_moves(e);
    }

    fn note_zero_x(self: &mut Self, _t: gc::BTest, _tt: u32, _tf: u32, _mt: bool, _mf: bool) {}

    fn branch_cond_x(self: &mut Self, t: Inst) gc::BTest {
        return gc::BTest { kind: 0, cc: self.cond_test(self.cr.vx(t.a), t.a), reg: 0 };
    }

    fn branch_conj_x(self: &mut Self, t: Inst) bool {
        let b = self.cr.b();
        if (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && (b.insts[t.a as usize].op == O_AND || b.insts[t.a as usize].op == O_OR) {
            self.branch_conj(t);
            return true;
        }
        return false;
    }

    fn ret_vreg_x(self: &mut Self, t: Inst, pa: ab::Part) {
        let ra = self.cr.va[self.cr.vx(t.a) as usize].reg;
        if ra == NOREG {
            self.materialize(t.a, V0 + pa.reg);
        } else if ra != V0 + pa.reg {
            self.c.vmov(pa.reg, ra - V0);
        }
    }

    fn ret_scalar_x(self: &mut Self, t: Inst, _rt: u32, r: u8) {
        self.materialize(t.a, r);
    }

    fn ret_sret_x(self: &mut Self, t: Inst, rt: u32) {
        let b = self.cr.b();
        if self.cr.self_lay.ret.kind != ab::L_SRET {
            return;
        }
        if (rt & AGG) != 0 {
            let np = b.pool[b.sig as usize];
            self.materialize(VPARAM | b.blocks[0].param_start + np, x::RAX);
        } else if self.in_reg(self.cr.vt(t.a)) && (self.cr.va[self.cr.vx(t.a) as usize].reg != NOREG || self.cr.va[self.cr.vx(
            t.a,
        ) as usize].home == H_REMAT) {
            self.sret_rax();
            let ra = self.vec_use(t.a, self.vs0);
            self.c.vstore(type_bytes(self.cr.vt(t.a), self.cr.ptr), ra - V0, x::at(x::RAX, 0));
        } else {
            self.sret_rax();
            if t.a != self.cr.ret_load {
                let (base, off) = self.mloc(t.a);
                self.copy_mem(x::RAX, 0, base, off, type_bytes(self.cr.vt(t.a), self.cr.ptr));
            }
        }
    }

    fn emit_epi_jump_x(self: &mut Self) {
        let at = self.c.jmp32();
        self.cr.epi.push(at);
    }

    fn panic_x(self: &mut Self, t: Inst, m: str) {
        if t.b == VNONE {
            self.panic_text(m);
        } else {
            let r = self.reg(t.b);
            self.c.bsx(false, 8, self.arg(0), r);
            self.lane_panic_call(m);
        }
        self.stop = self.c.len();
    }

    fn trap_x(self: &mut Self) {
        self.c.ud2();
        self.stop = self.c.len();
    }

    fn tick_emit_x(self: &mut Self, th: u32, both: bool, i: u32) {
        self.upper_clear();
        let at = self.c.call32();
        self.c.set_last_call(0, bit(S0) | bit(S1) | ast::pick(self.avx || self.z512, 0xFFFFFFFF0000u64, 0u64));
        self.called = true;
        self.cr.rels.push(CRel { at: at, kind: x::R_PLT32, sym: th, addend: -4 });
        if both {
            self.fused = i + 1;
        }
    }

    fn tick_move_x(self: &mut Self, rd: u8, first: bool) {
        self.c.mov_rr(4, rd, ast::pick(first, S0, S1));
    }

    fn tick_test_x(self: &mut Self, cmp_inst: u32, eq: bool) {
        self.c.test_rr(4, S1, S1);
        self.cr.cond = Cond { inst: cmp_inst, cc: ast::pick(eq, x::CC_E, x::CC_NE) };
        self.fused = cmp_inst;
    }

    fn shrink_inst_x(self: &Self, i: u32, t: Inst) bool {
        return (self.calls(t) || t.op == O_PANIC) && !self.cr.mem_tail_shape(i, t);
    }

    fn asm_emit_x(self: &mut Self, text: str) bool {
        return self.asm_text(text);
    }

    fn emit_naked_obj_x(self: &mut Self, sec: u8, k2: u32, fl: u8) {
        let o = self.cr.obj();
        let at = o.define(k2, sec, 4, self.c.len(), fl);
        o.put(sec, self.c.b[0..self.c.b.len()]);
        for q in 0..self.cr.rels.len() {
            let rl = self.cr.rels[q];
            o.reloc(sec, rl.kind, at as u32 + rl.at, rl.sym, rl.addend);
        }
    }

    fn sib_extra_ok_x(self: &Self, _i: u32, t: Inst, k: u32, v: Value, mine: bool) bool {
        let b = self.cr.b();
        let e0 = b.blocks[0].param_start;
        let passed = self.cr.va[self.cr.vx(v) as usize].home == H_PASSED;
        let is_param = (v & VPARAM) != 0 && (v & ~VPARAM) >= e0 && (v & ~VPARAM) - e0 < b.pool[b.sig as usize];
        let theirs = is_param && !mine;
        if self.cr.lay.locs[k as usize].kind == ab::L_REF_REG && self.by_address(t, k) && theirs {
            return true;
        }
        return !((b.pool[(t.b + 3 + k) as usize] & AGG) != 0 && !passed || self.cr.lay.locs[k as usize].kind != ab::L_REG);
    }

    fn sib_post_x(self: &Self, t: Inst) bool {
        let b = self.cr.b();
        let p = self.cr.p();
        if t.op == O_CALL && (self.cr.intrinsic(t.a).len() != 0 || p.no_plt && !self.win && p.syms[b.syms[t.a as usize] as usize].ext) {
            return false;
        }
        return !(self.ymm && ymm_parts(&self.cr.lay));
    }

    fn chain_step_clob_x(self: &Self, t: Inst, tpl: str, names: &mut u64) bool {
        if self.calls(t) {
            return false;
        }
        if tpl.len() != 0 {
            *names |= self.intrin_clob(t, tpl);
        }
        return true;
    }

    fn chain_reg_ok_x(self: &Self, i: u32, r: u8, names: u64) bool {
        return r >= V0 && (names & bit(r)) == 0 && self.up_ok(i, r);
    }

    fn call_vren_step_x(self: &mut Self, i: u32, x: u32, vr: u8) (bool, u32) {
        let ok = self.cr.owner[vr as usize] == x && self.step_chain(i, x, vr);
        return (ok, ast::pick(ok, 1u32, NONE));
    }

    fn call_vren_pick_x(self: &mut Self, i: u32, free: u64, taken: u64, _src: (u32, u32)) (u8, u32, bool) {
        if free == 0 {
            return (NOREG, NONE, false);
        }
        let x = self.cr.vx(i);
        let mut f = NOREG;
        let mut ch = false;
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
                ch = true;
            }
        }
        if f == NOREG {
            let high = ast::pick(self.win, 0u64, free & ~(0xFFu64 << V0 as u64));
            f = self.taken(ast::pick(high != 0, high, free).trailing_zeros() as u8);
        }
        return (f, NONE, ch);
    }

    fn call_by_ref_x(self: &Self, t: Inst, k: u32) bool {
        return self.by_address(t, k);
    }

    fn call_arrived_x(self: &Self, x: u32, r: u8) bool {
        return self.left_in(x, r);
    }

    fn call_pin_reg_x(self: &Self, p: u32) u8 {
        return self.pin_reg[p as usize];
    }

    fn call_post_special_x(self: &mut Self, t: Inst, k: u32, v: Value, loc: ab::ALoc) bool {
        let pt = self.cr.b().pool[(t.b + 3 + k) as usize];
        if loc.kind == ab::L_REF_REG {
            if self.by_address(t, k) {
                self.materialize(v, self.cr.lay.parts[loc.p0 as usize].reg);
            } else {
                let at = self.ref_copy(v, pt);
                self.c.lea(self.cr.lay.parts[loc.p0 as usize].reg, x::at(x::RSP, at));
            }
            return true;
        }
        if loc.kind == ab::L_REG && (pt & AGG) == 0 && loc.n == 2 && !self.cr.lay.parts[loc.p0 as usize + 1].v && self.cr.lay.parts[loc.p0 as usize].v {
            let pv = self.cr.lay.parts[loc.p0 as usize];
            if !self.cr.cmoved[k as usize] {
                self.materialize(v, V0 + pv.reg);
            }
            self.c.movd_from_x(8, self.cr.lay.parts[loc.p0 as usize + 1].reg, pv.reg);
            return true;
        }
        return false;
    }

    fn call_result_step_x(self: &mut Self, i: u32, rres: u8, stepped: u32, _chained: bool) {
        if stepped != NONE {
            self.chain_x = i;
            self.chain_r = rres;
        }
        self.cr.lock |= bit(rres);
        self.cr.set_owner(rres, i);
        let w = self.cr.va.index_mut(i as usize);
        w.reg = rres;
        w.dirty = stepped != NONE;
        w.clean = false;
    }

    fn entry_param_step_x(self: &mut Self, _k: u32) {}

    fn entry_ref_vec_x(self: &mut Self, x: u32, t: u8, r: u8) bool {
        if !self.in_reg(t) {
            return false;
        }
        if self.cr.lv.uses[x as usize] != 0 {
            let mut f = self.seg_take(x);
            if f == NOREG {
                f = self.alloc(true);
                self.cr.set_owner(f, x);
                let va = self.cr.va.index_mut(x as usize);
                va.reg = f;
                va.dirty = true;
            }
            self.cr.lock |= bit(f);
            self.c.vload(type_bytes(t, self.cr.ptr), f - V0, x::at(r, 0));
        }
        return true;
    }

    fn entry_reg_x(self: &mut Self, x: u32, r: u8) {
        gc::entry_reg(self, x, r, false, 0);
    }

    fn plan_param_quiet_x(self: &Self, _x: u32, _k: u32, _m: u64) (u64, u64) {
        return (0, 0);
    }

    fn plan_part_quiet_x(self: &mut Self, _i: u32, _r: u8) {}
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
        self.last_ipra = ~0u64;
        let p = self.cr.p();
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
                let os = self.cr.osym_of(d as u32);
                self.disp_os.push(d >> 32 << 32 | os as u64);
            }
            let ly = p.syms[self.cr.b().syms[self.disp_lv as usize] as usize];
            let lo = self.cr.osym_of(self.disp_lv);
            return ok && self.dispatcher(s, local, lo, !ly.ext && !(p.pic && ly.linkage == SL_GLOBAL));
        }
        let mut lv = replace(&mut self.copies, Vector::<u32>::new());
        if b.naked || b.sig == NONE || !place::preserve_most(p, s, b.pool[b.sig as usize + 1]) {
            place::copy_levels(p, b, copy_differs, &mut lv);
        }
        if lv.len() == 0 {
            self.copies = lv;
            return self.func_body(s, local);
        }
        let mut ok = true;
        for q in 0..lv.len() {
            self.cr.copy_k = lv[q];
            ok = ok && self.func_body(s, local);
        }
        self.cr.copy_k = 0;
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
    // RIP-relative where `direct`, else through its address slot into `rax` for `preserve_most` bodies
    // (which preserve `r11` and are never variadic) or `r11` otherwise.
    fn dispatcher(self: &mut Self, s: u32, local: bool, lo: u32, direct: bool) bool {
        self.c.clear();
        self.cr.rels.truncate(0);
        let p = self.cr.p();
        let r = ast::pick(is_pm_sym(p, s), x::RAX, S1);
        if !direct {
            if self.win {
                let rp = self.refptr(lo);
                self.c.rm(0, 0x8B, true, r, x::rip(), false);
                self.reloc_rip(x::R_PC32, rp, 0);
            } else {
                self.c.rm(0, 0x8B, true, r, x::rip(), false);
                self.reloc_rip(x::R_REX_GOTPCRELX, lo, 0);
            }
        }
        for q in 0..self.disp_os.len() {
            // cmp byte ptr [rip + level] or [r], k; jae rel32
            let d = self.disp_os[q];
            if direct {
                self.c.byte(0x80);
                self.c.byte(0x3D);
                let at = self.c.len();
                self.c.d32(0);
                self.cr.rels.push(CRel { at: at, kind: x::R_PC32, sym: lo, addend: -5 });
            } else {
                if r >= 8 {
                    self.c.byte(0x41);
                }
                self.c.byte(0x80);
                self.c.byte(0x38 | r & 7);
            }
            self.c.byte((d >> 32) as u8);
            self.c.byte(0x0F);
            self.c.byte(0x83);
            let at = self.c.len();
            self.c.d32(0);
            self.cr.rels.push(CRel { at: at, kind: x::R_PLT32, sym: d as u32, addend: -4 });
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
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            o.reloc(sec, r.kind, at as u32 + r.at, r.sym, r.addend);
        }
        if !self.win {
            // A leaf's rule: the CFA rsp + 8.
            o.frames.push(ob::OFrame { sym: k2, size: size, cfi_at: o.cfi.len() as u32, cfi_len: 0 });
        }
        return true;
    }

    fn func_body(self: &mut Self, s: u32, local: bool) bool {
        self.self_sym = s;
        self.has_ind_call = false;
        self.noret_rels.truncate(0);
        self.const_rels.truncate(0);
        self.const_argm.truncate(0);
        self.cr.local = local;
        self.sc_self = self.sc_conv(s);
        let p = self.cr.p();
        let ps = p.syms[s as usize];
        self.cr.bp = if self.base {
            &self.disp_body
        } else {
            &p.bodies[ps.def as usize]
        };
        let b = self.cr.b();
        self.cpu = p.cpu_of(b);
        if self.cr.copy_k != 0 {
            self.cpu = self.cpu.with_flags(p.copy_flags[self.cr.copy_k as usize - 1]);
        }
        self.avx = self.cpu.vector >= 32;
        // A body compiled for AVX takes the VEX form of every SSE operation.
        self.c.vex = self.avx;
        self.ec.vex = self.avx;
        self.pro.vex = self.avx;
        self.z512 = self.cpu.vector == 64;
        self.cr.lv.fold_max = 8;
        self.pm = !b.naked && b.sig != NONE && place::preserve_most(p, s, b.pool[b.sig as usize + 1]);
        self.cold_fn = place::cold_abi(ps, p.spell(ps.name));
        self.sc_wide_self = !b.naked && b.sig != NONE && place::sc_wide_ret(p, s, b.pool[b.sig as usize + 1]);
        // The parameters' places, which the folds read (`lv::Live::mem_params`).
        classify(self.win, self.sc_self, self.sc_wide_self, b, b.sig, self.cr.ptr, self.cr.vregs, &mut self.cr.self_lay);
        self.cr.lv.mem_params = 0;
        // Super-C's own convention returns aggregates up to 32 bytes in registers.
        self.cr.lv.ret_regs = 32;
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
        ) | ast::pick(self.z512, lv::FOLD_PRED, 0u64);
        self.cr.lv.pred_all = self.z512;
        self.cr.lv.evex_bcst = self.z512;
        self.cr.lv.pred_max = ast::pick(self.z512, 64u32, 16u32);
        // A compilation again (`again`: without shrink-wrapping, or with far branches) keeps the relays, the
        // canary and the analysis of the body but its layout.
        if self.cr.again {
            self.cr.again = false;
            if !self.shrink_preset {
                self.cr.lv.after.truncate(0);
                self.cr.lv.relayout(b);
            }
        } else {
            intrin::of_symbols(self.cr.p(), b, "x86_64", &mut self.cr.itpl);
            if self.cpu.sse41 {
                intrin::x64_sse41(self.cr.p(), b, &mut self.cr.itpl);
            }
            fill(&mut self.cr.lay_at, 4 * b.pool.len(), NONE);
            self.cr.nlay = 0;
            arg_relays(self);
            self.cr.prot = lver::protected(self.cr.p().protect, b);
            self.cr.opf = lv::op_flags(b);
            self.cr.lv.after.truncate(0);
            self.cr.lv.run(b);
        }
        self.cr.shrink = if self.shrink_preset {
            true
        } else {
            !self.pm && !self.cr.no_shrink && self.shrinkable()
        };
        self.ec.clear();
        if self.cr.shrink {
            self.cr.lv.relayout(b);
        }
        gc::func_reset_phase(self, 48);
        self.c.clear();
        self.c.rec_ops = unsafe (*self.cr.pkg).tail;
        self.zf.at = NONE;
        self.fused = NONE;
        self.cmp_at = NONE;
        self.held_end = NONE;
        self.last_goto = NONE;
        self.mv_end = NONE;
        self.jt.truncate(0);
        self.cjt.truncate(0);
        self.stop = NONE;
        self.div_pair = NONE;
        self.div_mul = NONE;
        self.mul_twin = NONE;
        self.zero_from = 0;
        self.zero_end = 0;
        self.warm_sp = false;
        self.called = false;
        self.k1_c = 0xFFFFu16;
        self.k1_a = VNONE;
        self.k1_b = VNONE;
        self.k1_blk = NONE;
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
        if b.naked {
            if b.sig != NONE && place::preserve_most(self.cr.p(), s, b.pool[b.sig as usize + 1]) {
                return self.cr.refuse("a naked function cannot be cold preserve-most");
            }
            return gc::naked(self, s);
        }
        self.frame_layout();
        // Without a frame pointer rbp holds values; a frame aligned past 16 bytes, preserve-most, or inline
        // assembly, which may name rbp, keeps it.
        let omit = !self.pm && p.omit_fp && self.cr.max_align <= 16 && (self.cr.opf & lv::OP_ASM) == 0;
        let va = (self.cr.opf & lv::OP_VASTART) != 0;
        self.fb = ast::pick(omit, x::IN, x::RBP);
        self.xfix = ast::pick(self.win, XFIX_WIN, XFIX_SYSV) | if omit {
            bit(x::RBP)
        } else {
            0
        };
        // Microsoft x64: a frame aligned past 16 bytes keeps its bottom in a callee-saved register the body
        // leaves alone (the unwind information's frame register): no value takes r15.
        if self.win && self.cr.max_align > 16 {
            self.xfix &= ~bit(15);
        }
        if self.cr.self_lay.unknown {
            return self.cr.refuse("the signature passes an aggregate whose C class is unknown");
        }
        // Sibling calls leave the frame first: none with a canary to check, variadic arguments in it, or the
        // address of a slot or of an aggregate parameter that arrives in registers that may outlive it.
        place::held_params(b, &self.cr.self_lay, &mut self.cr.pheld);
        let allow_tail = p.tail || b.tail_call;
        self.cr.tail_ok = !self.pm && allow_tail && self.cr.canary < 0 && !va && place::tail_candidate(b) && !lver::frame_escapes(
            p,
            b,
            &self.cr.pheld,
        );
        // Virtual-register x86-64 MIR + greedy RA pipeline (when optimizing, with clean fallback to `x64gen`).
        if !self.sret_keep && unsafe (*self.cr.pkg).tail && !self.no_x64mir {
            let mcfg = xmir::MirCfg {
                sym: s,
                win: self.win,
                sc_self: self.sc_self,
                sc_wide_self: self.sc_wide_self,
                pm: self.pm,
                omit_fp: omit,
                avx: self.avx,
                cpu: self.cpu,
                fb: self.fb,
                out_size: self.out_size,
                tail_ok: self.cr.tail_ok,
                verify: self.cg_verify,
            };
            let saved_spill_top = self.cr.spill_top;
            let saved_rec = self.c.rec_ops;
            self.mir.mf.clear();
            self.populate_mir_ipra();
            let mut mir_ok = false;
            let mut mir_warm_csr: u64 = 0;
            if xisel::lower(&mut self.cr, &mcfg, &mut self.mir.mf) {
                xisel::pre_ra_opt(&mut self.mir.mf, &mcfg);
                self.mir.ra_fn.clear();
                xisel::build_ra_func(&self.mir.mf, &mut self.mir.ra_fn);
                let ra_cfg = xmir::build_ra_config(&self.mir.mf, &mcfg);
                self.mir.ra_res.clear();
                let solved = gra::solve(&mut self.mir.ra_fn, &ra_cfg, &mut self.mir.ra_res);
                if solved && mcfg.verify && !gra::verify(&self.mir.ra_fn, &self.mir.ra_res, &ra_cfg) {
                    return self.cr.refuse("x64mir greedy_ra verification failed");
                }
                if solved && xemit::apply_ra(&mut self.mir.mf, &self.mir.ra_res, &mcfg) {
                    xemit::post_ra_opt(&mut self.mir.mf, &mcfg);
                    let mut mout = xmir::MirOut {
                        called: false,
                        has_ind_call: false,
                        stop: NONE,
                        used_csr: 0,
                        warm_csr: 0,
                        spill_top: 0,
                    };
                    if xemit::emit(
                        &self.mir.mf,
                        &mut self.cr,
                        &mut self.c,
                        &mut self.calls,
                        &mut self.jt,
                        &mut self.cjt,
                        &mut self.mem_stubs,
                        &mut self.noret_rels,
                        &mcfg,
                        &mut mout,
                    ) {
                        self.cr.csr |= mout.used_csr & (self.xfix | self.vsave());
                        self.cr.spill_top = self.mir.mf.spill_base - self.cr.spill_base + mout.spill_top;
                        self.called = mout.called;
                        self.has_ind_call = mout.has_ind_call;
                        self.stop = mout.stop;
                        mir_warm_csr = mout.warm_csr;
                        mir_ok = true;
                    }
                }
            }
            if mir_ok {
                if self.cr.shrink {
                    let ra0 = self.cr.rare_at(self.c.len());
                    let csr_m = self.xfix | self.vsave();
                    if self.cr.fat != NONE && (mir_warm_csr & csr_m) == 0 && self.c.call_at >= ra0 && (self.fb == x::IN || self.c.rbp_at >= ra0) {
                        if self.c.stack_at < ra0 {
                            let csr_need = self.cr.csr != 0 || self.fb != x::IN;
                            let warm_local = self.cr.spill_base + self.cr.spill_top;
                            if csr_need && warm_local <= 3072 && self.cr.canary < 0 && self.cr.max_align <= 16 && !self.pm {
                                self.warm_sp = true;
                            } else {
                                self.cr.shrink = false;
                            }
                        }
                    } else {
                        self.cr.shrink = false;
                    }
                }
                if self.cr.p().fit_lines {
                    self.call_tables();
                }
                self.mir_used = true;
                return self.finish(s);
            }
            self.mir_used = false;
            self.cr.fat = NONE;
            self.warm_sp = false;
            self.c.clear();
            self.c.rec_ops = saved_rec;
            self.calls.truncate(0);
            self.jt.truncate(0);
            self.cjt.truncate(0);
            self.noret_rels.truncate(0);
            self.called = false;
            self.stop = NONE;
            fill(&mut self.cr.blk_at, b.blocks.len() + self.cr.lv.late.len(), NONE);
            self.cr.fix.truncate(0);
            self.cr.epi.truncate(0);
            self.cr.tails.truncate(0);
            self.cr.tail_ret = NONE;
            self.cr.rels.truncate(0);
            self.cr.rows.truncate(0);
            self.cr.csr = 0;
            self.cr.spill_top = saved_spill_top;
        }
        fill(&mut self.pin_reg, self.cr.self_lay.parts.len(), NOREG);
        gc::pass_parts(self, Gen::clobbers, 4, self.xalloc);
        self.cr.bucket_ends();
        self.call_tables();
        self.plan_homes();
        self.cr.seg_reset();
        if self.cr.shrink && self.cr.lv.homeless(&self.cr.want) {
            if self.shrink_tries < 1 && b.insts.len() as u32 <= lv::WARM_SIZE && place::shrink_expand_homeless(
                &mut self.cr,
                self.xhome & ~self.resv,
                (self.xhome & ~self.resv).count_ones() as u32,
            ) && (!self.win || self.cr.lv.after_out(b) == 0) {
                return self.reshrunk(s, local);
            }
            return self.unshrunk(s, local);
        }
        self.entry();
        if self.cr.err.len() != 0 {
            return false;
        }
        if !gc::emit_blocks(self, 16, "x64gen: a register home outlives its value") {
            return false;
        }
        if self.cr.shrink {
            let ra0 = self.cr.rare_at(self.c.len());
            if self.cr.shrink_bad || self.c.call_at < ra0 || self.fb != x::IN && self.c.rbp_at < ra0 {
                return self.unshrunk(s, local);
            }
            if self.c.stack_at < ra0 {
                let csr_need = self.cr.csr != 0 || self.fb != x::IN;
                let warm_local = self.cr.spill_base + self.cr.spill_top;
                if !csr_need || warm_local > 3072 || self.cr.canary >= 0 || self.cr.max_align > 16 || self.pm {
                    return self.unshrunk(s, local);
                }
                self.warm_sp = true;
            }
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
        if !self.sret_keep && !self.no_keep && self.cr.self_lay.ret.kind == ab::L_SRET && (rt & AGG) == 0 && !calls && !self.called && (self.cr.opf & (lv::OP_ASM | lv::OP_SYS)) == 0 {
            return self.kept_sret(s, local);
        }
        if unsafe (*self.cr.pkg).tail {
            self.postreg_opt();
        }
        self.mir_used = false;
        return self.finish(s);
    }

    // The body again with its result's pointer kept in the register it arrives in, which no value takes
    // (`sret_keep`); when an instruction needs that register (`sret_lost`), again with the pointer in its slot.
    fn kept_sret(self: &mut Self, s: u32, local: bool) bool {
        self.sret_keep = true;
        self.cr.again = true;
        let ok = self.func_body(s, local);
        self.sret_keep = false;
        if ok || !self.sret_lost {
            return ok;
        }
        self.cr.err.truncate(0);
        self.no_keep = true;
        self.cr.again = true;
        let ok2 = self.func_body(s, local);
        self.no_keep = false;
        return ok2;
    }

    // Retry shrink-wrapping `s` with an expanded `cr.lv.after` set that absorbs homeless warm blocks.
    fn reshrunk(self: &mut Self, s: u32, local: bool) bool {
        let prev_preset = self.shrink_preset;
        self.shrink_tries += 1;
        self.shrink_preset = true;
        self.cr.again = true;
        let ok = self.func_body(s, local);
        self.shrink_preset = prev_preset;
        self.shrink_tries -= 1;
        return ok;
    }

    // The warm code of shrink-wrapped function `s` needs the frame: once more, with the frame set up at the
    // entry.
    fn unshrunk(self: &mut Self, s: u32, local: bool) bool {
        let prev_preset = self.shrink_preset;
        self.shrink_preset = false;
        self.cr.no_shrink = true;
        self.cr.again = true;
        let ok = self.func_body(s, local);
        self.cr.no_shrink = false;
        self.shrink_preset = prev_preset;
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
        let (ok, _) = gc::shrinkable(self, 1, false, false);
        if !ok {
            return false;
        }
        let b = self.cr.b();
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

    // The outgoing argument area (the largest call's stack arguments), then the LIR slots; spills follow.
    fn frame_layout(self: &mut Self) {
        self.passed = NONE;
        let mut min_out: u32 = 0;
        if self.win {
            let mut win_calls = self.cr.prot || (self.cr.opf & (lv::OP_ASM | lv::OP_VASTART | lv::OP_SYS)) != 0;
            if !win_calls {
                let b = self.cr.b();
                for q in 0..self.cr.lv.order.len() {
                    let bk = b.blocks[self.cr.lv.order[q] as usize];
                    for i in bk.start..bk.start + bk.len {
                        let t = b.insts[i as usize];
                        let is_intrin = t.op == O_CALL && (self.cr.intrinsic(t.a).len() != 0 || self.float_fn(t.a).0 != FF_NONE);
                        if t.op == O_CALLIND || t.op == O_PANIC || t.op == O_VAARG || !is_intrin && (t.op == O_CALL || self.calls(
                            t,
                        )) {
                            win_calls = true;
                            break;
                        }
                    }
                    if win_calls {
                        break;
                    }
                }
            }
            if win_calls {
                min_out = 32;
            }
        }
        let mut a16 = replace(&mut self.a16, Vector::<bool>::new());
        let (out, at0) = gc::frame_layout_scan(self, &mut a16, true, min_out);
        self.a16 = a16;
        self.out_size = out;
        self.save_off = -1;
        let at = place::frame_canary(&mut self.cr, at0);
        self.cr.spill_base = at + 15 & ~15u32;
        self.cr.spill_top = 0;
    }

    // The entry block's parameters where the calling convention passes them.
    fn entry(self: &mut Self) {
        let b = self.cr.b();
        self.entering = true;
        if self.cr.canary >= 0 {
            self.guard(S1);
            self.c.store(8, S1, x::at(x::RSP, self.cr.canary as i32));
        }
        let _ = self.cr.ret_stores(true);
        let np = b.pool[b.sig as usize];
        if (b.pool[b.sig as usize + 1] & SIG_VARIADIC) != 0 && self.win {
            for k in 0..4u32 {
                self.c.store(8, w64::gp_arg(k), x::at(self.fb, 16 + 8 * k as i32));
            }
        } else if (b.pool[b.sig as usize + 1] & SIG_VARIADIC) != 0 {
            let off = self.cr.slot_alloc(176, 16) as i32;
            self.save_off = off;
            for k in 0..6 {
                self.c.store(8, cc::gp_arg(k as u32), x::at(x::RSP, off + 8 * k));
            }
            for k in 0..8u32 {
                self.c.vstore(16, k as u8, x::at(x::RSP, off + 48 + 16 * k as i32));
            }
        }
        let rt = b.pool[b.sig as usize + 2];
        if self.cr.self_lay.ret.kind == ab::L_SRET && (rt & AGG) == 0 && !self.sret_keep {
            self.cr.sret_off = self.cr.slot_alloc(8, 8);
            self.c.store(8, self.arg(0), x::at(x::RSP, self.cr.sret_off as i32));
        }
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
        gc::entry_params(self, false, 16, false, Gen::clobbers);
        gc::entry_ret_agg(self, self.arg(0));
        self.cr.init_slot_aliases(self.cr.self_lay.ret.kind == ab::L_SRET && (rt & AGG) == 0, self.cpu.vector.max(16));
        self.cr.plan_clean_z(false);
        self.cr.lock = 0;
        self.entering = false;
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
    fn result_in(self: &mut Self, i: u32, r: u8) {
        gc::result_in(self, i, r);
    }

    fn cut(self: &mut Self, n: usize) {
        self.c.b.truncate(n);
        self.c.rec_cut(n as u32);
        if self.mv_end != NONE && self.mv_end as usize > n {
            self.mv_end = NONE;
        }
    }

    // Store vector `v` to its home when its register holds what the home lacks.
    fn sync(self: &mut Self, v: Value) {
        if self.in_reg(self.cr.vt(v)) {
            place::spill(self, self.cr.vx(v));
        }
    }

    // Where memory value `v` is: a base register and offset.
    fn mloc(self: &mut Self, v: Value) (u8, i64) {
        return gc::mloc(self, v);
    }

    fn save_s1(self: &mut Self, r: u8) u8 {
        if r != S1 {
            return r;
        }
        let p = self.tmp(false);
        self.c.mov_rr(8, p, S1);
        return p;
    }

    fn slot_mem(self: &mut Self, s: u32, off: i64) (u8, i64) {
        let x = self.cr.salias[s as usize];
        if x == place::SLOT_RET {
            if self.sret_keep {
                return (self.arg(0), off);
            }
            self.c.load(8, false, S1, x::at(x::RSP, self.cr.sret_off as i32));
            return (S1, off);
        }
        let h = self.cr.sahome[s as usize];
        let o = ((h as u32) as i32) as i64;
        if (h >> 32) as u8 == H_REF {
            self.c.load(8, false, S1, x::at(x::RSP, o as i32));
            return (S1, off);
        }
        return (self.fb, o + off);
    }

    // The address `v` + `off` as a base register and an offset: a slot or frame address folds in.
    fn addr(self: &mut Self, v: Value, off: i64) (u8, i64) {
        let x = self.cr.vx(v);
        if x as usize < self.cr.b().insts.len() && self.cr.va[x as usize].home == H_REMAT && self.cr.va[x as usize].reg == NOREG {
            let it = self.cr.b().insts[x as usize];
            if it.op == O_SLOTADDR && self.cr.salias[it.a as usize] != NONE {
                return self.slot_mem(it.a, off);
            }
            if it.op == O_PTRADD {
                let sum = (it.c as i32) as i64 + off;
                let bx = self.cr.vx(it.a);
                if (it.a & (VPARAM | VFLAG)) == 0 && bx as usize < self.cr.b().insts.len() && self.cr.b().insts[bx as usize].op == O_SLOTADDR {
                    let s = self.cr.b().insts[bx as usize].a;
                    if self.cr.salias[s as usize] != NONE {
                        return self.slot_mem(s, sum);
                    }
                    let full = self.cr.slot_off[s as usize] + sum;
                    if full >= -2147483648 && full <= 2147483647 {
                        return (x::RSP, full);
                    }
                } else if sum >= -2147483648 && sum <= 2147483647 {
                    let br = self.cr.lv.seg_r[self.cr.lv.vseg[bx as usize] as usize];
                    return (br, sum);
                }
            }
        }
        let (fr, base, at) = self.cr.frame_addr(v, x::RSP, self.fb, S1);
        if fr {
            return (base, at + off);
        }
        return (self.reg(v), off);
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
                let p = self.cr.p();
                let ps = p.syms[self.cr.b().syms[it.a as usize] as usize];
                if ps.kind == SK_DATA && !ps.ext && p.defines(self.cr.b().syms[it.a as usize]) && !(p.pic && ps.linkage == SL_GLOBAL) {
                    *rs = self.cr.osym_of(it.a);
                    *radd = (it.b as i32) as i64 + off;
                    return x::rip();
                }
            }
        }
        let (base, o) = self.addr(v, off);
        return x::at(base, o as i32);
    }

    // Whether a scalar access at `v` + `off` folds directly into a thread-local operand:
    // 1 = Linux local-exec `fs:[TPOFF32]`, 2 = Windows `[S1 + SECREL]`, 0 = none.
    fn tls_mem(self: &mut Self, v: Value, off: i64, rs: &mut u32, radd: &mut i64) u8 {
        if (v & (VPARAM | VFLAG)) != 0 || self.cr.va[v as usize].home != H_REMAT || self.cr.va[v as usize].reg != NOREG {
            return 0;
        }
        let it = self.cr.b().insts[v as usize];
        if it.op != O_SYMADDR {
            return 0;
        }
        let p = self.cr.p();
        let ps = p.syms[self.cr.b().syms[it.a as usize] as usize];
        if ps.kind != SK_TLS {
            return 0;
        }
        if !self.win && self.tls_local(it.a) {
            *rs = self.cr.osym_of(it.a);
            *radd = (it.b as i32) as i64 + off;
            return 1;
        }
        if self.win {
            *rs = self.cr.osym_of(it.a);
            *radd = (it.b as i32) as i64 + off;
            return 2;
        }
        return 0;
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
        let cz = !signed && self.cr.is_clean_z(v, false) && type_bits(self.cr.vt(v), self.cr.ptr) <= bits;
        if !signed && self.cr.va[xv as usize].clean && !self.cr.narrow(v) || cz {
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

    // The result of comparison instruction `i` is condition `cc` (with `cc2` NONE), or `cc` and (`and2`)
    // or `cc2`: left in the flags for the next instruction, or set into the value's register.
    fn cond_value(self: &mut Self, i: u32, cc: u32, cc2: u32, and2: bool) {
        if cc2 == NONE && self.cr.fusable(i, i) {
            self.cr.cond = Cond { inst: self.cr.vx(i), cc: cc };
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
            self.cr.cond = Cond { inst: self.cr.vx(i), cc: cc };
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
        let raw = !self.cr.fusable(i, i) && self.bytes_only(i, BYTES_DEPTH, true);
        let zi = ast::pick(self.cr.fusable(i, i) || raw, NONE, i);
        let cc = self.compare(t, zi);
        self.raw = raw;
        self.cond_value(i, cc, NONE, false);
        return true;
    }

    // Whether the instruction immediately after `i` in its block compares `i` for equality/inequality
    // with 0 (so emitting `add`/`sub` instead of `lea` sets ZF directly and elides `test`).
    const fn next_tests_zero(self: &Self, i: u32) bool {
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
        if i + 1 >= bk.start + bk.len {
            return false;
        }
        let nxt = b.insts[i as usize + 1];
        if nxt.op != O_ICMP || nxt.aux != C_EQ && nxt.aux != C_NE {
            return false;
        }
        let mut kz: u64 = 0;
        return nxt.a == i && self.cr.const_of(nxt.b, &mut kz) && kz == 0 || nxt.b == i && self.cr.const_of(
            nxt.a,
            &mut kz,
        ) && kz == 0;
    }

    // Whether every read of value `i` is in its block and takes the low byte alone: an 8-bit `and`, `or`
    // or `xor` with a comparison (two zeroings for at most one extension of the result) or whose own reads
    // do so (within `depth` of them), a return (when `allow_ret`), a branch on it, a select's condition, a byte store of it.
    fn bytes_only(self: &Self, i: u32, depth: u32, allow_ret: bool) bool {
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
                allow_ret,
            )) || allow_ret && t.op == O_RET || t.op == O_BR && t.a == i && !self.edge_reads(t, i) || t.op == O_SELECT && t.a == i && t.b != i && t.c != i || t.op == O_STORE && t.b == i && t.a != i;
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
        if (v & (VPARAM | VFLAG)) != 0 || !self.cr.lv.pfold[v as usize] || self.cr.b().insts[v as usize].op != O_ICMP {
            return NONE;
        }
        if self.cr.btest_x != self.cr.vx(v) || !self.flags_kept() {
            self.cr.btest_cc = self.compare(self.cr.b().insts[v as usize], NONE);
            self.cr.btest_x = self.cr.vx(v);
            self.btest_end = self.c.len();
        }
        self.keep_flags = true;
        return self.cr.btest_cc;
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
            let mut k: i32 = 0;
            let imm = self.imm32_of(n.b, bits.max(32), &mut k);
            let mut ku: u64 = 0;
            let sign64 = !imm && bits == 64 && (t.aux == C_EQ || t.aux == C_NE) && self.cr.const_of(n.b, &mut ku) && ku == 0x8000000000000000u64;
            let sign_imm = imm && (t.aux == C_EQ || t.aux == C_NE) && (bits == 32 && k as u32 == 0x80000000u32 || bits == 16 && k as u32 == 0x8000u32 || bits == 8 && k as u32 == 0x80u32);
            if imm && self.mem_home(n.a) {
                let mv = self.cr.va[self.cr.vx(n.a) as usize];
                let at = x::at(ast::pick(mv.home == H_SLOT, x::RSP, self.fb), mv.off);
                self.zero_for(zi, NOREG, NOREG);
                let s0 = self.c.len();
                self.c.test_mi(sz, at, k as u32);
                self.reflag(s0);
                return icond(t.aux);
            }
            let ra = self.reg(n.a);
            if sign_imm || sign64 {
                self.zero_for(zi, ra, NOREG);
                let s0 = self.c.len();
                self.c.test_rr(sz, ra, ra);
                self.reflag(s0);
                return ast::pick(t.aux == C_NE, x::CC_S, x::CC_NS);
            }
            let tz = ast::pick(bits < 32, 4u32, sz);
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
        // Reuse flags from an identical comparison (register or memory) just emitted.
        if self.held_end == self.c.len() && self.cr.blk_at[self.cr.lv.order[self.cr.pos as usize] as usize] < self.held_end {
            if self.held_a == t.a && self.held_b == t.b {
                return icond(t.aux);
            }
            // The flags of the operands the other way.
            if self.held_a == t.b && self.held_b == t.a {
                return icond(mirror(t.aux));
            }
        }
        // A folded truncation's low bits are its source's (`lv::FOLD_TRUNC`), which the sized compare reads.
        let na = self.cr.narrow_src(t.a);
        let nb = self.cr.narrow_src(t.b);
        let mut k: i32 = 0;
        let imm = self.imm32_of(t.b, bits, &mut k);
        // An operand that only memory holds (a stack parameter, a spilled value): the compare reads it
        // directly in memory (`cmp [m], imm` or `cmp r, [m]` / `cmp [m], r`) without a spill load.
        if imm && self.mem_home(na) {
            let mv = self.cr.va[self.cr.vx(na) as usize];
            let at = x::at(ast::pick(mv.home == H_SLOT, x::RSP, self.fb), mv.off);
            self.zero_for(zi, NOREG, NOREG);
            self.c.alu_mi(x::CMP, sz, at, k);
            self.cmp_at = NONE;
            self.held_a = t.a;
            self.held_b = t.b;
            self.held_end = self.c.len();
            return icond(t.aux);
        }
        let mb = !imm && bits >= 8 && self.mem_home(nb) && !self.mem_home(na);
        if mb || !imm && bits >= 8 && self.mem_home(na) && !self.mem_home(nb) {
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
            self.held_a = t.a;
            self.held_b = t.b;
            self.held_end = self.c.len();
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

    // Whether only its home in memory holds scalar integer value `v`: a stack parameter or a spilled value
    // (including spilled overflow flags `VFLAG`).
    const fn mem_home(self: &Self, v: Value) bool {
        if v == VNONE {
            return false;
        }
        let vx = self.cr.vx(v);
        if vx == NONE {
            return false;
        }
        let ty = self.cr.vt(v);
        let va = self.cr.va[vx as usize];
        return va.reg == NOREG && (va.home == H_ARG || va.home == H_SLOT) && (is_int(ty) || ty == T_PTR) && !in_mem(ty);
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
        let nf = self.cr.fix.len();
        let last = self.cmp_at;
        self.cmp_at = s0;
        if self.cr.blk_at[k as usize] != s0 || self.cr.lv.npred[k as usize] != 1 || nf == 0 || (self.cr.fix[nf - 1] >> 32) as u32 + 4 != s0 || last == NONE || last + n + 6 != s0 {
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
        let (c1, c2, and2) = switch c {
            ir::C_OEQ => (x::CC_E, x::CC_NP, true),
            ir::C_UNE => (x::CC_NE, x::CC_P, false),
            ir::C_OGT | ir::C_OLT => (x::CC_A, NONE, false),
            ir::C_OGE | ir::C_OLE => (x::CC_AE, NONE, false),
            ir::C_UNO => (x::CC_P, NONE, false),
            ir::C_ONE => (x::CC_NE, NONE, false),
            _ => (x::CC_E, NONE, false),
        };
        self.cond_value(i, c1, c2, and2);
    }

    // An i128 comparison: equality by XOR, order by a 128-bit subtraction (operands swapped for `>` and
    // `<=`).
    fn icmp128(self: &mut Self, i: u32, t: Inst) bool {
        let c = t.aux;
        let (lo_a, hi_a) = gc::load128(self, t.a);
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
            let (lo_b, hi_b) = gc::load128(self, t.b);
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
                    self.c.mark_written(bit(rd));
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
        // The top bit of 64 added, subtracted or flipped: `btc` flips it, no move of the constant.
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
        // Masking a 64-bit value to its low 32 bits is a 32-bit move (`x64::and_mask32_mov32_holds`).
        if op == O_AND && bits == 64 && self.cr.const_of(t.b, &mut z) && z == 0xFFFFFFFF {
            let ra = self.reg(t.a);
            let n = self.next_reg(i);
            let rd = if n != NOREG && n != ra {
                self.def(i)
            } else {
                self.def_over(i, t.a, ra)
            };
            self.c.mov_rr(4, rd, ra);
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
                let zf_next = sum && !small && self.next_tests_zero(i);
                // An `and` of the low 8 or 16 bits is a `movzx`, which writes any register too.
                let zx = op == O_AND && (k == 0xFF || k == 0xFFFF);
                let n = if sum && !zf_next || zx {
                    self.next_reg(i)
                } else {
                    NOREG
                };
                let rd = if n != NOREG && n != ra {
                    self.def(i)
                } else {
                    self.def_over(i, t.a, ra)
                };
                if zx {
                    let w: u32 = ast::pick(k == 0xFF, 1, 2);
                    self.c.ext(w, 4, false, rd, ra);
                    self.cr.va.index_mut(i as usize).clean = true;
                    return true;
                }
                // A 32-bit operation clears the bits above (`lv::FOLD_ZX32`).
                if rd != ra && sum && !zf_next {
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
            let clean_b = small && (op == O_AND && (ca || cb) || (op == O_OR || op == O_XOR) && ca && cb);
            let bsz = ast::pick(
                bits == 8 && (op == O_AND || op == O_OR || op == O_XOR) && !clean_b && (self.cr.next_reads(i, i) || self.bytes_only(
                    i,
                    2,
                    false,
                )),
                1u32,
                sz,
            );
            self.c.alu_rr(aop, bsz, rd, rb);
            self.zf = Zf { reg: rd, sz: bsz, at: self.c.len(), pos: self.cr.pos };
            self.cr.va.index_mut(i as usize).clean = bits == 32;
            if op == O_SUB && !small {
                // Its flags are a compare's of its operands (`compare`).
                self.held_a = t.a;
                self.held_b = t.b;
                self.held_end = self.c.len();
            }
            if clean_b {
                self.cr.va.index_mut(i as usize).clean = true;
            }
            return true;
        }
        if op == O_MUL {
            let ka = !kc && self.imm32_of(t.a, bits, &mut k);
            let va = ast::pick(ka, t.b, t.a);
            if !kc && !ka && !small {
                let mb = self.mem_home(t.b);
                if mb || self.mem_home(t.a) {
                    let (m, o) = if mb {
                        (t.b, t.a)
                    } else {
                        (t.a, t.b)
                    };
                    let ro = self.reg(o);
                    let rd = self.def_from(i, o, ro);
                    let mv = self.cr.va[self.cr.vx(m) as usize];
                    self.c.imul_rm(sz, rd, x::at(ast::pick(mv.home == H_SLOT, x::RSP, self.fb), mv.off));
                    return true;
                }
            }
            let mut ra = self.reg(va);
            if (kc || ka) && self.mul_const(i, va, sz, ra, k) {
                return true;
            }
            if kc || ka {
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
                if op == O_SHL && kk >= 1 && kk <= 3 && !small {
                    let n = self.next_reg(i);
                    let rd = if n != NOREG && n != ra {
                        self.def(i)
                    } else {
                        self.def_over(i, src, ra)
                    };
                    if rd != ra {
                        if kk == 1 {
                            self.lea_to(sz, rd, x::ix(ra, ra, 0, 0));
                        } else {
                            self.lea_to(sz, rd, x::ix(x::NOREG, ra, kk as u8, 0));
                        }
                        self.cr.va.index_mut(i as usize).clean = bits == 32;
                        return true;
                    }
                    self.c.shift_ri(x::SHL, sz, rd, kk as u32);
                    return true;
                }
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
            gc::store128(self, i, rl, rh);
            return true;
        }
        if op >= O_SDIV && op <= O_UREM {
            return self.rt_call128(i, place::rt128_arith(op), t.a, t.b);
        }
        if op == O_MUL {
            // lo = low(al * bl); hi = high(al * bl) + al * bh + ah * bl.
            self.vacate(x::RAX);
            self.vacate(x::RDX);
            let (ab0, ao) = self.mloc(t.a);
            let ab = self.save_s1(ab0);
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
            gc::store128(self, i, x::RAX, x::RDX);
            return true;
        }
        if op == O_SHL || op == O_LSHR || op == O_ASHR {
            self.vacate(x::RCX);
            let (al, ah) = gc::load128(self, t.a);
            let (nb, no) = self.mloc(t.b);
            self.c.load(4, false, x::RCX, x::at(nb, no as i32));
            self.shift128(op, al, ah);
            gc::store128(self, i, al, ah);
            return true;
        }
        let (al, ah) = gc::load128(self, t.a);
        if op == O_NEG {
            self.c.unary(x::NEG, 8, al);
            self.c.alu_ri(x::ADC, 8, ah, 0);
            self.c.unary(x::NEG, 8, ah);
            gc::store128(self, i, al, ah);
            return true;
        }
        if op == O_NOT {
            self.c.unary(x::NOT, 8, al);
            self.c.unary(x::NOT, 8, ah);
            gc::store128(self, i, al, ah);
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
        gc::store128(self, i, al, ah);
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
        } else if op == O_MULO {
            let mut ck: u64 = 0;
            let kb = self.cr.const_of(t.b, &mut ck);
            let ka = !kb && self.cr.const_of(t.a, &mut ck);
            if !signed && (kb || ka) {
                let va = ast::pick(kb, t.a, t.b);
                let max_u = mask_of(bits);
                let m = ck & max_u;
                let need_res = self.cr.lv.uses[self.cr.vx(i) as usize] != 0;
                if m == 0 {
                    let rd = self.def(i);
                    let z = ast::pick(need_res, rd, S1);
                    self.c.alu_rr(x::XOR, 4, z, z);
                    cc = x::CC_NE;
                } else if m == 1 {
                    let ra = self.reg(va);
                    let _ = self.def_from(i, va, ra);
                    self.c.alu_rr(x::XOR, 4, S1, S1);
                    cc = x::CC_NE;
                } else if m == 2 {
                    let ra = self.reg(va);
                    let rd = self.def_from(i, va, ra);
                    self.c.alu_rr(x::ADD, sz, rd, rd);
                    cc = x::CC_B;
                } else if (m & m - 1) == 0 {
                    let s = m.trailing_zeros() as u32;
                    let ra = self.reg(va);
                    let rd = self.def(i);
                    self.c.mov_rr(sz, S1, ra);
                    if need_res {
                        if rd != ra {
                            self.c.mov_rr(sz, rd, ra);
                        }
                        self.c.shift_ri(x::SHL, sz, rd, s);
                    }
                    self.c.shift_ri(x::SHR, sz, S1, bits - s);
                    cc = x::CC_NE;
                } else {
                    let limit = max_u / m;
                    let ra = self.reg(va);
                    let rd = self.def(i);
                    let mut src = ra;
                    if need_res {
                        if rd == ra {
                            self.c.mov_rr(sz, S0, ra);
                            src = S0;
                        }
                        if m <= 0x7FFFFFFF && self.emit_mul_const_r(sz, rd, src, m as i64, S1) {
                            // `rd` computed via lea/shift chain without touching `src`.
                        } else if m <= 0x7FFFFFFF {
                            self.c.imul_ri(sz, rd, src, m as i32);
                        } else {
                            self.c.mov_ri(S1, m);
                            if rd != src {
                                self.c.mov_rr(sz, rd, src);
                            }
                            self.c.imul_rr(sz, rd, S1);
                        }
                    }
                    if limit <= 0x7FFFFFFF {
                        self.c.alu_ri(x::CMP, sz, src, limit as i32);
                    } else {
                        self.c.mov_ri(S1, limit);
                        self.c.alu_rr(x::CMP, sz, src, S1);
                    }
                    cc = x::CC_A;
                }
            } else if !signed && sz == 8 {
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
            } else if !signed {
                // 32 bits: the product of the zero-extended operands, its high half not 0.
                let ra = self.reg(t.a);
                let rb = self.reg(t.b);
                let rd = self.def(i);
                self.c.mov_rr(4, rd, ra);
                self.c.mov_rr(4, S1, rb);
                self.c.imul_rr(8, rd, S1);
                self.c.mov_rr(8, S1, rd);
                self.c.shift_ri(x::SHR, 8, S1, 32);
            } else {
                let mut k: i32 = 0;
                let ikb = self.imm32_of(t.b, bits, &mut k);
                let ika = !ikb && self.imm32_of(t.a, bits, &mut k);
                if ikb || ika {
                    let va = ast::pick(ikb, t.a, t.b);
                    let ra = self.reg(va);
                    if k == 2 {
                        let rd = self.def_from(i, va, ra);
                        self.c.alu_rr(x::ADD, sz, rd, rd);
                    } else {
                        let rd = self.def(i);
                        self.c.imul_ri(sz, rd, ra, k);
                    }
                } else {
                    let ra = self.reg(t.a);
                    let rb = self.reg(t.b);
                    let rd = self.def_from(i, t.a, ra);
                    self.c.imul_rr(sz, rd, rb);
                }
                cc = x::CC_O;
            }
        } else if self.ld_folded(t.b) || op == O_ADDO && self.ld_folded(t.a) {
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
            let imm = self.imm32_of(t.b, bits, &mut k);
            let rb = if imm {
                NOREG
            } else {
                self.reg(t.b)
            };
            let rd = self.def_from(i, t.a, ra);
            let a = ast::pick(op == O_ADDO, x::ADD, x::SUB);
            if imm {
                self.c.alu_ri(a, sz, rd, k);
            } else {
                self.c.alu_rr(a, sz, rd, rb);
            }
            cc = ast::pick(signed, x::CC_O, x::CC_B);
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
            } else if self.cr.fusable(i, VFLAG | i) {
                self.cr.cond = Cond { inst: f, cc: cc };
            } else if self.cr.lv.uses[f as usize] != 0 {
                self.keep_flags = true;
                // The plan's register for it, else a temporary.
                let mut r = NOREG;
                if self.cr.lv.seg_val(f) {
                    self.cr.stepping = true;
                    r = self.seg_take(f);
                }
                if r == NOREG {
                    r = self.alloc(false);
                    self.cr.bind(f, r);
                }
                self.c.setcc(cc, r);
                self.c.ext(1, 4, false, r, r);
                self.cr.va.index_mut(f as usize).clean = true;
                self.cr.cond = Cond { inst: f, cc: cc };
                self.cr.btest_x = f;
                self.btest_end = self.c.len();
                self.cr.btest_cc = cc;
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
        let k = self.cr.const_sym("__sc_tab.", [w, w]);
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
            if op == O_BITCAST && in_vreg(from) && type_bytes(from, 8) == 8 && is_int(to) && type_bytes(to, 8) == 8 && self.cr.va[self.cr.vx(
                t.a,
            ) as usize].reg != NOREG {
                // An 8-byte vector in an xmm register as an integer: MOVQ. One in memory loads below.
                let ra = self.vec_use(t.a, self.vs0);
                let rd = self.def(i);
                self.c.movd_from_x(8, rd, ra - V0);
                return true;
            }
            if gc::convert_vec_mem(self, i, t, from, to) {
                return true;
            }
            return self.cr.refuse("an unlowered vector conversion");
        }
        if from == T_I128 || to == T_I128 {
            return self.convert128(i, t);
        }
        let fb = type_bits(from, self.cr.ptr);
        let tb = type_bits(to, self.cr.ptr);
        if op == O_SEXT || op == O_ZEXT {
            if self.mem_home(t.a) {
                let rd = self.def(i);
                let mv = self.cr.va[self.cr.vx(t.a) as usize];
                self.c.load(fb / 8, op == O_SEXT, rd, x::at(ast::pick(mv.home == H_SLOT, x::RSP, self.fb), mv.off));
                self.cr.va.index_mut(i as usize).clean = op == O_ZEXT;
                return true;
            }
            let ra = self.reg(t.a);
            // A zero extension of a value whose register holds nothing above its bits (a byte load's, say)
            // gives it another type.
            if op == O_ZEXT && (self.cr.va[self.cr.vx(t.a) as usize].clean && !self.cr.narrow(t.a) || self.cr.is_clean_z(
                t.a,
                true,
            )) {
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
                if fb == 32 {
                    self.cr.va.index_mut(i as usize).clean = true;
                }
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
            gc::store128(self, i, lo, hi);
            return true;
        }
        if gc::convert128_mem(self, i, t) {
            return true;
        }
        return self.rt_call128(i, place::rt128_conv(op, from, to), t.a, VNONE);
    }

    fn ptradd(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true; // its one load or store addresses through its operands
        }
        let off = (t.c as i32) as i64;
        let (has_sym, sym_a, sym_off) = self.cr.ptradd_sym(t);
        if has_sym {
            let rd = self.def_pass(i, t.a);
            self.sym_addr(rd, sym_a, sym_off);
            return true;
        }
        let (base, boff) = self.addr(t.a, 0);
        if t.b == VNONE && off + boff == 0 && !self.cr.frame_addr(t.a, x::RSP, self.fb, S1).0 {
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
            let sh = scale.trailing_zeros() as u32 - 3;
            if idx != S0 && sh == 1 {
                self.c.lea(S0, x::ix(idx, idx, 0, 0));
            } else if idx != S0 && sh <= 3 {
                self.c.lea(S0, x::ix(x::NOREG, idx, sh as u8, 0));
            } else {
                if idx != S0 {
                    self.c.mov_rr(8, S0, idx);
                }
                self.c.shift_ri(x::SHL, 8, S0, sh);
            }
            idx = S0;
            sc = 3;
        } else if scale != 0 && scale.trailing_zeros() <= 3 && (scale >> scale.trailing_zeros() as u32 == 3 || scale >> scale.trailing_zeros() as u32 == 5 || scale >> scale.trailing_zeros() as u32 == 9) {
            let tz = scale.trailing_zeros() as u8;
            let odd = scale >> tz as u32;
            self.c.lea(S0, x::ix(idx, idx, (odd - 1).trailing_zeros() as u8, 0));
            idx = S0;
            sc = tz;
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
        for q in 0..self.cr.taken.len() {
            if self.cr.taken[q] as u32 == i {
                place::settle(self, i);
                return true;
            }
        }
        if self.rmw(i, t) {
            return true;
        }
        let mut rs: u32 = NONE;
        let mut radd: i64 = 0;
        if in_mem(ty) && !self.in_reg(ty) {
            if i == self.cr.ret_load {
                return true;
            }
            let (base, off) = self.addr(t.a, t.c as i32);
            if base == x::RSP && self.cr.load_in_place(i, off) {
                return true;
            }
            let d = self.cr.mdef(i);
            self.copy_mem(x::RSP, d, base, off, type_bytes(ty, self.cr.ptr));
            return true;
        }
        if !in_mem(ty) && !is_v(ty) {
            let tk = self.tls_mem(t.a, t.c as i32, &mut rs, &mut radd);
            if tk != 0 {
                let rd = self.def(i);
                if tk == 1 {
                    self.cr.obj().syms.index_mut(rs as usize).flags |= ob::SF_TLS;
                    self.c.byte(0x64);
                    self.ld(ty, rd, x::abs32());
                    self.cr.rels.push(CRel { at: self.c.rip_at, kind: x::R_TPOFF32, sym: rs, addend: radd });
                } else {
                    self.win_tls_base(S1, rs);
                    self.ld(ty, rd, x::at_rel(S1));
                    self.cr.rels.push(CRel { at: self.c.rip_at, kind: x::R_SECREL, sym: rs, addend: radd });
                }
                self.cr.va.index_mut(i as usize).clean = type_bits(ty, self.cr.ptr) < 64;
                return true;
            }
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
        if (t.aux & MEM_NONTEMPORAL) != 0 && rd >= V0 && 1u32 << (t.aux & 15) as u32 >= type_bytes(ty, self.cr.ptr) {
            self.c.vload_nt(type_bytes(ty, self.cr.ptr), rd - V0, m, self.cpu.sse41, self.avx);
        } else {
            self.ld(ty, rd, m);
        }
        self.mem_rel(rs, radd);
        self.cr.va.index_mut(i as usize).clean = !is_v(ty) && type_bits(ty, self.cr.ptr) < 64;
        return true;
    }

    // Call `i`'s result loads (`rload`) when they read the 8-byte halves of a 16-byte vector part, the
    // result's only part (Microsoft x64's xmm0 of a 128-bit integer, `place::half_part`): each value from
    // the part's register, the low halves by a `movq`, the high ones by a `movq` after a byte shift
    // (`psrldq`) of the register; the loads emit nothing (`taken`). Whether they did.
    fn relay_halves(self: &mut Self, i: u32) bool {
        let b = self.cr.b();
        let n = self.cr.rload[i as usize];
        let first = place::result_part(&self.cr.lay, self.cr.ptr, b.insts[i as usize + 1]);
        if (first & (place::HALF_LO | place::HALF_HI)) == 0 {
            return false;
        }
        let pa = self.cr.lay.parts[self.cr.lay.ret.p0 as usize];
        self.cr.lock |= bit(preg(pa));
        if self.passes_halves(i) {
            for k in 1..n + 1 {
                self.cr.taken.push(i + k);
            }
            self.passed = i + n + 1;
            return true;
        }
        let mut shifted = false;
        for hi in 0..2u32 {
            for k in 1..n + 1 {
                let j = i + k;
                if hi == 0 {
                    self.cr.taken.push(j);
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
        let n = self.cr.rload[i as usize];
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

    fn ret_moves(self: &mut Self, i: u32) {
        let halves = gc::ret_moves(self, i, true);
        if i != self.passed && (halves[0] != VNONE || halves[1] != VNONE) {
            let pr = self.cr.self_lay.parts[self.cr.self_lay.ret.p0 as usize].reg;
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
        if self.cr.cur >= self.zero_from && self.cr.cur < self.zero_end {
            return true; // the run of zero stores before it wrote its bytes (`zero_run`)
        }
        let ty = self.cr.vt(t.b);
        // A store a call takes the value of (`arg_relays`) writes nothing.
        if self.cr.lv.relay.len() != 0 && self.cr.lv.relay[self.cr.cur as usize] != NONE {
            return true;
        }
        if self.cr.is_alias_store(self.cr.cur, t) {
            return true;
        }
        // A store of the result's part: its run's first moves the run into the part registers.
        let c = self.cr.cur;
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
            if (t.aux & MEM_NONTEMPORAL) != 0 && 1u32 << (t.aux & 15) as u32 >= type_bytes(ty, self.cr.ptr) {
                self.c.vstore_nt(type_bytes(ty, self.cr.ptr), r - V0, m, self.avx);
            } else {
                self.st(ty, r, m);
            }
            self.mem_rel(rs, radd);
            return true;
        }
        if in_mem(ty) {
            let (b0, off) = self.addr(t.a, t.c as i32);
            let base = self.save_s1(b0);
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
        if !is_v(ty) && (t.aux & MEM_NONTEMPORAL) == 0 && self.imm32_of(t.b, n * 8, &mut k) {
            if n == 8 && k == 0 && (t.aux & MEM_VOLATILE) == 0 && self.zero_run(t) {
                return true;
            }
            let tk = self.tls_mem(t.a, t.c as i32, &mut rs, &mut radd);
            if tk == 1 {
                self.cr.obj().syms.index_mut(rs as usize).flags |= ob::SF_TLS;
                self.c.byte(0x64);
                self.c.store_i(n, k, x::abs32());
                self.cr.rels.push(CRel { at: self.c.rip_at, kind: x::R_TPOFF32, sym: rs, addend: radd });
                return true;
            }
            if tk == 2 {
                self.win_tls_base(S1, rs);
                self.c.store_i(n, k, x::at_rel(S1));
                self.cr.rels.push(CRel { at: self.c.rip_at, kind: x::R_SECREL, sym: rs, addend: radd });
                return true;
            }
            let m = self.mem_at(t.a, t.c as i32, &mut rs, &mut radd);
            self.c.store_i(n, k, m);
            self.mem_rel(rs, radd);
            return true;
        }
        let r = self.reg(t.b);
        if !is_v(ty) {
            let tk = self.tls_mem(t.a, t.c as i32, &mut rs, &mut radd);
            if tk == 1 {
                self.cr.obj().syms.index_mut(rs as usize).flags |= ob::SF_TLS;
                self.c.byte(0x64);
                self.st(ty, r, x::abs32());
                self.cr.rels.push(CRel { at: self.c.rip_at, kind: x::R_TPOFF32, sym: rs, addend: radd });
                return true;
            }
            if tk == 2 {
                self.win_tls_base(S1, rs);
                self.st(ty, r, x::at_rel(S1));
                self.cr.rels.push(CRel { at: self.c.rip_at, kind: x::R_SECREL, sym: rs, addend: radd });
                return true;
            }
        }
        let m = self.mem_at(t.a, t.c as i32, &mut rs, &mut radd);
        if (t.aux & MEM_NONTEMPORAL) != 0 && !is_v(ty) && (n == 4 || n == 8) && 1u32 << (t.aux & 15) as u32 >= n {
            self.c.store_nt(n, r, m);
        } else {
            self.st(ty, r, m);
        }
        self.mem_rel(rs, radd);
        return true;
    }

    // A run of at least ZERO_RUN 8-byte stores of 0 from store `t` (the current instruction) on, one after
    // another at consecutive offsets of one address: a zeroed xmm register stored 16 bytes at a time (clang's
    // `xorps` and `movups`), the odd last 8 bytes as a store of 0. The run's other stores then write
    // nothing (`zero_from`, `zero_end`). Whether it was one.
    fn zero_run(self: &mut Self, t: Inst) bool {
        let b = self.cr.b();
        let c = self.cr.cur;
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

    // `memcpy` and `memset`: inline for a constant size up to X64_MEM_INLINE bytes (overlapping copies up
    // to MEM_INLINE, loading every chunk before storing one); for run-time sizes in warm code, call a
    // per-object shared SSE2 leaf stub up to MEM_FAST_* bytes falling back to the C library routine.
    fn mem_block(self: &mut Self, i: u32, t: Inst) bool {
        let mut n: u64 = 0;
        let known = self.cr.const_of(t.c, &mut n);
        let overlap = t.op == O_MEMCPY && t.aux == MEM_OVERLAP;
        if known && n == 0 {
            return true; // no byte to write
        }
        let inline_lim = ast::pick(overlap, MEM_INLINE, X64_MEM_INLINE);
        if known && n <= inline_lim {
            let (db0, doff) = self.addr(t.a, 0);
            let db = self.save_s1(db0);
            if t.op == O_MEMSET {
                let mut k: u64 = 0;
                let known = self.cr.const_of(t.b, &mut k);
                let pat = (k & 0xFF) * 0x0101010101010101;
                let vs = self.vs0 - V0;
                // A zero fill of whole 16-byte chunks needs no general register.
                if known && (pat != 0 || n % 16 != 0 || n < 16) {
                    self.mov_imm(S1, pat, 8);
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
                    if n > 128 && !self.keep_flags && db != S0 {
                        at = n as u32 & ~31u32;
                        self.c.mov_ri(S0, (at as u64).wrapping_neg());
                        let top = self.c.len();
                        self.c.vstore(16, vs, x::ix(db, S0, 0, (doff + at as i64) as i32));
                        self.c.vstore(16, vs, x::ix(db, S0, 0, (doff + at as i64 + 16) as i32));
                        self.c.alu_ri(x::ADD, 8, S0, 32);
                        self.c.jcc_back(x::CC_NE, top);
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
        let name = gc::mem_block_name(t, overlap);
        let vs: [Value; 3] = [t.a, t.b, t.c];
        if self.cr.mem_tail(i, t) {
            // Through a copy of the epilogue (`finish`): a jump to the routine.
            self.rt_args(vs);
            let at = self.c.jmp32();
            let os = self.cr.obj().sym(name);
            self.cr.tails.push(at as u64 << 32 | os as u64);
            self.cr.tail_ret = i + 1;
            return true;
        }
        if !known && !self.cold_fn && !self.cr.rare(i) {
            self.rt_args(vs);
            let kind: usize = if t.op == O_MEMSET {
                let mut k: u64 = 0;
                ast::pick(self.cr.const_of(t.b, &mut k) && (k & 0xFF) == 0, 0usize, 1)
            } else {
                ast::pick(overlap, 3usize, 2)
            };
            self.mem_fast_call(kind, name);
            return true;
        }
        self.rt_call(name, vs);
        return true;
    }

    // Call a per-object shared SSE2 fast-path leaf stub (`__sc_out.mset0` / `mset` / `mcpy` / `mmov`)
    // for variable-size `O_MEMSET` / `O_MEMCPY`, emitting the stub once in warm `S_TEXT`.
    // Expects `(arg0=dst, arg1=byte/src, arg2=len)` from `rt_args`; tail-jumps to libc above `MEM_FAST_*`.
    // Pure leaf (no stack traffic, only caller-saved GP + xmm0..xmm3 on both SysV and Win64).
    fn mem_fast_call(self: &mut Self, kind: usize, name: str) {
        let esym = xemit::ensure_mem_stub(&mut self.cr, self.win, &mut self.mem_stubs, kind, name);
        self.upper_clear();
        let at = self.c.call32();
        self.called = true;
        self.cr.rels.push(CRel { at: at, kind: x::R_PLT32, sym: esym, addend: -4 });
    }

    // The condition a `br` or `select` reads from boolean `v` (index `cx`): the flags an instruction left,
    // else its low byte tested.
    fn cond_of(self: &mut Self, cx: u32, v: Value) u32 {
        let fc = self.folded_cmp(v);
        if fc != NONE {
            return fc;
        }
        if self.cr.pend.inst == cx && self.cr.pend.inst != NONE {
            self.keep_flags = true;
            return self.cr.pend.cc;
        }
        // An earlier `test` of it in the block, and nothing since wrote the flags.
        if self.cr.btest_x == cx && self.flags_kept() {
            self.keep_flags = true;
            return self.cr.btest_cc;
        }
        if self.ld_folded(v) {
            let lt = self.cr.b().insts[v as usize];
            let mut rs: u32 = NONE;
            let mut radd: i64 = 0;
            let m = self.mem_at(lt.a, lt.c as i32, &mut rs, &mut radd);
            self.c.alu_mi(x::CMP, 1, m, 0);
            self.mem_rel(rs, radd);
            self.keep_flags = true;
            return x::CC_NE;
        }
        if self.mem_home(v) && type_bits(self.cr.vt(v), self.cr.ptr) == 8 {
            let mv = self.cr.va[cx as usize];
            let at = x::at(ast::pick(mv.home == H_SLOT, x::RSP, self.fb), mv.off);
            self.c.alu_mi(x::CMP, 1, at, 0);
            self.cr.btest_x = cx;
            self.btest_end = self.c.len();
            self.cr.btest_cc = x::CC_NE;
            self.keep_flags = true;
            return x::CC_NE;
        }
        let r = self.reg(v);
        let cl = self.cr.va[cx as usize].clean && !self.cr.narrow(v);
        let z = self.zf;
        if z.at == self.c.len() && z.pos == self.cr.pos && z.reg == r && (z.sz == 1 || cl && z.sz == 4) {
            self.cr.btest_x = cx;
            self.btest_end = self.c.len();
            self.cr.btest_cc = x::CC_NE;
            self.keep_flags = true;
            return x::CC_NE;
        }
        let sz = ast::pick(cl, 4u32, 1u32);
        self.c.test_rr(sz, r, r);
        self.cr.btest_x = cx;
        self.btest_end = self.c.len();
        self.cr.btest_cc = x::CC_NE;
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
            let ra = self.tmp(false);
            let (b1, o1) = self.mloc(t.b);
            self.c.lea(ra, x::at(b1, o1 as i32));
            let rb = self.tmp(false);
            let (b2, o2) = self.mloc(t.c);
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
        let ssz = type_bytes(ty, self.cr.ptr);
        let csz: u32 = ast::pick(ssz == 4, 4, 8);
        if t.b != t.c && self.cr.const_of(t.b, &mut kc) && !self.cr.const_of(t.c, &mut kc) && rcw != NOREG && !(self.dies_here(
            t.c,
        ) && want == rcw) && !self.planned(i, t.c, rcw) {
            let rc = self.reg(t.c);
            let rd = self.def(i);
            self.materialize(t.b, rd);
            self.c.cmov(x::invert(cc), csz, rd, rc);
            self.cr.va.index_mut(i as usize).clean = ssz == 4;
            return true;
        }
        if t.b != t.c && (ssz == 4 || ssz == 8) && self.mem_home(t.b) {
            let mv = self.cr.va[self.cr.vx(t.b) as usize];
            let m = x::at(ast::pick(mv.home == H_SLOT, x::RSP, self.fb), mv.off);
            let rd = if rcw != NOREG {
                let rc = self.reg(t.c);
                self.def_from(i, t.c, rc)
            } else {
                let d = self.def(i);
                self.materialize(t.c, d);
                d
            };
            self.c.cmov_rm(cc, ssz, rd, m);
            self.cr.va.index_mut(i as usize).clean = ssz == 4;
            return true;
        }
        // The false side straight into the result's register: a constant or a spilled value takes no
        // register of its own.
        let rb = self.reg(t.b);
        if t.b != t.c && (ssz == 4 || ssz == 8) && self.mem_home(t.c) && (self.dies_here(t.b) || self.planned(
            i,
            t.b,
            rb,
        )) {
            let mv = self.cr.va[self.cr.vx(t.c) as usize];
            let m = x::at(ast::pick(mv.home == H_SLOT, x::RSP, self.fb), mv.off);
            let rd = self.def_from(i, t.b, rb);
            self.c.cmov_rm(x::invert(cc), ssz, rd, m);
            self.cr.va.index_mut(i as usize).clean = ssz == 4;
            return true;
        }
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
                self.c.mov_rr(csz, rd, rb);
            }
            self.c.cmov(x::invert(cc), csz, rd, rk);
            self.cr.va.index_mut(i as usize).clean = ssz == 4;
            return true;
        }
        if t.b == t.c || self.cr.const_of(t.c, &mut kc) || self.cr.va[self.cr.vx(t.c) as usize].reg == NOREG {
            let rd = self.def(i);
            self.materialize(t.c, rd);
            self.c.cmov(cc, csz, rd, rb);
            self.cr.va.index_mut(i as usize).clean = ssz == 4;
            return true;
        }
        // Both in registers: the result takes the register of a side that dies here when that one is
        // wanted, or none is and the result has no home (the true side's with the condition inverted).
        let rc = self.reg(t.c);
        let free = want == NOREG && !self.cr.homed(self.cr.vx(i));
        let dc = self.dies_here(t.c) || self.planned(i, t.c, rc);
        let db = self.dies_here(t.b) || self.planned(i, t.b, rb);
        let tb = db && (want == rb || free && !dc);
        if !tb && !(dc && (want == rc || free)) {
            let rd = self.def(i);
            self.materialize(t.c, rd);
            self.c.cmov(cc, csz, rd, rb);
            self.cr.va.index_mut(i as usize).clean = ssz == 4;
            return true;
        }
        let (s, rs, ro, c1) = if tb {
            (t.b, rb, rc, x::invert(cc))
        } else {
            (t.c, rc, rb, cc)
        };
        let rd = self.def_over(i, s, rs);
        if rd != rs {
            self.c.mov_rr(csz, rd, rs);
        }
        self.c.cmov(c1, csz, rd, ro);
        self.cr.va.index_mut(i as usize).clean = ssz == 4;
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
        if ty != T_I32 && ty != T_I64 || folded || self.cr.pend.inst == self.cr.vx(t.a) && self.cr.pend.inst != NONE || !self.cr.const_of(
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
            gc::load_result_at(self, i, ty, S0, 0);
            return true;
        }
        let mut ngp: u32 = 0;
        let mut nvr: u32 = 0;
        let regs = cc::va_regs(ty, self.cr.ptr, self.cr.vregs, &mut ngp, &mut nvr);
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
        gc::load_result_at(self, i, ty, S0, 0);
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
        let cas_in_rax = op == O_ACAS && (self.cr.pin & bit(x::RAX)) == 0 && {
            let bx = self.cr.vx(t.b);
            self.cr.owner[x::RAX as usize] == bx && !self.cr.live_on(bx) && self.cr.vx(t.a) != bx && self.cr.vx(t.c) != bx
        };
        if cas_in_rax {
            self.cr.lock |= bit(x::RAX);
        } else if op == O_ACAS || rmw_or {
            self.vacate(x::RAX);
        }
        let mut rs: u32 = NONE;
        let mut radd: i64 = 0;
        let m = if rmw_or {
            let (base, off) = self.addr(t.a, t.c as i32);
            x::at(base, off as i32)
        } else {
            self.mem_at(
                t.a,
                if op == O_ACAS {
                    0
                } else {
                    t.c as i32
                },
                &mut rs,
                &mut radd,
            )
        };
        if op == O_ALOAD {
            let rd = self.def(i);
            self.c.load(sz, false, rd, m);
            self.mem_rel(rs, radd);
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
            self.mem_rel(rs, radd);
            return true;
        }
        if op == O_ARMW {
            let r = t.aux >> 4;
            // A sum, difference, and, or or xor whose old value nothing reads: one locked operation on the
            // memory (`lock or [m], 4`), every order's (a locked instruction is a full barrier).
            if r != RMW_XCHG && !self.cr.live_on(self.cr.vx(i)) {
                let alu = switch r {
                    ir::RMW_ADD => x::ADD,
                    ir::RMW_SUB => x::SUB,
                    ir::RMW_AND => x::AND,
                    ir::RMW_OR => x::OR,
                    _ => x::XOR,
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
                self.mem_rel(rs, radd);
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
                self.mem_rel(rs, radd);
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
        let rn = self.reg(t.c);
        if cas_in_rax {
            let bx = self.cr.vx(t.b);
            self.cr.va.index_mut(bx as usize).reg = NOREG;
            self.cr.va.index_mut(bx as usize).dirty = false;
            self.cr.set_owner(x::RAX, NONE);
        } else {
            let re = self.reg(t.b);
            if re != x::RAX {
                self.c.mov_rr(8, x::RAX, re);
            }
        }
        self.c.lock_cmpxchg(sz, rn, m);
        self.mem_rel(rs, radd);
        // The value rax got back is no result: the flag may take rax.
        self.cr.lock &= ~bit(x::RAX);
        self.cond_value(i, x::CC_E, NONE, false);
        return true;
    }
}

// The ALU operation of integer LIR operation `op`.
const fn alu_of(op: u8) u32 {
    return switch op {
        ir::O_ADD => x::ADD,
        ir::O_SUB => x::SUB,
        ir::O_AND => x::AND,
        ir::O_OR => x::OR,
        _ => x::XOR,
    };
}

// The scalar SSE prefix of a double (`d`) or single operation.
const fn fpfx(d: bool) u32 {
    return ast::pick(d, 0xF2, 0xF3);
}

// The SSE opcode of float operation `op` (O_FADD .. O_FDIV).
const fn fop(op: u8) u32 {
    return switch op {
        ir::O_FADD => 0x0F58,
        ir::O_FSUB => 0x0F5C,
        ir::O_FMUL => 0x0F59,
        _ => 0x0F5E,
    };
}

// The bits of a double (`d`) or single.
const fn ast_mask(d: bool) u64 {
    return ast::pick(d, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFF);
}

// ---- Calls and control flow ----

extend Gen {
    // Before a call: every value in a caller-saved register that the call reads, or that lives past a call
    // that comes `back` (not a sibling call, after which no code of the body runs), is in its home, and
    // only the values `keep` (the register arguments' sources) keep their registers, until
    // `forget_caller_saved`.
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

    // Whether a call of package function symbol `s` takes Super-C's own convention (`w64::classify`'s
    // `sc`): under Microsoft x64, a function of the program no C code reaches by name (not an extern
    // binding, not `@export` or `@used`). C reaches the others through `w64::thunks`.
    const fn sc_conv(self: &Self, s: u32) bool {
        return self.win && place::sc_conv(self.cr.p(), s);
    }

    // The float function intrinsic body symbol `s` is (`FF_*`) and its float's bytes: `fabs` and `round` 8,
    // `fabsf` and `roundf` 4; FF_NONE for another.
    const fn float_fn(self: &Self, s: u32) (u8, u32) {
        let p = self.cr.p();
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

    fn sibling(self: &mut Self, i: u32, t: Inst) bool {
        if !gc::sib_shape(self, i, t, true) {
            return false;
        }
        self.cr.tail_ret = i + 1;
        return true;
    }

    fn call(self: &mut Self, i: u32, t: Inst) bool {
        let b = self.cr.b();
        let sig = t.b;
        let np = b.pool[sig as usize];
        let rt = b.pool[sig as usize + 2];
        if self.const_call(i, t) {
            return true;
        }
        if self.cr.tick[i as usize] != 0 {
            if self.avx || self.z512 {
                self.cr.clob = ~0u64 << V0;
                let no_keep = Vector::<u32>::new();
                self.spill_around_call(&no_keep, true);
                self.forget_caller_saved();
            }
            return gc::tick_call(self, i);
        }
        let tpl = if t.op == O_CALL {
            self.cr.intrinsic(t.a)
        } else {
            ""
        };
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
            let sb = ast::pick(d, 0x8000000000000000u64, 0x8000000080000000u64);
            let half = ast::pick(d, 0x3FDFFFFFFFFFFFFFu64, 0x3EFFFFFF3EFFFFFFu64);
            let pfx: u32 = ast::pick(d, 0x66, 0);
            let s = self.tmp(true);
            let ks = self.cr.const_sym("__sc_tab.", [sb, sb]);
            self.c.vload(16, s - V0, x::rip());
            self.reloc_rip(x::R_PC32, ks, 0);
            self.c.sse_rr(pfx, 0x0F54, s - V0, ra - V0);
            let kh = self.cr.const_sym("__sc_tab.", [half, half]);
            self.c.rm(pfx, 0x0F56, false, s - V0, x::rip(), false);
            self.reloc_rip(x::R_PC32, kh, 0);
            self.c.sse_rr(fpfx(d), 0x0F58, s - V0, ra - V0);
            let rd = self.def_over(i, a, ra);
            self.c.sse_rr(0x66, ast::pick(d, 0x0F3A0Bu32, 0x0F3A0A), rd - V0, s - V0);
            self.c.byte(11);
            return true;
        }
        self.call_layout(t);
        self.cr.clob = ~0u64;
        let mut text = String::new();
        if !gc::call_expand(&mut self.cr, t, tpl, &mut text) {
            return false;
        }
        if tpl.len() != 0 {
            self.cr.clob = self.intrin_clob(t, &text);
        } else {
            self.cr.clob = self.call_clob(t);
            self.call_layout(t);
        }
        let addr = if tpl.len() != 0 {
            self.gp_renamed(t, &text, &self.cr.lay)
        } else {
            0u64
        };
        let rreg = if self.cr.lay.ret.kind == ab::L_REG {
            self.cr.lay.parts[self.cr.lay.ret.p0 as usize].reg as u32
        } else {
            NONE
        };
        let (rres, rmov, stepped, chained, to_mask) = gc::call_vrename(
            self,
            i,
            t,
            tpl,
            &mut text,
            false,
            rreg,
            self.valloc,
        );
        let mut late = replace(&mut self.clate, Vector::<u32>::new());
        let mut keep = replace(&mut self.ckeep, Vector::<u32>::new());
        let mut crefmv = replace(&mut self.crefmv, Vector::<bool>::new());
        let resmv = gc::call_collect_keep(self, i, t, tpl.len(), false, &mut late, &mut keep, &mut crefmv);
        let nops = np + ((rt & AGG) != 0) as u32;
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
                    ok = ok && self.cr.p().syms[b.syms[b.insts[v as usize].a as usize] as usize].kind != SK_TLS;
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
        let back = !((t.op == O_CALL || !self.win) && gc::sib_shape(self, i, t, true));
        self.spill_around_call(&keep, back);
        self.ckeep = keep;
        self.cr.lock |= to_mask;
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
            let keep_cs = args & (bit(x::RDI) | bit(x::RSI)) & self.xfix & self.cr.clob;
            self.saves(keep_cs);
            let mut m = keep_cs & self.cr.held;
            while m != 0 {
                let cr = m.trailing_zeros() as u8;
                m &= m - 1;
                let off = self.cr.slot_alloc(16, 16) as i64;
                self.save_reg(cr, off, true);
                saved.push((cr, off));
            }
        }
        for k in 0..np {
            let loc = self.cr.lay.locs[k as usize];
            if loc.kind == ab::L_REF_STACK {
                if self.by_address(t, k) {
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
                let rv = self.cr.va[self.cr.vx(v) as usize].reg;
                let (fr, fb, at) = self.cr.frame_addr(v, x::RSP, self.fb, S1);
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
        let sret_r = self.arg(0);
        gc::call_reg_moves(self, i, t, tpl.len(), false, rmov, rres, resmv, sret_r, ctarget, &late, &crefmv);
        self.clate = late;
        self.crefmv = crefmv;
        gc::call_post_args(self, i, t, rmov, rres, resmv, sret_r, S1);
        let sib = tpl.len() == 0 && self.sibling(i, t);
        if !sib && tpl.len() == 0 && b.tail_call && gc::is_lir_tail_ret(
            b,
            b.blocks[self.cr.lv.def_blk[i as usize] as usize],
            i,
            t,
        ) {
            return self.cr.refuse("tail call in '@tail_call' function cannot lower to a sibling jump");
        }
        let creg = ctarget != NOREG && (self.xfix & bit(ctarget)) == 0;
        if t.op == O_CALLIND && ctarget == NOREG {
            self.materialize(t.a, S1);
        } else if t.op == O_CALLIND && sib && !creg {
            self.c.mov_rr(8, S1, ctarget);
        }
        if (b.pool[sig as usize + 1] & SIG_VARIADIC) != 0 && !self.win {
            self.mov_imm(x::RAX, self.cr.lay.vr_used, 4);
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
            let mut rels = Vector::<asmr::InlRel>::new();
            let mut e = String::new();
            if !asmr::Asm::inline_x64(&text, self.avx, &mut self.c.b, &mut rels, &mut e) {
                self.cr.err.format_into("intrinsic: {}", e.as_str());
                return false;
            }
            self.c.mark_written(self.cr.clob);
            assert(rels.len() == 0, "x64: an intrinsic's instructions name no symbol");
            for k in 0..saved.len() {
                let (cr, off) = saved[k];
                self.save_reg(cr, off, false);
                self.cr.free_slots.push(16u64 << 32 | (off as u32) as u64);
            }
        } else if sib {
            let at = self.c.jmp32();
            let os = if t.op == O_CALL {
                self.cr.osym_of(t.a)
            } else if creg {
                TAIL_REG | ctarget as u32
            } else {
                NONE
            };
            self.cr.tails.push(at as u64 << 32 | os as u64);
            return true;
        } else if t.op == O_CALL {
            let os = self.cr.osym_of(t.a);
            let p = self.cr.p();
            if p.no_plt && !self.win && p.syms[b.syms[t.a as usize] as usize].ext {
                self.has_ind_call = true;
                self.call_clear();
                self.c.rm(0, 0xFF, false, 2, x::rip(), false);
                self.reloc_rip(x::R_GOTPCRELX, os, 0);
            } else {
                self.call_clear();
                let at = self.c.call32();
                self.c.set_last_call(0, self.cr.clob);
                self.cr.rels.push(CRel { at: at, kind: x::R_PLT32, sym: os, addend: -4 });
                if lv::dead_end(p, b, &self.cr.lv, i as usize, &mut self.cr.uses) {
                    self.noret_rels.push(self.cr.rels.len() as u32 - 1);
                }
            }
        } else {
            self.has_ind_call = true;
            self.call_clear();
            self.c.call_r(ast::pick(ctarget == NOREG, S1, ctarget));
        }
        if tpl.len() == 0 {
            self.called = true;
            // Pre-call argument locks/temporaries are dead past the call; clear them before `call_result`
            // locks up to four return registers (`relay_result`).
            self.cr.lock = 0;
            self.cr.tmps = 0;
        }
        gc::call_result(self, i, t, false, rreg, rres, stepped, chained, S1);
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
                off = self.cr.slot_off[self.cr.b().insts[v as usize].a as usize];
            } else {
                self.materialize(v, S1);
            }
        } else {
            let x = self.cr.vx(v);
            if self.cr.lends_home(x, v, self.cr.cur, &self.cr.slot_off) {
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
        if (pt & AGG) == 0 || kd != ab::L_REF_REG && kd != ab::L_REF_STACK || b.pool[l] <= self.cr.p().arg_copy {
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

    fn rt_args(self: &mut Self, vs: []Value) {
        let mut rs: [u8; 4] = [0; 4];
        for k in 0..vs.len() {
            rs[k] = self.arg(k as u32);
        }
        gc::rt_args(self, vs, rs[0..vs.len()], false);
    }

    fn rt_call128(self: &mut Self, i: u32, name: str, xa: Value, ya: Value) bool {
        gc::spill_for_call(self);
        if self.win {
            return self.rt_call128_win(i, name, xa, ya);
        }
        return gc::rt_call128(self, i, name, xa, ya, cc::gp_arg, x::RAX, x::RDX, false);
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
        if self.cr.pend.inst == cx && self.cr.pend.inst != NONE {
            return self.cr.pend.cc;
        }
        if self.cr.btest_x == cx && self.flags_kept() {
            self.keep_flags = true;
            return self.cr.btest_cc;
        }
        if self.ld_folded(v) {
            let lt = self.cr.b().insts[v as usize];
            let mut rs: u32 = NONE;
            let mut radd: i64 = 0;
            let m = self.mem_at(lt.a, lt.c as i32, &mut rs, &mut radd);
            self.c.alu_mi(x::CMP, 1, m, 0);
            self.mem_rel(rs, radd);
            self.keep_flags = true;
            return x::CC_NE;
        }
        if self.mem_home(v) && type_bits(self.cr.vt(v), self.cr.ptr) == 8 {
            let mv = self.cr.va[cx as usize];
            let at = x::at(ast::pick(mv.home == H_SLOT, x::RSP, self.fb), mv.off);
            self.c.alu_mi(x::CMP, 1, at, 0);
            self.keep_flags = true;
            return x::CC_NE;
        }
        let r = self.reg(v);
        let cl = self.cr.va[cx as usize].clean && !self.cr.narrow(v);
        let z = self.zf;
        if z.at == self.c.len() && z.pos == self.cr.pos && z.reg == r && (z.sz == 1 || cl && z.sz == 4) {
            self.keep_flags = true;
            return x::CC_NE;
        }
        let sz = ast::pick(cl, 4u32, 1u32);
        self.c.test_rr(sz, r, r);
        self.keep_flags = true;
        return x::CC_NE;
    }

    // A conditional jump on condition `cc` to block `k`.
    fn cbranch(self: &mut Self, cc: u32, k: u32) {
        self.cr.join_note(k);
        self.adjoin();
        let at = self.c.jcc32(cc);
        self.cr.fix.push(at as u64 << 32 | k as u64);
    }

    // Move the flag-setting comparison past trailing moves/loads/stores so it adjoins the jump,
    // and downgrade any moved `movl $0, %r` (now strictly before the flag-writing compare) to `xorl %r, %r`.
    fn adjoin(self: &mut Self) {
        let n = self.c.len();
        let nj = self.c.jumps.len();
        if n - self.cr.ist > ADJOIN_BYTES || nj != 0 && self.c.jumps[nj - 1] >= self.cr.ist {
            return;
        }
        let mut p = self.cr.ist;
        let mut s0 = NONE;
        let mut sx = XIns { kind: XI_OTHER };
        let mut wr: u64 = 0;
        let mut store = false;
        let mut rip = false;
        let mut lo: i64 = i64::MAX;
        let mut hi: i64 = i64::MIN;
        let mut other = false;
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
        let nr = self.cr.rels.len();
        let ni = self.c.in_at.len();
        if s0 == NONE || sx.kind != XI_CMP || rip || s0 + sx.len == n || (sx.rd & wr) != 0 {
            return;
        }
        if sx.load && store && (other || sx.sp && sx.disp as i64 < hi && lo < sx.disp as i64 + sx.size as i64 || !sx.sp && lo < self.cr.spill_base as i64) {
            return;
        }
        if nr != 0 && self.cr.rels[nr - 1].at >= s0 || ni != 0 && self.c.in_at[ni - 1] >= s0 {
            return;
        }
        let s1 = s0 + sx.len;
        if self.c.rec_ops {
            self.c.rec_flush(n);
        }
        let mut w: [u8; 16] = [0; 16];
        for q in 0..sx.len {
            w[q as usize] = self.c.b[(s0 + q) as usize];
        }
        // Compact `[s1..n)` into `[s0..dst)`, rewriting `movl $0, %r` -> `xorl %r, %r` (now before `sx`).
        let mut rmap: [u32; 257] = [NONE; 257];
        let mut dst = s0;
        let mut q = s1;
        while q < n {
            let xi = x_inst(&self.c.b, q, n);
            if xi.len == 0 {
                break;
            }
            rmap[(q - s1) as usize] = dst;
            let b0 = self.c.b[q as usize];
            if xi.len == 5 && b0 >= 0xB8 && b0 <= 0xBF && self.c.b[(q + 1) as usize] == 0 && self.c.b[(q + 2) as usize] == 0 && self.c.b[(q + 3) as usize] == 0 && self.c.b[(q + 4) as usize] == 0 {
                let r = b0 - 0xB8;
                self.c.b[dst as usize] = 0x31;
                self.c.b[(dst + 1) as usize] = 0xC0 | r << 3 | r;
                dst += 2;
            } else if xi.len == 6 && b0 == 0x41 && self.c.b[(q + 1) as usize] >= 0xB8 && self.c.b[(q + 1) as usize] <= 0xBF && self.c.b[(q + 2) as usize] == 0 && self.c.b[(q + 3) as usize] == 0 && self.c.b[(q + 4) as usize] == 0 && self.c.b[(q + 5) as usize] == 0 {
                let r = self.c.b[(q + 1) as usize] - 0xB8;
                self.c.b[dst as usize] = 0x45;
                self.c.b[(dst + 1) as usize] = 0x31;
                self.c.b[(dst + 2) as usize] = 0xC0 | r << 3 | r;
                dst += 3;
            } else {
                for k in 0..xi.len {
                    self.c.b[(dst + k) as usize] = self.c.b[(q + k) as usize];
                }
                dst += xi.len;
            }
            q += xi.len;
        }
        rmap[(n - s1) as usize] = dst;
        for k in 0..sx.len {
            self.c.b[(dst + k) as usize] = w[k as usize];
        }
        let new_n = dst + sx.len;
        if new_n < n {
            self.c.b.truncate(new_n as usize);
        }
        // Keep `self.c.ops` aligned with the reordered/shrunk tail so `postreg_opt` stays exact without `XOP_UNK`.
        if self.c.rec_ops {
            let nops = self.c.ops.len();
            let mut k0 = nops;
            while k0 > 0 && self.c.ops[k0 - 1].at >= s0 {
                k0 -= 1;
            }
            let mut ok_ops = k0 < nops && self.c.ops[k0].at == s0 && self.c.ops[k0].end == s1;
            if ok_ops {
                for k in k0 + 1..nops {
                    let opk = self.c.ops[k];
                    if opk.at < s1 || opk.end > n || rmap[(opk.at - s1) as usize] == NONE || rmap[(opk.end - s1) as usize] == NONE {
                        ok_ops = false;
                        break;
                    }
                }
            }
            if ok_ops {
                let mut cmp_op = self.c.ops[k0];
                for k in k0 + 1..nops {
                    let mut opk = self.c.ops[k];
                    let old_len = opk.end - opk.at;
                    opk.at = rmap[(opk.at - s1) as usize];
                    opk.end = rmap[(opk.end - s1) as usize];
                    if opk.end - opk.at < old_len {
                        // `movl $0` downgraded to `xorl` writes flags and is no longer flag-pure.
                        opk.fl &= ~x::XOP_PURE;
                    }
                    self.c.ops[k - 1] = opk;
                }
                cmp_op.at = dst;
                cmp_op.end = new_n;
                self.c.ops[nops - 1] = cmp_op;
                self.c.rec_pos = new_n;
            } else {
                self.c.rec_cut(s0);
            }
        }
        if self.c.stack_at != 0xFFFFFFFF && self.c.stack_at > s0 {
            self.c.stack_at = s0;
        }
        if self.c.call_at != 0xFFFFFFFF && self.c.call_at > s0 {
            self.c.call_at = s0;
        }
        if self.c.rbp_at != 0xFFFFFFFF && self.c.rbp_at > s0 {
            self.c.rbp_at = s0;
        }
        if self.cmp_at == s0 {
            self.cmp_at = dst;
        }
        if self.zf.at != NONE && self.zf.at >= s0 {
            self.zf.at = NONE;
        }
        self.mv_end = NONE;
        if self.btest_end == s1 {
            self.btest_end = new_n;
        }
        if self.held_end == s1 {
            self.held_end = new_n;
        }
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
        if !sws::default_unreachable(b, t) {
            self.c.alu_ri(x::CMP, ast::pick(sz == 8, 8u32, 4), S0, (lk.span - 1) as i32);
            self.to_default(x::CC_A, d, &mut stubs);
        }
        if lk.holes != 0 {
            // bt S1, S0 (0F A3): a hole's bit sets the carry.
            self.c.mov_ri(S1, lk.holes);
            self.c.rr(0, 0x0FA3, true, S0, S1, false);
            self.to_default(x::CC_B, d, &mut stubs);
        }
        let k = gc::table_sym(&mut self.cr, &lk);
        self.c.lea(S1, x::rip());
        self.reloc_rip(x::R_PC32, k, 0);
        let tb = b.blocks[to as usize];
        let ni = b.insts.len() as u32;
        for pass in 0..2u32 {
            for q in 0..tb.param_len as u32 {
                let px = ni + tb.param_start + q;
                place::param_home(self, px);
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
        gc::lookup_end(self, to, d, &stubs);
        return true;
    }

    // A dense switch (`sws::switch_span`) of at least TABLE_MIN cases that go elsewhere than the default: the
    // bound test to the default, then a jump through a read-only table of 32-bit offsets from the table, one
    // per entry (clang's): to its case's block, or its moves past the dispatch; an entry no case takes to the
    // default's. `finish` writes the entries as relocations (`jt`). Whether it did.
    fn jump_table(self: &mut Self, t: Inst, r: u8, sz: u32) bool {
        let b = self.cr.b();
        let d = b.switch_edge(t, t.aux);
        let mut es = Vector::<u32>::new();
        let (ok, min, span, cover) = gc::jump_table_plan(b, t, 8 * sz, &mut es);
        if !ok {
            return false;
        }
        self.switch_index(r, sz, min, span);
        // Per edge with moves (the default first), the jumps to land at them.
        let mut ds = Vector::<u32>::new();
        if cover == 0 {
            self.c.alu_ri(x::CMP, ast::pick(sz == 8, 8u32, 4), S0, (span - 1) as i32);
            self.to_default(x::CC_A, d, &mut ds);
        }
        // Compact 1-byte / 2-byte / 4-byte rodata offset table (zero `.rodata` relocations):
        // `lea r11, [rip + tab]; movzx r10d, byte ptr [r11 + r10]; lea r11, [rip + min_off]; add r10, r11; jmp r10`.
        // `finish` upgrades the 5-byte `movzx` in place to 2-byte or 4-byte when the target span exceeds 255 bytes.
        if span >= 16 && span <= 256 && (self.cr.opf & lv::OP_ASM) == 0 {
            let mut zs = Vector::<u8>::new();
            zs.resize_default(span as usize);
            let tk = self.cr.rodata_sym("__sc_tab.", &zs, 0);
            let ro_off = self.cr.obj().syms[tk as usize].off as u32;
            self.c.lea(S1, x::rip());
            let rel_idx = self.cr.rels.len() as u32;
            self.reloc_rip(x::R_PC32, tk, 0);
            let from = self.c.len();
            // movzx r10d, byte ptr [r11 + r10] (5 bytes: 47 0F B6 14 13)
            self.c.byte(0x47);
            self.c.byte(0x0F);
            self.c.byte(0xB6);
            self.c.byte(0x14);
            self.c.byte(0x13);
            // lea r11, [rip + disp32] (7 bytes; disp32 patched in `finish` to `min_off`)
            self.c.lea(S1, x::rip());
            let lea_disp_at = self.c.len() - 4;
            self.c.alu_rr(x::ADD, 8, S0, S1);
            self.c.byte(0x41);
            self.c.byte(0xFF);
            self.c.byte(0xE2);
            let jt_start = self.jt.len() as u32;
            self.cjt.push((jt_start, span, ro_off, from, lea_disp_at, rel_idx));
            let mut cs_edges = Vector::<u32>::new();
            let mut cs_xs = Vector::<u64>::new();
            let mut dx = Vector::<u32>::new();
            for x in 0..span {
                let e = es[x as usize];
                if !self.cr.moves_needed(e) {
                    self.jt.push((NONE, 0, from, b.edge_target(e)));
                } else if e == d {
                    dx.push(x);
                    self.jt.push((NONE, 0, from, 0));
                } else {
                    let mut idx = cs_edges.len();
                    for k in 0..cs_edges.len() {
                        if cs_edges[k] == e {
                            idx = k;
                            break;
                        }
                    }
                    if idx == cs_edges.len() {
                        cs_edges.push(e);
                    }
                    cs_xs.push(x as u64 << 32 | idx as u64);
                    self.jt.push((NONE, 0, from, 0));
                }
            }
            let total = cs_edges.len() + ast::pick(ds.len() + dx.len() != 0, 1usize, 0);
            let mut done: usize = 0;
            if ds.len() + dx.len() != 0 {
                let at = self.c.len();
                for q in 0..ds.len() {
                    self.c.land(ds[q], at);
                }
                for q in 0..dx.len() {
                    self.jt[(jt_start + dx[q]) as usize] = (NONE, 0, from, JT_CODE | at);
                }
                done += 1;
                gc::edge_jump(self, d, done < total);
            }
            for k in 0..cs_edges.len() {
                let at = self.c.len();
                for q in 0..cs_xs.len() {
                    if (cs_xs[q] & 0xFFFFFFFF) as usize == k {
                        let x = (cs_xs[q] >> 32) as u32;
                        self.jt[(jt_start + x) as usize] = (NONE, 0, from, JT_CODE | at);
                    }
                }
                done += 1;
                gc::edge_jump(self, cs_edges[k], done < total);
            }
            return true;
        }
        // lea r11, [rip + table]; movsxd r10, [r11 + 4*r10]; add r10, r11; jmp r10
        let mut zs = Vector::<u8>::new();
        zs.resize_default(4 * span as usize);
        let tk = self.cr.rodata_sym("__sc_tab.", &zs, 2);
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
            gc::edge_jump(self, d, done < total);
        }
        for q in 0..cs.len() {
            let x = (cs[q] >> 32) as u32;
            self.jt.push((tat + 4 * x, tat, from, JT_CODE | self.c.len()));
            let e = cs[q] as u32;
            done += 1;
            gc::edge_jump(self, e, done < total);
        }
        return true;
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
        return self.cr.args_apart(e, o, x::RSP, self.fb);
    }

    // Whether edge `e`'s moves may run before the branch whose other edge is `o`: `early_moves`, or each
    // writes a register home that no argument of `o` is in and that holds its parameter of a later block
    // (`edge_homes`), a value that dies in this block, or a copy (its home elsewhere) that `o`'s target
    // does not keep.
    const fn early_ok(self: &Self, e: u32, o: u32) bool {
        return self.early_moves(e, o) || self.moves_free(e, o, false);
    }

    const fn moves_free(self: &Self, e: u32, o: u32, within: bool) bool {
        return !self.cr.seg_enters(e) && self.cr.homes_free(e, o, within, x::RSP, self.fb);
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
        let us = self.cr.lv.uses_of(self.cr.cur);
        let mut n: u32 = 0;
        for k in 0..us.len() {
            n += (us[k] == v) as u32;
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
        let a = self.cr.lv.ua[self.cr.cur as usize];
        let end = a + self.cr.lv.un[self.cr.cur as usize];
        for k in a..end {
            let v = self.cr.lv.uv[k as usize];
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
        let early = self.cr.lv.late_index(self.cr.lv.order[self.cr.pos as usize], e) == NONE && !self.cr.moves_needed(e) && !(sp == self.cr.pos + 1 && self.cr.continues(
            sp,
        ));
        if early {
            place::spill_live_out(self);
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
            gc::branch2(self, gc::BTest { kind: 0, cc: cc2, reg: 0 }, t.b, t.c);
            return;
        }
        self.c.setcc(cc1, S0);
        let cc2 = self.compare(c2, NONE);
        self.c.setcc(cc2, S1);
        self.c.alu_rr(ast::pick(and, x::AND, x::OR), 1, S0, S1);
        self.keep_flags = true;
        place::spill_live_out(self);
        gc::branch2(self, gc::BTest { kind: 0, cc: x::CC_NE, reg: 0 }, t.b, t.c);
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
        let q = self.cr.pos as usize + 1;
        let k_next = q < self.cr.lv.order.len() && self.cr.lv.order[q] == k && !self.cr.crosses(k);
        if k_next && self.c.len() == at + 4 {
            let _ = self.c.jumps.pop();
            self.cut(at as usize - 2);
            self.cbranch(x::invert(cc), te);
            self.goto(k, false);
        } else {
            self.cr.fix.push(at as u64 << 32 | k as u64);
            self.goto(te, false);
        }
    }

    // rax = the result's pointer: from the register it arrived in (`sret_keep`), else from its slot.
    fn sret_rax(self: &mut Self) {
        if self.sret_keep {
            self.c.mov_rr(8, x::RAX, self.arg(0));
        } else {
            self.c.load(8, false, x::RAX, x::at(x::RSP, self.cr.sret_off as i32));
        }
    }

    // Register `r` = the address of C string `text`.
    fn cstr_addr(self: &mut Self, r: u8, text: str) {
        let os = self.cr.cstr(text);
        self.c.lea(r, x::rip());
        self.reloc_rip(x::R_PC32, os, 0);
    }

    // The stack guard's value into `r`: System V's in the thread block at %fs:0x28, Microsoft x64's (mingw-w64)
    // in `__stack_chk_guard` through the object's address slot.
    fn guard(self: &mut Self, r: u8) {
        if !self.win {
            // mov r, qword fs:[0x28]: an absolute 32-bit address in the fs segment.
            self.c.mark_written(bit(r));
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
        let ri = self.cr.rels.len() as u32;
        self.cr.rels.push(CRel { at: at, kind: x::R_PC32, sym: th, addend: -4 });
        self.noret_rels.push(ri);
    }

    // Call `i` (`t`) of no result in a rare block (a failure path), of 1 to the convention's register
    // count of 32- or 64-bit integer or pointer arguments, each a constant or the address of a symbol
    // `sym_addr` reaches by a RIP-relative `lea` (the arguments `panic_parts` and `panic` pass
    // `__sc_panic_str2` and `__sc_panic_str`): one call of the object's thunk of the callee and those
    // arguments (`const_thunk`), as `panic_text`; the callee returns, if it does, to the site. Whether it
    // did.
    fn const_call(self: &mut Self, i: u32, t: Inst) bool {
        let p = self.cr.p();
        let regs: u32 = ast::pick(self.win, 4u32, 6u32);
        let mut key = String::new();
        if !place::const_call_key(&mut self.cr, i, t, regs, p.pic, &mut key) {
            return false;
        }
        let th = self.const_thunk(t, &key);
        self.cr.clob = self.call_clob(t);
        let none = Vector::<u32>::new();
        self.spill_around_call(&none, true);
        self.forget_caller_saved();
        self.upper_clear();
        let at = self.c.call32();
        self.called = true;
        let ri = self.cr.rels.len() as u32;
        self.cr.rels.push(CRel { at: at, kind: x::R_PC32, sym: th, addend: -4 });
        let b = self.cr.b();
        if lv::dead_end(p, b, &self.cr.lv, i as usize, &mut self.cr.uses) {
            self.noret_rels.push(ri);
        } else {
            let mut am: u64 = 0;
            for k in 0..b.pool[t.b as usize] {
                am |= bit(self.arg(k));
            }
            self.const_rels.push(ri as u64 << 32 | b.syms[t.a as usize] as u64);
            self.const_argm.push(am);
        }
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
        let callee = self.cr.osym_of(t.a);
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
                CRel {
                    at: bs.len() as u32,
                    kind: x::R_PC32,
                    sym: self.cr.osym_of(st.a),
                    addend: (st.b as i32) as i64 - 4,
                },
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
        let sec = self.cr.cold_sec(self.cold_text());
        let o = self.cr.obj();
        let at = o.define(have, sec, 4, bs.len() as u32, ob::SF_FUNC);
        o.put(sec, &bs);
        for q in 0..rl.len() {
            o.reloc(sec, rl[q].kind, at as u32 + rl[q].at, rl[q].sym, rl[q].addend);
        }
        return have;
    }

    /// The tick thunks (`place::TK_PRE_SYM`, `TK_BOTH_SYM`, `TK_PRE_GP_SYM`, `TK_BOTH_GP_SYM`) in the object
    /// that defines `__sc_preempt_check`.
    pub(package) fn tick_thunks(self: &mut Self) {
        let win = self.win;
        let cold = self.cold_text();
        gc::tick_thunks(self.cr.obj(), win, cold, tick_thunk);
    }

    // The object's thunk of the panic with `text` (`__sc_pk.<the message's symbol>`, local, in the cold
    // text), made on its first use: the first argument register = the message (`lea`), then a jump to
    // `__sc_panic`. Its sites call it, 5 bytes each: the jump keeps their return address on the stack, so
    // `__sc_panic`'s caller is the panicking site itself, as with a direct call.
    fn panic_thunk(self: &mut Self, text: str) u32 {
        let os = self.cr.cstr(text);
        let nm = format("__sc_pk.{}", os);
        let cold = self.cold_text();
        let r = self.arg(0);
        let k = self.cr.obj().sym(&nm);
        if self.cr.obj().syms[k as usize].sec != ob::NOSEC {
            return k;
        }
        let sec = self.cr.cold_sec(cold);
        let o = self.cr.obj();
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
            let jr = jmp_reg(ast::pick(os == NONE, S1, os as u8), self.win);
            let n: u32 = ast::pick(jr[0] != 0xFF, 3, 2);
            for k in 0..n {
                self.c.byte(jr[k as usize]);
            }
            return;
        }
        self.c.byte(0xE9);
        let at = self.c.len();
        self.c.d32(0);
        self.cr.rels.push(CRel { at: at, kind: x::R_PLT32, sym: os, addend: -4 });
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
    fn epi_reached(self: &Self, sw: bool, ra: u32, body_n: u32, short: bool, thru: &mut Map<u32, u32>) bool {
        for q in 0..self.cr.epi.len() {
            if !(sw && self.cr.epi[q] < ra) && !short {
                return true;
            }
        }
        thru.clear();
        for q in 0..self.cr.fix.len() {
            let at = (self.cr.fix[q] >> 32) as u32;
            if self.c.b[at as usize - 1] == 0xE9 {
                thru.insert(at - 1, self.cr.blk_at[(self.cr.fix[q] as u32) as usize]);
            }
        }
        for q in 0..self.cr.fix.len() + self.jt.len() {
            let (at, k) = self.branch_of(q);
            if sw && at < ra || k == NONE {
                continue;
            }
            let mut to = self.cr.blk_at[k as usize];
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
        if q < self.cr.fix.len() {
            return ((self.cr.fix[q] >> 32) as u32, self.cr.fix[q] as u32);
        }
        let (_, _, from, to) = self.jt[q - self.cr.fix.len()];
        return (from, ast::pick((to & JT_CODE) != 0, NONE, to));
    }

    // Whether general register `r` still holds value index `x`, which the one edge into the current block
    // moved out of it: no instruction ran since the block started (`left`).
    const fn left_in(self: &Self, x: u32, r: u8) bool {
        return r < 16 && self.c.len() == self.cr.arr_at && self.cr.lv.def_blk[self.cr.cur as usize] == self.cr.arr_blk && self.cr.arrived[r as usize] == x;
    }

    const fn fix_target(self: &Self, disp_at: u32) u32 {
        let mut lo: usize = 0;
        let mut hi = self.cr.fix.len();
        while lo < hi {
            let mid = lo + (hi - lo >> 1);
            let k = (self.cr.fix[mid] >> 32) as u32;
            if k < disp_at {
                lo = mid + 1;
            } else if k > disp_at {
                hi = mid;
            } else {
                return self.cr.fix[mid] as u32;
            }
        }
        return NONE;
    }

    const fn epi_has(self: &Self, disp_at: u32) bool {
        let mut lo: usize = 0;
        let mut hi = self.cr.epi.len();
        while lo < hi {
            let mid = lo + (hi - lo >> 1);
            let k = self.cr.epi[mid];
            if k < disp_at {
                lo = mid + 1;
            } else if k > disp_at {
                hi = mid;
            } else {
                return true;
            }
        }
        return false;
    }

    const fn tail_has(self: &Self, disp_at: u32) bool {
        let mut lo: usize = 0;
        let mut hi = self.cr.tails.len();
        while lo < hi {
            let mid = lo + (hi - lo >> 1);
            let k = (self.cr.tails[mid] >> 32) as u32;
            if k < disp_at {
                lo = mid + 1;
            } else if k > disp_at {
                hi = mid;
            } else {
                return true;
            }
        }
        return false;
    }

    // Release-only (`opt >= 2`) post-RA CFG register & spill-slot pass via shared `codegen::postreg::solve`.
    // Runs before `finish()` using equal-or-shorter in-place patches + multi-byte NOPs so byte offsets,
    // fixups, jump tables, and relocations remain invariant, while shrinking `cr.csr` and `cr.spill_top`.
    fn postreg_opt(self: &mut Self) {
        if (self.cr.opf & (lv::OP_ASM | lv::OP_VASTART)) != 0 || self.cr.shrink {
            return;
        }
        let code_len = self.c.len();
        self.c.rec_flush(code_len);
        let mut n = self.c.ops.len();
        if n < 2 {
            return;
        }

        // Step 0: O(1)/linear SP-safety scan and fast-path skip when no spills or copies exist.
        // Include non-escaped local stack slots below `spill_base` via shared `gc::postreg_slot_window`.
        let orig_lo = self.cr.spill_base as i32;
        let orig_hi = (self.cr.spill_base + self.cr.spill_top) as i32;
        let (win_lo, win_hi, pre_bad) = gc::postreg_slot_window(
            self,
            self.out_size,
            self.cr.canary,
            self.save_off,
            self.cr.sret_off,
        );
        let lo = win_lo;
        let mut hi = win_hi;
        let mut sp_ok = !self.pm && win_hi > win_lo;
        let mut full_spill_range = sp_ok && self.cr.spill_top != 0 && orig_lo >= lo && orig_hi <= hi;
        let mut spill_mask: u64 = 0;
        if full_spill_range {
            let s0 = (orig_lo - lo >> 3) as u64;
            let cnt = (orig_hi - orig_lo + 7 >> 3) as u64;
            spill_mask = if cnt >= 64 {
                ~0u64 << s0
            } else if cnt != 0 {
                (1u64 << cnt) - 1 << s0
            } else {
                0u64
            };
        }
        let mut has_spills = false;
        let mut has_copies = false;
        let mut has_unk = false;
        let mut bad_slots: u64 = pre_bad;
        let mut local_sz: [u8; 64] = [0; 64];

        for i in 0..n {
            let op = self.c.ops[i];
            if (op.fl & x::XOP_UNK) != 0 {
                has_unk = true;
            }
            if (op.fl & (x::XOP_COPY | x::XOP_PURE)) != 0 {
                has_copies = true;
            }
            if sp_ok {
                if (op.wr & bit(x::RSP)) != 0 {
                    sp_ok = false;
                } else if (op.fl & x::XOP_SP_ADDR) != 0 {
                    if op.disp == i32::MIN {
                        sp_ok = false;
                    } else if op.disp >= lo && op.disp < hi {
                        if op.disp >= orig_lo {
                            hi = op.disp & ~7i32;
                            full_spill_range = false;
                            if hi <= lo {
                                sp_ok = false;
                            }
                        } else {
                            let sb = 1u64 << (op.disp - lo >> 3) as u64;
                            if (pre_bad & sb) == 0 {
                                sp_ok = false;
                            }
                        }
                    }
                } else if (op.rd & bit(x::RSP)) != 0 && (op.fl & (x::XOP_SP_LD | x::XOP_SP_ST)) == 0 {
                    sp_ok = false;
                }
            }
        }
        if sp_ok {
            for i in 0..n {
                let op = self.c.ops[i];
                if (op.fl & (x::XOP_SP_LD | x::XOP_SP_ST)) == 0 {
                    continue;
                }
                let sz = op.width as i32;
                let d = op.disp;
                if d < lo && d + sz > lo || d < hi && d + sz > hi {
                    sp_ok = false;
                    break;
                }
                if d >= lo && d < hi {
                    has_spills = true;
                    let sm = x64_spill_mask(d, sz, lo, hi);
                    let rmw = (op.fl & (x::XOP_SP_LD | x::XOP_SP_ST)) == (x::XOP_SP_LD | x::XOP_SP_ST);
                    if (d - lo & 7) != 0 || op.reg >= 64 || sz > 16 || rmw {
                        bad_slots |= sm;
                    } else if d < orig_lo {
                        let s = (d - lo >> 3) as usize;
                        if local_sz[s] == 0 {
                            local_sz[s] = op.width;
                        } else if local_sz[s] != op.width {
                            bad_slots |= sm;
                        }
                        if sz == 16 && s + 1 < 64 {
                            if local_sz[s + 1] == 0 {
                                local_sz[s + 1] = 16;
                            } else if local_sz[s + 1] != 16 {
                                bad_slots |= sm;
                            }
                        }
                    }
                }
            }
        }
        if !sp_ok {
            has_spills = false;
            full_spill_range = false;
        }
        // O(1) fast-path skip when there are neither spills nor copies (still shrink unused CSR if clean).
        if !has_spills && !has_copies {
            if !self.pm && !has_unk && self.cr.csr != 0 {
                let mut used: u64 = 0;
                for i in 0..n {
                    used |= self.c.ops[i].rd | self.c.ops[i].wr;
                }
                if self.fb != x::IN {
                    used |= bit(x::RBP);
                }
                self.cr.csr &= used & (self.xfix | self.vsave());
            }
            if sp_ok && !has_unk && full_spill_range && (bad_slots & spill_mask) == 0 && self.cr.canary < 0 && self.cr.spill_top != 0 {
                self.cr.spill_top = 0;
            }
            return;
        }

        // Step 1: Collect exact CFG leader byte offsets and map them onto `self.c.ops`.
        self.p_leads.truncate(0);
        self.p_leads.push(0);
        for k in 0..self.cr.blk_at.len() {
            let at = self.cr.blk_at[k];
            if at != NONE && at < code_len {
                self.p_leads.push(at);
            }
        }
        for q in 0..self.jt.len() {
            let to = self.jt[q].3;
            let at = if (to & JT_CODE) != 0 {
                to & ~JT_CODE
            } else if to as usize < self.cr.blk_at.len() {
                self.cr.blk_at[to as usize]
            } else {
                NONE
            };
            if at != NONE && at < code_len {
                self.p_leads.push(at);
            }
        }
        for i in 0..n {
            let op = self.c.ops[i];
            if (op.fl & (x::XOP_JMP | x::XOP_JCC | x::XOP_RET | x::XOP_NORET)) != 0 {
                if i + 1 < n {
                    self.p_leads.push(self.c.ops[i + 1].at);
                }
                if (op.fl & x::XOP_JBACK) != 0 {
                    let tgt = op.disp as u32;
                    if tgt < code_len {
                        self.p_leads.push(tgt);
                    }
                } else if (op.fl & (x::XOP_JMP | x::XOP_JCC)) != 0 {
                    let dat = op.disp as u32;
                    let fk = self.fix_target(dat);
                    if fk != NONE {
                        if fk as usize < self.cr.blk_at.len() {
                            let tat = self.cr.blk_at[fk as usize];
                            if tat != NONE && tat < code_len {
                                self.p_leads.push(tat);
                            }
                        }
                    } else if !self.epi_has(dat) && !self.tail_has(dat) {
                        let d32 = x::read32(&self.c.b, dat) as i32;
                        if d32 != 0 {
                            let tgt = (dat as i64 + 4 + d32 as i64) as u32;
                            if tgt < code_len {
                                self.p_leads.push(tgt);
                            }
                        }
                    }
                }
            }
        }
        self.p_leads.sort();
        let mut nl: usize = 0;
        for q in 0..self.p_leads.len() {
            let v = self.p_leads[q];
            if nl == 0 || self.p_leads[nl - 1] != v {
                self.p_leads[nl] = v;
                nl += 1;
            }
        }
        self.p_leads.truncate(nl);
        let mut need_split = false;
        for b in 0..nl {
            if x64_find_op(&self.c.ops, self.p_leads[b]) == NONE {
                need_split = true;
                break;
            }
        }
        if need_split {
            let mut split_ops = Vector::<x::XOp>::new();
            split_ops.reserve(n + nl);
            let mut li: usize = 0;
            let mut ok_split = true;
            for i in 0..n {
                let mut cur = self.c.ops[i];
                while li < nl && self.p_leads[li] <= cur.at {
                    li += 1;
                }
                while li < nl && self.p_leads[li] < cur.end {
                    if (cur.fl & x::XOP_UNK) == 0 {
                        ok_split = false;
                        break;
                    }
                    let cut = self.p_leads[li];
                    let mut head = cur;
                    head.end = cut;
                    split_ops.push(head);
                    cur.at = cut;
                    li += 1;
                }
                if !ok_split {
                    break;
                }
                split_ops.push(cur);
            }
            if !ok_split {
                return;
            }
            self.c.ops = split_ops;
            n = self.c.ops.len();
        }
        self.p_lead_op.truncate(0);
        self.p_lead_op.reserve(nl);
        for b in 0..nl {
            let idx = x64_find_op(&self.c.ops, self.p_leads[b]);
            if idx == NONE {
                return;
            }
            self.p_lead_op.push(idx);
        }

        // Step 2: Populate shared `postreg::PostBuf` blocks and ISA-neutral `RegOp`s.
        self.post.clear();
        self.post.blocks.reserve(nl);
        let has_jt = self.jt.len() != 0;
        for b in 0..nl {
            let blo = self.p_lead_op[b];
            let bhi = if b + 1 < nl {
                self.p_lead_op[b + 1]
            } else {
                n as u32
            };
            let last = self.c.ops[bhi as usize - 1];
            let mut term: u8 = pr::TERM_FALL;
            let mut succ0: u32 = pr::NONE;
            if (last.fl & x::XOP_NORET) != 0 {
                term = pr::TERM_NORET;
            } else if (last.fl & x::XOP_RET) != 0 {
                term = pr::TERM_RET;
            } else if (last.fl & x::XOP_JMP) != 0 {
                let dat = last.disp as u32;
                if self.epi_has(dat) || self.tail_has(dat) {
                    term = pr::TERM_RET;
                } else {
                    term = pr::TERM_JMP;
                    let fk = self.fix_target(dat);
                    let mut tgt: u32 = NONE;
                    if fk != NONE && fk as usize < self.cr.blk_at.len() {
                        tgt = self.cr.blk_at[fk as usize];
                    } else {
                        let d32 = x::read32(&self.c.b, dat) as i32;
                        if d32 != 0 {
                            tgt = (dat as i64 + 4 + d32 as i64) as u32;
                        }
                    }
                    if tgt == code_len {
                        succ0 = pr::NONE;
                    } else if tgt < code_len {
                        let tb = x64_find_u32(&self.p_leads, tgt);
                        succ0 = ast::pick(tb != NONE, tb, nl as u32);
                    } else {
                        succ0 = nl as u32;
                    }
                }
            } else if (last.fl & x::XOP_JCC) != 0 {
                term = pr::TERM_COND;
                let mut tgt: u32 = NONE;
                if (last.fl & x::XOP_JBACK) != 0 {
                    tgt = last.disp as u32;
                } else {
                    let dat = last.disp as u32;
                    let fk = self.fix_target(dat);
                    if fk != NONE && fk as usize < self.cr.blk_at.len() {
                        tgt = self.cr.blk_at[fk as usize];
                    } else if self.epi_has(dat) {
                        tgt = code_len;
                    } else {
                        let d32 = x::read32(&self.c.b, dat) as i32;
                        if d32 != 0 {
                            tgt = (dat as i64 + 4 + d32 as i64) as u32;
                        }
                    }
                }
                if tgt == code_len {
                    succ0 = pr::NONE;
                } else if tgt < code_len {
                    let tb = x64_find_u32(&self.p_leads, tgt);
                    succ0 = ast::pick(tb != NONE, tb, nl as u32);
                } else {
                    succ0 = nl as u32;
                }
            } else if has_jt && (last.fl & x::XOP_UNK) != 0 {
                term = pr::TERM_IND;
                succ0 = pr::NONE;
            }
            self.post.blocks.push(
                pr::CfgBlock {
                    lo: blo,
                    hi: bhi,
                    succ0: succ0,
                    succ1: pr::NONE,
                    term: term,
                    ind_entry: has_jt && b != 0,
                },
            );
        }

        let z512_cs = ast::pick(self.z512, 0xFFFF00000000u64, 0u64);
        let caller_saved = ast::pick(self.win, 0x003F0F07u64, 0xFFFF0FC7u64) | z512_cs;
        let call_rd = ast::pick(self.win, 0x000F0307u64, 0x00FF03C7u64) | bit(x::RSP) | bit(x::RBP);
        let rl = self.cr.self_lay.ret;
        let mut ret_live: u64 = bit(x::RSP) | ast::pick(self.fb != x::IN, bit(x::RBP), 0u64);
        if rl.kind == ab::L_REG {
            for q in 0..rl.n as u32 {
                ret_live |= bit(preg(self.cr.self_lay.parts[(rl.p0 + q) as usize]));
            }
        } else if rl.kind != ab::L_NONE {
            ret_live |= bit(x::RAX) | bit(x::RDX) | bit(V0) | bit(V0 + 1);
        }

        self.post.ops.reserve(n);
        let nrels = self.cr.rels.len();
        let mut rel_of_op = Vector::<u32>::new();
        let mut mat_cnt: u32 = 0;
        self.post.mat_key.resize_default(n);
        self.post.mat_cost.resize_default(n);
        self.post.mat_span.resize_default(n);
        if nrels != 0 {
            fill(&mut rel_of_op, n, NONE);
        }
        for i in 0..n {
            let op = self.c.ops[i];
            let mut rfl: u16 = 0;
            let mut rd: u64 = op.rd;
            let mut wr: u64 = op.wr;
            let mut clob: u64 = 0;
            let mut smask: u64 = 0;
            let mut slot: i16 = pr::NO_SLOT;
            let mut reg: u8 = pr::NO_REG;
            let mut src: u8 = pr::NO_REG;
            let width: u8 = op.width;
            if (op.fl & x::XOP_UNK) != 0 {
                rfl = pr::RF_UNKNOWN_MEM | pr::RF_PIN;
                rd = x::XALL_REGS;
                wr = 0;
            } else if (op.fl & x::XOP_NORET) != 0 {
                rfl = pr::RF_NORET;
                wr = 0;
            } else if (op.fl & x::XOP_RET) != 0 {
                rfl = pr::RF_RET;
                rd = 0;
                wr = 0;
            } else if (op.fl & x::XOP_JMP) != 0 && self.tail_has(op.disp as u32) {
                rfl = pr::RF_RET;
                rd = x::XALL_REGS;
                wr = 0;
            } else if (op.fl & x::XOP_CALL) != 0 {
                rfl = pr::RF_CALL;
                rd |= call_rd;
                wr = 0;
                if op.clob == ~0u64 {
                    // Unannotated call (e.g. runtime helper/thunk): preserve caller-saved regs in
                    // backward liveness (`rd`) while still blocking forwarding/promotion (`clob`).
                    rd |= caller_saved;
                    clob = caller_saved;
                } else {
                    clob = op.clob & caller_saved;
                }
            } else if sp_ok && (op.fl & (x::XOP_SP_LD | x::XOP_SP_ST)) != 0 && op.disp >= lo && op.disp < hi {
                smask = x64_spill_mask(op.disp, op.width, lo, hi);
                if (op.fl & x::XOP_SP_LD) != 0 {
                    rfl |= pr::RF_SPILL_LD;
                }
                if (op.fl & x::XOP_SP_ST) != 0 {
                    rfl |= pr::RF_SPILL_ST;
                }
                let is_fp = (op.fl & x::XOP_FP) != 0;
                if is_fp {
                    rfl |= pr::RF_FP;
                }
                if (op.disp - lo & 7) == 0 && (op.width <= 8 || op.width == 16 && is_fp) {
                    slot = (op.disp - lo >> 3) as i16;
                    reg = op.reg;
                    let rmw = (op.fl & (x::XOP_SP_LD | x::XOP_SP_ST)) == (x::XOP_SP_LD | x::XOP_SP_ST);
                    if !rmw && (smask & bad_slots) == 0 && op.reg < 64 {
                        if (op.fl & x::XOP_SP_LD) != 0 && op.reg != x::RSP && !(self.fb != x::IN && op.reg == x::RBP) {
                            rfl |= pr::RF_PURE;
                        }
                        if !is_fp && (op.fl & x::XOP_SX) == 0 && (op.width == 4 || op.width == 8) {
                            rfl |= pr::RF_FWD_OK | pr::RF_PROMOTE_OK;
                        } else if is_fp && (op.width == 8 || op.width == 16 || self.c.vex && op.width == 4 && op.disp >= orig_lo) {
                            rfl |= pr::RF_FWD_OK | pr::RF_PROMOTE_OK;
                        }
                    }
                }
            } else if (op.fl & x::XOP_COPY) != 0 {
                let is_fp = (op.fl & x::XOP_FP) != 0;
                rfl = pr::RF_COPY;
                if (op.fl & x::XOP_PURE) != 0 {
                    rfl |= pr::RF_PURE;
                }
                if is_fp {
                    rfl |= pr::RF_FP;
                }
                if !is_fp && op.width == 8 || is_fp && op.width == 16 {
                    rfl |= pr::RF_FULL_COPY;
                }
                reg = op.reg;
                src = op.src;
                if op.reg == x::RSP || self.fb != x::IN && op.reg == x::RBP {
                    rfl |= pr::RF_PIN;
                }
            } else if (op.fl & x::XOP_PURE) != 0 && op.wr != 0 && op.reg != x::RSP && !(self.fb != x::IN && op.reg == x::RBP) {
                reg = op.reg;
                // Check if this pure op contains any relocation (e.g. `lea r64, [rip + sym]`).
                let mut hit_rel = NONE;
                let mut rel_cnt: u32 = 0;
                for q in 0..nrels {
                    let rat = self.cr.rels[q].at;
                    if rat >= op.at && rat < op.end {
                        hit_rel = q as u32;
                        rel_cnt += 1;
                    }
                }
                if rel_cnt == 0 {
                    rfl = pr::RF_PURE;
                    if op.rd == 0 && op.reg < 16 {
                        let (mok, mval, mcost) = x64_decode_mov_imm(&self.c.b, op.at, op.end, op.reg);
                        if mok {
                            rfl |= pr::RF_MAT;
                            self.post.mat_key[i] = pr::mat_const_key(mval);
                            self.post.mat_cost[i] = mcost;
                            self.post.mat_span[i] = 1;
                            mat_cnt += 1;
                        }
                    }
                } else if rel_cnt == 1 && op.rd == 0 && op.reg < 16 && op.end - op.at == 7 {
                    let r = self.cr.rels[hit_rel as usize];
                    let b0 = self.c.b[op.at as usize];
                    let b1 = self.c.b[op.at as usize + 1];
                    let b2 = self.c.b[op.at as usize + 2];
                    let want_rex = if op.reg >= 8 {
                        0x4Cu8
                    } else {
                        0x48u8
                    };
                    let mut is_cjt_rel = false;
                    for ci in 0..self.cjt.len() {
                        if self.cjt[ci].5 == hit_rel {
                            is_cjt_rel = true;
                            break;
                        }
                    }
                    if !is_cjt_rel && r.kind == x::R_PC32 && r.at == op.at + 3 && b0 == want_rex && b1 == 0x8D && b2 == ((op.reg & 7) << 3 | 5) {
                        rfl = pr::RF_MAT;
                        self.post.mat_key[i] = pr::mat_sym_key(r.sym, r.addend);
                        self.post.mat_cost[i] = 2;
                        self.post.mat_span[i] = 1;
                        rel_of_op[i] = hit_rel;
                        mat_cnt += 1;
                    } else {
                        rfl = pr::RF_PIN;
                    }
                } else {
                    rfl = pr::RF_PIN;
                }
            }
            self.post.ops.push(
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

        let gp_pool = (self.xalloc | self.xfix | bit(x::R10) | bit(x::R11)) & ~(bit(x::RSP) | ast::pick(
            self.fb != x::IN,
            bit(x::RBP),
            0u64,
        ));
        let fp_pool = (self.valloc | self.vfix) & 0xFFFF0000u64;
        let cfg = pr::Cfg {
            all_regs: x::XALL_REGS,
            ret_live: ret_live,
            gp_promo_pool: gp_pool,
            fp_promo_pool: fp_pool,
            fp16_call_clob: 0u64,
            caller_saved: caller_saved,
            saved_csr: self.cr.csr & (self.xfix | self.vsave()),
            avoid_mask: self.cr.lv.avoid,
            bad_slots: bad_slots,
            has_spills: has_spills,
            has_copies: has_copies,
            has_mats: mat_cnt >= 2,
            want_liveness: true,
            allow_promote: sp_ok && has_spills,
            allow_dead_pure: true,
        };
        let allow_new_csr = !self.pm && !has_unk && !self.cr.shrink;
        let solved = pr::solve_with_new_csr(&mut self.post, cfg, allow_new_csr);
        let mut unapplied = false;
        let mut promo_regs: u64 = 0;
        let mut enc: [u8; 8] = [0; 8];
        let mut drop_rel = Vector::<bool>::new();
        let mut any_drop_rel = false;
        if solved {
            for i in 0..n {
                let a_k = self.post.act[i];
                if a_k == pr::ACT_NONE {
                    continue;
                }
                let op = self.c.ops[i];
                if a_k == pr::ACT_DEL {
                    self.c.patch_nop(op.at, op.end);
                    if nrels != 0 && rel_of_op[i] != NONE {
                        if drop_rel.len() == 0 {
                            fill(&mut drop_rel, nrels, false);
                        }
                        drop_rel[rel_of_op[i] as usize] = true;
                        any_drop_rel = true;
                    }
                } else if a_k == pr::ACT_CSE_MAT {
                    let rk = self.post.act_reg[i];
                    if rk < 16 && op.reg < 16 {
                        if rk == op.reg {
                            self.c.patch_nop(op.at, op.end);
                            if nrels != 0 && rel_of_op[i] != NONE {
                                if drop_rel.len() == 0 {
                                    fill(&mut drop_rel, nrels, false);
                                }
                                drop_rel[rel_of_op[i] as usize] = true;
                                any_drop_rel = true;
                            }
                        } else {
                            let el = encode_mov_rr(&mut enc, 8, op.reg, rk);
                            if self.c.patch_bytes(op.at, op.end, enc[0..el]) {
                                if nrels != 0 && rel_of_op[i] != NONE {
                                    if drop_rel.len() == 0 {
                                        fill(&mut drop_rel, nrels, false);
                                    }
                                    drop_rel[rel_of_op[i] as usize] = true;
                                    any_drop_rel = true;
                                }
                            } else {
                                unapplied = true;
                            }
                        }
                    } else {
                        unapplied = true;
                    }
                } else if a_k == pr::ACT_FWD_ST || a_k == pr::ACT_FWD_LD {
                    let cur = self.post.act_reg[i];
                    let is_fp = (op.fl & x::XOP_FP) != 0;
                    if !is_fp && cur < 16 && op.reg < 16 {
                        if op.reg == cur && (op.width == 8 || a_k == pr::ACT_FWD_LD) {
                            self.c.patch_nop(op.at, op.end);
                        } else {
                            let el = encode_mov_rr(&mut enc, op.width, op.reg, cur);
                            if !self.c.patch_bytes(op.at, op.end, enc[0..el]) {
                                unapplied = true;
                            }
                        }
                    } else if is_fp && cur >= 16 && cur < 32 && op.reg >= 16 && op.reg < 32 {
                        if op.reg == cur && (op.width == 16 || a_k == pr::ACT_FWD_LD) {
                            self.c.patch_nop(op.at, op.end);
                        } else {
                            let el = if self.c.vex {
                                if op.width == 8 {
                                    encode_vmovq(&mut enc, op.reg - 16, cur - 16)
                                } else {
                                    encode_vmovaps(&mut enc, op.reg - 16, cur - 16)
                                }
                            } else if op.width == 16 {
                                encode_movaps(&mut enc, op.reg - 16, cur - 16)
                            } else {
                                encode_movq(&mut enc, op.reg - 16, cur - 16)
                            };
                            if !self.c.patch_bytes(op.at, op.end, enc[0..el]) {
                                unapplied = true;
                            }
                        }
                    } else {
                        unapplied = true;
                    }
                } else if a_k == pr::ACT_PROMO_ST {
                    let rk = self.post.act_reg[i];
                    let is_fp = (op.fl & x::XOP_FP) != 0;
                    if !is_fp && rk < 16 && op.reg < 16 {
                        if op.width == 8 && rk == op.reg {
                            self.c.patch_nop(op.at, op.end);
                            promo_regs |= 1u64 << rk as u64;
                        } else {
                            let el = encode_mov_rr(&mut enc, op.width, rk, op.reg);
                            if self.c.patch_bytes(op.at, op.end, enc[0..el]) {
                                self.c.mark_written(1u64 << rk as u64);
                                promo_regs |= 1u64 << rk as u64;
                            } else {
                                unapplied = true;
                            }
                        }
                    } else if is_fp && rk >= 16 && rk < 32 && op.reg >= 16 && op.reg < 32 {
                        if op.width == 16 && rk == op.reg {
                            self.c.patch_nop(op.at, op.end);
                            promo_regs |= 1u64 << rk as u64;
                        } else {
                            let el = if self.c.vex {
                                if op.width == 8 {
                                    encode_vmovq(&mut enc, rk - 16, op.reg - 16)
                                } else {
                                    encode_vmovaps(&mut enc, rk - 16, op.reg - 16)
                                }
                            } else if op.width == 16 {
                                encode_movaps(&mut enc, rk - 16, op.reg - 16)
                            } else {
                                encode_movq(&mut enc, rk - 16, op.reg - 16)
                            };
                            if self.c.patch_bytes(op.at, op.end, enc[0..el]) {
                                self.c.mark_written(1u64 << rk as u64);
                                promo_regs |= 1u64 << rk as u64;
                            } else {
                                unapplied = true;
                            }
                        }
                    } else {
                        unapplied = true;
                    }
                } else if a_k == pr::ACT_PROMO_LD {
                    let rk = self.post.act_reg[i];
                    let is_fp = (op.fl & x::XOP_FP) != 0;
                    if !is_fp && rk < 16 && op.reg < 16 {
                        if op.width == 8 && op.reg == rk {
                            self.c.patch_nop(op.at, op.end);
                            promo_regs |= 1u64 << rk as u64;
                        } else {
                            let el = encode_mov_rr(&mut enc, op.width, op.reg, rk);
                            if self.c.patch_bytes(op.at, op.end, enc[0..el]) {
                                promo_regs |= 1u64 << rk as u64;
                            } else {
                                unapplied = true;
                            }
                        }
                    } else if is_fp && rk >= 16 && rk < 32 && op.reg >= 16 && op.reg < 32 {
                        if op.width == 16 && op.reg == rk {
                            self.c.patch_nop(op.at, op.end);
                            promo_regs |= 1u64 << rk as u64;
                        } else {
                            let el = if self.c.vex {
                                if op.width == 8 {
                                    encode_vmovq(&mut enc, op.reg - 16, rk - 16)
                                } else {
                                    encode_vmovaps(&mut enc, op.reg - 16, rk - 16)
                                }
                            } else if op.width == 16 {
                                encode_movaps(&mut enc, op.reg - 16, rk - 16)
                            } else {
                                encode_movq(&mut enc, op.reg - 16, rk - 16)
                            };
                            if self.c.patch_bytes(op.at, op.end, enc[0..el]) {
                                promo_regs |= 1u64 << rk as u64;
                            } else {
                                unapplied = true;
                            }
                        }
                    } else {
                        unapplied = true;
                    }
                }
            }
            if any_drop_rel {
                let mut rel_remap = Vector::<u32>::new();
                fill(&mut rel_remap, nrels, NONE);
                let mut wr: usize = 0;
                for q in 0..nrels {
                    if !drop_rel[q] {
                        rel_remap[q] = wr as u32;
                        self.cr.rels[wr] = self.cr.rels[q];
                        wr += 1;
                    }
                }
                self.cr.rels.truncate(wr);
                for ci in 0..self.cjt.len() {
                    let oq = self.cjt[ci].5 as usize;
                    if oq < rel_remap.len() && rel_remap[oq] != NONE {
                        self.cjt.index_mut(ci).5 = rel_remap[oq];
                    }
                }
                let mut nw: usize = 0;
                for q in 0..self.noret_rels.len() {
                    let oq = self.noret_rels[q] as usize;
                    if oq < rel_remap.len() && rel_remap[oq] != NONE {
                        self.noret_rels[nw] = rel_remap[oq];
                        nw += 1;
                    }
                }
                self.noret_rels.truncate(nw);
                let mut cw: usize = 0;
                for q in 0..self.const_rels.len() {
                    let oq = (self.const_rels[q] >> 32) as usize;
                    if oq < rel_remap.len() && rel_remap[oq] != NONE {
                        self.const_rels[cw] = rel_remap[oq] as u64 << 32 | self.const_rels[q] & 0xFFFFFFFF;
                        self.const_argm[cw] = self.const_argm[q];
                        cw += 1;
                    }
                }
                self.const_rels.truncate(cw);
                self.const_argm.truncate(cw);
            }
        }
        self.cr.csr |= promo_regs & (self.xfix | self.vsave());
        if !self.pm && !has_unk && !unapplied {
            let mut used = self.post.used_regs | promo_regs;
            if self.fb != x::IN {
                used |= bit(x::RBP);
            }
            self.cr.csr &= used & (self.xfix | self.vsave());
            if sp_ok && full_spill_range && (bad_slots & spill_mask) == 0 && self.cr.canary < 0 && self.cr.spill_top != 0 {
                let mut live_sp = self.post.live_slots & spill_mask;
                if live_sp == 0 {
                    self.cr.spill_top = 0;
                } else if !self.cr.shrink && self.fb == x::IN {
                    let mut link_next: u64 = 0;
                    let mut align16: u64 = 0;
                    let mut can_compact = true;
                    for i in 0..n {
                        if (self.post.ops[i].fl & pr::RF_DEAD) != 0 || self.post.act[i] != pr::ACT_NONE {
                            continue;
                        }
                        let op = self.c.ops[i];
                        if (op.fl & (x::XOP_SP_LD | x::XOP_SP_ST)) == 0 {
                            continue;
                        }
                        let sz = op.width as i32;
                        let d = op.disp;
                        if d + sz > orig_lo && d < orig_hi {
                            if d < orig_lo || d + sz > orig_hi || (d - lo & 7) != 0 || sz <= 0 || sz > 16 {
                                can_compact = false;
                                break;
                            }
                            live_sp |= x64_spill_mask(d, sz, lo, hi) & spill_mask;
                            let s0 = (d - lo >> 3) as u64;
                            if sz == 16 {
                                align16 |= 1u64 << s0;
                                link_next |= 1u64 << s0;
                            }
                        }
                    }
                    if can_compact && live_sp != 0 && live_sp != spill_mask {
                        let mut remap: [i32; 64] = [-1; 64];
                        let (shrinks, new_top) = pr::plan_spill_compact(
                            live_sp,
                            link_next,
                            align16,
                            lo,
                            orig_lo,
                            self.cr.spill_top,
                            &mut remap,
                        );
                        if shrinks {
                            let mut all_ok = true;
                            for i in 0..n {
                                if (self.post.ops[i].fl & pr::RF_DEAD) != 0 || self.post.act[i] != pr::ACT_NONE {
                                    continue;
                                }
                                let op = self.c.ops[i];
                                if (op.fl & (x::XOP_SP_LD | x::XOP_SP_ST)) == 0 || op.disp < orig_lo || op.disp >= orig_hi {
                                    continue;
                                }
                                let noff = remap[(op.disp - lo >> 3) as usize];
                                if noff < 0 {
                                    all_ok = false;
                                    break;
                                }
                                if noff != op.disp {
                                    let (dok, _, dlen) = x64_find_rsp_disp(&self.c.b, op.at, op.end, op.disp);
                                    if !dok || dlen == 0 || dlen == 1 && (noff < -128 || noff > 127) {
                                        all_ok = false;
                                        break;
                                    }
                                }
                            }
                            if all_ok {
                                for i in 0..n {
                                    if (self.post.ops[i].fl & pr::RF_DEAD) != 0 || self.post.act[i] != pr::ACT_NONE {
                                        continue;
                                    }
                                    let op = self.c.ops[i];
                                    if (op.fl & (x::XOP_SP_LD | x::XOP_SP_ST)) == 0 || op.disp < orig_lo || op.disp >= orig_hi {
                                        continue;
                                    }
                                    let noff = remap[(op.disp - lo >> 3) as usize];
                                    if noff != op.disp {
                                        let (_, dat, dlen) = x64_find_rsp_disp(&self.c.b, op.at, op.end, op.disp);
                                        if dlen == 1 {
                                            self.c.b[dat as usize] = noff as u8;
                                        } else if dlen == 4 {
                                            self.c.patch32(dat, noff as u32);
                                        }
                                        self.c.ops.index_mut(i).disp = noff;
                                    }
                                }
                                self.cr.spill_top = new_top;
                            }
                        }
                    }
                }
            }
        }
        // Post-RA spill-load memory-operand folding: fold `mov r, [rsp+off]; op dst, r` -> `op dst, [rsp+off]`
        // when `r` is dead immediately after `op` (using exact `self.post.l_out`) and `op` is a memory-capable
        // ALU/CMP/TEST/IMUL/CMOV instruction of the same operand width.
        if !unapplied && self.post.l_out.len() == self.post.blocks.len() && self.post.act.len() == n {
            let mut fbuf: [u8; 12] = [0; 12];
            for b in 0..self.post.blocks.len() {
                let bk = self.post.blocks[b];
                let mut live = self.post.l_out[b];
                let mut k = bk.hi as usize;
                while k > bk.lo as usize {
                    k -= 1;
                    let pop = self.post.ops[k];
                    if (pop.fl & pr::RF_DEAD) != 0 {
                        continue;
                    }
                    let live_after = live;
                    if (pop.fl & pr::RF_NORET) != 0 {
                        live = pop.rd & x::XALL_REGS;
                    } else if (pop.fl & pr::RF_RET) != 0 {
                        live = (ret_live | pop.rd) & x::XALL_REGS;
                    } else {
                        let kill = (pop.wr | pop.clob) & x::XALL_REGS;
                        live = pop.rd & x::XALL_REGS | live & ~kill;
                    }
                    if k > bk.lo as usize && self.post.act[k] == pr::ACT_NONE && self.post.act[k - 1] == pr::ACT_NONE && (self.post.ops[k - 1].fl & (pr::RF_DEAD | pr::RF_PIN)) == 0 && (pop.fl & pr::RF_PIN) == 0 {
                        let opi = self.c.ops[k - 1];
                        let opj = self.c.ops[k];
                        if opi.end == opj.at && (opi.fl & x::XOP_SP_LD) != 0 && (opi.fl & (x::XOP_SP_ST | x::XOP_FP | x::XOP_SX | x::XOP_UNK)) == 0 && opi.reg < 16 && opi.reg != x::RSP && !(self.fb != x::IN && opi.reg == x::RBP) && (live_after >> opi.reg as u64 & 1) == 0 && (opi.width == 4 || opi.width == 8) && opi.disp >= 0 && opj.width == opi.width && (opj.fl & (x::XOP_SP_LD | x::XOP_SP_ST | x::XOP_FP | x::XOP_JMP | x::XOP_JCC | x::XOP_CALL | x::XOP_RET | x::XOP_NORET | x::XOP_UNK)) == 0 {
                            let flen = x64_fold_load_op(
                                &self.c.b,
                                opi.at,
                                opi.end,
                                opj.at,
                                opj.end,
                                opi.reg,
                                opi.width,
                                opi.disp,
                                &mut fbuf,
                            );
                            if flen != 0 && self.c.patch_bytes(opi.at, opj.end, fbuf[0..flen]) {
                                self.c.ops.index_mut(k - 1).end = opi.at + flen as u32;
                                self.c.ops.index_mut(k).at = opi.at + flen as u32;
                                let pi = self.post.ops[k - 1];
                                let ki = (pi.wr | pi.clob) & x::XALL_REGS;
                                live = pi.rd & x::XALL_REGS | live & ~ki;
                                k -= 1;
                            }
                        }
                    }
                }
            }
        }
    }

    // Post-emission x86-64 within-function tail merging (`codegen::postcfg`): deduplicate identical
    // position-independent instruction suffixes ending in the same unconditional `jmp` (`fix` or `epi`)
    // when matched bytes >= 6 (strictly shrinking code vs the 5-byte `E9 rel32` jump).
    fn postcfg_merge_tails(self: &mut Self) {
        let p = unsafe &*self.cr.pkg;
        let body_n = self.c.len();
        if !p.tail || p.debug || self.cr.shrink || self.pm || self.cr.canary >= 0 || self.c.dead.len() != 0 || self.jt.len() != 0 || self.cjt.len() != 0 || (self.cr.opf & lv::OP_ASM) != 0 || body_n < 16 || body_n > 128000 {
            return;
        }
        self.c.rec_flush(body_n);
        // Build `op_end` capped to `body_n`, plus per-byte unsafe-for-merge flags (relocs, IN-based, jumps, targets).
        let mut raw_nops = self.c.ops.len();
        while raw_nops > 0 && self.c.ops[raw_nops - 1].end > body_n {
            raw_nops -= 1;
        }
        if raw_nops < 2 {
            return;
        }
        if self.cr.fix.len() == 0 && self.cr.epi.len() == 0 {
            let mut nret: u32 = 0;
            for i in 0..raw_nops {
                if (self.c.ops[i].fl & x::XOP_RET) != 0 {
                    nret += 1;
                    if nret >= 2 {
                        break;
                    }
                }
            }
            if nret < 2 {
                return;
            }
        }
        self.postcfg_merge_tails_body(body_n, raw_nops);
    }

    @noinline
    fn postcfg_merge_tails_body(self: &mut Self, body_n: u32, raw_nops: usize) {
        let mut pinned = Vector::<bool>::new();
        fill(&mut pinned, body_n as usize + 1, false);
        for q in 0..self.cr.rels.len() {
            let at = self.cr.rels[q].at as usize;
            if at < body_n as usize {
                pinned[at] = true;
            }
        }
        for q in 0..self.c.in_at.len() {
            let at = self.c.in_at[q] as usize;
            if at < body_n as usize {
                pinned[at] = true;
            }
        }
        for q in 0..self.c.jumps.len() {
            let at = self.c.jumps[q] as usize;
            if at < body_n as usize {
                pinned[at] = true;
            }
        }
        let mut is_target = Vector::<bool>::new();
        fill(&mut is_target, body_n as usize + 1, false);
        is_target[0] = true;
        for k in 0..self.cr.blk_at.len() {
            let at = self.cr.blk_at[k];
            if at != NONE && at <= body_n {
                is_target[at as usize] = true;
            }
        }
        let mut known_j = Vector::<u32>::with_capacity(self.cr.fix.len() + self.cr.epi.len() + self.cr.tails.len());
        for q in 0..self.cr.fix.len() {
            known_j.push((self.cr.fix[q] >> 32) as u32);
        }
        for q in 0..self.cr.epi.len() {
            known_j.push(self.cr.epi[q]);
        }
        for q in 0..self.cr.tails.len() {
            known_j.push((self.cr.tails[q] >> 32) as u32);
        }
        known_j.sort();
        let mut intern_j = Vector::<u32>::new();
        for ji in 0..self.c.jumps.len() {
            let j = self.c.jumps[ji];
            if j + 4 <= body_n && known_j.binary_search(&j).is_err() {
                intern_j.push(j);
                let disp = x::read32(&self.c.b, j) as i32;
                let tgt = (j as i64 + 4 + disp as i64) as u32;
                if tgt <= body_n {
                    is_target[tgt as usize] = true;
                }
            }
        }
        if self.stop != NONE && self.stop <= body_n {
            is_target[self.stop as usize] = true;
        }
        // Keep short 2-byte `jcc_back` loops (`0x70+cc rel8`, not in `self.c.jumps`) intact so their
        // 8-bit displacements and targets never shift during tail compaction.
        for i in 0..raw_nops {
            let op = self.c.ops[i];
            if (op.fl & x::XOP_JBACK) != 0 && op.end - op.at == 2 {
                let to = op.disp as u32;
                if to <= body_n {
                    is_target[to as usize] = true;
                    let hi = op.end.min(body_n);
                    for b in to as usize..hi as usize {
                        pinned[b] = true;
                    }
                }
            }
        }
        // Split any `XOP_UNK` span that straddles a branch target so block boundaries stay exact
        // even when `postreg_run` took its O(1) no-spill/no-copy fast path.
        let mut ops = Vector::<x::XOp>::with_capacity(raw_nops + 8);
        for i in 0..raw_nops {
            let mut cur = self.c.ops[i];
            if (cur.fl & x::XOP_UNK) != 0 && cur.end > cur.at + 1 {
                let mut pos = cur.at + 1;
                while pos < cur.end {
                    if is_target[pos as usize] {
                        let mut head = cur;
                        head.end = pos;
                        ops.push(head);
                        cur.at = pos;
                    }
                    pos += 1;
                }
            }
            ops.push(cur);
        }
        let nops = ops.len();
        if nops < 4 {
            return;
        }
        // Per-op merge eligibility: pure position-independent instruction span with no pinned byte
        // inside `[at..end)` and no branch target strictly inside `(at..end)`.
        let mut op_ok = Vector::<bool>::with_capacity(nops);
        let mut op_hash = Vector::<u64>::with_capacity(nops);
        for i in 0..nops {
            let op = ops[i];
            let mut ok = op.at < op.end && op.end <= body_n && (op.fl & (x::XOP_CALL | x::XOP_JMP | x::XOP_JCC | x::XOP_RET | x::XOP_NORET)) == 0;
            if ok {
                for b in op.at as usize..op.end as usize {
                    if pinned[b] || b > op.at as usize && is_target[b] {
                        ok = false;
                        break;
                    }
                }
            }
            op_ok.push(ok);
            let mut h: u64 = op.end - op.at;
            if ok {
                for b in op.at as usize..op.end as usize {
                    h = h.wrapping_mul(0x9E3779B97F4A7C15u64) ^ self.c.b[b] as u64;
                }
            }
            op_hash.push(h);
        }
        // Map trailing `E9 rel32` jumps (`fix` and `epi`) to their op index.
        let mut fix_by_disp = Map::<u32, u32>::new();
        for q in 0..self.cr.fix.len() {
            let at = (self.cr.fix[q] >> 32) as u32;
            if at >= 1 && at + 4 <= body_n && self.c.b[(at - 1) as usize] == 0xE9 {
                fix_by_disp.insert(at, q as u32);
            }
        }
        let mut epi_by_disp = Map::<u32, u32>::new();
        for q in 0..self.cr.epi.len() {
            let at = self.cr.epi[q];
            if at >= 1 && at + 4 <= body_n && self.c.b[(at - 1) as usize] == 0xE9 {
                epi_by_disp.insert(at, q as u32);
            }
        }
        let mut c_info = Vector::<u64>::new();
        let mut c_tkey = Vector::<u64>::new();
        let mut buckets = Map::<u64, u32>::new();
        let mut locked = Vector::<bool>::new();
        fill(&mut locked, nops, false);
        // Seed canonical fallthrough predecessors of blocks (`blk_at[k]`) and epilogue (`body_n`)
        // so `tail; jmp T` merges directly into `tail; <fallthrough to T>` (zero extra jump).
        for k in 0..self.cr.blk_at.len() {
            let at = self.cr.blk_at[k];
            if at != NONE && at > 0 && at < body_n {
                let bi = x64_find_op(&ops, at);
                if bi != NONE && bi > 0 && op_ok[bi as usize - 1] && ops[bi as usize - 1].end == at {
                    let tkey = 1u64 << 60 | k as u64;
                    let bkey = pcfg::tail_bkey(tkey, op_hash[bi as usize - 1], 0);
                    pcfg::tail_push(&mut c_info, &mut c_tkey, &mut buckets, bkey, tkey, bi, true);
                }
            }
        }
        if nops > 0 && op_ok[nops - 1] && ops[nops - 1].end == body_n {
            let tkey = 2u64 << 60;
            let bkey = pcfg::tail_bkey(tkey, op_hash[nops - 1], 0);
            pcfg::tail_push(&mut c_info, &mut c_tkey, &mut buckets, bkey, tkey, nops as u32, true);
        }
        // Recorded merges: `(a_op_start, a_jmp_op, b_byte_start, fix_or_epi_or_ret_tag)`.
        let mut merges = Vector::<(u32, u32, u32, u64)>::new();
        for i in 1..nops {
            let op = ops[i];
            if locked[i] {
                continue;
            }
            let mut tkey: u64 = 0;
            let mut rec_tag: u64 = 0;
            if (op.fl & x::XOP_JMP) != 0 && op.end - op.at == 5 && self.c.b[op.at as usize] == 0xE9 {
                let disp = op.at + 1;
                if let Some(fq) = fix_by_disp.get(&disp) {
                    let tgt_blk = (self.cr.fix[(*fq) as usize] & 0xFFFFFFFF) as u32;
                    tkey = 1u64 << 60 | tgt_blk as u64;
                    rec_tag = *fq;
                } else if let Some(eq) = epi_by_disp.get(&disp) {
                    tkey = 2u64 << 60;
                    rec_tag = 1u64 << 63 | (*eq) as u64;
                } else {
                    continue;
                }
            } else if (op.fl & x::XOP_RET) != 0 && op.end - op.at == 1 && self.c.b[op.at as usize] == 0xC3 {
                tkey = 3u64 << 60;
                rec_tag = 3u64 << 62;
            } else {
                continue;
            }
            if !op_ok[i - 1] || is_target[op.at as usize] {
                continue;
            }
            let bkey = pcfg::tail_bkey(tkey, op_hash[i - 1], 0);
            let mut best_b: u32 = NONE;
            let mut best_fall = false;
            let mut best_cnt: usize = 0;
            let mut best_bytes: u32 = 0;
            if let Some(h0) = buckets.get(&bkey) {
                let mut cur = *h0;
                for _ in 0..16u32 {
                    if cur == pcfg::TAIL_END {
                        break;
                    }
                    let info = c_info[cur as usize];
                    if c_tkey[cur as usize] == tkey {
                        let bi = (info >> 32) as usize;
                        let is_fall = (info >> 31 & 1) != 0;
                        let b_ok = if is_fall {
                            bi > 0 && !locked[bi - 1]
                        } else {
                            bi < i && !locked[bi]
                        };
                        if bi != i && b_ok {
                            let mut ia = i;
                            let mut ib = bi;
                            let mut cnt: usize = 0;
                            let mut nbytes: u32 = 0;
                            while ia > 0 && ib > 0 && cnt < 32 {
                                ia -= 1;
                                ib -= 1;
                                if ia == ib || locked[ia] || locked[ib] || !op_ok[ia] || !op_ok[ib] || op_hash[ia] != op_hash[ib] {
                                    break;
                                }
                                let oa = ops[ia];
                                let ob = ops[ib];
                                let b_next_at = if ib + 1 < nops {
                                    ops[ib + 1].at
                                } else {
                                    body_n
                                };
                                if oa.end - oa.at != ob.end - ob.at || oa.end != ops[ia + 1].at || ob.end != b_next_at {
                                    break;
                                }
                                if cnt != 0 && (is_target[ops[ia + 1].at as usize] || is_target[b_next_at as usize]) {
                                    break;
                                }
                                let mut eq_b = true;
                                for k in 0..(oa.end - oa.at) as usize {
                                    if self.c.b[oa.at as usize + k] != self.c.b[ob.at as usize + k] {
                                        eq_b = false;
                                        break;
                                    }
                                }
                                if !eq_b {
                                    break;
                                }
                                cnt += 1;
                                nbytes += oa.end - oa.at;
                            }
                            if cnt >= 1 && nbytes >= 6 && nbytes > best_bytes {
                                let a_start = i - cnt;
                                let b_start = bi - cnt;
                                let b_end = if is_fall {
                                    bi - 1
                                } else {
                                    bi
                                };
                                if i < b_start || a_start > b_end {
                                    best_b = bi as u32;
                                    best_fall = is_fall;
                                    best_cnt = cnt;
                                    best_bytes = nbytes;
                                }
                            }
                        }
                    }
                    cur = (info & pcfg::TAIL_END as u64) as u32;
                }
            }
            if best_b != NONE {
                let a_start = i - best_cnt;
                let b_start = best_b as usize - best_cnt;
                let b_lock_hi = if best_fall {
                    best_b as usize
                } else {
                    best_b as usize + 1
                };
                for k in b_start..b_lock_hi {
                    locked[k] = true;
                }
                for k in a_start..i + 1 {
                    locked[k] = true;
                }
                merges.push((a_start as u32, i as u32, ops[b_start].at, rec_tag));
                continue;
            }
            pcfg::tail_push(&mut c_info, &mut c_tkey, &mut buckets, bkey, tkey, i as u32, false);
        }
        if merges.len() == 0 {
            return;
        }
        // Compact code bytes, replacing each merged suffix `[a_byte_start .. a_jmp_end)` with one 5-byte `E9 rel32`.
        let mut cut_at = Vector::<u32>::new();
        fill(&mut cut_at, body_n as usize, NONE);
        let mut dead_fix = Vector::<bool>::new();
        fill(&mut dead_fix, self.cr.fix.len(), false);
        let mut dead_epi = Vector::<bool>::new();
        fill(&mut dead_epi, self.cr.epi.len(), false);
        let mut dead_jmp = Vector::<u32>::new();
        for m in 0..merges.len() {
            let (a_start, a_jmp, _, rtag) = merges[m];
            let lo = ops[a_start as usize].at;
            cut_at[lo as usize] = m as u32;
            if rtag != 3u64 << 62 {
                dead_jmp.push(ops[a_jmp as usize].at + 1);
                if (rtag & 1u64 << 63) != 0 {
                    dead_epi[(rtag & 0x7FFFFFFFFFFFFFFFu64) as usize] = true;
                } else {
                    dead_fix[rtag as usize] = true;
                }
            }
        }
        dead_jmp.sort();
        let mut nb = Vector::<u8>::with_capacity(body_n as usize);
        let mut bmap = Vector::<u32>::new();
        fill(&mut bmap, body_n as usize + 1, 0u32);
        let mut new_fix_pairs = Vector::<(u32, u32)>::with_capacity(merges.len());
        let mut pos: u32 = 0;
        while pos < body_n {
            let mid = cut_at[pos as usize];
            if mid != NONE {
                let (_, a_jmp, b_byte, _) = merges[mid as usize];
                let hi = ops[a_jmp as usize].end;
                let npos = nb.len() as u32;
                for x in pos..hi {
                    bmap[x as usize] = npos;
                }
                nb.push(0xE9);
                let ndisp = nb.len() as u32;
                nb.push(0);
                nb.push(0);
                nb.push(0);
                nb.push(0);
                new_fix_pairs.push((ndisp, b_byte));
                pos = hi;
            } else {
                bmap[pos as usize] = nb.len() as u32;
                nb.push(self.c.b[pos as usize]);
                pos += 1;
            }
        }
        bmap[body_n as usize] = nb.len() as u32;
        // Remap internal jumps' displacements before updating `c.b`.
        for ji in 0..intern_j.len() {
            let j = intern_j[ji];
            let disp = x::read32(&self.c.b, j) as i32;
            let tgt = (j as i64 + 4 + disp as i64) as u32;
            let nj = bmap[j as usize];
            let nt = bmap[tgt as usize];
            let nd = (nt as i64 - (nj as i64 + 4)) as i32;
            nb[nj as usize] = nd as u8;
            nb[nj as usize + 1] = (nd >> 8) as u8;
            nb[nj as usize + 2] = (nd >> 16) as u8;
            nb[nj as usize + 3] = (nd >> 24) as u8;
        }
        for k in 0..self.cr.blk_at.len() {
            let at = self.cr.blk_at[k];
            if at != NONE && at <= body_n {
                self.cr.blk_at[k] = bmap[at as usize];
            }
        }
        let mut wf: usize = 0;
        for q in 0..self.cr.fix.len() {
            if dead_fix[q] {
                continue;
            }
            let f = self.cr.fix[q];
            let at = (f >> 32) as u32;
            self.cr.fix[wf] = bmap[at as usize] as u64 << 32 | f & 0xFFFFFFFF;
            wf += 1;
        }
        self.cr.fix.truncate(wf);
        let mut we: usize = 0;
        for q in 0..self.cr.epi.len() {
            if dead_epi[q] {
                continue;
            }
            self.cr.epi[we] = bmap[self.cr.epi[q] as usize];
            we += 1;
        }
        self.cr.epi.truncate(we);
        let mut wj: usize = 0;
        for ji in 0..self.c.jumps.len() {
            let j = self.c.jumps[ji];
            if dead_jmp.binary_search(&j).is_ok() {
                continue;
            }
            self.c.jumps[wj] = bmap[j as usize];
            wj += 1;
        }
        self.c.jumps.truncate(wj);
        for m in 0..new_fix_pairs.len() {
            let (ndisp, b_byte) = new_fix_pairs[m];
            let new_blk = self.cr.blk_at.len() as u32;
            self.cr.blk_at.push(bmap[b_byte as usize]);
            self.cr.fix.push(ndisp as u64 << 32 | new_blk as u64);
            self.c.jumps.push(ndisp);
        }
        self.c.jumps.sort();
        if self.cr.epi.len() > 1 {
            self.cr.epi.sort();
        }
        for q in 0..self.cr.tails.len() {
            let t = self.cr.tails[q];
            let at = (t >> 32) as u32;
            self.cr.tails[q] = bmap[at as usize] as u64 << 32 | t & 0xFFFFFFFF;
        }
        for q in 0..self.cr.rels.len() {
            let at = self.cr.rels[q].at;
            if at <= body_n {
                self.cr.rels.index_mut(q).at = bmap[at as usize];
            }
        }
        for q in 0..self.cr.rows.len() {
            let r = self.cr.rows[q];
            let at = (r >> 32) as u32;
            if at <= body_n {
                self.cr.rows[q] = bmap[at as usize] as u64 << 32 | r & 0xFFFFFFFF;
            }
        }
        for q in 0..self.c.in_at.len() {
            let at = self.c.in_at[q];
            if at <= body_n {
                self.c.in_at[q] = bmap[at as usize];
            }
        }
        if self.stop != NONE && self.stop <= body_n {
            self.stop = bmap[self.stop as usize];
        }
        self.c.b = nb;
    }

    // Post-emission x86-64 block reordering (`codegen::postcfg::plan_order`): partition `0..body_n`
    // into maximal fallthrough chains split after unconditional jumps (`fix`/`epi`/`tails`) and
    // greedily chain `jmp T` / `jcc T1; jmp T2` into fallthroughs so jumps elide and `jcc` inverts.
    fn postcfg_reorder(self: &mut Self) bool {
        let p = unsafe &*self.cr.pkg;
        let body_n = self.c.len();
        if !p.tail || p.debug || self.cr.shrink || self.pm || self.cr.canary >= 0 || self.c.dead.len() != 0 || self.jt.len() != 0 || self.cjt.len() != 0 || (self.cr.opf & lv::OP_ASM) != 0 || body_n < 16 || body_n > 128000 {
            return false;
        }
        // Collect all unconditional `E9` jumps (disp_at + 4 == chain end) and all `0F 8x` conditional `fix` jumps.
        let mut known_j = Vector::<u32>::with_capacity(self.cr.fix.len() + self.cr.epi.len() + self.cr.tails.len());
        let mut split_end = Vector::<u32>::new();
        let mut fix_e9 = Map::<u32, u32>::new(); // end_byte -> target_blk
        let mut fix_jcc = Map::<u32, u32>::new(); // end_byte -> target_blk
        let mut is_epi_end = Map::<u32, bool>::new();
        for q in 0..self.cr.fix.len() {
            let f = self.cr.fix[q];
            let at = (f >> 32) as u32;
            let tgt = (f & 0xFFFFFFFF) as u32;
            known_j.push(at);
            if at >= 1 && at + 4 <= body_n && self.c.b[(at - 1) as usize] == 0xE9 {
                split_end.push(at + 4);
                fix_e9.insert(at + 4, tgt);
            } else if at >= 2 && at + 4 <= body_n && self.c.b[(at - 2) as usize] == 0x0F && (self.c.b[(at - 1) as usize] & 0xF0) == 0x80 {
                fix_jcc.insert(at + 4, tgt);
            }
        }
        for q in 0..self.cr.epi.len() {
            let at = self.cr.epi[q];
            known_j.push(at);
            if at >= 1 && at + 4 <= body_n && self.c.b[(at - 1) as usize] == 0xE9 {
                split_end.push(at + 4);
                is_epi_end.insert(at + 4, true);
            }
        }
        for q in 0..self.cr.tails.len() {
            let at = (self.cr.tails[q] >> 32) as u32;
            known_j.push(at);
            if at >= 1 && at + 4 <= body_n && self.c.b[(at - 1) as usize] == 0xE9 {
                split_end.push(at + 4);
            }
        }
        if self.stop != NONE && self.stop > 0 && self.stop < body_n {
            split_end.push(self.stop);
        }
        if split_end.len() < 2 {
            return false;
        }
        known_j.sort();
        split_end.sort();
        let mut blk_starts = Vector::<u32>::new();
        for k in 0..self.cr.blk_at.len() {
            let at = self.cr.blk_at[k];
            if at != NONE && at <= body_n {
                blk_starts.push(at);
            }
        }
        blk_starts.sort();
        let mut c_lo = Vector::<u32>::new();
        let mut c_hi = Vector::<u32>::new();
        let mut cur_lo: u32 = 0;
        for i in 0..split_end.len() {
            let e = split_end[i];
            if e <= cur_lo || e > body_n {
                continue;
            }
            if e < body_n && blk_starts.binary_search(&e).is_err() {
                continue;
            }
            c_lo.push(cur_lo);
            c_hi.push(e);
            cur_lo = e;
        }
        if cur_lo < body_n {
            c_lo.push(cur_lo);
            c_hi.push(body_n);
        }
        let nc = c_lo.len();
        if nc < 3 {
            return false;
        }
        // Abort if any internal non-`fix` jump crosses a chain boundary so relative disps stay invariant.
        for ji in 0..self.c.jumps.len() {
            let j = self.c.jumps[ji];
            if j + 4 <= body_n && known_j.binary_search(&j).is_err() {
                let disp = x::read32(&self.c.b, j) as i32;
                let tgt = (j as i64 + 4 + disp as i64) as u32;
                let c1 = x64_chain_of(&c_lo, j);
                let c2 = x64_chain_of(&c_lo, tgt);
                if c1 == NONE || c2 == NONE || c1 != c2 {
                    return false;
                }
            }
        }
        let mut c_zone = Vector::<u8>::with_capacity(nc);
        for _ in 0..nc {
            c_zone.push(0);
        }
        // Pin the last chain if it falls through to the epilogue, or pick one chain ending in `jmp epilogue`.
        let mut pin_last: usize = nc;
        let last_hi = c_hi[nc - 1];
        if fix_e9.get(&last_hi).is_none() && is_epi_end.get(&last_hi).is_none() && (self.stop == NONE || self.stop != last_hi) {
            pin_last = nc - 1;
        } else {
            for c in 1..nc {
                if is_epi_end.get(&c_hi[c]).is_some() {
                    pin_last = c;
                    break;
                }
            }
        }
        let mut succ1 = Vector::<u32>::new();
        let mut succ2 = Vector::<u32>::new();
        let mut in_deg0 = Vector::<u32>::new();
        let mut has_pred2 = Vector::<bool>::new();
        fill(&mut succ1, nc, pcfg::NONE);
        fill(&mut succ2, nc, pcfg::NONE);
        fill(&mut in_deg0, nc, 0u32);
        fill(&mut has_pred2, nc, false);
        for c in 0..nc {
            let lo = c_lo[c];
            let hi = c_hi[c];
            if let Some(t2) = fix_e9.get(&hi) {
                let tb = self.cr.blk_at[(*t2) as usize];
                if tb != NONE && tb < body_n {
                    let tc = x64_chain_start(&c_lo, tb);
                    if tc != NONE && tc != c as u32 && tc != 0 && tc as usize != pin_last {
                        succ1[c] = tc;
                        in_deg0[tc as usize] += 1;
                    }
                }
                if hi >= lo + 11 && blk_starts.binary_search(&(hi - 5)).is_err() {
                    if let Some(t1) = fix_jcc.get(&(hi - 5)) {
                        let tb1 = self.cr.blk_at[(*t1) as usize];
                        if tb1 != NONE && tb1 < body_n {
                            let tc1 = x64_chain_start(&c_lo, tb1);
                            if tc1 != NONE && tc1 != c as u32 && tc1 != 0 && tc1 as usize != pin_last {
                                succ2[c] = tc1;
                                has_pred2[tc1 as usize] = true;
                            }
                        }
                    }
                }
            } else {
                if is_epi_end.get(&hi).is_some() && hi >= lo + 11 && blk_starts.binary_search(&(hi - 5)).is_err() {
                    if let Some(t1) = fix_jcc.get(&(hi - 5)) {
                        let tb1 = self.cr.blk_at[(*t1) as usize];
                        if tb1 != NONE && tb1 < body_n {
                            let tc1 = x64_chain_start(&c_lo, tb1);
                            if tc1 != NONE && tc1 != c as u32 && tc1 != 0 && tc1 as usize != pin_last {
                                succ2[c] = tc1;
                                has_pred2[tc1 as usize] = true;
                            }
                        }
                    }
                }
            }
        }
        let mut placed = Vector::<bool>::new();
        let mut in_deg = Vector::<u32>::new();
        let mut order = Vector::<u32>::new();
        if !pcfg::plan_order(
            nc,
            &c_lo,
            &c_zone,
            &succ1,
            &succ2,
            &in_deg0,
            &has_pred2,
            pcfg::NONE,
            pin_last,
            1i64 << 30,
            &mut placed,
            &mut in_deg,
            &mut order,
        ) {
            return false;
        }
        let mut delta = Vector::<i64>::new();
        fill(&mut delta, nc, 0i64);
        let mut nb = Vector::<u8>::with_capacity(body_n as usize);
        for oi in 0..nc {
            let c = order[oi] as usize;
            delta[c] = nb.len() as i64 - c_lo[c] as i64;
            nb.extend_from_slice(self.c.b[c_lo[c] as usize..c_hi[c] as usize]);
        }
        for k in 0..self.cr.blk_at.len() {
            let at = self.cr.blk_at[k];
            if at != NONE && at < body_n {
                self.cr.blk_at[k] = x64_map_chain(&c_lo, &delta, body_n, at);
            }
        }
        for q in 0..self.cr.fix.len() {
            let f = self.cr.fix[q];
            let at = (f >> 32) as u32;
            self.cr.fix[q] = x64_map_chain(&c_lo, &delta, body_n, at) as u64 << 32 | f & 0xFFFFFFFF;
        }
        for q in 0..self.cr.epi.len() {
            self.cr.epi[q] = x64_map_chain(&c_lo, &delta, body_n, self.cr.epi[q]);
        }
        if self.cr.epi.len() > 1 {
            self.cr.epi.sort();
        }
        for q in 0..self.cr.tails.len() {
            let t = self.cr.tails[q];
            let at = (t >> 32) as u32;
            self.cr.tails[q] = x64_map_chain(&c_lo, &delta, body_n, at) as u64 << 32 | t & 0xFFFFFFFF;
        }
        for q in 0..self.cr.rels.len() {
            let at = self.cr.rels[q].at;
            if at < body_n {
                self.cr.rels.index_mut(q).at = x64_map_chain(&c_lo, &delta, body_n, at);
            }
        }
        for q in 0..self.cr.rows.len() {
            let r = self.cr.rows[q];
            let at = (r >> 32) as u32;
            if at < body_n {
                self.cr.rows[q] = x64_map_chain(&c_lo, &delta, body_n, at) as u64 << 32 | r & 0xFFFFFFFF;
            }
        }
        for ji in 0..self.c.jumps.len() {
            let j = self.c.jumps[ji];
            if j < body_n {
                self.c.jumps[ji] = x64_map_chain(&c_lo, &delta, body_n, j);
            }
        }
        self.c.jumps.sort();
        for q in 0..self.c.in_at.len() {
            let at = self.c.in_at[q];
            if at < body_n {
                self.c.in_at[q] = x64_map_chain(&c_lo, &delta, body_n, at);
            }
        }
        if self.stop != NONE && self.stop > 0 && self.stop <= body_n {
            let c = x64_chain_of(&c_lo, self.stop - 1);
            self.stop = (self.stop as i64 + delta[c as usize]) as u32;
        }
        self.c.b = nb;
        return true;
    }

    // Post-emission x86-64 jump threading (`postcfg::resolve_fwd`) and conditional-branch inversion
    // (`jcc T1; jmp T2; T1:` -> `j!cc T2; T1:`, marking the deleted `jmp` in `self.c.dead` for `Code::relax`).
    fn postcfg_cleanup_branches(self: &mut Self) {
        let p = unsafe &*self.cr.pkg;
        let body_n = self.c.len();
        if !p.tail || p.debug || self.cr.shrink || self.pm || self.cr.canary >= 0 || self.jt.len() != 0 || self.cjt.len() != 0 || (self.cr.opf & lv::OP_ASM) != 0 || body_n < 11 {
            return;
        }
        let nb_blks = self.cr.blk_at.len();
        if nb_blks == 0 || self.cr.fix.len() == 0 {
            return;
        }
        // 1. Build forwarding map for single-`E9` forwarding blocks and thread all `fix` targets.
        let mut blk_starts = Vector::<u32>::with_capacity(nb_blks);
        for k in 0..nb_blks {
            let at = self.cr.blk_at[k];
            if at != NONE && at <= body_n {
                blk_starts.push(at);
            }
        }
        blk_starts.sort();
        let mut e9_at = Map::<u32, u32>::new(); // op_byte -> fix_idx
        for q in 0..self.cr.fix.len() {
            let at = (self.cr.fix[q] >> 32) as u32;
            if at >= 1 && at + 4 <= body_n && self.c.b[(at - 1) as usize] == 0xE9 {
                e9_at.insert(at - 1, q as u32);
            }
        }
        let mut fwd = Vector::<u32>::new();
        fill(&mut fwd, nb_blks, pcfg::NONE);
        for k in 0..nb_blks {
            let at = self.cr.blk_at[k];
            if at == NONE || at + 5 > body_n {
                continue;
            }
            if let Some(fq) = e9_at.get(&at) {
                let tgt = (self.cr.fix[(*fq) as usize] & 0xFFFFFFFF) as u32;
                if tgt != k as u32 {
                    fwd[k] = tgt;
                }
            }
        }
        for q in 0..self.cr.fix.len() {
            let f = self.cr.fix[q];
            let tgt = (f & 0xFFFFFFFF) as u32;
            let nt = pcfg::resolve_fwd(&fwd, tgt);
            if nt != tgt {
                self.cr.fix[q] = f & ~0xFFFFFFFFu64 | nt as u64;
            }
        }
        // 2. Invert `0F 8x rel32 (to T1); E9 rel32 (to T2); T1:` -> `0F 8(x^1) rel32 (to T2); T1:`.
        let mut targets = Vector::<u32>::new();
        targets.push(0);
        for q in 0..self.cr.fix.len() {
            let tgt = (self.cr.fix[q] & 0xFFFFFFFF) as u32;
            if tgt < nb_blks as u32 {
                let at = self.cr.blk_at[tgt as usize];
                if at != NONE {
                    targets.push(at);
                }
            }
        }
        let mut known_j = Vector::<u32>::with_capacity(self.cr.fix.len() + self.cr.epi.len() + self.cr.tails.len());
        for q in 0..self.cr.fix.len() {
            known_j.push((self.cr.fix[q] >> 32) as u32);
        }
        for q in 0..self.cr.epi.len() {
            known_j.push(self.cr.epi[q]);
        }
        for q in 0..self.cr.tails.len() {
            known_j.push((self.cr.tails[q] >> 32) as u32);
        }
        known_j.sort();
        for ji in 0..self.c.jumps.len() {
            let j = self.c.jumps[ji];
            if j + 4 <= body_n && known_j.binary_search(&j).is_err() {
                let disp = x::read32(&self.c.b, j) as i32;
                let tgt = (j as i64 + 4 + disp as i64) as u32;
                targets.push(tgt);
            }
        }
        targets.sort();
        let mut dead_fix = Vector::<bool>::new();
        fill(&mut dead_fix, self.cr.fix.len(), false);
        let mut any_dead = false;
        for q in 0..self.cr.fix.len() {
            if dead_fix[q] {
                continue;
            }
            let f = self.cr.fix[q];
            let d1 = (f >> 32) as u32;
            let t1 = (f & 0xFFFFFFFF) as u32;
            if d1 < 2 || d1 + 9 > body_n || self.c.b[(d1 - 2) as usize] != 0x0F || (self.c.b[(d1 - 1) as usize] & 0xF0) != 0x80 {
                continue;
            }
            let j2_op = d1 + 4;
            if targets.binary_search(&j2_op).is_ok() {
                continue;
            }
            let t1_at = if t1 < nb_blks as u32 {
                self.cr.blk_at[t1 as usize]
            } else {
                NONE
            };
            if t1_at != j2_op + 5 {
                continue;
            }
            if let Some(q2_ref) = e9_at.get(&j2_op) {
                let q2 = (*q2_ref) as usize;
                if q2 == q || dead_fix[q2] {
                    continue;
                }
                let d2 = j2_op + 1;
                if self.c.dead.binary_search(&d1).is_ok() || self.c.dead.binary_search(&d2).is_ok() {
                    continue;
                }
                let t2 = (self.cr.fix[q2] & 0xFFFFFFFF) as u32;
                self.c.b[(d1 - 1) as usize] ^= 1;
                self.cr.fix[q] = d1 as u64 << 32 | t2 as u64;
                dead_fix[q2] = true;
                self.c.dead.push(d2);
                any_dead = true;
            }
        }
        if any_dead {
            self.c.dead.sort();
            let mut wf: usize = 0;
            for q in 0..self.cr.fix.len() {
                if !dead_fix[q] {
                    self.cr.fix[wf] = self.cr.fix[q];
                    wf += 1;
                }
            }
            self.cr.fix.truncate(wf);
        }
    }

    // Post-RA loop latch rotation: move small warm latches ending in an unconditional `jmp header`
    // (`E9 rel32`) immediately before their loop header so `jmp header` elides into fallthrough and
    // in-loop branches to the latch become short backward jumps (mirroring `a64gen::rotate_latches`).
    fn rotate_latches(self: &mut Self, rotated_to: &mut Vector<u32>) {
        let p = unsafe &*self.cr.pkg;
        if !p.tail || p.debug || self.cr.shrink || self.pm || self.c.dead.len() != 0 || self.jt.len() != 0 || self.c.len() < 16 || self.c.len() > 200000 {
            return;
        }
        let np = self.cr.lv.order.len();
        let nb_real = self.cr.lv.inner.len();
        let nb_blks = self.cr.blk_at.len();
        if np < 3 || nb_real < 3 || self.cr.fix.len() < 2 {
            return;
        }
        let mut any_hdr = false;
        for ph in 1..np {
            let h = self.cr.lv.order[ph] as usize;
            if self.cr.lv.inner[h] == h as u32 && !self.cr.lv.rare[h] {
                any_hdr = true;
                break;
            }
        }
        if !any_hdr {
            return;
        }
        fill(rotated_to, nb_blks, NONE);
        let mut sblks = Vector::<u64>::with_capacity(nb_blks);
        let mut known_j = Vector::<u32>::with_capacity(self.cr.fix.len() + self.cr.epi.len() + self.cr.tails.len());
        let mut intern_j = Vector::<u32>::new();
        for _pass in 0..8u32 {
            let body_n = self.c.len();
            sblks.truncate(0);
            for x in 0..nb_blks {
                let ax = self.cr.blk_at[x];
                if ax != NONE {
                    sblks.push(ax as u64 << 32 | x as u64);
                }
            }
            sblks.sort();
            let ns = sblks.len();
            known_j.truncate(0);
            for q in 0..self.cr.fix.len() {
                known_j.push((self.cr.fix[q] >> 32) as u32);
            }
            for q in 0..self.cr.epi.len() {
                known_j.push(self.cr.epi[q]);
            }
            for q in 0..self.cr.tails.len() {
                known_j.push((self.cr.tails[q] >> 32) as u32);
            }
            known_j.sort();
            intern_j.truncate(0);
            for ji in 0..self.c.jumps.len() {
                let j = self.c.jumps[ji];
                if known_j.binary_search(&j).is_err() {
                    intern_j.push(j);
                }
            }
            let mut found = false;
            let mut best_h: u32 = NONE;
            let mut best_l: u32 = NONE;
            let mut best_hs: u32 = 0;
            let mut best_ls: u32 = 0;
            let mut best_le: u32 = 0;
            let mut best_qend: usize = 0;
            let mut best_pre = false;
            let mut best_ft = false;
            for q_end in 0..self.cr.fix.len() {
                let f = self.cr.fix[q_end];
                let at = (f >> 32) as u32;
                let h = f as u32;
                if h as usize >= nb_real || rotated_to[h as usize] != NONE || self.cr.lv.inner[h as usize] != h || self.cr.lv.rare[h as usize] {
                    continue;
                }
                if at < 1 || at + 4 > body_n || self.c.b[(at - 1) as usize] != 0xE9 {
                    continue;
                }
                let hs = self.cr.blk_at[h as usize];
                if hs == NONE || hs == 0 || hs >= body_n || at < hs + 4 {
                    continue;
                }
                let le = at + 4;
                // Binary search `sblks` for the unique block `l` ending at `le` (`ls < le`, next >= `le`).
                let mut lo: usize = 0;
                let mut hi = ns;
                while lo < hi {
                    let mid = (lo + hi) / 2;
                    if (sblks[mid] >> 32) as u32 < le {
                        lo = mid + 1;
                    } else {
                        hi = mid;
                    }
                }
                if lo == 0 {
                    continue;
                }
                let real_le = if lo < ns {
                    (sblks[lo] >> 32) as u32
                } else {
                    body_n
                };
                if real_le != le {
                    continue;
                }
                let ls = (sblks[lo - 1] >> 32) as u32;
                let l = sblks[lo - 1] as u32;
                if lo >= 2 && (sblks[lo - 2] >> 32) as u32 == ls {
                    continue;
                }
                if l as usize >= nb_real || l == h || self.cr.lv.rare[l as usize] || self.cr.lv.inner[l as usize] != h || ls <= hs || le <= ls + 5 || le - ls > 64 {
                    continue;
                }
                let ph = self.cr.lv.pos[h as usize];
                let pl = self.cr.lv.pos[l as usize];
                if ph == NONE || pl == NONE || pl <= ph {
                    continue;
                }
                // Reject aliased header block start (`h_alias`).
                let mut hlo: usize = 0;
                let mut hhi = ns;
                while hlo < hhi {
                    let mid = (hlo + hhi) / 2;
                    if (sblks[mid] >> 32) as u32 < hs {
                        hlo = mid + 1;
                    } else {
                        hhi = mid;
                    }
                }
                if hlo + 1 < ns && (sblks[hlo + 1] >> 32) as u32 == hs {
                    continue;
                }
                let mut in_jumps = false;
                for q in 0..self.cr.fix.len() {
                    let fq = self.cr.fix[q];
                    let qa = (fq >> 32) as u32;
                    if qa >= hs && qa < ls && fq as u32 == l {
                        in_jumps = true;
                        break;
                    }
                }
                if !in_jumps || self.c.jumps.binary_search(&(le - 4)).is_err() {
                    continue;
                }
                let mut bad = self.stop != NONE && self.stop >= ls && self.stop < le;
                for q in 0..self.cr.rels.len() {
                    let ra = self.cr.rels[q].at;
                    if ra >= ls && ra < le {
                        bad = true;
                        break;
                    }
                }
                if !bad {
                    for q in 0..self.cr.epi.len() {
                        let ea = self.cr.epi[q];
                        if ea >= ls && ea < le {
                            bad = true;
                            break;
                        }
                    }
                }
                if !bad {
                    for q in 0..self.cr.tails.len() {
                        let ta = (self.cr.tails[q] >> 32) as u32;
                        if ta >= ls && ta < le {
                            bad = true;
                            break;
                        }
                    }
                }
                if !bad {
                    for ji in 0..intern_j.len() {
                        let j = intern_j[ji];
                        let u0 = self.c.b[j as usize] as u32;
                        let u1 = self.c.b[j as usize + 1] as u32;
                        let u2 = self.c.b[j as usize + 2] as u32;
                        let u3 = self.c.b[j as usize + 3] as u32;
                        let disp = (u0 | u1 << 8 | u2 << 16 | u3 << 24) as i32;
                        let tgt = (j as i64 + 4 + disp as i64) as u32;
                        let rj: u32 = if j < hs {
                            0
                        } else if j < ls {
                            1
                        } else if j < le - 5 {
                            2
                        } else if j >= le {
                            3
                        } else {
                            4
                        };
                        let rt: u32 = if tgt < hs {
                            0
                        } else if tgt < ls {
                            1
                        } else if tgt < le - 5 {
                            2
                        } else if tgt >= le {
                            3
                        } else {
                            4
                        };
                        if rj == 4 || rt == 4 || rj != rt {
                            bad = true;
                            break;
                        }
                    }
                }
                if bad {
                    continue;
                }
                let pre_ends_jmp = hs >= 5 && self.c.b[(hs - 5) as usize] == 0xE9 && known_j.binary_search(&(hs - 4)).is_ok();
                let ft_ends_jmp = ls >= 5 && self.c.b[(ls - 5) as usize] == 0xE9 && known_j.binary_search(&(ls - 4)).is_ok();
                found = true;
                best_h = h;
                best_l = l;
                best_hs = hs;
                best_ls = ls;
                best_le = le;
                best_qend = q_end;
                best_pre = !pre_ends_jmp;
                best_ft = !ft_ends_jmp;
                break;
            }
            if !found {
                break;
            }
            rotated_to[best_h as usize] = best_l;
            let pre_len: u32 = ast::pick(best_pre, 5u32, 0u32);
            let lbody: u32 = best_le - 5 - best_ls;
            let ft_len: u32 = ast::pick(best_ft, 5u32, 0u32);
            let mut nb = Vector::<u8>::with_capacity((body_n + pre_len + ft_len) as usize);
            nb.extend_from_slice(self.c.b[0..best_hs as usize]);
            if best_pre {
                nb.push(0xE9);
                nb.push(0);
                nb.push(0);
                nb.push(0);
                nb.push(0);
            }
            nb.extend_from_slice(self.c.b[best_ls as usize..(best_le - 5) as usize]);
            nb.extend_from_slice(self.c.b[best_hs as usize..best_ls as usize]);
            if best_ft {
                nb.push(0xE9);
                nb.push(0);
                nb.push(0);
                nb.push(0);
                nb.push(0);
            }
            nb.extend_from_slice(self.c.b[best_le as usize..body_n as usize]);
            let hs = best_hs;
            let ls = best_ls;
            let le = best_le;
            let tail_delta = pre_len as i64 + ft_len as i64 - 5;
            for k in 0..nb_blks {
                let x = self.cr.blk_at[k];
                if x == NONE {
                    continue;
                }
                self.cr.blk_at[k] = if x < hs {
                    x
                } else if x < ls {
                    x + pre_len + lbody
                } else if x < le {
                    x - ls + hs + pre_len
                } else {
                    (x as i64 + tail_delta) as u32
                };
            }
            let mut wf: usize = 0;
            for q in 0..self.cr.fix.len() {
                if q == best_qend {
                    continue;
                }
                let f = self.cr.fix[q];
                let x = (f >> 32) as u32;
                let nx = if x < hs {
                    x
                } else if x < ls {
                    x + pre_len + lbody
                } else if x < le {
                    x - ls + hs + pre_len
                } else {
                    (x as i64 + tail_delta) as u32
                };
                self.cr.fix[wf] = nx as u64 << 32 | f & 0xFFFFFFFF;
                wf += 1;
            }
            self.cr.fix.truncate(wf);
            let mut wj: usize = 0;
            for ji in 0..self.c.jumps.len() {
                let x = self.c.jumps[ji];
                if x == le - 4 {
                    continue;
                }
                let nx = if x < hs {
                    x
                } else if x < ls {
                    x + pre_len + lbody
                } else if x < le {
                    x - ls + hs + pre_len
                } else {
                    (x as i64 + tail_delta) as u32
                };
                self.c.jumps[wj] = nx;
                wj += 1;
            }
            self.c.jumps.truncate(wj);
            if best_pre {
                let pa = hs + 1;
                self.cr.fix.push(pa as u64 << 32 | best_h as u64);
                self.c.jumps.push(pa);
            }
            if best_ft {
                let fa = ls + pre_len + lbody + 1;
                self.cr.fix.push(fa as u64 << 32 | best_l as u64);
                self.c.jumps.push(fa);
            }
            self.c.jumps.sort();
            for q in 0..self.cr.epi.len() {
                let x = self.cr.epi[q];
                self.cr.epi[q] = if x < hs {
                    x
                } else if x < ls {
                    x + pre_len + lbody
                } else if x < le {
                    x - ls + hs + pre_len
                } else {
                    (x as i64 + tail_delta) as u32
                };
            }
            if self.cr.epi.len() > 1 {
                self.cr.epi.sort();
            }
            for q in 0..self.cr.tails.len() {
                let t = self.cr.tails[q];
                let x = (t >> 32) as u32;
                let nx = if x < hs {
                    x
                } else if x < ls {
                    x + pre_len + lbody
                } else if x < le {
                    x - ls + hs + pre_len
                } else {
                    (x as i64 + tail_delta) as u32
                };
                self.cr.tails[q] = nx as u64 << 32 | t & 0xFFFFFFFF;
            }
            for q in 0..self.cr.rels.len() {
                let x = self.cr.rels[q].at;
                self.cr.rels.index_mut(q).at = if x < hs {
                    x
                } else if x < ls {
                    x + pre_len + lbody
                } else if x < le {
                    x - ls + hs + pre_len
                } else {
                    (x as i64 + tail_delta) as u32
                };
            }
            for q in 0..self.c.in_at.len() {
                let x = self.c.in_at[q];
                self.c.in_at[q] = if x < hs {
                    x
                } else if x < ls {
                    x + pre_len + lbody
                } else if x < le {
                    x - ls + hs + pre_len
                } else {
                    (x as i64 + tail_delta) as u32
                };
            }
            if self.stop != NONE && self.stop <= body_n {
                let x = self.stop;
                self.stop = if x < hs {
                    x
                } else if x < ls {
                    x + pre_len + lbody
                } else if x < le {
                    x - ls + hs + pre_len
                } else {
                    (x as i64 + tail_delta) as u32
                };
            }
            self.c.b = nb;
        }
    }

    // `finish_in` with the prologue's code (`pro`, `pro_warm`) and pooled scratch (`fin`), kept across bodies.
    fn finish(self: &mut Self, s: u32) bool {
        let mut pro = replace(&mut self.pro, x::Code::new());
        let mut pro_warm = replace(&mut self.pro_warm, x::Code::new());
        let mut f = replace(&mut self.fin, FinScratch::new());
        pro.clear();
        pro_warm.clear();
        f.clear();
        let ok = self.finish_in(s, &mut pro, &mut pro_warm, &mut f);
        self.pro = pro;
        self.pro_warm = pro_warm;
        self.fin = f;
        return ok;
    }

    fn finish_in(self: &mut Self, s: u32, pro: &mut x::Code, pro_warm: &mut x::Code, f: &mut FinScratch) bool {
        let sw = self.cr.shrink;
        let csr_sw = sw && self.warm_sp;
        let ra = if sw {
            self.cr.rare_at(self.c.len())
        } else {
            0
        };
        // A last jump to the epilogue falls through instead, and so does the one before it when the block
        // between held only that jump: one step per jump.
        while self.cr.epi.len() != 0 && self.cr.epi[self.cr.epi.len() - 1] + 4 == self.c.len() {
            let _ = self.cr.epi.pop();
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
        let nt = self.cr.tails.len();
        let mut reached = false;
        for q in 0..self.cr.fix.len() + self.jt.len() {
            let k = self.branch_of(q).1;
            reached = reached || k != NONE && self.cr.blk_at[k as usize] >= self.c.len();
        }
        if !sw && nt != 0 && !reached && self.cr.epi.len() == 0 && self.cr.canary < 0 && (self.cr.tails[nt - 1] >> 32) as u32 + 4 == self.c.len() {
            ends = true;
            last = self.cr.tails[nt - 1] as u32;
            let _ = self.cr.tails.pop();
            let _ = self.c.jumps.pop();
            let nc = self.c.len();
            self.cut(nc as usize - 5);
        }
        let mut rotated_to = Vector::<u32>::new();
        if !ends {
            self.postcfg_merge_tails();
            if self.postcfg_reorder() {
                while self.cr.epi.len() != 0 && self.cr.epi[self.cr.epi.len() - 1] + 4 == self.c.len() {
                    let _ = self.cr.epi.pop();
                    let _ = self.c.jumps.pop();
                    let nc = self.c.len();
                    self.cut(nc as usize - 5);
                    let new_n = nc - 5;
                    for k in 0..self.cr.blk_at.len() {
                        if self.cr.blk_at[k] != NONE && self.cr.blk_at[k] > new_n {
                            self.cr.blk_at[k] = new_n;
                        }
                    }
                }
            }
            self.rotate_latches(&mut rotated_to);
            self.postcfg_cleanup_branches();
        } else {
            self.rotate_latches(&mut rotated_to);
        }
        // Microsoft x64 unwinds an rsp the prologue moves by constants only, or one a frame register gives
        // back: an over-aligned frame keeps the allocated frame's bottom in a callee-saved register the body
        // leaves alone (the unwind information's frame register), then aligns rsp.
        let mut fp: u8 = NOREG;
        if self.win && self.cr.max_align > 16 {
            // r15 first, which no value holds (`func_body` keeps it out of `xfix`); an inline assembly
            // statement may name it.
            let free: [u8; 7] = [15, 3, 6, 7, 12, 13, 14];
            for r in free {
                if fp == NOREG && (self.cr.csr & bit(r)) == 0 {
                    fp = r;
                }
            }
            if fp == NOREG {
                return self.cr.refuse("a frame aligned past 16 bytes on Windows that uses every callee-saved register");
            }
            self.cr.csr |= bit(fp);
        }
        let mut pm_csr = if self.pm {
            ast::pick(self.win, PM_X_WIN | PM_V_WIN, PM_X_SYSV | PM_V_SYSV)
        } else {
            0u64
        };
        // On a pure-leaf `preserve_most` body with no calls, asm, or tail jumps, save only the
        // registers the body actually writes (`self.c.written`).
        if pm_csr != 0 && !self.called && self.cr.canary < 0 && (self.cr.opf & (lv::OP_ASM | lv::OP_VASTART | lv::OP_SYS)) == 0 && self.cr.tails.len() == 0 && !ends {
            pm_csr &= self.c.written | self.cr.csr;
        }
        let csr = self.cr.csr | pm_csr;
        for r in 0..16u32 {
            if (csr & bit(r as u8)) != 0 {
                f.regs.push(r as u8);
            }
        }
        // The vector registers to save (Microsoft x64, and preserve-most on both ABIs), as xmm numbers.
        for r in V0 as u32..32u32 {
            if (csr & bit(r as u8)) != 0 {
                f.xregs.push(r as u8 - V0);
            }
        }
        let npush = f.regs.len() as u32;
        let omit = self.fb == x::IN;
        // The call left rsp 8 past a multiple of 16; `push rbp` (with a frame pointer), the pushes and the
        // locals end on one. The vector registers' save area tops the locals, 16-aligned.
        // A System V body that calls nothing (no canary check either) and keeps nothing 16-aligned for
        // other code (no slot aligned past 8, no inline assembly) leaves rsp where it falls.
        // A Microsoft x64 body that calls nothing and keeps nothing on the stack but saved registers (no slot,
        // spill or frame register) needs neither the callees' home area nor an aligned frame.
        let bare = !self.pm && self.win && !self.called && self.cr.canary < 0 && (self.cr.opf & lv::OP_ASM) == 0 && omit && fp == NOREG && self.cr.spill_base == self.out_size && self.cr.spill_top == 0 && self.cr.max_align <= 16;
        let b = self.cr.b();
        let win_leaf = self.win && !self.called && self.cr.canary < 0 && (self.cr.opf & lv::OP_ASM) == 0 && omit && fp == NOREG && f.xregs.len() == 0 && self.cr.max_align <= 16;
        let mut leaf = !self.pm && (!self.win && !self.called && self.cr.canary < 0 && (self.cr.opf & lv::OP_ASM) == 0 || bare || win_leaf);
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
        let mut gp_save: u32 = 0;
        let mut total: u32 = 0;
        let mut rbp_off: u32 = NONE;
        let mut rbp_save_at: u32 = 0;
        let mut push_end: u32 = 0;
        let mut alloc_end: u32 = 0;
        let mut fp_at: u32 = 0;
        if csr_sw {
            gp_save = xsave + 16 * f.xregs.len() as u32;
            total = gp_save + 8 * (npush + (!omit) as u32);
            if (total & 15) == 0 {
                total += 8;
            }
            if !omit {
                rbp_off = total - 8;
            }
            if omit {
                self.c.rebase(total as i32 - 8);
            }
            pro_warm.alu_ri(x::SUB, 8, x::RSP, total as i32);
            if !omit {
                pro.store(8, x::RBP, x::at(x::RSP, rbp_off as i32));
                rbp_save_at = pro.len();
                pro.lea(x::RBP, x::at(x::RSP, rbp_off as i32));
            }
            for k in 0..f.regs.len() {
                pro.store(8, f.regs[k], x::at(x::RSP, (gp_save + 8 * k as u32) as i32));
                f.push_at.push(pro.len());
            }
            for j in 0..f.xregs.len() {
                pro.vstore(16, f.xregs[j], x::at(x::RSP, (xsave + 16 * j as u32) as i32));
                f.xsave_at.push(pro.len());
            }
        } else {
            local += 16 * f.xregs.len() as u32;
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
            for k in 0..f.regs.len() {
                pro.push(f.regs[k]);
                f.push_at.push(pro.len());
            }
            push_end = pro.len();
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
            alloc_end = pro.len();
            for j in 0..f.xregs.len() {
                pro.vstore(16, f.xregs[j], x::at(x::RSP, (xsave + 16 * j as u32) as i32));
                f.xsave_at.push(pro.len());
            }
            if fp != NOREG {
                pro.mov_rr(8, fp, x::RSP);
                fp_at = pro.len();
            }
            if self.cr.max_align > 16 {
                pro.alu_ri(x::AND, 8, x::RSP, -(self.cr.max_align as i32));
            }
        }
        let pl = pro.len();
        let pl_warm = pro_warm.len();
        if self.win && (pl > 255 || pl_warm > 255) {
            return self.cr.refuse("a prologue past 255 bytes on Windows");
        }
        // The bytes before the body: the prologue, `pro_warm` under CSR-only shrink-wrap, none when full shrink-wrapped.
        let lead = if csr_sw {
            pl_warm
        } else if sw {
            0
        } else {
            pl
        };
        let body_n = self.c.len();
        // Whether the body's last code falls into the epilogue: not a panic, a trap or a live jump.
        let nj = self.c.jumps.len();
        let last_e9 = nj != 0 && self.c.jumps[nj - 1] + 4 == body_n && self.c.b[body_n as usize - 5] == 0xE9 && self.c.dead.binary_search(
            &self.c.jumps[nj - 1],
        ).is_err();
        let falls = body_n == 0 || self.stop != body_n && !last_e9;
        // Before the epilogue proper, which Microsoft x64's unwinder reads instruction by instruction; not
        // when the result is a 32-byte vector in ymm0.
        if !ymm_parts(&self.cr.self_lay) {
            self.upper_clear();
        }
        let core_at = self.c.len();
        // The canary's check: on a mismatch `__stack_chk_fail`, which does not return.
        if self.cr.canary >= 0 {
            self.guard(S0);
            self.c.rm(0, 0x33, true, S0, x::at(x::RSP, self.cr.canary as i32), false);
            self.c.byte(0x74);
            self.c.byte(5);
            self.call_sym("__stack_chk_fail");
        }
        // The epilogue: under Microsoft x64 the vector registers back, then the form its unwinder knows
        // (`add rsp`, or `lea rsp` from the frame register, the pops, `ret`).
        let mut csr_end = core_at;
        if csr_sw {
            for j in 0..f.xregs.len() {
                self.c.vload(16, f.xregs[j], x::at(x::RSP, (xsave + 16 * j as u32) as i32));
            }
            for k in 0..f.regs.len() {
                self.c.load(8, false, f.regs[k], x::at(x::RSP, (gp_save + 8 * k as u32) as i32));
            }
            if !omit {
                self.c.load(8, false, x::RBP, x::at(x::RSP, rbp_off as i32));
            }
            csr_end = self.c.len();
            self.c.alu_ri(x::ADD, 8, x::RSP, total as i32);
        } else if self.win {
            let base = ast::pick(fp != NOREG, fp, x::RSP);
            for j in 0..f.xregs.len() {
                self.c.vload(16, f.xregs[j], x::at(base, (xsave + 16 * j as u32) as i32));
            }
            if fp != NOREG {
                self.c.lea(x::RSP, x::at(fp, local as i32));
            } else if local != 0 {
                self.c.alu_ri(x::ADD, 8, x::RSP, local as i32);
            }
            let mut k = f.regs.len();
            while k > 0 {
                k -= 1;
                self.c.pop(f.regs[k]);
            }
            if !omit {
                self.c.pop(x::RBP);
            }
        } else if omit {
            if local != 0 {
                self.c.alu_ri(x::ADD, 8, x::RSP, local as i32);
            }
            let mut k = f.regs.len();
            while k > 0 {
                k -= 1;
                self.c.pop(f.regs[k]);
            }
        } else if npush != 0 {
            if f.xregs.len() != 0 {
                if self.cr.max_align > 16 || (self.cr.opf & lv::OP_ASM) != 0 {
                    self.c.lea(x::RSP, x::at(x::RBP, -((8 * npush + local) as i32)));
                }
                for j in 0..f.xregs.len() {
                    self.c.vload(16, f.xregs[j], x::at(x::RSP, (xsave + 16 * j as u32) as i32));
                }
            }
            self.c.lea(x::RSP, x::at(x::RBP, -8 * npush as i32));
            let mut k = f.regs.len();
            while k > 0 {
                k -= 1;
                self.c.pop(f.regs[k]);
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
        f.tpl.extend_from_slice(self.c.b[body_n as usize..epi_end as usize]);
        let en = epi_end - body_n;
        if !(falls || ends || self.cr.canary >= 0 || self.epi_reached(sw, ra, body_n, en <= 5, &mut f.thru)) {
            self.cut(body_n as usize);
            // Microsoft x64's unwinder looks a frame's return address up as it is: after a last call that does
            // not return, a trap keeps it in the function's code.
            if self.win && self.stop == body_n {
                self.c.byte(0xCC);
            }
        }
        let mut wepi = Vector::<u32>::new();
        if sw {
            // The warm code's jumps to the epilogue become its `ret` (plus `add rsp, total` under `csr_sw`),
            // with the upper halves' clear before; when longer than 5 bytes, redirect to `wret`.
            let vzu_n = core_at - body_n;
            let sp_n = ast::pick(csr_sw, core_end - csr_end, 0u32);
            let wn = vzu_n + sp_n + 1;
            let mut w: usize = 0;
            for q in 0..self.cr.epi.len() {
                let at = self.cr.epi[q];
                if at >= ra {
                    self.cr.epi[w] = at;
                    w += 1;
                    continue;
                }
                if wn <= 5 {
                    for k in 0..5u32 {
                        self.c.b[(at - 1 + k) as usize] = if k < vzu_n {
                            f.tpl[k as usize]
                        } else if k < vzu_n + sp_n {
                            f.tpl[(csr_end - body_n + k - vzu_n) as usize]
                        } else if k == vzu_n + sp_n {
                            0xC3
                        } else {
                            0xCC
                        };
                    }
                    self.drop_jump(at);
                } else {
                    wepi.push(at);
                }
            }
            self.cr.epi.truncate(w);
        }
        let mut ind_tail = ends && (last == NONE || last >= TAIL_REG);
        let mut wtails = Vector::<u64>::new();
        for q in 0..self.cr.tails.len() {
            let at = (self.cr.tails[q] >> 32) as u32;
            let os = self.cr.tails[q] as u32;
            if os == NONE || os >= TAIL_REG {
                ind_tail = true;
            }
            if csr_sw && at < ra {
                wtails.push(self.cr.tails[q]);
                continue;
            }
            if sw && at < ra || core_end == body_n {
                // From the warm code, which has no frame, or with an epilogue of `ret` alone: the callee's
                // jump in the jump's place.
                self.drop_jump(at);
                if os == NONE || os >= TAIL_REG {
                    let jr = jmp_reg(ast::pick(os == NONE, S1, os as u8), self.win);
                    for k in 0..5u32 {
                        self.c.b[(at - 1 + k) as usize] = jr[k as usize];
                    }
                } else {
                    self.cr.rels.push(CRel { at: at, kind: x::R_PLT32, sym: os, addend: -4 });
                }
                continue;
            }
            let to = self.c.len();
            self.c.land(at, to);
            for k in body_n..core_end {
                self.c.byte(f.tpl[(k - body_n) as usize]);
            }
            self.tail_jump(os);
        }
        // An epilogue no longer than a jump (no canary check) takes each jump's place, the bytes left over
        // traps after its `ret`.
        if en <= 5 && self.cr.canary < 0 && self.cr.epi.len() != 0 {
            let mut w: usize = 0;
            let mut q: usize = 0;
            for j in 0..self.c.jumps.len() {
                let at = self.c.jumps[j];
                if q < self.cr.epi.len() && self.cr.epi[q] == at {
                    for k in 0..5u32 {
                        self.c.b[(at - 1 + k) as usize] = if k < en {
                            f.tpl[k as usize]
                        } else {
                            0xCC
                        };
                    }
                    q += 1;
                } else {
                    self.c.jumps[w] = at;
                    w += 1;
                }
            }
            assert(q == self.cr.epi.len(), "x64gen: every jump to the epilogue is a jump");
            self.c.jumps.truncate(w);
            self.cr.epi.truncate(0);
        }
        // Branches: through a block that is one jump alone, to that jump's target (at most 8 steps; a
        // jump to the epilogue's start).
        f.thru.clear();
        for q in 0..self.cr.fix.len() {
            let at = (self.cr.fix[q] >> 32) as u32;
            if self.c.b[at as usize - 1] == 0xE9 {
                f.thru.insert(at - 1, self.cr.blk_at[(self.cr.fix[q] as u32) as usize]);
            }
        }
        for q in 0..self.cr.epi.len() {
            f.thru.insert(self.cr.epi[q] - 1, body_n);
        }
        for q in 0..wepi.len() {
            f.thru.insert(wepi[q] - 1, body_n);
        }
        // Shrink-wrapped: per target, its entry or exit stub; the warm code's `ret`. The framed code's
        // epilogue and sibling calls end here; each entry stub's start and end (Microsoft x64's unwind
        // information covers them apart).
        let tails_end = self.c.len();
        let wstub_start = tails_end;
        let mut wret = NONE;
        if csr_sw {
            for q in 0..wtails.len() {
                let at = (wtails[q] >> 32) as u32;
                let os = wtails[q] as u32;
                let to = self.c.len();
                self.c.land(at, to);
                for k in body_n..core_at {
                    self.c.byte(f.tpl[(k - body_n) as usize]);
                }
                for k in csr_end..core_end {
                    self.c.byte(f.tpl[(k - body_n) as usize]);
                }
                self.tail_jump(os);
            }
            let mut need_wret = wepi.len() != 0;
            if !need_wret {
                for q in 0..self.cr.fix.len() + self.jt.len() {
                    let (at, k) = self.branch_of(q);
                    if k == NONE || at >= ra {
                        continue;
                    }
                    let mut to = self.cr.blk_at[k as usize];
                    for _ in 0..8 {
                        switch f.thru.get(&to) {
                            Some(x) => {
                                to = *x;
                            },
                            None => {
                                break;
                            },
                        }
                    }
                    if to >= body_n {
                        need_wret = true;
                        break;
                    }
                }
            }
            if need_wret {
                wret = self.c.len();
                for k in body_n..core_at {
                    self.c.byte(f.tpl[(k - body_n) as usize]);
                }
                for k in csr_end..core_end {
                    self.c.byte(f.tpl[(k - body_n) as usize]);
                }
                self.c.ret();
                for q in 0..wepi.len() {
                    self.c.land(wepi[q], wret);
                }
            }
        }
        let wstub_end = self.c.len();
        // Whether the prologue goes before the first framed block.
        let mut inl = false;
        // Per jump table entry, its target's position (`f.jto`).
        for q in 0..self.cr.fix.len() + self.jt.len() {
            let (at, k) = self.branch_of(q);
            if k == NONE {
                f.jto.push(self.jt[q - self.cr.fix.len()].3 & ~JT_CODE);
                continue;
            }
            let mut to = self.cr.blk_at[k as usize];
            for _ in 0..8 {
                switch f.thru.get(&to) {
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
                // From the warm code to the epilogue: a `ret` (plus `add rsp, total` under `csr_sw`).
                if wret == NONE {
                    wret = self.c.len();
                    for k in body_n..core_at {
                        self.c.byte(f.tpl[(k - body_n) as usize]);
                    }
                    self.c.ret();
                }
                to = wret;
            } else if sw && at < ra && to == ra && q < self.cr.fix.len() {
                // A jump into the first framed block: the prologue goes before it (`relax`), the warm code's
                // jumps land there; a table's entry takes a stub.
                inl = true;
            } else if sw && at < ra && to >= ra {
                to = (switch f.enter.get(&to) {
                    Some(e) => *e,
                    None => {
                        // Into the framed code: the prologue, then the jump.
                        let e = self.c.len();
                        for k in 0..pl {
                            self.c.byte(pro.b[k as usize]);
                        }
                        let j = self.c.jmp32();
                        self.c.land(j, to);
                        f.enter.insert(to, e);
                        f.stubs.push(e);
                        f.stubs.push(self.c.len());
                        e
                    },
                });
            } else if sw && at >= ra && to < ra {
                to = (switch f.leave.get(&to) {
                    Some(e) => *e,
                    None => {
                        // Out of the framed code: the epilogue's CSR restores (plus rsp restore when not `csr_sw`),
                        // then the jump.
                        let e = self.c.len();
                        let leave_end = ast::pick(csr_sw, csr_end, core_end);
                        for k in core_at..leave_end {
                            self.c.byte(f.tpl[(k - body_n) as usize]);
                        }
                        let j = self.c.jmp32();
                        self.c.land(j, to);
                        f.leave.insert(to, e);
                        e
                    },
                });
            }
            if q >= self.cr.fix.len() {
                f.jto.push(to);
                continue;
            }
            if !sw && self.c.b[at as usize - 1] == 0xE9 && to < self.c.len() && self.c.b[to as usize] == 0xC3 {
                // A jump to a `ret`: that `ret`, the bytes after it traps.
                self.c.b[at as usize - 1] = 0xC3;
                for k in 0..4u32 {
                    self.c.b[(at + k) as usize] = 0xCC;
                }
                f.rets.push(at);
                continue;
            }
            self.c.land(at, to);
        }
        if f.rets.len() != 0 {
            f.rets.sort();
            let mut w: usize = 0;
            let mut q: usize = 0;
            for j in 0..self.c.jumps.len() {
                let at = self.c.jumps[j];
                while q < f.rets.len() && f.rets[q] < at {
                    q += 1;
                }
                if q < f.rets.len() && f.rets[q] == at {
                    continue;
                }
                self.c.jumps[w] = at;
                w += 1;
            }
            self.c.jumps.truncate(w);
        }
        for q in 0..self.cr.epi.len() {
            self.c.land(self.cr.epi[q], body_n);
        }
        // A block of one jump that every branch went past (`thru`): `relax` drops it when nothing reaches it,
        // and then the jump before it when that one reaches what follows.
        for q in 0..self.cr.fix.len() {
            f.cands.push((self.cr.fix[q] >> 32) as u32);
        }
        self.c.unreached(&f.cands, &f.jto);
        self.calls.truncate(0);
        if (self.cr.p().split & ob::SPLIT_FUNCS) != 0 {
            if self.mir_used {
                // `cr.blk_at` is indexed by MIR block `b`, not LIR block `k`: map call offsets via `mir.mf.blocks[b].lir_blk`.
                let lv = &self.cr.lv;
                let mf = &self.mir.mf;
                let tmp = &mut self.cr.ctmp;
                tmp.truncate(0);
                for b in 0..mf.blocks.len() {
                    if b < self.cr.blk_at.len() && self.cr.blk_at[b] != NONE && self.cr.blk_at[b] < body_n {
                        tmp.push(self.cr.blk_at[b] as u64 << 32 | b as u64);
                    }
                }
                tmp.sort();
                let nb = tmp.len();
                for q in 0..self.cr.rels.len() {
                    let r = self.cr.rels[q];
                    if r.kind != x::R_PLT32 {
                        continue;
                    }
                    let w = if r.at >= body_n {
                        ob::CALL_UNIT
                    } else {
                        let mut lo: usize = 0;
                        let mut hi = nb;
                        while lo < hi {
                            let mid = (lo + hi) / 2;
                            if (tmp[mid] >> 32) as u32 <= r.at {
                                lo = mid + 1;
                            } else {
                                hi = mid;
                            }
                        }
                        if lo == 0 {
                            continue;
                        }
                        let mb = (tmp[lo - 1] as u32) as usize;
                        let lk = mf.blocks[mb].lir_blk;
                        if lk != NONE && lk as usize < lv.inner.len() {
                            lv.runs(lk, ob::CALL_UNIT)
                        } else if (mf.blocks[mb].flags & BLOCK_RARE) != 0 {
                            0u32
                        } else {
                            ob::CALL_UNIT
                        }
                    };
                    if w != 0 {
                        tmp.push(r.sym as u64 << 32 | w as u64);
                    }
                }
                let n = tmp.len();
                tmp[nb..n].sort();
                let mut q = nb;
                while q < n {
                    let to = (tmp[q] >> 32) as u32;
                    let mut w: u64 = 0;
                    while q < n && (tmp[q] >> 32) as u32 == to {
                        w += tmp[q] & 0xFFFFFFFF;
                        q += 1;
                    }
                    self.calls.push(ob::OCall { from: 0, to: to, w: w.min(0xFFFFFFFF) as u32 });
                }
            } else {
                place::calls_of(
                    &mut self.calls,
                    &self.cr.lv,
                    &self.cr.blk_at,
                    &self.cr.rels,
                    x::R_PLT32,
                    body_n,
                    0,
                    &mut self.cr.ctmp,
                );
            }
        }
        // Every jump that reaches in 2 bytes takes them; the relocations move with the code.
        // The line rows and the epilogue's start move with them.
        for q in 0..self.cr.rels.len() {
            f.ats.push(self.cr.rels[q].at);
        }
        for q in 0..self.cr.rows.len() {
            f.ats.push(((self.cr.rows[q] >> 32) as u32).min(body_n));
        }
        f.ats.extend_from_slice(&f.jto);
        let cjt0 = f.ats.len();
        for q in 0..self.cjt.len() {
            f.ats.push(self.cjt[q].3);
            f.ats.push(self.cjt[q].4);
        }
        // Each loop that holds a call, in a block that is not rare: its first byte and the end of its last
        // such block of the body, for `line_fit`.
        let lp0 = f.ats.len();
        if self.cr.p().fit_lines {
            let lv = &self.cr.lv;
            for q in 0..self.cr.blk_at.len() {
                if self.cr.blk_at[q] != NONE && self.cr.blk_at[q] < body_n {
                    f.starts.push(self.cr.blk_at[q]);
                }
            }
            f.starts.sort();
            f.lend.resize_default(lv.inner.len());
            f.lcalls.resize_default(lv.inner.len());
            if self.mir_used {
                let mf = &self.mir.mf;
                let mut lstart = Vector::<u32>::new();
                fill(&mut lstart, lv.inner.len(), NONE);
                for mb in 0..mf.blocks.len() {
                    if mb >= self.cr.blk_at.len() || self.cr.blk_at[mb] == NONE || self.cr.blk_at[mb] >= body_n {
                        continue;
                    }
                    let j = mf.blocks[mb].lir_blk;
                    if j == NONE || j as usize >= lv.rare.len() || lv.rare[j as usize] {
                        continue;
                    }
                    let at = self.cr.blk_at[mb];
                    let mut n: usize = 0;
                    let mut hi = f.starts.len();
                    while n < hi {
                        let mid = (n + hi) / 2;
                        if f.starts[mid] <= at {
                            n = mid + 1;
                        } else {
                            hi = mid;
                        }
                    }
                    let e = if n < f.starts.len() {
                        f.starts[n]
                    } else {
                        body_n
                    };
                    let lpos = lv.pos[j as usize];
                    let call = lpos != NONE && lpos as usize + 1 < self.cr.cpos.len() && self.cr.cpos[lpos as usize + 1] != self.cr.cpos[lpos as usize];
                    let mut h = lv.inner[j as usize];
                    while h != NONE {
                        if lstart[h as usize] == NONE || at < lstart[h as usize] {
                            lstart[h as usize] = at;
                        }
                        if f.lend[h as usize] < e {
                            *f.lend.index_mut(h as usize) = e;
                        }
                        if call {
                            *f.lcalls.index_mut(h as usize) = true;
                        }
                        h = lv.parent[h as usize];
                    }
                }
                for q in 1..lv.order.len() {
                    let k = lv.order[q] as usize;
                    if lv.inner[k] == k as u32 && f.lcalls[k] && lstart[k] != NONE && lstart[k] < f.lend[k] {
                        f.ats.push(lstart[k]);
                        f.ats.push(f.lend[k]);
                    }
                }
            } else {
                for q in 0..lv.order.len() {
                    let j = lv.order[q] as usize;
                    if lv.rare[j] || self.cr.blk_at[j] == NONE || self.cr.blk_at[j] >= body_n {
                        continue;
                    }
                    // The next block's first byte. Each step halves the range: at most 32 steps.
                    let mut n: usize = 0;
                    let mut hi = f.starts.len();
                    while n < hi {
                        let mid = (n + hi) / 2;
                        if f.starts[mid] <= self.cr.blk_at[j] {
                            n = mid + 1;
                        } else {
                            hi = mid;
                        }
                    }
                    let e = if n < f.starts.len() {
                        f.starts[n]
                    } else {
                        body_n
                    };
                    let call = self.cr.cpos[q + 1] != self.cr.cpos[q];
                    let mut h = lv.inner[j];
                    // At most one step per enclosing loop.
                    while h != NONE {
                        if f.lend[h as usize] < e {
                            *f.lend.index_mut(h as usize) = e;
                        }
                        if call {
                            *f.lcalls.index_mut(h as usize) = true;
                        }
                        h = lv.parent[h as usize];
                    }
                }
                for q in 1..lv.order.len() {
                    let k = lv.order[q] as usize;
                    if lv.inner[k] == k as u32 && f.lcalls[k] {
                        f.ats.push(self.cr.blk_at[k]);
                        f.ats.push(f.lend[k]);
                    }
                }
            }
        }
        let nlp = (f.ats.len() - lp0) / 2;
        f.ats.extend_from_slice(&f.stubs);
        f.ats.push(wstub_start);
        f.ats.push(wstub_end);
        f.ats.push(tails_end);
        f.ats.push(ra);
        f.ats.push(body_n);
        // Innermost hot loops start at 16-byte boundaries (`Package.align_loops`); skip cold functions and
        // outer loops enclosing an inner loop to avoid multi-byte NOP padding bloat.
        let is_cold = self.cr.p().syms[s as usize].cold;
        if self.cr.p().align_loops && !is_cold {
            if self.mir_used {
                // Identify exact emitted innermost hot MIR loop headers: at most ONE header per
                // innermost hot LIR loop `h` (the earliest emitted non-rare MIR block in `h` that
                // receives a non-rare backward edge from inside `h`, handling loop rotation cleanly
                // while ignoring cold-to-hot rejoin edges from safepoint/panic/unlikely blocks).
                let lv = &self.cr.lv;
                let mf = &self.mir.mf;
                let nmb = mf.blocks.len();
                let mut seen_loop = Vector::<bool>::new();
                fill(&mut seen_loop, lv.inner.len(), false);
                for mb in 1..nmb {
                    let blk = mf.blocks[mb];
                    if (blk.flags & BLOCK_RARE) != 0 || blk.loop_depth == 0 || mb >= self.cr.blk_at.len() || self.cr.blk_at[mb] == NONE || self.cr.blk_at[mb] >= body_n {
                        continue;
                    }
                    let lk = blk.lir_blk;
                    if lk == NONE || lk as usize >= lv.inner.len() || lv.rare[lk as usize] {
                        continue;
                    }
                    let lh = lv.inner[lk as usize];
                    if lh == NONE || seen_loop[lh as usize] {
                        continue;
                    }
                    let mut has_child = false;
                    for q2 in 1..lv.order.len() {
                        let k2 = lv.order[q2] as usize;
                        if lv.inner[k2] == k2 as u32 && lv.parent[k2] == lh {
                            has_child = true;
                            break;
                        }
                    }
                    if has_child {
                        seen_loop[lh as usize] = true;
                        continue;
                    }
                    let mut has_back = false;
                    for p in mb..nmb {
                        let pb = mf.blocks[p];
                        if (pb.flags & BLOCK_RARE) != 0 || pb.loop_depth < blk.loop_depth {
                            continue;
                        }
                        if pb.succ0 == mb as u32 || pb.succ1 == mb as u32 {
                            let plk = pb.lir_blk;
                            if plk != NONE && plk as usize < lv.inner.len() && !lv.rare[plk as usize] && lv.inner[plk as usize] == lh {
                                has_back = true;
                                break;
                            }
                        }
                    }
                    if has_back {
                        seen_loop[lh as usize] = true;
                        f.heads.push(self.cr.blk_at[mb]);
                    }
                }
                f.heads.sort();
                let mut wr: usize = 0;
                for i in 0..f.heads.len() {
                    if wr == 0 || f.heads[i] != f.heads[wr - 1] {
                        f.heads[wr] = f.heads[i];
                        wr += 1;
                    }
                }
                f.heads.truncate(wr);
            } else {
                let lv = &self.cr.lv;
                for q in 1..lv.order.len() {
                    let k = lv.order[q] as usize;
                    if lv.inner[k] != k as u32 || lv.rare[k] || self.cr.blk_at[k] == NONE || self.cr.blk_at[k] >= body_n {
                        continue;
                    }
                    let mut has_child = false;
                    for q2 in 1..lv.order.len() {
                        let k2 = lv.order[q2] as usize;
                        if lv.inner[k2] == k2 as u32 && lv.parent[k2] == k as u32 {
                            has_child = true;
                            break;
                        }
                    }
                    if !has_child {
                        let top = if k < rotated_to.len() && rotated_to[k] != NONE {
                            self.cr.blk_at[rotated_to[k] as usize]
                        } else {
                            self.cr.blk_at[k]
                        };
                        f.heads.push(top);
                    }
                }
                f.heads.sort();
            }
            if inl {
                if let Ok(h) = f.heads.binary_search(&ra) {
                    let _ = f.heads.remove(h);
                }
            }
        }
        let ins_at = ast::pick(inl, ra, x::NO_INS);
        let ins_n = ast::pick(inl, pl, 0);
        self.c.relax(&mut f.ats, &f.heads, lead, ins_at, pro.b[0..ins_n as usize]);
        for q in 0..self.cr.rels.len() {
            self.cr.rels.index_mut(q).at = f.ats[q];
        }
        let nr = self.cr.rels.len();
        for q in 0..self.cr.rows.len() {
            self.cr.rows[q] = f.ats[nr + q] as u64 << 32 | self.cr.rows[q] & 0xFFFFFFFF;
        }
        for q in 0..f.jto.len() {
            f.jto[q] = f.ats[nr + self.cr.rows.len() + q];
        }
        // Patch compact jump tables' `lea [rip + min_off]`, `movzx` width, and `.rodata` bytes before emitting code.
        for ci in 0..self.cjt.len() {
            let (jt_start, span, ro_off, _, _, rel_idx) = self.cjt[ci];
            let movzx_at = f.ats[cjt0 + 2 * ci] as usize;
            let lea_disp_at = f.ats[cjt0 + 2 * ci + 1] as usize;
            let mut min_off = NONE;
            let mut max_off = 0u32;
            for x in 0..span as usize {
                let to = f.jto[jt_start as usize + x];
                if to < min_off {
                    min_off = to;
                }
                if to > max_off {
                    max_off = to;
                }
            }
            let disp = ((min_off as i64 - (lea_disp_at as i64 + 4)) as i32) as u32;
            self.c.b[lea_disp_at] = (disp & 0xFF) as u8;
            self.c.b[lea_disp_at + 1] = (disp >> 8 & 0xFF) as u8;
            self.c.b[lea_disp_at + 2] = (disp >> 16 & 0xFF) as u8;
            self.c.b[lea_disp_at + 3] = (disp >> 24 & 0xFF) as u8;
            let range = max_off - min_off;
            if range <= 255 {
                let ro = self.cr.obj().secs.index_mut(ob::S_RODATA as usize);
                for x in 0..span as usize {
                    ro.bytes[ro_off as usize + x] = (f.jto[jt_start as usize + x] - min_off) as u8;
                }
            } else if range <= 65535 {
                // Upgrade 5-byte `movzx r10d, byte ptr [r11 + r10]` -> `movzx r10d, word ptr [r11 + 2*r10]`.
                self.c.b[movzx_at] = 0x47;
                self.c.b[movzx_at + 1] = 0x0F;
                self.c.b[movzx_at + 2] = 0xB7;
                self.c.b[movzx_at + 3] = 0x14;
                self.c.b[movzx_at + 4] = 0x53;
                let mut bs = Vector::<u8>::new();
                for x in 0..span as usize {
                    let v = f.jto[jt_start as usize + x] - min_off;
                    bs.push((v & 0xFF) as u8);
                    bs.push((v >> 8 & 0xFF) as u8);
                }
                let new_tk = self.cr.rodata_sym("__sc_tab.", &bs, 1);
                self.cr.rels.index_mut(rel_idx as usize).sym = new_tk;
            } else {
                // Upgrade 5-byte `movzx` -> `mov r10d, dword ptr [r11 + 4*r10]; nop`.
                self.c.b[movzx_at] = 0x47;
                self.c.b[movzx_at + 1] = 0x8B;
                self.c.b[movzx_at + 2] = 0x14;
                self.c.b[movzx_at + 3] = 0x93;
                self.c.b[movzx_at + 4] = 0x90;
                let mut bs = Vector::<u8>::new();
                for x in 0..span as usize {
                    let v = f.jto[jt_start as usize + x] - min_off;
                    bs.push((v & 0xFF) as u8);
                    bs.push((v >> 8 & 0xFF) as u8);
                    bs.push((v >> 16 & 0xFF) as u8);
                    bs.push((v >> 24 & 0xFF) as u8);
                }
                let new_tk = self.cr.rodata_sym("__sc_tab.", &bs, 2);
                self.cr.rels.index_mut(rel_idx as usize).sym = new_tk;
            }
        }
        let body_end = f.ats[f.ats.len() - 1];
        let framed_at = f.ats[f.ats.len() - 2];
        let framed_end = f.ats[f.ats.len() - 3];
        let wstub_e = f.ats[f.ats.len() - 4];
        let wstub_s = f.ats[f.ats.len() - 5];
        let ns = f.stubs.len();
        for q in 0..ns {
            f.stubs[q] = f.ats[f.ats.len() - 5 - ns + q];
        }
        // Into the object.
        let p = self.cr.p();
        let ps = p.syms[s as usize];
        let o = self.cr.obj();
        let bn = if self.base {
            format("{}.base", p.spell(ps.name))
        } else if self.cr.copy_k != 0 {
            format("{}.l{}", p.spell(ps.name), self.cr.copy_k)
        } else {
            String::new()
        };
        let k2 = o.sym(
            if self.base || self.cr.copy_k != 0 {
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
        let inner = self.base || self.cr.copy_k != 0;
        let fl = place::func_flags(ps, !self.cr.local && !inner, !inner);
        // The loops with a call that fit a line.
        for q in 0..nlp {
            let ls = lead + f.ats[lp0 + 2 * q];
            let le = lead + f.ats[lp0 + 2 * q + 1];
            if le > ls && le - ls <= LINE {
                f.loops.push(ls as u64 << 32 | le as u64);
            }
        }
        let (fal, fill) = if ps.cold {
            (0u8, 0u8)
        } else if self.cr.p().fit_lines {
            line_fit(size, &f.loops)
        } else {
            (4u8, 0u8)
        };
        let at = o.define_led(k2, sec, fal, fill, size, fl);
        if csr_sw {
            o.put(sec, pro_warm.b[0..lead as usize]);
        } else {
            o.put(sec, pro.b[0..lead as usize]);
        }
        o.put(sec, self.c.b[0..self.c.b.len()]);
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            o.reloc(sec, r.kind, at as u32 + lead + r.at, r.sym, r.addend);
        }
        for q in 0..self.calls.len() {
            o.calls.push(ob::OCall { from: k2, to: self.calls[q].to, w: self.calls[q].w });
        }
        // Each jump table entry: its target less the table's start.
        for q in 0..f.jto.len() {
            let (e, t, _, _) = self.jt[q];
            if e != NONE {
                o.reloc_part(ob::S_RODATA, x::R_PC32, e, k2, lead + f.jto[q] + e - t);
            }
        }
        if p.debug {
            let b = self.cr.b();
            let nocall = self.pm || b.sig != NONE && if self.win {
                self.sc_self && w64::pairs_in(b, b.sig) || self.sc_wide_self && (w64::wide_ret(b, b.sig) || w64::wide_arg(
                    b,
                    b.sig,
                ))
            } else {
                self.sc_wide_self && cc::sc_differs(b, b.sig, self.cr.ptr, self.cr.vregs)
            };
            dw::rows(o, b, k2, size, lead, &self.cr.rows, body_end, 1, nocall);
        }
        self.last_ipra = self.compute_ipra(s, csr, !omit, pro.written | pro_warm.written, ind_tail);
        let c0 = o.cfi.len() as u32;
        if self.win && csr_sw {
            // CSR-only shrink-wrap on Microsoft x64: entry allocates `total`; framed region and entry stubs
            // save CSRs at fixed offsets; warm stubs restore `total` alone.
            let empty_u32 = Vector::<u32>::new();
            let empty_u8 = Vector::<u8>::new();
            let fa = lead + ast::pick(inl, framed_at - pl, framed_at);
            win_unwind_csr(
                &mut o.cfi,
                pl_warm,
                pl_warm,
                total,
                0,
                NONE,
                &empty_u32,
                &empty_u8,
                0,
                &empty_u32,
                &empty_u8,
                0,
            );
            o.frames.push(ob::OFrame { sym: k2, size: fa, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0, off: 0 });
            if lead + framed_end > fa {
                let c1 = o.cfi.len() as u32;
                if inl {
                    win_unwind_csr(
                        &mut o.cfi,
                        pl,
                        0,
                        total,
                        rbp_save_at,
                        rbp_off,
                        &f.push_at,
                        &f.regs,
                        gp_save,
                        &f.xsave_at,
                        &f.xregs,
                        xsave,
                    );
                } else {
                    f.zs.resize_default(f.regs.len());
                    f.zx.resize_default(f.xregs.len());
                    win_unwind_csr(&mut o.cfi, 0, 0, total, 0, rbp_off, &f.zs, &f.regs, gp_save, &f.zx, &f.xregs, xsave);
                }
                o.frames.push(
                    ob::OFrame {
                        sym: k2,
                        size: lead + framed_end - fa,
                        cfi_at: c1,
                        cfi_len: o.cfi.len() as u32 - c1,
                        off: fa,
                    },
                );
            }
            if wstub_e > wstub_s {
                let c2 = o.cfi.len() as u32;
                win_unwind_csr(&mut o.cfi, 0, 0, total, 0, NONE, &empty_u32, &empty_u8, 0, &empty_u32, &empty_u8, 0);
                o.frames.push(
                    ob::OFrame {
                        sym: k2,
                        size: wstub_e - wstub_s,
                        cfi_at: c2,
                        cfi_len: o.cfi.len() as u32 - c2,
                        off: lead + wstub_s,
                    },
                );
            }
            for q in 0..ns / 2 {
                let c3 = o.cfi.len() as u32;
                win_unwind_csr(
                    &mut o.cfi,
                    pl,
                    0,
                    total,
                    rbp_save_at,
                    rbp_off,
                    &f.push_at,
                    &f.regs,
                    gp_save,
                    &f.xsave_at,
                    &f.xregs,
                    xsave,
                );
                let s0 = lead + f.stubs[2 * q];
                o.frames.push(
                    ob::OFrame {
                        sym: k2,
                        size: f.stubs[2 * q + 1] - f.stubs[2 * q],
                        cfi_at: c3,
                        cfi_len: o.cfi.len() as u32 - c3,
                        off: s0,
                    },
                );
            }
            return true;
        }
        if self.win && sw {
            // Shrink-wrapped: the warm code, no entry (a leaf's rule: rsp at the return address); the framed
            // code with its epilogue and sibling calls, from the prologue before it when it is there (`inl`),
            // else its prologue done (0 bytes); each entry stub with its prologue.
            if inl {
                win_unwind(
                    &mut o.cfi,
                    pl,
                    !omit,
                    &f.push_at,
                    &f.regs,
                    alloc_end,
                    local,
                    &f.xsave_at,
                    &f.xregs,
                    xsave,
                    fp,
                    fp_at,
                );
            } else {
                f.zs.resize_default(f.regs.len());
                f.zx.resize_default(f.xregs.len());
                win_unwind(&mut o.cfi, 0, !omit, &f.zs, &f.regs, 0, local, &f.zx, &f.xregs, xsave, fp, 0);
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
                    &f.push_at,
                    &f.regs,
                    alloc_end,
                    local,
                    &f.xsave_at,
                    &f.xregs,
                    xsave,
                    fp,
                    fp_at,
                );
                let s0 = f.stubs[2 * q];
                o.frames.push(
                    ob::OFrame {
                        sym: k2,
                        size: f.stubs[2 * q + 1] - s0,
                        cfi_at: c1,
                        cfi_len: o.cfi.len() as u32 - c1,
                        off: s0,
                    },
                );
            }
            return true;
        }
        if self.win {
            win_unwind(
                &mut o.cfi,
                pl,
                !omit,
                &f.push_at,
                &f.regs,
                alloc_end,
                local,
                &f.xsave_at,
                &f.xregs,
                xsave,
                fp,
                fp_at,
            );
            o.frames.push(ob::OFrame { sym: k2, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0 });
            return true;
        }
        if csr_sw {
            // CSR-only shrink-wrap on System V: entry allocates `total` on rsp, framed blocks save CSRs at fixed slots.
            cfa_advance(&mut o.cfi, lead);
            o.cfi.push(0x0E);
            ob::uleb(&mut o.cfi, 8 + total);
            cfa_advance(&mut o.cfi, framed_at);
            let dr: []u8 = DWARF_REG;
            if !omit {
                o.cfi.push(0x80 | 6);
                ob::uleb(&mut o.cfi, (8 + total - rbp_off) / 8);
            }
            for k in 0..f.regs.len() {
                o.cfi.push(0x80 | dr[f.regs[k] as usize]);
                ob::uleb(&mut o.cfi, (8 + total - (gp_save + 8 * k as u32)) / 8);
            }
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
            for k in 0..f.regs.len() {
                o.cfi.push(0x80 | dr[f.regs[k] as usize]);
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
            for k in 0..f.regs.len() {
                cfa_advance(&mut o.cfi, f.push_at[k] - was);
                was = f.push_at[k];
                o.cfi.push(0x0E);
                o.cfi.push((16 + 8 * k) as u8);
                o.cfi.push(0x80 | dr[f.regs[k] as usize]);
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
            let dr: []u8 = DWARF_REG;
            cfa_advance(&mut o.cfi, push_end - 4);
            for k in 0..f.regs.len() {
                o.cfi.push(0x80 | dr[f.regs[k] as usize]);
                o.cfi.push((3 + k) as u8);
            }
        }
        o.frames.push(ob::OFrame { sym: k2, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0 });
        return true;
    }

    /// Define package data symbol `s` in the object.
    pub(package) fn data(self: &mut Self, s: u32, local: bool) bool {
        return self.cr.data(self.cr.p(), s, local, self.win, x::R_ABS64);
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
    // three-operand EVEX.512 form, or EVEX embedded broadcast `{1toN}` when one operand is a folded splat of a load.
    fn zmm_reg(self: &mut Self, w: u32, op: u8, lt: u8, i: u32, xv0: Value, yv0: Value) {
        let ew = w >> 24 != 0;
        let pfx = w >> 16 & 0xFF;
        let mm = w >> 8 & 0xFF;
        let opc = w & 0xFF;
        let mut xv = xv0;
        let mut yv = yv0;
        if yv != VNONE && (xv & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[xv as usize] && self.cr.b().insts[xv as usize].op == O_SPLAT {
            let tmp = xv;
            xv = yv;
            yv = tmp;
        }
        let rx = self.vec_use(xv, self.vs0) - V0;
        if yv != VNONE && (yv & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[yv as usize] && self.cr.b().insts[yv as usize].op == O_SPLAT {
            let ld_v = self.cr.b().insts[yv as usize].a;
            let lti = self.cr.b().insts[ld_v as usize];
            let mut rs: u32 = NONE;
            let mut radd: i64 = 0;
            let m = self.mem_at(lti.a, lti.c as i32, &mut rs, &mut radd);
            let mut r = self.def_shared(i, xv);
            if r == NOREG {
                r = self.vec_def(i);
            }
            self.c.evex_rm_bcst(pfx, mm, opc, ew, 2, r - V0, rx, m, type_bytes(lt, 8) as i32);
            self.mem_rel(rs, radd);
            return;
        }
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
        let k = self.cr.const_sym("__sc_tab.", b.words[t.a as usize..(t.a + t.b) as usize]);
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
        return self.cr.const_sym("__sc_tab.", b.words[t.a as usize..(t.a + t.b) as usize]);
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
        if self.vc_folded(yv) {
            // The constant read from the constant data (`lv::FOLD_VCMEM`).
            let xv_mem = self.cr.va[self.cr.vx(xv) as usize].reg == NOREG;
            let (rx, rd) = if xv_mem {
                let d = self.vec_def(i);
                (self.vec_use(xv, d), d)
            } else {
                let rx0 = self.vec_use(xv, self.vs0);
                let mut d = self.def_shared(i, xv);
                if d == NOREG {
                    d = self.def_over(i, xv, rx0);
                }
                (rx0, d)
            };
            self.c.vmov(rd - V0, rx - V0);
            let k = self.vc_sym(yv);
            self.c.rm(pfx, opc, false, rd - V0, x::rip(), false);
            self.reloc_rip(x::R_PC32, k, 0);
            return;
        }
        // When `xv` is in memory and we cannot commute onto a dying `yv`, load `xv` directly into `rd`
        // to avoid an intermediate load to `vs0` followed by `movaps`.
        let comm = op == O_ADD || op == O_MUL || op == O_AND || op == O_OR || op == O_XOR;
        let xv_mem = self.cr.va[self.cr.vx(xv) as usize].reg == NOREG;
        let mut rx: u8 = NOREG;
        let mut ry: u8 = NOREG;
        let mut rd: u8 = NOREG;
        if xv_mem && (yv == VNONE || !comm) {
            if yv != VNONE {
                ry = self.vec_use(yv, self.vs1);
            }
            rd = self.vec_def(i);
            rx = self.vec_use(xv, rd);
        } else {
            rx = self.vec_use(xv, self.vs0);
            if yv != VNONE {
                ry = self.vec_use(yv, self.vs1);
            }
            // The result over the register the first operand shares with it (`def_shared`) or frees
            // (`def_over`); of a commutative integer operation, over the second's when the result goes there
            // (`over_first`: the plan's register, a loop's accumulator), or when it alone dies here and the
            // result does not go over the first's.
            rd = self.def_shared(i, xv);
            if rd == NOREG {
                rd = if comm && yv != VNONE && (self.over_first(i, yv, ry) || !self.over_first(i, xv, rx) && !self.dies_here(
                    xv,
                ) && self.dies_here(yv)) {
                    self.def_over(i, yv, ry)
                } else {
                    self.def_over(i, xv, rx)
                };
            }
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
            // AVX-512: `vbroadcastss`/`vbroadcastsd` of a float's memory (`FOLD_LDOP`) or register;
            // `vpbroadcastb`/`w`/`d`/`q` of an integer's general register (EVEX.512.66.0F38 18/19 and 7A/7B/7C).
            if is_float(lt) && self.ld_folded(t.a) {
                let lti = self.cr.b().insts[t.a as usize];
                let mut rs: u32 = NONE;
                let mut radd: i64 = 0;
                let m = self.mem_at(lti.a, lti.c as i32, &mut rs, &mut radd);
                let rd = self.vec_def(i) - V0;
                self.c.evex_rm(0x66, 2, 0x18 + (lt == T_F64) as u32, lt == T_F64, 2, rd, 0, m, eb as i32);
                self.mem_rel(rs, radd);
                return;
            }
            let rs = self.reg(t.a);
            let rd = self.vec_def(i) - V0;
            if is_float(lt) {
                self.c.evex_rr(0x66, 2, 0x18 + (lt == T_F64) as u32, lt == T_F64, rd, 0, rs - V0);
                return;
            }
            let ops: [u32; 4] = [0x7A, 0x7B, 0x7C, 0x7C];
            self.c.evex_rr(0x66, 2, ops[eb.trailing_zeros()], eb == 8, rd, 0, rs);
            return;
        }
        if type_bytes(t.ty, 8) == 32 && self.in_reg(t.ty) {
            // AVX2: `vbroadcastss`/`vbroadcastsd` of a float's memory (`FOLD_LDOP`) or register; an integer
            // moved in (`vmovd`/`vmovq`), then `vpbroadcastb`/`w`/`d`/`q`.
            if is_float(lt) && self.ld_folded(t.a) {
                let lti = self.cr.b().insts[t.a as usize];
                let mut rs: u32 = NONE;
                let mut radd: i64 = 0;
                let m = self.mem_at(lti.a, lti.c as i32, &mut rs, &mut radd);
                let rd = self.vec_def(i) - V0;
                self.c.vex_rm(0x66, 2, 0x18 + (lt == T_F64) as u32, false, true, rd, 0, m);
                self.mem_rel(rs, radd);
                return;
            }
            let rs = self.reg(t.a);
            let rd = self.vec_def(i) - V0;
            if is_float(lt) {
                self.c.vex_rr(0x66, 2, 0x18 + (lt == T_F64) as u32, false, true, rd, 0, rs - V0);
                return;
            }
            let ops: [u32; 4] = [0x78, 0x79, 0x58, 0x59];
            self.c.vex_rr(0x66, 1, 0x6E, eb == 8, false, rd, 0, rs);
            self.c.vex_rr(0x66, 2, ops[eb.trailing_zeros()], false, true, rd, 0, rd);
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

    // Whether `v` is an all-zero or all-ones register vector constant.
    const fn wconst_imm(self: &Self, v: Value, is_zero: &mut bool) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return false;
        }
        let b = self.cr.b();
        let t = b.insts[v as usize];
        if t.op != O_WCONST || !self.in_reg(t.ty) {
            return false;
        }
        let mut zero = true;
        let mut ones = true;
        for k in 0..t.b {
            let w = b.words[(t.a + k) as usize];
            zero = zero && w == 0;
            ones = ones && w == ~0u64;
        }
        *is_zero = zero;
        return zero || ones;
    }

    // If `v` is an all-zero or all-ones register vector constant, materialize it into `dst`.
    fn wconst_imm_into(self: &mut Self, v: Value, dst: u8) bool {
        let mut zero = false;
        if !self.wconst_imm(v, &mut zero) {
            return false;
        }
        let t = self.cr.b().insts[v as usize];
        let nb = type_bytes(t.ty, 8);
        let rd = dst - V0;
        if !zero && (nb == 64 || rd >= 16) {
            self.c.vones(nb, rd);
        } else if nb == 64 {
            self.c.evex_rr(0x66, 1, 0xEF, false, rd, rd, rd);
        } else if nb == 32 {
            self.c.vex_rr(0x66, 1, ast::pick(zero, 0xEFu32, 0x76u32), false, true, rd, rd, rd);
        } else {
            self.c.sse_rr(0x66, ast::pick(zero, 0x0FEFu32, 0x0F76u32), rd, rd);
        }
        return true;
    }

    // Vector `v` in an xmm register: its own, else rematerialized or loaded into `scratch`.
    fn vec_use(self: &mut Self, v: Value, scratch: u8) u8 {
        let r = self.cr.va[self.cr.vx(v) as usize].reg;
        if r == NOREG && self.wconst_imm_into(v, scratch) {
            return scratch;
        }
        return gc::vec_use(self, v, scratch);
    }

    // Lane-wise comparison `t` into mask `i` (SSE2): `cmpps`/`cmppd`, its operands swapped for `ogt` and
    // `oge`; for integer lanes up to 4 bytes `pcmpeq` or `pcmpgt` (operands swapped for the less-than
    // conditions, an unsigned one over operands whose sign bits are flipped), then NOT for the conditions
    // whose negation it computes. 8-byte integer lanes and a vector outside an xmm register compare each
    // lane.
    fn vcmp(self: &mut Self, i: u32, t: Inst) {
        if self.cr.lv.pfold[i as usize] {
            return;
        }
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
        if in_vreg(vt) && (fl || eb < 8 || c == C_EQ || c == C_NE) {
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
        let yr = if eb == 8 {
            NOREG
        } else {
            self.tmp(false)
        };
        for k in 0..n {
            self.ld_lane(xr, t.a, k, lt, sg, false);
            if eb == 8 {
                self.c.alu_rm(x::CMP, 8, xr, self.lane(t.b, k, 8));
            } else {
                self.ld_lane(yr, t.b, k, lt, sg, false);
                self.c.alu_rr(x::CMP, 8, xr, yr);
            }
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
        let xv_mem = i != NONE && self.cr.va[self.cr.vx(xv) as usize].reg == NOREG;
        let (rx, mut ry, rd) = if xv_mem {
            let ry0 = self.vec_use(yv, self.vs1);
            let d = self.vec_def(i);
            (self.vec_use(xv, d), ry0, d)
        } else {
            let rx0 = self.vec_use(xv, self.vs0);
            let ry0 = self.vec_use(yv, self.vs1);
            let d = if i == NONE {
                self.tmp(true)
            } else {
                self.def_over(i, xv, rx0)
            };
            (rx0, ry0, d)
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
        if eb == 8 {
            // SSE2 64-bit integer equality: `pcmpeqd` + `pshufd $0xB1` + `pand` (inverted for `C_NE` below).
            self.c.vmov(rd - V0, rx - V0);
            self.c.sse_rr(0x66, 0x0F76, rd - V0, ry - V0);
            self.c.sse_rr(0x66, 0x0F70, self.vs1 - V0, rd - V0);
            self.c.byte(0xB1);
            self.c.sse_rr(0x66, 0x0FDB, rd - V0, self.vs1 - V0);
        } else {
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
    // Emit EVEX lane comparison `c` of vector operands `va`, `vb` into AVX-512 opmask `k1`, reusing `k1`
    // if the exact same predicate is already live in this block.
    fn set_k1_cmp(self: &mut Self, c: u16, va: Value, vb: Value) {
        if self.k1_c == c && self.k1_a == va && self.k1_b == vb && self.k1_blk == self.cr.pos {
            return;
        }
        let vt = self.cr.vt(va);
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let ll = type_bytes(vt, 8) / 32;
        let rx = self.vec_use(va, self.vs0) - V0;
        let ry = self.vec_use(vb, self.vs1) - V0;
        if is_float(lt) {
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
            self.c.evex_cmp_k(d as u32 * 0x66, 1, 0xC2, d, ll, 1, rx, ry);
            self.c.byte(imm);
        } else {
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
            self.c.evex_cmp_k(0x66, 3, opc, eb == 2 || eb == 8, ll, 1, rx, ry);
            self.c.byte(imm);
        }
        self.k1_c = c;
        self.k1_a = va;
        self.k1_b = vb;
        self.k1_blk = self.cr.pos;
    }

    // Set AVX-512 opmask `k1` from nonzero lanes of vector mask `v` (`vptestm{b,w,d,q} k1, v, v`).
    fn set_k1_vec(self: &mut Self, v: Value) {
        if self.k1_c == C_COUNT && self.k1_a == v && self.k1_b == VNONE && self.k1_blk == self.cr.pos {
            return;
        }
        let vt = self.cr.vt(v);
        let eb = type_bytes(lane_type(vt), 8);
        let ll = type_bytes(vt, 8) / 32;
        let rv = self.vec_use(v, self.vs0) - V0;
        let opc: u32 = ast::pick(eb <= 2, 0x26u32, 0x27u32);
        self.c.evex_cmp_k(0x66, 2, opc, eb == 2 || eb == 8, ll, 1, rv, rv);
        self.k1_c = C_COUNT;
        self.k1_a = v;
        self.k1_b = VNONE;
        self.k1_blk = self.cr.pos;
    }

    // bits `vpmovm2b`/`w`/`d`/`q` turn into lanes of all ones or zeros.
    fn zmm_cmp(self: &mut Self, i: u32, t: Inst, vt: u8) {
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        self.set_k1_cmp(t.aux, t.a, t.b);
        let rd = self.vec_def(i) - V0;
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
        if self.z512 && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.in_reg(t.ty) {
            // Folded `O_VCMP` from `lv::FOLD_PRED` (`pred_sels`): blend directly with `vpblendm{b,w,d,q} dst{k1}, ry, rx`.
            let cm = self.cr.b().insts[t.a as usize];
            self.set_k1_cmp(cm.aux, cm.a, cm.b);
            let nb = type_bytes(t.ty, 8);
            let eb = type_bytes(lane_type(t.ty), 8);
            let rx = self.vec_use(t.b, self.vs0) - V0;
            let ry = self.vec_use(t.c, self.vs1) - V0;
            let rd = self.vec_def(i) - V0;
            let opc: u32 = ast::pick(eb <= 2, 0x66u32, 0x64u32);
            self.c.evex_rk(0x66, 2, opc, eb == 2 || eb == 8, nb / 32, rd, ry, rx, 1, false);
            return;
        }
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
    fn vec_arith(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true;
        }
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
        return conv_reg_of(self.cpu, self.cr.b(), t);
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
        let rd = if op == O_FPTOSI && t.aux != CV_UNCHECKED {
            self.vec_def(i) - V0
        } else {
            self.def_over(i, t.a, rx + V0) - V0
        };
        let lg = fb.trailing_zeros() as u32;
        if type_bytes(t.ty, 8) == 32 || type_bytes(self.cr.vt(t.a), 8) == 32 {
            self.vconv_ymm(t, fb, tb, rd, rx);
            return;
        }
        if op == O_SEXT && lane_mask(self.cr.b(), t.a, lv::MASK_DEPTH) {
            // A mask's lanes are all ones or 0: each lane beside itself (`punpckl`).
            if rd != rx {
                self.c.vmov(rd, rx);
            }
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
            let s = self.vs1 - V0;
            self.c.sse_rr(0x66, 0x0FEF, s, s);
            if op == O_SEXT {
                self.c.sse_rr(0x66, 0x0F64 + lg, s, rx);
            }
            if rd != rx {
                self.c.vmov(rd, rx);
            }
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
                let k = self.cr.const_sym(
                    "__sc_tab.",
                    [0x0000000400000000, 0x0000000500000001, 0x0000000600000002, 0x0000000700000003],
                );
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

    // A portable vector operation (`O_VOP`), kept by `keeps_vop` for SSE/AVX emission.
    fn vop(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true; // each equality with 0 tests the mask's sign bits (`lv::FOLD_ANY`, `compare`)
        }
        let mut ops: [Value; 4] = [VNONE, VNONE, VNONE, VNONE];
        let mut tys: [u8; 4] = [T_NONE, T_NONE, T_NONE, T_NONE];
        let (code, sg) = gc::vop_unpack(&self.cr, t, &mut ops, &mut tys);
        if swaps_bytes(t) && self.idiom_reg(t) {
            self.swap_lane_bytes(i, t, ops[0]);
            return true;
        }
        let pp = lv::classify_perm(self.cr.b(), t);
        if pp.kind != lv::PK_NONE && self.idiom_reg(t) {
            self.emit_perm(i, t, pp, &ops);
            return true;
        }
        if looks_up_bytes(t) && self.idiom_reg(t) {
            self.shuffle_bytes(i, t, ops[0], ops[1]);
            return true;
        }
        if permutes_lanes(t) && self.idiom_reg(t) {
            let rt = self.vec_use(ops[0], self.vs0) - V0;
            let ri = self.vec_use(ops[1], self.vs1) - V0;
            let rd = self.vec_def(i) - V0;
            self.c.vex_rr(0x66, 2, 0x36, false, true, rd, ri, rt);
            return true;
        }
        if counts_zeros(t) && self.idiom_reg(t) {
            let nb = type_bytes(t.ty, 8);
            let rx = self.vec_use(ops[0], self.vs0) - V0;
            let rd = self.vec_def(i) - V0;
            let ll = ast::pick(nb == 16, 0u32, ast::pick(nb == 32, 1u32, 2u32));
            self.c.evex_r(0x66, 2, 0x44, type_bytes(lane_type(t.ty), 8) == 8, ll, rd, 0, rx);
            return true;
        }
        assert(code >= core::OP_SIMD && code < core::OP_CMP_LANES, "x64gen: unlowered vector operation");
        let c = (code - core::OP_SIMD) as u8;
        let rule = core::simd_op(c).rule;
        if (rule == core::SR_MLOAD || rule == core::SR_MSTORE) && !self.vop_reg(t) {
            gc::sync_ops(self, &ops, self.cpu.vector.max(16));
        }
        if rule == core::SR_MLOAD || rule == core::SR_MSTORE {
            self.vmem_masked(i, t, c, &ops, &tys);
            return true;
        }
        if rule == core::SR_REDUCE {
            let lt = lane_type(tys[0]);
            if is_float(lt) {
                self.reduce_tree(i, ops[0], lt == T_F64);
            } else {
                self.reduce_halves(i, c, sg, ops[0], type_bits(lt, self.cr.ptr));
            }
            return true;
        }
        if self.float_reg(t) {
            self.float_lanes(i, t, c, &ops);
            return true;
        }
        self.vlanes(i, t, c, sg, &ops, &tys);
        return true;
    }

    // Float vectors through C's `<name>` (`fmod`, `fma`; the `f`-suffixed form for f32) lane by lane, the
    // operands `xv`, `yv` and `zv` (VNONE: none) in xmm0..xmm2.
    fn vlanes(self: &mut Self, i: u32, t: Inst, c: u8, sg: bool, ops: &[Value; 4], tys: &[u8; 4]) {
        let (rule, vt, lt, eb, n, nb) = gc::vlanes_meta(t, c, tys);
        let lb = eb * 8;
        // A mask (`Mask<N>`, one bit per lane) of vectors in registers, and a choice by one: lane masks.
        if self.vop_reg(t) {
            if rule == core::SR_CHOOSE {
                self.choose_reg(i, ops, lt);
            } else if rule != core::SR_MASK {
                self.half_reg(i, c, ops);
            } else if nb == 64 || nb == 16 && self.z512 && !is_float(lt) && eb == 8 {
                self.zmm_mask(i, c, sg, lt, ops);
            } else if nb == 32 {
                self.ymm_mask(i, c, sg, lt, ops);
            } else {
                self.mask_reg(i, c, sg, lt, nb, ops);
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
        gc::sync_ops(self, ops, self.cpu.vector.max(16));
        if w != NONE {
            let d = self.cr.mdef(i);
            self.sse(w, o, lt, d, ops[0], y, nb);
            return;
        }
    }

    // AVX-512 comparison bitmask (`SIMD_CMP_*` on 64-byte vectors or 16-byte `i64x2`): `vpcmp*`/`vcmp*` into
    // `k1` followed by `kmov{b,w,d,q} rd, k1`.
    fn zmm_mask(self: &mut Self, i: u32, c: u8, sg: bool, lt: u8, ops: &[Value; 4]) {
        let vt = self.cr.vt(ops[0]);
        self.set_k1_cmp(simd_cond(c, sg, is_float(lt)), ops[0], ops[1]);
        let rd = self.def(i);
        self.c.kmov_rk(lanes(vt), rd, 1);
    }

    // AVX-512 masked load or store (`vmovdqu{8,16,32,64} {k1}{z}` / `{k1}`) for 16-, 32-, or 64-byte vectors.
    // Reuses folded `FOLD_PRED` comparison/lane-mask predicates in `k1` when available, else loads `ops[1]`
    // via `kmov{b,w,d,q} k1, rm`.
    fn masked_avx512(self: &mut Self, i: u32, t: Inst, store: bool, ops: &[Value; 4], vt: u8) {
        let mval = ops[1];
        let mut folded = false;
        if (mval & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[mval as usize] {
            let (mc, pa, pb) = pred_mask_max(self.cr.b(), t, 64);
            if pa != VNONE {
                if mc != C_COUNT {
                    self.set_k1_cmp(mc, pa, pb);
                } else {
                    self.set_k1_vec(pa);
                }
                folded = true;
            }
        }
        if !folded {
            let rm = self.reg(mval);
            self.c.kmov_kr(lanes(vt), 1, rm);
            self.k1_c = 0xFFFFu16;
        }
        let eb = type_bytes(lane_type(vt), 8);
        let ll = type_bytes(vt, 8) / 32;
        if store {
            let r0 = self.reg(ops[0]);
            let rv = self.vec_use(ops[2], self.vs0) - V0;
            self.c.evex_mk(eb, true, ll, rv, x::at(r0, 0), 1, false);
            return;
        }
        let r0 = self.reg(ops[0]);
        if self.zero_vec(ops[2]) {
            let rd = self.vec_def(i) - V0;
            self.c.evex_mk(eb, false, ll, rd, x::at(r0, 0), 1, true);
            return;
        }
        let rf = self.vec_use(ops[2], self.vs0);
        let rd = self.def_over(i, ops[2], rf) - V0;
        if rd != rf - V0 {
            self.move_reg(vt, rd + V0, rf);
        }
        self.c.evex_mk(eb, false, ll, rd, x::at(r0, 0), 1, false);
    }

    fn vmem_masked(self: &mut Self, i: u32, t: Inst, c: u8, ops: &[Value; 4], tys: &[u8; 4]) {
        let store = core::simd_op(c).rule == core::SR_MSTORE;
        let vt = tys[2];
        let vv = ops[2];
        if self.z512 && self.in_reg(vt) && (c == core::SIMD_LOAD_MASKED_PTR || c == core::SIMD_STORE_MASKED_PTR) {
            self.masked_avx512(i, t, store, ops, vt);
            return;
        }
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
        let r0 = self.reg(ops[0]);
        let mut km: u64 = 0;
        let _ = lv::const_of(self.cr.b(), ops[1], &mut km);
        self.mask_const(i, store, r0, trunc_bits(km, lanes(vt)), vv, vt);
    }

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
        let remat_f = rf == NOREG && self.cr.va[self.cr.vx(vv) as usize].home == H_REMAT;
        let (bv, ov) = if rf == NOREG && !remat_f {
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
            } else if remat_f {
                let _ = self.wconst_imm_into(vv, t + V0);
                self.c.vex_rr(0x66, 3, 0x0C, false, nb == 32, rd, v, t);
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
            } else if remat_f {
                let _ = self.wconst_imm_into(vv, t + V0);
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
        } else if remat_f {
            let _ = self.wconst_imm_into(vv, rd + V0);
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
            } else if self.wconst_imm_into(ops[1], self.vs1) {
                self.c.vex_rr(0x66, 1, 0xEF, false, l, s, s, self.vs1 - V0);
            } else {
                let (bi, oi) = self.mloc(ops[1]);
                self.c.vex_rm(0x66, 1, 0xEF, false, l, s, s, x::at(bi, oi as i32));
            }
            self.c.mov_ri(S1, 1u64 << 33);
            self.c.alu_rr(x::ADD, 8, p, S1);
        } else if ri == NOREG {
            if !self.wconst_imm_into(ops[1], s + V0) {
                let (bi, oi) = self.mloc(ops[1]);
                self.c.vload(ast::pick(l, 32u32, 16), s, x::at(bi, oi as i32));
            }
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
    const fn reduce_reg(self: &Self, t: Inst) bool {
        return reduce_reg_of(self.cpu, self.cr.b(), t);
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
        return ext_reg_of(self.cpu, t);
    }

    const fn idiom_reg(self: &Self, t: Inst) bool {
        return idiom_reg_of(self.cpu, self.cr.b(), t);
    }

    const fn float_reg(self: &Self, t: Inst) bool {
        return float_reg_of(self.cpu, self.cr.b(), t);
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
            let k = self.cr.const_sym("__sc_tab.", &ws);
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
            self.k1_c = 0xFFFFu16;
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
    fn slide_lanes(self: &mut Self, i: u32, t: Inst, a: Value, b: Value, sb: u32) {
        let nb = type_bytes(t.ty, 8);
        let rx = self.vec_use(a, self.vs0) - V0;
        let ry = if b == a {
            rx
        } else {
            self.vec_use(b, self.vs1) - V0
        };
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

    // Shuffle `t` of vectors `ops` into vector `i` (`PK_TBL2`): per operand a copy, PSHUFB by a mask of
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
            let k = self.cr.const_sym("__sc_tab.", w[0..2]);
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
    fn reverse_lanes(self: &mut Self, i: u32, t: Inst, v: Value, f: u8) {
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

    // Emit a classified constant permutation (`lv::classify_perm`, accepted by `perm_reg_of`).
    fn emit_perm(self: &mut Self, i: u32, t: Inst, pp: lv::PermPlan, ops: &[Value; 4]) {
        let nb = type_bytes(t.ty, 8);
        let eb = type_bytes(lane_type(t.ty), 8);
        if pp.kind == lv::PK_ID {
            let rx = self.vec_use(ops[pp.src as usize], self.vs0) - V0;
            let rd = self.vec_def(i) - V0;
            if rd != rx {
                self.c.vmov(rd, rx);
            }
            return;
        }
        if pp.kind == lv::PK_DUP {
            if eb == 4 || eb == 8 {
                let rv = self.vec_use(ops[pp.src as usize], self.vs0) - V0;
                let rd = self.vec_def(i) - V0;
                self.c.sse_rr(0x66, 0x0F70, rd, rv);
                self.c.byte(ast::pick(eb == 4, (pp.arg * 0x55) as u8, (pp.arg * 0xAA + 0x44) as u8));
                return;
            }
            if eb == 2 && nb == 16 {
                let rv = self.vec_use(ops[pp.src as usize], self.vs0) - V0;
                let rd = self.vec_def(i) - V0;
                let hi = pp.arg >= 4;
                let k = pp.arg - ast::pick(hi, 4u32, 0u32);
                self.c.sse_rr(ast::pick(hi, 0xF3u8, 0xF2u8), 0x0F70, rd, rv);
                self.c.byte((k * 0x55) as u8);
                self.c.sse_rr(0x66, 0x0F70, rd, rd);
                self.c.byte(ast::pick(hi, 0xAAu8, 0x00u8));
                return;
            }
            self.pshufb_one(i, t, ops[pp.src as usize]);
            return;
        }
        if pp.kind == lv::PK_ROT {
            self.slide_lanes(i, t, ops[pp.src as usize], ops[pp.src2 as usize], pp.arg);
            return;
        }
        if pp.kind == lv::PK_REV {
            if eb >= 2 {
                self.reverse_lanes(i, t, ops[pp.src as usize], pp.arg as u8);
            } else {
                self.pshufb_one(i, t, ops[pp.src as usize]);
            }
            return;
        }
        if pp.kind == lv::PK_ZIP {
            let a = ops[pp.src as usize];
            let b = ops[pp.src2 as usize];
            if pp.arg == lv::PZIP_LO || pp.arg == lv::PZIP_HI {
                let hi = pp.arg == lv::PZIP_HI;
                let mut opc: u32 = 0x6C;
                if eb < 8 {
                    opc = 0x60 + eb.trailing_zeros() as u32;
                }
                if hi && nb != 8 {
                    opc += ast::pick(eb == 8, 1u32, 8u32);
                }
                if self.avx && nb == 16 {
                    self.vex_op(0x66, 1, opc, false, i, a, b);
                    return;
                }
                let rx = self.vec_use(a, self.vs0);
                let ry = self.vec_use(b, self.vs1);
                let rd = self.def_over(i, a, rx);
                let mut y = ry;
                if rd == ry && rd != rx {
                    self.c.vmov(self.vs1 - V0, ry - V0);
                    y = self.vs1;
                }
                if rd != rx {
                    self.c.vmov(rd - V0, rx - V0);
                }
                self.c.sse_rr(0x66, 0x0F00 | opc, rd - V0, y - V0);
                if hi && nb == 8 {
                    self.c.sse_rr(0x66, 0x0F73, 3, rd - V0);
                    self.c.byte(8);
                }
                return;
            }
            if eb == 4 {
                let sel: u8 = ast::pick(pp.arg == lv::PUZP_HI, 0xDDu8, 0x88u8);
                let rx = self.vec_use(a, self.vs0);
                let ry = self.vec_use(b, self.vs1);
                let rd = self.def_over(i, a, rx);
                let mut y = ry;
                if rd == ry && rd != rx {
                    self.c.vmov(self.vs1 - V0, ry - V0);
                    y = self.vs1;
                }
                if rd != rx {
                    self.c.vmov(rd - V0, rx - V0);
                }
                self.c.sse_rr(0, 0x0FC6, rd - V0, y - V0);
                self.c.byte(sel);
                return;
            }
            if pp.src == pp.src2 {
                self.pshufb_one(i, t, a);
            } else {
                self.pshufb_lanes(i, t, ops);
            }
            return;
        }
        if pp.kind == lv::PK_TBL1 {
            if nb == 16 && eb == 4 {
                let n = lanes(t.ty);
                let mut imm: u32 = 0;
                for m in 0..4u32 {
                    imm |= self.cr.b().pool[(t.c + 1 + m) as usize] % n << 2 * m;
                }
                let rv = self.vec_use(ops[pp.src as usize], self.vs0) - V0;
                let rd = self.vec_def(i) - V0;
                self.c.sse_rr(0x66, 0x0F70, rd, rv);
                self.c.byte(imm as u8);
                return;
            }
            self.pshufb_one(i, t, ops[pp.src as usize]);
            return;
        }
        self.pshufb_lanes(i, t, ops);
    }

    // One-operand constant byte permutation by a single SSSE3 PSHUFB.
    fn pshufb_one(self: &mut Self, i: u32, t: Inst, v: Value) {
        let nb = type_bytes(t.ty, 8);
        let n = lanes(t.ty);
        let eb = nb / n;
        let mut w: [u64; 2] = [0x8080808080808080, 0x8080808080808080];
        for m in 0..n {
            let j = self.cr.b().pool[(t.c + 1 + m) as usize] % n;
            for y in 0..eb {
                let at = m * eb + y;
                let byte = (j * eb + y) as u64;
                w[(at / 8) as usize] = w[(at / 8) as usize] & ~(0xFFu64 << (at % 8 * 8) as u64) | byte << (at % 8 * 8) as u64;
            }
        }
        let ro = self.vec_use(v, self.vs0) - V0;
        let rd = self.vec_def(i) - V0;
        let k = self.cr.const_sym("__sc_tab.", w[0..2]);
        self.pshufb(16, rd, ro, NOREG, k);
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

    // Whether `O_VDOT` `t` runs in vector registers: signed 2-byte products (`vpmaddwd`, 16/32/64B), or
    // 1-byte unsigned/signed products (`vpdpbusd` on VNNI, `vpmaddubsw`+`vpmaddwd` or `punpck`+`pmaddwd` on
    // SSSE3/AVX2/AVX-512).
    const fn dot_reg(self: &Self, t: Inst) bool {
        if t.op != O_VDOT || type_bytes(lane_type(t.ty), 8) != 4 {
            return false;
        }
        let nb = type_bytes(t.ty, 8);
        let fit = nb == 16 && in_vreg(t.ty) || (nb == 32 || nb == 64) && self.in_reg(t.ty);
        if !fit {
            return false;
        }
        let eb = type_bytes(lane_type(self.cr.vt(t.b)), 8);
        if eb == 2 {
            return (t.aux & DOT_SIGNED) != 0;
        }
        return eb == 1 && (self.cpu.vtbl || self.cpu.vnni);
    }

    // Shift 16-bit lanes of vector `r` right by immediate `sh` (`sg`: arithmetic `psraw`, else logical `psrlw`).
    fn vshr_w(self: &mut Self, nb: u32, sg: bool, r: u8, sh: u8) {
        let dg: u8 = ast::pick(sg, 4, 2);
        if nb == 64 {
            self.c.evex_rr(0x66, 1, 0x71, false, dg, r, r);
        } else if nb == 32 {
            self.c.vex_rr(0x66, 1, 0x71, false, true, dg, r, r);
        } else {
            self.c.sse_rr(0x66, 0x0F71, dg, r);
        }
        self.c.byte(sh);
    }

    // Dot product `t` (`O_VDOT`) into vector `i`: in registers (`dot_reg`), else lane by lane.
    fn vdot(self: &mut Self, i: u32, t: Inst) {
        let nb = type_bytes(t.ty, 8);
        let nt = self.cr.vt(t.b);
        let sg = (t.aux & DOT_SIGNED) != 0;
        if self.dot_reg(t) {
            let eb = type_bytes(lane_type(nt), 8);
            let zero = zero_vec(self.cr.b(), t.a);
            if eb == 2 {
                let rb = self.vec_use(t.b, self.vs1) - V0;
                let rc = self.vec_use(t.c, self.vs0) - V0;
                if zero {
                    let rd = self.vec_def(i) - V0;
                    self.op3(1, 0xF5, false, nb, rd, rb, rc);
                    return;
                }
                let s = self.tmp(true) - V0;
                self.op3(1, 0xF5, false, nb, s, rb, rc);
                let ra = self.vec_use(t.a, self.vs0);
                let rd = self.def_over(i, t.a, ra) - V0;
                self.op3(1, 0xFE, false, nb, rd, ra - V0, s);
                return;
            }
            let (cb, kb) = const_byte_vec(self.cr.b(), t.b);
            let (cc, kc) = const_byte_vec(self.cr.b(), t.c);
            let b_i7 = cb && kb <= 127;
            let c_i7 = cc && kc <= 127;
            // AVX-512 VNNI: single `vpdpbusd` when either operand is a constant in [0..127].
            if self.cpu.vnni && (b_i7 || c_i7) {
                let (u_val, s_val) = if sg {
                    if b_i7 {
                        (t.b, t.c)
                    } else {
                        (t.c, t.b)
                    }
                } else if c_i7 {
                    (t.b, t.c)
                } else {
                    (t.c, t.b)
                };
                let ru = self.vec_use(u_val, self.vs1) - V0;
                let rs_tmp = self.tmp(true);
                let rs = self.vec_use(s_val, rs_tmp) - V0;
                let ra = self.vec_use(t.a, self.vs0);
                let rd = self.def_over(i, t.a, ra);
                self.move_reg(t.ty, rd, ra);
                self.c.evex_r(0x66, 2, 0x50, false, nb / 32, rd - V0, ru, rs);
                return;
            }
            // Non-saturating `vpmaddubsw` + `vpmaddwd(1)`: unsigned*const([0..64]) or signed*const([0..127]).
            let b_fast = cb && kb <= ast::pick(sg, 127u8, 64u8);
            let c_fast = cc && kc <= ast::pick(sg, 127u8, 64u8);
            if self.cpu.vtbl && (b_fast || c_fast) {
                let (u_val, s_val) = if sg {
                    if b_fast {
                        (t.b, t.c)
                    } else {
                        (t.c, t.b)
                    }
                } else if c_fast {
                    (t.b, t.c)
                } else {
                    (t.c, t.b)
                };
                let ru = self.vec_use(u_val, self.vs1) - V0;
                let rs = self.vec_use(s_val, self.vs0) - V0;
                let ta = self.tmp(true) - V0;
                self.op3(2, 0x04, false, nb, ta, ru, rs);
                // `ru` and `rs` are consumed; reuse `vs1` for `splat_i16(1)` (`all_ones >> 15`).
                let ones = self.vs1 - V0;
                if nb == 64 {
                    self.c.vones(64, ones);
                } else {
                    self.op3(1, 0x75, false, nb, ones, ones, ones);
                }
                self.vshr_w(nb, false, ones, 15);
                if zero {
                    let rd = self.vec_def(i) - V0;
                    self.op3(1, 0xF5, false, nb, rd, ta, ones);
                    return;
                }
                self.op3(1, 0xF5, false, nb, ta, ta, ones);
                let ra = self.vec_use(t.a, self.vs0);
                let rd = self.def_over(i, t.a, ra) - V0;
                self.op3(1, 0xFE, false, nb, rd, ra - V0, ta);
                return;
            }
            // General byte dot product: unpack low/high bytes into i16 via `punpck` + `psrlw`/`psraw 8`,
            // multiply-add pairs with `pmaddwd`, then sum adjacent i32 pairs (`phaddd` on 16/32B, `vshufps`+`vpaddd` on 64B).
            let rb = self.vec_use(t.b, self.vs1) - V0;
            let rc = self.vec_use(t.c, self.vs0) - V0;
            let t0 = self.tmp(true) - V0;
            let t1 = self.tmp(true) - V0;
            let t2 = if rb != self.vs1 - V0 {
                self.vs1 - V0
            } else {
                self.tmp(true) - V0
            };
            self.op3(1, 0x60, false, nb, t0, rb, rb);
            self.vshr_w(nb, sg, t0, 8);
            self.op3(1, 0x60, false, nb, t1, rc, rc);
            self.vshr_w(nb, sg, t1, 8);
            self.op3(1, 0xF5, false, nb, t0, t0, t1);
            self.op3(1, 0x68, false, nb, t1, rb, rb);
            self.vshr_w(nb, sg, t1, 8);
            self.op3(1, 0x68, false, nb, t2, rc, rc);
            self.vshr_w(nb, sg, t2, 8);
            self.op3(1, 0xF5, false, nb, t1, t1, t2);
            if nb <= 32 {
                self.op3(2, 0x02, false, nb, t0, t0, t1);
            } else {
                self.c.evex_rr(0, 1, 0xC6, false, t2, t0, t1);
                self.c.byte(0x88);
                self.c.evex_rr(0, 1, 0xC6, false, t0, t0, t1);
                self.c.byte(0xDD);
                self.op3(1, 0xFE, false, nb, t0, t0, t2);
            }
            if zero {
                let rd = self.vec_def(i);
                self.move_reg(t.ty, rd, t0 + V0);
                return;
            }
            let ra = self.vec_use(t.a, self.vs0);
            let rd = self.def_over(i, t.a, ra) - V0;
            self.op3(1, 0xFE, false, nb, rd, ra - V0, t0);
            return;
        }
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
    // Byte lookup `t` (`tbl_reg_of`) of table `tb` by indices `ix` into `i` (`pshufb`): an index that may be 16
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
}

extend Gen {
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
            self.cr.rels.push(CRel { at: rels[k].at, kind: rels[k].kind, sym: s, addend: rels[k].addend });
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
        if s == SYS_SFENCE {
            self.c.byte(0x0F);
            self.c.byte(0xAE);
            self.c.byte(0xF8); // sfence
            return true;
        }
        if sys_is_prefetch(s) {
            let ra = self.reg(t.a);
            if s == SYS_PREFETCH_W0 {
                self.c.rm(0, 0x0F0D, false, 1, x::at(ra, 0), false); // prefetchw [ra]
            } else {
                let reg_op = if s == SYS_PREFETCH_RNTA || s == SYS_PREFETCH_WNTA {
                    0u8 // prefetchnta
                } else if s == SYS_PREFETCH_R0 {
                    1u8 // prefetcht0
                } else if s == SYS_PREFETCH_R1 || s == SYS_PREFETCH_W1 {
                    2u8 // prefetcht1
                } else {
                    3u8 // prefetcht2
                };
                self.c.rm(0, 0x0F18, false, reg_op, x::at(ra, 0), false); // prefetchnta/t0/t1/t2 [ra]
            }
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
            self.c.mark_written(bit(x::RAX) | bit(x::RDX));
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
            self.c.mark_written(bit(x::RAX) | bit(x::RBX) | bit(x::RCX) | bit(x::RDX));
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
        return gc::asm_inst(
            self,
            i,
            t,
            true,
            x64_clobber,
            x64_operand_text,
            self.xalloc | self.valloc,
            self.xfix | self.vsave(),
            self.xalloc & ~bit(S0) & ~bit(S1),
            self.valloc & ~bit(self.vs0) & ~bit(self.vs1),
            S0,
            self.vs0,
            S1,
        );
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
}

// Name operand `k` of class `c` (register `rg`; for a memory input the slot offset `kv`; for an
// immediate its value `kv`) and type `ty` into `o`, under modifier `md` (0: none; `b`, `h`, `w`, `k`,
// `q` for a general register's width, `x`, `t`, `g` for a vector register's, `c` and `P` for a bare
// constant); false for a modifier the class does not take.
fn x64_operand_text(o: &mut String, c: u8, rg: u8, ty: u8, kv: i64, md: u8, out: bool) bool {
    if c == gc::AK_IMM {
        if md == 0 {
            o.push_byte(b'$');
        } else if md != b'c' && md != b'P' {
            return false;
        }
        o.push_i64(kv);
        return true;
    }
    if c == gc::AK_MEM {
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
    if c == gc::AK_FP {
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

const fn in_reg_of(cpu: Cpu, t: u8) bool {
    return in_vreg(t) || is_vec(t) && (cpu.vector >= 32 && type_bytes(t, 8) == 32 || cpu.vector == 64 && type_bytes(
        t,
        8,
    ) == 64);
}

const fn conv_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    let op = t.op;
    if !is_vec(t.ty) || op < O_SEXT || op > O_UITOFP {
        return false;
    }
    let ft = b.type_of(t.a);
    let avx = cpu.vector >= 32;
    let wide = avx && type_bytes(t.ty, 8) <= 32 && type_bytes(ft, 8) <= 32 && type_bytes(t.ty, 8) + type_bytes(ft, 8) >= 48;
    let quad = avx && type_bytes(t.ty, 8) == 32 && type_bytes(ft, 8) == 8;
    if !(in_vreg(t.ty) && in_vreg(ft)) && !wide && !quad {
        return false;
    }
    let fl = lane_type(ft);
    let tl = lane_type(t.ty);
    let fb = type_bytes(fl, 8);
    let tb = type_bytes(tl, 8);
    return (op == O_SEXT || op == O_ZEXT) && is_int(fl) && (tb == 2 * fb || quad && tb == 4 * fb) || op == O_TRUNC && is_int(
        fl,
    ) && fb == 2 * tb || op == O_SITOFP && fl == T_I32 && tl == T_F32 || op == O_FPTOSI && fl == T_F32 && tl == T_I32 || op == O_FPEXT && fl == T_F32 && tl == T_F64 || op == O_FPTRUNC && fl == T_F64 && tl == T_F32;
}

const fn front_reg_of(cpu: Cpu, b: &Body, t: Inst) u32 {
    let code = (t.aux & VOP_CODE) as u32;
    let ld = code == core::OP_SIMD + core::SIMD_LOAD_MASKED_PTR as u32;
    if t.op != O_VOP || !ld && code != core::OP_SIMD + core::SIMD_STORE_MASKED_PTR as u32 || t.b != 3 {
        return 0;
    }
    let vt = b.type_of(b.pool[(t.a + 2) as usize]);
    let mut km: u64 = 0;
    if !is_vec(vt) || !in_reg_of(cpu, vt) || type_bytes(vt, 8) != 16 && type_bytes(vt, 8) != 32 || !lv::const_of(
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

const fn gather_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    if t.op != O_VOP || code != core::OP_SIMD + core::SIMD_GATHER_UNCHECKED as u32 || t.b != 4 || cpu.vector < 32 || cpu.vector == 64 || !is_vec(
        t.ty,
    ) {
        return false;
    }
    let it = b.type_of(b.pool[(t.a + 1) as usize]);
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

const fn avx512_masked_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    if cpu.vector != 64 || t.op != O_VOP || t.b != 3 {
        return false;
    }
    let code = (t.aux & VOP_CODE) as u32;
    if code != core::OP_SIMD + core::SIMD_LOAD_MASKED_PTR as u32 && code != core::OP_SIMD + core::SIMD_STORE_MASKED_PTR as u32 {
        return false;
    }
    let vt = b.type_of(b.pool[(t.a + 2) as usize]);
    return is_vec(vt) && in_reg_of(cpu, vt);
}

const fn vop_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    if t.op != O_VOP || code < core::OP_SIMD || code >= core::OP_CMP_LANES {
        return false;
    }
    let c = (code - core::OP_SIMD) as u8;
    let rule = core::simd_op(c).rule;
    if rule == core::SR_HALF || rule == core::SR_CONCAT {
        let wt = ast::pick(rule == core::SR_HALF, b.type_of(b.pool[t.a as usize]), t.ty);
        return cpu.vector >= 32 && is_vec(wt) && type_bytes(wt, 8) == 32;
    }
    if rule != core::SR_MASK && rule != core::SR_CHOOSE {
        return front_reg_of(cpu, b, t) != 0 || gather_reg_of(cpu, b, t) || avx512_masked_reg_of(cpu, b, t);
    }
    let vt = b.type_of(b.pool[(t.a + (rule == core::SR_CHOOSE) as u32) as usize]);
    if !is_vec(vt) || lanes(vt) < 2 {
        return false;
    }
    let lt = lane_type(vt);
    let fl = is_float(lt);
    let cmp = c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE;
    if in_vreg(vt) {
        return rule == core::SR_CHOOSE || cmp && (fl || type_bytes(lt, 8) < 8 || cpu.vector == 64) || fl && (c == core::SIMD_IS_NAN || c == core::SIMD_IS_INF || c == core::SIMD_IS_FINITE || c == core::SIMD_IS_SIGN_NEG);
    }
    return rule == core::SR_MASK && cmp && (cpu.vector >= 32 && type_bytes(vt, 8) == 32 || cpu.vector == 64 && type_bytes(
        vt,
        8,
    ) == 64);
}

const fn reduce_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    if t.op != O_VOP || code < core::OP_SIMD || code >= core::OP_CMP_LANES || t.b != 1 {
        return false;
    }
    let c = (code - core::OP_SIMD) as u8;
    let vt = b.type_of(b.pool[t.a as usize]);
    let lt = lane_type(vt);
    let ints = c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_AND || c == core::SIMD_REDUCE_OR || c == core::SIMD_REDUCE_XOR || c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX;
    let kind = if is_float(lt) {
        c == core::SIMD_REDUCE_ADD_TREE && t.ty == lt
    } else {
        ints && type_bits(t.ty, 8) == type_bits(lt, 8)
    };
    return kind && is_vec(vt) && type_bytes(vt, 8) >= 16 && in_reg_of(cpu, vt);
}

const fn ext_reg_of(cpu: Cpu, t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    if t.op != O_VOP || code != core::OP_SIMD + core::SIMD_MIN as u32 && code != core::OP_SIMD + core::SIMD_MAX as u32 || t.b != 2 {
        return false;
    }
    let lt = lane_type(t.ty);
    let nb = type_bytes(t.ty, 8);
    return is_vec(t.ty) && is_int(lt) && type_bytes(lt, 8) <= 4 && (nb == 16 && in_vreg(t.ty) || nb == 32 && cpu.vector >= 32 && in_reg_of(
        cpu,
        t.ty,
    ));
}

const fn tbl_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    let nb = type_bytes(t.ty, 8);
    let tb = b.pool[t.a as usize];
    let ix = b.pool[(t.a + 1) as usize];
    if !cpu.vtbl || b.type_of(tb) != t.ty || b.type_of(ix) != t.ty {
        return false;
    }
    if nb == 16 {
        return in_vreg(t.ty);
    }
    if nb < 16 || !in_reg_of(cpu, t.ty) || !small_bytes(b, ix) || (tb & (VPARAM | VFLAG)) != 0 || b.insts[tb as usize].op != O_WCONST {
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

const fn perm_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    let pp = lv::classify_perm(b, t);
    if pp.kind == lv::PK_NONE {
        return false;
    }
    let nb = type_bytes(t.ty, 8);
    let eb = type_bytes(lane_type(t.ty), 8);
    if pp.kind == lv::PK_ID {
        return in_vreg(t.ty);
    }
    if pp.kind == lv::PK_DUP {
        return in_vreg(t.ty) && (eb == 4 || eb == 8 || eb == 2 && nb == 16 || cpu.vec_perm3 != 0);
    }
    if pp.kind == lv::PK_ROT {
        return in_vreg(t.ty) || nb == 32 && in_reg_of(cpu, t.ty);
    }
    if pp.kind == lv::PK_REV {
        return in_vreg(t.ty) && (eb >= 2 || cpu.vec_perm3 != 0);
    }
    if pp.kind == lv::PK_ZIP {
        if pp.arg == lv::PZIP_LO || pp.arg == lv::PZIP_HI {
            return in_vreg(t.ty);
        }
        return in_vreg(t.ty) && (eb == 4 || cpu.vec_perm3 != 0);
    }
    if pp.kind == lv::PK_TBL1 {
        return in_vreg(t.ty) && (nb == 16 && eb == 4 || cpu.vec_perm3 != 0);
    }
    return in_vreg(t.ty) && cpu.vec_perm3 != 0;
}

const fn idiom_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    if swaps_bytes(t) {
        return in_vreg(t.ty) && type_bytes(t.ty, 8) == 16 && type_bytes(lane_type(t.ty), 8) >= 2;
    }
    if perm_reg_of(cpu, b, t) {
        return true;
    }
    if looks_up_bytes(t) {
        return tbl_reg_of(cpu, b, t);
    }
    if permutes_lanes(t) {
        return cpu.vector >= 32 && b.type_of(b.pool[t.a as usize]) == t.ty && b.type_of(b.pool[(t.a + 1) as usize]) == vec_type(
            T_I32,
            8,
        );
    }
    if counts_zeros(t) {
        let eb = type_bytes(lane_type(t.ty), 8);
        return (cpu.vec_bits & eb) != 0 && (in_vreg(t.ty) && type_bytes(t.ty, 8) == 16 || in_reg_of(cpu, t.ty) && type_bytes(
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
    return is_int(lt) && type_bytes(lt, 8) <= 2 && (nb == 16 && in_vreg(t.ty) || nb > 16 && in_reg_of(cpu, t.ty));
}

const fn float_reg_of(cpu: Cpu, b: &Body, t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    if t.op != O_VOP || !is_vec(t.ty) || !is_float(lane_type(t.ty)) || code < core::OP_SIMD || code >= core::OP_CMP_LANES {
        return false;
    }
    let c = (code - core::OP_SIMD) as u8;
    let nb = type_bytes(t.ty, 8);
    let round = c == core::SIMD_FLOOR || c == core::SIMD_CEIL || c == core::SIMD_TRUNC;
    let num = (c == core::SIMD_MIN || c == core::SIMD_MAX) && (t.aux & VOP_NUM) != 0;
    if !(c == core::SIMD_ABS || round && (cpu.sse41 || nb > 16) || c == core::SIMD_FMA && cpu.fma || num) || !(in_vreg(
        t.ty,
    ) || nb > 16 && in_reg_of(cpu, t.ty)) {
        return false;
    }
    for k in 0..t.b {
        if b.type_of(b.pool[(t.a + k) as usize]) != t.ty {
            return false;
        }
    }
    return true;
}

/// Whether the x86-64 generator keeps `O_VOP` or vector conversion `t` for SSE/AVX lowering.
pub(package) const fn keeps_vop(cpu: Cpu, b: &Body, _i: u32, t: Inst) bool {
    if t.op != O_VOP {
        return conv_reg_of(cpu, b, t);
    }
    if vop_reg_of(cpu, b, t) || reduce_reg_of(cpu, b, t) || ext_reg_of(cpu, t) || idiom_reg_of(cpu, b, t) || float_reg_of(
        cpu,
        b,
        t,
    ) {
        return true;
    }
    let code = (t.aux & VOP_CODE) as u32;
    if t.b == 0 || code < core::OP_SIMD || code >= core::OP_CMP_LANES {
        return false;
    }
    let c = (code - core::OP_SIMD) as u8;
    if (c == core::SIMD_LOAD_MASKED_PTR || c == core::SIMD_STORE_MASKED_PTR) && t.b == 3 {
        let vt = b.type_of(b.pool[(t.a + 2) as usize]);
        if cpu.vector == 64 && is_vec(vt) && in_reg_of(cpu, vt) {
            return true;
        }
        let mut km: u64 = 0;
        return is_vec(vt) && type_bytes(vt, 8) <= 32 && lv::const_of(b, b.pool[(t.a + 1) as usize], &mut km);
    }
    let rule = core::simd_op(c).rule;
    if rule != core::SR_VEC {
        return false;
    }
    let vt = b.type_of(b.pool[t.a as usize]);
    let mut un = false;
    return is_vec(vt) && type_bytes(vt, 8) >= 8 && sse_of_simd(c, lane_type(vt), (t.aux & VOP_SIGNED) != 0, &mut un) != NONE;
}

const fn x64_spill_mask(off: i32, span: i32, lo: i32, hi: i32) u64 {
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

const fn x64_find_op(ops: &Vector<x::XOp>, byte_at: u32) u32 {
    let mut lo: usize = 0;
    let mut hi = ops.len();
    while lo < hi {
        let mid = lo + (hi - lo >> 1);
        let at = ops[mid].at;
        if at < byte_at {
            lo = mid + 1;
        } else if at > byte_at {
            hi = mid;
        } else {
            return mid as u32;
        }
    }
    return NONE;
}

const fn x64_find_u32(v: &Vector<u32>, key: u32) u32 {
    let mut lo: usize = 0;
    let mut hi = v.len();
    while lo < hi {
        let mid = lo + (hi - lo >> 1);
        let x = v[mid];
        if x < key {
            lo = mid + 1;
        } else if x > key {
            hi = mid;
        } else {
            return mid as u32;
        }
    }
    return NONE;
}

const fn x64_chain_start(c_lo: &Vector<u32>, pos: u32) u32 {
    return x64_find_u32(c_lo, pos);
}

const fn x64_chain_of(c_lo: &Vector<u32>, pos: u32) u32 {
    let mut lo: usize = 0;
    let mut hi = c_lo.len();
    while lo < hi {
        let mid = lo + (hi - lo >> 1);
        if c_lo[mid] <= pos {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return if lo == 0 {
        NONE
    } else {
        (lo - 1) as u32
    };
}

const fn x64_map_chain(c_lo: &Vector<u32>, delta: &Vector<i64>, body_n: u32, x: u32) u32 {
    if x >= body_n {
        return x;
    }
    let c = x64_chain_of(c_lo, x);
    return (x as i64 + delta[c as usize]) as u32;
}

// Locate the `[rsp + disp]` displacement field inside encoded instruction bytes `b[at..end)`.
// Returns `(ok, disp_byte_offset, disp_len)` verifying the existing displacement matches `want`.
const fn x64_find_rsp_disp(b: []u8, at: u32, end: u32, want: i32) (bool, u32, u8) {
    let mut p = at as usize;
    let hi = end as usize;
    if p >= hi || hi > b.len() {
        return (false, 0, 0);
    }
    // Skip legacy operand-size / SSE repeat prefixes.
    while p < hi && (b[p] == 0x66 || b[p] == 0xF2 || b[p] == 0xF3) {
        p += 1;
    }
    if p >= hi {
        return (false, 0, 0);
    }
    let b0 = b[p];
    if b0 == 0xC5 {
        p += 3; // 2-byte VEX + 1-byte opcode
    } else if b0 == 0xC4 {
        p += 4; // 3-byte VEX + 1-byte opcode
    } else if b0 == 0x62 {
        p += 5; // 4-byte EVEX + 1-byte opcode
    } else {
        if b0 >= 0x40 && b0 <= 0x4F {
            p += 1;
            if p >= hi {
                return (false, 0, 0);
            }
        }
        if b[p] == 0x0F {
            p += 1;
            if p >= hi {
                return (false, 0, 0);
            }
            if b[p] == 0x38 || b[p] == 0x3A {
                p += 2;
            } else {
                p += 1;
            }
        } else {
            p += 1;
        }
    }
    if p + 2 > hi {
        return (false, 0, 0);
    }
    let modrm = b[p];
    let md = modrm >> 6;
    let rm = modrm & 7;
    if rm != 4 || b[p + 1] != 0x24 {
        return (false, 0, 0);
    }
    let dp = p + 2;
    if md == 0 {
        return (want == 0, dp as u32, 0);
    }
    if md == 1 {
        if dp + 1 > hi {
            return (false, 0, 0);
        }
        let cur = (b[dp] as i8) as i32;
        return (cur == want, dp as u32, 1);
    }
    if md == 2 {
        if dp + 4 > hi {
            return (false, 0, 0);
        }
        let cur = (b[dp] as u32 | b[dp + 1] as u32 << 8 | b[dp + 2] as u32 << 16 | b[dp + 3] as u32 << 24) as i32;
        return (cur == want, dp as u32, 4);
    }
    return (false, 0, 0);
}

// Decode an x86-64 integer immediate materialization (`mov r32, imm32`, `mov r64, simm32`, or
// 10-byte `movabs r64, imm64`) at `b[at..end)` targeting `reg < 16`.
// Returns `(ok, full_64bit_val, cost)` where `cost == 2` for 10-byte `movabs` and `1` otherwise.
const fn x64_decode_mov_imm(b: []u8, at: u32, end: u32, reg: u8) (bool, u64, u8) {
    let p = at as usize;
    let hi = end as usize;
    if p >= hi || hi > b.len() || reg >= 16 {
        return (false, 0, 0);
    }
    let len = hi - p;
    let lo3 = reg & 7;
    if len == 10 {
        let want_rex = if reg >= 8 {
            0x49u8
        } else {
            0x48u8
        };
        if b[p] == want_rex && b[p + 1] == 0xB8 + lo3 {
            let lo = b[p + 2] as u64 | b[p + 3] as u64 << 8 | b[p + 4] as u64 << 16 | b[p + 5] as u64 << 24;
            let hiw = b[p + 6] as u64 | b[p + 7] as u64 << 8 | b[p + 8] as u64 << 16 | b[p + 9] as u64 << 24;
            return (true, lo | hiw << 32, 2);
        }
    } else if len == 5 && reg < 8 {
        if b[p] == 0xB8 + lo3 {
            let v = b[p + 1] as u64 | b[p + 2] as u64 << 8 | b[p + 3] as u64 << 16 | b[p + 4] as u64 << 24;
            return (true, v, 1);
        }
    } else if len == 6 && reg >= 8 {
        if b[p] == 0x41 && b[p + 1] == 0xB8 + lo3 {
            let v = b[p + 2] as u64 | b[p + 3] as u64 << 8 | b[p + 4] as u64 << 16 | b[p + 5] as u64 << 24;
            return (true, v, 1);
        }
    } else if len == 7 {
        let want_rex = if reg >= 8 {
            0x49u8
        } else {
            0x48u8
        };
        if b[p] == want_rex && b[p + 1] == 0xC7 && b[p + 2] == 0xC0 + lo3 {
            let u = b[p + 3] as u32 | b[p + 4] as u32 << 8 | b[p + 5] as u32 << 16 | b[p + 6] as u32 << 24;
            return (true, ((u as i32) as i64) as u64, 1);
        }
    }
    return (false, 0, 0);
}

const fn encode_mov_rr(out: &mut [u8; 8], sz: u8, dst: u8, src: u8) usize {
    let mut n: usize = 0;
    let rex: u8 = ast::pick(sz == 8, 8u8, 0u8) | (src >> 3 & 1) << 2 | dst >> 3 & 1;
    if rex != 0 {
        out[n] = 0x40 | rex;
        n += 1;
    }
    out[n] = 0x89;
    n += 1;
    out[n] = 0xC0 | (src & 7) << 3 | dst & 7;
    n += 1;
    return n;
}

// `movaps xmm_dst, xmm_src` (`[REX] 0F 28 /r`): copies all 128 bits.
const fn encode_movaps(out: &mut [u8; 8], dst: u8, src: u8) usize {
    let mut n: usize = 0;
    let rex: u8 = (dst >> 3 & 1) << 2 | src >> 3 & 1;
    if rex != 0 {
        out[n] = 0x40 | rex;
        n += 1;
    }
    out[n] = 0x0F;
    n += 1;
    out[n] = 0x28;
    n += 1;
    out[n] = 0xC0 | (dst & 7) << 3 | src & 7;
    n += 1;
    return n;
}

// `movq xmm_dst, xmm_src` (`F3 [REX] 0F 7E /r`): copies low 64 bits and zeroes upper 64 bits.
const fn encode_movq(out: &mut [u8; 8], dst: u8, src: u8) usize {
    let mut n: usize = 0;
    out[n] = 0xF3;
    n += 1;
    let rex: u8 = (dst >> 3 & 1) << 2 | src >> 3 & 1;
    if rex != 0 {
        out[n] = 0x40 | rex;
        n += 1;
    }
    out[n] = 0x0F;
    n += 1;
    out[n] = 0x7E;
    n += 1;
    out[n] = 0xC0 | (dst & 7) << 3 | src & 7;
    n += 1;
    return n;
}

// `vmovaps xmm_dst, xmm_src` (`VEX.128.0F.WIG 28 /r`): copies all 128 bits and zeroes upper YMM bits.
const fn encode_vmovaps(out: &mut [u8; 8], dst: u8, src: u8) usize {
    let mut n: usize = 0;
    let r: u8 = ast::pick(dst < 8, 0x80u8, 0u8);
    if src < 8 {
        out[n] = 0xC5;
        n += 1;
        out[n] = r | 0x78;
        n += 1;
    } else {
        out[n] = 0xC4;
        n += 1;
        out[n] = r | 0x41;
        n += 1;
        out[n] = 0x78;
        n += 1;
    }
    out[n] = 0x28;
    n += 1;
    out[n] = 0xC0 | (dst & 7) << 3 | src & 7;
    n += 1;
    return n;
}

// `vmovq xmm_dst, xmm_src` (`VEX.128.F3.0F.WIG 7E /r`): copies low 64 bits and zeroes upper bits.
const fn encode_vmovq(out: &mut [u8; 8], dst: u8, src: u8) usize {
    let mut n: usize = 0;
    let r: u8 = ast::pick(dst < 8, 0x80u8, 0u8);
    if src < 8 {
        out[n] = 0xC5;
        n += 1;
        out[n] = r | 0x7A;
        n += 1;
    } else {
        out[n] = 0xC4;
        n += 1;
        out[n] = r | 0x41;
        n += 1;
        out[n] = 0x7A;
        n += 1;
    }
    out[n] = 0x7E;
    n += 1;
    out[n] = 0xC0 | (dst & 7) << 3 | src & 7;
    n += 1;
    return n;
}

// Encode `[REX] [0F] opc reg_op, [rsp + disp]` (or `[rsp + disp], reg_op` for `0x39`/`0x85`).
const fn x64_encode_rsp_op(out: &mut [u8; 12], sz: u8, two_byte: bool, opc: u8, reg_op: u8, disp: i32) usize {
    let mut n: usize = 0;
    let rex: u8 = ast::pick(sz == 8, 8u8, 0u8) | (reg_op >> 3 & 1) << 2;
    if rex != 0 {
        out[n] = 0x40 | rex;
        n += 1;
    }
    if two_byte {
        out[n] = 0x0F;
        n += 1;
    }
    out[n] = opc;
    n += 1;
    let mod_bits: u8 = if disp == 0 {
        0x00u8
    } else if disp >= -128 && disp <= 127 {
        0x40u8
    } else {
        0x80u8
    };
    out[n] = mod_bits | (reg_op & 7) << 3 | 4;
    n += 1;
    out[n] = 0x24;
    n += 1;
    if mod_bits == 0x40 {
        out[n] = disp as u8;
        n += 1;
    } else if mod_bits == 0x80 {
        let u = disp as u32;
        out[n] = u as u8;
        out[n + 1] = (u >> 8) as u8;
        out[n + 2] = (u >> 16) as u8;
        out[n + 3] = (u >> 24) as u8;
        n += 4;
    }
    return n;
}

// Verify `b[i_at..i_end]` is `mov r, [rsp+disp]` (`sz` in {4,8}) and `b[j_at..j_end]` is a matching-width
// reg-reg ALU/CMP/TEST/IMUL/CMOV reading `r`; if foldable, encode `op dst, [rsp+disp]` into `out` and
// return its byte length, else 0.
const fn x64_fold_load_op(
    b: []u8,
    i_at: u32,
    i_end: u32,
    j_at: u32,
    j_end: u32,
    r: u8,
    sz: u8,
    disp: i32,
    out: &mut [u8; 12],
) usize {
    // 1. Verify exact `mov r, [rsp + disp]` bytes in `b[i_at..i_end]`.
    if i_end <= i_at + 2 || j_end <= j_at + 1 || j_end as usize > b.len() {
        return 0;
    }
    let mut p = i_at as usize;
    let mut rex_i: u8 = 0;
    if (b[p] & 0xF0) == 0x40 {
        rex_i = b[p];
        p += 1;
    }
    let want_w = sz == 8;
    if (rex_i & 8) != 0 != want_w || (rex_i & 4) != 0 != r >= 8 || (rex_i & 3) != 0 {
        return 0;
    }
    if p + 3 > i_end as usize || b[p] != 0x8B {
        return 0;
    }
    let m1 = b[p + 1];
    let md1 = m1 >> 6;
    if md1 == 3 || (m1 >> 3 & 7) != (r & 7) || (m1 & 7) != 4 || b[p + 2] != 0x24 {
        return 0;
    }
    let dlen1: usize = if md1 == 0 {
        0
    } else if md1 == 1 {
        1
    } else {
        4
    };
    if p + 3 + dlen1 != i_end as usize {
        return 0;
    }
    let dec_disp: i32 = if md1 == 0 {
        0
    } else if md1 == 1 {
        b[p + 3] as i8
    } else {
        (b[p + 3] as u32 | b[p + 4] as u32 << 8 | b[p + 5] as u32 << 16 | b[p + 6] as u32 << 24) as i32
    };
    if dec_disp != disp {
        return 0;
    }

    // 2. Decode exact reg-reg `b[j_at..j_end]` and fold `[rsp + disp]` directly into its memory operand.
    let mut q = j_at as usize;
    let mut rex_j: u8 = 0;
    if (b[q] & 0xF0) == 0x40 {
        rex_j = b[q];
        q += 1;
    }
    if (rex_j & 8) != 0 != want_w || (rex_j & 2) != 0 || q >= j_end as usize {
        return 0;
    }
    let r_hi: u8 = (rex_j >> 2 & 1) << 3;
    let b_hi: u8 = (rex_j & 1) << 3;
    let rem = j_end as usize - q;
    if rem == 2 {
        let opc = b[q];
        let m2 = b[q + 1];
        if (m2 & 0xC0) != 0xC0 {
            return 0;
        }
        let reg_op = r_hi | m2 >> 3 & 7;
        let rm_op = b_hi | m2 & 7;
        if opc == 0x01 || opc == 0x09 || opc == 0x11 || opc == 0x19 || opc == 0x21 || opc == 0x29 || opc == 0x31 || opc == 0x39 {
            if reg_op == r && rm_op != r {
                return x64_encode_rsp_op(out, sz, false, opc + 2, rm_op, disp);
            }
            if opc == 0x39 && rm_op == r && reg_op != r {
                return x64_encode_rsp_op(out, sz, false, 0x39, reg_op, disp);
            }
            return 0;
        }
        if opc == 0x85 {
            if reg_op == r && rm_op != r {
                return x64_encode_rsp_op(out, sz, false, 0x85, rm_op, disp);
            }
            if rm_op == r && reg_op != r {
                return x64_encode_rsp_op(out, sz, false, 0x85, reg_op, disp);
            }
            return 0;
        }
        return 0;
    }
    if rem == 3 && b[q] == 0x0F {
        let opc2 = b[q + 1];
        let m2 = b[q + 2];
        if (m2 & 0xC0) != 0xC0 {
            return 0;
        }
        let reg_op = r_hi | m2 >> 3 & 7;
        let rm_op = b_hi | m2 & 7;
        if (opc2 == 0xAF || opc2 >= 0x40 && opc2 <= 0x4F) && rm_op == r && reg_op != r {
            return x64_encode_rsp_op(out, sz, true, opc2, reg_op, disp);
        }
        return 0;
    }
    return 0;
}

// ---- The immediates, proved ----

// `imm32_of`: a constant whose value at `bits` bits, read as signed, fits 32 bits is the immediate the
// processor sign-extends to 64 bits, at those `bits` bits.
lemma imm32_holds(k: u64, bits: u32)
    requires bits == 8 || bits == 16 || bits == 32 || bits == 64
    requires sign_extend(k, bits) >= -2147483648 && sign_extend(k, bits) <= 2147483647
    ensures (((sign_extend(k, bits) as i32) as i64) as u64 & mask_of(bits)) == (k & mask_of(bits))
{}
