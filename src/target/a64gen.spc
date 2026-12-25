// The arm64 code generator: LIR bodies to machine code in one pass per body (after TPDE, Schwarz, Kamm
// and Engelke 2025), into an object (`codegen::obj`).
//
// Values: an integer up to 64 bits or a pointer lives in an x register, a float in a v register; an i128
// or a vector lives in its stack slot. A register's upper bits beyond an i8, i16 or i32 value are
// undefined: an operation that reads them extends first. Registers are allocated greedily as the
// instructions encode; a value dies at its last use in the block that ends its live range, a value live
// past its block is in its home (a stack slot, or a callee-saved register held for its whole range
// when it is defined in a loop) before the block's branch, and a block whose only predecessor falls
// through to it keeps the register state. Constants and symbol and slot addresses rematerialize at each
// use.
//
// Registers: x0..x15 and v0..v7, v16..v29 are allocated; x19..x28 and v8..v15 hold loop values; x16
// (data) and x17 (addresses), v30 and v31 are scratch; x18 is reserved; x29 is the frame pointer, x30 the
// link register. Frame (from sp up): the outgoing stack arguments, the LIR slots, the spills and memory
// values, the callee-saved registers, then x29 and x30, which x29 points at.
import lir::ir as *;
import lir::ir as ir;
import codegen::live as lv;
import codegen::postcfg as pcfg;
import codegen::postreg as pr;
import codegen::verify as cgv;
import lir::switches as sws;
import codegen::place;
import codegen::place as *;
import codegen::gen_core as gc;
import lir::verify as lver;
import codegen::obj as ob;
import codegen::dwarf as dw;
import target::a64 as a;
import target::a64mir as mir;
import target::a64tab as atab;
import target::aapcs64 as cc;
import codegen::abi as ab;
import ir::core as core;
import std::float as fl;
import target::assembler as asmr;
import target::intrin as intrin;
import target::table as tgt;

// MRS x16, DIT; MSR DIT, #1; MSR DIT, #0; ISB (Arm ARM: DIT, ISB).
const MRS_DIT_IP0: u32 = 0xD53B42B0;
const MSR_DIT_1: u32 = 0xD503415F;
const MSR_DIT_0: u32 = 0xD503405F;
const ISB: u32 = 0xD5033FDF;
import ast::ast as ast;

// `Gen::zero_quads` counts at most this many runs of four stores of 0.
const ZERO_QUADS: u32 = 8;
const V0: u8 = 32; // register number of v0: x registers are 0..31

// Constant-size `O_MEMSET` and non-overlapping `O_MEMCPY` inline up to A64_MEM_INLINE bytes through
// scratch registers alone (overlapping copies stay at `MEM_INLINE`). Variable-size ops call per-object
// shared NEON leaf stubs (`__sc_out.m*`) up to MEM_FAST_* bytes that tail-branch to libc above that limit.
const A64_MEM_INLINE: u64 = 256;
const MEM_FAST_SET: u32 = 2048;
const MEM_FAST_CPY: u32 = 512;
const MEM_FAST_MOVE: u32 = 64;

// The register number of part `pa`.
// The SVE comparison into p0 governed by p7 of each LIR condition (`C_*` order; `pred_mask` takes an integer
// one, or a float `oeq`, `une`, `olt` .. `oge`): its encoding of p0, p7 and size 0, and whether its operands
// swap (`a < b` is `b > a`); 0 for none.
const SVE_CMP: [(u32, bool); 18] = [
    (0x2400A000, false), // eq: CMPEQ
    (0x2400A010, false), // ne: CMPNE
    (0x24008010, true), // slt: CMPGT
    (0x24008000, true), // sle: CMPGE
    (0x24008010, false), // sgt
    (0x24008000, false), // sge
    (0x24000010, true), // ult: CMPHI
    (0x24000000, true), // ule: CMPHS
    (0x24000010, false), // ugt
    (0x24000000, false), // uge
    (0x65006000, false), // oeq: FCMEQ
    (0, false), // one
    (0x65004010, true), // olt: FCMGT
    (0x65004000, true), // ole: FCMGE
    (0x65004010, false), // ogt
    (0x65004000, false), // oge
    (0, false), // ueq
    (0x65006010, false), // une: FCMNE
];

const fn preg(pa: ab::Part) u8 {
    return pa.reg + ast::pick(pa.v, V0, 0);
}

// Register sets: bit `r` for register number `r`.
const XALLOC: u64 = 0xFFFF;
const XFIX: u64 = 0x1FF80000;
// The lower register of each pair of callee-saved registers `finish` saves together: x19/x20 to x27/x28,
// d8/d9 to d14/d15.
const PAIRS: u64 = 0x0AA80000 | 0x55u64 << 40;
// The caller-saved x registers a value may hold for its whole range: x9..x15 (no argument register); in
// a body that calls nothing, x0..x8 too; in one whose every call saves the homes around it (a rare
// block's), x2..x8 too (`Gen.scr`).
const XSCR: u64 = 0xFE00;
const XSCR_LEAF: u64 = 0xFFFF;
const XSCR_RARE: u64 = 0xFFFC;

// The caller-saved v registers a value may hold for its whole range: v16..v29.
const fn vscr() u64 {
    return 0x3FFFu64 << 48;
}

// The `bsl` of template text `tx` (`bsl <mask>, <true>, <false>`) as the instruction that writes the same
// result over its true operand (`k` 1: `bif <true>, <false>, <mask>`) or its false one (`k` 2:
// `bit <false>, <true>, <mask>`).
fn select_form(tx: str, k: u32) String {
    let ops = tx.slice(4, tx.len());
    let c1 = ops.find(", ") as usize;
    let rest = ops.slice(c1 + 2, ops.len());
    let c2 = rest.find(", ") as usize;
    let mask = ops.slice(0, c1);
    let yes = rest.slice(0, c2);
    let no = rest.slice(c2 + 2, rest.len());
    let mut s = String::new();
    if k == 1 {
        s.push_str("bif ");
        s.push_str(yes);
        s.push_str(", ");
        s.push_str(no);
    } else {
        s.push_str("bit ");
        s.push_str(no);
        s.push_str(", ");
        s.push_str(yes);
    }
    s.push_str(", ");
    s.push_str(mask);
    return s;
}

// The allocatable v registers: v0..v7 and v16..v29.
const fn valloc() u64 {
    return 0xFFu64 << 32 | 0x3FFFu64 << 48;
}

// The v registers for loop values: v8..v15.
const fn vfix() u64 {
    return 0xFFu64 << 40;
}

// A pending condition: the flags hold the result of the instruction before, which a branch or select
// right after reads instead of a value.

// Proven active bit-width of constant `v`: `0` means unknown/64-bit, `1..=63` means bits >= k are 0.
const fn bits_width(v: u64) u8 {
    if v == 0 {
        return 1;
    }
    let w = 64 - v.leading_zeros() as u8;
    return ast::pick(w >= 64, 0u8, w);
}

const fn zbits_min(a: u8, b: u8) u8 {
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    return ast::pick(a < b, a, b);
}

const fn zbits_max(a: u8, b: u8) u8 {
    if a == 0 || b == 0 {
        return 0;
    }
    return ast::pick(a > b, a, b);
}

const fn zbits_clamp32(z: u8) u8 {
    return if z != 0 && z <= 32 {
        z
    } else {
        32
    };
}

const fn sext_bits(v: u32, bits: u32) i32 {
    let s = 32 - bits;
    return (v << s) as i32 >> s as i32;
}

// Straight-line physical GP register tracker: copy equality (`eq_mask`/`eq_src`), known 64-bit
// constants (`k_mask`/`k_val`), and proven maximum active bit-widths (`zbits`: 0 = unknown/64-bit,
// 1..=63 = all bits >= k are proven zero).
struct RegTrack {
    eq_mask: u32,
    k_mask: u32,
    sym_mask: u32,
    zbits: [u8; 32],
    eq_src: [u8; 32],
    k_val: [u64; 31],
    sym_id: [u32; 31],
    sym_add: [i64; 31],
}

extend RegTrack {
    const fn reset(self: &mut Self) {
        self.eq_mask = 0;
        self.k_mask = 0;
        self.sym_mask = 0;
        self.zbits = [0; 32];
    }

    const fn kill_reg(self: &mut Self, r: u32) {
        if r >= 31 {
            return;
        }
        let b = 1u32 << r;
        self.eq_mask &= ~b;
        self.k_mask &= ~b;
        self.sym_mask &= ~b;
        self.zbits[r as usize] = 0;
        let mut m = self.eq_mask;
        // Each step clears one bit: at most 31 steps.
        while m != 0 {
            let j = m.trailing_zeros();
            m &= m - 1;
            if self.eq_src[j] as u32 == r {
                self.eq_mask &= ~(1u32 << j as u32);
            }
        }
    }

    const fn regs_equal(self: &Self, a: u8, b: u8) bool {
        if a == b {
            return true;
        }
        let am = (self.eq_mask & 1u32 << a as u32) != 0;
        let bm = (self.eq_mask & 1u32 << b as u32) != 0;
        if am && self.eq_src[a as usize] == b || bm && self.eq_src[b as usize] == a || am && bm && self.eq_src[a as usize] == self.eq_src[b as usize] {
            return true;
        }
        return (self.k_mask & 1u32 << a as u32) != 0 && (self.k_mask & 1u32 << b as u32) != 0 && self.k_val[a as usize] == self.k_val[b as usize];
    }

    const fn step(self: &mut Self, w: u32) {
        // Branches, calls, and system instructions.
        if (w & 0x1C000000) == 0x14000000 {
            // Conditional fallthrough branches (`b.cond`, `cbz`/`cbnz`, `tbz`/`tbnz`) write no GP register.
            if (w & 0xFF000010) == 0x54000000 || (w & 0x7E000000) == 0x34000000 || (w & 0x7E000000) == 0x36000000 {
                return;
            }
            // Direct `bl` preserves AAPCS64 callee-saved registers `x19..x28`.
            if (w & 0xFC000000) == 0x94000000 {
                let csr_keep: u32 = 0x1FF80000u32;
                self.k_mask &= csr_keep;
                self.sym_mask &= csr_keep;
                self.eq_mask &= csr_keep;
                let mut m = self.eq_mask;
                while m != 0 {
                    let j = m.trailing_zeros();
                    m &= m - 1;
                    let s = self.eq_src[j] as u32;
                    if s < 19 || s > 28 {
                        self.eq_mask &= ~(1u32 << j as u32);
                    }
                }
                for r in 0..19usize {
                    self.zbits[r] = 0;
                }
                self.zbits[29] = 0;
                self.zbits[30] = 0;
                self.zbits[31] = 0;
                return;
            }
            self.reset();
            return;
        }
        // Conditional compares write only NZCV.
        if (w & 0x1FE00410) == 0x1A400000 {
            return;
        }
        // Loads, stores, and atomics.
        if (w & 0x0A000000) == 0x08000000 {
            // Non-writeback stores (`str`/`strb`/`strh`/`stur`/`stp` signed-offset) write no GP register.
            // Check both `opc` bits (bits 23:22 == 00) so signed loads (`ldrsw`/`ldrsb`/`ldrsh`, opc=10) fall through.
            if (w & 0x3BC00000) == 0x39000000 || (w & 0x3BE00C00) == 0x38000000 || (w & 0x3BE00C00) == 0x38200800 || (w & 0x3BC00000) == 0x29000000 {
                return;
            }
            // Load/store pair (`ldp`/`stp` with or without writeback).
            if (w & 0x38000000) == 0x28000000 {
                if (w & 0x01800000) != 0x01000000 && (w & 0x01800000) != 0 {
                    self.kill_reg(w >> 5 & 31);
                }
                if (w & 0x00400000) != 0 && (w & 0x04000000) == 0 {
                    let rt = w & 31;
                    let rt2 = w >> 10 & 31;
                    self.kill_reg(rt);
                    self.kill_reg(rt2);
                    // `ldp wt1, wt2` (`opc == 0`): zero-extends both 32-bit loads; `ldpsw` (`opc == 1`) sign-extends.
                    if w >> 30 == 0 {
                        if rt < 31 {
                            self.zbits[rt as usize] = 32;
                        }
                        if rt2 < 31 {
                            self.zbits[rt2 as usize] = 32;
                        }
                    }
                }
                return;
            }
            // Single-register loads and stores (`uimm`, `unscaled`, `reg`, `post`/`pre`).
            if (w & 0x3B000000) == 0x39000000 || (w & 0x3B200C00) == 0x38000000 || (w & 0x3B200C00) == 0x38200800 || (w & 0x3B200400) == 0x38000400 {
                if (w & 0x3B200400) == 0x38000400 {
                    self.kill_reg(w >> 5 & 31);
                }
                if (w & 0x04000000) == 0 {
                    let opc = w >> 22 & 3;
                    if opc != 0 {
                        let rd = w & 31;
                        self.kill_reg(rd);
                        // Unsigned loads (`opc == 1`): `ldrb` (8), `ldrh` (16), `ldr w` (32); exclude `ldrsb`/`ldrsh`/`ldrsw`.
                        if rd < 31 && opc == 1 {
                            let sz = w >> 30;
                            if sz == 0 {
                                self.zbits[rd as usize] = 8;
                            } else if sz == 1 {
                                self.zbits[rd as usize] = 16;
                            } else if sz == 2 {
                                self.zbits[rd as usize] = 32;
                            }
                        }
                    }
                }
                return;
            }
            // `stlr` writes no GP register; `ldapr`/`ldar` zero-extend narrow widths.
            if (w & 0x3FFFFC00) == 0x089FFC00 {
                return;
            }
            if (w & 0x3FFFFC00) == 0x38BFC000 || (w & 0x3FFFFC00) == 0x08DFFC00 {
                let rd = w & 31;
                self.kill_reg(rd);
                if rd < 31 {
                    let sz = w >> 30;
                    if sz == 0 {
                        self.zbits[rd as usize] = 8;
                    } else if sz == 1 {
                        self.zbits[rd as usize] = 16;
                    } else if sz == 2 {
                        self.zbits[rd as usize] = 32;
                    }
                }
                return;
            }
            // Atomics, exclusives, or any other memory form: clear conservatively.
            self.reset();
            return;
        }
        // Data Processing -- Immediate.
        if (w & 0x1C000000) == 0x10000000 {
            // `adr` / `adrp` always produce 64-bit addresses.
            if (w & 0x1F000000) == 0x10000000 {
                self.kill_reg(w & 31);
                return;
            }
            // `movn` / `movz` / `movk`.
            if (w & 0x1F800000) == 0x12800000 {
                let sf = (w & 0x80000000) != 0;
                let opc = w >> 29 & 3;
                let hw = w >> 21 & 3;
                let imm16 = w >> 5 & 0xFFFF;
                let rd = w & 31;
                let old_z = if rd < 31 {
                    self.zbits[rd as usize]
                } else {
                    0u8
                };
                let old_k = rd < 31 && (self.k_mask & 1u32 << rd) != 0;
                let old_v = if old_k {
                    self.k_val[rd as usize]
                } else {
                    0u64
                };
                self.kill_reg(rd);
                if rd < 31 {
                    let shift = (hw * 16) as u64;
                    if opc == 2 {
                        let val = imm16 as u64 << shift;
                        self.k_mask |= 1u32 << rd;
                        self.k_val[rd as usize] = val;
                        self.zbits[rd as usize] = bits_width(val);
                    } else if opc == 0 {
                        let mut val = ~(imm16 as u64 << shift);
                        if !sf {
                            val &= 0xFFFFFFFF;
                        }
                        self.k_mask |= 1u32 << rd;
                        self.k_val[rd as usize] = val;
                        self.zbits[rd as usize] = bits_width(val);
                    } else if opc == 3 {
                        if old_k {
                            let mut val = old_v & ~(0xFFFFu64 << shift) | imm16 as u64 << shift;
                            if !sf {
                                val &= 0xFFFFFFFF;
                            }
                            self.k_mask |= 1u32 << rd;
                            self.k_val[rd as usize] = val;
                            self.zbits[rd as usize] = bits_width(val);
                        } else {
                            let kw = bits_width(imm16 as u64 << shift);
                            self.zbits[rd as usize] = if sf {
                                zbits_max(old_z, kw)
                            } else {
                                zbits_max(zbits_clamp32(old_z), kw)
                            };
                        }
                    }
                }
                return;
            }
            // Logical immediate (`and`/`orr`/`eor`/`ands`).
            if (w & 0x1F800000) == 0x12000000 {
                let sf = (w & 0x80000000) != 0;
                let opc = w >> 29 & 3;
                let nrs = w >> 10 & 0x1FFF;
                let rn = w >> 5 & 31;
                let rd = w & 31;
                let zn = if rn < 31 {
                    self.zbits[rn as usize]
                } else {
                    1u8
                };
                self.kill_reg(rd);
                if rd < 31 {
                    switch atab::bitmask_value(nrs, sf) {
                        Some(imm) => {
                            let iw = bits_width(imm);
                            if opc == 0 || opc == 3 {
                                self.zbits[rd as usize] = zbits_min(zn, iw);
                            } else if rn == 31 {
                                self.k_mask |= 1u32 << rd;
                                self.k_val[rd as usize] = imm;
                                self.zbits[rd as usize] = iw;
                            } else {
                                self.zbits[rd as usize] = if sf {
                                    zbits_max(zn, iw)
                                } else {
                                    zbits_max(zbits_clamp32(zn), iw)
                                };
                            }
                        },
                        None => {
                            if !sf {
                                self.zbits[rd as usize] = 32;
                            }
                        },
                    }
                }
                return;
            }
            // Bitfield (`sbfm`/`bfm`/`ubfm`: includes `uxtb`, `uxth`, `ubfx`, `lsr`, `lsl`, `ubfiz`).
            if (w & 0x1F800000) == 0x13000000 {
                let sf = (w & 0x80000000) != 0;
                let opc = w >> 29 & 3;
                let immr = w >> 16 & 0x3F;
                let imms = w >> 10 & 0x3F;
                let rn = w >> 5 & 31;
                let rd = w & 31;
                let zn = if rn < 31 {
                    self.zbits[rn as usize]
                } else {
                    1u8
                };
                self.kill_reg(rd);
                if rd < 31 {
                    let regsize: u32 = ast::pick(sf, 64u32, 32u32);
                    if opc == 2 && immr < regsize && imms < regsize {
                        if imms >= immr {
                            let mut ew = imms - immr + 1;
                            if zn != 0 {
                                let nw = if immr >= zn as u32 {
                                    1u32
                                } else {
                                    zn as u32 - immr
                                };
                                if nw < ew {
                                    ew = nw;
                                }
                            }
                            self.zbits[rd as usize] = if ew >= 64 {
                                0u8
                            } else {
                                ew as u8
                            };
                        } else {
                            let mut src_w = imms + 1;
                            if zn != 0 && zn < src_w {
                                src_w = zn;
                            }
                            let ew = regsize - immr + src_w;
                            let ew2 = ast::pick(ew > regsize, regsize, ew);
                            self.zbits[rd as usize] = if ew2 >= 64 {
                                0u8
                            } else {
                                ew2 as u8
                            };
                        }
                    } else if !sf {
                        self.zbits[rd as usize] = 32;
                    }
                }
                return;
            }
            // Other DP-Immediate (`add`/`sub` imm, `extr`, `minmax_imm`): 32-bit ops zero upper 32 bits.
            let rd = w & 31;
            self.kill_reg(rd);
            if rd < 31 && (w & 0x80000000) == 0 {
                self.zbits[rd as usize] = 32;
            }
            return;
        }
        // Data Processing -- Register.
        if (w & 0x0E000000) == 0x0A000000 {
            // 64-bit `mov xd, xm` (`orr xd, xzr, xm`).
            if (w & 0xFFE0FFE0) == 0xAA0003E0 {
                let rd = w & 31;
                let rm = w >> 16 & 31;
                if rd < 31 {
                    if rm == 31 {
                        self.kill_reg(rd);
                        self.k_mask |= 1u32 << rd;
                        self.k_val[rd as usize] = 0;
                        self.zbits[rd as usize] = 1;
                    } else if rd != rm {
                        let km = (self.k_mask & 1u32 << rm) != 0;
                        let kv = self.k_val[rm as usize];
                        let sm = (self.sym_mask & 1u32 << rm) != 0;
                        let sid = self.sym_id[rm as usize];
                        let sadd = self.sym_add[rm as usize];
                        let zb = self.zbits[rm as usize];
                        self.kill_reg(rd);
                        self.eq_mask |= 1u32 << rd;
                        self.eq_src[rd as usize] = rm as u8;
                        if km {
                            self.k_mask |= 1u32 << rd;
                            self.k_val[rd as usize] = kv;
                        }
                        if sm {
                            self.sym_mask |= 1u32 << rd;
                            self.sym_id[rd as usize] = sid;
                            self.sym_add[rd as usize] = sadd;
                        }
                        self.zbits[rd as usize] = zb;
                    }
                }
                return;
            }
            // 32-bit `mov wd, wm` (`orr wd, wzr, wm`).
            if (w & 0xFFE0FFE0) == 0x2A0003E0 {
                let rd = w & 31;
                let rm = w >> 16 & 31;
                if rd < 31 {
                    if rm == 31 {
                        self.kill_reg(rd);
                        self.k_mask |= 1u32 << rd;
                        self.k_val[rd as usize] = 0;
                        self.zbits[rd as usize] = 1;
                    } else {
                        let zm = self.zbits[rm as usize];
                        if zm != 0 && zm <= 32 {
                            if rd != rm {
                                let km = (self.k_mask & 1u32 << rm) != 0;
                                let kv = self.k_val[rm as usize];
                                self.kill_reg(rd);
                                self.eq_mask |= 1u32 << rd;
                                self.eq_src[rd as usize] = rm as u8;
                                if km {
                                    self.k_mask |= 1u32 << rd;
                                    self.k_val[rd as usize] = kv;
                                }
                                self.zbits[rd as usize] = zm;
                            }
                        } else {
                            self.kill_reg(rd);
                            self.zbits[rd as usize] = 32;
                        }
                    }
                }
                return;
            }
            // `cset rd, cond` (`csinc rd, zr, zr, inv(cond)`): always 0 or 1.
            if (w & 0x7FFF0FE0) == 0x1A9F07E0 {
                let rd = w & 31;
                self.kill_reg(rd);
                if rd < 31 {
                    self.zbits[rd as usize] = 1;
                }
                return;
            }
            // `csel rd, rn, rm, cond`.
            if (w & 0x7FE00C00) == 0x1A800000 {
                let sf = (w & 0x80000000) != 0;
                let rd = w & 31;
                let rn = w >> 5 & 31;
                let rm = w >> 16 & 31;
                let zn = if rn < 31 {
                    self.zbits[rn as usize]
                } else {
                    1u8
                };
                let zm = if rm < 31 {
                    self.zbits[rm as usize]
                } else {
                    1u8
                };
                self.kill_reg(rd);
                if rd < 31 {
                    let z = zbits_max(zn, zm);
                    self.zbits[rd as usize] = if sf {
                        z
                    } else {
                        zbits_clamp32(z)
                    };
                }
                return;
            }
            // Unshifted logical register (`and`/`orr`/`eor`/`ands` with `shift == 0`, `N == 0`, `amt == 0`).
            if (w & 0x1FE0FC00) == 0x0A000000 {
                let sf = (w & 0x80000000) != 0;
                let opc = w >> 29 & 3;
                let rd = w & 31;
                let rn = w >> 5 & 31;
                let rm = w >> 16 & 31;
                let zn = if rn < 31 {
                    self.zbits[rn as usize]
                } else {
                    1u8
                };
                let zm = if rm < 31 {
                    self.zbits[rm as usize]
                } else {
                    1u8
                };
                self.kill_reg(rd);
                if rd < 31 {
                    let z = if opc == 0 || opc == 3 {
                        zbits_min(zn, zm)
                    } else {
                        zbits_max(zn, zm)
                    };
                    self.zbits[rd as usize] = if sf {
                        z
                    } else {
                        zbits_clamp32(z)
                    };
                }
                return;
            }
            // Other DP-Register ops: 32-bit form zeroes upper 32 bits.
            let rd = w & 31;
            self.kill_reg(rd);
            if rd < 31 && (w & 0x80000000) == 0 {
                self.zbits[rd as usize] = 32;
            }
            return;
        }
        // All other instructions (FP/SIMD/SVE): clear GP `rd = w & 31` conservatively, never marking `zbits`.
        self.kill_reg(w & 31);
    }
}

// Decode a non-writeback single-register unsigned load or store (`ldst_uimm` or `ldst_unscaled`).
// Signed GP loads (`ldrsb`/`ldrsh`/`ldrsw`) and `prfm` return `ok = false`.
const fn decode_ldst(w: u32) (bool, u32, bool, u32, u32, i32) {
    let uimm = (w & 0x3B000000) == 0x39000000;
    let unsc = (w & 0x3B200C00) == 0x38000000;
    if !uimm && !unsc {
        return (false, 0, false, 0, 0, 0);
    }
    let sz = w >> 30;
    let v = (w & 0x04000000) != 0;
    let opc = w >> 22 & 3;
    let rn = w >> 5 & 31;
    let rt = w & 31;
    let mut kind: u32 = 0;
    let mut load = false;
    let mut shift: u32 = sz;
    if !v {
        if opc == 0 {
            kind = sz;
            load = false;
        } else if opc == 1 {
            kind = sz;
            load = true;
        } else {
            return (false, 0, false, 0, 0, 0);
        }
    } else if sz == 0 && (opc == 2 || opc == 3) {
        kind = a::M_VQ;
        load = opc == 3;
        shift = 4;
    } else if opc == 0 || opc == 1 {
        kind = a::M_VB + sz;
        load = opc == 1;
    } else {
        return (false, 0, false, 0, 0, 0);
    }
    let off = if uimm {
        ((w >> 10 & 0xFFF) << shift) as i32
    } else {
        sext_bits(w >> 12 & 0x1FF, 9)
    };
    return (true, kind, load, rt, rn, off);
}

// Decode a signed-offset `stp` (`mode == 2`, `load == false`): returns `(ok, kind, rt1, rt2, rn, off)`.
const fn decode_stp_signed(w: u32) (bool, u32, u32, u32, u32, i32) {
    if (w & 0x3BC00000) != 0x29000000 {
        return (false, 0, 0, 0, 0, 0);
    }
    let opc = w >> 30;
    let v = (w & 0x04000000) != 0;
    let kind = if !v && opc == 0 {
        a::M_W
    } else if !v && opc == 2 {
        a::M_X
    } else if v && opc == 0 {
        a::M_VS
    } else if v && opc == 1 {
        a::M_VD
    } else if v && opc == 2 {
        a::M_VQ
    } else {
        return (false, 0, 0, 0, 0, 0);
    };
    let imm7 = sext_bits(w >> 15 & 0x7F, 7);
    let off = imm7 << a::msize(kind) as i32;
    return (true, kind, w & 31, w >> 10 & 31, w >> 5 & 31, off);
}

const fn pairable_kind(m: u32) bool {
    return m == a::M_W || m == a::M_X || m == a::M_VS || m == a::M_VD || m == a::M_VQ;
}

// Whether a store in the 16 instructions before `last` in `out[seg_start..=last]` writes part of the
// byte range `[lo, lo + pair_size)` off `rn`, without writing the exact same full range (`stp` / wide
// `str`). Merging two `ldr`s into `ldp` across such a narrower store triggers a ~15-cycle partial
// store-to-load forwarding stall on Apple Silicon and ARMv8 out-of-order cores.
const fn peep_store_fwd_hazard(out: []u32, seg_start: usize, last: usize, rn: u32, lo: i32, pair_size: i32) bool {
    let hi = lo + pair_size;
    let mut k = last;
    let mut budget: u32 = 16;
    while k > seg_start && budget != 0 {
        k -= 1;
        budget -= 1;
        let pw = out[k];
        let (ok, pm, pload, _, prn, poff) = decode_ldst(pw);
        if ok && !pload {
            if prn == rn {
                let psize = 1i32 << a::msize(pm) as i32;
                if poff < hi && lo < poff + psize {
                    return !(poff == lo && psize == pair_size);
                }
            }
            continue;
        }
        let (sp_ok, sm, _, _, srn, soff) = decode_stp_signed(pw);
        if sp_ok {
            if srn == rn {
                let ssize = 2 * (1i32 << a::msize(sm) as i32);
                if soff < hi && lo < soff + ssize {
                    return !(soff == lo && ssize == pair_size);
                }
            }
            continue;
        }
        // Stop on calls (`bl`/`blr`) or any instruction that modifies the base register `rn`.
        if (pw & 0xFC000000) == 0x94000000 || (pw & 0xFFFFFC1F) == 0xD63F0000 {
            return false;
        }
        if rn == 31 {
            if (pw & 0x7F80001F) == 0x1100001F || (pw & 0x7F80001F) == 0x5100001F {
                return false;
            }
        } else if (pw & 31) == rn && (is_pure_gp_alu(pw) || ok && pload || (pw & 0x3BC00000) == 0x29400000) {
            return false;
        }
    }
    return false;
}

// Whether `w` is a pure register-only GP ALU instruction writing only GP register `rd < 31` (never SP,
// never memory, never branches/traps).
const fn is_pure_gp_alu(w: u32) bool {
    if (w & 31) >= 31 {
        return false;
    }
    return (w & 0x1F800000) == 0x11000000 || (w & 0x1F800000) == 0x12000000 || (w & 0x1F800000) == 0x12800000 || (w & 0x1F800000) == 0x13000000 || (w & 0x1F000000) == 0x0A000000 || (w & 0x1F000000) == 0x0B000000;
}

// Whether `w` unconditionally overwrites all 64 bits of GP register `r` (`r < 31`) without reading `r`.
const fn overwrites_without_reading(w: u32, r: u32) bool {
    if (w & 31) != r {
        return false;
    }
    // `mov` (32/64-bit register).
    if (w & 0x7FE0FFE0) == 0x2A0003E0 {
        return (w >> 16 & 31) != r;
    }
    // `movn` / `movz` (bit 29 == 0; excludes `movk` which reads `rd`).
    if (w & 0x3F800000) == 0x12800000 {
        return true;
    }
    // `add`/`sub` imm or logical imm.
    if (w & 0x1F800000) == 0x11000000 || (w & 0x1F800000) == 0x12000000 {
        return (w >> 5 & 31) != r;
    }
    // `sbfm`/`ubfm` (excludes `bfm`, `opc == 1`, which reads `rd`).
    if (w & 0x1F800000) == 0x13000000 && (w >> 29 & 3) != 1 {
        return (w >> 5 & 31) != r;
    }
    // Logical / add-sub shifted/extended register, or `csel`/`csinc`/`csinv`/`csneg`.
    if (w & 0x1F000000) == 0x0A000000 || (w & 0x1F000000) == 0x0B000000 || (w & 0x1FE00000) == 0x1A800000 {
        return (w >> 5 & 31) != r && (w >> 16 & 31) != r;
    }
    // Non-writeback single-register GP load (excluding `prfm`).
    if ((w & 0x3B000000) == 0x39000000 || (w & 0x3B200C00) == 0x38000000) && (w & 0x04000000) == 0 && (w & 0x00C00000) != 0 && (w & 0xC0C00000) != 0xC0C00000 {
        return (w >> 5 & 31) != r;
    }
    return false;
}

const PF_TARGET: u8 = 1;
const PF_PIN: u8 = 2;
const PF_FIXUP: u8 = 4;
const PF_NORET: u8 = 32;
const PF_NO_LDP: u8 = 64;
const PF_VOL: u8 = 128;
// A compact jump table entry targeting a code word offset rather than a block index (`Gen.cjt_ent`).
const CJT_CODE: u32 = 0x80000000;
// Flag bit in `Gen.noret_rels`: the call itself never returns (may terminate control flow in `PF_NORET` / `merge_tails`),
// as opposed to a returning call inside a dead-end block (which only IPRA may ignore).
const NORET_TERM: u32 = 0x80000000;

/// The arm64 generator of one object.
// Registers that any standard AAPCS64 call may clobber: x0..x18, x30, v0..v7, v8..v15 (upper 64 bits), v16..v31.
const ABI_CLOB: u64 = XSCR_LEAF | bit(18) | 0xFFu64 << 32 | 0xFFu64 << 40 | 0xFFFFu64 << 48 | bit(a::IP0 as u8) | bit(
    a::IP1 as u8,
) | bit(a::LR as u8);

// Registers that a `preserve_most` callee itself may clobber (it saves and restores x2..x15; vector regs follow AAPCS64).
const PM_CALLEE_CLOB: u64 = bit(0) | bit(1) | bit(a::IP0 as u8) | bit(a::IP1 as u8) | bit(18) | bit(a::LR as u8) | 0xFFFFFFFFu64 << 32;

// Whether package symbol `s` is a defined `preserve_most` function (here or in a replayed unit).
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
    return y.unit != NONE && place::preserve_most(p, s, 0);
}

// Whether symbol name `nm` is a known non-returning runtime/libc termination entry.
const fn is_noret_name(nm: str) bool {
    return nm == "abort" || nm == "__stack_chk_fail" || nm == "__sc_panic" || nm == "__sc_panic_str" || nm == "__sc_panic_str2" || nm == "__sc_assert_fail";
}

// Exact post-emission mask of GP (`0..30`) and FP/SIMD (`32..63`) registers written by ARM64 `code`
// words (returns `~0u64` on any unrecognized opcode; indirect `blr` adds `ABI_CLOB`).
const fn a64_written_regs(code: []u32, rels: []CRel) u64 {
    let mut m: u64 = 0;
    for k in 0..code.len() {
        let w = code[k];
        if w == 0 {
            // `udf #0` (trap).
            continue;
        }
        // Branches, calls, and system instructions.
        if (w & 0x1C000000) == 0x14000000 {
            if (w & 0xFC000000) == 0x14000000 || (w & 0xFF000010) == 0x54000000 || (w & 0x7E000000) == 0x34000000 || (w & 0x7E000000) == 0x36000000 || w == 0xD65F03C0 || (w & 0xFFFFFC1F) == 0xD61F0000 || (w & 0xFFFFF000) == 0xD5032000 || (w & 0xFFFFF01F) == 0xD503301F || (w & 0xFFF00000) == 0xD5100000 || (w & 0xFFE0001F) == 0xD4200000 || (w & 0xFFE0001F) == 0xD4000001 {
                continue;
            }
            if (w & 0xFC000000) == 0x94000000 {
                m |= bit(a::LR as u8);
                continue;
            }
            if (w & 0xFFFFFC1F) == 0xD63F0000 {
                let mut tls = false;
                if w == 0xD63F0200 {
                    for rq in 0..rels.len() {
                        let r = rels[rq];
                        if r.kind == a::R_TLSDESC_CALL && r.at == k as u32 || r.kind == a::R_TLV_PAGEOFF12 && r.at + 2 == k as u32 {
                            tls = true;
                            break;
                        }
                    }
                }
                if tls {
                    m |= bit(0) | bit(a::IP0 as u8) | bit(a::IP1 as u8) | bit(a::LR as u8);
                } else {
                    m |= ABI_CLOB;
                }
                continue;
            }
            if (w & 0xFFF00000) == 0xD5300000 {
                let rd = w & 31;
                if rd < 31 {
                    m |= bit(rd as u8);
                }
                continue;
            }
            return ~0u64;
        }
        // Loads, stores, and atomics.
        if (w & 0x0A000000) == 0x08000000 {
            let fp = (w & 0x04000000) != 0;
            // `ldp` / `stp` (signed offset, pre/post-index, non-temporal).
            if (w & 0x38000000) == 0x28000000 {
                if (w & 0x01800000) != 0x01000000 && (w & 0x01800000) != 0 {
                    let rn = w >> 5 & 31;
                    if rn < 31 {
                        m |= bit(rn as u8);
                    }
                }
                if (w & 0x00400000) != 0 {
                    let rt = w & 31;
                    let rt2 = w >> 10 & 31;
                    if fp {
                        m |= bit(V0 + rt as u8) | bit(V0 + rt2 as u8);
                    } else {
                        if rt < 31 {
                            m |= bit(rt as u8);
                        }
                        if rt2 < 31 {
                            m |= bit(rt2 as u8);
                        }
                    }
                }
                continue;
            }
            // Single-register loads and stores (`uimm`, `unscaled`, `reg`, `pre`/`post`).
            if (w & 0x3B000000) == 0x39000000 || (w & 0x3B200C00) == 0x38000000 || (w & 0x3B200C00) == 0x38200800 || (w & 0x3B200400) == 0x38000400 {
                if (w & 0x3B200400) == 0x38000400 {
                    let rn = w >> 5 & 31;
                    if rn < 31 {
                        m |= bit(rn as u8);
                    }
                }
                if fp {
                    if (w & 0x00400000) != 0 {
                        m |= bit(V0 + (w & 31) as u8);
                    }
                } else if (w >> 22 & 3) != 0 {
                    let rd = w & 31;
                    if rd < 31 {
                        m |= bit(rd as u8);
                    }
                }
                continue;
            }
            // PC-relative literal load (`ldr`).
            if (w & 0x3B000000) == 0x18000000 {
                let rd = w & 31;
                if fp {
                    m |= bit(V0 + rd as u8);
                } else if rd < 31 {
                    m |= bit(rd as u8);
                }
                continue;
            }
            // Advanced SIMD structure loads and stores (`ld1`..`ld4`, `st1`..`st4`, `ld1r`..`ld4r`).
            if (w & 0xBE000000) == 0x0C000000 {
                if (w & 0x00800000) != 0 {
                    let rn = w >> 5 & 31;
                    if rn < 31 {
                        m |= bit(rn as u8);
                    }
                }
                if (w & 0x00400000) != 0 {
                    let rt = w & 31;
                    let nregs: u32 = if (w & 0x01000000) == 0 {
                        let op = w >> 12 & 15;
                        if op == 7 {
                            1
                        } else if op == 8 || op == 10 {
                            2
                        } else if op == 4 || op == 6 {
                            3
                        } else {
                            4
                        }
                    } else {
                        4
                    };
                    for q in 0..nregs {
                        m |= bit(V0 + (rt + q & 31) as u8);
                    }
                }
                continue;
            }
            // Exclusives (`ldxr`/`stxr`/`ldar`/`stlr`/`cas`), LSE atomics, `ldapr`.
            if (w & 0x3F000000) == 0x08000000 || (w & 0x3B200C00) == 0x38200000 || (w & 0x3FFFFC00) == 0x38BFC000 {
                let rt = w & 31;
                let rs = w >> 16 & 31;
                if rt < 31 {
                    m |= bit(rt as u8);
                }
                if rs < 31 {
                    m |= bit(rs as u8);
                }
                continue;
            }
            return ~0u64;
        }
        // Data Processing -- Immediate.
        if (w & 0x1C000000) == 0x10000000 {
            let rd = w & 31;
            if rd < 31 {
                m |= bit(rd as u8);
            }
            continue;
        }
        // Data Processing -- Register.
        if (w & 0x0E000000) == 0x0A000000 {
            if (w & 0x1FE00410) == 0x1A400000 {
                continue;
            }
            let rd = w & 31;
            if rd < 31 {
                m |= bit(rd as u8);
            }
            continue;
        }
        // Data Processing -- Scalar FP and Advanced SIMD.
        if (w & 0x0E000000) == 0x0E000000 {
            if (w & 0x5F20FC00) == 0x1E202000 || (w & 0x5F200C00) == 0x1E200400 {
                continue;
            }
            let rd = w & 31;
            let fp_op = w >> 16 & 7;
            let to_gp = (w & 0x7F20FC00) == 0x1E200000 && (fp_op <= 1 || fp_op == 4 || fp_op == 5 || fp_op == 6) || (w & 0xBFE0EC00) == 0x0E002C00;
            if to_gp {
                if rd < 31 {
                    m |= bit(rd as u8);
                }
            } else {
                m |= bit(V0 + rd as u8);
            }
            continue;
        }
        return ~0u64;
    }
    return m;
}

pub(package) struct Gen {
    pub(package) cr: place::Core,
    apple: bool,
    // An ELF object: a shared object's global symbols through the GOT, thread-locals through TLS
    // descriptors, the frames' unwind rules for `.eh_frame`.
    elf: bool,
    code: Vector<u32>,
    vcs_tmp: u64, // the callee-saved v registers `alloc` gave a loop's values: a call writes their upper halves
    rparts: u64, // the registers of the result parts when stores move values into them (`rstore`), which `alloc` takes last
    paired: u32, // the last access the one before it took into an `ldp` or `stp` (NONE: none)
    landed: u32, // the code position the last branch `here` patched jumps to (NONE: none)
    last_goto: u32, // code length right after `goto` emitted an unconditional `b(0)` (NONE: none)
    // The condition value whose flags the block's last test set (a bool's `tst`, `select_op` and
    // `cond_test`; a folded comparison, `folded_cmp`), NONE; the code index and word of the test's last
    // instruction, and the condition on its flags.
    btest_at: u32,
    btest_w: u32,
    btest_cmp: bool, // true only when `btest_w` is an un-mirrored `cmp`/`cmn` of `(prev.a, prev.b)`
    cmp_direct: bool, // set by `compare` when it emitted such a `cmp`/`cmn`
    stepped: Vector<u32>, // accesses paired early and pointer steps taken as post-index updates
    ec_save: (u32, u32, u32), // saved `(zat, arr_at, landed)` across `entry_code`
    // The values a call reads from another place until its instruction (`late_away`), where each was, the
    // scratch registers that hold them, and the registers they left: these still own them.
    lwas: Vector<u32>,
    lva: Vector<Va>,
    llock: u64,
    lreg: u64,
    csoff: i64, // the stack offset of their run of bytes
    cssize: u32, // its size
    hform: Vector<bool>, // per instruction, whether it computes in binary16 (`half_forms`)
    scr: u64, // the x registers that may be scratch homes (`plan_homes`): XSCR_LEAF, XSCR_RARE or XSCR
    arr: u64, // during `entry`: the x registers of the parameters it has not placed yet (`free_wide`)
    regc: Vector<bool>, // per instruction, whether a loop's product or division reads it (`plan_homes`)
    // As `cpre` and `cpos` for the instructions that may write an argument register: a call (a sibling or
    // an intrinsic one too), a return, a panic, a system operation, a variadic access, a thread-local getter.
    hpre: Vector<u32>,
    hpos: Vector<u32>,
    // Frame.
    // Without a frame pointer, nothing reaches the caller's frame through x29: the body keeps no frame
    // record when its code calls nothing (`finish`).
    frameless: bool,
    // Whether an `O_RETADDR` fell back to reading `[x29, #8]` instead of entry `x30`.
    used_fp_retaddr: bool,
    // Earliest code index modified by cold/tick outlining in this body (NONE when none).
    outlined_lo: u32,
    // The parameter each of x0..x8 arrived with when the entry moved it into its home (`entry_reg`), NONE
    // for none, valid while the code ends at `arr_at` (no instruction ran since) in block `arr_blk`. At
    // the start of a block one edge enters with moves that wait for the frame (`entry_code`), the value
    // each of those moves took out of such a register (`left`: block, register, value index): the
    // register still holds it.
    dit: i64, // the slot of PSTATE.DIT's value at the entry of a constant-time body (`dit_on`), -1 when none
    // The register save area of a variadic body under the standard convention (x0..x7 at its start,
    // then q0..q7), NONE when none.
    va_save: u32,
    // Labels.
    /// The parameters of the late edges' targets with their homes as each target starts: value index, home
    /// (`lv::Live::late`); their stubs move into those homes after the ranges ended.
    // Per block, 1 + a register its one entry, a `cbz`, leaves 0 (+ 256 for all 64 bits), else 0; the
    // current block's (NOREG: none), 0 until its first word (`zat`): a constant 0 there needs no move.
    zin: Vector<u32>,
    zreg: u8,
    zwide: bool,
    zat: u32,
    // Recent narrow `sub wD, wClean, #skv` in the current block: `skv << 32 | inst_idx` (0 = empty).
    sub_rng: [u64; 4],
    sub_rng_k: u8,
    // The lane mask whose SVE predicate p0 holds at element size `psz` (`masked_pred`; VNONE: none), set at
    // word `pat` of the current block: a later access of its block takes it while no call came between.
    pv: Value,
    psz: u32,
    pat: u32,
    // The comparison p0 holds (`pred_mask`: its code and operands; C_COUNT: lane mask `pa`'s nonzero lanes).
    pc: u16,
    pa: Value,
    pb: Value,
    // Straight-line and single-predecessor fallthrough GP register tracker (`track_emit`).
    // Valid only while `code.len() == track_len` and `!cr.stubbing` and `landed != track_len`.
    tr: RegTrack,
    track_len: u32,
    track_pos: u32,
    // Volatile load/store code word ranges (`start << 32 | end`) pinned against post-ISel peephole.
    vol_ranges: Vector<u64>,
    no_ldp: Vector<u32>,
    // Compact 1-byte rodata offset jump tables (`jump_table` -> `finish_in`):
    // `cjt_hdr`: `(adr_w << 32 | ro_off)`, `cjt_meta`: `(ent_start << 32 | span)`,
    // `cjt_ent`: block index or `CJT_CODE | stub_w`.
    cjt_hdr: Vector<u64>,
    cjt_meta: Vector<u64>,
    cjt_ent: Vector<u32>,
    // A compact 1-byte jump table overflowed 255 words: retry once with inline `b` tables.
    wide_jt: bool,
    // Indices into `cr.rels` of non-returning `BL` relocations (panics, dead-end calls) ignored by IPRA.
    noret_rels: Vector<u32>,
    // Returning `const_call` relocations: `(rel_idx << 32 | callee_pkg_sym)` and arg-register clobber mask.
    const_rels: Vector<u64>,
    const_argm: Vector<u64>,
    // Per-call exact 64-bit GP+FP read/clobber metadata for `mir_opt`.
    call_at: Vector<u32>,
    call_rd: Vector<u64>,
    call_clob: Vector<u64>,
    out_size: u32,
    // Reused scratch buffers for the post-ISel per-block peephole pass (`peephole`).
    p_flags: Vector<u8>,
    p_remap: Vector<u32>,
    p_out: Vector<u32>,
    p_pin: Vector<u8>,
    p_src: Vector<u32>,
    p_ibr: Vector<(u32, i64)>,
    p_iadr: Vector<(u32, i64, i32)>,
    // Reused per-function scratch for cold-tick sinking and back-edge alignment passes.
    tk_b0: Vector<bool>,
    tk_b1: Vector<bool>,
    tk_b2: Vector<bool>,
    tk_b3: Vector<bool>,
    tk_b4: Vector<bool>,
    tk_b5: Vector<bool>,
    tk_b6: Vector<bool>,
    tk_b7: Vector<bool>,
    tk_b8: Vector<bool>,
    tk_b9: Vector<bool>,
    tk_u0: Vector<u32>,
    tk_u1: Vector<u32>,
    tk_u2: Vector<u32>,
    tk_u3: Vector<u32>,
    tk_u4: Vector<u32>,
    tk_u5: Vector<u32>,
    tk_u6: Vector<u32>,
    tk_u7: Vector<u32>,
    tk_u8: Vector<u32>,
    tk_u8_0: Vector<u8>,
    tk_u64_0: Vector<u64>,
    tk_u64_1: Vector<u64>,
    tk_mt_buckets: Map<u64, u32>,
    tk_rl_cands: Vector<(u32, u32, u32, bool, bool)>,
    // Reused per-function scratch for `finish` (zero per-function heap allocations).
    fin_pro: Vector<u32>,
    fin_xs: Vector<u32>,
    fin_vs: Vector<u32>,
    fin_pro_w: Vector<u32>,
    fin_epi_w: Vector<u32>,
    fin_pro_c: Vector<u32>,
    fin_epi: Vector<u32>,
    fin_stubs: Vector<u32>,
    fin_thru: Map<u32, u32>,
    fin_enter: Map<u32, u32>,
    fin_leave: Map<u32, u32>,
    fin_tsk: Vector<u8>,
    fin_tsos: Vector<u32>,
    fin_tsat: Vector<u32>,
    // Release-only flat-array MIR scratch and per-object cross-function machine outliner.
    mir_buf: mir::MirBuf,
    outliner: mir::Outliner,
    // Per-object shared NEON fast-path leaf stubs (`sym + 1`, 0 = unset): mset0, mset, mcpy, mmov.
    mem_stubs: [u32; 4],
    // A conditional branch to a block is an inverted one over a `B`: the function is past the 1 MiB a
    // conditional branch reaches (`func`).
    far: bool,
    // Shrink-wrapping: the frame is set up on the edges into the blocks laid out last and taken down on
    // the edges out (`shrinkable`); the warm code, which calls nothing, keeps no value in memory and no
    // callee-saved register, has none. Whether the body is compiled so, whether it touched the frame in a
    // warm block (`frame_use`: the body is compiled again without), and whether that try failed.
    laid: bool, // `shrinkable` made the body's layout, with no block put last
    // The moves of the edges into the framed code that need the frame (`entry_code`), each with its jump
    // to the edge's target: their words (`ecode`), each edge's first word (`eat`), their branches and
    // relocations at positions in `ecode` (`efix`, `erels`), and whether one is being made (`framing`).
    // They go before the first framed block, where the framed code starts (`fat`, NONE until then).
    ecode: Vector<u32>,
    // Stack parameters read through sp, the body tried as one that keeps no frame (`sp_args`; else, or once
    // that try fails, `no_sp_args`, through x29).
    sp_args: bool,
    no_sp_args: bool,
    // The sibling calls (`sibling`): the word of each one's branch << 32 | its callee's object symbol
    // (NONE: the callee in x16); whether the body may make them; the return they replace.
    // `call`'s scratch, per argument: an intrinsic's constants (`cimm`, `cknown`), a renamed argument
    // register (`cren`), a reference that moves with the scalars (`crefmv`), the moved and clean values.
    crefmv: Vector<bool>,
    clate: Vector<u32>,
    ckeep: Vector<u32>,
    // Per symbol of the body at hand, its intrinsic's instructions (`intrin::of_symbols`); per signature
    // a call of it takes, its layout (`call_layout`: `lays[lay_at[s]]` for signature `s`, NONE before its
    // first call; the first `nlay`).
    // The function compiling is the copy of run-time level `copy_k` (`Package.copy_flags`; 0 for none), or
    // the body under the stub (`stub`) that picks a copy of `stub_levels`.
    stub: bool,
    cold_fn: bool,
    stub_levels: Vector<u32>,
    // Whether the current body uses the internal preserve-most convention (`place::preserve_most`).
    pm: bool,
    // Whether the current body returns 17..32-byte non-HFA aggregates in x0..x3 (`place::sc_wide_ret`).
    sc_wide_self: bool,
    // Under `shrink`, whether warm code accessed local stack slots via sp (CSR-only shrink-wrap: entry
    // allocates the stack frame, while callee-saved registers and x29/x30 stay deferred to `after`).
    warm_sp: bool,
    // Whether `cr.lv.after` was pre-expanded by `reshrunk`, and how many homeless expansions ran.
    shrink_preset: bool,
    shrink_tries: u8,
    // Bottom-up IPRA clobber table (null when inactive), per-piece visibility, and computed mask.
    ipra_clob: *const u64,
    ipra_len: usize,
    ipra_owner: *const u32,
    ipra_scc: *const u32,
    ipra_nmods: usize,
    ipra_piece: u32,
    ipra_my_scc: u32,
    self_sym: u32,
    last_ipra: u64,
}

// Whether `Gen::own_need` counts the registers of vector instruction `t` (its result or an operand is a
// vector in a v register) by its operands: the kinds with at least 5000 measured cases, none over the
// count, on the compiler, the test suite, the benchmarks, the vector kernels and a generated program per
// lane type that uses every `std::simd` operation at every lane count (28 million instructions). The
// lane-wise arithmetic, the bit operations, the left shift, loads, stores, calls, bit casts, wide
// constants, splats, comparisons, selects, interleaves and lane reads and writes; of the vector
// operations a minimum, a maximum, a sum of the lanes and the shifts by a scalar.
const fn counted_vec(t: Inst) bool {
    let op = t.op;
    if op == O_VOP {
        let c = (t.aux & VOP_CODE) as u32;
        if c == core::OP_SHL_SCALAR || c == core::OP_SHR_SCALAR {
            return true;
        }
        if c < core::OP_SIMD || c >= core::OP_CMP_LANES {
            return false;
        }
        let k = (c - core::OP_SIMD) as u8;
        return k == core::SIMD_MIN || k == core::SIMD_MAX || k == core::SIMD_REDUCE_ADD;
    }
    return op == O_WCONST || op >= O_ADD && op <= O_MUL || op >= O_AND && op <= O_SHL || op >= O_FADD && op <= O_FMUL || op == O_BITCAST || op == O_LOAD || op == O_STORE || op == O_CALL || op >= O_SPLAT && op <= O_VUNZIP || op >= O_VZIPLO && op <= O_VINSERT;
}

extend Gen {
    pub(package) fn new(pkg: &Package, o: &mut ob::Obj, apple: bool, elf: bool) Gen {
        return Gen {
            cr: place::Core::new(pkg, o, 64),
            apple: apple,
            elf: elf,
            paired: NONE,
            landed: NONE,
            last_goto: NONE,
            ec_save: (0, NONE, NONE),
            scr: XSCR,
            dit: -1,
            va_save: NONE,
            zreg: NOREG,
            pv: VNONE,
            pc: C_COUNT,
            pa: VNONE,
            pb: VNONE,
            ipra_piece: NONE,
            self_sym: NONE,
            last_ipra: ~0u64,
            track_pos: NONE,
            outlined_lo: NONE,
        };
    }

    /// Rebind this pooled generator to a new package and object while keeping allocated buffers.
    pub(package) fn rebind(self: &mut Self, pkg: &Package, o: &mut ob::Obj, apple: bool, elf: bool) {
        self.cr.rebind(pkg, o);
        self.apple = apple;
        self.elf = elf;
        self.vcs_tmp = 0;
        self.rparts = 0;
        self.paired = NONE;
        self.landed = NONE;
        self.last_goto = NONE;
        self.btest_at = 0;
        self.btest_w = 0;
        self.btest_cmp = false;
        self.cmp_direct = false;
        self.ec_save = (0, NONE, NONE);
        self.llock = 0;
        self.lreg = 0;
        self.csoff = 0;
        self.cssize = 0;
        self.scr = XSCR;
        self.arr = 0;
        self.frameless = false;
        self.used_fp_retaddr = false;
        self.outlined_lo = NONE;
        self.dit = -1;
        self.va_save = NONE;
        self.zreg = NOREG;
        self.zwide = false;
        self.zat = 0;
        self.pv = VNONE;
        self.psz = 0;
        self.pat = 0;
        self.pc = C_COUNT;
        self.pa = VNONE;
        self.pb = VNONE;
        self.track_len = 0;
        self.track_pos = NONE;
        self.outliner.clear();
        self.mem_stubs = [0; 4];
        self.far = false;
        self.laid = false;
        self.sp_args = false;
        self.no_sp_args = false;
        self.stub = false;
        self.cold_fn = false;
        self.stub_levels.truncate(0);
        self.pm = false;
        self.sc_wide_self = false;
        self.warm_sp = false;
        self.shrink_preset = false;
        self.shrink_tries = 0;
        self.ipra_clob = null;
        self.ipra_len = 0;
        self.ipra_owner = null;
        self.ipra_scc = null;
        self.ipra_nmods = 0;
        self.ipra_piece = NONE;
        self.ipra_my_scc = 0;
        self.self_sym = NONE;
        self.last_ipra = ~0u64;
    }

    pub(package) fn unbind(self: &mut Self) {
        self.cr.unbind();
        self.ipra_clob = null;
        self.ipra_len = 0;
        self.ipra_owner = null;
        self.ipra_scc = null;
        self.ipra_nmods = 0;
    }

    /// The table of object symbols, cleared for the next object's generator.
    pub(package) fn take_osyms(self: &mut Self) place::Osyms {
        let mut t = replace(&mut self.cr.osym, place::Osyms::new());
        t.clear();
        return t;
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

    // Registers written by the call site itself (arguments, sret `x8`, result, `ip0`/`ip1`/`lr`).
    const fn call_arg_ret_mask(self: &Self) u64 {
        let mut m: u64 = bit(a::IP0 as u8) | bit(a::IP1 as u8) | bit(a::LR as u8);
        if self.cr.lay.ret.kind == ab::L_SRET {
            m |= bit(8);
        } else if self.cr.lay.ret.kind == ab::L_REG {
            for q in 0..self.cr.lay.ret.n as u32 {
                let pa = self.cr.lay.parts[(self.cr.lay.ret.p0 + q) as usize];
                m |= bit(ast::pick(pa.v, V0 + pa.reg, pa.reg));
            }
        }
        for k in 0..self.cr.lay.locs.len() {
            let loc = self.cr.lay.locs[k];
            if loc.kind == ab::L_REG || loc.kind == ab::L_REF_REG {
                for q in 0..loc.n as u32 {
                    let pa = self.cr.lay.parts[(loc.p0 + q) as usize];
                    m |= bit(ast::pick(pa.v, V0 + pa.reg, pa.reg));
                }
            }
        }
        return m;
    }

    // Whether `O_MEMSET` instruction `i` lowers to the GP-preserving `__sc_out.mset0` fast stub.
    const fn is_mset0_stub(self: &Self, i: u32, t: Inst) bool {
        if t.op != O_MEMSET || self.cr.rare(i) {
            return false;
        }
        let mut n: u64 = 0;
        if self.cr.const_of(t.c, &mut n) {
            return false;
        }
        let mut kv: u64 = 0;
        return self.cr.const_of(t.b, &mut kv) && (kv & 0xFF) == 0 && !self.cr.mem_tail_shape(i, t);
    }

    const fn mset0_clob(self: &Self) u64 {
        return bit(0) | bit(2) | bit(16) | bit(17) | bit(30) | 0xFFFF00FFu64 << 32;
    }

    fn inst_clob(self: &mut Self, i: u32, t: Inst) u64 {
        if self.is_mset0_stub(i, t) {
            return self.mset0_clob();
        }
        return self.call_clob(t);
    }

    // Clobber mask for direct call instruction `t` combining `preserve_most` and bottom-up IPRA.
    fn call_clob(self: &mut Self, t: Inst) u64 {
        if t.op != O_CALL {
            return ~0u64;
        }
        if self.cr.intrinsic(t.a).len() != 0 {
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
            m &= ig | self.call_arg_ret_mask();
        }
        return m;
    }

    // Compute exact transitive clobber mask of the finished body `s` from its emitted code and call relocs.
    const fn compute_ipra(self: &Self, s: u32, ind_tail: bool) u64 {
        if self.ipra_clob == null {
            return ~0u64;
        }
        let b = self.cr.b();
        if self.stub || self.cr.copy_k != 0 || b.naked || (self.cr.opf & (lv::OP_ASM | lv::OP_VASTART)) != 0 {
            return ~0u64;
        }
        let p = self.cr.p();
        if !p.syms[s as usize].pkg_internal {
            return ~0u64;
        }
        let o = self.cr.obj();
        let mut cm: u64 = 0;
        if ind_tail {
            if !self.pm {
                return ~0u64;
            }
            cm |= ABI_CLOB;
        }
        for k in 0..self.cr.rels.len() {
            let r = self.cr.rels[k];
            if r.kind != a::R_BRANCH26 {
                continue;
            }
            let mut noret = false;
            for j in 0..self.noret_rels.len() {
                if (self.noret_rels[j] & ~NORET_TERM) == k as u32 {
                    noret = true;
                    break;
                }
            }
            if noret {
                continue;
            }
            let nm = o.name_of(r.sym);
            if nm == place::TK_PRE_GP_SYM || nm == place::TK_BOTH_GP_SYM {
                cm |= 0xFFFFFFFFu64 << 32;
                continue;
            }
            if nm.starts_with("__sc_tk.") || nm.starts_with("__sc_pk.") {
                continue;
            }
            if nm == "__sc_out.mset0" || nm == "___sc_out.mset0" {
                cm |= self.mset0_clob();
                continue;
            }
            if nm.starts_with("__sc_out.seq.") || nm.starts_with("__sc_out.tk.") {
                let pfx: usize = ast::pick(nm.starts_with("__sc_out.tk."), 12usize, 13usize);
                let mut sid: u32 = 0;
                let mut ok_id = nm.len() > pfx;
                for ci in pfx..nm.len() {
                    let ch = nm[ci];
                    if ch < b'0' || ch > b'9' {
                        ok_id = false;
                        break;
                    }
                    sid = sid * 10 + (ch - b'0') as u32;
                }
                if ok_id {
                    cm |= self.outliner.clob_of(sid);
                    continue;
                }
                return ~0u64;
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
                cm |= ABI_CLOB;
            } else {
                return ~0u64;
            }
        }
        let bw = a64_written_regs(self.code[0..self.code.len()], self.cr.rels[0..self.cr.rels.len()]);
        if bw == ~0u64 {
            return ~0u64;
        }
        cm |= bw;
        let saved = self.cr.csr & XFIX | ast::pick(self.pm, XSCR_RARE, 0u64);
        return cm & ~saved | bit(a::IP0 as u8) | bit(a::IP1 as u8) | bit(a::LR as u8);
    }

    fn emit(self: &mut Self, w: u32) {
        if self.code.len() as u32 != self.track_len || self.cr.pos != self.track_pos || self.cr.stubbing || self.landed == self.code.len() as u32 {
            self.tr.reset();
        } else {
            let rd = w & 31;
            if rd < 31 {
                let zb = self.tr.zbits[rd as usize];
                let rn = w >> 5 & 31;
                if rd == rn && ((w & 0xFFFFFC00) == 0x53001C00 && zb != 0 && zb <= 8 || (w & 0xFFFFFC00) == 0x53003C00 && zb != 0 && zb <= 16) {
                    return;
                }
                let rm = w >> 16 & 31;
                if rd == rm && ((w & 0xFFE0FFE0) == 0xAA0003E0 || (w & 0xFFE0FFE0) == 0x2A0003E0 && zb != 0 && zb <= 32) {
                    return;
                }
            }
        }
        self.code.push(w);
        self.track_emit(w);
        self.track_len = self.code.len() as u32;
        self.track_pos = self.cr.pos;
    }

    const fn reset_track(self: &mut Self) {
        self.tr.reset();
        self.track_len = self.code.len() as u32;
        self.track_pos = self.cr.pos;
    }

    const fn track_ok(self: &Self) bool {
        let n = self.code.len() as u32;
        return !self.cr.stubbing && n == self.track_len && self.cr.pos == self.track_pos && self.landed != n;
    }

    const fn track_emit(self: &mut Self, w: u32) {
        if self.cr.stubbing {
            self.tr.reset();
            return;
        }
        self.tr.step(w);
    }

    // ---- Values ----

    // Whether `t` adds the two lanes of a vector it reads in its register (`lv::FOLD_LANE_PAIR`).
    const fn lane_pair(self: &Self, t: Inst) bool {
        return lv::lane_pair(self.cr.b(), t) && self.cr.lv.pfold[t.a as usize];
    }

    // ---- Registers ----

    // In a warm block of a loop, a callee-saved vector register outside `taken` that no value holds, which the
    // prologue then saves once (its upper half is a call's to write: `vcs_tmp`); NOREG when none is free.
    const fn loop_csv(self: &mut Self, taken: u64) u8 {
        let blk = self.cr.lv.order[self.cr.pos as usize] as usize;
        let csv = vfix() & ~(taken | self.cr.lock | self.cr.tmps | self.cr.fixed_busy | self.cr.held);
        if csv == 0 || self.cr.lv.inner[blk] == NONE || self.cr.lv.rare[blk] {
            return NOREG;
        }
        let r = csv.trailing_zeros() as u8;
        self.cr.csr |= bit(r);
        self.vcs_tmp |= bit(r);
        self.frame_use(a::FP);
        return r;
    }

    // Whether `loop_csv` has a register outside `taken`.
    const fn loop_csv_free(self: &Self, taken: u64) bool {
        let blk = self.cr.lv.order[self.cr.pos as usize] as usize;
        let csv = vfix() & ~(taken | self.cr.lock | self.cr.tmps | self.cr.fixed_busy | self.cr.held);
        return csv != 0 && self.cr.lv.inner[blk] != NONE && !self.cr.lv.rare[blk];
    }

    // The register the instruction after instruction `v` in its block takes `v` in, when that is `v`'s
    // only use: a call's scalar register argument, or the result; or the result part a store before the
    // return moves it into (`ret_part`); so `v` is there for it. NOREG when not, or when a value or the
    // current instruction holds that register (but one in `free`).
    const fn x18_bit(self: &Self) u64 {
        return ast::pick(self.elf, bit(18), 0u64);
    }

    const fn xalloc(self: &Self) u64 {
        return XALLOC | self.x18_bit();
    }

    const fn xscr_base(self: &Self) u64 {
        return XSCR | self.x18_bit();
    }

    const fn xscr_leaf(self: &Self) u64 {
        return XSCR_LEAF | self.x18_bit();
    }

    const fn xscr_rare(self: &Self) u64 {
        return XSCR_RARE | self.x18_bit();
    }

    fn next_reg(self: &mut Self, v: Value, free: u64) u8 {
        if (v & (VPARAM | VFLAG)) != 0 {
            return NOREG;
        }
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[v as usize] as usize];
        let flag = b.insts[v as usize].op == O_ICMP || b.insts[v as usize].op == O_FCMP || self.cr.lv.conj[v as usize] != 0;
        let st = store_returned(b, bk, v);
        return gc::next_reg_core(self, v, free, self.xalloc() | valloc(), flag, st, false, false, NONE);
    }

    // `def_step` of instruction `i` into the register the next instruction takes it in (`next_reg`) when a
    // value that dies at `i`, or a constant `i` reads (`remat`), holds that register: `i`'s one machine
    // instruction reads it before it writes. NOREG when not.
    fn take_dying(self: &mut Self, i: u32) u8 {
        let mut free: u64 = 0;
        let xav = self.xalloc() | valloc();
        for k in 0..self.cr.dying.len() {
            let x = self.cr.dying[k];
            let va = self.cr.va[x as usize];
            // A plan's register is free of the plan's values until the next one is made.
            if va.reg != NOREG && (xav & bit(va.reg)) != 0 && self.cr.owner[va.reg as usize] == x {
                free |= bit(va.reg);
            }
        }
        for k in 0..self.cr.remat.len() {
            let r = self.cr.remat[k] as u8;
            if (self.cr.tmps & bit(r)) != 0 && (xav & bit(r)) != 0 {
                free |= bit(r);
            }
        }
        if free == 0 || self.cr.va[i as usize].home != H_NONE || self.cr.homed(i) {
            return NOREG;
        }
        let r = self.next_reg(i, free);
        if r == NOREG || (free & bit(r)) == 0 {
            return NOREG;
        }
        // `next_reg` may have bound `r` to the conversion's result that takes `i`'s bits (`seg_take`): the
        // dying value left the register then, and that result keeps it.
        if (self.cr.tmps & bit(r)) != 0 {
            self.cr.tmps &= ~bit(r);
        } else if self.cr.dies(self.cr.owner[r as usize]) {
            self.cr.drop_reg(self.cr.owner[r as usize]);
        }
        self.cr.bind(i, r);
        return r;
    }

    // A register for the result of value `v` that holds operand `a`'s bits (in `ra`), for an instruction
    // that only gives them another type: `ra` itself when `a` dies here and `v` takes no fixed home, else
    // a copy of it.
    fn def_from(self: &mut Self, v: Value, a: Value, ra: u8) u8 {
        if self.takes(v, a, ra) {
            return ra;
        }
        // `a` is read: the plan's register for `v` may be `ra`.
        self.cr.stepping = true;
        let rd = self.def(v);
        self.move_reg(self.cr.vt(v), rd, ra);
        return rd;
    }

    // Whether value `v`, which takes no fixed home, takes register `ra` of its operand `a`: `ra` holds a
    // temporary, or `a`, which dies here (a value of the plan: in a register no other takes in the block).
    // Bound to it when so.
    fn takes(self: &mut Self, v: Value, a: Value, ra: u8) bool {
        let x = self.cr.vx(v);
        let xa = self.cr.vx(a);
        let t = self.cr.vt(v);
        let fixed = self.cr.va[x as usize].home == H_FIXED || self.cr.homed(x);
        if fixed || ((self.xalloc() | valloc()) & bit(ra)) == 0 || (is_v(t) || is_vec(t)) != ra >= V0 {
            return false;
        }
        let own = self.cr.owner[ra as usize];
        let temp = own == NONE && (self.cr.tmps & bit(ra)) != 0;
        // A value of the plan gives its register when no later segment or exit edge takes it in the block.
        let seg = self.cr.lv.seg_val(xa);
        let rel = seg && self.cr.lv.releases_reg(self.cr.b(), self.cr.pos, self.cr.cur, xa, ra);
        let dies = own == xa && self.cr.lv.uses[xa as usize] == 0 && self.cr.lv.end[xa as usize] == self.cr.pos && (!seg || rel);
        if !temp && !dies {
            return false;
        }
        if dies {
            self.cr.drop_reg(xa);
            if rel {
                self.cr.fixed_busy &= ~bit(ra);
            }
        }
        self.cr.tmps &= ~bit(ra);
        self.cr.bind(x, ra);
        return true;
    }

    // `def` of instruction `i`, one machine instruction that reads its operands before it writes its
    // result: the fixed register of a parameter the back edge ending `i`'s block passes `i` to
    // (`Live::back_param`), when nothing in the block reads that parameter after `i` (a loop counter's
    // step, an accumulator), so the edge's move vanishes. The parameter's old value is dead from `i` on.
    // Only for an `i` that dies in its block with no register of the plan and does not live across a call
    // (the register may be caller-saved).
    fn def_step(self: &mut Self, i: u32) u8 {
        // The operands are read: the plan's register for `i` may be the one of an operand that ends here.
        self.cr.stepping = true;
        let rd = self.take_dying(i);
        if rd != NOREG {
            return rd;
        }
        let px = self.step_param(i);
        if px == NONE {
            return self.def(i);
        }
        return self.step_into(i, px);
    }

    // The value index of the parameter `def_step` gives result `i` the register of, NONE for none.
    fn step_param(self: &mut Self, i: u32) u32 {
        let b = self.cr.b();
        let k = self.cr.lv.def_blk[i as usize];
        let bk = b.blocks[k as usize];
        let tm = b.insts[(bk.start + bk.len - 1) as usize];
        // Only a value that ends in its block, with no register of the plan.
        if self.cr.lv.end[i as usize] != self.cr.pos || self.cr.lv.pos[k as usize] != self.cr.pos || self.cr.va[i as usize].home != H_NONE || self.cr.crosses_c(
            i,
        ) || self.cr.lv.seg_val(i) {
            return NONE;
        }
        let px = self.cr.lv.back_param(b, tm, i, self.cr.pos);
        if px == NONE || self.cr.va[px as usize].home != H_FIXED || self.cr.lv.end[px as usize] < self.cr.pos || self.cr.lv.reads_after(
            b,
            k,
            i,
            VPARAM | px - b.insts.len() as u32,
        ) {
            return NONE;
        }
        return px;
    }

    // Result `i` in the register of parameter `px` (`step_param`), as a temporary from here: a value the
    // plan puts there before the edge moves it out (`vacate_temp`), to its home when it has no other copy.
    fn step_into(self: &mut Self, i: u32, px: u32) u8 {
        let r = self.cr.va[px as usize].reg;
        self.cr.bind(i, r);
        return r;
    }

    // Plan the homes (`Live::plan`) over each value's request: none in memory or rematerialized; a callee-saved
    // register for a value a call that returns runs in the range of (v8..v15 keep only their low 8 bytes: no vector
    // asks); either for one that lives past its block or a block parameter (a flag: callee-saved only); none for the
    // others, which temporaries hold (an entry parameter that dies in the entry block stays in the register it arrives
    // in). A vector of 16 bytes that lives past its block or is a block parameter, which no call that returns runs in
    // the range of and no instruction reads or writes in memory (`vec_homes`: a loop's accumulator, a value splat
    // before the loop), asks a caller-saved v register, else one of v8..v15, whose low 8 bytes, all a caller keeps,
    // the prologue saves. x19..x28 and v8..v15; six of x9..x15 and twelve of v16..v29, the others left to
    // temporaries.
    fn plan_homes(self: &mut Self) {
        let b = self.cr.b();
        let n = self.cr.lv.end.len();
        let ni = b.insts.len();
        let nv = ni + b.params.len();
        self.cr.lv.loop_consts(b, &mut self.cr.lconst);
        // A loop's product, division or multiply-add, which takes no immediate, keeps its constant in a
        // register (`regc`) instead of building it at each use; a loop-invariant `slotaddr` feeding an
        // indexed `ptradd` inside a loop keeps its base address in a register (`lconst`) instead of
        // re-adding its stack offset on every iteration.
        fill(&mut self.regc, ni, false);
        for k in 0..b.blocks.len() {
            let h = self.cr.lv.inner[k];
            if h == NONE || self.cr.lv.pos[k] == NONE {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_MUL || t.op >= O_SDIV && t.op <= O_UREM || t.op == O_MULHU || t.op == O_MULHS {
                    let msf = type_bytes(t.ty, self.cr.ptr) == 8;
                    if (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
                        let skip = t.op == O_MUL && b.insts[t.a as usize].op == O_ICONST && can_mul_const(
                            msf,
                            (b.insts[t.a as usize].b as u64 << 32 | b.insts[t.a as usize].a as u64) & mask_of(
                                type_bits(t.ty, self.cr.ptr),
                            ),
                        );
                        if !skip {
                            self.regc[t.a as usize] = true;
                        }
                    }
                    if (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE {
                        let skip = t.op == O_MUL && b.insts[t.b as usize].op == O_ICONST && can_mul_const(
                            msf,
                            (b.insts[t.b as usize].b as u64 << 32 | b.insts[t.b as usize].a as u64) & mask_of(
                                type_bits(t.ty, self.cr.ptr),
                            ),
                        );
                        if !skip {
                            self.regc[t.b as usize] = true;
                        }
                    }
                } else if (t.op == O_SHL || t.op == O_LSHR || t.op == O_ASHR) && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && b.insts[t.a as usize].op == O_ICONST && !((t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && b.insts[t.b as usize].op == O_ICONST) {
                    self.regc[t.a as usize] = true;
                } else if t.op == O_ICMP || t.op == O_ADD || t.op == O_SUB || t.op == O_ADDO || t.op == O_SUBO {
                    let is_64 = type_bytes(ast::pick(t.op == O_ICMP, b.type_of(t.a), t.ty), self.cr.ptr) == 8;
                    let ops = [t.a, t.b];
                    for q in 0..2 {
                        let v = ops[q];
                        if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && b.insts[v as usize].op == O_ICONST {
                            let kt = b.insts[v as usize];
                            let kv = (kt.b as u64 << 32 | kt.a as u64) & mask_of(type_bits(kt.ty, self.cr.ptr));
                            let neg_kv = if is_64 {
                                0u64.wrapping_sub(kv)
                            } else {
                                0u64.wrapping_sub(kv) & 0xFFFFFFFF
                            };
                            let fits_u = kv <= 4095 || (kv & 0xFFF) == 0 && kv >> 12 <= 4095;
                            let fits_n = neg_kv <= 4095 || (neg_kv & 0xFFF) == 0 && neg_kv >> 12 <= 4095;
                            if !fits_u && !fits_n {
                                self.regc[v as usize] = true;
                            }
                        }
                    }
                } else if t.op == O_PTRADD && t.b != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
                    let ba = b.insts[t.a as usize];
                    if ba.op == O_SLOTADDR {
                        let d = self.cr.lv.def_blk[t.a as usize];
                        if d != NONE && self.cr.lv.pos[d as usize] != NONE && !self.cr.lv.in_loop(h, d) && !(self.cr.shrink && !self.cr.lv.after[d as usize]) && (self.cr.slot_off[ba.a as usize] != 0 || !self.cr.lv.pfold[i as usize]) {
                            self.cr.lconst[t.a as usize] = true;
                        }
                    }
                }
            }
        }
        // An integer that one instruction builds stays rematerialized but for `regc`; one of three or more
        // instructions that several blocks read is kept in a register too, loop or not.
        for x in 0..ni {
            let t = b.insts[x];
            if t.op != O_ICONST {
                continue;
            }
            let n = self.imm_insts(t.b as u64 << 32 | t.a as u64, type_bytes(t.ty, self.cr.ptr) == 8);
            if n < 2 {
                self.cr.lconst[x] = self.cr.lconst[x] && self.regc[x];
            } else if n >= 3 && self.cr.lv.uses[x] >= 2 && self.cr.lv.def_blk[x] != NONE && self.cr.lv.pos[self.cr.lv.def_blk[x] as usize] != NONE && self.cr.lv.end[x] > self.cr.lv.pos[self.cr.lv.def_blk[x] as usize] {
                self.cr.lconst[x] = true;
            }
        }
        self.vec_homes();
        for x in 0..ni {
            if b.insts[x].op != O_WCONST {
                continue;
            }
            if !self.cr.vmem[x] && self.is_remat_wconst(x as u32) {
                self.cr.va.index_mut(x).home = H_REMAT;
            } else {
                self.cr.lconst[x] = false;
            }
        }
        // A body that calls nothing that returns (no instruction `clobbers` but one before a trap, no
        // thread-local address's getter) and runs no system operation or variadic access: its homes may
        // take x0..x8; x2..x8 when every call saves the homes around it (`rarec`), as a call's result
        // arrives in x0 and x1, where a home saved around it (`save_scratch`) would come back, or calls a
        // getter, which keeps x1..x15 (`sym_addr`). A call right before the return of its result, a sibling
        // call's shape, comes back to no code of the body (`call_tail_shape`; one that stays a call makes
        // the shrink try fail).
        let mut leaf = true;
        let mut rare = true;
        let tail = self.cr.p().tail;
        for x in 0..ni {
            let t = b.insts[x];
            let calls = self.cr.cret[x];
            let is_sib = calls && tail && self.cr.call_tail_shape(x as u32, t);
            let other = t.op == O_SYS && !sys_is_light(t.aux) || t.op == O_VASTART || t.op == O_VAARG;
            let getter = t.op == O_SYMADDR && !self.remat_inst(x as u32);
            leaf = leaf && !(calls && !is_sib) && !other && !getter;
            rare = rare && !(calls && !self.cr.rarec[x] && !is_sib) && !other;
        }
        self.scr = if leaf {
            self.xscr_leaf()
        } else if rare {
            self.xscr_rare()
        } else {
            self.xscr_base()
        };
        self.cr.want.truncate(0);
        for x in 0..n {
            let t = self.cr.xty(x as u32);
            let d = self.cr.lv.def_blk[x];
            let mut w: u8 = 0;
            let remat_v = x < ni && self.cr.va[x].home == H_REMAT;
            if in_vreg(t) && x < nv && !self.cr.vmem[x] && !(remat_v && !self.cr.lconst[x]) && d != NONE && self.cr.lv.pos[d as usize] != NONE && (self.cr.lv.end[x] > self.cr.lv.pos[d as usize] || x >= ni && d != 0) {
                // AAPCS64 preserves only the low 64 bits of v8..v15 across calls: a 16-byte vector that
                // crosses a call asks for a scratch register alone so call-free loops keep it in a register
                // (reloading once at the segment entry instead of per use).
                w = lv::WANT_SCRATCH | lv::WANT_V | ast::pick(
                    !self.cr.crosses_c(x as u32) || type_bytes(t, 8) <= 8,
                    lv::WANT_CALLEE,
                    0u8,
                ) | ast::pick(remat_v, lv::WANT_REMAT, 0u8);
            }
            if !in_mem(t) && d != NONE && self.cr.lv.pos[d as usize] != NONE && !(x < ni && self.remat_inst(x as u32) && !self.cr.lconst[x]) {
                // A caller-saved register holds a value only in the blocks where no call runs while it lives
                // (`lv::Live::calm`): a value that lives across a call asks for both classes too.
                if x >= nv && self.cr.lv.end[x] > self.cr.lv.pos[d as usize] {
                    w = lv::WANT_CALLEE;
                } else if x < nv && self.cr.crosses_c(x as u32) || self.cr.lv.end[x] > self.cr.lv.pos[d as usize] || x >= ni && x < nv && d != 0 {
                    w = lv::WANT_CALLEE | lv::WANT_SCRATCH;
                }
                if is_v(t) {
                    w |= lv::WANT_V;
                }
                if x < ni && self.remat_inst(x as u32) {
                    let op = b.insts[x].op;
                    let rop = if op == O_PTRTOINT {
                        b.insts[b.insts[x].a as usize].op
                    } else {
                        op
                    };
                    w |= ast::pick(
                        rop == O_ICONST || rop == O_FCONST || rop == O_SYMADDR,
                        lv::WANT_REMAT,
                        lv::WANT_WHOLE,
                    );
                }
            }
            // Shrink-wrapped, the warm code saves no callee-saved register (the plan gives one in the framed
            // blocks alone): a value that asks for one asks for a scratch one too.
            if self.cr.shrink && (w & lv::WANT_CALLEE) != 0 {
                w |= lv::WANT_SCRATCH;
            }
            self.cr.want.push(w);
        }
        self.cr.plan_want_edges(true, []);
        self.cr.plan_agg_params();
        self.cr.plan_entry_partners([], [], []);
        // Four+ of x0..x15 stay for temporaries (guarded per-block by `scap`); x9..x15 (7 regs, +x18 on Linux)
        // in call-bearing bodies, up to 12 (+1 on Linux) in rare-call and leaf bodies.
        let xs: u32 = ast::pick(self.scr == self.xscr_leaf() || self.scr == self.xscr_rare(), 12u32, 7u32) + self.elf as u32;
        // Scratch FP homes: v16..v29 (12 homes) in call-bearing bodies, plus v0..v7 (18 homes) in leaf bodies;
        // and eight callee-saved ones, d8..d15.
        let vs_set = ast::pick(leaf, vscr() | 0xFFu64 << 32, vscr());
        let (xc, vc, vs) = (10u32, 8u32, ast::pick(leaf, 18u32, 12u32));
        self.cr.lv.vjcap.truncate(0);
        gc::plan_block_calls(self, 4, 0, self.xalloc().count_ones() as u32, true, Gen::clobbers);
        self.cr.lv.clob_at.truncate(0);
        let mut any_ipra = false;
        for i in 0..b.insts.len() {
            if self.cr.cpre[i + 1] != self.cr.cpre[i] || self.cr.rarec[i] {
                let t = b.insts[i];
                if self.is_mset0_stub(i as u32, t) || t.op == O_CALL && self.cr.intrinsic(t.a).len() == 0 && (self.is_pm_call(
                    t,
                ) || self.ipra_get(b.syms[t.a as usize]) != ~0u64) {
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
                    let ccall = self.cr.cpre[i as usize + 1] != self.cr.cpre[i as usize];
                    let hcall = self.hpre[i as usize + 1] != self.hpre[i as usize];
                    if !ccall && !hcall {
                        continue;
                    }
                    let ti = b.insts[i as usize];
                    let cm = if ccall || self.cr.rarec[i as usize] {
                        self.inst_clob(i, ti)
                    } else if ti.op == O_SYMADDR {
                        bit(0) | bit(a::IP0 as u8) | bit(a::IP1 as u8) | bit(a::LR as u8)
                    } else {
                        ~0u64
                    };
                    self.cr.lv.clob_inst.push(i | ast::pick(ccall, 0u32, 0x80000000u32));
                    self.cr.lv.clob_mask.push(cm);
                }
            }
            let clen = self.cr.lv.clob_inst.len() as u32;
            self.cr.lv.clob_at.push(clen);
        }
        // Calls (preserve-most or IPRA) that clobber no XSCR_RARE/vscr/vfix register save nothing in
        // `save_scratch`: exclude them from `rcall` so `rare_cost` does not force callee-saved prologue saves.
        if self.cr.lv.rcall.len() != 0 {
            let mut w: usize = 0;
            let nq = self.cr.lv.order.len();
            let rc_mask = self.xscr_leaf() | vscr() | 0xFFu64 << 32 | vfix();
            for p in 0..nq {
                let a = self.cr.lv.rat[p] as usize;
                let e = self.cr.lv.rat[p + 1] as usize;
                self.cr.lv.rat[p] = w as u32;
                for j in a..e {
                    let ci = self.cr.lv.rcall[j];
                    let t = b.insts[ci as usize];
                    let clob = self.inst_clob(ci, t);
                    if clob == ~0u64 || (clob & rc_mask) != 0 {
                        self.cr.lv.rcall[w] = ci;
                        w += 1;
                    }
                }
            }
            self.cr.lv.rat[nq] = w as u32;
            self.cr.lv.rcall.truncate(w);
        }
        gc::plan_cover(self, true);
        let arg_gp: [u8; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
        let arg_fp: [u8; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
        self.cr.plan_rhint(V0, arg_gp[0..8], arg_fp[0..8], false);
        gc::plan_call_hints(self);
        let quiet = gc::plan_homes_params(self, Gen::clobbers, true, 8);
        let sets = lv::Sets {
            xc: XFIX,
            xs: self.scr,
            xw: ast::pick(self.scr == self.xscr_base(), self.xscr_rare() & ~self.xscr_base(), 0u64),
            vc: vfix(),
            vs: vs_set,
            xa: (0xFFu64 | 0xFFu64 << 32) & ~self.scr & ~vs_set & ~ast::pick(
                self.scr == self.xscr_base(),
                self.xscr_rare(),
                0u64,
            ),
            vu: 0,
            first: 0,
            pair: PAIRS,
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
            lv::Caps { xc: xc, xs: xs, xj: xc + xs, vc: vc, vs: vs, vj: vc + vs, vu: 0 },
            sets,
            &self.cr.arrm,
            quiet,
        );
        if self.cr.cg_verify {
            let err = cgv::verify_reg_plan_with(b, &self.cr.lv, sets, &mut self.cr.vscratch);
            assert(err.len() == 0, err);
        }
        self.cr.plan_finish_assign(XFIX | vfix(), "a64gen: a callee-saved home in a block without the frame");
        // Rematerialize spilled `ptradd(base, #imm)` and `add/sub(base, #imm12)` whose base lives
        // exclusively in a dedicated CSR (defined outside loops or in the same single-block span):
        // avoids a stack slot + spill store + reload, and `ptradd` folds directly into `[br, #off]`.
        if !self.cr.shrink && (self.cr.opf & lv::OP_ASM) == 0 && self.cr.lv.npred[0] == 0 && self.cr.lv.seg_x.len() != 0 {
            let ni = b.insts.len();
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
                    let off = t.c as i32;
                    if off >= -4095 && off <= 4095 {
                        base_v = t.a;
                    }
                } else if (t.op == O_ADD || t.op == O_SUB) && (type_bytes(t.ty, self.cr.ptr) == 4 || type_bytes(
                    t.ty,
                    self.cr.ptr,
                ) == 8) {
                    let mut k: u64 = 0;
                    if t.a != VNONE && (t.a & VFLAG) == 0 && self.cr.const_of(t.b, &mut k) && k < 4096 {
                        base_v = t.a;
                    } else if t.op == O_ADD && t.b != VNONE && (t.b & VFLAG) == 0 && self.cr.const_of(t.a, &mut k) && k < 4096 {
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
                if seg == NONE || self.cr.lv.vnext[seg as usize] != NONE || self.cr.lv.seg_a[seg as usize] > self.cr.lv.pos[d as usize] || self.cr.lv.seg_b[seg as usize] < self.cr.lv.end[x] {
                    continue;
                }
                let r = self.cr.lv.seg_r[seg as usize];
                if (bit(r) & XFIX) == 0 {
                    continue;
                }
                if self.cr.lv.rhead[r as usize] != seg || self.cr.lv.rnext[seg as usize] != NONE {
                    let mut ov = false;
                    let mut o = self.cr.lv.rhead[r as usize];
                    while o != NONE {
                        if o != seg && self.cr.lv.seg_a[o as usize] <= self.cr.lv.end[x] && self.cr.lv.seg_b[o as usize] >= self.cr.lv.pos[d as usize] {
                            ov = true;
                            break;
                        }
                        o = self.cr.lv.rnext[o as usize];
                    }
                    if ov {
                        continue;
                    }
                }
                self.cr.va.index_mut(x).home = H_REMAT;
            }
        }
    }

    // `vmem`: per value, whether it is a vector some instruction defines or reads in memory: any but a
    // vector load, a lane-wise operation with a Neon form (its operands too), a bitcast between register
    // vectors, a store of it, and an edge argument (a return reads its vector in memory).
    fn vec_homes(self: &mut Self) {
        let b = self.cr.b();
        let ni = b.insts.len();
        self.cr.vmem.truncate(0);
        self.cr.vmem.resize_default(self.cr.lv.end.len());
        // Only a vector is read or defined in memory.
        if !lv::has_vectors(b) {
            return;
        }
        for i in 0..ni {
            let t = b.insts[i];
            let mut un = false;
            let reg_op = is_vec(t.ty) && (t.op >= O_ADD && t.op <= O_NOT || t.op >= O_FADD && t.op <= O_FNEG || t.op == O_FSQRT) && neon_of_op(
                t.op,
                lane_type(t.ty),
                &mut un,
            ) != NONE || (t.op == O_SPLAT || t.op == O_VSEL || t.op == O_VUNZIP || t.op == O_VZIPLO || t.op == O_VZIPHI || t.op == O_WCONST || t.op == O_VINSERT || t.op == O_VSUMW || t.op == O_VMULW) && in_vreg(
                t.ty,
            ) || self.dot_reg(t) || (t.op == O_VCMP || t.op == O_VEXTRACT) && in_vreg(self.cr.vt(t.a)) || t.op == O_VOP && self.vop_reg(
                t,
            ) || self.conv_reg(t) || (t.op == O_MUL || t.op == O_LSHR || t.op == O_ASHR || t.op == O_MULHS || t.op == O_MULHU) && is_vec(
                t.ty,
            ) && in_vreg(t.ty) || t.op == O_BITCAST && in_vreg(t.ty) && in_vreg(self.cr.vt(t.a));
            // An intrinsic's template reads its arguments and writes its result in v registers when the call
            // passes them whole there (`call` renames them in place).
            let intr = t.op == O_CALL && self.cr.intrinsic(t.a).len() != 0;
            if intr {
                self.call_layout(t);
            }
            let ret_reg = intr && self.cr.lay.whole_vreg(self.cr.lay.ret, t.ty);
            if is_vec(t.ty) && !reg_op && t.op != O_LOAD && !ret_reg {
                self.cr.vmem[i] = true;
            }
            if t.op == O_RET && t.a != VNONE && is_vec(self.cr.vt(t.a)) && !self.cr.self_lay.whole_vreg(
                self.cr.self_lay.ret,
                self.cr.vt(t.a),
            ) {
                // A returned vector no one register takes is read in memory.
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
            let _ = place::vec_use_mem(&mut self.cr, t, call);
        }
    }

    const fn vop_reg(self: &Self, t: Inst) bool {
        return vop_reg_of(self.cr.b(), t);
    }

    // Whether instruction `i` writes an argument register no home there survives: a call that returns,
    // but one saved around (`rarec`), a system operation, a variadic access, a thread-local getter.
    const fn wide(self: &Self, i: u32) bool {
        let t = self.cr.b().insts[i as usize];
        return self.cr.cret[i as usize] && !self.cr.rarec[i as usize] || t.op == O_SYS && !sys_is_light(t.aux) || t.op == O_VASTART || t.op == O_VAARG || t.op == O_SYMADDR && !self.remat_inst(
            i,
        );
    }

    // Whether callee home `r` (one of v8..v15) holds value index `x` whole for a callee: in its low 8 bytes, all
    // AAPCS64 keeps. A 16-byte vector there is saved around a rare block's call (`save_scratch`).
    const fn kept_low(self: &Self, r: u8, x: u32) bool {
        return (bit(r) & vfix()) != 0 && type_bytes(self.cr.xty(x), self.cr.ptr) <= 8;
    }

    // Store (or `load`) the registers of `csave`, the first `nx` of them x registers, in their run at
    // `csoff`: from the stack pointer when every pair's offset fits its 7 bits, else from x17 set to the
    // run's start. A load leaves out a register that no longer holds its value (`csown`): the value's
    // segment ended at the instruction, whose result may hold the register now.
    fn scratch_run(self: &mut Self, load: bool, nx: u32) {
        let n = self.cr.csave.len() as u32;
        let vat = 8 * nx as i64 + 15 & ~15i64;
        let near = (self.csoff + 8 * nx as i64) / 8 <= 64 && (self.csoff + vat + 16 * (n - nx) as i64) / 16 <= 64;
        let mut base = a::SP;
        let mut d = self.csoff;
        if !near && n > 1 {
            self.add_off(a::IP1 as u8, a::SP, self.csoff);
            base = a::IP1;
            d = 0;
        }
        self.frame_use(a::SP);
        let mut k: u32 = 0;
        // Each step takes one register or two: at most the registers saved.
        while k < n {
            let r = self.cr.csave[k as usize];
            let v = k >= nx;
            let m = ast::pick(v, a::M_VQ, a::M_X);
            let off = if v {
                d + vat + 16 * (k - nx) as i64
            } else {
                d + 8 * k as i64
            };
            if load && self.scratch_gone(k) {
                k += 1;
                continue;
            }
            let two = k + 1 < n && k + 1 >= nx == v;
            if two && !(load && self.scratch_gone(k + 1)) {
                self.emit(
                    a::ldstp(m, load, 2, r as u32 & 31, self.cr.csave[k as usize + 1] as u32 & 31, base, off as i32),
                );
                k += 2;
            } else {
                self.mem(m, load, r, base, off);
                k += 1;
            }
        }
    }

    const fn scratch_gone(self: &Self, k: u32) bool {
        let r = self.cr.csave[k as usize];
        return self.cr.owner[r as usize] != self.cr.csown[k as usize] || self.cr.va[self.cr.cur as usize].reg == r;
    }

    // `cpre` and `cpos`: the calls that return to a use (`clobbers`, not `dead_end`)
    // before each instruction index, and the blocks holding one before each layout position.
    // `hform`, with FEAT_FP16 (`Package.half`): an `fadd`, `fsub`, `fmul` or `fdiv` of two f32 values that
    // `O_HTOF`s give, whose one use is an `O_FTOH`, computes in binary16, and so does that `O_FTOH` (a move
    // out of the H register) and each such `O_HTOF` whose every use is such an operation (a move into the H
    // register): the same result, which binary16 rounds once either way. Each round unmarks the operations
    // with an operand that keeps its f32 form, at most one round per instruction.
    fn half_forms(self: &mut Self) {
        let b = self.cr.b();
        let ni = b.insts.len();
        self.hform.truncate(0);
        self.hform.resize_default(ni);
        if self.cpu().half != HALF_ARITH {
            return;
        }
        // Each value's uses: `Live::folds`' counts.
        let nuse = &self.cr.lv.count;
        let mut ops = replace(&mut self.tk_u3, Vector::<u32>::new());
        ops.truncate(0);
        for i in 0..ni {
            let t = b.insts[i];
            if t.op == O_FTOH && (t.a & (VPARAM | VFLAG)) == 0 {
                let u = b.insts[t.a as usize];
                if u.op >= O_FADD && u.op <= O_FDIV && u.ty == T_F32 && half_conv_of(b, u.a) && half_conv_of(b, u.b) {
                    ops.push(i as u32);
                }
            }
        }
        if ops.len() == 0 {
            self.tk_u3 = ops;
            return;
        }
        for q in 0..ops.len() {
            let r = b.insts[ops[q] as usize].a as usize;
            if nuse[r] == 1 {
                self.hform[r] = true;
                self.hform[ops[q] as usize] = true;
            }
        }
        let mut uses = replace(&mut self.tk_u4, Vector::<u32>::new());
        for _ in 0..ni + 1 {
            // Each conversion is binary16 when the marked operations are all its uses.
            uses.truncate(0);
            uses.resize_default(ni);
            for q in 0..ops.len() {
                let r = b.insts[ops[q] as usize].a as usize;
                if self.hform[r] {
                    uses[b.insts[r].a as usize] += 1;
                    uses[b.insts[r].b as usize] += 1;
                }
            }
            for i in 0..ni {
                if b.insts[i].op == O_HTOF {
                    self.hform[i] = uses[i] != 0 && uses[i] == nuse[i];
                }
            }
            let mut changed = false;
            for q in 0..ops.len() {
                let r = b.insts[ops[q] as usize].a as usize;
                let u = b.insts[r];
                if self.hform[r] && !(self.hform[u.a as usize] && self.hform[u.b as usize]) {
                    self.hform[r] = false;
                    self.hform[ops[q] as usize] = false;
                    changed = true;
                }
            }
            if !changed {
                self.tk_u3 = ops;
                self.tk_u4 = uses;
                return;
            }
        }
        self.tk_u3 = ops;
        self.tk_u4 = uses;
        assert(false, "a64gen: the binary16 forms do not settle");
    }

    // Whether call instruction `t` calls an internal `@cold` preserve-most callee.
    const fn is_pm_call(self: &Self, t: Inst) bool {
        if t.op != O_CALL {
            return false;
        }
        let b = self.cr.b();
        return place::preserve_most(self.cr.p(), b.syms[t.a as usize], b.pool[t.b as usize + 1]);
    }

    // Registers clobbered by a preserve-most call whose layout is in `self.cr.lay`: x0, x1, x16, x17,
    // x30, vector registers (standard AAPCS64), plus any GP argument/sret register x2..x8 written by this call.
    const fn pm_clob(self: &Self) u64 {
        let mut m: u64 = bit(0) | bit(1) | bit(a::IP0 as u8) | bit(a::IP1 as u8) | self.x18_bit() | bit(a::LR as u8) | 0xFFFFFFFFu64 << 32;
        if self.cr.lay.ret.kind == ab::L_SRET {
            m |= bit(8);
        }
        for k in 0..self.cr.lay.locs.len() {
            let loc = self.cr.lay.locs[k];
            if loc.kind == ab::L_REG || loc.kind == ab::L_REF_REG {
                for q in 0..loc.n as u32 {
                    let pa = self.cr.lay.parts[(loc.p0 + q) as usize];
                    if !pa.v {
                        m |= bit(pa.reg);
                    }
                }
            }
        }
        return m;
    }

    // Whether call `t` (preserve-most or IPRA) clobbers no register in `XSCR_RARE`.
    fn preserves_rare(self: &mut Self, t: Inst) bool {
        let clob = self.call_clob(t);
        return clob != ~0u64 && (clob & self.xscr_rare()) == 0;
    }

    fn call_tables(self: &mut Self) {
        let b = self.cr.b();
        let ni = b.insts.len();
        place::call_tables_init(&mut self.cr, &mut self.hpre, self.cr.tks.0, self.cr.tks.1);
        for i in 0..ni {
            // A tick call a thunk takes writes no home (`tick_call`).
            if self.cr.tick[i] != 0 {
                continue;
            }
            // An intrinsic's template writes x0, x1 and v0 to v4 and its arguments' registers: no
            // scratch home.
            let t = b.insts[i];
            let cl = Gen::clobbers(b, t);
            self.hpre[i + 1] = (cl || t.op == O_PANIC || t.op == O_SYS && !sys_is_light(t.aux) || t.op == O_VASTART || t.op == O_VAARG || t.op == O_SYMADDR && !self.remat_inst(
                i as u32,
            )) as u32;
            if !cl {
                continue;
            }
            let intr = t.op == O_CALL && self.cr.intrinsic(t.a).len() != 0;
            // A sibling call does not come back: the body around it may be a leaf.
            let c = !lv::dead_end(self.cr.p(), b, &self.cr.lv, i, &mut self.cr.uses) && !(t.op == O_CALL && !intr && gc::sib_shape(
                self,
                i as u32,
                t,
                false,
            )) && !self.cr.mem_tail(i as u32, t);
            self.cr.cret[i] = c;
            if c && (self.cr.rare(i as u32) || !intr && self.preserves_rare(t)) {
                self.cr.rarec[i] = true;
            } else if c && !intr {
                self.cr.cpre[i + 1] = 1;
            }
        }
        self.cr.call_prefix(&mut self.hpre, &mut self.hpos);
    }

    // Shrink-wrapped, whether nothing writes an argument register in the blocks without the frame (`hpos`,
    // as `quiet_param`): the plan may leave entry parameter value index `x`, which is read, in the
    // register it arrives in through those blocks (`lv::Live::quiet_out`).
    const fn quiet_warm(self: &Self, x: u32) bool {
        if !self.cr.shrink || self.cr.lv.pos[0] != 0 || self.cr.lv.uses[x as usize] == 0 {
            return false;
        }
        for q in 0..self.cr.lv.order.len() {
            if self.cr.lv.after[self.cr.lv.order[q] as usize] {
                return self.hpos[q] == 0;
            }
        }
        return false;
    }

    // Whether nothing writes the argument register entry parameter value index `x` arrives in before its
    // range ends (`hpre`, as `quiet_arg`): the plan may leave it there. A return is no such write: it
    // writes its result where no path reads the parameter after.
    const fn quiet_param(self: &Self, x: u32) bool {
        let b = self.cr.b();
        if self.cr.lv.def_blk[x as usize] != 0 || self.cr.lv.pos[0] != 0 || self.cr.lv.uses[x as usize] == 0 {
            return false;
        }
        let e = self.cr.lv.end[x as usize];
        let l = self.cr.lv.last_read(b, x);
        let tail = if l != NONE {
            let st = self.hpre[b.blocks[self.cr.lv.order[e as usize] as usize].start as usize];
            let t = b.insts[l as usize];
            let call_last = t.op == O_CALL && self.cr.intrinsic(t.a).len() == 0 || t.op == O_CALLIND;
            if call_last {
                self.hpre[l as usize] == st
            } else {
                self.hpre[l as usize + 1] == st
            }
        } else {
            self.hpos[e as usize + 1] == self.hpos[e as usize]
        };
        return self.hpos[e as usize] == 0 && tail;
    }

    // Whether instruction `t` of `b` may call a function that returns, which writes the caller-saved
    // registers: a call, inline assembly, a float vector remainder (`fmod` per lane), a copy or a fill of
    // the C library's routine (not `inline_mem`), an i128 division or conversion. Another vector operation calls only a lane's trap, which does not
    // return.
    const fn clobbers(b: &Body, t: Inst) bool {
        let op = t.op;
        if op == O_CALL || op == O_CALLIND || op == O_ASM || (op == O_MEMCPY || op == O_MEMSET) && !place::inline_mem(
            b,
            t,
            A64_MEM_INLINE,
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

    // ---- Instruction bookkeeping ----

    // The x registers a body whose homes may take x0..x8 (`scr`) holds as its parameters arrive: theirs and
    // the result pointer's.
    const fn entry_pins(self: &Self) u32 {
        if self.scr == self.xscr_base() {
            return 0;
        }
        let b = self.cr.b();
        let mut m: u64 = ast::pick(self.cr.self_lay.ret.kind == ab::L_SRET, bit(8), 0u64);
        for k in 0..b.pool[b.sig as usize] {
            let loc = self.cr.self_lay.locs[k as usize];
            if loc.kind == ab::L_REG || loc.kind == ab::L_REF_REG {
                for q in 0..loc.n as u32 {
                    let pa = self.cr.self_lay.parts[(loc.p0 + q) as usize];
                    if !pa.v {
                        m |= bit(pa.reg);
                    }
                }
            }
        }
        return m.count_ones() as u32;
    }

    // Whether value `v` is computed in memory: an i128, or a vector that no v register holds (one wider than
    // 16 bytes, or one an instruction reads or writes in memory: `vmem`). Its instructions run lane by lane
    // through general registers.
    const fn mem_val(self: &Self, v: Value) bool {
        let t = self.cr.vt(v);
        return t == T_I128 || is_vec(t) && (!in_vreg(t) || self.cr.vmem[self.cr.vx(v) as usize]);
    }

    // `need` without the entry's parameters.
    fn own_need(self: &mut Self, i: u32) u32 {
        let b = self.cr.b();
        let t = b.insts[i as usize];
        if t.op == O_SYS && sys_is_light(t.aux) {
            return 1;
        }
        if self.mem_val(i) || t.op == O_ASM || t.op == O_SYS {
            return 8;
        }
        if t.op == O_JMP {
            return 4;
        }
        // `O_BR` and `O_SWITCH` only evaluate their condition/scrutinee into temporaries; edge
        // arguments move via `resolve_moves` (`IP0`/`IP1`) without locking `XALLOC` registers.
        if t.op == O_BR || t.op == O_SWITCH {
            self.cr.nuse.truncate(0);
            if t.a != VNONE {
                self.cr.nuse.push(t.a);
            }
        } else {
            lver::uses(b, t, &mut self.cr.nuse);
        }
        // An overflow check's flag takes a register of its own; a vector operation keeps one spare (the
        // templates of some take all the rule counts), and at most the 8 it had.
        let mut n: u32 = 1 + (t.op == O_ADDO || t.op == O_SUBO || t.op == O_MULO || t.op == O_VOP) as u32;
        // Whether the instruction computes on vectors: its result or an operand is one.
        let mut vec = is_vec(t.ty);
        // Each step takes one operand, a folded one's operands in its place: the list stops growing at 64.
        let mut k: usize = 0;
        while k < self.cr.nuse.len() {
            let v = self.cr.nuse[k];
            k += 1;
            let vt = self.cr.vt(v);
            if v != VNONE && self.mem_val(v) {
                return 8;
            }
            vec = vec || is_vec(vt);
            if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && self.cr.lv.pfold[v as usize] && self.cr.nuse.len() < 64 {
                // `conj_flags` unlocks each leaf comparison's temporaries before the next `ccmp`, so a
                // `FOLD_CCMP` chain needs at most two live registers at once regardless of chain length.
                if self.cr.lv.conj[v as usize] != 0 {
                    n += 2;
                    continue;
                }
                lver::uses(b, b.insts[v as usize], &mut self.cr.nuse2);
                for j in 0..self.cr.nuse2.len() {
                    self.cr.nuse.push(self.cr.nuse2[j]);
                }
                continue;
            }
            n += (!is_v(vt) && !in_vreg(vt)) as u32;
        }
        // A vector instruction of a kind not in the measured set keeps the 8 every one had.
        if vec && !counted_vec(t) {
            return 8;
        }
        // Non-intrinsic calls emit stack arguments one pair at a time (resetting temps each step) and
        // move register arguments via `resolve_moves`, so they never lock all arguments in `XALLOC`.
        let non_intr_call = t.op == O_CALL && self.cr.intrinsic(t.a).len() == 0 || t.op == O_CALLIND;
        let cap: u32 = if t.op == O_VOP {
            8
        } else if non_intr_call {
            6
        } else {
            64
        };
        return (n + 2).max(4).min(cap);
    }

    // ---- Encoding helpers ----

    // `rd` = `base` + `off` (base may be sp).
    fn add_off(self: &mut Self, rd: u8, base: u32, off: i64) {
        self.frame_use(base);
        if off >= 0 && off < 4096 {
            self.emit(a::add_imm(true, rd, base, off as u32));
        } else if off < 0 && off > -4096 {
            self.emit(a::sub_imm(true, rd, base, (-off) as u32));
        } else if off >= 0 && off < 1 << 24 && (off & 0xFFF) == 0 {
            self.emit(a::addsub_imm(true, 0, false, rd, base, (off >> 12) as u32, true));
        } else if off >= 0 && off < 1 << 24 {
            self.emit(a::addsub_imm(true, 0, false, rd, base, (off >> 12) as u32, true));
            self.emit(a::add_imm(true, rd, rd, (off & 0xFFF) as u32));
        } else {
            let tmp = ast::pick(base == a::IP1, a::IP0, a::IP1);
            self.mov_imm(tmp as u8, off as u64, true);
            self.emit(a::addsub_ext(true, 0, false, rd, base, tmp, 3, 0));
        }
    }

    // A load (`load`) or store of access `m` between register `rt` and memory at `base` + `off`. A
    // base or offset that does not encode goes through x17.
    // The address of load or store `i` that folds its `ptradd` (`Live::fold`): its base and index
    // registers, whether the index scales by the access's size, and how the access extends the index
    // (`a::ldst_ext`: 3 not, 2 `uxtw`, 6 `sxtw`, for an extension `lv::FOLD_XIDX` folds).
    fn folded(self: &mut Self, i: u32) (u32, u32, bool, u32) {
        let p = self.cr.b().insts[self.cr.b().insts[i as usize].a as usize];
        // A frame address at offset 0 is its frame register: the register-offset form takes sp as its base.
        let (fr, fb, fo) = self.cr.frame_addr(p.a, a::SP as u8, a::FP as u8, a::IP1 as u8);
        let rn = if fr && fo == 0 {
            self.frame_use(fb);
            fb as u32
        } else {
            self.reg(p.a) as u32
        };
        if (p.b & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[p.b as usize] {
            let x = self.cr.b().insts[p.b as usize];
            let rm = self.reg(x.a);
            return (rn, rm, scale_of(p) != 1, ast::pick(x.op == O_ZEXT, 2u32, 6u32));
        }
        let rm = self.reg(p.b);
        return (rn, rm, scale_of(p) != 1, 3);
    }

    // An access `m` of register `rt` at `rn` + `rm` extended by `opt` (`a::ldst_ext`), scaled by its size
    // when `scaled`.
    fn mem_ix(self: &mut Self, m: u32, load: bool, rt: u8, rn: u32, rm: u32, scaled: bool, opt: u32) {
        // The register number within its file (v0 is 32).
        let r = rt as u32 & 31;
        self.emit(a::ldst_ext(m, load, r, rn, rm, scaled, opt));
    }

    fn mem(self: &mut Self, m: u32, load: bool, rt: u8, base: u32, off: i64) {
        self.frame_use(base);
        // The register number within its file (v0 is 32).
        let r = rt as u32 & 31;
        if a::uimm_fits(m, off) {
            self.emit(a::ldst_uimm(m, load, r, base, off as u32));
        } else if off >= -256 && off < 256 {
            self.emit(a::ldst_unscaled(m, load, r, base, off as i32));
        } else {
            // The register-offset form takes sp as its base.
            self.mov_imm(a::IP1 as u8, off as u64, true);
            self.emit(a::ldst_reg(m, load, r, base, a::IP1, false));
        }
    }

    // Whether a `bytes`-byte access at value `v` + `off` reads or writes a defined data symbol aligned
    // for it, `v` its address recomputed at each use: then `s` and `add`, the symbol and the offset,
    // which the access's page offset takes (`mem_sym`).
    const fn sym_mem(self: &Self, v: Value, off: i64, bytes: u32, s: &mut u32, add: &mut i64) bool {
        if (v & (VPARAM | VFLAG)) != 0 || self.cr.va[v as usize].home != H_REMAT || self.cr.va[v as usize].reg != NOREG {
            return false;
        }
        let it = self.cr.b().insts[v as usize];
        if it.op != O_SYMADDR {
            return false;
        }
        let p = self.cr.p();
        let sy = self.cr.b().syms[it.a as usize];
        let ps = p.syms[sy as usize];
        if ps.kind != SK_DATA || ps.ext || self.got_global(ps) || bytes > 1 && !p.defines(sy) {
            return false;
        }
        let k = (it.b as i32) as i64 + off;
        if k < 0 || !self.elf && k > 0x7FFFFF || bytes > 1 && 1u32 << p.data_align(sy) < bytes || k % bytes as i64 != 0 {
            return false;
        }
        *s = it.a;
        *add = k;
        return true;
    }

    // A load (`load`) or store of access `m` between register `rt` and symbol `s` + `add` (`sym_mem`):
    // its page into x17, its page offset in the access.
    fn mem_sym(self: &mut Self, m: u32, load: bool, rt: u8, s: u32, add: i64) {
        // The register number within its file (v0 is 32).
        let r = rt as u32 & 31;
        let os = self.cr.osym_of(s);
        self.reloc(a::R_PAGE21, os, add);
        self.emit(a::adr(true, a::IP1, 0));
        self.reloc(a::R_PAGEOFF12, os, add);
        self.emit(a::ldst_uimm(m, load, r, a::IP1, 0));
    }

    // `rd` = `v` (64-bit when `sf`), in the fewest instructions.
    // The instructions `mov_imm` takes for `v`.
    fn imm_insts(self: &mut Self, v: u64, sf: bool) u32 {
        let n = self.code.len();
        self.mov_imm(a::IP0 as u8, v, sf);
        let k = (self.code.len() - n) as u32;
        self.code.truncate(n);
        return k;
    }

    fn mov_imm(self: &mut Self, rd: u8, v0: u64, sf: bool) {
        let v = if sf {
            v0
        } else {
            v0 & 0xFFFFFFFF
        };
        if self.track_ok() && rd < 31 && (self.tr.k_mask & 1u32 << rd as u32) != 0 && self.tr.k_val[rd as usize] == v {
            return;
        }
        self.mov_imm_emit(rd, v, sf);
        if rd < 31 && self.track_ok() {
            self.tr.k_mask |= 1u32 << rd as u32;
            self.tr.k_val[rd as usize] = v;
            self.tr.zbits[rd as usize] = bits_width(v);
        }
    }

    fn mov_imm_emit(self: &mut Self, rd: u8, v: u64, sf: bool) {
        let nh: u32 = ast::pick(sf, 4, 2);
        let mut zeros: u32 = 0;
        let mut ones: u32 = 0;
        for k in 0..nh {
            let h = v >> (16 * k) as u64 & 0xFFFF;
            if h == 0 {
                zeros += 1;
            } else if h == 0xFFFF {
                ones += 1;
            }
        }
        if zeros < nh - 1 && ones < nh - 1 {
            let li = a::logical_imm(v, sf);
            if li != 0xFFFFFFFF {
                self.emit(a::logic_imm(sf, 1, rd, a::ZR, li));
                return;
            }
            if self.track_ok() && self.tr.k_mask != 0 {
                let mut m = self.tr.k_mask;
                while m != 0 {
                    let r = m.trailing_zeros() as u8;
                    m &= m - 1;
                    if self.tr.k_val[r as usize] == v {
                        self.emit(a::mov_reg(true, rd, r));
                        return;
                    }
                }
            }
        }
        // A 64-bit value of three or four halfwords besides the all-zero or all-one ones: ORR of a logical
        // immediate that differs from it in one halfword, then MOVK of that halfword, when there is one.
        if sf && nh - zeros.max(ones) >= 3 {
            for k in 0..4u32 {
                let h = v >> (16 * k) as u64 & 0xFFFF;
                for j in 0..4u32 {
                    let c = v & ~(0xFFFFu64 << (16 * k) as u64) | (v >> (16 * j) as u64 & 0xFFFF) << (16 * k) as u64;
                    let li = a::logical_imm(c, true);
                    if j != k && li != 0xFFFFFFFF {
                        self.emit(a::logic_imm(true, 1, rd, a::ZR, li));
                        self.emit(a::movw(true, 3, rd, h as u32, k));
                        return;
                    }
                }
            }
        }
        // MOVN when more halfwords are all ones than all zeros.
        let inv = ones > zeros;
        let skip: u64 = ast::pick(inv, 0xFFFF, 0);
        let mut first = true;
        for k in 0..nh {
            let h = v >> (16 * k) as u64 & 0xFFFF;
            if h == skip {
                continue;
            }
            if first {
                let imm = if inv {
                    ~h & 0xFFFF
                } else {
                    h
                };
                self.emit(a::movw(sf, ast::pick(inv, 0u32, 2u32), rd, imm as u32, k));
                first = false;
            } else {
                self.emit(a::movw(sf, 3, rd, h as u32, k));
            }
        }
        if first {
            self.emit(a::movw(sf, ast::pick(inv, 0u32, 2u32), rd, 0, 0));
        }
    }

    // v register `r` = the float of bits `bits` (`d` double).
    fn fconst(self: &mut Self, r: u8, d: bool, bits: u64) {
        let i8 = a::fp_imm8(d, bits);
        if i8 != 0xFFFFFFFF {
            self.emit(a::fmov_imm(d, r - V0, i8));
            return;
        }
        if bits == 0 {
            self.emit(0x6F00E400 | (r - V0) as u32);
            return;
        }
        self.mov_imm(a::IP0 as u8, bits, d);
        self.emit(a::fmov_gv(d, true, r - V0, a::IP0));
    }

    // Register `r` = the address of body symbol `s` plus `addend`.
    fn sym_addr(self: &mut Self, r: u8, s: u32, addend: i64) {
        let os = self.cr.osym_of(s);
        let p = self.cr.p();
        let ps = p.syms[self.cr.b().syms[s as usize] as usize];
        if ps.kind == SK_TLS && self.elf {
            // The TLS descriptor's function returns the variable's offset from the thread pointer in x0
            // and keeps every other register but x30; x16 holds the function, x17 the thread pointer.
            // The reference is thread-local too, also to a variable another object defines.
            self.cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
            self.reloc(a::R_TLSDESC_PAGE21, os, 0);
            self.emit(a::adr(true, 0, 0));
            self.reloc(a::R_TLSDESC_LD64, os, 0);
            self.emit(a::ldst_uimm(a::M_X, true, a::IP0, 0, 0));
            self.reloc(a::R_TLSDESC_ADD, os, 0);
            self.emit(a::add_imm(true, 0, 0, 0));
            self.reloc(a::R_TLSDESC_CALL, os, 0);
            self.call_at.push(self.code.len() as u32);
            self.call_rd.push(bit(0) | bit(a::IP0 as u8) | bit(29) | bit(30));
            self.call_clob.push(bit(0) | bit(a::IP0 as u8) | bit(a::IP1 as u8) | bit(30));
            self.emit(a::blr(a::IP0));
            self.emit(a::mrs_tp(a::IP1));
            self.emit(a::addsub_reg(true, 0, false, r, a::IP1, 0, 0, 0));
            self.add_imm_any(r, addend);
            return;
        }
        if ps.kind == SK_TLS {
            // The descriptor's getter returns the address in x0 and keeps every other register but x16,
            // x17 and x30.
            self.reloc(a::R_TLV_PAGE21, os, 0);
            self.emit(a::adr(true, 0, 0));
            self.reloc(a::R_TLV_PAGEOFF12, os, 0);
            self.emit(a::ldst_uimm(a::M_X, true, 0, 0, 0));
            self.emit(a::ldst_uimm(a::M_X, true, a::IP0, 0, 0));
            self.call_at.push(self.code.len() as u32);
            self.call_rd.push(bit(0) | bit(a::IP0 as u8) | bit(29) | bit(30));
            self.call_clob.push(bit(0) | bit(a::IP0 as u8) | bit(a::IP1 as u8) | bit(30));
            self.emit(a::blr(a::IP0));
            if r != 0 {
                self.emit(a::mov_reg(true, r, 0));
            }
            self.add_imm_any(r, addend);
            return;
        }
        if ps.ext || self.got_global(ps) {
            // Maybe in a shared library: through its address slot.
            self.reloc(a::R_GOT_PAGE21, os, 0);
            self.emit(a::adr(true, r, 0));
            self.reloc(a::R_GOT_PAGEOFF12, os, 0);
            self.emit(a::ldst_uimm(a::M_X, true, r, r, 0));
            self.add_imm_any(r, addend);
            return;
        }
        // Reuse a live register already holding this exact local symbol+addend address.
        if r < 31 && self.track_ok() {
            if (self.tr.sym_mask & 1u32 << r as u32) != 0 && self.tr.sym_id[r as usize] == os && self.tr.sym_add[r as usize] == addend {
                return;
            }
            let mut sm = self.tr.sym_mask;
            while sm != 0 {
                let q = sm.trailing_zeros();
                sm &= sm - 1;
                if self.tr.sym_id[q] == os && self.tr.sym_add[q] == addend {
                    self.emit(a::mov_reg(true, r, q as u8));
                    return;
                }
            }
        }
        // Mach-O ARM64_RELOC_ADDEND encodes a 24-bit signed addend (-0x800000..=0x7FFFFF).
        if !self.elf && (addend < -0x800000 || addend > 0x7FFFFF) {
            self.reloc(a::R_PAGE21, os, 0);
            self.emit(a::adr(true, r, 0));
            self.reloc(a::R_PAGEOFF12, os, 0);
            self.emit(a::add_imm(true, r, r, 0));
            self.add_imm_any(r, addend);
            if r < 31 && self.track_ok() {
                self.tr.sym_mask |= 1u32 << r as u32;
                self.tr.sym_id[r as usize] = os;
                self.tr.sym_add[r as usize] = addend;
            }
            return;
        }
        self.reloc(a::R_PAGE21, os, addend);
        self.emit(a::adr(true, r, 0));
        self.reloc(a::R_PAGEOFF12, os, addend);
        self.emit(a::add_imm(true, r, r, 0));
        if r < 31 && self.track_ok() {
            self.tr.sym_mask |= 1u32 << r as u32;
            self.tr.sym_id[r as usize] = os;
            self.tr.sym_add[r as usize] = addend;
        }
    }

    // Whether package symbol `ps` is a global one an ELF shared object reaches through the GOT: another
    // object may interpose it.
    const fn got_global(self: &Self, ps: Sym) bool {
        return self.elf && self.cr.p().pic && ps.linkage == SL_GLOBAL;
    }

    // `r` += `k` (any constant).
    fn add_imm_any(self: &mut Self, r: u8, k: i64) {
        if k != 0 {
            self.add_off(r, r, k);
        }
    }

    fn reloc(self: &mut Self, kind: u8, sym: u32, addend: i64) {
        self.cr.rels.push(CRel { at: self.code.len() as u32, kind: kind, sym: sym, addend: addend });
    }
}

extend Gen as Mover {
    fn do_move(self: &mut Self, src: Lc, dst: Lc, v: bool, bytes: u32) {
        gc::do_move(self, src, dst, v, bytes, V0 + 30, a::IP0 as u8);
    }

    fn scratch(self: &mut Self, m: Mv) Lc {
        let set = if !m.v {
            self.xscr_base()
        } else if m.bytes <= 16 {
            vscr()
        } else {
            0u64
        };
        let open = set & ~(self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy | move_regs(&self.cr.mv));
        if open != 0 {
            return lc_reg(open.trailing_zeros() as u8);
        }
        return lc_mem(a::SP as u8, self.cr.slot_alloc(64, 16) as i32);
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
        if is_vec(t) {
            self.emit(a::vmov(type_bytes(t, 8) == 16, dst - V0, src - V0));
        } else if is_v(t) {
            self.emit(a::fmov(t == T_F64, dst - V0, src - V0));
        } else {
            if self.track_ok() && dst < 31 && src < 31 && self.tr.regs_equal(dst, src) {
                return;
            }
            let n = self.code.len();
            let at = if !self.cr.stubbing && self.cr.pos as usize < self.cr.lv.order.len() {
                self.cr.blk_at[self.cr.lv.order[self.cr.pos as usize] as usize]
            } else {
                NONE
            };
            if n != 0 && !self.cr.stubbing && at < n as u32 && self.landed != n as u32 && self.code[n - 1] == a::mov_reg(
                true,
                src,
                dst,
            ) {
                return;
            }
            self.emit(a::mov_reg(true, dst, src));
        }
    }

    fn materialize(self: &mut Self, v: Value, r: u8) {
        let x = self.cr.vx(v);
        let va = self.cr.va[x as usize];
        let t = self.cr.vt(v);
        if va.home == H_SPADDR || va.home == H_FPADDR {
            self.add_off(r, ast::pick(va.home == H_SPADDR, a::SP, a::FP), va.off);
            return;
        }
        if va.reg != NOREG {
            self.move_reg(t, r, va.reg);
            return;
        }
        if va.home == H_SLOT || va.home == H_ARG {
            self.mem(
                mkind(t, true),
                true,
                r,
                if va.home == H_SLOT {
                    a::SP
                } else {
                    self.arg_base()
                },
                va.off,
            );
            return;
        }
        let i0 = self.cr.b().insts[x as usize];
        let i = if i0.op == O_PTRTOINT && (i0.a & (VPARAM | VFLAG)) == 0 {
            self.cr.b().insts[i0.a as usize]
        } else {
            i0
        };
        if i.op == O_ICONST && i.a == 0 && i.b == 0 && r == self.zreg && self.code.len() as u32 == self.zat && (self.zwide || type_bytes(
            t,
            self.cr.ptr,
        ) < 8) {
            return;
        }
        if i.op == O_ICONST {
            self.mov_imm(r, i.b as u64 << 32 | i.a as u64, type_bytes(t, self.cr.ptr) == 8);
        } else if i.op == O_FCONST {
            self.fconst(r, t == T_F64, i.b as u64 << 32 | i.a as u64);
        } else if i.op == O_WCONST {
            let ok = self.movi_into(v, r);
            assert(ok, "a64gen: unrematerializable vector constant");
        } else if i.op == O_SLOTADDR && self.cr.salias[i.a as usize] != NONE {
            let (b, o) = self.slot_mem(i.a, 0);
            self.add_off(r, b, o);
        } else if i.op == O_SLOTADDR {
            self.add_off(r, a::SP, self.cr.slot_off[i.a as usize]);
        } else if i.op == O_PTRADD {
            let br = self.cr.lv.seg_r[self.cr.lv.vseg[self.cr.vx(i.a) as usize] as usize];
            self.add_off(r, br, i.c as i32);
        } else if i.op == O_ADD || i.op == O_SUB {
            let sf = type_bytes(i.ty, self.cr.ptr) == 8;
            let mut k: u64 = 0;
            let (base_v, sub) = if self.cr.const_of(i.b, &mut k) {
                (i.a, i.op == O_SUB)
            } else {
                let _ = self.cr.const_of(i.a, &mut k);
                (i.b, false)
            };
            let br = self.cr.lv.seg_r[self.cr.lv.vseg[self.cr.vx(base_v) as usize] as usize];
            self.emit(a::addsub_imm(sf, ast::pick(sub, 1u32, 0u32), false, r, br, k as u32, false));
        } else {
            self.sym_addr(r, i.a, i.b as i32);
        }
    }

    fn ld_frame_x(self: &mut Self, ty: u8, r: u8, is_arg: bool, off: i32) {
        self.mem(
            mkind(ty, true),
            true,
            r,
            if is_arg {
                self.arg_base()
            } else {
                a::SP
            },
            off,
        );
    }

    fn st_sp_x(self: &mut Self, ty: u8, r: u8, off: i32) {
        self.mem(mkind(ty, false), false, r, a::SP, off);
    }

    fn sp_reg(self: &Self) u8 {
        return a::SP as u8;
    }

    fn fp_reg(self: &Self) u8 {
        return self.arg_base() as u8;
    }

    fn vreg0(self: &Self) u8 {
        return V0;
    }

    fn code_pos(self: &Self) u32 {
        return self.code.len() as u32;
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
        self.cr.fix.push(self.code.len() as u64 << 32 | k as u64);
        self.emit(a::b(0));
        self.last_goto = self.code.len() as u32;
    }

    fn free_temp_reg(self: &mut Self, vreg: bool, forbid: u64) u8 {
        let set = if vreg {
            valloc()
        } else {
            self.xalloc()
        };
        let open = set & ~(self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy | forbid);
        let high = open & vscr();
        if vreg && high != 0 {
            return high.trailing_zeros() as u8;
        }
        let pref = open & ~self.rparts;
        if pref != 0 {
            return pref.trailing_zeros() as u8;
        }
        if open != 0 {
            return open.trailing_zeros() as u8;
        }
        return NOREG;
    }
}

extend Gen as gc::NativeGen {
    fn alloc(self: &mut Self, vreg: bool) u8 {
        let set = if vreg {
            valloc()
        } else {
            self.xalloc()
        };
        let open = set & ~(self.cr.lock | self.cr.tmps | self.cr.fixed_busy);
        let av = self.cr.lv.avoid;
        let high = open & ~self.cr.held & vscr();
        if vreg && (high & ~av) != 0 {
            return (high & ~av).trailing_zeros() as u8;
        }
        if vreg && high != 0 {
            return high.trailing_zeros() as u8;
        }
        // Prefer free caller-saved v0..v7 for temporaries before touching callee-saved d8..d15 (`loop_csv`).
        if vreg {
            let low_v = open & ~self.cr.held & 0xFFu64 << 32;
            let low_pref = low_v & ~self.rparts;
            if (low_pref & ~av) != 0 {
                return (low_pref & ~av).trailing_zeros() as u8;
            }
            if low_pref != 0 {
                return low_pref.trailing_zeros() as u8;
            }
            if (low_v & ~av) != 0 {
                return (low_v & ~av).trailing_zeros() as u8;
            }
            if low_v != 0 {
                return low_v.trailing_zeros() as u8;
            }
        }
        let cv = if vreg {
            self.loop_csv(0)
        } else {
            NOREG
        };
        if cv != NOREG {
            return cv;
        }
        let pref = open & ~self.cr.held & ~self.rparts;
        let xscr = self.xscr_base();
        if !vreg && self.scr != self.xscr_leaf() && (pref & xscr & ~av) != 0 {
            return (pref & xscr & ~av).trailing_zeros() as u8;
        }
        if !vreg && self.scr != self.xscr_leaf() && (pref & xscr) != 0 {
            return (pref & xscr).trailing_zeros() as u8;
        }
        if (pref & ~av) != 0 {
            return (pref & ~av).trailing_zeros() as u8;
        }
        if pref != 0 {
            return pref.trailing_zeros() as u8;
        }
        if (open & ~self.cr.held & ~av) != 0 {
            return (open & ~self.cr.held & ~av).trailing_zeros() as u8;
        }
        if (open & ~self.cr.held) != 0 {
            return (open & ~self.cr.held).trailing_zeros() as u8;
        }
        let busy = open & self.cr.held;
        if busy != 0 {
            let r = self.cr.cheapest(busy);
            place::evict(self, r);
            return r;
        }
        assert(false, "a64gen: every register is locked");
        return 0;
    }

    fn seg_take(self: &mut Self, x: u32) u8 {
        return place::seg_take(self, x, false, NONE, false);
    }

    fn def(self: &mut Self, v: Value) u8 {
        let x = self.cr.vx(v);
        let va = self.cr.va[x as usize];
        if va.home == H_FIXED {
            self.cr.lock |= bit(va.reg);
            self.cr.va.index_mut(x as usize).clean = false;
            return va.reg;
        }
        let r = self.seg_take(x);
        if r != NOREG {
            self.cr.lock |= bit(r);
            return r;
        }
        let vr = is_v(self.cr.vt(v)) || in_vreg(self.cr.vt(v));
        if !vr && self.cr.callee_next(v, false) {
            let free = XSCR & ~(self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy);
            if free != 0 {
                let r = free.trailing_zeros() as u8;
                self.cr.bind(x, r);
                return r;
            }
        }
        let n = self.next_reg(v, 0);
        return gc::def_finish(self, x, vr, n);
    }

    fn reg(self: &mut Self, v: Value) u8 {
        return gc::reg(self, v, true, true, "a64gen: a value with no register and no home");
    }

    fn call_layout(self: &mut Self, t: Inst) {
        let b = self.cr.b();
        if t.op == O_CALL && self.cr.intrinsic(t.a).len() != 0 {
            let gp: [u8; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
            ab::intrinsic_layout(b, t.b, self.cr.ptr, gp[0..8], gp[0..2], &mut self.cr.lay);
            return;
        }
        let q = self.lay_index(t);
        self.cr.lay.copy_from(&self.cr.lays[q]);
    }

    fn lay_index(self: &mut Self, t: Inst) usize {
        let b = self.cr.b();
        let sc_ret = t.op == O_CALL && place::sc_wide_ret(self.cr.p(), b.syms[t.a as usize], b.pool[t.b as usize + 1]);
        let key = (2 * t.b + sc_ret as u32) as usize;
        if self.cr.lay_at[key] != NONE {
            return self.cr.lay_at[key] as usize;
        }
        let q = self.cr.nlay;
        self.cr.nlay += 1;
        self.cr.lay_at[key] = q as u32;
        if q == self.cr.lays.len() {
            self.cr.lays.push(ab::CallLayout::new());
        }
        cc::classify(b, t.b, self.cr.ptr, self.apple, self.cr.vregs, sc_ret, self.cr.lays.index_mut(q));
        return q;
    }

    fn frame_moves(self: &Self) bool {
        return place::frame_moves(&self.cr.mv, XFIX | vfix());
    }

    fn entry_code(self: &mut Self, e: u32) u32 {
        return gc::entry_code(self, e, 8);
    }

    fn ends_jump(self: &Self, q: u32) bool {
        let n = self.code.len();
        if n == 0 || q == 0 || self.cr.blk_at[self.cr.lv.order[q as usize - 1] as usize] == n as u32 || self.landed == n as u32 {
            return false;
        }
        let w = self.code[n - 1];
        return (w & 0xFC000000) == 0x14000000 || w == a::RET || (w & 0xFFFFFC1F) == 0xD61F0000;
    }

    fn begin_inst(self: &mut Self, i: u32) {
        self.cr.cur = i;
        self.cr.pend = self.cr.cond;
        self.cr.cond = Cond { inst: NONE, cc: 0 };
        let t = self.cr.b().insts[i as usize];
        place::begin_uses(&mut self.cr, i);
        let reg_form = t.op == O_STORE || t.op == O_SPLAT || t.op == O_VOP || t.op == O_CALL || t.op == O_CALLIND || is_vec(
            t.ty,
        ) && (t.op >= O_ADD && t.op <= O_NOT || t.op >= O_FADD && t.op <= O_FNEG || t.op == O_FSQRT || t.op == O_MULHS || t.op == O_MULHU || t.op == O_VCMP || t.op == O_VSEL || t.op == O_VUNZIP || t.op == O_VZIPLO || t.op == O_VZIPHI || t.op == O_VINSERT || t.op == O_VSUMW || t.op == O_VMULW) || self.dot_reg(
            t,
        ) || t.op == O_VEXTRACT || self.conv_reg(t) || t.op == O_BITCAST && in_vreg(self.cr.vt(t.a)) && (in_vreg(t.ty) || is_int(
            t.ty,
        ) && type_bytes(t.ty, 8) == 8) || self.lane_pair(t) || lv::lane0_op(self.cr.b(), &self.cr.lv.pfold, t) || (t.op == O_ICMP || t.op == O_SELECT) && self.any_test(
            t.a,
        );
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
            let bits = type_bits(self.cr.b().insts[self.cr.cur as usize].ty, self.cr.ptr);
            if bits == 32 {
                self.emit(a::mov_reg(false, w.reg, w.reg));
            } else if bits < 32 {
                self.emit(a::uxt(w.reg, w.reg, bits));
            }
            self.cr.va.index_mut(self.cr.cur as usize).clean = true;
        }
        gc::end_inst_pre(self);
        let used = ((self.cr.lock | self.cr.tmps) & ~self.cr.fixed_busy & self.xalloc()).count_ones() as u32;
        if used > 4 {
            assert(used <= self.need(self.cr.cur), "a64gen: an instruction takes more registers than `need`");
        }
        self.cr.remat.truncate(0);
        if (self.code.len() as u32 == self.cr.ist || self.cr.zero_emit(self.cr.cur)) && self.cr.cond.inst == NONE && self.cr.pend.inst != NONE && !is_terminator(
            self.cr.b().insts[self.cr.cur as usize].op,
        ) {
            self.cr.cond = self.cr.pend;
        }
        self.cr.release_dying();
    }

    fn inst(self: &mut Self, i: u32) bool {
        let t0 = self.cr.b().insts[i as usize];
        if t0.op == O_RETADDR && self.cr.va[i as usize].home != H_REMAT && self.cr.lv.seen(i) == i {
            // At function entry before any call/link in an entry block with no loop back-edges,
            // `x30` already holds the return address — avoid the store-to-load forwarding stall
            // on `[x29, #8]` right after `stp x29, x30`.
            if (self.cr.lv.def_blk[i as usize] == 0 && self.cr.lv.npred[0] == 0 || self.scr == self.xscr_leaf() && !self.links()) && (self.cr.opf & lv::OP_ASM) == 0 && !self.calls_before(
                self.code.len() as u32,
            ) {
                let rd = self.def(i);
                self.emit(a::mov_reg(true, rd, a::LR));
                return true;
            }
            self.used_fp_retaddr = true;
        }
        let pre = gc::inst_pre(self, i, "a64gen: a terminator the verifier rejects");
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
            self.mov_imm(r, t.b as u64 << 32 | t.a as u64, type_bytes(t.ty, self.cr.ptr) == 8);
            return true;
        }
        if op == O_WCONST && in_vreg(t.ty) {
            self.wconst_reg(i, t);
            return true;
        }
        if op == O_WCONST {
            let off = self.cr.mdef(i);
            for k in 0..t.b {
                let w = self.cr.b().words[(t.a + k) as usize];
                let r = ast::pick(w == 0, a::ZR as u8, a::IP0 as u8);
                if w != 0 {
                    self.mov_imm(r, w, true);
                }
                self.mem(a::M_X, false, r, a::SP, off + 8 * k as i64);
            }
            return true;
        }
        if op == O_SLOTADDR {
            let rd = self.def(i);
            if self.cr.salias[t.a as usize] != NONE {
                let (b, o) = self.slot_mem(t.a, 0);
                if o == 0 && b != a::SP && b != a::FP {
                    self.emit(a::mov_reg(true, rd, b));
                } else {
                    self.add_off(rd, b, o);
                }
            } else {
                self.add_off(rd, a::SP, self.cr.slot_off[t.a as usize]);
            }
            return true;
        }
        if op == O_SYMADDR && !self.cr.tls_sym(t.a) {
            let rd = self.def(i);
            self.sym_addr(rd, t.a, t.b as i32);
            return true;
        }
        if op == O_SYMADDR {
            place::evict(self, 0);
            self.cr.lock |= bit(0);
            self.sym_addr(0, t.a, t.b as i32);
            let x = self.cr.vx(i);
            if self.cr.homed(x) {
                let rd = self.def(i);
                self.emit(a::mov_reg(true, rd, 0));
            } else {
                self.cr.bind(x, 0);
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
        if op == O_BITREV {
            let bits = type_bits(t.ty, self.cr.ptr);
            let r = self.reg(t.a) as u32;
            let rd = self.def_step(i) as u32;
            self.emit(a::dp1(bits == 64, a::DP1_RBIT, rd, r));
            if bits < 32 {
                self.emit(a::lsr_imm(false, rd, rd, 32 - bits));
            }
            self.cr.va.index_mut(i as usize).clean = bits < 64;
            return true;
        }
        if op == O_BSWAP {
            let bits = type_bits(t.ty, self.cr.ptr);
            let r = self.reg(t.a) as u32;
            let rd = self.def_step(i) as u32;
            let opc = ast::pick(bits == 16, a::DP1_REV16, ast::pick(bits == 32, a::DP1_REV32, a::DP1_REV64));
            self.emit(a::dp1(bits == 64, opc, rd, r));
            return true;
        }
        if op == O_FCMP {
            if !self.cr.lv.pfold[i as usize] {
                assert(!is_vec(self.cr.vt(t.a)), "a64gen: a vector comparison the verifier rejects");
                let d = self.cr.vt(t.a) == T_F64;
                let ra = self.reg(t.a);
                if self.fzero(t.b) {
                    self.emit(a::fcmp_zero(d, ra - V0));
                } else {
                    let rb = self.reg(t.b);
                    self.emit(a::fcmp(d, ra - V0, rb - V0));
                }
                let mut c2: u32 = NONE;
                let c = fcond(t.aux, &mut c2);
                self.cond_value(i, c, c2);
            }
            return true;
        }
        if op == O_FMA {
            let (ra, rb, rc) = (self.reg(t.a), self.reg(t.b), self.reg(t.c));
            let rd = self.def_step(i);
            self.emit(a::fmadd(t.ty == T_F64, false, rd - V0, ra - V0, rb - V0, rc - V0));
            return true;
        }
        if op == O_MULHU || op == O_MULHS {
            if is_vec(t.ty) {
                self.vec_mulh(i, t);
                return true;
            }
            let bits = type_bits(t.ty, self.cr.ptr);
            let sgn = op == O_MULHS;
            if bits == 64 {
                let (ra, rb) = (self.reg(t.a), self.reg(t.b));
                let rd = self.def_step(i);
                self.emit(a::mulh(sgn, rd, ra, rb));
                return true;
            }
            let ra = if bits == 32 {
                self.reg(t.a)
            } else {
                self.ext(t.a, sgn, bits)
            };
            let rb = if bits == 32 {
                self.reg(t.b)
            } else {
                self.ext(t.b, sgn, bits)
            };
            let rd = self.def_step(i);
            self.emit(a::mull(sgn, rd, ra, rb));
            self.emit(ast::pick(sgn, a::asr_imm(true, rd, rd, bits), a::lsr_imm(true, rd, rd, bits)));
            return true;
        }
        if op >= O_FADD && op <= O_FNEG || op == O_FSQRT {
            if is_vec(t.ty) {
                return self.vec_arith(i, t);
            }
            let d = t.ty == T_F64;
            if self.lane_pair(t) {
                let rv = self.vec_use(self.cr.b().insts[t.a as usize].a, V0 + 30);
                let rd = self.def_step(i);
                self.emit(0x7E30D800 | a::on(d, 1u32 << 22) | (rv - V0) as u32 << 5 | (rd - V0) as u32);
                return true;
            }
            let ra = self.reg(t.a);
            if op == O_FNEG || op == O_FSQRT {
                let rd = self.def_step(i);
                self.emit(
                    a::fp1(d, a::on(op == O_FNEG, a::FP_NEG) | a::on(op == O_FSQRT, a::FP_SQRT), rd - V0, ra - V0),
                );
                return true;
            }
            let rb = self.reg(t.b);
            let rd = self.def_step(i);
            let f = switch op {
                ir::O_FADD => a::FP_ADD,
                ir::O_FSUB => a::FP_SUB,
                ir::O_FMUL => a::FP_MUL,
                _ => a::FP_DIV,
            };
            self.emit(
                ast::pick(
                    self.hform[i as usize],
                    a::fp2_h(f, rd - V0, ra - V0, rb - V0),
                    a::fp2(d, f, rd - V0, ra - V0, rb - V0),
                ),
            );
            return true;
        }
        if op >= O_SEXT && op <= O_INTTOPTR {
            return self.convert(i, t);
        }
        if op >= O_ALOAD && op <= O_FENCE {
            return self.atomic(i, t);
        }
        if op == O_VASTART {
            let ra = self.reg(t.a);
            self.add_off(a::IP0 as u8, a::FP, 16 + (self.cr.self_lay.named_bytes + 7 & ~7u32) as i64);
            self.mem(a::M_X, false, a::IP0 as u8, ra, 0);
            if self.va_save != NONE {
                self.add_off(a::IP0 as u8, a::SP, self.va_save + 64);
                self.mem(a::M_X, false, a::IP0 as u8, ra, 8);
                self.add_off(a::IP0 as u8, a::SP, self.va_save + 192);
                self.mem(a::M_X, false, a::IP0 as u8, ra, 16);
                self.mov_imm(a::IP0 as u8, (-8 * (8 - self.cr.self_lay.named_gp as i64)) as u64, false);
                self.mem(a::M_W, false, a::IP0 as u8, ra, 24);
                self.mov_imm(a::IP0 as u8, (-16 * (8 - self.cr.self_lay.named_vr as i64)) as u64, false);
                self.mem(a::M_W, false, a::IP0 as u8, ra, 28);
            }
            return true;
        }
        if op == O_ASM {
            self.pv = VNONE;
            self.pa = VNONE;
            return self.asm_inst(i, t);
        }
        return switch op {
            ir::O_SPLAT => {
                self.splat(i, t);
                true
            },
            ir::O_VCMP => {
                if !self.cr.lv.pfold[i as usize] {
                    self.vcmp(i, t);
                }
                true
            },
            ir::O_VSEL => {
                self.vsel(i, t);
                true
            },
            ir::O_VUNZIP => {
                self.vunzip(i, t);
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
                if !self.cr.lv.pfold[i as usize] {
                    self.vmulw(i, t);
                }
                true
            },
            ir::O_VZIPLO | ir::O_VZIPHI => {
                if !self.cr.lv.pfold[i as usize] {
                    self.vzip(i, t);
                }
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
            ir::O_ICMP => self.icmp(i, t),
            ir::O_PTRADD => self.ptradd(i, t),
            ir::O_LOAD => {
                let s = self.code.len() as u32;
                let ok = self.load(i, t);
                if (t.aux & MEM_VOLATILE) != 0 && self.code.len() as u32 > s {
                    self.vol_ranges.push(s as u64 << 32 | self.code.len() as u64);
                }
                ok
            },
            ir::O_STORE => {
                let s = self.code.len() as u32;
                let ok = self.store(t);
                if (t.aux & MEM_VOLATILE) != 0 && self.code.len() as u32 > s {
                    self.vol_ranges.push(s as u64 << 32 | self.code.len() as u64);
                }
                ok
            },
            ir::O_MEMCPY | ir::O_MEMSET => self.mem_block(i, t),
            ir::O_SELECT => self.select_op(i, t),
            ir::O_CALL | ir::O_CALLIND => self.call(i, t),
            ir::O_VOP => self.vop(i, t),
            ir::O_VAARG => self.va_arg(i, t),
            ir::O_SYS => self.sys(i, t),
            _ => self.cr.refuse("an instruction the arm64 generator does not compile"),
        };
    }

    fn tmp(self: &mut Self, vreg: bool) u8 {
        let r = self.alloc(vreg);
        self.cr.tmps |= bit(r);
        let mut k: usize = 0;
        while k < self.cr.remat.len() {
            if (self.cr.remat[k] & 0xFF) as u8 == r {
                let _ = self.cr.remat.swap_remove(k);
            } else {
                k += 1;
            }
        }
        return r;
    }

    fn need(self: &mut Self, i: u32) u32 {
        let pins = if i == self.cr.b().blocks[0].start {
            self.entry_pins()
        } else {
            0u32
        };
        return self.own_need(i) + pins;
    }

    fn remat_inst(self: &Self, v: Value) bool {
        return lv::remat_inst(self.cr.p(), self.cr.b(), v);
    }

    fn keeps_saved(self: &mut Self, i: u32) bool {
        let t = self.cr.b().insts[i as usize];
        let clob = self.inst_clob(i, t);
        let m = self.cr.held & self.cr.fixed_busy & (self.xscr_leaf() | vscr() | 0xFFu64 << 32 | vfix()) & clob;
        return gc::keeps_saved(&mut self.cr, i, m, vfix() & clob, 8);
    }

    fn save_scratch(self: &mut Self, i: u32) usize {
        let all = self.cr.rarec[i as usize];
        if !all && (self.cr.cpre[i as usize + 1] == self.cr.cpre[i as usize] || self.cr.lv.seg_past.len() == 0) {
            return 0;
        }
        let t = self.cr.b().insts[i as usize];
        let clob = self.inst_clob(i, t);
        let m = self.cr.held & self.cr.fixed_busy & (self.xscr_leaf() | vscr() | 0xFFu64 << 32 | ast::pick(
            all,
            vfix(),
            0u64,
        )) & clob;
        let nx = gc::save_scratch_collect(self, i, m, 0, all);
        let n = self.cr.csave.len();
        if n != 0 {
            let nv = n as u32 - nx;
            self.cssize = if nv == 0 {
                8 * nx
            } else {
                (8 * nx + 15 & ~15u32) + 16 * nv
            };
            self.csoff = self.cr.slot_alloc(self.cssize, ast::pick(nv == 0, 8u32, 16u32));
            self.scratch_run(false, nx);
        }
        return n + self.cr.crel_r.len();
    }

    fn restore_scratch(self: &mut Self, n: usize) {
        if n == 0 {
            return;
        }
        let ns = self.cr.csave.len();
        if ns != 0 {
            let mut nx: u32 = 0;
            for k in 0..ns {
                nx += (self.cr.csave[k] < V0) as u32;
            }
            self.scratch_run(true, nx);
            self.cr.free_slots.push(self.cssize as u64 << 32 | (self.csoff as u32) as u64);
            self.cr.csave.truncate(0);
            self.cr.csown.truncate(0);
        }
        gc::restore_reloaded(self);
    }

    fn cold_text(self: &Self) str<'static> {
        return ast::pick(self.elf, ".text.unlikely", "__TEXT,__text_cold");
    }

    fn switch_term(self: &mut Self, t: Inst) {
        let b = self.cr.b();
        let ty = self.cr.vt(t.a);
        let bits = type_bits(ty, self.cr.ptr);
        let sf = bits == 64;
        let r = if bits < 32 {
            self.ext(t.a, false, bits)
        } else {
            self.reg(t.a)
        } as u32;
        place::spill_live_out(self);
        if self.lookup(t, r, bits) || self.jump_table(t, r, bits) {
            return;
        }
        let n = t.aux as u32;
        let mut stubs = Vector::<u64>::new();
        let d = b.switch_edge(t, n);
        let mut last = NONE;
        let mut zt = gc::BTest { kind: T_CC, cc: a::EQ, reg: 0 };
        for k in 0..n {
            let e = b.switch_edge(t, k);
            if b.edge_nargs(e) == 0 && b.edge_nargs(d) == 0 && b.edge_target(e) == b.edge_target(d) {
                continue;
            }
            last = e;
            let mut c = b.words[(t.b + k) as usize];
            if bits < 64 {
                c &= (1u64 << bits as u64) - 1;
            }
            zt = gc::BTest { kind: T_CC, cc: a::EQ, reg: 0 };
            let plain = b.edge_nargs(e) == 0 && !self.cr.seg_enters(e);
            if c == 0 && plain {
                zt = gc::BTest { kind: T_CBZ, cc: ast::pick(sf, 64, 32), reg: r };
                self.cbranch(zt, b.edge_target(e));
                continue;
            }
            if c < 4096 {
                self.emit(a::cmp_imm(sf, r, c as u32));
            } else {
                self.mov_imm(a::IP0 as u8, c, sf);
                self.emit(a::addsub_reg(sf, 1, true, a::ZR, r, a::IP0, 0, 0));
            }
            if plain {
                self.cbranch(gc::BTest { kind: T_CC, cc: a::EQ, reg: 0 }, b.edge_target(e));
            } else {
                stubs.push(self.code.len() as u64 << 32 | e as u64);
                self.emit(a::bcond(a::EQ, 0));
            }
        }
        if last != NONE && stubs.len() == 0 && !self.far && self.cr.next_is(b.edge_target(last)) && b.edge_nargs(last) == 0 && !self.cr.moves_needed(
            d,
        ) {
            let _ = self.code.pop();
            let _ = self.cr.fix.pop();
            self.cbranch(invert_test(zt), b.edge_target(d));
            return;
        }
        gc::switch_stubs(self, d, &stubs);
    }

    fn forget_caller_saved(self: &mut Self) {
        let m = self.cr.held & ~(XFIX | vfix() & ~self.vcs_tmp) & self.cr.clob & ~self.lreg;
        self.cr.forget_regs(m);
    }

    fn spill_around_call(self: &mut Self, keep: &Vector<u32>, back: bool) {
        let m = self.cr.held & ~(XFIX | vfix() & ~self.vcs_tmp) & self.cr.clob & ~self.lreg;
        place::spill_around_call(self, m, keep, back);
    }

    fn relay_result(self: &mut Self, i: u32) {
        gc::relay_result(self, i, true);
    }

    fn entry_flush(self: &mut Self, k: u32) {
        let base = self.code.len() as u32;
        let ne = self.cr.efix.len();
        if ne != 0 && (self.cr.efix[ne - 1] >> 32) as usize + 1 == self.ecode.len() && self.cr.efix[ne - 1] as u32 == k {
            let _ = self.cr.efix.pop();
            let _ = self.ecode.pop();
        }
        self.cr.entry_flush_meta(base);
        self.code.extend_copy(&self.ecode);
    }

    fn gp_arg_x(self: &Self, k: u32) u8 {
        return k as u8;
    }

    fn elide_jump_x(self: &mut Self, q: u32, k: u32) {
        let n = self.code.len() as u32;
        let nf = self.cr.fix.len();
        if n == 0 || nf == 0 || self.cr.stubbing || self.last_goto != n || self.landed == n || self.code[n as usize - 1] != a::b(
            0,
        ) {
            return;
        }
        if self.cr.shrink && (q != 0 && self.cr.lv.after[k as usize] != self.cr.lv.after[self.cr.lv.order[q as usize - 1] as usize] || self.cr.fat != NONE && n - 1 < self.cr.fat == self.cr.lv.after[k as usize]) {
            return;
        }
        if self.cr.fix[nf - 1] != ((n - 1) as u64 << 32 | k as u64) {
            return;
        }
        let _ = self.code.pop();
        let _ = self.cr.fix.pop();
        self.last_goto = NONE;
        self.cr.shift_tail(q, n, n - 1);
        self.reset_track();
    }

    fn block_enter_x(self: &mut Self, k: u32) {
        let b = self.cr.b();
        let mut keep = self.cr.lv.continues(b, self.cr.pos) && !(self.cr.pos == 0 && self.cr.lv.npred[k as usize] != 0);
        if keep && self.cr.pos != 0 {
            let prev_at = self.cr.blk_at[self.cr.lv.order[self.cr.pos as usize - 1] as usize];
            let mut fi = self.cr.fix.len();
            while fi != 0 {
                fi -= 1;
                let f = self.cr.fix[fi];
                if (f >> 32) as u32 < prev_at {
                    break;
                }
                if (f & 0xFFFFFFFF) as u32 == k {
                    keep = false;
                    break;
                }
            }
        }
        if !keep {
            self.reset_track();
        } else {
            self.track_pos = self.cr.pos;
        }
        if k != 0 {
            let bk = b.blocks[k as usize];
            let ni = b.insts.len() as u32;
            for q in 0..bk.param_len as u32 {
                let px = ni + bk.param_start + q;
                if self.cr.va[px as usize].reg != NOREG && self.cr.lv.param_zero_above(b, px) {
                    self.cr.va.index_mut(px as usize).clean = true;
                }
            }
        }
        self.pv = VNONE;
        self.pa = VNONE;
        let zk = if k as usize < self.zin.len() {
            self.zin[k as usize]
        } else {
            0
        };
        self.zreg = if zk == 0 {
            NOREG
        } else {
            (zk - 1 & 255) as u8
        };
        self.zwide = zk > 256;
        self.zat = self.code.len() as u32;
        self.sub_rng = [0; 4];
        self.sub_rng_k = 0;
    }

    fn skip_inst_x(self: &mut Self, i: u32) bool {
        if self.paired != NONE && i <= self.paired {
            if i == self.paired {
                self.paired = NONE;
            }
            return true;
        }
        let mut took = false;
        for q in 0..self.stepped.len() {
            took = took || self.stepped[q] == i;
        }
        if took {
            self.stepped.retain(|j: &u32| *j != i);
            return true;
        }
        return false;
    }

    fn mov_imm_32_x(self: &mut Self, r: u8, v: u64) {
        self.mov_imm(r, v, false);
    }

    fn ext_reg_x(self: &mut Self, signed: bool, bits: u32, dst: u8, src: u8) {
        if signed {
            self.emit(a::sxt(false, dst, src, bits));
        } else {
            self.emit(a::uxt(dst, src, bits));
        }
    }

    fn part_mem_x(self: &mut Self, load: bool, pa: ab::Part, base: u8, off: i64) {
        if pa.v {
            let m = ast::pick(pa.size == 4, a::M_VS, ast::pick(pa.size == 8, a::M_VD, a::M_VQ));
            self.mem(m, load, V0 + pa.reg, base, off);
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
        let (b, o) = self.addr(v, off);
        return (b as u8, o);
    }

    fn load_at_x(self: &mut Self, ty: u8, dst: u8, base: u8, off: i64) {
        self.mem(mkind(ty, true), true, dst, base, off);
    }

    fn store_at_x(self: &mut Self, ty: u8, src: u8, base: u8, off: i64) {
        self.mem(mkind(ty, false), false, src, base, off);
    }

    fn save_slot_x(self: &mut Self, r: u8, off: i64, store: bool) {
        self.mem(ast::pick(r >= V0, a::M_VQ, a::M_X), !store, r, a::SP, off);
    }

    fn lea_sp_x(self: &mut Self, dst: u8, off: i64) {
        self.add_off(dst, a::SP, off);
    }

    fn land_stub_x(self: &mut Self, pos: u32) {
        self.here(pos);
    }

    fn call_sym_x(self: &mut Self, name: str) {
        let os = self.cr.obj().sym(name);
        self.reloc(a::R_BRANCH26, os, 0);
        self.emit(a::bl(0));
    }

    fn ret_span_hi_x(self: &mut Self, _q: u32, _v: Value) {}

    fn kept_low_x(self: &Self, r: u8, x: u32) bool {
        return self.kept_low(r, x);
    }

    fn block_aux_x(self: &Self, i: u32) bool {
        return self.wide(i);
    }

    fn swap_ecode_x(self: &mut Self, enter: bool) u32 {
        if enter {
            let p = self.ecode.len() as u32;
            self.ec_save = (self.zat, self.cr.arr_at, self.landed);
            self.zat = NONE;
            self.cr.arr_at = NONE;
            self.landed = NONE;
            self.last_goto = NONE;
            let code = replace(&mut self.code, replace(&mut self.ecode, Vector::<u32>::new()));
            self.ecode = code;
            return p;
        }
        let ecode = replace(&mut self.code, replace(&mut self.ecode, Vector::<u32>::new()));
        self.ecode = ecode;
        self.zat = self.ec_save.0;
        self.cr.arr_at = self.ec_save.1;
        self.landed = self.ec_save.2;
        return 0;
    }

    fn span_join_x(self: &mut Self, r0: u8, r1: u8) {
        self.emit(0x6E180400 | r1 as u32 << 5 | r0 as u32);
    }

    fn pin_part_x(self: &mut Self, _p: u32, _r: u8) {}

    fn pass_blocked_x(self: &Self, start: u32, i: u32) bool {
        let b = self.cr.b();
        for q in start..i {
            if b.insts[q as usize].op == O_SYMADDR && !self.remat_inst(q) {
                return true;
            }
        }
        return false;
    }

    fn invert_btest_x(self: &Self, t: gc::BTest) gc::BTest {
        return invert_test(t);
    }

    fn cbranch_x(self: &mut Self, t: gc::BTest, k: u32) {
        self.cbranch(t, k);
    }

    fn branch_over_x(self: &mut Self, t: gc::BTest, k: u32, e: u32) {
        self.branch_over(t, k, e);
    }

    fn branch_both_x(self: &mut Self, t: gc::BTest, tt: u32, tf: u32, et: u32, ef: u32) {
        if t.kind == T_CC {
            self.adjoin();
        }
        let w = self.code.len() as u32;
        self.emit_test(t);
        self.edge_moves(ef);
        if self.code.len() as u32 == w + 1 {
            let _ = self.code.pop();
            self.cbranch(invert_test(t), tf);
        } else {
            self.goto(tf, true);
            self.here(w);
        }
        self.edge_moves(et);
        self.goto(tt, false);
    }

    fn keeps_test_x(self: &Self, t: gc::BTest, e: u32) bool {
        return self.keeps_test(t, e);
    }

    fn early_moves_x(self: &Self, t: gc::BTest, e: u32, o: u32) bool {
        return self.early_moves(t, e, o);
    }

    fn early_ok_x(self: &Self, t: gc::BTest, e: u32, o: u32) bool {
        return self.early_ok(t, e, o);
    }

    fn moves_before_x(self: &mut Self, t: gc::BTest, e: u32) {
        self.moves_before(t, e);
    }

    fn note_zero_x(self: &mut Self, t: gc::BTest, tt: u32, tf: u32, mt: bool, mf: bool) {
        if t.kind == T_CBZ || t.kind == T_CBNZ {
            let (zt, zm) = if t.kind == T_CBZ {
                (tt, mt)
            } else {
                (tf, mf)
            };
            let b = self.cr.b();
            if !zm && zt < b.blocks.len() as u32 && self.cr.lv.npred[zt as usize] == 1 && b.blocks[zt as usize].param_len == 0 {
                self.zin[zt as usize] = t.reg + 1 + ast::pick(t.cc == 64, 256u32, 0);
            }
        }
    }

    fn branch_cond_x(self: &mut Self, t: Inst) gc::BTest {
        return self.cond_test(self.cr.vx(t.a), t.a);
    }

    fn branch_conj_x(self: &mut Self, _t: Inst) bool {
        return false;
    }

    fn ret_vreg_x(self: &mut Self, t: Inst, pa: ab::Part) {
        let ra = self.cr.va[self.cr.vx(t.a) as usize].reg;
        if ra == NOREG {
            self.materialize(t.a, V0 + pa.reg);
        } else if ra != V0 + pa.reg {
            self.emit(a::vmov(pa.size == 16, pa.reg, ra - V0));
        }
    }

    fn ret_scalar_x(self: &mut Self, t: Inst, rt: u32, r: u8) {
        let ty = self.cr.vt(t.a);
        if ty == T_I8 || ty == T_I16 {
            let signed = (rt & SIG_SEXT) != 0;
            let ac = self.cr.arrived_ext(t.a, false);
            let cz = !signed && (ac || self.cr.is_clean_z(t.a, false));
            if cz {
                let x = self.cr.vx(t.a);
                let va = self.cr.va[x as usize];
                if va.reg != NOREG && va.reg < V0 && !va.clean && !self.cr.narrow(t.a) {
                    if r != va.reg {
                        self.emit(a::mov_reg(false, r, va.reg));
                    }
                    return;
                }
            }
            gc::materialize_ext(self, t.a, r, signed, type_bits(ty, self.cr.ptr), ac);
        } else {
            self.materialize(t.a, r);
        }
    }

    fn ret_sret_x(self: &mut Self, t: Inst, _rt: u32) {
        if self.cr.sret_off >= 0 && t.a != self.cr.ret_load {
            let p = self.tmp(false);
            self.mem(a::M_X, true, p, a::SP, self.cr.sret_off);
            let (base, off) = self.mloc(t.a);
            self.copy_mem(p, 0, base, off, type_bytes(self.cr.vt(t.a), self.cr.ptr));
        }
    }

    fn emit_epi_jump_x(self: &mut Self) {
        self.cr.epi.push(self.code.len() as u32);
        self.emit(a::b(0));
    }

    fn panic_x(self: &mut Self, t: Inst, m: str) {
        if t.b == VNONE {
            self.panic_text(m);
        } else {
            let r = self.reg(t.b) as u32;
            self.ctz64(0, r);
            self.lane_panic_call(m);
        }
    }

    fn trap_x(self: &mut Self) {
        self.emit(a::brk(1));
    }

    fn tick_emit_x(self: &mut Self, th: u32, both: bool, i: u32) {
        self.reloc(a::R_BRANCH26, th, 0);
        self.emit(a::bl(0));
        if both {
            self.stepped.push(i + 1);
        }
    }

    fn tick_move_x(self: &mut Self, rd: u8, first: bool) {
        self.emit(a::mov_reg(false, rd, ast::pick(first, a::IP1, a::IP0)));
    }

    fn tick_test_x(self: &mut Self, cmp_inst: u32, eq: bool) {
        self.emit(a::cmp_imm(false, a::IP0, 0));
        self.cr.cond = Cond { inst: cmp_inst, cc: ast::pick(eq, a::EQ, a::NE) };
        self.stepped.push(cmp_inst);
    }

    fn shrink_inst_x(self: &Self, i: u32, t: Inst) bool {
        let b = self.cr.b();
        return (Gen::clobbers(b, t) || t.op == O_VOP && !lv::reduces(t) || t.op == O_PANIC) && !(self.cr.tail_ok && (self.cr.mem_tail_shape(
            i,
            t,
        ) || self.cr.call_tail_shape(i, t)));
    }

    fn asm_emit_x(self: &mut Self, text: str) bool {
        let mut rels = Vector::<asmr::InlRel>::new();
        let mut e = String::new();
        if !asmr::Asm::inline_a64(text, self.apple, &mut self.code, &mut rels, &mut e) {
            self.cr.err.format_into("inline assembly: {}", e.as_str());
            return false;
        }
        for k in 0..rels.len() {
            let sym = self.cr.obj().sym(&rels[k].name);
            self.cr.rels.push(CRel { at: rels[k].at, kind: rels[k].kind, sym: sym, addend: rels[k].addend });
        }
        return true;
    }

    fn emit_naked_obj_x(self: &mut Self, sec: u8, k2: u32, fl: u8) {
        let o = self.cr.obj();
        let at = o.define(k2, sec, 2, self.code.len() as u64 * 4, fl);
        o.put_words(sec, &self.code);
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            o.reloc(sec, r.kind, at as u32 + r.at * 4, r.sym, r.addend);
        }
    }

    fn sib_extra_ok_x(self: &Self, _i: u32, t: Inst, k: u32, v: Value, mine: bool) bool {
        let kd = self.cr.lay.locs[k as usize].kind;
        if (self.cr.b().pool[(t.b + 3 + k) as usize] & AGG) != 0 {
            return self.cr.va[self.cr.vx(v) as usize].home == H_PASSED || kd == ab::L_REF_REG && !mine;
        }
        return kd == ab::L_REG;
    }

    fn sib_post_x(self: &Self, _t: Inst) bool {
        return true;
    }

    fn chain_step_clob_x(self: &Self, t: Inst, tpl: str, _names: &mut u64) bool {
        return !(tpl.len() == 0 && Gen::clobbers(self.cr.b(), t));
    }

    fn chain_reg_ok_x(self: &Self, _i: u32, r: u8, _names: u64) bool {
        return (vscr() & bit(r)) != 0;
    }

    fn call_vren_step_x(self: &mut Self, i: u32, x: u32, _vr: u8) (bool, u32) {
        let px = self.step_param(i);
        return (px == x, px);
    }

    fn call_vren_pick_x(self: &mut Self, i: u32, free: u64, taken: u64, src: (u32, u32)) (u8, u32, bool) {
        let csv = (free & vscr()) == 0 && self.loop_csv_free(taken);
        if free == 0 && !csv {
            return (NOREG, NONE, false);
        }
        let x = self.cr.vx(i);
        let mut f = NOREG;
        let mut st = NONE;
        if self.cr.lv.seg_val(x) {
            let s = self.cr.lv.seg_of(x, self.cr.lv.pos[self.cr.lv.def_blk[x as usize] as usize]);
            if s != NONE && src.0 != 99 && self.cr.seg_reg[s as usize] == V0 + src.1 as u8 {
                f = V0 + src.1 as u8;
            } else if s != NONE && (free & bit(self.cr.seg_reg[s as usize])) != 0 {
                f = self.seg_take(x);
            }
        }
        if f == NOREG {
            let px = self.chain_home(i);
            if px != NONE && (taken & bit(self.cr.va[px as usize].reg)) == 0 {
                f = self.cr.va[px as usize].reg;
                st = px;
            }
        }
        if f == NOREG && csv {
            f = self.loop_csv(taken);
        } else if f == NOREG {
            let high = free & vscr();
            f = ast::pick(high != 0, high, free).trailing_zeros() as u8;
        }
        return (f, st, false);
    }

    fn call_by_ref_x(self: &Self, _t: Inst, _k: u32) bool {
        return false;
    }

    fn call_arrived_x(self: &Self, x: u32, r: u8) bool {
        return self.arrived_in(x, r);
    }

    fn call_pin_reg_x(self: &Self, p: u32) u8 {
        let ps = self.cr.self_lay.parts[p as usize];
        return ps.reg + ast::pick(ps.v, V0, 0);
    }

    fn call_post_special_x(self: &mut Self, t: Inst, k: u32, v: Value, loc: ab::ALoc) bool {
        let agg = (self.cr.b().pool[(t.b + 3 + k) as usize] & AGG) != 0;
        if loc.kind == ab::L_REF_REG {
            self.ref_arg(v, agg, self.cr.lay.parts[loc.p0 as usize].reg);
            return true;
        }
        if loc.kind == ab::L_REG && agg && !self.cr.cmoved[k as usize] {
            let (fr, base, off) = self.cr.frame_addr(v, a::SP as u8, a::FP as u8, a::IP1 as u8);
            if !fr {
                self.materialize(v, a::IP1 as u8);
            }
            let mut q: u32 = 0;
            while q < loc.n as u32 {
                let p0 = self.cr.lay.parts[(loc.p0 + q) as usize];
                if q + 1 < loc.n as u32 {
                    let p1 = self.cr.lay.parts[(loc.p0 + q + 1) as usize];
                    let at = off + p0.off as i64;
                    if !p0.v && !p1.v && p0.size == 8 && p1.size == 8 && p1.off == p0.off + 8 && at % 8 == 0 && at >= -512 && at < 512 {
                        self.emit(a::ldstp(a::M_X, true, 2, p0.reg, p1.reg, base, at as i32));
                        q += 2;
                        continue;
                    }
                }
                self.part_mem_x(true, p0, base, off + p0.off);
                q += 1;
            }
            return true;
        }
        return false;
    }

    fn call_result_step_x(self: &mut Self, i: u32, _rres: u8, stepped: u32, _chained: bool) {
        let _ = self.step_into(self.cr.vx(i), stepped);
    }

    fn entry_param_step_x(self: &mut Self, k: u32) {
        self.arr &= ~self.arrives(k - 1);
    }

    fn entry_ref_vec_x(self: &mut Self, _x: u32, _t: u8, _r: u8) bool {
        return false;
    }

    fn entry_reg_x(self: &mut Self, x: u32, r: u8) {
        gc::entry_reg(self, x, r, true, 8);
    }

    fn plan_param_quiet_x(self: &Self, x: u32, k: u32, m: u64) (u64, u64) {
        if k >= 64 || m == 0 || (m & m - 1) != 0 || in_mem(self.cr.xty(x)) {
            return (0, 0);
        }
        return (ast::pick(self.quiet_param(x), 1u64 << k as u64, 0), ast::pick(self.quiet_warm(x), 1u64 << k as u64, 0));
    }

    fn plan_part_quiet_x(self: &mut Self, i: u32, r: u8) {
        if self.quiet_param(i) {
            self.cr.lv.part_quiet |= bit(r);
        }
    }
}

// The memory access kind of type `t` (`load`: an integer below 64 bits loads zero-extended).
const fn mkind(t: u8, _load: bool) u32 {
    if is_vec(t) {
        return ast::pick(type_bytes(t, 8) == 16, a::M_VQ, a::M_VD);
    }
    return switch t {
        ir::T_F32 => a::M_VS,
        ir::T_F64 => a::M_VD,
        ir::T_I8 => a::M_B,
        ir::T_I16 => a::M_H,
        ir::T_I32 => a::M_W,
        _ => a::M_X,
    };
}

// The instructions the flags `f` (`CPU_SCALAR`) save on instruction `t` of body `b`
// (`place::copy_levels`): LSE 3 on a read-modify-write or a compare-and-swap (one instruction for an
// exclusive load, the operation, an exclusive store and its retry branch), RCPC 1 on an acquire load (no
// instruction, a weaker order); CSSC 3 on a scalar count of set bits (CNT for a vector round trip of
// four), 1 on one of trailing zeros (CTZ for RBIT and CLZ). Its minimum, maximum and absolute value
// (`min_max`, `abs_select`) save one comparison each: none counted.
const fn copy_differs(_b: &Body, t: Inst, f: u32) u32 {
    if (f & CPU_LSE) != 0 && (t.op == O_ARMW || t.op == O_ACAS) {
        return 3;
    }
    if (f & CPU_RCPC) != 0 && t.op == O_ALOAD && (t.aux & 7) == MO_ACQUIRE {
        return 1;
    }
    if (f & CPU_CSSC) == 0 || is_vec(t.ty) {
        return 0;
    }
    return ast::pick(t.op == O_POPCNT, 3u32, (t.op == O_CTZ) as u32);
}

// ---- Functions ----

extend Gen {
    /// Compile the body of package function symbol `s` into the object. False (with `err`) when the
    /// body uses what the generator does not compile. A body whose code a run-time level's flags change
    /// (`place::copy_levels`, `copy_differs`: LSE and RCPC, CSSC) compiles once per such level, a local
    /// copy `<name>.l<k>` with the level's flags, then without them as `<name>.base`; a stub under the
    /// function's own name branches to the copy of the highest level the CPU has (`level_entry`), the
    /// arguments as the caller left them.
    pub(package) fn func(self: &mut Self, s: u32, local: bool) bool {
        let p = self.cr.p();
        let b = &p.bodies[p.syms[s as usize].def as usize];
        let mut lv = replace(&mut self.stub_levels, Vector::<u32>::new());
        place::copy_levels(p, b, copy_differs, &mut lv);
        if lv.len() == 0 {
            self.stub_levels = lv;
            return self.func_once(s, local);
        }
        let mut ok = true;
        for q in 0..lv.len() {
            self.cr.copy_k = lv[q];
            ok = ok && self.func_once(s, local);
        }
        self.cr.copy_k = 0;
        self.stub_levels = lv;
        if !ok {
            return false;
        }
        self.stub = true;
        let ok2 = self.func_once(s, local);
        self.stub = false;
        self.last_ipra = ~0u64;
        return ok2;
    }

    // The processor facts of the body compiling: its own, with a run-time copy's level flags.
    const fn cpu(self: &Self) Cpu {
        let p = self.cr.p();
        let c = p.cpu_of(self.cr.b());
        if self.cr.copy_k == 0 {
            return c;
        }
        return c.with_flags(p.copy_flags[self.cr.copy_k as usize - 1]);
    }

    fn func_once(self: &mut Self, s: u32, local: bool) bool {
        self.self_sym = s;
        self.last_ipra = ~0u64;
        self.cr.local = local;
        let p = self.cr.p();
        let ps = p.syms[s as usize];
        self.cold_fn = place::cold_abi(ps, p.spell(ps.name));
        self.cr.bp = &p.bodies[ps.def as usize];
        let b = self.cr.b();
        self.cr.lv.fold_max = 16;
        self.cr.lv.three = true;
        self.cr.lv.fold_ops = lv::FOLD_CMP | lv::FOLD_TST | lv::FOLD_MADD | lv::FOLD_UBFX | lv::FOLD_ROT | lv::FOLD_ROT_NARROW | lv::FOLD_CCMP | lv::FOLD_SHAMT | lv::FOLD_SHAMT_EXT | lv::FOLD_CSEL | lv::FOLD_MULL | lv::FOLD_SHOP | lv::FOLD_FCMP | lv::FOLD_NOT | lv::FOLD_XBFX | lv::FOLD_BFI | lv::FOLD_XIDX | lv::FOLD_VMLA | lv::FOLD_VWADD | lv::FOLD_VSHIMM_ALL | lv::FOLD_TRUNC | lv::FOLD_TRUNC_ONCE | lv::FOLD_ADC | lv::FOLD_PAIR | lv::FOLD_LANE | lv::FOLD_LANE0 | lv::FOLD_LANE_MUL | lv::FOLD_ZSHL | lv::FOLD_LANE_PAIR | lv::FOLD_XUSE | lv::FOLD_VIEW | lv::FOLD_FJOIN | lv::FOLD_LD3 | lv::FOLD_PRED | lv::FOLD_RMW | lv::FOLD_ANY | lv::FOLD_ANY_BITS;
        self.cr.lv.rmw_sym_inc = true;
        self.cr.lv.pred_all = self.cpu().vpred;
        self.cr.lv.ext_args = self.apple;
        self.cr.lv.lane_narrow = true;
        // A compilation again (`again`: without shrink-wrapping, or with far branches) keeps the relays, the
        // canary and the analysis of the body but its layout.
        if self.cr.again {
            self.cr.again = false;
            if !self.shrink_preset {
                self.cr.lv.after.truncate(0);
            }
        } else {
            self.shrink_preset = false;
            self.shrink_tries = 0;
            intrin::of_symbols(self.cr.p(), b, "aarch64", &mut self.cr.itpl);
            fill(&mut self.cr.lay_at, 2 * b.pool.len(), NONE);
            self.cr.nlay = 0;
            arg_relays(self);
            self.cr.prot = lver::protected(self.cr.p().protect, b);
            self.cr.opf = lv::op_flags(b);
            self.cr.lv.after.truncate(0);
            self.cr.lv.analyze(b);
        }
        self.pm = !b.naked && b.sig != NONE && place::preserve_most(self.cr.p(), s, b.pool[b.sig as usize + 1]);
        self.sc_wide_self = !b.naked && b.sig != NONE && place::sc_wide_ret(self.cr.p(), s, b.pool[b.sig as usize + 1]);
        if !b.naked {
            cc::classify(b, b.sig, self.cr.ptr, self.apple, self.cr.vregs, self.sc_wide_self, &mut self.cr.self_lay);
            if self.cr.self_lay.unknown {
                return self.cr.refuse("the signature passes an aggregate whose C class is unknown");
            }
            // Sibling calls leave the frame first: none with a canary to check, variadic arguments in it, or
            // the address of a slot or of an aggregate parameter that arrives in registers that may outlive
            // it. `shrinkable` reads it: a call that stays one needs the frame.
            place::held_params(b, &self.cr.self_lay, &mut self.cr.pheld);
            let allow_tail = self.cr.p().tail || b.tail_call;
            self.cr.tail_ok = allow_tail && !self.cr.prot && !self.dit_on() && (self.cr.opf & lv::OP_VASTART) == 0 && place::tail_candidate(
                b,
            ) && !lver::frame_escapes(self.cr.p(), b, &self.cr.pheld);
        }
        // The layout once shrink-wrapping chose the blocks it puts last (`shrinkable`, `after`), which made
        // it when it read the live ranges and chose none (`laid`).
        self.laid = false;
        self.cr.shrink = if self.shrink_preset {
            true
        } else {
            !self.pm && !self.cr.no_shrink && self.shrinkable()
        };
        self.warm_sp = false;
        self.ecode.truncate(0);
        if !self.laid {
            self.cr.lv.relayout(b);
        }
        // The entry's code (a variadic body's register save area) is the entry block's (`frame_use`).
        self.cr.pos = self.cr.lv.pos[0];
        gc::func_reset_phase(self, 64);
        fill(&mut self.zin, b.blocks.len(), 0);
        self.code.truncate(0);
        self.vol_ranges.truncate(0);
        self.no_ldp.truncate(0);
        self.cjt_hdr.truncate(0);
        self.cjt_meta.truncate(0);
        self.cjt_ent.truncate(0);
        self.noret_rels.truncate(0);
        self.const_rels.truncate(0);
        self.const_argm.truncate(0);
        self.call_at.truncate(0);
        self.call_rd.truncate(0);
        self.call_clob.truncate(0);
        self.landed = NONE;
        self.last_goto = NONE;
        self.used_fp_retaddr = false;
        self.outlined_lo = NONE;
        self.reset_track();
        fill(&mut self.cr.arrived, 9, NONE);
        self.vcs_tmp = 0;
        if b.naked {
            if b.sig != NONE && place::preserve_most(self.cr.p(), s, b.pool[b.sig as usize + 1]) {
                return self.cr.refuse("a naked function cannot be cold preserve-most");
            }
            return gc::naked(self, s);
        }
        self.frame_layout();
        if self.cr.shrink && self.cr.max_align > 16 {
            return self.unshrunk(s, local);
        }
        gc::pass_parts(self, Gen::clobbers, 0, 0);
        self.cr.bucket_ends();
        self.call_tables();
        self.half_forms();
        self.plan_homes();
        self.cr.seg_reset();
        if self.cr.shrink && self.cr.lv.homeless(&self.cr.want) {
            if self.shrink_tries < 1 && b.insts.len() as u32 <= lv::WARM_SIZE && place::shrink_expand_homeless(
                &mut self.cr,
                self.scr,
                ast::pick(self.scr == self.xscr_leaf() || self.scr == self.xscr_rare(), 12u32, 7u32) + self.elf as u32,
            ) {
                return self.reshrunk(s, local);
            }
            return self.unshrunk(s, local);
        }
        // Variadic arguments and an over-aligned frame are reached through x29; inline assembly may name it.
        // `O_RETADDR` reads `x30` directly when in the entry block before any call, and only forces a frame
        // when it falls back to `[x29, #8]` (`used_fp_retaddr`).
        self.frameless = self.cr.p().omit_fp && self.cr.max_align <= 16 && (self.cr.opf & (lv::OP_VASTART | lv::OP_ASM)) == 0;
        let mut stacked = false;
        for k in 0..self.cr.self_lay.locs.len() {
            let kd = self.cr.self_lay.locs[k].kind;
            stacked = stacked || kd == ab::L_STACK || kd == ab::L_REF_STACK;
        }
        // A try through sp fails on a frame that already holds slots or spills, or on a call that links
        // (`calls_before`): none is made then.
        self.sp_args = !self.pm && stacked && self.frameless && !self.no_sp_args && self.cr.canary < 0 && !self.cr.shrink && self.cr.spill_base + self.cr.spill_top == 0 && !self.links();
        self.frameless = self.frameless && (!stacked || self.sp_args);
        // The entry's code runs in the entry block, warm: its frame use fails the shrink-wrapped try.
        self.cr.pos = self.cr.lv.pos[0];
        self.cr.fixed_busy |= self.cr.lv.bmask[self.cr.pos as usize];
        if self.cr.err.len() != 0 || !self.entry() {
            return false;
        }
        if !gc::emit_blocks(self, 9, "a64gen: a register home outlives its value") {
            return false;
        }
        let warm_local = self.cr.spill_base + self.cr.spill_top + 15 & ~15u32;
        if self.cr.shrink && (self.cr.shrink_bad || self.warm_calls() || self.warm_sp && warm_local > 32768) {
            return self.unshrunk(s, local);
        }
        if self.sp_args && (self.cr.spill_base + self.cr.spill_top != 0 || self.cr.csr != 0 || self.used_fp_retaddr || self.calls_before(
            self.code.len() as u32,
        )) {
            return self.fp_args(s, local);
        }
        self.peephole();
        if self.cr.p().tail {
            self.mir_opt();
        }
        let was_wide = self.wide_jt;
        if self.finish(s) {
            return true;
        }
        if self.cr.err.len() != 0 {
            return false;
        }
        if self.wide_jt && !was_wide {
            self.cr.again = true;
            let ok = self.func_once(s, local);
            self.wide_jt = false;
            return ok;
        }
        if self.far {
            return false;
        }
        // A conditional branch out of range: once more, every one of them over a `B`.
        self.far = true;
        self.cr.again = true;
        let ok = self.func_once(s, local);
        self.far = false;
        return ok;
    }

    // Whether a call that returns, in a laid-out block, branches with a link (`BL`, `BLR`; `call_tables`'
    // `cret`, and a tick thunk's call): an intrinsic's does not, nor a sibling call's.
    fn links(self: &mut Self) bool {
        let b = self.cr.b();
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if !self.cr.cret[i] && self.cr.tick[i] == 0 || self.cr.lv.pos[self.cr.lv.def_blk[i] as usize] == NONE {
                continue;
            }
            if t.op == O_CALL && self.cr.intrinsic(t.a).len() == 0 || t.op == O_CALLIND && !gc::sib_shape(
                self,
                i as u32,
                t,
                false,
            ) {
                return true;
            }
        }
        return false;
    }

    // Function `s`, tried with its stack parameters read through sp, needs a frame: once more, through x29.
    fn fp_args(self: &mut Self, s: u32, local: bool) bool {
        self.no_sp_args = true;
        self.cr.again = true;
        let ok = self.func_once(s, local);
        self.no_sp_args = false;
        return ok;
    }

    // The base register of the stack parameters: sp in a body that keeps no frame (`sp_args`), else x29.
    const fn arg_base(self: &Self) u32 {
        return ast::pick(self.sp_args, a::SP, a::FP);
    }

    // Retry shrink-wrapping `s` with an expanded `cr.lv.after` set that absorbs homeless warm blocks.
    fn reshrunk(self: &mut Self, s: u32, local: bool) bool {
        let prev_preset = self.shrink_preset;
        self.shrink_tries += 1;
        self.shrink_preset = true;
        self.cr.again = true;
        let ok = self.func_once(s, local);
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
        let ok = self.func_once(s, local);
        self.cr.no_shrink = false;
        self.shrink_preset = prev_preset;
        return ok;
    }

    // Whether the body may set its frame up in some blocks alone (`shrink`): every call (one that does not
    // return too: it needs the frame's alignment) is in a rare block (`Live::rare`), or the frame on the
    // edges into those blocks costs less than one at the entry: those edges, and the edges back out of
    // those blocks for half, run at most half as often as the entry (`Live::frame_half`; a body of more
    // than WARM_SIZE instructions has at most WARM_CALLS calls outside rare blocks); or, with at most WARM_CALLS such calls, the values live past them are
    // saved around them (`Live::frame_pays`) or hold callee-saved registers there (`Live::frame_keeps`),
    // by the live ranges of a layout made here (`laid` when it stands); there is one, and the body reads
    // no return
    // address, variadic argument or inline assembly, runs no system operation, aligns no slot past 16
    // bytes and has no canary. Those blocks, and the rare blocks connected to one with a call by edges
    // between rare blocks, set the frame up: `Live::after`, which the layout puts after the others.
    fn shrinkable(self: &mut Self) bool {
        if self.dit_on() {
            return false;
        }
        let (ok, laid) = gc::shrinkable(self, 2, true, true);
        if laid {
            self.laid = true;
        }
        if !ok {
            return false;
        }
        // For large bodies above the small-body retry cap, reject early when stacked args require x29
        // in warm code; local slots, spills and sret are handled via CSR-only shrink-wrapping.
        let b = self.cr.b();
        if b.insts.len() > 256 {
            for k in 0..self.cr.self_lay.locs.len() {
                let kd = self.cr.self_lay.locs[k].kind;
                if kd == ab::L_STACK || kd == ab::L_REF_STACK {
                    self.cr.lv.after.truncate(0);
                    return false;
                }
            }
        }
        return true;
    }

    // Under `shrink`, a stack or frame address `base` (sp, x29) in a warm block, outside the framed-entry
    // moves (`entry_code`): x29 fails the try; sp switches to CSR-only shrink-wrap (`warm_sp`).
    const fn frame_use(self: &mut Self, base: u32) {
        if self.cr.shrink && !self.cr.framing && self.cr.pos as usize < self.cr.lv.order.len() && !self.cr.lv.after[self.cr.lv.order[self.cr.pos as usize] as usize] {
            if base == a::FP {
                self.cr.shrink_bad = true;
            } else if base == a::SP {
                self.warm_sp = true;
            }
        }
    }

    // Whether the warm code (the words before the first rare block) branches with a link (`BL`, `BLR`):
    // it would lose the return address its frame does not save.
    const fn warm_calls(self: &Self) bool {
        return self.calls_before(self.cr.rare_at(self.code.len() as u32));
    }

    // Whether a code word before `to` is a `BL` or a `BLR`.
    const fn calls_before(self: &Self, to: u32) bool {
        return self.calls_in(0, to);
    }

    // Whether a code word from `from` to `to` is a `BL` or a `BLR`.
    // p0 = comparison `c` of the vectors `v` and `w` of `n` lanes of 1 << `sz` bytes (`pred_mask`), or (`c`
    // C_COUNT) lane mask `v`'s nonzero lanes, under PTRUE p7 of those lanes.
    fn set_pred(self: &mut Self, c: u16, v: Value, w: Value, sz: u32, n: u32) {
        let rm = self.vec_use(v, V0 + 30) as u32 - V0 as u32;
        // PTRUE's patterns VL1 to VL8 are 1 to 8, VL16 is 9.
        self.emit(a::sve_ptrue(sz, 7, ast::pick(n <= 8, n, 9u32)));
        if c != C_COUNT {
            let rw = self.vec_use(w, V0 + 31) as u32 - V0 as u32;
            let (base, swap) = SVE_CMP[c as usize];
            self.emit(base | sz << 22 | ast::pick(swap, rm, rw) << 16 | 7u32 << 10 | ast::pick(swap, rw, rm) << 5);
        } else {
            self.emit(a::sve_cmpne_imm(sz, 0, 7, rm, 0));
        }
        self.pv = VNONE;
        self.psz = sz;
        self.pat = self.code.len() as u32;
        self.pc = c;
        self.pa = v;
        self.pb = w;
    }

    // Whether p0 holds lane mask `m` at element size `sz`: the comparison or the lane mask whose predicate
    // a masked access of the block set (`pv`, `pc`), no call between.
    const fn holds_pred(self: &Self, m: Value, sz: u32) bool {
        if self.pa == VNONE || self.psz != sz || self.calls_in(self.pat, self.code.len() as u32) {
            return false;
        }
        if self.pc == C_COUNT {
            return m == self.pa;
        }
        if (m & (VPARAM | VFLAG)) != 0 || m == VNONE {
            return false;
        }
        let t = self.cr.b().insts[m as usize];
        return t.op == O_VCMP && t.aux == self.pc && t.a == self.pa && t.b == self.pb;
    }

    const fn calls_in(self: &Self, from: u32, to: u32) bool {
        for w in from..to {
            let x = self.code[w as usize];
            if (x & 0xFC000000) == 0x94000000 || (x & 0xFFFFFC1F) == 0xD63F0000 {
                return true;
            }
        }
        return false;
    }

    // The outgoing argument area (the largest call's stack arguments), then the LIR slots; spills follow.
    fn frame_layout(self: &mut Self) {
        let b = self.cr.b();
        let mut a16 = Vector::<bool>::new();
        let (out_sz, mut at) = gc::frame_layout_scan(self, &mut a16, false, 0);
        self.out_size = out_sz;
        self.va_save = NONE;
        if !self.apple && (b.pool[b.sig as usize + 1] & SIG_VARIADIC) != 0 {
            // x0..x7 (64 bytes), then q0..q7 (128 bytes).
            at = at + 15 & ~15u32;
            self.va_save = at;
            at += 192;
        }
        at = place::frame_canary(&mut self.cr, at);
        self.dit = -1;
        if self.dit_on() {
            at = at + 7 & ~7u32;
            self.dit = at;
            at += 8;
        }
        self.cr.spill_base = at + 15 & ~15u32;
        self.cr.spill_top = 0;
    }

    // The entry block's parameters where the calling convention passes them.
    fn entry(self: &mut Self) bool {
        let b = self.cr.b();
        if self.cr.canary >= 0 {
            self.guard(a::IP0 as u8);
            self.mem(a::M_X, false, a::IP0 as u8, a::SP, self.cr.canary);
        }
        if self.dit >= 0 {
            let skip = self.dit_supported();
            self.emit(MRS_DIT_IP0);
            self.mem(a::M_X, false, a::IP0 as u8, a::SP, self.dit);
            self.emit(a::tbz(true, a::IP0, 24, 12));
            self.emit(MSR_DIT_1);
            self.emit(ISB);
            self.dit_patch(skip);
        }
        self.ret_stores();
        if self.va_save != NONE {
            for r in self.cr.self_lay.named_gp as u32..8 {
                self.mem(a::M_X, false, r as u8, a::SP, self.va_save + 8 * r);
            }
            for r in self.cr.self_lay.named_vr as u32..8 {
                self.mem(a::M_VQ, false, V0 + r as u8, a::SP, self.va_save + 64 + 16 * r);
            }
        }
        let np = b.pool[b.sig as usize];
        let ni = b.insts.len() as u32;
        let e0 = b.blocks[0].param_start;
        let mut pins: u64 = ast::pick(self.cr.self_lay.ret.kind == ab::L_SRET, bit(8), 0u64);
        for k in 0..np {
            pins |= self.arrives(k);
        }
        if self.scr != self.xscr_base() {
            self.cr.lock |= pins;
        } else {
            self.arr = pins;
        }
        gc::entry_params(self, true, ast::pick(self.sp_args, 0u32, 16u32), self.sp_args, Gen::clobbers);
        for k in 0..np {
            let x = ni + e0 + k;
            let t = self.cr.xty(x);
            let v = self.cr.va[x as usize];
            if is_int(t) && (t == T_I8 || t == T_I16) && v.reg != NOREG && v.reg < V0 && (v.home == H_NONE || v.home == H_FIXED) && self.loop_zext(
                VPARAM | e0 + k,
            ) {
                self.emit(a::uxt(v.reg, v.reg, type_bits(t, self.cr.ptr)));
                self.cr.va.index_mut(x as usize).clean = true;
            }
        }
        self.arr &= bit(8);
        let rt = b.pool[b.sig as usize + 2];
        if (rt & AGG) == 0 && self.cr.self_lay.ret.kind == ab::L_SRET {
            self.cr.sret_off = self.cr.slot_alloc(8, 8);
            self.mem(a::M_X, false, 8, a::SP, self.cr.sret_off);
        }
        gc::entry_ret_agg(self, 8);
        self.cr.init_slot_aliases(self.cr.sret_off >= 0, 16);
        self.cr.plan_clean_z(true);
        self.arr = 0;
        self.cr.lock = 0;
        self.cr.arr_at = if self.cr.lv.npred[0] == 0 {
            self.code.len() as u32
        } else {
            NONE
        };
        return true;
    }

    // The x and v registers parameter `k` of the signature arrives in.
    const fn arrives(self: &Self, k: u32) u64 {
        let loc = self.cr.self_lay.locs[k as usize];
        let mut m: u64 = 0;
        if loc.kind == ab::L_REG || loc.kind == ab::L_REF_REG {
            for q in 0..loc.n as u32 {
                let pa = self.cr.self_lay.parts[(loc.p0 + q) as usize];
                m |= bit(pa.reg + ast::pick(pa.v, V0, 0));
            }
        }
        return m;
    }

    // Whether an instruction of a loop reads value `v` zero-extended: compares it unsigned or for equality,
    // extends it, shifts it right logically or divides it unsigned.
    const fn loop_zext(self: &Self, v: Value) bool {
        let b = self.cr.b();
        for k in 0..b.blocks.len() {
            if self.cr.lv.inner[k] == NONE {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                let op = t.op;
                let reads = t.a == v || t.b == v && (op == O_ICMP || op == O_UDIV || op == O_UREM);
                if reads && (op == O_ICMP && (t.aux <= C_NE || t.aux >= C_ULT && t.aux <= C_UGE) || op == O_ZEXT || op == O_LSHR && t.a == v || op == O_UDIV || op == O_UREM) {
                    return true;
                }
            }
        }
        return false;
    }

    const fn arrived_in(self: &Self, x: u32, r: u8) bool {
        return r <= 8 && self.code.len() as u32 == self.cr.arr_at && self.cr.lv.def_blk[self.cr.cur as usize] == self.cr.arr_blk && self.cr.arrived[r as usize] == x;
    }

    // Copy `n` bytes from `sb` + `so` to `db` + `do` (registers or sp) through x16 and v30.
    fn copy_mem(self: &mut Self, db0: u32, do0: i64, sb0: u32, so0: i64, n: u32) {
        let mut db = db0;
        let mut do_ = do0;
        let mut sb = sb0;
        let mut so = so0;
        // Materialize base pointers into x16/x17 when a 32-byte copy's offset does not fit `ldp/stp q`
        // (e.g. > 1008 or 8-byte aligned), avoiding single-Q fallback and per-chunk `mov x17, #off`.
        if n >= 32 && n <= 1040 {
            let need_s = !qpair_fits(so) || !qpair_fits(so + (n - 32) as i64);
            let need_d = !qpair_fits(do_) || !qpair_fits(do_ + (n - 32) as i64);
            let s_small = so > -4096 && so < 4096;
            let d_small = do_ > -4096 && do_ < 4096;
            if need_s && need_d && sb != a::IP1 && db != a::IP0 && (db != a::IP1 || s_small && d_small) {
                self.add_off(a::IP0 as u8, sb, so);
                self.add_off(a::IP1 as u8, db, do_);
                sb = a::IP0;
                so = 0;
                db = a::IP1;
                do_ = 0;
            } else if need_s && db != a::IP0 && (sb != a::IP1 || s_small) && (db != a::IP1 || s_small) {
                self.add_off(a::IP0 as u8, sb, so);
                sb = a::IP0;
                so = 0;
            } else if need_d && sb != a::IP1 && (db != a::IP1 || d_small) {
                self.add_off(a::IP1 as u8, db, do_);
                db = a::IP1;
                do_ = 0;
            }
        }
        let mut at: u32 = 0;
        // Chunks of 32 (one LDP and one STP of q30 and q31, as clang's, where the pair forms reach both
        // offsets), 16, 8, 4, 2 and 1 bytes: at most n / 16 + 4 steps.
        while at < n {
            let left = n - at;
            if left >= 32 && qpair_fits(so + at as i64) && qpair_fits(do_ + at as i64) {
                self.frame_use(sb);
                self.frame_use(db);
                self.emit(a::ldstp(a::M_VQ, true, 2, 30, 31, sb, (so + at as i64) as i32));
                self.emit(a::ldstp(a::M_VQ, false, 2, 30, 31, db, (do_ + at as i64) as i32));
                at += 32;
                continue;
            }
            let step = chunk(left, 16);
            let m = if step == 16 {
                a::M_VQ
            } else if step == 8 {
                a::M_VD
            } else if step == 4 {
                a::M_VS
            } else if step == 2 {
                a::M_VH
            } else {
                a::M_VB
            };
            self.mem(m, true, V0 + 30, sb, so + at as i64);
            self.mem(m, false, V0 + 30, db, do_ + at as i64);
            at += step;
        }
    }

    // Store the low `n` (1 to 8) bytes of x register `r`; x16 holds the shifted pieces of an odd size.
    fn store_bytes(self: &mut Self, r: u8, base: u32, off: i64, n: u32) {
        if n == 1 || n == 2 || n == 4 || n == 8 {
            self.mem(size_kind(n), false, r, base, off);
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
            self.mem(size_kind(step), false, src, base, off + at as i64);
            at += step;
            if at < n {
                self.emit(a::lsr_imm(true, a::IP0, src, 8 * step));
                src = a::IP0 as u8;
            }
        }
    }

    // Load `n` (1 to 8) bytes into x register `r`, zero-extended; x16 holds the upper pieces of an odd
    // size.
    fn load_bytes(self: &mut Self, r: u8, base: u32, off: i64, n: u32) {
        if n == 1 || n == 2 || n == 4 || n == 8 {
            self.mem(size_kind(n), true, r, base, off);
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
                self.mem(size_kind(step), true, r, base, off);
            } else {
                self.mem(size_kind(step), true, a::IP0 as u8, base, off + at as i64);
                self.emit(a::logic_reg(true, 1, false, r, r, a::IP0, 0, 8 * at));
            }
            at += step;
        }
    }
}

// The access kind of an `n`-byte integer (1, 2, 4 or 8).
const fn size_kind(n: u32) u32 {
    return switch n {
        1 => a::M_B,
        2 => a::M_H,
        4 => a::M_W,
        _ => a::M_X,
    };
}

// ---- Instructions ----

// The arm64 condition of integer comparison `c`.
const fn icond(c: u16) u32 {
    let cc: [u32; 10] = [a::EQ, a::NE, a::LT, a::LE, a::GT, a::GE, a::LO, a::LS, a::HI, a::HS];
    return cc[(c as usize).min(9)];
}

// The arm64 condition of float comparison `c` after FCMP; a second one ORs in (`*c2`) for `one` and
// `ueq`, else NONE.
const fn fcond(c: u16, c2: &mut u32) u32 {
    *c2 = (switch c {
        ir::C_ONE => a::GT,
        ir::C_UEQ => a::VS,
        _ => NONE,
    });
    return switch c {
        ir::C_OEQ | ir::C_UEQ => a::EQ,
        ir::C_UNE => a::NE,
        ir::C_OLT | ir::C_ONE => a::MI,
        ir::C_OLE => a::LS,
        ir::C_OGT => a::GT,
        ir::C_OGE => a::GE,
        _ => a::VS,
    };
}

// Whether comparison `c` orders signed integers.
const fn signed_cond(c: u16) bool {
    return c >= C_SLT && c <= C_SGE;
}

extend Gen {
    // Store vector `v` to its home when its register holds what the home lacks.
    fn sync(self: &mut Self, v: Value) {
        if in_vreg(self.cr.vt(v)) {
            place::spill(self, self.cr.vx(v));
        }
    }

    // Where memory value `v` is: a base register and offset.
    fn mloc(self: &mut Self, v: Value) (u32, i64) {
        let (b, o) = gc::mloc(self, v);
        return (b as u32, o);
    }

    fn save_ip1(self: &mut Self, r: u32) u32 {
        if r != a::IP1 {
            return r;
        }
        self.emit(a::mov_reg(true, a::IP0, a::IP1));
        let p = self.tmp(false) as u32;
        self.emit(a::mov_reg(true, p, a::IP0));
        return p;
    }

    fn slot_mem(self: &mut Self, s: u32, off: i64) (u32, i64) {
        let x = self.cr.salias[s as usize];
        if x == place::SLOT_RET {
            self.mem(a::M_X, true, (a::IP0 + 1) as u8, a::SP, self.cr.sret_off);
            return (a::IP0 + 1, off);
        }
        let h = self.cr.sahome[s as usize];
        let o = ((h as u32) as i32) as i64;
        if (h >> 32) as u8 == H_REF {
            self.mem(a::M_X, true, (a::IP0 + 1) as u8, a::SP, o);
            return (a::IP0 + 1, off);
        }
        return (self.arg_base(), o + off);
    }

    // The address `v` + `off` as a base register and an offset: a slot or frame address folds in.
    fn addr(self: &mut Self, v: Value, off: i64) (u32, i64) {
        let ax = self.cr.vx(v);
        if ax as usize < self.cr.b().insts.len() && self.cr.va[ax as usize].home == H_REMAT && self.cr.va[ax as usize].reg == NOREG {
            let it = self.cr.b().insts[ax as usize];
            if it.op == O_SLOTADDR && self.cr.salias[it.a as usize] != NONE {
                return self.slot_mem(it.a, off);
            }
            if it.op == O_PTRADD {
                let br = self.cr.lv.seg_r[self.cr.lv.vseg[self.cr.vx(it.a) as usize] as usize];
                return (br, (it.c as i32) as i64 + off);
            }
        }
        let (fr, base, at) = self.cr.frame_addr(v, a::SP as u8, a::FP as u8, a::IP1 as u8);
        if fr {
            return (base as u32, at + off);
        }
        return (self.reg(v), off);
    }

    // Value `v` (an integer of `bits` bits, 8 or 16) in a register extended to 32 bits: a constant moved
    // in as its extension (`materialize_ext`).
    fn ext(self: &mut Self, v: Value, signed: bool, bits: u32) u8 {
        let mut k: u64 = 0;
        if self.cr.const_of(v, &mut k) {
            let d = self.tmp(false);
            let ac = self.cr.arrived_ext(v, false);
            gc::materialize_ext(self, v, d, signed, bits, ac);
            return d;
        }
        let s = self.cr.narrow_src(v);
        let r = self.reg(s);
        let x = self.cr.vx(v);
        let zclean = s == v && !signed && !self.cr.narrow(v) && self.track_ok() && r < 31 && self.tr.zbits[r as usize] != 0 && self.tr.zbits[r as usize] <= bits;
        let cz = !signed && self.cr.is_clean_z(v, false) && type_bits(self.cr.vt(v), self.cr.ptr) <= bits;
        if s == v && (!signed && self.cr.va[x as usize].clean && !self.cr.narrow(v) || self.cr.arrived_ext(v, signed)) || zclean || cz {
            return r;
        }
        // The value's own register, whose bits above the value's are no value: extended in place, once for
        // every reader after this one in this block (`z8_mask`/`z16_mask`), and function-wide (`va.clean`)
        // when all later readers come through here. Not a parameter that arrived sign-extended, which its
        // signed readers take as it is.
        let here = self.cr.lv.end[x as usize] == self.cr.pos || self.cr.va[x as usize].home == H_FIXED && self.cr.lv.def_blk[x as usize] == self.cr.lv.order[self.cr.pos as usize];
        if s == v && !signed && self.cr.va[x as usize].reg == r && !self.cr.arrived_ext(v, true) && !self.cr.narrow(v) {
            self.emit(a::uxt(r, r, bits));
            if here {
                self.cr.va.index_mut(x as usize).clean = true;
            }
            return r;
        }
        let d = self.tmp(false);
        if signed {
            self.emit(a::sxt(false, d, r, bits));
        } else {
            self.emit(a::uxt(d, r, bits));
        }
        return d;
    }

    // The result of comparison instruction `i` is condition `c` (or `c2`): left in the flags for the
    // next instruction, or set into the value's register.
    fn cond_value(self: &mut Self, i: u32, c: u32, c2: u32) {
        if c2 == NONE && self.cr.fusable(i, i) {
            self.cr.cond = Cond { inst: self.cr.vx(i), cc: c };
            return;
        }
        // Record the flag-setting instruction before `def_step`/`cset` so a later branch or select in
        // the same block reuses NZCV directly (`b.cond` instead of `cbz`/`cbnz` on the `cset` reg).
        if c2 == NONE && self.code.len() != 0 {
            self.tested(self.cr.vx(i), c);
        }
        // The compare read the operands: a dying one's register or a temporary (a constant it built) may take
        // the flag.
        self.cr.lock &= ~self.cr.tmps;
        self.cr.tmps = 0;
        let rd = self.def_step(i);
        self.emit(a::cset(false, rd, c));
        if c2 != NONE {
            self.emit(a::csel(false, 0, 1, rd, rd, a::ZR, a::invert(c2)));
        } else if self.cr.next_reads(i, i) {
            // The value has other uses; the branch or select after reads the flags all the same.
            self.cr.cond = Cond { inst: self.cr.vx(i), cc: c };
        }
        self.cr.va.index_mut(i as usize).clean = true;
    }

    fn icmp(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true; // each select or branch on it compares (`folded_cmp`)
        }
        let ty = self.cr.vt(t.a);
        assert(!is_vec(ty), "a64gen: a vector comparison the verifier rejects");
        if ty == T_I128 {
            return self.icmp128(i, t);
        }
        let c = self.compare(t);
        let direct = self.cmp_direct;
        self.cond_value(i, c, NONE);
        if self.cr.btest_x == self.cr.vx(i) {
            self.btest_cmp = direct;
        }
        return true;
    }

    // The flags of the comparison condition value `v` folds into its select or branch (`lv::FOLD_CMP`),
    // set here; NONE when it does not fold. A comparison an earlier select of the block made, with no
    // write of the flags since, is not made again.
    fn folded_cmp(self: &mut Self, v: Value) u32 {
        if (v & (VPARAM | VFLAG)) != 0 || !self.cr.lv.pfold[v as usize] {
            return NONE;
        }
        if self.cr.btest_x == self.cr.vx(v) && self.flags_kept(self.btest_at, self.btest_w) {
            return self.cr.btest_cc;
        }
        // Reuse hardware NZCV when an earlier `O_ICMP` already emitted `cmp` (SUBS XZR/WZR) on the
        // same SSA operands and nothing since wrote flags.
        let b = self.cr.b();
        if self.btest_cmp && self.cr.btest_x < b.insts.len() as u32 && self.cr.lv.conj[v as usize] == 0 && self.cr.lv.conj[self.cr.btest_x as usize] == 0 && self.flags_kept(
            self.btest_at,
            self.btest_w,
        ) {
            let is_cmp = (self.btest_w & 0x7F00001F) == 0x7100001F || (self.btest_w & 0x7F00001F) == 0x3100001F || (self.btest_w & 0x7FE0FC1F) == 0x6B00001F || (self.btest_w & 0x7FE0001F) == 0x6B20001F;
            let prev = b.insts[self.cr.btest_x as usize];
            let cur = b.insts[v as usize];
            if is_cmp && prev.op == O_ICMP && cur.op == O_ICMP && self.ext_use(prev.a) == 0 && self.ext_use(prev.b) == 0 {
                let bits = type_bits(self.cr.vt(cur.a), self.cr.ptr);
                if bits >= 32 || signed_cond(cur.aux) == signed_cond(prev.aux) {
                    if cur.a == prev.a && cur.b == prev.b {
                        return icond(cur.aux);
                    }
                    if cur.a == prev.b && cur.b == prev.a {
                        return icond(mirror(cur.aux));
                    }
                }
            }
        }
        let (cc, direct) = if self.cr.lv.conj[v as usize] != 0 {
            (self.conj_flags(v), false)
        } else {
            let c = self.compare(self.cr.b().insts[v as usize]);
            (c, self.cmp_direct)
        };
        self.tested(self.cr.vx(v), cc);
        self.btest_cmp = direct;
        return cc;
    }

    // The flags hold condition `cc` of value index `x` from the instruction just written on.
    const fn tested(self: &mut Self, x: u32, cc: u32) {
        self.cr.btest_x = x;
        self.btest_at = self.code.len() as u32 - 1;
        self.btest_w = self.code[self.btest_at as usize];
        self.cr.btest_cc = cc;
        self.btest_cmp = false;
    }

    // The flags of `and` or `or` `v` of flags folded into conditional comparisons (`lv::FOLD_CCMP`): its
    // chain operand's flags (or its first comparison's), then its comparison when they let it run (`ccmp`),
    // else flags that decide it (false for an `and`, true for an `or`). The condition on them. Each
    // comparison's operands stay locked until it is emitted only: a chain of CCMP_MAX comparisons of
    // spilled values would lock two registers each, past the ones `alloc` has. A later load or spill
    // between two comparisons leaves the flags as they are.
    fn conj_flags(self: &mut Self, v: Value) u32 {
        let l0 = self.cr.lock;
        let t = self.cr.b().insts[v as usize];
        let b_leaf = self.cr.lv.conj[t.b as usize] == 0;
        // A `tst` (a comparison of a folded `and`) compares first: no conditional comparison tests bits.
        let b_tst = (t.b & (VPARAM | VFLAG)) == 0 && {
            let x = self.cr.b().insts[t.b as usize];
            (x.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[x.a as usize] && self.cr.b().insts[x.a as usize].op == O_AND
        };
        let (first, leaf) = if b_leaf && !b_tst {
            (t.a, t.b)
        } else {
            (t.b, t.a)
        };
        let c1 = if self.cr.lv.conj[first as usize] != 0 {
            self.conj_flags(first)
        } else {
            self.compare(self.cr.b().insts[first as usize])
        };
        let l = self.cr.b().insts[leaf as usize];
        // The leaf's extensions free after its comparison: a long chain's temporaries do not add up.
        let t0 = self.cr.tmps;
        let c = l.aux;
        let ty = self.cr.vt(l.a);
        let bits = type_bits(ty, self.cr.ptr);
        let sf = bits == 64;
        let signed = signed_cond(c);
        let ra = if bits < 32 {
            self.ext(l.a, signed, bits)
        } else {
            self.reg(l.a)
        } as u32;
        let lc = icond(c);
        let and = t.op == O_AND;
        let run = if and {
            c1
        } else {
            a::invert(c1)
        };
        let nzcv = if and {
            a::nzcv_for(a::invert(lc))
        } else {
            a::nzcv_for(lc)
        };
        let mut k: u64 = 0;
        if self.cr.const_of(l.b, &mut k) {
            let kv: i64 = if signed {
                sign_extend(k, bits)
            } else {
                k as i64
            };
            if kv >= 0 && kv < 32 {
                self.emit(a::ccmp(sf, false, true, ra, kv as u32, nzcv, run));
                self.cr.tmps = t0;
                self.cr.lock = l0;
                return lc;
            }
            if kv < 0 && kv > -32 {
                self.emit(a::ccmn_imm(sf, ra, (-kv) as u32, nzcv, run));
                self.cr.tmps = t0;
                self.cr.lock = l0;
                return lc;
            }
            // An unsigned or equality constant of the register's width whose negation is below 32:
            // `ccmn` adds that negation, which sets every flag `ccmp` with the constant would.
            let neg = 0u64.wrapping_sub(k) & mask_of(bits);
            if !signed && bits >= 32 && neg != 0 && neg < 32 {
                self.emit(a::ccmn_imm(sf, ra, neg as u32, nzcv, run));
                self.cr.tmps = t0;
                self.cr.lock = l0;
                return lc;
            }
        }
        let rb = if bits < 32 {
            self.ext(l.b, signed, bits)
        } else {
            self.reg(l.b)
        } as u32;
        self.emit(a::ccmp(sf, false, false, ra, rb, nzcv, run));
        self.cr.tmps = t0;
        self.cr.lock = l0;
        return lc;
    }

    // How a use extends value `v`, a 64-bit extension of a 32-bit value that folds into its uses
    // (`lv::FOLD_XUSE`, `lv::FOLD_XIDX`): 2 `uxtw`, 6 `sxtw` (`a::addsub_ext`'s option); 0 when `v` is none.
    const fn ext_use(self: &Self, v: Value) u32 {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || !self.cr.lv.pfold[v as usize] {
            return 0;
        }
        let x = self.cr.b().insts[v as usize];
        if x.op != O_ZEXT && x.op != O_SEXT || x.ty != T_I64 || self.cr.vt(x.a) != T_I32 {
            return 0;
        }
        return ast::pick(x.op == O_ZEXT, 2u32, 6u32);
    }

    // Whether `v` is a folded `or` of a vector's lanes that equalities with 0 test (`lv::FOLD_ANY_BITS`), or a
    // folded comparison of one: its reader takes the vector in its register (`compare`), no copy in memory.
    const fn any_test(self: &Self, v: Value) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || !self.cr.lv.pfold[v as usize] {
            return false;
        }
        let t = self.cr.b().insts[v as usize];
        return t.op == O_VOP || t.op == O_ICMP && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_VOP;
    }

    // Comparison `t` of integers of at most 64 bits, or of scalar floats, into the flags: its condition. A folded `and` compared
    // with 0 is a test (`lv::FOLD_TST`). A folded `or` of a 16-byte vector's lanes is 0 when no bit is
    // (`lv::FOLD_ANY_BITS`): UMAXP of its 32-bit pairs into v31 (v30), FMOV of those 8 bytes, `cmp` with 0.
    fn compare(self: &mut Self, t: Inst) u32 {
        self.cmp_direct = false;
        if (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_VOP {
            let n = self.cr.b().insts[t.a as usize];
            let v = self.cr.b().pool[n.a as usize];
            let s = (self.vec_use(v, V0 + 31) - V0) as u32;
            let tv: u32 = ast::pick(s == 31, 30, 31);
            self.emit(0x6EA0A400 | s << 16 | s << 5 | tv);
            self.emit(a::fmov_gv(true, false, a::IP0, tv));
            self.emit(a::cmp_imm(true, a::IP0, 0));
            return icond(t.aux);
        }
        // A float comparison of one condition (`lv::FOLD_FCMP`).
        if t.op == O_FCMP {
            let d = self.cr.vt(t.a) == T_F64;
            let ra = self.reg(t.a);
            if self.fzero(t.b) {
                self.emit(a::fcmp_zero(d, ra - V0));
            } else {
                let rb = self.reg(t.b);
                self.emit(a::fcmp(d, ra - V0, rb - V0));
            }
            let mut c2: u32 = NONE;
            return fcond(t.aux, &mut c2);
        }
        // Direct folded single-bit i8 `O_AND` condition (e.g. `O_SELECT` on `(x & 2^k) as bool`).
        if t.op == O_AND {
            let bits = type_bits(t.ty, self.cr.ptr);
            let ra = self.reg(t.a);
            let mut m: u64 = 0;
            let li = if self.cr.const_of(t.b, &mut m) {
                a::logical_imm(m & mask_of(bits), bits == 64)
            } else {
                0xFFFFFFFFu32
            };
            if li != 0xFFFFFFFF {
                self.emit_cmp(a::logic_imm(bits == 64, 3, a::ZR, ra, li));
            } else {
                let rb = self.reg(t.b);
                self.emit_cmp(a::logic_reg(bits == 64, 3, false, a::ZR, ra, rb, 0, 0));
            }
            return a::NE;
        }
        let c = t.aux;
        let ty = self.cr.vt(t.a);
        let bits = type_bits(ty, self.cr.ptr);
        if (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_AND {
            let n = self.cr.b().insts[t.a as usize];
            let ra = self.reg(n.a);
            let mut m: u64 = 0;
            let li = if self.cr.const_of(n.b, &mut m) {
                a::logical_imm(m, bits == 64)
            } else {
                0xFFFFFFFFu32
            };
            if li != 0xFFFFFFFF {
                self.emit_cmp(a::logic_imm(bits == 64, 3, a::ZR, ra, li));
            } else {
                let rb = self.reg(n.b);
                self.emit_cmp(a::logic_reg(bits == 64, 3, false, a::ZR, ra, rb, 0, 0));
            }
            return icond(c);
        }
        // An operand that is a folded extension of a 32-bit value (`lv::FOLD_XUSE`): the comparison extends
        // its register, as the second operand (the conditions mirrored when it is the first).
        let xb = self.ext_use(t.b);
        if xb != 0 {
            let ra = self.reg(t.a);
            let rm = self.reg(self.cr.b().insts[t.b as usize].a);
            self.emit_cmp(a::addsub_ext(true, 1, true, a::ZR, ra, rm, xb, 0));
            return icond(c);
        }
        let xa = self.ext_use(t.a);
        if xa != 0 {
            let rb = self.reg(t.b);
            let rm = self.reg(self.cr.b().insts[t.a as usize].a);
            self.emit_cmp(a::addsub_ext(true, 1, true, a::ZR, rb, rm, xa, 0));
            return icond(mirror(c));
        }
        let sf = bits == 64;
        let small = bits < 32;
        let signed = signed_cond(c);
        let mut k: u64 = 0;
        // A narrow value's equality with 0: use `cmp #0` (or upgrade the producer) when upper bits are
        // known zero, `tst #1` for 0/1 bools, else `tst` of its low bits.
        if small && (c == C_EQ || c == C_NE) && self.cr.const_of(t.b, &mut k) && (k & (1u64 << bits as u64) - 1) == 0 {
            let r = self.reg(self.cr.narrow_src(t.a));
            let clean = self.val_clean(t.a, r, bits) || self.track_ok() && r < 31 && self.tr.zbits[r as usize] != 0 && self.tr.zbits[r as usize] <= bits || self.cr.arrived_ext(
                t.a,
                false,
            );
            if clean {
                let fc = self.set_flags(r, false, c);
                if fc != NONE {
                    return fc;
                }
                self.emit_cmp(a::cmp_imm(false, r, 0));
                self.cmp_direct = true;
                return icond(c);
            }
            if bits == 8 && self.is_bool_val(t.a, ZO_DEPTH) {
                self.emit_cmp(a::logic_imm(false, 3, a::ZR, r, a::logical_imm(1, false)));
                return icond(c);
            }
            self.emit_cmp(a::logic_imm(false, 3, a::ZR, r, a::logical_imm((1u64 << bits as u64) - 1, false)));
            return icond(c);
        }
        let mut sub_range_ok = false;
        if small && !signed && self.cr.const_of(t.b, &mut k) {
            let max_v = 1u64 << bits as u64;
            let kv = k & max_v - 1;
            let sv = self.cr.lv.seen(t.a);
            if (sv & (VPARAM | VFLAG)) == 0 {
                for q in 0..4usize {
                    let e = self.sub_rng[q];
                    if e != 0 && (e & 0xFFFFFFFF) as u32 == sv {
                        let skv = e >> 32;
                        if skv > 0 && skv + kv < max_v {
                            sub_range_ok = true;
                        }
                        break;
                    }
                }
            }
        }
        // Narrow reg-reg comparison where `t.a` is dirty but `t.b` is already clean: mirror so
        // ARM64 `cmp wB, wA, uxtb/uxth/sxtb/sxth` extends `t.a` inline with zero extra instructions.
        if small && !sub_range_ok && !self.cr.const_of(t.b, &mut k) && !self.cr.const_of(t.a, &mut k) {
            let a_clean = !signed && self.val_clean(t.a, 0, bits) || self.cr.arrived_ext(t.a, signed);
            let b_clean = !signed && self.val_clean(t.b, 0, bits) || self.cr.arrived_ext(t.b, signed);
            if !a_clean && b_clean {
                let rb = self.ext(t.b, signed, bits);
                let ra_raw = self.reg(self.cr.narrow_src(t.a));
                let opt: u32 = ast::pick(signed, 4u32, 0u32) + (bits == 16) as u32;
                self.emit_cmp(a::addsub_ext(false, 1, true, a::ZR, rb, ra_raw, opt, 0));
                return icond(mirror(c));
            }
        }
        let ra = if small && !sub_range_ok {
            self.ext(t.a, signed, bits)
        } else {
            self.reg(t.a)
        };
        if self.cr.const_of(t.b, &mut k) {
            let kv: i64 = if signed {
                sign_extend(k, bits)
            } else {
                k as i64
            };
            if kv == 0 {
                let fc = self.set_flags(ra, sf, c);
                if fc != NONE {
                    return fc;
                }
            }
            if kv >= 0 && kv < 4096 {
                self.emit_cmp(a::cmp_imm(sf, ra, kv as u32));
                self.cmp_direct = !sub_range_ok;
                return icond(c);
            }
            if kv < 0 && kv > -4096 {
                self.emit_cmp(a::cmn_imm(sf, ra, (-kv) as u32));
                self.cmp_direct = !sub_range_ok;
                return icond(c);
            }
            // An unsigned or equality constant of the register's width whose negation is small: `cmn` adds
            // that negation, which sets every flag `cmp` with the constant would (`x + n` carries exactly
            // when `x >= 2^w - n`).
            let neg = 0u64.wrapping_sub(k) & mask_of(bits);
            if !signed && !small && neg != 0 && neg < 4096 {
                self.emit_cmp(a::cmn_imm(sf, ra, neg as u32));
                self.cmp_direct = true;
                return icond(c);
            }
            // An unsigned bound at a power of two: `x > 2^j - 1` / `x >= 2^j` via `tst`.
            let m = mask_of(bits);
            let lo = ast::pick(c == C_UGT || c == C_ULE, k, k.wrapping_sub(1));
            if (c == C_UGT || c == C_ULE || c == C_UGE || c == C_ULT) && k >= 4096 && k <= m && lo < m && (lo & lo + 1) == 0 {
                self.emit_cmp(a::logic_imm(sf, 3, a::ZR, ra, a::logical_imm(m & ~lo, sf)));
                return icond(ast::pick(c == C_UGT || c == C_UGE, C_NE, C_EQ));
            }
            if kv > 0 && kv < 16777216 && (kv & 0xFFF) == 0 {
                self.emit_cmp(a::addsub_imm(sf, 1, true, a::ZR, ra, (kv >> 12) as u32, true));
                self.cmp_direct = !sub_range_ok;
                return icond(c);
            }
            if kv < 0 && kv > -16777216 && (-kv & 0xFFF) == 0 {
                self.emit_cmp(a::addsub_imm(sf, 0, true, a::ZR, ra, (-kv >> 12) as u32, true));
                self.cmp_direct = !sub_range_ok;
                return icond(c);
            }
        }
        if small && !self.cr.const_of(t.b, &mut k) {
            let b_clean = !signed && self.val_clean(t.b, 0, bits) || self.cr.arrived_ext(t.b, signed);
            if !b_clean {
                let rb_raw = self.reg(self.cr.narrow_src(t.b));
                let opt: u32 = ast::pick(signed, 4u32, 0u32) + (bits == 16) as u32;
                self.emit_cmp(a::addsub_ext(false, 1, true, a::ZR, ra, rb_raw, opt, 0));
                self.cmp_direct = true;
                return icond(c);
            }
        }
        let rb = if small {
            self.ext(t.b, signed, bits)
        } else {
            self.reg(t.b)
        };
        // The block's last instruction subtracted these registers (either way): it sets the flags (`subs`).
        let n = self.code.len();
        let bk = self.cr.lv.order[self.cr.pos as usize];
        if !small && n != 0 && self.cr.blk_at[bk as usize] < n as u32 {
            let w = self.code[n - 1];
            let rd = w & 31;
            let (rn, rm) = (w >> 5 & 31, w >> 16 & 31);
            let sub = (w & 0xFFE0FC00) == (a::addsub_reg(sf, 1, false, 0, 0, 0, 0, 0) & 0xFFE0FC00);
            if sub && rd != 31 && rd != ra as u32 && rd != rb as u32 && (rn == ra as u32 && rm == rb as u32 || rn == rb as u32 && rm == ra as u32) {
                self.code[n - 1] = w | 1u32 << 29;
                return icond(
                    if rn == ra as u32 {
                        c
                    } else {
                        mirror(c)
                    },
                );
            }
        }
        self.emit_cmp(a::addsub_reg(sf, 1, true, a::ZR, ra, rb, 0, 0));
        self.cmp_direct = !sub_range_ok;
        return icond(c);
    }

    // A comparison of register `r` (64 bits: `sf`) with 0 under condition `c`, when the block's last
    // instruction wrote `r` by an `add`, `sub`, `and` or `bic`: that instruction sets the flags in its place
    // (`adds`, `subs`, `ands`, `bics`), and the condition on them is returned; NONE when it does not apply.
    // An addition or subtraction may set V, so only `==`, `!=`, `< 0` (MI) and `>= 0` (PL) read its
    // flags; a logical one clears V, so every signed condition does.
    const fn set_flags(self: &mut Self, r: u32, sf: bool, c: u16) u32 {
        let k = self.cr.lv.order[self.cr.pos as usize];
        let n = self.code.len();
        if n == 0 || self.cr.blk_at[k as usize] >= n as u32 {
            return NONE;
        }
        let w = self.code[n - 1];
        if (w & 31) != r || r == 31 || w >> 31 != 0 != sf {
            return NONE;
        }
        let arith = (w & 0x3F200000) == 0x0B000000 || (w & 0x3F800000) == 0x11000000;
        let logic = (w & 0x7F000000) == 0x0A000000 || (w & 0x7F800000) == 0x12000000;
        let cc = if c == C_EQ || c == C_NE {
            icond(c)
        } else if c == C_SLT && arith {
            a::MI
        } else if c == C_SGE && arith {
            a::PL
        } else if (c == C_SLT || c == C_SLE || c == C_SGT || c == C_SGE) && logic {
            icond(c)
        } else {
            NONE
        };
        if cc == NONE || !arith && !logic {
            return NONE;
        }
        // The S bit of an addition or subtraction, opc 11 (ANDS) of a logical operation.
        self.code[n - 1] = w | ast::pick(arith, 0x20000000u32, 0x60000000u32);
        return cc;
    }

    // Compare `w`, unless it starts a block whose one predecessor ends with `w` and a `b.cond` (to
    // elsewhere, falling through here): the flags hold its result already.
    fn emit_cmp(self: &mut Self, w: u32) {
        let k = self.cr.lv.order[self.cr.pos as usize];
        let n = self.code.len();
        let nf = self.cr.fix.len();
        if self.cr.blk_at[k as usize] == n as u32 && self.cr.lv.npred[k as usize] == 1 && n >= 2 && self.code[n - 2] == w && (self.code[n - 1] & 0xFF000010) == 0x54000000 && nf != 0 && (self.cr.fix[nf - 1] >> 32) as usize == n - 1 {
            return;
        }
        // The same comparison earlier in the block, only conditional selects and moves since (a `cset`
        // reads the flags), none of which writes its operands: the flags hold.
        let rn = w >> 5 & 31;
        let rm = w >> 16 & 31;
        let mut q = n;
        while q > self.cr.blk_at[k as usize] as usize && n - q < 8 {
            q -= 1;
            let c = self.code[q];
            if c == w {
                return;
            }
            let csel = (c & 0x1FE00000) == 0x1A800000;
            let movw = (c & 0x1F800000) == 0x12800000;
            let mov = (c & 0x7F200000) == 0x2A000000;
            if !csel && !movw && !mov || (c & 31) == rn || (c & 31) == rm {
                break;
            }
        }
        self.emit(w);
    }

    // An i128 comparison: equality by XOR, order by a 128-bit subtraction (operands swapped for `>` and
    // `<=`).
    fn icmp128(self: &mut Self, i: u32, t: Inst) bool {
        let c = t.aux;
        let (lo_a, hi_a) = gc::load128(self, t.a);
        let (lo_b, hi_b) = gc::load128(self, t.b);
        if c == C_EQ || c == C_NE {
            self.emit(a::logic_reg(true, 2, false, lo_a, lo_a, lo_b, 0, 0));
            self.emit(a::logic_reg(true, 2, false, hi_a, hi_a, hi_b, 0, 0));
            self.emit(a::logic_reg(true, 1, false, lo_a, lo_a, hi_a, 0, 0));
            self.emit(a::cmp_imm(true, lo_a, 0));
            self.cond_value(i, icond(c), NONE);
            return true;
        }
        let swap = c == C_SGT || c == C_SLE || c == C_UGT || c == C_ULE;
        let l1 = ast::pick(swap, lo_b, lo_a);
        let h1 = ast::pick(swap, hi_b, hi_a);
        let l2 = ast::pick(swap, lo_a, lo_b);
        let h2 = ast::pick(swap, hi_a, hi_b);
        self.emit(a::addsub_reg(true, 1, true, a::ZR, l1, l2, 0, 0));
        self.emit(a::adc(true, 1, true, a::ZR, h1, h2));
        let cc = if c == C_SLT || c == C_SGT {
            a::LT
        } else if c == C_SGE || c == C_SLE {
            a::GE
        } else if c == C_ULT || c == C_UGT {
            a::LO
        } else {
            a::HS
        };
        self.cond_value(i, cc, NONE);
        return true;
    }

    // clz: CLZ; ctz: RBIT then CLZ; popcnt: CNT over the bytes in v30 (of 4 bytes but at 64 bits), summed
    // by ADDV. With FEAT_CSSC ctz and popcnt are CTZ and CNT of the general register. An operand under
    // 32 bits is zero-extended, but for ctz, whose bit set at the width (making 0 count the width) hides
    // the bits above it. The count, at most the width, is `clean`.
    fn bit_count(self: &mut Self, i: u32, t: Inst) {
        let bits = type_bits(t.ty, self.cr.ptr);
        let sf = bits == 64;
        let cssc = self.cpu().cssc;
        let mut r = if bits < 32 && t.op != O_CTZ {
            self.ext(t.a, false, bits) as u32
        } else {
            self.reg(t.a) as u32
        };
        if t.op == O_CTZ && bits < 32 {
            self.emit(a::logic_imm(false, 1, a::IP0, r, a::logical_imm(1u64 << bits as u64, false)));
            r = a::IP0;
        }
        let rd = self.def_step(i) as u32;
        self.cr.va.index_mut(i as usize).clean = true;
        if cssc && t.op != O_CLZ {
            self.emit(a::dp1(sf, ast::pick(t.op == O_CTZ, a::DP1_CTZ, a::DP1_CNT), rd, r));
            return;
        }
        if t.op == O_POPCNT {
            // A 32-bit move for a narrower count: the register's bits above 32 are no part of the value.
            self.emit(a::fmov_gv(sf, true, 30, r));
            self.emit(a::cnt8b(30, 30));
            self.emit(a::addv8b(30, 30));
            self.emit(a::fmov_gv(false, false, rd, 30));
            return;
        }
        if t.op == O_CTZ {
            self.emit(a::dp1(sf, a::DP1_RBIT, rd, r));
            r = rd;
        }
        self.emit(a::dp1(sf, a::DP1_CLZ, rd, r));
        if t.op == O_CLZ && bits < 32 {
            self.emit(a::addsub_imm(false, 1, false, rd, rd, 32 - bits, false));
        }
    }

    // The trailing zeros of 64-bit register `rn` into `rd`: CTZ with FEAT_CSSC, else RBIT then CLZ.
    fn ctz64(self: &mut Self, rd: u32, rn: u32) {
        if self.cpu().cssc {
            self.emit(a::dp1(true, a::DP1_CTZ, rd, rn));
            return;
        }
        self.emit(a::dp1(true, a::DP1_RBIT, rd, rn));
        self.emit(a::dp1(true, a::DP1_CLZ, rd, rd));
    }

    // Whether value `v` is an instruction that folds into its use (`lv::FOLD_*`).
    const fn folds_in(self: &Self, v: Value) bool {
        return v != VNONE && (v & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[v as usize];
    }

    // Rotation `i` of value `xv`, 8 or 16 `bits` wide (`lv::FOLD_ROT_NARROW`), on the 32-bit register: by
    // constant `kr` to the left, the value zero-extended shifted both ways and joined (LSR, then ORR of the
    // LSL); by register `amt` (right when `right`), the register filled with the value's copies (ORR with
    // itself shifted by 8 and 16, or by 16), which a 32-bit RORV rotates as the narrow value: the copies
    // repeat every `bits` bits, so a rotation by n modulo 32 is one by n modulo `bits`, and RORV reads the
    // amount's low 5 bits only. A left rotation rotates right by the negation. The scratch registers take
    // the steps, so the result, written last, may take an operand's register; the bits above the width
    // hold the copies (not `clean`).
    fn rotate_narrow(self: &mut Self, i: u32, xv: Value, rot: lv::Rotation, kr: u32, right: bool, bits: u32) bool {
        let xz = self.ext(xv, false, bits) as u32;
        if rot.amt == VNONE {
            let rd = self.def_step(i) as u32;
            self.emit(a::lsr_imm(false, a::IP0, xz, bits - kr));
            self.emit(a::logic_reg(false, 1, false, rd, a::IP0, xz, 0, kr));
            return true;
        }
        let rn = self.reg(lv::rot_amount(self.cr.b(), &self.cr.lv.pfold, rot)) as u32;
        let rd = self.def_step(i) as u32;
        self.emit(a::logic_reg(false, 1, false, a::IP1, xz, xz, 0, bits));
        if bits == 8 {
            self.emit(a::logic_reg(false, 1, false, a::IP1, a::IP1, a::IP1, 0, 16));
        }
        if right {
            self.emit(a::dp2(false, a::DP2_RORV, rd, a::IP1, rn));
        } else {
            self.emit(a::addsub_reg(false, 1, false, a::IP0, a::ZR, rn, 0, 0));
            self.emit(a::dp2(false, a::DP2_RORV, rd, a::IP1, a::IP0));
        }
        return true;
    }

    fn int_op(self: &mut Self, i: u32, t: Inst) bool {
        let ty = t.ty;
        let op = t.op;
        if is_vec(ty) {
            return self.vec_arith(i, t);
        }
        if self.cr.lv.pfold[i as usize] {
            return true; // its use computes it (`lv::FOLD_*`)
        }
        if self.cr.lv.conj[i as usize] != 0 {
            let c = self.conj_flags(i);
            self.cond_value(i, c, NONE);
            return true;
        }
        let jp = self.cr.lv.join_part(self.cr.b(), i);
        if jp != VNONE {
            // The flags of the folded comparisons, then the other operand (0 or 1) where they let it decide,
            // else 0 (`and`) or 1 (`or`) (`lv::FOLD_FJOIN`).
            let y = ast::pick(t.a == jp, t.b, t.a);
            let c = if self.cr.lv.conj[jp as usize] != 0 {
                self.conj_flags(jp)
            } else {
                self.compare(self.cr.b().insts[jp as usize])
            };
            let ry = self.reg(y) as u32;
            let clean = self.cr.va[self.cr.vx(y) as usize].clean && !self.cr.narrow(y);
            let rd = self.def_step(i) as u32;
            if op == O_AND {
                self.emit(a::csel(false, 0, 0, rd, ry, a::ZR, c));
            } else {
                self.emit(a::csel(false, 0, 1, rd, ry, a::ZR, a::invert(c)));
            }
            self.cr.va.index_mut(i as usize).clean = clean;
            return true;
        }
        if ty == T_I128 {
            return self.int128(i, t);
        }
        let bits = type_bits(ty, self.cr.ptr);
        let sf = bits == 64;
        let small = bits < 32;
        if op == O_NEG || op == O_NOT {
            let ra = self.reg(t.a);
            let rd = self.def_step(i);
            if op == O_NEG {
                self.emit(a::addsub_reg(sf, 1, false, rd, a::ZR, ra, 0, 0));
            } else {
                self.emit(a::logic_reg(sf, 1, true, rd, a::ZR, ra, 0, 0));
            }
            return true;
        }
        // A rotation whose shifts fold into it (`lv::FOLD_ROT`), before the folded product a sum may take:
        // ROR by an immediate, or RORV by a register, of a left rotation by its negation.
        let rot = if (op == O_OR || op == O_XOR || op == O_ADD) && self.folds_in(t.a) && self.folds_in(t.b) {
            lv::rotate_of(self.cr.b(), i)
        } else {
            lv::Rotation { x: VNONE, y: VNONE, amt: VNONE, src: VNONE, k: 0, right: false }
        };
        if rot.x != VNONE {
            let xv = rot.x;
            let amt = rot.amt;
            let kr = rot.k;
            let right = rot.right;
            if bits < 32 {
                return self.rotate_narrow(i, xv, rot, kr, right, bits);
            }
            let ra = self.reg(xv) as u32;
            if amt == VNONE {
                // EXTR of `x:y` (ROR when they are one value).
                let ry = self.reg(rot.y) as u32;
                let rd = self.def_step(i) as u32;
                self.emit(a::extr(sf, rd, ra, ry, (bits - kr) % bits));
                return true;
            }
            let n = lv::rot_amount(self.cr.b(), &self.cr.lv.pfold, rot);
            let rn = self.reg(n) as u32;
            let rd = self.def_step(i) as u32;
            if right {
                self.emit(a::dp2(sf, a::DP2_RORV, rd, ra, rn));
            } else {
                self.emit(a::addsub_reg(sf, 1, false, a::IP0, a::ZR, rn, 0, 0));
                self.emit(a::dp2(sf, a::DP2_RORV, rd, ra, a::IP0));
            }
            return true;
        }
        // A product of a folded 32-bit extension and another or a constant (`lv::FOLD_MULL`): `umull` or
        // `smull`.
        if op == O_MUL && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] {
            let e = lv::mull_ext(self.cr.b(), t);
            let rn = self.reg(self.cr.b().insts[t.a as usize].a) as u32;
            let rm = if self.cr.lv.pfold[t.b as usize] {
                self.reg(self.cr.b().insts[t.b as usize].a)
            } else {
                self.reg(t.b)
            } as u32;
            let rd = self.def_step(i) as u32;
            self.emit(a::mull(e == O_SEXT, rd, rn, rm));
            return true;
        }
        // A field inserted, its three instructions folded (`lv::FOLD_BFI`): BFI into a copy of the value it
        // keeps the other bits of.
        if op == O_OR && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && (t.b & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.b as usize] {
            let f = lv::bfi_of(self.cr.b(), t);
            if f.x != VNONE {
                let rx = self.reg(f.x) as u32;
                let rv = self.reg(f.v) as u32;
                let rd = self.def_step(i) as u32;
                let r = ast::pick(rd == rv && rd != rx, a::IP0, rd);
                if r != rx {
                    self.emit(a::mov_reg(sf, r, rx));
                }
                self.emit(a::bitfield(sf, 1, r, rv, (bits - f.s) % bits, f.w - 1));
                if r != rd {
                    self.emit(a::mov_reg(sf, rd, r));
                }
                return true;
            }
        }
        // An inverted operand (`lv::FOLD_NOT`): BIC, ORN or EON.
        let nv = lv::not_side(self.cr.b(), &self.cr.lv.pfold, t);
        if nv != VNONE {
            let o = ast::pick(nv == t.b, t.a, t.b);
            let rn = self.reg(o) as u32;
            let rm = self.reg(lv::inversion(self.cr.b(), nv)) as u32;
            let rd = self.def_step(i) as u32;
            let opc = if op == O_AND {
                0u32
            } else if op == O_OR {
                1u32
            } else {
                2u32
            };
            self.emit(a::logic_reg(sf, opc, true, rd, rn, rm, 0, 0));
            return true;
        }
        // A field of a folded left shift (`lv::FOLD_XBFX`): `(x << l) >> k` is SBFX or UBFX of bits k - l up.
        if (op == O_LSHR || op == O_ASHR) && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_SHL {
            let s = self.cr.b().insts[t.a as usize];
            let mut l: u64 = 0;
            let mut k: u64 = 0;
            let _ = self.cr.const_of(s.b, &mut l);
            let _ = self.cr.const_of(t.b, &mut k);
            let rn = self.reg(s.a) as u32;
            let rd = self.def_step(i) as u32;
            self.emit(a::bitfield(sf, ast::pick(op == O_ASHR, 0u32, 2u32), rd, rn, (k - l) as u32, bits - 1 - l as u32));
            self.cr.va.index_mut(i as usize).clean = op == O_LSHR;
            return true;
        }
        // An operand shifted by a constant (`lv::FOLD_SHOP`): the shifted register form, but for a mask of the
        // low bits of a right shift within the width, which `ubfx` takes (`lv::FOLD_UBFX`, below).
        let sv = lv::shop_side(self.cr.b(), &self.cr.lv.pfold, t);
        let mut km: u64 = 0;
        let mut ks: u64 = 0;
        let field = op == O_AND && sv == t.a && self.cr.const_of(t.b, &mut km) && km != 0 && km != u64::MAX && (km & km + 1) == 0 && self.cr.b().insts[sv as usize].op == O_LSHR && self.cr.const_of(
            self.cr.b().insts[sv as usize].b,
            &mut ks,
        ) && ks + (km + 1).trailing_zeros() as u64 <= bits as u64;
        if sv != VNONE && !field {
            let s = self.cr.b().insts[sv as usize];
            let o = ast::pick(sv == t.b, t.a, t.b);
            let mut amt: u64 = 0;
            let _ = self.cr.const_of(s.b, &mut amt);
            let kind = (s.op - O_SHL) as u32;
            let rn = self.reg(o) as u32;
            let rm = self.reg(s.a) as u32;
            let rd = self.def_step(i) as u32;
            if op == O_ADD || op == O_SUB {
                self.emit(a::addsub_reg(sf, (op == O_SUB) as u32, false, rd, rn, rm, kind, amt as u32));
            } else {
                let opc = if op == O_AND {
                    0u32
                } else if op == O_OR {
                    1u32
                } else {
                    2u32
                };
                self.emit(a::logic_reg(sf, opc, false, rd, rn, rm, kind, amt as u32));
            }
            return true;
        }
        // A folded product added or subtracted (`lv::FOLD_MADD`), or added to.
        if op == O_ADD && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_MUL {
            let m = self.cr.b().insts[t.a as usize];
            let mut km: u64 = 0;
            let kmb = self.cr.const_of(m.b, &mut km);
            let kma = !kmb && self.cr.const_of(m.a, &mut km);
            if kmb || kma {
                let cv = km & mask_of(bits);
                if cv >= 3 && can_mul_const(sf, cv) {
                    let ra = self.reg(t.b) as u32;
                    let rn = self.reg(ast::pick(kmb, m.a, m.b)) as u32;
                    let rd = self.def_step(i) as u32;
                    if self.emit_mul_add_const(sf, false, rd, ra, rn, cv, a::IP0) {
                        return true;
                    }
                }
            }
            let ra = self.reg(t.b);
            let rn = self.reg(m.a);
            let rm = self.reg(m.b);
            let rd = self.def_step(i);
            self.emit(a::madd(sf, false, rd, rn, rm, ra));
            return true;
        }
        if (op == O_ADD || op == O_SUB) && (t.b & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.b as usize] && self.cr.b().insts[t.b as usize].op == O_MUL {
            let m = self.cr.b().insts[t.b as usize];
            let mut km: u64 = 0;
            let kmb = self.cr.const_of(m.b, &mut km);
            let kma = !kmb && self.cr.const_of(m.a, &mut km);
            if kmb || kma {
                let cv = km & mask_of(bits);
                if cv >= 3 && can_mul_const(sf, cv) {
                    let ra = self.reg(t.a) as u32;
                    let rn = self.reg(ast::pick(kmb, m.a, m.b)) as u32;
                    let rd = self.def_step(i) as u32;
                    if self.emit_mul_add_const(sf, op == O_SUB, rd, ra, rn, cv, a::IP0) {
                        return true;
                    }
                }
            }
            let ra = self.reg(t.a);
            let rn = self.reg(m.a);
            let rm = self.reg(m.b);
            let rd = self.def_step(i);
            self.emit(a::madd(sf, op == O_SUB, rd, rn, rm, ra));
            return true;
        }
        // A folded 32-to-64 extension added or subtracted (`lv::FOLD_XUSE`): `add/sub xd, xn, wm, uxtw/sxtw`.
        if sf && (op == O_ADD || op == O_SUB) {
            let xb = self.ext_use(t.b);
            if xb != 0 {
                let ra = self.reg(t.a);
                let rm = self.reg(self.cr.b().insts[t.b as usize].a);
                let rd = self.def_step(i);
                self.emit(a::addsub_ext(true, ast::pick(op == O_SUB, 1u32, 0u32), false, rd, ra, rm, xb, 0));
                return true;
            }
            if op == O_ADD {
                let xa = self.ext_use(t.a);
                if xa != 0 {
                    let rb = self.reg(t.b);
                    let rm = self.reg(self.cr.b().insts[t.a as usize].a);
                    let rd = self.def_step(i);
                    self.emit(a::addsub_ext(true, 0, false, rd, rb, rm, xa, 0));
                    return true;
                }
            }
        }
        let mut k: u64 = 0;
        let kc = self.cr.const_of(t.b, &mut k);
        // A field of a folded shift (`lv::FOLD_UBFX`): `ubfx`.
        if kc && op == O_AND && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] {
            let s = self.cr.b().insts[t.a as usize];
            let mut sh: u64 = 0;
            let _ = self.cr.const_of(s.b, &mut sh);
            let w = (k + 1).trailing_zeros() as u32;
            let rn = self.reg(s.a);
            let rd = self.def_step(i);
            self.emit(a::bitfield(sf, 2, rd, rn, sh as u32, sh as u32 + w - 1));
            self.cr.va.index_mut(i as usize).clean = true;
            return true;
        }
        if kc && (op == O_ADD || op == O_SUB) {
            let mut kv = sign_extend(k, bits);
            let neg = op == O_SUB;
            if small && neg {
                let uk = (k & mask_of(bits)) as i64;
                if uk > 0 && uk < 4096 {
                    kv = uk;
                }
            }
            if kv > -(1 << 24) && kv < 1 << 24 {
                let m = if kv < 0 {
                    -kv
                } else {
                    kv
                };
                // 12 bits, or 12 bits shifted left by 12.
                let high = m >= 4096 && (m & 0xFFF) == 0;
                if m < 4096 || high {
                    let ra = self.reg(t.a);
                    let sub = neg != kv < 0;
                    let a_clean = small && sub && m > 0 && m < 4096 && (self.val_clean(t.a, ra, bits) || self.track_ok() && ra < 31 && self.tr.zbits[ra as usize] != 0 && self.tr.zbits[ra as usize] <= bits || self.cr.arrived_ext(
                        t.a,
                        false,
                    ));
                    let rd = self.def_step(i);
                    self.emit(
                        a::addsub_imm(
                            sf,
                            ast::pick(sub, 1u32, 0u32),
                            false,
                            rd,
                            ra,
                            ast::pick(high, m >> 12, m) as u32,
                            high,
                        ),
                    );
                    if a_clean {
                        let slot = (self.sub_rng_k & 3) as usize;
                        self.sub_rng[slot] = m as u64 << 32 | i as u64;
                        self.sub_rng_k = self.sub_rng_k.wrapping_add(1);
                    }
                    return true;
                }
                // 24-bit non-aligned constant past 16 bits: two `addsub_imm`s instead of movz + movk + add/sub
                // (`a64::addsub_24_split_holds`).
                if m >= 65536 && a::logical_imm(m as u64, sf) == 0xFFFFFFFF && a::logical_imm(k, sf) == 0xFFFFFFFF {
                    let ra = self.reg(t.a);
                    let rd = self.def_step(i);
                    let sub = neg != kv < 0;
                    let aop = ast::pick(sub, 1u32, 0u32);
                    self.emit(a::addsub_imm(sf, aop, false, rd, ra, (m >> 12) as u32, true));
                    self.emit(a::addsub_imm(sf, aop, false, rd, rd, (m & 0xFFF) as u32, false));
                    return true;
                }
            }
        }
        // The top bit of the width added or subtracted flips it: `eor` of that bit, no move of the constant.
        if kc && (op == O_ADD || op == O_SUB) && (k & mask_of(bits)) == 1u64 << (bits - 1) as u64 {
            let ra = self.reg(t.a);
            let rd = self.def_step(i);
            self.emit(a::logic_imm(sf, 2, rd, ra, a::logical_imm(1u64 << (bits - 1) as u64, sf)));
            return true;
        }
        if kc && (op == O_AND || op == O_OR || op == O_XOR) {
            if op == O_AND && sf && k == 0xFFFFFFFF {
                let ra = self.reg(t.a);
                let ax = self.cr.vx(t.a) as usize;
                let z32 = self.cr.va[ax].clean && !self.cr.narrow(t.a) && type_bits(self.cr.vt(t.a), self.cr.ptr) <= 32 || self.track_ok() && ra < 31 && self.tr.zbits[ra as usize] != 0 && self.tr.zbits[ra as usize] <= 32;
                if z32 {
                    let _ = self.def_from(i, t.a, ra);
                    return true;
                }
                let rd = self.def_step(i);
                self.emit(a::mov_reg(false, rd, ra));
                return true;
            }
            let li = a::logical_imm(k, sf);
            if li != 0xFFFFFFFF {
                let ra = self.reg(t.a);
                let rd = self.def_step(i);
                let opc = if op == O_AND {
                    0u32
                } else if op == O_OR {
                    1u32
                } else {
                    2u32
                };
                self.emit(a::logic_imm(sf, opc, rd, ra, li));
                // A mask within the width clears the bits above it; an `or` or `xor` of one keeps them clear.
                if small && (k & 0xFFFFFFFF) >> bits as u64 == 0 && (op == O_AND || self.val_clean(t.a, ra, bits)) {
                    self.cr.va.index_mut(i as usize).clean = true;
                }
                return true;
            }
        }
        if kc && (op == O_SHL || op == O_LSHR || op == O_ASHR) && k < bits as u64 {
            let ra = self.reg(lv::shl_source(self.cr.b(), &self.cr.lv.pfold, t.a));
            let rd = self.def_step(i);
            let s = k as u32;
            if op == O_SHL {
                self.emit(a::lsl_imm(sf, rd, ra, s));
            } else if small {
                self.emit(a::bitfield(false, ast::pick(op == O_LSHR, 2u32, 0u32), rd, ra, s, bits - 1));
            } else if op == O_LSHR {
                self.emit(a::lsr_imm(sf, rd, ra, s));
            } else {
                self.emit(a::asr_imm(sf, rd, ra, s));
            }
            return true;
        }
        // Strength-reduce constant multiplies by `(2^a +/- 1) << s` to 1-2 shift-add/sub ALU ops.
        // Other constant multiplies fall through to `self.reg(t.b)` so hoisted/multi-use constants
        // reuse their allocated register instead of rematerializing `mov/movk` into IP1 on every use.
        if kc && op == O_MUL {
            let m = k & mask_of(bits);
            if m >= 3 && can_mul_const(sf, m) {
                let ra = self.reg(t.a) as u32;
                let rd = self.def_step(i) as u32;
                if self.emit_mul_const(sf, rd, ra, m) {
                    return true;
                }
            }
        }
        let div = op >= O_SDIV && op <= O_UREM;
        let sgn = op == O_SDIV || op == O_SREM || op == O_ASHR;
        let ext_a = small && (div || op == O_LSHR || op == O_ASHR);
        // 0 - b reads the zero register (`neg`).
        let mut kz: u64 = 0;
        let zsub = op == O_SUB && self.cr.const_of(t.a, &mut kz) && kz == 0;
        let ra = if ext_a {
            self.ext(t.a, sgn, bits)
        } else if zsub {
            a::ZR as u8
        } else {
            self.reg(t.a)
        };
        let rb = if small && div {
            self.ext(t.b, sgn, bits)
        } else if op >= O_SHL && op <= O_ASHR {
            self.reg(lv::shift_amount(self.cr.b(), &self.cr.lv.pfold, t.b))
        } else {
            self.reg(t.b)
        };
        // An `and` of a value whose bits above the type are 0, an `or` or `xor` of two: so are the result's.
        let ca = self.cr.va[self.cr.vx(t.a) as usize].clean && !self.cr.narrow(t.a);
        let cb = self.cr.va[self.cr.vx(t.b) as usize].clean && !self.cr.narrow(t.b);
        let rd = self.def_step(i);
        let xa = ra as u32;
        let xb = rb as u32;
        let xd = rd as u32;
        if op == O_ADD {
            self.emit(a::addsub_reg(sf, 0, false, xd, xa, xb, 0, 0));
        } else if op == O_SUB {
            self.emit(a::addsub_reg(sf, 1, false, xd, xa, xb, 0, 0));
        } else if op == O_MUL {
            self.emit(a::mul(sf, xd, xa, xb));
        } else if op == O_AND || op == O_OR || op == O_XOR {
            let opc = if op == O_AND {
                0u32
            } else if op == O_OR {
                1u32
            } else {
                2u32
            };
            self.emit(a::logic_reg(sf, opc, false, xd, xa, xb, 0, 0));
            if small && (op == O_AND && (ca || cb) || ca && cb) {
                self.cr.va.index_mut(i as usize).clean = true;
            }
        } else if op == O_SHL {
            self.emit(a::dp2(sf, a::DP2_LSLV, xd, xa, xb));
        } else if op == O_LSHR {
            self.emit(a::dp2(sf, a::DP2_LSRV, xd, xa, xb));
        } else if op == O_ASHR {
            self.emit(a::dp2(sf, a::DP2_ASRV, xd, xa, xb));
        } else {
            let d = ast::pick(op == O_SDIV || op == O_SREM, a::DP2_SDIV, a::DP2_UDIV);
            if op == O_SDIV || op == O_UDIV {
                self.emit(a::dp2(sf, d, xd, xa, xb));
            } else {
                self.emit(a::dp2(sf, d, a::IP0, xa, xb));
                self.emit(a::madd(sf, true, xd, a::IP0, xb, xa));
            }
        }
        return true;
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
        let (al, ah) = gc::load128(self, t.a);
        if op == O_NEG {
            self.emit(a::addsub_reg(true, 1, true, al, a::ZR, al, 0, 0));
            self.emit(a::adc(true, 1, false, ah, a::ZR, ah));
            gc::store128(self, i, al, ah);
            return true;
        }
        if op == O_NOT {
            self.emit(a::logic_reg(true, 1, true, al, a::ZR, al, 0, 0));
            self.emit(a::logic_reg(true, 1, true, ah, a::ZR, ah, 0, 0));
            gc::store128(self, i, al, ah);
            return true;
        }
        if op == O_SHL || op == O_LSHR || op == O_ASHR {
            // The shift count: the amount's low word.
            let (base, off) = self.mloc(t.b);
            let n = self.tmp(false);
            self.mem(a::M_X, true, n, base, off);
            self.shift128(op, al, ah, n);
            gc::store128(self, i, al, ah);
            return true;
        }
        let (bl, bh) = gc::load128(self, t.b);
        let al32 = al as u32;
        let ah32 = ah as u32;
        let bl32 = bl as u32;
        let bh32 = bh as u32;
        if op == O_ADD {
            self.emit(a::addsub_reg(true, 0, true, al32, al32, bl32, 0, 0));
            self.emit(a::adc(true, 0, false, ah32, ah32, bh32));
        } else if op == O_SUB {
            self.emit(a::addsub_reg(true, 1, true, al32, al32, bl32, 0, 0));
            self.emit(a::adc(true, 1, false, ah32, ah32, bh32));
        } else if op == O_MUL {
            self.emit(a::mulh(false, a::IP0, al32, bl32));
            self.emit(a::madd(true, false, a::IP0, al32, bh32, a::IP0));
            self.emit(a::madd(true, false, ah32, ah32, bl32, a::IP0));
            self.emit(a::mul(true, al32, al32, bl32));
        } else {
            let opc = if op == O_AND {
                0u32
            } else if op == O_OR {
                1u32
            } else {
                2u32
            };
            self.emit(a::logic_reg(true, opc, false, al32, al32, bl32, 0, 0));
            self.emit(a::logic_reg(true, opc, false, ah32, ah32, bh32, 0, 0));
        }
        gc::store128(self, i, al, ah);
        return true;
    }

    // Shift the i128 in `lo`, `hi` by register `n` (below 128) in place.
    fn shift128(self: &mut Self, op: u8, lo: u8, hi: u8, n: u8) {
        let l = lo as u32;
        let h = hi as u32;
        let c = n as u32;
        let t = a::IP0;
        let u = a::IP1;
        if op == O_SHL {
            // hi = hi << n | lo >> (64 - n); lo <<= n; past 64 the low word moves up.
            self.emit(a::logic_reg(true, 1, true, u, a::ZR, c, 0, 0));
            self.emit(a::lsr_imm(true, t, l, 1));
            self.emit(a::dp2(true, a::DP2_LSRV, t, t, u));
            self.emit(a::dp2(true, a::DP2_LSLV, h, h, c));
            self.emit(a::logic_reg(true, 1, false, h, h, t, 0, 0));
            self.emit(a::dp2(true, a::DP2_LSLV, l, l, c));
            self.emit(a::logic_imm(true, 3, a::ZR, c, a::logical_imm(64, true)));
            self.emit(a::csel(true, 0, 0, h, l, h, a::NE));
            self.emit(a::csel(true, 0, 0, l, a::ZR, l, a::NE));
            return;
        }
        // lo = lo >> n | hi << (64 - n); hi >>= n; past 64 the high word moves down.
        self.emit(a::logic_reg(true, 1, true, u, a::ZR, c, 0, 0));
        self.emit(a::lsl_imm(true, t, h, 1));
        self.emit(a::dp2(true, a::DP2_LSLV, t, t, u));
        self.emit(a::dp2(true, a::DP2_LSRV, l, l, c));
        self.emit(a::logic_reg(true, 1, false, l, l, t, 0, 0));
        let sh = ast::pick(op == O_ASHR, a::DP2_ASRV, a::DP2_LSRV);
        self.emit(a::dp2(true, sh, t, h, c));
        if op == O_ASHR {
            self.emit(a::asr_imm(true, u, h, 63));
        } else {
            self.emit(a::mov_reg(true, u, a::ZR));
        }
        self.emit(a::logic_imm(true, 3, a::ZR, c, a::logical_imm(64, true)));
        self.emit(a::csel(true, 0, 0, l, t, l, a::NE));
        self.emit(a::csel(true, 0, 0, h, u, t, a::NE));
    }

    // Emit `rd = ra * m` (non-zero `m`) as 1-2 shift/add/sub instructions without touching NZCV.
    fn emit_mul_const(self: &mut Self, sf: bool, rd: u32, ra: u32, m: u64) bool {
        if m == 0 {
            return false;
        }
        let sh_lim: u32 = ast::pick(sf, 64u32, 32u32);
        let s = m.trailing_zeros() as u32;
        let odd = m >> s as u64;
        if odd == 1 && s < sh_lim {
            if s == 0 {
                if rd != ra {
                    self.emit(a::mov_reg(sf, rd, ra));
                }
            } else {
                self.emit(a::lsl_imm(sf, rd, ra, s));
            }
            return true;
        }
        if odd >= 3 && (odd - 1 & odd - 2) == 0 {
            let a = (odd - 1).trailing_zeros() as u32;
            if a < sh_lim && s < sh_lim {
                if s == 0 {
                    self.emit(a::addsub_reg(sf, 0, false, rd, ra, ra, 0, a));
                } else {
                    self.emit(a::addsub_reg(sf, 0, false, a::IP0, ra, ra, 0, a));
                    self.emit(a::lsl_imm(sf, rd, a::IP0, s));
                }
                return true;
            }
        }
        if odd >= 7 && odd < u64::MAX && (odd & odd + 1) == 0 {
            let a = (odd + 1).trailing_zeros() as u32;
            if a + s < sh_lim {
                self.emit(a::lsl_imm(sf, a::IP0, ra, a + s));
                self.emit(a::addsub_reg(sf, 1, false, rd, a::IP0, ra, 0, s));
                return true;
            }
        }
        return false;
    }

    // Emit `rd = rb +/- rn * m` (`rb != SP`, `tmp != rb`, `tmp != rn`) as 1-2 shift/add/sub ALU ops.
    fn emit_mul_add_const(self: &mut Self, sf: bool, sub: bool, rd: u32, rb: u32, rn: u32, m: u64, tmp: u32) bool {
        if m == 0 {
            return false;
        }
        let sh_lim: u32 = ast::pick(sf, 64u32, 32u32);
        let s = m.trailing_zeros() as u32;
        let odd = m >> s as u64;
        if odd == 1 && s < sh_lim {
            self.emit(a::addsub_reg(sf, sub as u32, false, rd, rb, rn, 0, s));
            return true;
        }
        if odd >= 3 && (odd - 1 & odd - 2) == 0 {
            let a = (odd - 1).trailing_zeros() as u32;
            if a < sh_lim && s < sh_lim {
                self.emit(a::addsub_reg(sf, 0, false, tmp, rn, rn, 0, a));
                self.emit(a::addsub_reg(sf, sub as u32, false, rd, rb, tmp, 0, s));
                return true;
            }
        }
        if odd >= 7 && odd < u64::MAX && (odd & odd + 1) == 0 {
            let a = (odd + 1).trailing_zeros() as u32;
            if a + s < sh_lim {
                self.emit(a::addsub_reg(sf, ast::pick(sub, 0u32, 1u32), false, tmp, rb, rn, 0, s));
                self.emit(a::addsub_reg(sf, ast::pick(sub, 1u32, 0u32), false, rd, tmp, rn, 0, a + s));
                return true;
            }
        }
        return false;
    }

    fn ovf_op(self: &mut Self, i: u32, t: Inst) bool {
        let ty = t.ty;
        let op = t.op;
        let signed = t.aux == OV_SIGNED;
        let bits = type_bits(ty, self.cr.ptr);
        let sf = bits == 64;
        let mut cc = a::NE;
        if bits < 32 {
            let ra = self.ext(t.a, signed, bits);
            let rb = self.ext(t.b, signed, bits);
            let rd = self.def_step(i) as u32;
            if op == O_ADDO {
                self.emit(a::addsub_reg(false, 0, false, rd, ra, rb, 0, 0));
            } else if op == O_SUBO {
                self.emit(a::addsub_reg(false, 1, false, rd, ra, rb, 0, 0));
            } else {
                self.emit(a::mul(false, rd, ra, rb));
            }
            // Overflow: the 32-bit result differs from its own extension of the low bits.
            let opt = ast::pick(signed, 4u32, 0u32) + ast::pick(bits == 16, 1u32, 0u32);
            self.emit(a::addsub_ext(false, 1, true, a::ZR, rd, rd, opt, 0));
        } else {
            let mut k: u64 = 0;
            if op == O_MULO {
                let kb = self.cr.const_of(t.b, &mut k);
                let ka = !kb && self.cr.const_of(t.a, &mut k);
                if kb || ka {
                    let va = ast::pick(kb, t.a, t.b);
                    let ra = self.reg(va) as u32;
                    let rd = self.def_step(i) as u32;
                    let need_res = self.cr.lv.uses[self.cr.vx(i) as usize] != 0;
                    let max_u = mask_of(bits);
                    let m = k & max_u;
                    if m == 0 {
                        if need_res {
                            self.mov_imm(rd as u8, 0, sf);
                        }
                        self.emit(a::addsub_reg(sf, 1, true, a::ZR, a::ZR, a::ZR, 0, 0));
                        self.flag_set(i, a::NE);
                        return true;
                    }
                    if m == 1 {
                        if need_res && rd != ra {
                            self.emit(a::mov_reg(sf, rd, ra));
                        }
                        self.emit(a::addsub_reg(sf, 1, true, a::ZR, a::ZR, a::ZR, 0, 0));
                        self.flag_set(i, a::NE);
                        return true;
                    }
                    if !signed {
                        if m == 2 {
                            self.emit(a::addsub_reg(sf, 0, true, rd, ra, ra, 0, 0));
                            self.flag_set(i, a::HS);
                            return true;
                        }
                        if (m & m - 1) == 0 {
                            let s = m.trailing_zeros() as u32;
                            let top = ~(max_u >> s as u64) & max_u;
                            let li = a::logical_imm(top, sf);
                            if need_res && rd != ra {
                                self.emit(a::lsl_imm(sf, rd, ra, s));
                                self.emit(a::logic_imm(sf, 3, a::ZR, ra, li));
                            } else {
                                self.emit(a::logic_imm(sf, 3, a::ZR, ra, li));
                                if need_res {
                                    self.emit(a::lsl_imm(sf, rd, ra, s));
                                }
                            }
                            self.flag_set(i, a::NE);
                            return true;
                        }
                        let limit = max_u / m;
                        if limit < 4096 || self.imm_insts(limit, sf) <= 2 {
                            if need_res && rd != ra {
                                if !self.emit_mul_const(sf, rd, ra, m) {
                                    self.mov_imm(a::IP1 as u8, m, sf);
                                    self.emit(a::mul(sf, rd, ra, a::IP1));
                                }
                            }
                            if limit < 4096 {
                                self.emit(a::cmp_imm(sf, ra, limit as u32));
                            } else {
                                self.mov_imm(a::IP0 as u8, limit, sf);
                                self.emit(a::addsub_reg(sf, 1, true, a::ZR, ra, a::IP0, 0, 0));
                            }
                            if need_res && rd == ra {
                                if !self.emit_mul_const(sf, rd, ra, m) {
                                    self.mov_imm(a::IP1 as u8, m, sf);
                                    self.emit(a::mul(sf, rd, ra, a::IP1));
                                }
                            }
                            self.flag_set(i, a::HI);
                            return true;
                        }
                        self.mov_imm(a::IP1 as u8, m, sf);
                        if !sf {
                            self.emit(a::mull(false, rd, ra, a::IP1));
                            self.emit(a::logic_imm(true, 3, a::ZR, rd, a::logical_imm(0xFFFFFFFF00000000u64, true)));
                        } else {
                            self.emit(a::mulh(false, a::IP0, ra, a::IP1));
                            if need_res {
                                self.emit(a::mul(true, rd, ra, a::IP1));
                            }
                            self.emit(a::cmp_imm(true, a::IP0, 0));
                        }
                        self.flag_set(i, a::NE);
                        return true;
                    }
                    if m == max_u {
                        self.emit(a::addsub_reg(sf, 1, true, rd, a::ZR, ra, 0, 0));
                        self.flag_set(i, a::VS);
                        return true;
                    }
                    if m == 2 {
                        self.emit(a::addsub_reg(sf, 0, true, rd, ra, ra, 0, 0));
                        self.flag_set(i, a::VS);
                        return true;
                    }
                    if (m & m - 1) == 0 && m < 1u64 << (bits - 1) as u64 {
                        let s = m.trailing_zeros() as u32;
                        if !need_res {
                            self.emit(a::lsl_imm(sf, a::IP0, ra, s));
                            self.emit(a::addsub_reg(sf, 1, true, a::ZR, ra, a::IP0, 2, s));
                        } else if rd != ra {
                            self.emit(a::lsl_imm(sf, rd, ra, s));
                            self.emit(a::addsub_reg(sf, 1, true, a::ZR, ra, rd, 2, s));
                        } else {
                            self.emit(a::lsl_imm(sf, a::IP0, ra, s));
                            self.emit(a::addsub_reg(sf, 1, true, a::ZR, ra, a::IP0, 2, s));
                            self.emit(a::mov_reg(sf, rd, a::IP0));
                        }
                        self.flag_set(i, a::NE);
                        return true;
                    }
                    self.mov_imm(a::IP1 as u8, m, sf);
                    if !sf {
                        self.emit(a::mull(true, rd, ra, a::IP1));
                        self.emit(a::addsub_ext(true, 1, true, a::ZR, rd, rd, 6, 0));
                    } else {
                        self.emit(a::mulh(true, a::IP0, ra, a::IP1));
                        self.emit(a::mul(true, rd, ra, a::IP1));
                        self.emit(a::addsub_reg(true, 1, true, a::ZR, a::IP0, rd, 2, 63));
                    }
                    self.flag_set(i, a::NE);
                    return true;
                }
            }
            let imm = (op == O_ADDO || op == O_SUBO) && self.cr.const_of(t.b, &mut k) && k < 4096;
            // A register form reads xzr for 0 (`negs`); the immediate form's 31 is sp.
            let ra = if imm {
                self.reg(t.a)
            } else {
                self.reg_or_zr(t.a, t.ty)
            } as u32;
            let rb = if imm {
                a::ZR
            } else {
                self.reg(t.b) as u32
            };
            let rd = self.def_step(i) as u32;
            if op == O_ADDO || op == O_SUBO {
                let sub = op == O_SUBO;
                if imm {
                    self.emit(a::addsub_imm(sf, sub as u32, true, rd, ra, k as u32, false));
                } else {
                    self.emit(a::addsub_reg(sf, sub as u32, true, rd, ra, rb, 0, 0));
                }
                cc = if signed {
                    a::VS
                } else if sub {
                    a::LO
                } else {
                    a::HS
                };
            } else if !sf {
                self.emit(a::mull(signed, rd, ra, rb));
                if signed {
                    self.emit(a::addsub_ext(true, 1, true, a::ZR, rd, rd, 6, 0));
                } else {
                    self.emit(a::logic_imm(true, 3, a::ZR, rd, a::logical_imm(0xFFFFFFFF00000000u64, true)));
                }
            } else if signed {
                self.emit(a::mulh(true, a::IP0, ra, rb));
                self.emit(a::mul(true, rd, ra, rb));
                self.emit(a::addsub_reg(true, 1, true, a::ZR, a::IP0, rd, 2, 63));
            } else {
                // The product only when read (`checked_mul`'s test reads the flag alone).
                self.emit(a::mulh(false, a::IP0, ra, rb));
                if self.cr.lv.uses[self.cr.vx(i) as usize] != 0 {
                    self.emit(a::mul(true, rd, ra, rb));
                }
                self.emit(a::cmp_imm(true, a::IP0, 0));
            }
        }
        self.flag_set(i, cc);
        return true;
    }

    // The flag of instruction `i`, condition `cc`: kept for the sum with it (`lv::FOLD_ADC`), for the branch
    // right after, or set into its own register.
    fn flag_set(self: &mut Self, i: u32, cc: u32) {
        let f = self.cr.lv.flag_of[i as usize];
        if f != NONE {
            if self.cr.lv.carry[i as usize] == lv::CARRY_LO {
                // The flags hold it.
            } else if self.cr.fusable(i, VFLAG | i) {
                self.cr.cond = Cond { inst: f, cc: cc };
            } else if self.cr.lv.uses[f as usize] != 0 {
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
                self.emit(a::cset(false, r, cc));
                self.cr.va.index_mut(f as usize).clean = true;
                self.cr.cond = Cond { inst: f, cc: cc };
                self.tested(f, cc);
            }
        }
    }

    // Sum or difference `i` (`t`) with the carry or borrow of the `addo` or `subo` before it, which the
    // flags hold (`lv::FOLD_ADC`): `adc` or `sbc` of its folded sum's or difference's operands, `adcs` or
    // `sbcs` for a link of a chain (`lv::CARRY_ADCS`); of a word and xzr when no sum folds (`lv::adc_word`).
    // A link's carry that no next link takes: set into its register.
    fn adc(self: &mut Self, i: u32, t: Inst) {
        let b = self.cr.b();
        let sub = t.op == O_SUB || t.op == O_SUBO;
        let w = lv::adc_word(b, &self.cr.lv.carry, i);
        let (ra, rb) = if w != VNONE {
            (self.reg_or_zr(w, t.ty) as u32, a::ZR)
        } else {
            let h = ast::pick(
                (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.carry[t.a as usize] == lv::CARRY_PART && b.insts[t.a as usize].op != O_ZEXT,
                t.a,
                t.b,
            );
            let s = b.insts[h as usize];
            (self.reg_or_zr(s.a, t.ty) as u32, self.reg_or_zr(s.b, t.ty) as u32)
        };
        let rd = self.def_step(i) as u32;
        let sets = self.cr.lv.carry[i as usize] == lv::CARRY_ADCS;
        self.emit(a::adc(type_bits(t.ty, self.cr.ptr) == 64, sub as u32, sets, rd, ra, rb));
        if sets && self.cr.lv.carry[i as usize + 1] != lv::CARRY_PART {
            self.flag_set(i, ast::pick(sub, a::LO, a::HS));
        }
    }

    // The join `i` of a chain's carries that no sum takes, or its test against 0 (`lv::CARRY_JOIN`): the
    // carry, or the borrow, of the sum before it, which the flags hold.
    fn carry_set(self: &mut Self, i: u32) {
        let (l, eq) = lv::join_link(self.cr.b(), i);
        let sub = self.cr.b().insts[l as usize].op == O_SUBO;
        self.cond_value(i, ast::pick(sub != eq, a::LO, a::HS), NONE);
    }

    fn convert(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true; // its use computes it (`lv::FOLD_ROT`: a rotation's amount)
        }
        let op = t.op;
        let from = self.cr.vt(t.a);
        let to = t.ty;
        if is_vec(from) || is_vec(to) {
            // Vectors of one size in v registers: the bits stay in the register.
            if op == O_BITCAST && in_vreg(from) && in_vreg(to) {
                let ra = self.reg(t.a);
                let _ = self.def_from(i, t.a, ra);
                return true;
            }
            if op == O_BITCAST && in_vreg(from) && is_int(to) && type_bytes(to, 8) == 8 && type_bytes(from, 8) == 8 {
                // An 8-byte vector in a v register as an integer: FMOV of its D register.
                let ra = self.reg(t.a);
                let rd = self.def(i);
                self.emit(a::fmov_gv(true, false, rd, ra - V0));
                return true;
            }
            if gc::convert_vec_mem(self, i, t, from, to) {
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
        // A zero extension of a value whose register holds nothing above its bits (a byte load's, or one
        // zero-extended earlier in this block) gives it another type.
        let ax = self.cr.vx(t.a) as usize;
        let rx = self.cr.va[ax].reg;
        let zclean = op == O_ZEXT && (fb == 8 || fb == 16 || fb == 32) && self.track_ok() && rx < 31 && self.tr.zbits[rx as usize] != 0 && self.tr.zbits[rx as usize] <= fb;
        let cz64 = op == O_ZEXT && self.cr.is_clean_z(t.a, true);
        let cz32 = op == O_ZEXT && tb <= 32 && self.cr.is_clean_z(t.a, false);
        if op == O_ZEXT && ((self.cr.va[ax].clean || zclean) && !self.cr.narrow(t.a) || cz64 || cz32) {
            let ra = self.reg(self.cr.narrow_src(t.a));
            let _ = self.def_from(i, self.cr.narrow_src(t.a), ra);
            self.cr.va.index_mut(i as usize).clean = !cz32 || cz64 || self.cr.va[ax].clean || zclean;
            return true;
        }
        // A 32-bit extension of a parameter the caller extended so (`arrived_ext`) is its register; the bits
        // above 32 are unknown (not `clean`).
        if (op == O_SEXT || op == O_ZEXT) && tb == 32 && self.cr.arrived_ext(t.a, op == O_SEXT) {
            let ra = self.reg(t.a);
            let _ = self.def_from(i, t.a, ra);
            return true;
        }
        if op == O_SEXT || op == O_ZEXT {
            let ra = self.reg(t.a) as u32;
            let rd = self.def_step(i);
            if op == O_SEXT {
                self.emit(a::sxt(tb == 64, rd, ra, fb));
            } else if fb == 32 {
                self.emit(a::mov_reg(false, rd, ra));
            } else if rd != ra && self.cr.va[ax].reg as u32 == ra && !self.cr.arrived_ext(t.a, true) && !self.cr.narrow(
                t.a,
            ) && self.cr.lv.uses[ax] >= 1 {
                let bk = self.cr.b().blocks[self.cr.lv.def_blk[i as usize] as usize];
                let end = (bk.start + bk.len).min(i + 17);
                let mut again = false;
                for j in i + 1..end {
                    let u = self.cr.b().insts[j as usize];
                    if u.a == t.a || u.b == t.a {
                        again = true;
                        break;
                    }
                }
                if again {
                    self.emit(a::uxt(ra, ra, fb));
                    self.move_reg(to, rd, ra as u8);
                } else {
                    self.emit(a::uxt(rd, ra, fb));
                }
            } else {
                self.emit(a::uxt(rd, ra, fb));
            }
            self.cr.va.index_mut(i as usize).clean = op == O_ZEXT;
            return true;
        }
        if op == O_TRUNC || op == O_PTRTOINT || op == O_INTTOPTR || op == O_BITCAST && !is_v(from) && !is_v(to) {
            // A truncation that readers zero-extend (`lv::Live::xtrunc`) is made extended once, folding a
            // single-use right shift into `ubfx` when present.
            if self.cr.lv.xtrunc[i as usize] {
                if (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] {
                    let s = self.cr.b().insts[t.a as usize];
                    let mut sh: u64 = 0;
                    let _ = self.cr.const_of(s.b, &mut sh);
                    let rn = self.reg(s.a);
                    let rd = if self.takes(i, s.a, rn) {
                        rn
                    } else {
                        self.cr.stepping = true;
                        self.def(i)
                    };
                    let sf = type_bits(self.cr.vt(t.a), self.cr.ptr) == 64;
                    self.emit(a::bitfield(sf, 2, rd, rn, sh as u32, sh as u32 + tb - 1));
                    self.cr.va.index_mut(i as usize).clean = true;
                    return true;
                }
                let ra = self.reg(t.a);
                if self.track_ok() && ra < 31 && self.tr.zbits[ra as usize] != 0 && self.tr.zbits[ra as usize] <= tb {
                    let _ = self.def_from(i, t.a, ra);
                    self.cr.va.index_mut(i as usize).clean = true;
                    return true;
                }
                let rd = if self.takes(i, t.a, ra) {
                    ra
                } else {
                    // The operand is read: the plan's register for the result may be its register.
                    self.cr.stepping = true;
                    self.def(i)
                };
                self.emit(a::uxt(rd, ra, tb));
                self.cr.va.index_mut(i as usize).clean = true;
                return true;
            }
            let ra = self.reg(t.a);
            let _ = self.def_from(i, t.a, ra);
            return true;
        }
        if op == O_BITCAST {
            let ra = self.reg(t.a);
            let rd = self.def_step(i);
            if is_v(from) {
                self.emit(a::fmov_gv(from == T_F64, false, rd, ra - V0));
            } else {
                self.emit(a::fmov_gv(to == T_F64, true, rd - V0, ra));
            }
            return true;
        }
        if op == O_FPEXT || op == O_FPTRUNC {
            let ra = self.reg(t.a);
            let rd = self.def_step(i);
            self.emit(a::fcvt(op == O_FPEXT, rd - V0, ra - V0));
            return true;
        }
        if op == O_SITOFP || op == O_UITOFP {
            let signed = op == O_SITOFP;
            let ra = if fb < 32 {
                self.ext(t.a, signed, fb)
            } else {
                self.reg(t.a)
            };
            let rd = self.def_step(i);
            self.emit(a::cvtf(fb == 64, to == T_F64, signed, rd - V0, ra));
            return true;
        }
        // A float to an integer: FCVTZ saturates and takes NaN to 0; an i8 or i16 clamps after.
        let signed = op == O_FPTOSI;
        let ra = self.reg(t.a);
        let rd = self.def_step(i) as u32;
        self.emit(a::fcvtz(tb == 64, from == T_F64, signed, rd, ra - V0));
        if tb < 32 && t.aux != CV_UNCHECKED {
            self.clamp_lane(rd as u8, tb, signed);
        }
        return true;
    }

    // Conversions to and from i128: extensions and truncation inline, floats through compiler-rt.
    fn convert128(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        let from = self.cr.vt(t.a);
        let to = t.ty;
        if op == O_SEXT || op == O_ZEXT {
            let fb = type_bits(from, self.cr.ptr);
            let ra = self.reg(t.a) as u32;
            let lo = self.tmp(false);
            let hi = self.tmp(false);
            if op == O_SEXT {
                self.emit(a::sxt(true, lo, ra, ast::pick(fb == 64, 64u32, fb)));
                self.emit(a::asr_imm(true, hi, lo, 63));
            } else {
                if fb == 64 {
                    self.emit(a::mov_reg(true, lo, ra));
                } else if fb == 32 {
                    self.emit(a::mov_reg(false, lo, ra));
                } else {
                    self.emit(a::uxt(lo, ra, fb));
                }
                self.emit(a::mov_reg(true, hi, a::ZR));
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
            let rd = self.def(i);
            self.sym_addr(rd, sym_a, sym_off);
            return true;
        }
        let (base, boff) = self.addr(t.a, 0);
        // Every form below reads the base.
        self.frame_use(base);
        if t.b == VNONE && off + boff == 0 && base != a::SP && base != a::FP {
            // The pointer itself (a reference's copy of it, `PTR_NONNULL`): its register when it dies here.
            let _ = self.def_from(i, t.a, base as u8);
            return true;
        }
        if t.b == VNONE {
            // A pointer's step takes the register of the loop parameter it passes to (`def_step`).
            let rd = self.def_step(i);
            self.add_off(rd, base, boff + off);
            return true;
        }
        let scale = scale_of(t);
        // An index that is a folded extension of a 32-bit value (`lv::FOLD_XUSE`): the sum extends its
        // register and shifts it by up to 4; another scale, which fits 32 bits, multiplies it as it is
        // (SMADDL, UMADDL).
        let xi = self.ext_use(t.b);
        if xi != 0 {
            let rw = self.reg(self.cr.b().insts[t.b as usize].a) as u32;
            // A base in a register: the one instruction that reads it and the index writes the result,
            // which may take the register of either.
            let rd = if base == a::SP || base == a::FP && boff != 0 {
                self.def(i)
            } else {
                self.def_step(i)
            } as u32;
            if scale != 0 && (scale & scale - 1) == 0 && scale <= 16 {
                let rb = if base == a::FP && boff != 0 {
                    self.add_off(rd as u8, base, boff);
                    rd
                } else {
                    base
                };
                self.emit(a::addsub_ext(true, 0, false, rd, rb, rw, xi, scale.trailing_zeros() as u32));
                self.add_imm_any(rd as u8, ast::pick(rb == base, boff, 0) + off);
                return true;
            }
            let rb = if base == a::SP || base == a::FP && boff != 0 {
                self.add_off(rd as u8, base, boff);
                rd
            } else {
                base
            };
            let xa = self.cr.b().insts[t.b as usize].a;
            let rw_z32 = xi == 2 && (self.val_clean(xa, rw, 32) || self.track_ok() && rw < 31 && self.tr.zbits[rw as usize] != 0 && self.tr.zbits[rw as usize] <= 32);
            if scale != 0 && (scale & scale - 1) == 0 {
                if xi == 2 {
                    self.emit(a::mov_reg(false, a::IP1, rw));
                } else {
                    self.emit(a::sxt(true, a::IP1, rw, 32));
                }
                self.emit(a::addsub_reg(true, 0, false, rd, rb, a::IP1, 0, scale.trailing_zeros() as u32));
            } else if self.cr.p().tail && scale <= 24 && scale.count_ones() == 2 {
                // `scale = (1 << s1) + (1 << s2)` (`s2 <= 4`, e.g. 3, 5, 6, 9, 10, 12, 17, 18, 20, 24):
                // two 1-cycle extended-register adds, no multiplier and no upper-bit cleanliness required.
                let s1 = scale.trailing_zeros() as u32;
                let s2 = (scale & scale - 1).trailing_zeros() as u32;
                self.emit(a::addsub_ext(true, 0, false, a::IP1, rb, rw, xi, s1));
                self.emit(a::addsub_ext(true, 0, false, rd, a::IP1, rw, xi, s2));
            } else if rw_z32 && self.emit_mul_add_const(true, false, rd, rb, rw, scale, a::IP1) {
                // Strength-reduced `rb + zext(rw) * scale` into two 1-cycle shift-add/sub ALU ops.
            } else {
                self.mov_imm(a::IP1 as u8, scale, true);
                self.emit(a::maddl(xi != 2, rd, rw, a::IP1, rb));
            }
            self.add_imm_any(rd as u8, ast::pick(rb == base, boff, 0) + off);
            return true;
        }
        let ity = self.cr.vt(t.b);
        let ib = type_bits(ity, self.cr.ptr);
        let ri = self.reg(t.b) as u32;
        // A frame base with an offset is summed into the result before the index is read; else one
        // instruction reads the base and the index, and the result may take the register of either.
        let rd = if base == a::SP || base == a::FP && boff != 0 {
            self.def(i)
        } else {
            self.def_step(i)
        } as u32;
        // The index sign-extended to 64 bits.
        let mut idx = ri;
        if ib < 64 {
            self.emit(a::sxt(true, a::IP0, ri, ib));
            idx = a::IP0;
        }
        // A frame base takes the extended-register form, which reads sp and shifts by up to 4.
        if (base == a::SP || base == a::FP) && scale != 0 && (scale & scale - 1) == 0 && scale <= 16 {
            self.emit(a::addsub_ext(true, 0, false, rd, base, idx, 3, scale.trailing_zeros() as u32));
            self.add_imm_any(rd as u8, boff + off);
            return true;
        }
        // Frame base with offset 0 and `scale = (2^a + 1) << s` (`s <= 4`): `add IP1, idx, idx, lsl #a`
        // + `add rd, sp/fp, IP1, uxtx #s` avoids materializing `sp` into `rd`.
        if base == a::SP && boff == 0 && scale >= 3 {
            let s = scale.trailing_zeros() as u32;
            let odd = scale >> s as u64;
            if s <= 4 && odd >= 3 && (odd - 1 & odd - 2) == 0 {
                let a = (odd - 1).trailing_zeros() as u32;
                if a < 64 {
                    self.emit(a::addsub_reg(true, 0, false, a::IP1, idx, idx, 0, a));
                    self.emit(a::addsub_ext(true, 0, false, rd, base, a::IP1, 3, s));
                    self.add_imm_any(rd as u8, off);
                    return true;
                }
            }
        }
        let rb = if base == a::SP || base == a::FP && boff != 0 {
            self.add_off(rd as u8, base, boff);
            rd
        } else {
            base
        };
        let roff = ast::pick(base == a::SP || base == a::FP && boff != 0, 0, boff);
        // The shifted-register form shifts by up to 63; strength-reduce `(2^a +/- 1) << s` strides.
        if scale != 0 && (scale & scale - 1) == 0 {
            self.emit(a::addsub_reg(true, 0, false, rd, rb, idx, 0, scale.trailing_zeros() as u32));
        } else if !self.emit_mul_add_const(true, false, rd, rb, idx, scale, a::IP1) {
            self.mov_imm(a::IP1 as u8, scale, true);
            self.emit(a::madd(true, false, rd, idx, a::IP1, rb));
        }
        self.add_imm_any(rd as u8, roff + off);
        return true;
    }

    // Whether a recent store (within 16 instructions, hopping up to 4 single-predecessor or hot loop-latch
    // blocks) wrote part of `[lo, lo + pair_size)` off `addr`, without writing the exact same full range
    // (`stp` / wide store). Suppressing `ldp` avoids partial store-to-load forwarding stalls.
    const fn store_fwd_hazard(self: &Self, i: u32, addr: Value, lo: i64, pair_size: i64) bool {
        let b = self.cr.b();
        let hi = lo + pair_size;
        let half = pair_size / 2;
        let start_bi = self.cr.lv.def_blk[i as usize];
        let mut bi = start_bi;
        let mut cur = i;
        let mut stop_at = b.blocks[bi as usize].start;
        let mut wrapped = false;
        let mut budget: u32 = 16;
        for _ in 0..4u32 {
            let bk = b.blocks[bi as usize];
            while cur > stop_at {
                cur -= 1;
                if budget == 0 {
                    return false;
                }
                budget -= 1;
                let s = b.insts[cur as usize];
                if s.op == O_STORE {
                    if s.a == addr {
                        let slo = (s.c as i32) as i64;
                        let ssz = type_bytes(self.cr.vt(s.b), self.cr.ptr) as i64;
                        if slo < hi && lo < slo + ssz {
                            if slo == lo && ssz == pair_size {
                                return false;
                            }
                            // An adjacent store covering the other half pairs into an exact `stp` of `[lo, hi)`.
                            if ssz == half && (slo == lo || slo == lo + half) {
                                let want = ast::pick(slo == lo, lo + half, lo);
                                let mut exact_pair = false;
                                if cur > bk.start {
                                    let p = b.insts[(cur - 1) as usize];
                                    if p.op == O_STORE && p.a == addr && (p.c as i32) as i64 == want && type_bytes(
                                        self.cr.vt(p.b),
                                        self.cr.ptr,
                                    ) as i64 == half {
                                        exact_pair = true;
                                    }
                                }
                                if !exact_pair && cur + 1 < bk.start + bk.len {
                                    let n = b.insts[(cur + 1) as usize];
                                    if n.op == O_STORE && n.a == addr && (n.c as i32) as i64 == want && type_bytes(
                                        self.cr.vt(n.b),
                                        self.cr.ptr,
                                    ) as i64 == half {
                                        exact_pair = true;
                                    }
                                }
                                if exact_pair {
                                    return false;
                                }
                            }
                            return true;
                        }
                    }
                    continue;
                }
                if s.op == O_CALL || s.op == O_CALLIND || s.op == O_MEMCPY || s.op == O_MEMSET || s.op == O_ASM || s.op == O_FENCE {
                    return false;
                }
            }
            if wrapped || budget == 0 || (bi + 1) as usize >= self.cr.lv.pat.len() {
                return false;
            }
            let p0 = self.cr.lv.pat[bi as usize];
            let p1 = self.cr.lv.pat[(bi + 1) as usize];
            let mut prev = NONE;
            if p1 - p0 == 1 {
                prev = self.cr.lv.preds[p0 as usize];
            } else if bi as usize < self.cr.lv.inner.len() && self.cr.lv.inner[bi as usize] == bi {
                // Loop header: follow a unique hot in-loop latch predecessor.
                let mut nl: u32 = 0;
                for q in p0..p1 {
                    let pr = self.cr.lv.preds[q as usize];
                    if (b.blocks[pr as usize].flags & BLOCK_RARE) != 0 {
                        continue;
                    }
                    let mut l = self.cr.lv.inner[pr as usize];
                    let mut inside = false;
                    for _ in 0..b.blocks.len() {
                        if l == NONE {
                            break;
                        }
                        if l == bi {
                            inside = true;
                            break;
                        }
                        l = self.cr.lv.parent[l as usize];
                    }
                    if inside {
                        prev = pr;
                        nl += 1;
                    }
                }
                if nl != 1 {
                    prev = NONE;
                }
            }
            if prev == NONE {
                return false;
            }
            bi = prev;
            let pbk = b.blocks[bi as usize];
            cur = if pbk.len != 0 {
                pbk.start + pbk.len - 1
            } else {
                pbk.start
            };
            if bi == start_bi {
                wrapped = true;
                stop_at = i + 1;
            } else {
                stop_at = pbk.start;
            }
        }
        return false;
    }

    // A matching access within eight instructions: one of the same access kind (`mkind`: an `i64` and a
    // `ptr` pair), the bytes after or before through the same address value. Crossing memory or control
    // flow is forbidden; a store's source must already exist where the pair executes. A load passes the
    // loads it does not pair with (but a volatile one) and never takes one an earlier pair took (`stepped`).
    const fn pair_next(self: &Self, i: u32) u32 {
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
        let t = b.insts[i as usize];
        let load = t.op == O_LOAD;
        if !load && t.op != O_STORE || (t.aux & MEM_VOLATILE) != 0 || self.cr.lv.fold[i as usize] || self.cr.lv.pfold[i as usize] {
            return NONE;
        }
        let ty = if load {
            t.ty
        } else {
            self.cr.vt(t.b)
        };
        let m = mkind(ty, load);
        if m != a::M_W && m != a::M_X && m != a::M_VS && m != a::M_VD && m != a::M_VQ || in_mem(ty) && !in_vreg(ty) {
            return NONE;
        }
        let size = type_bytes(ty, self.cr.ptr) as i64;
        let mut sy: u32 = 0;
        let mut add: i64 = 0;
        if self.sym_mem(t.a, t.c as i32, size as u32, &mut sy, &mut add) {
            return NONE;
        }
        for j in i + 1..(i + 9).min(bk.start + bk.len) {
            let u = b.insts[j as usize];
            if u.op == t.op {
                let uy = if load {
                    u.ty
                } else {
                    self.cr.vt(u.b)
                };
                let delta = (u.c as i32) as i64 - (t.c as i32) as i64;
                if u.a != t.a || mkind(uy, load) != m || delta != size && delta != -size || (u.aux & MEM_VOLATILE) != 0 || (u.aux & MEM_NONTEMPORAL) != (t.aux & MEM_NONTEMPORAL) || self.cr.lv.fold[j as usize] || self.cr.lv.pfold[j as usize] || load && self.stepped.contains(
                    &j,
                ) {
                    if load && (u.aux & MEM_VOLATILE) == 0 {
                        continue;
                    }
                    return NONE;
                }
                if load {
                    if self.cr.va[j as usize].home == H_FIXED {
                        return NONE;
                    }
                } else if (u.b & (VPARAM | VFLAG)) == 0 && u.b >= i || self.cr.lv.relay.len() != 0 && self.cr.lv.relay[j as usize] != NONE || self.cr.rstore[j as usize] != 0 {
                    return NONE;
                }
                return j;
            }
            let op = u.op;
            let pure = op == O_ICONST || op == O_FCONST || op == O_PTRADD || op == O_ADD || op == O_SUB || op == O_MUL || op == O_ADDO || op == O_SUBO || op >= O_AND && op <= O_NOT || op == O_ICMP || op == O_ZEXT || op == O_SEXT || op == O_TRUNC;
            if !pure || in_mem(u.ty) {
                return NONE;
            }
        }
        return NONE;
    }

    // Accesses `i` and `j` (`pair_next`) as one `ldp` or `stp` at `base` + the lower offset, when it fits the
    // pair's scaled 7 bits, post-indexed by pointer step `step` (`post_step`) unless NONE; the next one then
    // emits nothing. Whether it did.
    fn pair(self: &mut Self, i: u32, j: u32, base: u32, first_off: i64, step: u32) bool {
        let b = self.cr.b();
        let t = b.insts[i as usize];
        let u = b.insts[j as usize];
        let load = t.op == O_LOAD;
        let ty = if load {
            t.ty
        } else {
            self.cr.vt(t.b)
        };
        let size = type_bytes(ty, self.cr.ptr) as i64;
        let reverse = u.c as i32 < t.c as i32;
        let off = if reverse {
            first_off - size
        } else {
            first_off
        };
        if off % size != 0 {
            return false;
        }
        // Runs of four 8-byte stores of 0 at consecutive offsets: a zeroed q register, stored twice per 32
        // bytes (clang's `movi` and `stp q`). Past the reach of a pair of q registers, from x17 set to the
        // first store's address when one `add` sets it and two runs or more pay for it.
        let quads = if !load && j == i + 1 && !reverse && size == 8 && off % 16 == 0 && step == NONE {
            self.zero_quads(i)
        } else {
            0
        };
        let near = off >= -1024 && off + 32 * (quads as i64 - 1) <= 1008;
        if quads != 0 && (near || quads >= 2 && base != a::IP1 && off >= 0 && off < 4096) {
            self.frame_use(base);
            let (qb, qo) = if near {
                (base, off as i32)
            } else {
                self.emit(a::add_imm(true, a::IP1, base, off as u32));
                (a::IP1, 0)
            };
            // MOVI V31.2D, #0.
            self.emit(0x6F00E41F);
            let qmode = ast::pick((t.aux & MEM_NONTEMPORAL) != 0, 0u32, 2u32);
            for q in 0..quads {
                self.emit(a::ldstp(a::M_VQ, false, qmode, 31, 31, qb, qo + 32 * q as i32));
            }
            self.paired = i + 4 * quads - 1;
            return true;
        }
        if off < -64 * size || off > 63 * size {
            return false;
        }
        // In release builds with `a64mir` active, defer non-stepped `[sp, #off]` load pairing to
        // `pass4_pair_segment` so `pass3_postreg` and `pass3_segment` can forward/eliminate/promote
        // individual stack-slot loads (e.g. aggregate call results) first.
        if base == a::SP && load && off >= 0 && step == NONE && size <= 8 && self.cr.p().tail && (self.cr.opf & lv::OP_ASM) == 0 && (t.aux & MEM_NONTEMPORAL) == 0 && (u.aux & MEM_NONTEMPORAL) == 0 {
            return false;
        }
        let m = mkind(ty, load);
        let (ra, rb) = if load {
            let first = self.def(i);
            let vr = is_v(ty) || in_vreg(ty);
            let home = self.seg_take(j);
            let second = if home != NOREG {
                home
            } else {
                let nr = self.next_reg(j, 0);
                if nr != NOREG {
                    nr
                } else {
                    self.alloc(vr)
                }
            };
            self.cr.bind(j, second);
            (first, second)
        } else if in_vreg(ty) {
            (self.vec_use(t.b, V0 + 30), self.vec_use(u.b, V0 + 31))
        } else {
            (self.store_reg(t.b), self.store_reg(u.b))
        };
        let (r1, r2) = if reverse {
            (rb, ra)
        } else {
            (ra, rb)
        };
        let vr = m >= a::M_VB;
        let n1 = if vr {
            r1 - V0
        } else {
            r1
        };
        let n2 = if vr {
            r2 - V0
        } else {
            r2
        };
        self.frame_use(base);
        let nt = (t.aux & MEM_NONTEMPORAL) != 0;
        if step != NONE && !nt {
            self.emit(a::ldstp(m, load, 1, n1, n2, base, self.cr.b().insts[step as usize].c as i32));
            self.took_step(step);
        } else {
            self.emit(a::ldstp(m, load, ast::pick(nt, 0u32, 2u32), n1, n2, base, off as i32));
        }
        if load && !vr {
            self.cr.va.index_mut(i as usize).clean = size < 8;
            self.cr.va.index_mut(j as usize).clean = size < 8;
        }
        self.stepped.push(j);
        return true;
    }

    // The pointer step (`ptradd p, VNONE, k`, `k` within `lo` to `hi`, a multiple of `align`) that access
    // `i`, and the next one when `n` is 2, through block parameter `p` at offset 0 takes as its post-index
    // (`lir::loops::pointer_ivs`): the first instruction after them to read `p`, which nothing after reads,
    // that the back edge passes to `p` and `def_step` gives `p`'s register; none when a store writes `p`.
    // NONE for none. Its result's register is then `p`'s (`took_step`), locked until the access ends.
    fn post_step(self: &mut Self, i: u32, n: u32, lo: i64, hi: i64, align: i64) u32 {
        let b = self.cr.b();
        let t = b.insts[i as usize];
        let p = t.a;
        if t.c != 0 || p == VNONE || (p & VPARAM) == 0 || (p & VFLAG) != 0 || self.cr.lv.fold[i as usize] {
            return NONE;
        }
        for q in i..i + n {
            if b.insts[q as usize].op == O_STORE && self.cr.lv.seen(b.insts[q as usize].b) == p {
                return NONE;
            }
        }
        let ni = b.insts.len() as u32;
        let px = ni + (p & ~VPARAM);
        let va = self.cr.va[px as usize];
        if va.home != H_FIXED || va.reg == NOREG || self.cr.owner[va.reg as usize] != px {
            return NONE;
        }
        let k = self.cr.lv.def_blk[i as usize];
        let bk = b.blocks[k as usize];
        let tm = b.insts[(bk.start + bk.len - 1) as usize];
        for j in i + n..bk.start + bk.len {
            let us = self.cr.lv.uses_of(j);
            let mut reads = false;
            for q in 0..us.len() {
                reads = reads || us[q] == p;
            }
            if !reads {
                continue;
            }
            let s = b.insts[j as usize];
            let st = (s.c as i32) as i64;
            // `def_step`'s parameter register for a result that dies in its block.
            if s.op != O_PTRADD || s.a != p || s.b != VNONE || st < lo || st > hi || st % align != 0 || self.cr.lv.end[j as usize] != self.cr.pos || self.cr.lv.pos[k as usize] != self.cr.pos || self.cr.va[j as usize].home != H_NONE || self.step_else(
                j,
                va.reg,
            ) || self.cr.crosses_c(j) || self.cr.lv.back_param(b, tm, j, self.cr.pos) != px || self.cr.lv.end[px as usize] < self.cr.pos || self.cr.lv.reads_after(
                b,
                k,
                j,
                p,
            ) {
                return NONE;
            }
            self.cr.lock |= bit(va.reg);
            return j;
        }
        return NONE;
    }

    // Pointer step `j` (`post_step`), which the access took: its result in its parameter's register, as
    // `def_step` gives it; its instruction emits nothing.
    fn took_step(self: &mut Self, j: u32) {
        let b = self.cr.b();
        let s = b.insts[j as usize];
        let r = self.cr.va[(b.insts.len() as u32 + (s.a & ~VPARAM)) as usize].reg;
        let w = self.cr.va.index_mut(j as usize);
        w.reg = r;
        w.dirty = false;
        w.clean = false;
        self.stepped.push(j);
        // The plan gave the step that register (`step_else`): it holds it from here.
        if self.cr.lv.seg_val(j) {
            self.cr.seg_in(self.cr.lv.seg_of(j, self.cr.pos));
        }
    }

    // Whether pointer step `j` has a register that is not `r`, its parameter's: the plan's for it in this
    // block.
    const fn step_else(self: &Self, j: u32, r: u8) bool {
        if !self.cr.lv.seg_val(j) {
            return false;
        }
        let s = self.cr.lv.seg_of(j, self.cr.pos);
        return s == NONE || self.cr.seg_reg[s as usize] != r;
    }

    // How many runs of four stores from store `i` on in its block (at most ZERO_QUADS) each write 0 to 8
    // bytes, at consecutive offsets of one address, none volatile or through a folded index.
    const fn zero_quads(self: &Self, i: u32) u32 {
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
        let t = b.insts[i as usize];
        let mut n: u32 = 0;
        // The block's terminator ends it: a store is never the last instruction.
        while i + n < bk.start + bk.len - 1 && n < 4 * ZERO_QUADS {
            let u = b.insts[(i + n) as usize];
            let mut k: u64 = 1;
            if u.op != O_STORE || u.a != t.a || (u.c as i32) as i64 != (t.c as i32) as i64 + 8 * n as i64 || (u.aux & MEM_VOLATILE) != 0 || self.cr.lv.fold[(i + n) as usize] || is_v(
                self.cr.vt(u.b),
            ) || type_bytes(self.cr.vt(u.b), self.cr.ptr) != 8 || !self.cr.const_of(u.b, &mut k) || k != 0 {
                break;
            }
            n += 1;
        }
        return n / 4;
    }

    // The register a store writes value `v` from: the zero register for 0.
    fn store_reg(self: &mut Self, v: Value) u8 {
        let mut k: u64 = 0;
        return if !is_v(self.cr.vt(v)) && self.cr.const_of(v, &mut k) && k == 0 {
            a::ZR as u8
        } else {
            self.reg(v)
        };
    }

    fn load(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] || i == self.cr.ret_load {
            return true;
        }
        let ty = t.ty;
        // A part of a register-passed aggregate: its register already.
        for q in 0..self.cr.taken.len() {
            if self.cr.taken[q] as u32 == i {
                place::settle(self, i);
                return true;
            }
        }
        let mut partner = self.pair_next(i);
        let mut no_pair = false;
        if partner != NONE {
            let u = self.cr.b().insts[partner as usize];
            let size = type_bytes(ty, self.cr.ptr) as i64;
            let lo = (t.c as i32).min(u.c as i32) as i64;
            if self.store_fwd_hazard(i, t.a, lo, 2 * size) {
                partner = NONE;
                no_pair = true;
            }
        }
        if partner != NONE {
            let (base, off) = self.addr(t.a, t.c as i32);
            let size = type_bytes(ty, self.cr.ptr) as i64;
            let step = if partner == i + 1 && self.cr.b().insts[partner as usize].c as i32 > t.c as i32 {
                self.post_step(i, 2, -64 * size, 63 * size, size)
            } else {
                NONE
            };
            if self.pair(i, partner, base, off, step) {
                return true;
            }
        }
        let step = if in_mem(ty) && !in_vreg(ty) || partner != NONE {
            NONE
        } else {
            self.post_step(i, 1, -256, 255, 1)
        };
        if step != NONE {
            let (base, _) = self.addr(t.a, 0);
            let rd = if in_vreg(ty) {
                self.vec_def(i)
            } else {
                self.def_step(i)
            };
            // A v register's number within its file (v0 is 32).
            let rt = rd & 31;
            self.emit(a::ldst_post(mkind(ty, true), true, rt, base, self.cr.b().insts[step as usize].c as i32));
            self.cr.va.index_mut(i as usize).clean = !is_v(ty) && type_bits(ty, self.cr.ptr) < 64;
            self.took_step(step);
            return true;
        }
        if self.cr.lv.fold[i as usize] {
            let (rn, rm, sc, opt) = self.folded(i);
            let rd = if in_vreg(ty) {
                self.vec_def(i)
            } else {
                self.def_step(i)
            };
            self.mem_ix(mkind(ty, true), true, rd, rn, rm, sc, opt);
            self.cr.va.index_mut(i as usize).clean = !is_v(ty) && type_bits(ty, self.cr.ptr) < 64;
            return true;
        }
        let mut s: u32 = 0;
        let mut add: i64 = 0;
        if (!in_mem(ty) || in_vreg(ty)) && self.sym_mem(t.a, t.c as i32, type_bytes(ty, self.cr.ptr), &mut s, &mut add) {
            let rd = if in_vreg(ty) {
                self.vec_def(i)
            } else {
                self.def(i)
            };
            self.mem_sym(mkind(ty, true), true, rd, s, add);
            if !in_vreg(ty) {
                self.cr.va.index_mut(i as usize).clean = !is_v(ty) && type_bits(ty, self.cr.ptr) < 64;
            }
            return true;
        }
        let (base, off) = self.addr(t.a, t.c as i32);
        if in_vreg(ty) {
            let rd = self.vec_def(i);
            self.mem(mkind(ty, true), true, rd, base, off);
            if no_pair && self.code.len() != 0 {
                self.no_ldp.push((self.code.len() - 1) as u32);
            }
            return true;
        }
        if in_mem(ty) {
            if base == a::SP && self.cr.load_in_place(i, off) {
                return true;
            }
            let d = self.cr.mdef(i);
            self.copy_mem(a::SP, d, base, off, type_bytes(ty, self.cr.ptr));
            return true;
        }
        let rd = self.def_step(i);
        self.mem(mkind(ty, true), true, rd, base, off);
        if no_pair && self.code.len() != 0 {
            self.no_ldp.push((self.code.len() - 1) as u32);
        }
        self.cr.va.index_mut(i as usize).clean = !is_v(ty) && type_bits(ty, self.cr.ptr) < 64;
        return true;
    }

    fn ret_stores(self: &mut Self) {
        self.rparts = 0;
        if !self.cr.ret_stores(false) {
            return;
        }
        let rl = self.cr.self_lay.ret;
        for q in 0..rl.n as u32 {
            let pa = self.cr.self_lay.parts[(rl.p0 + q) as usize];
            self.rparts |= bit(preg(pa));
        }
    }

    fn store_val_reg(self: &mut Self, ty: u8, v: Value) u8 {
        let mut k: u64 = 0;
        if in_vreg(ty) {
            return self.vec_use(v, V0 + 30);
        }
        if !is_v(ty) && self.cr.const_of(v, &mut k) && k == 0 {
            return a::ZR as u8;
        }
        return self.reg(v);
    }

    fn store(self: &mut Self, t: Inst) bool {
        let ty = self.cr.vt(t.b);
        // A store a call takes the value of (`arg_relays`) writes nothing.
        if self.cr.lv.relay.len() != 0 && self.cr.lv.relay[self.cr.cur as usize] != NONE {
            return true;
        }
        // A store of the result's part: its run's first moves the run into the part registers.
        let c = self.cr.cur;
        if self.cr.rstore[c as usize] != 0 {
            if c == self.cr.b().blocks[self.cr.lv.def_blk[c as usize] as usize].start || self.cr.rstore[c as usize - 1] == 0 {
                let _ = gc::ret_moves(self, c, false);
            }
            return true;
        }
        if self.cr.is_alias_store(c, t) {
            return true;
        }
        let partner = self.pair_next(self.cr.cur);
        if partner != NONE {
            let (b0, off) = self.addr(t.a, t.c as i32);
            let base = self.save_ip1(b0);
            let size = type_bytes(ty, self.cr.ptr) as i64;
            let step = if partner == self.cr.cur + 1 && self.cr.b().insts[partner as usize].c as i32 > t.c as i32 {
                self.post_step(self.cr.cur, 2, -64 * size, 63 * size, size)
            } else {
                NONE
            };
            if self.pair(self.cr.cur, partner, base, off, step) {
                return true;
            }
        }
        let step = if in_mem(ty) && !in_vreg(ty) || partner != NONE {
            NONE
        } else {
            self.post_step(self.cr.cur, 1, -256, 255, 1)
        };
        if step != NONE {
            let (base, _) = self.addr(t.a, 0);
            let r = self.store_val_reg(ty, t.b) as u32;
            let rt = r - ast::pick(r >= V0 as u32, V0, 0);
            self.emit(a::ldst_post(mkind(ty, false), false, rt, base, self.cr.b().insts[step as usize].c as i32));
            self.took_step(step);
            return true;
        }
        if self.cr.lv.fold[self.cr.cur as usize] {
            let (rn, rm, sc, opt) = self.folded(self.cr.cur);
            let r = self.store_val_reg(ty, t.b);
            self.mem_ix(mkind(ty, false), false, r, rn, rm, sc, opt);
            return true;
        }
        if !in_vreg(ty) && in_mem(ty) {
            let (b0, off) = self.addr(t.a, t.c as i32);
            let base = self.save_ip1(b0);
            let (sb, so) = self.mloc(t.b);
            self.copy_mem(base, off, sb, so, type_bytes(ty, self.cr.ptr));
            return true;
        }
        // A folded symbol-relative 64-bit increment (`lv::FOLD_RMW` with `rmw_sym_inc`): load, add imm12,
        // and store back through `IP0` and one `adrp` in `IP1` without allocating a general-purpose register.
        if (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.cr.lv.pfold[t.b as usize] && lv::rmw_load(
            self.cr.b(),
            &self.cr.lv.pfold,
            t,
        ) != VNONE {
            let o = self.cr.b().insts[t.b as usize];
            let l = lv::rmw_load(self.cr.b(), &self.cr.lv.pfold, t);
            let other = ast::pick(o.a == l, o.b, o.a);
            let mut imm: u64 = 0;
            let _ = self.cr.const_of(other, &mut imm);
            let mut s: u32 = 0;
            let mut add: i64 = 0;
            if self.sym_mem(t.a, t.c as i32, 8, &mut s, &mut add) {
                let os = self.cr.osym_of(s);
                self.reloc(a::R_PAGE21, os, add);
                self.emit(a::adr(true, a::IP1, 0));
                self.reloc(a::R_PAGEOFF12, os, add);
                self.emit(a::ldst_uimm(a::M_X, true, a::IP0, a::IP1, 0));
                self.emit(a::add_imm(true, a::IP0, a::IP0, imm as u32));
                self.reloc(a::R_PAGEOFF12, os, add);
                self.emit(a::ldst_uimm(a::M_X, false, a::IP0, a::IP1, 0));
            } else {
                let (base, off) = self.addr(t.a, t.c as i32);
                self.mem(a::M_X, true, a::IP0 as u8, base, off);
                self.emit(a::add_imm(true, a::IP0, a::IP0, imm as u32));
                self.mem(a::M_X, false, a::IP0 as u8, base, off);
            }
            return true;
        }
        let mut s: u32 = 0;
        let mut add: i64 = 0;
        let sym = self.sym_mem(t.a, t.c as i32, type_bytes(ty, self.cr.ptr), &mut s, &mut add);
        let r = self.store_val_reg(ty, t.b);
        if sym {
            self.mem_sym(mkind(ty, false), false, r, s, add);
        } else {
            let (base, off) = self.addr(t.a, t.c as i32);
            self.mem(mkind(ty, false), false, r, base, off);
        }
        return true;
    }

    // `memcpy` and `memset`: inline for a constant size up to A64_MEM_INLINE bytes (overlapping copies up
    // to MEM_INLINE, loading every chunk before storing one); for run-time sizes in warm code, emit an
    // inline NEON fast path up to MEM_FAST_* bytes falling back to the C library routine above it.
    fn mem_block(self: &mut Self, i: u32, t: Inst) bool {
        let mut n: u64 = 0;
        let known = self.cr.const_of(t.c, &mut n);
        let overlap = t.op == O_MEMCPY && t.aux == MEM_OVERLAP;
        if known && n == 0 {
            return true; // no byte to write
        }
        let inline_lim = ast::pick(overlap, MEM_INLINE, A64_MEM_INLINE);
        if known && n <= inline_lim {
            let (db0, doff) = self.addr(t.a, 0);
            let db = self.save_ip1(db0);
            if t.op == O_MEMSET {
                let mut k: u64 = 0;
                let byte = if self.cr.const_of(t.b, &mut k) {
                    k & 0xFF
                } else {
                    0x100
                };
                let src = if byte == 0 {
                    a::ZR as u8
                } else if byte == 0x100 {
                    let rb = self.reg(t.b) as u32;
                    // Replicate the byte into every byte of x16.
                    self.emit(a::uxt(a::IP0, rb, 8));
                    self.mov_imm(a::IP1 as u8, 0x0101010101010101, true);
                    self.emit(a::mul(true, a::IP0, a::IP0, a::IP1));
                    a::IP0 as u8
                } else {
                    self.mov_imm(a::IP0 as u8, byte * 0x0101010101010101, true);
                    a::IP0 as u8
                };
                let mut at: u32 = 0;
                // 32-byte chunks by one STP of q31 holding the byte in each lane (`movi` of 0, else `dup` of the
                // byte x16 holds), where the pair form reaches every chunk's offset (clang's `movi` and `stp q`).
                if n >= 32 && qpair_fits(doff) && qpair_fits(doff + (n as i64 & ~31) - 32) {
                    if byte == 0 {
                        // MOVI V31.2D, #0.
                        self.emit(0x6F00E41F);
                    } else {
                        // DUP V31.16B, W16.
                        self.emit(0x4E010C00 | a::IP0 << 5 | 31);
                    }
                    self.frame_use(db);
                    while n as u32 - at >= 32 {
                        self.emit(a::ldstp(a::M_VQ, false, 2, 31, 31, db, (doff + at as i64) as i32));
                        at += 32;
                    }
                }
                // Then 16 bytes by one STP of the general register, 8, 4, 2 and 1 bytes.
                if n as u32 - at >= 16 && xpair_fits(doff + at as i64) {
                    self.frame_use(db);
                    self.emit(a::ldstp(a::M_X, false, 2, src, src, db, (doff + at as i64) as i32));
                    at += 16;
                }
                while at as u64 < n {
                    let left = n as u32 - at;
                    let step = chunk(left, 8);
                    self.mem(size_kind(step), false, src, db, doff + at as i64);
                    at += step;
                }
                return true;
            }
            let (sb, soff) = self.addr(t.b, 0);
            if !overlap || n <= 16 && (n & n - 1) == 0 {
                self.copy_mem(db, doff, sb, soff, n as u32);
                return true;
            }
            // Every chunk into a register first; two 16-byte chunks by one LDP and one STP where the pair
            // forms reach both of their offsets.
            let mut regs = Vector::<u8>::new();
            let mut at: u32 = 0;
            while at as u64 < n {
                let left = n as u32 - at;
                let step = chunk(left, 16);
                let r = self.tmp(step == 16);
                if left >= 32 && qpair_fits(soff + at as i64) && qpair_fits(doff + at as i64) {
                    let r2 = self.tmp(true);
                    self.frame_use(sb);
                    self.emit(a::ldstp(a::M_VQ, true, 2, r - V0, r2 - V0, sb, (soff + at as i64) as i32));
                    regs.push(r);
                    regs.push(r2);
                    at += 32;
                    continue;
                }
                self.mem(ast::pick(step == 16, a::M_VQ, size_kind(step)), true, r, sb, soff + at as i64);
                regs.push(r);
                at += step;
            }
            at = 0;
            let mut q: usize = 0;
            while q < regs.len() {
                let left = n as u32 - at;
                let step = chunk(left, 16);
                if left >= 32 && qpair_fits(soff + at as i64) && qpair_fits(doff + at as i64) {
                    self.frame_use(db);
                    self.emit(
                        a::ldstp(a::M_VQ, false, 2, regs[q] - V0, regs[q + 1] - V0, db, (doff + at as i64) as i32),
                    );
                    q += 2;
                    at += 32;
                    continue;
                }
                self.mem(ast::pick(step == 16, a::M_VQ, size_kind(step)), false, regs[q], db, doff + at as i64);
                q += 1;
                at += step;
            }
            return true;
        }
        let name = gc::mem_block_name(t, overlap);
        let vs: [Value; 3] = [t.a, t.b, t.c];
        if !self.pm && self.cr.mem_tail(i, t) {
            self.rt_args(vs);
            let os = self.cr.obj().sym(name);
            self.cr.tails.push(self.code.len() as u64 << 32 | os as u64);
            self.emit(a::b(0));
            self.cr.tail_ret = i + 1;
            return true;
        }
        if !known && !self.cr.rare(i) {
            let kind: usize = if t.op == O_MEMSET {
                let mut k: u64 = 0;
                ast::pick(self.cr.const_of(t.b, &mut k) && (k & 0xFF) == 0, 0usize, 1)
            } else {
                ast::pick(overlap, 3usize, 2)
            };
            if kind == 0 {
                let vs0: [Value; 2] = [t.a, t.c];
                let rs0: [u8; 2] = [0, 2];
                gc::rt_args(self, vs0, rs0, true);
            } else {
                self.rt_args(vs);
            }
            self.mem_fast_call(kind, name);
            self.reset_track();
            return true;
        }
        return self.rt_call(i, name, vs, T_NONE);
    }

    // Call a per-object shared NEON fast-path leaf stub (`__sc_out.mset0` / `mset` / `mcpy` / `mmov`)
    // for variable-size `O_MEMSET` / `O_MEMCPY`, emitting the stub once in warm `S_TEXT`.
    // Expects `(x0=dst, x1=byte/src, x2=len)` from `rt_args`; tail-branches to libc above `MEM_FAST_*`.
    fn mem_fast_call(self: &mut Self, kind: usize, name: str) {
        let mut sym = self.mem_stubs[kind];
        if sym == 0 {
            let mut ws = Vector::<u32>::new();
            let b_zero = ws.len() as u32;
            ws.push(a::cbz(true, false, 2, 0));
            let lim = if kind <= 1 {
                MEM_FAST_SET
            } else {
                ast::pick(kind == 3, MEM_FAST_MOVE, MEM_FAST_CPY)
            };
            ws.push(a::cmp_imm(true, 2, lim));
            let b_slow = ws.len() as u32;
            ws.push(a::bcond(a::HI, 0));
            if kind <= 1 {
                if kind == 0 {
                    // MOVI V31.2D, #0.
                    ws.push(0x6F00E41F);
                } else {
                    // DUP V31.16B, W1.
                    ws.push(0x4E010C00 | 1u32 << 5 | 31);
                }
                // x17 = end = x0 + x2
                ws.push(a::addsub_reg(true, 0, false, a::IP1, 0, 2, 0, 0));
                ws.push(a::cmp_imm(true, 2, 16));
                let b_lt16 = ws.len() as u32;
                ws.push(a::bcond(a::LO, 0));
                // 16..32 bytes: two overlapping 16-byte stores.
                ws.push(a::cmp_imm(true, 2, 32));
                let b_gt32 = ws.len() as u32;
                ws.push(a::bcond(a::HI, 0));
                ws.push(a::ldst_uimm(a::M_VQ, false, 31, 0, 0));
                ws.push(a::ldst_unscaled(a::M_VQ, false, 31, a::IP1, -16));
                ws.push(a::RET);
                // 33..64 bytes: two overlapping 32-byte pair stores.
                ws[b_gt32 as usize] = a::repatch(ws[b_gt32 as usize], ((ws.len() as u32 - b_gt32) * 4) as i32);
                ws.push(a::cmp_imm(true, 2, 64));
                let b_gt64 = ws.len() as u32;
                ws.push(a::bcond(a::HI, 0));
                ws.push(a::ldstp(a::M_VQ, false, 2, 31, 31, 0, 0));
                ws.push(a::ldstp(a::M_VQ, false, 2, 31, 31, a::IP1, -32));
                ws.push(a::RET);
                // 65..MEM_FAST_SET bytes: 64-byte unrolled NEON pair loop + trailing overlapping 64 bytes.
                ws[b_gt64 as usize] = a::repatch(ws[b_gt64 as usize], ((ws.len() as u32 - b_gt64) * 4) as i32);
                ws.push(a::sub_imm(true, a::IP1, a::IP1, 64));
                let loop_at = ws.len() as u32;
                ws.push(a::ldstp(a::M_VQ, false, 2, 31, 31, 0, 32));
                ws.push(a::ldstp(a::M_VQ, false, 1, 31, 31, 0, 64));
                ws.push(a::addsub_reg(true, 1, true, a::ZR, 0, a::IP1, 0, 0));
                ws.push(a::bcond(a::LO, ((loop_at as i64 - ws.len() as i64) * 4) as i32));
                ws.push(a::ldstp(a::M_VQ, false, 2, 31, 31, a::IP1, 0));
                ws.push(a::ldstp(a::M_VQ, false, 2, 31, 31, a::IP1, 32));
                ws.push(a::RET);
                // 1..15 bytes.
                ws[b_lt16 as usize] = a::repatch(ws[b_lt16 as usize], ((ws.len() as u32 - b_lt16) * 4) as i32);
                let b_lt8 = ws.len() as u32;
                ws.push(a::tbz(false, 2, 3, 0));
                ws.push(a::ldst_uimm(a::M_VD, false, 31, 0, 0));
                ws.push(a::ldst_unscaled(a::M_VD, false, 31, a::IP1, -8));
                ws.push(a::RET);
                ws[b_lt8 as usize] = a::repatch(ws[b_lt8 as usize], ((ws.len() as u32 - b_lt8) * 4) as i32);
                let b_lt4 = ws.len() as u32;
                ws.push(a::tbz(false, 2, 2, 0));
                ws.push(a::ldst_uimm(a::M_VS, false, 31, 0, 0));
                ws.push(a::ldst_unscaled(a::M_VS, false, 31, a::IP1, -4));
                ws.push(a::RET);
                ws[b_lt4 as usize] = a::repatch(ws[b_lt4 as usize], ((ws.len() as u32 - b_lt4) * 4) as i32);
                let b_lt2 = ws.len() as u32;
                ws.push(a::tbz(false, 2, 1, 0));
                ws.push(a::ldst_uimm(a::M_VH, false, 31, 0, 0));
                ws.push(a::ldst_unscaled(a::M_VH, false, 31, a::IP1, -2));
                ws.push(a::RET);
                ws[b_lt2 as usize] = a::repatch(ws[b_lt2 as usize], ((ws.len() as u32 - b_lt2) * 4) as i32);
                ws.push(a::ldst_uimm(a::M_VB, false, 31, 0, 0));
            } else {
                let overlap = kind == 3;
                // x16 = dst_end, x17 = src_end
                ws.push(a::addsub_reg(true, 0, false, a::IP0, 0, 2, 0, 0));
                ws.push(a::addsub_reg(true, 0, false, a::IP1, 1, 2, 0, 0));
                ws.push(a::cmp_imm(true, 2, 16));
                let b_lt16 = ws.len() as u32;
                ws.push(a::bcond(a::LO, 0));
                // 16..32 bytes: load both halves before storing either (overlap-safe).
                ws.push(a::cmp_imm(true, 2, 32));
                let b_gt32 = ws.len() as u32;
                ws.push(a::bcond(a::HI, 0));
                ws.push(a::ldst_uimm(a::M_VQ, true, 30, 1, 0));
                ws.push(a::ldst_unscaled(a::M_VQ, true, 31, a::IP1, -16));
                ws.push(a::ldst_uimm(a::M_VQ, false, 30, 0, 0));
                ws.push(a::ldst_unscaled(a::M_VQ, false, 31, a::IP0, -16));
                ws.push(a::RET);
                // 33..64 bytes: load all 4 Q regs before storing any (overlap-safe).
                ws[b_gt32 as usize] = a::repatch(ws[b_gt32 as usize], ((ws.len() as u32 - b_gt32) * 4) as i32);
                let mut b_gt64 = NONE;
                if !overlap {
                    ws.push(a::cmp_imm(true, 2, 64));
                    b_gt64 = ws.len() as u32;
                    ws.push(a::bcond(a::HI, 0));
                }
                ws.push(a::ldstp(a::M_VQ, true, 2, 28, 29, 1, 0));
                ws.push(a::ldstp(a::M_VQ, true, 2, 30, 31, a::IP1, -32));
                ws.push(a::ldstp(a::M_VQ, false, 2, 28, 29, 0, 0));
                ws.push(a::ldstp(a::M_VQ, false, 2, 30, 31, a::IP0, -32));
                ws.push(a::RET);
                // 65..MEM_FAST_CPY bytes (non-overlapping): 64-byte unrolled NEON pair loop + trailing 64 bytes.
                if !overlap {
                    ws[b_gt64 as usize] = a::repatch(ws[b_gt64 as usize], ((ws.len() as u32 - b_gt64) * 4) as i32);
                    ws.push(a::sub_imm(true, a::IP0, a::IP0, 64));
                    ws.push(a::sub_imm(true, a::IP1, a::IP1, 64));
                    let loop_at = ws.len() as u32;
                    ws.push(a::ldstp(a::M_VQ, true, 2, 30, 31, 1, 32));
                    ws.push(a::ldstp(a::M_VQ, true, 1, 28, 29, 1, 64));
                    ws.push(a::ldstp(a::M_VQ, false, 2, 30, 31, 0, 32));
                    ws.push(a::ldstp(a::M_VQ, false, 1, 28, 29, 0, 64));
                    ws.push(a::addsub_reg(true, 1, true, a::ZR, 0, a::IP0, 0, 0));
                    ws.push(a::bcond(a::LO, ((loop_at as i64 - ws.len() as i64) * 4) as i32));
                    ws.push(a::ldstp(a::M_VQ, true, 2, 28, 29, a::IP1, 0));
                    ws.push(a::ldstp(a::M_VQ, true, 2, 30, 31, a::IP1, 32));
                    ws.push(a::ldstp(a::M_VQ, false, 2, 28, 29, a::IP0, 0));
                    ws.push(a::ldstp(a::M_VQ, false, 2, 30, 31, a::IP0, 32));
                    ws.push(a::RET);
                }
                // 1..15 bytes (overlap-safe).
                ws[b_lt16 as usize] = a::repatch(ws[b_lt16 as usize], ((ws.len() as u32 - b_lt16) * 4) as i32);
                let b_lt8 = ws.len() as u32;
                ws.push(a::tbz(false, 2, 3, 0));
                ws.push(a::ldst_uimm(a::M_VD, true, 30, 1, 0));
                ws.push(a::ldst_unscaled(a::M_VD, true, 31, a::IP1, -8));
                ws.push(a::ldst_uimm(a::M_VD, false, 30, 0, 0));
                ws.push(a::ldst_unscaled(a::M_VD, false, 31, a::IP0, -8));
                ws.push(a::RET);
                ws[b_lt8 as usize] = a::repatch(ws[b_lt8 as usize], ((ws.len() as u32 - b_lt8) * 4) as i32);
                let b_lt4 = ws.len() as u32;
                ws.push(a::tbz(false, 2, 2, 0));
                ws.push(a::ldst_uimm(a::M_VS, true, 30, 1, 0));
                ws.push(a::ldst_unscaled(a::M_VS, true, 31, a::IP1, -4));
                ws.push(a::ldst_uimm(a::M_VS, false, 30, 0, 0));
                ws.push(a::ldst_unscaled(a::M_VS, false, 31, a::IP0, -4));
                ws.push(a::RET);
                ws[b_lt4 as usize] = a::repatch(ws[b_lt4 as usize], ((ws.len() as u32 - b_lt4) * 4) as i32);
                let b_lt2 = ws.len() as u32;
                ws.push(a::tbz(false, 2, 1, 0));
                ws.push(a::ldst_uimm(a::M_VH, true, 30, 1, 0));
                ws.push(a::ldst_unscaled(a::M_VH, true, 31, a::IP1, -2));
                ws.push(a::ldst_uimm(a::M_VH, false, 30, 0, 0));
                ws.push(a::ldst_unscaled(a::M_VH, false, 31, a::IP0, -2));
                ws.push(a::RET);
                ws[b_lt2 as usize] = a::repatch(ws[b_lt2 as usize], ((ws.len() as u32 - b_lt2) * 4) as i32);
                ws.push(a::ldst_uimm(a::M_VB, true, 30, 1, 0));
                ws.push(a::ldst_uimm(a::M_VB, false, 30, 0, 0));
            }
            ws[b_zero as usize] = a::repatch(ws[b_zero as usize], ((ws.len() as u32 - b_zero) * 4) as i32);
            ws.push(a::RET);
            let slow_at = ws.len() as u32;
            ws[b_slow as usize] = a::repatch(ws[b_slow as usize], ((slow_at - b_slow) * 4) as i32);
            let slow_rel = slow_at;
            ws.push(a::b(0));
            let sname = switch kind {
                0 => "__sc_out.mset0",
                1 => "__sc_out.mset",
                2 => "__sc_out.mcpy",
                _ => "__sc_out.mmov",
            };
            let o_e = self.cr.obj();
            let esym = o_e.sym(sname);
            let ext = o_e.sym(name);
            let mut target_sym = ext;
            if kind == 0 {
                // Split the rare `> MEM_FAST_SET` libc `memset` fallback into its own framed helper
                // so `__sc_out.mset0` stays genuinely frameless while `__sc_out.mset0.slow` carries
                // exact frame-record unwind metadata across `bl memset`.
                let mut sws = Vector::<u32>::new();
                let r_hi: u8 = ast::pick(self.elf, 18u8, 16u8);
                sws.push(a::ldstp(a::M_X, false, 3, a::FP, a::LR, a::SP, -16));
                sws.push(a::mov_sp(a::FP, a::SP));
                sws.push(a::sub_imm(true, a::SP, a::SP, 128));
                sws.push(a::ldstp(a::M_X, false, 2, 1, 2, a::SP, 0));
                sws.push(a::ldstp(a::M_X, false, 2, 3, 4, a::SP, 16));
                sws.push(a::ldstp(a::M_X, false, 2, 5, 6, a::SP, 32));
                sws.push(a::ldstp(a::M_X, false, 2, 7, 8, a::SP, 48));
                sws.push(a::ldstp(a::M_X, false, 2, 9, 10, a::SP, 64));
                sws.push(a::ldstp(a::M_X, false, 2, 11, 12, a::SP, 80));
                sws.push(a::ldstp(a::M_X, false, 2, 13, 14, a::SP, 96));
                sws.push(a::ldstp(a::M_X, false, 2, 15, r_hi, a::SP, 112));
                sws.push(a::mov_reg(false, 1, a::ZR));
                let bl_at = sws.len() as u32;
                sws.push(a::bl(0));
                sws.push(a::ldstp(a::M_X, true, 2, 15, r_hi, a::SP, 112));
                sws.push(a::ldstp(a::M_X, true, 2, 13, 14, a::SP, 96));
                sws.push(a::ldstp(a::M_X, true, 2, 11, 12, a::SP, 80));
                sws.push(a::ldstp(a::M_X, true, 2, 9, 10, a::SP, 64));
                sws.push(a::ldstp(a::M_X, true, 2, 7, 8, a::SP, 48));
                sws.push(a::ldstp(a::M_X, true, 2, 5, 6, a::SP, 32));
                sws.push(a::ldstp(a::M_X, true, 2, 3, 4, a::SP, 16));
                sws.push(a::ldstp(a::M_X, true, 2, 1, 2, a::SP, 0));
                sws.push(a::mov_sp(a::SP, a::FP));
                sws.push(a::ldstp(a::M_X, true, 1, a::FP, a::LR, a::SP, 16));
                sws.push(a::RET);
                let slow_sym = o_e.sym("__sc_out.mset0.slow");
                let slow_sz = (sws.len() * 4) as u32;
                let slow_off = o_e.define(slow_sym, ob::S_TEXT, 4, slow_sz, ob::SF_FUNC);
                o_e.put_words(ob::S_TEXT, &sws);
                o_e.reloc(ob::S_TEXT, a::R_BRANCH26, slow_off as u32 + bl_at * 4, ext, 0);
                if self.elf {
                    let empty = Vector::<u32>::new();
                    frame_rules(o_e, slow_sym, slow_sz, &empty, &empty);
                } else {
                    o_e.frames.push(
                        ob::OFrame { sym: slow_sym, size: slow_sz, cfi_at: 0, cfi_len: 0, compact: 0x04000000, off: 0 },
                    );
                }
                target_sym = slow_sym;
            }
            let sz = (ws.len() * 4) as u32;
            let at = o_e.define(esym, ob::S_TEXT, 4, sz, ob::SF_FUNC);
            o_e.put_words(ob::S_TEXT, &ws);
            o_e.reloc(ob::S_TEXT, a::R_BRANCH26, at as u32 + slow_rel * 4, target_sym, 0);
            if self.elf {
                let empty = Vector::<u32>::new();
                leaf_rules(o_e, esym, sz, &empty, &empty, 0, 0);
            } else {
                o_e.frames.push(ob::OFrame { sym: esym, size: sz, cfi_at: 0, cfi_len: 0, compact: 0x02000000, off: 0 });
            }
            sym = esym + 1;
            self.mem_stubs[kind] = sym;
        }
        self.reloc(a::R_BRANCH26, sym - 1, 0);
        self.emit(a::bl(0));
    }

    // The `y` of 32- or 64-bit select `t` that is `max(y, 0)` on a folded signed comparison of a value `x`
    // with 0 (`x < 0 ? 0 : y`, `x <= 0 ? 0 : y`, `x > 0 ? y : 0`, `x >= 0 ? y : 0`), `y` either `x` or of
    // its sign (`same_sign`); VNONE when not.
    const fn max_zero(self: &Self, t: Inst) Value {
        let bits = type_bits(t.ty, self.cr.ptr);
        if !is_int(t.ty) || bits != 32 && bits != 64 || (t.a & (VPARAM | VFLAG)) != 0 || !self.cr.lv.pfold[t.a as usize] || self.cr.lv.conj[t.a as usize] != 0 {
            return VNONE;
        }
        let c = self.cr.b().insts[t.a as usize];
        let mut z: u64 = 1;
        if c.op != O_ICMP || !self.cr.const_of(c.b, &mut z) || z != 0 || self.cr.vt(c.a) != t.ty {
            return VNONE;
        }
        let mut k: u64 = 1;
        let low = (c.aux == C_SLT || c.aux == C_SLE) && self.cr.const_of(t.b, &mut k) && k == 0;
        let high = (c.aux == C_SGT || c.aux == C_SGE) && self.cr.const_of(t.c, &mut k) && k == 0;
        let y = if low {
            t.c
        } else if high {
            t.b
        } else {
            return VNONE;
        };
        return ast::pick(y == c.a || self.same_sign(y, c.a), y, VNONE);
    }

    // FEAT_CSSC: integer select `t` (instruction `i`) of the two operands of an ordering comparison it
    // tests, `x < y ? x : y` or `x < y ? y : x` and the other orders, as their minimum or maximum (SMIN,
    // SMAX, UMIN, UMAX of the comparison's signedness): no comparison, no flags. A narrower type extends
    // both operands by that signedness first and takes the 32-bit form; a constant operand that fits 8
    // bits is the immediate form's. Whether it did.
    fn min_max(self: &mut Self, i: u32, t: Inst) bool {
        let bits = type_bits(t.ty, self.cr.ptr);
        if !self.cpu().cssc || !is_int(t.ty) || bits > 64 || (t.a & (VPARAM | VFLAG)) != 0 || self.cr.lv.conj[t.a as usize] != 0 {
            return false;
        }
        let c = self.cr.b().insts[t.a as usize];
        if c.op != O_ICMP || c.aux < C_SLT || c.aux > C_UGE || self.cr.vt(c.a) != t.ty {
            return false;
        }
        let direct = t.b == c.a && t.c == c.b;
        if !direct && !(t.b == c.b && t.c == c.a) {
            return false;
        }
        // `x < y ? x : y` is the minimum; a greater-than test or the swapped sides make the maximum.
        let less = c.aux == C_SLT || c.aux == C_SLE || c.aux == C_ULT || c.aux == C_ULE;
        let signed = signed_cond(c.aux);
        let opc = ast::pick(less == direct, 2u32, 0u32) | ast::pick(signed, 0u32, 1u32);
        let sf = bits == 64;
        let rn = if bits < 32 {
            self.ext(c.a, signed, bits)
        } else {
            self.reg(c.a)
        } as u32;
        let mut k: u64 = 0;
        let kv: i64 = if !self.cr.const_of(c.b, &mut k) {
            256
        } else if signed {
            sign_extend(k, bits)
        } else {
            k as i64
        };
        if a::minmax_imm_fits(opc, kv) {
            let rd = self.def_step(i) as u32;
            self.emit(a::minmax_imm(sf, opc, rd, rn, kv));
        } else {
            let rm = if bits < 32 {
                self.ext(c.b, signed, bits)
            } else {
                self.reg(c.b)
            } as u32;
            let rd = self.def_step(i) as u32;
            self.emit(a::dp2(sf, a::DP2_SMAX + opc, rd, rn, rm));
        }
        // A 32-bit operation clears the bits above; a narrower result is clean when zero-extended.
        self.cr.va.index_mut(i as usize).clean = bits == 32 || bits < 32 && !signed;
        return true;
    }

    // FEAT_CSSC: integer select `t` (instruction `i`) of `x` and its negation by the sign of `x`, `x < 0 ?
    // -x : x` (or `<= 0`, or `x > 0 ? x : -x`, `>= 0`), as ABS of `x`: no comparison, no flags. A narrower
    // type sign-extends `x` and takes the 32-bit form. Whether it did.
    fn abs_select(self: &mut Self, i: u32, t: Inst) bool {
        let bits = type_bits(t.ty, self.cr.ptr);
        if !self.cpu().cssc || !is_int(t.ty) || bits > 64 || (t.a & (VPARAM | VFLAG)) != 0 || self.cr.lv.conj[t.a as usize] != 0 {
            return false;
        }
        let c = self.cr.b().insts[t.a as usize];
        let mut z: u64 = 1;
        if c.op != O_ICMP || !self.cr.const_of(c.b, &mut z) || z != 0 || self.cr.vt(c.a) != t.ty {
            return false;
        }
        let below = c.aux == C_SLT || c.aux == C_SLE;
        if !below && c.aux != C_SGT && c.aux != C_SGE {
            return false;
        }
        let (neg, x) = if below {
            (t.b, t.c)
        } else {
            (t.c, t.b)
        };
        let (kind, base) = lv::cs_base(self.cr.b(), neg);
        if x != c.a || kind != lv::CS_NEG || base != x {
            return false;
        }
        let rn = if bits < 32 {
            self.ext(x, true, bits)
        } else {
            self.reg(x)
        } as u32;
        let rd = self.def_step(i) as u32;
        self.emit(a::dp1(bits == 64, a::DP1_ABS, rd, rn));
        self.cr.va.index_mut(i as usize).clean = bits == 32;
        return true;
    }

    // Whether value `y` is negative exactly when `x` is, `x` where so: `y` a select of `x` and a constant
    // at least 0 that it takes only where `x > k` (`k` at least -1) or `x >= k` (`k` at least 0), as a
    // clamp's upper bound.
    const fn same_sign(self: &Self, y: Value, x: Value) bool {
        if (y & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let s = self.cr.b().insts[y as usize];
        if s.op != O_SELECT || s.c != x || (s.a & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let q = self.cr.b().insts[s.a as usize];
        let bits = type_bits(s.ty, self.cr.ptr);
        let mut kv: u64 = 0;
        let mut kq: u64 = 0;
        if q.op != O_ICMP || q.a != x || !self.cr.const_of(s.b, &mut kv) || !self.cr.const_of(q.b, &mut kq) {
            return false;
        }
        let kvs = sign_extend(kv, bits);
        let kqs = sign_extend(kq, bits);
        return kvs >= 0 && (q.aux == C_SGT && kqs >= -1 || q.aux == C_SGE && kqs >= 0);
    }

    // Whether the flags the word `w` at code index `at` set still hold: it is there, and each word after it
    // writes no flags, as it is a move of an immediate, an `add`, `sub` or logical operation that sets no
    // flags, a conditional select, a load or a store.
    const fn flags_kept(self: &Self, at: u32, w: u32) bool {
        let n = self.code.len() as u32;
        if at >= n || self.code[at as usize] != w {
            return false;
        }
        for k in at + 1..n {
            let x = self.code[k as usize];
            let movw = (x & 0x1F800000) == 0x12800000;
            let logi = (x & 0x1F800000) == 0x12000000 && (x >> 29 & 3) != 3;
            let logr = (x & 0x1F000000) == 0x0A000000 && (x >> 29 & 3) != 3;
            let addi = (x & 0x1F000000) == 0x11000000 && (x >> 29 & 1) == 0;
            let addr = (x & 0x1F000000) == 0x0B000000 && (x >> 29 & 1) == 0;
            let csel = (x & 0x1FE00000) == 0x1A800000 && (x >> 29 & 1) == 0;
            let ldst = (x & 0x0A000000) == 0x08000000;
            let bfm = (x & 0x1F800000) == 0x13000000 || (x & 0x1F800000) == 0x13800000;
            let dp12 = (x & 0x5FE00000) == 0x5AC00000 || (x & 0x5FE00000) == 0x1AC00000;
            let dp3 = (x & 0x1F000000) == 0x1B000000;
            let adr = (x & 0x1F000000) == 0x10000000;
            if !(movw || logi || logr || addi || addr || csel || ldst || bfm || dp12 || dp3 || adr) {
                return false;
            }
        }
        return true;
    }

    // Whether `v` is provably 0 or 1, extending `zero_one` with block-param bools (`lv.bool_p`).
    const fn is_bool_val(self: &Self, v: Value, depth: u32) bool {
        let b = self.cr.b();
        if zero_one(b, v, depth) {
            return true;
        }
        if v == VNONE {
            return false;
        }
        if (v & VPARAM) != 0 {
            let p = (v & ~VPARAM) as usize;
            return p < self.cr.lv.bool_p.len() && self.cr.lv.bool_p[p];
        }
        if depth == 0 || (v & VFLAG) != 0 {
            return false;
        }
        let t = b.insts[v as usize];
        if !is_int(t.ty) {
            return false;
        }
        if t.op == O_AND {
            return self.is_bool_val(t.a, depth - 1) || self.is_bool_val(t.b, depth - 1);
        }
        if t.op == O_OR || t.op == O_XOR {
            return self.is_bool_val(t.a, depth - 1) && (self.is_bool_val(t.b, depth - 1) || t.op == O_XOR && int_bits(
                b,
                t.b,
            ) == Option::<u64>::Some(1));
        }
        if t.op == O_SELECT {
            return self.is_bool_val(t.b, depth - 1) && self.is_bool_val(t.c, depth - 1);
        }
        return (t.op == O_ZEXT || t.op == O_TRUNC) && self.is_bool_val(t.a, depth - 1);
    }

    // If `v` is `O_XOR(x, 1)` where `x` is a 0/1 bool, return `x`; else `VNONE`.
    const fn not_bool_src(self: &Self, v: Value) Value {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return VNONE;
        }
        let it = self.cr.b().insts[v as usize];
        if it.op != O_XOR {
            return VNONE;
        }
        let mut kv: u64 = 0;
        let x = if self.cr.const_of(it.b, &mut kv) && kv == 1 {
            it.a
        } else if self.cr.const_of(it.a, &mut kv) && kv == 1 {
            it.b
        } else {
            return VNONE;
        };
        if self.is_bool_val(x, ZO_DEPTH) {
            return x;
        }
        return VNONE;
    }

    fn select_op(self: &mut Self, i: u32, t: Inst) bool {
        let ty = t.ty;
        // `max(x, 0)`: `bic rd, x, x, asr #(bits - 1)`, no comparison.
        let mz = self.max_zero(t);
        if mz != VNONE {
            let bits = type_bits(ty, self.cr.ptr);
            let rx = self.reg(mz) as u32;
            let rd = self.def_step(i) as u32;
            self.emit(a::logic_reg(bits == 64, 0, true, rd, rx, rx, 2, bits - 1));
            return true;
        }
        if self.min_max(i, t) || self.abs_select(i, t) {
            return true;
        }
        let cx = self.cr.vx(t.a);
        let fc = self.folded_cmp(t.a);
        let nx = self.not_bool_src(t.a);
        let cc = if fc != NONE {
            fc
        } else if self.cr.pend.inst == cx && self.cr.pend.inst != NONE {
            self.cr.pend.cc
        } else if self.cr.btest_x == cx && self.flags_kept(self.btest_at, self.btest_w) {
            // An earlier select of the block tested it, and nothing since wrote the flags.
            self.cr.btest_cc
        } else if nx != VNONE && self.cr.pend.inst == self.cr.vx(nx) && self.cr.pend.inst != NONE {
            a::invert(self.cr.pend.cc)
        } else if nx != VNONE && self.cr.btest_x == self.cr.vx(nx) && self.flags_kept(self.btest_at, self.btest_w) {
            a::invert(self.cr.btest_cc)
        } else {
            let rc = self.reg(t.a);
            let clean = self.val_clean(t.a, rc, 8) || self.track_ok() && rc < 31 && self.tr.zbits[rc as usize] != 0 && self.tr.zbits[rc as usize] <= 8 || self.cr.arrived_ext(
                t.a,
                false,
            );
            if clean {
                let sf_cc = self.set_flags(rc, false, C_NE);
                if sf_cc != NONE {
                    self.tested(cx, sf_cc);
                    sf_cc
                } else {
                    self.emit(a::cmp_imm(false, rc, 0));
                    self.tested(cx, a::NE);
                    a::NE
                }
            } else {
                let mask: u64 = ast::pick(self.is_bool_val(t.a, ZO_DEPTH), 1u64, 0xFFu64);
                self.emit(a::logic_imm(false, 3, a::ZR, rc, a::logical_imm(mask, false)));
                self.tested(cx, a::NE);
                a::NE
            }
        };
        if in_mem(ty) {
            let ra = self.tmp(false);
            let (b1, o1) = self.mloc(t.b);
            self.add_off(ra, b1, o1);
            let rb = self.tmp(false);
            let (b2, o2) = self.mloc(t.c);
            self.add_off(rb, b2, o2);
            self.emit(a::csel(true, 0, 0, ra, ra, rb, cc));
            let d = self.cr.mdef(i);
            self.copy_mem(a::SP, d, ra, 0, type_bytes(ty, self.cr.ptr));
            return true;
        }
        if !is_v(ty) && self.cond_sel(i, t, cc) {
            return true;
        }
        // An integer 0 is the zero register.
        let rb = self.reg_or_zr(t.b, ty);
        let rc = self.reg_or_zr(t.c, ty);
        let rd = self.def_step(i);
        if is_v(ty) {
            self.emit(a::fcsel(ty == T_F64, rd - V0, rb - V0, rc - V0, cc));
        } else {
            let bits = type_bits(ty, self.cr.ptr);
            self.emit(a::csel(bits == 64, 0, 0, rd, rb, rc, cc));
            if bits == 32 || bits < 32 && self.val_clean(t.b, rb, bits) && self.val_clean(t.c, rc, bits) {
                self.cr.va.index_mut(i as usize).clean = true;
            }
        }
        return true;
    }

    // Integer select `t`, instruction `i`, on condition `cc` as one conditional instruction from one side
    // (`csinc`, `csinv`, `csneg`): a folded side that is a value plus 1, negated or inverted
    // (`lv::FOLD_CSEL`), or a side 1 or all ones, the other no constant 0 (the zero register gives it).
    // Whether it did.
    fn cond_sel(self: &mut Self, i: u32, t: Inst, cc: u32) bool {
        let bits = type_bits(t.ty, self.cr.ptr);
        let sf = bits == 64;
        let m = if sf {
            u64::MAX
        } else {
            (1u64 << bits as u64) - 1
        };
        let b = self.cr.b();
        let fb = (t.b & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.b as usize];
        let fc = (t.c & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.c as usize];
        if fb || fc {
            let (side, x, cond) = if fb {
                (t.b, t.c, a::invert(cc))
            } else {
                (t.c, t.b, cc)
            };
            // The other side (the zero register for 0), and the value the side steps from; `y - x` against
            // `x - y` negates it (`lv::neg_sub`).
            let (kind, base) = if lv::neg_sub(b, side, x) {
                (lv::CS_NEG, x)
            } else {
                lv::cs_base(b, side)
            };
            let rx = self.reg_or_zr(x, t.ty) as u32;
            let rm = if base == x {
                rx
            } else {
                self.reg(base) as u32
            };
            let rd = self.def_step(i) as u32;
            let (op, o2) = if kind == lv::CS_INC {
                (0u32, 1u32)
            } else if kind == lv::CS_NOT {
                (1u32, 0u32)
            } else {
                (1u32, 1u32)
            };
            self.emit(a::csel(sf, op, o2, rd, rx, rm, cond));
            if bits == 32 {
                self.cr.va.index_mut(i as usize).clean = true;
            }
            return true;
        }
        let mut kb: u64 = 0;
        let mut kc: u64 = 0;
        let cb = self.cr.const_of(t.b, &mut kb);
        let cc2 = self.cr.const_of(t.c, &mut kc);
        // `select(cc, 1, 0)` / `select(cc, 0, 1)` -> single `cset rd, cc` / `inv(cc)`.
        if cb && cc2 && ((kb & m) == 1 && (kc & m) == 0 || (kb & m) == 0 && (kc & m) == 1) {
            let rd = self.def_step(i) as u32;
            self.emit(a::cset(sf, rd, ast::pick((kb & m) == 1, cc, a::invert(cc))));
            self.cr.va.index_mut(i as usize).clean = true;
            return true;
        }
        // The other side may be a constant too, but 0, which `csel` with the zero register or `cset` takes.
        let ob = cb && !(cc2 && (kc & m) == 0) && ((kb & m) == 1 || (kb & m) == m);
        let oc = cc2 && !(cb && (kb & m) == 0) && ((kc & m) == 1 || (kc & m) == m);
        if !ob && !oc {
            return false;
        }
        let (x, k, cond) = if ob {
            (t.c, kb & m, a::invert(cc))
        } else {
            (t.b, kc & m, cc)
        };
        let rx = self.reg(x) as u32;
        let rd = self.def_step(i) as u32;
        // `csinc rd, x, zr` gives 1 where the condition fails, `csinv rd, x, zr` all ones.
        self.emit(a::csel(sf, (k != 1) as u32, (k == 1) as u32, rd, rx, a::ZR, cond));
        if bits == 32 || bits < 32 && k == 1 && self.val_clean(x, rx, bits) {
            self.cr.va.index_mut(i as usize).clean = true;
        }
        return true;
    }

    // Whether `v` is a float constant zero of either sign (`fcmp` against #0.0 compares it).
    const fn fzero(self: &Self, v: Value) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || self.cr.b().insts[v as usize].op != O_FCONST {
            return false;
        }
        let k = self.cr.b().insts[v as usize];
        let bits = k.b as u64 << 32 | k.a as u64;
        return if k.ty == T_F64 {
            bits << 1 == 0
        } else {
            (bits & 0x7FFFFFFF) == 0
        };
    }

    // Value `v` of type `ty` in a register: the zero register for an integer constant 0.
    fn reg_or_zr(self: &mut Self, v: Value, ty: u8) u8 {
        let mut k: u64 = 0;
        if !is_v(ty) && self.cr.const_of(v, &mut k) && k == 0 {
            return a::ZR as u8;
        }
        return self.reg(v);
    }

    // `va_arg`: the next variadic argument from the `va_list` at `t.a`. Apple's is a pointer to 8-byte
    // stack slots; the standard one reads the save areas while their registers last, then the stack.
    fn va_arg(self: &mut Self, i: u32, t: Inst) bool {
        let ra = self.reg(t.a) as u32;
        let ty = t.ty;
        let ap = self.tmp(false);
        let sz = type_bytes(ty, self.cr.ptr);
        let al16 = type_align(ty, self.cr.ptr) == 16;
        if self.apple {
            self.mem(a::M_X, true, ap, ra, 0);
            if sz > 16 {
                // Non-HFA/HVA values above 16 bytes (including >16B SIMD vectors) pass by reference in an
                // 8-byte slot on Apple arm64.
                let next = self.tmp(false);
                self.emit(a::add_imm(true, next, ap, 8));
                self.mem(a::M_X, false, next, ra, 0);
                self.mem(a::M_X, true, ap, ap, 0);
                gc::load_result_at(self, i, ty, ap, 0);
                return true;
            }
            if al16 {
                self.emit(a::add_imm(true, ap, ap, 15));
                self.emit(a::logic_imm(true, 0, ap, ap, a::logical_imm(~15u64, true)));
            }
        } else {
            self.va_std_addr(ty, ra, ap);
        }
        gc::load_result_at(self, i, ty, ap, 0);
        if self.apple {
            self.emit(a::add_imm(true, ap, ap, sz + 7 & ~7u32));
            self.mem(a::M_X, false, ap, ra, 0);
        }
        return true;
    }

    // `ap` = the address of the next variadic argument of type `ty` in the standard `va_list` at `ra`
    // ({stack, gr_top, vr_top, gr_offs, vr_offs}), which moves past it.
    fn va_std_addr(self: &mut Self, ty: u8, ra: u32, ap: u8) {
        let sz = type_bytes(ty, self.cr.ptr);
        let (vr, n, es, byref) = cc::va_place(self.cr.b(), ty, self.cr.ptr, self.cr.vregs);
        let off = self.tmp(false);
        let field: u32 = ast::pick(vr, 28, 24);
        let step = if vr {
            16 * n
        } else {
            8 * n
        };
        // From the save area while the offset stays at most 0 past the argument.
        self.mem(a::M_SW, true, off, ra, field);
        let w_stack = self.code.len() as u32;
        self.emit(a::tbz(false, off, 63, 0));
        if !vr && !byref && type_align(ty, self.cr.ptr) == 16 {
            self.emit(a::add_imm(true, off, off, 15));
            self.emit(a::logic_imm(true, 0, off, off, a::logical_imm(~15u64, true)));
        }
        self.emit(a::add_imm(true, ap, off, step));
        self.mem(a::M_W, false, ap, ra, field);
        self.emit(a::cmp_imm(true, ap, 0));
        let w_over = self.code.len() as u32;
        self.emit(a::bcond(a::GT, 0));
        self.mem(a::M_X, true, ap, ra, ast::pick(vr, 16i64, 8i64));
        self.emit(a::addsub_reg(true, 0, false, ap, ap, off, 0, 0));
        if vr && n > 1 {
            // One element per 16-byte register slot: gather them into a slot.
            let g = self.cr.slot_alloc(sz, 16);
            for k in 0..n {
                self.copy_mem(a::SP, g + k * es, ap, 16 * k, es);
            }
            self.add_off(ap, a::SP, g);
        }
        let w_done = self.code.len() as u32;
        self.emit(a::b(0));
        // From the stack: 8-byte slots, 16-aligned for a 16-byte alignment.
        self.here(w_stack);
        self.here(w_over);
        self.mem(a::M_X, true, ap, ra, 0);
        if type_align(ty, self.cr.ptr) == 16 && !byref {
            self.emit(a::add_imm(true, ap, ap, 15));
            self.emit(a::logic_imm(true, 0, ap, ap, a::logical_imm(~15u64, true)));
        }
        let used = if byref {
            8
        } else {
            sz + 7 & ~7u32
        };
        self.emit(a::add_imm(true, off, ap, used));
        self.mem(a::M_X, false, off, ra, 0);
        self.here(w_done);
        if byref {
            self.mem(a::M_X, true, ap, ap, 0);
        }
    }

    // Atomic loads, stores, read-modify-writes, compare-and-swaps and fences: an acquire load `ldapr`
    // with FEAT_LRCPC (`Package.rcpc`; a sequentially consistent one `ldar`); with LSE (`Package.lse`)
    // one instruction each, else a loop of exclusive loads and stores (`llsc_rmw`).
    fn atomic(self: &mut Self, i: u32, t: Inst) bool {
        let op = t.op;
        if op == O_FENCE {
            if (t.aux & 7) != MO_RELAXED {
                self.emit(a::DMB_ISH);
            }
            return true;
        }
        let ty = if op == O_ALOAD || op == O_ARMW {
            t.ty
        } else {
            self.cr.vt(t.b)
        };
        assert(!in_mem(ty) && !is_v(ty), "a64gen: an atomic access of a type the verifier rejects");
        let size = type_bytes(ty, self.cr.ptr).trailing_zeros() as u32;
        let ord = t.aux & 7;
        let acq = ord == MO_ACQUIRE || ord == MO_ACQ_REL || ord == MO_SEQ_CST;
        let rel = ord == MO_RELEASE || ord == MO_ACQ_REL || ord == MO_SEQ_CST;
        // Relaxed loads and stores use normal addressing modes (`[base, #off]` or `adrp` + `pageoff`)
        // and are recorded in `vol_ranges` so MIR passes never CSE/DSE/forward/reorder them.
        if op == O_ALOAD && !acq {
            let mut s: u32 = 0;
            let mut add: i64 = 0;
            let start = self.code.len() as u32;
            if self.sym_mem(t.a, t.c as i32, 1u32 << size, &mut s, &mut add) {
                let rd = self.def(i);
                self.mem_sym(size_kind(1u32 << size), true, rd, s, add);
            } else {
                let (base, off) = self.addr(t.a, t.c as i32);
                let rd = self.def_step(i);
                self.mem(size_kind(1u32 << size), true, rd, base, off);
            }
            if self.code.len() as u32 > start {
                self.vol_ranges.push(start as u64 << 32 | self.code.len() as u64);
            }
            self.cr.va.index_mut(i as usize).clean = size < 3;
            return true;
        }
        if op == O_ASTORE && !rel {
            let mut s: u32 = 0;
            let mut add: i64 = 0;
            let rv = self.reg(t.b);
            let start = self.code.len() as u32;
            if self.sym_mem(t.a, t.c as i32, 1u32 << size, &mut s, &mut add) {
                self.mem_sym(size_kind(1u32 << size), false, rv, s, add);
            } else {
                let (base, off) = self.addr(t.a, t.c as i32);
                self.mem(size_kind(1u32 << size), false, rv, base, off);
            }
            if self.code.len() as u32 > start {
                self.vol_ranges.push(start as u64 << 32 | self.code.len() as u64);
            }
            return true;
        }
        if op == O_ALOAD {
            let (base, off) = self.addr(t.a, t.c as i32);
            let rd = self.def_step(i) as u32;
            // Compute the offset address into x17 only after operand loads and `def_step` (which may use x17 for large stack offsets).
            let rp = if base == a::SP || base == a::FP || off != 0 {
                self.add_off(a::IP1 as u8, base, off);
                a::IP1
            } else {
                base
            };
            if ord == MO_ACQUIRE && self.cpu().rcpc {
                self.emit(a::ldapr(size, rd, rp));
            } else {
                self.emit(a::ldar(size, true, rd, rp));
            }
            self.cr.va.index_mut(i as usize).clean = size < 3;
            return true;
        }
        if op == O_ASTORE {
            let rv = self.reg(t.b) as u32;
            let (base, off) = self.addr(t.a, t.c as i32);
            let rp = if base == a::SP || base == a::FP || off != 0 {
                self.add_off(a::IP1 as u8, base, off);
                a::IP1
            } else {
                base
            };
            self.emit(a::ldar(size, false, rv, rp));
            return true;
        }
        if op == O_ARMW {
            let r = t.aux >> 4;
            let rv = self.reg(t.b) as u32;
            let (base, off) = self.addr(t.a, t.c as i32);
            // One instruction with LSE, which reads its operands before it writes: a dying one's register.
            let rd = self.def_step(i) as u32;
            if !self.cpu().lse {
                let need_ip1 = base == a::SP || base == a::FP || off != 0;
                // The old value's register, which the loop reads after the load: not one of the operands.
                let o = if rd == rv || !need_ip1 && rd == base {
                    self.tmp(false) as u32
                } else {
                    rd
                };
                let s = self.tmp(false) as u32;
                let rp = if need_ip1 {
                    self.add_off(a::IP1 as u8, base, off);
                    a::IP1
                } else {
                    base
                };
                self.llsc_rmw(size, r, acq, rel, rv, rd, rp, o, s);
                self.cr.va.index_mut(i as usize).clean = size < 3;
                return true;
            }
            let rp = if base == a::SP || base == a::FP || off != 0 {
                self.add_off(a::IP1 as u8, base, off);
                a::IP1
            } else {
                base
            };
            let mut src = rv;
            let opc = if r == RMW_XCHG {
                a::LSE_SWP
            } else if r == RMW_ADD {
                a::LSE_ADD
            } else if r == RMW_SUB {
                self.emit(a::addsub_reg(true, 1, false, a::IP0, a::ZR, rv, 0, 0));
                src = a::IP0;
                a::LSE_ADD
            } else if r == RMW_AND {
                self.emit(a::logic_reg(true, 1, true, a::IP0, a::ZR, rv, 0, 0));
                src = a::IP0;
                a::LSE_CLR
            } else if r == RMW_OR {
                a::LSE_SET
            } else {
                a::LSE_EOR
            };
            self.emit(a::lse(size, opc, acq, rel, src, rd, rp));
            self.cr.va.index_mut(i as usize).clean = size < 3;
            return true;
        }
        // Compare and swap: x16 takes the expected value and receives the old one.
        // A failure order stronger than the success order strengthens it, as C does.
        let fo = t.aux >> 3 & 7;
        let acq2 = acq || fo == MO_ACQUIRE || fo == MO_SEQ_CST;
        let rel2 = rel || fo == MO_SEQ_CST;
        let re = self.reg(t.b) as u32;
        let rn = self.reg(t.c) as u32;
        let (base, off) = self.addr(t.a, 0);
        let s = if self.cpu().lse {
            0u32
        } else {
            self.tmp(false) as u32
        };
        let rp = if base == a::SP || base == a::FP || off != 0 {
            self.add_off(a::IP1 as u8, base, off);
            a::IP1
        } else {
            base
        };
        if self.cpu().lse {
            self.emit(a::mov_reg(true, a::IP0, re));
            self.emit(a::cas(size, acq2, rel2, a::IP0, rn, rp));
            self.cmp_old(size, re);
        } else {
            // x16 takes the old value; the store runs when it equals the expected one, again while
            // another write broke the exclusive access. The flags hold the last comparison.
            let top = self.code.len();
            self.emit(a::ldxr(size, acq2, a::IP0, rp));
            self.cmp_old(size, re);
            let ne = self.code.len() as u32;
            self.emit(a::bcond(a::NE, 0));
            self.emit(a::stxr(size, rel2, s, rn, rp));
            self.emit(a::cbz(false, true, s, (top as i32 - self.code.len() as i32) * 4));
            self.here(ne);
        }
        if self.cr.fusable(i, i) {
            self.cr.cond = Cond { inst: self.cr.vx(i), cc: a::EQ };
            return true;
        }
        // Written by the last instruction, after every read: a dying operand's register may take it.
        let rd = if self.takes(i, t.a, rp as u8) {
            rp
        } else if self.takes(i, t.b, re as u8) {
            re
        } else if self.takes(i, t.c, rn as u8) {
            rn
        } else {
            self.def(i) as u32
        };
        self.emit(a::cset(false, rd, a::EQ));
        if self.cr.next_reads(i, i) {
            self.cr.cond = Cond { inst: self.cr.vx(i), cc: a::EQ };
        }
        self.cr.va.index_mut(i as usize).clean = true;
        return true;
    }

    // The flags of x16 (an atomic's old value, `1 << size` bytes) against the expected value in `re`, whose
    // bits above them may be any.
    fn cmp_old(self: &mut Self, size: u32, re: u32) {
        let sf = size == 3;
        if size < 2 {
            self.emit(a::addsub_ext(false, 1, true, a::ZR, a::IP0, re, size, 0));
        } else {
            self.emit(a::addsub_reg(sf, 1, true, a::ZR, a::IP0, re, 0, 0));
        }
    }

    // Read-modify-write `r` (RMW_*) of `1 << size` bytes at `rp` with `rv` without LSE: the old value
    // (into `rd`) by an exclusive load, the new one into x16, an exclusive store, again while another
    // write broke the exclusive access. `acq` and `rel` order the load and the store (both for a
    // sequentially consistent one, as GCC's loop).
    fn llsc_rmw(self: &mut Self, size: u32, r: u32, acq: bool, rel: bool, rv: u32, rd: u32, rp: u32, o: u32, s: u32) {
        let sf = size == 3;
        let top = self.code.len();
        self.emit(a::ldxr(size, acq, o, rp));
        let src = if r == RMW_XCHG {
            rv
        } else {
            if r == RMW_ADD || r == RMW_SUB {
                self.emit(a::addsub_reg(sf, (r == RMW_SUB) as u32, false, a::IP0, o, rv, 0, 0));
            } else {
                let opc = if r == RMW_AND {
                    0u32
                } else if r == RMW_OR {
                    1u32
                } else {
                    2u32
                };
                self.emit(a::logic_reg(sf, opc, false, a::IP0, o, rv, 0, 0));
            }
            a::IP0
        };
        self.emit(a::stxr(size, rel, s, src, rp));
        self.emit(a::cbz(false, true, s, (top as i32 - self.code.len() as i32) * 4));
        if o != rd {
            self.emit(a::mov_reg(true, rd, o));
        }
    }
}

// A branch condition: the flags (`cc`), a register compared with zero (`cbz`, `cbnz`: `cc` 64 for all
// its bits, else the low 32), or one bit of a register (`tbz`, `tbnz`: `cc` the bit).
const T_CC: u8 = 0;
const T_CBZ: u8 = 1;
const T_CBNZ: u8 = 2;
const T_TBZ: u8 = 3;
const T_TBNZ: u8 = 4;

// Whether value `v` of `b` is an `O_HTOF`'s.
const fn half_conv_of(b: &Body, v: Value) bool {
    return (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_HTOF;
}

const ADJOIN_SPAN: u32 = 32;
const NOT_MOVE: u64 = u64::MAX;

const fn xbit(r: u32) u64 {
    return ast::pick(r == 31, 0u64, 1u64 << r as u64);
}

const fn vbit(r: u32) u64 {
    return 1u64 << (32 + r) as u64;
}

const fn move_writes(x: u32) u64 {
    let rd = x & 31;
    let sp = rd == 31;
    if (x & 0x1F800000) == 0x12800000 || (x & 0x1F000000) == 0x0A000000 && (x >> 29 & 3) != 3 || (x & 0x1F800000) == 0x13000000 {
        return xbit(rd);
    }
    if (x & 0x1F800000) == 0x12000000 && (x >> 29 & 3) != 3 || (x & 0x1F000000) == 0x11000000 && (x >> 29 & 1) == 0 {
        return ast::pick(sp, NOT_MOVE, xbit(rd));
    }
    if (x & 0x1F000000) == 0x0B000000 && (x >> 29 & 1) == 0 {
        return ast::pick(sp && (x >> 21 & 1) == 1, NOT_MOVE, xbit(rd));
    }
    let v = (x >> 26 & 1) == 1;
    if (x & 0x3B000000) == 0x39000000 || (x & 0x3B200C00) == 0x38200800 || (x & 0x3B200C00) == 0x38000000 {
        let opc = x >> 22 & 3;
        if opc == 0 || v && opc == 2 || !v && opc == 2 && x >> 30 == 3 {
            return 0;
        }
        return ast::pick(v, vbit(rd), xbit(rd));
    }
    if (x & 0x3B800000) == 0x29000000 {
        if (x >> 22 & 1) == 0 {
            return 0;
        }
        let r2 = x >> 10 & 31;
        return ast::pick(v, vbit(rd) | vbit(r2), xbit(rd) | xbit(r2));
    }
    if (x & 0x7F3FFC00) == 0x1E260000 {
        return xbit(rd);
    }
    if (x & 0x7F3FFC00) == 0x1E270000 || (x & 0xFF3FFC00) == 0x1E204000 || (x & 0xBFE0FC00) == 0x0EA01C00 || (x & 0x9FF80400) == 0x0F000400 || (x & 0xBFE0FC00) == 0x0E000C00 {
        return vbit(rd);
    }
    return NOT_MOVE;
}

const fn cmp_reads(x: u32) u64 {
    let rn = xbit(x >> 5 & 31);
    let rm = xbit(x >> 16 & 31);
    let zd = (x & 31) == 31;
    if zd && (x & 0x1F000000) == 0x11000000 && (x >> 29 & 1) == 1 || zd && (x & 0x1F800000) == 0x12000000 && (x >> 29 & 3) == 3 {
        return rn;
    }
    if zd && (x & 0x1F000000) == 0x0B000000 && (x >> 29 & 1) == 1 || zd && (x & 0x1F000000) == 0x0A000000 && (x >> 29 & 3) == 3 {
        return rn | rm;
    }
    if (x & 0x3FE00410) == 0x3A400000 {
        return rn | ast::pick((x >> 11 & 1) == 0, rm, 0u64);
    }
    let vn = vbit(x >> 5 & 31);
    let vm = vbit(x >> 16 & 31);
    if (x & 0xFF20FC07) == 0x1E202000 {
        return vn | ast::pick((x >> 3 & 1) == 0, vm, 0u64);
    }
    if (x & 0xFF200C00) == 0x1E200400 {
        return vn | vm;
    }
    return NOT_MOVE;
}

const fn invert_test(t: gc::BTest) gc::BTest {
    if t.kind == T_CC {
        return gc::BTest { kind: T_CC, cc: a::invert(t.cc), reg: 0 };
    }
    // T_CBZ and T_CBNZ, T_TBZ and T_TBNZ: each pair differs in the low bit of `kind - 1`.
    return gc::BTest { kind: (t.kind - 1 ^ 1) + 1, cc: t.cc, reg: t.reg };
}

// ---- Calls and control flow ----

extend Gen {
    // A value the call reads after its argument moves (`late`: the callee, an address passed after them)
    // whose fixed home is a register the argument setup writes (`wr`: the plan holds homes in argument
    // registers across calls, `Live::seg_past`) goes to a free scratch register before the moves, else to
    // a slot, and is read there until `late_back`.
    fn late_away(self: &mut Self, late: &Vector<u32>, wr: u64) {
        for q in 0..late.len() {
            let x = late[q];
            let va = self.cr.va[x as usize];
            if va.home != H_FIXED || va.reg == NOREG || va.reg >= V0 || (wr & bit(va.reg)) == 0 {
                continue;
            }
            self.lwas.push(x);
            self.lva.push(va);
            self.lreg |= bit(va.reg);
            let free = XSCR & ~(self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy | self.llock);
            if free != 0 {
                let f = free.trailing_zeros() as u8;
                self.emit(a::mov_reg(true, f, va.reg));
                self.llock |= bit(f);
                self.cr.va.index_mut(x as usize).reg = f;
            } else {
                let off = self.cr.slot_alloc(8, 8);
                self.mem(a::M_X, false, va.reg, a::SP, off);
                let w = self.cr.va.index_mut(x as usize);
                w.reg = NOREG;
                w.home = H_SLOT;
                w.off = off as i32;
            }
        }
    }

    // The values `late_away` moved are in their homes again for the reads after the call: the argument
    // setup is done.
    fn late_back(self: &mut Self) {
        for q in 0..self.lwas.len() {
            let x = self.lwas[q] as usize;
            if self.cr.va[x].home == H_SLOT {
                self.cr.free_slots.push(8u64 << 32 | (self.cr.va[x].off as u32) as u64);
            }
            *self.cr.va.index_mut(x) = self.lva[q];
        }
        self.lwas.truncate(0);
        self.lva.truncate(0);
        self.llock = 0;
        self.lreg = 0;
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
            return gc::tick_call(self, i);
        }
        self.call_layout(t);
        self.cr.clob = self.call_clob(t);
        let tpl = if t.op == O_CALL {
            self.cr.intrinsic(t.a)
        } else {
            ""
        };
        let mut text = String::new();
        if !gc::call_expand(&mut self.cr, t, tpl, &mut text) {
            return false;
        }
        let sel = if tpl.len() != 0 && np == 3 {
            self.select_over(i, t, &text)
        } else {
            0u32
        };
        if sel != 0 {
            text = select_form(&text, sel);
        }
        let rreg = if sel != 0 {
            self.cr.lay.parts[self.cr.lay.locs[sel as usize].p0 as usize].reg as u32
        } else if self.cr.lay.ret.kind == ab::L_REG {
            self.cr.lay.parts[self.cr.lay.ret.p0 as usize].reg as u32
        } else {
            NONE
        };
        if tpl.len() != 0 {
            self.cr.clob = 0;
            let na = self.cr.lay.nargs();
            for q in 0..self.cr.lay.parts.len() {
                let pa = self.cr.lay.parts[q];
                if pa.v || q >= na {
                    self.cr.clob |= 1u64 << preg(pa) as u64;
                }
            }
            let tx = text.as_str();
            let mut j: usize = 0;
            while j < tx.len() {
                let st = j;
                while j < tx.len() {
                    let ch = tx.byte_at(j);
                    if !(ch >= b'a' && ch <= b'z' || ch >= b'0' && ch <= b'9') {
                        break;
                    }
                    j += 1;
                }
                if j > st {
                    let r = clobber_reg(tx.slice(st, j));
                    if r != NOREG {
                        self.cr.clob |= 1u64 << r as u64;
                    }
                } else {
                    j += 1;
                }
            }
        }
        let (rres, rmov, stepped, chained, to_mask) = gc::call_vrename(self, i, t, tpl, &mut text, true, rreg, valloc());
        let mut late = replace(&mut self.clate, Vector::<u32>::new());
        let mut keep = replace(&mut self.ckeep, Vector::<u32>::new());
        let mut crefmv = replace(&mut self.crefmv, Vector::<bool>::new());
        let resmv = gc::call_collect_keep(self, i, t, tpl.len(), true, &mut late, &mut keep, &mut crefmv);
        let mut args: u64 = bit(8) | bit(a::IP0 as u8) | bit(a::IP1 as u8);
        for k in 0..np {
            let loc = self.cr.lay.locs[k as usize];
            if loc.kind == ab::L_REG || loc.kind == ab::L_REF_REG {
                for q in 0..loc.n as u32 {
                    let pa = self.cr.lay.parts[(loc.p0 + q) as usize];
                    if !pa.v {
                        args |= bit(pa.reg);
                    }
                }
            }
        }
        let nops = np + ((rt & AGG) != 0) as u32;
        let mut target = NOREG;
        let mut tmov = NONE;
        if t.op == O_CALLIND {
            let x = self.cr.vx(t.a);
            let r = self.cr.va[x as usize].reg;
            let mut arg = false;
            for k in 0..nops {
                arg = arg || self.cr.vx(b.pool[(t.c + k) as usize]) == x;
            }
            let free = XSCR & ~(self.cr.held | self.cr.lock | self.cr.tmps | self.cr.fixed_busy);
            if r != NOREG && r < V0 && !arg && !self.cr.live_on(x) && self.cr.va[x as usize].home != H_FIXED && ((args & bit(
                r,
            )) == 0 || free != 0) {
                target = if (args & bit(r)) == 0 {
                    r
                } else {
                    free.trailing_zeros() as u8
                };
                if target != r {
                    tmov = self.code.len() as u32;
                    self.emit(a::mov_reg(true, target, r));
                    self.cr.set_owner(r, NONE);
                    self.cr.set_owner(target, x);
                    self.cr.va.index_mut(x as usize).reg = target;
                }
                keep.push(x);
            }
        }
        self.late_away(&late, args);
        let cr = if t.op == O_CALLIND {
            self.cr.va[self.cr.vx(t.a) as usize].reg
        } else {
            NOREG
        };
        if target == NOREG && cr != NOREG && cr < V0 && (self.llock & bit(cr)) != 0 {
            target = cr;
        }
        let back = !gc::sib_shape(self, i, t, false);
        self.spill_around_call(&keep, back);
        self.ckeep = keep;
        self.cr.lock |= self.llock | to_mask;
        let lk0 = self.cr.lock;
        let tm0 = self.cr.tmps;
        let mut paired = false;
        for k in 0..np {
            if paired {
                paired = false;
                continue;
            }
            let loc = self.cr.lay.locs[k as usize];
            let v = b.pool[(t.c + k) as usize];
            let pt = b.pool[(sig + 3 + k) as usize];
            let agg = (pt & AGG) != 0;
            let vty = self.cr.vt(v);
            if loc.kind == ab::L_STACK {
                if agg {
                    let rp = self.tmp(false);
                    self.materialize(v, rp);
                    self.copy_mem(a::SP, loc.off, rp, 0, loc.size);
                } else if in_mem(vty) {
                    let (base, off) = self.mloc(v);
                    self.copy_mem(a::SP, loc.off, base, off, loc.size);
                } else {
                    let r = self.stack_arg_reg(v);
                    let nl = if k + 1 < np {
                        self.cr.lay.locs[k as usize + 1]
                    } else {
                        loc
                    };
                    let w = if k + 1 < np {
                        b.pool[(t.c + k + 1) as usize]
                    } else {
                        v
                    };
                    let both = r < V0 && type_bytes(vty, self.cr.ptr) == 8 && k + 1 < np && nl.kind == ab::L_STACK && (b.pool[(sig + 4 + k) as usize] & AGG) == 0 && !is_v(
                        self.cr.vt(w),
                    ) && !in_mem(self.cr.vt(w)) && type_bytes(self.cr.vt(w), self.cr.ptr) == 8;
                    if both && nl.off == loc.off + 8 && loc.off % 8 == 0 && loc.off < 504 {
                        let r2 = self.stack_arg_reg(w);
                        self.emit(a::ldstp(a::M_X, false, 2, r, r2, a::SP, loc.off as i32));
                        paired = true;
                    } else {
                        self.mem(mkind(vty, false), false, r, a::SP, loc.off);
                    }
                }
            } else if loc.kind == ab::L_REF_STACK {
                let r = self.tmp(false);
                self.ref_arg(v, agg, r);
                self.mem(a::M_X, false, r, a::SP, loc.off);
            }
            // Stack-arg temporaries are dead once stored; release them so calls with many stack
            // arguments do not exhaust XALLOC before `call_result`.
            self.cr.lock = lk0;
            self.cr.tmps = tm0;
        }
        gc::call_reg_moves(self, i, t, tpl.len(), true, rmov, rres, resmv, 8, NOREG, &late, &crefmv);
        self.clate = late;
        self.crefmv = crefmv;
        gc::call_post_args(self, i, t, rmov, rres, resmv, 8, a::IP1 as u8);
        if t.op == O_CALLIND && target == NOREG {
            self.materialize(t.a, a::IP0 as u8);
            target = a::IP0 as u8;
        }
        self.late_back();
        if t.op == O_CALL {
            if tpl.len() != 0 {
                let mut rels = Vector::<asmr::InlRel>::new();
                let mut e = String::new();
                if !asmr::Asm::inline_a64(&text, self.apple, &mut self.code, &mut rels, &mut e) {
                    self.cr.err.format_into("intrinsic: {}", e.as_str());
                    return false;
                }
                assert(rels.len() == 0, "a64: an intrinsic's instructions name no symbol");
            } else if self.elf && self.cr.p().no_plt && self.cr.p().syms[b.syms[t.a as usize] as usize].ext {
                let os = self.cr.osym_of(t.a);
                self.reloc(a::R_GOT_PAGE21, os, 0);
                self.emit(a::adr(true, a::IP0 as u8, 0));
                self.reloc(a::R_GOT_PAGEOFF12, os, 0);
                self.emit(a::ldst_uimm(a::M_X, true, a::IP0 as u8, a::IP0 as u8, 0));
                if self.sibling(i, t) {
                    self.cr.tails.push(self.code.len() as u64 << 32 | NONE as u64);
                    self.emit(a::b(0));
                    return true;
                }
                if b.tail_call && gc::is_lir_tail_ret(b, b.blocks[self.cr.lv.def_blk[i as usize] as usize], i, t) {
                    return self.cr.refuse("tail call in '@tail_call' function cannot lower to a sibling jump");
                }
                self.record_call_rw(t);
                self.emit(a::blr(a::IP0));
            } else if self.sibling(i, t) {
                let os = self.cr.osym_of(t.a);
                self.cr.tails.push(self.code.len() as u64 << 32 | os as u64);
                self.emit(a::b(0));
                return true;
            } else {
                if b.tail_call && gc::is_lir_tail_ret(b, b.blocks[self.cr.lv.def_blk[i as usize] as usize], i, t) {
                    return self.cr.refuse("tail call in '@tail_call' function cannot lower to a sibling jump");
                }
                let os = self.cr.osym_of(t.a);
                if !self.cr.cret[i as usize] {
                    let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
                    let p = self.cr.p();
                    let term_nr = i + 1 == bk.start + bk.len - 1 && b.insts[(i + 1) as usize].op == O_UNREACHABLE || is_noret_name(
                        p.spell(p.syms[b.syms[t.a as usize] as usize].name),
                    );
                    self.noret_rels.push(self.cr.rels.len() as u32 | ast::pick(term_nr, NORET_TERM, 0u32));
                }
                self.reloc(a::R_BRANCH26, os, 0);
                self.record_call_rw(t);
                self.emit(a::bl(0));
            }
        } else {
            if self.sibling(i, t) {
                let n = self.code.len();
                let blk = self.cr.lv.def_blk[i as usize] as usize;
                let ld = if target != a::IP0 as u8 && self.cr.blk_at[blk] != NONE {
                    self.target_load(target, self.cr.blk_at[blk] as usize, n)
                } else {
                    NONE
                };
                if ld != NONE {
                    self.code[ld as usize] = self.code[ld as usize] & ~0x1Fu32 | a::IP0;
                } else if tmov != NONE && !touches_r_or_x16(&self.code, tmov as usize + 1, n, target) {
                    self.code[tmov as usize] = self.code[tmov as usize] & ~0x1Fu32 | a::IP0;
                } else if target != a::IP0 as u8 {
                    self.emit(a::mov_reg(true, a::IP0 as u8, target));
                }
                self.cr.tails.push(self.code.len() as u64 << 32 | NONE as u64);
                self.emit(a::b(0));
                return true;
            }
            if b.tail_call && gc::is_lir_tail_ret(b, b.blocks[self.cr.lv.def_blk[i as usize] as usize], i, t) {
                return self.cr.refuse("indirect tail call in '@tail_call' function cannot lower to a sibling jump");
            }
            self.record_call_rw(t);
            self.emit(a::blr(target));
        }
        gc::call_result(self, i, t, true, rreg, rres, stepped, chained, a::IP1 as u8);
        if t.op == O_CALL && tpl.len() == 0 && stepped == NONE && !chained && (t.ty == T_I8 || t.ty == T_I16) {
            let rt = b.pool[t.b as usize + 2];
            let cs = b.syms[t.a as usize];
            let pk = self.cr.p();
            let sy = pk.syms[cs as usize];
            let my = pk.syms[self.self_sym as usize];
            let same_piece = if self.ipra_owner != null {
                unsafe self.ipra_owner[cs as usize] == self.ipra_piece
            } else {
                sy.unit == my.unit && sy.own == my.own
            };
            if same_piece && self.cr.lay.ret.kind == ab::L_REG && (rt & AGG) == 0 && (rt & SIG_SEXT) == 0 && sy.def != NONE && !sy.ext && self.cr.va[i as usize].reg != NOREG {
                let cb = &pk.bodies[sy.def as usize];
                if !cb.naked {
                    let mut clean_ret = true;
                    for q in 0..cb.blocks.len() {
                        let cbk = cb.blocks[q];
                        if cbk.len >= 2 && cb.insts[(cbk.start + cbk.len - 1) as usize].op == O_RET {
                            let pt = cb.insts[(cbk.start + cbk.len - 2) as usize];
                            if pt.op == O_CALLIND {
                                clean_ret = false;
                                break;
                            }
                            if pt.op == O_CALL && cb.syms[pt.a as usize] != cs && cb.insts[(cbk.start + cbk.len - 1) as usize].a == cbk.start + cbk.len - 2 {
                                clean_ret = false;
                                break;
                            }
                        }
                    }
                    if clean_ret {
                        self.cr.va.index_mut(i as usize).clean = true;
                    }
                }
            }
        }
        return true;
    }

    fn record_call_rw(self: &mut Self, t: Inst) {
        let b = self.cr.b();
        let mut rd: u64 = 0x60070000u64 | ast::pick(self.cr.lay.ret.kind == ab::L_SRET, 1u64 << 8, 0u64);
        if self.cr.lay.unknown || (b.pool[t.b as usize + 1] & SIG_VARIADIC) != 0 {
            rd |= 0x1FFu64 | 0xFFu64 << 32;
        } else {
            for k in 0..self.cr.lay.locs.len() {
                let al = self.cr.lay.locs[k];
                if al.kind == ab::L_REG || al.kind == ab::L_REF_REG {
                    for q in 0..al.n as u32 {
                        let pa = self.cr.lay.parts[(al.p0 + q) as usize];
                        if pa.v {
                            if pa.reg < 32 {
                                rd |= 1u64 << (32 + pa.reg) as u64;
                            }
                        } else if pa.reg < 31 {
                            rd |= 1u64 << pa.reg as u64;
                        }
                    }
                }
            }
        }
        let clob = self.call_clob(t) & (0x3FFFFu64 | self.x18_bit() | 0xFFFF00FFu64 << 32);
        self.call_at.push(self.code.len() as u32);
        self.call_rd.push(rd);
        self.call_clob.push(clob);
    }

    fn sibling(self: &mut Self, i: u32, t: Inst) bool {
        if self.pm && !self.is_pm_call(t) {
            return false;
        }
        if !gc::sib_shape(self, i, t, false) {
            return false;
        }
        if self.pm && (self.pm_clob() & XSCR_RARE) != 0 {
            return false;
        }
        self.cr.tail_ret = i + 1;
        return true;
    }

    // The operand (0 the mask, 1 the true one, 2 the false one) that the one `bsl` of template text `tx`
    // of call `i` (`t`, three vectors in v registers, no two the same) writes its result over: `bif` writes
    // the same result over the true operand and `bit` over the false one (`select_form`). The operand that
    // is the parameter the result steps (`step_param`), else one that ends here: first one in that
    // parameter's register (`chain_home` put it there), then the mask, the true one, the false one. 0 for
    // none and for another template.
    fn select_over(self: &mut Self, i: u32, t: Inst, tx: str) u32 {
        if !tx.starts_with("bsl ") || tx.find("\n") >= 0 {
            return 0;
        }
        let b = self.cr.b();
        let mut xs = Vector::<u32>::with_capacity(3);
        for k in 0usize..3 {
            let v = b.pool[t.c as usize + k];
            if (v & VFLAG) != 0 || !self.cr.lay.whole_vreg(self.cr.lay.locs[k], self.cr.vt(v)) {
                return 0;
            }
            xs.push(self.cr.vx(v));
        }
        if xs[0] == xs[1] || xs[0] == xs[2] || xs[1] == xs[2] {
            return 0;
        }
        let px = self.step_param(i);
        let pr = if px != NONE {
            self.cr.va[px as usize].reg
        } else {
            NOREG
        };
        let mut best: u32 = 0;
        let mut top: u32 = 0;
        for k in 0u32..3 {
            let x = xs[k as usize];
            let vr = self.cr.va[x as usize].reg;
            let sc = if vr == NOREG || vr < V0 {
                0u32
            } else if x == px {
                5
            } else if !self.cr.dies(x) {
                0
            } else if vr == pr {
                4
            } else {
                3 - k
            };
            if sc > top {
                top = sc;
                best = k;
            }
        }
        return best;
    }

    // The header parameter whose register intrinsic result `i`, made in a register of its own, takes: `i`
    // starts a chain that ends in the value its block's back edge passes to the parameter. Each value of
    // the chain but the last has one use, an argument the next intrinsic of the chain writes its result
    // over (`Live::cover`; any operand of a `bsl`, `select_over`), no folded one, with no call that returns
    // between; the block's edges alone read the last one. The parameter's register is one no template
    // names (`vscr`), and neither `i` nor an instruction after it reads the parameter (`step_param`: the
    // same for a result written over the parameter itself). NONE for none.
    fn chain_home(self: &mut Self, i: u32) u32 {
        return gc::chain_home_param(self, i, true, false);
    }

    // A register that holds scalar stack argument `v` for its store: its own (locked), xzr for an integer
    // 0, else a temporary it is put in.
    fn stack_arg_reg(self: &mut Self, v: Value) u8 {
        let r = self.cr.va[self.cr.vx(v) as usize].reg;
        if r != NOREG {
            self.cr.lock |= bit(r);
            return r;
        }
        let mut k: u64 = 0;
        if !is_v(self.cr.vt(v)) && self.cr.const_of(v, &mut k) && k == 0 {
            return a::ZR as u8;
        }
        let rt = self.tmp(is_v(self.cr.vt(v)));
        self.materialize(v, rt);
        return rt;
    }

    // Register `r` = the pointer argument passing value `v` by reference: an aggregate's pointer, or the
    // address of a fresh copy of a memory value.
    fn ref_arg(self: &mut Self, v: Value, agg: bool, r: u8) {
        if agg {
            self.materialize(v, r);
            return;
        }
        let x = self.cr.vx(v);
        if self.cr.lends_home(x, v, self.cr.cur, &self.cr.slot_off) {
            self.add_off(r, a::SP, self.cr.va[x as usize].off);
            return;
        }
        let sz = type_bytes(self.cr.vt(v), self.cr.ptr);
        let (base, off) = self.mloc(v);
        let c = self.cr.slot_alloc(sz, 16);
        self.copy_mem(a::SP, c, base, off, sz);
        self.add_off(r, a::SP, c);
    }

    // A call of C function `name` with the integer or pointer values `vs` in x0.. and no result.
    fn rt_call(self: &mut Self, i: u32, name: str, vs: []Value, rty: u8) bool {
        let _ = i;
        let _ = rty;
        self.rt_args(vs);
        let os = self.cr.obj().sym(name);
        self.reloc(a::R_BRANCH26, os, 0);
        self.emit(a::bl(0));
        return true;
    }

    // The arguments `vs` of a call of a C routine in x0.. (`rt_call`).
    fn rt_args(self: &mut Self, vs: []Value) {
        let rs: [u8; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
        gc::rt_args(self, vs, rs[0..vs.len()], true);
    }

    fn rt_call128(self: &mut Self, i: u32, name: str, x: Value, y: Value) bool {
        gc::spill_for_call(self);
        return gc::rt_call128(self, i, name, x, y, a64_gp_arg, 0, 1, true);
    }

    // Whether operand `v` in register `r` has zero bits above `bits` (< 32).
    const fn val_clean(self: &Self, v: Value, r: u32, bits: u32) bool {
        if r == a::ZR || (v & VFLAG) != 0 {
            return true;
        }
        let mut k: u64 = 0;
        if self.cr.const_of(v, &mut k) {
            return (k & ~mask_of(bits)) == 0;
        }
        let x = self.cr.vx(v) as usize;
        if self.cr.is_clean_z(v, false) && type_bits(self.cr.vt(v), self.cr.ptr) <= bits {
            return true;
        }
        return self.cr.va[x].clean && !self.cr.narrow(v) && type_bits(self.cr.vt(v), self.cr.ptr) <= bits;
    }

    // The test of condition value `v` (index `cx`): the flags an instruction left for it, a register
    // with clean upper bits against zero, or its low byte.
    fn cond_test(self: &mut Self, cx: u32, v: Value) gc::BTest {
        let zt = self.zero_test(v);
        if zt.kind != T_CC {
            return zt;
        }
        let fc = self.folded_cmp(v);
        if fc != NONE {
            return gc::BTest { kind: T_CC, cc: fc, reg: 0 };
        }
        if self.cr.pend.inst == cx && self.cr.pend.inst != NONE {
            return gc::BTest { kind: T_CC, cc: self.cr.pend.cc, reg: 0 };
        }
        if self.cr.btest_x == cx && self.flags_kept(self.btest_at, self.btest_w) {
            return gc::BTest { kind: T_CC, cc: self.cr.btest_cc, reg: 0 };
        }
        let nx = self.not_bool_src(v);
        if nx != VNONE {
            let nxx = self.cr.vx(nx);
            if self.cr.pend.inst == nxx && self.cr.pend.inst != NONE {
                return gc::BTest { kind: T_CC, cc: a::invert(self.cr.pend.cc), reg: 0 };
            }
            if self.cr.btest_x == nxx && self.flags_kept(self.btest_at, self.btest_w) {
                return gc::BTest { kind: T_CC, cc: a::invert(self.cr.btest_cc), reg: 0 };
            }
        }
        let r = self.reg(self.cr.narrow_src(v)) as u32;
        if self.cr.va[cx as usize].clean && !self.cr.narrow(v) || self.track_ok() && r < 31 && self.tr.zbits[r as usize] != 0 && self.tr.zbits[r as usize] <= 8 || self.cr.arrived_ext(
            v,
            false,
        ) || self.cr.is_clean_z(v, false) {
            return gc::BTest { kind: T_CBNZ, cc: 0, reg: r };
        }
        // A value that is 0 or 1 (a call's `bool` result, bool block parameter, or bool op): its low bit, whatever the register holds above.
        if self.is_bool_val(v, ZO_DEPTH) {
            return gc::BTest { kind: T_TBNZ, cc: 0, reg: r };
        }
        self.emit(a::logic_imm(false, 3, a::ZR, r, a::logical_imm(0xFF, false)));
        return gc::BTest { kind: T_CC, cc: a::NE, reg: 0 };
    }

    // The test of folded comparison `v` with zero as one branch: `x == 0` and `x != 0` as `cbz` and
    // `cbnz`, `(x & 2^n) == 0` and `!= 0` as `tbz` and `tbnz`. T_CC when `v` is not one.
    fn zero_test(self: &mut Self, v: Value) gc::BTest {
        let none = gc::BTest { kind: T_CC, cc: 0, reg: 0 };
        if (v & (VPARAM | VFLAG)) != 0 || !self.cr.lv.pfold[v as usize] {
            return none;
        }
        let t = self.cr.b().insts[v as usize];
        let small_fn = self.cr.b().insts.len() < 3000;
        if t.op == O_AND && self.cr.lv.conj[v as usize] == 0 {
            if !small_fn || (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] {
                return none;
            }
            let bits = type_bits(t.ty, self.cr.ptr);
            let mut m: u64 = 0;
            if self.cr.const_of(t.b, &mut m) {
                m &= mask_of(bits);
                if m != 0 && (m & m - 1) == 0 {
                    let ra = self.reg(t.a) as u32;
                    return gc::BTest { kind: T_TBNZ, cc: m.trailing_zeros() as u32, reg: ra };
                }
            }
            return none;
        }
        let mut k: u64 = 1;
        if t.op != O_ICMP || !self.cr.const_of(t.b, &mut k) {
            return none;
        }
        let bits = type_bits(self.cr.vt(t.a), self.cr.ptr);
        if k == 1 && (t.aux == C_EQ || t.aux == C_NE) && (self.is_bool_val(t.a, ZO_DEPTH) || lv::ones_of(
            self.cr.b(),
            t.a,
            bits,
            4,
        ) <= 1) {
            let eq = t.aux == C_EQ;
            let ns = self.cr.narrow_src(t.a);
            let r = self.reg(ns) as u32;
            let clean = bits >= 32 || self.val_clean(t.a, r, bits) || self.track_ok() && r < 31 && self.tr.zbits[r as usize] != 0 && self.tr.zbits[r as usize] <= bits || self.cr.arrived_ext(
                t.a,
                false,
            );
            if clean {
                let kz = ast::pick(eq, T_CBNZ, T_CBZ);
                let w: u32 = ast::pick(bits == 64, 64, 32);
                return gc::BTest { kind: kz, cc: w, reg: r };
            }
            if small_fn {
                let kt = ast::pick(eq, T_TBNZ, T_TBZ);
                return gc::BTest { kind: kt, cc: 0, reg: r };
            }
            return none;
        }
        if k != 0 {
            return none;
        }
        if t.aux == C_SLT || t.aux == C_SGE {
            if small_fn && ((t.a & (VPARAM | VFLAG)) != 0 || !self.cr.lv.pfold[t.a as usize]) && (bits == 8 || bits == 16 || bits == 32 || bits == 64) {
                let ra = self.reg(t.a) as u32;
                let kt = ast::pick(t.aux == C_SLT, T_TBNZ, T_TBZ);
                return gc::BTest { kind: kt, cc: bits - 1, reg: ra };
            }
            return none;
        }
        if t.aux != C_EQ && t.aux != C_NE {
            return none;
        }
        let eq = t.aux == C_EQ;
        if (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op != O_TRUNC {
            let n = self.cr.b().insts[t.a as usize];
            if n.op != O_AND || !small_fn {
                return none;
            }
            let mut m: u64 = 0;
            if !self.cr.const_of(n.b, &mut m) {
                return none;
            }
            m &= mask_of(bits);
            if m == 0 || (m & m - 1) != 0 {
                return none;
            }
            let ra = self.reg(n.a) as u32;
            let kt = ast::pick(eq, T_TBZ, T_TBNZ);
            return gc::BTest { kind: kt, cc: m.trailing_zeros() as u32, reg: ra };
        }
        if bits < 32 {
            let ns = self.cr.narrow_src(t.a);
            let r0 = self.reg(ns);
            let clean = self.val_clean(t.a, r0, bits) || self.track_ok() && r0 < 31 && self.tr.zbits[r0 as usize] != 0 && self.tr.zbits[r0 as usize] <= bits || self.cr.arrived_ext(
                t.a,
                false,
            );
            if clean {
                return gc::BTest { kind: ast::pick(eq, T_CBZ, T_CBNZ), cc: 32, reg: r0 };
            }
            if small_fn && bits == 8 && (self.is_bool_val(t.a, ZO_DEPTH) || lv::ones_of(self.cr.b(), t.a, 8, 4) <= 1) {
                return gc::BTest { kind: ast::pick(eq, T_TBZ, T_TBNZ), cc: 0, reg: r0 };
            }
            let r = self.ext(t.a, false, bits);
            return gc::BTest { kind: ast::pick(eq, T_CBZ, T_CBNZ), cc: 32, reg: r };
        }
        let r = self.reg(t.a);
        let kz = ast::pick(eq, T_CBZ, T_CBNZ);
        let w: u32 = ast::pick(bits == 64, 64, 32);
        return gc::BTest { kind: kz, cc: w, reg: r };
    }

    // A conditional branch on `test` to block `k`.
    fn cbranch(self: &mut Self, test: gc::BTest, k: u32) {
        self.cr.join_note(k);
        if test.kind == T_CC {
            self.adjoin();
        }
        // A `cbz` that alone enters a block without parameters leaves its register 0 there (a late edge's
        // stub, past the blocks, is none).
        if test.kind == T_CBZ && k as usize < self.zin.len() && self.cr.lv.npred[k as usize] == 1 && self.cr.b().blocks[k as usize].param_len == 0 {
            self.zin[k as usize] = test.reg + 1 + ast::pick(test.cc == 64, 256u32, 0);
        }
        if self.far {
            let w = self.code.len() as u32;
            self.emit_test(invert_test(test));
            self.cr.fix.push(self.code.len() as u64 << 32 | k as u64);
            self.emit(a::b(0));
            self.here(w);
            return;
        }
        self.cr.fix.push(self.code.len() as u64 << 32 | k as u64);
        self.emit_test(test);
    }

    // Move the flag-setting comparison past trailing moves/loads/stores so it adjoins the branch.
    const fn adjoin(self: &mut Self) {
        let n = self.code.len() as u32;
        let mut s = n;
        let mut wr: u64 = 0;
        let mut found = false;
        while s > self.cr.ist && n - s <= ADJOIN_SPAN {
            s -= 1;
            let m = move_writes(self.code[s as usize]);
            if m == NOT_MOVE {
                found = true;
                break;
            }
            wr |= m;
        }
        if !found || s + 1 == n || self.landed != NONE && self.landed > s && self.landed <= n {
            return;
        }
        let rd = cmp_reads(self.code[s as usize]);
        let nr = self.cr.rels.len();
        let nf = self.cr.fix.len();
        if rd == NOT_MOVE || (rd & wr) != 0 || nr != 0 && self.cr.rels[nr - 1].at > s || nf != 0 && (self.cr.fix[nf - 1] >> 32) as u32 > s {
            return;
        }
        let w = self.code[s as usize];
        for q in s..n - 1 {
            self.code[q as usize] = self.code[q as usize + 1];
        }
        self.code[n as usize - 1] = w;
        if self.btest_at == s {
            self.btest_at = n - 1;
        }
    }

    // The branch word of `test` with no displacement yet.
    fn emit_test(self: &mut Self, test: gc::BTest) {
        if test.kind == T_CC {
            self.emit(a::bcond(test.cc, 0));
        } else if test.kind == T_TBZ || test.kind == T_TBNZ {
            self.emit(a::tbz(test.kind == T_TBNZ, test.reg, test.cc, 0));
        } else {
            self.emit(a::cbz(test.cc == 64, test.kind == T_CBNZ, test.reg, 0));
        }
    }

    // Patch the local branch at word `w` to the next word.
    const fn here(self: &mut Self, w: u32) {
        let off = ((self.code.len() as u32 - w) * 4) as i32;
        self.code[w as usize] = a::repatch(self.code[w as usize], off);
        self.landed = self.code.len() as u32;
        self.reset_track();
    }

    // x17 = switch value `r` (`bits` wide, zero-extended below 32 bits) minus `min`, wrapped at its width
    // (when the `span` entries from `min` pass it) and zero-extended.
    fn switch_index(self: &mut Self, r: u32, bits: u32, min: u64, span: u32) {
        let sf = bits == 64;
        if min == 0 {
            self.emit(a::mov_reg(sf, a::IP1, r));
        } else if min < 4096 {
            self.emit(a::sub_imm(sf, a::IP1, r, min as u32));
        } else {
            self.mov_imm(a::IP1 as u8, min, sf);
            self.emit(a::addsub_reg(sf, 1, false, a::IP1, r, a::IP1, 0, 0));
        }
        if bits < 32 && min != 0 && min + span as u64 > 1u64 << bits as u64 {
            // AND w17, w17, #0xFF or #0xFFFF (imms 7 or 15).
            self.emit(a::logic_imm(false, 0, a::IP1, a::IP1, bits - 1));
        }
    }

    // A branch to the default edge `d` of a switch, `word` with a 0 offset: to its block (`T_CC` `cc`), or to
    // its moves past the switch (`stubs`, the words to patch) when it has some.
    fn to_default(self: &mut Self, word: u32, test: gc::BTest, d: u32, stubs: &mut Vector<u32>) {
        if self.cr.moves_needed(d) {
            stubs.push(self.code.len() as u32);
            self.emit(word);
        } else {
            self.cbranch(test, self.cr.b().edge_target(d));
        }
    }

    // A switch whose cases all pass constants to one block (`sws::switch_lookup`): the bound and hole tests
    // to the default, then each parameter from its column of a read-only table (x16), indexed by x17;
    // memory homes through v30. Whether it did.
    fn lookup(self: &mut Self, t: Inst, r: u32, bits: u32) bool {
        let b = self.cr.b();
        let mut lk = sws::Lookup::new();
        // Its cases' edges move through the table alone: none may enter a segment.
        if !sws::switch_lookup(b, t, bits, self.cr.ptr, false, &mut lk) || self.cr.seg_enters(b.switch_edge(t, 0)) {
            return false;
        }
        let d = b.switch_edge(t, t.aux);
        let to = b.edge_target(b.switch_edge(t, 0));
        // With no bias and one column, the scrutinee is the index (32 bits of it zero-extended): the
        // column's one load is the last read of it.
        let direct = lk.min == 0 && b.blocks[to as usize].param_len == 1;
        let ix = if direct {
            r
        } else {
            self.switch_index(r, bits, lk.min, lk.span);
            a::IP1
        };
        // The load's index extension: UXTX (LSL) of 64 bits, UXTW of 32.
        let ext: u32 = ast::pick(bits == 64 || !direct, 3, 2);
        let mut stubs = Vector::<u32>::new();
        if !sws::default_unreachable(b, t) {
            self.emit(a::cmp_imm(bits == 64, ix, lk.span - 1));
            self.to_default(a::bcond(a::HI, 0), gc::BTest { kind: T_CC, cc: a::HI, reg: 0 }, d, &mut stubs);
        }
        if lk.holes != 0 {
            // A hole's bit of the mask, shifted to bit 0.
            self.mov_imm(a::IP0 as u8, lk.holes, true);
            self.emit(a::dp2(true, a::DP2_LSRV, a::IP0, a::IP0, ix));
            self.to_default(a::tbz(true, a::IP0, 0, 0), gc::BTest { kind: T_TBNZ, cc: 0, reg: a::IP0 }, d, &mut stubs);
        }
        let k = gc::table_sym(&mut self.cr, &lk);
        self.reloc(a::R_PAGE21, k, 0);
        self.emit(a::adr(true, a::IP0, 0));
        self.reloc(a::R_PAGEOFF12, k, 0);
        self.emit(a::add_imm(true, a::IP0, a::IP0, 0));
        let tb = b.blocks[to as usize];
        let ni = b.insts.len() as u32;
        let mut cur: u32 = 0;
        for q in 0..tb.param_len as u32 {
            let px = ni + tb.param_start + q;
            place::param_home(self, px);
            let ty = self.cr.xty(px);
            let e = type_bytes(ty, self.cr.ptr);
            let pva = self.cr.pva(px);
            // x16 to the column's start.
            let off = lk.off[q as usize];
            if off != cur {
                self.add_off(a::IP0 as u8, a::IP0, off - cur);
                cur = off;
            }
            if pva.home == H_FIXED {
                let rt = if pva.reg >= V0 {
                    (pva.reg - V0) as u32
                } else {
                    pva.reg as u32
                };
                self.emit(a::ldst_ext(mkind(ty, true), true, rt, a::IP0, ix, true, ext));
            } else {
                let m = a::M_VB + e.trailing_zeros() as u32;
                self.emit(a::ldst_ext(m, true, 30, a::IP0, ix, true, ext));
                self.mem(m, false, V0 + 30, a::SP as u8, pva.off);
            }
        }
        gc::lookup_end(self, to, d, &stubs);
        return true;
    }

    // A dense switch (`sws::switch_span`) of at least TABLE_MIN cases that go elsewhere than the default: the
    // bound test to the default, then a branch through a table of branches (`b`), one per entry: to its
    // case's block, or its moves past the table; an entry no case takes to the default's. Whether it did.
    fn jump_table(self: &mut Self, t: Inst, r: u32, bits: u32) bool {
        let b = self.cr.b();
        let d = b.switch_edge(t, t.aux);
        let mut es = Vector::<u32>::new();
        let (ok, min, span, cover) = gc::jump_table_plan(b, t, bits, &mut es);
        if !ok {
            return false;
        }
        // From 0, the index is the value's register (its bits above 32 zero-extended by the sum).
        let ix = if min == 0 {
            r
        } else {
            self.switch_index(r, bits, min, span);
            a::IP1
        };
        // Per edge with moves (the default first), the branches to patch to them.
        let mut ds = Vector::<u32>::new();
        if cover == 0 {
            self.emit(a::cmp_imm(bits == 64, ix, span - 1));
            self.to_default(a::bcond(a::HI, 0), gc::BTest { kind: T_CC, cc: a::HI, reg: 0 }, d, &mut ds);
        }
        // Compact 1-byte rodata offset table for medium/large spans in small-to-medium functions:
        // replaces `span` inline trampoline `b` words with `span` bytes in `.rodata` and a direct `br x16`.
        if !self.wide_jt && !self.far && span >= 16 && span <= 256 && b.insts.len() <= 240 {
            let mut zs = Vector::<u8>::new();
            zs.resize_default(span as usize);
            let tk = self.cr.rodata_sym("__sc_tab.", &zs, 0);
            let ro_off = self.cr.obj().syms[tk as usize].off as u32;
            let ext: u32 = ast::pick(bits == 64, 3, 2);
            self.reloc(a::R_PAGE21, tk, 0);
            self.emit(a::adr(true, a::IP0, 0));
            self.reloc(a::R_PAGEOFF12, tk, 0);
            self.emit(a::add_imm(true, a::IP0, a::IP0, 0));
            self.emit(a::ldst_ext(a::M_B, true, a::IP1, a::IP0, ix, false, ext));
            let adr_w = self.code.len() as u32;
            self.emit(a::adr(false, a::IP0, 0));
            self.emit(a::addsub_ext(true, 0, false, a::IP0, a::IP0, a::IP1, 2, 2));
            self.emit(0xD61F0000u32 | a::IP0 << 5);
            let ent_start = self.cjt_ent.len() as u32;
            self.cjt_hdr.push(adr_w as u64 << 32 | ro_off as u64);
            self.cjt_meta.push(ent_start as u64 << 32 | span as u64);
            let mut cs_edges = Vector::<u32>::new();
            let mut cs_xs = Vector::<u64>::new();
            let mut dx = Vector::<u32>::new();
            for x in 0..span {
                let e = es[x as usize];
                if !self.cr.moves_needed(e) {
                    self.cr.join_note(b.edge_target(e));
                    self.cjt_ent.push(b.edge_target(e));
                } else if e == d {
                    dx.push(x);
                    self.cjt_ent.push(0);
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
                    self.cjt_ent.push(0);
                }
            }
            let total = cs_edges.len() + ast::pick(ds.len() + dx.len() != 0, 1usize, 0);
            let mut done: usize = 0;
            if ds.len() + dx.len() != 0 {
                let at = self.code.len() as u32;
                self.landed = at;
                self.reset_track();
                for q in 0..ds.len() {
                    self.here(ds[q]);
                }
                for q in 0..dx.len() {
                    self.cjt_ent[(ent_start + dx[q]) as usize] = CJT_CODE | at;
                }
                done += 1;
                gc::edge_jump(self, d, done < total);
            }
            for k in 0..cs_edges.len() {
                let at = self.code.len() as u32;
                self.landed = at;
                self.reset_track();
                for q in 0..cs_xs.len() {
                    if (cs_xs[q] & 0xFFFFFFFF) as usize == k {
                        let x = (cs_xs[q] >> 32) as u32;
                        self.cjt_ent[(ent_start + x) as usize] = CJT_CODE | at;
                    }
                }
                done += 1;
                gc::edge_jump(self, cs_edges[k], done < total);
            }
            return true;
        }
        // ADR x16 to the table, three words on; x16 += the index * 4 (UXTW or UXTX); BR x16.
        self.emit(a::adr(false, a::IP0, 12));
        self.emit(a::addsub_ext(true, 0, false, a::IP0, a::IP0, ix, 2 | (bits == 64) as u32, 2));
        self.emit(0xD61F0000u32 | a::IP0 << 5);
        let mut cs = Vector::<u64>::new();
        for x in 0..span {
            let e = es[x as usize];
            let w = self.code.len() as u32;
            if !self.cr.moves_needed(e) {
                self.cr.join_note(b.edge_target(e));
                self.cr.fix.push(w as u64 << 32 | b.edge_target(e) as u64);
            } else if e == d {
                ds.push(w);
            } else {
                cs.push(w as u64 << 32 | e as u64);
            }
            self.emit(a::b(0));
        }
        let total = cs.len() + ast::pick(ds.len() != 0, 1usize, 0);
        let mut done: usize = 0;
        if ds.len() != 0 {
            for q in 0..ds.len() {
                self.here(ds[q]);
            }
            done += 1;
            gc::edge_jump(self, d, done < total);
        }
        for q in 0..cs.len() {
            self.here((cs[q] >> 32) as u32);
            let e = cs[q] as u32;
            done += 1;
            gc::edge_jump(self, e, done < total);
        }
        return true;
    }

    // Whether edge `e`'s moves may run before a branch on `test` whose other edge is `o`: they leave the
    // flags as they are and write no register the test reads (`keeps_test`), every parameter of `e`'s
    // target (a loop header, its back edge) ends its range in this block or its register holds no value
    // the path of `o` reads (`home_dead_on`: a loop's back edge whose exit enters a block that jumps back
    // into it), and no argument of `o` is in a register they write, so the other path reads none of the
    // homes they write. One branch then takes the edge.
    fn early_moves(self: &Self, test: gc::BTest, e: u32, o: u32) bool {
        if !self.keeps_test(test, e) {
            return false;
        }
        let b = self.cr.b();
        let tb = b.blocks[b.edge_target(e) as usize];
        let ni = b.insts.len() as u32;
        for q in 0..b.edge_nargs(e) {
            let px = ni + tb.param_start + q;
            let ax = self.cr.vx(b.edge_arg(e, q));
            let pva = self.cr.pva(px);
            if ax == px && !self.cr.seg_moved(px) || ax != px && pva.home == H_FIXED && self.cr.va[ax as usize].reg == pva.reg {
                continue;
            }
            if !self.cr.home_dead_on(o, px) {
                return false;
            }
        }
        return self.cr.args_apart(e, o, a::SP as u8, self.arg_base() as u8);
    }

    // Whether edge `e`'s moves leave `test` as it is: they leave the flags, write only register homes,
    // and write no register a register test reads.
    const fn keeps_test(self: &Self, test: gc::BTest, e: u32) bool {
        // An edge into a segment loads its value on that edge alone.
        if self.cr.seg_enters(e) {
            return false;
        }
        let b = self.cr.b();
        let tb = b.blocks[b.edge_target(e) as usize];
        let ni = b.insts.len() as u32;
        for q in 0..b.edge_nargs(e) {
            let px = ni + tb.param_start + q;
            let pva = self.cr.pva(px);
            // An argument in its parameter's home moves nothing.
            let ax = self.cr.vx(b.edge_arg(e, q));
            if ax == px && !self.cr.seg_moved(px) || ax != px && pva.home == H_FIXED && self.cr.va[ax as usize].reg == pva.reg {
                continue;
            }
            if pva.home != H_FIXED || test.kind != T_CC && pva.reg as u32 == test.reg {
                return false;
            }
        }
        return true;
    }

    // Whether edge `e`'s moves may run before the branch on `test` whose other edge is `o`: `early_moves`,
    // or they keep the test (`keeps_test`) and each writes a register home that no argument of `o` is in
    // and that holds its parameter of a later block (`edge_homes`), a value that dies in this block, or a
    // copy (its home elsewhere) that `o`'s target does not keep.
    fn early_ok(self: &Self, test: gc::BTest, e: u32, o: u32) bool {
        if self.early_moves(test, e, o) {
            return true;
        }
        if !self.keeps_test(test, e) {
            return false;
        }
        return self.homes_free(e, o, false);
    }

    const fn homes_free(self: &Self, e: u32, o: u32, within: bool) bool {
        return self.cr.homes_free(e, o, within, a::SP as u8, self.arg_base() as u8);
    }

    // Edge `e`'s moves before the branch on `test`: a register test's register stays out of their scratch
    // registers.
    fn moves_before(self: &mut Self, test: gc::BTest, e: u32) {
        let saved = self.cr.lock;
        if test.kind != T_CC {
            self.cr.lock |= bit(test.reg as u8);
        }
        self.edge_moves(e);
        self.cr.lock = saved;
    }

    // A branch on `test` to block `k`, then the moves of edge `e` and a jump to its target. When the moves
    // leave no code (their arguments were in place), the branch inverted to that target alone.
    fn branch_over(self: &mut Self, test: gc::BTest, k: u32, e: u32) {
        let w = self.code.len() as u32;
        let nf = self.cr.fix.len();
        self.cbranch(test, k);
        self.edge_moves(e);
        let te = self.cr.b().edge_target(e);
        let q = self.cr.pos as usize + 1;
        let k_next = q < self.cr.lv.order.len() && self.cr.lv.order[q] == k && !self.cr.crosses(k);
        if k_next && !self.far && self.code.len() as u32 == w + 1 {
            let _ = self.code.pop();
            self.cr.fix.truncate(nf);
            self.cbranch(invert_test(test), te);
            self.goto(k, false);
        } else {
            self.goto(te, false);
        }
    }

    // Whether the body turns PSTATE.DIT on while it runs: a constant-time body (`Body.ct`, not naked) on a
    // target whose CPUs may have FEAT_DIT (`Package.dit`).
    const fn dit_on(self: &Self) bool {
        let b = self.cr.b();
        return self.cr.p().dit != tgt::DIT_NONE && b.ct && !b.naked;
    }

    // Where only some CPUs have FEAT_DIT (`tgt::DIT_HWCAP`), the start-up's byte `__sc_dit` into IP0 and a
    // branch past the DIT code when it is 0, whose word `dit_patch` sets; NONE elsewhere.
    fn dit_supported(self: &mut Self) u32 {
        if self.cr.p().dit != tgt::DIT_HWCAP {
            return NONE;
        }
        let os = self.cr.obj().sym("__sc_dit");
        self.reloc(a::R_GOT_PAGE21, os, 0);
        self.emit(a::adr(true, a::IP0, 0));
        self.reloc(a::R_GOT_PAGEOFF12, os, 0);
        self.emit(a::ldst_uimm(a::M_X, true, a::IP0, a::IP0, 0));
        self.emit(a::ldst_uimm(a::M_B, true, a::IP0, a::IP0, 0));
        self.emit(0);
        return self.code.len() as u32 - 1;
    }

    // The branch of `dit_supported` at word `at` (NONE: none) to the code's end.
    const fn dit_patch(self: &mut Self, at: u32) {
        if at != NONE {
            self.code[at as usize] = a::cbz(false, false, a::IP0, 4 * (self.code.len() as u32 - at) as i32);
        }
    }

    // The stack guard's value into `r`: `__stack_chk_guard`, through its address slot.
    fn guard(self: &mut Self, r: u8) {
        let os = self.cr.obj().sym("__stack_chk_guard");
        self.reloc(a::R_GOT_PAGE21, os, 0);
        self.emit(a::adr(true, r, 0));
        self.reloc(a::R_GOT_PAGEOFF12, os, 0);
        self.emit(a::ldst_uimm(a::M_X, true, r, r, 0));
        self.emit(a::ldst_uimm(a::M_X, true, r, r, 0));
    }

    // A call of `__sc_panic` with C string `text`.
    fn panic_text(self: &mut Self, text: str) {
        let th = self.panic_thunk(text);
        self.noret_rels.push(self.cr.rels.len() as u32 | NORET_TERM);
        self.reloc(a::R_BRANCH26, th, 0);
        self.emit(a::bl(0));
    }

    // Call `i` (`t`) of no result in a rare block (a failure path), of 1 to 8 32- or 64-bit integer or
    // pointer arguments each a constant or the address of a symbol `sym_addr` reaches by ADRP and ADD (the
    // arguments `panic_parts` and `panic` pass `__sc_panic_str2` and `__sc_panic_str`): one BL of the
    // object's thunk of the callee and those arguments (`const_thunk`), as `panic_text`; the callee
    // returns, if it does, to the site. Whether it did.
    fn const_call(self: &mut Self, i: u32, t: Inst) bool {
        let p = self.cr.p();
        let mut key = String::new();
        if !place::const_call_key(&mut self.cr, i, t, 8, self.elf && p.pic, &mut key) {
            return false;
        }
        let th = self.const_thunk(t, &key);
        self.call_layout(t);
        let clob = self.call_clob(t);
        if clob != ~0u64 {
            self.cr.clob = clob;
            let none = Vector::<u32>::new();
            self.spill_around_call(&none, true);
        } else {
            gc::spill_for_call(self);
        }
        let b = self.cr.b();
        let csym = b.syms[t.a as usize];
        let known_nr = is_noret_name(p.spell(p.syms[csym as usize].name));
        if !self.cr.cret[i as usize] || known_nr {
            let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
            let term_nr = known_nr || i + 1 == bk.start + bk.len - 1 && b.insts[(i + 1) as usize].op == O_UNREACHABLE;
            self.noret_rels.push(self.cr.rels.len() as u32 | ast::pick(term_nr, NORET_TERM, 0u32));
        } else {
            let np = self.cr.b().pool[t.b as usize];
            let argm = if np == 0 {
                0u64
            } else {
                (1u64 << np as u64) - 1
            };
            self.const_rels.push(self.cr.rels.len() as u64 << 32 | csym as u64);
            self.const_argm.push(argm);
        }
        self.reloc(a::R_BRANCH26, th, 0);
        self.emit(a::bl(0));
        return true;
    }

    // The object's thunk `nm` of call `t` (`const_call`), local, in the cold text, made on its first use:
    // each argument register its constant (MOVZ and MOVK) or its symbol's address (ADRP, ADD), then a
    // branch to the callee, which keeps the site's return address in x30.
    fn const_thunk(self: &mut Self, t: Inst, nm: &String) u32 {
        let have = self.cr.obj().sym(nm.as_str());
        if self.cr.obj().syms[have as usize].sec != ob::NOSEC {
            return have;
        }
        let b = self.cr.b();
        let np = b.pool[t.b as usize];
        let callee = self.cr.osym_of(t.a);
        let mut ws = Vector::<u32>::new();
        let mut rl = Vector::<CRel>::new();
        for k in 0..np {
            let pt = b.pool[(t.b + 3 + k) as usize] as u8;
            let v = b.pool[(t.c + k) as usize];
            let mut u: u64 = 0;
            if self.cr.const_of(v, &mut u) {
                let x = u & mask_of(type_bits(pt, 8));
                ws.push(a::movw(true, 2, k, (x & 0xFFFF) as u32, 0));
                for h in 1..4u32 {
                    let part = x >> (16 * h) as u64 & 0xFFFF;
                    if part != 0 {
                        ws.push(a::movw(true, 3, k, part as u32, h));
                    }
                }
                continue;
            }
            let st = b.insts[v as usize];
            let os = self.cr.osym_of(st.a);
            let add = (st.b as i32) as i64;
            if !self.elf && (add < -0x800000 || add > 0x7FFFFF) {
                rl.push(CRel { at: ws.len() as u32, kind: a::R_PAGE21, sym: os, addend: 0 });
                ws.push(a::adr(true, k as u8, 0));
                rl.push(CRel { at: ws.len() as u32, kind: a::R_PAGEOFF12, sym: os, addend: 0 });
                ws.push(a::add_imm(true, k as u8, k as u8, 0));
                let x = add as u64;
                ws.push(a::movw(true, 2, a::IP1, (x & 0xFFFF) as u32, 0));
                for h in 1..4u32 {
                    let part = x >> (16 * h) as u64 & 0xFFFF;
                    if part != 0 {
                        ws.push(a::movw(true, 3, a::IP1, part as u32, h));
                    }
                }
                ws.push(a::addsub_ext(true, 0, false, k, k, a::IP1, 3, 0));
            } else {
                rl.push(CRel { at: ws.len() as u32, kind: a::R_PAGE21, sym: os, addend: add });
                ws.push(a::adr(true, k as u8, 0));
                rl.push(CRel { at: ws.len() as u32, kind: a::R_PAGEOFF12, sym: os, addend: add });
                ws.push(a::add_imm(true, k as u8, k as u8, 0));
            }
        }
        rl.push(CRel { at: ws.len() as u32, kind: a::R_BRANCH26, sym: callee, addend: 0 });
        ws.push(a::b(0));
        let sec = self.cr.cold_sec(self.cold_text());
        let o = self.cr.obj();
        let size = 4 * ws.len() as u32;
        let at = o.define(have, sec, 2, size, ob::SF_FUNC);
        o.put_words(sec, &ws);
        for q in 0..rl.len() {
            o.reloc(sec, rl[q].kind, at as u32 + 4 * rl[q].at, rl[q].sym, rl[q].addend);
        }
        // No frame: the return address stays in x30.
        if self.elf {
            let none = Vector::<u32>::new();
            leaf_rules(o, have, size, &none, &none, 0, 0);
        } else {
            o.frames.push(ob::OFrame { sym: have, size: size, cfi_at: 0, cfi_len: 0, compact: 0x02000000, off: 0 });
        }
        return have;
    }

    /// The tick thunks (`place::TK_PRE_SYM`, `TK_BOTH_SYM`, `TK_PRE_GP_SYM`, `TK_BOTH_GP_SYM`) in the object
    /// that defines `__sc_preempt_check`.
    pub(package) fn tick_thunks(self: &mut Self) {
        let elf = self.elf;
        let cold = self.cold_text();
        gc::tick_thunks(self.cr.obj(), elf, cold, tick_thunk);
    }

    // The object's thunk of the panic with `text` (`__sc_pk.<the message's symbol>`, local, in the cold
    // text), made on its first use: `x0` = the message, then a jump to `__sc_panic`. Its sites call it, one
    // instruction each: the jump keeps their return address in x30, so `__sc_panic`'s caller is the
    // panicking site itself, as with a direct call.
    fn panic_thunk(self: &mut Self, text: str) u32 {
        let os = self.cr.cstr(text);
        let nm = format("__sc_pk.{}", os);
        let cold = self.cold_text();
        let k = self.cr.obj().sym(&nm);
        if self.cr.obj().syms[k as usize].sec != ob::NOSEC {
            return k;
        }
        let sec = self.cr.cold_sec(cold);
        let o = self.cr.obj();
        let at = o.define(k, sec, 2, 12, ob::SF_FUNC);
        let ps = o.sym("__sc_panic");
        let ws: [u32; 3] = [a::adr(true, 0, 0), a::add_imm(true, 0, 0, 0), a::b(0)];
        o.put_words(sec, ws);
        o.reloc(sec, a::R_PAGE21, at as u32, os, 0);
        o.reloc(sec, a::R_PAGEOFF12, at as u32 + 4, os, 0);
        o.reloc(sec, a::R_BRANCH26, at as u32 + 8, ps, 0);
        // No frame: the return address stays in x30.
        if self.elf {
            let none = Vector::<u32>::new();
            leaf_rules(o, k, 12, &none, &none, 0, 0);
        } else {
            o.frames.push(ob::OFrame { sym: k, size: 12, cfi_at: 0, cfi_len: 0, compact: 0x02000000, off: 0 });
        }
        return k;
    }

    // ---- Prologue, epilogue and output ----

    // Frame the body's code and define function symbol `s` with it.
    // The stub under function name `nm` (flags `fl`) in section `sec`: from the highest level of
    // `stub_levels` down, a branch to that level's copy (`<nm>.l<k>`) when the byte `__sc_simd_lv` (in
    // x16, free at a call) is at least the level, else to the body without them (`<nm>.base`, object
    // symbol `base`; the writer may give each function its own section, so branches and not the next
    // bytes).
    fn level_entry(self: &mut Self, o: &mut ob::Obj, sec: u8, nm: str, fl: u8, base: u32) {
        let p = self.cr.p();
        let lv = o.sym("__sc_simd_lv");
        let mut w = Vector::<u32>::new();
        let mut rl = Vector::<CRel>::new();
        // Through its GOT slot where another object may interpose it (`got_global`).
        if self.elf && p.pic {
            rl.push(CRel { at: 0, kind: a::R_GOT_PAGE21, sym: lv, addend: 0 });
            w.push(a::adr(true, a::IP0, 0));
            rl.push(CRel { at: 1, kind: a::R_GOT_PAGEOFF12, sym: lv, addend: 0 });
            w.push(a::ldst_uimm(a::M_X, true, a::IP0, a::IP0, 0));
        } else {
            rl.push(CRel { at: 0, kind: a::R_PAGE21, sym: lv, addend: 0 });
            w.push(a::adr(true, a::IP0, 0));
            rl.push(CRel { at: 1, kind: a::R_PAGEOFF12, sym: lv, addend: 0 });
            w.push(a::add_imm(true, a::IP0, a::IP0, 0));
        }
        w.push(a::ldst_uimm(a::M_B, true, a::IP0, a::IP0, 0));
        let mut q = self.stub_levels.len();
        while q > 0 {
            q -= 1;
            let k = self.stub_levels[q];
            let cp = o.sym(format("{}.l{}", nm, k).as_str());
            w.push(a::cmp_imm(false, a::IP0, k));
            w.push(a::bcond(a::LO, 8));
            rl.push(CRel { at: w.len() as u32, kind: a::R_BRANCH26, sym: cp, addend: 0 });
            w.push(a::b(0));
        }
        rl.push(CRel { at: w.len() as u32, kind: a::R_BRANCH26, sym: base, addend: 0 });
        w.push(a::b(0));
        let at = o.define(o.sym(nm), sec, 2, w.len() as u64 * 4, fl);
        o.put_words(sec, &w);
        for r in 0..rl.len() {
            o.reloc(sec, rl[r].kind, at as u32 + rl[r].at * 4, rl[r].sym, rl[r].addend);
        }
    }

    // Whether single instruction `w` is a no-op under straight-line register tracker `tr`.
    const fn is_redundant_op(tr: &RegTrack, w: u32) bool {
        let rd = w & 31;
        if rd < 31 {
            let zb = tr.zbits[rd as usize];
            let rn = w >> 5 & 31;
            if rd == rn && ((w & 0xFFFFFC00) == 0x53001C00 && zb != 0 && zb <= 8 || (w & 0xFFFFFC00) == 0x53003C00 && zb != 0 && zb <= 16) {
                return true;
            }
            let rm = w >> 16 & 31;
            if (w & 0xFFE0FFE0) == 0xAA0003E0 && (rd == rm || rm < 31 && tr.regs_equal(rd as u8, rm as u8)) {
                return true;
            }
            if (w & 0xFFE0FFE0) == 0x2A0003E0 && (rd == rm || rm < 31 && tr.regs_equal(rd as u8, rm as u8)) && zb != 0 && zb <= 32 {
                return true;
            }
        }
        // 128-bit vector self-move `mov vd.16b, vd.16b` (`orr vd.16b, vd.16b, vd.16b`).
        if (w & 0xFFE0FC00) == 0x4EA01C00 {
            let rn = w >> 5 & 31;
            let rm = w >> 16 & 31;
            if rd == rn && rd == rm {
                return true;
            }
        }
        return false;
    }

    // Post-ISel per-block peephole pass over emitted `u32` arm64 words:
    // (a) adjacent spill/reload pairing (`str`+`str` -> `stp`, `ldr`+`ldr` -> `ldp`, also across 1 pure GP ALU for stores),
    // (b) load-after-store forwarding (`str`/`stp` -> `ldr` into `mov`/`uxtb`/`uxth` or elimination),
    // (c) redundant `mov` / `uxtb` / `uxth` elimination and dead-`mov` overwrite elimination.
    // Never crosses block starts, shrink-wrap `fat`, internal branch targets, branches/calls, relocations, or volatile ops.
    // Compacts `self.code` and remaps every word-index table (`blk_at`, `fat`, `fix`, `epi`, `tails`, `rels`, `rows`,
    // internal branches, and internal `adr`s).
    fn peephole(self: &mut Self) {
        let n = self.code.len();
        if n < 2 || (self.cr.opf & lv::OP_ASM) != 0 {
            return;
        }
        fill(&mut self.p_flags, n, 0u8);
        fill(&mut self.p_remap, n + 1, 0u32);
        self.p_out.truncate(0);
        self.p_pin.truncate(0);
        self.p_src.truncate(0);
        self.p_ibr.truncate(0);
        self.p_iadr.truncate(0);

        for k in 0..self.cr.blk_at.len() {
            let at = self.cr.blk_at[k];
            if at != NONE && at as usize < n {
                self.p_flags[at as usize] |= PF_TARGET;
            }
        }
        if self.cr.fat != NONE && self.cr.fat as usize < n {
            self.p_flags[self.cr.fat as usize] |= PF_TARGET;
        }
        for q in 0..self.cr.rels.len() {
            let at = self.cr.rels[q].at as usize;
            if at < n {
                self.p_flags[at] |= PF_PIN;
            }
        }
        for q in 0..self.cr.fix.len() {
            let w = (self.cr.fix[q] >> 32) as usize;
            if w < n {
                self.p_flags[w] |= PF_PIN | PF_FIXUP;
            }
        }
        for q in 0..self.cr.epi.len() {
            let w = self.cr.epi[q] as usize;
            if w < n {
                self.p_flags[w] |= PF_PIN | PF_FIXUP;
            }
        }
        for q in 0..self.cr.tails.len() {
            let w = (self.cr.tails[q] >> 32) as usize;
            if w < n {
                self.p_flags[w] |= PF_PIN | PF_FIXUP;
            }
        }
        for q in 0..self.vol_ranges.len() {
            let r = self.vol_ranges[q];
            let lo = (r >> 32) as usize;
            let hi = (r & 0xFFFFFFFF) as usize;
            let mut j = lo;
            while j < hi && j < n {
                self.p_flags[j] |= PF_PIN | PF_VOL;
                j += 1;
            }
        }
        for q in 0..self.no_ldp.len() {
            let w = self.no_ldp[q] as usize;
            if w < n {
                self.p_flags[w] |= PF_NO_LDP;
            }
        }
        for q in 0..self.cjt_hdr.len() {
            let aw = (self.cjt_hdr[q] >> 32) as usize;
            if aw < n {
                self.p_flags[aw] |= PF_PIN | PF_FIXUP;
            }
            if aw + 1 < n {
                self.p_flags[aw + 1] |= PF_PIN;
            }
        }
        for q in 0..self.cjt_ent.len() {
            let e = self.cjt_ent[q];
            if (e & CJT_CODE) != 0 {
                let tw = (e & ~CJT_CODE) as usize;
                if tw < n {
                    self.p_flags[tw] |= PF_TARGET;
                }
            } else if e as usize < self.cr.blk_at.len() {
                let at = self.cr.blk_at[e as usize];
                if at != NONE && at as usize < n {
                    self.p_flags[at as usize] |= PF_TARGET;
                }
            }
        }
        // Scan already-patched internal PC-relative branches and `adr` instructions so their targets
        // act as segment barriers and their displacements are repatched accurately after compaction.
        for i in 0..n {
            let fl = self.p_flags[i];
            if (fl & PF_FIXUP) != 0 {
                continue;
            }
            let w = self.code[i];
            if (w & 0xFC000000) == 0x14000000 && (fl & PF_PIN) == 0 {
                let tgt = i as i64 + sext_bits(w & 0x3FFFFFF, 26) as i64;
                self.p_flags[i] |= PF_PIN;
                if tgt >= 0 && tgt < n as i64 {
                    self.p_flags[tgt as usize] |= PF_TARGET;
                }
                self.p_ibr.push((i as u32, tgt));
            } else if (w & 0xFF000010) == 0x54000000 || (w & 0x7E000000) == 0x34000000 {
                let tgt = i as i64 + sext_bits(w >> 5 & 0x7FFFF, 19) as i64;
                self.p_flags[i] |= PF_PIN;
                if tgt >= 0 && tgt < n as i64 {
                    self.p_flags[tgt as usize] |= PF_TARGET;
                }
                self.p_ibr.push((i as u32, tgt));
            } else if (w & 0x7E000000) == 0x36000000 {
                let tgt = i as i64 + sext_bits(w >> 5 & 0x3FFF, 14) as i64;
                self.p_flags[i] |= PF_PIN;
                if tgt >= 0 && tgt < n as i64 {
                    self.p_flags[tgt as usize] |= PF_TARGET;
                }
                self.p_ibr.push((i as u32, tgt));
            } else if (w & 0x9F000000) == 0x10000000 && (fl & PF_PIN) == 0 {
                let imm21 = sext_bits((w >> 5 & 0x7FFFF) << 2 | w >> 29 & 3, 21);
                let tgt = i as i64 + (imm21 >> 2) as i64;
                let rem = imm21 & 3;
                self.p_flags[i] |= PF_PIN;
                if tgt >= 0 && tgt < n as i64 {
                    self.p_flags[tgt as usize] |= PF_TARGET;
                }
                self.p_iadr.push((i as u32, tgt, rem));
            } else if (w & 0x1C000000) == 0x14000000 {
                self.p_flags[i] |= PF_PIN;
            }
        }

        let mut tr = RegTrack {
            eq_mask: 0,
            k_mask: 0,
            sym_mask: 0,
            zbits: [0; 32],
            eq_src: [0; 32],
            k_val: [0; 31],
            sym_id: [0; 31],
            sym_add: [0; 31],
        };
        let mut seg_start: usize = 0;
        let mut changed = false;

        for i in 0..n {
            let fl = self.p_flags[i];
            let target = (fl & PF_TARGET) != 0;
            let pinned = (fl & PF_PIN) != 0;
            if target {
                tr.reset();
                seg_start = self.p_out.len();
            }
            let mut w = self.code[i];

            if !pinned {
                // (c1) Redundant self-move, already-equal move, or redundant `uxtb`/`uxth`.
                if Gen::is_redundant_op(&tr, w) {
                    self.p_remap[i] = self.p_out.len() as u32;
                    changed = true;
                    continue;
                }

                let (ld_ok, m2, load2, r2, rn2, off2) = decode_ldst(w);

                // (b) Load-after-store forwarding from immediately preceding `str` or `stp`.
                if ld_ok && load2 && self.p_out.len() > seg_start && (self.p_pin[self.p_out.len() - 1] & 1) == 0 {
                    let prev = self.p_out[self.p_out.len() - 1];
                    let mut fwd_hit = false;
                    let mut src_r: u32 = 0;
                    let (p_ok, m1, load1, r1, rn1, off1) = decode_ldst(prev);
                    if p_ok && !load1 && m1 == m2 && rn1 == rn2 && off1 == off2 {
                        fwd_hit = true;
                        src_r = r1;
                    } else {
                        let (sp_ok, sm, srt1, srt2, srn, soff) = decode_stp_signed(prev);
                        if sp_ok && sm == m2 && srn == rn2 {
                            let scale = 1i32 << a::msize(sm) as i32;
                            if off2 == soff {
                                fwd_hit = true;
                                src_r = srt1;
                            } else if off2 == soff + scale {
                                fwd_hit = true;
                                src_r = srt2;
                            }
                        }
                    }
                    if fwd_hit {
                        let mut fw = NONE;
                        if m2 == a::M_X && r2 < 31 {
                            fw = if src_r == r2 {
                                0u32
                            } else {
                                a::mov_reg(true, r2, src_r)
                            };
                        } else if m2 == a::M_W && r2 < 31 {
                            if src_r == 31 {
                                fw = a::mov_reg(false, r2, a::ZR);
                            } else if src_r == r2 && tr.zbits[src_r as usize] != 0 && tr.zbits[src_r as usize] <= 32 {
                                fw = 0u32;
                            } else {
                                fw = a::mov_reg(false, r2, src_r);
                            }
                        } else if m2 == a::M_H && r2 < 31 {
                            if src_r == 31 {
                                fw = a::mov_reg(false, r2, a::ZR);
                            } else if tr.zbits[src_r as usize] != 0 && tr.zbits[src_r as usize] <= 16 {
                                fw = if src_r == r2 {
                                    0u32
                                } else {
                                    a::mov_reg(true, r2, src_r)
                                };
                            } else {
                                fw = a::uxt(r2, src_r, 16);
                            }
                        } else if m2 == a::M_B && r2 < 31 {
                            if src_r == 31 {
                                fw = a::mov_reg(false, r2, a::ZR);
                            } else if tr.zbits[src_r as usize] != 0 && tr.zbits[src_r as usize] <= 8 {
                                fw = if src_r == r2 {
                                    0u32
                                } else {
                                    a::mov_reg(true, r2, src_r)
                                };
                            } else {
                                fw = a::uxt(r2, src_r, 8);
                            }
                        } else if m2 == a::M_VQ {
                            fw = if src_r == r2 {
                                0u32
                            } else {
                                a::vmov(true, r2, src_r)
                            };
                        } else if m2 == a::M_VD {
                            fw = ast::pick(src_r == r2, 0u32, a::fmov(true, r2, src_r));
                        } else if m2 == a::M_VS {
                            fw = ast::pick(src_r == r2, 0u32, a::fmov(false, r2, src_r));
                        }
                        if fw == 0 {
                            self.p_remap[i] = self.p_out.len() as u32;
                            changed = true;
                            continue;
                        }
                        if fw != NONE {
                            w = fw;
                            changed = true;
                            if Gen::is_redundant_op(&tr, w) {
                                self.p_remap[i] = self.p_out.len() as u32;
                                continue;
                            }
                        }
                    }
                }

                // (b2) Pair load-after-store forwarding from immediately preceding `stp` (`stp r1, r2, [rn, #off]; ldp d1, d2, [rn, #off]`).
                if !ld_ok && self.p_out.len() > seg_start && (self.p_pin[self.p_out.len() - 1] & 1) == 0 && (w & 0x3BC00000) == 0x29400000 {
                    let prev = self.p_out[self.p_out.len() - 1];
                    let (sp_ok, sm, srt1, srt2, srn, soff) = decode_stp_signed(prev);
                    if sp_ok && prev >> 30 == w >> 30 && (prev & 0x04000000) == (w & 0x04000000) && (w >> 5 & 31) == srn {
                        let loff = sext_bits(w >> 15 & 0x7F, 7) << a::msize(sm) as i32;
                        let d1 = w & 31;
                        let d2 = w >> 10 & 31;
                        if loff == soff && d1 != d2 && (sm >= a::M_VB || d1 < 31 && d2 < 31) {
                            let fw1 = if sm == a::M_X {
                                ast::pick(srt1 == d1, 0u32, a::mov_reg(true, d1, srt1))
                            } else if sm == a::M_W {
                                if srt1 == 31 {
                                    a::mov_reg(false, d1, a::ZR)
                                } else if srt1 == d1 && tr.zbits[srt1 as usize] != 0 && tr.zbits[srt1 as usize] <= 32 {
                                    0u32
                                } else {
                                    a::mov_reg(false, d1, srt1)
                                }
                            } else if sm == a::M_VQ {
                                ast::pick(srt1 == d1, 0u32, a::vmov(true, d1, srt1))
                            } else if sm == a::M_VD {
                                ast::pick(srt1 == d1, 0u32, a::fmov(true, d1, srt1))
                            } else if sm == a::M_VS {
                                ast::pick(srt1 == d1, 0u32, a::fmov(false, d1, srt1))
                            } else {
                                NONE
                            };
                            let fw2 = if sm == a::M_X {
                                ast::pick(srt2 == d2, 0u32, a::mov_reg(true, d2, srt2))
                            } else if sm == a::M_W {
                                if srt2 == 31 {
                                    a::mov_reg(false, d2, a::ZR)
                                } else if srt2 == d2 && tr.zbits[srt2 as usize] != 0 && tr.zbits[srt2 as usize] <= 32 {
                                    0u32
                                } else {
                                    a::mov_reg(false, d2, srt2)
                                }
                            } else if sm == a::M_VQ {
                                ast::pick(srt2 == d2, 0u32, a::vmov(true, d2, srt2))
                            } else if sm == a::M_VD {
                                ast::pick(srt2 == d2, 0u32, a::fmov(true, d2, srt2))
                            } else if sm == a::M_VS {
                                ast::pick(srt2 == d2, 0u32, a::fmov(false, d2, srt2))
                            } else {
                                NONE
                            };
                            if fw1 == 0 && fw2 == 0 {
                                self.p_remap[i] = self.p_out.len() as u32;
                                changed = true;
                                continue;
                            }
                            if fw1 == 0 && fw2 != NONE || fw2 == 0 && fw1 != NONE {
                                w = ast::pick(fw1 == 0, fw2, fw1);
                                changed = true;
                                if Gen::is_redundant_op(&tr, w) {
                                    self.p_remap[i] = self.p_out.len() as u32;
                                    continue;
                                }
                            }
                        }
                    }
                }

                // (a) Adjacent spill/reload pairing (`str`+`str` -> `stp`, `ldr`+`ldr` -> `ldp`).
                if ld_ok && w == self.code[i] && pairable_kind(m2) && self.p_out.len() > seg_start {
                    let scale = 1i32 << a::msize(m2) as i32;
                    let last = self.p_out.len() - 1;
                    let mut paired = false;
                    if (self.p_pin[last] & 1) == 0 {
                        let (p_ok, m1, load1, r1, rn1, off1) = decode_ldst(self.p_out[last]);
                        if p_ok && m1 == m2 && load1 == load2 && rn1 == rn2 && (off2 == off1 + scale || off2 == off1 - scale) {
                            let lo = ast::pick(off1 < off2, off1, off2);
                            let load_ok = !load1 || (self.p_pin[last] & 2) == 0 && (fl & PF_NO_LDP) == 0 && r1 != r2 && (m1 >= a::M_VB || r1 != rn1 && r1 < 31 && r2 < 31) && !peep_store_fwd_hazard(
                                &self.p_out,
                                seg_start,
                                last,
                                rn1,
                                lo,
                                2 * scale,
                            );
                            if load_ok && lo % scale == 0 && lo >= -64 * scale && lo <= 63 * scale {
                                let (rt1, rt2) = if off1 < off2 {
                                    (r1, r2)
                                } else {
                                    (r2, r1)
                                };
                                self.p_out[last] = a::ldstp(m1, load1, 2, rt1, rt2, rn1, lo);
                                let mut u = self.p_src[last] as usize;
                                while u <= i {
                                    self.p_remap[u] = last as u32;
                                    u += 1;
                                }
                                tr.step(w);
                                changed = true;
                                paired = true;
                            }
                        }
                    }
                    // Also pair two stores separated by a single pure GP ALU instruction that writes
                    // neither the base nor the first store's GP source register.
                    if !paired && !load2 && self.p_out.len() >= seg_start + 2 && (self.p_pin[last] & 1) == 0 && (self.p_pin[last - 1] & 1) == 0 {
                        let mid = self.p_out[last];
                        if is_pure_gp_alu(mid) {
                            let (p_ok, m1, load1, r1, rn1, off1) = decode_ldst(self.p_out[last - 1]);
                            let md = mid & 31;
                            if p_ok && !load1 && m1 == m2 && rn1 == rn2 && md != rn1 && (m1 >= a::M_VB || md != r1) && (off2 == off1 + scale || off2 == off1 - scale) {
                                let lo = ast::pick(off1 < off2, off1, off2);
                                if lo % scale == 0 && lo >= -64 * scale && lo <= 63 * scale {
                                    let (rt1, rt2) = if off1 < off2 {
                                        (r1, r2)
                                    } else {
                                        (r2, r1)
                                    };
                                    let st1_src = self.p_src[last - 1];
                                    self.p_out[last - 1] = mid;
                                    self.p_out[last] = a::ldstp(m1, false, 2, rt1, rt2, rn1, lo);
                                    self.p_src[last] = i as u32;
                                    let mut u = st1_src as usize;
                                    while u < i {
                                        self.p_remap[u] = (last - 1) as u32;
                                        u += 1;
                                    }
                                    self.p_remap[i] = last as u32;
                                    changed = true;
                                    paired = true;
                                }
                            }
                        }
                    }
                    if paired {
                        continue;
                    }
                }

                // (c2) Dead `mov rB, rA` immediately overwritten by `w` without reading `rB`.
                if self.p_out.len() > seg_start && (self.p_pin[self.p_out.len() - 1] & 1) == 0 {
                    let last = self.p_out.len() - 1;
                    let prev = self.p_out[last];
                    if (prev & 0x7FE0FFE0) == 0x2A0003E0 {
                        let rb = prev & 31;
                        if rb < 31 && overwrites_without_reading(w, rb) {
                            self.p_out[last] = w;
                            let mut u = self.p_src[last] as usize;
                            while u <= i {
                                self.p_remap[u] = last as u32;
                                u += 1;
                            }
                            tr.step(w);
                            changed = true;
                            continue;
                        }
                    }
                }
            }

            self.p_remap[i] = self.p_out.len() as u32;
            self.p_out.push(w);
            self.p_pin.push(ast::pick(pinned, 1u8, 0u8) | ast::pick((fl & PF_NO_LDP) != 0, 2u8, 0u8));
            self.p_src.push(i as u32);
            if (w & 0x1C000000) == 0x14000000 {
                tr.reset();
                seg_start = self.p_out.len();
            } else {
                tr.step(w);
            }
        }

        if !changed {
            return;
        }
        self.apply_code_remap(n);
    }

    // Populate `p_flags`, `mir_buf.fix_tgt`, `p_ibr`, and `p_iadr` for `self.code[0..n]`.
    fn rebuild_mir_meta(self: &mut Self, n: usize) {
        fill(&mut self.p_flags, n, 0u8);
        fill(&mut self.p_remap, n + 1, 0u32);
        fill(&mut self.mir_buf.fix_tgt, n, NONE);
        self.p_ibr.truncate(0);
        self.p_iadr.truncate(0);
        if n != 0 {
            self.p_flags[0] |= PF_TARGET;
        }
        if self.cr.fat != NONE && self.cr.fat as usize < n {
            self.p_flags[self.cr.fat as usize] |= PF_TARGET;
        }
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            let at = r.at as usize;
            if at < n {
                self.p_flags[at] |= PF_PIN;
                if r.kind == a::R_BRANCH26 && self.cr.obj().name_of(r.sym).starts_with("__sc_pk.") {
                    self.p_flags[at] |= PF_NORET;
                }
            }
        }
        for q in 0..self.noret_rels.len() {
            let raw = self.noret_rels[q];
            if (raw & NORET_TERM) == 0 {
                continue;
            }
            let rq = (raw & ~NORET_TERM) as usize;
            if rq < self.cr.rels.len() {
                let r = self.cr.rels[rq];
                let at = r.at as usize;
                if at < n && r.kind == a::R_BRANCH26 && self.cr.obj().name_of(r.sym).starts_with("__sc_ct.") {
                    self.p_flags[at] |= PF_NORET;
                }
            }
        }
        let nb = self.cr.b().blocks.len();
        for k in 0..nb {
            let bk = self.cr.b().blocks[k];
            if bk.param_len == 0 && bk.len == 2 {
                let c0 = self.cr.b().insts[bk.start as usize];
                let c1 = self.cr.b().insts[(bk.start + 1) as usize];
                if c0.op == O_CALL && c1.op == O_UNREACHABLE && self.cr.b().pool[c0.b as usize] == 0 {
                    let at = self.cr.blk_at[k];
                    if at != NONE && at as usize < n && (self.code[at as usize] & 0xFC000000) == 0x94000000 {
                        self.p_flags[at as usize] |= PF_NORET;
                    }
                }
            }
        }
        for q in 0..self.cr.fix.len() {
            let f = self.cr.fix[q];
            let w = (f >> 32) as usize;
            let k = (f & 0xFFFFFFFF) as usize;
            if w < n {
                self.p_flags[w] |= PF_PIN | PF_FIXUP;
                if k < self.cr.blk_at.len() && self.cr.blk_at[k] != NONE && self.cr.blk_at[k] as usize <= n {
                    let at = self.cr.blk_at[k];
                    self.mir_buf.fix_tgt[w] = at;
                    if at as usize < n {
                        self.p_flags[at as usize] |= PF_TARGET;
                    }
                }
            }
        }
        for q in 0..self.cr.epi.len() {
            let w = self.cr.epi[q] as usize;
            if w < n {
                self.p_flags[w] |= PF_PIN | PF_FIXUP;
                self.mir_buf.fix_tgt[w] = n as u32;
            }
        }
        for q in 0..self.cr.tails.len() {
            let w = (self.cr.tails[q] >> 32) as usize;
            if w < n {
                self.p_flags[w] |= PF_PIN | PF_FIXUP;
            }
        }
        for q in 0..self.vol_ranges.len() {
            let r = self.vol_ranges[q];
            let lo = (r >> 32) as usize;
            let hi = (r & 0xFFFFFFFF) as usize;
            let mut j = lo;
            while j < hi && j < n {
                self.p_flags[j] |= PF_PIN | PF_VOL;
                j += 1;
            }
        }
        for q in 0..self.no_ldp.len() {
            let w = self.no_ldp[q] as usize;
            if w < n {
                self.p_flags[w] |= PF_NO_LDP;
            }
        }
        for q in 0..self.cjt_hdr.len() {
            let aw = (self.cjt_hdr[q] >> 32) as usize;
            if aw < n {
                self.p_flags[aw] |= PF_PIN | PF_FIXUP;
            }
            if aw + 1 < n {
                self.p_flags[aw + 1] |= PF_PIN;
            }
        }
        for q in 0..self.cjt_ent.len() {
            let e = self.cjt_ent[q];
            if (e & CJT_CODE) != 0 {
                let tw = (e & ~CJT_CODE) as usize;
                if tw < n {
                    self.p_flags[tw] |= PF_TARGET;
                }
            } else if e as usize < self.cr.blk_at.len() {
                let at = self.cr.blk_at[e as usize];
                if at != NONE && at as usize < n {
                    self.p_flags[at as usize] |= PF_TARGET;
                }
            }
        }
        for i in 0..n {
            let fl = self.p_flags[i];
            if (fl & PF_FIXUP) != 0 {
                continue;
            }
            let w = self.code[i];
            if (w & 0xFFE0001F) == 0xD4200000 {
                self.p_flags[i] |= PF_PIN | PF_NORET;
                continue;
            }
            if (w & 0xFC000000) == 0x14000000 && (fl & PF_PIN) == 0 {
                let tgt = i as i64 + sext_bits(w & 0x3FFFFFF, 26) as i64;
                self.p_flags[i] |= PF_PIN;
                if tgt >= 0 && tgt < n as i64 {
                    self.p_flags[tgt as usize] |= PF_TARGET;
                }
                self.p_ibr.push((i as u32, tgt));
            } else if (w & 0xFF000010) == 0x54000000 || (w & 0x7E000000) == 0x34000000 {
                let tgt = i as i64 + sext_bits(w >> 5 & 0x7FFFF, 19) as i64;
                self.p_flags[i] |= PF_PIN;
                if tgt >= 0 && tgt < n as i64 {
                    self.p_flags[tgt as usize] |= PF_TARGET;
                }
                self.p_ibr.push((i as u32, tgt));
            } else if (w & 0x7E000000) == 0x36000000 {
                let tgt = i as i64 + sext_bits(w >> 5 & 0x3FFF, 14) as i64;
                self.p_flags[i] |= PF_PIN;
                if tgt >= 0 && tgt < n as i64 {
                    self.p_flags[tgt as usize] |= PF_TARGET;
                }
                self.p_ibr.push((i as u32, tgt));
            } else if (w & 0x9F000000) == 0x10000000 && (fl & PF_PIN) == 0 {
                let imm21 = sext_bits((w >> 5 & 0x7FFFF) << 2 | w >> 29 & 3, 21);
                let tgt = i as i64 + (imm21 >> 2) as i64;
                let rem = imm21 & 3;
                self.p_flags[i] |= PF_PIN;
                if tgt >= 0 && tgt < n as i64 {
                    self.p_flags[tgt as usize] |= PF_TARGET;
                }
                self.p_iadr.push((i as u32, tgt, rem));
            } else if (w & 0x1C000000) == 0x14000000 {
                self.p_flags[i] |= PF_PIN;
            }
        }
    }

    // Release-only (`opt >= 2`) lean flat-array MIR pass: windowed `ldp`/`stp` pairing, pre/post-index
    // addressing folding, and critical-path local list scheduling.
    fn mir_opt(self: &mut Self) {
        let mut n = self.code.len();
        if n < 2 || (self.cr.opf & lv::OP_ASM) != 0 {
            return;
        }
        // Compute exact mask of caller-saved GP+FP registers dead on function return (`x0..x17[+x18]`, `v0..v7, v16..v31` minus ABI return regs).
        let rl = self.cr.self_lay.ret;
        let mut ret_gp: u64 = 0;
        let mut ret_fp: u64 = 0;
        if rl.kind == ab::L_REG {
            for q in 0..rl.n as u32 {
                let pa = self.cr.self_lay.parts[(rl.p0 + q) as usize];
                if pa.v {
                    if pa.reg < 32 {
                        ret_fp |= 1u64 << (32 + pa.reg) as u64;
                    }
                } else if pa.reg < 31 {
                    ret_gp |= 1u64 << pa.reg as u64;
                }
            }
        } else if rl.kind != ab::L_NONE {
            ret_gp = 0xFu64;
            ret_fp = 0xFu64 << 32;
        }
        self.mir_buf.dead_at_ret = (0x3FFFFu64 | self.x18_bit()) & ~ret_gp | 0xFFFF00FFu64 << 32 & ~ret_fp;
        self.mir_buf.is_pm = self.pm;
        self.mir_buf.is_linux_x18 = self.elf;
        let canary_ok = self.cr.canary < 0 || self.cr.canary < self.cr.spill_base as i64 || self.cr.canary >= (self.cr.spill_base + self.cr.spill_top) as i64;
        if !self.cr.shrink && (self.cr.opf & (lv::OP_ASM | lv::OP_VASTART)) == 0 && self.va_save == NONE && canary_ok {
            if self.cr.spill_top != 0 {
                self.mir_buf.spill_lo = self.cr.spill_base as i32;
                self.mir_buf.spill_hi = (self.cr.spill_base + self.cr.spill_top) as i32;
            } else {
                self.mir_buf.spill_lo = 0;
                self.mir_buf.spill_hi = 0;
            }
            let (wlo, whi, wbad, wcbad) = gc::postreg_slot_window(
                self,
                self.out_size,
                self.cr.canary,
                self.dit,
                self.cr.sret_off,
            );
            self.mir_buf.local_lo = wlo;
            self.mir_buf.local_hi = whi;
            self.mir_buf.local_bad = wbad;
            self.mir_buf.local_call_bad = wcbad;
        } else {
            self.mir_buf.spill_lo = 0;
            self.mir_buf.spill_hi = 0;
            self.mir_buf.local_lo = 0;
            self.mir_buf.local_hi = 0;
            self.mir_buf.local_bad = ~0u64;
            self.mir_buf.local_call_bad = 0u64;
        }
        let local_sz = self.cr.spill_base + self.cr.spill_top + 15 & ~15u32;
        let mut fp_np: u32 = 0;
        for q in 0..5u32 {
            if (self.cr.csr >> (19 + 2 * q) as u64 & 3) != 0 {
                fp_np += 1;
            }
        }
        for q in 0..4u32 {
            if (self.cr.csr >> (40 + 2 * q) as u64 & 3) != 0 {
                fp_np += 1;
            }
        }
        let fp_csr = 16 * fp_np;
        let fp_leaf = !self.pm && self.frameless && !self.used_fp_retaddr && local_sz <= 32768 && self.cr.canary < 0 && !self.calls_before(
            self.code.len() as u32,
        );
        let can_fp = !fp_leaf && !self.cr.shrink && !self.pm && self.cr.max_align <= 16 && (self.cr.opf & lv::OP_ASM) == 0 && local_sz > 252 && local_sz + fp_csr <= 0x7FFFFFFFu32;
        self.mir_buf.fp_delta = if can_fp {
            (local_sz + fp_csr) as i32
        } else {
            0i32
        };
        self.mir_buf.used_fp_frame = false;
        self.mir_buf.saved_csr = self.cr.csr;
        self.mir_buf.avoid_mask = self.cr.lv.avoid;
        if self.cjt_hdr.len() == 0 {
            self.cleanup_branches();
        }
        n = self.code.len();
        if n < 2 {
            return;
        }
        self.rebuild_mir_meta(n);
        fill(&mut self.mir_buf.call_rd, n, 0x600701FFu64 | 0xFFu64 << 32);
        fill(&mut self.mir_buf.call_clob, n, 0u64);
        let full_cclob = 0x3FFFFu64 | self.x18_bit() | 0xFFFF00FFu64 << 32;
        for q in 0..self.call_at.len() {
            let at = self.call_at[q] as usize;
            if at < n {
                self.mir_buf.call_rd[at] = self.call_rd[q];
                self.mir_buf.call_clob[at] = self.call_clob[q];
            }
        }
        self.mir_buf.sym_mat_key.truncate(0);
        let mut n_page21: u32 = 0;
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            let at = r.at as usize;
            if at < n && r.kind == a::R_PAGE21 {
                n_page21 += 1;
            }
            if at < n && r.kind == a::R_BRANCH26 {
                let nm = self.cr.obj().name_of(r.sym);
                if nm == place::TK_PRE_GP_SYM || nm == place::TK_BOTH_GP_SYM {
                    self.mir_buf.call_rd[at] = 0x60000000u64;
                    self.mir_buf.call_clob[at] = 0x30000u64 | 0xFFFFFFFFu64 << 32;
                } else if nm.starts_with("__sc_tk.") {
                    self.mir_buf.call_rd[at] = 0x60000000u64;
                    self.mir_buf.call_clob[at] = 0x30000u64;
                } else if nm.starts_with("__sc_pk.") {
                    self.mir_buf.call_rd[at] = 0x60000000u64;
                    self.mir_buf.call_clob[at] = full_cclob;
                } else if nm.starts_with("__sc_ct.") {
                    self.mir_buf.call_rd[at] = 0x60000000u64;
                    if (self.p_flags[at] & PF_NORET) != 0 {
                        self.mir_buf.call_clob[at] = full_cclob;
                    }
                } else if self.mir_buf.call_clob[at] == 0 && (nm == "__sc_out.mset0" || nm == "___sc_out.mset0") {
                    self.mir_buf.call_rd[at] = 0x60000005u64;
                    self.mir_buf.call_clob[at] = self.mset0_clob();
                } else if self.mir_buf.call_clob[at] == 0 && (nm == "memcpy" || nm == "memset" || nm == "memmove" || nm == "memcmp" || nm == "_memcpy" || nm == "_memset" || nm == "_memmove" || nm == "_memcmp" || nm.starts_with(
                    "__sc_out.m",
                ) || nm.starts_with("___sc_out.m")) {
                    if nm.starts_with("__sc_out.m") || nm.starts_with("___sc_out.m") {
                        self.mir_buf.call_rd[at] = 0x60000007u64;
                    }
                    self.mir_buf.call_clob[at] = full_cclob;
                }
            }
        }
        if n_page21 >= 2 {
            self.mir_buf.sym_mat_key.resize_default(n);
            let nrels = self.cr.rels.len();
            for q0 in 0..nrels {
                let r0 = self.cr.rels[q0];
                let at = r0.at as usize;
                if r0.kind != a::R_PAGE21 || at + 1 >= n || (self.p_flags[at + 1] & 1) != 0 {
                    continue;
                }
                let w0 = self.code[at];
                let w1 = self.code[at + 1];
                let rd = w0 & 31;
                if rd >= 31 || (w0 & 0x9F000000) != 0x90000000 || (w1 & 0xFFC00000) != 0x91000000 || (w1 & 31) != rd || (w1 >> 5 & 31) != rd {
                    continue;
                }
                let mut hit_off = false;
                let mut conflict = false;
                for q1 in 0..nrels {
                    if q1 == q0 {
                        continue;
                    }
                    let r1 = self.cr.rels[q1];
                    if r1.at as usize == at {
                        conflict = true;
                        break;
                    }
                    if r1.at as usize == at + 1 {
                        if !hit_off && r1.kind == a::R_PAGEOFF12 && r1.sym == r0.sym && r1.addend == r0.addend {
                            hit_off = true;
                        } else {
                            conflict = true;
                            break;
                        }
                    }
                }
                if hit_off && !conflict {
                    self.mir_buf.sym_mat_key[at] = pr::mat_sym_key(r0.sym, r0.addend);
                }
            }
        }
        if mir::optimize(&mut self.mir_buf, self.code[0..n], self.p_flags[0..n], &mut self.p_out, &mut self.p_remap) {
            if self.mir_buf.used_fp_frame {
                self.used_fp_retaddr = true;
            }
            self.apply_code_remap(n);
        }
        // Shrink prologue CSR saves and stack frame when post-RA register/spill optimization freed them.
        if !self.cr.shrink && !self.mir_buf.used_fp_frame && (self.cr.opf & (lv::OP_ASM | lv::OP_VASTART)) == 0 {
            if self.mir_buf.used_regs != ~0u64 {
                self.cr.csr &= self.mir_buf.used_regs & (XFIX | vfix());
            }
            if !self.pm && self.cr.canary < 0 && self.cr.spill_top != 0 {
                if self.mir_buf.spill_cleared {
                    self.cr.spill_top = 0;
                } else if self.mir_buf.new_spill_top != NONE && self.mir_buf.new_spill_top < self.cr.spill_top {
                    self.cr.spill_top = self.mir_buf.new_spill_top;
                }
            }
        }
        self.fold_pageoff();
        if self.cjt_hdr.len() == 0 {
            self.outline_tick_stubs();
            self.outline_cold_seqs();
            self.relocate_tick_blocks();
            self.cleanup_branches();
            if self.reorder_blocks() {
                self.cleanup_branches();
            }
            if self.rotate_latches() {
                self.cleanup_branches();
            }
            if self.merge_tails() {
                self.cleanup_branches();
            }
        }
    }

    // Apply an arbitrary word-index permutation/remap `self.p_remap[0..=n]` (including length-preserving
    // permutations where `self.p_out.len() == n`) to all metadata tables and swap `self.code` with `self.p_out`.
    fn apply_perm_remap(self: &mut Self, n: usize) {
        let new_n = self.p_out.len();
        self.p_remap[n] = new_n as u32;
        for k in 0..self.cr.blk_at.len() {
            let at = self.cr.blk_at[k];
            if at != NONE && at as usize <= n {
                self.cr.blk_at[k] = self.p_remap[at as usize];
            }
        }
        if self.cr.fat != NONE && self.cr.fat as usize <= n {
            self.cr.fat = self.p_remap[self.cr.fat as usize];
        }
        for q in 0..self.cr.fix.len() {
            let f = self.cr.fix[q];
            let ow = (f >> 32) as usize;
            if ow <= n {
                self.cr.fix[q] = self.p_remap[ow] as u64 << 32 | f & 0xFFFFFFFF;
            }
        }
        for q in 0..self.cr.epi.len() {
            let ow = self.cr.epi[q] as usize;
            if ow <= n {
                self.cr.epi[q] = self.p_remap[ow];
            }
        }
        if self.cr.epi.len() > 1 {
            self.cr.epi.sort();
        }
        for q in 0..self.cr.tails.len() {
            let t = self.cr.tails[q];
            let ow = (t >> 32) as usize;
            if ow <= n {
                self.cr.tails[q] = self.p_remap[ow] as u64 << 32 | t & 0xFFFFFFFF;
            }
        }
        for q in 0..self.cr.rels.len() {
            let ow = self.cr.rels[q].at as usize;
            if ow <= n {
                self.cr.rels.index_mut(q).at = self.p_remap[ow];
            }
        }
        for q in 0..self.call_at.len() {
            let ow = self.call_at[q] as usize;
            if ow <= n {
                self.call_at[q] = self.p_remap[ow];
            }
        }
        for q in 0..self.p_ibr.len() {
            let (ow, ot) = self.p_ibr[q];
            let nw = self.p_remap[ow as usize] as usize;
            let nt = if ot >= 0 && ot <= n as i64 {
                self.p_remap[ot as usize] as i64
            } else {
                nw as i64 + (ot - ow as i64)
            };
            let off = ((nt - nw as i64) * 4) as i32;
            self.p_out[nw] = a::repatch(self.p_out[nw], off);
        }
        for q in 0..self.p_iadr.len() {
            let (ow, ot, rem) = self.p_iadr[q];
            let nw = self.p_remap[ow as usize] as usize;
            let nt = if ot >= 0 && ot <= n as i64 {
                self.p_remap[ot as usize] as i64
            } else {
                nw as i64 + (ot - ow as i64)
            };
            let off = ((nt - nw as i64) * 4 + rem as i64) as i32;
            self.p_out[nw] = a::adr(false, self.p_out[nw] & 31, off);
        }
        let old = replace(&mut self.code, replace(&mut self.p_out, Vector::<u32>::new()));
        self.p_out = old;
    }

    // Relocate loop-inline cold safepoint tick blocks (`bl __sc_out.tk.* / __sc_tk.*; ...; b ...`)
    // out of warm loops to the function tail so latch->exit fallthrough is contiguous and `b exit` elides.
    fn relocate_tick_blocks(self: &mut Self) {
        let p_rt = self.cr.p();
        let n = self.code.len();
        if !p_rt.tail || p_rt.debug || n < 8 || n > 200000 || self.vol_ranges.len() != 0 || self.cr.rels.len() == 0 {
            return;
        }
        let ra = self.cr.fat;
        let min_i: usize = if ra == NONE {
            1
        } else {
            (ra as usize).max(1)
        };
        if min_i + 3 >= n {
            return;
        }
        let mut any_tk = false;
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            if r.kind == a::R_BRANCH26 && r.at as usize >= min_i && r.at as usize + 2 < n && self.code[r.at as usize] == a::bl(
                0,
            ) {
                let nm = self.cr.obj().name_of(r.sym);
                if nm.starts_with("__sc_out.tk.") || nm == place::TK_PRE_SYM || nm == place::TK_BOTH_SYM || nm == place::TK_PRE_GP_SYM || nm == place::TK_BOTH_GP_SYM {
                    any_tk = true;
                    break;
                }
            }
        }
        if !any_tk {
            return;
        }
        self.rebuild_mir_meta(n);
        let mut is_tk = replace(&mut self.tk_b0, Vector::<bool>::new());
        let mut has_rel = replace(&mut self.tk_b1, Vector::<bool>::new());
        let mut has_tail = replace(&mut self.tk_b2, Vector::<bool>::new());
        let mut is_jt = replace(&mut self.tk_b3, Vector::<bool>::new());
        let mut has_tbz_in = replace(&mut self.tk_b4, Vector::<bool>::new());
        let mut moved = replace(&mut self.tk_b5, Vector::<bool>::new());
        defer {
            self.tk_b0 = is_tk;
            self.tk_b1 = has_rel;
            self.tk_b2 = has_tail;
            self.tk_b3 = is_jt;
            self.tk_b4 = has_tbz_in;
            self.tk_b5 = moved;
        }
        fill(&mut is_tk, n, false);
        fill(&mut has_rel, n, false);
        fill(&mut has_tail, n, false);
        fill(&mut is_jt, n, false);
        fill(&mut has_tbz_in, n, false);
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            let at = r.at as usize;
            if at < n {
                has_rel[at] = true;
                if r.kind == a::R_BRANCH26 && self.code[at] == a::bl(0) {
                    let nm = self.cr.obj().name_of(r.sym);
                    if nm.starts_with("__sc_out.tk.") || nm == place::TK_PRE_SYM || nm == place::TK_BOTH_SYM || nm == place::TK_PRE_GP_SYM || nm == place::TK_BOTH_GP_SYM {
                        is_tk[at] = true;
                    }
                }
            }
        }
        for q in 0..self.cr.tails.len() {
            let at = (self.cr.tails[q] >> 32) as usize;
            if at < n {
                has_tail[at] = true;
            }
        }
        for q in 0..self.p_iadr.len() {
            let (ai, tgt, _) = self.p_iadr[q];
            if tgt >= 0 && tgt < n as i64 {
                let mut k = tgt as usize;
                while k < n && (self.code[k] & 0xFC000000) == 0x14000000 && !has_rel[k] && !has_tail[k] {
                    is_jt[k] = true;
                    k += 1;
                }
            }
            if ai as usize < n {
                is_jt[ai as usize] = true;
            }
        }
        if n > 7000 {
            for q in 0..self.cr.fix.len() {
                let w = (self.cr.fix[q] >> 32) as usize;
                if w < n && (self.code[w] & 0x7E000000) == 0x36000000 {
                    let tgt = self.mir_buf.fix_tgt[w] as usize;
                    if tgt < n {
                        has_tbz_in[tgt] = true;
                    }
                }
            }
            for q in 0..self.p_ibr.len() {
                let (ow, ot) = self.p_ibr[q];
                if ow as usize < n && (self.code[ow as usize] & 0x7E000000) == 0x36000000 && ot >= 0 && ot < n as i64 {
                    has_tbz_in[ot as usize] = true;
                }
            }
        }

        fill(&mut moved, n, false);
        let mut any_moved = false;
        let mut i: usize = min_i;
        while i + 2 < n {
            if !is_tk[i] || is_jt[i] || has_tail[i] || n > 7000 && has_tbz_in[i] {
                i += 1;
                continue;
            }
            if ra != NONE && i == ra as usize {
                i += 1;
                continue;
            }
            let pw = self.code[i - 1];
            let prev_uncond = (pw & 0xFC000000) == 0x14000000 && !has_rel[i - 1] && !has_tail[i - 1] || pw == a::RET || (pw & 0xFFFFFC1F) == 0xD61F0000 || (pw & 0xFFE0001F) == 0xD4200000 || (self.p_flags[i - 1] & PF_NORET) != 0;
            if !prev_uncond {
                i += 1;
                continue;
            }
            let lim = (i + 7).min(n - 1);
            let mut end: usize = NONE as usize;
            let mut ok = true;
            for k in i + 1..lim {
                if (self.p_flags[k] & PF_TARGET) != 0 || is_jt[k] || has_tail[k] {
                    ok = false;
                    break;
                }
                let kw = self.code[k];
                if n > 7000 && (kw & 0x7E000000) == 0x36000000 {
                    ok = false;
                    break;
                }
                if (kw & 0xFC000000) == 0x14000000 && !has_rel[k] || kw == a::RET {
                    end = k;
                    break;
                }
            }
            if ok && end != NONE as usize && end + 1 < n {
                for k in i..=end {
                    moved[k] = true;
                }
                any_moved = true;
                i = end + 1;
            } else {
                i += 1;
            }
        }
        if !any_moved {
            return;
        }
        self.p_out.truncate(0);
        self.p_out.reserve(n);
        for k in 0..n {
            if !moved[k] {
                self.p_remap[k] = self.p_out.len() as u32;
                self.p_out.push(self.code[k]);
            }
        }
        for k in 0..n {
            if moved[k] {
                self.p_remap[k] = self.p_out.len() as u32;
                self.p_out.push(self.code[k]);
            }
        }
        self.apply_perm_remap(n);
    }

    // Post-RA zero-penalty fallthrough chain permutation: partition `0..n` into maximal fallthrough
    // chains (`C_0 .. C_{m-1}` where each chain's entry has no fallthrough predecessor and its exit
    // has no fallthrough successor), preserving shrink-wrap `fat` and `outlined_lo` zone boundaries
    // and keeping jump-table dispatch vectors contiguous, then greedily chain `b T` and `b.cc T1; b T2`
    // exits from head chains (`in_deg == 0`) first so `cleanup_branches` deletes `b T` / inverts `b.cc`.
    fn reorder_blocks(self: &mut Self) bool {
        let p_rl = self.cr.p();
        let n = self.code.len();
        if !p_rl.tail || p_rl.debug || n < 4 || n > 128000 || self.vol_ranges.len() != 0 || self.far {
            return false;
        }
        self.rebuild_mir_meta(n);
        let mut has_rel = replace(&mut self.tk_b0, Vector::<bool>::new());
        let mut has_tail = replace(&mut self.tk_b1, Vector::<bool>::new());
        let mut is_epi = replace(&mut self.tk_b2, Vector::<bool>::new());
        let mut in_jt = replace(&mut self.tk_b3, Vector::<bool>::new());
        let mut has_pred2 = replace(&mut self.tk_b4, Vector::<bool>::new());
        let mut placed = replace(&mut self.tk_b5, Vector::<bool>::new());
        let mut br_tgt = replace(&mut self.tk_u0, Vector::<u32>::new());
        let mut c_lo = replace(&mut self.tk_u1, Vector::<u32>::new());
        let mut c_hi = replace(&mut self.tk_u2, Vector::<u32>::new());
        let mut word_chain = replace(&mut self.tk_u3, Vector::<u32>::new());
        let mut succ1 = replace(&mut self.tk_u4, Vector::<u32>::new());
        let mut succ2 = replace(&mut self.tk_u5, Vector::<u32>::new());
        let mut in_deg0 = replace(&mut self.tk_u6, Vector::<u32>::new());
        let mut in_deg = replace(&mut self.tk_u7, Vector::<u32>::new());
        let mut order = replace(&mut self.tk_u8, Vector::<u32>::new());
        let mut c_zone = replace(&mut self.tk_u8_0, Vector::<u8>::new());
        defer {
            self.tk_b0 = has_rel;
            self.tk_b1 = has_tail;
            self.tk_b2 = is_epi;
            self.tk_b3 = in_jt;
            self.tk_b4 = has_pred2;
            self.tk_b5 = placed;
            self.tk_u0 = br_tgt;
            self.tk_u1 = c_lo;
            self.tk_u2 = c_hi;
            self.tk_u3 = word_chain;
            self.tk_u4 = succ1;
            self.tk_u5 = succ2;
            self.tk_u6 = in_deg0;
            self.tk_u7 = in_deg;
            self.tk_u8 = order;
            self.tk_u8_0 = c_zone;
        }
        fill(&mut has_rel, n, false);
        fill(&mut has_tail, n, false);
        fill(&mut is_epi, n, false);
        fill(&mut in_jt, n, false);
        for q in 0..self.cr.rels.len() {
            let at = self.cr.rels[q].at as usize;
            if at < n {
                has_rel[at] = true;
            }
        }
        for q in 0..self.cr.tails.len() {
            let at = (self.cr.tails[q] >> 32) as usize;
            if at < n {
                has_tail[at] = true;
            }
        }
        for q in 0..self.cr.epi.len() {
            let w = self.cr.epi[q] as usize;
            if w < n {
                is_epi[w] = true;
            }
        }
        for q in 0..self.p_iadr.len() {
            let (_, tgt, _) = self.p_iadr[q];
            if tgt >= 0 && tgt < n as i64 {
                let mut k = tgt as usize;
                while k < n && (self.code[k] & 0xFC000000) == 0x14000000 && !has_rel[k] && !has_tail[k] {
                    in_jt[k] = true;
                    k += 1;
                }
            }
        }
        fill(&mut br_tgt, n, NONE);
        for q in 0..self.cr.fix.len() {
            let w = (self.cr.fix[q] >> 32) as usize;
            if w < n && self.mir_buf.fix_tgt[w] as usize <= n {
                br_tgt[w] = self.mir_buf.fix_tgt[w];
            }
        }
        for q in 0..self.p_ibr.len() {
            let (ow, ot) = self.p_ibr[q];
            if ow as usize < n && ot >= 0 && ot <= n as i64 {
                br_tgt[ow as usize] = ot as u32;
            }
        }
        let fat = if self.cr.fat != NONE && self.cr.fat as usize < n {
            self.cr.fat as usize
        } else {
            0usize
        };
        let out_lo = if self.outlined_lo != NONE && self.outlined_lo as usize < n {
            self.outlined_lo as usize
        } else {
            n
        };
        if fat > out_lo {
            return false;
        }
        // Partition `0..n` into maximal fallthrough chains split after unconditional terminators
        // (keeping contiguous jump-table `b` vectors inside a single chain).
        c_lo.truncate(0);
        c_hi.truncate(0);
        fill(&mut word_chain, n, NONE);
        let mut start: usize = 0;
        for i in 0..n {
            let w = self.code[i];
            let uncond = (w & 0xFC000000) == 0x14000000 || w == a::RET || (w & 0xFFFFFC1F) == 0xD61F0000 || (w & 0xFFE0001F) == 0xD4200000 || (self.p_flags[i] & PF_NORET) != 0;
            let split_jt = in_jt[i] && i + 1 < n && in_jt[i + 1];
            let split_now = !split_jt && (uncond || i + 1 == n);
            if split_now {
                let cid = c_lo.len() as u32;
                c_lo.push(start as u32);
                c_hi.push((i + 1) as u32);
                word_chain[start] = cid;
                start = i + 1;
            }
        }
        let nc = c_lo.len();
        if nc < 3 {
            return false;
        }
        c_zone.truncate(0);
        c_zone.reserve(nc);
        for c in 0..nc {
            let lo = c_lo[c] as usize;
            let hi = c_hi[c] as usize;
            if fat != 0 && lo < fat && hi > fat || lo < out_lo && hi > out_lo {
                return false;
            }
            let z: u8 = if fat != 0 && lo < fat {
                0
            } else if lo < out_lo {
                1
            } else {
                2
            };
            c_zone.push(z);
        }
        // Pin the last chain if it falls through to the epilogue at `n`, or if `fat` starts mid-function
        // pin the chain starting at `fat` first in zone 1 (just in case `fat` is entered by fallthrough).
        let last_w = self.code[n - 1];
        let last_uncond = (last_w & 0xFC000000) == 0x14000000 || last_w == a::RET || (last_w & 0xFFFFFC1F) == 0xD61F0000 || (last_w & 0xFFE0001F) == 0xD4200000 || (self.p_flags[n - 1] & PF_NORET) != 0;
        let mut pin_last_c: usize = nc;
        if !last_uncond {
            pin_last_c = nc - 1;
        } else if fat == 0 && out_lo == n {
            // Pick one non-entry chain ending in `b epilogue` to place last so `finish()` pops `b epilogue`.
            for c in 1..nc {
                let last = c_hi[c] as usize - 1;
                if is_epi[last] && (self.code[last] & 0xFC000000) == 0x14000000 && !in_jt[last] {
                    pin_last_c = c;
                    break;
                }
            }
        }
        let fat_chain = if fat != 0 {
            word_chain[fat]
        } else {
            NONE
        };
        // Precompute preferred (`succ1`) and alternate (`succ2`, via `b.cc T1; b T2`) same-zone targets.
        fill(&mut succ1, nc, NONE);
        fill(&mut succ2, nc, NONE);
        fill(&mut in_deg0, nc, 0);
        fill(&mut has_pred2, nc, false);
        let allow_cond_epi = !self.cr.shrink && !self.pm && fat == 0;
        for c in 0..nc {
            let lo = c_lo[c] as usize;
            let last = c_hi[c] as usize - 1;
            if in_jt[last] {
                continue;
            }
            let lw = self.code[last];
            if (lw & 0xFC000000) == 0x14000000 && !has_rel[last] && !has_tail[last] {
                if !is_epi[last] {
                    let t2 = br_tgt[last];
                    if t2 != NONE && t2 as usize < n {
                        let tc = word_chain[t2 as usize];
                        if tc != NONE && tc != c as u32 && tc != 0 && tc != fat_chain && tc as usize != pin_last_c && c_zone[tc as usize] == c_zone[c] {
                            succ1[c] = tc;
                            in_deg0[tc as usize] += 1;
                        }
                    }
                }
                if (!is_epi[last] || allow_cond_epi) && last > lo && (self.p_flags[last] & PF_TARGET) == 0 && !has_rel[last - 1] && !has_tail[last - 1] && !is_epi[last - 1] {
                    let pw = self.code[last - 1];
                    let is_cond = (pw & 0xFF000010) == 0x54000000 || (pw & 0x7E000000) == 0x34000000 || (pw & 0x7E000000) == 0x36000000;
                    if is_cond {
                        let t1 = br_tgt[last - 1];
                        if t1 != NONE && t1 as usize < n {
                            let tc1 = word_chain[t1 as usize];
                            if tc1 != NONE && tc1 != c as u32 && tc1 != 0 && tc1 != fat_chain && tc1 as usize != pin_last_c && c_zone[tc1 as usize] == c_zone[c] {
                                succ2[c] = tc1;
                                has_pred2[tc1 as usize] = true;
                            }
                        }
                    }
                }
            }
        }
        // Build order zone-by-zone (`0, 1, 2`), starting new traces from `in_deg == 0` heads first.
        // If a large function exceeds `tbz` reach on the unbounded greedy layout, retry with bounded chain jumps.
        order.reserve(nc);
        for attempt in 0..2u32 {
            if attempt == 1 && n <= 7000 {
                return false;
            }
            let max_jump: i64 = if attempt == 0 {
                1i64 << 30
            } else {
                3500
            };
            let pin_z1 = if fat != 0 {
                fat_chain
            } else {
                pcfg::NONE
            };
            if !pcfg::plan_order(
                nc,
                &c_lo,
                &c_zone,
                &succ1,
                &succ2,
                &in_deg0,
                &has_pred2,
                pin_z1,
                pin_last_c,
                max_jump,
                &mut placed,
                &mut in_deg,
                &mut order,
            ) {
                return false;
            }
            // Build `p_remap` and verify every internal branch stays within range before committing.
            self.p_out.truncate(0);
            self.p_out.reserve(n);
            for oi in 0..nc {
                let c = order[oi] as usize;
                for k in c_lo[c] as usize..c_hi[c] as usize {
                    self.p_remap[k] = self.p_out.len() as u32;
                    self.p_out.push(self.code[k]);
                }
            }
            self.p_remap[n] = n as u32;
            let mut ok = true;
            for q in 0..self.cr.fix.len() {
                let ow = (self.cr.fix[q] >> 32) as usize;
                if ow >= n {
                    continue;
                }
                let ot = self.mir_buf.fix_tgt[ow] as usize;
                if ot > n {
                    continue;
                }
                let nw = self.p_remap[ow] as i64;
                let nt = self.p_remap[ot] as i64;
                let w = self.code[ow];
                let dist_w = nt - nw;
                let is_tbz = (w & 0x7E000000) == 0x36000000;
                if !a::reaches(w, dist_w * 4) || is_tbz && (dist_w > 7500 || dist_w < -7500) {
                    ok = false;
                    break;
                }
            }
            if ok {
                for q in 0..self.p_ibr.len() {
                    let (ow_u, ot_i) = self.p_ibr[q];
                    let ow = ow_u as usize;
                    if ow >= n || ot_i < 0 || ot_i > n as i64 {
                        continue;
                    }
                    let nw = self.p_remap[ow] as i64;
                    let nt = self.p_remap[ot_i as usize] as i64;
                    let w = self.code[ow];
                    let dist_w = nt - nw;
                    let is_tbz = (w & 0x7E000000) == 0x36000000;
                    if !a::reaches(w, dist_w * 4) || is_tbz && (dist_w > 7500 || dist_w < -7500) {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                for q in 0..self.p_iadr.len() {
                    let (ow_u, ot_i, _) = self.p_iadr[q];
                    let ow = ow_u as usize;
                    if ow >= n || ot_i < 0 || ot_i > n as i64 {
                        continue;
                    }
                    let nw = self.p_remap[ow] as i64;
                    let nt = self.p_remap[ot_i as usize] as i64;
                    let dist_b = (nt - nw) * 4;
                    if dist_b < -1048576 || dist_b > 1048575 {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                self.apply_perm_remap(n);
                return true;
            }
        }
        return false;
    }

    // Post-RA loop latch rotation: move small multi-predecessor latches ending in a conditional back-edge
    // immediately before their loop header and invert the back-edge to exit, turning 2 taken branches/iter into 1.
    fn rotate_latches(self: &mut Self) bool {
        let p_rl = self.cr.p();
        let n = self.code.len();
        if !p_rl.tail || p_rl.debug || n < 8 || n > 7000 || self.vol_ranges.len() != 0 || self.far {
            return false;
        }
        // Fast zero-alloc pre-check: require at least one backward conditional branch before rebuilding metadata.
        // Backward branches may still be pending in `self.cr.fix` (offset 0 in `self.code`) or already patched
        // directly into `self.code` with negative PC-relative offsets by `cleanup_branches`.
        let mut has_back = false;
        for q in 0..self.cr.fix.len() {
            let f = self.cr.fix[q];
            let w = (f >> 32) as usize;
            let k = (f & 0xFFFFFFFF) as usize;
            if w >= 2 && w < n - 1 && k < self.cr.blk_at.len() && self.cr.blk_at[k] != NONE && self.cr.blk_at[k] as usize < w {
                let cw = self.code[w];
                if (cw & 0xFF000010) == 0x54000000 || (cw & 0x7E000000) == 0x34000000 || (cw & 0x7E000000) == 0x36000000 {
                    has_back = true;
                    break;
                }
            }
        }
        if !has_back {
            for i in 2..n - 1 {
                let cw = self.code[i];
                if ((cw & 0xFF000010) == 0x54000000 || (cw & 0x7E000000) == 0x34000000) && (cw & 0x00800000) != 0 || (cw & 0x7E000000) == 0x36000000 && (cw & 0x00040000) != 0 {
                    has_back = true;
                    break;
                }
            }
        }
        if !has_back {
            return false;
        }
        self.rebuild_mir_meta(n);
        let mut fix_at = replace(&mut self.tk_u0, Vector::<u32>::new());
        let mut epi_at = replace(&mut self.tk_u1, Vector::<u32>::new());
        let mut ibr_at = replace(&mut self.tk_u2, Vector::<u32>::new());
        let mut has_rel = replace(&mut self.tk_b1, Vector::<bool>::new());
        let mut has_tail = replace(&mut self.tk_b2, Vector::<bool>::new());
        let mut is_jt = replace(&mut self.tk_b3, Vector::<bool>::new());
        defer {
            self.tk_u0 = fix_at;
            self.tk_u1 = epi_at;
            self.tk_u2 = ibr_at;
            self.tk_b1 = has_rel;
            self.tk_b2 = has_tail;
            self.tk_b3 = is_jt;
        }
        fill(&mut fix_at, n, NONE);
        fill(&mut epi_at, n, NONE);
        fill(&mut ibr_at, n, NONE);
        fill(&mut has_rel, n, false);
        fill(&mut has_tail, n, false);
        fill(&mut is_jt, n, false);

        for q in 0..self.cr.rels.len() {
            let at = self.cr.rels[q].at as usize;
            if at < n {
                has_rel[at] = true;
            }
        }
        for q in 0..self.cr.tails.len() {
            let at = (self.cr.tails[q] >> 32) as usize;
            if at < n {
                has_tail[at] = true;
            }
        }
        for q in 0..self.cr.fix.len() {
            let w = (self.cr.fix[q] >> 32) as usize;
            if w < n {
                fix_at[w] = q as u32;
            }
        }
        for q in 0..self.cr.epi.len() {
            let w = self.cr.epi[q] as usize;
            if w < n {
                epi_at[w] = q as u32;
            }
        }
        for q in 0..self.p_ibr.len() {
            let w = self.p_ibr[q].0 as usize;
            if w < n {
                ibr_at[w] = q as u32;
            }
        }
        for q in 0..self.p_iadr.len() {
            let (ai, tgt, _) = self.p_iadr[q];
            if tgt >= 0 && tgt < n as i64 {
                let mut k = tgt as usize;
                while k < n && (self.code[k] & 0xFC000000) == 0x14000000 && !has_rel[k] && !has_tail[k] {
                    is_jt[k] = true;
                    k += 1;
                }
            }
            if ai as usize < n {
                is_jt[ai as usize] = true;
            }
        }

        // Precompute branch target for every word (`NONE` if not an internal branch).
        let mut br_tgt = replace(&mut self.tk_u3, Vector::<u32>::new());
        let mut rot_at_h = replace(&mut self.tk_u4, Vector::<u32>::new());
        let mut ft_at_ls = replace(&mut self.tk_u5, Vector::<u32>::new());
        let mut in_latch = replace(&mut self.tk_b4, Vector::<bool>::new());
        let mut used = replace(&mut self.tk_b5, Vector::<bool>::new());
        let mut fix_dead = replace(&mut self.tk_b6, Vector::<bool>::new());
        let mut ibr_dead = replace(&mut self.tk_b7, Vector::<bool>::new());
        let mut cands = replace(&mut self.tk_rl_cands, Vector::<(u32, u32, u32, bool, bool)>::new());
        defer {
            self.tk_u3 = br_tgt;
            self.tk_u4 = rot_at_h;
            self.tk_u5 = ft_at_ls;
            self.tk_b4 = in_latch;
            self.tk_b5 = used;
            self.tk_b6 = fix_dead;
            self.tk_b7 = ibr_dead;
            self.tk_rl_cands = cands;
        }
        fill(&mut br_tgt, n, NONE);
        for q in 0..self.cr.fix.len() {
            let w = (self.cr.fix[q] >> 32) as usize;
            if w < n && self.mir_buf.fix_tgt[w] as usize <= n {
                br_tgt[w] = self.mir_buf.fix_tgt[w];
            }
        }
        for q in 0..self.p_ibr.len() {
            let (ow, ot) = self.p_ibr[q];
            if ow as usize < n && ot >= 0 && ot <= n as i64 {
                br_tgt[ow as usize] = ot as u32;
            }
        }

        // Candidate arrays indexed by word: `rot_at_h[h]` = cand idx, `in_latch[k]` = true, `ft_at_ls[ls]` = cand idx.
        fill(&mut rot_at_h, n, NONE);
        fill(&mut in_latch, n, false);
        fill(&mut used, n, false);
        // Each candidate: `(h_start, l_start, l_end, need_pre_b, need_ft_b)`.
        cands.clear();

        for l_end in 2..n - 1 {
            if used[l_end] || is_jt[l_end] || has_rel[l_end] || has_tail[l_end] || epi_at[l_end] != NONE {
                continue;
            }
            let w = self.code[l_end];
            let is_cond = (w & 0xFF000010) == 0x54000000 || (w & 0x7E000000) == 0x34000000 || (w & 0x7E000000) == 0x36000000;
            if !is_cond {
                continue;
            }
            let h_u32 = br_tgt[l_end];
            if h_u32 == NONE || h_u32 == 0 || h_u32 as usize >= l_end || l_end - h_u32 as usize > 400 {
                continue;
            }
            let h = h_u32 as usize;
            if is_jt[h] || used[h] || used[l_end + 1] {
                continue;
            }
            // Do not move code across the shrink-wrap prologue cutpoint `cr.fat`.
            if self.cr.fat != NONE && !(l_end + 1 < self.cr.fat as usize || h > self.cr.fat as usize) {
                continue;
            }
            // Walk back up to 12 insns from `l_end` to find the latch block start `l_start`.
            let mut l_start = l_end;
            while l_start > h && l_end - l_start < 12 && (self.p_flags[l_start] & PF_TARGET) == 0 {
                l_start -= 1;
            }
            if l_start <= h || (self.p_flags[l_start] & PF_TARGET) == 0 {
                continue;
            }
            // Ensure latch `[l_start ..= l_end]` is clean straight-line code with no relocs/branches/jump-tables.
            let mut clean = true;
            for k in l_start..=l_end {
                if used[k] || is_jt[k] || has_rel[k] || has_tail[k] {
                    clean = false;
                    break;
                }
                if k < l_end && (self.code[k] & 0x1C000000) == 0x14000000 {
                    clean = false;
                    break;
                }
            }
            if !clean {
                continue;
            }
            // Count internal jumps from `[h .. l_start)` targeting `l_start`.
            let mut int_jumps: u32 = 0;
            for k in h..l_start {
                if br_tgt[k] == l_start as u32 {
                    int_jumps += 1;
                }
            }
            let pw_l = self.code[l_start - 1];
            let l_prev_uncond = (pw_l & 0xFC000000) == 0x14000000 && !has_rel[l_start - 1] && !has_tail[l_start - 1] || pw_l == a::RET || (pw_l & 0xFFFFFC1F) == 0xD61F0000 || (pw_l & 0xFFE0001F) == 0xD4200000 || (self.p_flags[l_start - 1] & PF_NORET) != 0;
            let pw_h = self.code[h - 1];
            let h_prev_uncond = (pw_h & 0xFC000000) == 0x14000000 && !has_rel[h - 1] && !has_tail[h - 1] || pw_h == a::RET || (pw_h & 0xFFFFFC1F) == 0xD61F0000 || (pw_h & 0xFFE0001F) == 0xD4200000 || (self.p_flags[h - 1] & PF_NORET) != 0;
            let need_pre_b = !h_prev_uncond;
            // Rotate non-fallthrough latches with >= 2 internal jumps (or >= 1 with free entry `!need_pre_b`),
            // and fallthrough latches only when >= 3 internal jumps outweigh the inserted `b header` + `b latch`.
            if l_prev_uncond && (int_jumps < 1 || int_jumps < 2 && need_pre_b) || !l_prev_uncond && int_jumps < 3 {
                continue;
            }
            let need_ft_b = !l_prev_uncond;

            let cid = cands.len() as u32;
            cands.push((h as u32, l_start as u32, l_end as u32, need_pre_b, need_ft_b));
            rot_at_h[h] = cid;
            used[h] = true;
            for k in l_start..=l_end {
                used[k] = true;
                in_latch[k] = true;
            }
            used[l_end + 1] = true;
        }
        if cands.len() == 0 {
            return false;
        }

        // Map `l_start` -> candidate idx for inserting `b latch` on fallthrough.
        fill(&mut ft_at_ls, n, NONE);
        fill(&mut fix_dead, self.cr.fix.len(), false);
        fill(&mut ibr_dead, self.p_ibr.len(), false);
        for c in 0..cands.len() {
            let (_, ls, le, _, need_ft_b) = cands[c];
            if need_ft_b {
                ft_at_ls[ls as usize] = c as u32;
            }
            if fix_at[le as usize] != NONE {
                fix_dead[fix_at[le as usize] as usize] = true;
            } else if ibr_at[le as usize] != NONE {
                ibr_dead[ibr_at[le as usize] as usize] = true;
            }
        }
        // Compact tombstoned `cr.fix` and `p_ibr` entries for rotated `l_end` branches before remapping.
        let mut nf: usize = 0;
        for q in 0..self.cr.fix.len() {
            if !fix_dead[q] {
                self.cr.fix[nf] = self.cr.fix[q];
                nf += 1;
            }
        }
        self.cr.fix.truncate(nf);
        let mut nib: usize = 0;
        for q in 0..self.p_ibr.len() {
            if !ibr_dead[q] {
                self.p_ibr[nib] = self.p_ibr[q];
                nib += 1;
            }
        }
        self.p_ibr.truncate(nib);

        // Emit permuted code into `p_out`, recording newly synthesized `(new_word_pos, old_target)` branches.
        let mut new_brs = Vector::<(u32, u32)>::new();
        self.p_out.truncate(0);
        self.p_out.reserve(n + cands.len() * 2);
        for i in 0..n {
            if rot_at_h[i] != NONE {
                let (h, ls, le, need_pre_b, _) = cands[rot_at_h[i] as usize];
                if need_pre_b {
                    new_brs.push((self.p_out.len() as u32, h));
                    self.p_out.push(a::b(0));
                }
                for k in ls as usize..le as usize {
                    self.p_remap[k] = self.p_out.len() as u32;
                    self.p_out.push(self.code[k]);
                }
                let inv_pos = self.p_out.len() as u32;
                self.p_remap[le as usize] = inv_pos;
                let w0 = self.code[le as usize];
                let inv = if (w0 & 0xFF000010) == 0x54000000 {
                    w0 ^ 1u32
                } else {
                    w0 ^ 0x01000000u32
                };
                self.p_out.push(a::repatch(inv, 0));
                new_brs.push((inv_pos, le + 1));
                self.p_remap[i] = self.p_out.len() as u32;
                self.p_out.push(self.code[i]);
            } else if in_latch[i] {
                if ft_at_ls[i] != NONE {
                    new_brs.push((self.p_out.len() as u32, i as u32));
                    self.p_out.push(a::b(0));
                }
            } else {
                self.p_remap[i] = self.p_out.len() as u32;
                self.p_out.push(self.code[i]);
            }
        }
        // Patch newly synthesized branches (`b header`, `b.!cc exit`, `b latch`) using final `p_remap`.
        let new_n = self.p_out.len();
        self.p_remap[n] = new_n as u32;
        for q in 0..new_brs.len() {
            let (nw, ot) = new_brs[q];
            let nt = self.p_remap[ot as usize];
            let off = ((nt as i64 - nw as i64) * 4) as i32;
            self.p_out[nw as usize] = a::repatch(self.p_out[nw as usize], off);
        }
        self.apply_perm_remap(n);
        return true;
    }

    // Post-MIR branch cleanup: thread branch-to-branch trampolines, invert `b.cc/cbz/tbz +8; b T`
    // when `T` fits range, delete fallthrough `b next_insn`, and remove unreachable `b` after `b`/`ret`/`br`.
    fn cleanup_branches(self: &mut Self) {
        const BF_REL_TAIL: u8 = 1;
        const BF_VOL: u8 = 2;
        const BF_PROT: u8 = BF_REL_TAIL | BF_VOL;
        const BF_JT: u8 = 4;
        const BF_FIX: u8 = 8;
        const BF_IBR: u8 = 16;
        const BF_EPI: u8 = 32;
        let mut fix_at = replace(&mut self.tk_u3, Vector::<u32>::new());
        let mut epi_at = replace(&mut self.tk_u4, Vector::<u32>::new());
        let mut ibr_at = replace(&mut self.tk_u5, Vector::<u32>::new());
        let mut bflags = replace(&mut self.tk_u8_0, Vector::<u8>::new());
        let mut epi_dead = replace(&mut self.tk_b3, Vector::<bool>::new());
        let mut fix_dead = replace(&mut self.tk_b8, Vector::<bool>::new());
        let mut ibr_dead = replace(&mut self.tk_b9, Vector::<bool>::new());
        for _ in 0..2u32 {
            let n = self.code.len();
            if n < 2 {
                break;
            }
            self.rebuild_mir_meta(n);
            if self.cr.fix.len() + self.p_ibr.len() == 0 {
                break;
            }
            let ra = self.cr.fat;
            if fix_at.len() < n {
                fix_at.resize_default(n);
            }
            if epi_at.len() < n {
                epi_at.resize_default(n);
            }
            if ibr_at.len() < n {
                ibr_at.resize_default(n);
            }
            fill(&mut bflags, n, 0u8);

            {
                let bf = bflags.index_range_mut(0..n);
                let fixp = fix_at.index_range_mut(0..n);
                let epip = epi_at.index_range_mut(0..n);
                let ibrp = ibr_at.index_range_mut(0..n);
                let code = self.code[0..n];
                for q in 0..self.cr.rels.len() {
                    let at = self.cr.rels[q].at as usize;
                    if at < n {
                        bf[at] |= BF_REL_TAIL;
                    }
                }
                for q in 0..self.cr.tails.len() {
                    let at = (self.cr.tails[q] >> 32) as usize;
                    if at < n {
                        bf[at] |= BF_REL_TAIL;
                    }
                }
                for q in 0..self.vol_ranges.len() {
                    let r = self.vol_ranges[q];
                    let mut j = (r >> 32) as usize;
                    let hi = ((r & 0xFFFFFFFF) as usize).min(n);
                    while j < hi {
                        bf[j] |= BF_VOL;
                        j += 1;
                    }
                }
                for q in 0..self.cr.fix.len() {
                    let w = (self.cr.fix[q] >> 32) as usize;
                    if w < n {
                        fixp[w] = q as u32;
                        bf[w] |= BF_FIX;
                    }
                }
                for q in 0..self.cr.epi.len() {
                    let w = self.cr.epi[q] as usize;
                    if w < n {
                        epip[w] = q as u32;
                        bf[w] |= BF_EPI;
                    }
                }
                for q in 0..self.p_ibr.len() {
                    let w = self.p_ibr[q].0 as usize;
                    if w < n {
                        ibrp[w] = q as u32;
                        bf[w] |= BF_IBR;
                    }
                }
                // Protect jump-table dispatch `b` vectors targeted by internal `adr`.
                for q in 0..self.p_iadr.len() {
                    let (ai, tgt, _) = self.p_iadr[q];
                    if tgt >= 0 && tgt < n as i64 {
                        let mut k = tgt as usize;
                        while k < n && (code[k] & 0xFC000000) == 0x14000000 && (bf[k] & BF_REL_TAIL) == 0 {
                            bf[k] |= BF_JT;
                            k += 1;
                        }
                    }
                    if ai as usize < n {
                        bf[ai as usize] |= BF_JT;
                    }
                }
            }

            fill(&mut fix_dead, self.cr.fix.len(), false);
            fill(&mut ibr_dead, self.p_ibr.len(), false);
            fill(&mut epi_dead, self.cr.epi.len(), false);
            let allow_cond_epi = !self.cr.shrink && !self.pm && ra == NONE;
            let mut pass_changed = false;
            let mut any_dead = false;

            // 1. Branch-to-branch threading (`b/b.cc/cbz/tbz -> b T2`).
            for i in 0..n {
                let bfi = bflags[i];
                if (bfi & (BF_FIX | BF_IBR)) == 0 || (bfi & (BF_PROT | BF_EPI)) != 0 {
                    continue;
                }
                let w = self.code[i];
                let uncond = (w & 0xFC000000) == 0x14000000;
                let cond = (w & 0xFF000010) == 0x54000000 || (w & 0x7E000000) == 0x34000000 || (w & 0x7E000000) == 0x36000000;
                if !uncond && !cond {
                    continue;
                }
                let mut mid: u32 = NONE;
                if (bfi & BF_FIX) != 0 {
                    mid = self.mir_buf.fix_tgt[i];
                } else {
                    let t = self.p_ibr[ibr_at[i] as usize].1;
                    if t >= 0 && t <= n as i64 {
                        mid = t as u32;
                    }
                }
                if mid == NONE || mid as usize >= n {
                    continue;
                }
                let mut best_tgt: u32 = NONE;
                let mut best_fix_k: u32 = NONE;
                let mut best_to_epi = false;
                let mut cur = mid;
                for _ in 0..8u32 {
                    if cur as usize >= n {
                        break;
                    }
                    let cbf = bflags[cur as usize];
                    let cw = self.code[cur as usize];
                    if (cw & 0xFC000000) != 0x14000000 || (cbf & BF_PROT) != 0 {
                        break;
                    }
                    if ra != NONE && i as u32 < ra != cur < ra {
                        break;
                    }
                    if (cbf & BF_EPI) != 0 {
                        if (uncond || allow_cond_epi) && (ra == NONE || cur < ra == n as u32 < ra) {
                            best_tgt = n as u32;
                            best_fix_k = NONE;
                            best_to_epi = true;
                        }
                        break;
                    }
                    let mut nxt: u32 = NONE;
                    let mut nxt_k: u32 = NONE;
                    if (cbf & BF_FIX) != 0 && !fix_dead[fix_at[cur as usize] as usize] {
                        nxt = self.mir_buf.fix_tgt[cur as usize];
                        nxt_k = (self.cr.fix[fix_at[cur as usize] as usize] & 0xFFFFFFFF) as u32;
                    } else if (cbf & BF_IBR) != 0 && !ibr_dead[ibr_at[cur as usize] as usize] {
                        let t = self.p_ibr[ibr_at[cur as usize] as usize].1;
                        if t >= 0 && t <= n as i64 {
                            nxt = t as u32;
                        }
                    }
                    if nxt == NONE || nxt == cur || nxt == i as u32 {
                        break;
                    }
                    if ra != NONE && cur < ra != nxt < ra {
                        break;
                    }
                    best_tgt = nxt;
                    best_fix_k = nxt_k;
                    best_to_epi = false;
                    cur = nxt;
                }
                if best_tgt == NONE {
                    // Direct `b T` where `T` is a bare `ret`: replace `b T` with `ret` (zero size cost).
                    if uncond && (bfi & BF_JT) == 0 && self.code[mid as usize] == a::RET && (bflags[mid as usize] & BF_PROT) == 0 && (ra == NONE || i as u32 < ra == mid < ra) {
                        if (bfi & BF_FIX) != 0 {
                            fix_dead[fix_at[i] as usize] = true;
                            bflags[i] &= ~BF_FIX;
                        } else if (bfi & BF_IBR) != 0 {
                            ibr_dead[ibr_at[i] as usize] = true;
                            bflags[i] &= ~BF_IBR;
                        }
                        self.code[i] = a::RET;
                        pass_changed = true;
                    }
                    continue;
                }
                let dist_w = best_tgt as i64 - i as i64;
                let is_tbz = (w & 0x7E000000) == 0x36000000;
                let chk_w = if best_to_epi && !uncond {
                    dist_w + 64
                } else {
                    dist_w
                };
                if !a::reaches(w, chk_w * 4) || is_tbz && (dist_w > 7000 || dist_w < -7000) {
                    continue;
                }
                if best_to_epi {
                    if (bfi & BF_FIX) != 0 {
                        fix_dead[fix_at[i] as usize] = true;
                        bflags[i] &= ~BF_FIX;
                    } else if (bfi & BF_IBR) != 0 {
                        ibr_dead[ibr_at[i] as usize] = true;
                        bflags[i] &= ~BF_IBR;
                    }
                    epi_at[i] = self.cr.epi.len() as u32;
                    bflags[i] |= BF_EPI;
                    self.cr.epi.push(i as u32);
                    epi_dead.push(false);
                    self.code[i] = a::repatch(w, 0);
                    pass_changed = true;
                } else if best_fix_k != NONE && (bfi & BF_FIX) != 0 {
                    let fq = fix_at[i] as usize;
                    self.cr.fix[fq] = i as u64 << 32 | best_fix_k as u64;
                    self.mir_buf.fix_tgt[i] = best_tgt;
                    pass_changed = true;
                } else if (bfi & BF_IBR) != 0 && best_tgt < n as u32 {
                    let iq = ibr_at[i] as usize;
                    self.p_ibr[iq] = (i as u32, best_tgt as i64);
                    self.code[i] = a::repatch(w, (dist_w * 4) as i32);
                    pass_changed = true;
                } else if (bfi & BF_FIX) != 0 && best_fix_k == NONE && best_tgt < n as u32 && ra == NONE {
                    fix_dead[fix_at[i] as usize] = true;
                    bflags[i] = bflags[i] & ~BF_FIX | BF_IBR;
                    ibr_at[i] = self.p_ibr.len() as u32;
                    self.p_ibr.push((i as u32, best_tgt as i64));
                    ibr_dead.push(false);
                    self.code[i] = a::repatch(w, (dist_w * 4) as i32);
                    pass_changed = true;
                }
            }

            // 2. Invert `b.cc/cbz/cbnz/tbz/tbnz +8; b T` -> `b.!cc T` when `i + 1` is not a target and `T` fits range.
            for i in 0..n - 1 {
                let bf0 = bflags[i];
                if (bf0 & (BF_FIX | BF_IBR)) == 0 || (bf0 & (BF_PROT | BF_JT | BF_EPI)) != 0 {
                    continue;
                }
                let bf1 = bflags[i + 1];
                if (bf1 & (BF_FIX | BF_IBR | BF_EPI)) == 0 || (bf1 & (BF_PROT | BF_JT)) != 0 {
                    continue;
                }
                if (self.p_flags[i] & 16) != 0 || (self.p_flags[i + 1] & (16 | PF_TARGET)) != 0 || (bf1 & BF_EPI) != 0 && !allow_cond_epi {
                    continue;
                }
                let w0 = self.code[i];
                let w1 = self.code[i + 1];
                let is_cond = (w0 & 0xFF000010) == 0x54000000 || (w0 & 0x7E000000) == 0x34000000 || (w0 & 0x7E000000) == 0x36000000;
                if !is_cond || (w1 & 0xFC000000) != 0x14000000 {
                    continue;
                }
                let mut t0: u32 = NONE;
                if (bf0 & BF_FIX) != 0 && !fix_dead[fix_at[i] as usize] {
                    t0 = self.mir_buf.fix_tgt[i];
                } else if (bf0 & BF_IBR) != 0 && !ibr_dead[ibr_at[i] as usize] {
                    let t = self.p_ibr[ibr_at[i] as usize].1;
                    if t >= 0 && t <= n as i64 {
                        t0 = t as u32;
                    }
                }
                if t0 != (i + 2) as u32 || ra != NONE && i as u32 < ra != t0 < ra {
                    continue;
                }
                let is_epi1 = (bf1 & BF_EPI) != 0 && !epi_dead[epi_at[i + 1] as usize];
                let mut t1: u32 = NONE;
                let mut k1: u32 = NONE;
                if is_epi1 {
                    t1 = n as u32;
                } else if (bf1 & BF_FIX) != 0 && !fix_dead[fix_at[i + 1] as usize] {
                    t1 = self.mir_buf.fix_tgt[i + 1];
                    k1 = (self.cr.fix[fix_at[i + 1] as usize] & 0xFFFFFFFF) as u32;
                } else if (bf1 & BF_IBR) != 0 && !ibr_dead[ibr_at[i + 1] as usize] {
                    let t = self.p_ibr[ibr_at[i + 1] as usize].1;
                    if t >= 0 && t <= n as i64 {
                        t1 = t as u32;
                    }
                }
                if t1 == NONE || t1 as usize > n || ra != NONE && (i as u32 < ra != t0 < ra || i as u32 < ra != t1 < ra) {
                    continue;
                }
                let inv = if (w0 & 0xFF000010) == 0x54000000 {
                    w0 ^ 1u32
                } else {
                    w0 ^ 0x01000000u32
                };
                let dist_w = t1 as i64 - i as i64;
                let is_tbz = (inv & 0x7E000000) == 0x36000000;
                let chk_w = if is_epi1 {
                    dist_w + 64
                } else {
                    dist_w
                };
                if !a::reaches(inv, chk_w * 4) || is_tbz && (dist_w > 7000 || dist_w < -7000) {
                    continue;
                }
                // Drop `i`'s old branch record and transfer `i + 1`'s target to `i`.
                if (bf0 & BF_FIX) != 0 {
                    fix_dead[fix_at[i] as usize] = true;
                    bflags[i] &= ~BF_FIX;
                } else if (bf0 & BF_IBR) != 0 {
                    ibr_dead[ibr_at[i] as usize] = true;
                    bflags[i] &= ~BF_IBR;
                }
                if is_epi1 {
                    let eq = epi_at[i + 1] as usize;
                    self.cr.epi[eq] = i as u32;
                    epi_at[i] = eq as u32;
                    bflags[i] |= BF_EPI;
                    bflags[i + 1] &= ~BF_EPI;
                    self.code[i] = a::repatch(inv, 0);
                } else if k1 != NONE {
                    let fq = fix_at[i + 1] as usize;
                    self.cr.fix[fq] = i as u64 << 32 | k1 as u64;
                    fix_at[i] = fq as u32;
                    bflags[i] |= BF_FIX;
                    bflags[i + 1] &= ~BF_FIX;
                    self.mir_buf.fix_tgt[i] = t1;
                    self.code[i] = a::repatch(inv, 0);
                } else {
                    let iq = ibr_at[i + 1] as usize;
                    self.p_ibr[iq] = (i as u32, t1 as i64);
                    ibr_at[i] = iq as u32;
                    bflags[i] |= BF_IBR;
                    bflags[i + 1] &= ~BF_IBR;
                    self.code[i] = a::repatch(inv, (dist_w * 4) as i32);
                }
                self.p_flags[i + 1] |= 16;
                pass_changed = true;
                any_dead = true;
            }

            // 3. Delete `b` to next live instruction and unreachable `b` immediately after `b`/`ret`/`br`/`brk`.
            let mut prev_uncond = false;
            {
                let code = self.code[0..n];
                let pflags = self.p_flags.index_range_mut(0..n);
                let bf = bflags.index_range_mut(0..n);
                let fixp = fix_at[0..n];
                let epip = epi_at[0..n];
                let ibrp = ibr_at[0..n];
                for i in 0..n {
                    let pfi = pflags[i];
                    if (pfi & 16) != 0 {
                        continue;
                    }
                    let w = code[i];
                    let uncond_b = (w & 0xFC000000) == 0x14000000;
                    let bfi = bf[i];
                    if uncond_b && (bfi & (BF_PROT | BF_JT)) == 0 {
                        if prev_uncond && (pfi & PF_TARGET) == 0 {
                            if (bfi & BF_EPI) != 0 {
                                epi_dead[epip[i] as usize] = true;
                                bf[i] &= ~BF_EPI;
                            } else if (bfi & BF_FIX) != 0 {
                                fix_dead[fixp[i] as usize] = true;
                                bf[i] &= ~BF_FIX;
                            } else if (bfi & BF_IBR) != 0 {
                                ibr_dead[ibrp[i] as usize] = true;
                                bf[i] &= ~BF_IBR;
                            }
                            pflags[i] = pfi | 16;
                            pass_changed = true;
                            any_dead = true;
                            continue;
                        }
                        if (bfi & BF_EPI) != 0 {
                            prev_uncond = true;
                            continue;
                        }
                        let mut nxt_live = i + 1;
                        while nxt_live < n && (pflags[nxt_live] & 16) != 0 {
                            nxt_live += 1;
                        }
                        let mut tgt: u32 = NONE;
                        if (bfi & BF_FIX) != 0 && !fix_dead[fixp[i] as usize] {
                            tgt = self.mir_buf.fix_tgt[i];
                        } else if (bfi & BF_IBR) != 0 && !ibr_dead[ibrp[i] as usize] {
                            let t = self.p_ibr[ibrp[i] as usize].1;
                            if t >= 0 && t <= n as i64 {
                                tgt = t as u32;
                            }
                        }
                        if nxt_live < n && tgt == nxt_live as u32 && (ra == NONE || i as u32 < ra == tgt < ra) {
                            if (bfi & BF_FIX) != 0 {
                                fix_dead[fixp[i] as usize] = true;
                                bf[i] &= ~BF_FIX;
                            } else if (bfi & BF_IBR) != 0 {
                                ibr_dead[ibrp[i] as usize] = true;
                                bf[i] &= ~BF_IBR;
                            }
                            pflags[i] = pfi | 16;
                            pass_changed = true;
                            any_dead = true;
                            continue;
                        }
                    }
                    prev_uncond = uncond_b || w == a::RET || (w & 0xFFFFFC1F) == 0xD61F0000 || (w & 0xFFE0001F) == 0xD4200000;
                }
            }

            if !pass_changed {
                break;
            }
            // Compact tombstoned `cr.fix` and `p_ibr` entries.
            let mut nf: usize = 0;
            for q in 0..self.cr.fix.len() {
                if !fix_dead[q] {
                    self.cr.fix[nf] = self.cr.fix[q];
                    nf += 1;
                }
            }
            self.cr.fix.truncate(nf);
            let mut ni_br: usize = 0;
            for q in 0..self.p_ibr.len() {
                if !ibr_dead[q] {
                    self.p_ibr[ni_br] = self.p_ibr[q];
                    ni_br += 1;
                }
            }
            self.p_ibr.truncate(ni_br);
            let mut ne: usize = 0;
            for q in 0..self.cr.epi.len() {
                if !epi_dead[q] {
                    self.cr.epi[ne] = self.cr.epi[q];
                    ne += 1;
                }
            }
            self.cr.epi.truncate(ne);

            if any_dead {
                self.p_out.truncate(0);
                self.p_out.reserve(n);
                for i in 0..n {
                    self.p_remap[i] = self.p_out.len() as u32;
                    if (self.p_flags[i] & 16) == 0 {
                        self.p_out.push(self.code[i]);
                    }
                }
                self.apply_code_remap(n);
            }
        }
        self.tk_u3 = fix_at;
        self.tk_u4 = epi_at;
        self.tk_u5 = ibr_at;
        self.tk_u8_0 = bflags;
        self.tk_b3 = epi_dead;
        self.tk_b8 = fix_dead;
        self.tk_b9 = ibr_dead;
    }

    // Helper for `merge_tails`: count matching position-independent instructions walking backward from `i` and `bend`.
    const fn tail_match_len(self: &Self, i: usize, bend: usize, kind: &Vector<u8>, rel_at: &Vector<u32>) usize {
        let multi_rel = NONE - 1;
        let z0 = kind[i] >> 4 & 3;
        let mut len: usize = 0;
        let mut ia = i;
        let mut ib = bend;
        while ia > 0 && ib > 0 && len < 64 {
            ia -= 1;
            ib -= 1;
            if ia == ib || i < bend && ib <= i || bend < i && ia <= bend {
                break;
            }
            if (kind[ia] & 4) != 0 || (self.p_flags[ia] & 16) != 0 || (self.p_flags[ib] & 16) != 0 {
                break;
            }
            if len != 0 && (self.p_flags[ia + 1] & PF_TARGET) != 0 {
                break;
            }
            if (kind[ia] >> 4 & 3) != z0 || (kind[ib] >> 4 & 3) != z0 {
                break;
            }
            if (kind[ia] & 9) != 0 || (kind[ib] & 9) != 0 {
                break;
            }
            let wa = self.code[ia];
            if wa != self.code[ib] {
                break;
            }
            if (wa & 0xFC000000) == 0x14000000 || (wa & 0xFF000010) == 0x54000000 || (wa & 0x7E000000) == 0x34000000 || (wa & 0x7E000000) == 0x36000000 || (wa & 0x9F000000) == 0x10000000 || wa == a::RET || (wa & 0xFFFFFC1F) == 0xD61F0000 || (wa & 0xFFE0001F) == 0xD4200000 {
                break;
            }
            let rqa = rel_at[ia];
            let rqb = rel_at[ib];
            if rqa == multi_rel || rqb == multi_rel || rqa == NONE != (rqb == NONE) {
                break;
            }
            if rqa == NONE {
                if (wa & 0xFC000000) == 0x94000000 || (wa & 0x9F000000) == 0x90000000 {
                    break;
                }
            } else {
                let ra_r = self.cr.rels[rqa as usize];
                let rb_r = self.cr.rels[rqb as usize];
                let ok_k = ra_r.kind == a::R_BRANCH26 || ra_r.kind == a::R_PAGE21 || ra_r.kind == a::R_PAGEOFF12 || ra_r.kind == a::R_GOT_PAGE21 || ra_r.kind == a::R_GOT_PAGEOFF12;
                if !ok_k || ra_r.kind != rb_r.kind || ra_r.sym != rb_r.sym || ra_r.addend != rb_r.addend {
                    break;
                }
            }
            len += 1;
        }
        return len;
    }

    // Post-RA within-function tail merging (LLVM BranchFolding): deduplicate identical instruction suffixes
    // ending in the same unconditional terminator (`b T`, `b epilogue`, `b tail_sym`, or noreturn `bl`)
    // within the same shrink-wrap / outline zone. Prefers a fallthrough predecessor of `T` as canonical `B`
    // (zero extra branches for `L >= 1`); uses `L >= 2` for non-fallthrough `b` targets (`L >= 1` for cold
    // noreturn calls). Runs before a final `cleanup_branches` pass that threads incoming branches directly.
    fn merge_tails(self: &mut Self) bool {
        let p_rl = self.cr.p();
        let n = self.code.len();
        if !p_rl.tail || p_rl.debug || n < 6 || self.vol_ranges.len() != 0 || self.far {
            return false;
        }
        self.rebuild_mir_meta(n);
        let ra = if self.cr.shrink {
            self.cr.rare_at(n as u32)
        } else {
            NONE
        };
        let out_lo = if self.outlined_lo != NONE && self.outlined_lo as usize < n {
            self.outlined_lo as usize
        } else {
            n
        };
        // `kind` bits: 0=`is_jt`, 1=`is_noret`, 2=`locked`, 3=`has_br_rec`, 4..5=`zone`, 6..7=`rec_type` (0=fix,1=ibr,2=epi,3=tail).
        let mut kind = replace(&mut self.tk_u8_0, Vector::<u8>::new());
        let mut rec = replace(&mut self.tk_u0, Vector::<u32>::new());
        let mut rel_at = replace(&mut self.tk_u1, Vector::<u32>::new());
        let mut br_tgt = replace(&mut self.tk_u2, Vector::<u32>::new());
        let mut rel_remap = replace(&mut self.tk_u3, Vector::<u32>::new());
        let mut c_info = replace(&mut self.tk_u64_0, Vector::<u64>::new());
        let mut c_tkey = replace(&mut self.tk_u64_1, Vector::<u64>::new());
        let mut buckets = replace(&mut self.tk_mt_buckets, Map::<u64, u32>::new());
        let mut rel_dead = replace(&mut self.tk_b0, Vector::<bool>::new());
        defer {
            self.tk_u8_0 = kind;
            self.tk_u0 = rec;
            self.tk_u1 = rel_at;
            self.tk_u2 = br_tgt;
            self.tk_u3 = rel_remap;
            self.tk_u64_0 = c_info;
            self.tk_u64_1 = c_tkey;
            self.tk_mt_buckets = buckets;
            self.tk_b0 = rel_dead;
        }
        kind.truncate(0);
        kind.reserve(n);
        for i in 0..n {
            let z: u8 = if ra != NONE && i < ra as usize {
                0
            } else if i < out_lo {
                1
            } else {
                2
            };
            kind.push(z << 4 | ast::pick((self.p_flags[i] & PF_NORET) != 0, 2u8, 0u8));
        }
        fill(&mut rec, n, NONE);
        fill(&mut rel_at, n, NONE);
        fill(&mut br_tgt, n, NONE);
        let multi_rel = NONE - 1;
        for q in 0..self.cr.rels.len() {
            let at = self.cr.rels[q].at as usize;
            if at < n {
                rel_at[at] = if rel_at[at] == NONE {
                    q as u32
                } else {
                    multi_rel
                };
            }
        }
        for q in 0..self.noret_rels.len() {
            let raw = self.noret_rels[q];
            if (raw & NORET_TERM) == 0 {
                continue;
            }
            let rq = (raw & ~NORET_TERM) as usize;
            if rq < self.cr.rels.len() {
                let r = self.cr.rels[rq];
                if r.at as usize < n && r.kind == a::R_BRANCH26 {
                    kind[r.at as usize] |= 2;
                }
            }
        }
        for q in 0..self.cr.fix.len() {
            let w = (self.cr.fix[q] >> 32) as usize;
            if w < n {
                rec[w] = q as u32;
                kind[w] |= 8;
                if self.mir_buf.fix_tgt[w] as usize <= n {
                    br_tgt[w] = self.mir_buf.fix_tgt[w];
                }
            }
        }
        for q in 0..self.p_ibr.len() {
            let (ow, ot) = self.p_ibr[q];
            let w = ow as usize;
            if w < n {
                rec[w] = q as u32;
                kind[w] = kind[w] & 0x3F | 0x48;
                if ot >= 0 && ot <= n as i64 {
                    br_tgt[w] = ot as u32;
                }
            }
        }
        for q in 0..self.cr.epi.len() {
            let w = self.cr.epi[q] as usize;
            if w < n {
                rec[w] = q as u32;
                kind[w] = kind[w] & 0x3F | 0x88;
            }
        }
        for q in 0..self.cr.tails.len() {
            let w = (self.cr.tails[q] >> 32) as usize;
            if w < n {
                rec[w] = q as u32;
                kind[w] = kind[w] & 0x3F | 0xC8;
            }
        }
        for q in 0..self.p_iadr.len() {
            let (ai, tgt, _) = self.p_iadr[q];
            if tgt >= 0 && tgt < n as i64 {
                let mut k = tgt as usize;
                while k < n && (self.code[k] & 0xFC000000) == 0x14000000 && rel_at[k] == NONE && (kind[k] & 0xC8) != 0xC8 {
                    kind[k] |= 1;
                    k += 1;
                }
            }
            if ai as usize < n {
                kind[ai as usize] |= 1;
            }
        }

        // Candidate list: `c_info` packs `(end << 32) | (is_fall << 31) | next_idx (30b; 0x3FFFFFFF = end)`.
        c_info.truncate(0);
        c_tkey.truncate(0);
        buckets.clear();
        // Insert fallthrough predecessors of branch targets and epilogue first.
        for t in 1..n + 1 {
            if t < n && (self.p_flags[t] & PF_TARGET) == 0 {
                continue;
            }
            let prev = t - 1;
            if t < n && (kind[prev] >> 4 & 3) != (kind[t] >> 4 & 3) {
                continue;
            }
            let pw = self.code[prev];
            if (kind[prev] & 11) != 0 || (pw & 0xFC000000) == 0x14000000 || pw == a::RET || (pw & 0xFFFFFC1F) == 0xD61F0000 || (pw & 0xFFE0001F) == 0xD4200000 {
                continue;
            }
            let z = (kind[prev] >> 4 & 3) as u64;
            let tkey = if t == n {
                2u64 << 60 | z << 56
            } else {
                1u64 << 60 | z << 56 | t as u64
            };
            let rsym = if rel_at[prev] != NONE && rel_at[prev] != multi_rel {
                self.cr.rels[rel_at[prev] as usize].sym as u64
            } else {
                0u64
            };
            let bkey = pcfg::tail_bkey(tkey, pw, rsym);
            pcfg::tail_push(&mut c_info, &mut c_tkey, &mut buckets, bkey, tkey, t as u32, true);
        }

        rel_dead.truncate(0);
        let mut any_rel_dead = false;
        let mut changed = false;

        for i in 1..n {
            if (kind[i] & 1) != 0 || (self.p_flags[i] & 16) != 0 {
                continue;
            }
            let w = self.code[i];
            let z = (kind[i] >> 4 & 3) as u64;
            let rtype = kind[i] >> 6;
            let mut tkey: u64 = 0;
            let mut is_cold = false;
            if (w & 0xFC000000) == 0x14000000 && (kind[i] & 8) != 0 {
                if rtype == 2 {
                    tkey = 2u64 << 60 | z << 56;
                } else if rtype == 3 {
                    let os = (self.cr.tails[rec[i] as usize] & 0xFFFFFFFF) as u32;
                    tkey = 3u64 << 60 | z << 56 | os as u64;
                } else if rel_at[i] == NONE {
                    let t = br_tgt[i];
                    if t != NONE && t as usize < n {
                        tkey = 1u64 << 60 | z << 56 | t as u64;
                    }
                }
            } else if (kind[i] & 2) != 0 && (w & 0xFC000000) == 0x94000000 && rel_at[i] != NONE && rel_at[i] != multi_rel {
                let r = self.cr.rels[rel_at[i] as usize];
                if r.kind == a::R_BRANCH26 && r.addend == 0 {
                    tkey = 4u64 << 60 | z << 56 | r.sym as u64;
                    is_cold = true;
                }
            }
            if tkey == 0 || (kind[i - 1] >> 4 & 3) != z as u8 {
                continue;
            }
            let pw = self.code[i - 1];
            let rsym = if rel_at[i - 1] != NONE && rel_at[i - 1] != multi_rel {
                self.cr.rels[rel_at[i - 1] as usize].sym as u64
            } else {
                0u64
            };
            let bkey = tkey.wrapping_mul(0x9E3779B97F4A7C15u64) ^ (pw as u64).wrapping_mul(0xBF58476D1CE4E5B9u64) ^ rsym.wrapping_mul(
                0x94D049BB133111EBu64,
            );

            let mut best_b: u32 = NONE;
            let mut best_len: usize = 0;
            let mut best_fall = false;
            if (kind[i] & 4) == 0 && (self.p_flags[i] & PF_TARGET) == 0 {
                let mut cur = switch buckets.get(&bkey) {
                    Some(x) => *x,
                    None => 0x3FFFFFFFu32,
                };
                let mut steps: u32 = 0;
                while cur != 0x3FFFFFFFu32 && steps < 24 {
                    steps += 1;
                    let ci = cur as usize;
                    let info = c_info[ci];
                    cur = (info & 0x3FFFFFFFu64) as u32;
                    if c_tkey[ci] != tkey {
                        continue;
                    }
                    let bend = (info >> 32) as usize;
                    let bfall = (info >> 31 & 1) != 0;
                    if !bfall && (self.p_flags[bend] & 16) != 0 {
                        continue;
                    }
                    let len = self.tail_match_len(i, bend, &kind, &rel_at);
                    let min_len: usize = ast::pick(bfall || is_cold, 1usize, 2usize);
                    if len >= min_len && (len > best_len || len == best_len && bfall && !best_fall) {
                        best_len = len;
                        best_b = bend as u32;
                        best_fall = bfall;
                    }
                }
            }

            if best_b != NONE {
                let a_start = i - best_len;
                let b_start = best_b as usize - best_len;
                let b_hi = ast::pick(best_fall, best_b as usize - 1, best_b as usize);
                for k in b_start..b_hi + 1 {
                    kind[k] |= 4;
                }
                for k in a_start..i + 1 {
                    if rel_at[k] != NONE && rel_at[k] != multi_rel {
                        if rel_dead.len() == 0 {
                            fill(&mut rel_dead, self.cr.rels.len(), false);
                        }
                        rel_dead[rel_at[k] as usize] = true;
                        rel_at[k] = NONE;
                        any_rel_dead = true;
                    }
                    if k > a_start {
                        self.p_flags[k] |= 16;
                    }
                }
                if (kind[i] & 8) != 0 {
                    let rq = rec[i] as usize;
                    if rtype == 0 {
                        self.cr.fix[rq] = ~0u64;
                    } else if rtype == 1 {
                        self.p_ibr[rq] = (NONE, 0);
                    } else if rtype == 2 {
                        self.cr.epi[rq] = NONE;
                    } else {
                        self.cr.tails[rq] = ~0u64;
                    }
                }
                self.code[a_start] = a::b(((b_start as i64 - a_start as i64) * 4) as i32);
                self.p_ibr.push((a_start as u32, b_start as i64));
                kind[a_start] |= 4;
                changed = true;
                continue;
            }

            pcfg::tail_push(&mut c_info, &mut c_tkey, &mut buckets, bkey, tkey, i as u32, false);
        }

        if !changed {
            return false;
        }
        let mut nf: usize = 0;
        for q in 0..self.cr.fix.len() {
            if self.cr.fix[q] != ~0u64 {
                self.cr.fix[nf] = self.cr.fix[q];
                nf += 1;
            }
        }
        self.cr.fix.truncate(nf);
        let mut ni_br: usize = 0;
        for q in 0..self.p_ibr.len() {
            if self.p_ibr[q].0 != NONE {
                self.p_ibr[ni_br] = self.p_ibr[q];
                ni_br += 1;
            }
        }
        self.p_ibr.truncate(ni_br);
        let mut ne: usize = 0;
        for q in 0..self.cr.epi.len() {
            if self.cr.epi[q] != NONE {
                self.cr.epi[ne] = self.cr.epi[q];
                ne += 1;
            }
        }
        self.cr.epi.truncate(ne);
        let mut nt: usize = 0;
        for q in 0..self.cr.tails.len() {
            if self.cr.tails[q] != ~0u64 {
                self.cr.tails[nt] = self.cr.tails[q];
                nt += 1;
            }
        }
        self.cr.tails.truncate(nt);
        if any_rel_dead {
            fill(&mut rel_remap, self.cr.rels.len(), NONE);
            let mut nrel: usize = 0;
            for q in 0..self.cr.rels.len() {
                if !rel_dead[q] {
                    rel_remap[q] = nrel as u32;
                    self.cr.rels[nrel] = self.cr.rels[q];
                    nrel += 1;
                }
            }
            self.cr.rels.truncate(nrel);
            self.remap_rel_tables(&rel_remap);
        }

        self.p_out.truncate(0);
        self.p_out.reserve(n);
        for i in 0..n {
            self.p_remap[i] = self.p_out.len() as u32;
            if (self.p_flags[i] & 16) == 0 {
                self.p_out.push(self.code[i]);
            }
        }
        self.apply_code_remap(n);
        return true;
    }

    // Fold `adrp xR, sym@PAGE; add xR, xR, sym@PAGEOFF; ldr/str rt, [xR, #off]` into
    // `adrp xR, sym@PAGE; ldr/str rt, [xR, sym+off@PAGEOFF]` whenever `xR` is dead after the memory op
    // and symbol alignment + addend satisfy ARM64 `R_PAGEOFF12` scaling requirements.
    fn fold_pageoff(self: &mut Self) {
        let n = self.code.len();
        if n < 2 || self.cr.rels.len() == 0 {
            return;
        }
        let mut any_cand = false;
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            if r.at as usize < n && (r.kind == a::R_PAGEOFF12 || r.kind == a::R_PAGE21) {
                any_cand = true;
                break;
            }
        }
        if !any_cand {
            return;
        }
        self.rebuild_mir_meta(n);
        self.mir_buf.insts.truncate(0);
        self.mir_buf.insts.reserve(n);
        for i in 0..n {
            let pinned = (self.p_flags[i] & PF_PIN) != 0;
            self.mir_buf.insts.push(mir::decode_minst(self.code[i], i as u32, pinned));
        }
        let mut changed = false;
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            if r.kind != a::R_PAGEOFF12 || r.at as usize >= n {
                continue;
            }
            let i = r.at as usize;
            if (self.p_flags[i] & (PF_TARGET | 16)) != 0 {
                continue;
            }
            let w = self.code[i];
            if (w & 0xFFC00000) != 0x91000000 || (w >> 10 & 0xFFF) != 0 {
                continue;
            }
            let xr = w & 31;
            if xr != (w >> 5 & 31) || xr >= 31 {
                continue;
            }
            // Ensure no other relocation targets word `i`.
            let mut multi_rel = false;
            for q2 in 0..self.cr.rels.len() {
                if q2 != q && self.cr.rels[q2].at as usize == i {
                    multi_rel = true;
                    break;
                }
            }
            if multi_rel {
                continue;
            }
            let xr_bit = 1u64 << xr as u64;
            let lim = (i + 9).min(n);
            for j in i + 1..lim {
                if (self.p_flags[j] & (PF_TARGET | PF_PIN | 16)) != 0 {
                    break;
                }
                let mj = self.mir_buf.insts[j];
                if (mj.fl & (mir::MF_BRANCH | mir::MF_CALL | mir::MF_VOL)) != 0 {
                    break;
                }
                let wj = self.code[j];
                // Only unsigned-offset single load/store accepts `R_PAGEOFF12`.
                if (wj & 0x3B000000) == 0x39000000 && (mj.fl & mir::MF_WB) == 0 {
                    let (ok, m, load, rt, rn, off) = mir::decode_single_ldst(wj);
                    if ok && rn == xr && off >= 0 && (load || m >= a::M_VB || rt != xr) {
                        let sz = 1u32 << a::msize(m);
                        let o_fp = self.cr.obj();
                        let osym = o_fp.syms[r.sym as usize];
                        let aligned = if sz == 1 {
                            true
                        } else if osym.sec != ob::NOSEC {
                            osym.lead == 0 && 1u32 << osym.al >= sz
                        } else {
                            let pkg = self.cr.p();
                            let psy = pkg.find_symbol(o_fp.name_of(r.sym));
                            psy != NONE && pkg.defines(psy) && pkg.syms[psy as usize].kind == SK_DATA && 1u32 << pkg.data_align(
                                psy,
                            ) >= sz
                        };
                        let new_add = r.addend + off as i64;
                        let add_ok = new_add >= 0 && new_add % sz as i64 == 0 && (self.elf || new_add <= 0x7FFFFF);
                        let page_ok = off == 0 || q > 0 && i > 0 && {
                            let rp = self.cr.rels[q - 1];
                            rp.kind == a::R_PAGE21 && rp.at as usize == i - 1 && rp.sym == r.sym && rp.addend == r.addend && (self.code[i - 1] & 0x9F00001F) == (0x90000000 | xr)
                        };
                        let xr_dead = load && m < a::M_VB && rt == xr || mir::reg_dead_at(
                            &self.mir_buf.insts,
                            self.p_flags[0..n],
                            &self.mir_buf.fix_tgt,
                            j + 1,
                            xr,
                            self.mir_buf.dead_at_ret,
                        );
                        if aligned && add_ok && page_ok && xr_dead {
                            let nw = a::ldst_uimm(m, load, rt, xr, 0);
                            self.code[j] = nw;
                            self.cr.rels.index_mut(q).at = j as u32;
                            if off > 0 {
                                self.cr.rels.index_mut(q).addend = new_add;
                                self.cr.rels.index_mut(q - 1).addend = new_add;
                            }
                            self.p_flags[i] |= 16;
                            self.p_flags[j] |= PF_PIN;
                            self.mir_buf.insts.index_mut(i).fl |= mir::MF_DEAD;
                            self.mir_buf.insts[j] = mir::decode_minst(nw, j as u32, true);
                            changed = true;
                        }
                        break;
                    }
                }
                if ((mj.rd | mj.wr) & xr_bit) != 0 {
                    break;
                }
            }
        }
        // Also deduplicate repeated `adrp xR, (sym, addend)` in the same straight-line segment
        // when `xR` still holds the exact same page address.
        let mut p21_rel = Vector::<u32>::new();
        fill(&mut p21_rel, n, NONE);
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            if r.kind == a::R_PAGE21 && r.at as usize < n && (self.p_flags[r.at as usize] & 16) == 0 {
                let at = r.at as usize;
                if (self.code[at] & 0x9F000000) == 0x90000000 && (self.code[at] & 31) < 31 {
                    p21_rel[at] = q as u32;
                }
            }
        }
        let mut pg_mask: u32 = 0;
        let mut pg_sym: [u32; 32] = [0; 32];
        let mut pg_add: [i64; 32] = [0; 32];
        let mut dead_rels = Vector::<bool>::new();
        let mut any_dead_rel = false;
        for i in 0..n {
            if (self.p_flags[i] & 16) != 0 {
                continue;
            }
            if (self.p_flags[i] & PF_TARGET) != 0 {
                pg_mask = 0;
            }
            let mi = self.mir_buf.insts[i];
            let rq = p21_rel[i];
            if rq != NONE {
                let r = self.cr.rels[rq as usize];
                let rd = self.code[i] & 31;
                if (pg_mask & 1u32 << rd) != 0 && pg_sym[rd as usize] == r.sym && pg_add[rd as usize] == r.addend {
                    self.p_flags[i] |= 16;
                    self.mir_buf.insts.index_mut(i).fl |= mir::MF_DEAD;
                    if !any_dead_rel {
                        dead_rels.resize_default(self.cr.rels.len());
                        any_dead_rel = true;
                    }
                    dead_rels[rq as usize] = true;
                    changed = true;
                    continue;
                }
                pg_mask |= 1u32 << rd;
                pg_sym[rd as usize] = r.sym;
                pg_add[rd as usize] = r.addend;
                continue;
            }
            if (mi.fl & (mir::MF_BRANCH | mir::MF_CALL)) != 0 {
                if (mi.fl & mir::MF_CALL) != 0 {
                    // Only CSRs x19..x28 survive an arbitrary call; clear x0..x18 and x30.
                    pg_mask &= 0x1FF80000u32;
                } else if mi.op == mir::MO_BR && (mi.sub == 0 || mi.sub == 6 || mi.sub == 7) {
                    pg_mask = 0;
                }
                continue;
            }
            let gwr = (mi.wr & 0x7FFFFFFFu64) as u32;
            if gwr != 0 {
                pg_mask &= ~gwr;
            }
        }
        if any_dead_rel {
            let mut rel_remap = Vector::<u32>::new();
            fill(&mut rel_remap, self.cr.rels.len(), NONE);
            let mut wr: usize = 0;
            for q in 0..self.cr.rels.len() {
                if !dead_rels[q] {
                    rel_remap[q] = wr as u32;
                    self.cr.rels[wr] = self.cr.rels[q];
                    wr += 1;
                }
            }
            self.cr.rels.truncate(wr);
            self.remap_rel_tables(&rel_remap);
        }
        if !changed {
            return;
        }
        self.p_out.truncate(0);
        self.p_out.reserve(n);
        for i in 0..n {
            self.p_remap[i] = self.p_out.len() as u32;
            if (self.p_flags[i] & 16) == 0 {
                self.p_out.push(self.code[i]);
            }
        }
        self.apply_code_remap(n);
    }

    // Release-only (`opt >= 2`, `!debug`) outlining of safepoint tick stubs
    // (`bl __sc_tk.<kind>; mov wR0, w17/w16 [; mov wR1, w16]`) into shared `__sc_out.tk.<id>` cold
    // helpers, shrinking warm `__text` by 4-8 bytes per loop tick stub.
    fn outline_tick_stubs(self: &mut Self) {
        let p_outl = self.cr.p();
        let n = self.code.len();
        if !p_outl.tail || p_outl.debug || n < 2 || self.pm || self.stub || self.cr.copy_k != 0 || (self.cr.opf & lv::OP_ASM) != 0 || self.cr.rels.len() == 0 {
            return;
        }
        let mut any_tk = false;
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            if r.kind == a::R_BRANCH26 && r.at as usize < n && self.code[r.at as usize] == a::bl(0) {
                let nm = self.cr.obj().name_of(r.sym);
                if nm == place::TK_PRE_SYM || nm == place::TK_BOTH_SYM || nm == place::TK_PRE_GP_SYM || nm == place::TK_BOTH_GP_SYM {
                    any_tk = true;
                    break;
                }
            }
        }
        if !any_tk {
            return;
        }
        self.rebuild_mir_meta(n);
        let mut changed = false;
        let mut first_tk = n;
        let mut stub_ws = Vector::<u32>::new();
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            if r.kind != a::R_BRANCH26 || r.at as usize >= n {
                continue;
            }
            let i = r.at as usize;
            if self.code[i] != a::bl(0) || i + 1 >= n {
                continue;
            }
            let nm = self.cr.obj().name_of(r.sym);
            let tk_kind: u32 = if nm == place::TK_PRE_SYM {
                0
            } else if nm == place::TK_BOTH_SYM {
                1
            } else if nm == place::TK_PRE_GP_SYM {
                2
            } else if nm == place::TK_BOTH_GP_SYM {
                3
            } else {
                continue;
            };
            let gp_only = tk_kind >= 2;
            if (self.p_flags[i + 1] & (PF_TARGET | PF_PIN | 16)) != 0 {
                continue;
            }
            let w1 = self.code[i + 1];
            if (w1 & 0xFFE0FFE0) != 0x2A0003E0 {
                continue;
            }
            let r0 = w1 & 31;
            let s0 = w1 >> 16 & 31;
            if r0 >= 29 || r0 == 16 || r0 == 17 || s0 != 16 && s0 != 17 {
                continue;
            }
            let mut cnt: usize = 1;
            let mut r1: u32 = 0xFF;
            let mut s1: u32 = 0;
            if i + 2 < n && (self.p_flags[i + 2] & (PF_TARGET | PF_PIN | 16)) == 0 {
                let w2 = self.code[i + 2];
                if (w2 & 0xFFE0FFE0) == 0x2A0003E0 {
                    let dr = w2 & 31;
                    let sr = w2 >> 16 & 31;
                    if dr < 29 && dr != 16 && dr != 17 && (sr == 16 || sr == 17) {
                        r1 = dr;
                        s1 = sr;
                        cnt = 2;
                    }
                }
            }
            let r1_bit = if cnt == 2 {
                bit(r1 as u8)
            } else {
                0u64
            };
            let clob = bit(r0 as u8) | r1_bit | bit(a::IP0 as u8) | bit(a::IP1 as u8) | bit(a::LR as u8) | ast::pick(
                gp_only,
                0xFFFFFFFFu64 << 32,
                0u64,
            );
            let key0 = tk_kind | r0 << 8 | s0 << 16 | r1 << 24;
            let hit = self.outliner.try_outline_tick(key0, s1, clob);
            if !hit.matched {
                continue;
            }
            let mut esym = hit.sym;
            if hit.need_emit {
                let mut esec = self.cr.cold_sec(self.cold_text());
                if esec == ob::NOSEC {
                    esec = ob::S_TEXT;
                }
                if esec != ob::NOSEC {
                    stub_ws.truncate(0);
                    stub_ws.push(a::ldstp(a::M_X, false, 3, a::FP, a::LR, a::SP, -16));
                    stub_ws.push(a::mov_sp(a::FP, a::SP));
                    stub_ws.push(a::bl(0));
                    stub_ws.push(a::mov_reg(false, r0, s0));
                    if cnt == 2 {
                        stub_ws.push(a::mov_reg(false, r1, s1));
                    }
                    stub_ws.push(a::ldstp(a::M_X, true, 1, a::FP, a::LR, a::SP, 16));
                    stub_ws.push(a::RET);
                    let o_e = self.cr.obj();
                    let enm = format("__sc_out.tk.{}", hit.stub_id);
                    esym = o_e.sym(&enm);
                    let sz = (stub_ws.len() * 4) as u32;
                    let at = o_e.define(esym, esec, 2, sz, ob::SF_FUNC);
                    o_e.put_words(esec, &stub_ws);
                    o_e.reloc(esec, a::R_BRANCH26, at as u32 + 8, r.sym, 0);
                    if self.elf {
                        let empty = Vector::<u32>::new();
                        frame_rules(o_e, esym, sz, &empty, &empty);
                    } else {
                        o_e.frames.push(
                            ob::OFrame { sym: esym, size: sz, cfi_at: 0, cfi_len: 0, compact: 0x04000000, off: 0 },
                        );
                    }
                    self.outliner.bind_sym(hit.stub_id, esym);
                }
            }
            if esym != NONE && esym != mir::OUT_NONE {
                self.cr.rels.index_mut(q).sym = esym;
                self.p_flags[i + 1] |= 16;
                if cnt == 2 {
                    self.p_flags[i + 2] |= 16;
                }
                if i < first_tk {
                    first_tk = i;
                }
                changed = true;
            }
        }
        if !changed {
            return;
        }
        self.p_out.truncate(0);
        self.p_out.reserve(n);
        for i in 0..n {
            self.p_remap[i] = self.p_out.len() as u32;
            if (self.p_flags[i] & 16) == 0 {
                self.p_out.push(self.code[i]);
            }
        }
        let remapped_first = self.p_remap[first_tk];
        if self.outlined_lo == NONE || remapped_first < self.outlined_lo {
            self.outlined_lo = remapped_first;
        }
        self.apply_code_remap(n);
    }

    // Release-only (`opt >= 2`, `!debug`) cross-function outlining of repeated 4..16 word cold
    // straight-line sequences in framed functions into shared `__sc_out.seq.<id>` helpers (`bl` + `ret`).
    fn outline_cold_seqs(self: &mut Self) {
        let p_outl = self.cr.p();
        let n = self.code.len();
        if !p_outl.tail || p_outl.debug || n < 4 || self.cr.shrink || self.pm || self.stub || self.cr.copy_k != 0 || (self.cr.opf & (lv::OP_ASM | lv::OP_RETADDR)) != 0 {
            return;
        }
        let local = self.cr.spill_base + self.cr.spill_top + 15 & ~15u32;
        let is_framed = !self.frameless || local > 32768 || self.cr.canary >= 0 || self.calls_before(n as u32);
        if !is_framed {
            return;
        }
        // Rebuild exact `p_flags`, `p_ibr`, `p_iadr` after `mir::optimize` compaction.
        self.rebuild_mir_meta(n);
        // Mark cold words with bit 3 (0x8): non-loop blocks in a `cold_fn`, or rare blocks in normal functions.
        let nq = self.cr.lv.order.len();
        for p in 0..nq {
            let blk = self.cr.lv.order[p] as usize;
            let in_loop = blk < self.cr.lv.inner.len() && self.cr.lv.inner[blk] != NONE;
            if self.cold_fn {
                if in_loop {
                    continue;
                }
            } else if blk >= self.cr.lv.rare.len() || !self.cr.lv.rare[blk] {
                continue;
            }
            let lo = self.cr.blk_at[blk] as usize;
            if lo == NONE as usize || lo >= n {
                continue;
            }
            let mut hi = n;
            for p2 in p + 1..nq {
                let at2 = self.cr.blk_at[self.cr.lv.order[p2] as usize] as usize;
                if at2 != NONE as usize && at2 >= lo && at2 <= n {
                    hi = at2;
                    break;
                }
            }
            for k in lo..hi {
                self.p_flags[k] |= 8;
            }
        }

        self.p_out.truncate(0);
        self.p_out.reserve(n);
        let mut new_rels = Vector::<(u32, u32)>::new();
        let mut stub_ws = Vector::<u32>::new();
        let mut changed = false;
        let mut i: usize = 0;
        while i < n {
            if (self.p_flags[i] & (PF_PIN | 8)) != 8 {
                self.p_remap[i] = self.p_out.len() as u32;
                self.p_out.push(self.code[i]);
                i += 1;
                continue;
            }
            let lo = i;
            i += 1;
            while i < n && (self.p_flags[i] & (PF_PIN | PF_TARGET)) == 0 && (self.p_flags[i] & 8) != 0 {
                i += 1;
            }
            let hi = i;
            let seg_len = hi - lo;
            let mut outlined = false;
            if seg_len >= 4 && seg_len <= 16 {
                let hit = self.outliner.try_outline_cold_seq(self.code[lo..hi], false, true);
                if hit.matched {
                    let mut esym = hit.sym;
                    if hit.need_emit {
                        let mut esec = self.cr.cold_sec(self.cold_text());
                        if esec == ob::NOSEC {
                            esec = ob::S_TEXT;
                        }
                        if esec != ob::NOSEC {
                            stub_ws.truncate(0);
                            for q in lo..hi {
                                stub_ws.push(self.code[q]);
                            }
                            stub_ws.push(a::RET);
                            let o_e = self.cr.obj();
                            let enm = format("__sc_out.seq.{}", hit.stub_id);
                            esym = o_e.sym(&enm);
                            let sz = (stub_ws.len() * 4) as u32;
                            let _ = o_e.define(esym, esec, 2, sz, ob::SF_FUNC);
                            o_e.put_words(esec, &stub_ws);
                            if self.elf {
                                let empty = Vector::<u32>::new();
                                leaf_rules(o_e, esym, sz, &empty, &empty, 0, 0);
                            } else {
                                o_e.frames.push(
                                    ob::OFrame {
                                        sym: esym,
                                        size: sz,
                                        cfi_at: 0,
                                        cfi_len: 0,
                                        compact: 0x02000000,
                                        off: 0,
                                    },
                                );
                            }
                            self.outliner.bind_sym(hit.stub_id, esym);
                        }
                    }
                    if esym != NONE && esym != mir::OUT_NONE {
                        let at = self.p_out.len() as u32;
                        for s in lo..hi {
                            self.p_remap[s] = at;
                        }
                        self.p_out.push(a::bl(0));
                        new_rels.push((at, esym));
                        if self.outlined_lo == NONE || at < self.outlined_lo {
                            self.outlined_lo = at;
                        }
                        changed = true;
                        outlined = true;
                    }
                }
            }
            if !outlined {
                for q in lo..hi {
                    self.p_remap[q] = self.p_out.len() as u32;
                    self.p_out.push(self.code[q]);
                }
            }
        }
        if !changed {
            return;
        }
        self.apply_code_remap(n);
        for q in 0..new_rels.len() {
            let (at, esym) = new_rels[q];
            self.cr.rels.push(CRel { at: at, kind: a::R_BRANCH26, sym: esym, addend: 0 });
        }
    }

    // Choose the best compact-unwind-exact per-CSR shrink-wrap split point `ra` in `[1..body_n)` for a
    // framed release function with an early return in warm code and a cold suffix using extra CSR pairs.
    fn choose_per_csr_split(self: &mut Self, body_n: u32, thru: &Map<u32, u32>) (bool, u32, mir::PerCsrPlan) {
        let empty = mir::analyze_per_csr_shrink(self.code[0..0], 0, 0);
        let n = body_n as usize;
        if n < 4 || self.cr.epi.len() == 0 || self.outlined_lo != NONE {
            return (false, 0, empty);
        }
        fill(&mut self.p_flags, n, 0u8);
        for q in 0..self.cr.fix.len() {
            let w = (self.cr.fix[q] >> 32) as usize;
            if w < n {
                self.p_flags[w] |= PF_FIXUP;
            }
        }
        for q in 0..self.cr.epi.len() {
            let w = self.cr.epi[q] as usize;
            if w < n {
                if (self.code[w] & 0xFC000000) != 0x14000000 {
                    return (false, 0, empty);
                }
                self.p_flags[w] |= PF_FIXUP;
            }
        }
        self.p_ibr.truncate(0);
        for i in 0..n {
            let w = self.code[i];
            // Bail on jump-table `adr` or indirect `br` which can target arbitrary blocks.
            if (w & 0x9F000000) == 0x10000000 || (w & 0xFFFFFC1F) == 0xD61F0000 {
                return (false, 0, empty);
            }
            if (self.p_flags[i] & PF_FIXUP) != 0 {
                continue;
            }
            if (w & 0xFC000000) == 0x14000000 {
                let tgt = i as i64 + sext_bits(w & 0x3FFFFFF, 26) as i64;
                self.p_ibr.push((i as u32, tgt));
            } else if (w & 0xFF000010) == 0x54000000 || (w & 0x7E000000) == 0x34000000 {
                let tgt = i as i64 + sext_bits(w >> 5 & 0x7FFFF, 19) as i64;
                self.p_ibr.push((i as u32, tgt));
            } else if (w & 0x7E000000) == 0x36000000 {
                let tgt = i as i64 + sext_bits(w >> 5 & 0x3FFF, 14) as i64;
                self.p_ibr.push((i as u32, tgt));
            }
        }

        let mut best_ok = false;
        let mut best_ra: u32 = 0;
        let mut best_plan = empty;
        let mut best_cold: u32 = 0;
        let nq = self.cr.lv.order.len();
        for p in 1..nq {
            let cand_ra = self.cr.blk_at[self.cr.lv.order[p] as usize];
            if cand_ra == NONE || cand_ra == 0 || cand_ra >= body_n || self.outlined_lo != NONE && cand_ra > self.outlined_lo {
                continue;
            }
            // Prevent warm->cold fallthrough: `code[cand_ra - 1]` must be an unconditional terminator.
            let prev = self.code[cand_ra as usize - 1];
            let uncond = (prev & 0xFC000000) == 0x14000000 || prev == a::RET || (prev & 0xFFE0001F) == 0xD4200000;
            if !uncond {
                continue;
            }
            // No already-patched internal branch may cross `cand_ra`.
            let mut ibr_cross = false;
            for q in 0..self.p_ibr.len() {
                let (bi, bt) = self.p_ibr[q];
                if bi < cand_ra != bt < cand_ra as i64 {
                    ibr_cross = true;
                    break;
                }
            }
            if ibr_cross {
                continue;
            }
            // Require at least one warm early return, 1..=2 warm->cold entry targets, and 0 cold->warm edges
            // (so cold saves execute at most once and never inside a loop).
            let mut warm_rets: u32 = 0;
            for q in 0..self.cr.epi.len() {
                if self.cr.epi[q] < cand_ra {
                    warm_rets += 1;
                }
            }
            let mut ent0 = NONE;
            let mut ent1 = NONE;
            let mut ent_cnt: u32 = 0;
            let mut bad_edge = false;
            for q in 0..self.cr.fix.len() {
                let w = (self.cr.fix[q] >> 32) as u32;
                let mut to = self.cr.blk_at[(self.cr.fix[q] as u32) as usize];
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
                if to > body_n {
                    to = body_n;
                }
                if w < cand_ra && to >= body_n {
                    warm_rets += 1;
                } else if w < cand_ra && to >= cand_ra {
                    if to != ent0 && to != ent1 {
                        if ent_cnt == 0 {
                            ent0 = to;
                        } else if ent_cnt == 1 {
                            ent1 = to;
                        } else {
                            bad_edge = true;
                            break;
                        }
                        ent_cnt += 1;
                    }
                } else if w >= cand_ra && to < cand_ra {
                    bad_edge = true;
                    break;
                }
            }
            if bad_edge || warm_rets == 0 || ent_cnt == 0 {
                continue;
            }
            let plan = mir::analyze_per_csr_shrink(self.code[0..n], cand_ra, self.cr.csr);
            if !plan.profitable {
                continue;
            }
            let cp = plan.cold_pairs();
            if cp > best_cold || cp == best_cold && cand_ra > best_ra {
                best_ok = true;
                best_ra = cand_ra;
                best_plan = plan;
                best_cold = cp;
            }
        }
        return (best_ok, best_ra, best_plan);
    }

    fn remap_rel_tables(self: &mut Self, rel_remap: &Vector<u32>) {
        let mut nw: usize = 0;
        for q in 0..self.noret_rels.len() {
            let raw = self.noret_rels[q];
            let oq = (raw & ~NORET_TERM) as usize;
            if oq < rel_remap.len() && rel_remap[oq] != NONE {
                self.noret_rels[nw] = rel_remap[oq] | raw & NORET_TERM;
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

    fn apply_code_remap(self: &mut Self, n: usize) {
        let new_n = self.p_out.len();
        self.p_remap[n] = new_n as u32;

        if self.mir_buf.drop_rel_at.len() != 0 {
            self.mir_buf.drop_rel_at.sort();
            let mut rel_remap = Vector::<u32>::new();
            fill(&mut rel_remap, self.cr.rels.len(), NONE);
            let mut wr: usize = 0;
            for q in 0..self.cr.rels.len() {
                let ow = self.cr.rels[q].at;
                if self.mir_buf.drop_rel_at.binary_search(&ow).is_ok() {
                    continue;
                }
                rel_remap[q] = wr as u32;
                self.cr.rels[wr] = self.cr.rels[q];
                wr += 1;
            }
            self.cr.rels.truncate(wr);
            self.remap_rel_tables(&rel_remap);
            self.mir_buf.drop_rel_at.truncate(0);
        }
        if new_n != n {
            for k in 0..self.cr.blk_at.len() {
                let at = self.cr.blk_at[k];
                if at != NONE && at as usize <= n {
                    self.cr.blk_at[k] = self.p_remap[at as usize];
                }
            }
            if self.cr.fat != NONE && self.cr.fat as usize <= n {
                self.cr.fat = self.p_remap[self.cr.fat as usize];
            }
            if self.outlined_lo != NONE && self.outlined_lo as usize <= n {
                self.outlined_lo = self.p_remap[self.outlined_lo as usize];
            }
            for q in 0..self.cr.fix.len() {
                let f = self.cr.fix[q];
                let ow = (f >> 32) as usize;
                if ow <= n {
                    self.cr.fix[q] = self.p_remap[ow] as u64 << 32 | f & 0xFFFFFFFF;
                }
            }
            for q in 0..self.cr.epi.len() {
                let ow = self.cr.epi[q] as usize;
                if ow <= n {
                    self.cr.epi[q] = self.p_remap[ow];
                }
            }
            for q in 0..self.cr.tails.len() {
                let t = self.cr.tails[q];
                let ow = (t >> 32) as usize;
                if ow <= n {
                    self.cr.tails[q] = self.p_remap[ow] as u64 << 32 | t & 0xFFFFFFFF;
                }
            }
            for q in 0..self.cr.rels.len() {
                let ow = self.cr.rels[q].at as usize;
                if ow <= n {
                    self.cr.rels.index_mut(q).at = self.p_remap[ow];
                }
            }
            for q in 0..self.call_at.len() {
                let ow = self.call_at[q] as usize;
                if ow <= n {
                    self.call_at[q] = self.p_remap[ow];
                }
            }
            for q in 0..self.vol_ranges.len() {
                let r = self.vol_ranges[q];
                let lo = (r >> 32) as usize;
                let hi = (r & 0xFFFFFFFF) as usize;
                let nlo = if lo <= n {
                    self.p_remap[lo] as u64
                } else {
                    new_n as u64
                };
                let nhi = if hi <= n {
                    self.p_remap[hi] as u64
                } else {
                    new_n as u64
                };
                self.vol_ranges[q] = nlo << 32 | nhi;
            }
            for q in 0..self.no_ldp.len() {
                let ow = self.no_ldp[q] as usize;
                self.no_ldp[q] = if ow <= n {
                    self.p_remap[ow]
                } else {
                    new_n as u32
                };
            }
            for q in 0..self.cjt_hdr.len() {
                let h = self.cjt_hdr[q];
                let ow = (h >> 32) as usize;
                if ow <= n {
                    self.cjt_hdr[q] = self.p_remap[ow] as u64 << 32 | h & 0xFFFFFFFF;
                }
            }
            for q in 0..self.cjt_ent.len() {
                let e = self.cjt_ent[q];
                if (e & CJT_CODE) != 0 {
                    let ow = (e & ~CJT_CODE) as usize;
                    if ow <= n {
                        self.cjt_ent[q] = CJT_CODE | self.p_remap[ow];
                    }
                }
            }
            let mut nr: usize = 0;
            for q in 0..self.cr.rows.len() {
                let r = self.cr.rows[q];
                let ow = (r >> 32) as usize;
                let loc = (r & 0xFFFFFFFF) as u32;
                let nw = if ow <= n {
                    self.p_remap[ow] as u64
                } else {
                    new_n as u64
                };
                if nr != 0 && (self.cr.rows[nr - 1] & 0xFFFFFFFF) as u32 == loc {
                    continue;
                }
                if nr != 0 && self.cr.rows[nr - 1] >> 32 == nw {
                    self.cr.rows[nr - 1] = nw << 32 | loc as u64;
                    continue;
                }
                self.cr.rows[nr] = nw << 32 | loc as u64;
                nr += 1;
            }
            self.cr.rows.truncate(nr);
            for q in 0..self.p_ibr.len() {
                let (ow, ot) = self.p_ibr[q];
                let nw = self.p_remap[ow as usize] as usize;
                let nt = if ot >= 0 && ot <= n as i64 {
                    self.p_remap[ot as usize] as i64
                } else {
                    nw as i64 + (ot - ow as i64)
                };
                let off = ((nt - nw as i64) * 4) as i32;
                self.p_out[nw] = a::repatch(self.p_out[nw], off);
            }
            for q in 0..self.p_iadr.len() {
                let (ow, ot, rem) = self.p_iadr[q];
                let nw = self.p_remap[ow as usize] as usize;
                let nt = if ot >= 0 && ot <= n as i64 {
                    self.p_remap[ot as usize] as i64
                } else {
                    nw as i64 + (ot - ow as i64)
                };
                let off = ((nt - nw as i64) * 4 + rem as i64) as i32;
                self.p_out[nw] = a::adr(false, self.p_out[nw] & 31, off);
            }
        }

        let old = replace(&mut self.code, replace(&mut self.p_out, Vector::<u32>::new()));
        self.p_out = old;
    }

    fn finish(self: &mut Self, s: u32) bool {
        let mut pro = replace(&mut self.fin_pro, Vector::<u32>::new());
        let mut xs = replace(&mut self.fin_xs, Vector::<u32>::new());
        let mut vs = replace(&mut self.fin_vs, Vector::<u32>::new());
        let mut pro_warm = replace(&mut self.fin_pro_w, Vector::<u32>::new());
        let mut epi_warm = replace(&mut self.fin_epi_w, Vector::<u32>::new());
        let mut pro_csr = replace(&mut self.fin_pro_c, Vector::<u32>::new());
        let mut epi = replace(&mut self.fin_epi, Vector::<u32>::new());
        let mut stubs = replace(&mut self.fin_stubs, Vector::<u32>::new());
        let mut thru = replace(&mut self.fin_thru, Map::<u32, u32>::new());
        let mut enter = replace(&mut self.fin_enter, Map::<u32, u32>::new());
        let mut leave = replace(&mut self.fin_leave, Map::<u32, u32>::new());
        let mut tail_stub_k = replace(&mut self.fin_tsk, Vector::<u8>::new());
        let mut tail_stub_os = replace(&mut self.fin_tsos, Vector::<u32>::new());
        let mut tail_stub_at = replace(&mut self.fin_tsat, Vector::<u32>::new());
        pro.truncate(0);
        xs.truncate(0);
        vs.truncate(0);
        pro_warm.truncate(0);
        epi_warm.truncate(0);
        pro_csr.truncate(0);
        epi.truncate(0);
        stubs.truncate(0);
        thru.clear();
        enter.clear();
        leave.clear();
        tail_stub_k.truncate(0);
        tail_stub_os.truncate(0);
        tail_stub_at.truncate(0);
        let ok = self.finish_in(
            s,
            &mut pro,
            &mut xs,
            &mut vs,
            &mut pro_warm,
            &mut epi_warm,
            &mut pro_csr,
            &mut epi,
            &mut stubs,
            &mut thru,
            &mut enter,
            &mut leave,
            &mut tail_stub_k,
            &mut tail_stub_os,
            &mut tail_stub_at,
        );
        self.fin_pro = pro;
        self.fin_xs = xs;
        self.fin_vs = vs;
        self.fin_pro_w = pro_warm;
        self.fin_epi_w = epi_warm;
        self.fin_pro_c = pro_csr;
        self.fin_epi = epi;
        self.fin_stubs = stubs;
        self.fin_thru = thru;
        self.fin_enter = enter;
        self.fin_leave = leave;
        self.fin_tsk = tail_stub_k;
        self.fin_tsos = tail_stub_os;
        self.fin_tsat = tail_stub_at;
        return ok;
    }

    fn finish_in(
        self: &mut Self,
        s: u32,
        pro: &mut Vector<u32>,
        xs: &mut Vector<u32>,
        vs: &mut Vector<u32>,
        pro_warm: &mut Vector<u32>,
        epi_warm: &mut Vector<u32>,
        pro_csr: &mut Vector<u32>,
        epi: &mut Vector<u32>,
        stubs: &mut Vector<u32>,
        thru: &mut Map<u32, u32>,
        enter: &mut Map<u32, u32>,
        leave: &mut Map<u32, u32>,
        tail_stub_k: &mut Vector<u8>,
        tail_stub_os: &mut Vector<u32>,
        tail_stub_at: &mut Vector<u32>,
    ) bool {
        // A last branch to the epilogue falls through instead, and so does the one before it when the
        // block between held only that branch: one step per branch.
        if self.cr.epi.len() > 1 {
            self.cr.epi.sort();
        }
        let old_code_n = self.code.len() as u32;
        let mut popped = false;
        while self.cr.epi.len() != 0 && self.cr.epi[self.cr.epi.len() - 1] + 1 == self.code.len() as u32 {
            let _ = self.cr.epi.pop();
            let _ = self.code.pop();
            popped = true;
        }
        if popped {
            let new_n = self.code.len() as u32;
            self.rebuild_mir_meta(new_n as usize);
            for q in 0..self.p_ibr.len() {
                let (w, tgt) = self.p_ibr[q];
                if tgt > new_n as i64 && tgt <= old_code_n as i64 {
                    let off = (new_n as i64 - w as i64) * 4;
                    if !a::reaches(self.code[w as usize], off) {
                        return self.far && self.cr.refuse("a branch out of range");
                    }
                    self.code[w as usize] = a::repatch(self.code[w as usize], off as i32);
                }
            }
        }
        let mut local = self.cr.spill_base + self.cr.spill_top + 15 & ~15u32;
        if self.cr.max_align > 16 {
            local = local + self.cr.max_align - 1 & ~(self.cr.max_align - 1);
        }
        let sw = self.cr.shrink;
        let csr_sw = sw && self.warm_sp;
        let has_calls = self.calls_before(self.code.len() as u32);
        // For `preserve_most` leaf bodies without calls or inline asm, save only `x2..x15` pairs written
        // by the body (non-leaf bodies still save all 7 pairs because callees may clobber any of them).
        let mut pm_pairs = StaticVector::<u32, 7>::new();
        if self.pm {
            let mut pm_wr: u64 = XSCR_RARE;
            if !has_calls && (self.cr.opf & lv::OP_ASM) == 0 {
                pm_wr = 0;
                for k in 0..self.code.len() {
                    let mi = mir::decode_minst(self.code[k], k as u32, false);
                    if mi.op == mir::MO_OTHER && (mi.fl & 1) != 0 {
                        pm_wr = XSCR_RARE;
                        break;
                    }
                    pm_wr |= mi.wr & XSCR_RARE;
                }
            }
            for q in 0..7u32 {
                if (pm_wr >> (2 + 2 * q) as u64 & 3) != 0 {
                    pm_pairs.push(2 + 2 * q);
                }
            }
        }
        let pm_bytes: u32 = 16 * pm_pairs.len() as u32;
        // A leaf body keeps its return address in x30: no frame record, and its frame from sp. The
        // compact unwind encoding's frameless form holds frames up to 65520 bytes, but Darwin's
        // `UNWIND_ARM64_MODE_FRAMELESS` cannot encode saved callee-saved registers.
        let has_csr = (self.cr.csr & (0x3FFu64 << 19 | 0xFFu64 << 40)) != 0;
        let leaf = !csr_sw && self.frameless && !self.used_fp_retaddr && local + pm_bytes <= 32768 && self.cr.canary < 0 && !has_calls && (self.elf || !has_csr && pm_bytes == 0);
        // The callee-saved registers in the pairs compact unwind names (x19/x20 to x27/x28, d8/d9 to
        // d14/d15), both of a pair when the body uses one: each pair below the last, its lower register 8
        // bytes higher (x19 at x29 - 8), as libunwind reads a frame. `xs` and `vs` hold each pair's lower
        // register.
        let mut enc: u32 = ast::pick(leaf, 0x02000000, 0x04000000);
        for q in 0..5u32 {
            if (self.cr.csr >> (19 + 2 * q) as u64 & 3) != 0 {
                xs.push(19 + 2 * q);
                enc |= 1u32 << q;
            }
        }
        for q in 0..4u32 {
            if (self.cr.csr >> (40 + 2 * q) as u64 & 3) != 0 {
                vs.push(8 + 2 * q);
                enc |= 0x100u32 << q;
            }
        }
        // One `sp` update for the frame record and the pairs: the lowest pair stored pre-indexed by all of
        // them, the others and the record above it at offsets (`pair_at`).
        let np = (xs.len() + vs.len()) as u32;
        let csr_bytes = 16 * np;
        let top = if leaf {
            csr_bytes
        } else {
            csr_bytes + 16
        };
        let mut j = np;
        while j > 0 {
            j -= 1;
            let (m, r) = pair_at(xs, vs, j);
            let (mode, off) = if j + 1 == np {
                (3u32, -(top as i32))
            } else {
                (2u32, (csr_bytes - 16 * (j + 1)) as i32)
            };
            pro.push(a::ldstp(m, false, mode, r + 1, r, a::SP, off));
        }
        if !leaf && np == 0 {
            pro.push(a::ldstp(a::M_X, false, 3, a::FP, a::LR, a::SP, -16));
        } else if !leaf {
            pro.push(a::ldstp(a::M_X, false, 2, a::FP, a::LR, a::SP, csr_bytes as i32));
        }
        if !leaf {
            pro.push(a::add_imm(true, a::FP, a::SP, csr_bytes));
        }
        if leaf {
            enc |= (csr_bytes + pm_bytes + local) / 16 << 12;
        }
        if pm_bytes != 0 {
            pro.push(a::sub_imm(true, a::SP, a::SP, pm_bytes));
            for q in 0..pm_pairs.len() {
                let r = pm_pairs[q];
                pro.push(a::ldstp(a::M_X, false, 2, r, r + 1, a::SP, 16 * q as i32));
            }
        }
        // The locals, a page at a time past 4 KiB so each guard page is touched.
        let mut left = local;
        while left >= 4096 {
            pro.push(a::addsub_imm(true, 1, false, a::SP, a::SP, 1, true));
            pro.push(a::ldst_uimm(a::M_X, false, a::ZR, a::SP, 0));
            left -= 4096;
        }
        if left != 0 {
            pro.push(a::sub_imm(true, a::SP, a::SP, left));
        }
        if self.cr.max_align > 16 {
            pro.push(a::mov_sp(a::IP1, a::SP));
            pro.push(a::logic_imm(true, 0, a::SP, a::IP1, a::logical_imm(~(self.cr.max_align as u64 - 1), true)));
        }
        // Shrink-wrapped (`shrink`), the prologue runs on each edge into the framed code (its words before the
        // warm code's end, `ra`), the epilogue but its `ret` on each edge out; a return from the warm code is a
        // `ret` alone. Under CSR-only shrink-wrap (`csr_sw`), entry allocates `total = local + top` on `sp`,
        // warm returns deallocate `total` and `ret`, and `after` edges save/restore CSRs + x29/x30 in place.
        let total = local + top;
        if csr_sw {
            let mut wleft = total;
            while wleft >= 4096 {
                pro_warm.push(a::addsub_imm(true, 1, false, a::SP, a::SP, 1, true));
                pro_warm.push(a::ldst_uimm(a::M_X, false, a::ZR, a::SP, 0));
                wleft -= 4096;
            }
            if wleft != 0 {
                pro_warm.push(a::sub_imm(true, a::SP, a::SP, wleft));
            }
            if total >= 4096 {
                epi_warm.push(a::addsub_imm(true, 0, false, a::SP, a::SP, total >> 12, true));
            }
            if (total & 0xFFF) != 0 {
                epi_warm.push(a::add_imm(true, a::SP, a::SP, total & 0xFFF));
            }
            epi_warm.push(a::RET);
            let (base, boff) = if local + csr_bytes <= 504 {
                (a::SP, local)
            } else {
                if local >= 4096 {
                    pro_csr.push(a::addsub_imm(true, 0, false, a::IP0, a::SP, local >> 12, true));
                    if (local & 0xFFF) != 0 {
                        pro_csr.push(a::add_imm(true, a::IP0, a::IP0, local & 0xFFF));
                    }
                } else {
                    pro_csr.push(a::add_imm(true, a::IP0, a::SP, local));
                }
                (a::IP0, 0u32)
            };
            let mut j2 = np;
            while j2 > 0 {
                j2 -= 1;
                let (m, r) = pair_at(xs, vs, j2);
                pro_csr.push(a::ldstp(m, false, 2, r + 1, r, base, (boff + csr_bytes - 16 * (j2 + 1)) as i32));
            }
            pro_csr.push(a::ldstp(a::M_X, false, 2, a::FP, a::LR, base, (boff + csr_bytes) as i32));
            pro_csr.push(a::add_imm(true, a::FP, base, boff + csr_bytes));
        }
        let mut ra = if sw {
            self.cr.rare_at(self.code.len() as u32)
        } else {
            0u32
        };
        let mut pl = if !sw {
            pro.len() as u32
        } else if csr_sw {
            pro_warm.len() as u32
        } else {
            0u32
        };
        let mut body_n = self.code.len() as u32;
        // DIT back to its value at the entry: off unless it was on.
        if self.dit >= 0 {
            let skip = self.dit_supported();
            self.mem(a::M_X, true, a::IP0 as u8, a::SP, self.dit);
            self.emit(a::tbz(true, a::IP0, 24, 8));
            self.emit(MSR_DIT_0);
            self.dit_patch(skip);
        }
        // The canary's check: on a mismatch `__stack_chk_fail`, which does not return.
        if self.cr.canary >= 0 {
            self.mem(a::M_X, true, a::IP0 as u8, a::SP, self.cr.canary);
            self.guard((a::IP0 + 1) as u8);
            self.emit(a::addsub_reg(true, 1, true, 31, a::IP0, a::IP0 + 1, 0, 0));
            self.emit(a::bcond(a::EQ, 8));
            let fs = self.cr.obj().sym("__stack_chk_fail");
            self.noret_rels.push(self.cr.rels.len() as u32 | NORET_TERM);
            self.reloc(a::R_BRANCH26, fs, 0);
            self.emit(a::bl(0));
        }
        // The epilogue.
        if leaf {
            let mut back = local;
            while back >= 4096 {
                let pages = (back >> 12).min(4095);
                epi.push(a::addsub_imm(true, 0, false, a::SP, a::SP, pages, true));
                back -= pages << 12;
            }
            if back != 0 {
                epi.push(a::add_imm(true, a::SP, a::SP, back));
            }
            if pm_bytes != 0 {
                for q in 0..pm_pairs.len() {
                    let r = pm_pairs[q];
                    epi.push(a::ldstp(a::M_X, true, 2, r, r + 1, a::SP, 16 * q as i32));
                }
                epi.push(a::add_imm(true, a::SP, a::SP, pm_bytes));
            }
        } else if pm_bytes != 0 {
            epi.push(a::sub_imm(true, a::SP, a::FP, csr_bytes + pm_bytes));
            for q in 0..pm_pairs.len() {
                let r = pm_pairs[q];
                epi.push(a::ldstp(a::M_X, true, 2, r, r + 1, a::SP, 16 * q as i32));
            }
            epi.push(a::add_imm(true, a::SP, a::SP, pm_bytes));
        } else if local != 0 || self.cr.max_align > 16 || (self.cr.opf & lv::OP_ASM) != 0 {
            // `sp` back from x29: past the locals, an over-aligned frame or inline assembly's own moves.
            epi.push(a::sub_imm(true, a::SP, a::FP, csr_bytes));
        }
        // The frame record and the pairs at their offsets, the lowest pair post-indexed past them all.
        if !leaf && np == 0 {
            epi.push(a::ldstp(a::M_X, true, 1, a::FP, a::LR, a::SP, 16));
        } else if !leaf {
            epi.push(a::ldstp(a::M_X, true, 2, a::FP, a::LR, a::SP, csr_bytes as i32));
        }
        for j in 0..np {
            let (m, r) = pair_at(xs, vs, j);
            let (mode, off) = if j + 1 == np {
                (1u32, top as i32)
            } else {
                (2u32, (csr_bytes - 16 * (j + 1)) as i32)
            };
            epi.push(a::ldstp(m, true, mode, r + 1, r, a::SP, off));
        }
        epi.push(a::RET);
        // Branches: through a block that is one `b` alone, to that branch's target (at most 8 steps; one
        // to the epilogue's start).
        for q in 0..self.cr.fix.len() {
            let w = (self.cr.fix[q] >> 32) as u32;
            if (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                thru.insert(w, self.cr.blk_at[(self.cr.fix[q] as u32) as usize]);
            }
        }
        for q in 0..self.cr.epi.len() {
            let w = self.cr.epi[q];
            if (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                thru.insert(w, body_n);
            }
        }
        // An epilogue of `ret` alone (no frame, no canary check) takes each branch's place.
        let lone = epi.len() == 1 && self.code.len() as u32 == body_n;
        // Shrink-wrapped, the epilogue is in the code when the framed code returns (it falls into it, or
        // branches); its words `elen`.
        let mut used = !sw || popped;
        for q in 0..self.cr.epi.len() {
            used = used || self.cr.epi[q] >= ra;
        }
        let mut epi_out_sym = NONE;
        let p_fin = self.cr.p();
        // Release-only per-CSR shrink-wrap for framed functions with an early-return fast path whose
        // warm prefix uses a strict prefix of the function's CSR pairs.
        let mut per_csr_sw = false;
        let mut per_csr_plan = mir::analyze_per_csr_shrink(self.code[0..0], 0, 0);
        if self.cjt_hdr.len() == 0 && p_fin.tail && !sw && !leaf && !self.pm && np >= 2 && self.cr.canary < 0 && self.dit < 0 && self.cr.max_align <= 16 && (self.cr.opf & (lv::OP_RETADDR | lv::OP_VASTART | lv::OP_ASM)) == 0 && !self.stub && self.cr.copy_k == 0 && self.cr.tails.len() == 0 && self.code.len() as u32 == body_n {
            let (ok_p, split_ra, plan_p) = self.choose_per_csr_split(body_n, thru);
            if ok_p {
                per_csr_sw = true;
                per_csr_plan = plan_p;
                ra = split_ra;
                // Rebuild `pro`: allocate full frame (`top`), save `fp`/`lr` and ONLY warm CSR pairs.
                pro.truncate(0);
                pro.push(a::sub_imm(true, a::SP, a::SP, top));
                pro.push(a::ldstp(a::M_X, false, 2, a::FP, a::LR, a::SP, csr_bytes as i32));
                pro.push(a::add_imm(true, a::FP, a::SP, csr_bytes));
                per_csr_plan.emit_fp_warm_save(pro);
                let mut left2 = local;
                while left2 >= 4096 {
                    pro.push(a::addsub_imm(true, 1, false, a::SP, a::SP, 1, true));
                    pro.push(a::ldst_uimm(a::M_X, false, a::ZR, a::SP, 0));
                    left2 -= 4096;
                }
                if left2 != 0 {
                    pro.push(a::sub_imm(true, a::SP, a::SP, left2));
                }
                pl = pro.len() as u32;
                // Warm epilogue restores ONLY warm CSR pairs + `fp`/`lr` (`sp = fp` pops `local + csr_bytes`).
                epi_warm.truncate(0);
                per_csr_plan.emit_fp_warm_restore(epi_warm);
                epi_warm.push(a::mov_sp(a::SP, a::FP));
                epi_warm.push(a::ldstp(a::M_X, true, 1, a::FP, a::LR, a::SP, 16));
                epi_warm.push(a::RET);
                // Warm->cold entry stub saves ONLY the cold CSR suffix at `[fp, #-16*(w+j+1)]`.
                pro_csr.truncate(0);
                per_csr_plan.emit_fp_cold_save(pro_csr);
            }
        }
        if self.cold_fn && p_fin.tail && !p_fin.debug && used && !sw && !per_csr_sw && !self.pm && !self.stub && self.cr.copy_k == 0 && self.cr.tails.len() == 0 && self.code.len() as u32 == body_n {
            let hit = self.outliner.try_outline_epilogue(epi[0..epi.len()], self.cold_fn);
            if hit.matched {
                let mut esym = hit.sym;
                if hit.need_emit {
                    let esec = if self.cold_fn {
                        self.cr.cold_sec(self.cold_text())
                    } else {
                        ob::S_TEXT
                    };
                    if esec != ob::NOSEC {
                        let o_e = self.cr.obj();
                        let enm = format("__sc_out.epi.{}", hit.stub_id);
                        esym = o_e.sym(&enm);
                        let esz = (epi.len() * 4) as u32;
                        let _ = o_e.define(esym, esec, 2, esz, ob::SF_FUNC);
                        o_e.put_words(esec, epi[0..epi.len()]);
                        if self.elf {
                            epi_stub_rules(o_e, esym, esz, leaf, xs, vs, local + pm_bytes);
                        } else {
                            o_e.frames.push(
                                ob::OFrame { sym: esym, size: esz, cfi_at: 0, cfi_len: 0, compact: enc, off: 0 },
                            );
                        }
                        self.outliner.bind_sym(hit.stub_id, esym);
                    }
                }
                if esym != NONE && esym != mir::OUT_NONE {
                    epi_out_sym = esym;
                    epi.truncate(0);
                    epi.push(a::b(0));
                }
            }
        }
        // Inline the shrink-wrap entry prologue directly at `ra` when warm code enters `ra` and no framed
        // branch targets `ra`: eliminates the 2-branch out-of-line `enter` stub bounce. If `code[ra - 1]`
        // is itself an unconditional `b ra`, drop it so warm code falls straight into the prologue.
        let mut inlined_pro = false;
        let mut ins_ra = ra;
        if self.cjt_hdr.len() == 0 && (sw || per_csr_sw) && ra > 0 && ra < body_n && self.code.len() as u32 == body_n && self.cr.canary < 0 && self.dit < 0 && p_fin.tail && !p_fin.debug {
            let in_pro_len = if csr_sw || per_csr_sw {
                pro_csr.len()
            } else {
                pro.len()
            };
            if in_pro_len != 0 {
                let mut can_inline = true;
                let mut warm_to_ra = false;
                let mut q_drop = NONE;
                for q in 0..self.cr.fix.len() {
                    let w = (self.cr.fix[q] >> 32) as u32;
                    let mut to = self.cr.blk_at[(self.cr.fix[q] as u32) as usize];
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
                    if to > body_n {
                        to = body_n;
                    }
                    if to == ra {
                        if w >= ra {
                            can_inline = false;
                            break;
                        }
                        warm_to_ra = true;
                        if w + 1 == ra && (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                            q_drop = q as u32;
                        }
                    }
                }
                if can_inline && warm_to_ra {
                    self.rebuild_mir_meta(body_n as usize);
                    for q in 0..self.p_ibr.len() {
                        let (bi, bt) = self.p_ibr[q];
                        if bt < 0 || bt > body_n as i64 || bi < ra != bt < ra as i64 {
                            can_inline = false;
                            break;
                        }
                    }
                    if can_inline {
                        for q in 0..self.p_iadr.len() {
                            let (ai, tgt, _) = self.p_iadr[q];
                            if tgt < 0 || tgt > body_n as i64 || ai < ra != tgt < ra as i64 {
                                can_inline = false;
                                break;
                            }
                        }
                    }
                }
                if can_inline && warm_to_ra {
                    let old_n = body_n as usize;
                    let drop_b = q_drop != NONE;
                    ins_ra = if drop_b {
                        ra - 1
                    } else {
                        ra
                    };
                    if drop_b {
                        let mut nf: usize = 0;
                        for q in 0..self.cr.fix.len() {
                            if q as u32 != q_drop {
                                self.cr.fix[nf] = self.cr.fix[q];
                                nf += 1;
                            }
                        }
                        self.cr.fix.truncate(nf);
                    }
                    self.p_out.truncate(0);
                    for i in 0..ins_ra as usize {
                        self.p_remap[i] = i as u32;
                        self.p_out.push(self.code[i]);
                    }
                    if drop_b {
                        self.p_remap[ins_ra as usize] = ins_ra;
                    }
                    if csr_sw || per_csr_sw {
                        for k in 0..pro_csr.len() {
                            self.p_out.push(pro_csr[k]);
                        }
                    } else {
                        for k in 0..pro.len() {
                            self.p_out.push(pro[k]);
                        }
                    }
                    for i in ra as usize..old_n {
                        self.p_remap[i] = self.p_out.len() as u32;
                        self.p_out.push(self.code[i]);
                    }
                    for k in 0..self.cr.blk_at.len() {
                        if self.cr.blk_at[k] != NONE && self.cr.blk_at[k] > body_n {
                            self.cr.blk_at[k] = body_n;
                        }
                    }
                    self.apply_code_remap(old_n);
                    body_n = self.code.len() as u32;
                    ra = ins_ra + in_pro_len as u32;
                    inlined_pro = true;
                    thru.clear();
                    for q in 0..self.cr.fix.len() {
                        let w = (self.cr.fix[q] >> 32) as u32;
                        if (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                            thru.insert(w, self.cr.blk_at[(self.cr.fix[q] as u32) as usize]);
                        }
                    }
                    for q in 0..self.cr.epi.len() {
                        thru.insert(self.cr.epi[q], body_n);
                    }
                }
            }
        }
        // Place the shared epilogue ahead of a trailing rare/cold block suffix when the last warm word is an
        // unconditional branch to the epilogue: eliminates the hot `b epilogue` over cold trap blocks.
        let mut epi_target = body_n;
        if self.cjt_hdr.len() == 0 && used && !popped && !lone && epi.len() > 1 && epi_out_sym == NONE && self.cr.canary < 0 && self.dit < 0 && !self.pm && self.cr.tails.len() == 0 && self.code.len() as u32 == body_n {
            let mut m = self.cr.lv.order.len();
            while m > 0 && self.cr.lv.rare[self.cr.lv.order[m - 1] as usize] {
                m -= 1;
            }
            if m < self.cr.lv.order.len() {
                let mut cold_at = NONE;
                for j2 in m..self.cr.lv.order.len() {
                    let at2 = self.cr.blk_at[self.cr.lv.order[j2] as usize];
                    if at2 != NONE && at2 < body_n {
                        cold_at = at2;
                        break;
                    }
                }
                if cold_at != NONE && cold_at > 0 && (!sw && !per_csr_sw || cold_at > ra) && (self.code[cold_at as usize - 1] & 0xFC000000) == 0x14000000 {
                    let mut eq = NONE;
                    for q in 0..self.cr.epi.len() {
                        if self.cr.epi[q] == cold_at - 1 {
                            eq = q as u32;
                            break;
                        }
                    }
                    if eq != NONE {
                        let mut ok_epi = true;
                        self.rebuild_mir_meta(body_n as usize);
                        let cut = cold_at - 1;
                        for q in 0..self.p_ibr.len() {
                            let (bi, bt) = self.p_ibr[q];
                            if bt < 0 || bt > body_n as i64 || bi < cut != bt < cut as i64 {
                                ok_epi = false;
                                break;
                            }
                        }
                        if ok_epi {
                            for q in 0..self.p_iadr.len() {
                                let (ai, tgt, _) = self.p_iadr[q];
                                if tgt < 0 || tgt > body_n as i64 || ai < cut != tgt < cut as i64 {
                                    ok_epi = false;
                                    break;
                                }
                            }
                        }
                        if ok_epi {
                            let old_n = body_n as usize;
                            let mut ne: usize = 0;
                            for q in 0..self.cr.epi.len() {
                                if q as u32 != eq {
                                    self.cr.epi[ne] = self.cr.epi[q];
                                    ne += 1;
                                }
                            }
                            self.cr.epi.truncate(ne);
                            self.p_out.truncate(0);
                            for i in 0..cut as usize {
                                self.p_remap[i] = i as u32;
                                self.p_out.push(self.code[i]);
                            }
                            self.p_remap[cut as usize] = cut;
                            for k in 0..epi.len() {
                                self.p_out.push(epi[k]);
                            }
                            for i in cold_at as usize..old_n {
                                self.p_remap[i] = self.p_out.len() as u32;
                                self.p_out.push(self.code[i]);
                            }
                            for k in 0..self.cr.blk_at.len() {
                                if self.cr.blk_at[k] != NONE && self.cr.blk_at[k] > body_n {
                                    self.cr.blk_at[k] = body_n;
                                }
                            }
                            self.apply_code_remap(old_n);
                            body_n = self.code.len() as u32;
                            epi_target = cut;
                            used = false;
                            thru.clear();
                            for q in 0..self.cr.fix.len() {
                                let w = (self.cr.fix[q] >> 32) as u32;
                                if (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                                    thru.insert(w, self.cr.blk_at[(self.cr.fix[q] as u32) as usize]);
                                }
                            }
                            for q in 0..self.cr.epi.len() {
                                let w = self.cr.epi[q];
                                if (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                                    thru.insert(w, epi_target);
                                }
                            }
                        }
                    }
                }
            }
        }
        let elen = if used {
            epi.len() as u32
        } else {
            0u32
        };
        // Shrink-wrapped: per target word, its entry or exit stub (NONE: none yet); the warm code's `ret`, and
        // the framed code's copy of the epilogue when the code holds none. Each appended stub's span is
        // recorded in `stub_spans` (`off_w << 32 | len_w << 8 | kind`) for exact Mach-O and ELF unwind.
        let mut wret = NONE;
        let mut fret = NONE;
        let mut stub_spans = Vector::<u64>::new();
        for q in 0..self.cr.fix.len() {
            let w = (self.cr.fix[q] >> 32) as u32;
            let mut to = self.cr.blk_at[(self.cr.fix[q] as u32) as usize];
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
            if lone && to == body_n && (self.code[w as usize] & 0xFC000000) == 0x14000000 {
                self.code[w as usize] = a::RET;
                continue;
            }
            if !sw && !per_csr_sw && (self.code[w as usize] & 0xFC000000) == 0x14000000 && to as usize < self.code.len() && self.code[to as usize] == a::RET {
                // A branch to a `ret`: that `ret`.
                self.code[w as usize] = a::RET;
                continue;
            }
            if (sw || per_csr_sw) && w < ra && to >= ra {
                // From the warm code into the framed code: through the prologue, or to a warm epilogue/ret.
                let base = body_n + elen;
                to = if to >= body_n || epi_target != body_n && to == epi_target {
                    if wret == NONE {
                        let s0 = stubs.len() as u32;
                        wret = base + s0;
                        if csr_sw || per_csr_sw {
                            stubs.extend_copy(epi_warm);
                        } else {
                            stubs.push(a::RET);
                        }
                        stub_spans.push(wret as u64 << 32 | (stubs.len() as u32 - s0) as u64 << 8 | 0u64);
                    }
                    wret
                } else if inlined_pro && to == ra {
                    ins_ra
                } else {
                    switch enter.get(&to) {
                        Some(x) => *x,
                        None => {
                            let s0 = stubs.len() as u32;
                            let at = base + s0;
                            if csr_sw || per_csr_sw {
                                stubs.extend_copy(pro_csr);
                            } else {
                                stubs.extend_copy(pro);
                            }
                            let bw = base + stubs.len() as u32;
                            stubs.push(a::b(((to as i64 - bw as i64) * 4) as i32));
                            stub_spans.push(at as u64 << 32 | (stubs.len() as u32 - s0) as u64 << 8 | 1u64);
                            enter.insert(to, at);
                            at
                        },
                    }
                };
            } else if sw && w >= ra && to >= body_n && !used && epi_target == body_n {
                // From the framed code to the epilogue, which is not in the code: a copy of it.
                if fret == NONE {
                    let s0 = stubs.len() as u32;
                    fret = body_n + elen + s0;
                    stubs.extend_copy(epi);
                    stub_spans.push(fret as u64 << 32 | (stubs.len() as u32 - s0) as u64 << 8 | 3u64);
                }
                to = fret;
            } else if (sw || per_csr_sw) && w >= ra && to < ra {
                // From the framed code into the warm code: through the epilogue but its `ret` (or CSR/FP
                // restore in place under `csr_sw` / `per_csr_sw`).
                let base = body_n + elen;
                to = (switch leave.get(&to) {
                    Some(x) => *x,
                    None => {
                        let s0 = stubs.len() as u32;
                        let at = base + s0;
                        if per_csr_sw {
                            per_csr_plan.emit_fp_cold_restore(stubs);
                        } else if csr_sw {
                            for j2 in 0..np {
                                let (m, r) = pair_at(xs, vs, j2);
                                stubs.push(a::ldstp(m, true, 2, r + 1, r, a::FP, -(16 * (j2 + 1) as i32)));
                            }
                            stubs.push(a::ldstp(a::M_X, true, 2, a::FP, a::LR, a::FP, 0));
                        } else {
                            for e in 0..epi.len() - 1 {
                                stubs.push(epi[e]);
                            }
                        }
                        let bw = base + stubs.len() as u32;
                        stubs.push(a::b(((to as i64 - bw as i64) * 4) as i32));
                        stub_spans.push(at as u64 << 32 | (stubs.len() as u32 - s0) as u64 << 8 | 2u64);
                        leave.insert(to, at);
                        at
                    },
                });
            }
            let off = (to as i64 - w as i64) * 4;
            if !a::reaches(self.code[w as usize], off) {
                // A conditional one makes `func` try again with every one over a `B`.
                return self.far && self.cr.refuse("a branch out of range");
            }
            self.code[w as usize] = a::repatch(self.code[w as usize], off as i32);
        }
        // Patch compact 1-byte rodata offset jump tables; retry once with inline `b` tables on range overflow.
        for ci in 0..self.cjt_hdr.len() {
            let adr_w = (self.cjt_hdr[ci] >> 32) as u32;
            let ro_off = self.cjt_hdr[ci] as u32;
            let ent_start = (self.cjt_meta[ci] >> 32) as usize;
            let span = (self.cjt_meta[ci] & 0xFFFFFFFF) as usize;
            let mut resolved = Vector::<u32>::new();
            let mut min_w = NONE;
            let mut max_w = 0u32;
            for x in 0..span {
                let raw = self.cjt_ent[ent_start + x];
                let mut to = if (raw & CJT_CODE) != 0 {
                    raw & ~CJT_CODE
                } else {
                    self.cr.blk_at[raw as usize]
                };
                for _ in 0..8 {
                    switch thru.get(&to) {
                        Some(nx) => {
                            to = *nx;
                        },
                        None => {
                            break;
                        },
                    }
                }
                if to > body_n {
                    to = body_n;
                }
                if (sw || per_csr_sw) && adr_w < ra && to >= ra {
                    let base = body_n + elen;
                    to = if to >= body_n || epi_target != body_n && to == epi_target {
                        if wret == NONE {
                            let s0 = stubs.len() as u32;
                            wret = base + s0;
                            if csr_sw || per_csr_sw {
                                stubs.extend_copy(epi_warm);
                            } else {
                                stubs.push(a::RET);
                            }
                            stub_spans.push(wret as u64 << 32 | (stubs.len() as u32 - s0) as u64 << 8 | 0u64);
                        }
                        wret
                    } else if inlined_pro && to == ra {
                        ins_ra
                    } else {
                        switch enter.get(&to) {
                            Some(nx) => *nx,
                            None => {
                                let s0 = stubs.len() as u32;
                                let at = base + s0;
                                if csr_sw || per_csr_sw {
                                    stubs.extend_copy(pro_csr);
                                } else {
                                    stubs.extend_copy(pro);
                                }
                                let bw = base + stubs.len() as u32;
                                stubs.push(a::b(((to as i64 - bw as i64) * 4) as i32));
                                stub_spans.push(at as u64 << 32 | (stubs.len() as u32 - s0) as u64 << 8 | 1u64);
                                enter.insert(to, at);
                                at
                            },
                        }
                    };
                } else if sw && adr_w >= ra && to >= body_n && !used && epi_target == body_n {
                    if fret == NONE {
                        let s0 = stubs.len() as u32;
                        fret = body_n + elen + s0;
                        stubs.extend_copy(epi);
                        stub_spans.push(fret as u64 << 32 | (stubs.len() as u32 - s0) as u64 << 8 | 3u64);
                    }
                    to = fret;
                } else if (sw || per_csr_sw) && adr_w >= ra && to < ra {
                    let base = body_n + elen;
                    to = (switch leave.get(&to) {
                        Some(nx) => *nx,
                        None => {
                            let s0 = stubs.len() as u32;
                            let at = base + s0;
                            if per_csr_sw {
                                per_csr_plan.emit_fp_cold_restore(stubs);
                            } else if csr_sw {
                                for j2 in 0..np {
                                    let (m, r) = pair_at(xs, vs, j2);
                                    stubs.push(a::ldstp(m, true, 2, r + 1, r, a::FP, -(16 * (j2 + 1) as i32)));
                                }
                                stubs.push(a::ldstp(a::M_X, true, 2, a::FP, a::LR, a::FP, 0));
                            } else {
                                for e in 0..epi.len() - 1 {
                                    stubs.push(epi[e]);
                                }
                            }
                            let bw = base + stubs.len() as u32;
                            stubs.push(a::b(((to as i64 - bw as i64) * 4) as i32));
                            stub_spans.push(at as u64 << 32 | (stubs.len() as u32 - s0) as u64 << 8 | 2u64);
                            leave.insert(to, at);
                            at
                        },
                    });
                }
                if to < min_w {
                    min_w = to;
                }
                if to > max_w {
                    max_w = to;
                }
                resolved.push(to);
            }
            let adr_off = (min_w as i64 - adr_w as i64) * 4;
            if max_w - min_w > 255 || adr_off < -(1i64 << 20) || adr_off >= 1i64 << 20 {
                self.wide_jt = true;
                return false;
            }
            self.code[adr_w as usize] = a::adr(false, a::IP0, adr_off as i32);
            let o_cjt = self.cr.obj();
            let ro = o_cjt.secs.index_mut(ob::S_RODATA as usize);
            for x in 0..span {
                ro.bytes[ro_off as usize + x] = (resolved[x] - min_w) as u8;
            }
        }
        for q in 0..self.cr.epi.len() {
            let w = self.cr.epi[q];
            let is_uncond = (self.code[w as usize] & 0xFC000000) == 0x14000000;
            if (csr_sw || per_csr_sw) && w < ra {
                if wret == NONE {
                    let s0 = stubs.len() as u32;
                    wret = body_n + elen + s0;
                    stubs.extend_copy(epi_warm);
                    stub_spans.push(wret as u64 << 32 | (stubs.len() as u32 - s0) as u64 << 8 | 0u64);
                }
                let off = (wret as i64 - w as i64) * 4;
                if !a::reaches(self.code[w as usize], off) {
                    return self.far && self.cr.refuse("a branch out of range");
                }
                self.code[w as usize] = a::repatch(self.code[w as usize], off as i32);
            } else if is_uncond && (lone || sw && w < ra) {
                self.code[w as usize] = a::RET;
            } else {
                let off = (epi_target as i64 - w as i64) * 4;
                if !a::reaches(self.code[w as usize], off) {
                    return self.far && self.cr.refuse("a branch out of range");
                }
                self.code[w as usize] = a::repatch(self.code[w as usize], off as i32);
            }
        }
        if per_csr_sw {
            self.outliner.per_csr_funcs += 1;
            self.outliner.per_csr_pairs += per_csr_plan.cold_pairs();
        }
        // Each sibling call: the epilogue but its `ret`, then the branch to the callee (`b`, or `br x16`).
        // With no epilogue but the `ret` (or from shrink-wrapped warm code, which has no frame), the branch is
        // the call's own; else the call branches to a copy past the epilogue.
        // The body's last word a sibling call's branch, and no branch to the epilogue nor to a block at the
        // body's end (one whose branch to the epilogue went): nothing reaches the epilogue but that call, so
        // the branch goes and its copy of the epilogue takes the epilogue's place.
        let nt = self.cr.tails.len();
        let mut ind_tail = false;
        for q in 0..nt {
            if (self.cr.tails[q] & 0xFFFFFFFF) as u32 == NONE {
                ind_tail = true;
                break;
            }
        }
        let mut reached = false;
        for q in 0..self.cr.fix.len() {
            reached = reached || self.cr.blk_at[(self.cr.fix[q] as u32) as usize] >= body_n;
        }
        let mut epi_tail_os = NONE;
        if self.cjt_hdr.len() == 0 && !sw && nt != 0 && !reached && self.cr.epi.len() == 0 && self.code.len() as u32 == body_n && (self.cr.tails[nt - 1] >> 32) as u32 + 1 == body_n {
            let os = self.cr.tails[nt - 1] as u32;
            epi_tail_os = os;
            let _ = self.cr.tails.pop();
            let _ = self.code.pop();
            let _ = epi.pop();
            if os == NONE {
                epi.push(0xD61F0000u32 | a::IP0 << 5);
            } else {
                self.cr.rels.push(
                    CRel { at: self.code.len() as u32 + epi.len() as u32, kind: a::R_BRANCH26, sym: os, addend: 0 },
                );
                epi.push(a::b(0));
            }
        }
        // Deduplicate tail-call epilogue stubs within the function by `(kind, os)`:
        // `kind = 0` uses `epi`, `kind = 1` uses `epi_warm` (CSR shrink-wrap).
        if epi_tail_os != NONE && epi.len() > 1 {
            tail_stub_k.push(0);
            tail_stub_os.push(epi_tail_os);
            tail_stub_at.push(self.code.len() as u32);
        }
        for q in 0..self.cr.tails.len() {
            let w = (self.cr.tails[q] >> 32) as u32;
            let os = self.cr.tails[q] as u32;
            let mut at = w;
            let is_warm = csr_sw && w < ra;
            let need_stub = is_warm || epi.len() > 1 && !(sw && w < ra);
            if need_stub {
                let tk: u8 = ast::pick(is_warm, 1u8, 0u8);
                let mut found_at = NONE;
                for si in 0..tail_stub_at.len() {
                    if tail_stub_k[si] == tk && tail_stub_os[si] == os {
                        found_at = tail_stub_at[si];
                        break;
                    }
                }
                if found_at != NONE {
                    self.code[w as usize] = a::repatch(self.code[w as usize], ((found_at as i64 - w as i64) * 4) as i32);
                    continue;
                }
                let s0 = stubs.len() as u32;
                let stub_start = self.code.len() as u32 + elen + s0;
                tail_stub_k.push(tk);
                tail_stub_os.push(os);
                tail_stub_at.push(stub_start);
                self.code[w as usize] = a::repatch(self.code[w as usize], ((stub_start - w) * 4) as i32);
                if is_warm {
                    for k in 0..epi_warm.len() - 1 {
                        stubs.push(epi_warm[k]);
                    }
                    at = stub_start + epi_warm.len() as u32 - 1;
                } else {
                    for k in 0..epi.len() - 1 {
                        stubs.push(epi[k]);
                    }
                    at = stub_start + epi.len() as u32 - 1;
                }
            }
            let word = if os == NONE {
                0xD61F0000u32 | a::IP0 << 5
            } else {
                self.cr.rels.push(CRel { at: at, kind: a::R_BRANCH26, sym: os, addend: 0 });
                a::b(0)
            };
            if at == w {
                self.code[w as usize] = word;
            } else {
                stubs.push(word);
                if sw || per_csr_sw {
                    let slen = if is_warm {
                        epi_warm.len() as u32
                    } else {
                        epi.len() as u32
                    };
                    let stub_start = self.code.len() as u32 + elen + stubs.len() as u32 - slen;
                    let sk: u64 = ast::pick(is_warm, 0u64, 3u64);
                    stub_spans.push(stub_start as u64 << 32 | slen as u64 << 8 | sk);
                }
            }
        }
        // Into the object.
        self.last_ipra = self.compute_ipra(s, ind_tail);
        let p = self.cr.p();
        let ps = p.syms[s as usize];
        let o = self.cr.obj();
        let nm = p.spell(ps.name);
        let k2 = if self.cr.copy_k != 0 {
            o.sym(format("{}.l{}", nm, self.cr.copy_k).as_str())
        } else if self.stub {
            o.sym(format("{}.base", nm).as_str())
        } else {
            o.sym(nm)
        };
        let size = (pl + self.code.len() as u32 + elen + stubs.len() as u32) * 4;
        let sec = place::text_section(o, p, ps, self.cold_text());
        if sec == ob::NOSEC {
            return self.cr.refuse("too many sections");
        }
        let fl = place::func_flags(ps, !self.cr.local && self.cr.copy_k == 0 && !self.stub, true);
        if self.stub {
            self.level_entry(o, sec, nm, place::func_flags(ps, !self.cr.local, true), k2);
        }
        let at = o.define(k2, sec, 2, size, fl);
        if !sw {
            o.put_words(sec, pro[0..pro.len()]);
        } else if csr_sw {
            o.put_words(sec, pro_warm[0..pro_warm.len()]);
        }
        o.put_words(sec, &self.code);
        if used {
            o.put_words(sec, epi[0..epi.len()]);
        }
        o.put_words(sec, stubs[0..stubs.len()]);
        for q in 0..self.cr.rels.len() {
            let r = self.cr.rels[q];
            o.reloc(sec, r.kind, at as u32 + (pl + r.at) * 4, r.sym, r.addend);
        }
        if epi_out_sym != NONE {
            o.reloc(sec, a::R_BRANCH26, at as u32 + (pl + body_n) * 4, epi_out_sym, 0);
        }
        if (p.split & ob::SPLIT_FUNCS) != 0 {
            place::calls_of(
                &mut o.calls,
                &self.cr.lv,
                &self.cr.blk_at,
                &self.cr.rels,
                a::R_BRANCH26,
                body_n,
                k2,
                &mut self.cr.ctmp,
            );
        }
        let pro_fp_w: u32 = if csr_sw || per_csr_sw {
            pro_csr.len() as u32
        } else {
            np + 2
        };
        if sw && self.elf {
            shrink_rules(
                o,
                k2,
                size,
                pl,
                ra,
                inlined_pro,
                ins_ra,
                pro_fp_w,
                ast::pick(csr_sw, total, 0u32),
                xs,
                vs,
                &stub_spans,
            );
        } else if sw {
            // The warm code: frameless (no frame, or `total`-byte stack frame under `csr_sw`), RA in x30.
            // The rest: the frame record at x29 with callee-saved pairs; stubs split per warm/framed state.
            let warm_enc = if csr_sw {
                0x02000000u32 | total / 16 << 12
            } else {
                0x02000000u32
            };
            let warm_end_w = if inlined_pro {
                ins_ra + pro_fp_w
            } else {
                ra
            };
            let body_end_w = pl + body_n + elen;
            push_cu_span(o, k2, 0, pl + warm_end_w, warm_enc);
            push_cu_span(o, k2, pl + warm_end_w, body_end_w - (pl + warm_end_w), enc);
            emit_stub_cu_spans(o, k2, pl, pro_fp_w, warm_enc, enc, &stub_spans);
        } else if per_csr_sw && self.elf {
            per_csr_rules(o, k2, size, pl, ra, inlined_pro, ins_ra, top, xs, vs, per_csr_plan.warm_pairs(), &stub_spans);
        } else if per_csr_sw {
            let body_end_w = pl + body_n + elen;
            push_cu_span(o, k2, 0, pl + ra, per_csr_plan.warm_enc);
            push_cu_span(o, k2, pl + ra, body_end_w - (pl + ra), enc);
            emit_stub_cu_spans(o, k2, pl, pro_fp_w, per_csr_plan.warm_enc, enc, &stub_spans);
        } else if self.elf && leaf {
            leaf_rules(o, k2, size, xs, vs, pl, local + pm_bytes);
        } else if self.elf {
            frame_rules(o, k2, size, xs, vs);
        } else {
            o.frames.push(ob::OFrame { sym: k2, size: size, cfi_at: 0, cfi_len: 0, compact: enc, off: 0 });
        }
        if p.debug {
            let b = self.cr.b();
            let nocall = self.pm || self.sc_wide_self && b.sig != NONE && cc::sc_differs(
                b,
                b.sig,
                self.cr.ptr,
                self.apple,
                self.cr.vregs,
            );
            dw::rows(o, b, k2, size, pl * 4, &self.cr.rows, body_n, 4, nocall);
        }
        return true;
    }

    // The word of `code[from..to]` that loads register `r` (`ldr x`, unsigned offset) last, when no later
    // word reads or writes `r` or writes x16: a sibling call's callee, which that load can put in x16 itself.
    const fn target_load(self: &Self, r: u8, from: usize, to: usize) u32 {
        let rbit = 1u64 << r as u64;
        let mut k = to;
        // Each step looks one word back: at most the block's words.
        while k > from {
            k -= 1;
            let w = self.code[k];
            if (w & 0xFFC0001F) == (0xF9400000 | r as u32) {
                return ast::pick(writes_x16(&self.code, k + 1, to), NONE, k as u32);
            }
            let mi = mir::decode_minst(w, 0, false);
            if (mi.fl & (mir::MF_CALL | mir::MF_BRANCH | mir::MF_VOL)) != 0 || mi.op == mir::MO_OTHER || ((mi.rd | mi.wr) & rbit) != 0 {
                return NONE;
            }
        }
        return NONE;
    }

    /// Define package data symbol `s` in the object.
    pub(package) fn data(self: &mut Self, s: u32, local: bool) bool {
        return self.cr.data(self.cr.p(), s, local, false, a::R_ABS64);
    }
}

// The MOVI (Q and Rd 0) that sets each 8-byte word of a vector to `w`, NONE when none does: a repeated byte
// (MOVI .16B, cmode 1110), bytes each 0 or all ones (MOVI .2D, op 1), a repeated 2- or 4-byte lane of one
// nonzero byte (MOVI .8H, .4S with LSL).
const fn movi_of(w: u64) u32 {
    let lo = w & 0xFF;
    if w == lo * 0x0101010101010101 {
        return 0x0F00E400 | movi_imm(lo);
    }
    let mut m: u64 = 0;
    let mut mask = true;
    for k in 0..8u64 {
        let x = w >> 8 * k & 0xFF;
        mask = mask && (x == 0 || x == 0xFF);
        m |= (x & 1) << k;
    }
    if mask {
        return 0x2F00E400 | movi_imm(m);
    }
    let w32 = w & 0xFFFFFFFF;
    if w == (w32 << 32 | w32) {
        for p in 0..4u64 {
            if (w32 & ~(0xFFu64 << 8 * p)) == 0 {
                return 0x0F000400 | p as u32 * 2 << 12 | movi_imm(w32 >> 8 * p);
            }
        }
    }
    let w16 = w & 0xFFFF;
    if w == w16 * 0x0001000100010001 {
        for p in 0..2u64 {
            if (w16 & ~(0xFFu64 << 8 * p)) == 0 {
                return 0x0F008400 | p as u32 * 2 << 12 | movi_imm(w16 >> 8 * p);
            }
        }
    }
    return NONE;
}

// MOVI's imm8 `k` in its fields: abc (bits 18..16) and defgh (bits 9..5).
const fn movi_imm(k: u64) u32 {
    return (k as u32 >> 5 & 7) << 16 | (k as u32 & 31) << 5;
}

// Whether reduction `c` of a vector of type `vt` into type `ty` has a form in v registers (`Gen::reduce_reg`):
// a vector of 8 or 16 bytes of integer lanes, the result of the lanes' width; an `and`, `or`, `xor`, a
// sum, or a minimum or maximum of lanes below 8 bytes (of 8-byte ones, a sum of two).
const fn reduce_in_reg(c: u8, vt: u8, ty: u8) bool {
    let lt = lane_type(vt);
    if in_vreg(vt) && is_float(lt) && ty == lt {
        let fl_op = c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_MUL_TREE || c == core::SIMD_REDUCE_MIN_NUM || c == core::SIMD_REDUCE_MAX_NUM || c == core::SIMD_REDUCE_MINIMUM || c == core::SIMD_REDUCE_MAXIMUM;
        return fl_op && type_bytes(vt, 8) / type_bytes(lt, 8) <= 4;
    }
    if !in_vreg(vt) || is_float(lt) || type_bytes(ty, 8) != type_bytes(lt, 8) {
        return false;
    }
    let eb = type_bytes(lt, 8);
    let n = type_bytes(vt, 8) / eb;
    return c == core::SIMD_REDUCE_AND || c == core::SIMD_REDUCE_OR || c == core::SIMD_REDUCE_XOR || (c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX) && !(eb == 8 && n != 2);
}

// Whether an LDP or STP of two q registers reaches offset `off`: a multiple of 16 within its signed 7-bit
// immediate.
const fn qpair_fits(off: i64) bool {
    return off % 16 == 0 && off >= -1024 && off <= 1008;
}

// Whether an LDP or STP of two x registers reaches offset `off`: a multiple of 8 within its signed 7-bit
// immediate.
const fn xpair_fits(off: i64) bool {
    return off % 8 == 0 && off >= -512 && off <= 504;
}

// Pair `j` of the callee-saved pairs whose lower registers are `xs` then `vs`: its access size and lower
// register.
const fn pair_at(xs: &Vector<u32>, vs: &Vector<u32>, j: u32) (u32, u32) {
    let nx = xs.len() as u32;
    return if j < nx {
        (a::M_X, xs[j as usize])
    } else {
        (a::M_VD, vs[(j - nx) as usize])
    };
}

// Tick thunk `nm` (`place::tick_calls`), global and hidden, in the cold text: under a frame record it saves
// x0..x15 and, unless `gp_only`, q0..q31 (128 or 640 bytes, plus a 16-byte result slot when calling two
// callees), calls `callees` in turn, puts the last result in w16 (and the first result in w17 when calling
// two callees) and restores them, so its callers lose x16, x17 and x30 alone (plus q0..q31 when `gp_only`).
fn tick_thunk(o: &mut ob::Obj, elf: bool, cold: str, nm: str, callees: []str, gp_only: bool) {
    let k = o.sym(nm);
    let both = callees.len() > 1;
    let save_bytes: u32 = ast::pick(gp_only, 128u32, 640u32);
    let room = save_bytes + ast::pick(both || elf, 16u32, 0u32);
    let r0_off = save_bytes + ast::pick(elf, 8u32, 0u32);
    let mut ws = Vector::<u32>::new();
    let mut rl = Vector::<CRel>::new();
    ws.push(a::ldstp(a::M_X, false, 3, a::FP, a::LR, a::SP, -16));
    ws.push(a::mov_sp(a::FP, a::SP));
    ws.push(a::sub_imm(true, a::SP, a::SP, room));
    for q in 0..8u32 {
        ws.push(a::ldstp(a::M_X, false, 2, 2 * q, 2 * q + 1, a::SP, 16 * q as i32));
    }
    if elf {
        ws.push(a::ldst_uimm(a::M_X, false, 18, a::SP, save_bytes));
    }
    if !gp_only {
        for q in 0..16u32 {
            ws.push(a::ldstp(a::M_VQ, false, 2, 2 * q, 2 * q + 1, a::SP, 128 + 32 * q as i32));
        }
    }
    for c in 0..callees.len() {
        rl.push(CRel { at: ws.len() as u32, kind: a::R_BRANCH26, sym: o.sym(callees[c]), addend: 0 });
        ws.push(a::bl(0));
        if both && c == 0 {
            ws.push(a::ldst_uimm(a::M_W, false, 0, a::SP, r0_off));
        }
    }
    ws.push(a::mov_reg(false, a::IP0, 0));
    if both {
        ws.push(a::ldst_uimm(a::M_W, true, a::IP1, a::SP, r0_off));
    }
    if !gp_only {
        for q in 0..16u32 {
            ws.push(a::ldstp(a::M_VQ, true, 2, 2 * q, 2 * q + 1, a::SP, 128 + 32 * q as i32));
        }
    }
    if elf {
        ws.push(a::ldst_uimm(a::M_X, true, 18, a::SP, save_bytes));
    }
    for q in 0..8u32 {
        ws.push(a::ldstp(a::M_X, true, 2, 2 * q, 2 * q + 1, a::SP, 16 * q as i32));
    }
    ws.push(a::mov_sp(a::SP, a::FP));
    ws.push(a::ldstp(a::M_X, true, 1, a::FP, a::LR, a::SP, 16));
    ws.push(a::RET);
    let named = o.named(cold, true);
    let sec = ast::pick(named == ob::NOSEC, ob::S_TEXT, named);
    let size = 4 * ws.len() as u32;
    let at = o.define(k, sec, 2, size, ob::SF_FUNC | ob::SF_GLOBAL | ob::SF_HIDDEN);
    o.put_words(sec, &ws);
    for q in 0..rl.len() {
        o.reloc(sec, rl[q].kind, at as u32 + 4 * rl[q].at, rl[q].sym, rl[q].addend);
    }
    if elf {
        let none = Vector::<u32>::new();
        frame_rules(o, k, size, &none, &none);
    } else {
        o.frames.push(ob::OFrame { sym: k, size: size, cfi_at: 0, cfi_len: 0, compact: 0x04000000, off: 0 });
    }
}

// The unwind rules of function `sym` (`size` bytes) for `.eh_frame`. The prologue stores the callee-saved
// pairs whose lower registers are `xs` and `vs` (16 bytes each below x29, the lower register 8 bytes
// higher) and the frame record above them (x29 at CFA - 16, x30 at CFA - 8): its first store moves sp
// past all of them (the CFA is sp + their bytes), the record's store is the last, then `add x29` (the CFA
// is x29 + 16). The common entry's code alignment is 4 bytes and its data alignment -8.
fn frame_rules(o: &mut ob::Obj, sym: u32, size: u32, xs: &Vector<u32>, vs: &Vector<u32>) {
    let c0 = o.cfi.len() as u32;
    let nx = xs.len() as u32;
    let npush = nx + vs.len() as u32;
    o.cfi.push(0x40 | 1);
    o.cfi.push(0x0E);
    ob::uleb(&mut o.cfi, 16 + 16 * npush);
    if npush != 0 {
        o.cfi.push(0x40 | npush as u8);
    }
    o.cfi.push(0x80 | a::FP as u8);
    o.cfi.push(2);
    o.cfi.push(0x80 | a::LR as u8);
    o.cfi.push(1);
    pair_rules(o, xs, vs);
    // DW_CFA_def_cfa x29, 16.
    o.cfi.push(0x40 | 1);
    o.cfi.push(0x0C);
    o.cfi.push(a::FP as u8);
    o.cfi.push(16);
    o.frames.push(ob::OFrame { sym: sym, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0, compact: 0 });
}

// The rules of the callee-saved pairs below the frame record (their lower registers `xs` and `vs`): pair q
// stores its lower register at CFA - 24 - 16 q, its upper one 8 bytes below; the DWARF numbers of v0..v31
// are 64..95 (DW_CFA_offset_extended).
fn pair_rules(o: &mut ob::Obj, xs: &Vector<u32>, vs: &Vector<u32>) {
    let nx = xs.len() as u32;
    for k in 0..nx + vs.len() as u32 {
        let lo = if k < nx {
            xs[k as usize]
        } else {
            64 + vs[(k - nx) as usize]
        };
        o.cfi.push(0x05);
        ob::uleb(&mut o.cfi, lo);
        ob::uleb(&mut o.cfi, 3 + 2 * k);
        o.cfi.push(0x05);
        ob::uleb(&mut o.cfi, lo + 1);
        ob::uleb(&mut o.cfi, 4 + 2 * k);
    }
}

// Append a Mach-O compact unwind range `[off_w * 4, (off_w + len_w) * 4)`, coalescing with the
// preceding range when contiguous and identical in encoding.
fn push_cu_span(o: &mut ob::Obj, sym: u32, off_w: u32, len_w: u32, compact: u32) {
    if len_w == 0 {
        return;
    }
    let off = off_w * 4;
    let sz = len_w * 4;
    let n = o.frames.len();
    if n != 0 {
        let prev = o.frames[n - 1];
        if prev.sym == sym && prev.compact == compact && prev.off + prev.size == off {
            o.frames.index_mut(n - 1).size += sz;
            return;
        }
    }
    o.frames.push(ob::OFrame { sym: sym, size: sz, cfi_at: 0, cfi_len: 0, compact: compact, off: off });
}

fn emit_stub_cu_spans(
    o: &mut ob::Obj,
    sym: u32,
    pl: u32,
    pro_fp_w: u32,
    warm_enc: u32,
    enc: u32,
    stub_spans: &Vector<u64>,
) {
    for q in 0..stub_spans.len() {
        let sp = stub_spans[q];
        let off_w = pl + (sp >> 32) as u32;
        let len_w = (sp >> 8 & 0xFFFFFF) as u32;
        let kind = sp & 0xFF;
        if kind == 0 {
            push_cu_span(o, sym, off_w, len_w, warm_enc);
        } else if kind == 1 {
            let w0 = pro_fp_w.min(len_w);
            push_cu_span(o, sym, off_w, w0, warm_enc);
            push_cu_span(o, sym, off_w + w0, len_w - w0, enc);
        } else if kind == 2 {
            let c0 = ast::pick(len_w > 1, len_w - 1, 0u32);
            push_cu_span(o, sym, off_w, c0, enc);
            push_cu_span(o, sym, off_w + c0, len_w - c0, warm_enc);
        } else {
            push_cu_span(o, sym, off_w, len_w, enc);
        }
    }
}

fn cfa_adv(cfi: &mut Vector<u8>, cur_w: &mut u32, target_w: u32) {
    if target_w <= *cur_w {
        return;
    }
    let d = target_w - *cur_w;
    if d < 64 {
        cfi.push((0x40 | d) as u8);
    } else {
        cfi.push(0x04);
        ob::w32(cfi, d);
    }
    *cur_w = target_w;
}

fn emit_sw_warm_cfa(o: &mut ob::Obj, total: u32, xs: &Vector<u32>, vs: &Vector<u32>) {
    o.cfi.push(0x0C);
    o.cfi.push(a::SP as u8);
    ob::uleb(&mut o.cfi, total);
    o.cfi.push(0x08);
    o.cfi.push(a::FP as u8);
    o.cfi.push(0x08);
    o.cfi.push(a::LR as u8);
    let nx = xs.len() as u32;
    for k in 0..nx + vs.len() as u32 {
        let lo = if k < nx {
            xs[k as usize]
        } else {
            64 + vs[(k - nx) as usize]
        };
        o.cfi.push(0x08);
        ob::uleb(&mut o.cfi, lo);
        o.cfi.push(0x08);
        ob::uleb(&mut o.cfi, lo + 1);
    }
}

fn emit_sw_framed_cfa(o: &mut ob::Obj, xs: &Vector<u32>, vs: &Vector<u32>) {
    o.cfi.push(0x0C);
    o.cfi.push(a::FP as u8);
    o.cfi.push(16);
    o.cfi.push(0x80 | a::FP as u8);
    o.cfi.push(2);
    o.cfi.push(0x80 | a::LR as u8);
    o.cfi.push(1);
    pair_rules(o, xs, vs);
}

fn emit_sw_pro_cfa(
    o: &mut ob::Obj,
    cur_w: &mut u32,
    start_w: u32,
    pro_fp_w: u32,
    total: u32,
    xs: &Vector<u32>,
    vs: &Vector<u32>,
) {
    if total == 0 {
        let npush = (xs.len() + vs.len()) as u32;
        cfa_adv(&mut o.cfi, cur_w, start_w + 1);
        o.cfi.push(0x0E);
        ob::uleb(&mut o.cfi, 16 + 16 * npush);
        if npush != 0 {
            cfa_adv(&mut o.cfi, cur_w, start_w + 1 + npush);
        }
        o.cfi.push(0x80 | a::FP as u8);
        o.cfi.push(2);
        o.cfi.push(0x80 | a::LR as u8);
        o.cfi.push(1);
        pair_rules(o, xs, vs);
        cfa_adv(&mut o.cfi, cur_w, start_w + pro_fp_w);
        o.cfi.push(0x0C);
        o.cfi.push(a::FP as u8);
        o.cfi.push(16);
    } else {
        cfa_adv(&mut o.cfi, cur_w, start_w + pro_fp_w);
        emit_sw_framed_cfa(o, xs, vs);
    }
}

// The unwind rules of an outlined epilogue stub `__sc_out.epi.*` for `.eh_frame`: the caller's frame
// is already active at offset 0.
fn epi_stub_rules(o: &mut ob::Obj, sym: u32, size: u32, leaf: bool, xs: &Vector<u32>, vs: &Vector<u32>, local: u32) {
    let c0 = o.cfi.len() as u32;
    if !leaf {
        emit_sw_framed_cfa(o, xs, vs);
    } else {
        let nx = xs.len() as u32;
        let npush = nx + vs.len() as u32;
        if 16 * npush + local != 0 {
            o.cfi.push(0x0E);
            ob::uleb(&mut o.cfi, 16 * npush + local);
        }
        for k in 0..npush {
            let lo = if k < nx {
                xs[k as usize]
            } else {
                64 + vs[(k - nx) as usize]
            };
            o.cfi.push(0x05);
            ob::uleb(&mut o.cfi, lo);
            ob::uleb(&mut o.cfi, 2 * k + 1);
            o.cfi.push(0x05);
            ob::uleb(&mut o.cfi, lo + 1);
            ob::uleb(&mut o.cfi, 2 * k + 2);
        }
    }
    o.frames.push(ob::OFrame { sym: sym, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0, compact: 0, off: 0 });
}

// The unwind rules of shrink-wrapped function `sym` (`size` bytes) for `.eh_frame`: the common entry's
// (no frame, or `sp + total` after the `pl`-word warm stack allocation under CSR-only shrink-wrap, with
// RA in x30) to its framed code's first word `pl + ra` (or step-by-step across an inlined prologue),
// then transitions across warm/enter/leave/cold stubs in `stub_spans`.
fn shrink_rules(
    o: &mut ob::Obj,
    sym: u32,
    size: u32,
    pl: u32,
    ra: u32,
    inlined_pro: bool,
    ins_ra: u32,
    pro_fp_w: u32,
    total: u32,
    xs: &Vector<u32>,
    vs: &Vector<u32>,
    stub_spans: &Vector<u64>,
) {
    let c0 = o.cfi.len() as u32;
    let mut cur_w: u32 = 0;
    if pl != 0 {
        cfa_adv(&mut o.cfi, &mut cur_w, pl);
        o.cfi.push(0x0E);
        ob::uleb(&mut o.cfi, total);
    }
    if inlined_pro {
        emit_sw_pro_cfa(o, &mut cur_w, pl + ins_ra, pro_fp_w, total, xs, vs);
    } else {
        cfa_adv(&mut o.cfi, &mut cur_w, pl + ra);
        emit_sw_framed_cfa(o, xs, vs);
    }
    let mut in_framed = true;
    for q in 0..stub_spans.len() {
        let sp = stub_spans[q];
        let off_w = pl + (sp >> 32) as u32;
        let len_w = (sp >> 8 & 0xFFFFFF) as u32;
        let kind = sp & 0xFF;
        if kind == 0 {
            if in_framed {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w);
                emit_sw_warm_cfa(o, total, xs, vs);
                in_framed = false;
            }
        } else if kind == 1 {
            if in_framed {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w);
                emit_sw_warm_cfa(o, total, xs, vs);
            }
            emit_sw_pro_cfa(o, &mut cur_w, off_w, pro_fp_w.min(len_w), total, xs, vs);
            in_framed = true;
        } else if kind == 2 {
            if !in_framed {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w);
                emit_sw_framed_cfa(o, xs, vs);
            }
            if len_w > 1 {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w + len_w - 1);
            } else {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w);
            }
            emit_sw_warm_cfa(o, total, xs, vs);
            in_framed = false;
        } else if !in_framed {
            cfa_adv(&mut o.cfi, &mut cur_w, off_w);
            emit_sw_framed_cfa(o, xs, vs);
            in_framed = true;
        }
    }
    o.frames.push(ob::OFrame { sym: sym, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0, compact: 0, off: 0 });
}

fn emit_per_csr_cold_same(o: &mut ob::Obj, xs: &Vector<u32>, vs: &Vector<u32>, w_np: u32) {
    let nx = xs.len() as u32;
    let np = nx + vs.len() as u32;
    for k in w_np..np {
        let lo = if k < nx {
            xs[k as usize]
        } else {
            64 + vs[(k - nx) as usize]
        };
        o.cfi.push(0x08);
        ob::uleb(&mut o.cfi, lo);
        o.cfi.push(0x08);
        ob::uleb(&mut o.cfi, lo + 1);
    }
}

fn emit_per_csr_cold_save(o: &mut ob::Obj, xs: &Vector<u32>, vs: &Vector<u32>, w_np: u32) {
    let nx = xs.len() as u32;
    let np = nx + vs.len() as u32;
    for k in w_np..np {
        let lo = if k < nx {
            xs[k as usize]
        } else {
            64 + vs[(k - nx) as usize]
        };
        o.cfi.push(0x05);
        ob::uleb(&mut o.cfi, lo);
        ob::uleb(&mut o.cfi, 3 + 2 * k);
        o.cfi.push(0x05);
        ob::uleb(&mut o.cfi, lo + 1);
        ob::uleb(&mut o.cfi, 4 + 2 * k);
    }
}

// The unwind rules of a per-CSR shrink-wrapped function `sym` (`size` bytes) for `.eh_frame`:
// prologue saves `fp`/`lr` and `w_np` warm pairs (CFA = x29 + 16), then at `pl + ra` (or step-by-step
// across an inlined `pro_csr`) the remaining `w_np..np` cold pairs are saved below them, with exact
// warm/cold transitions across `stub_spans`.
fn per_csr_rules(
    o: &mut ob::Obj,
    sym: u32,
    size: u32,
    pl: u32,
    ra: u32,
    inlined_pro: bool,
    ins_ra: u32,
    top: u32,
    xs: &Vector<u32>,
    vs: &Vector<u32>,
    w_np: u32,
    stub_spans: &Vector<u64>,
) {
    let c0 = o.cfi.len() as u32;
    let nx = xs.len() as u32;
    let np = nx + vs.len() as u32;
    let mut cur_w: u32 = 0;
    cfa_adv(&mut o.cfi, &mut cur_w, 1);
    o.cfi.push(0x0E);
    ob::uleb(&mut o.cfi, top);
    cfa_adv(&mut o.cfi, &mut cur_w, 2);
    o.cfi.push(0x80 | a::FP as u8);
    o.cfi.push(2);
    o.cfi.push(0x80 | a::LR as u8);
    o.cfi.push(1);
    cfa_adv(&mut o.cfi, &mut cur_w, 3);
    o.cfi.push(0x0C);
    o.cfi.push(a::FP as u8);
    o.cfi.push(16);
    if w_np != 0 {
        cfa_adv(&mut o.cfi, &mut cur_w, 3 + w_np);
        for k in 0..w_np {
            let lo = if k < nx {
                xs[k as usize]
            } else {
                64 + vs[(k - nx) as usize]
            };
            o.cfi.push(0x05);
            ob::uleb(&mut o.cfi, lo);
            ob::uleb(&mut o.cfi, 3 + 2 * k);
            o.cfi.push(0x05);
            ob::uleb(&mut o.cfi, lo + 1);
            ob::uleb(&mut o.cfi, 4 + 2 * k);
        }
    }
    if inlined_pro {
        for k in w_np..np {
            cfa_adv(&mut o.cfi, &mut cur_w, pl + ins_ra + (k - w_np) + 1);
            let lo = if k < nx {
                xs[k as usize]
            } else {
                64 + vs[(k - nx) as usize]
            };
            o.cfi.push(0x05);
            ob::uleb(&mut o.cfi, lo);
            ob::uleb(&mut o.cfi, 3 + 2 * k);
            o.cfi.push(0x05);
            ob::uleb(&mut o.cfi, lo + 1);
            ob::uleb(&mut o.cfi, 4 + 2 * k);
        }
    } else {
        cfa_adv(&mut o.cfi, &mut cur_w, pl + ra);
        emit_per_csr_cold_save(o, xs, vs, w_np);
    }
    let mut in_cold = true;
    for q in 0..stub_spans.len() {
        let sp = stub_spans[q];
        let off_w = pl + (sp >> 32) as u32;
        let len_w = (sp >> 8 & 0xFFFFFF) as u32;
        let kind = sp & 0xFF;
        if kind == 0 {
            if in_cold {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w);
                emit_per_csr_cold_same(o, xs, vs, w_np);
                in_cold = false;
            }
        } else if kind == 1 {
            if in_cold {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w);
                emit_per_csr_cold_same(o, xs, vs, w_np);
            }
            for k in w_np..np {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w + (k - w_np) + 1);
                let lo = if k < nx {
                    xs[k as usize]
                } else {
                    64 + vs[(k - nx) as usize]
                };
                o.cfi.push(0x05);
                ob::uleb(&mut o.cfi, lo);
                ob::uleb(&mut o.cfi, 3 + 2 * k);
                o.cfi.push(0x05);
                ob::uleb(&mut o.cfi, lo + 1);
                ob::uleb(&mut o.cfi, 4 + 2 * k);
            }
            in_cold = true;
        } else if kind == 2 {
            if !in_cold {
                cfa_adv(&mut o.cfi, &mut cur_w, off_w);
                emit_per_csr_cold_save(o, xs, vs, w_np);
            }
            cfa_adv(&mut o.cfi, &mut cur_w, off_w + ast::pick(len_w > 1, len_w - 1, 0u32));
            emit_per_csr_cold_same(o, xs, vs, w_np);
            in_cold = false;
        } else if !in_cold {
            cfa_adv(&mut o.cfi, &mut cur_w, off_w);
            emit_per_csr_cold_save(o, xs, vs, w_np);
            in_cold = true;
        }
    }
    o.frames.push(ob::OFrame { sym: sym, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0, compact: 0, off: 0 });
}

// Whether a word of `code[from..to]` may write x16 (or is a call, branch, barrier, or undecoded op).
const fn writes_x16(code: &Vector<u32>, from: usize, to: usize) bool {
    let x16 = 1u64 << a::IP0 as u64;
    for k in from..to {
        let mi = mir::decode_minst(code[k], 0, false);
        if (mi.fl & (mir::MF_CALL | mir::MF_BRANCH | mir::MF_VOL)) != 0 || mi.op == mir::MO_OTHER || (mi.wr & x16) != 0 {
            return true;
        }
    }
    return false;
}

// Whether a word of `code[from..to]` reads or writes `r`, or may write x16.
const fn touches_r_or_x16(code: &Vector<u32>, from: usize, to: usize, r: u8) bool {
    let x16 = 1u64 << a::IP0 as u64;
    let rbit = 1u64 << r as u64;
    for k in from..to {
        let mi = mir::decode_minst(code[k], 0, false);
        if (mi.fl & (mir::MF_CALL | mir::MF_BRANCH | mir::MF_VOL)) != 0 || mi.op == mir::MO_OTHER || (mi.wr & x16) != 0 || ((mi.rd | mi.wr) & rbit) != 0 {
            return true;
        }
    }
    return false;
}

fn leaf_rules(o: &mut ob::Obj, sym: u32, size: u32, xs: &Vector<u32>, vs: &Vector<u32>, pl: u32, local: u32) {
    let c0 = o.cfi.len() as u32;
    let nx = xs.len() as u32;
    let npush = nx + vs.len() as u32;
    if npush != 0 {
        // The first store moves sp past every pair; the others follow, one word each.
        o.cfi.push(0x40 | 1);
        o.cfi.push(0x0E);
        ob::uleb(&mut o.cfi, 16 * npush);
        if npush > 1 {
            o.cfi.push((0x40 | npush - 1) as u8);
        }
    }
    for k in 0..npush {
        // The pairs' DWARF numbers: x registers as they are, v0..v31 at 64..95.
        let lo = if k < nx {
            xs[k as usize]
        } else {
            64 + vs[(k - nx) as usize]
        };
        o.cfi.push(0x05);
        ob::uleb(&mut o.cfi, lo);
        ob::uleb(&mut o.cfi, 2 * k + 1);
        o.cfi.push(0x05);
        ob::uleb(&mut o.cfi, lo + 1);
        ob::uleb(&mut o.cfi, 2 * k + 2);
    }
    if local != 0 {
        let d = pl - npush;
        if d < 64 {
            o.cfi.push((0x40 | d) as u8);
        } else {
            o.cfi.push(0x02);
            o.cfi.push(d as u8);
        }
        o.cfi.push(0x0E);
        ob::uleb(&mut o.cfi, 16 * npush + local);
    }
    o.frames.push(ob::OFrame { sym: sym, size: size, cfi_at: c0, cfi_len: o.cfi.len() as u32 - c0, compact: 0 });
}

// ---- Vectors ----
//
// A vector lives in its slot. An element-wise operation NEON has runs 16 bytes at a time (8 for a vector
// of 8 bytes) in v30 and v31; any other runs lane by lane on temporaries: an integer lane zero-extended,
// or sign-extended for a signed rule, to 64 bits, a float lane in a v register. Mask results gather one
// bit per lane; a lane that traps sets a failure register tested after the lanes.

// The load kind of a lane of `lt`: a float into a v register; an integer zero-extended, or sign-extended
// (`sg`), to 64 bits; with `raw` any lane's bits into an x register.
const fn lane_ld(lt: u8, sg: bool, raw: bool) u32 {
    let n = type_bytes(lt, 8);
    if is_float(lt) && !raw {
        return mkind(lt, true);
    }
    if n == 8 {
        return a::M_X;
    }
    if sg && n == 1 {
        return a::M_SB;
    }
    if sg && n == 2 {
        return a::M_SH;
    }
    if sg {
        return a::M_SW;
    }
    return size_kind(n);
}

// The store kind of a lane of `lt`: from a v register for a float, else (or with `raw`) the low bytes of
// an x register.
const fn lane_st(lt: u8, raw: bool) u32 {
    if is_float(lt) && !raw {
        return mkind(lt, false);
    }
    return size_kind(type_bytes(lt, 8));
}

// The NEON size field of integer lanes of `eb` bytes.
// The long form `opc` (bits 12 to 15: SMULL 0xC000, SMLAL 0x8000, SMLSL 0xA000) of widening product `t`
// (`O_VMULW`): its operands' lane size, U for unsigned, Q (the `2` form) for their high lanes.
const fn mull_word(t: Inst, opc: u32) u32 {
    return 0x0E200000u32 | opc | a::on((t.aux & MULW_SIGNED) == 0, 1u32 << 29) | a::on(
        (t.aux & MULW_HIGH) != 0,
        1u32 << 30,
    ) | vsize(type_bytes(lane_type(t.ty), 8) / 2) << 22;
}

const fn vsize(eb: u32) u32 {
    return eb.trailing_zeros() as u32;
}

// The NEON instruction (registers 0) of conversion `op` of lanes of `fl` into lanes of `tl`, NONE without
// one: an integer to a float of its width (SCVTF, UCVTF) and back (FCVTZS, FCVTZU: toward zero, saturating,
// NaN to 0, as the scalar conversions), an integer to twice its width (SSHLL, USHLL by 0) or half (XTN), a
// float to twice its width (FCVTL) or half (FCVTN).
const fn neon_conv(op: u8, fl: u8, tl: u8) u32 {
    let fb = type_bytes(fl, 8);
    let tb = type_bytes(tl, 8);
    let fi = !is_float(fl);
    let ti = !is_float(tl);
    if (op == O_SEXT || op == O_ZEXT) && fi && ti && tb == 2 * fb {
        return 0x0F00A400 | a::on(op == O_ZEXT, 1u32 << 29) | fb * 8 << 16;
    }
    if op == O_TRUNC && fi && ti && fb == 2 * tb {
        return a::v2op(false, 0x12, vsize(tb), 0, 0);
    }
    if (op == O_SITOFP || op == O_UITOFP) && fi && !ti && fb == tb {
        return a::v2op(false, 0x1D | a::on(op == O_UITOFP, 0x20), (tb == 8) as u32, 0, 0);
    }
    if (op == O_FPTOSI || op == O_FPTOUI) && !fi && ti && fb == tb {
        return a::v2op(false, 0x1B | a::on(op == O_FPTOUI, 0x20), 2 | (fb == 8) as u32, 0, 0);
    }
    if op == O_FPEXT && fl == T_F32 && tl == T_F64 {
        return a::v2op(false, 0x17, 1, 0, 0);
    }
    if op == O_FPTRUNC && fl == T_F64 && tl == T_F32 {
        return a::v2op(false, 0x16, 1, 0, 0);
    }
    return NONE;
}

// The NEON instruction (8 bytes, registers 0) of element-wise LIR operation `op` on lanes of `lt`, NONE
// without one; `un` set for one operand.
const fn neon_of_op(op: u8, lt: u8, un: &mut bool) u32 {
    let eb = type_bytes(lt, 8);
    let s = vsize(eb);
    let sz = (lt == T_F64) as u32;
    *un = op == O_NOT || op == O_NEG || op == O_FNEG || op == O_FSQRT;
    if op == O_ADD {
        return a::v3op(false, a::V3_ADD, s, 0, 0, 0);
    }
    if op == O_SUB {
        return a::v3op(false, a::V3_SUB, s, 0, 0, 0);
    }
    if op == O_MUL && eb < 8 {
        return a::v3op(false, a::V3_MUL, s, 0, 0, 0);
    }
    if op == O_SHL {
        // USHL: each lane by its amount's low byte.
        return 0x2E204400 | s << 22;
    }
    if op == O_AND {
        return a::v3op(false, a::V3_AND, 0, 0, 0, 0);
    }
    if op == O_OR {
        return a::v3op(false, a::V3_AND, 2, 0, 0, 0);
    }
    if op == O_XOR {
        return a::v3op(false, a::V3_EOR, 0, 0, 0, 0);
    }
    if op == O_NOT {
        return a::v2op(false, a::V2_NOT, 0, 0, 0);
    }
    if op == O_NEG {
        return a::v2op(false, a::V2_NEG, s, 0, 0);
    }
    if op == O_FADD {
        return a::v3op(false, a::V3_FADD, sz, 0, 0, 0);
    }
    if op == O_FSUB {
        return a::v3op(false, a::V3_FSUB, 2 | sz, 0, 0, 0);
    }
    if op == O_FMUL {
        return a::v3op(false, a::V3_FMUL, sz, 0, 0, 0);
    }
    if op == O_FDIV {
        return a::v3op(false, a::V3_FDIV, sz, 0, 0, 0);
    }
    if op == O_FNEG {
        return a::v2op(false, a::V2_FNEG, 2 | sz, 0, 0);
    }
    if op == O_FSQRT {
        return a::v2op(false, a::V2_FSQRT, 2 | sz, 0, 0);
    }
    return NONE;
}

// The NEON compare (as `neon_of_op`) of `O_VCMP` condition `c` on lanes of `lt`, and whether it takes the
// operands swapped (the less-than conditions); `ne` and `une` are `eq`'s and `oeq`'s, NOT after.
const fn neon_cmp(c: u16, lt: u8) (u32, bool) {
    if is_float(lt) {
        let sz = (lt == T_F64) as u32;
        if c == C_OEQ || c == C_UNE {
            return (a::v3op(false, 0x1C, sz, 0, 0, 0), false);
        }
        // FCMGE size 0|sz, FCMGT size 2|sz.
        let size = if c == C_OGE || c == C_OLE {
            sz
        } else {
            2 | sz
        };
        return (a::v3op(false, 0x3C, size, 0, 0, 0), c == C_OLT || c == C_OLE);
    }
    let s = vsize(type_bytes(lt, 8));
    if c == C_EQ || c == C_NE {
        return (a::v3op(false, 0x31, s, 0, 0, 0), false);
    }
    // CMGT 0x06, CMGE 0x07, CMHI 0x26, CMHS 0x27.
    let u = c >= C_ULT;
    let ge = c == C_SGE || c == C_SLE || c == C_UGE || c == C_ULE;
    let op = a::on(u, 0x20) | 0x06 | ge as u32;
    return (a::v3op(false, op, s, 0, 0, 0), c == C_SLT || c == C_SLE || c == C_ULT || c == C_ULE);
}

// The NEON instruction (as `neon_of_op`) of lane rule `c` (a `SIMD_*` code) on lanes of `lt`, signed `sg`,
// a float min or max as C's (`num`: VOP_NUM); `un` set for one operand, `fma` for an accumulation into
// operand 2.
const fn neon_of_simd(c: u8, lt: u8, sg: bool, num: bool, un: &mut bool, fma: &mut bool) u32 {
    let eb = type_bytes(lt, 8);
    let s = vsize(eb);
    let sz = (lt == T_F64) as u32;
    *un = false;
    *fma = false;
    if is_float(lt) {
        // min and max keep a signaling NaN's bits, which the vector instructions quiet: lanes; C's (`num`)
        // are the instructions, as the scalar call.
        if num && (c == core::SIMD_MIN || c == core::SIMD_MAX) {
            return a::v3op(false, a::V3_FMAXNM, (c == core::SIMD_MIN) as u32 * 2 | sz, 0, 0, 0);
        }
        if c == core::SIMD_FMA {
            *fma = true;
            return a::v3op(false, a::V3_FMLA, sz, 0, 0, 0);
        }
        *un = true;
        if c == core::SIMD_ABS {
            return a::v2op(false, a::V2_FABS, 2 | sz, 0, 0);
        }
        if c == core::SIMD_SQRT {
            return a::v2op(false, a::V2_FSQRT, 2 | sz, 0, 0);
        }
        if c == core::SIMD_CEIL {
            return a::v2op(false, a::V2_FRINTP, 2 | sz, 0, 0);
        }
        if c == core::SIMD_FLOOR {
            return a::v2op(false, a::V2_FRINTM, sz, 0, 0);
        }
        if c == core::SIMD_TRUNC {
            return a::v2op(false, a::V2_FRINTZ, 2 | sz, 0, 0);
        }
        if c == core::SIMD_ROUND_EVEN {
            // C's `round` (`num`): halfway away from zero.
            return a::v2op(false, ast::pick(num, a::V2_FRINTA, a::V2_FRINTN), sz, 0, 0);
        }
        return NONE;
    }
    if c == core::SIMD_WRAP_ADD {
        return a::v3op(false, a::V3_ADD, s, 0, 0, 0);
    }
    if c == core::SIMD_WRAP_SUB {
        return a::v3op(false, a::V3_SUB, s, 0, 0, 0);
    }
    if c == core::SIMD_WRAP_MUL && eb < 8 {
        return a::v3op(false, a::V3_MUL, s, 0, 0, 0);
    }
    if c == core::SIMD_SAT_ADD || c == core::SIMD_SAT_SUB {
        // UQADD, SQADD, UQSUB or SQSUB.
        let opc: u32 = ast::pick(c == core::SIMD_SAT_ADD, 0x01, 0x05);
        return a::v3(false, !sg, s, opc, 0, 0, 0);
    }
    if c == core::SIMD_MIN && eb < 8 {
        return a::v3op(false, ast::pick(sg, a::V3_SMIN, a::V3_UMIN), s, 0, 0, 0);
    }
    if c == core::SIMD_MAX && eb < 8 {
        return a::v3op(false, ast::pick(sg, a::V3_SMAX, a::V3_UMAX), s, 0, 0, 0);
    }
    *un = true;
    if c == core::SIMD_WRAP_NEG {
        return a::v2op(false, a::V2_NEG, s, 0, 0);
    }
    if c == core::SIMD_WRAP_ABS && sg {
        return a::v2op(false, a::V2_ABS, s, 0, 0);
    }
    if c == core::SIMD_POPCNT && eb == 1 {
        return a::v2op(false, a::V2_CNT, 0, 0, 0);
    }
    return NONE;
}

// Whether the lanes of `eb` bytes of bit operation `c` (`SIMD_POPCNT`, `SIMD_CLZ`, `SIMD_BSWAP`) compute
// in v registers (`target::table::Isa.vector_bits`): CNT and UADDLP, CLZ below 8 bytes, REV16, REV32 and
// REV64.
const fn bits_in_reg(c: u8, eb: u32) bool {
    return c == core::SIMD_POPCNT || c == core::SIMD_CLZ && eb < 8 || c == core::SIMD_BSWAP && eb > 1;
}

extend Gen {
    // Vector value `v`'s lane `k` of `eb` bytes: its base register and offset.
    fn lane(self: &mut Self, v: Value, k: u32, eb: u32) (u32, i64) {
        let (b, o) = self.mloc(v);
        return (b, o + (k * eb) as i64);
    }

    // Load lane `k` of vector `v` (lanes of `lt`) into `r` (`lane_ld`'s kinds).
    fn ld_lane(self: &mut Self, r: u8, v: Value, k: u32, lt: u8, sg: bool, raw: bool) {
        let (b, o) = self.lane(v, k, type_bytes(lt, 8));
        self.mem(lane_ld(lt, sg, raw), true, r, b, o);
    }

    // Store `r` as lane `k` (lanes of `lt`) of the vector in the slot at sp + `d`.
    fn st_lane(self: &mut Self, r: u8, d: i64, k: u32, lt: u8, raw: bool) {
        self.mem(lane_st(lt, raw), false, r, a::SP, d + (k * type_bytes(lt, 8)) as i64);
    }

    // NEON instruction `w` (8 bytes, registers 0) over the `nb` bytes (8, or a multiple of 16) of vectors `x`
    // and `y` (VNONE for one operand) into the slot at sp + `d`; with `acc` (not VNONE) the result
    // accumulates into vector `acc`'s lanes.
    fn neon(self: &mut Self, w: u32, d: i64, x: Value, y: Value, acc: Value, nb: u32) {
        let q = nb >= 16;
        let step: u32 = ast::pick(q, 16, 8);
        let m = ast::pick(q, a::M_VQ, a::M_VD);
        let wq = w | a::on(q, 1u32 << 30);
        let r30 = V0 + 30;
        let r31 = V0 + 31;
        let rc = if acc != VNONE {
            self.tmp(true)
        } else {
            r30
        };
        let mut at: u32 = 0;
        while at < nb {
            let (bx, ox) = self.lane(x, at, 1);
            self.mem(m, true, r30, bx, ox);
            if y != VNONE {
                let (by, oy) = self.lane(y, at, 1);
                self.mem(m, true, r31, by, oy);
            }
            if acc != VNONE {
                let (ba, oa) = self.lane(acc, at, 1);
                self.mem(m, true, rc, ba, oa);
            }
            let rm: u32 = if y != VNONE {
                31u32 << 16
            } else {
                0u32
            };
            self.emit(wq | (rc - V0) as u32 | 30u32 << 5 | rm);
            self.mem(m, false, rc, a::SP, d + at as i64);
            at += step;
        }
    }

    // NEON instruction `w` of vector `x` and register v`m` into vector `i`'s register.
    fn neon_reg_m(self: &mut Self, w: u32, i: u32, x: Value, m: u32, nb: u32) {
        let rx = self.vec_use(x, V0 + 30);
        let rd = self.def_step(i);
        self.emit(w | a::on(nb == 16, 1u32 << 30) | (rd - V0) as u32 | (rx - V0) as u32 << 5 | m << 16);
    }

    // Neon instruction `w` (its register fields 0) of one register's width (`nb`, 8 or 16 bytes) on `x`
    // and `y` (VNONE: none), accumulating into a copy of `acc` (VNONE: none), into a register that holds
    // result `i`.
    fn neon_reg(self: &mut Self, w: u32, i: u32, x: Value, y: Value, acc: Value, nb: u32) {
        let wq = w | a::on(nb == 16, 1u32 << 30);
        let rx = self.vec_use(x, V0 + 30);
        let ry = if y != VNONE {
            self.vec_use(y, V0 + 31)
        } else {
            0u8
        };
        // A result written over no operand may take a back edge's parameter register (`def_step`).
        let rd = if acc == VNONE {
            self.def_step(i)
        } else {
            self.vec_def(i)
        };
        if acc != VNONE {
            // The accumulator's copy, which the instruction updates.
            let xa = self.cr.vx(acc);
            let ra = self.cr.va[xa as usize].reg;
            if ra != NOREG {
                if rd != ra {
                    self.emit(a::vmov(nb == 16, rd - V0, ra - V0));
                }
            } else if !self.movi_into(acc, rd) {
                let (base, off) = self.mloc(acc);
                self.mem(mkind(self.cr.vt(acc), true), true, rd, base, off);
            }
        }
        let rm: u32 = if y != VNONE {
            (ry - V0) as u32 << 16
        } else {
            0u32
        };
        self.emit(wq | (rd - V0) as u32 | (rx - V0) as u32 << 5 | rm);
    }

    // Lane-wise comparison `t` into mask `i`: one NEON compare (`neon_cmp`), then NOT for `ne` and `une`; a
    // vector outside a v register compares each lane, CSETM giving its mask.
    fn vcmp(self: &mut Self, i: u32, t: Inst) {
        let vt = self.cr.vt(t.a);
        let lt = lane_type(vt);
        let nb = type_bytes(vt, 8);
        if in_vreg(vt) {
            let (w, swap) = neon_cmp(t.aux, lt);
            if swap {
                self.neon_reg(w, i, t.b, t.a, VNONE, nb);
            } else {
                self.neon_reg(w, i, t.a, t.b, VNONE, nb);
            }
            if t.aux == C_NE || t.aux == C_UNE {
                let rd = self.cr.va[self.cr.vx(i) as usize].reg;
                self.emit(a::v2op(nb == 16, a::V2_NOT, 0, rd - V0, rd - V0));
            }
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let ml = lane_type(mask_type(vt));
        let x = self.tmp(false);
        if is_float(lt) {
            let dd = lt == T_F64;
            let fa = self.tmp(true);
            let fb = self.tmp(true);
            let mut c2: u32 = NONE;
            let cond = fcond(t.aux, &mut c2);
            for k in 0..lanes(vt) {
                self.ld_lane(fa, t.a, k, lt, false, false);
                self.ld_lane(fb, t.b, k, lt, false, false);
                self.emit(a::fcmp(dd, fa - V0, fb - V0));
                self.emit(a::csel(true, 1, 0, x, a::ZR, a::ZR, a::invert(cond)));
                if c2 != NONE {
                    self.emit(a::csel(true, 1, 0, x, x, a::ZR, a::invert(c2)));
                }
                self.st_lane(x, d, k, ml, false);
            }
            return;
        }
        let y = self.tmp(false);
        let sg = signed_cond(t.aux);
        for k in 0..lanes(vt) {
            self.ld_lane(x, t.a, k, lt, sg, false);
            self.ld_lane(y, t.b, k, lt, sg, false);
            self.emit(a::addsub_reg(true, 1, true, a::ZR, x, y, 0, 0));
            self.emit(a::csel(true, 1, 0, x, a::ZR, a::ZR, a::invert(icond(t.aux))));
            self.st_lane(x, d, k, ml, false);
        }
    }

    // Vector constant `t` into a v register for `i`: by one MOVI when a byte repeats, every byte is 0 or all
    // ones, or each 2- or 4-byte lane holds one byte (`movi_of`); by DUP of the narrowest element that
    // repeats through ip0 when one word repeats; else 16 bytes by ADRP and LDR of read-only data
    // (`const_sym`), as clang's constant pool, and 8 through ip0 and FMOV.
    fn wconst_reg(self: &mut Self, i: u32, t: Inst) {
        let b = self.cr.b();
        let q = type_bytes(t.ty, 8) == 16;
        let w0 = b.words[t.a as usize];
        let w1 = if q {
            b.words[t.a as usize + 1]
        } else {
            w0
        };
        let rd = self.vec_def(i) - V0;
        let mv = if w0 == w1 {
            movi_of(w0)
        } else {
            NONE
        };
        if mv != NONE {
            self.emit(mv | a::on(q, 1u32 << 30) | rd as u32);
            return;
        }
        // The narrowest element that repeats through the words: DUP Vd.8H, 4S or 2D (2S, 4H of 8 bytes).
        let e: u32 = if w0 != w1 || w0 >> 32 != (w0 & 0xFFFFFFFF) {
            8
        } else if (w0 >> 16 & 0xFFFF) != (w0 & 0xFFFF) {
            4
        } else {
            2
        };
        if w0 == w1 && (q || e < 8) {
            // A 32-bit move builds the low 4 bytes; DUP reads the element's bytes alone.
            self.mov_imm(a::IP0 as u8, w0 & ast::pick(e == 2, 0xFFFF, u64::MAX), e == 8);
            self.emit(0x0E000C00 | a::on(q, 1u32 << 30) | e << 16 | a::IP0 << 5 | rd as u32);
            return;
        }
        if q {
            let k = self.cr.const_sym("__sc_k.", [w0, w1]);
            self.reloc(a::R_PAGE21, k, 0);
            self.emit(a::adr(true, a::IP1, 0));
            self.reloc(a::R_PAGEOFF12, k, 0);
            self.emit(a::ldst_uimm(a::M_VQ, true, rd, a::IP1, 0));
            return;
        }
        self.mov_imm(a::IP0 as u8, w0, true);
        self.emit(a::fmov_gv(true, true, rd, a::IP0 as u8));
    }

    const fn tbl_swizzle(self: &Self, t: Inst) bool {
        return tbl_swizzle_of(self.cr.b(), t);
    }

    // Vector `v` in a register: a load folded into its reader (`lv::FOLD_LD3`) loads into `scratch`.
    fn operand_in(self: &mut Self, v: Value, scratch: u8) u8 {
        if (v & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[v as usize] && self.cr.b().insts[v as usize].op == O_LOAD {
            let l = self.cr.b().insts[v as usize];
            let (base, off) = self.addr(l.a, l.c as i32);
            self.mem(mkind(l.ty, true), true, scratch, base, off);
            return scratch;
        }
        return self.vec_use(v, scratch);
    }

    // Whether vector register `r` may take a part of `ld3`'s group: scratch v30 and v31, or an allocatable
    // one the instruction does not use whose value, if any, may move to its home.
    const fn ld3_free(self: &Self, r: u8) bool {
        if r == V0 + 30 || r == V0 + 31 {
            return true;
        }
        let x = self.cr.owner[r as usize];
        return (valloc() & ~(self.cr.lock | self.cr.tmps | self.cr.fixed_busy) & bit(r)) != 0 && (x == NONE || self.cr.va[x as usize].home != H_FIXED);
    }

    // Shuffle `i` (`t`) of a group of three (`lv::Live::ld3_field`): LD3 of the group into v29 to v31, or
    // v30, v31, v0 (a list wraps past v31), then its field into the result; with neither free, `tbl_lanes`
    // (its folded loads loaded one at a time). The shuffle reads the memory: no write since the loads.
    fn ld3(self: &mut Self, i: u32, t: Inst) {
        let f = self.cr.lv.ld3_field(self.cr.b(), i);
        let lo = if self.ld3_free(V0 + 29) {
            29u32
        } else if self.ld3_free(V0) {
            30u32
        } else {
            NONE
        };
        let b = self.cr.b();
        if lo == NONE {
            let ops: [Value; 4] = [b.pool[t.a as usize], b.pool[(t.a + 1) as usize], b.pool[(t.a + 2) as usize], VNONE];
            self.tbl_lanes(i, t, &ops);
            return;
        }
        let other = ast::pick(lo == 29, V0 + 29, V0);
        place::evict(self, other);
        self.cr.tmps |= bit(other);
        let l0 = b.insts[b.pool[t.a as usize] as usize];
        let (base, off) = self.addr(l0.a, l0.c as i32);
        let rp = if base == a::SP || base == a::FP || off != 0 {
            self.add_off(a::IP1 as u8, base, off);
            a::IP1
        } else {
            base
        };
        let nb = type_bytes(t.ty, 8);
        let q = nb == 16;
        let size = (nb / lanes(t.ty)).trailing_zeros() as u32;
        self.emit(0x0C404000 | a::on(q, 1u32 << 30) | size << 10 | rp << 5 | lo);
        let rd = (self.def_step(i) - V0) as u32;
        let rf = (lo + f) % 32;
        if rd != rf {
            self.emit(0x0EA01C00 | a::on(q, 1u32 << 30) | rf << 16 | rf << 5 | rd);
        }
    }

    // Shuffle `t` of vectors `ops` into vector `i` (`tbl_shuffle`): per operand a table of the bytes it gives,
    // 0xFF where another gives them, into v30; TBL of the first, TBX of each other into a temporary (no
    // operand's register), which then moves into the result.
    fn tbl_lanes(self: &mut Self, i: u32, t: Inst, ops: &[Value; 4]) {
        let nb = type_bytes(t.ty, 8);
        let q = nb == 16;
        let n = lanes(t.ty);
        let eb = nb / n;
        let acc = self.tmp(true) - V0;
        for o in 0..t.b {
            let mut w: [u64; 2] = [0, 0];
            for m in 0..n {
                let j = self.cr.b().pool[(t.c + 1 + m) as usize];
                for y in 0..eb {
                    let byte = if j / n == o {
                        (j % n * eb + y) as u64
                    } else {
                        0xFF
                    };
                    let at = m * eb + y;
                    w[(at / 8) as usize] = w[(at / 8) as usize] | byte << (at % 8 * 8) as u64;
                }
            }
            let ro = self.operand_in(ops[o as usize], V0 + 31) - V0;
            if q {
                let k = self.cr.const_sym("__sc_k.", [w[0], w[1]]);
                self.reloc(a::R_PAGE21, k, 0);
                self.emit(a::adr(true, a::IP1, 0));
                self.reloc(a::R_PAGEOFF12, k, 0);
                self.emit(a::ldst_uimm(a::M_VQ, true, 30, a::IP1, 0));
            } else {
                self.mov_imm(a::IP0 as u8, w[0], true);
                self.emit(a::fmov_gv(true, true, 30, a::IP0 as u8));
            }
            // TBL (TBX past the first) of a one-register table: an index past it gives 0 (keeps the lane).
            self.emit(
                0x0E000000 | a::on(q, 1u32 << 30) | 30u32 << 16 | a::on(o != 0, 1u32 << 12) | ro as u32 << 5 | acc as u32,
            );
        }
        let rd = (self.def_step(i) - V0) as u32;
        self.emit(0x0EA01C00 | a::on(q, 1u32 << 30) | acc as u32 << 16 | acc as u32 << 5 | rd);
    }

    // Emit a classified constant permutation (`lv::classify_perm`) for an 8- or 16-byte register vector.
    fn emit_perm(self: &mut Self, i: u32, t: Inst, pp: lv::PermPlan, ops: &[Value; 4]) {
        let nb = type_bytes(t.ty, 8);
        let q = nb == 16;
        let eb = type_bytes(lane_type(t.ty), 8);
        if pp.kind == lv::PK_ID {
            let rx = self.vec_use(ops[pp.src as usize], V0 + 30);
            let rd = self.def_step(i);
            if rd != rx {
                self.emit(a::vmov(q, rd - V0, rx - V0));
            }
            return;
        }
        if pp.kind == lv::PK_DUP {
            let rx = self.vec_use(ops[pp.src as usize], V0 + 30);
            let rd = self.def_step(i);
            let imm5 = eb | pp.arg << eb.trailing_zeros() as u32 + 1;
            self.emit(0x0E000400 | a::on(q, 1u32 << 30) | imm5 << 16 | (rx - V0) as u32 << 5 | (rd - V0) as u32);
            return;
        }
        if pp.kind == lv::PK_ROT {
            let rx = self.vec_use(ops[pp.src as usize], V0 + 30);
            let ry = if pp.src2 == pp.src {
                rx
            } else {
                self.vec_use(ops[pp.src2 as usize], V0 + 31)
            };
            let rd = self.def_step(i);
            self.emit(
                0x2E000000 | a::on(q, 1u32 << 30) | (ry - V0) as u32 << 16 | pp.arg << 11 | (rx - V0) as u32 << 5 | (rd - V0) as u32,
            );
            return;
        }
        if pp.kind == lv::PK_REV {
            let rx = self.vec_use(ops[pp.src as usize], V0 + 30);
            let rd = self.def_step(i);
            let mut src = rx;
            if (pp.arg as u8 & lv::PERM_REV8) != 0 {
                self.emit(
                    0x0E200800 | a::on(q, 1u32 << 30) | vsize(eb) << 22 | (src - V0) as u32 << 5 | (rd - V0) as u32,
                );
                src = rd;
            }
            if (pp.arg as u8 & lv::PERM_SWAP8) != 0 {
                self.emit(0x6E000000 | (src - V0) as u32 << 16 | 8 << 11 | (src - V0) as u32 << 5 | (rd - V0) as u32);
            }
            return;
        }
        if pp.kind == lv::PK_ZIP {
            let w: u32 = if pp.arg == lv::PZIP_LO {
                0x0E003800
            } else if pp.arg == lv::PZIP_HI {
                0x0E007800
            } else if pp.arg == lv::PUZP_LO {
                0x0E001800
            } else {
                0x0E005800
            };
            self.neon_reg(w | vsize(eb) << 22, i, ops[pp.src as usize], ops[pp.src2 as usize], VNONE, nb);
            return;
        }
        if pp.kind == lv::PK_TBL1 {
            let n = lanes(t.ty);
            let mut w: [u64; 2] = [0, 0];
            for m in 0..n {
                let j = self.cr.b().pool[(t.c + 1 + m) as usize] % n;
                for y in 0..eb {
                    let at = m * eb + y;
                    w[(at / 8) as usize] |= (j * eb + y) as u64 << (at % 8 * 8) as u64;
                }
            }
            let ro = self.operand_in(ops[pp.src as usize], V0 + 31) - V0;
            if q {
                let k = self.cr.const_sym("__sc_k.", [w[0], w[1]]);
                self.reloc(a::R_PAGE21, k, 0);
                self.emit(a::adr(true, a::IP1, 0));
                self.reloc(a::R_PAGEOFF12, k, 0);
                self.emit(a::ldst_uimm(a::M_VQ, true, 30, a::IP1, 0));
            } else {
                self.mov_imm(a::IP0 as u8, w[0], true);
                self.emit(a::fmov_gv(true, true, 30, a::IP0 as u8));
            }
            let rd = (self.def_step(i) - V0) as u32;
            self.emit(0x0E000000 | a::on(q, 1u32 << 30) | 30u32 << 16 | ro as u32 << 5 | rd);
            return;
        }
        self.tbl_lanes(i, t, ops);
    }

    // The even lanes of `t.a ++ t.b` into vector `i`: UZP1 (the odd ones, `aux` 1: UZP2); a vector outside a v
    // register moves each lane.
    fn vunzip(self: &mut Self, i: u32, t: Inst) {
        let nb = type_bytes(t.ty, 8);
        let lt = lane_type(t.ty);
        if in_vreg(t.ty) {
            self.neon_reg(0x0E001800 | t.aux as u32 << 14 | vsize(type_bytes(lt, 8)) << 22, i, t.a, t.b, VNONE, nb);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let n = lanes(t.ty);
        let x = self.tmp(false);
        for k in 0..n {
            let j = 2 * k + t.aux as u32;
            if j < n {
                self.ld_lane(x, t.a, j, lt, false, true);
            } else {
                self.ld_lane(x, t.b, j - n, lt, false, true);
            }
            self.st_lane(x, d, k, lt, true);
        }
    }

    // Widening product `t` (`O_VMULW`, a register's) into `i`: SMULL or UMULL of the operands' low lanes, the
    // `2` form of their high ones (`MULW_HIGH`).
    fn vmulw(self: &mut Self, i: u32, t: Inst) {
        assert(in_vreg(t.ty), "a64gen: a widening product wider than a register (lir::wide splits it)");
        let rn = self.vec_use(t.a, V0 + 30);
        let rm = self.vec_use(t.b, V0 + 31);
        let rd = self.vec_def(i);
        self.emit(mull_word(t, 0xC000) | (rm - V0) as u32 << 16 | (rn - V0) as u32 << 5 | (rd - V0) as u32);
    }

    // Widening sum `t` (`O_VSUMW`) into vector `i`: UADDLP of the narrow lanes until twice as wide as the
    // accumulator's halves, then UADALP over the accumulator, or one more UADDLP into the result when the
    // accumulator is zero (`zero_vec`, which the sum does not read); a vector outside a v register sums
    // each lane.
    fn vsumw(self: &mut Self, i: u32, t: Inst) {
        let nt = self.cr.vt(t.b);
        let nb = type_bytes(t.ty, 8);
        let lt = lane_type(t.ty);
        let ab = type_bytes(lt, 8);
        let mut eb = type_bytes(lane_type(nt), 8);
        let zero = zero_vec(self.cr.b(), t.a);
        if in_vreg(t.ty) {
            let q = a::on(nb == 16, 1u32 << 30);
            let mut rn = self.vec_use(t.b, V0 + 31);
            // Each step doubles the lanes' width.
            while 2 * eb < ab {
                self.emit(0x2E202800u32 | q | vsize(eb) << 22 | (rn - V0) as u32 << 5 | 31);
                rn = V0 + 31;
                eb *= 2;
            }
            if zero {
                let rd = self.vec_def(i);
                self.emit(0x2E202800u32 | q | vsize(eb) << 22 | (rn - V0) as u32 << 5 | (rd - V0) as u32);
                return;
            }
            self.accumulate(0x2E206800u32 | q | vsize(eb) << 22, i, t.a, rn, NOREG);
            return;
        }
        if !zero {
            self.sync(t.a);
        }
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let n = lanes(t.ty);
        let g = lanes(nt) / n;
        let x = self.tmp(false);
        let y = self.tmp(false);
        for k in 0..n {
            if zero {
                self.mov_imm(x, 0, true);
            } else {
                self.ld_lane(x, t.a, k, lt, false, true);
            }
            for j in 0..g {
                self.ld_lane(y, t.b, k * g + j, lane_type(nt), false, false);
                self.emit(a::addsub_reg(true, 0, false, x, x, y, 0, 0));
            }
            self.st_lane(x, d, k, lt, true);
        }
    }

    // Whether `O_VDOT` `t` sums bytes' products into 4-byte lanes of a vector in a v register where the
    // processor has FEAT_DotProd (`Cpu.vec_dot`), which `vdot` computes there.
    const fn dot_reg(self: &Self, t: Inst) bool {
        let sh = ast::pick((t.aux & DOT_SIGNED) != 0, 8u32, 0u32);
        return t.op == O_VDOT && in_vreg(t.ty) && type_bytes(lane_type(t.ty), 8) == 4 && type_bytes(
            lane_type(self.cr.vt(t.b)),
            8,
        ) == 1 && (self.cpu().vec_dot >> sh & 1) != 0;
    }

    // Dot product `t` (`O_VDOT`) into vector `i`: SDOT or UDOT over the accumulator (`dot_reg`); else each
    // lane's products, extended by their signedness.
    fn vdot(self: &mut Self, i: u32, t: Inst) {
        let nt = self.cr.vt(t.b);
        let sg = (t.aux & DOT_SIGNED) != 0;
        if self.dot_reg(t) {
            let q = a::on(type_bytes(t.ty, 8) == 16, 1u32 << 30);
            let rn = self.vec_use(t.b, V0 + 30);
            let rm = self.vec_use(t.c, V0 + 31);
            self.accumulate(0x0E809400u32 | q | a::on(!sg, 1u32 << 29), i, t.a, rn, rm);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        self.sync(t.c);
        let d = self.cr.mdef(i);
        let lt = lane_type(t.ty);
        let n = lanes(t.ty);
        let g = lanes(nt) / n;
        let x = self.tmp(false);
        let y = self.tmp(false);
        let z = self.tmp(false);
        for k in 0..n {
            self.ld_lane(x, t.a, k, lt, false, true);
            for j in 0..g {
                self.ld_lane(y, t.b, k * g + j, lane_type(nt), sg, false);
                self.ld_lane(z, t.c, k * g + j, lane_type(nt), sg, false);
                self.emit(a::madd(true, false, x, y, z, x));
            }
            self.st_lane(x, d, k, lt, true);
        }
    }

    // Lane interleave `t` (`O_VZIPLO`, `O_VZIPHI`) into vector `i`: ZIP1 or ZIP2; a vector outside a v
    // register moves each lane.
    fn vzip(self: &mut Self, i: u32, t: Inst) {
        let nb = type_bytes(t.ty, 8);
        let lt = lane_type(t.ty);
        if in_vreg(t.ty) {
            let w = ast::pick(t.op == O_VZIPLO, 0x0E003800u32, 0x0E007800u32);
            self.neon_reg(w | vsize(type_bytes(lt, 8)) << 22, i, t.a, t.b, VNONE, nb);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let n = lanes(t.ty);
        let h = if t.op == O_VZIPHI {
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

    // Whether vector `v` holds zeros in every lane: a wide constant of zero words, or the splat of a
    // constant of zero bits.
    const fn zero_lanes(self: &Self, v: Value) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return false;
        }
        let b = self.cr.b();
        let t = b.insts[v as usize];
        if t.op == O_SPLAT && (t.a & (VPARAM | VFLAG)) == 0 {
            let x = b.insts[t.a as usize];
            return (x.op == O_ICONST || x.op == O_FCONST) && x.a == 0 && x.b == 0;
        }
        if t.op != O_WCONST {
            return false;
        }
        for q in 0..t.b {
            if b.words[(t.a + q) as usize] != 0 {
                return false;
            }
        }
        return true;
    }

    // Lane access `t` (`O_VEXTRACT`, `O_VINSERT`, lane `t.aux`) into `i`: DUP (a float) or UMOV (an
    // integer) of the lane, or INS of the scalar into the vector's register when it dies here, else into a
    // copy (FMOV of the scalar alone for lane 0 of a vector of zeros); a vector outside a v register
    // loads the lane, or copies its bytes and stores the lane.
    fn vlane(self: &mut Self, i: u32, t: Inst) {
        let k = t.aux as u32;
        if t.op == O_VEXTRACT {
            let eb = type_bytes(t.ty, 8);
            if in_vreg(self.cr.vt(t.a)) {
                let rv = self.vec_use(t.a, V0 + 31) as u32 - V0 as u32;
                if is_float(t.ty) && k == 0 {
                    // Lane 0 of a float vector is its register's scalar view.
                    let _ = self.def_from(i, t.a, (rv + V0 as u32) as u8);
                    return;
                }
                let rd = self.def(i) as u32;
                // imm5: the index above the lane size's bit.
                let imm5 = (k << 1 | 1) << eb.trailing_zeros() as u32;
                if is_float(t.ty) {
                    self.emit(0x5E000400 | imm5 << 16 | rv << 5 | rd - V0 as u32);
                } else {
                    self.emit(0x0E003C00 | a::on(eb == 8, 1u32 << 30) | imm5 << 16 | rv << 5 | rd);
                }
                return;
            }
            let rd = self.def(i);
            self.ld_lane(rd, t.a, k, t.ty, false, false);
            return;
        }
        let lt = lane_type(t.ty);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(t.ty, 8);
        if !in_vreg(t.ty) {
            let (sb, so) = self.mloc(t.a);
            let rs = self.reg(t.b);
            let d = self.cr.mdef(i);
            self.copy_mem(a::SP, d, sb, so, nb);
            self.st_lane(rs, d, k, lt, false);
            return;
        }
        if k == 0 && eb >= 4 && self.zero_lanes(t.a) {
            // Into a vector of zeros: FMOV of the scalar (from its v or general register) clears the
            // lanes above it.
            let rs = self.reg(t.b) as u32;
            let rd = self.vec_def(i) as u32 - V0 as u32;
            if is_float(lt) {
                self.emit(ast::pick(eb == 8, 0x1E604000u32, 0x1E204000) | rs - V0 as u32 << 5 | rd);
            } else {
                self.emit(ast::pick(eb == 8, 0x9E670000u32, 0x1E270000) | rs << 5 | rd);
            }
            return;
        }
        let mut rs = self.reg(t.b) as u32;
        let ra = self.vec_use(t.a, V0 + 30);
        // A vector that dies here takes the lane in place.
        let rd = if self.takes(i, t.a, ra) {
            ra
        } else {
            self.vec_def(i)
        };
        if is_float(lt) && rs == rd as u32 {
            // The scalar shares the result's register: kept in v31 across the vector's copy.
            self.emit(a::vmov(true, 31, rd - V0));
            rs = V0 as u32 + 31;
        }
        if ra != rd {
            self.emit(a::vmov(nb == 16, rd - V0, ra - V0));
        }
        let imm5 = (k << 1 | 1) << eb.trailing_zeros() as u32;
        if is_float(lt) {
            // INS Vd.T[k], Vn.T[0].
            self.emit(0x6E000400 | imm5 << 16 | rs - V0 as u32 << 5 | (rd - V0) as u32);
        } else {
            // INS Vd.T[k], Wn or Xn.
            self.emit(0x4E001C00 | imm5 << 16 | rs << 5 | (rd - V0) as u32);
        }
    }

    // Lane select `t` into vector `i`: BSL over a copy of the mask; a vector outside a v register selects
    // each lane's bits.
    fn vsel(self: &mut Self, i: u32, t: Inst) {
        let nb = type_bytes(t.ty, 8);
        let sz = type_bytes(lane_type(t.ty), 8).trailing_zeros() as u32;
        let folded = (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize];
        if folded || in_vreg(t.ty) && self.holds_pred(t.a, sz) {
            // The lanes p0 holds since a masked access of the block (`masked_pred`; for a folded lane
            // comparison, `lv::Live::pred_sels`, made again after a call): SVE's SEL.
            if folded && !self.holds_pred(t.a, sz) {
                let c = self.cr.b().insts[t.a as usize];
                self.set_pred(c.aux, c.a, c.b, sz, lanes(t.ty));
            }
            let rn = self.vec_use(t.b, V0 + 30) as u32 - V0 as u32;
            let rm = self.vec_use(t.c, V0 + 31) as u32 - V0 as u32;
            let rd = self.def_step(i) as u32 - V0 as u32;
            self.emit(a::sve_sel(sz, rd, 0, rn, rm));
            return;
        }
        if in_vreg(t.ty) {
            self.vsel_neon(i, t, nb);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        self.sync(t.c);
        let d = self.cr.mdef(i);
        let lt = lane_type(t.ty);
        let m = self.tmp(false);
        let x = self.tmp(false);
        let y = self.tmp(false);
        for k in 0..lanes(t.ty) {
            self.ld_lane(m, t.a, k, lt, false, true);
            self.ld_lane(x, t.b, k, lt, false, true);
            self.ld_lane(y, t.c, k, lt, false, true);
            self.emit(a::logic_reg(true, 0, false, x, x, m, 0, 0));
            self.emit(a::logic_reg(true, 0, true, y, y, m, 0, 0));
            self.emit(a::logic_reg(true, 1, false, x, x, y, 0, 0));
            self.st_lane(x, d, k, lt, true);
        }
    }

    // A binary16 conversion (`O_HTOF`, `O_FTOH`): the encoding in the low 16 bits of a v register, which
    // FMOV moves to and from a general register's low 32 bits, and FCVT widens or rounds.
    // In binary16 form (`hform`), the encoding stays in the H register: a move alone.
    fn half_conv(self: &mut Self, i: u32, t: Inst) {
        let h = self.hform[i as usize];
        if t.op == O_HTOF {
            let ra = self.reg(t.a) as u32;
            let rd = self.def(i) as u32 - V0 as u32;
            self.emit(a::fmov_gv(false, true, rd, ra));
            if !h {
                self.emit(a::fcvt_h(true, rd, rd));
            }
            return;
        }
        let ra = self.reg(t.a) as u32 - V0 as u32;
        let rd = self.def(i) as u32;
        if h {
            self.emit(a::fmov_gv(false, false, rd, ra));
            return;
        }
        let s = 31u32;
        self.emit(a::fcvt_h(false, s, ra));
        self.emit(a::fmov_gv(false, false, rd, s));
    }

    // `dup` of scalar `t.a` into every lane of vector `i`: from a general register, or lane 0 of a float's v
    // register; a vector wider than a v register stores each lane.
    fn splat(self: &mut Self, i: u32, t: Inst) {
        let lt = lane_type(t.ty);
        let eb = type_bytes(lt, 8);
        if !in_vreg(t.ty) {
            let r = self.reg(t.a);
            let d = self.cr.mdef(i);
            for k in 0..lanes(t.ty) {
                self.st_lane(r, d, k, lt, false);
            }
            return;
        }
        if (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] {
            // A lane of a vector in a register (`lv::FOLD_LANE`): DUP (element), imm5 the lane size's bit
            // and the index above it.
            let x = self.cr.b().insts[t.a as usize];
            let rv = self.vec_use(x.a, V0 + 30);
            let rd = self.vec_def(i);
            let imm5 = eb | x.aux as u32 << eb.trailing_zeros() as u32 + 1;
            self.emit(
                0x0E000400 | a::on(type_bytes(t.ty, 8) == 16, 1u32 << 30) | imm5 << 16 | (rv - V0) as u32 << 5 | (rd - V0) as u32,
            );
            return;
        }
        let rs = self.reg(t.a);
        let rd = self.vec_def(i);
        // imm5: the lane size's bit, index 0.
        let w = a::on(type_bytes(t.ty, 8) == 16, 1u32 << 30) | eb << 16 | (rd - V0) as u32;
        if is_float(lt) {
            self.emit(0x0E000400 | w | (rs - V0) as u32 << 5);
        } else {
            self.emit(0x0E000C00 | w | rs as u32 << 5);
        }
    }

    // A v register for vector result `i`, which holds it: its home register (`plan_homes`), else a free
    // one (its home, a slot, comes when it spills).
    fn vec_def(self: &mut Self, i: u32) u8 {
        return self.def(i);
    }

    // Vector `v` in a v register: its own, else rematerialized by one MOVI or loaded into `scratch`.
    fn vec_use(self: &mut Self, v: Value, scratch: u8) u8 {
        let r = self.cr.va[self.cr.vx(v) as usize].reg;
        if r == NOREG && self.movi_into(v, scratch) {
            return scratch;
        }
        return gc::vec_use(self, v, scratch);
    }

    // Whether `v` is a uniform 1-instruction `movi_of` vector constant in a v register.
    const fn is_remat_wconst(self: &Self, v: Value) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return false;
        }
        let b = self.cr.b();
        let t = b.insts[v as usize];
        if t.op != O_WCONST || !in_vreg(t.ty) {
            return false;
        }
        let w0 = b.words[t.a as usize];
        let w1 = if type_bytes(t.ty, 8) == 16 {
            b.words[t.a as usize + 1]
        } else {
            w0
        };
        return w0 == w1 && movi_of(w0) != NONE;
    }

    // If `v` is a uniform 1-instruction `movi_of` vector constant, emit MOVI into `dst` and return true.
    fn movi_into(self: &mut Self, v: Value, dst: u8) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return false;
        }
        let b = self.cr.b();
        let t = b.insts[v as usize];
        if t.op != O_WCONST || !in_vreg(t.ty) {
            return false;
        }
        let q = type_bytes(t.ty, 8) == 16;
        let w0 = b.words[t.a as usize];
        let w1 = if q {
            b.words[t.a as usize + 1]
        } else {
            w0
        };
        if w0 != w1 {
            return false;
        }
        let mv = movi_of(w0);
        if mv == NONE {
            return false;
        }
        self.emit(mv | a::on(q, 1u32 << 30) | (dst - V0) as u32);
        return true;
    }

    // Whether operand `a` in register `ra` can be overwritten by `v` via `takes` (without committing).
    const fn can_take_vec(self: &Self, v: Value, a: Value, ra: u8) bool {
        if ra == NOREG || ra < V0 || (valloc() & bit(ra)) == 0 {
            return false;
        }
        let x = self.cr.vx(v);
        if self.cr.va[x as usize].home == H_FIXED || self.cr.homed(x) {
            return false;
        }
        let xa = self.cr.vx(a);
        let own = self.cr.owner[ra as usize];
        let temp = own == NONE && (self.cr.tmps & bit(ra)) != 0;
        let dies = own == xa && self.cr.lv.uses[xa as usize] == 0 && self.cr.lv.end[xa as usize] == self.cr.pos && (!self.cr.lv.seg_val(
            xa,
        ) || self.cr.lv.releases_reg(self.cr.b(), self.cr.pos, self.cr.cur, xa, ra));
        return temp || dies;
    }

    // NEON bitwise select for `O_VSEL` (`i`, `t`, `nb` bytes): picks BSL (1, writes mask), BIT (2, writes
    // false), or BIF (3, writes true) to match `i`'s planned home, reuse a dying operand, or load a spilled
    // operand directly into `rd` without a `mov`.
    fn vsel_neon(self: &mut Self, i: u32, t: Inst, nb: u32) {
        let ra0 = self.cr.va[self.cr.vx(t.a) as usize].reg;
        let rb0 = self.cr.va[self.cr.vx(t.b) as usize].reg;
        let rc0 = self.cr.va[self.cr.vx(t.c) as usize].reg;
        let xi = self.cr.vx(i);
        let hr = if self.cr.va[xi as usize].home == H_FIXED {
            self.cr.va[xi as usize].reg
        } else if self.cr.homed(xi) {
            self.cr.seg_reg[self.cr.lv.seg_of(xi, self.cr.pos) as usize]
        } else {
            NOREG
        };
        let mut mode: u32 = 1;
        let mut acc = t.a;
        let mut x = t.b;
        let mut y = t.c;
        if hr != NOREG {
            if hr == ra0 {
                mode = 1;
            } else if hr == rc0 {
                mode = 2;
                acc = t.c;
                x = t.b;
                y = t.a;
            } else if hr == rb0 {
                mode = 3;
                acc = t.b;
                x = t.c;
                y = t.a;
            } else if ra0 == NOREG {
                mode = 1;
            } else if rc0 == NOREG {
                mode = 2;
                acc = t.c;
                x = t.b;
                y = t.a;
            } else if rb0 == NOREG {
                mode = 3;
                acc = t.b;
                x = t.c;
                y = t.a;
            }
        } else if t.a != t.b && t.a != t.c && self.can_take_vec(i, t.a, ra0) {
            mode = 1;
        } else if t.c != t.a && t.c != t.b && self.can_take_vec(i, t.c, rc0) {
            mode = 2;
            acc = t.c;
            x = t.b;
            y = t.a;
        } else if t.b != t.a && t.b != t.c && self.can_take_vec(i, t.b, rb0) {
            mode = 3;
            acc = t.b;
            x = t.c;
            y = t.a;
        } else if ra0 == NOREG {
            mode = 1;
        } else if rc0 == NOREG {
            mode = 2;
            acc = t.c;
            x = t.b;
            y = t.a;
        } else if rb0 == NOREG {
            mode = 3;
            acc = t.b;
            x = t.c;
            y = t.a;
        }
        let rx = self.vec_use(x, V0 + 30);
        let ry = self.vec_use(y, V0 + 31);
        let ra = self.cr.va[self.cr.vx(acc) as usize].reg;
        let rd = if ra != NOREG && acc != x && acc != y && self.takes(i, acc, ra) {
            ra
        } else {
            if ra != NOREG {
                self.cr.lock |= bit(ra);
            }
            self.vec_def(i)
        };
        if rd != ra {
            if ra != NOREG {
                self.emit(a::vmov(nb == 16, rd - V0, ra - V0));
            } else if !self.movi_into(acc, rd) {
                let (base, off) = self.mloc(acc);
                self.mem(mkind(self.cr.vt(acc), true), true, rd, base, off);
            }
        }
        self.emit(a::v3op(nb == 16, a::V3_EOR, mode, rd - V0, rx - V0, ry - V0));
    }

    // Lane test `c` (a comparison, or a float class test: NaN, infinite, finite, sign) of the vectors `ops`
    // in v registers (`nb` bytes of lanes of `lt`, signed `sg`) into bitmask `i`: the NEON compare's lane
    // masks (`neon_cmp`, NOT for `ne`; `nan` as `x != x`, the magnitude against infinity by FACGT or FACGE,
    // the sign by CMLT #0), then `mask_bits`.
    fn mask_reg(self: &mut Self, i: u32, c: u8, sg: bool, lt: u8, nb: u32, ops: &[Value; 4]) {
        let q = nb == 16;
        let fl = is_float(lt);
        let sz = (lt == T_F64) as u32;
        let rx = self.vec_use(ops[0], V0 + 30) - V0;
        let m = self.tmp(true);
        let mv = (m - V0) as u32;
        if c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE {
            let ry = self.vec_use(ops[1], V0 + 31) - V0;
            let (w, swap) = neon_cmp(simd_cond(c, sg, fl), lt);
            let (p, r) = if swap {
                (ry, rx)
            } else {
                (rx, ry)
            };
            self.emit(w | a::on(q, 1u32 << 30) | mv | p as u32 << 5 | r as u32 << 16);
            if c == core::SIMD_CMP_NE {
                self.emit(a::v2op(q, a::V2_NOT, 0, mv, mv));
            }
        } else if c == core::SIMD_IS_NAN {
            self.emit(a::v3op(q, 0x1C, sz, mv, rx, rx));
            self.emit(a::v2op(q, a::V2_NOT, 0, mv, mv));
        } else if c == core::SIMD_IS_SIGN_NEG {
            // CMLT #0 of the lanes' bits.
            self.emit(0x0E20A800 | a::on(q, 1u32 << 30) | vsize(type_bytes(lt, 8)) << 22 | rx as u32 << 5 | mv);
        } else {
            let inf = self.tmp(true);
            let ib = ast::pick(sz != 0, 0x7FF0000000000000u64, 0x7F8000007F800000u64);
            self.vwords(inf, ib, ib, q);
            if c == core::SIMD_IS_FINITE {
                // FACGT: |inf| > |x|.
                self.emit(a::v3op(q, 0x3D, 2 | sz, mv, inf - V0, rx));
            } else {
                // FACGE: |x| >= |inf|.
                self.emit(a::v3op(q, 0x3D, sz, mv, rx, inf - V0));
            }
        }
        let mk = self.def(i);
        self.mask_bits(mk, m, type_bytes(lt, 8), nb);
    }

    // The bitmask of lane masks `m` (`nb` bytes of `eb`-byte lanes, each all ones or 0) into general
    // register `mk`, bit k for lane k: each lane ANDed with its bit, then summed across the lanes (ADDV;
    // ADDP for two lanes; each half of sixteen bytes on its own). `m` is clobbered.
    fn mask_bits(self: &mut Self, mk: u8, m: u8, eb: u32, nb: u32) {
        let q = nb == 16;
        let n = nb / eb;
        let mv = (m - V0) as u32;
        let w = self.tmp(true);
        let wv = (w - V0) as u32;
        self.lane_bits(w, eb, q);
        self.emit(a::v3op(q, a::V3_AND, 0, mv, mv, wv));
        if n == 16 {
            // Three pairwise byte adds collapse lanes 0..7 into byte 0 and 8..15 into byte 1; UMOV.H reads both.
            self.emit(0x4E20BC00 | mv << 16 | mv << 5 | mv);
            self.emit(0x4E20BC00 | mv << 16 | mv << 5 | mv);
            self.emit(0x4E20BC00 | mv << 16 | mv << 5 | mv);
            self.emit(0x0E023C00 | mv << 5 | mk as u32);
            return;
        }
        if n == 2 && eb == 8 {
            // ADDP Dd, Vn.2D.
            self.emit(0x5EF1B800 | mv << 5 | mv);
            self.emit(a::fmov_gv(true, false, mk, mv));
            return;
        }
        if n == 2 {
            // ADDP Vd.2S.
            self.emit(0x0E20BC00 | 2u32 << 22 | mv << 16 | mv << 5 | mv);
        } else {
            self.emit(0x0E31B800 | a::on(q, 1u32 << 30) | vsize(eb) << 22 | mv << 5 | mv);
        }
        self.emit(a::fmov_gv(false, false, mk, mv));
    }

    // Each lane k of v register `w` (`eb`-byte lanes, 16 bytes when `q`, else 8) set to 1 << k, counted
    // from 0 again in each 8-byte half of byte lanes.
    fn lane_bits(self: &mut Self, w: u8, eb: u32, q: bool) {
        let (w0, w1) = if eb == 8 {
            (1u64, 2u64)
        } else if eb == 4 {
            (0x0000000200000001u64, 0x0000000800000004u64)
        } else if eb == 2 {
            (0x0008000400020001u64, 0x0080004000200010u64)
        } else {
            (0x8040201008040201u64, 0x8040201008040201u64)
        };
        self.vwords(w, w0, w1, q);
    }

    // v register `w` = 8-byte words `w0`, then `w1` when `q`, through ip0 (DUP when they are equal).
    fn vwords(self: &mut Self, w: u8, w0: u64, w1: u64, q: bool) {
        let wv = (w - V0) as u32;
        self.mov_imm(a::IP0 as u8, w0, true);
        if q && w0 == w1 {
            // DUP Vd.2D, ip0.
            self.emit(0x4E080C00 | a::IP0 << 5 | wv);
            return;
        }
        self.emit(a::fmov_gv(true, true, wv, a::IP0));
        if q {
            self.mov_imm(a::IP0 as u8, w1, true);
            // INS Vd.D[1], ip0.
            self.emit(0x4E181C00 | a::IP0 << 5 | wv);
        }
    }

    // Lane choice `ops[1]` where bitmask `ops[0]` has the lane's bit, else `ops[2]` (vectors in v
    // registers, `nb` bytes of lanes of `lt`): the bitmask in every lane (bytes: its low byte in the low
    // half, its high byte in the high one), CMTST against each lane's bit, then BSL.
    fn choose_reg(self: &mut Self, i: u32, ops: &[Value; 4], lt: u8, nb: u32) {
        let q = nb == 16;
        let eb = type_bytes(lt, 8);
        let rx = self.vec_use(ops[1], V0 + 30) - V0;
        let ry = self.vec_use(ops[2], V0 + 31) - V0;
        let rm = self.reg(ops[0]) as u32;
        let m = self.tmp(true);
        let mv = (m - V0) as u32;
        let w = self.tmp(true);
        let wv = (w - V0) as u32;
        if eb == 1 && q {
            // DUP m.8H; UZP1 w.16B (the low bytes); UZP2 m.16B (the high ones); ZIP1 m.2D, w, m.
            self.emit(0x4E020C00 | rm << 5 | mv);
            self.emit(0x4E001800 | mv << 16 | mv << 5 | wv);
            self.emit(0x4E005800 | mv << 16 | mv << 5 | mv);
            self.emit(0x4EC03800 | mv << 16 | wv << 5 | mv);
        } else {
            // DUP m.T, the bitmask.
            self.emit(0x0E000C00 | a::on(q, 1u32 << 30) | eb << 16 | rm << 5 | mv);
        }
        self.lane_bits(w, eb, q);
        // CMTST m, m, w.
        self.emit(a::v3op(q, 0x11, vsize(eb), mv, mv, wv));
        let rd = self.vec_def(i);
        self.emit(a::vmov(q, rd - V0, mv));
        // BSL rd, x, y.
        self.emit(a::v3op(q, a::V3_EOR, 1, rd - V0, rx, ry));
    }

    // The call of `__sc_lane_panic(x0, msg)`: `lane <x0>: <msg>`.
    fn lane_panic_call(self: &mut Self, msg: str) {
        let os = self.cr.cstr(msg);
        self.reloc(a::R_PAGE21, os, 0);
        self.emit(a::adr(true, 1, 0));
        self.reloc(a::R_PAGEOFF12, os, 0);
        self.emit(a::add_imm(true, 1, 1, 0));
        self.noret_rels.push(self.cr.rels.len() as u32 | NORET_TERM);
        self.call_rt("__sc_lane_panic");
    }

    // Accumulating vector instruction `w0` (MLA, MLS, USRA, SSRA, UADALP, SMLAL, UMLAL, SMLSL, UMLSL: Vd plus a
    // function of Vn and Vm, or of Vn alone when `rm` is NOREG; its Q bit set) of result `i` over accumulator
    // `acc`, its other operands in `rn` and `rm`:
    // in `acc`'s register when `acc`, an instruction's value in no other operand's register, dies here
    // (`def_from`); else `acc` copied into the result's register (`def_step`), or into a temporary moved
    // there after when that register holds `rn` or `rm`.
    fn accumulate(self: &mut Self, w0: u32, i: u32, acc: Value, rn: u8, rm: u8) {
        let nb = type_bytes(self.cr.vt(acc), 8);
        let w = w0 | (rn - V0) as u32 << 5 | if rm == NOREG {
            0
        } else {
            (rm - V0) as u32 << 16
        };
        let xa = self.cr.vx(acc);
        let ra = self.cr.va[xa as usize].reg;
        if (acc & (VPARAM | VFLAG)) == 0 && ra != NOREG && ra != rn && ra != rm && self.cr.owner[ra as usize] == xa && self.cr.lv.uses[xa as usize] == 0 && self.cr.lv.end[xa as usize] == self.cr.pos && self.takes(
            i,
            acc,
            ra,
        ) {
            self.emit(w | (ra - V0) as u32);
            return;
        }
        let rd = self.def_step(i);
        let r = if rd == rn || rd == rm {
            self.tmp(true)
        } else {
            rd
        };
        if ra == NOREG {
            if !self.movi_into(acc, r) {
                let (base, off) = self.mloc(acc);
                self.mem(mkind(self.cr.vt(acc), true), true, r, base, off);
            }
        } else if ra != r {
            self.emit(a::vmov(nb == 16, r - V0, ra - V0));
        }
        self.emit(w | (r - V0) as u32);
        if r != rd {
            self.emit(a::vmov(nb == 16, rd - V0, r - V0));
        }
    }

    // Vector arithmetic: O_ADD .. O_NOT, O_FADD .. O_FNEG and O_FSQRT on vectors.
    fn vec_arith(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true; // its sum or difference multiplies or shifts and accumulates (`lv::FOLD_VMLA`)
        }
        let op = t.op;
        if op == O_ADD {
            let p = self.cr.lv.vwadd_ext(self.cr.b(), t);
            if p != VNONE && self.cr.lv.pfold[p as usize] {
                // UADDW or UADDW2 Vd, Vn, Vm: the other operand plus the low or high half of the zipped
                // vector, widened.
                let b = self.cr.b();
                let z = b.insts[b.insts[p as usize].a as usize];
                let acc = ast::pick(t.b == p, t.a, t.b);
                let rn = self.vec_use(acc, V0 + 30);
                let rm = self.vec_use(z.a, V0 + 31);
                let rd = self.def_step(i);
                self.emit(
                    0x2E201000u32 | a::on(z.op == O_VZIPHI, 1u32 << 30) | vsize(type_bytes(lane_type(z.ty), 8)) << 22 | (rd - V0) as u32 | (rn - V0) as u32 << 5 | (rm - V0) as u32 << 16,
                );
                return true;
            }
        }
        if op == O_FMUL && is_vec(t.ty) {
            let sp_v = if (t.b & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.b as usize] {
                t.b
            } else if (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] {
                t.a
            } else {
                VNONE
            };
            if sp_v != VNONE {
                // FMUL (by element) Vd, Vn, Vm[k]: the other operand by the lane or scalar its splat reads
                // (`lv::FOLD_LANE_MUL`); the index in H:L for 4-byte lanes, in H for 8-byte ones.
                let other = ast::pick(sp_v == t.b, t.a, t.b);
                let sp = self.cr.b().insts[sp_v as usize];
                let is_ext = (sp.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[sp.a as usize];
                let (rm, k) = if is_ext {
                    let x = self.cr.b().insts[sp.a as usize];
                    (self.vec_use(x.a, V0 + 31), x.aux as u32)
                } else {
                    (self.reg(sp.a), 0u32)
                };
                let rn = self.vec_use(other, ast::pick(rm == V0 + 30, V0 + 31, V0 + 30));
                let rd = self.def_step(i);
                let dbl = lane_type(t.ty) == T_F64;
                let (h, l) = if dbl {
                    (k, 0u32)
                } else {
                    (k >> 1, k & 1)
                };
                self.emit(
                    0x0F809000u32 | a::on(type_bytes(t.ty, 8) == 16, 1u32 << 30) | a::on(dbl, 1u32 << 22) | l << 21 | (rm - V0) as u32 << 16 | h << 11 | (rn - V0) as u32 << 5 | (rd - V0) as u32,
                );
                return true;
            }
        }
        if (op == O_ADD || op == O_SUB) && is_vec(t.ty) {
            let p = self.cr.lv.vmla_mul(self.cr.b(), t);
            if p != VNONE && self.cr.lv.pfold[p as usize] {
                // MLA or MLS Vd, Vn, Vm over the accumulator, the other operand; of a widening product SMLAL,
                // UMLAL, SMLSL or UMLSL.
                let m = self.cr.b().insts[p as usize];
                let acc = ast::pick(t.b == p, t.a, t.b);
                let w = if m.op == O_VMULW {
                    mull_word(m, ast::pick(op == O_SUB, 0xA000u32, 0x8000u32))
                } else {
                    ast::pick(op == O_SUB, 0x2E209400u32, 0x0E209400u32) | vsize(type_bytes(lane_type(t.ty), 8)) << 22 | a::on(
                        type_bytes(t.ty, 8) == 16,
                        1u32 << 30,
                    )
                };
                let rn = self.vec_use(m.a, V0 + 30);
                let rm = self.vec_use(m.b, V0 + 31);
                self.accumulate(w, i, acc, rn, rm);
                return true;
            }
            let s = if op == O_ADD {
                self.cr.lv.vsra_shift(self.cr.b(), t)
            } else {
                VNONE
            };
            if s != VNONE && self.cr.lv.pfold[s as usize] {
                // USRA or SSRA Vd, Vn, #k (immh:immb twice the lanes' bits less k) over the other operand.
                let sh = self.cr.b().insts[s as usize];
                let k = self.cr.lv.vshimm(self.cr.b(), sh);
                let acc = ast::pick(t.b == s, t.a, t.b);
                let bits = 8 * type_bytes(lane_type(t.ty), 8);
                let w = ast::pick(sh.op == O_ASHR, 0x0F001400u32, 0x2F001400u32) | 2 * bits - k << 16 | a::on(
                    type_bytes(t.ty, 8) == 16,
                    1u32 << 30,
                );
                let rn = self.vec_use(sh.a, V0 + 31);
                self.accumulate(w, i, acc, rn, NOREG);
                return true;
            }
        }
        if (op == O_OR || op == O_ADD || op == O_XOR) && is_vec(t.ty) && (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.lv.pfold[t.b as usize] {
            let (xv, rk) = self.cr.lv.vrot_of(self.cr.b(), t);
            if xv != VNONE && rk != 0 {
                let nb = type_bytes(t.ty, 8);
                let eb = type_bytes(lane_type(t.ty), 8);
                let bits = 8 * eb;
                let q = a::on(nb == 16, 1u32 << 30);
                if eb == 4 && rk == 16 {
                    // REV32 Vd.8H / Vd.4H, Vn.8H / Vn.4H: single-instruction 16-bit rotate of 32-bit lanes.
                    let rx = (self.vec_use(xv, V0 + 30) - V0) as u32;
                    let rd = (self.vec_def(i) - V0) as u32;
                    self.emit(0x2E600800 | q | rx << 5 | rd);
                    return true;
                }
                // SHL Vd, Vn, #(bits - rk); USRA Vd, Vn, #rk (2 instructions, no temp register when rd != rx).
                let rx_r = self.vec_use(xv, V0 + 30);
                let l0 = self.cr.lock;
                self.cr.lock |= bit(rx_r);
                let rd_r = self.vec_def(i);
                self.cr.lock = l0;
                let rx = (rx_r - V0) as u32;
                let rd = (rd_r - V0) as u32;
                let lk = bits - rk;
                if rd != rx {
                    self.emit(0x0F005400 | q | bits + lk << 16 | rx << 5 | rd);
                    self.emit(0x2F001400 | q | 2 * bits - rk << 16 | rx << 5 | rd);
                } else {
                    self.emit(0x0F005400 | q | bits + lk << 16 | rx << 5 | 31u32);
                    self.emit(0x2F001400 | q | 2 * bits - rk << 16 | rx << 5 | 31u32);
                    self.emit(a::vmov(nb == 16, rd, 31u32));
                }
                return true;
            }
        }
        let lt = lane_type(t.ty);
        let n = lanes(t.ty);
        let nb = type_bytes(t.ty, 8);
        let mut un = false;
        let w = neon_of_op(op, lt, &mut un);
        let y = ast::pick(un, VNONE, t.b);
        let k = self.cr.lv.vshimm(self.cr.b(), t);
        if k != NONE {
            // Every lane by one constant: SHL, USHR or SSHR by an immediate (immh:immb the lanes' bits plus
            // the amount, or twice them less it); by 0, a copy.
            let bits = 8 * type_bytes(lt, 8);
            let rx = (self.vec_use(t.a, V0 + 30) - V0) as u32;
            let rd = (self.vec_def(i) - V0) as u32;
            let q = a::on(nb == 16, 1u32 << 30);
            if k == 0 {
                if rd != rx {
                    self.emit(a::vmov(nb == 16, rd, rx));
                }
            } else if op == O_SHL {
                self.emit(0x0F005400 | q | bits + k << 16 | rx << 5 | rd);
            } else {
                let base: u32 = ast::pick(op == O_ASHR, 0x0F000400, 0x2F000400);
                self.emit(base | q | 2 * bits - k << 16 | rx << 5 | rd);
            }
            return true;
        }
        if w != NONE && in_vreg(t.ty) {
            self.neon_reg(w, i, t.a, y, VNONE, nb);
            return true;
        }
        if op == O_MUL && in_vreg(t.ty) && lt == T_I64 && nb == 16 {
            self.mul64_reg(i, t.a, t.b);
            return true;
        }
        if (op == O_LSHR || op == O_ASHR) && in_vreg(t.ty) {
            // USHL or SSHL by the negated amounts.
            let s = vsize(type_bytes(lt, 8));
            let rx = self.vec_use(t.a, V0 + 30);
            let ry = self.vec_use(t.b, V0 + 31);
            let rd = self.vec_def(i);
            let m = self.tmp(true);
            self.emit(a::v2op(nb == 16, a::V2_NEG, s, m - V0, ry - V0));
            let sh = ast::pick(op == O_ASHR, 0x0E204400u32, 0x2E204400u32);
            self.emit(
                sh | a::on(nb == 16, 1u32 << 30) | s << 22 | (m - V0) as u32 << 16 | (rx - V0) as u32 << 5 | (rd - V0) as u32,
            );
            return true;
        }
        self.sync(t.a);
        if y != VNONE {
            self.sync(y);
        }
        let d = self.cr.mdef(i);
        if w != NONE && nb >= 8 {
            self.neon(w, d, t.a, y, VNONE, nb);
            return true;
        }
        if is_float(lt) {
            let dd = lt == T_F64;
            let fa = self.tmp(true);
            let fb = self.tmp(true);
            let f = if op == O_FADD {
                a::FP_ADD
            } else if op == O_FSUB {
                a::FP_SUB
            } else if op == O_FMUL {
                a::FP_MUL
            } else {
                a::FP_DIV
            };
            for k in 0..n {
                self.ld_lane(fa, t.a, k, lt, false, false);
                if op == O_FNEG || op == O_FSQRT {
                    self.emit(
                        a::fp1(dd, a::on(op == O_FNEG, a::FP_NEG) | a::on(op == O_FSQRT, a::FP_SQRT), fa - V0, fa - V0),
                    );
                } else {
                    self.ld_lane(fb, t.b, k, lt, false, false);
                    self.emit(a::fp2(dd, f, fa - V0, fa - V0, fb - V0));
                }
                self.st_lane(fa, d, k, lt, false);
            }
            return true;
        }
        let sg = op == O_ASHR || op == O_SDIV || op == O_SREM;
        let x = self.tmp(false);
        let yr = self.tmp(false);
        let z = self.tmp(false);
        for k in 0..n {
            self.ld_lane(x, t.a, k, lt, sg, false);
            if !un {
                self.ld_lane(yr, t.b, k, lt, sg, false);
            }
            self.int_lane(op, x, yr, z);
            self.st_lane(x, d, k, lt, false);
        }
        return true;
    }

    // The high halves of the lanes' products of vectors `t.a` and `t.b` (`O_MULHS`, `O_MULHU`, lanes up to
    // 32 bits) into `i`: SMULL or UMULL of the low lanes and of the high lanes (the `2` form) into lanes
    // twice as wide, then UZP2 of their odd halves; of 8 bytes, the one product's halves by SHRN. A vector
    // in memory 16 bytes at a time through v30 and v31.
    fn vec_mulh(self: &mut Self, i: u32, t: Inst) {
        let lt = lane_type(t.ty);
        let lb = type_bits(lt, 8);
        let s = vsize(type_bytes(lt, 8));
        let nb = type_bytes(t.ty, 8);
        let mull = 0x0E20C000u32 | a::on(t.op == O_MULHU, 1u32 << 29) | s << 22;
        let uzp2 = 0x4E005800u32 | s << 22;
        if in_vreg(t.ty) {
            let rx = (self.vec_use(t.a, V0 + 30) - V0) as u32;
            let ry = (self.vec_use(t.b, V0 + 31) - V0) as u32;
            let rd = (self.vec_def(i) - V0) as u32;
            let lo = (self.tmp(true) - V0) as u32;
            self.emit(mull | ry << 16 | rx << 5 | lo);
            if nb == 8 {
                // SHRN by the lane width: the high half of each double-width lane.
                self.emit(0x0F008400u32 | lb << 16 | lo << 5 | rd);
                return;
            }
            let hi = (self.tmp(true) - V0) as u32;
            self.emit(mull | 1u32 << 30 | ry << 16 | rx << 5 | hi);
            self.emit(uzp2 | hi << 16 | lo << 5 | rd);
            return;
        }
        self.sync(t.a);
        self.sync(t.b);
        let d = self.cr.mdef(i);
        let lo = (self.tmp(true) - V0) as u32;
        let hi = (self.tmp(true) - V0) as u32;
        let mut at: u32 = 0;
        while at < nb {
            let (bx, ox) = self.lane(t.a, at, 1);
            self.mem(a::M_VQ, true, V0 + 30, bx, ox);
            let (by, oy) = self.lane(t.b, at, 1);
            self.mem(a::M_VQ, true, V0 + 31, by, oy);
            self.emit(mull | 31u32 << 16 | 30u32 << 5 | lo);
            self.emit(mull | 1u32 << 30 | 31u32 << 16 | 30u32 << 5 | hi);
            self.emit(uzp2 | hi << 16 | lo << 5 | 30);
            self.mem(a::M_VQ, false, V0 + 30, a::SP, d + at as i64);
            at += 16;
        }
    }

    // `x` = `x` op `y` on 64-bit registers (integer LIR operation `op`; `z` a temporary).
    fn int_lane(self: &mut Self, op: u8, x: u8, y: u8, z: u8) {
        if op == O_ADD || op == O_SUB {
            self.emit(a::addsub_reg(true, (op == O_SUB) as u32, false, x, x, y, 0, 0));
        } else if op == O_MUL {
            self.emit(a::mul(true, x, x, y));
        } else if op == O_SDIV || op == O_UDIV {
            self.emit(a::dp2(true, ast::pick(op == O_SDIV, a::DP2_SDIV, a::DP2_UDIV), x, x, y));
        } else if op == O_SREM || op == O_UREM {
            self.emit(a::dp2(true, ast::pick(op == O_SREM, a::DP2_SDIV, a::DP2_UDIV), z, x, y));
            self.emit(a::madd(true, true, x, z, y, x));
        } else if op == O_AND || op == O_OR || op == O_XOR {
            self.emit(a::logic_reg(true, op - O_AND, false, x, x, y, 0, 0));
        } else if op == O_SHL || op == O_LSHR || op == O_ASHR {
            self.emit(a::dp2(true, a::DP2_LSLV + (op - O_SHL) as u32, x, x, y));
        } else if op == O_NEG {
            self.emit(a::addsub_reg(true, 1, false, x, a::ZR, x, 0, 0));
        } else {
            self.emit(a::logic_reg(true, 1, true, x, a::ZR, x, 0, 0));
        }
    }

    fn clamp_lane(self: &mut Self, r: u8, tb: u32, signed: bool) {
        let hi: u64 = if signed {
            (1u64 << (tb - 1) as u64) - 1
        } else {
            (1u64 << tb as u64) - 1
        };
        self.mov_imm(a::IP0 as u8, hi, false);
        self.emit(a::addsub_reg(false, 1, true, a::ZR, r, a::IP0, 0, 0));
        self.emit(a::csel(false, 0, 0, r, a::IP0, r, ast::pick(signed, a::GT, a::HI)));
        if signed {
            self.mov_imm(a::IP0 as u8, ~hi & 0xFFFFFFFF, false);
            self.emit(a::addsub_reg(false, 1, true, a::ZR, r, a::IP0, 0, 0));
            self.emit(a::csel(false, 0, 0, r, a::IP0, r, a::LT));
        }
    }

    // Whether vector conversion `t` has one NEON form (`neon_conv`) and both its vectors are in v registers.
    const fn conv_reg(self: &Self, t: Inst) bool {
        return conv_reg_of(self.cr.b(), t);
    }

    // 64-bit lane multiply of `i64x2` vectors `va` and `vb` into `i` via 32-bit partial products.
    fn mul64_reg(self: &mut Self, i: u32, va: Value, vb: Value) {
        let rx = (self.vec_use(va, V0 + 30) - V0) as u32;
        let ry = (self.vec_use(vb, V0 + 31) - V0) as u32;
        let al = (self.tmp(true) - V0) as u32;
        let bl = (self.tmp(true) - V0) as u32;
        let hi = (self.tmp(true) - V0) as u32;
        let rd = (self.vec_def(i) - V0) as u32;
        // al = a.lo, bl = b.lo, hi = a.hi * b.lo + b.hi * a.lo, rd = umull(a.lo, b.lo) + (hi << 32).
        self.emit(a::v2op(false, 0x12, 2, al, rx));
        self.emit(a::v2op(false, 0x12, 2, bl, ry));
        self.emit(0x0F208400 | rx << 5 | hi);
        self.emit(a::v3op(false, a::V3_MUL, 2, hi, hi, bl));
        self.emit(0x0F208400 | ry << 5 | rd);
        self.emit(a::v3op(false, 0x12, 2, hi, rd, al));
        self.emit(0x2EA0C000 | bl << 16 | al << 5 | rd);
        self.emit(a::v2op(false, 0x33, 2, hi, hi));
        self.emit(a::v3op(true, a::V3_ADD, 3, rd, rd, hi));
    }

    // A vector conversion of LIR (O_SEXT .. O_UITOFP on vectors): one NEON instruction (`neon_conv`)
    // or a two-instruction NEON sequence (`i32/u32 <-> f64`, `f32 -> i64/u64`) in v registers.
    fn vec_convert(self: &mut Self, i: u32, t: Inst) {
        let op = t.op;
        let fl = lane_type(self.cr.vt(t.a));
        let tl = lane_type(t.ty);
        if op == O_TRUNC && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_LSHR {
            let sh = self.cr.b().insts[t.a as usize];
            let k = self.cr.lv.vshimm(self.cr.b(), sh);
            let tb = type_bytes(tl, 8);
            let rx = (self.vec_use(sh.a, V0 + 30) - V0) as u32;
            let rd = (self.vec_def(i) - V0) as u32;
            self.emit(0x0F008400u32 | tb * 16 - k << 16 | rx << 5 | rd);
            return;
        }
        let w = neon_conv(op, fl, tl);
        if w != NONE {
            // The forms between widths read or write the low 8 bytes (Q = 0).
            let same = type_bytes(fl, 8) == type_bytes(tl, 8);
            let nb = ast::pick(same, type_bytes(t.ty, 8), 8u32);
            self.neon_reg(w, i, t.a, VNONE, VNONE, nb);
            return;
        }
        let rx = (self.vec_use(t.a, V0 + 30) - V0) as u32;
        let rd = (self.vec_def(i) - V0) as u32;
        if (op == O_SITOFP || op == O_UITOFP) && fl == T_I32 && tl == T_F64 {
            // SXTL/UXTL.2D then SCVTF/UCVTF.2D.
            let ext = neon_conv(ast::pick(op == O_SITOFP, O_SEXT, O_ZEXT), T_I32, T_I64);
            let cvt = neon_conv(op, T_I64, T_F64) | 1u32 << 30;
            self.emit(ext | rx << 5 | rd);
            self.emit(cvt | rd << 5 | rd);
        } else if (op == O_FPTOSI || op == O_FPTOUI) && fl == T_F64 && tl == T_I32 {
            // FCVTZS/FCVTZU.2D then SQXTN/UQXTN.2S (or XTN.2S when unchecked).
            let cvt = neon_conv(op, T_F64, T_I64) | 1u32 << 30;
            self.emit(cvt | rx << 5 | rd);
            let nar = if t.aux == CV_UNCHECKED {
                a::v2op(false, 0x12, 2, rd, rd)
            } else {
                a::v2op(false, ast::pick(op == O_FPTOSI, 0x14u32, 0x34), 2, rd, rd)
            };
            self.emit(nar);
        } else {
            // FCVTL.2D then FCVTZS/FCVTZU.2D (`f32x2 -> i64x2/u64x2`).
            self.emit(neon_conv(O_FPEXT, T_F32, T_F64) | rx << 5 | rd);
            self.emit(neon_conv(op, T_F64, T_I64) | 1u32 << 30 | rd << 5 | rd);
        }
    }

    // A portable vector operation (`O_VOP`), kept by `keeps_vop` for NEON/SVE emission.
    fn vop(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            // The sum of a lane mask's bits its masked accesses read (`lv::FOLD_PRED`), or the `or` of the
            // lanes each equality with 0 tests (`lv::FOLD_ANY_BITS`, `compare`).
            return true;
        }
        let mut ops: [Value; 4] = [VNONE, VNONE, VNONE, VNONE];
        let mut tys: [u8; 4] = [T_NONE, T_NONE, T_NONE, T_NONE];
        let (code, sg) = gc::vop_unpack(&self.cr, t, &mut ops, &mut tys);
        let simd = code >= core::OP_SIMD && code < core::OP_CMP_LANES;
        let rule = if simd {
            core::simd_op((code - core::OP_SIMD) as u8).rule
        } else {
            0u8
        };
        let sc = if simd {
            (code - core::OP_SIMD) as u8
        } else {
            0u8
        };
        if (sc == core::SIMD_LOAD_MASKED_PTR || sc == core::SIMD_STORE_MASKED_PTR) && Gen::masked_reg(self.cr.b(), t) {
            self.masked_in_reg(i, sc == core::SIMD_STORE_MASKED_PTR, &ops, &tys);
            return true;
        }
        if self.cr.lv.ld3_field(self.cr.b(), i) != NONE {
            self.ld3(i, t);
            return true;
        }
        let pp = lv::classify_perm(self.cr.b(), t);
        if pp.kind != lv::PK_NONE && in_vreg(t.ty) {
            self.emit_perm(i, t, pp, &ops);
            return true;
        }
        if self.tbl_swizzle(t) {
            let rv = self.vec_use(ops[0], V0 + 30);
            let rx = self.vec_use(ops[1], V0 + 31);
            let rd = self.def_step(i);
            self.emit(
                0x0E000000 | a::on(type_bytes(t.ty, 8) == 16, 1u32 << 30) | (rx - V0) as u32 << 16 | (rv - V0) as u32 << 5 | (rd - V0) as u32,
            );
            return true;
        }
        if rule == core::SR_REDUCE && in_vreg(tys[0]) && self.reduce_reg(i, t, sc, sg, ops[0], tys[0]) {
            return true;
        }
        if sc == core::SIMD_GATHER_UNCHECKED && Gen::gather_reg(self.cr.b(), t) {
            self.gather_in_reg(i, &ops, &tys);
            return true;
        }
        if code == core::OP_SHL_SCALAR || code == core::OP_SHR_SCALAR {
            let lt = lane_type(tys[0]);
            let lb = type_bits(lt, 8);
            let cnt = self.reg(ops[1]);
            let kr = self.tmp(false);
            self.emit(a::logic_imm(true, 0, kr, cnt, a::logical_imm(lb - 1, true)));
            let nb = type_bytes(t.ty, 8);
            let eb = type_bytes(lt, 8);
            if code == core::OP_SHR_SCALAR {
                self.emit(a::addsub_reg(true, 1, false, kr, a::ZR, kr, 0, 0));
            }
            self.emit(0x0E000C00 | a::on(nb == 16, 1u32 << 30) | eb << 16 | kr as u32 << 5 | 31);
            let u = code == core::OP_SHL_SCALAR || !sg;
            let w = a::on(u, 0x20000000) | 0x0E204400 | vsize(eb) << 22;
            self.neon_reg_m(w, i, ops[0], 31, nb);
            return true;
        }
        assert(simd, "a64gen: unlowered vector operation");
        self.vlanes(i, t, sc, sg, &ops, &tys);
        return true;
    }
}

const fn a64_gp_arg(k: u32) u8 {
    return k as u8;
}

extend Gen {
    // The lane rules (`SR_VEC`, `SR_MASK`, `SR_CHOOSE`, `SR_LANES`, `SR_CHANGED`, `SR_BITCAST`, `SR_HALF`,
    // `SR_CONCAT`, `SR_ANY`) of `SIMD_*` code `c`, as the evaluator's `vlanes`.
    fn vlanes(self: &mut Self, i: u32, t: Inst, c: u8, sg: bool, ops: &[Value; 4], tys: &[u8; 4]) {
        let (rule, vt, lt, eb, n, nb) = gc::vlanes_meta(t, c, tys);
        let fl = is_float(lt);
        // A mask (`Mask<N>`, one bit per lane) of vectors in v registers, and a choice by one: lane masks.
        let lane_test = c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE || fl && (c == core::SIMD_IS_NAN || c == core::SIMD_IS_INF || c == core::SIMD_IS_FINITE || c == core::SIMD_IS_SIGN_NEG);
        if n >= 2 && in_vreg(vt) && (rule == core::SR_MASK && lane_test || rule == core::SR_CHOOSE) {
            if rule == core::SR_CHOOSE {
                self.choose_reg(i, ops, lt, nb);
            } else {
                self.mask_reg(i, c, sg, lt, nb, ops);
            }
            return;
        }
        if c == core::SIMD_ABS_DIFF && in_vreg(t.ty) && in_vreg(vt) && (eb < 8 || nb == 16) {
            if eb < 8 {
                // UABD or SABD.
                self.neon_reg(a::on(!sg, 0x20000000) | 0x0E207400 | vsize(eb) << 22, i, ops[0], ops[1], VNONE, nb);
                return;
            }
            let rx = (self.vec_use(ops[0], V0 + 30) - V0) as u32;
            let ry = (self.vec_use(ops[1], V0 + 31) - V0) as u32;
            let m = (self.tmp(true) - V0) as u32;
            let d1 = (self.tmp(true) - V0) as u32;
            let d2 = (self.tmp(true) - V0) as u32;
            let rd = (self.def_step(i) - V0) as u32;
            self.emit(a::v3op(true, ast::pick(sg, 0x06u32, 0x26), 3, m, rx, ry));
            self.emit(a::v3op(true, a::V3_SUB, 3, d1, rx, ry));
            self.emit(a::v2op(true, a::V2_NEG, 3, d2, d1));
            self.emit(0x6E601C00 | d2 << 16 | d1 << 5 | m);
            if rd != m {
                self.emit(a::vmov(true, rd, m));
            }
            return;
        }
        if !fl && eb == 8 && nb == 16 && in_vreg(t.ty) {
            if c == core::SIMD_WRAP_MUL {
                self.mul64_reg(i, ops[0], ops[1]);
                return;
            }
            if c == core::SIMD_MIN || c == core::SIMD_MAX {
                let rx = (self.vec_use(ops[0], V0 + 30) - V0) as u32;
                let ry = (self.vec_use(ops[1], V0 + 31) - V0) as u32;
                let m = (self.tmp(true) - V0) as u32;
                let rd = (self.def_step(i) - V0) as u32;
                self.emit(a::v3op(true, ast::pick(sg, 0x06u32, 0x26), 3, m, rx, ry));
                let pick_t = ast::pick(c == core::SIMD_MAX, rx, ry);
                let pick_f = ast::pick(c == core::SIMD_MAX, ry, rx);
                self.emit(0x6E601C00 | pick_f << 16 | pick_t << 5 | m);
                if rd != m {
                    self.emit(a::vmov(true, rd, m));
                }
                return;
            }
        }
        if (c == core::SIMD_POPCNT || c == core::SIMD_CLZ || c == core::SIMD_BSWAP) && in_vreg(t.ty) && vt == t.ty && bits_in_reg(
            c,
            eb,
        ) {
            let q = nb == 16;
            let rx = self.vec_use(ops[0], V0 + 30);
            let rd = self.def_step(i);
            let (d, x) = ((rd - V0) as u32, (rx - V0) as u32);
            if c == core::SIMD_CLZ {
                self.emit(a::v2op(q, a::V2_CLZ, vsize(eb), d, x));
            } else if c == core::SIMD_BSWAP {
                // REV16, REV32 or REV64 of the bytes.
                self.emit(
                    a::v2op(q, ast::pick(eb == 2, a::V2_REV16, ast::pick(eb == 4, a::V2_REV32, a::V2_REV64)), 0, d, x),
                );
            } else {
                // The bytes' counts, summed in pairs (UADDLP) up to the lane's width.
                self.emit(a::v2op(q, a::V2_CNT, 0, d, x));
                let mut s: u32 = 0;
                // Each step doubles the width: at most 3 steps.
                while 1u32 << s < eb {
                    self.emit(a::v2op(q, a::V2_UADDLP, s, d, d));
                    s += 1;
                }
            }
            return;
        }
        if rule == core::SR_BITCAST && in_vreg(t.ty) && in_vreg(vt) && type_bytes(t.ty, 8) == nb {
            // The same bits in a register: a copy.
            let rx = self.vec_use(ops[0], V0 + 30);
            let rd = self.def_step(i);
            if rd != rx {
                self.emit(a::vmov(nb == 16, rd - V0, rx - V0));
            }
            return;
        }
        if rule == core::SR_MASKED && in_vreg(t.ty) && n <= 4 {
            // `SIMD_COMPRESS` / `SIMD_EXPAND`: single `TBX` lookup against a deduplicated 16-byte LUT
            // whose inactive lanes hold `0xFF` so `rd` (initialized to `fill`) keeps them unchanged.
            let comp = c == core::SIMD_COMPRESS;
            let rows = 1u32 << n;
            let mut ws: [u64; 32] = [0; 32];
            for r in 0..rows {
                let mut row: [u8; 16] = [0xFF; 16];
                let mut pos: u32 = 0;
                for k in 0..n {
                    if (r >> k & 1) != 0 {
                        let (dst_l, src_l) = ast::pick(comp, (pos, k), (k, pos));
                        for j in 0..eb {
                            row[(dst_l * eb + j) as usize] = (src_l * eb + j) as u8;
                        }
                        pos += 1;
                    }
                }
                let mut lo: u64 = 0;
                let mut hi: u64 = 0;
                for j in 0..8u32 {
                    lo |= row[j as usize] as u64 << (8 * j) as u64;
                    hi |= row[(8 + j) as usize] as u64 << (8 * j) as u64;
                }
                ws[(2 * r) as usize] = lo;
                ws[(2 * r + 1) as usize] = hi;
            }
            let tk = self.cr.const_sym("__sc_ce.", ws[0..(2 * rows) as usize]);
            let rm = self.reg(ops[0]);
            let mut rv = (self.vec_use(ops[1], V0 + 30) - V0) as u32;
            let rf = (self.vec_use(ops[2], V0 + 31) - V0) as u32;
            let idx = (self.tmp(true) - V0) as u32;
            let rd = (self.def_step(i) - V0) as u32;
            if rd == rv && rd != rf {
                let s = (self.tmp(true) - V0) as u32;
                self.emit(a::vmov(nb == 16, s, rv));
                rv = s;
            }
            if rd != rf {
                self.emit(a::vmov(nb == 16, rd, rf));
            }
            self.reloc(a::R_PAGE21, tk, 0);
            self.emit(a::adr(true, a::IP0, 0));
            self.reloc(a::R_PAGEOFF12, tk, 0);
            self.emit(a::add_imm(true, a::IP0, a::IP0, 0));
            self.emit(a::logic_imm(true, 0, a::IP1, rm, a::logical_imm(rows - 1, true)));
            self.emit(a::ldst_reg(a::M_VQ, true, idx, a::IP0, a::IP1, true));
            self.emit(0x0E001000 | a::on(nb == 16, 1u32 << 30) | idx << 16 | rv << 5 | rd);
            return;
        }
        if rule == core::SR_HALF && nb == 16 && type_bytes(t.ty, 8) == 8 {
            // A half of a register: the low one its D view (`def_from` copies it when the vector lives on),
            // the high one moved down (EXT #8).
            let rx = self.vec_use(ops[0], V0 + 30);
            if c == core::SIMD_HIGH_HALF {
                let rd = self.def_step(i);
                self.emit(0x6E000000 | (rx - V0) as u32 << 16 | 8 << 11 | (rx - V0) as u32 << 5 | (rd - V0) as u32);
                return;
            }
            let _ = self.def_from(i, ops[0], rx);
            return;
        }
        if rule == core::SR_CONCAT && nb == 8 && type_bytes(t.ty, 8) == 16 {
            let rx = (self.vec_use(ops[0], V0 + 30) - V0) as u32;
            let ry = (self.vec_use(ops[1], V0 + 31) - V0) as u32;
            let rd = (self.def_step(i) - V0) as u32;
            self.emit(0x4EC03800 | ry << 16 | rx << 5 | rd);
            return;
        }
        let mask = rule == core::SR_MASK || rule == core::SR_CHANGED;
        let mut un = false;
        let mut fma = false;
        let w = if mask || rule != core::SR_VEC || nb < 8 {
            NONE
        } else {
            neon_of_simd(c, lt, sg, (t.aux & VOP_NUM) != 0, &mut un, &mut fma)
        };
        if w != NONE && in_vreg(t.ty) {
            if fma {
                let sp_v = if (ops[1] & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[ops[1] as usize] {
                    ops[1]
                } else if (ops[0] & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[ops[0] as usize] {
                    ops[0]
                } else {
                    VNONE
                };
                if sp_v != VNONE {
                    let other = ast::pick(sp_v == ops[1], ops[0], ops[1]);
                    let sp = self.cr.b().insts[sp_v as usize];
                    let is_ext = (sp.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[sp.a as usize];
                    let (rm, k) = if is_ext {
                        let x = self.cr.b().insts[sp.a as usize];
                        (self.vec_use(x.a, V0 + 31), x.aux as u32)
                    } else {
                        (self.reg(sp.a), 0u32)
                    };
                    let rn = self.vec_use(other, ast::pick(rm == V0 + 30, V0 + 31, V0 + 30));
                    let dbl = lt == T_F64;
                    let (h, l) = if dbl {
                        (k, 0u32)
                    } else {
                        (k >> 1, k & 1)
                    };
                    let we = 0x0F801000u32 | a::on(nb == 16, 1u32 << 30) | a::on(dbl, 1u32 << 22) | l << 21 | h << 11;
                    self.accumulate(we, i, ops[2], rn, rm);
                } else {
                    self.neon_reg(w, i, ops[0], ops[1], ops[2], nb);
                }
            } else if un {
                self.neon_reg(w, i, ops[0], VNONE, VNONE, nb);
            } else {
                self.neon_reg(w, i, ops[0], ops[1], VNONE, nb);
            }
            return;
        }
        gc::sync_ops(self, ops, 16);
        if w != NONE {
            let d = self.cr.mdef(i);
            if fma {
                self.neon(w, d, ops[0], ops[1], ops[2], nb);
            } else if un {
                self.neon(w, d, ops[0], VNONE, VNONE, nb);
            } else {
                self.neon(w, d, ops[0], ops[1], VNONE, nb);
            }
            return;
        }
    }

    const fn gather_reg(b: &Body, t: Inst) bool {
        if t.b != 4 {
            return false;
        }
        let it = b.type_of(b.pool[(t.a + 1) as usize]);
        return in_vreg(t.ty) && in_vreg(it) && lanes(it) == lanes(t.ty) && type_bytes(lane_type(it), 8) >= 4;
    }

    // Whether masked access `t` of `b` through a pointer (pointer, mask, vector) runs in a v register.
    const fn masked_reg(b: &Body, t: Inst) bool {
        return t.b == 3 && in_vreg(b.type_of(b.pool[(t.a + 2) as usize]));
    }

    fn masked_in_reg(self: &mut Self, i: u32, store: bool, ops: &[Value; 4], tys: &[u8; 4]) {
        if (ops[1] & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[ops[1] as usize] {
            self.masked_pred(i, store, ops, tys);
            return;
        }
        let vt = tys[2];
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let n = lanes(vt);
        let nb = type_bytes(vt, 8);
        let mut mc: u64 = 0;
        let known = self.cr.const_of(ops[1], &mut mc);
        let full: u64 = if n >= 64 {
            ~0u64
        } else {
            (1u64 << n as u64) - 1
        };
        if known {
            mc &= full;
            if mc == 0 {
                if !store {
                    let rv = self.vec_use(ops[2], V0 + 31);
                    let rd = self.vec_def(i);
                    if rd != rv {
                        self.emit(a::vmov(nb == 16, rd - V0, rv - V0));
                    }
                }
                return;
            }
            if mc == full {
                let p = self.reg(ops[0]);
                let rd = if store {
                    self.vec_use(ops[2], V0 + 31)
                } else {
                    self.vec_def(i)
                };
                self.mem(ast::pick(nb == 16, a::M_VQ, a::M_VD), !store, rd, p, 0);
                return;
            }
            let ones = mc.count_ones() as u32;
            let pb = ones * eb;
            if mc == (1u64 << ones as u64) - 1 && (pb == 4 || pb == 8 || pb == 12) {
                let p = self.reg(ops[0]);
                let rv = self.vec_use(ops[2], V0 + 31);
                let rd = if store {
                    rv
                } else {
                    let r = self.vec_def(i);
                    if r != rv {
                        self.emit(a::vmov(nb == 16, r - V0, rv - V0));
                    }
                    r
                };
                if pb == 4 {
                    if store {
                        self.mem(a::M_VS, false, rd, p, 0);
                    } else {
                        self.emit(0x0D408000 | p as u32 << 5 | (rd - V0) as u32);
                    }
                    return;
                }
                if store {
                    self.mem(a::M_VD, false, rd, p, 0);
                } else {
                    self.emit(0x0D408400 | p as u32 << 5 | (rd - V0) as u32);
                }
                if pb == 12 {
                    let x = self.tmp(false);
                    let im32: u32 = (2 << 1 | 1) << 2;
                    if store {
                        self.emit(0x0E003C00 | im32 << 16 | (rd - V0) as u32 << 5 | x as u32);
                        self.mem(a::M_W, false, x, p, 8);
                    } else {
                        self.mem(a::M_W, true, x, p, 8);
                        self.emit(0x4E001C00 | im32 << 16 | x as u32 << 5 | (rd - V0) as u32);
                    }
                }
                return;
            }
        }
        let act = if known {
            NOREG
        } else {
            self.reg(ops[1])
        };
        let p = self.reg(ops[0]);
        let x = self.tmp(false);
        let rv = self.vec_use(ops[2], V0 + 31);
        let rd = if store {
            rv
        } else {
            let r = self.vec_def(i);
            if r != rv {
                self.emit(a::vmov(nb == 16, r - V0, rv - V0));
            }
            r
        };
        for k in 0..n {
            if known && (mc >> k as u64 & 1) == 0 {
                continue;
            }
            let w0 = self.code.len() as u32;
            if !known {
                self.emit(a::tbz(false, act, k, 0));
            }
            let im = (k << 1 | 1) << eb.trailing_zeros() as u32;
            if k == 0 {
                // Lane 0 is at the pointer itself: LD1 or ST1 of the one lane (0D40 or 0D00, the lane's size
                // in its opcode and size fields), no general register between.
                let sz: [u32; 4] = [0x0000, 0x4000, 0x8000, 0x8400];
                self.emit(
                    0x0D000000 | a::on(!store, 1u32 << 22) | sz[eb.trailing_zeros()] | p as u32 << 5 | (rd - V0) as u32,
                );
            } else if store {
                // UMOV x, rd.T[k]; its bytes at p + k * eb.
                self.emit(0x0E003C00 | a::on(eb == 8, 1u32 << 30) | im << 16 | (rd - V0) as u32 << 5 | x as u32);
                self.mem(lane_st(lt, true), false, x, p, k * eb);
            } else {
                self.mem(lane_ld(lt, false, true), true, x, p, k * eb);
                self.emit(0x4E001C00 | im << 16 | x as u32 << 5 | (rd - V0) as u32);
            }
            if !known {
                self.here(w0);
            }
        }
    }

    // Masked load (into vector `i`) or `store` through a pointer whose mask an SVE predicate governs
    // (`lv::FOLD_PRED`, `pred_mask`): PTRUE of the vector's lanes into p7, then into p0 the lane comparison
    // whose bits the mask is (`SVE_CMP`), or CMPNE of the lane mask's lanes, unless p0 holds them already
    // (`pv`); then LD1 (a lane mask's fallback lanes where it is 0, by BIF) or ST1.
    fn masked_pred(self: &mut Self, i: u32, store: bool, ops: &[Value; 4], tys: &[u8; 4]) {
        let vt = tys[2];
        let nb = type_bytes(vt, 8);
        let sz = type_bytes(lane_type(vt), 8).trailing_zeros() as u32;
        let n = lanes(vt);
        let (c, v, w) = pred_mask(self.cr.b(), self.cr.b().insts[i as usize]);
        let rm = self.vec_use(v, V0 + 30) as u32 - V0 as u32;
        let p = self.reg(ops[0]) as u32;
        if self.pv != ops[1] || self.psz != sz || self.calls_in(self.pat, self.code.len() as u32) {
            self.set_pred(c, v, w, sz, n);
            self.pv = ops[1];
        }
        if store {
            let rv = self.vec_use(ops[2], V0 + 31);
            self.emit(a::sve_st1(sz, rv - V0, 0, p));
            return;
        }
        if zero_vec(self.cr.b(), ops[2]) {
            let rd = self.vec_def(i);
            self.emit(a::sve_ld1(sz, rd - V0, 0, p));
            return;
        }
        let rf = self.vec_use(ops[2], V0 + 31);
        let x = self.tmp(true);
        self.emit(a::sve_ld1(sz, x - V0, 0, p));
        // BIF x, rf, rm: rf's lanes where rm's are 0.
        self.emit(0x2EE01C00 | a::on(nb == 16, 1u32 << 30) | rm << 16 | (rf - V0) as u32 << 5 | (x - V0) as u32);
        let rd = self.vec_def(i);
        if rd != x {
            self.emit(a::vmov(nb == 16, rd - V0, x - V0));
        }
    }

    // Unchecked gather `ops` (`gather_reg`) into vector `i`: the fallback's copy, then per lane the mask
    // allows (every lane for a constant mask of all of them) the index by UMOV, the element's load and
    // INS into its lane.
    fn gather_in_reg(self: &mut Self, i: u32, ops: &[Value; 4], tys: &[u8; 4]) {
        let vt = tys[3];
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let ib = type_bytes(lane_type(tys[1]), 8);
        let n = lanes(vt);
        let nb = type_bytes(vt, 8);
        let mut mc: u64 = 0;
        let all = trunc_bits(~0u64, n);
        let act = if self.cr.const_of(ops[2], &mut mc) && (mc & all) == all {
            NOREG
        } else {
            self.reg(ops[2])
        };
        let r0 = self.reg(ops[0]);
        let p = self.tmp(false);
        self.mem(a::M_X, true, p, r0, 0);
        let ix = self.tmp(false);
        let x = self.tmp(false);
        let ri = self.vec_use(ops[1], V0 + 30) as u32 - V0 as u32;
        let rf = self.vec_use(ops[3], V0 + 31);
        let rd = self.vec_def(i);
        if rd != rf {
            self.emit(a::vmov(nb == 16, rd - V0, rf - V0));
        }
        let s = eb.trailing_zeros() as u32;
        for k in 0..n {
            let w0 = self.code.len() as u32;
            if act != NOREG {
                self.emit(a::tbz(false, act, k, 0));
            }
            // UMOV ix, ri.T[k]; the element at p + (ix << s); INS rd.T[k] from it.
            let im = (k << 1 | 1) << ib.trailing_zeros() as u32;
            self.emit(0x0E003C00 | a::on(ib == 8, 1u32 << 30) | im << 16 | ri << 5 | ix as u32);
            self.emit(a::addsub_reg(true, 0, false, x, p, ix, 0, s));
            self.mem(lane_ld(lt, false, true), true, x, x, 0);
            let em = (k << 1 | 1) << eb.trailing_zeros() as u32;
            self.emit(0x4E001C00 | em << 16 | x as u32 << 5 | (rd - V0) as u32);
            if act != NOREG {
                self.here(w0);
            }
        }
    }

    fn call_rt(self: &mut Self, name: str) {
        let s = self.cr.obj().sym(name);
        self.reloc(a::R_BRANCH26, s, 0);
        self.emit(a::bl(0));
    }
}

// The condition of integer comparison rule `c` (SIMD_CMP_EQ .. SIMD_CMP_GE) after `cmp`.

// The condition of float comparison rule `c` after `fcmp`: ordered, but `!=` holds for a NaN.
extend Gen {
    // Reduction `c` of vector `v` (`vt`) in NEON registers (`reduce_in_reg`).
    fn reduce_reg(self: &mut Self, i: u32, t: Inst, c: u8, sg: bool, v: Value, vt: u8) bool {
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(vt, 8);
        let n = nb / eb;
        if !reduce_in_reg(c, vt, t.ty) {
            return false;
        }
        if c == core::SIMD_REDUCE_AND || c == core::SIMD_REDUCE_OR || c == core::SIMD_REDUCE_XOR {
            self.reduce_bits(i, c, v, eb, nb);
            return true;
        }
        let s = (self.vec_use(v, V0 + 31) - V0) as u32;
        if is_float(lt) {
            let rd = (self.def(i) - V0) as u32;
            if c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_MUL_TREE {
                let mut p = s;
                if n == 4 {
                    self.emit(0x6E000000 | s << 16 | 8 << 11 | s << 5 | 30);
                    if c == core::SIMD_REDUCE_ADD_TREE {
                        self.emit(0x0E20D400 | 30 << 16 | s << 5 | 30);
                    } else {
                        self.emit(a::v3op(false, a::V3_FMUL, 0, 30, s, 30));
                    }
                    p = 30;
                }
                if c == core::SIMD_REDUCE_ADD_TREE {
                    self.emit(0x7E30D800 | (eb == 8) as u32 << 22 | p << 5 | rd);
                } else {
                    self.emit(0x6E000000 | p << 16 | eb << 11 | p << 5 | 31);
                    self.emit(a::fp2(eb == 8, a::FP_MUL, rd, p, 31));
                }
                return true;
            }
            let num = c == core::SIMD_REDUCE_MIN_NUM || c == core::SIMD_REDUCE_MAX_NUM;
            let min = c == core::SIMD_REDUCE_MIN_NUM || c == core::SIMD_REDUCE_MINIMUM;
            let mut src = s;
            if num {
                // Quiet sNaNs before FMINNMV/FMAXNMV/FMINNMP/FMAXNMP.
                self.emit(a::v3op(nb == 16, 0x1E, (eb == 8) as u32, 30, s, s));
                src = 30;
            }
            let base: u32 = if n == 4 {
                ast::pick(num, ast::pick(min, 0x6EB0C800u32, 0x6E30C800), ast::pick(min, 0x6EB0F800u32, 0x6E30F800))
            } else {
                ast::pick(num, ast::pick(min, 0x7EB0C800u32, 0x7E30C800), ast::pick(min, 0x7EB0F800u32, 0x7E30F800)) | (eb == 8) as u32 << 22
            };
            self.emit(base | src << 5 | rd);
            return true;
        }
        if n == 2 && eb == 8 && c != core::SIMD_REDUCE_ADD {
            let rd = self.def(i);
            let t1 = self.tmp(false);
            self.emit(0x4E083C00 | s << 5 | rd as u32);
            self.emit(0x4E183C00 | s << 5 | t1 as u32);
            self.emit(a::addsub_reg(true, 1, true, a::ZR, rd, t1, 0, 0));
            let cc = if c == core::SIMD_REDUCE_MAX {
                ast::pick(sg, a::GT, a::HI)
            } else {
                ast::pick(sg, a::LT, a::LO)
            };
            self.emit(a::csel(true, 0, 0, rd, rd, t1, cc));
            self.cr.va.index_mut(i as usize).clean = true;
            return true;
        }
        if n == 2 && eb == 8 {
            self.emit(0x5EF1B800 | s << 5 | 31); // ADDP Dd, Vn.2D
        } else if n == 2 {
            // ADDP, SMAXP, UMAXP, SMINP or UMINP Vd.2S of the vector with itself.
            let pw: u32 = if c == core::SIMD_REDUCE_ADD {
                0x0E20BC00
            } else if c == core::SIMD_REDUCE_MAX {
                a::on(!sg, 0x20000000) | 0x0E20A400
            } else {
                a::on(!sg, 0x20000000) | 0x0E20AC00
            };
            self.emit(pw | vsize(eb) << 22 | s << 16 | s << 5 | 31);
        } else {
            let base: u32 = if c == core::SIMD_REDUCE_ADD {
                0x0E31B800
            } else if c == core::SIMD_REDUCE_MAX {
                a::on(!sg, 0x20000000) | 0x0E30A800
            } else {
                a::on(!sg, 0x20000000) | 0x0E31A800
            };
            self.emit(base | a::on(nb == 16, 1u32 << 30) | vsize(eb) << 22 | s << 5 | 31);
        }
        let rd = self.def(i) as u32;
        // UMOV Wd or Xd, V31.<lane>[0].
        self.emit(a::on(eb == 8, 0x40000000) | 0x0E003C00 | eb << 16 | 31 << 5 | rd);
        self.cr.va.index_mut(i as usize).clean = true;
        return true;
    }

    // Bitwise reduction `c` (`and`, `or`, `xor`) of instruction `i` over vector `v` of `nb` bytes (8 or 16)
    // with lanes of `eb` bytes: a 16-byte vector's high half (EXT) combined with its low one in v31 (v30), those 8
    // bytes moved to the result's x register (FMOV), whose halves combine (the shifted-register form) down to
    // a lane. The bits above the lane are not cleared.
    // An `or` of lane masks (every lane all zeros or all ones) of up to 4-byte lanes, but two of them (UMAXV
    // has no 2S form), is their unsigned maximum: one UMAXV into v31 (v30), then FMOV.
    fn reduce_bits(self: &mut Self, i: u32, c: u8, v: Value, eb: u32, nb: u32) {
        let s = (self.vec_use(v, V0 + 31) - V0) as u32;
        if (c == core::SIMD_REDUCE_OR || c == core::SIMD_REDUCE_AND) && eb <= 4 && nb / eb > 2 && lane_mask(
            self.cr.b(),
            v,
            lv::MASK_DEPTH,
        ) {
            let tv: u32 = ast::pick(s == 31, 30, 31);
            let base: u32 = ast::pick(c == core::SIMD_REDUCE_OR, 0x2E30A800, 0x2E31A800);
            self.emit(base | (nb == 16) as u32 << 30 | eb.trailing_zeros() as u32 << 22 | s << 5 | tv);
            let rd = self.def(i) as u32;
            self.emit(a::fmov_gv(false, false, rd, tv));
            // FMOV from the lane's S register clears the bits above it.
            self.cr.va.index_mut(i as usize).clean = true;
            return;
        }
        let mut lo = s;
        if nb == 16 {
            // EXT Vt.16B, Vs.16B, Vs.16B, #8, then AND, ORR or EOR Vt.8B, Vt.8B, Vs.8B: t is v31, or v30 when
            // the vector came into v31 from memory.
            let tv: u32 = ast::pick(s == 31, 30, 31);
            self.emit(0x6E000000 | s << 16 | 8 << 11 | s << 5 | tv);
            let vop: u32 = if c == core::SIMD_REDUCE_AND {
                0x0E201C00
            } else if c == core::SIMD_REDUCE_OR {
                0x0EA01C00
            } else {
                0x2E201C00
            };
            self.emit(vop | s << 16 | tv << 5 | tv);
            lo = tv;
        }
        let rd = self.def(i) as u32;
        self.emit(a::fmov_gv(true, false, rd, lo));
        let opc: u32 = if c == core::SIMD_REDUCE_AND {
            0
        } else if c == core::SIMD_REDUCE_OR {
            1
        } else {
            2
        };
        // Halves of 32, 16 and 8 bits down to the lane: at most 3 steps.
        let mut w: u32 = 32;
        while w >= eb * 8 {
            self.emit(a::logic_reg(true, opc, false, rd, rd, rd, 1, w));
            w = w / 2;
        }
    }

    // A float reduction (`vreduce`) of rule `c` into an `at` result over the `n` lanes (of `lt`) of operand 0
    // (and 1 for `dot`).
}

extend Gen {
    // System operation `t` (`i`, `O_SYS`): the instructions the inline assembly it replaces held.
    fn sys(self: &mut Self, i: u32, t: Inst) bool {
        let s = t.aux;
        if s == SYS_BARRIER || s == SYS_KEEP {
            return true;
        }
        if s == SYS_SPIN {
            self.emit(a::ISB);
            return true;
        }
        if s == SYS_SFENCE {
            self.emit(a::DMB_ISHST);
            return true;
        }
        if sys_is_prefetch(s) {
            let ra = self.reg(t.a);
            let prfop = if s == SYS_PREFETCH_R0 {
                0u32 // pldl1keep
            } else if s == SYS_PREFETCH_RNTA {
                1u32 // pldl1strm
            } else if s == SYS_PREFETCH_R1 {
                2u32 // pldl2keep
            } else if s == SYS_PREFETCH_R2 {
                4u32 // pldl3keep
            } else if s == SYS_PREFETCH_W0 {
                16u32 // pstl1keep
            } else if s == SYS_PREFETCH_WNTA {
                17u32 // pstl1strm
            } else if s == SYS_PREFETCH_W1 {
                18u32 // pstl2keep
            } else {
                20u32 // pstl3keep
            };
            self.emit(a::prfm(prfop, ra, 0));
            return true;
        }
        if s == SYS_SVE {
            // The start-up's byte `__sc_sve`: through its address slot where another object may interpose
            // it (`got_global`), else at its page offset.
            let rd = self.def(i) as u32;
            let os = self.cr.obj().sym("__sc_sve");
            let got = self.elf && self.cr.p().pic;
            self.reloc(ast::pick(got, a::R_GOT_PAGE21, a::R_PAGE21), os, 0);
            self.emit(a::adr(true, rd, 0));
            if got {
                self.reloc(a::R_GOT_PAGEOFF12, os, 0);
                self.emit(a::ldst_uimm(a::M_X, true, rd, rd, 0));
            } else {
                self.reloc(a::R_PAGEOFF12, os, 0);
            }
            // LDRB zero-extends.
            self.emit(a::ldst_uimm(a::M_B, true, rd, rd, 0));
            self.cr.va.index_mut(i as usize).clean = true;
            return true;
        }
        if s == SYS_CYCLES || s == SYS_SVL || s == SYS_TPIDRRO {
            let rd = self.def(i);
            self.emit(
                if s == SYS_CYCLES {
                    a::mrs_cntvct(rd)
                } else if s == SYS_SVL {
                    a::rdsvl1(rd)
                } else {
                    a::mrs_tpidrro(rd)
                },
            );
            return true;
        }
        if s == SYS_FPSAVE {
            let ra = self.reg(t.a);
            self.emit(a::mrs_fpcr(a::IP0));
            self.mem(a::M_X, false, a::IP0 as u8, ra, 0);
            return true;
        }
        return self.cr.refuse("a system operation of another processor");
    }

    // Inline assembly (`O_ASM`), as GCC compiles it: the operands take the free ones of x0..x15 and
    // v0..v7, v16..v29 in order, past the clobbered ones (a memory operand the register of its address,
    // a matching input its output's); a value in one of those or in a clobbered register goes to its
    // home first, the others stay. The template's operand references name the registers, and each
    // output register goes to its address after. A clobbered callee-saved register is saved by the
    // prologue and, when it holds a value, around the statement.
    fn asm_inst(self: &mut Self, i: u32, t: Inst) bool {
        let xa = self.xalloc();
        return gc::asm_inst(
            self,
            i,
            t,
            false,
            clobber_reg,
            asm_operand_text,
            xa | valloc(),
            XFIX | vfix(),
            xa,
            valloc(),
            a::IP0 as u8,
            V0 + 31,
            a::IP1 as u8,
        );
    }
}

// Name operand register `rg` of class `c` and type `ty` into `o`, under modifier `md` (0: none; `w`,
// `x`, `b`, `h`, `s`, `d`, `q`); false for a modifier the class does not take.
fn asm_operand_text(o: &mut String, c: u8, rg: u8, ty: u8, k: i64, md: u8, _out: bool) bool {
    if c == gc::AK_IMM {
        if md != 0 && md != b'c' {
            return false;
        }
        o.push_i64(k);
        return true;
    }
    if c == gc::AK_MEM {
        o.format_into("[x{}]", rg);
        return md == 0;
    }
    if c == gc::AK_GP {
        let wide = if md == 0 {
            ty == T_I64 || ty == T_PTR
        } else {
            md == b'x'
        };
        if md != 0 && md != b'w' && md != b'x' {
            return false;
        }
        o.format_into(
            "{}{}",
            if wide {
                "x"
            } else {
                "w"
            },
            rg,
        );
        return true;
    }
    let l = if md != 0 {
        md
    } else if ty == T_F64 {
        b'd'
    } else {
        b's'
    };
    if l != b'b' && l != b'h' && l != b's' && l != b'd' && l != b'q' && l != b'v' {
        return false;
    }
    o.push_byte(l);
    o.push_u64(rg - V0);
    return true;
}

// The register a clobber names (`x19`, `w19`, `d8`, `v8`, `q8`, `lr`), NOREG for none (`memory`, `cc`).
const fn clobber_reg(s: str) u8 {
    if s.len() < 2 {
        return NOREG;
    }
    if s == "lr" {
        return 30;
    }
    if s == "fp" {
        return 29;
    }
    let n = switch s.slice(1, s.len()).parse_u32() {
        Some(x) => x,
        None => 99u32,
    };
    if n > 31 {
        return NOREG;
    }
    let c = s.byte_at(0);
    if c == b'x' || c == b'w' {
        return n as u8;
    }
    if c == b'v' || c == b'd' || c == b's' || c == b'q' || c == b'b' || c == b'h' || c == b'z' {
        return V0 + n as u8;
    }
    return NOREG;
}

/// Whether the arm64 generator keeps `O_VOP` or vector conversion `t` for NEON/SVE lowering.
pub(package) const fn keeps_vop(_cpu: Cpu, b: &Body, _i: u32, t: Inst) bool {
    if t.op != O_VOP {
        return conv_reg_of(b, t);
    }
    if vop_reg_of(b, t) {
        return true;
    }
    let code = (t.aux & VOP_CODE) as u32;
    if t.b == 0 || t.c != VNONE || code < core::OP_SIMD || code >= core::OP_CMP_LANES {
        return false;
    }
    let c = (code - core::OP_SIMD) as u8;
    let rule = core::simd_op(c).rule;
    let vt = b.type_of(b.pool[t.a as usize]);
    let mut un = false;
    let mut fma = false;
    return rule == core::SR_VEC && type_bytes(vt, 8) >= 8 && neon_of_simd(
        c,
        lane_type(vt),
        (t.aux & VOP_SIGNED) != 0,
        (t.aux & VOP_NUM) != 0,
        &mut un,
        &mut fma,
    ) != NONE;
}

const fn can_mul_const(sf: bool, m: u64) bool {
    if m == 0 {
        return false;
    }
    let sh_lim: u32 = ast::pick(sf, 64u32, 32u32);
    let s = m.trailing_zeros() as u32;
    let odd = m >> s as u64;
    if odd == 1 && s < sh_lim {
        return true;
    }
    if odd >= 3 && (odd - 1 & odd - 2) == 0 {
        let a = (odd - 1).trailing_zeros() as u32;
        return a < sh_lim && s < sh_lim;
    }
    if odd >= 7 && odd < u64::MAX && (odd & odd + 1) == 0 {
        let a = (odd + 1).trailing_zeros() as u32;
        return a + s < sh_lim;
    }
    return false;
}

const fn conv_reg_of(b: &Body, t: Inst) bool {
    if !is_vec(t.ty) || t.op < O_SEXT || t.op > O_UITOFP || !in_vreg(t.ty) || !in_vreg(b.type_of(t.a)) {
        return false;
    }
    let fl = lane_type(b.type_of(t.a));
    let tl = lane_type(t.ty);
    if neon_conv(t.op, fl, tl) != NONE {
        return true;
    }
    return (t.op == O_SITOFP || t.op == O_UITOFP) && fl == T_I32 && tl == T_F64 || (t.op == O_FPTOSI || t.op == O_FPTOUI) && (fl == T_F64 && tl == T_I32 || fl == T_F32 && tl == T_I64);
}

const fn tbl_swizzle_of(b: &Body, t: Inst) bool {
    let nb = type_bytes(t.ty, 8);
    return t.op == O_VOP && (t.aux & VOP_CODE) as u32 == core::OP_SIMD + core::SIMD_SWIZZLE_ZERO as u32 && t.b == 2 && t.c == VNONE && lane_type(
        t.ty,
    ) == T_I8 && (nb == 8 || nb == 16) && in_vreg(t.ty) && b.type_of(b.pool[t.a as usize]) == t.ty && b.type_of(
        b.pool[(t.a + 1) as usize],
    ) == t.ty;
}

const fn vop_reg_of(b: &Body, t: Inst) bool {
    let code = (t.aux & VOP_CODE) as u32;
    if lv::classify_perm(b, t).kind != lv::PK_NONE {
        return in_vreg(t.ty);
    }
    if tbl_swizzle_of(b, t) {
        return true;
    }
    if t.b == 0 || t.c != VNONE {
        return false;
    }
    let t0 = b.type_of(b.pool[t.a as usize]);
    if code == core::OP_SHL_SCALAR || code == core::OP_SHR_SCALAR {
        return in_vreg(t.ty) && t0 == t.ty;
    }
    if code < core::OP_SIMD || code >= core::OP_CMP_LANES {
        return false;
    }
    let c = (code - core::OP_SIMD) as u8;
    let rule = core::simd_op(c).rule;
    if rule == core::SR_BITCAST {
        return in_vreg(t.ty) && in_vreg(t0) && type_bytes(t.ty, 8) == type_bytes(t0, 8);
    }
    if rule == core::SR_HALF {
        return type_bytes(t0, 8) == 16 && type_bytes(t.ty, 8) == 8;
    }
    if rule == core::SR_CONCAT {
        return t.b == 2 && type_bytes(t0, 8) == 8 && type_bytes(t.ty, 8) == 16 && b.type_of(b.pool[(t.a + 1) as usize]) == t0;
    }
    if rule == core::SR_MASKED {
        return t.b == 3 && in_vreg(t.ty) && lanes(t.ty) <= 4 && b.type_of(b.pool[(t.a + 1) as usize]) == t.ty && b.type_of(
            b.pool[(t.a + 2) as usize],
        ) == t.ty;
    }
    if c == core::SIMD_GATHER_UNCHECKED {
        return Gen::gather_reg(b, t);
    }
    if c == core::SIMD_LOAD_MASKED_PTR || c == core::SIMD_STORE_MASKED_PTR {
        return Gen::masked_reg(b, t);
    }
    if c == core::SIMD_ABS_DIFF {
        return in_vreg(t.ty) && in_vreg(t0) && (type_bytes(lane_type(t0), 8) < 8 || type_bytes(t0, 8) == 16);
    }
    if !is_float(lane_type(t0)) && type_bytes(lane_type(t0), 8) == 8 && type_bytes(t.ty, 8) == 16 && in_vreg(t.ty) && (c == core::SIMD_WRAP_MUL || c == core::SIMD_MIN || c == core::SIMD_MAX) {
        return true;
    }
    if c == core::SIMD_POPCNT || c == core::SIMD_CLZ || c == core::SIMD_BSWAP {
        return in_vreg(t.ty) && t0 == t.ty && bits_in_reg(c, type_bytes(lane_type(t0), 8));
    }
    if rule == core::SR_CHOOSE {
        return in_vreg(t.ty) && lanes(t.ty) >= 2;
    }
    if rule == core::SR_REDUCE {
        return reduce_in_reg(c, t0, t.ty);
    }
    let lt = lane_type(t0);
    if rule == core::SR_MASK {
        let fl = is_float(lt);
        let test = c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE || fl && (c == core::SIMD_IS_NAN || c == core::SIMD_IS_INF || c == core::SIMD_IS_FINITE || c == core::SIMD_IS_SIGN_NEG);
        return test && in_vreg(t0) && lanes(t0) >= 2;
    }
    let mut un = false;
    let mut fma = false;
    return rule == core::SR_VEC && in_vreg(t.ty) && neon_of_simd(
        c,
        lt,
        (t.aux & VOP_SIGNED) != 0,
        (t.aux & VOP_NUM) != 0,
        &mut un,
        &mut fma,
    ) != NONE;
}
