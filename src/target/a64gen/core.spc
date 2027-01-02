// ARM64 code generator state, NativeGen/RegGen/Mover impls, IPRA, and frame layout.
import lir::ir as *;
import lir::ir as ir;
import lir::inline as inl;
import codegen::live as lv;
import codegen::place;
import codegen::place as *;
import codegen::gen_core as gc;
import lir::verify as lver;
import codegen::obj as ob;
import target::a64 as a;
import target::a64mir as mir;
import target::a64vmir as amir;
import target::a64vmir_isel as aisel;
import target::a64vmir_emit as aemit;
import codegen::greedy_ra as gra;
import target::aapcs64 as cc;
import codegen::abi as ab;
import ir::core as core;
import target::assembler as asmr;
import target::intrin as intrin;
import ast::ast as ast;
import target::a64gen::scalar as *;
import target::a64gen::ctrl_finish as *;
import target::a64gen::opt as *;
import target::a64gen::simd as *;

const MRS_DIT_IP0: u32 = 0xD53B42B0;
const MSR_DIT_1: u32 = 0xD503415F;
pub(module) const MSR_DIT_0: u32 = 0xD503405F;
pub(module) const ISB: u32 = 0xD5033FDF;

pub(module) const ZERO_QUADS: u32 = 8;
pub(module) const V0: u8 = 32; // vector register base: GP registers occupy 0..31, v0..v31 occupy 32..63

pub(module) const A64_MEM_INLINE: u64 = 256;
pub(module) const MEM_FAST_SET: u32 = 2048;
pub(module) const MEM_FAST_CPY: u32 = 512;
pub(module) const MEM_FAST_MOVE: u32 = 64;

const SVE_CMP: [(u32, bool); 18] = [
    (0x2400A000, false),
    (0x2400A010, false),
    (0x24008010, true),
    (0x24008000, true),
    (0x24008010, false),
    (0x24008000, false),
    (0x24000010, true),
    (0x24000000, true),
    (0x24000010, false),
    (0x24000000, false),
    (0x65006000, false),
    (0, false),
    (0x65004010, true),
    (0x65004000, true),
    (0x65004010, false),
    (0x65004000, false),
    (0, false),
    (0x65006010, false),
];

pub(module) const fn preg(pa: ab::Part) u8 {
    return pa.reg + ast::pick(pa.v, V0, 0);
}

const XALLOC: u64 = 0xFFFF;
pub(module) const XFIX: u64 = 0x1FF80000;
const PAIRS: u64 = 0x0AA80000 | 0x55u64 << 40;
pub(module) const XSCR: u64 = 0xFE00;
const XSCR_LEAF: u64 = 0xFFFF;
pub(module) const XSCR_RARE: u64 = 0xFFFC;

const fn vscr() u64 {
    return 0x3FFFu64 << 48;
}

pub(module) fn select_form(tx: str, k: u32) String {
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

pub(module) const fn valloc() u64 {
    return 0xFFu64 << 32 | 0x3FFFu64 << 48;
}

pub(module) const fn vfix() u64 {
    return 0xFFu64 << 40;
}

pub(module) const fn bits_width(v: u64) u8 {
    if v == 0 {
        return 1;
    }
    let w = 64 - v.leading_zeros() as u8;
    return ast::pick(w >= 64, 0u8, w);
}

pub(module) const fn zbits_min(a: u8, b: u8) u8 {
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    return ast::pick(a < b, a, b);
}

pub(module) const fn zbits_max(a: u8, b: u8) u8 {
    if a == 0 || b == 0 {
        return 0;
    }
    return ast::pick(a > b, a, b);
}

pub(module) const fn zbits_clamp32(z: u8) u8 {
    return if z != 0 && z <= 32 {
        z
    } else {
        32
    };
}

pub(module) const fn sext_bits(v: u32, bits: u32) i32 {
    let s = 32 - bits;
    return (v << s) as i32 >> s as i32;
}

pub(module) const PF_TARGET: u8 = 1;
pub(module) const PF_PIN: u8 = 2;
pub(module) const PF_FIXUP: u8 = 4;
pub(module) const PF_NORET: u8 = 32;
pub(module) const PF_NO_LDP: u8 = 64;
pub(module) const PF_VOL: u8 = 128;
pub(module) const CJT_CODE: u32 = 0x80000000;
pub(module) const NORET_TERM: u32 = 0x80000000;

// Standard AAPCS64 call clobbers: `x0..x18`, `x30`, `v0..v7`, upper 64 bits of `v8..v15`, and `v16..v31`.
const ABI_CLOB: u64 = XSCR_LEAF | bit(18) | 0xFFu64 << 32 | 0xFFu64 << 40 | 0xFFFFu64 << 48 | bit(a::IP0 as u8) | bit(
    a::IP1 as u8,
) | bit(a::LR as u8);

// Internal `preserve_most` callee clobbers: saves/restores `x2..x15`; vector registers follow AAPCS64.
const PM_CALLEE_CLOB: u64 = bit(0) | bit(1) | bit(a::IP0 as u8) | bit(a::IP1 as u8) | bit(18) | bit(a::LR as u8) | 0xFFFFFFFFu64 << 32;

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

pub(module) const fn is_noret_name(nm: str) bool {
    return nm == "abort" || nm == "__stack_chk_fail" || nm == "__sc_panic" || nm == "__sc_panic_str" || nm == "__sc_panic_str2" || nm == "__sc_assert_fail";
}

// Scan an emitted ARM64 instruction buffer and return the 64-bit mask of
// registers written (bits 0..31 = GP, bits 32..63 = V0..V31) for IPRA clobber
// summaries. Conservatively marks full caller-saved clobbers on `bl`/`blr`
// relocations when the callee summary is unavailable.
const fn a64_written_regs(code: []u32, rels: []CRel) u64 {
    let mut m: u64 = 0;
    for k in 0..code.len() {
        let w = code[k];
        if w == 0 {
            continue;
        }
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
        // Loads and stores: mark destination register(s) and writeback base register.
        if (w & 0x0A000000) == 0x08000000 {
            let fp = (w & 0x04000000) != 0;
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
            if (w & 0x3B000000) == 0x18000000 {
                let rd = w & 31;
                if fp {
                    m |= bit(V0 + rd as u8);
                } else if rd < 31 {
                    m |= bit(rd as u8);
                }
                continue;
            }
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
        // Immediate data-processing: mark destination GP register `rd`.
        if (w & 0x1C000000) == 0x10000000 {
            let rd = w & 31;
            if rd < 31 {
                m |= bit(rd as u8);
            }
            continue;
        }
        // Register data-processing: mark destination GP register `rd` (ignoring compares to `xzr`).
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

// ARM64 native code generator owning `place::Core`, the per-function A64 word
// buffer, register-allocation/tracking state, post-emission MIR/outliner
// buffers, and reusable scratch arrays for CFG cleanup and `finish_in`.
pub(package) struct Gen {
    pub(package) cr: place::Core, // Target-independent lowering core, liveness, object, relocs
    pub(module) apple: bool, // True for Darwin/Mach-O ABI (compact unwind, `@PAGE`/`@PAGEOFF`, stack variadics)
    pub(module) elf: bool, // True for ELF/SysV AAPCS64 ABI (DWARF CFI, register-save variadics)
    pub(module) code: Vector<u32>, // Emitted 32-bit ARM64 instruction words for current function body
    pub(module) vcs_tmp: u64, // Bitmask of callee-saved vector regs temporarily live across vector calls
    pub(module) rparts: u64, // Bitmask of return-register parts written by direct aggregate returns
    pub(module) paired: u32, // Paired-instruction lookahead state
    pub(module) landed: u32, // Word offset of most recently landed block label
    pub(module) last_goto: u32, // Word offset of trailing unconditional branch for fall-through elision
    pub(module) btest_at: u32, // Word offset of fuseable bit-test instruction (`NONE` if inactive)
    pub(module) btest_w: u32, // Encoded `tbz`/`tbnz` candidate word paired with `btest_at`
    pub(module) btest_cmp: bool, // True when `btest_at` originated from a compare
    pub(module) cmp_direct: bool, // True when `compare` fused directly into `cbz`/`cbnz`/`tbz`/`tbnz`
    pub(module) stepped: Vector<u32>, // Loop-induction registers stepped in place
    pub(module) ec_save: (u32, u32, u32),
    pub(module) lwas: Vector<u32>, // Previous home assignments saved before linear-scan retry
    pub(module) lva: Vector<Va>, // Scratch value-assignment snapshot during register planning
    pub(module) llock: u64, // Bitmask of registers pinned across the current instruction
    pub(module) lreg: u64, // Bitmask of live registers at the current emission point
    pub(module) csoff: i64, // Current callee-saved register save-area byte offset
    pub(module) cssize: u32, // Total callee-saved save-area size in bytes
    pub(module) hform: Vector<bool>, // Per-value flag: eligible for high-register/CSR home
    pub(module) scr: u64, // Caller-saved scratch register pool for current function
    pub(module) arr: u64, // Allocatable register mask for `plan_homes`
    pub(module) regc: Vector<bool>, // Per-inst flag: value lives in a register across loop iterations
    pub(module) hpre: Vector<u32>, // Pre-assigned home hints from ABI/call-site preferences
    pub(module) hpos: Vector<u32>, // Definition position table used by `plan_homes`
    pub(module) frameless: bool, // True when leaf function omits `x29`/`x30` frame record
    pub(module) used_fp_retaddr: bool, // True when `O_RETADDR` forces an `x29`/`x30` frame record
    pub(module) outlined_lo: u32, // Word index separating hot body from appended outlined stubs
    pub(module) dit: i64, // Stack offset of saved `DIT` (Data Independent Timing) state (`-1` if unused)
    pub(module) va_save: u32, // Frame offset of ELF AAPCS64 variadic register save area (`NONE` if none)
    pub(module) zin: Vector<u32>, // Per-block zero-extension incoming mask
    pub(module) zreg: u8, // Most recently zero-extended GP register (`0xFF` if none)
    pub(module) zwide: bool, // True when `zreg` carries a 64-bit zero-extension
    pub(module) zat: u32, // Word index of `zreg` definition
    pub(module) sub_rng: [u64; 4], // Recent sub-word range facts for compare/branch folding
    pub(module) sub_rng_k: u8, // Active entry count in `sub_rng`
    pub(module) pv: Value, // Cached pointer/predicate value for adjacent-instruction reuse
    pub(module) psz: u32, // Width associated with `pv`
    pub(module) pat: u32, // Word offset of cached compare/predicate emission
    pub(module) pc: u16, // Cached condition code for `pa` vs `pb`
    pub(module) pa: Value, // Cached compare LHS
    pub(module) pb: Value, // Cached compare RHS
    pub(module) tr: RegTrack, // Intra-block physical register value/constant/zbits tracker
    pub(module) track_len: u32, // Code length synchronized into `tr`
    pub(module) track_pos: u32, // Current scan cursor for lazy `RegTrack::step` advancement
    pub(module) vol_ranges: Vector<u64>, // Packed `(lo << 32) | hi` volatile/inline-asm spans pinned against reordering
    pub(module) no_ldp: Vector<u32>, // Word offsets excluded from `ldp`/`stp` pairing
    pub(module) cjt_hdr: Vector<u64>, // Compact jump-table header descriptors
    pub(module) cjt_meta: Vector<u64>, // Compact jump-table metadata entries
    pub(module) cjt_ent: Vector<u32>, // Compact jump-table target block entries
    pub(module) wide_jt: bool, // True when jump table uses 32-bit offsets instead of compact 16-bit entries
    pub(module) noret_rels: Vector<u32>, // Relocation indices targeting noreturn calls
    pub(module) const_rels: Vector<u64>, // Relocations referencing constant-pool symbols
    pub(module) const_argm: Vector<u64>, // Live-argument register masks at constant-call sites
    pub(module) call_at: Vector<u32>, // Word indices of call instructions (for IPRA/postreg)
    pub(module) call_rd: Vector<u64>, // Argument register read masks per call in `call_at`
    pub(module) call_clob: Vector<u64>, // Clobber register masks per call in `call_at`
    pub(module) out_size: u32, // Outgoing stack-argument area size in bytes (16-byte aligned)
    pub(module) p_flags: Vector<u8>, // Per-word barrier/pin/target flags for `peephole`/`mir_opt`
    pub(module) p_remap: Vector<u32>, // Old-to-new word index map applied by `apply_code_remap`
    pub(module) p_out: Vector<u32>, // Compacted output word buffer for post-emission passes
    pub(module) p_pin: Vector<u8>, // Per-word pin mask for CFG transforms
    pub(module) p_src: Vector<u32>, // New-to-old word index map
    pub(module) p_ibr: Vector<(u32, i64)>,
    pub(module) p_iadr: Vector<(u32, i64, i32)>,
    pub(module) tk_b0: Vector<bool>, // Reusable bool scratch buffer 0 for CFG/tail/tick passes
    pub(module) tk_b1: Vector<bool>, // Reusable bool scratch buffer 1
    pub(module) tk_b2: Vector<bool>, // Reusable bool scratch buffer 2
    pub(module) tk_b3: Vector<bool>, // Reusable bool scratch buffer 3
    pub(module) tk_b4: Vector<bool>, // Reusable bool scratch buffer 4
    pub(module) tk_b5: Vector<bool>, // Reusable bool scratch buffer 5
    pub(module) tk_b6: Vector<bool>, // Reusable bool scratch buffer 6
    pub(module) tk_b7: Vector<bool>, // Reusable bool scratch buffer 7
    pub(module) tk_b8: Vector<bool>, // Reusable bool scratch buffer 8
    pub(module) tk_b9: Vector<bool>, // Reusable bool scratch buffer 9
    pub(module) tk_u0: Vector<u32>, // Reusable u32 scratch buffer 0 for CFG/tail/tick passes
    pub(module) tk_u1: Vector<u32>, // Reusable u32 scratch buffer 1
    pub(module) tk_u2: Vector<u32>, // Reusable u32 scratch buffer 2
    pub(module) tk_u3: Vector<u32>, // Reusable u32 scratch buffer 3
    pub(module) tk_u4: Vector<u32>, // Reusable u32 scratch buffer 4
    pub(module) tk_u5: Vector<u32>, // Reusable u32 scratch buffer 5
    pub(module) tk_u6: Vector<u32>, // Reusable u32 scratch buffer 6
    pub(module) tk_u7: Vector<u32>, // Reusable u32 scratch buffer 7
    pub(module) tk_u8: Vector<u32>, // Reusable u32 scratch buffer 8
    pub(module) tk_u8_0: Vector<u8>, // Reusable u8 scratch buffer
    pub(module) tk_u64_0: Vector<u64>, // Reusable u64 scratch buffer 0
    pub(module) tk_u64_1: Vector<u64>, // Reusable u64 scratch buffer 1
    pub(module) tk_mt_buckets: Map<u64, u32>,
    pub(module) tk_rl_cands: Vector<(u32, u32, u32, bool, bool)>,
    pub(module) fin_pro: Vector<u32>, // Scratch prologue word buffer for `finish_in`
    pub(module) fin_xs: Vector<u32>, // Callee-saved GP registers for `finish_in`
    pub(module) fin_vs: Vector<u32>, // Callee-saved FP/SIMD registers (`d8..d15`) for `finish_in`
    pub(module) fin_pro_w: Vector<u32>, // Warm-path shrink-wrap prologue words
    pub(module) fin_epi_w: Vector<u32>, // Warm-path shrink-wrap epilogue words
    pub(module) fin_pro_c: Vector<u32>, // Cold-path shrink-wrap CSR-save prologue words
    pub(module) fin_epi: Vector<u32>, // Full epilogue template words
    pub(module) fin_stubs: Vector<u32>, // Emitted shrink-wrap/tail stub word spans
    pub(module) fin_thru: Map<u32, u32>,
    pub(module) fin_enter: Map<u32, u32>,
    pub(module) fin_leave: Map<u32, u32>,
    pub(module) fin_tsk: Vector<u8>, // Tail-call stub kinds
    pub(module) fin_tsos: Vector<u32>, // Tail-call target symbol indices
    pub(module) fin_tsat: Vector<u32>, // Tail-call branch word indices
    pub(module) mir_buf: mir::MirBuf, // Reusable ARM64 MIR optimizer scratch state
    pub(module) outliner: mir::Outliner, // Per-object epilogue/cold/tick stub outliner
    // Virtual-register ARM64 MIR + greedy register allocator state.
    pub(module) mir: amir::MirState,
    // Per-object shared NEON fast-path leaf stubs (`sym + 1`, 0 = unset): mset0, mset, mcpy, mmov.
    pub(module) mem_stubs: [u32; 4], // Cached object symbols for outlined `memcpy`/`memset`/`memmove`/`memcmp` stubs
    pub(module) far: bool, // True when function exceeds +-128 MiB `b`/`bl` range or uses far jump tables
    pub(module) laid: bool, // True once block layout/reordering has run
    pub(module) ecode: Vector<u32>, // Epilogue staging buffer for outliner queries
    pub(module) sp_args: bool, // True when function uses SP-relative outgoing call arguments
    pub(module) no_sp_args: bool, // True when SP-relative outgoing args are disallowed
    pub(module) crefmv: Vector<bool>, // Per-arg flag: aggregate call arg needs by-ref copy
    pub(module) clate: Vector<u32>, // Deferred call argument moves
    pub(module) ckeep: Vector<u32>, // Registers kept live during call argument marshaling
    pub(module) stub: bool, // True when emitting a multi-versioning dispatch/level stub
    pub(module) use_disp_body: bool, // True when compiling stripped `disp_body` as `.base`
    pub(module) disp_direct: bool, // True when `__sc_simd_lv` is addressable without GOT
    pub(module) disp_lv: u32, // Body symbol index of `__sc_simd_lv` for LIR dispatch stub
    pub(module) disp_lo: u32, // Object symbol index of `__sc_simd_lv` for dispatch stub
    pub(module) disp: Vector<u64>, // Detected LIR dispatch targets (`eq<<40 | lev<<32 | bsym`)
    pub(module) disp_os: Vector<u64>, // Object-symbol dispatch targets (`eq<<40 | lev<<32 | osym`)
    pub(module) disp_body: Body, // Dispatch-stripped baseline body for `.base` emission
    pub(module) cold_fn: bool, // True when function carries cold-ABI attribute
    pub(module) stub_levels: Vector<u32>, // Target CPU-level symbol indices for multi-version dispatch
    pub(module) pm: bool, // True when function uses `preserve_most` calling convention
    pub(module) sc_wide_self: bool, // True when function uses Super-C wide-return ABI
    pub(module) warm_sp: bool, // True when warm shrink-wrap path allocates stack frame before cold CSR saves
    pub(module) shrink_preset: bool, // True when shrink-wrap mode is forced on retry
    pub(module) shrink_tries: u8, // Retry counter for shrink-wrap frame estimation
    pub(module) ipra_clob: *const u64, // Borrowed pointer to module IPRA per-symbol clobber table
    pub(module) ipra_len: usize, // Length of `ipra_clob` table
    pub(module) ipra_owner: *const u32, // Borrowed pointer to module-owner table for IPRA visibility
    pub(module) ipra_scc: *const u32, // Borrowed pointer to SCC index table for recursive IPRA guards
    pub(module) ipra_nmods: usize, // Module count in IPRA tables
    pub(module) ipra_piece: u32, // Current compilation piece ID for IPRA filtering
    pub(module) ipra_my_scc: u32, // SCC ID of current function (`NONE` if non-recursive)
    pub(module) self_sym: u32, // Symbol index of function currently being compiled
    pub(module) last_ipra: u64, // Computed register-clobber mask of most recently finished function
}

const fn a64_cr_ref(g: &Gen) &place::Core {
    return &g.cr;
}

const fn a64_cr_mut(g: &mut Gen) &mut place::Core {
    return &mut g.cr;
}

fn a64_lay_call(g: &mut Gen, t: Inst) bool {
    if t.op == O_CALL && g.cr.intrinsic(t.a).len() != 0 {
        return false;
    }
    return g.lay_call(t);
}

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
            disp_body: Body::empty(),
            mir: amir::MirState::new(),
        };
    }

    /// Rebind this pooled generator to a new package and object, retaining allocated scratch buffers.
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
        self.use_disp_body = false;
        self.disp_direct = false;
        self.disp_lv = 0;
        self.disp_lo = 0;
        self.disp.truncate(0);
        self.disp_os.truncate(0);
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

    /// Release bloated per-generator scratch buffers after an outlier large piece/function.
    pub(package) fn shrink_if_large(self: &mut Self) {
        if self.code.capacity() <= 32768 && self.p_out.capacity() <= 32768 && self.mir.mf.insts.capacity() <= 8192 && self.mir.ra_fn.insts.capacity() <= 8192 && self.outliner.pool.capacity() <= 32768 && !self.cr.is_large() {
            return;
        }
        self.cr.shrink_if_large();
        let cr = replace(&mut self.cr, place::Core::empty());
        let ra_sc = replace(&mut self.mir.ra_sc, gra::RaScratch::new());
        let apple = self.apple;
        let elf = self.elf;
        *self = Gen {
            cr: cr,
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
            disp_body: Body::empty(),
            mir: amir::MirState {
                mf: amir::MirFn::new(),
                ra_fn: gra::RaFunc::new(),
                ra_res: gra::RaResult::new(),
                ra_sc: ra_sc,
            },
        };
    }

    /// Detach and return the cleared object-symbol cache for reuse by the next object's generator.
    pub(package) fn take_osyms(self: &mut Self) place::Osyms {
        let mut t = replace(&mut self.cr.osym, place::Osyms::new());
        t.clear();
        return t;
    }

    /// Bind bottom-up IPRA tables (`clob` and `owner` of length `len`, `scc` of length `nmods`).
    /// Safety: caller must keep non-null arrays valid until `unbind()` or the next `set_ipra()`.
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

    // Populate `cr.lv.clob_*` with bottom-up IPRA callee clobber masks for `a64vmir_isel`.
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
                self.cr.lv.clob_inst.push(i);
                self.cr.lv.clob_mask.push(ig);
            }
        }
        let clen = self.cr.lv.clob_inst.len() as u32;
        self.cr.lv.clob_at.push(clen);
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
            // Safety: `set_ipra` guarantees `ipra_owner` has `ipra_len` entries (`s < ipra_len`) and
            // `ipra_scc` has `ipra_nmods > 0` entries; each index below is bounds-checked before read.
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
        // Safety: `ipra_clob != null` and `s < ipra_len` were checked at entry.
        return unsafe self.ipra_clob[s as usize];
    }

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

    pub(module) const fn mset0_clob(self: &Self) u64 {
        return bit(0) | bit(2) | bit(16) | bit(17) | bit(30) | 0xFFFF00FFu64 << 32;
    }

    fn inst_clob(self: &mut Self, i: u32, t: Inst) u64 {
        if self.is_mset0_stub(i, t) {
            return self.mset0_clob();
        }
        return self.call_clob(t);
    }

    pub(module) fn call_clob(self: &mut Self, t: Inst) u64 {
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

    pub(module) const fn compute_ipra(self: &Self, s: u32, ind_tail: bool) u64 {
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

    pub(module) fn emit(self: &mut Self, w: u32) {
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

    pub(module) const fn reset_track(self: &mut Self) {
        self.tr.reset();
        self.track_len = self.code.len() as u32;
        self.track_pos = self.cr.pos;
    }

    pub(module) const fn track_ok(self: &Self) bool {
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

    const fn lane_pair(self: &Self, t: Inst) bool {
        return lv::lane_pair(self.cr.b(), t) && self.cr.lv.pfold[t.a as usize];
    }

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

    const fn loop_csv_free(self: &Self, taken: u64) bool {
        let blk = self.cr.lv.order[self.cr.pos as usize] as usize;
        let csv = vfix() & ~(taken | self.cr.lock | self.cr.tmps | self.cr.fixed_busy | self.cr.held);
        return csv != 0 && self.cr.lv.inner[blk] != NONE && !self.cr.lv.rare[blk];
    }

    pub(module) const fn x18_bit(self: &Self) u64 {
        return ast::pick(self.elf, bit(18), 0u64);
    }

    pub(module) const fn xalloc(self: &Self) u64 {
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

    pub(module) fn next_reg(self: &mut Self, v: Value, free: u64) u8 {
        if (v & (VPARAM | VFLAG)) != 0 {
            return NOREG;
        }
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[v as usize] as usize];
        let flag = b.insts[v as usize].op == O_ICMP || b.insts[v as usize].op == O_FCMP || self.cr.lv.conj[v as usize] != 0;
        let st = store_returned(b, bk, v);
        return gc::next_reg_core(self, v, free, self.xalloc() | valloc(), flag, st, false, false, NONE);
    }

    fn take_dying(self: &mut Self, i: u32) u8 {
        let mut free: u64 = 0;
        let xav = self.xalloc() | valloc();
        for k in 0..self.cr.dying.len() {
            let x = self.cr.dying[k];
            let va = self.cr.va[x as usize];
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
        if (self.cr.tmps & bit(r)) != 0 {
            self.cr.tmps &= ~bit(r);
        } else if self.cr.dies(self.cr.owner[r as usize]) {
            self.cr.drop_reg(self.cr.owner[r as usize]);
        }
        self.cr.bind(i, r);
        return r;
    }

    pub(module) fn def_from(self: &mut Self, v: Value, a: Value, ra: u8) u8 {
        if self.takes(v, a, ra) {
            return ra;
        }
        self.cr.stepping = true;
        let rd = self.def(v);
        self.move_reg(self.cr.vt(v), rd, ra);
        return rd;
    }

    pub(module) fn takes(self: &mut Self, v: Value, a: Value, ra: u8) bool {
        let x = self.cr.vx(v);
        let xa = self.cr.vx(a);
        let t = self.cr.vt(v);
        let fixed = self.cr.va[x as usize].home == H_FIXED || self.cr.homed(x);
        if fixed || ((self.xalloc() | valloc()) & bit(ra)) == 0 || (is_v(t) || is_vec(t)) != ra >= V0 {
            return false;
        }
        let own = self.cr.owner[ra as usize];
        let temp = own == NONE && (self.cr.tmps & bit(ra)) != 0;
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

    pub(module) fn def_step(self: &mut Self, i: u32) u8 {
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

    pub(module) fn step_param(self: &mut Self, i: u32) u32 {
        let b = self.cr.b();
        let k = self.cr.lv.def_blk[i as usize];
        let bk = b.blocks[k as usize];
        let tm = b.insts[(bk.start + bk.len - 1) as usize];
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

    fn step_into(self: &mut Self, i: u32, px: u32) u8 {
        let r = self.cr.va[px as usize].reg;
        self.cr.bind(i, r);
        return r;
    }

    // Whether instruction `i` writes an argument register no home there survives: a call that returns,
    // but one saved around (`rarec`), a system operation, a variadic access, a thread-local getter.
    pub(module) const fn wide(self: &Self, i: u32) bool {
        let t = self.cr.b().insts[i as usize];
        return self.cr.cret[i as usize] && !self.cr.rarec[i as usize] || t.op == O_SYS && !sys_is_light(t.aux) || t.op == O_VASTART || t.op == O_VAARG || t.op == O_SYMADDR && !self.remat_inst(
            i,
        );
    }

    const fn kept_low(self: &Self, r: u8, x: u32) bool {
        return (bit(r) & vfix()) != 0 && type_bytes(self.cr.xty(x), self.cr.ptr) <= 8;
    }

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

    // Whether call instruction `t` calls an internal `@cold` preserve-most callee.
    pub(module) const fn is_pm_call(self: &Self, t: Inst) bool {
        if t.op != O_CALL {
            return false;
        }
        let b = self.cr.b();
        return place::preserve_most(self.cr.p(), b.syms[t.a as usize], b.pool[t.b as usize + 1]);
    }

    pub(module) const fn pm_clob(self: &Self) u64 {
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

    fn preserves_rare(self: &mut Self, t: Inst) bool {
        let clob = self.call_clob(t);
        return clob != ~0u64 && (clob & self.xscr_rare()) == 0;
    }

    fn call_tables(self: &mut Self) {
        let b = self.cr.b();
        let ni = b.insts.len();
        place::call_tables_init(&mut self.cr, &mut self.hpre, self.cr.tks.0, self.cr.tks.1);
        for i in 0..ni {
            if self.cr.tick[i] != 0 {
                continue;
            }
            let t = b.insts[i];
            let cl = Gen::clobbers(b, t);
            self.hpre[i + 1] = (cl || t.op == O_PANIC || t.op == O_SYS && !sys_is_light(t.aux) || t.op == O_VASTART || t.op == O_VAARG || t.op == O_SYMADDR && !self.remat_inst(
                i as u32,
            )) as u32;
            if !cl {
                continue;
            }
            let intr = t.op == O_CALL && self.cr.intrinsic(t.a).len() != 0;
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

    const fn mem_val(self: &Self, v: Value) bool {
        let t = self.cr.vt(v);
        return t == T_I128 || is_vec(t) && (!in_vreg(t) || self.cr.vmem[self.cr.vx(v) as usize]);
    }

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
        if t.op == O_BR || t.op == O_SWITCH {
            self.cr.nuse.truncate(0);
            if t.a != VNONE {
                self.cr.nuse.push(t.a);
            }
        } else {
            lver::uses(b, t, &mut self.cr.nuse);
        }
        let mut n: u32 = 1 + (t.op == O_ADDO || t.op == O_SUBO || t.op == O_MULO || t.op == O_VOP) as u32;
        let mut vec = is_vec(t.ty);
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
        if vec && !counted_vec(t) {
            return 8;
        }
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

    pub(module) fn add_off(self: &mut Self, rd: u8, base: u32, off: i64) {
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

    pub(module) fn folded(self: &mut Self, i: u32) (u32, u32, bool, u32) {
        let p = self.cr.b().insts[self.cr.b().insts[i as usize].a as usize];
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

    pub(module) fn mem_ix(self: &mut Self, m: u32, load: bool, rt: u8, rn: u32, rm: u32, scaled: bool, opt: u32) {
        let r = rt as u32 & 31;
        self.emit(a::ldst_ext(m, load, r, rn, rm, scaled, opt));
    }

    pub(module) fn mem(self: &mut Self, m: u32, load: bool, rt: u8, base: u32, off: i64) {
        self.frame_use(base);
        let r = rt as u32 & 31;
        if a::uimm_fits(m, off) {
            self.emit(a::ldst_uimm(m, load, r, base, off as u32));
        } else if off >= -256 && off < 256 {
            self.emit(a::ldst_unscaled(m, load, r, base, off as i32));
        } else {
            self.mov_imm(a::IP1 as u8, off as u64, true);
            self.emit(a::ldst_reg(m, load, r, base, a::IP1, false));
        }
    }

    pub(module) const fn sym_mem(self: &Self, v: Value, off: i64, bytes: u32, s: &mut u32, add: &mut i64) bool {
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

    pub(module) fn mem_sym(self: &mut Self, m: u32, load: bool, rt: u8, s: u32, add: i64) {
        let r = rt as u32 & 31;
        let os = self.cr.osym_of(s);
        self.reloc(a::R_PAGE21, os, add);
        self.emit(a::adr(true, a::IP1, 0));
        self.reloc(a::R_PAGEOFF12, os, add);
        self.emit(a::ldst_uimm(m, load, r, a::IP1, 0));
    }

    pub(module) fn imm_insts(self: &mut Self, v: u64, sf: bool) u32 {
        let n = self.code.len();
        self.mov_imm(a::IP0 as u8, v, sf);
        let k = (self.code.len() - n) as u32;
        self.code.truncate(n);
        return k;
    }

    pub(module) fn mov_imm(self: &mut Self, rd: u8, v0: u64, sf: bool) {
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

    pub(module) fn sym_addr(self: &mut Self, r: u8, s: u32, addend: i64) {
        let os = self.cr.osym_of(s);
        let p = self.cr.p();
        let ps = p.syms[self.cr.b().syms[s as usize] as usize];
        if ps.kind == SK_TLS && self.elf {
            // ELF TLSDESC resolver returns TP offset in `x0` and preserves all registers except `x30` (using `x16`/`x17`).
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
            self.reloc(a::R_GOT_PAGE21, os, 0);
            self.emit(a::adr(true, r, 0));
            self.reloc(a::R_GOT_PAGEOFF12, os, 0);
            self.emit(a::ldst_uimm(a::M_X, true, r, r, 0));
            self.add_imm_any(r, addend);
            return;
        }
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
        // Mach-O `ARM64_RELOC_ADDEND` encodes only a 24-bit signed addend (-0x800000..=0x7FFFFF).
        let split_add = !self.elf && (addend < -0x800000 || addend > 0x7FFFFF);
        let rel_add = ast::pick(split_add, 0i64, addend);
        self.reloc(a::R_PAGE21, os, rel_add);
        self.emit(a::adr(true, r, 0));
        self.reloc(a::R_PAGEOFF12, os, rel_add);
        self.emit(a::add_imm(true, r, r, 0));
        if split_add {
            self.add_imm_any(r, addend);
        }
        if r < 31 && self.track_ok() {
            self.tr.sym_mask |= 1u32 << r as u32;
            self.tr.sym_id[r as usize] = os;
            self.tr.sym_add[r as usize] = addend;
        }
    }

    const fn got_global(self: &Self, ps: Sym) bool {
        return self.elf && self.cr.p().pic && ps.linkage == SL_GLOBAL;
    }

    pub(module) fn add_imm_any(self: &mut Self, r: u8, k: i64) {
        if k != 0 {
            self.add_off(r, r, k);
        }
    }

    pub(module) fn reloc(self: &mut Self, kind: u8, sym: u32, addend: i64) {
        self.cr.rels.push(CRel { at: self.code.len() as u32, kind: kind, sym: sym, addend: addend });
    }
}

extend Gen as Mover {
    fn do_move(self: &mut Self, src: Lc, dst: Lc, v: bool, bytes: u32) {
        gc::do_move(self, src, dst, v, bytes, V0 + 30, a::IP0 as u8);
    }

    pub(module) fn scratch(self: &mut Self, m: Mv) Lc {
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

    pub(module) fn move_reg(self: &mut Self, t: u8, dst: u8, src: u8) {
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

    pub(module) fn materialize(self: &mut Self, v: Value, r: u8) {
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

    pub(module) fn edge_moves(self: &mut Self, e: u32) {
        gc::edge_moves(self, e);
    }

    pub(module) fn goto(self: &mut Self, k: u32, force: bool) {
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
    pub(module) fn alloc(self: &mut Self, vreg: bool) u8 {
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
        let blk = self.cr.lv.order[self.cr.pos as usize] as usize;
        let can_cs = !self.cr.shrink || self.cr.lv.after[blk];
        if !vreg && can_cs {
            let cs_saved = XFIX & self.cr.csr & ~(self.cr.lock | self.cr.tmps | self.cr.fixed_busy | self.cr.held);
            if (cs_saved & ~av) != 0 {
                return (cs_saved & ~av).trailing_zeros() as u8;
            }
            if cs_saved != 0 {
                return cs_saved.trailing_zeros() as u8;
            }
            if !self.cr.shrink && !self.sp_args && self.cr.lv.inner[blk] != NONE && !self.cr.lv.rare[blk] {
                let cs_free = XFIX & ~(self.cr.lock | self.cr.tmps | self.cr.fixed_busy | self.cr.held);
                let pick_cs = if (cs_free & ~av) != 0 {
                    cs_free & ~av
                } else {
                    cs_free
                };
                if pick_cs != 0 {
                    let r = pick_cs.trailing_zeros() as u8;
                    self.cr.csr |= bit(r);
                    self.frame_use(a::FP);
                    return r;
                }
            }
        }
        let extra_busy = if !vreg && can_cs {
            XFIX & self.cr.csr & ~(self.cr.lock | self.cr.tmps | self.cr.fixed_busy)
        } else if vreg {
            self.vcs_tmp & ~(self.cr.lock | self.cr.tmps | self.cr.fixed_busy)
        } else {
            0u64
        };
        let busy = (open | extra_busy) & self.cr.held;
        if busy != 0 {
            let r = self.cr.cheapest(busy);
            place::evict(self, r);
            return r;
        }
        assert(false, "a64gen: every register is locked");
        return 0;
    }

    pub(module) fn seg_take(self: &mut Self, x: u32) u8 {
        return place::seg_take(self, x, false, NONE, false);
    }

    pub(module) fn def(self: &mut Self, v: Value) u8 {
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

    pub(module) fn reg(self: &mut Self, v: Value) u8 {
        return gc::reg(self, v, true, true, "a64gen: a value with no register and no home");
    }

    pub(module) fn call_layout(self: &mut Self, t: Inst) {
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

    // Emit ARM64 instructions for a single LIR instruction `i`: handles
    // rematerialized/folded skips, `O_RETADDR` fast-paths, debug-line stamps,
    // and dispatches by LIR opcode across constants, memory, integer/FP/SIMD,
    // atomics, inline assembly, calls, and terminators.
    pub(module) fn inst(self: &mut Self, i: u32) bool {
        let t0 = self.cr.b().insts[i as usize];
        if t0.op == O_RETADDR && self.cr.va[i as usize].home != H_REMAT && self.cr.lv.seen(i) == i {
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

    pub(module) fn tmp(self: &mut Self, vreg: bool) u8 {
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

    pub(module) fn cold_text(self: &Self) str<'static> {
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

    pub(module) fn spill_around_call(self: &mut Self, keep: &Vector<u32>, back: bool) {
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
            let vx = self.cr.vx(v) as usize;
            return vx < self.cr.va.len() && self.cr.va[vx].home == H_PASSED || kd == ab::L_REF_REG && !mine;
        }
        return kd == ab::L_REG;
    }

    fn sib_post_x(self: &Self, t: Inst) bool {
        return !(self.pm && (!self.is_pm_call(t) || (self.pm_clob() & XSCR_RARE) != 0));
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

pub(module) const fn mkind(t: u8, _load: bool) u32 {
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

extend Gen {
    /// Compile package function `s` into the object; returns false with `self.cr.err` set on unsupported IR.
    /// When runtime CPU feature levels change codegen (`copy_differs`), emits `<name>.l<k>` copies, `<name>.base`,
    /// and a dispatch stub under `s`'s own name.
    pub(package) fn func(self: &mut Self, s: u32, local: bool) bool {
        let p = self.cr.p();
        let b = &p.bodies[p.syms[s as usize].def as usize];
        self.disp_lv = inl::dispatch_of(p, b, true, &mut self.disp);
        self.disp_os.truncate(0);
        if self.disp.len() != 0 {
            self.disp_body = b.compact();
            place::strip_dispatch(&mut self.disp_body, self.disp.len());
            self.cr.bp = b;
            for q in 0..self.disp.len() {
                let d = self.disp[q];
                let os = self.cr.osym_of(d as u32);
                self.disp_os.push(d & ~0xFFFFFFFFu64 | os as u64);
            }
            let ly = p.syms[b.syms[self.disp_lv as usize] as usize];
            self.disp_lo = self.cr.osym_of(self.disp_lv);
            self.disp_direct = !ly.ext && !(p.pic && ly.linkage == SL_GLOBAL);
            self.stub = true;
            self.use_disp_body = true;
            let ok = self.func_once(s, local);
            self.use_disp_body = false;
            self.stub = false;
            self.last_ipra = ~0u64;
            return ok;
        }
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

    pub(module) const fn cpu(self: &Self) Cpu {
        let p = self.cr.p();
        let c = p.cpu_of(self.cr.b());
        if self.cr.copy_k == 0 {
            return c;
        }
        return c.with_flags(p.copy_flags[self.cr.copy_k as usize - 1]);
    }

    // Compile one LIR function body for ARM64 in a single pass (retried by
    // `func` if shrink-wrap frame assumptions or far-branch limits change):
    // classifies ABI, runs liveness and `plan_homes`, emits blocks in RPO,
    // runs `peephole`/`mir_opt`/CFG cleanups, and calls `finish`.
    fn func_once(self: &mut Self, s: u32, local: bool) bool {
        self.self_sym = s;
        self.last_ipra = ~0u64;
        self.cr.local = local;
        let p = self.cr.p();
        let ps = p.syms[s as usize];
        self.cold_fn = place::cold_abi(ps, p.spell(ps.name));
        self.cr.bp = if self.use_disp_body {
            &self.disp_body
        } else {
            &p.bodies[ps.def as usize]
        };
        let b = self.cr.b();
        self.cr.lv.fold_max = 16;
        self.cr.lv.three = true;
        self.cr.lv.fold_ops = lv::FOLD_CMP | lv::FOLD_TST | lv::FOLD_MADD | lv::FOLD_UBFX | lv::FOLD_ROT | lv::FOLD_ROT_NARROW | lv::FOLD_CCMP | lv::FOLD_SHAMT | lv::FOLD_SHAMT_EXT | lv::FOLD_CSEL | lv::FOLD_MULL | lv::FOLD_SHOP | lv::FOLD_FCMP | lv::FOLD_NOT | lv::FOLD_XBFX | lv::FOLD_BFI | lv::FOLD_XIDX | lv::FOLD_VMLA | lv::FOLD_VWADD | lv::FOLD_VSHIMM_ALL | lv::FOLD_TRUNC | lv::FOLD_TRUNC_ONCE | lv::FOLD_ADC | lv::FOLD_PAIR | lv::FOLD_LANE | lv::FOLD_LANE0 | lv::FOLD_LANE_MUL | lv::FOLD_ZSHL | lv::FOLD_LANE_PAIR | lv::FOLD_XUSE | lv::FOLD_VIEW | lv::FOLD_FJOIN | lv::FOLD_LD3 | lv::FOLD_PRED | lv::FOLD_RMW | lv::FOLD_ANY | lv::FOLD_ANY_BITS;
        self.cr.lv.rmw_sym_inc = true;
        self.cr.lv.pred_all = self.cpu().vpred;
        self.cr.lv.ext_args = self.apple;
        self.cr.lv.lane_narrow = true;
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
            place::arg_relays_with(self, a64_cr_ref, a64_cr_mut, a64_lay_call);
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
            place::held_params(b, &self.cr.self_lay, &mut self.cr.pheld);
            let allow_tail = self.cr.p().tail || b.tail_call;
            self.cr.tail_ok = allow_tail && !self.cr.prot && !self.dit_on() && (self.cr.opf & lv::OP_VASTART) == 0 && place::tail_candidate(
                b,
            ) && !lver::frame_escapes(self.cr.p(), b, &self.cr.pheld);
        }
        self.cr.lv.layout_only(b);
        self.laid = true;
        self.cr.shrink = if self.shrink_preset {
            true
        } else {
            !self.pm && !self.cr.no_shrink && self.shrinkable()
        };
        self.warm_sp = false;
        self.ecode.truncate(0);
        if self.cr.shrink {
            place::partition_after(&mut self.cr);
        }
        self.sink_cold_blocks(b);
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
        if self.cr.lv.end.len() == 0 {
            self.fill_flag_uses(b);
        }
        self.frame_layout();
        if self.cr.shrink && self.cr.max_align > 16 {
            return self.unshrunk(s, local);
        }
        self.call_tables();
        // Variadic arguments and an over-aligned frame are reached through x29; inline assembly may name it.
        // `O_RETADDR` reads `x30` directly when in the entry block before any call, and only forces a frame
        // when it falls back to `[x29, #8]` (`used_fp_retaddr`).
        let asm_fp = (self.cr.opf & lv::OP_ASM) != 0 && place::asm_needs_fp(self.cr.p(), b, false);
        self.frameless = self.cr.p().omit_fp && self.cr.max_align <= 16 && (self.cr.opf & lv::OP_VASTART) == 0 && !asm_fp;
        let mut stacked = false;
        for k in 0..self.cr.self_lay.locs.len() {
            let kd = self.cr.self_lay.locs[k].kind;
            stacked = stacked || kd == ab::L_STACK || kd == ab::L_REF_STACK;
        }
        self.sp_args = !self.pm && stacked && self.frameless && !self.no_sp_args && self.cr.canary < 0 && !self.cr.shrink && self.cr.spill_base + self.cr.spill_top == 0 && !self.links();
        self.frameless = self.frameless && (!stacked || self.sp_args);

        let mcfg = amir::MirCfg {
            sym: s,
            apple: self.apple,
            elf: self.elf,
            pm: self.pm,
            cold_fn: self.cold_fn,
            frameless: self.frameless,
            sp_args: self.sp_args,
            sc_wide_self: self.sc_wide_self,
            cpu: self.cpu(),
            max_align: self.cr.max_align,
            out_size: self.out_size,
            tail_ok: self.cr.tail_ok,
            opt_tail: self.cr.p().tail,
            far: self.far,
            wide_jt: self.wide_jt,
            verify: self.cr.cg_verify,
            dit_on: self.dit_on(),
            va_save: self.va_save,
        };
        self.mir.mf.clear();
        self.populate_mir_ipra();
        if !aisel::lower(&mut self.cr, &mcfg, &mut self.mir.mf) {
            if self.cr.err.len() == 0 {
                return self.cr.refuse("a64vmir lowering failed");
            }
            return false;
        }
        // `aisel::lower` may allocate extra stack slots via `cr.slot_alloc` (advancing `cr.spill_top`);
        // freeze them into `cr.spill_base` so `greedy_ra`'s `MEM_SPILL` slots sit cleanly above them.
        if self.cr.spill_top != 0 {
            self.cr.spill_base = self.cr.spill_base + self.cr.spill_top + 15 & ~15u32;
            self.cr.spill_top = 0;
        }
        aisel::pre_ra_opt(&mut self.mir.mf, &mcfg);
        self.mir.ra_fn.clear();
        aisel::build_ra_func(&self.mir.mf, &mut self.mir.ra_fn);
        let ra_cfg = amir::build_ra_config(&self.mir.mf, &mcfg);
        self.mir.ra_res.clear();
        if !gra::solve_with(&mut self.mir.ra_fn, &ra_cfg, &mut self.mir.ra_res, &mut self.mir.ra_sc) {
            return self.cr.refuse("a64vmir greedy_ra failed");
        }
        if mcfg.verify {
            let vc = gra::verify_code(&self.mir.ra_fn, &self.mir.ra_res, &ra_cfg);
            if vc != 0 {
                self.cr.err.format_into("a64vmir greedy_ra verification failed (code={})", vc);
                return false;
            }
        }
        if !aemit::apply_ra(&mut self.mir.mf, &self.mir.ra_res, &mcfg) {
            return self.cr.refuse("a64vmir apply_ra failed");
        }
        aemit::post_ra_opt(&mut self.mir.mf, &mcfg);
        let mut mout = amir::MirOut {
            called: false,
            warm_fall: false,
            used_fp_retaddr: false,
            used_csr: 0,
            warm_csr: 0,
            warm_uses_stack: false,
            spill_top: 0,
            frame_bytes: 0,
        };
        if !aemit::emit(
            &self.mir.mf,
            &mut self.cr,
            &mut self.code,
            &mut self.cjt_hdr,
            &mut self.cjt_meta,
            &mut self.cjt_ent,
            &mut self.call_at,
            &mut self.call_rd,
            &mut self.call_clob,
            &mut self.noret_rels,
            &mut self.const_rels,
            &mut self.const_argm,
            &mut self.vol_ranges,
            &mut self.no_ldp,
            &mcfg,
            &mut mout,
        ) {
            if self.cr.err.len() != 0 {
                return false;
            }
            if !self.far {
                self.far = true;
                self.cr.again = true;
                let ok = self.func_once(s, local);
                self.far = false;
                return ok;
            }
            return self.cr.refuse("a64vmir emit failed");
        }
        self.cr.csr |= mout.used_csr & (amir::GP_CALLEE | amir::FP_CALLEE);
        self.cr.spill_top = if mout.frame_bytes > self.cr.spill_base {
            mout.frame_bytes - self.cr.spill_base
        } else {
            0
        };
        self.used_fp_retaddr = mout.used_fp_retaddr;
        let warm_local = self.cr.spill_base + self.cr.spill_top + 15 & ~15u32;
        if self.cr.shrink {
            let csr_fp_m = amir::GP_CALLEE | amir::FP_CALLEE | amir::rbit(a::FP);
            let mut warm_loop_spill = false;
            if self.mir.ra_res.spills > 0 {
                let mf = &self.mir.mf;
                for ei in 0..self.mir.ra_res.edits.len() {
                    let ed = self.mir.ra_res.edits[ei];
                    if ed.kind != gra::EDIT_RELOAD && ed.kind != gra::EDIT_STORE && ed.kind != gra::EDIT_STORE_BEFORE {
                        continue;
                    }
                    for mb in 0..mf.blocks.len() {
                        let mbk = mf.blocks[mb];
                        if (mbk.flags & amir::MBF_AFTER) != 0 {
                            break;
                        }
                        if mbk.loop_depth > 0 && ed.inst >= mbk.lo && ed.inst < mbk.hi {
                            warm_loop_spill = true;
                            break;
                        }
                    }
                    if warm_loop_spill {
                        break;
                    }
                }
            }
            let bad = self.cr.fat == NONE || (mout.warm_csr & csr_fp_m) != 0 || self.warm_calls() || mout.used_fp_retaddr || warm_loop_spill;
            if bad {
                return self.unshrunk(s, local);
            }
            if mout.warm_uses_stack {
                if warm_local <= 32768 && self.cr.canary < 0 && self.cr.max_align <= 16 && !self.pm {
                    self.warm_sp = true;
                } else {
                    return self.unshrunk(s, local);
                }
            }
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
        self.far = true;
        self.cr.again = true;
        let ok = self.func_once(s, local);
        self.far = false;
        return ok;
    }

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

    fn fp_args(self: &mut Self, s: u32, local: bool) bool {
        self.no_sp_args = true;
        self.cr.again = true;
        let ok = self.func_once(s, local);
        self.no_sp_args = false;
        return ok;
    }

    pub(module) const fn arg_base(self: &Self) u32 {
        return ast::pick(self.sp_args, a::SP, a::FP);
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

    fn shrinkable(self: &mut Self) bool {
        if self.dit_on() {
            return false;
        }
        let (ok, laid) = gc::shrinkable(self, 2, false, true);
        if laid {
            self.laid = true;
        }
        if !ok {
            return false;
        }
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

    // Move `rare` blocks (`BLOCK_COLD` / `BLOCK_UNLIKELY` dominated regions) to the cold tail of
    // `self.cr.lv.order` (preserving shrink-wrap `after` partitioning when active) so cold fallbacks
    // are never interleaved between hot loop blocks or ahead of the hot return epilogue.
    fn sink_cold_blocks(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        let n = self.cr.lv.order.len();
        if self.cr.lv.in_place || n <= 1 || self.cr.lv.rare.len() != nb {
            return;
        }
        let has_after = self.cr.shrink && self.cr.lv.after.len() == nb;
        let mut need = false;
        if has_after {
            let mut seen_pre = false;
            let mut seen_post = false;
            for i in 0..n {
                let k = self.cr.lv.order[i] as usize;
                let r = self.cr.lv.rare[k];
                if !self.cr.lv.after[k] {
                    if r {
                        seen_pre = true;
                    } else if seen_pre {
                        need = true;
                        break;
                    }
                } else if r {
                    seen_post = true;
                } else if seen_post {
                    need = true;
                    break;
                }
            }
        } else {
            let mut seen_rare = false;
            for i in 0..n {
                let k = self.cr.lv.order[i] as usize;
                if self.cr.lv.rare[k] {
                    seen_rare = true;
                } else if seen_rare {
                    need = true;
                    break;
                }
            }
        }
        if !need {
            return;
        }
        let mut out = Vector::<u32>::with_capacity(n);
        if has_after {
            for i in 0..n {
                let k = self.cr.lv.order[i];
                if !self.cr.lv.after[k as usize] && !self.cr.lv.rare[k as usize] {
                    out.push(k);
                }
            }
            for i in 0..n {
                let k = self.cr.lv.order[i];
                if !self.cr.lv.after[k as usize] && self.cr.lv.rare[k as usize] {
                    out.push(k);
                }
            }
            for i in 0..n {
                let k = self.cr.lv.order[i];
                if self.cr.lv.after[k as usize] && !self.cr.lv.rare[k as usize] {
                    out.push(k);
                }
            }
            for i in 0..n {
                let k = self.cr.lv.order[i];
                if self.cr.lv.after[k as usize] && self.cr.lv.rare[k as usize] {
                    out.push(k);
                }
            }
        } else {
            for i in 0..n {
                let k = self.cr.lv.order[i];
                if !self.cr.lv.rare[k as usize] {
                    out.push(k);
                }
            }
            for i in 0..n {
                let k = self.cr.lv.order[i];
                if self.cr.lv.rare[k as usize] {
                    out.push(k);
                }
            }
        }
        self.cr.lv.order = out;
        fill(&mut self.cr.lv.pos, nb, NONE);
        for i in 0..n {
            self.cr.lv.pos[self.cr.lv.order[i] as usize] = i as u32;
        }
        fill(&mut self.cr.lv.lend, nb, 0);
        for i in 0..n {
            let k = self.cr.lv.order[i];
            let mut h = self.cr.lv.inner[k as usize];
            while h != NONE {
                if self.cr.lv.lend[h as usize] < i as u32 {
                    self.cr.lv.lend[h as usize] = i as u32;
                }
                h = self.cr.lv.parent[h as usize];
            }
        }
        self.cr.lv.late.truncate(0);
        self.cr.lv.end.truncate(0);
    }

    // Populate `cr.lv.flag_of` and `VFLAG` entries in `cr.lv.uses` when `ranges(b)` did not run.
    fn fill_flag_uses(self: &mut Self, b: &Body) {
        let ni = b.insts.len();
        fill(&mut self.cr.lv.flag_of, ni, NONE);
        let mut has_ovf = false;
        for k in 0..ni {
            if op_form(b.insts[k].op) == F_OVF {
                has_ovf = true;
                break;
            }
        }
        if !has_ovf {
            return;
        }
        let nv = ni + b.params.len();
        self.cr.lv.uses.truncate(nv);
        let mut nf: u32 = 0;
        let mut us = Vector::<Value>::new();
        for k in 0..ni {
            lv::each_use(b, b.insts[k], &mut us);
            for u in 0..us.len() {
                let v = us[u];
                if (v & (VPARAM | VFLAG)) == VFLAG && self.cr.lv.flag_of[(v & ~VFLAG) as usize] == NONE {
                    self.cr.lv.flag_of[(v & ~VFLAG) as usize] = nv as u32 + nf;
                    self.cr.lv.uses.push(0);
                    nf += 1;
                }
            }
        }
        if nf == 0 {
            return;
        }
        for p in 0..self.cr.lv.order.len() {
            let bk = b.blocks[self.cr.lv.order[p] as usize];
            for i in bk.start..bk.start + bk.len {
                self.cr.lv.uses_at(b, i, &mut us);
                for u in 0..us.len() {
                    let v = us[u];
                    if (v & (VPARAM | VFLAG)) == VFLAG {
                        let f = self.cr.lv.flag_of[(v & ~VFLAG) as usize];
                        if f != NONE {
                            self.cr.lv.uses[f as usize] += 1;
                        }
                    }
                }
            }
        }
    }

    pub(module) const fn frame_use(self: &mut Self, base: u32) {
        if self.cr.shrink && !self.cr.framing && self.cr.pos as usize < self.cr.lv.order.len() && !self.cr.lv.after[self.cr.lv.order[self.cr.pos as usize] as usize] {
            if base == a::FP {
                self.cr.shrink_bad = true;
            } else if base == a::SP {
                self.warm_sp = true;
            }
        }
    }

    const fn warm_calls(self: &Self) bool {
        return self.calls_before(self.cr.rare_at(self.code.len() as u32));
    }

    pub(module) const fn calls_before(self: &Self, to: u32) bool {
        return self.calls_in(0, to);
    }

    pub(module) fn set_pred(self: &mut Self, c: u16, v: Value, w: Value, sz: u32, n: u32) {
        let rm = self.vec_use(v, V0 + 30) as u32 - V0 as u32;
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

    pub(module) const fn holds_pred(self: &Self, m: Value, sz: u32) bool {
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

    pub(module) const fn calls_in(self: &Self, from: u32, to: u32) bool {
        for w in from..to {
            let x = self.code[w as usize];
            if (x & 0xFC000000) == 0x94000000 || (x & 0xFFFFFC1F) == 0xD63F0000 {
                return true;
            }
        }
        return false;
    }

    fn frame_layout(self: &mut Self) {
        let b = self.cr.b();
        let mut out_sz: u32 = 0;
        for q in 0..self.cr.lv.order.len() {
            let bk = b.blocks[self.cr.lv.order[q] as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_CALL && self.cr.intrinsic(t.a).len() == 0 || t.op == O_CALLIND {
                    if self.lay_call(t) && self.cr.lay.stack_bytes > out_sz {
                        out_sz = self.cr.lay.stack_bytes;
                    }
                }
            }
        }
        self.out_size = out_sz;
        self.cr.max_align = 16;
        self.cr.sret_off = -1;
        gc::res_relays(self);
        place::plan_asm_outs(&mut self.cr, false);
        let mut at = place::slot_layout(&mut self.cr, out_sz, []);
        self.va_save = NONE;
        if !self.apple && (b.pool[b.sig as usize + 1] & SIG_VARIADIC) != 0 {
            at = at + 15 & ~15u32;
            self.va_save = at;
            at += 192;
        }
        at = place::frame_canary(&mut self.cr, at);
        self.dit = -1;
        self.cr.spill_base = at + 15 & ~15u32;
        self.cr.spill_top = 0;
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

    const fn arrived_in(self: &Self, x: u32, r: u8) bool {
        return r <= 8 && self.code.len() as u32 == self.cr.arr_at && self.cr.lv.def_blk[self.cr.cur as usize] == self.cr.arr_blk && self.cr.arrived[r as usize] == x;
    }

    pub(module) fn copy_mem(self: &mut Self, db0: u32, do0: i64, sb0: u32, so0: i64, n: u32) {
        let mut db = db0;
        let mut do_ = do0;
        let mut sb = sb0;
        let mut so = so0;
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

    fn store_bytes(self: &mut Self, r: u8, base: u32, off: i64, n: u32) {
        if n == 1 || n == 2 || n == 4 || n == 8 {
            self.mem(size_kind(n), false, r, base, off);
            return;
        }
        let mut at: u32 = 0;
        let mut src = r;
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

    fn load_bytes(self: &mut Self, r: u8, base: u32, off: i64, n: u32) {
        if n == 1 || n == 2 || n == 4 || n == 8 {
            self.mem(size_kind(n), true, r, base, off);
            return;
        }
        let mut at: u32 = 0;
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
