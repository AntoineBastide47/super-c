// Semantic simulator oracle, differential verification against `lir::eval`, x64asm machine-code
// decoding, ELF/COFF object verification, and disassembly regression tests for the virtual-register
// x86-64 MIR + greedy register allocator pipeline (`target::x64mir*`, `codegen::greedy_ra`).
import lir::ir as *;
import lir::parse as lparse;
import lir::verify as lver;
import lir::eval as lev;
import codegen::live as lv;
import codegen::abi as ab;
import codegen::place as place;
import codegen::obj as ob;
import codegen::greedy_ra as gra;
import target::x64 as x;
import target::x64asm as xa;
import target::x64mir as m;
import target::x64mir_isel as isel;
import target::x64mir_emit as emit;
import target::x64gen as x64gen;
import target::sysv as cc;
import target::win64 as w64;
import target::intrin as intrin;
import target::native as nat;
import target::table as tgt;
import ast::ast as ast;
import std::float as fl;

const R14: u8 = 14;
const R15: u8 = 15;

// SysV CSRs: rbx(3), rbp(5), r12..r15(12..15).
const SYSV_CSR_MASK: u64 = 0x0000_F028u64;
// Win64 CSRs: rbx(3), rbp(5), rsi(6), rdi(7), r12..r15(12..15), xmm6..xmm15(22..31).
const WIN64_CSR_MASK: u64 = 0xFFC0_F0E8u64;

const SIM_MEM_SIZE: usize = 65536;
const SIM_DATA_BASE: u64 = 256;
const SIM_STACK_TOP: u64 = 64512; // leaves 1024B above for top-level stack args & sret buffers
const SIM_DEFAULT_MAX_STEPS: u64 = 100000;

const fn abi_csr_mask(win: bool) u64 {
    return ast::pick(win, WIN64_CSR_MASK, SYSV_CSR_MASK);
}

const fn mask_sz(v: u64, sz: u8) u64 {
    return switch sz {
        1 => v & 0xFFu64,
        2 => v & 0xFFFFu64,
        4 => v & 0xFFFF_FFFFu64,
        _ => v,
    };
}

const fn sext_sz(v: u64, sz: u8) i64 {
    return switch sz {
        1 => (v as u8) as i8,
        2 => (v as u16) as i16,
        4 => (v as u32) as i32,
        _ => v as i64,
    };
}

const fn sign_bit(v: u64, sz: u8) bool {
    return switch sz {
        1 => (v & 0x80u64) != 0,
        2 => (v & 0x8000u64) != 0,
        4 => (v & 0x8000_0000u64) != 0,
        _ => (v & 0x8000_0000_0000_0000u64) != 0,
    };
}

const fn even_parity(b: u8) bool {
    return ((b as u32).count_ones() & 1) == 0;
}

const fn max_unsigned_sz(sz: u8) u64 {
    return switch sz {
        1 => 0xFFu64,
        2 => 0xFFFFu64,
        4 => 0xFFFF_FFFFu64,
        _ => 0xFFFF_FFFF_FFFF_FFFFu64,
    };
}

const fn read_imm(mf: &m::MirFn, mi: &m::MInst) i64 {
    if mi.imm_idx != m::NO_REG && mi.imm_idx as usize < mf.imm_pool.len() {
        return mf.imm_pool[mi.imm_idx as usize];
    }
    return mi.disp;
}

const fn read_store_imm(mf: &m::MirFn, mi: &m::MInst) i64 {
    if mi.imm_idx != m::NO_REG && mi.imm_idx as usize < mf.imm_pool.len() {
        return mf.imm_pool[mi.imm_idx as usize];
    }
    return mi.imm_idx as i32;
}

// One compiled MIR function plus its RA metrics, emitted machine code, and ABI layout.
struct CompiledFn {
    sym: u32,
    ret_ty: u8,
    mf: m::MirFn,
    ra_res: gra::RaResult,
    code: x::Code,
    lay: ab::CallLayout,
    body_syms: Vector<u32>, // copy of LIR `Body.syms` for resolving `MirCall.sym` / `MirSym.lir_sym`
}

struct MirCheckStats {
    spills: u32,
    coalesced: u32,
    remats: u32,
    folded: u32,
}

extend MirCheckStats as Copy {}

// ---- Full Self-Contained x86-64 MIR Semantic Simulator ----

struct Sim {
    gp: [u64; 16],
    xmm: [u64; 16],
    xmm_hi: [u64; 16],
    zf: bool,
    sf: bool,
    cf: bool,
    of: bool,
    pf: bool,
    mem: Vector<u8>,
    fb_addr: u64,
    steps: u64,
    max_steps: u64,
    win: bool,
    depth: u32,
    sym_addr: Vector<u64>, // pkg_sym -> simulated address
    sym_to_fn: Vector<u32>, // pkg_sym -> index in `fns` (NONE if not defined)
    err: String,
}

extend Sim {
    fn new(win: bool) Sim {
        let mut mem = Vector::<u8>::new();
        mem.resize_default(SIM_MEM_SIZE);
        return Sim {
            gp: [0; 16],
            xmm: [0; 16],
            xmm_hi: [0; 16],
            zf: false,
            sf: false,
            cf: false,
            of: false,
            pf: false,
            mem: mem,
            fb_addr: SIM_STACK_TOP - 16,
            steps: 0,
            max_steps: SIM_DEFAULT_MAX_STEPS,
            win: win,
            depth: 0,
            sym_addr: Vector::<u64>::new(),
            sym_to_fn: Vector::<u32>::new(),
            err: String::new(),
        };
    }

    fn init_package(self: &mut Self, p: &Package, fns: &Vector<CompiledFn>) {
        self.sym_addr.truncate(0);
        self.sym_to_fn.truncate(0);
        for _ in 0..p.syms.len() {
            self.sym_addr.push(0);
            self.sym_to_fn.push(NONE);
        }
        for k in 0..fns.len() {
            self.sym_to_fn[fns[k].sym as usize] = k as u32;
        }
        let mut cursor = SIM_DATA_BASE;
        for s in 0..p.syms.len() {
            cursor = cursor + 15 & ~15u64;
            self.sym_addr[s] = cursor;
            let sy = p.syms[s];
            if sy.kind == SK_DATA && sy.def != NONE {
                let d = p.data[sy.def as usize];
                let sz = d.size as u64;
                assert(cursor + sz < 4096, "sim: data region exceeded");
                for b in 0..d.nbytes as usize {
                    self.mem[cursor as usize + b] = p.bytes[d.bytes as usize + b];
                }
                cursor += if sz > 16 {
                    sz
                } else {
                    16
                };
            } else {
                cursor += 16;
            }
        }
    }

    fn fail(self: &mut Self, msg: str) bool {
        if self.err.len() == 0 {
            self.err.push_str(msg);
        }
        return false;
    }

    fn get_gp(self: &mut Self, r: u32) u64 {
        if r >= 16 {
            let _ = self.fail("sim: invalid GP register index");
            return 0;
        }
        return self.gp[r as usize];
    }

    fn set_gp_full(self: &mut Self, r: u32, v: u64) bool {
        if r >= 16 {
            return self.fail("sim: invalid GP dst register index");
        }
        self.gp[r as usize] = v;
        return true;
    }

    fn set_gp_sz(self: &mut Self, r: u32, v: u64, sz: u8) bool {
        if r >= 16 {
            return self.fail("sim: invalid GP dst register index");
        }
        let idx = r as usize;
        if sz == 8 || sz == 0 {
            self.gp[idx] = v;
        } else if sz == 4 {
            // x86-64: 32-bit GP write zero-extends into 64-bit register.
            self.gp[idx] = v & 0xFFFF_FFFFu64;
        } else if sz == 2 {
            self.gp[idx] = self.gp[idx] & ~0xFFFFu64 | v & 0xFFFFu64;
        } else {
            self.gp[idx] = self.gp[idx] & ~0xFFu64 | v & 0xFFu64;
        }
        return true;
    }

    fn get_xmm(self: &mut Self, r: u32) u64 {
        if r < m::FP_BASE || r >= m::FP_BASE + 16 {
            let _ = self.fail("sim: invalid XMM register index");
            return 0;
        }
        return self.xmm[(r - m::FP_BASE) as usize];
    }

    fn set_xmm(self: &mut Self, r: u32, v: u64) bool {
        if r < m::FP_BASE || r >= m::FP_BASE + 16 {
            return self.fail("sim: invalid XMM dst register index");
        }
        self.xmm[(r - m::FP_BASE) as usize] = v;
        self.xmm_hi[(r - m::FP_BASE) as usize] = 0;
        return true;
    }

    fn set_xmm16(self: &mut Self, r: u32, lo: u64, hi: u64) bool {
        if r < m::FP_BASE || r >= m::FP_BASE + 16 {
            return self.fail("sim: invalid XMM dst register index");
        }
        self.xmm[(r - m::FP_BASE) as usize] = lo;
        self.xmm_hi[(r - m::FP_BASE) as usize] = hi;
        return true;
    }

    fn load_le(self: &mut Self, addr: u64, sz: u8) u64 {
        let n = if sz == 0 {
            8u64
        } else {
            sz as u64
        };
        if addr < 16 || addr + n > self.mem.len() as u64 {
            let _ = self.fail(format("sim: out-of-bounds load at 0x{:x} sz={}", addr, n).as_str());
            return 0;
        }
        let mut out: u64 = 0;
        for k in 0..n as usize {
            if k < 8 {
                out |= self.mem[addr as usize + k] as u64 << (8 * k) as u64;
            }
        }
        return out;
    }

    fn store_le(self: &mut Self, addr: u64, sz: u8, val: u64) bool {
        let n = if sz == 0 {
            8u64
        } else {
            sz as u64
        };
        if addr < 16 || addr + n > self.mem.len() as u64 {
            return self.fail(format("sim: out-of-bounds store at 0x{:x} sz={}", addr, n).as_str());
        }
        for k in 0..n as usize {
            self.mem[addr as usize + k] = if k < 8 {
                (val >> (8 * k) as u64 & 0xFF) as u8
            } else {
                0u8
            };
        }
        return true;
    }

    fn resolve_mir_sym(self: &mut Self, mf: &m::MirFn, body_syms: []u32, sym_idx: i32) u64 {
        if sym_idx < 0 || sym_idx as usize >= mf.syms.len() {
            let _ = self.fail("sim: mir sym index out of range");
            return 0;
        }
        let ms = mf.syms[sym_idx as usize];
        if ms.lir_sym as usize >= body_syms.len() {
            let _ = self.fail("sim: lir sym index out of range");
            return 0;
        }
        let ps = body_syms[ms.lir_sym as usize] as usize;
        if ps >= self.sym_addr.len() {
            let _ = self.fail("sim: pkg sym out of range");
            return 0;
        }
        return self.sym_addr[ps].wrapping_add((ms.addend as i64) as u64);
    }

    fn eff_addr(self: &mut Self, mf: &m::MirFn, body_syms: []u32, mi: &m::MInst) u64 {
        if mi.base == m::MEM_SPILL {
            let slot = mi.disp as usize;
            if slot >= mf.slot_off.len() {
                let _ = self.fail("sim: spill slot out of range");
                return 0;
            }
            let off = mf.spill_base + mf.slot_off[slot];
            return self.gp[x::RSP as usize].wrapping_add(off);
        }
        if mi.base == m::MEM_RIP {
            return self.resolve_mir_sym(mf, body_syms, mi.disp);
        }
        let base_val: u64 = if mi.base == m::MEM_RSP || mi.base == m::MEM_OUT {
            self.gp[x::RSP as usize]
        } else if mi.base == m::MEM_FB {
            self.fb_addr
        } else if mi.base == m::NO_REG {
            0u64
        } else {
            self.get_gp(mi.base)
        };
        let idx_val: u64 = if mi.idx == m::NO_REG {
            0u64
        } else {
            self.get_gp(mi.idx) << (mi.scale as u64 & 3)
        };
        return base_val.wrapping_add(idx_val).wrapping_add((mi.disp as i64) as u64);
    }

    const fn eval_cc(self: &Self, cc: u8) bool {
        return switch cc as u32 {
            x::CC_O => self.of,
            x::CC_NO => !self.of,
            x::CC_B => self.cf,
            x::CC_AE => !self.cf,
            x::CC_E => self.zf,
            x::CC_NE => !self.zf,
            x::CC_BE => self.cf || self.zf,
            x::CC_A => !self.cf && !self.zf,
            x::CC_S => self.sf,
            x::CC_NS => !self.sf,
            x::CC_P => self.pf,
            x::CC_NP => !self.pf,
            x::CC_L => self.sf != self.of,
            x::CC_GE => self.sf == self.of,
            x::CC_LE => self.zf || self.sf != self.of,
            x::CC_G => !self.zf && self.sf == self.of,
            _ => false,
        };
    }

    const fn set_logic_flags(self: &mut Self, res: u64, sz: u8) {
        self.cf = false;
        self.of = false;
        self.zf = res == 0;
        self.sf = sign_bit(res, sz);
        self.pf = even_parity(res as u8);
    }

    // Execute two-address ALU op `sub` (x64::ADD..CMP) updating EFLAGS; returns `(res, writes_dst)`.
    fn exec_alu(self: &mut Self, sub: u8, sz: u8, a_raw: u64, b_raw: u64) (u64, bool) {
        let a = mask_sz(a_raw, sz);
        let b = mask_sz(b_raw, sz);
        let max_u = max_unsigned_sz(sz);
        switch sub as u32 {
            x::ADD => {
                let res = mask_sz(a.wrapping_add(b), sz);
                self.cf = if sz == 8 {
                    res < a
                } else {
                    a + b > max_u
                };
                self.of = sign_bit(a, sz) == sign_bit(b, sz) && sign_bit(res, sz) != sign_bit(a, sz);
                self.zf = res == 0;
                self.sf = sign_bit(res, sz);
                self.pf = even_parity(res as u8);
                return (res, true);
            },
            x::ADC => {
                let cin = ast::pick(self.cf, 1u64, 0u64);
                let s1 = a.wrapping_add(b);
                let c1 = s1 < a;
                let s2 = s1.wrapping_add(cin);
                let c2 = s2 < s1;
                let res = mask_sz(s2, sz);
                self.cf = if sz == 8 {
                    c1 || c2
                } else {
                    a + b + cin > max_u
                };
                self.of = sign_bit(a, sz) == sign_bit(b, sz) && sign_bit(res, sz) != sign_bit(a, sz);
                self.zf = res == 0;
                self.sf = sign_bit(res, sz);
                self.pf = even_parity(res as u8);
                return (res, true);
            },
            x::SUB | x::CMP => {
                let res = mask_sz(a.wrapping_sub(b), sz);
                self.cf = a < b;
                self.of = sign_bit(a, sz) != sign_bit(b, sz) && sign_bit(res, sz) != sign_bit(a, sz);
                self.zf = res == 0;
                self.sf = sign_bit(res, sz);
                self.pf = even_parity(res as u8);
                return (res, sub as u32 != x::CMP);
            },
            x::SBB => {
                let bin = ast::pick(self.cf, 1u64, 0u64);
                let res = mask_sz(a.wrapping_sub(b).wrapping_sub(bin), sz);
                self.cf = if sz == 8 {
                    a < b || a == b && bin != 0
                } else {
                    a < b + bin
                };
                self.of = sign_bit(a, sz) != sign_bit(b, sz) && sign_bit(res, sz) != sign_bit(a, sz);
                self.zf = res == 0;
                self.sf = sign_bit(res, sz);
                self.pf = even_parity(res as u8);
                return (res, true);
            },
            x::AND => {
                let res = mask_sz(a & b, sz);
                self.set_logic_flags(res, sz);
                return (res, true);
            },
            x::OR => {
                let res = mask_sz(a | b, sz);
                self.set_logic_flags(res, sz);
                return (res, true);
            },
            x::XOR => {
                let res = mask_sz(a ^ b, sz);
                self.set_logic_flags(res, sz);
                return (res, true);
            },
            _ => {
                let _ = self.fail("sim: unknown ALU sub-opcode");
                return (0, false);
            },
        }
    }

    fn exec_shift(self: &mut Self, sub: u8, sz: u8, a_raw: u64, raw_cnt: u64) u64 {
        let a = mask_sz(a_raw, sz);
        let cnt = if sz == 8 {
            raw_cnt & 63
        } else {
            raw_cnt & 31
        } as u32;
        if cnt == 0 {
            return a;
        }
        let bits = sz as u32 * 8;
        switch sub as u32 {
            x::SHL => {
                let res = if cnt >= bits {
                    0u64
                } else {
                    mask_sz(a << cnt as u64, sz)
                };
                self.cf = cnt <= bits && (a >> (bits - cnt) as u64 & 1) != 0;
                self.of = sign_bit(res, sz) != self.cf;
                self.zf = res == 0;
                self.sf = sign_bit(res, sz);
                self.pf = even_parity(res as u8);
                return res;
            },
            x::SHR => {
                let res = if cnt >= bits {
                    0u64
                } else {
                    a >> cnt as u64
                };
                self.cf = cnt <= bits && (a >> (cnt - 1) as u64 & 1) != 0;
                self.of = sign_bit(a, sz);
                self.zf = res == 0;
                self.sf = sign_bit(res, sz);
                self.pf = even_parity(res as u8);
                return res;
            },
            x::SAR => {
                let sa = sext_sz(a, sz);
                let res = if cnt >= bits {
                    ast::pick(sa < 0, max_unsigned_sz(sz), 0u64)
                } else {
                    mask_sz((sa >> cnt as i64) as u64, sz)
                };
                self.cf = if cnt <= bits {
                    (sa >> (cnt - 1) as i64 & 1) != 0
                } else {
                    sa < 0
                };
                self.of = false;
                self.zf = res == 0;
                self.sf = sign_bit(res, sz);
                self.pf = even_parity(res as u8);
                return res;
            },
            x::ROL => {
                let r = cnt % bits;
                let res = if r == 0 {
                    a
                } else {
                    mask_sz(a << r as u64 | a >> (bits - r) as u64, sz)
                };
                self.cf = (res & 1) != 0;
                self.of = sign_bit(res, sz) != self.cf;
                return res;
            },
            x::ROR => {
                let r = cnt % bits;
                let res = if r == 0 {
                    a
                } else {
                    mask_sz(a >> r as u64 | a << (bits - r) as u64, sz)
                };
                self.cf = sign_bit(res, sz);
                self.of = sign_bit(res, sz) != ((res >> (bits - 2) as u64 & 1) != 0);
                return res;
            },
            _ => {
                let _ = self.fail("sim: unknown shift sub-opcode");
                return 0;
            },
        }
    }

    const fn exec_imul(self: &mut Self, sz: u8, fl: u16, a_raw: u64, b_raw: u64) u64 {
        if (fl & m::MIF_UNSIGNED) != 0 {
            let ua = mask_sz(a_raw, sz) as u128;
            let ub = mask_sz(b_raw, sz) as u128;
            let prod = ua * ub;
            let ovf = prod > max_unsigned_sz(sz);
            self.cf = ovf;
            self.of = ovf;
            return mask_sz(prod as u64, sz);
        }
        let sa = sext_sz(a_raw, sz) as i128;
        let sb = sext_sz(b_raw, sz) as i128;
        let prod = sa * sb;
        let low = mask_sz(prod as u64, sz);
        let trunc = sext_sz(low, sz) as i128;
        let ovf = prod != trunc;
        self.cf = ovf;
        self.of = ovf;
        return low;
    }

    fn exec_fp_alu(self: &mut Self, sub: u8, sz: u8, a_bits: u64, b_bits: u64) u64 {
        if sz == 4 {
            if sub == m::FP_NEG {
                return a_bits & 0xFFFF_FFFFu64 ^ 0x8000_0000u64;
            }
            let a = fl::f32_from_bits(a_bits as u32);
            let b = fl::f32_from_bits(b_bits as u32);
            let r: f32 = switch sub {
                m::FP_ADD => a + b,
                m::FP_SUB => a - b,
                m::FP_MUL => a * b,
                m::FP_DIV => a / b,
                m::FP_SQRT => a.sqrt(),
                _ => {
                    let _ = self.fail("sim: unknown f32 alu sub");
                    0.0f32
                },
            };
            return fl::f32_bits(r);
        }
        if sub == m::FP_NEG {
            return a_bits ^ 0x8000_0000_0000_0000u64;
        }
        let a = fl::f64_from_bits(a_bits);
        let b = fl::f64_from_bits(b_bits);
        let r: f64 = switch sub {
            m::FP_ADD => a + b,
            m::FP_SUB => a - b,
            m::FP_MUL => a * b,
            m::FP_DIV => a / b,
            m::FP_SQRT => a.sqrt(),
            _ => {
                let _ = self.fail("sim: unknown f64 alu sub");
                0.0
            },
        };
        return fl::f64_bits(r);
    }

    const fn exec_fp_cmp(self: &mut Self, sz: u8, a_bits: u64, b_bits: u64) {
        self.of = false;
        self.sf = false;
        if sz == 4 {
            let a = fl::f32_from_bits(a_bits as u32);
            let b = fl::f32_from_bits(b_bits as u32);
            if a != a || b != b {
                // Unordered (NaN): ZF=1, PF=1, CF=1.
                self.zf = true;
                self.pf = true;
                self.cf = true;
            } else if a < b {
                self.zf = false;
                self.pf = false;
                self.cf = true;
            } else if a > b {
                self.zf = false;
                self.pf = false;
                self.cf = false;
            } else {
                self.zf = true;
                self.pf = false;
                self.cf = false;
            }
            return;
        }
        let a = fl::f64_from_bits(a_bits);
        let b = fl::f64_from_bits(b_bits);
        if a != a || b != b {
            self.zf = true;
            self.pf = true;
            self.cf = true;
        } else if a < b {
            self.zf = false;
            self.pf = false;
            self.cf = true;
        } else if a > b {
            self.zf = false;
            self.pf = false;
            self.cf = false;
        } else {
            self.zf = true;
            self.pf = false;
            self.cf = false;
        }
    }

    fn exec_fp_cvt(self: &mut Self, mi: &m::MInst) bool {
        let src_sz = if mi.scale == 0 {
            mi.sz
        } else {
            mi.scale
        };
        switch mi.sub {
            m::CVT_SI2F => {
                let sv = sext_sz(self.get_gp(mi.src0), src_sz);
                let bits = if mi.sz == 4 {
                    fl::f32_bits(sv as f32) as u64
                } else {
                    fl::f64_bits(sv as f64)
                };
                return self.set_xmm(mi.dst, bits);
            },
            m::CVT_UI2F => {
                let uv = mask_sz(self.get_gp(mi.src0), src_sz);
                let bits = if mi.sz == 4 {
                    fl::f32_bits(uv as f32) as u64
                } else {
                    fl::f64_bits(uv as f64)
                };
                return self.set_xmm(mi.dst, bits);
            },
            m::CVT_F2SI => {
                let xbits = self.get_xmm(mi.src0);
                let sv: i64 = if src_sz == 4 {
                    fl::f32_from_bits(xbits as u32) as i64
                } else {
                    fl::f64_from_bits(xbits) as i64
                };
                return self.set_gp_sz(mi.dst, sv as u64, mi.sz);
            },
            m::CVT_F2UI => {
                let xbits = self.get_xmm(mi.src0);
                let uv: u64 = if src_sz == 4 {
                    fl::f32_from_bits(xbits as u32) as u64
                } else {
                    fl::f64_from_bits(xbits) as u64
                };
                return self.set_gp_sz(mi.dst, uv, mi.sz);
            },
            m::CVT_F32_F64 => {
                let f = fl::f32_from_bits(self.get_xmm(mi.src0) as u32);
                return self.set_xmm(mi.dst, fl::f64_bits(f));
            },
            m::CVT_F64_F32 => {
                let f = fl::f64_from_bits(self.get_xmm(mi.src0));
                return self.set_xmm(mi.dst, fl::f32_bits(f as f32));
            },
            m::CVT_GP_XMM => {
                let v = mask_sz(self.get_gp(mi.src0), mi.sz);
                return self.set_xmm(mi.dst, v);
            },
            m::CVT_XMM_GP => {
                let v = mask_sz(self.get_xmm(mi.src0), mi.sz);
                return self.set_gp_sz(mi.dst, v, mi.sz);
            },
            _ => {
                return self.fail("sim: unknown MI_FP_CVT sub");
            },
        }
    }

    fn exec_ext_call(self: &mut Self, kind: u8) bool {
        let dst = self.gp[ast::pick(self.win, x::RCX, x::RDI) as usize];
        let a1 = self.gp[ast::pick(self.win, x::RDX, x::RSI) as usize];
        let len = self.gp[ast::pick(self.win, x::R8, x::RDX) as usize];
        if kind == 1 || kind == 3 {
            // memcpy / memmove
            if len > 0 {
                if dst < 16 || dst + len > self.mem.len() as u64 || a1 < 16 || a1 + len > self.mem.len() as u64 {
                    return self.fail("sim: memcpy/memmove out of bounds");
                }
                if dst > a1 && dst < a1 + len {
                    let mut k = len;
                    while k > 0 {
                        k -= 1;
                        self.mem[(dst + k) as usize] = self.mem[(a1 + k) as usize];
                    }
                } else {
                    for k in 0..len {
                        self.mem[(dst + k) as usize] = self.mem[(a1 + k) as usize];
                    }
                }
            }
            self.gp[x::RAX as usize] = dst;
            return true;
        }
        if kind == 2 {
            // memset
            if len > 0 {
                if dst < 16 || dst + len > self.mem.len() as u64 {
                    return self.fail("sim: memset out of bounds");
                }
                let b = (a1 & 0xFF) as u8;
                for k in 0..len {
                    self.mem[(dst + k) as usize] = b;
                }
            }
            self.gp[x::RAX as usize] = dst;
            return true;
        }
        if kind == 4 {
            return self.fail("sim: callee invoked __sc_panic");
        }
        return self.fail("sim: unknown external call kind");
    }

    // Execute one physical-register `MirFn` directly, checking ABI CSR preservation against `mf.used_csr`,
    // caller-saved clobber discipline across internal calls, and `max_steps`.
    fn exec_mir(
        self: &mut Self,
        mf: &m::MirFn,
        body_syms: []u32,
        fns: &Vector<CompiledFn>,
        caller_rsp: u64,
        init_sentinels: bool,
    ) bool {
        if self.depth >= 64 {
            return self.fail("sim: call depth exceeded");
        }
        self.depth += 1;
        let saved_rsp = self.gp[x::RSP as usize];
        let saved_fb = self.fb_addr;

        // Allocate frame below `caller_rsp - 16`: `[fb_addr + 16]` equals `[caller_rsp + 0]`.
        let frame_need = mf.spill_base + mf.spill_bytes + 256 + 15 & ~15u32;
        let new_fb = caller_rsp - 16;
        let new_rsp = new_fb - frame_need as u64 & ~15u64;
        if new_rsp < 4096 {
            self.depth -= 1;
            return self.fail("sim: stack overflow");
        }
        self.fb_addr = new_fb;
        self.gp[x::RSP as usize] = new_rsp;

        // Snapshot / seed ABI CSRs to verify every CSR NOT in `mf.used_csr` is untouched at `MI_RET`.
        let csr_mask = abi_csr_mask(self.win);
        let mut entry_gp: [u64; 16] = [0; 16];
        let mut entry_xmm: [u64; 16] = [0; 16];
        for r in 0..16u32 {
            if (csr_mask >> r as u64 & 1) != 0 {
                if init_sentinels {
                    self.gp[r as usize] = if r == x::RBP as u32 {
                        new_fb
                    } else {
                        0xCA11_EE5A_0000_0000u64 | r as u64 << 8 | self.depth as u64
                    };
                }
                entry_gp[r as usize] = self.gp[r as usize];
            }
            if (csr_mask >> (16 + r) as u64 & 1) != 0 {
                if init_sentinels {
                    self.xmm[r as usize] = 0xCA11_EE5B_0000_0000u64 | r as u64 << 8 | self.depth as u64;
                }
                entry_xmm[r as usize] = self.xmm[r as usize];
            }
        }
        // When invoked from a caller (not top-level), simulate prologue setting `rbp = new_fb`
        // (and restoring caller's `rbp` on epilogue).
        if !init_sentinels {
            self.gp[x::RBP as usize] = new_fb;
            entry_gp[x::RBP as usize] = new_fb;
        }

        if mf.blocks.len() == 0 {
            self.depth -= 1;
            return self.fail("sim: MirFn has no blocks");
        }

        let mut cur_blk: usize = 0;
        let mut returned = false;
        while !returned {
            if cur_blk >= mf.blocks.len() {
                self.depth -= 1;
                return self.fail("sim: jumped to out-of-range block");
            }
            let blk = mf.blocks[cur_blk];
            let mut next_blk: usize = mf.blocks.len();
            let mut branched = false;
            for idx in blk.lo..blk.hi {
                let mi = mf.insts[idx as usize];
                if (mi.fl & m::MIF_DEAD) != 0 || mi.op == m::MI_NOP {
                    continue;
                }
                self.steps += 1;
                if self.steps > self.max_steps {
                    self.depth -= 1;
                    return self.fail(format("sim: step limit ({}) exceeded", self.max_steps).as_str());
                }
                switch mi.op {
                    m::MI_COPY => {
                        if (mi.fl & m::MIF_FP) != 0 || mi.dst >= m::FP_BASE {
                            let v = self.get_xmm(mi.src0);
                            if !self.set_xmm(mi.dst, v) {
                                self.depth -= 1;
                                return false;
                            }
                        } else {
                            let v = self.get_gp(mi.src0);
                            let w = if mi.sz == 4 {
                                v & 0xFFFF_FFFFu64
                            } else {
                                v
                            };
                            if !self.set_gp_full(mi.dst, w) {
                                self.depth -= 1;
                                return false;
                            }
                        }
                    },
                    m::MI_MOVI => {
                        let v = read_imm(mf, &mi) as u64;
                        let w = mask_sz(
                            v,
                            if mi.sz == 0 {
                                8
                            } else {
                                mi.sz
                            },
                        );
                        if !self.set_gp_full(mi.dst, w) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_MOVSX => {
                        let v = sext_sz(self.get_gp(mi.src0), mi.sub) as u64;
                        let w = if mi.sz == 4 {
                            v & 0xFFFF_FFFFu64
                        } else {
                            v
                        };
                        if !self.set_gp_full(mi.dst, w) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_MOVZX => {
                        let v = mask_sz(self.get_gp(mi.src0), mi.sub);
                        if !self.set_gp_full(mi.dst, v) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_MOVSX_M => {
                        let addr = self.eff_addr(mf, body_syms, &mi);
                        let raw = self.load_le(addr, mi.sub);
                        if self.err.len() != 0 {
                            self.depth -= 1;
                            return false;
                        }
                        let v = sext_sz(raw, mi.sub) as u64;
                        let w = if mi.sz == 4 {
                            v & 0xFFFF_FFFFu64
                        } else {
                            v
                        };
                        if !self.set_gp_full(mi.dst, w) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_MOVZX_M => {
                        let addr = self.eff_addr(mf, body_syms, &mi);
                        let raw = self.load_le(addr, mi.sub);
                        if self.err.len() != 0 {
                            self.depth -= 1;
                            return false;
                        }
                        let v = mask_sz(raw, mi.sub);
                        if !self.set_gp_full(mi.dst, v) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_LEA => {
                        let addr = self.eff_addr(mf, body_syms, &mi);
                        if self.err.len() != 0 {
                            self.depth -= 1;
                            return false;
                        }
                        let w = if mi.sz == 4 {
                            addr & 0xFFFF_FFFFu64
                        } else {
                            addr
                        };
                        if !self.set_gp_full(mi.dst, w) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_SYMADDR => {
                        let addr = self.resolve_mir_sym(mf, body_syms, mi.disp);
                        if self.err.len() != 0 || !self.set_gp_full(mi.dst, addr) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_LOAD => {
                        let addr = self.eff_addr(mf, body_syms, &mi);
                        let v = self.load_le(addr, mi.sz);
                        if self.err.len() != 0 || !self.set_gp_full(mi.dst, v) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_STORE => {
                        let addr = self.eff_addr(mf, body_syms, &mi);
                        let v = self.get_gp(mi.src0);
                        if self.err.len() != 0 || !self.store_le(addr, mi.sz, v) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_STOREI => {
                        let addr = self.eff_addr(mf, body_syms, &mi);
                        let v = read_store_imm(mf, &mi) as u64;
                        if self.err.len() != 0 || !self.store_le(addr, mi.sz, v) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_ALU_RR => {
                        let a = self.get_gp(mi.src0);
                        let b = self.get_gp(mi.src1);
                        let (res, wr) = self.exec_alu(mi.sub, mi.sz, a, b);
                        if self.err.len() != 0 || wr && !self.set_gp_sz(mi.dst, res, mi.sz) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_ALU_RI => {
                        let a = self.get_gp(mi.src0);
                        let b = read_imm(mf, &mi) as u64;
                        let (res, wr) = self.exec_alu(mi.sub, mi.sz, a, b);
                        if self.err.len() != 0 || wr && !self.set_gp_sz(mi.dst, res, mi.sz) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_ALU_RM => {
                        let a = self.get_gp(mi.src0);
                        let addr = self.eff_addr(mf, body_syms, &mi);
                        let b = self.load_le(addr, mi.sz);
                        if self.err.len() != 0 {
                            self.depth -= 1;
                            return false;
                        }
                        let (res, wr) = self.exec_alu(mi.sub, mi.sz, a, b);
                        if self.err.len() != 0 || wr && !self.set_gp_sz(mi.dst, res, mi.sz) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_RMW_MR => {
                        let addr = self.eff_addr(mf, body_syms, &mi);
                        let a = self.load_le(addr, mi.sz);
                        let b = self.get_gp(mi.src0);
                        if self.err.len() != 0 {
                            self.depth -= 1;
                            return false;
                        }
                        let (res, wr) = self.exec_alu(mi.sub, mi.sz, a, b);
                        if self.err.len() != 0 || wr && !self.store_le(addr, mi.sz, res) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_RMW_MI => {
                        let addr = self.eff_addr(mf, body_syms, &mi);
                        let a = self.load_le(addr, mi.sz);
                        let b = read_imm(mf, &mi) as u64;
                        if self.err.len() != 0 {
                            self.depth -= 1;
                            return false;
                        }
                        let (res, wr) = self.exec_alu(mi.sub, mi.sz, a, b);
                        if self.err.len() != 0 || wr && !self.store_le(addr, mi.sz, res) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_CMP_RR => {
                        let a = self.get_gp(mi.src0);
                        let b = self.get_gp(mi.src1);
                        let _ = self.exec_alu(x::CMP as u8, mi.sz, a, b);
                    },
                    m::MI_CMP_RI => {
                        let a = self.get_gp(mi.src0);
                        let b = read_imm(mf, &mi) as u64;
                        let _ = self.exec_alu(x::CMP as u8, mi.sz, a, b);
                    },
                    m::MI_CMP_RM => {
                        let addr = self.eff_addr(mf, body_syms, &mi);
                        let mval = self.load_le(addr, mi.sz);
                        if self.err.len() != 0 {
                            self.depth -= 1;
                            return false;
                        }
                        if mi.src0 == m::NO_REG {
                            let b = read_store_imm(mf, &mi) as u64;
                            let _ = self.exec_alu(x::CMP as u8, mi.sz, mval, b);
                        } else {
                            let a = self.get_gp(mi.src0);
                            let _ = self.exec_alu(x::CMP as u8, mi.sz, a, mval);
                        }
                    },
                    m::MI_TEST_RR => {
                        let a = mask_sz(self.get_gp(mi.src0), mi.sz);
                        let b = mask_sz(self.get_gp(mi.src1), mi.sz);
                        self.set_logic_flags(a & b, mi.sz);
                    },
                    m::MI_TEST_RI => {
                        let a = mask_sz(self.get_gp(mi.src0), mi.sz);
                        let b = mask_sz(read_imm(mf, &mi) as u64, mi.sz);
                        self.set_logic_flags(a & b, mi.sz);
                    },
                    m::MI_BT_RR => {
                        let a = mask_sz(self.get_gp(mi.src0), mi.sz);
                        let bit = self.get_gp(mi.src1) & mi.sz as u64 * 8 - 1;
                        self.cf = (a >> bit & 1u64) != 0;
                    },
                    m::MI_BT_RI => {
                        let a = mask_sz(self.get_gp(mi.src0), mi.sz);
                        let bit = read_imm(mf, &mi) as u64 & mi.sz as u64 * 8 - 1;
                        self.cf = (a >> bit & 1u64) != 0;
                    },
                    m::MI_TEST_RM => {
                        let addr = self.eff_addr(mf, body_syms, &mi);
                        let a = mask_sz(self.load_le(addr, mi.sz), mi.sz);
                        if self.err.len() != 0 {
                            self.depth -= 1;
                            return false;
                        }
                        let b = if mi.src0 != m::NO_REG {
                            mask_sz(self.get_gp(mi.src0), mi.sz)
                        } else {
                            mask_sz(read_store_imm(mf, &mi) as u64, mi.sz)
                        };
                        self.set_logic_flags(a & b, mi.sz);
                    },
                    m::MI_UNARY => {
                        let a = mask_sz(self.get_gp(mi.src0), mi.sz);
                        if mi.sub as u32 == x::NEG {
                            let res = mask_sz(0u64.wrapping_sub(a), mi.sz);
                            self.cf = a != 0;
                            self.of = a == 1u64 << mi.sz as u64 * 8 - 1;
                            self.zf = res == 0;
                            self.sf = sign_bit(res, mi.sz);
                            self.pf = even_parity(res as u8);
                            if !self.set_gp_sz(mi.dst, res, mi.sz) {
                                self.depth -= 1;
                                return false;
                            }
                        } else if mi.sub as u32 == x::NOT {
                            // x86 NOT does not alter EFLAGS.
                            let res = mask_sz(~a, mi.sz);
                            if !self.set_gp_sz(mi.dst, res, mi.sz) {
                                self.depth -= 1;
                                return false;
                            }
                        } else {
                            self.depth -= 1;
                            return self.fail("sim: unknown MI_UNARY sub");
                        }
                    },
                    m::MI_SHIFT_RI => {
                        let a = self.get_gp(mi.src0);
                        let cnt = read_imm(mf, &mi) as u64;
                        let res = self.exec_shift(mi.sub, mi.sz, a, cnt);
                        if self.err.len() != 0 || !self.set_gp_sz(mi.dst, res, mi.sz) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_SHIFT_CL => {
                        let a = self.get_gp(mi.src0);
                        let cnt = self.gp[x::RCX as usize];
                        let res = self.exec_shift(mi.sub, mi.sz, a, cnt);
                        if self.err.len() != 0 || !self.set_gp_sz(mi.dst, res, mi.sz) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_IMUL_RR => {
                        let a = self.get_gp(mi.src0);
                        let b = self.get_gp(mi.src1);
                        let res = self.exec_imul(mi.sz, mi.fl, a, b);
                        if !self.set_gp_sz(mi.dst, res, mi.sz) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_IMUL_RM => {
                        let a = self.get_gp(mi.src0);
                        let addr = self.eff_addr(mf, body_syms, &mi);
                        let b = self.load_le(addr, mi.sz);
                        if self.err.len() != 0 {
                            self.depth -= 1;
                            return false;
                        }
                        let res = self.exec_imul(mi.sz, mi.fl, a, b);
                        if !self.set_gp_sz(mi.dst, res, mi.sz) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_IMUL_RRI => {
                        let a = self.get_gp(mi.src0);
                        let b = read_imm(mf, &mi) as u64;
                        let res = self.exec_imul(mi.sz, mi.fl, a, b);
                        if !self.set_gp_sz(mi.dst, res, mi.sz) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_IDIV => {
                        let sz = if mi.sz == 0 {
                            8u8
                        } else {
                            mi.sz
                        };
                        if mi.sub == m::DIV_UMUL || mi.sub == m::DIV_SMUL {
                            let a = mask_sz(self.gp[x::RAX as usize], sz);
                            let b = mask_sz(self.get_gp(mi.src0), sz);
                            let bits = sz as usize * 8;
                            if mi.sub == m::DIV_UMUL {
                                let p: u128 = a as u128 * b;
                                let lo = p as u64;
                                let hi = (p >> bits) as u64;
                                let _ = self.set_gp_sz(x::RAX, lo, sz);
                                let _ = self.set_gp_sz(x::RDX, hi, sz);
                                self.cf = hi != 0;
                                self.of = hi != 0;
                            } else {
                                let sa = sext_sz(a, sz) as i128;
                                let sb = sext_sz(b, sz) as i128;
                                let p: i128 = sa * sb;
                                let lo = p as u64;
                                let hi = (p >> bits) as u64;
                                let _ = self.set_gp_sz(x::RAX, lo, sz);
                                let _ = self.set_gp_sz(x::RDX, hi, sz);
                                let ovf = p != sext_sz(lo, sz);
                                self.cf = ovf;
                                self.of = ovf;
                            }
                        } else {
                            let divisor = mask_sz(self.get_gp(mi.src0), sz);
                            if divisor == 0 {
                                self.depth -= 1;
                                return self.fail("sim: division by zero");
                            }
                            let dividend = mask_sz(self.gp[x::RAX as usize], sz);
                            let mut q: u64 = 0;
                            let mut rem: u64 = 0;
                            if mi.sub == m::DIV_UDIV || mi.sub == m::DIV_UREM {
                                q = dividend / divisor;
                                rem = dividend % divisor;
                            } else {
                                let sd = sext_sz(dividend, sz);
                                let sv = sext_sz(divisor, sz);
                                if sv == -1 && (sz == 8 && sd == i64::MIN || sz == 4 && sd == i32::MIN as i64) {
                                    self.depth -= 1;
                                    return self.fail("sim: signed division overflow");
                                }
                                q = (sd / sv) as u64;
                                rem = (sd % sv) as u64;
                            }
                            let _ = self.set_gp_sz(x::RAX, q, sz);
                            let _ = self.set_gp_sz(x::RDX, rem, sz);
                        }
                    },
                    m::MI_BIT => {
                        let sz = if mi.sz == 0 {
                            8u8
                        } else {
                            mi.sz
                        };
                        let v = mask_sz(self.get_gp(mi.src0), sz);
                        let res: u64 = switch mi.sub {
                            m::BIT_CLZ => switch sz {
                                1 => (v as u8).leading_zeros() as u64,
                                2 => (v as u16).leading_zeros() as u64,
                                4 => (v as u32).leading_zeros() as u64,
                                _ => v.leading_zeros() as u64,
                            },
                            m::BIT_CTZ => switch sz {
                                1 => (v as u8).trailing_zeros() as u64,
                                2 => (v as u16).trailing_zeros() as u64,
                                4 => (v as u32).trailing_zeros() as u64,
                                _ => v.trailing_zeros() as u64,
                            },
                            m::BIT_POPCNT => v.count_ones() as u64,
                            m::BIT_BSWAP => switch sz {
                                2 => (v & 0xFF) << 8 | v >> 8 & 0xFF,
                                4 => (v as u32).swap_bytes(),
                                8 => v.swap_bytes(),
                                _ => v,
                            },
                            m::BIT_BLSR => {
                                let r = mask_sz(v & v.wrapping_sub(1), sz);
                                self.zf = r == 0;
                                self.cf = v == 0;
                                self.sf = sign_bit(r, sz);
                                self.of = false;
                                r
                            },
                            m::BIT_BLSMSK => {
                                let r = mask_sz(v ^ v.wrapping_sub(1), sz);
                                self.zf = false;
                                self.cf = v == 0;
                                self.sf = sign_bit(r, sz);
                                self.of = false;
                                r
                            },
                            m::BIT_BLSI => {
                                let r = mask_sz(v & 0u64.wrapping_sub(v), sz);
                                self.zf = r == 0;
                                self.cf = v != 0;
                                self.sf = sign_bit(r, sz);
                                self.of = false;
                                r
                            },
                            m::BIT_RORX => {
                                let bits = sz as u64 * 8;
                                let k = mi.disp as u64 & bits - 1;
                                if k == 0 {
                                    v
                                } else {
                                    mask_sz(v >> k | v << bits - k, sz)
                                }
                            },
                            m::BIT_BSF => switch sz {
                                4 => (v as u32).trailing_zeros() as u64,
                                _ => v.trailing_zeros() as u64,
                            },
                            m::BIT_BSR => switch sz {
                                4 => 31u64 - (v as u32).leading_zeros() as u64,
                                _ => 63u64 - v.leading_zeros() as u64,
                            },
                            m::BIT_CLZ_NZ => switch sz {
                                4 => (v as u32).leading_zeros() as u64,
                                _ => v.leading_zeros() as u64,
                            },
                            m::BIT_HI8 => v >> 8 & 0xFFu64,
                            m::BIT_BTC_RI => {
                                if mi.dst != mi.src0 {
                                    let _ = self.fail("sim: BIT_BTC_RI requires tied dst == src0");
                                }
                                let k = mi.disp as u64 & 63;
                                self.cf = (v >> k & 1) != 0;
                                v ^ 1u64 << k
                            },
                            _ => {
                                let _ = self.fail("sim: unknown MI_BIT sub");
                                0u64
                            },
                        };
                        if self.err.len() != 0 || !self.set_gp_sz(mi.dst, res, sz) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_SHX => {
                        let sz = if mi.sz <= 4 {
                            4u8
                        } else {
                            8u8
                        };
                        let a = mask_sz(self.get_gp(mi.src0), sz);
                        let b = mask_sz(self.get_gp(mi.src1), sz);
                        let res = if mi.sub == m::SHX_ANDN {
                            let r = mask_sz(~a & b, sz);
                            self.set_logic_flags(r, sz);
                            r
                        } else {
                            let bits = sz as u64 * 8;
                            let cnt = b & bits - 1;
                            if mi.sub == x::SHL as u8 {
                                mask_sz(a << cnt, sz)
                            } else if mi.sub == x::SHR as u8 {
                                a >> cnt
                            } else {
                                let sa = sext_sz(a, sz);
                                mask_sz((sa >> cnt as i64) as u64, sz)
                            }
                        };
                        if !self.set_gp_sz(mi.dst, res, sz) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_CMOV_RR => {
                        let val = if self.eval_cc(mi.sub) {
                            self.get_gp(mi.src1)
                        } else {
                            self.get_gp(mi.src0)
                        };
                        if !self.set_gp_sz(mi.dst, val, mi.sz) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_CMOV_RM => {
                        let addr = self.eff_addr(mf, body_syms, &mi);
                        let mv = self.load_le(addr, mi.sz);
                        if self.err.len() != 0 {
                            self.depth -= 1;
                            return false;
                        }
                        let val = if self.eval_cc(mi.sub) {
                            mv
                        } else {
                            self.get_gp(mi.src0)
                        };
                        if !self.set_gp_sz(mi.dst, val, mi.sz) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_SETCC => {
                        let val = ast::pick(self.eval_cc(mi.sub), 1u64, 0u64);
                        let ok = if mi.sz == 0 {
                            self.set_gp_sz(mi.dst, val, 1)
                        } else {
                            self.set_gp_full(mi.dst, val)
                        };
                        if !ok {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_FP_LOAD => {
                        let addr = self.eff_addr(mf, body_syms, &mi);
                        let bits = self.load_le(
                            addr,
                            if mi.sz == 16 {
                                8u8
                            } else {
                                mi.sz
                            },
                        );
                        let hi = if mi.sz == 16 && self.err.len() == 0 {
                            self.load_le(addr + 8, 8)
                        } else {
                            0u64
                        };
                        if self.err.len() != 0 || !self.set_xmm16(mi.dst, bits, hi) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_FP_STORE => {
                        let addr = self.eff_addr(mf, body_syms, &mi);
                        let bits = self.get_xmm(mi.src0);
                        let hi = if mi.sz == 16 && self.err.len() == 0 {
                            self.xmm_hi[(mi.src0 - m::FP_BASE) as usize]
                        } else {
                            0u64
                        };
                        if self.err.len() != 0 || !self.store_le(
                            addr,
                            if mi.sz == 16 {
                                8u8
                            } else {
                                mi.sz
                            },
                            bits,
                        ) || mi.sz == 16 && !self.store_le(addr + 8, 8, hi) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_FP_MOVI => {
                        let bits = mask_sz(read_imm(mf, &mi) as u64, mi.sz);
                        if !self.set_xmm(mi.dst, bits) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_FP_ALU_RR => {
                        let a_reg = if mi.src0 != m::NO_REG {
                            mi.src0
                        } else {
                            mi.src1
                        };
                        let a = self.get_xmm(a_reg);
                        let b = if mi.src1 != m::NO_REG {
                            self.get_xmm(mi.src1)
                        } else {
                            0u64
                        };
                        let res = self.exec_fp_alu(mi.sub, mi.sz, a, b);
                        if self.err.len() != 0 || !self.set_xmm(mi.dst, res) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_FP_ALU_RM => {
                        let addr = self.eff_addr(mf, body_syms, &mi);
                        let mv = self.load_le(addr, mi.sz);
                        if self.err.len() != 0 {
                            self.depth -= 1;
                            return false;
                        }
                        let a = if mi.sub == m::FP_SQRT {
                            mv
                        } else {
                            self.get_xmm(mi.src0)
                        };
                        let res = self.exec_fp_alu(mi.sub, mi.sz, a, mv);
                        if self.err.len() != 0 || !self.set_xmm(mi.dst, res) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_FP_CMP_RR => {
                        let a = self.get_xmm(mi.src0);
                        let b = self.get_xmm(mi.src1);
                        self.exec_fp_cmp(mi.sz, a, b);
                    },
                    m::MI_FP_CMP_RM => {
                        let a = self.get_xmm(mi.src0);
                        let addr = self.eff_addr(mf, body_syms, &mi);
                        let b = self.load_le(addr, mi.sz);
                        if self.err.len() != 0 {
                            self.depth -= 1;
                            return false;
                        }
                        self.exec_fp_cmp(mi.sz, a, b);
                    },
                    m::MI_FP_CVT => {
                        if !self.exec_fp_cvt(&mi) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_SPILL_ST => {
                        let slot = mi.disp as usize;
                        if slot >= mf.slot_off.len() {
                            self.depth -= 1;
                            return self.fail("sim: MI_SPILL_ST slot out of range");
                        }
                        let addr = self.gp[x::RSP as usize].wrapping_add(mf.spill_base + mf.slot_off[slot]);
                        let sz = if mi.sz == 0 {
                            8u8
                        } else {
                            mi.sz
                        };
                        let v = if (mi.fl & m::MIF_FP) != 0 || mi.src0 >= m::FP_BASE {
                            self.get_xmm(mi.src0)
                        } else {
                            self.get_gp(mi.src0)
                        };
                        if self.err.len() != 0 || !self.store_le(addr, sz, v) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_SPILL_LD => {
                        let slot = mi.disp as usize;
                        if slot >= mf.slot_off.len() {
                            self.depth -= 1;
                            return self.fail("sim: MI_SPILL_LD slot out of range");
                        }
                        let addr = self.gp[x::RSP as usize].wrapping_add(mf.spill_base + mf.slot_off[slot]);
                        let sz = if mi.sz == 0 {
                            8u8
                        } else {
                            mi.sz
                        };
                        let v = self.load_le(addr, sz);
                        if self.err.len() != 0 {
                            self.depth -= 1;
                            return false;
                        }
                        if (mi.fl & m::MIF_FP) != 0 || mi.dst >= m::FP_BASE {
                            if !self.set_xmm(mi.dst, v) {
                                self.depth -= 1;
                                return false;
                            }
                        } else if !self.set_gp_full(mi.dst, v) {
                            self.depth -= 1;
                            return false;
                        }
                    },
                    m::MI_JMP => {
                        next_blk = mi.disp as usize;
                        branched = true;
                        break;
                    },
                    m::MI_JCC => {
                        if self.eval_cc(mi.sub) {
                            next_blk = mi.disp as usize;
                            branched = true;
                            break;
                        }
                    },
                    m::MI_JTBL => {
                        let jt = mf.jtbls[mi.imm_idx as usize];
                        let k = self.get_gp(mi.src0);
                        next_blk = if k < jt.tgt_len as u64 {
                            mf.jt_targets[(jt.tgt_lo + k as u32) as usize] as usize
                        } else {
                            jt.def_blk as usize
                        };
                        branched = true;
                        break;
                    },
                    m::MI_CALL | m::MI_TAILCALL => {
                        let call = mf.calls[mi.imm_idx as usize];
                        // Snapshot caller's ABI CSRs (callee prologue saves/restores its `used_csr`).
                        let mut pre_gp: [u64; 16] = [0; 16];
                        let mut pre_xmm: [u64; 16] = [0; 16];
                        for r in 0..16usize {
                            pre_gp[r] = self.gp[r];
                            pre_xmm[r] = self.xmm[r];
                        }
                        let call_rsp = if mi.op == m::MI_TAILCALL {
                            caller_rsp
                        } else {
                            self.gp[x::RSP as usize]
                        };
                        if call.ext_kind != 0 {
                            if !self.exec_ext_call(call.ext_kind) {
                                self.depth -= 1;
                                return false;
                            }
                        } else {
                            let mut target_fn: u32 = NONE;
                            if call.is_indirect {
                                let tgt_addr = self.get_gp(mi.src0);
                                for ps in 0..self.sym_addr.len() {
                                    if self.sym_addr[ps] == tgt_addr {
                                        target_fn = self.sym_to_fn[ps];
                                        break;
                                    }
                                }
                            } else if call.sym as usize < body_syms.len() {
                                let ps = body_syms[call.sym as usize] as usize;
                                if ps < self.sym_to_fn.len() {
                                    target_fn = self.sym_to_fn[ps];
                                }
                            }
                            if target_fn == NONE {
                                self.depth -= 1;
                                return self.fail("sim: call target function not compiled in simulator");
                            }
                            let callee = &fns[target_fn as usize];
                            if !self.exec_mir(
                                &callee.mf,
                                callee.body_syms[0..callee.body_syms.len()],
                                fns,
                                call_rsp,
                                false,
                            ) {
                                self.depth -= 1;
                                return false;
                            }
                            // Restore callee's `used_csr` (simulating callee epilogue pops).
                            let restore = csr_mask & callee.mf.used_csr;
                            for r in 0..16u32 {
                                if (restore >> r as u64 & 1) != 0 {
                                    self.gp[r as usize] = pre_gp[r as usize];
                                }
                                if (restore >> (16 + r) as u64 & 1) != 0 {
                                    self.xmm[r as usize] = pre_xmm[r as usize];
                                }
                            }
                            // Restore `rbp` (epilogue pop rbp).
                            self.gp[x::RBP as usize] = pre_gp[x::RBP as usize];
                        }
                        // Poison caller-saved clobbered registers that are NOT returns and NOT CSRs
                        // to catch any illegal caller live-value survival across calls.
                        let poison = call.clob_mask & ~call.ret_mask & ~csr_mask & ~(1u64 << x::RSP as u64);
                        for r in 0..16u32 {
                            if (poison >> r as u64 & 1) != 0 {
                                self.gp[r as usize] = 0xDEAD_C10B_0000_0000u64 | r as u64;
                            }
                            if (poison >> (16 + r) as u64 & 1) != 0 {
                                self.xmm[r as usize] = 0xDEAD_C10F_0000_0000u64 | r as u64;
                            }
                        }
                        if mi.op == m::MI_TAILCALL {
                            returned = true;
                            branched = true;
                            break;
                        }
                    },
                    m::MI_RET => {
                        returned = true;
                        branched = true;
                        break;
                    },
                    m::MI_FENCE => {},
                    m::MI_ATOMIC => {
                        let addr = self.eff_addr(mf, body_syms, &mi);
                        let old = mask_sz(self.load_le(addr, mi.sz), mi.sz);
                        if self.err.len() != 0 {
                            self.depth -= 1;
                            return false;
                        }
                        if mi.sub == m::AT_XCHG {
                            let nv = mask_sz(self.get_gp(mi.dst), mi.sz);
                            if !self.store_le(addr, mi.sz, nv) || !self.set_gp_sz(mi.dst, old, mi.sz) {
                                self.depth -= 1;
                                return false;
                            }
                        } else if mi.sub == m::AT_XADD {
                            let addend = mask_sz(self.get_gp(mi.dst), mi.sz);
                            let (res, _) = self.exec_alu(x::ADD as u8, mi.sz, old, addend);
                            if !self.store_le(addr, mi.sz, res) || !self.set_gp_sz(mi.dst, old, mi.sz) {
                                self.depth -= 1;
                                return false;
                            }
                        } else if mi.sub == m::AT_CAS {
                            let exp = mask_sz(self.gp[x::RAX as usize], mi.sz);
                            let des = mask_sz(self.get_gp(mi.src0), mi.sz);
                            let _ = self.exec_alu(x::CMP as u8, mi.sz, exp, old);
                            if exp == old {
                                if !self.store_le(addr, mi.sz, des) {
                                    self.depth -= 1;
                                    return false;
                                }
                            } else {
                                if !self.set_gp_sz(x::RAX, old, mi.sz) {
                                    self.depth -= 1;
                                    return false;
                                }
                            }
                        } else {
                            let arg = mask_sz(self.get_gp(mi.src0), mi.sz);
                            let aop: u8 = switch mi.sub {
                                m::AT_LOCK_ADD => x::ADD as u8,
                                m::AT_LOCK_SUB => x::SUB as u8,
                                m::AT_LOCK_AND => x::AND as u8,
                                m::AT_LOCK_OR => x::OR as u8,
                                _ => x::XOR as u8,
                            };
                            let (res, _) = self.exec_alu(aop, mi.sz, old, arg);
                            if !self.store_le(addr, mi.sz, res) {
                                self.depth -= 1;
                                return false;
                            }
                        }
                    },
                    m::MI_TRAP => {
                        self.depth -= 1;
                        return self.fail("sim: executed MI_TRAP (ud2)");
                    },
                    _ => {
                        self.depth -= 1;
                        return self.fail(format("sim: unhandled MInst op {}", mi.op).as_str());
                    },
                }
            }
            if !returned {
                if branched {
                    cur_blk = next_blk;
                } else if blk.succ1 != m::NONE_BLK {
                    cur_blk = blk.succ1 as usize;
                } else if blk.succ0 != m::NONE_BLK {
                    cur_blk = blk.succ0 as usize;
                } else if cur_blk + 1 < mf.blocks.len() {
                    cur_blk += 1;
                } else {
                    self.depth -= 1;
                    return self.fail("sim: fell off end of MirFn without MI_RET");
                }
            }
        }

        // Verify ABI CSR preservation: every CSR NOT in `mf.used_csr` must be untouched.
        let check_csr = csr_mask & ~mf.used_csr;
        for r in 0..16u32 {
            if (check_csr >> r as u64 & 1) != 0 && self.gp[r as usize] != entry_gp[r as usize] {
                self.depth -= 1;
                return self.fail(
                    format(
                        "sim: ABI CSR gp r{} clobbered without being in used_csr (was 0x{:x}, now 0x{:x})",
                        r,
                        entry_gp[r as usize],
                        self.gp[r as usize],
                    ).as_str(),
                );
            }
            if (check_csr >> (16 + r) as u64 & 1) != 0 && self.xmm[r as usize] != entry_xmm[r as usize] {
                self.depth -= 1;
                return self.fail(
                    format(
                        "sim: ABI CSR xmm{} clobbered without being in used_csr (was 0x{:x}, now 0x{:x})",
                        r,
                        entry_xmm[r as usize],
                        self.xmm[r as usize],
                    ).as_str(),
                );
            }
        }

        self.gp[x::RSP as usize] = saved_rsp;
        self.fb_addr = saved_fb;
        self.depth -= 1;
        return true;
    }

    // Invoke compiled entry function `entry_idx` with scalar LIR `args`, using its `CallLayout` to place
    // register & incoming stack args and extract the return value.
    fn run_entry(self: &mut Self, fns: &Vector<CompiledFn>, entry_idx: usize, args: []u64) Option<u64> {
        let cf = &fns[entry_idx];
        for r in 0..16 {
            self.gp[r] = 0xBAAD_F00D_0000_0000u64 | r as u64;
            self.xmm[r] = 0xBAAD_F00E_0000_0000u64 | r as u64;
        }
        let caller_rsp = SIM_STACK_TOP;
        self.gp[x::RSP as usize] = caller_rsp;
        self.fb_addr = caller_rsp - 16;

        assert_eq(args.len(), cf.lay.locs.len());
        for k in 0..args.len() {
            let loc = cf.lay.locs[k];
            if loc.kind == ab::L_REG {
                let pa = cf.lay.parts[loc.p0 as usize];
                if pa.v {
                    self.xmm[pa.reg as usize] = args[k];
                } else {
                    self.gp[pa.reg as usize] = args[k];
                }
            } else if loc.kind == ab::L_STACK {
                let addr = caller_rsp + loc.off as u64;
                let ok = self.store_le(addr, 8, args[k]);
                assert(ok, self.err.as_str());
            } else {
                let _ = self.fail("sim: unsupported entry argument location kind");
                return None;
            }
        }

        if !self.exec_mir(&cf.mf, cf.body_syms[0..cf.body_syms.len()], fns, caller_rsp, true) {
            return None;
        }

        if cf.lay.ret.kind == ab::L_NONE {
            return Some(0u64);
        }
        if cf.lay.ret.kind == ab::L_REG {
            let pa = cf.lay.parts[cf.lay.ret.p0 as usize];
            let raw = if pa.v {
                self.xmm[pa.reg as usize]
            } else {
                self.gp[pa.reg as usize]
            };
            let ret_sz = type_bytes(cf.ret_ty, 8) as u8;
            return Some(mask_sz(raw, ret_sz));
        }
        let _ = self.fail("sim: unsupported entry return location kind");
        return None;
    }
}

// ---- Pipeline & Differential Oracle Helpers ----

fn parse_and_verify(text: str) Package {
    let mut err = String::new();
    let q = lparse::parse(text, &mut err);
    assert(q.is_some(), err.as_str());
    let p = q.unwrap();
    let mut v = lver::Verifier::new();
    for i in 0..p.syms.len() {
        let s = p.syms[i];
        if s.def != NONE && s.kind == SK_FUNC {
            let nm = p.spell(s.name);
            let b = &p.bodies[s.def as usize];
            assert(v.check(&p, nm, b) && v.check_calls(&p, nm, b), v.err.as_str());
        }
    }
    return p;
}

fn verify_x64asm_decode(bytes: []u8, label: str) {
    assert(bytes.len() > 0, format("{}: emitted code is empty", label).as_str());
    let mut at: usize = 0;
    let mut line = String::new();
    while at < bytes.len() {
        line.clear();
        let len = xa::disassemble(bytes, at, &mut line) as usize;
        assert(
            len > 0,
            format("{}: x64asm failed to decode byte at offset {} (0x{:02x})", label, at, bytes[at]).as_str(),
        );
        assert(at + len <= bytes.len(), format("{}: decoded instruction overran code buffer", label).as_str());
        at += len;
    }
    assert_eq(at, bytes.len());
}

fn classify_sig(win: bool, sc: bool, sc_wide: bool, b: &Body, sig: u32, ptr: u32, vregs: u32, out: &mut ab::CallLayout) {
    if win {
        w64::classify(b, sig, ptr, sc, sc_wide, out);
    } else {
        cc::classify(b, sig, ptr, vregs, sc_wide, out);
    }
}

fn compile_fn_mir(p: &Package, sym: u32, win: bool) CompiledFn {
    let nm = p.spell(p.syms[sym as usize].name);
    let mut obj = ob::Obj::new();
    let mut cr = place::Core::new(p, &mut obj, 48);
    let b = &p.bodies[p.syms[sym as usize].def as usize];
    cr.bp = b;

    let sc_self = place::sc_conv(p, sym);
    let sc_wide_self = !b.naked && b.sig != NONE && place::sc_wide_ret(p, sym, b.pool[b.sig as usize + 1]);
    let pm = !b.naked && b.sig != NONE && place::preserve_most(p, sym, b.pool[b.sig as usize + 1]);
    classify_sig(win, sc_self, sc_wide_self, b, b.sig, cr.ptr, cr.vregs, &mut cr.self_lay);

    cr.lv.fold_max = 8;
    cr.lv.three = true;
    cr.lv.two = true;
    cr.lv.ret_regs = 32;
    cr.lv.mem_params = 0;
    if !cr.self_lay.unknown {
        for k in 0..cr.self_lay.locs.len().min(64) {
            let kd = cr.self_lay.locs[k].kind;
            if kd == ab::L_STACK || kd == ab::L_REF_REG || kd == ab::L_REF_STACK {
                cr.lv.mem_params |= 1u64 << k as u64;
            }
        }
    }
    intrin::of_symbols(p, b, "x86_64", &mut cr.itpl);
    fill(&mut cr.lay_at, 4 * b.pool.len(), NONE);
    cr.nlay = 0;
    cr.prot = lver::protected(p.protect, b);
    cr.opf = lv::op_flags(b);
    cr.lv.after.truncate(0);
    cr.lv.run(b);

    // Outgoing stack argument area + LIR slot layout matching `x64gen::frame_layout`.
    let mut out_size: u32 = 0;
    let mut has_call = false;
    let mut tmp_lay = ab::CallLayout::new();
    for q in 0..cr.lv.order.len() {
        let bk = b.blocks[cr.lv.order[q] as usize];
        for k in bk.start..bk.start + bk.len {
            let t = b.insts[k as usize];
            if t.op == O_CALL || t.op == O_CALLIND {
                has_call = true;
                let mut c_sc = false;
                let mut c_wide = false;
                if t.op == O_CALL {
                    let cs = b.syms[t.a as usize];
                    c_sc = place::sc_conv(p, cs);
                    c_wide = place::sc_wide_ret(p, cs, b.pool[t.b as usize + 1]);
                }
                classify_sig(win, c_sc, c_wide, b, t.b, cr.ptr, cr.vregs, &mut tmp_lay);
                if tmp_lay.stack_bytes > out_size {
                    out_size = tmp_lay.stack_bytes;
                }
            } else if t.op == O_MEMCPY || t.op == O_MEMSET || t.op == O_PANIC {
                has_call = true;
            }
        }
    }
    if win && has_call && out_size < 32 {
        out_size = 32;
    }
    cr.max_align = 16;
    cr.sret_off = -1;
    fill(&mut cr.rload, b.insts.len(), 0u32);
    let at0 = place::slot_layout(&mut cr, out_size, []);
    cr.spill_base = at0 + 15 & ~15u32;
    cr.spill_top = 0;

    let omit = !pm && p.omit_fp && cr.max_align <= 16 && (cr.opf & lv::OP_ASM) == 0;
    let cfg = m::MirCfg {
        sym: sym,
        win: win,
        sc_self: sc_self,
        sc_wide_self: sc_wide_self,
        pm: pm,
        omit_fp: omit,
        avx: p.cpu.vector >= 32,
        cpu: p.cpu,
        fb: ast::pick(omit, x::IN, x::RBP),
        max_align: cr.max_align,
        out_size: out_size,
        tail_ok: false,
        opt_tail: true,
        verify: true,
    };

    // Full x64mir pipeline: isel -> pre_ra_opt -> build_ra_func -> greedy_ra -> verify -> apply_ra -> post_ra_opt -> emit.
    let mut mf = m::MirFn::new();
    let mut ra_fn = gra::RaFunc::new();
    let mut ra_res = gra::RaResult::new();
    assert(isel::lower(&mut cr, &cfg, &mut mf), format("{}: x64mir_isel::lower failed (win={})", nm, win).as_str());
    isel::pre_ra_opt(&mut mf, &cfg);
    isel::build_ra_func(&mf, &mut ra_fn);
    let ra_cfg = m::build_ra_config(&mf, &cfg);
    assert(
        gra::solve(&mut ra_fn, &ra_cfg, &mut ra_res),
        format("{}: greedy_ra::solve failed (win={})", nm, win).as_str(),
    );
    assert(gra::verify(&ra_fn, &ra_res, &ra_cfg), format("{}: greedy_ra::verify failed (win={})", nm, win).as_str());
    assert(
        emit::apply_ra(&mut mf, &ra_res, &cfg),
        format("{}: x64mir_emit::apply_ra failed (win={})", nm, win).as_str(),
    );
    emit::post_ra_opt(&mut mf, &cfg);

    let mut code = x::Code::new();
    let mut calls = Vector::<ob::OCall>::new();
    let mut jt = Vector::<(u32, u32, u32, u32)>::new();
    let mut cjt = Vector::<(u32, u32, u32, u32, u32, u32)>::new();
    let mut mem_stubs: [u32; 5] = [0; 5];
    let mut noret_rels = Vector::<u32>::new();
    let mut out = m::MirOut {
        called: false,
        has_ind_call: false,
        uses_ymm: false,
        warm_fall: false,
        stop: NONE,
        used_csr: 0,
        warm_csr: 0,
        spill_top: 0,
        frame_bytes: 0,
    };
    assert(
        emit::emit(
            &mf,
            &mut cr,
            &mut code,
            &mut calls,
            &mut jt,
            &mut cjt,
            &mut mem_stubs,
            &mut noret_rels,
            &cfg,
            &mut out,
        ),
        format("{}: x64mir_emit::emit failed (win={})", nm, win).as_str(),
    );

    // Decode every single emitted byte via `x64asm`.
    verify_x64asm_decode(code.b[0..code.b.len()], nm);

    let mut lay_copy = ab::CallLayout::new();
    lay_copy.copy_from(&cr.self_lay);
    let mut bsyms = Vector::<u32>::new();
    bsyms.extend_copy(&b.syms);
    let rt = if b.sig != NONE {
        let raw = b.pool[b.sig as usize + 2];
        if (raw & AGG) != 0 {
            T_NONE
        } else {
            raw as u8
        }
    } else {
        T_NONE
    };
    return CompiledFn { sym: sym, ret_ty: rt, mf: mf, ra_res: ra_res, code: code, lay: lay_copy, body_syms: bsyms };
}

fn verify_elf_coff_objects(p: &Package) {
    let mut funcs = Vector::<u32>::new();
    let mut datas = Vector::<u32>::new();
    for s in 0..p.syms.len() {
        let sy = p.syms[s];
        if sy.def != NONE {
            if sy.kind == SK_FUNC {
                funcs.push(s as u32);
            } else if sy.kind == SK_DATA {
                datas.push(s as u32);
            }
        }
    }
    let os_linux = tgt::axis_index("linux", false);
    let os_win = tgt::axis_index("windows", false);
    let isa_x64 = tgt::axis_index("x86_64", true);
    let mut out = Vector::<u8>::new();
    let mut err = String::new();

    // Linux ELF x86-64
    out.truncate(0);
    err.clear();
    assert(
        nat::object(p, os_linux, isa_x64, funcs[0..funcs.len()], datas[0..datas.len()], "", &mut out, &mut err),
        format("ELF object build failed: {}", err).as_str(),
    );
    assert(
        out.len() >= 64 && out[0] == 0x7F && out[1] == b'E' && out[2] == b'L' && out[3] == b'F',
        "invalid ELF header",
    );

    // Windows COFF x86-64
    out.truncate(0);
    err.clear();
    assert(
        nat::object(p, os_win, isa_x64, funcs[0..funcs.len()], datas[0..datas.len()], "", &mut out, &mut err),
        format("COFF object build failed: {}", err).as_str(),
    );
    assert(out.len() >= 20 && out[0] == 0x64 && out[1] == 0x86, "invalid COFF x86-64 header");
}

fn check_mir_vs_eval(src: str, fn_name: str, args: []u64, win: bool) MirCheckStats {
    let p = parse_and_verify(src);
    let sym = p.find_symbol(fn_name);
    assert(sym != NONE, format("missing symbol {}", fn_name).as_str());

    // 1. Ground-truth evaluation via `lir::eval`.
    let mut ev = lev::Eval::new(&p);
    let er = ev.run(sym, args);
    assert(er.kind == lev::EV_OK, format("lir::eval failed for {}: {}", fn_name, er.msg).as_str());

    // 2. Compile every defined function in the package through the x64mir pipeline + x64asm decode.
    let mut fns = Vector::<CompiledFn>::new();
    let mut entry_idx: usize = 0;
    for s in 0..p.syms.len() {
        let sy = p.syms[s];
        if sy.kind == SK_FUNC && sy.def != NONE {
            if s as u32 == sym {
                entry_idx = fns.len();
            }
            fns.push(compile_fn_mir(&p, s as u32, win));
        }
    }

    // 3. Execute physical `MirFn` in `Sim` and assert bit-for-bit equality with `lir::eval`.
    let mut sim = Sim::new(win);
    sim.init_package(&p, &fns);
    let sr = sim.run_entry(&fns, entry_idx, args);
    assert(sr.is_some(), format("Sim failed for {} (win={}): {}", fn_name, win, sim.err).as_str());
    let got = sr.unwrap();
    assert_eq(got, er.value);

    let cf = &fns[entry_idx];
    return MirCheckStats {
        spills: cf.ra_res.spills,
        coalesced: cf.ra_res.coalesced,
        remats: cf.ra_res.remats,
        folded: cf.ra_res.folded,
    };
}

fn check_mir_both_abis(src: str, fn_name: str, args: []u64) (MirCheckStats, MirCheckStats) {
    let s_sysv = check_mir_vs_eval(src, fn_name, args, false);
    let s_win = check_mir_vs_eval(src, fn_name, args, true);
    let p = parse_and_verify(src);
    verify_elf_coff_objects(&p);
    return (s_sysv, s_win);
}

// ============================================================================
// Part 1: Direct Simulator Self-Tests (verify Sim semantics & negative checks)
// ============================================================================

// ============================================================================
// Part 2: Comprehensive Full-Pipeline Verification Tests (SysV + Win64)
// ============================================================================

@test
fn mir_basic_int_alu_and_bitwise() {
    let src = M"(lir ptr 8
sym @alu_mix fn global
fn @alu_mix
  sig (i64, i64, i32) -> i64
b0(v0: i64, v1: i64, v2: i32):
  v3 = add.i64 v0, v1
  v4 = sub.i64 v0, v1
  v5 = and.i64 v3, v4
  v6 = or.i64 v3, v1
  v7 = xor.i64 v5, v6
  v8 = neg.i64 v4
  v9 = not.i64 v7
  v10 = add.i64 v8, v9
  v11 = neg.i32 v2
  v12 = not.i32 v11
  v13 = iconst.i32 74565
  v14 = xor.i32 v12, v13
  v15 = zext.i64 v14
  v16 = add.i64 v10, v15
  ret v16
)";
    let _ = check_mir_both_abis(src, "alu_mix", [123456789u64, 987654321u64, 0x7FFF_FFFFu64]);
    let _ = check_mir_vs_eval(src, "alu_mix", [0u64, 0xFFFF_FFFF_FFFF_FFFFu64, 0x8000_0000u64], false);
    let _ = check_mir_vs_eval(src, "alu_mix", [0u64, 0xFFFF_FFFF_FFFF_FFFFu64, 0x8000_0000u64], true);
}

@test
fn mir_shifts_const_and_variable_cl() {
    let src = M"(lir ptr 8
sym @shift_test fn global
fn @shift_test
  sig (i64, i64, i32, i32) -> i64
b0(v0: i64, v1: i64, v2: i32, v3: i32):
  v4 = iconst.i64 5
  v5 = shl.i64 v0, v4
  v6 = lshr.i64 v0, v1
  v7 = ashr.i64 v0, v1
  v8 = shl.i64 v5, v1
  v9 = xor.i64 v6, v7
  v10 = add.i64 v8, v9
  v11 = iconst.i32 3
  v12 = shl.i32 v2, v11
  v13 = ashr.i32 v2, v3
  v14 = lshr.i32 v12, v3
  v15 = xor.i32 v13, v14
  v16 = sext.i64 v15
  v17 = add.i64 v10, v16
  ret v17
)";
    let _ = check_mir_both_abis(src, "shift_test", [0x8123_4567_89AB_CDEFu64, 7u64, 0xFEDC_BA98u64, 5u64]);
    let _ = check_mir_vs_eval(src, "shift_test", [0xF000_0000_0000_0001u64, 0u64, 0x8000_0001u64, 31u64], false);
    let _ = check_mir_vs_eval(src, "shift_test", [0xF000_0000_0000_0001u64, 0u64, 0x8000_0001u64, 31u64], true);
}

@test
fn mir_imul_sdiv_udiv_srem_urem() {
    let src = M"(lir ptr 8
sym @mul_div_test fn global
fn @mul_div_test
  sig (i64, i64, i32, i32) -> i64
b0(v0: i64, v1: i64, v2: i32, v3: i32):
  v4 = mul.i64 v0, v1
  v5 = iconst.i64 13
  v6 = mul.i64 v4, v5
  v7 = sdiv.i64 v0, v1
  v8 = srem.i64 v0, v1
  v9 = udiv.i64 v0, v1
  v10 = urem.i64 v0, v1
  v11 = add.i64 v6, v7
  v12 = add.i64 v11, v8
  v13 = xor.i64 v9, v10
  v14 = add.i64 v12, v13
  v15 = sdiv.i32 v2, v3
  v16 = srem.i32 v2, v3
  v17 = udiv.i32 v2, v3
  v18 = urem.i32 v2, v3
  v19 = add.i32 v15, v16
  v20 = xor.i32 v17, v18
  v21 = add.i32 v19, v20
  v22 = sext.i64 v21
  v23 = add.i64 v14, v22
  ret v23
)";
    let _ = check_mir_both_abis(src, "mul_div_test", [(-1000003i64) as u64, 97u64, ((-50000i32) as u32) as u64, 13u64]);
    let _ = check_mir_vs_eval(
        src,
        "mul_div_test",
        [999999999u64, (-37i64) as u64, 123456u64, ((-7i32) as u32) as u64],
        false,
    );
    let _ = check_mir_vs_eval(
        src,
        "mul_div_test",
        [999999999u64, (-37i64) as u64, 123456u64, ((-7i32) as u32) as u64],
        true,
    );
}

@test
fn mir_sext_zext_trunc_and_narrow_loads() {
    let src = M"(lir ptr 8
sym @ext_narrow fn global
fn @ext_narrow
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = slotaddr s0
  store v0, v1 align 3
  v2 = load.i8 v1 align 0
  v3 = sext.i64 v2
  v4 = zext.i64 v2
  v5 = load.i16 v1 +2 align 1
  v6 = sext.i64 v5
  v7 = zext.i64 v5
  v8 = load.i32 v1 +4 align 2
  v9 = sext.i64 v8
  v10 = zext.i64 v8
  v11 = trunc.i16 v0
  v12 = trunc.i8 v11
  v13 = sext.i32 v12
  v14 = zext.i64 v13
  v15 = add.i64 v3, v4
  v16 = add.i64 v6, v7
  v17 = add.i64 v9, v10
  v18 = add.i64 v15, v16
  v19 = add.i64 v18, v17
  v20 = xor.i64 v19, v14
  ret v20
)";
    let _ = check_mir_both_abis(src, "ext_narrow", [0x8192_A3B4_C5D6_E7F8u64]);
    let _ = check_mir_vs_eval(src, "ext_narrow", [0x0102_8003_7FFF_007Fu64], false);
    let _ = check_mir_vs_eval(src, "ext_narrow", [0x0102_8003_7FFF_007Fu64], true);
}

@test
fn mir_bitops_clz_ctz_popcnt_bswap() {
    let src = M"(lir ptr 8
sym @bitops_fn fn global
fn @bitops_fn
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = clz.i64 v0
  v3 = ctz.i64 v0
  v4 = popcnt.i64 v0
  v5 = bswap.i64 v0
  v6 = clz.i32 v1
  v7 = ctz.i32 v1
  v8 = popcnt.i32 v1
  v9 = bswap.i32 v1
  v10 = zext.i64 v6
  v11 = zext.i64 v7
  v12 = zext.i64 v8
  v13 = zext.i64 v9
  v14 = add.i64 v2, v3
  v15 = add.i64 v14, v4
  v16 = xor.i64 v15, v5
  v17 = add.i64 v10, v11
  v18 = add.i64 v17, v12
  v19 = xor.i64 v18, v13
  v20 = add.i64 v16, v19
  ret v20
)";
    let _ = check_mir_both_abis(src, "bitops_fn", [0x0012_3456_789A_BC00u64, 0x00F0_0A00u64]);
    let _ = check_mir_vs_eval(src, "bitops_fn", [0u64, 0u64], false);
    let _ = check_mir_vs_eval(src, "bitops_fn", [0u64, 0u64], true);
    let _ = check_mir_vs_eval(src, "bitops_fn", [0x8000_0000_0000_0001u64, 0x8000_0001u64], false);
    let _ = check_mir_vs_eval(src, "bitops_fn", [0x8000_0000_0000_0001u64, 0x8000_0001u64], true);
}

@test
fn mir_high_gp_pressure_20_live_across_loop() {
    // 20 values simultaneously live across a loop: exercises 14-15 GP allocation, eviction,
    // spill-slot coloring, and verifies minimal spill count (far fewer than 12-reg allocation).
    let src = M"(lir ptr 8
sym @high_pressure fn global
fn @high_pressure
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 1
  v3 = iconst.i64 3
  v4 = iconst.i64 5
  v5 = iconst.i64 7
  v6 = iconst.i64 11
  v7 = iconst.i64 13
  v8 = iconst.i64 17
  v9 = iconst.i64 19
  v10 = add.i64 v0, v2
  v11 = add.i64 v0, v3
  v12 = add.i64 v0, v4
  v13 = add.i64 v0, v5
  v14 = add.i64 v0, v6
  v15 = add.i64 v0, v7
  v16 = add.i64 v0, v8
  v17 = add.i64 v0, v9
  v18 = xor.i64 v10, v11
  v19 = xor.i64 v12, v13
  v20 = xor.i64 v14, v15
  v21 = xor.i64 v16, v17
  v22 = add.i64 v18, v12
  v23 = add.i64 v19, v14
  v24 = add.i64 v20, v16
  v25 = add.i64 v21, v10
  v26 = sub.i64 v22, v13
  v27 = sub.i64 v23, v15
  v28 = sub.i64 v24, v17
  v29 = sub.i64 v25, v11
  v30 = iconst.i64 0
  jmp b1(v30, v0)
b1(v31: i64, v32: i64):
  v33 = icmp.ult v31, v1
  br v33, b2, b3
b2:
  v34 = add.i64 v32, v10
  v35 = xor.i64 v34, v11
  v36 = add.i64 v35, v12
  v37 = xor.i64 v36, v13
  v38 = add.i64 v37, v14
  v39 = xor.i64 v38, v15
  v40 = add.i64 v39, v16
  v41 = xor.i64 v40, v17
  v42 = add.i64 v41, v18
  v43 = xor.i64 v42, v19
  v44 = add.i64 v43, v20
  v45 = xor.i64 v44, v21
  v46 = add.i64 v45, v22
  v47 = xor.i64 v46, v23
  v48 = add.i64 v47, v24
  v49 = xor.i64 v48, v25
  v50 = add.i64 v49, v26
  v51 = xor.i64 v50, v27
  v52 = add.i64 v51, v28
  v53 = xor.i64 v52, v29
  v54 = iconst.i64 1
  v55 = add.i64 v31, v54
  jmp b1(v55, v53)
b3:
  ret v32
)";
    let (s_sysv, s_win) = check_mir_both_abis(src, "high_pressure", [42u64, 15u64]);
    // With 14-15 allocatable GP regs + 22 simultaneous live values (20 loop invariants + i + acc + n),
    // greedy RA should spill at most 11 values (far fewer than a 12-reg naive allocator).
    assert(s_sysv.spills <= 11, format("SysV high_pressure spills too high: {}", s_sysv.spills).as_str());
    assert(s_win.spills <= 11, format("Win64 high_pressure spills too high: {}", s_win.spills).as_str());
}

@test
fn mir_fixed_reg_clobbers_inside_high_pressure_loop() {
    // Fixed-reg clobbers (`sdiv`/`srem` -> rax/rdx, variable `shl`/`ashr` -> rcx) inside a loop
    // with 12 live values carried across every iteration.
    let src = M"(lir ptr 8
sym @clobber_loop fn global
fn @clobber_loop
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 3
  v4 = iconst.i64 5
  v5 = iconst.i64 7
  v6 = add.i64 v0, v3
  v7 = add.i64 v0, v4
  v8 = add.i64 v0, v5
  v9 = xor.i64 v6, v1
  v10 = xor.i64 v7, v1
  v11 = xor.i64 v8, v1
  v12 = add.i64 v9, v10
  v13 = sub.i64 v10, v11
  v14 = add.i64 v11, v6
  v15 = iconst.i64 0
  jmp b1(v15, v0, v1)
b1(v16: i64, v17: i64, v18: i64):
  v19 = icmp.ult v16, v2
  br v19, b2, b3
b2:
  v20 = iconst.i64 15
  v21 = and.i64 v16, v20
  v22 = iconst.i64 1
  v23 = add.i64 v21, v22
  v24 = sdiv.i64 v17, v23
  v25 = srem.i64 v18, v23
  v26 = iconst.i64 7
  v27 = and.i64 v16, v26
  v28 = shl.i64 v24, v27
  v29 = ashr.i64 v18, v27
  v30 = add.i64 v28, v29
  v31 = xor.i64 v30, v25
  v32 = add.i64 v31, v6
  v33 = xor.i64 v32, v7
  v34 = add.i64 v33, v8
  v35 = xor.i64 v34, v9
  v36 = add.i64 v35, v10
  v37 = xor.i64 v36, v11
  v38 = add.i64 v37, v12
  v39 = xor.i64 v38, v13
  v40 = add.i64 v39, v14
  v41 = add.i64 v16, v22
  v42 = add.i64 v18, v24
  jmp b1(v41, v40, v42)
b3:
  v43 = add.i64 v17, v18
  ret v43
)";
    let _ = check_mir_both_abis(src, "clobber_loop", [987654u64, 123456u64, 25u64]);
}

@test
fn mir_two_address_coalescing_and_rematerialization() {
    // Long two-address accumulation loop (should coalesce copies) plus rematerializable constants
    // and `slotaddr` addresses kept alive under GP pressure.
    let src = M"(lir ptr 8
sym @coalesce_remat fn global
fn @coalesce_remat
  sig (i64, i64) -> i64
  slot s0 size 8 align 3
  slot s1 size 8 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  store v0, v2 align 3
  store v1, v3 align 3
  v4 = iconst.i64 286331153
  v5 = iconst.i64 572662306
  v6 = iconst.i64 858993459
  v7 = iconst.i64 1145324612
  v8 = iconst.i64 1431655765
  v9 = iconst.i64 1717986918
  v10 = iconst.i64 2004318071
  v11 = add.i64 v0, v1
  v12 = sub.i64 v0, v1
  v13 = xor.i64 v11, v12
  v14 = add.i64 v13, v11
  v15 = add.i64 v14, v12
  v16 = xor.i64 v15, v0
  v17 = add.i64 v16, v1
  v18 = xor.i64 v17, v11
  v19 = add.i64 v18, v12
  v20 = iconst.i64 0
  jmp b1(v20, v0, v1)
b1(v21: i64, v22: i64, v23: i64):
  v24 = icmp.ult v21, v1
  br v24, b2, b3
b2:
  v25 = add.i64 v22, v23
  v26 = xor.i64 v25, v11
  v27 = add.i64 v26, v12
  v28 = xor.i64 v27, v13
  v29 = add.i64 v28, v14
  v30 = xor.i64 v29, v15
  v31 = add.i64 v30, v16
  v32 = xor.i64 v31, v17
  v33 = add.i64 v32, v18
  v34 = xor.i64 v33, v19
  v35 = add.i64 v34, v4
  v36 = xor.i64 v35, v5
  v37 = add.i64 v36, v6
  v38 = xor.i64 v37, v7
  v39 = add.i64 v38, v8
  v40 = xor.i64 v39, v9
  v41 = add.i64 v40, v10
  v42 = load.i64 v2 align 3
  v43 = load.i64 v3 align 3
  v44 = add.i64 v41, v42
  v45 = add.i64 v23, v43
  v46 = iconst.i64 1
  v47 = add.i64 v21, v46
  jmp b1(v47, v44, v45)
b3:
  v48 = add.i64 v22, v23
  ret v48
)";
    let (s_sysv, s_win) = check_mir_both_abis(src, "coalesce_remat", [17u64, 12u64]);
    assert(s_sysv.coalesced > 0, "expected copy coalescing on SysV");
    assert(s_win.coalesced > 0, "expected copy coalescing on Win64");
    assert(
        s_sysv.remats > 0 || s_sysv.spills <= 4,
        "expected rematerialization to avoid spilling constants/slotaddrs on SysV",
    );
    assert(
        s_win.remats > 0 || s_win.spills <= 4,
        "expected rematerialization to avoid spilling constants/slotaddrs on Win64",
    );
}

@test
fn mir_spill_to_memory_folding_under_extreme_pressure() {
    // 26 non-rematerializable live values all consumed as RHS of two-address ALU/IMUL ops,
    // forcing spills and verifying spill-to-memory folding (`ra_res.folded > 0`) + exact semantics.
    let src = M"(lir ptr 8
sym @extreme_fold fn global
fn @extreme_fold
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  v3 = sub.i64 v0, v1
  v4 = xor.i64 v2, v3
  v5 = add.i64 v4, v0
  v6 = sub.i64 v5, v1
  v7 = mul.i64 v2, v3
  v8 = add.i64 v7, v4
  v9 = xor.i64 v8, v5
  v10 = add.i64 v9, v6
  v11 = sub.i64 v10, v7
  v12 = xor.i64 v11, v8
  v13 = add.i64 v12, v9
  v14 = sub.i64 v13, v10
  v15 = xor.i64 v14, v11
  v16 = add.i64 v15, v12
  v17 = sub.i64 v16, v13
  v18 = xor.i64 v17, v14
  v19 = add.i64 v18, v15
  v20 = sub.i64 v19, v16
  v21 = xor.i64 v20, v17
  v22 = add.i64 v21, v18
  v23 = sub.i64 v22, v19
  v24 = xor.i64 v23, v20
  v25 = add.i64 v24, v21
  v26 = sub.i64 v25, v22
  v27 = xor.i64 v26, v23
  v28 = add.i64 v27, v2
  v29 = add.i64 v28, v3
  v30 = add.i64 v29, v4
  v31 = add.i64 v30, v5
  v32 = add.i64 v31, v6
  v33 = add.i64 v32, v7
  v34 = add.i64 v33, v8
  v35 = add.i64 v34, v9
  v36 = add.i64 v35, v10
  v37 = add.i64 v36, v11
  v38 = add.i64 v37, v12
  v39 = add.i64 v38, v13
  v40 = add.i64 v39, v14
  v41 = add.i64 v40, v15
  v42 = add.i64 v41, v16
  v43 = add.i64 v42, v17
  v44 = add.i64 v43, v18
  v45 = add.i64 v44, v19
  v46 = add.i64 v45, v20
  v47 = add.i64 v46, v21
  v48 = add.i64 v47, v22
  v49 = add.i64 v48, v23
  v50 = add.i64 v49, v24
  v51 = add.i64 v50, v25
  v52 = add.i64 v51, v26
  v53 = mul.i64 v52, v2
  v54 = add.i64 v53, v3
  ret v54
)";
    let (s_sysv, s_win) = check_mir_both_abis(src, "extreme_fold", [314159u64, 271828u64]);
    assert(s_sysv.folded > 0, "expected spill-to-memory folding under extreme GP pressure on SysV");
    assert(s_win.folded > 0, "expected spill-to-memory folding under extreme GP pressure on Win64");
}

@test
fn mir_multi_arg_calls_6_to_10_args_and_win64_shadow() {
    // 10-arg callee exercises SysV 6 reg + 4 stack args AND Win64 4 reg + 32B shadow + 6 stack args.
    let src = M"(lir ptr 8
sym @sum10 fn local
sym @driver fn global
fn @sum10
  sig (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: i64):
  v10 = iconst.i64 2
  v11 = iconst.i64 3
  v12 = mul.i64 v1, v10
  v13 = add.i64 v0, v12
  v14 = mul.i64 v2, v11
  v15 = add.i64 v13, v14
  v16 = add.i64 v15, v3
  v17 = xor.i64 v16, v4
  v18 = add.i64 v17, v5
  v19 = mul.i64 v6, v10
  v20 = add.i64 v18, v19
  v21 = sub.i64 v20, v7
  v22 = mul.i64 v8, v11
  v23 = add.i64 v21, v22
  v24 = add.i64 v23, v9
  ret v24
fn @driver
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  v3 = sub.i64 v0, v1
  v4 = xor.i64 v0, v1
  v5 = add.i64 v2, v3
  v6 = add.i64 v3, v4
  v7 = add.i64 v4, v5
  v8 = add.i64 v5, v6
  v9 = add.i64 v6, v7
  v10 = call.i64 @sum10(v0, v1, v2, v3, v4, v5, v6, v7, v8, v9) : (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64
  v11 = add.i64 v10, v8
  v12 = add.i64 v11, v9
  ret v12
)";
    let _ = check_mir_both_abis(src, "driver", [100u64, 37u64]);
}

@test
fn mir_nested_calls_and_csr_preservation() {
    // 3-level call chain (`outer -> mid -> leaf`) where every level keeps many values live across calls.
    let src = M"(lir ptr 8
sym @leaf fn local
sym @mid fn local
sym @outer fn global
fn @leaf
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = mul.i64 v0, v1
  v4 = add.i64 v3, v2
  v5 = xor.i64 v4, v0
  ret v5
fn @mid
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  v3 = sub.i64 v0, v1
  v4 = xor.i64 v0, v1
  v5 = mul.i64 v2, v3
  v6 = call.i64 @leaf(v2, v3, v4) : (i64, i64, i64) -> i64
  v7 = call.i64 @leaf(v6, v5, v2) : (i64, i64, i64) -> i64
  v8 = add.i64 v7, v3
  v9 = add.i64 v8, v4
  v10 = add.i64 v9, v5
  ret v10
fn @outer
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  v3 = sub.i64 v0, v1
  v4 = xor.i64 v2, v3
  v5 = add.i64 v4, v0
  v6 = sub.i64 v5, v1
  v7 = add.i64 v6, v2
  v8 = call.i64 @mid(v0, v1) : (i64, i64) -> i64
  v9 = call.i64 @mid(v8, v2) : (i64, i64) -> i64
  v10 = add.i64 v9, v3
  v11 = add.i64 v10, v4
  v12 = add.i64 v11, v5
  v13 = add.i64 v12, v6
  v14 = add.i64 v13, v7
  ret v14
)";
    let _ = check_mir_both_abis(src, "outer", [53u64, 19u64]);
}

@test
fn mir_aggregates_sret_sc_conv_16b_odd_and_sc_wide_ret_24b_32b() {
    // Exercises:
    //   1. `sc_conv` 16B aggregate return (rax:rdx)
    //   2. Odd-sized 12B aggregate return (8B + 4B pair under sc_conv)
    //   3. `sc_wide_ret` 24B (3 regs) and 32B (4 regs) aggregate returns
    //   4. 40B `sret` aggregate return (hidden pointer arg)
    let src = M"(lir ptr 8
sym @mk_pair16 fn local
sym @mk_odd12 fn local
sym @mk_wide24 fn local
sym @mk_wide32 fn local
sym @mk_sret40 fn local
sym @agg_driver fn global
fn @mk_pair16
  layout l0 size 16 align 8 [0 i64, 8 i64]
  sig (i64, i64) -> l0
b0(v0: i64, v1: i64, v2: ptr):
  v3 = add.i64 v0, v1
  v4 = sub.i64 v0, v1
  store v3, v2 align 3
  store v4, v2 +8 align 3
  ret
fn @mk_odd12
  layout l0 size 12 align 4 [0 i32, 4 i32, 8 i32]
  sig (i32, i32) -> l0
b0(v0: i32, v1: i32, v2: ptr):
  v3 = iconst.i32 5
  v4 = add.i32 v0, v3
  v5 = iconst.i32 7
  v6 = add.i32 v1, v5
  v7 = xor.i32 v4, v6
  store v4, v2 align 2
  store v6, v2 +4 align 2
  store v7, v2 +8 align 2
  ret
fn @mk_wide24
  layout l0 size 24 align 8 [0 i64, 8 i64, 16 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 11
  v3 = iconst.i64 22
  v4 = add.i64 v0, v2
  v5 = add.i64 v4, v3
  store v0, v1 align 3
  store v4, v1 +8 align 3
  store v5, v1 +16 align 3
  ret
fn @mk_wide32
  layout l0 size 32 align 8 [0 i64, 8 i64, 16 i64, 24 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 1
  v3 = iconst.i64 2
  v4 = iconst.i64 3
  v5 = add.i64 v0, v2
  v6 = add.i64 v5, v3
  v7 = add.i64 v6, v4
  store v0, v1 align 3
  store v5, v1 +8 align 3
  store v6, v1 +16 align 3
  store v7, v1 +24 align 3
  ret
fn @mk_sret40
  layout l0 size 40 align 8 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64]
  sig (i64) -> l0
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 10
  v3 = add.i64 v0, v2
  v4 = add.i64 v3, v2
  v5 = add.i64 v4, v2
  v6 = add.i64 v5, v2
  store v0, v1 align 3
  store v3, v1 +8 align 3
  store v4, v1 +16 align 3
  store v5, v1 +24 align 3
  store v6, v1 +32 align 3
  ret
fn @agg_driver
  layout l0 size 16 align 8 [0 i64, 8 i64]
  layout l1 size 12 align 4 [0 i32, 4 i32, 8 i32]
  layout l2 size 24 align 8 [0 i64, 8 i64, 16 i64]
  layout l3 size 32 align 8 [0 i64, 8 i64, 16 i64, 24 i64]
  layout l4 size 40 align 8 [0 i64, 8 i64, 16 i64, 24 i64, 32 i64]
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 12 align 2
  slot s2 size 24 align 3
  slot s3 size 32 align 3
  slot s4 size 40 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  call @mk_pair16(v0, v1, v2) : (i64, i64) -> l0
  v3 = load.i64 v2 align 3
  v4 = load.i64 v2 +8 align 3
  v5 = add.i64 v3, v4
  v6 = slotaddr s1
  v7 = trunc.i32 v5
  v8 = trunc.i32 v1
  call @mk_odd12(v7, v8, v6) : (i32, i32) -> l1
  v9 = load.i32 v6 align 2
  v10 = load.i32 v6 +4 align 2
  v11 = load.i32 v6 +8 align 2
  v12 = add.i32 v9, v10
  v13 = add.i32 v12, v11
  v14 = sext.i64 v13
  v15 = add.i64 v5, v14
  v16 = slotaddr s2
  call @mk_wide24(v15, v16) : (i64) -> l2
  v17 = load.i64 v16 align 3
  v18 = load.i64 v16 +8 align 3
  v19 = load.i64 v16 +16 align 3
  v20 = add.i64 v17, v18
  v21 = add.i64 v20, v19
  v22 = slotaddr s3
  call @mk_wide32(v21, v22) : (i64) -> l3
  v23 = load.i64 v22 align 3
  v24 = load.i64 v22 +8 align 3
  v25 = load.i64 v22 +16 align 3
  v26 = load.i64 v22 +24 align 3
  v27 = add.i64 v23, v24
  v28 = add.i64 v25, v26
  v29 = add.i64 v27, v28
  v30 = slotaddr s4
  call @mk_sret40(v29, v30) : (i64) -> l4
  v31 = load.i64 v30 align 3
  v32 = load.i64 v30 +16 align 3
  v33 = load.i64 v30 +32 align 3
  v34 = add.i64 v31, v32
  v35 = add.i64 v34, v33
  ret v35
)";
    let _ = check_mir_both_abis(src, "agg_driver", [41u64, 13u64]);
}

@test
fn mir_control_flow_diamonds_nested_loops_and_cmov_select() {
    let src = M"(lir ptr 8
sym @cfg_cmov fn global
fn @cfg_cmov
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  jmp b1(v2, v2)
b1(v3: i64, v4: i64):
  v5 = icmp.slt v3, v0
  br v5, b2, b9
b2:
  v6 = iconst.i64 0
  jmp b3(v6, v4)
b3(v7: i64, v8: i64):
  v9 = icmp.slt v7, v1
  br v9, b4, b8
b4:
  v10 = add.i64 v3, v7
  v11 = iconst.i64 1
  v12 = and.i64 v10, v11
  v13 = iconst.i64 0
  v14 = icmp.eq v12, v13
  br v14, b5, b6
b5:
  v15 = add.i64 v8, v10
  jmp b7(v15)
b6:
  v16 = sub.i64 v8, v7
  jmp b7(v16)
b7(v17: i64):
  v18 = icmp.sgt v17, v8
  v19 = add.i64 v17, v3
  v20 = sub.i64 v17, v11
  v21 = select.i64 v18, v19, v20
  v22 = add.i64 v7, v11
  jmp b3(v22, v21)
b8:
  v23 = iconst.i64 1
  v24 = add.i64 v3, v23
  jmp b1(v24, v8)
b9:
  ret v4
)";
    let _ = check_mir_both_abis(src, "cfg_cmov", [6u64, 7u64]);
}

@test
fn mir_switch_jump_table() {
    let src = M"(lir ptr 8
sym @sw_table fn global
fn @sw_table
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  switch v0 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b4, 4 -> b5, 5 -> b6, 6 -> b7, 7 -> b8, 8 -> b9, 9 -> b10, 10 -> b11, 11 -> b12] else b13
b1:
  v2 = iconst.i64 101
  v3 = add.i64 v1, v2
  ret v3
b2:
  v4 = iconst.i64 202
  v5 = sub.i64 v1, v4
  ret v5
b3:
  v6 = iconst.i64 3
  v7 = mul.i64 v1, v6
  ret v7
b4:
  v8 = iconst.i64 404
  v9 = xor.i64 v1, v8
  ret v9
b5:
  v10 = iconst.i64 5
  v11 = shl.i64 v1, v10
  ret v11
b6:
  v12 = iconst.i64 606
  v13 = add.i64 v1, v12
  ret v13
b7:
  v14 = iconst.i64 7
  v15 = mul.i64 v1, v14
  ret v15
b8:
  v16 = iconst.i64 808
  v17 = sub.i64 v16, v1
  ret v17
b9:
  v18 = iconst.i64 909
  v19 = or.i64 v1, v18
  ret v19
b10:
  v20 = iconst.i64 1010
  v21 = and.i64 v1, v20
  ret v21
b11:
  v22 = iconst.i64 1111
  v23 = add.i64 v1, v22
  ret v23
b12:
  v24 = iconst.i64 12
  v25 = mul.i64 v1, v24
  ret v25
b13:
  v26 = iconst.i64 9999
  v27 = xor.i64 v1, v26
  ret v27
)";
    let _ = check_mir_both_abis(src, "sw_table", [0u64, 50u64]);
    for arm in 1..14u64 {
        let _ = check_mir_vs_eval(src, "sw_table", [arm, 50u64 + arm], false);
        let _ = check_mir_vs_eval(src, "sw_table", [arm, 50u64 + arm], true);
    }
    let _ = check_mir_vs_eval(src, "sw_table", [999u64, 77u64], false);
    let _ = check_mir_vs_eval(src, "sw_table", [999u64, 77u64], true);
}

@test
fn mir_overflow_ops_addo_subo_mulo() {
    let src = M"(lir ptr 8
sym @ovf_all fn global
fn @ovf_all
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2, v3 = addo.s.i64 v0, v1
  v4, v5 = subo.s.i64 v0, v1
  v6, v7 = mulo.s.i64 v0, v1
  v8, v9 = addo.u.i64 v0, v1
  v10, v11 = subo.u.i64 v0, v1
  v12, v13 = mulo.u.i64 v0, v1
  v14 = zext.i64 v3
  v15 = zext.i64 v5
  v16 = zext.i64 v7
  v17 = zext.i64 v9
  v18 = zext.i64 v11
  v19 = zext.i64 v13
  v20 = iconst.i64 1
  v21 = iconst.i64 2
  v22 = iconst.i64 3
  v23 = iconst.i64 4
  v24 = iconst.i64 5
  v25 = shl.i64 v15, v20
  v26 = shl.i64 v16, v21
  v27 = shl.i64 v17, v22
  v28 = shl.i64 v18, v23
  v29 = shl.i64 v19, v24
  v30 = or.i64 v14, v25
  v31 = or.i64 v30, v26
  v32 = or.i64 v31, v27
  v33 = or.i64 v32, v28
  v34 = or.i64 v33, v29
  v35 = xor.i64 v2, v4
  v36 = xor.i64 v35, v6
  v37 = xor.i64 v36, v8
  v38 = xor.i64 v37, v10
  v39 = xor.i64 v38, v12
  v40 = iconst.i64 8
  v41 = shl.i64 v39, v40
  v42 = xor.i64 v41, v34
  ret v42
)";
    // Non-overflowing
    let _ = check_mir_both_abis(src, "ovf_all", [100u64, 25u64]);
    // Signed add/mul overflow: INT64_MAX + 5
    let _ = check_mir_vs_eval(src, "ovf_all", [0x7FFF_FFFF_FFFF_FFFFu64, 5u64], false);
    let _ = check_mir_vs_eval(src, "ovf_all", [0x7FFF_FFFF_FFFF_FFFFu64, 5u64], true);
    // Unsigned add/sub/mul overflow: 10 - 20 and big * big
    let _ = check_mir_vs_eval(src, "ovf_all", [10u64, 20u64], false);
    let _ = check_mir_vs_eval(src, "ovf_all", [10u64, 20u64], true);
    let _ = check_mir_vs_eval(src, "ovf_all", [0xFFFF_FFFF_FFFF_FFFEu64, 10u64], false);
    let _ = check_mir_vs_eval(src, "ovf_all", [0xFFFF_FFFF_FFFF_FFFEu64, 10u64], true);
}

@test
fn mir_critical_edge_block_param_cycle_swap() {
    // Critical edges + simultaneous 2-cycle (`a, b = b, a`) and 3-cycle (`x, y, z = y, z, x`)
    // parallel block-parameter swaps inside a loop!
    let src = M"(lir ptr 8
sym @phi_cycle fn global
fn @phi_cycle
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 0
  jmp b1(v4, v0, v1, v2, v3)
b1(v5: i64, v6: i64, v7: i64, v8: i64, v9: i64):
  v10 = iconst.i64 11
  v11 = icmp.ult v5, v10
  br v11, b2, b3
b2:
  v12 = iconst.i64 1
  v13 = add.i64 v5, v12
  v14 = and.i64 v5, v12
  v15 = iconst.i64 0
  v16 = icmp.eq v14, v15
  br v16, b1(v13, v7, v6, v9, v8), b1(v13, v8, v9, v6, v7)
b3:
  v17 = iconst.i64 3
  v18 = iconst.i64 7
  v19 = mul.i64 v6, v17
  v20 = mul.i64 v7, v18
  v21 = add.i64 v19, v20
  v22 = xor.i64 v21, v8
  v23 = add.i64 v22, v9
  ret v23
)";
    let _ = check_mir_both_abis(src, "phi_cycle", [11u64, 29u64, 47u64, 83u64]);
}

@test
fn mir_scalar_fp_f32_f64_arith_and_cmp() {
    let src = M"(lir ptr 8
sym @fp_arith_cmp fn global
fn @fp_arith_cmp
  sig (f64, f64, f32, f32) -> i64
b0(v0: f64, v1: f64, v2: f32, v3: f32):
  v4 = fadd.f64 v0, v1
  v5 = fsub.f64 v0, v1
  v6 = fmul.f64 v4, v5
  v7 = fdiv.f64 v6, v1
  v8 = fneg.f64 v7
  v9 = fconst.f64 0x4022000000000000
  v10 = fsqrt.f64 v9
  v11 = fadd.f64 v8, v10
  v12 = fadd.f32 v2, v3
  v13 = fmul.f32 v12, v3
  v14 = fdiv.f32 v13, v2
  v15 = fneg.f32 v14
  v16 = fcmp.olt v0, v1
  v17 = fcmp.oge v0, v1
  v18 = fcmp.uno v0, v1
  v19 = fcmp.oeq v2, v3
  v20 = fcmp.une v2, v3
  v21 = zext.i64 v16
  v22 = zext.i64 v17
  v23 = zext.i64 v18
  v24 = zext.i64 v19
  v25 = zext.i64 v20
  v26 = iconst.i64 1
  v27 = iconst.i64 2
  v28 = iconst.i64 3
  v29 = iconst.i64 4
  v30 = shl.i64 v22, v26
  v31 = shl.i64 v23, v27
  v32 = shl.i64 v24, v28
  v33 = shl.i64 v25, v29
  v34 = or.i64 v21, v30
  v35 = or.i64 v34, v31
  v36 = or.i64 v35, v32
  v37 = or.i64 v36, v33
  v38 = bitcast.i64 v11
  v39 = bitcast.i32 v15
  v40 = zext.i64 v39
  v41 = xor.i64 v38, v40
  v42 = xor.i64 v41, v37
  ret v42
)";
    let a64 = fl::f64_bits(7.5);
    let b64 = fl::f64_bits(2.5);
    let a32 = fl::f32_bits(4.25f32) as u64;
    let b32 = fl::f32_bits(1.5f32) as u64;
    let _ = check_mir_both_abis(src, "fp_arith_cmp", [a64, b64, a32, b32]);
    // Unordered NaN comparison check on both ABIs.
    let nan64: u64 = 0x7FF8_0000_0000_0000u64;
    let _ = check_mir_vs_eval(src, "fp_arith_cmp", [nan64, b64, a32, a32], false);
    let _ = check_mir_vs_eval(src, "fp_arith_cmp", [nan64, b64, a32, a32], true);
}

@test
fn mir_fp_conversions_and_bitcasts() {
    let src = M"(lir ptr 8
sym @fp_cvt_all fn global
fn @fp_cvt_all
  sig (i64, i32, f64, f32) -> i64
b0(v0: i64, v1: i32, v2: f64, v3: f32):
  v4 = sitofp.f64 v0
  v5 = uitofp.f64 v0
  v6 = sitofp.f32 v1
  v7 = fpext.f64 v6
  v8 = fadd.f64 v4, v5
  v9 = fadd.f64 v8, v7
  v10 = fadd.f64 v9, v2
  v11 = fptrunc.f32 v10
  v12 = fadd.f32 v11, v3
  v13 = fptosi.i64 v10
  v14 = fptoui.i32 v12
  v15 = zext.i64 v14
  v16 = bitcast.i64 v10
  v17 = bitcast.i32 v12
  v18 = zext.i64 v17
  v19 = xor.i64 v13, v15
  v20 = xor.i64 v19, v16
  v21 = add.i64 v20, v18
  ret v21
)";
    let _ = check_mir_both_abis(
        src,
        "fp_cvt_all",
        [42u64, ((-17i32) as u32) as u64, fl::f64_bits(12.75), fl::f32_bits(3.5f32) as u64],
    );
}

@test
fn mir_fp_live_across_calls_win64_csr_vs_sysv_caller_saved() {
    // 10 live `f64` values held across an internal FP call:
    //   - On Win64, `xmm6..xmm15` are callee-saved (so RA can keep values in CSR XMMs across the call
    //     and `Sim` verifies every untouched `xmm6..xmm15` CSR!).
    //   - On SysV, all XMM regs are caller-saved (so RA must spill/reload across the call and `Sim`'s
    //     caller-saved poison catches any bug!).
    let src = M"(lir ptr 8
sym @fp_callee fn local
sym @fp_across_call fn global
fn @fp_callee
  sig (f64, f64) -> f64
b0(v0: f64, v1: f64):
  v2 = fmul.f64 v0, v1
  v3 = fadd.f64 v2, v0
  v4 = fsub.f64 v3, v1
  ret v4
fn @fp_across_call
  sig (f64, f64) -> f64
b0(v0: f64, v1: f64):
  v2 = fadd.f64 v0, v1
  v3 = fsub.f64 v0, v1
  v4 = fmul.f64 v0, v1
  v5 = fadd.f64 v2, v0
  v6 = fadd.f64 v3, v1
  v7 = fmul.f64 v2, v3
  v8 = fadd.f64 v4, v5
  v9 = fsub.f64 v6, v7
  v10 = fadd.f64 v8, v9
  v11 = fmul.f64 v5, v6
  v12 = call.f64 @fp_callee(v10, v11) : (f64, f64) -> f64
  v13 = fadd.f64 v12, v2
  v14 = fadd.f64 v13, v3
  v15 = fadd.f64 v14, v4
  v16 = fadd.f64 v15, v5
  v17 = fadd.f64 v16, v6
  v18 = fadd.f64 v17, v7
  v19 = fadd.f64 v18, v8
  v20 = fadd.f64 v19, v9
  v21 = fadd.f64 v20, v10
  v22 = fadd.f64 v21, v11
  ret v22
)";
    let _ = check_mir_both_abis(src, "fp_across_call", [fl::f64_bits(3.25), fl::f64_bits(1.75)]);
}

@test
fn mir_stack_slots_addressing_modes_memcpy_memset() {
    // Exercises `O_SLOTADDR`, scaled indexed `[base + idx*8 + disp]` array loop, `memset`, and `memcpy`.
    let src = M"(lir ptr 8
sym @slot_mem_ops fn global
fn @slot_mem_ops
  sig (i64, i64) -> i64
  slot s0 size 64 align 3
  slot s1 size 64 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = slotaddr s1
  v4 = iconst.i8 90
  v5 = iconst.i64 64
  memset v2, v4, v5
  v6 = iconst.i64 0
  v7 = iconst.i64 8
  jmp b1(v6)
b1(v8: i64):
  v9 = icmp.ult v8, v7
  br v9, b2, b3
b2:
  v10 = mul.i64 v8, v1
  v11 = add.i64 v0, v10
  v12 = ptradd v2, v8 * 8
  store v11, v12 align 3
  v13 = iconst.i64 1
  v14 = add.i64 v8, v13
  jmp b1(v14)
b3:
  memcpy v3, v2, v5
  v15 = iconst.i64 0
  jmp b4(v15, v15)
b4(v16: i64, v17: i64):
  v18 = icmp.ult v16, v7
  br v18, b5, b6
b5:
  v19 = ptradd v3, v16 * 8
  v20 = load.i64 v19 align 3
  v21 = add.i64 v17, v20
  v22 = iconst.i64 1
  v23 = add.i64 v16, v22
  jmp b4(v23, v21)
b6:
  ret v17
)";
    let _ = check_mir_both_abis(src, "slot_mem_ops", [1000u64, 37u64]);
}

@test
fn mir_disassembly_regression_vs_legacy_linux_and_windows() {
    // High-pressure multi-loop kernel with 12 simultaneous live values (fits in 14-15 GP regs
    // with greedy RA + copy coalescing, whereas legacy single-pass 12-reg emission spills and
    // emits redundant reg-to-reg shuffles on block edges).
    let src = M"(lir ptr 8
sym @bench_kernel fn global
fn @bench_kernel
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 1
  v4 = iconst.i64 3
  v5 = iconst.i64 5
  v6 = iconst.i64 7
  v7 = add.i64 v0, v3
  v8 = add.i64 v0, v4
  v9 = add.i64 v0, v5
  v10 = add.i64 v0, v6
  v11 = xor.i64 v7, v1
  v12 = xor.i64 v8, v1
  v13 = xor.i64 v9, v1
  v14 = xor.i64 v10, v1
  v15 = add.i64 v11, v12
  v16 = add.i64 v13, v14
  v17 = iconst.i64 0
  jmp b1(v17, v0, v1)
b1(v18: i64, v19: i64, v20: i64):
  v21 = icmp.ult v18, v2
  br v21, b2, b3
b2:
  v22 = add.i64 v19, v7
  v23 = xor.i64 v22, v8
  v24 = add.i64 v23, v9
  v25 = xor.i64 v24, v10
  v26 = add.i64 v25, v11
  v27 = xor.i64 v26, v12
  v28 = add.i64 v27, v13
  v29 = xor.i64 v28, v14
  v30 = add.i64 v29, v15
  v31 = xor.i64 v30, v16
  v32 = add.i64 v20, v31
  v33 = iconst.i64 1
  v34 = add.i64 v18, v33
  jmp b1(v34, v31, v32)
b3:
  v35 = iconst.i64 0
  jmp b4(v35, v19, v20)
b4(v36: i64, v37: i64, v38: i64):
  v39 = icmp.ult v36, v2
  br v39, b5, b6
b5:
  v40 = sub.i64 v37, v7
  v41 = xor.i64 v40, v9
  v42 = add.i64 v41, v11
  v43 = xor.i64 v42, v13
  v44 = add.i64 v43, v15
  v45 = add.i64 v38, v44
  v46 = iconst.i64 1
  v47 = add.i64 v36, v46
  jmp b4(v47, v44, v45)
b6:
  v48 = add.i64 v37, v38
  ret v48
)";
    // First confirm semantic equivalence on both ABIs.
    let _ = check_mir_both_abis(src, "bench_kernel", [13u64, 29u64, 20u64]);

    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let sym = p.find_symbol("bench_kernel");

    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(sym, false), "x64gen::func failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "bench_kernel");

        let mut stack_ops: u32 = 0;
        let mut reg_movs: u32 = 0;
        let mut at: usize = 0;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            let s = line.as_str();
            if s.contains("(%rsp)") || s.contains("(%rbp)") {
                stack_ops += 1;
            } else if (s.starts_with("movq %") || s.starts_with("movl %")) && !s.contains("(") && !s.contains("$") {
                reg_movs += 1;
            }
            at += len;
        }
        assert(stack_ops == 0, format("expected 0 stack ops (got {}) for win={}", stack_ops, win).as_str());
        assert(reg_movs <= 10, format("expected <= 10 reg-to-reg movs (got {}) for win={}", reg_movs, win).as_str());
    }
}

@test
fn mir_slotaddr_indexed_ptradd_and_high_vreg_remat() {
    // Regression test for two critical bugs:
    // 1. `resolve_mem` preserving `idx`+`scale` on `MEM_RSP` (`ptradd(slotaddr, idx)`).
    // 2. `emit_before_edit` `EDIT_REMAT` indexing 0-based `e.vreg` when `nvregs > 40` (vreg >= 32).
    let src = M"(lir ptr 8
sym @slot_idx fn global
fn @slot_idx
  sig (i64, i64) -> i64
  slot s0 size 64 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i64 8
  jmp b1(v3)
b1(v6: i64):
  v7 = icmp.ult v6, v5
  br v7, b2, b3
b2:
  v8 = ptradd v2, v6 * 8
  v9 = add.i64 v0, v6
  v10 = mul.i64 v9, v1
  store v10, v8 align 3
  v11 = add.i64 v6, v4
  jmp b1(v11)
b3:
  v12 = iconst.i64 7
  v13 = and.i64 v0, v12
  v14 = ptradd v2, v13 * 8
  v15 = load.i64 v14 align 3
  v16 = iconst.i64 3
  v17 = ptradd v2, v16 * 8
  v18 = load.i64 v17 align 3
  v19 = add.i64 v15, v18
  ret v19
)";
    let _ = check_mir_both_abis(src, "slot_idx", [5u64, 17u64]);

    // Verify the emitted machine code for `ptradd(slotaddr, idx)` actually encodes a SIB index
    // (i.e. NOT `lea disp(%rsp)` with SIB 0x24 = no index!).
    let p = parse_and_verify(src);
    let sym = p.find_symbol("slot_idx");
    let cf = compile_fn_mir(&p, sym, false);
    let mut has_indexed_rsp = false;
    let bs = cf.code.b[0..cf.code.b.len()];
    let mut off: usize = 0;
    let mut line = String::new();
    while off < bs.len() {
        line.clear();
        let len = xa::disassemble(bs, off, &mut line) as usize;
        assert(len > 0, "disassemble slot_idx");
        if line.as_str().contains("(%rsp,%") {
            has_indexed_rsp = true;
        }
        off += len;
    }
    assert(has_indexed_rsp, "emits indexed [rsp + idx*scale] addressing mode");
}

@test
fn mir_atomics_load_store_rmw_cas_fence() {
    let src = M"(lir ptr 8
sym @atom_ops fn global
fn @atom_ops
  sig (i64, i64) -> i64
  slot s0 size 8 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  astore v0, v2 seq_cst
  fence seq_cst
  v3 = aload.i64 v2 acquire
  v4 = armw.add.i64 v1, v2 acq_rel
  v5 = armw.sub.i64 v0, v2 acq_rel
  v6 = armw.or.i64 v1, v2 acq_rel
  v7 = armw.and.i64 v6, v2 acq_rel
  v8 = armw.xor.i64 v1, v2 acq_rel
  v9 = armw.xchg.i64 v0, v2 seq_cst
  v10 = acas v2, v0, v1 seq_cst seq_cst
  v11 = zext.i64 v10
  v12 = aload.i64 v2 relaxed
  v13 = add.i64 v3, v4
  v14 = add.i64 v13, v5
  v15 = add.i64 v14, v6
  v16 = add.i64 v15, v7
  v17 = add.i64 v16, v8
  v18 = add.i64 v17, v9
  v19 = add.i64 v18, v11
  v20 = add.i64 v19, v12
  ret v20
)";
    let _ = check_mir_both_abis(src, "atom_ops", [0x1234u64, 0x5678u64]);
}

@test
fn mir_indirect_call_reports_has_ind_call_for_ipra() {
    let src = M"(lir ptr 8
sym @ind_caller fn local
fn @ind_caller
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = call.ind.i64 v0(v1) : (i64) -> i64
  v3 = add.i64 v2, v1
  ret v3
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let sym = p.find_symbol("ind_caller");
    let mut clob = Vector::<u64>::new();
    clob.push(~0u64);
    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        g.set_ipra(clob.as_ptr(), clob.len(), null, null, 0, NONE, 0);
        assert(g.func(sym, true), "x64gen::func failed");
        assert_eq(g.last_clob(), ~0u64);
    }
}

@test
fn mir_licm_respects_jtbl_and_cold_block_join() {
    // Regression test for `pre_ra_licm` ignoring `MI_JTBL` jump-table edges when a cold switch arm
    // is laid out after a join block (`resolver__Resolver__resolve_item`).
    let src = M"(lir ptr 8
sym @jtbl_join fn global
fn @jtbl_join
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  switch v0 [0 -> b1, 1 -> b2, 2 -> b3, 3 -> b4, 4 -> b5, 5 -> b6, 6 -> b7, 7 -> b8] else b10
b1:
  v2 = iconst.i64 10
  jmp b9(v2)
b2:
  v3 = iconst.i64 20
  jmp b9(v3)
b3:
  v4 = iconst.i64 30
  jmp b9(v4)
b4:
  v5 = iconst.i64 40
  jmp b9(v5)
b5:
  v6 = iconst.i64 50
  jmp b9(v6)
b6:
  v7 = iconst.i64 60
  jmp b9(v7)
b7:
  v8 = iconst.i64 70
  jmp b9(v8)
b8:
  v9 = iconst.i64 80
  jmp b9(v9)
b9(v10: i64):
  v11 = iconst.i64 123456789
  v12 = add.i64 v10, v11
  v13 = xor.i64 v12, v1
  ret v13
b10:
  v14 = iconst.i64 99
  jmp b9(v14)
)";
    let _ = check_mir_both_abis(src, "jtbl_join", [0u64, 7u64]);
    let _ = check_mir_both_abis(src, "jtbl_join", [99u64, 7u64]);
}

@test
fn mir_zext32_negative_iconst_and_trunc_add_zero() {
    // Regression: `already_zext` must not elide `O_ZEXT(i32 -> i64)` on negative `i32` constants
    // or coalescable `O_ADD(O_TRUNC(x), 0)` copies, which would leave bits 32..63 non-zero.
    let src = M"(lir ptr 8
sym @zext_neg fn global
fn @zext_neg
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i32 4294967295
  v2 = zext.i64 v1
  v3 = trunc.i32 v0
  v4 = iconst.i32 0
  v5 = add.i32 v3, v4
  v6 = zext.i64 v5
  v7 = add.i64 v2, v6
  ret v7
)";
    let _ = check_mir_both_abis(src, "zext_neg", [0x123456789ABCDEF0u64]);
}

@test
fn mir_uses_bottom_up_ipra_across_leaf_call() {
    // Verify `x64gen::populate_mir_ipra` feeds bottom-up IPRA masks into `x64mir_isel::lower_call`
    // so caller values stay in caller-saved registers across a small leaf call without CSR saves.
    let src = M"(lir ptr 8
sym @leaf fn local
sym @caller fn local
fn @leaf
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = add.i64 v0, v1
  ret v2
fn @caller
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = call.i64 @leaf(v0) : (i64) -> i64
  v4 = add.i64 v3, v1
  v5 = add.i64 v4, v2
  ret v5
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let s_leaf = p.find_symbol("leaf");
    let s_caller = p.find_symbol("caller");
    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        let mut clob = Vector::<u64>::new();
        clob.resize_default(p.syms.len());
        for k in 0..clob.len() {
            clob.set(k, ~0u64);
        }
        g.set_ipra(clob.as_ptr(), clob.len(), null, null, 0, NONE, 0);
        assert(g.func(s_leaf, true), "leaf func failed");
        let lc = g.last_clob();
        assert(lc != ~0u64, "leaf should produce a narrow IPRA mask");
        clob.set(s_leaf as usize, lc);
        assert(g.func(s_caller, false), "caller func failed");
        // With IPRA, `caller` keeps `v1`/`v2` in caller-saved registers across `leaf` (no CSR saves).
        let cc = g.last_clob();
        assert(cc != ~0u64, "caller should also produce a narrow IPRA mask");
        assert((cc & abi_csr_mask(win)) == 0, "caller with IPRA must not clobber CSRs");
        let ipra_len = obj.secs[ob::S_TEXT as usize].bytes.len();
        // Without IPRA (`~0u64` callee clobber), `caller` must spill/save CSRs, emitting more bytes.
        let mut obj_no = ob::Obj::new();
        let mut g_no = x64gen::Gen::new(&p, &mut obj_no, win);
        assert(g_no.func(s_leaf, true), "leaf func (no ipra) failed");
        assert(g_no.func(s_caller, false), "caller func (no ipra) failed");
        assert(
            ipra_len < obj_no.secs[ob::S_TEXT as usize].bytes.len(),
            "IPRA caller should omit CSR saves and be smaller",
        );
    }
}

@test
fn mir_xmm16_vec_load_store_wconst_and_splat() {
    // Verify 16-byte XMM vector data movement (`O_LOAD`, `O_STORE`, zero/non-zero `O_WCONST`,
    // GP/FP `O_SPLAT`, and vector block params) compiles through `x64mir` (no legacy fallback)
    // and decodes cleanly on both SysV and Win64.
    let src = M"(lir ptr 8
sym @vec_ops fn global
fn @vec_ops
  sig (ptr, ptr, i64, i32, f32, f64, i32) -> void
b0(v0: ptr, v1: ptr, v2: i64, v3: i32, v4: f32, v5: f64, v6: i32):
  v7 = wconst.v2i64 0x0, 0x0
  v8 = wconst.v2i64 0x0123456789abcdef, 0xfedcba9876543210
  v9 = splat.v2i64 v2
  v10 = splat.v4i32 v3
  v11 = trunc.i16 v3
  v12 = splat.v8i16 v11
  v13 = trunc.i8 v3
  v14 = splat.v16i8 v13
  v15 = splat.v4f32 v4
  v16 = splat.v2f64 v5
  v17 = load.v2i64 v1 align 0
  v18 = iconst.i32 0
  v19 = icmp.ne v6, v18
  br v19, b1(v8), b1(v17)
b1(v20: v2i64):
  v21 = iconst.i64 16
  store v7, v0 align 0
  v22 = ptradd v0, v21 * 1
  v23 = select.v2i64 v19, v20, v9
  store v23, v22 align 0
  v24 = ptradd v22, v21 * 1
  store v9, v24 align 0
  v25 = ptradd v24, v21 * 1
  store v10, v25 align 0
  v26 = ptradd v25, v21 * 1
  store v12, v26 align 0
  v27 = ptradd v26, v21 * 1
  store v14, v27 align 0
  v28 = ptradd v27, v21 * 1
  store v15, v28 align 0
  v29 = ptradd v28, v21 * 1
  store v16, v29 align 0
  ret
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let sym = p.find_symbol("vec_ops");
    for w in 0..2u32 {
        let _ = compile_fn_mir(&p, sym, w != 0);
    }
}

@test
fn mir_copy_spill_fold_and_tied_reload_retarget() {
    // High GP pressure across calls forces spills of both i64 and i32 live values that are copied
    // into fixed call-arg registers and fed into two-address ops; verify `MI_COPY` spill folding
    // (`fold_idx=0`) and tied-reload retargeting match `lir::eval` on both SysV and Win64.
    let src = M"(lir ptr 8
sym @mix4 fn local
sym @pressure_calls fn global
fn @mix4
  sig (i64, i32, i64, i32) -> i64
b0(v0: i64, v1: i32, v2: i64, v3: i32):
  v4 = zext.i64 v1
  v5 = zext.i64 v3
  v6 = add.i64 v0, v4
  v7 = xor.i64 v2, v5
  v8 = sub.i64 v6, v7
  ret v8
fn @pressure_calls
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 4581298449
  v5 = iconst.i64 9162596899
  v6 = iconst.i64 13743895349
  v7 = iconst.i64 18325193799
  v8 = add.i64 v0, v4
  v9 = xor.i64 v1, v5
  v10 = sub.i64 v2, v6
  v11 = add.i64 v3, v7
  v12 = xor.i64 v8, v9
  v13 = add.i64 v10, v11
  v14 = sub.i64 v12, v10
  v15 = xor.i64 v13, v8
  v16 = add.i64 v14, v11
  v17 = sub.i64 v15, v9
  v18 = xor.i64 v16, v17
  v19 = add.i64 v18, v12
  v20 = trunc.i32 v8
  v21 = trunc.i32 v9
  v22 = trunc.i32 v10
  v23 = trunc.i32 v11
  v24 = trunc.i32 v12
  v25 = trunc.i32 v13
  v26 = call.i64 @mix4(v8, v21, v10, v23) : (i64, i32, i64, i32) -> i64
  v27 = call.i64 @mix4(v12, v25, v14, v20) : (i64, i32, i64, i32) -> i64
  v28 = call.i64 @mix4(v15, v22, v16, v24) : (i64, i32, i64, i32) -> i64
  v29 = call.i64 @mix4(v17, v21, v18, v23) : (i64, i32, i64, i32) -> i64
  v30 = sub.i64 v19, v26
  v31 = sub.i64 v14, v27
  v32 = sub.i64 v16, v28
  v33 = sub.i64 v8, v29
  v34 = add.i64 v30, v31
  v35 = xor.i64 v32, v33
  v36 = add.i64 v34, v35
  v37 = add.i64 v36, v13
  v38 = xor.i64 v37, v17
  ret v38
)";
    let args: [u64; 4] = [0x0123456789ABCDEFu64, 0xFEDCBA9876543210u64, 0x0011223344556677u64, 0x8899AABBCCDDEEFFu64];
    let (sysv, win) = check_mir_both_abis(src, "pressure_calls", args[0..4]);
    assert(sysv.folded > 0, "expected MI_COPY spill folds on SysV");
    assert(win.folded > 0, "expected MI_COPY spill folds on Win64");
}

@test
fn mir_dead_trailing_e9_preserves_ret_epilogue() {
    // Regression for `@parser__Parser__need_header`: when `postcfg_cleanup_branches` inverts
    // `jcc ret_blk; jmp tail_blk` at the end of the body into `j!cc tail_blk` + dead `jmp tail_blk`,
    // `finish_in` must treat the dead trailing `E9` as fallthrough so the `ret` epilogue is kept
    // instead of falling straight into the sibling tail-call stub.
    let src = M"(lir ptr 8
sym @helper fn global
sym @cold_tail fn global
sym @need_hdr fn local
fn @need_hdr
  sig (i64, i32, i32, i64, i64) -> void
b0(v0: i64, v1: i32, v2: i32, v3: i64, v4: i64):
  v5 = iconst.i32 0
  v6 = icmp.eq v1, v5
  br v6, b1, b2
b1:
  call @cold_tail(v0, v2, v3, v4) : (i64, i32, i64, i64) -> void
  ret
b2:
  v7 = call.i32 @helper(v0, v1) : (i64, i32) -> i32
  v8 = iconst.i32 2
  v9 = icmp.ugt v7, v8
  br v9, b3, b1
b3:
  ret
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let s_fn = p.find_symbol("need_hdr");
    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(s_fn, false), "need_hdr emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "need_hdr");
        let mut at: usize = 0;
        let mut rets: u32 = 0;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            if line.as_str() == "retq" || line.as_str() == "ret" {
                rets += 1;
            }
            at += len;
        }
        assert(rets > 0, format("expected ret epilogue after dead trailing E9 inversion (win={})", win).as_str());
    }
}

@test
fn mir_fold_brconj_or_and_short_circuit() {
    // Verify `FOLD_BRCONJ` short-circuits `br (or/and (icmp, icmp))` into two direct conditional
    // branches without emitting `setcc` materialization, matching `lir::eval` across all 4 truth combinations.
    let src = M"(lir ptr 8
sym @brconj fn local
fn @brconj
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = icmp.slt v0, v1
  v5 = icmp.sgt v2, v3
  v6 = or.i8 v4, v5
  br v6, b1, b2
b1:
  v7 = icmp.eq v0, v2
  v8 = icmp.ne v1, v3
  v9 = and.i8 v7, v8
  br v9, b3, b4
b2:
  v10 = iconst.i64 11
  ret v10
b3:
  v11 = iconst.i64 22
  ret v11
b4:
  v12 = iconst.i64 33
  ret v12
)";
    let cases: [[u64; 4]; 5] = [
        [1, 5, 1, 9], // or T (v4=T), and T (v7=T, v8=T) -> 22
        [1, 5, 1, 5], // or T (v4=T), and F (v8=F) -> 33
        [9, 5, 9, 1], // or T (v5=T), and T (v7=T, v8=T) -> 22
        [9, 5, 2, 1], // or T (v5=T), and F (v7=F) -> 33
        [9, 5, 1, 5], // or F -> 11
    ];
    for c in 0..5usize {
        let _ = check_mir_both_abis(src, "brconj", cases[c][0..4]);
    }
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let s_fn = p.find_symbol("brconj");
    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(s_fn, false), "brconj emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "brconj");
        let mut at: usize = 0;
        let mut setccs: u32 = 0;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            if line.as_str().starts_with("set") {
                setccs += 1;
            }
            at += len;
        }
        assert(setccs == 0, format("expected 0 setcc with FOLD_BRCONJ (got {}, win={})", setccs, win).as_str());
    }
}

@test
fn mir_simd_v16i8_pcmpeqb_pmovmskb_swiss() {
    // Verify Swiss-table `v16i8` `O_VCMP` EQ (`pcmpeqb`) and `O_VOP` `cmp_eq`/`cmp_ne` (`pcmpeqb` + `pmovmskb`)
    // lower cleanly through `x64mir` + `greedy_ra` + `x64asm` decode on both SysV and Win64.
    let src = M"(lir ptr 8
sym @swiss fn local
fn @swiss
  sig (ptr, i8, ptr) -> i32
b0(v0: ptr, v1: i8, v2: ptr):
  v3 = load.v16i8 v0 align 0
  v4 = splat.v16i8 v1
  v5 = vcmp.eq.v16i8 v3, v4
  store v5, v2 align 0
  v6 = vop.eq.i16 (v3, v4)
  v7 = vop.ne.i16 (v3, v4)
  v8 = zext.i32 v6
  v9 = zext.i32 v7
  v10 = shl.i32 v9, v8
  v11 = xor.i32 v8, v10
  ret v11
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let sym = p.find_symbol("swiss");
    for w in 0..2u32 {
        let win = w != 0;
        let _ = compile_fn_mir(&p, sym, win);
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(sym, false), "swiss emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "swiss");
        let mut at: usize = 0;
        let mut has_pcmpeqb = false;
        let mut has_pmovmskb = false;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            if line.as_str().contains("pcmpeqb") {
                has_pcmpeqb = true;
            }
            if line.as_str().contains("pmovmskb") {
                has_pmovmskb = true;
            }
            at += len;
        }
        assert(has_pcmpeqb && has_pmovmskb, format("expected pcmpeqb + pmovmskb (win={})", win).as_str());
    }
}

@test
fn mir_greedy_ra_loop_region_cold_call_split() {
    // High CSR pressure with a natural loop containing back-to-back cold calls (regression for
    // `pending_reload` between consecutive calls in Step C.1b); verify `gra::verify`, `x64asm` decode,
    // and semantic equivalence vs `lir::eval` on both SysV and Win64.
    let src = M"(lir ptr 8
sym @cold_bump fn local
fn @cold_bump
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = xor.i64 v0, v1
  v3 = iconst.i64 3
  v4 = add.i64 v2, v3
  ret v4
sym @loop_split fn local
fn @loop_split
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = add.i64 v0, v1
  v5 = sub.i64 v0, v2
  v6 = xor.i64 v1, v3
  v7 = add.i64 v2, v3
  v8 = xor.i64 v4, v5
  v9 = add.i64 v6, v7
  v10 = sub.i64 v8, v9
  v11 = add.i64 v4, v7
  v12 = xor.i64 v5, v6
  v13 = iconst.i64 0
  jmp b1(v13, v0)
b1(v14: i64, v15: i64):
  v16 = icmp.slt v14, v1
  br v16, b2, b5
b2:
  v17 = add.i64 v15, v4
  v18 = xor.i64 v17, v5
  v19 = add.i64 v18, v6
  v20 = sub.i64 v19, v7
  v21 = xor.i64 v20, v8
  v22 = add.i64 v21, v9
  v23 = sub.i64 v22, v10
  v24 = xor.i64 v23, v11
  v25 = add.i64 v24, v12
  v26 = iconst.i64 3
  v27 = and.i64 v14, v26
  v28 = icmp.eq v27, v26
  br v28, b3, b4(v25)
b3:
  v29 = call.i64 @cold_bump(v25, v14) : (i64, i64) -> i64
  v30 = call.i64 @cold_bump(v29, v2) : (i64, i64) -> i64
  v31 = xor.i64 v30, v4
  jmp b4(v31)
b4(v32: i64):
  v33 = iconst.i64 1
  v34 = add.i64 v14, v33
  jmp b1(v34, v32)
b5:
  v35 = add.i64 v15, v4
  v36 = xor.i64 v35, v5
  v37 = add.i64 v36, v6
  v38 = sub.i64 v37, v7
  v39 = xor.i64 v38, v8
  v40 = add.i64 v39, v9
  v41 = sub.i64 v40, v10
  v42 = xor.i64 v41, v11
  v43 = add.i64 v42, v12
  ret v43
)";
    let args: [u64; 4] = [7, 10, 19, 31];
    let _ = check_mir_both_abis(src, "loop_split", args[0..4]);
}

@test
fn mir_post_ra_live_out_load_fold_and_stack_param_remat() {
    // 1. Inter-block `live_out` folds `MI_LOAD + MI_CMP_RI/MI_TEST_RI/MI_ALU_RR` across a block-ending
    // branch when the loaded register is dead in all successors.
    let fold_src = M"(lir ptr 8
sym @load_fold fn local
fn @load_fold
  sig (ptr, i64) -> i64
b0(v0: ptr, v1: i64):
  v2 = load.i64 v0 align 3
  v3 = iconst.i64 42
  v4 = icmp.eq v2, v3
  br v4, b1, b2
b1:
  v5 = load.i64 v0+8 align 3
  v6 = add.i64 v1, v5
  ret v6
b2:
  v7 = load.i64 v0+16 align 3
  v8 = iconst.i64 4
  v9 = and.i64 v7, v8
  v10 = iconst.i64 0
  v11 = icmp.ne v9, v10
  br v11, b3, b4
b3:
  v12 = iconst.i64 100
  v13 = add.i64 v1, v12
  ret v13
b4:
  ret v1
)";
    let mut p = parse_and_verify(fold_src);
    p.tail = true;
    p.omit_fp = true;
    let sym = p.find_symbol("load_fold");
    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(sym, false), "load_fold emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "load_fold");
        let mut at: usize = 0;
        let mut has_cmp_m = false;
        let mut has_test_m = false;
        let mut has_add_m = false;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            let s = line.as_str();
            if s.starts_with("cmp") && s.find("(") >= 0 {
                has_cmp_m = true;
            }
            if s.starts_with("test") && s.find("(") >= 0 {
                has_test_m = true;
            }
            if s.starts_with("add") && s.find("(") >= 0 {
                has_add_m = true;
            }
            at += len;
        }
        assert(has_cmp_m, format("expected memory-folded cmp across branch (win={})", win).as_str());
        assert(has_test_m, format("expected memory-folded test across branch (win={})", win).as_str());
        assert(has_add_m, format("expected memory-folded add (win={})", win).as_str());
    }

    // 2. Scalar stack-param rematerialization (`MEM_FB` + `MIF_REMAT`) under high pressure across calls
    // preserves exact values on both SysV (8 args: 2 on stack) and Win64 (8 args: 4 on stack).
    let remat_src = M"(lir ptr 8
sym @bump fn local
fn @bump
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 5
  v2 = add.i64 v0, v1
  ret v2
sym @stk_remat fn local
fn @stk_remat
  sig (i64, i64, i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64):
  v8 = call.i64 @bump(v0) : (i64) -> i64
  v9 = add.i64 v8, v1
  v10 = xor.i64 v9, v2
  v11 = add.i64 v10, v3
  v12 = sub.i64 v11, v4
  v13 = xor.i64 v12, v5
  v14 = add.i64 v13, v6
  v15 = add.i64 v14, v7
  v16 = call.i64 @bump(v15) : (i64) -> i64
  v17 = add.i64 v16, v6
  v18 = xor.i64 v17, v7
  ret v18
)";
    let args: [u64; 8] = [11, 22, 33, 44, 55, 66, 77, 88];
    let _ = check_mir_both_abis(remat_src, "stk_remat", args[0..8]);
}

@test
fn mir_avx2_mem_stubs_decode_cleanly() {
    // Verify AVX2 `ensure_mem_stub` (`cpu.vector == 32`) emits valid VEX 256-bit `vpxor`/`vpbroadcastb`/
    // `vmovdqu`/`vzeroupper` sequences for all 4 stubs on both SysV and Win64.
    let src = M"(lir ptr 8
sym @mem_ops fn local
fn @mem_ops
  sig (ptr, ptr, i8, i64) -> void
b0(v0: ptr, v1: ptr, v2: i8, v3: i64):
  v4 = iconst.i8 0
  memset v0, v4, v3
  memset v0, v2, v3
  memcpy v0, v1, v3
  memcpy.overlap v0, v1, v3
  ret
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    p.cpu.vector = 32;
    let sym = p.find_symbol("mem_ops");
    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(sym, false), "mem_ops emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        let mut vzerouppers: u32 = 0;
        let mut has_vpxor = false;
        let mut has_vbroadcast = false;
        let mut vmovdqu_256: u32 = 0;
        for k in 0..code.len() {
            // `vzeroupper`: C5 F8 77
            if k + 2 < code.len() && code[k] == 0xC5u8 && code[k + 1] == 0xF8u8 && code[k + 2] == 0x77u8 {
                vzerouppers += 1;
            }
            // `vpxor ymm0, ymm0, ymm0`: C5 FD EF C0
            if k + 3 < code.len() && code[k] == 0xC5u8 && code[k + 1] == 0xFDu8 && code[k + 2] == 0xEFu8 && code[k + 3] == 0xC0u8 {
                has_vpxor = true;
            }
            // `vpbroadcastb ymm0, xmm0`: C4 E2 7D 78 C0
            if k + 4 < code.len() && code[k] == 0xC4u8 && code[k + 1] == 0xE2u8 && code[k + 2] == 0x7Du8 && code[k + 3] == 0x78u8 && code[k + 4] == 0xC0u8 {
                has_vbroadcast = true;
            }
            // `vmovdqu ymm, m256` / `m256, ymm`: C5 FE 6F / C5 FE 7F (or C4 C1 7E ...)
            if k + 2 < code.len() && code[k] == 0xC5u8 && code[k + 1] == 0xFEu8 && (code[k + 2] == 0x6Fu8 || code[k + 2] == 0x7Fu8) {
                vmovdqu_256 += 1;
            }
        }
        assert(has_vpxor, format("expected vpxor ymm0, ymm0, ymm0 in AVX2 mset0 (win={})", win).as_str());
        assert(has_vbroadcast, format("expected vpbroadcastb ymm0, xmm0 in AVX2 mset (win={})", win).as_str());
        assert(vzerouppers >= 8, format("expected AVX2 vzeroupper returns (got {}, win={})", vzerouppers, win).as_str());
        assert(
            vmovdqu_256 >= 20,
            format("expected AVX2 256-bit vmovdqu ops (got {}, win={})", vmovdqu_256, win).as_str(),
        );
    }
}

@test
fn mir_i128_pairs_and_setcc_flag_reuse() {
    // 1. Verify T_I128 pair lowering (entry param, wconst, zext/sext, shl/lshr 64, or/xor, trunc,
    // select, load/store, udiv/srem, call, ret) is eligible and emits clean x64mir on SysV & Win64.
    let i128_src = M"(lir ptr 8
sym @id128 fn local
fn @id128
  sig (i128) -> i128
b0(v0: i128):
  v1 = wconst.i128 0x40, 0x0
  v2 = lshr.i128 v0, v1
  v3 = trunc.i64 v0
  v4 = trunc.i64 v2
  v5 = zext.i128 v3
  v6 = zext.i128 v4
  v7 = shl.i128 v6, v1
  v8 = or.i128 v7, v5
  ret v8
sym @use128 fn local
fn @use128
  sig (i128, ptr, i64) -> i64
b0(v0: i128, v1: ptr, v2: i64):
  v3 = call.i128 @id128(v0) : (i128) -> i128
  v4 = load.i128 v1 align 4
  v5 = iconst.i64 0
  v6 = icmp.ne v2, v5
  v7 = select.i128 v6, v3, v4
  v8 = udiv.i128 v7, v4
  store v8, v1 align 4
  v9 = trunc.i64 v8
  ret v9
)";
    let mut p = parse_and_verify(i128_src);
    p.tail = true;
    p.omit_fp = true;
    let s_id = p.find_symbol("id128");
    let s_use = p.find_symbol("use128");
    for w in 0..2u32 {
        let win = w != 0;
        let _ = compile_fn_mir(&p, s_id, win);
        let _ = compile_fn_mir(&p, s_use, win);
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(s_id, false), "id128 emission failed");
        assert(g.func(s_use, false), "use128 emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "i128_pairs");
    }

    // 2. Verify Pass 2 `MI_SETCC` flag reuse eliminates redundant `testb %r, %r` after storing a
    // bool computed by `setcc`, reusing EFLAGS directly for the conditional branch.
    let setcc_src = M"(lir ptr 8
sym @setcc_reuse fn local
fn @setcc_reuse
  sig (i64, ptr) -> i64
b0(v0: i64, v1: ptr):
  v2 = iconst.i64 2
  v3 = icmp.eq v0, v2
  store v3, v1 align 0
  br v3, b1, b2
b1:
  v4 = iconst.i64 11
  ret v4
b2:
  v5 = iconst.i64 22
  ret v5
)";
    let mut p2 = parse_and_verify(setcc_src);
    p2.tail = true;
    p2.omit_fp = true;
    let s_sc = p2.find_symbol("setcc_reuse");
    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p2, &mut obj, win);
        assert(g.func(s_sc, false), "setcc_reuse emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "setcc_reuse");
        let mut at: usize = 0;
        let mut tests: u32 = 0;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            if line.as_str().starts_with("test") {
                tests += 1;
            }
            at += len;
        }
        assert(tests == 0, format("expected 0 redundant test after setcc+store (got {}, win={})", tests, win).as_str());
    }
}

@test
fn mir_ret_direct_option_sroa_and_shift_flag_reuse() {
    // 1. Verify generalized `ret_direct` SROA for padded/sub-field `Option<u64>`, `Option<u32>`,
    // and `(u32, i64)` returns: matches `lir::eval` across Some/None branches on both SysV and
    // Win64, and avoids any stack buffer / partial store-to-load forwarding in the callees.
    let opt_src = M"(lir ptr 8
sym @mk_opt64 fn local
sym @mk_opt32 fn local
sym @mk_pair32_64 fn local
sym @opt_driver fn global
fn @mk_opt64
  layout l0 size 16 align 3 [0 i8, 8 i64]
  sig (i64, i64) -> l0
b0(v0: i64, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = icmp.ne v0, v3
  br v4, b1, b2
b1:
  v5 = iconst.i8 1
  store v5, v2 align 0
  v6 = add.i64 v1, v0
  store v6, v2 +8 align 3
  ret
b2:
  v7 = iconst.i8 0
  store v7, v2 align 0
  ret
fn @mk_opt32
  layout l0 size 8 align 2 [0 i8, 4 i32]
  sig (i64, i32) -> l0
b0(v0: i64, v1: i32, v2: ptr):
  v3 = iconst.i64 0
  v4 = icmp.ne v0, v3
  br v4, b1, b2
b1:
  v5 = iconst.i8 1
  store v5, v2 align 0
  v6 = iconst.i32 7
  v7 = add.i32 v1, v6
  store v7, v2 +4 align 2
  ret
b2:
  v8 = iconst.i8 0
  store v8, v2 align 0
  ret
fn @mk_pair32_64
  layout l0 size 16 align 3 [0 i32, 8 i64]
  sig (i32, i64) -> l0
b0(v0: i32, v1: i64, v2: ptr):
  store v0, v2 align 2
  store v1, v2 +8 align 3
  ret
fn @opt_driver
  layout l0 size 16 align 3 [0 i8, 8 i64]
  layout l1 size 8 align 2 [0 i8, 4 i32]
  layout l2 size 16 align 3 [0 i32, 8 i64]
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 8 align 2
  slot s2 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  call @mk_opt64(v0, v1, v2) : (i64, i64) -> l0
  v3 = load.i8 v2 align 0
  v4 = zext.i64 v3
  v5 = load.i64 v2 +8 align 3
  v6 = slotaddr s1
  v7 = trunc.i32 v1
  call @mk_opt32(v0, v7, v6) : (i64, i32) -> l1
  v8 = load.i8 v6 align 0
  v9 = zext.i64 v8
  v10 = load.i32 v6 +4 align 2
  v11 = zext.i64 v10
  v12 = slotaddr s2
  call @mk_pair32_64(v7, v1, v12) : (i32, i64) -> l2
  v13 = load.i32 v12 align 2
  v14 = zext.i64 v13
  v15 = load.i64 v12 +8 align 3
  v16 = add.i64 v4, v5
  v17 = add.i64 v16, v9
  v18 = add.i64 v17, v11
  v19 = add.i64 v18, v14
  v20 = add.i64 v19, v15
  ret v20
)";
    let cases: [[u64; 2]; 3] = [[1, 0x123456789ABCDEF0u64], [0, 0xCAFEBABEu64], [42, 0xFFFFFFFFu64]];
    for c in 0..3usize {
        let _ = check_mir_both_abis(opt_src, "opt_driver", cases[c][0..2]);
    }
    let mut p = parse_and_verify(opt_src);
    p.tail = true;
    p.omit_fp = true;
    let syms = [p.find_symbol("mk_opt64"), p.find_symbol("mk_opt32"), p.find_symbol("mk_pair32_64")];
    for w in 0..2u32 {
        let win = w != 0;
        for si in 0..3usize {
            let mut obj = ob::Obj::new();
            let mut g = x64gen::Gen::new(&p, &mut obj, win);
            assert(g.func(syms[si], false), "opt ret_direct emission failed");
            let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
            verify_x64asm_decode(code, "opt_ret_direct");
            let mut at: usize = 0;
            let mut rsp_ops: u32 = 0;
            let mut line = String::new();
            while at < code.len() {
                line.clear();
                let len = xa::disassemble(code, at, &mut line) as usize;
                assert(len > 0, "disassemble failed");
                if line.as_str().contains("%rsp") {
                    rsp_ops += 1;
                }
                at += len;
            }
            assert(
                rsp_ops == 0,
                format("expected 0 stack ops with Option ret_direct SROA (got {}, si={}, win={})", rsp_ops, si, win).as_str(),
            );
        }
    }

    // 2. Verify Pass 2 `MI_SHIFT_RI` flag reuse eliminates redundant `testq %r, %r` after
    // `shrq $32, %r` before a zero/non-zero conditional branch.
    let shift_src = M"(lir ptr 8
sym @shr_nz fn local
fn @shr_nz
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 32
  v2 = lshr.i64 v0, v1
  v3 = iconst.i64 0
  v4 = icmp.ne v2, v3
  br v4, b1, b2
b1:
  v5 = iconst.i64 1
  ret v5
b2:
  v6 = iconst.i64 0
  ret v6
)";
    let scases: [[u64; 1]; 3] = [[0], [0xFFFFFFFFu64], [0x100000000u64]];
    for c in 0..3usize {
        let _ = check_mir_both_abis(shift_src, "shr_nz", scases[c][0..1]);
    }
    let mut p2 = parse_and_verify(shift_src);
    p2.tail = true;
    p2.omit_fp = true;
    let s_sh = p2.find_symbol("shr_nz");
    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p2, &mut obj, win);
        assert(g.func(s_sh, false), "shr_nz emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "shr_nz");
        let mut at: usize = 0;
        let mut tests: u32 = 0;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            if line.as_str().starts_with("test") {
                tests += 1;
            }
            at += len;
        }
        assert(tests == 0, format("expected 0 redundant test after shrq $32 (got {}, win={})", tests, win).as_str());
    }
}

@test
fn mir_simd_128_int_ops_and_reductions() {
    // Verify 128-bit XMM integer SIMD ops (bitwise, add/sub, const shift, vcmp, vsel,
    // SIMD_CMP_*, SIMD_MIN/MAX, SIMD_REDUCE_OR/AND/XOR/ADD/MIN/MAX across i8/i16/i32/i64)
    // lower cleanly through `x64mir` + `greedy_ra` + `x64asm` decode on both SysV and Win64.
    let src = M"(lir ptr 8
sym @simd128 fn local
fn @simd128
  sig (ptr, ptr, ptr) -> i64
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v4i32 v0 align 0
  v4 = load.v4i32 v1 align 0
  v5 = add.v4i32 v3, v4
  v6 = sub.v4i32 v5, v4
  v7 = xor.v4i32 v6, v3
  v8 = or.v4i32 v7, v4
  v9 = and.v4i32 v8, v3
  v10 = not.v4i32 v9
  v11 = iconst.i32 3
  v12 = splat.v4i32 v11
  v13 = shl.v4i32 v10, v12
  v14 = ashr.v4i32 v13, v12
  v15 = vcmp.ult.v4i32 v14, v4
  v16 = vsel.v4i32 v15, v3, v4
  v17 = vop.min.s.v4i32 (v16, v4)
  v18 = vop.max.v4i32 (v17, v3)
  store v18, v2 align 0
  v19 = vop.reduce_or.i32 (v18)
  v20 = vop.reduce_max.i32 (v18)
  v21 = vop.reduce_add.i32 (v18)
  v22 = vop.lt.s.i8 (v3, v4)
  v23 = load.v2i64 v0 align 0
  v24 = load.v2i64 v1 align 0
  v25 = vcmp.eq.v2i64 v23, v24
  v26 = vop.reduce_min.s.i64 (v25)
  v27 = zext.i64 v19
  v28 = zext.i64 v20
  v29 = zext.i64 v21
  v30 = zext.i64 v22
  v31 = xor.i64 v26, v27
  v32 = xor.i64 v31, v28
  v33 = xor.i64 v32, v29
  v34 = xor.i64 v33, v30
  ret v34
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let sym = p.find_symbol("simd128");
    for w in 0..2u32 {
        let win = w != 0;
        let _ = compile_fn_mir(&p, sym, win);
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(sym, false), "simd128 emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "simd128");
    }
}

@test
fn mir_cross_block_res_sroa_option_and_overlap_memmove() {
    // 1. Verify cross-block `res_sroa` elides the `Option<u64>` and `Option<u32>` call-result
    // stack slots even when tag is checked in b0 and payload is loaded in a dominated b1 block.
    let src = M"(lir ptr 8
sym @ret_opt64 fn local
sym @ret_opt32 fn local
sym @use_opts fn global
fn @ret_opt64
  layout l0 size 16 align 8 [0 i8, 8 i64]
  sig (i64, i64) -> l0
b0(v0: i64, v1: i64, v2: ptr):
  v3 = iconst.i64 0
  v4 = icmp.ne v0, v3
  br v4, b1, b2
b1:
  v5 = iconst.i8 1
  store v5, v2 align 0
  store v1, v2 +8 align 3
  ret
b2:
  v6 = iconst.i8 0
  store v6, v2 align 0
  ret
fn @ret_opt32
  layout l0 size 8 align 4 [0 i8, 4 i32]
  sig (i64, i32) -> l0
b0(v0: i64, v1: i32, v2: ptr):
  v3 = iconst.i64 0
  v4 = icmp.ne v0, v3
  br v4, b1, b2
b1:
  v5 = iconst.i8 1
  store v5, v2 align 0
  store v1, v2 +4 align 2
  ret
b2:
  v6 = iconst.i8 0
  store v6, v2 align 0
  ret
fn @use_opts
  layout l0 size 16 align 8 [0 i8, 8 i64]
  layout l1 size 8 align 4 [0 i8, 4 i32]
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
  slot s1 size 8 align 2
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  call @ret_opt64(v0, v1, v2) : (i64, i64) -> l0
  v3 = load.i8 v2 align 0
  v4 = iconst.i8 0
  v5 = icmp.ne v3, v4
  br v5, b1, b3
b1:
  v6 = load.i64 v2 +8 align 3
  v7 = slotaddr s1
  v8 = trunc.i32 v1
  call @ret_opt32(v0, v8, v7) : (i64, i32) -> l1
  v9 = load.i8 v7 align 0
  v10 = icmp.ne v9, v4
  br v10, b2, b3
b2:
  v11 = load.i32 v7 +4 align 2
  v12 = zext.i64 v11
  v13 = add.i64 v6, v12
  ret v13
b3:
  v14 = iconst.i64 99
  ret v14
)";
    let cases: [[u64; 2]; 3] = [[1, 0x1122334455667788u64], [0, 12345u64], [7, 0xCAFEBABEu64]];
    for c in 0..3usize {
        let _ = check_mir_both_abis(src, "use_opts", cases[c][0..2]);
    }
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let s_u = p.find_symbol("use_opts");
    // On SysV, `use_opts` has 0 stack slots and 0 stack accesses (only CSR push/pop if any).
    let mut obj = ob::Obj::new();
    let mut g = x64gen::Gen::new(&p, &mut obj, false);
    assert(g.func(s_u, false), "use_opts SysV emission failed");
    let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
    verify_x64asm_decode(code, "use_opts");
    let mut at: usize = 0;
    let mut mem_rsp: u32 = 0;
    let mut line = String::new();
    while at < code.len() {
        line.clear();
        let len = xa::disassemble(code, at, &mut line) as usize;
        assert(len > 0, "disassemble failed");
        if line.as_str().contains("(%rsp)") {
            mem_rsp += 1;
        }
        at += len;
    }
    assert(mem_rsp == 0, format("expected 0 (%rsp) ops with cross-block res_sroa (got {})", mem_rsp).as_str());

    // 2. Verify 40-byte overlapping `memcpy.overlap` inlines with 0 calls (`movdqu` + `movq` load-all-then-store-all).
    let mv_src = M"(lir ptr 8
sym @mv40 fn local
fn @mv40
  sig (ptr, ptr) -> void
b0(v0: ptr, v1: ptr):
  v2 = iconst.i64 40
  memcpy.overlap v0, v1, v2
  ret
)";
    let mut pm = parse_and_verify(mv_src);
    pm.tail = true;
    pm.omit_fp = true;
    let s_mv = pm.find_symbol("mv40");
    for w in 0..2u32 {
        let win = w != 0;
        let _ = compile_fn_mir(&pm, s_mv, win);
        let mut obj2 = ob::Obj::new();
        let mut g2 = x64gen::Gen::new(&pm, &mut obj2, win);
        assert(g2.func(s_mv, false), "mv40 emission failed");
        let code2 = obj2.secs[0].bytes[0..obj2.secs[0].bytes.len()];
        verify_x64asm_decode(code2, "mv40");
        let mut at2: usize = 0;
        let mut calls2: u32 = 0;
        while at2 < code2.len() {
            line.clear();
            let len = xa::disassemble(code2, at2, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            if line.as_str().starts_with("call") {
                calls2 += 1;
            }
            at2 += len;
        }
        assert(calls2 == 0, format("expected 0 calls for 40B overlap memcpy (got {}, win={})", calls2, win).as_str());
    }
}

@test
fn mir_pass2_adc_sbb_and_pass3_backward_copy_retarget() {
    // Verify Pass 2 `setb + add/sub -> adc/sbb $0` and Pass 3 backward copy-destination retargeting
    // preserve exact semantics against `lir::eval` on both SysV and Win64 and emit `adc`/`sbb`.
    let src = M"(lir ptr 8
sym @carry_step fn global
fn @carry_step
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 17
  v5 = xor.i64 v2, v4
  v6 = xor.i64 v3, v4
  v7 = icmp.ult v0, v1
  v8 = zext.i64 v7
  v9 = add.i64 v5, v8
  v10 = icmp.ult v1, v0
  v11 = zext.i64 v10
  v12 = sub.i64 v6, v11
  v13 = xor.i64 v9, v12
  ret v13
)";
    let cases: [[u64; 4]; 4] = [
        [3, 10, 100, 200],
        [10, 3, 100, 200],
        [7, 7, 100, 200],
        [0, 0xFFFFFFFFFFFFFFFFu64, 0xFFFFFFFFFFFFFFFFu64, 0],
    ];
    for c in 0..4usize {
        let _ = check_mir_both_abis(src, "carry_step", cases[c][0..4]);
    }
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let s_cs = p.find_symbol("carry_step");
    for w in 0..2u32 {
        let win = w != 0;
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(s_cs, false), "carry_step emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "carry_step");
        let mut at: usize = 0;
        let mut has_adc = false;
        let mut has_sbb = false;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            if line.as_str().starts_with("adc") {
                has_adc = true;
            }
            if line.as_str().starts_with("sbb") {
                has_sbb = true;
            }
            at += len;
        }
        assert(has_adc && has_sbb, format("expected adc and sbb (win={})", win).as_str());
    }
}

@test
fn mir_i128_add_sub_eq_and_tls_symaddr() {
    // Verify 128-bit `O_ADD`, `O_SUB`, `O_ICMP(eq/ne)` lower cleanly in `x64mir` with exact semantics
    // against `lir::eval` on both SysV and Win64, and TLS `O_SYMADDR` emits valid Win64/Linux local-exec code.
    let src = M"(lir ptr 8
sym @i128_arith fn global
fn @i128_arith
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = wconst.i128 0x40, 0x0
  v5 = zext.i128 v1
  v6 = shl.i128 v5, v4
  v7 = zext.i128 v0
  v8 = or.i128 v6, v7
  v9 = zext.i128 v3
  v10 = shl.i128 v9, v4
  v11 = zext.i128 v2
  v12 = or.i128 v10, v11
  v13 = add.i128 v8, v12
  v14 = sub.i128 v13, v12
  v15 = icmp.eq v14, v8
  v16 = icmp.ne v13, v8
  v17 = lshr.i128 v13, v4
  v18 = trunc.i64 v17
  v19 = trunc.i64 v13
  v20 = zext.i64 v15
  v21 = zext.i64 v16
  v22 = xor.i64 v18, v19
  v23 = add.i64 v22, v20
  v24 = add.i64 v23, v21
  ret v24
)";
    let cases: [[u64; 4]; 3] = [
        [0xFFFFFFFFFFFFFFFFu64, 1, 1, 2],
        [0x8000000000000000u64, 0, 0x8000000000000000u64, 0],
        [0x123456789ABCDEF0u64, 5, 0, 0],
    ];
    for c in 0..3usize {
        let _ = check_mir_both_abis(src, "i128_arith", cases[c][0..4]);
    }
    let tls_src = M"(lir ptr 8
sym @tl_var tls local
data @tl_var size 8 align 3 bytes 0000000000000000
sym @get_tls fn global
fn @get_tls
  sig () -> ptr
b0:
  v0 = symaddr @tl_var
  ret v0
)";
    let mut pt = parse_and_verify(tls_src);
    pt.tail = true;
    pt.omit_fp = true;
    let s_tls = pt.find_symbol("get_tls");
    for w in 0..2u32 {
        let win = w != 0;
        let _ = compile_fn_mir(&pt, s_tls, win);
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&pt, &mut obj, win);
        assert(g.func(s_tls, false), "get_tls emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "get_tls");
    }
}

@test
fn mir_vinsert_vextract_128b() {
    // Verify 128-bit integer XMM `O_VINSERT` (`pinsrb/w/d/q`) and `O_VEXTRACT` (`pextrb/w/d/q`,
    // `movd/q`, `pshufd+movd/q`) lower cleanly in `x64mir` under both SSE4.1/AVX2 and baseline SSE2.
    let src_sse41 = M"(lir ptr 8
sym @vlanes fn global
fn @vlanes
  sig (i8, i16, i32, i64) -> i64
b0(v0: i8, v1: i16, v2: i32, v3: i64):
  v4 = wconst.v16i8 0x0, 0x0
  v5 = vinsert.3.v16i8 v4, v0
  v6 = vextract.3.i8 v5
  v7 = wconst.v8i16 0x0, 0x0
  v8 = vinsert.5.v8i16 v7, v1
  v9 = vextract.5.i16 v8
  v10 = wconst.v4i32 0x0, 0x0
  v11 = vinsert.2.v4i32 v10, v2
  v12 = vextract.2.i32 v11
  v13 = wconst.v2i64 0x0, 0x0
  v14 = vinsert.1.v2i64 v13, v3
  v15 = vextract.1.i64 v14
  v16 = zext.i64 v6
  v17 = zext.i64 v9
  v18 = zext.i64 v12
  v19 = add.i64 v16, v17
  v20 = add.i64 v19, v18
  v21 = add.i64 v20, v15
  ret v21
)";
    let mut p = parse_and_verify(src_sse41);
    p.tail = true;
    p.omit_fp = true;
    p.cpu.sse41 = true;
    let s_fn = p.find_symbol("vlanes");
    for mode in 0..2u32 {
        p.cpu.vector = if mode == 1 {
            32
        } else {
            16
        };
        for w in 0..2u32 {
            let win = w != 0;
            let _ = compile_fn_mir(&p, s_fn, win);
            let mut obj = ob::Obj::new();
            let mut g = x64gen::Gen::new(&p, &mut obj, win);
            assert(g.func(s_fn, false), "vlanes emission failed");
            let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
            verify_x64asm_decode(code, "vlanes");
        }
    }
    let src_sse2 = M"(lir ptr 8
sym @vlanes_sse2 fn global
fn @vlanes_sse2
  sig (i16, ptr) -> i64
b0(v0: i16, v1: ptr):
  v2 = wconst.v8i16 0x0, 0x0
  v3 = vinsert.4.v8i16 v2, v0
  v4 = vextract.4.i16 v3
  v5 = load.v4i32 v1 align 4
  v6 = vextract.3.i32 v5
  v7 = zext.i64 v4
  v8 = zext.i64 v6
  v9 = add.i64 v7, v8
  ret v9
)";
    let mut p2 = parse_and_verify(src_sse2);
    p2.tail = true;
    p2.omit_fp = true;
    let s2 = p2.find_symbol("vlanes_sse2");
    for w in 0..2u32 {
        let win = w != 0;
        let _ = compile_fn_mir(&p2, s2, win);
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p2, &mut obj, win);
        assert(g.func(s2, false), "vlanes_sse2 emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "vlanes_sse2");
    }
}

@test
fn mir_vec32_load_store_wconst_splat_select() {
    // Verify 32-byte vectors (`v4i64`) lower cleanly via paired 16B XMM virtual registers in `x64mir`
    // for `O_LOAD`, `O_STORE`, `O_WCONST`, `O_SPLAT`, `O_SELECT`, and block parameters.
    let src = M"(lir ptr 8
sym @vec32_ops fn global
fn @vec32_ops
  sig (ptr, ptr, i32) -> void
b0(v0: ptr, v1: ptr, v2: i32):
  v3 = load.v4i64 v0 align 8
  v4 = wconst.v4i64 0x1, 0x2, 0x3, 0x4
  v5 = iconst.i32 0
  v6 = icmp.ne v2, v5
  v7 = select.v4i64 v6, v3, v4
  jmp b1(v7)
b1(v8: v4i64):
  v9 = vextract.2.i64 v8
  v10 = add.i64 v9, v9
  v11 = vinsert.3.v4i64 v8, v10
  v12 = vextract.3.i64 v11
  v13 = vinsert.1.v4i64 v11, v12
  store v13, v1 align 8
  ret
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    p.cpu.sse41 = true;
    p.cpu.vector = 32;
    let s_fn = p.find_symbol("vec32_ops");
    for w in 0..2u32 {
        let win = w != 0;
        let _ = compile_fn_mir(&p, s_fn, win);
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(s_fn, false), "vec32_ops emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "vec32_ops");
    }
}

@test
fn mir_shrink_rejects_after_to_warm_csr_clobber() {
    // Regression for Linux x86-64 hang: on SysV (`win=false`), `shrinkable()` allows an `after`
    // block to jump back to a `warm` block (emitting a `f.leave` CSR-restore stub). Because
    // `greedy_ra` can hold a value in a CSR across `after -> warm -> after`, `x64mir_emit` must
    // disable shrink-wrapping whenever any `after` block branches back to a non-exit `warm` block.
    let src = M"(lir ptr 8
sym @ext_fn fn global
sym @after_to_warm fn global
fn @after_to_warm
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = icmp.eq v0, v3
  br v4, b1(v1), b4
b1(v5: i64):
  v6 = add.i64 v5, v2
  v7 = icmp.slt v6, v3
  br v7, b2, b3
b2:
  v8 = sub.i64 v3, v6
  ret v8
b3:
  ret v6
b4:
  v9 = call.i64 @ext_fn(v0, v1) : (i64, i64) -> i64
  v10 = add.i64 v9, v2
  jmp b1(v10)
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let s_fn = p.find_symbol("after_to_warm");
    let mut obj = ob::Obj::new();
    let mut g = x64gen::Gen::new(&p, &mut obj, false);
    assert(g.func(s_fn, false), "after_to_warm emission failed");
    let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
    verify_x64asm_decode(code, "after_to_warm");
    // Entry must NOT have shrink-wrapped `f.leave` CSR-clobbering; when CSRs are used, prologue
    // pushes must appear at function entry (offset 0) before the initial branch.
    let mut at: usize = 0;
    let mut saw_push = false;
    let mut saw_jcc = false;
    let mut push_after_jcc = false;
    let mut line = String::new();
    while at < code.len() {
        line.clear();
        let len = xa::disassemble(code, at, &mut line) as usize;
        assert(len > 0, "disassemble failed");
        let s = line.as_str();
        if s.starts_with("push") {
            saw_push = true;
            if saw_jcc {
                push_after_jcc = true;
            }
        } else if s.starts_with("j") && !s.starts_with("jmp") {
            saw_jcc = true;
        }
        at += len;
    }
    assert(saw_push, "expected CSR pushes in after_to_warm");
    assert(!push_after_jcc, "x64mir must not shrink-wrap when an after block jumps back to warm");
}

@test
fn mir_pass29_loop_latch_copy_retarget_and_gep_lea2() {
    // Exercises Pass 2.9 (retarget load/producer through copy + trailing read-only cmp into loop phi)
    // and 2-LEA GEP scaling (`scale = 24` -> `lea (i,i,2) + lea (base,t,8)` with zero `imul`).
    let src = M"(lir ptr 8
sym @probe_chain fn global
fn @probe_chain
  sig (ptr, i64, i32) -> i64
b0(v0: ptr, v1: i64, v2: i32):
  v3 = iconst.i32 -1
  v4 = icmp.ne v2, v3
  br v4, b1(v2), b4
b1(v5: i32):
  v6 = zext.i64 v5
  v7 = ptradd v0, v6 * 24
  v8 = load.i64 v7 align 8
  v9 = icmp.eq v8, v1
  br v9, b2, b3
b2:
  v10 = load.i64 v7 +8 align 8
  ret v10
b3:
  v11 = load.i32 v7 +16 align 4
  v12 = icmp.ne v11, v3
  br v12, b1(v11), b4
b4:
  v13 = iconst.i64 0
  ret v13
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let s_fn = p.find_symbol("probe_chain");
    for w in 0..2u32 {
        let win = w != 0;
        let _ = compile_fn_mir(&p, s_fn, win);
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(s_fn, false), "probe_chain emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "probe_chain");
        let mut at: usize = 0;
        let mut has_imul = false;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            if line.as_str().starts_with("imul") {
                has_imul = true;
            }
            at += len;
        }
        assert(!has_imul, "scale-24 GEP should lower via 2 LEAs without imul");
    }
}

@test
fn mir_i128_ordered_icmp_mul_shifts_neg_not_and_ovf() {
    // Exercises ALL ordered 128-bit O_ICMP conditions (reg-reg + small wconst), O_MUL (general,
    // sext*sext widening, zext*zext widening), O_NEG, O_NOT, const & variable O_SHL/O_LSHR/O_ASHR,
    // and O_ADDO/O_SUBO (signed & unsigned) against `lir::eval` on both SysV and Win64.
    let src_cmp = M"(lir ptr 8
sym @i128_cmp_all fn global
fn @i128_cmp_all
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = wconst.i128 0x40, 0x0
  v5 = zext.i128 v1
  v6 = shl.i128 v5, v4
  v7 = zext.i128 v0
  v8 = or.i128 v6, v7
  v9 = zext.i128 v3
  v10 = shl.i128 v9, v4
  v11 = zext.i128 v2
  v12 = or.i128 v10, v11
  v13 = icmp.eq v8, v12
  v14 = icmp.ne v8, v12
  v15 = icmp.slt v8, v12
  v16 = icmp.sle v8, v12
  v17 = icmp.sgt v8, v12
  v18 = icmp.sge v8, v12
  v19 = icmp.ult v8, v12
  v20 = icmp.ule v8, v12
  v21 = icmp.ugt v8, v12
  v22 = icmp.uge v8, v12
  v23 = wconst.i128 0x0, 0x0
  v24 = icmp.eq v8, v23
  v25 = icmp.slt v8, v23
  v26 = wconst.i128 0xfffffffffffffffb, 0xffffffffffffffff
  v27 = icmp.sge v8, v26
  v28 = zext.i64 v13
  v29 = zext.i64 v14
  v30 = zext.i64 v15
  v31 = zext.i64 v16
  v32 = zext.i64 v17
  v33 = zext.i64 v18
  v34 = zext.i64 v19
  v35 = zext.i64 v20
  v36 = zext.i64 v21
  v37 = zext.i64 v22
  v38 = zext.i64 v24
  v39 = zext.i64 v25
  v40 = zext.i64 v27
  v41 = iconst.i64 1
  v42 = shl.i64 v29, v41
  v43 = or.i64 v28, v42
  v44 = iconst.i64 2
  v45 = shl.i64 v30, v44
  v46 = or.i64 v43, v45
  v47 = iconst.i64 3
  v48 = shl.i64 v31, v47
  v49 = or.i64 v46, v48
  v50 = iconst.i64 4
  v51 = shl.i64 v32, v50
  v52 = or.i64 v49, v51
  v53 = iconst.i64 5
  v54 = shl.i64 v33, v53
  v55 = or.i64 v52, v54
  v56 = iconst.i64 6
  v57 = shl.i64 v34, v56
  v58 = or.i64 v55, v57
  v59 = iconst.i64 7
  v60 = shl.i64 v35, v59
  v61 = or.i64 v58, v60
  v62 = iconst.i64 8
  v63 = shl.i64 v36, v62
  v64 = or.i64 v61, v63
  v65 = iconst.i64 9
  v66 = shl.i64 v37, v65
  v67 = or.i64 v64, v66
  v68 = iconst.i64 10
  v69 = shl.i64 v38, v68
  v70 = or.i64 v67, v69
  v71 = iconst.i64 11
  v72 = shl.i64 v39, v71
  v73 = or.i64 v70, v72
  v74 = iconst.i64 12
  v75 = shl.i64 v40, v74
  v76 = or.i64 v73, v75
  ret v76
)";
    let cmp_cases: [[u64; 4]; 8] = [
        [0, 0, 0, 0],
        [0xFFFFFFFFFFFFFFFFu64, 0, 0, 1],
        [0, 0x8000000000000000u64, 0xFFFFFFFFFFFFFFFFu64, 0x7FFFFFFFFFFFFFFFu64],
        [0xFFFFFFFFFFFFFFFBu64, 0xFFFFFFFFFFFFFFFFu64, 0xFFFFFFFFFFFFFFFCu64, 0xFFFFFFFFFFFFFFFFu64],
        [1, 0x8000000000000000u64, 0, 0x8000000000000000u64],
        [0, 0, 0xFFFFFFFFFFFFFFFFu64, 0xFFFFFFFFFFFFFFFFu64],
        [42, 7, 42, 7],
        [41, 7, 42, 7],
    ];
    for c in 0..8usize {
        let _ = check_mir_both_abis(src_cmp, "i128_cmp_all", cmp_cases[c][0..4]);
    }

    let src_ops = M"(lir ptr 8
sym @i128_mul_neg_sh fn global
fn @i128_mul_neg_sh
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = wconst.i128 0x40, 0x0
  v5 = zext.i128 v1
  v6 = shl.i128 v5, v4
  v7 = zext.i128 v0
  v8 = or.i128 v6, v7
  v9 = zext.i128 v3
  v10 = shl.i128 v9, v4
  v11 = zext.i128 v2
  v12 = or.i128 v10, v11
  v13 = mul.i128 v8, v12
  v14 = sext.i128 v0
  v15 = sext.i128 v2
  v16 = mul.i128 v14, v15
  v17 = mul.i128 v7, v11
  v18 = neg.i128 v8
  v19 = not.i128 v12
  v20 = wconst.i128 0x13, 0x0
  v21 = shl.i128 v13, v20
  v22 = lshr.i128 v16, v20
  v23 = ashr.i128 v18, v20
  v24 = wconst.i128 0x45, 0x0
  v25 = shl.i128 v17, v24
  v26 = lshr.i128 v19, v24
  v27 = ashr.i128 v18, v24
  v28 = shl.i128 v8, v11
  v29 = lshr.i128 v8, v11
  v30 = ashr.i128 v8, v11
  v31 = xor.i128 v21, v22
  v32 = xor.i128 v31, v23
  v33 = xor.i128 v32, v25
  v34 = xor.i128 v33, v26
  v35 = xor.i128 v34, v27
  v36 = xor.i128 v35, v28
  v37 = xor.i128 v36, v29
  v38 = xor.i128 v37, v30
  v39 = lshr.i128 v38, v4
  v40 = trunc.i64 v39
  v41 = trunc.i64 v38
  v42 = xor.i64 v40, v41
  ret v42
)";
    let op_cases: [[u64; 4]; 7] = [
        [0, 0, 0, 0],
        [1, 0, 1, 0],
        [0xFFFFFFFFFFFFFFFFu64, 0xFFFFFFFFFFFFFFFFu64, 63, 2],
        [0x8000000000000000u64, 0x8000000000000000u64, 64, 0xFFFFFFFFFFFFFFFDu64],
        [0x123456789ABCDEF0u64, 0xFEDCBA9876543210u64, 65, 5],
        [0xDEADBEEFCAFEBABEu64, 0x8000000000000001u64, 127, 0x7FFFFFFFFFFFFFFFu64],
        [0x7FFFFFFFFFFFFFFFu64, 0, 0, 0x8000000000000000u64],
    ];
    for c in 0..7usize {
        let _ = check_mir_both_abis(src_ops, "i128_mul_neg_sh", op_cases[c][0..4]);
    }

    let src_br = M"(lir ptr 8
sym @i128_br_sel fn global
fn @i128_br_sel
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = wconst.i128 0x40, 0x0
  v5 = zext.i128 v1
  v6 = shl.i128 v5, v4
  v7 = zext.i128 v0
  v8 = or.i128 v6, v7
  v9 = zext.i128 v3
  v10 = shl.i128 v9, v4
  v11 = zext.i128 v2
  v12 = or.i128 v10, v11
  v13 = icmp.slt v8, v12
  v14 = select.i64 v13, v0, v2
  v15 = select.i64 v13, v1, v3
  br v13, b1(v14), b2(v15)
b1(v16: i64):
  v17 = icmp.ugt v8, v12
  br v17, b3, b4
b2(v18: i64):
  ret v18
b3:
  v19 = add.i64 v16, v1
  ret v19
b4:
  v20 = sub.i64 v16, v3
  ret v20
)";
    let br_cases: [[u64; 4]; 5] = [
        [0, 0x8000000000000000u64, 0, 0],
        [0xFFFFFFFFFFFFFFFFu64, 0, 0, 1],
        [100, 2, 50, 1],
        [0, 0, 0, 0],
        [5, 0xFFFFFFFFFFFFFFFFu64, 6, 0xFFFFFFFFFFFFFFFFu64],
    ];
    for c in 0..5usize {
        let _ = check_mir_both_abis(src_br, "i128_br_sel", br_cases[c][0..4]);
    }
}

@test
fn mir_bmi1_bmi2_and_32bit_mul_lea() {
    // Verify BMI1 (`blsr`, `blsi`, `blsmsk`, `andn`), BMI2 (`shlx`, `shrx`, `sarx`, `rorx`), and
    // 32-bit `O_MUL` by 3/5/9 -> `leal` match `lir::eval` bit-for-bit in the MIR simulator and emit
    // valid x86-64 VEX machine code on both SysV and Win64.
    let src = M"(lir ptr 8
sym @bmi_ops fn global
fn @bmi_ops
  sig (i64, i64, i64, i32) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i32):
  v4 = iconst.i64 1
  v5 = sub.i64 v0, v4
  v6 = and.i64 v0, v5
  v7 = iconst.i64 0
  v8 = sub.i64 v7, v0
  v9 = and.i64 v0, v8
  v10 = sub.i64 v1, v4
  v11 = xor.i64 v1, v10
  v12 = not.i64 v0
  v13 = and.i64 v12, v1
  v14 = shl.i64 v6, v2
  v15 = lshr.i64 v9, v2
  v16 = ashr.i64 v11, v2
  v17 = iconst.i64 13
  v18 = iconst.i64 51
  v19 = shl.i64 v13, v17
  v20 = lshr.i64 v13, v18
  v21 = or.i64 v19, v20
  v22 = iconst.i32 3
  v23 = mul.i32 v3, v22
  v24 = iconst.i32 5
  v25 = mul.i32 v23, v24
  v26 = iconst.i32 9
  v27 = mul.i32 v25, v26
  v28 = zext.i64 v27
  v29 = xor.i64 v14, v15
  v30 = xor.i64 v29, v16
  v31 = xor.i64 v30, v21
  v32 = add.i64 v31, v28
  ret v32
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    p.cpu.bmi1 = true;
    p.cpu.bmi2 = true;
    let sym = p.find_symbol("bmi_ops");
    let cases: [[u64; 4]; 5] = [
        [0, 0, 0, 0],
        [0x123456789ABCDEF0u64, 0xFEDCBA9876543210u64, 7, 17],
        [0x8000000000000000u64, 0x7FFFFFFFFFFFFFFFu64, 63, 0xFFFFFFFFu64],
        [0xFFFFFFFFFFFFFFFFu64, 0x00FF00FF00FF00FFu64, 1, 123456],
        [0x0000000000000040u64, 0x0000000000000080u64, 19, 999],
    ];
    for w in 0..2u32 {
        let win = w != 0;
        let cf = compile_fn_mir(&p, sym, win);
        let mut has_shx = false;
        let mut has_andn = false;
        let mut has_blsr = false;
        let mut has_rorx = false;
        for ii in 0..cf.mf.insts.len() {
            let ins = cf.mf.insts[ii];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::MI_SHX {
                if ins.sub == m::SHX_ANDN {
                    has_andn = true;
                } else {
                    has_shx = true;
                }
            } else if ins.op == m::MI_BIT {
                if ins.sub == m::BIT_BLSR {
                    has_blsr = true;
                } else if ins.sub == m::BIT_RORX {
                    has_rorx = true;
                }
            }
        }
        assert(has_shx && has_andn && has_blsr && has_rorx, format("expected BMI1/BMI2 MIR ops (win={})", win).as_str());
        let mut fns = Vector::<CompiledFn>::new();
        fns.push(cf);
        for c in 0..5usize {
            let mut ev = lev::Eval::new(&p);
            let er = ev.run(sym, cases[c][0..4]);
            assert(er.kind == lev::EV_OK, format("bmi_ops eval failed (case={})", c).as_str());
            let mut sim = Sim::new(win);
            sim.init_package(&p, &fns);
            let sr = sim.run_entry(&fns, 0, cases[c][0..4]);
            assert(sr.is_some(), format("bmi_ops sim failed (win={} case={}): {}", win, c, sim.err).as_str());
            assert_eq(sr.unwrap(), er.value);
        }
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&p, &mut obj, win);
        assert(g.func(sym, false), "bmi_ops emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "bmi_ops");
    }
}

@test
fn mir_zext64_of_trunc32_preserves_zero_extension_when_src_lives() {
    // Regression: `already_zext` must never elide `zext.i64` over `trunc.i32`, shift-by-0, or
    // `mulo.u32`, because `MI_COPY(sz=4)` may be coalesced away by `greedy_ra`, leaking dirty
    // upper 32 bits of a live 64-bit source into 64-bit consumers.
    let src = M"(lir ptr 8
sym @packed_zext fn global
fn @packed_zext
  sig (i64, i32, i32) -> i64
b0(v0: i64, v1: i32, v2: i32):
  v3 = trunc.i32 v0
  v4 = zext.i64 v3
  v5 = iconst.i64 5
  v6 = add.i64 v4, v5
  v7 = iconst.i32 0
  v8 = shl.i32 v3, v7
  v9 = zext.i64 v8
  v10, v11 = mulo.u.i32 v1, v2
  v12 = zext.i64 v10
  v13 = iconst.i64 32
  v14 = lshr.i64 v0, v13
  v15 = add.i64 v6, v9
  v16 = add.i64 v15, v12
  v17 = add.i64 v16, v14
  ret v17
)";
    let cases: [[u64; 3]; 4] = [
        [0x7500000500000010u64, 0x10000u64, 0x10001u64],
        [0xFFFFFFFF00000000u64, 0xFFFFFFFFu64, 0xFFFFFFFFu64],
        [0x0000000180000007u64, 7u64, 9u64],
        [0xDEADBEEFCAFEBABEu64, 0x80000000u64, 2u64],
    ];
    for c in 0..4usize {
        let _ = check_mir_both_abis(src, "packed_zext", cases[c][0..3]);
    }
}

@test
fn mir_stlf_storei_invalidation_and_cross_block_cmp_folding() {
    // 1. Regression: `MI_STOREI` (store of immediate 0) to `[MEM_RSP + disp]` or via pointer must
    // invalidate cached `[MEM_RSP + disp]` STLF entries, and 4-byte load over an 8-byte store
    // must preserve zero-extension of upper 32 bits.
    let stlf_src = M"(lir ptr 8
sym @stlf_inv fn global
fn @stlf_inv
  sig (i64, i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64, v1: i64):
  v2 = slotaddr s0
  store v0, v2 align 3
  v3 = iconst.i64 0
  store v3, v2 align 3
  v4 = load.i64 v2 align 3
  store v1, v2 +8 align 3
  v5 = load.i32 v2 +8 align 2
  v6 = zext.i64 v5
  v7 = add.i64 v4, v6
  ret v7
)";
    let stlf_cases: [[u64; 2]; 3] = [
        [0x123456789ABCDEF0u64, 0xCAFEBABE0000002Au64],
        [999u64, 0xFFFFFFFF00000001u64],
        [0u64, 0x0000000180000000u64],
    ];
    for c in 0..3usize {
        let _ = check_mir_both_abis(stlf_src, "stlf_inv", stlf_cases[c][0..2]);
    }

    // 2. Cross-block hoisted `O_ICMP` folding into `O_BR` and `O_SELECT` (single-use and multi-use).
    let xcmp_src = M"(lir ptr 8
sym @xcmp_loop fn global
fn @xcmp_loop
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 7
  v4 = icmp.eq v1, v3
  v5 = iconst.i64 0
  v6 = icmp.ne v2, v5
  v7 = iconst.i64 0
  jmp b1(v7, v5)
b1(v8: i64, v9: i64):
  v10 = icmp.ult v8, v0
  br v10, b2, b5
b2:
  br v4, b3, b4
b3:
  v11 = iconst.i64 10
  v12 = iconst.i64 3
  v13 = select.i64 v6, v11, v12
  v14 = add.i64 v9, v13
  v15 = iconst.i64 1
  v16 = add.i64 v8, v15
  jmp b1(v16, v14)
b4:
  v17 = iconst.i64 2
  v18 = iconst.i64 1
  v19 = select.i64 v6, v17, v18
  v20 = add.i64 v9, v19
  v21 = add.i64 v8, v18
  jmp b1(v21, v20)
b5:
  ret v9
)";
    let xcmp_cases: [[u64; 3]; 4] = [[5, 7, 1], [5, 7, 0], [5, 3, 1], [5, 3, 0]];
    for c in 0..4usize {
        let _ = check_mir_both_abis(xcmp_src, "xcmp_loop", xcmp_cases[c][0..3]);
    }
}

@test
fn mir_bit_test_bt_rr_and_bt_ri_and_mem_fb_cache() {
    // 1. `(word >> (bit & 63)) & 1 != 0`, `(word & (1 << bit)) != 0`, `(word >> 37) & 1 != 0`,
    // and `x & 0xFFFFFFFF` -> `MI_BT_RR`, `MI_BT_RI`, and `MI_MOVZX(4, 8)`.
    let bt_src = M"(lir ptr 8
sym @bt_ops fn global
fn @bt_ops
  sig (i64, i32, i64) -> i64
b0(v0: i64, v1: i32, v2: i64):
  v3 = iconst.i32 63
  v4 = and.i32 v1, v3
  v5 = zext.i64 v4
  v6 = lshr.i64 v0, v5
  v7 = iconst.i64 1
  v8 = and.i64 v6, v7
  v9 = iconst.i64 0
  v10 = icmp.ne v8, v9
  br v10, b1, b2
b1:
  v11 = zext.i64 v1
  v12 = shl.i64 v7, v11
  v13 = and.i64 v2, v12
  v14 = icmp.eq v13, v9
  v15 = iconst.i64 100
  v16 = iconst.i64 200
  v17 = select.i64 v14, v15, v16
  jmp b3(v17)
b2:
  v18 = iconst.i64 37
  v19 = lshr.i64 v0, v18
  v20 = and.i64 v19, v7
  v21 = icmp.ne v20, v9
  v22 = iconst.i64 300
  v23 = iconst.i64 400
  v24 = select.i64 v21, v22, v23
  jmp b3(v24)
b3(v25: i64):
  v26 = iconst.i64 4294967295
  v27 = and.i64 v0, v26
  v28 = add.i64 v25, v27
  ret v28
)";
    let bt_cases: [[u64; 3]; 5] = [
        [0x0000002000000005u64, 0u64, 0x1u64],
        [0x0000002000000005u64, 2u64, 0x0u64],
        [0x0000002000000005u64, 1u64, 0x2u64],
        [0x0000000000000005u64, 1u64, 0x0u64],
        [0x8000000012345678u64, 63u64, 0x8000000000000000u64],
    ];
    for c in 0..5usize {
        let _ = check_mir_both_abis(bt_src, "bt_ops", bt_cases[c][0..3]);
    }
    // Verify `MI_BT_RR` and `MI_BT_RI` were actually emitted and decode cleanly.
    let pk = parse_and_verify(bt_src);
    let bt_sym = pk.find_symbol("bt_ops");
    assert(bt_sym != NONE);
    let cf = compile_fn_mir(&pk, bt_sym, false);
    verify_x64asm_decode(&cf.code.b, "bt_ops");
    let mut has_bt_rr = false;
    let mut has_bt_ri = false;
    for i in 0..cf.mf.insts.len() {
        let ins = cf.mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        if ins.op == m::MI_BT_RR {
            has_bt_rr = true;
        }
        if ins.op == m::MI_BT_RI {
            has_bt_ri = true;
        }
    }
    assert(has_bt_rr);
    assert(has_bt_ri);

    // 2. 6-arg Win64 incoming stack-arg (`MEM_FB`) caching across single-pred blocks.
    let fb_src = M"(lir ptr 8
sym @fb_cache fn global
fn @fb_cache
  sig (i64, i64, i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64):
  v6 = icmp.eq v0, v4
  br v6, b1, b3
b1:
  v7 = icmp.ne v1, v4
  br v7, b2, b3
b2:
  v8 = add.i64 v4, v5
  v9 = add.i64 v8, v2
  ret v9
b3:
  v10 = add.i64 v4, v3
  v11 = add.i64 v10, v5
  ret v11
)";
    let fb_cases: [[u64; 6]; 3] = [[10, 20, 30, 40, 10, 50], [10, 10, 30, 40, 10, 50], [99, 20, 30, 40, 10, 50]];
    for c in 0..3usize {
        let _ = check_mir_both_abis(fb_src, "fb_cache", fb_cases[c][0..6]);
    }
}

@test
fn mir_tls_storei_uses_tpoff_and_bit_hi8_never_encodes_rex_high_byte() {
    // 1. Constant store to local-exec Linux TLS (`SK_TLS`) must emit `fs:` + `R_TPOFF32`, never `R_PC32`.
    let tls_src = M"(lir ptr 8
sym @tls_flag tls local
data @tls_flag size 1 align 1
sym @set_tls fn global
fn @set_tls
  sig () -> void
b0:
  v0 = symaddr @tls_flag
  v1 = iconst.i8 1
  store v1, v0 align 0
  ret
)";
    let pk = parse_and_verify(tls_src);
    let sym = pk.find_symbol("set_tls");
    assert(sym != NONE);
    let mut obj = ob::Obj::new();
    let mut gx = x64gen::Gen::new(&pk, &mut obj, false);
    assert(gx.func(sym, false), "set_tls x64gen failed");
    let mut saw_tpoff = false;
    let mut saw_pc32 = false;
    for r in 0..obj.rels.len() {
        let rk = obj.rels[r].kind;
        if rk == x::R_TPOFF32 {
            saw_tpoff = true;
        }
        if rk == x::R_PC32 {
            saw_pc32 = true;
        }
    }
    assert(saw_tpoff, "TLS constant store must emit R_TPOFF32");
    assert(!saw_pc32, "TLS constant store must not emit R_PC32");
    let mut has_fs = false;
    for b in 0..obj.secs[0].bytes.len() {
        if obj.secs[0].bytes[b] == 0x64 {
            has_fs = true;
        }
    }
    assert(has_fs, "TLS constant store must emit fs: prefix (0x64)");

    // 2. `(x >> 8) & 255` (`BIT_HI8`) must never emit `[REX] 0F B6 C4..C7` (which decodes as spl/bpl/sil/dil).
    let hi8_src = M"(lir ptr 8
sym @hi8_many fn global
fn @hi8_many
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 8
  v5 = iconst.i64 255
  v6 = lshr.i64 v0, v4
  v7 = and.i64 v6, v5
  v8 = lshr.i64 v1, v4
  v9 = and.i64 v8, v5
  v10 = lshr.i64 v2, v4
  v11 = and.i64 v10, v5
  v12 = lshr.i64 v3, v4
  v13 = and.i64 v12, v5
  v14 = add.i64 v0, v1
  v15 = add.i64 v2, v3
  v16 = add.i64 v7, v9
  v17 = add.i64 v11, v13
  v18 = add.i64 v14, v15
  v19 = add.i64 v16, v17
  v20 = add.i64 v18, v19
  ret v20
)";
    let hpk = parse_and_verify(hi8_src);
    let hsym = hpk.find_symbol("hi8_many");
    for w in 0..2usize {
        let cf = compile_fn_mir(&hpk, hsym, w == 1);
        verify_x64asm_decode(&cf.code.b, "hi8_many");
        let bs = &cf.code.b;
        for bi in 0..bs.len() {
            if bi + 3 < bs.len() && (bs[bi] & 0xF0) == 0x40 && bs[bi + 1] == 0x0F && bs[bi + 2] == 0xB6 && (bs[bi + 3] & 0xC0) == 0xC0 {
                let rm = bs[bi + 3] & 7;
                assert(rm < 4, "REX + 0F B6 with rm=4..7 reads spl/bpl/sil/dil, not ah/ch/dh/bh");
            }
        }
    }
    let hargs: [u64; 4] = [0x112233u64, 0x445566u64, 0x778899u64, 0xAABBCCu64];
    let _ = check_mir_both_abis(hi8_src, "hi8_many", hargs[0..4]);
}

@test
fn mir_sse2_unaligned_vec_load_not_folded_into_alu() {
    // Legacy SSE2 memory-operand vector ALU (`pxor [mem], xmm`) raises #GP on unaligned addresses;
    // unaligned `load.v16i8` must stay a separate `movdqu` load under SSE2 (`!cfg.avx`), while
    // 16-byte aligned (`align 4`) loads may fold into `pxor [mem], xmm`.
    let unaligned_src = M"(lir ptr 8
sym @xor_unaligned fn global
fn @xor_unaligned
  sig (ptr, ptr, ptr) -> void
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i8 v0 align 0
  v4 = load.v16i8 v1 align 0
  v5 = xor.v16i8 v3, v4
  store v5, v2 align 0
  ret
)";
    let mut pk = parse_and_verify(unaligned_src);
    pk.tail = true;
    pk.omit_fp = true;
    let sym = pk.find_symbol("xor_unaligned");
    for w in 0..2usize {
        let cf = compile_fn_mir(&pk, sym, w == 1);
        let code = cf.code.b[0..cf.code.b.len()];
        verify_x64asm_decode(code, "xor_unaligned");
        let mut at: usize = 0;
        let mut line = String::new();
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            let s = line.as_str();
            assert(
                !(s.starts_with("pxor ") && s.contains("(")),
                format("SSE2 unaligned load folded into pxor memory operand: {}", s).as_str(),
            );
            at += len;
        }
    }
}

@test
fn mir_sys_cpuid_preserves_r11_out_ptr() {
    // `SYS_CPUID` uses `r11` to preserve callee-saved `rbx` across `cpuid`. When `out_ptr` (`ins.src0`)
    // is allocated to `r11`, `x64mir_emit` must move it to `r10` BEFORE `mov r11, rbx`, never storing
    // cpuid results through `(%r11)`.
    let src = M"(lir ptr 8
sym @cpuid_many fn global
fn @cpuid_many
  sig (i64, i64, i64, i64, i64, i64, i32, i32) -> i64
  slot s0 size 16 align 2
b0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i32, v7: i32):
  v8 = slotaddr s0
  sys.cpuid v8, v6, v7
  v9 = load.i32 v8 align 2
  v10 = zext.i64 v9
  v11 = add.i64 v0, v1
  v12 = add.i64 v11, v2
  v13 = add.i64 v12, v3
  v14 = add.i64 v13, v4
  v15 = add.i64 v14, v5
  v16 = add.i64 v15, v10
  ret v16
)";
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    let sym = pk.find_symbol("cpuid_many");
    for w in 0..2usize {
        let cf = compile_fn_mir(&pk, sym, w == 1);
        let code = cf.code.b[0..cf.code.b.len()];
        verify_x64asm_decode(code, "cpuid_many");
        let mut at: usize = 0;
        let mut line = String::new();
        let mut saw_cpuid = false;
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            let s = line.as_str();
            if s == "cpuid" {
                saw_cpuid = true;
            }
            if saw_cpuid {
                assert(!s.contains("(%r11)"), format("cpuid stored through clobbered r11: {}", s).as_str());
            }
            at += len;
        }
        assert(saw_cpuid, "cpuid emitted");
    }
}

@test
fn mir_tail_merge_preserves_distinct_mem_cmp_immediates() {
    // Pass 4a identical edge-stub tail merging must compare `imm_pool[imm_idx]` on memory-immediate
    // `MI_CMP_RM` (`cmpb $imm, (%reg)`) and `MI_TEST_RM` (`testb $imm, (%reg)`), never merging arms
    // whose memory-immediate operands differ (reproducer for `IoErrorKind__eq`).
    let src = M"(lir ptr 8
sym @enum_eq fn global
fn @enum_eq
  sig (i8, i8) -> i8
  slot s0 size 1 align 1
b0(v0: i8, v1: i8):
  v2 = slotaddr s0
  store v1, v2 align 0
  v3 = iconst.i8 0
  v4 = icmp.eq v0, v3
  br v4, b1, b2
b1:
  v5 = load.i8 v2 align 0
  v6 = icmp.eq v5, v3
  ret v6
b2:
  v7 = iconst.i8 6
  v8 = icmp.eq v0, v7
  br v8, b3, b4
b3:
  v9 = load.i8 v2 align 0
  v10 = icmp.eq v9, v7
  ret v10
b4:
  v11 = iconst.i8 8
  v12 = icmp.eq v0, v11
  br v12, b5, b6
b5:
  v13 = load.i8 v2 align 0
  v14 = icmp.eq v13, v11
  ret v14
b6:
  v15 = iconst.i8 0
  ret v15
)";
    let pairs: [[u64; 2]; 7] = [[0, 0], [0, 6], [6, 6], [6, 0], [8, 8], [8, 6], [3, 3]];
    for w in 0..2usize {
        for p in 0..7usize {
            let _ = check_mir_vs_eval(src, "enum_eq", pairs[p][0..2], w == 1);
        }
    }
}

@test
fn mir_pre_ra_copy_prop_phi_copy_chain() {
    // A chained copy `vd = copy v_phi; vd2 = copy vd` where `v_phi` is a multi-def loop PHI and
    // `vd2` is used in another block must never leave `vd2` aliased to a dead `vd` or to a clobbered `v_phi`.
    let src = M"(lir ptr 8
sym @phi_chain fn global
fn @phi_chain
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = iconst.i64 0
  jmp b1(v0, v2)
b1(v3: i64, v4: i64):
  v5 = trunc.i32 v3
  v6 = zext.i64 v5
  v7 = iconst.i64 1
  v8 = add.i64 v3, v7
  v9 = add.i64 v4, v6
  v10 = icmp.ult v8, v1
  br v10, b1(v8, v9), b2(v6, v9)
b2(v11: i64, v12: i64):
  v13 = add.i64 v11, v12
  ret v13
)";
    let args: [u64; 2] = [5, 12];
    for w in 0..2usize {
        let _ = check_mir_vs_eval(src, "phi_chain", args[0..2], w == 1);
    }
}

@test
fn mir_xmm_zero_preserves_nonzero_high_qword_128b_const() {
    // A 128-bit `MI_FP_MOVI` whose low 64 bits are 0 and high 64 bits are non-zero (e.g.
    // `[0, 0, 2, 2]` in `simd_sort_small_v2`) must NOT mark `xmm_zero`: a copy from it must not
    // become `MI_FP_MOVI 0` (`xorps`), and a subsequent all-zero `MI_FP_MOVI` must not be deleted.
    let mut mf = m::MirFn::new();
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: false,
        cpu: Cpu::none(),
        fb: x::IN,
        max_align: 16,
    };
    let i_nz = mf.push_imm(0);
    let _ = mf.push_imm(0x0000000200000002i64);
    let mut ins0 = m::minit(m::MI_FP_MOVI, 16);
    ins0.dst = m::FP_BASE;
    ins0.imm_idx = i_nz;
    ins0.fl = m::MIF_FP | m::MIF_REMAT;
    mf.insts.push(ins0);
    // Keep `xmm6` busy before `ins1` so backward copy retargeting cannot fold `ins0` into `xmm6`.
    let mut use6 = m::minit(m::MI_FP_STORE, 16);
    use6.src0 = m::FP_BASE + 6;
    use6.base = m::MEM_RSP;
    use6.disp = 16;
    use6.fl = m::MIF_FP | m::MIF_VOLATILE;
    mf.insts.push(use6);
    let mut ins1 = m::minit(m::MI_COPY, 16);
    ins1.dst = m::FP_BASE + 6;
    ins1.src0 = m::FP_BASE;
    ins1.fl = m::MIF_FP;
    mf.insts.push(ins1);
    let mut keep = m::minit(m::MI_FP_STORE, 16);
    keep.src0 = m::FP_BASE;
    keep.base = m::MEM_RSP;
    keep.disp = 0;
    keep.fl = m::MIF_FP | m::MIF_VOLATILE;
    mf.insts.push(keep);
    let i_z = mf.push_imm(0);
    let _ = mf.push_imm(0);
    let mut ins2 = m::minit(m::MI_FP_MOVI, 16);
    ins2.dst = m::FP_BASE;
    ins2.imm_idx = i_z;
    ins2.fl = m::MIF_FP | m::MIF_REMAT;
    mf.insts.push(ins2);
    let mut ret = m::minit(m::MI_RET, 0);
    ret.src0 = m::FP_BASE + 6;
    ret.src1 = m::FP_BASE;
    mf.insts.push(ret);
    mf.ret_mask = 1u64 << m::FP_BASE | 1u64 << m::FP_BASE + 6;
    mf.blocks.push(
        m::MBlock { lo: 0, hi: 6, succ0: m::NONE_BLK, succ1: m::NONE_BLK, lir_blk: 0, freq: 1, loop_depth: 0, flags: 0 },
    );
    emit::post_ra_opt(&mut mf, &cfg);
    assert(
        mf.insts[2].op == m::MI_COPY && (mf.insts[2].fl & m::MIF_DEAD) == 0,
        format("128b [0, nz] inst2 op={} fl={} imm={}", mf.insts[2].op, mf.insts[2].fl, mf.insts[2].imm_idx).as_str(),
    );
    assert((mf.insts[4].fl & m::MIF_DEAD) == 0, "subsequent all-zero load after [0, nz] was wrongly deleted");
}

@test
fn mir_shrink_wrap_warm_fallthrough_emits_inline_prologue() {
    // When shrink-wrapping places the first framed block immediately after a warm block that falls
    // through into it (with no warm jump targeting the first framed block), `x64gen::finish` must
    // still insert the inline prologue (`sub rsp, N`) so the framed epilogue (`add rsp, N`) balances.
    let src = M"(lir ptr 8
sym @cold_callee fn global
sym @sw_fall fn global
fn @sw_fall
  sig (i64) -> i64
  slot s0 size 16 align 3
b0(v0: i64):
  v1 = iconst.i64 0
  v2 = icmp.eq v0, v1
  br v2, b1, b2
b1:
  ret v1
b2:
  v3 = slotaddr s0
  store v0, v3 align 3
  v4 = call.i64 @cold_callee(v0) : (i64) -> i64
  v5 = load.i64 v3 align 3
  v6 = add.i64 v4, v5
  ret v6
)";
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    let sym = pk.find_symbol("sw_fall");
    pk.bodies.index_mut(pk.syms[sym as usize].def as usize).blocks.index_mut(2).flags |= BLOCK_RARE;
    for w in 0..2usize {
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&pk, &mut obj, w == 1);
        assert(g.func(sym, false), format("sw_fall compile failed (win={})", w == 1).as_str());
        let sec = &obj.secs[ob::S_TEXT as usize];
        let code = sec.bytes[0..sec.bytes.len()];
        verify_x64asm_decode(code, "sw_fall");
        let mut at: usize = 0;
        let mut line = String::new();
        let mut saw_sub = false;
        let mut saw_add = false;
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            let s = line.as_str();
            if s.starts_with("subq $") && s.ends_with(", %rsp") {
                saw_sub = true;
            }
            if s.starts_with("addq $") && s.ends_with(", %rsp") {
                saw_add = true;
            }
            at += len;
        }
        assert(saw_sub == saw_add, format("unbalanced rsp sub={} add={} (win={})", saw_sub, saw_add, w == 1).as_str());
    }
}

@test
fn mir_vop_mask_unsigned_cmp_does_not_clobber_sv0() {
    // `emit_vop_mask` calls `emit_vcmp_reg(..., rd = SV0, rx, ry)`. For unsigned integer compares
    // (`C_ULT..C_UGE`), `emit_vcmp_reg` must NOT splat the sign-bit flip mask into `SV0` (which
    // `rd = SV0` immediately overwrites, turning `vpcmpgtd` into `vpcmpgtd %xmm3, %xmm3, %xmm3`).
    let src = M"(lir ptr 8
sym @u32_gt_mask fn global
fn @u32_gt_mask
  sig (v4i32, v4i32) -> i8
b0(v0: v4i32, v1: v4i32):
  v2 = vop.gt.i8 (v0, v1)
  ret v2
)";
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    pk.cpu.vector = 32;
    pk.cpu.sse41 = true;
    let sym = pk.find_symbol("u32_gt_mask");
    for w in 0..2usize {
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&pk, &mut obj, w == 1);
        assert(g.func(sym, false), format("u32_gt_mask compile failed (win={})", w == 1).as_str());
        let sec = &obj.secs[ob::S_TEXT as usize];
        let code = sec.bytes[0..sec.bytes.len()];
        verify_x64asm_decode(code, "u32_gt_mask");
        let mut at: usize = 0;
        let mut line = String::new();
        let mut saw_cmp = false;
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "disassemble failed");
            let s = line.as_str();
            if s.contains("pcmpgtd") {
                saw_cmp = true;
                assert(!s.contains("%xmm3, %xmm3, %xmm3"), format("SV0 clobber in unsigned vcmp: {}", s).as_str());
            }
            at += len;
        }
        assert(saw_cmp, "expected vpcmpgtd");
    }
}

@test
fn mir_shrink_split_jtbl_propagates_live_params() {
    // Regression test for `pre_ra_shrink_split` with `MI_JTBL`: a warm-defined parameter (`v0`)
    // used ONLY inside jump-table case arms in the `after` region must be marked live-in at the
    // `warm -> after` boundary so its split copy is emitted and `v0_cold` is defined (no `code=39`).
    let src = M"(lir ptr 8
sym @leaf_add fn local
sym @sw_jtbl fn global
fn @leaf_add
  sig (i64, i64) -> i64
b0(v0: i64, v1: i64):
  v2 = add.i64 v0, v1
  ret v2
fn @sw_jtbl
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = iconst.i32 0
  v3 = icmp.eq v1, v2
  br v3, b1, b2
b1:
  v4 = iconst.i64 0
  ret v4
b2:
  switch v1 [1 -> b3, 2 -> b4, 3 -> b5, 4 -> b6, 5 -> b7, 6 -> b8, 7 -> b9, 8 -> b10] else b11
b3:
  v5 = iconst.i64 10
  v6 = call.i64 @leaf_add(v0, v5) : (i64, i64) -> i64
  v7 = add.i64 v6, v0
  ret v7
b4:
  v8 = iconst.i64 20
  v9 = call.i64 @leaf_add(v0, v8) : (i64, i64) -> i64
  v10 = add.i64 v9, v0
  ret v10
b5:
  v11 = iconst.i64 30
  v12 = call.i64 @leaf_add(v0, v11) : (i64, i64) -> i64
  v13 = add.i64 v12, v0
  ret v13
b6:
  v14 = iconst.i64 40
  v15 = call.i64 @leaf_add(v0, v14) : (i64, i64) -> i64
  v16 = add.i64 v15, v0
  ret v16
b7:
  v17 = iconst.i64 50
  v18 = call.i64 @leaf_add(v0, v17) : (i64, i64) -> i64
  v19 = add.i64 v18, v0
  ret v19
b8:
  v20 = iconst.i64 60
  v21 = call.i64 @leaf_add(v0, v20) : (i64, i64) -> i64
  v22 = add.i64 v21, v0
  ret v22
b9:
  v23 = iconst.i64 70
  v24 = call.i64 @leaf_add(v0, v23) : (i64, i64) -> i64
  v25 = add.i64 v24, v0
  ret v25
b10:
  v26 = iconst.i64 80
  v27 = call.i64 @leaf_add(v0, v26) : (i64, i64) -> i64
  v28 = add.i64 v27, v0
  ret v28
b11:
  v29 = iconst.i64 99
  ret v29
)";
    let cases: [[u64; 2]; 5] = [[123, 0], [123, 1], [123, 5], [123, 8], [123, 99]];
    for c in 0..5usize {
        let _ = check_mir_both_abis(src, "sw_jtbl", cases[c][0..2]);
    }
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    let sym = pk.find_symbol("sw_jtbl");
    for w in 0..2usize {
        let win = w == 1;
        let _ = compile_fn_mir(&pk, sym, win);
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&pk, &mut obj, win);
        assert(g.func(sym, false), format("sw_jtbl compile failed (win={})", win).as_str());
        let sec = &obj.secs[ob::S_TEXT as usize];
        verify_x64asm_decode(sec.bytes[0..sec.bytes.len()], "sw_jtbl");
    }
}

@test
fn mir_win64_ymm_saves_xmm6_xmm15_csrs() {
    // Regression test: on Win64, a function that uses 256-bit YMM vectors (`mf.uses_ymm = true`)
    // MUST still save and restore the low 128 bits of any written `xmm6..xmm15` (`fp_callee`),
    // rather than treating them as caller-saved.
    let src = M"(lir ptr 8
sym @ymm_csr fn global
fn @ymm_csr
  sig (ptr, ptr, ptr, ptr, ptr) -> i64
b0(v0: ptr, v1: ptr, v2: ptr, v3: ptr, v4: ptr):
  v5 = load.v8i32 v0 align 0
  v6 = load.v8i32 v1 align 0
  v7 = load.v8i32 v2 align 0
  v8 = load.v8i32 v3 align 0
  v9 = add.v8i32 v5, v6
  v10 = add.v8i32 v6, v7
  v11 = add.v8i32 v7, v8
  v12 = add.v8i32 v8, v5
  v13 = xor.v8i32 v9, v10
  v14 = xor.v8i32 v11, v12
  v15 = add.v8i32 v13, v5
  v16 = add.v8i32 v14, v6
  v17 = add.v8i32 v15, v7
  v18 = add.v8i32 v16, v8
  v19 = add.v8i32 v17, v9
  v20 = add.v8i32 v18, v10
  v21 = add.v8i32 v19, v11
  v22 = add.v8i32 v20, v12
  v23 = add.v8i32 v21, v22
  store v23, v4 align 0
  v24 = iconst.i64 0
  ret v24
)";
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    pk.cpu.vector = 32;
    pk.cpu.sse41 = true;
    let sym = pk.find_symbol("ymm_csr");
    let mut obj = ob::Obj::new();
    let mut g = x64gen::Gen::new(&pk, &mut obj, true);
    assert(g.func(sym, false), "ymm_csr win64 compile failed");
    assert((g.cr.csr & 0xFFC00000u64) != 0, "expected ymm_csr to save allocated Win64 xmm6..xmm15 CSRs");
}

@test
fn mir_pass3_jmp_preserves_flags_live_out_for_cross_block_flag_reuse() {
    // Regression test: when Pass 2 deletes a zero-test in single-pred successor `b2` by reusing
    // flags from an ALU op (`and.i64`) at the end of `b1` (setting `flags_live_out[b1] = true`),
    // Pass 3's backward walk over `MI_JMP b2` MUST preserve `flags_dead = !flags_live_out[b1]`
    // so the dead-dest `and.i64` in `b1` is NOT deleted (or turned into dead flags).
    let src = M"(lir ptr 8
sym @cross_flag fn global
fn @cross_flag
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = icmp.eq v0, v3
  br v4, b1, b4
b1:
  v5 = and.i64 v1, v2
  jmp b2
b2:
  v6 = icmp.ne v5, v3
  br v6, b3, b4
b3:
  v7 = iconst.i64 77
  ret v7
b4:
  v8 = iconst.i64 11
  ret v8
)";
    let cases: [[u64; 3]; 5] = [[0, 0xFF, 0x0F], [0, 0xF0, 0x0F], [0, 0, 0], [1, 0xFF, 0xFF], [0, 0x100, 0x100]];
    for c in 0..5usize {
        let _ = check_mir_both_abis(src, "cross_flag", cases[c][0..3]);
    }
}

@test
fn mir_vunzip_sse_i16_clobbers_sv0() {
    // Regression test: SSE2 `O_VUNZIP` on 8-bit/16-bit lanes (`eb < 4`) always uses `SV0` (`xmm3`)
    // as scratch for `packssdw`/`packsswb`. `x64mir_isel` must declare `CLOB_V1` + `MIF_EARLY_CLOB`
    // so `greedy_ra` never keeps another live vector in `xmm3` across `O_VUNZIP` (which previously
    // corrupted `emit__sort_big_first` on Linux and Windows x86-64).
    let src = M"(lir ptr 8
sym @vunzip_u16 fn global
fn @vunzip_u16
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.v8i16 v0 align 0
  v3 = load.v8i16 v0 +16 align 0
  v4 = load.v8i16 v0 +32 align 0
  v5 = load.v8i16 v0 +48 align 0
  v6 = load.v8i16 v0 +64 align 0
  v7 = load.v8i16 v0 +80 align 0
  v8 = load.v8i16 v0 +96 align 0
  v9 = load.v8i16 v0 +112 align 0
  v10 = vunzip.v8i16 v2, v3
  v11 = vunzip.v8i16 v4, v5
  v12 = vunzip.odd.v8i16 v6, v7
  v13 = vunzip.odd.v8i16 v8, v9
  v14 = vunzip.v8i16 v10, v11
  v15 = vunzip.v8i16 v12, v13
  v16 = add.v8i16 v14, v15
  store v16, v1 align 0
  v17 = iconst.i64 0
  ret v17
)";
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    pk.cpu.vector = 16;
    pk.cpu.sse41 = false;
    let sym = pk.find_symbol("vunzip_u16");
    for w in 0..2usize {
        let win = w == 1;
        let cf = compile_fn_mir(&pk, sym, win);
        // Every `MI_SIMD` `MS_VUNZIP` on `v8i16` must declare `CLOB_V1` (bit `FP_BASE + 3`)
        // and no `MS_VUNZIP` input may be allocated to `xmm3` (`FP_BASE + 3`).
        let sv0 = m::FP_BASE + 3;
        let mut saw_vunzip = false;
        for i in 0..cf.mf.insts.len() {
            let ins = cf.mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 || ins.op != m::MI_SIMD {
                continue;
            }
            let ms = cf.mf.simds[ins.imm_idx as usize];
            if ms.kind == m::MS_VUNZIP {
                saw_vunzip = true;
                assert((ms.clob & 1u64 << sv0 as u64) != 0, "MS_VUNZIP v8i16 must clobber SV0 (xmm3)");
                assert(ins.dst != sv0 && ins.src0 != sv0 && ins.src1 != sv0, "MS_VUNZIP v8i16 operand aliased SV0");
            }
        }
        assert(saw_vunzip, "expected MS_VUNZIP");
    }
}

@test
fn mir_vextract_sse2_pair_low_and_high_lanes() {
    // Regression test: SSE2 256-bit pair `O_VEXTRACT` must not underflow `raw_lane - half` when
    // extracting a low-half lane (`lane < half`), and must decode cleanly on both SysV and Win64.
    let src = M"(lir ptr 8
sym @vext_pair fn global
fn @vext_pair
  sig (ptr) -> i64
b0(v0: ptr):
  v1 = load.v4i64 v0 align 0
  v2 = vextract.0.i64 v1
  v3 = vextract.1.i64 v1
  v4 = vextract.2.i64 v1
  v5 = vextract.3.i64 v1
  v6 = add.i64 v2, v3
  v7 = add.i64 v4, v5
  v8 = add.i64 v6, v7
  v9 = load.v8f32 v0 align 0
  v10 = vextract.0.f32 v9
  v11 = vextract.4.f32 v9
  v12 = fadd.f32 v10, v11
  v13 = fptosi.i64 v12
  v14 = add.i64 v8, v13
  ret v14
)";
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    pk.cpu.vector = 16;
    pk.cpu.sse41 = false;
    let sym = pk.find_symbol("vext_pair");
    for w in 0..2usize {
        let win = w == 1;
        let _ = compile_fn_mir(&pk, sym, win);
        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&pk, &mut obj, win);
        assert(g.func(sym, false), "vext_pair emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        verify_x64asm_decode(code, "vext_pair");
    }
}

@test
fn mir_spill_compaction_preserves_ymm_zmm_slot_widths() {
    // Regression test: Pass 3 spill-slot compaction in `x64mir_emit::post_ra_opt` must preserve
    // 32-byte (YMM) and 64-byte (ZMM) spill slot widths instead of clamping `ins.sz > 8` to 16 B,
    // which previously caused `vmovdqu64 %zmm, off(%rsp)` / `vmovdqu %ymm, off(%rsp)` to overwrite
    // adjacent GP spill slots in `blast__Blaster__simulate` and `prove__Prover__instantiate`.
    let src = M"(lir ptr 8
sym @ext_clob fn global
sym @zmm_spill_overlap fn global
fn @zmm_spill_overlap
  sig (ptr, ptr, i64, i64, i64, i64) -> i64
b0(v0: ptr, v1: ptr, v2: i64, v3: i64, v4: i64, v5: i64):
  v6 = load.v16i32 v0 align 0
  v7 = load.v16i32 v0 +64 align 0
  v8 = load.v8i32 v0 +128 align 0
  v9 = add.i64 v2, v3
  v10 = add.i64 v4, v5
  v11 = xor.i64 v9, v4
  v12 = xor.i64 v10, v2
  v13 = sub.i64 v9, v5
  v14 = sub.i64 v10, v3
  v15 = add.i64 v11, v13
  v16 = add.i64 v12, v14
  v17 = call.i64 @ext_clob(v2) : (i64) -> i64
  v18 = add.v16i32 v6, v7
  store v18, v1 align 0
  store v8, v1 +64 align 0
  v19 = add.i64 v17, v9
  v20 = add.i64 v19, v10
  v21 = add.i64 v20, v11
  v22 = add.i64 v21, v12
  v23 = add.i64 v22, v13
  v24 = add.i64 v23, v14
  v25 = add.i64 v24, v15
  v26 = add.i64 v25, v16
  ret v26
)";
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    pk.cpu.vector = 64;
    pk.cpu.sse41 = true;
    let sym = pk.find_symbol("zmm_spill_overlap");
    for w in 0..2usize {
        let win = w == 1;
        let cf = compile_fn_mir(&pk, sym, win);
        let nslots = cf.mf.slot_off.len();
        let mut ssz = Vector::<u32>::new();
        ssz.resize_default(nslots);
        let mut saw_wide = false;
        for i in 0..cf.mf.insts.len() {
            let ins = cf.mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if (ins.op == m::MI_SPILL_LD || ins.op == m::MI_SPILL_ST || ins.base == m::MEM_SPILL) && ins.disp >= 0 && ins.disp as usize < nslots {
                let s = ins.disp as usize;
                let w_bytes: u32 = if ins.sz == 0 {
                    8
                } else {
                    ins.sz
                };
                if w_bytes > ssz[s] {
                    ssz[s] = w_bytes;
                }
                if w_bytes >= 32 {
                    saw_wide = true;
                }
            }
        }
        assert(saw_wide, "expected at least one 32/64-byte vector spill across call");
        for a in 0..nslots {
            if ssz[a] == 0 {
                continue;
            }
            let a0 = cf.mf.slot_off[a];
            let a1 = a0 + ssz[a];
            assert(a1 <= cf.mf.spill_bytes, "spill slot exceeds mf.spill_bytes");
            for b in a + 1..nslots {
                if ssz[b] == 0 {
                    continue;
                }
                let b0 = cf.mf.slot_off[b];
                let b1 = b0 + ssz[b];
                assert(a1 <= b0 || b1 <= a0, "compacted spill slots overlap");
            }
        }
    }
}

@test
fn mir_bit_btc_ri_preserves_tied_src_before_copy_ret() {
    // Regression test: `MI_BIT(BIT_BTC_RI)` is a tied read-modify-write (`btc dst, imm8`).
    // Pass 3 backward copy-destination retargeting and `can_rewrite_read_reg` must never retarget
    // `BIT_BTC_RI`'s `dst` independently of `src0` (which previously turned `movq %r9, %rax;
    // btcq $63, %rax` into a bare `btcq $63, %rax` operating on uninitialized `%rax`).
    let src = M"(lir ptr 8
sym @flip_sign64 fn global
fn @flip_sign64
  sig (i64, i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64, v3: i64):
  v4 = iconst.i64 5
  v5 = icmp.eq v1, v4
  br v5, b1, b2
b1:
  v6 = iconst.i64 -9223372036854775808
  v7 = xor.i64 v3, v6
  ret v7
b2:
  v8 = add.i64 v0, v2
  ret v8
)";
    let _ = check_mir_both_abis(src, "flip_sign64", [1, 5, 2, 0x4034_0000_0000_0000u64]);
    let _ = check_mir_both_abis(src, "flip_sign64", [1, 5, 2, 0u64]);
    let _ = check_mir_both_abis(src, "flip_sign64", [7, 1, 9, 0x1234u64]);
}

@test
fn mir_post_ra_copy_prop_respects_simd_clob_and_early_clob() {
    // Regression test: `x64mir_emit::post_ra_opt` Pass 1c forward copy propagation must not
    // propagate a copy from a `MI_SIMD` scratch-clobbered register (`SV0 = xmm3`, `SV1 = xmm4`)
    // or `dst` into an `MIF_EARLY_CLOB` / `MI_SIMD` read operand.
    let mut mf = m::MirFn::new();
    let xmm3 = m::FP_BASE + 3; // SV0
    let xmm5 = m::FP_BASE + 5;
    let xmm6 = m::FP_BASE + 6;
    let xmm7 = m::FP_BASE + 7;
    // Copy xmm3 -> xmm5 (created by RA to move operand out of SV0 before early-clobbering MI_SIMD).
    let mut cp = m::minit(m::MI_COPY, 16);
    cp.dst = xmm5;
    cp.src0 = xmm3;
    cp.fl = m::MIF_FP;
    mf.insts.push(cp);
    // MI_SIMD with clob = xmm3|xmm4 and MIF_EARLY_CLOB, reading src0=xmm5, src1=xmm6, writing dst=xmm7.
    let ms = m::MirSimd {
        kind: m::MS_VOP_IDIOM,
        ty: vec_type(T_I32, 4),
        src_ty: vec_type(T_I32, 4),
        src_ty2: T_NONE,
        aux: 0,
        clob: 1u64 << xmm3 as u64 | 1u64 << (m::FP_BASE + 4) as u64,
        imm0: 8,
        imm1: 0,
        w_lo: 0,
        w_len: 0,
    };
    let sidx = mf.simds.len() as u32;
    mf.simds.push(ms);
    let mut si = m::minit(m::MI_SIMD, 16);
    si.dst = xmm7;
    si.src0 = xmm5;
    si.src1 = xmm6;
    si.imm_idx = sidx;
    si.fl = m::MIF_FP | m::MIF_EARLY_CLOB;
    let si_idx = mf.insts.len();
    mf.insts.push(si);
    // Return xmm7 so MI_SIMD stays live.
    let mut rcp = m::minit(m::MI_COPY, 16);
    rcp.dst = m::FP_BASE;
    rcp.src0 = xmm7;
    rcp.fl = m::MIF_FP;
    mf.insts.push(rcp);
    let ret = m::minit(m::MI_RET, 0);
    mf.insts.push(ret);
    let b0_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock { lo: 0, hi: b0_hi, succ0: m::NO_REG, succ1: m::NO_REG, lir_blk: 0, freq: 1, loop_depth: 0, flags: 0 },
    );
    mf.ret_mask = 1u64 << m::FP_BASE as u64;
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: true,
        cpu: Package::new(8).cpu,
        fb: x::IN,
        max_align: 16,
        out_size: 0,
        tail_ok: false,
        opt_tail: true,
        verify: true,
    };
    emit::post_ra_opt(&mut mf, &cfg);
    let after = mf.insts[si_idx];
    assert(after.src0 == xmm5, "Pass 1c must not propagate SV0 (xmm3) into MI_SIMD.src0");
}

@test
fn mir_narrow_i16_sub_no_flag_reuse_and_idiv_early_clob() {
    // Regression for narrow `i16` `O_SUB` flag reuse (`abs_diff` on signed `i16`):
    // `sub.i16` emits a 32-bit `subl` on zero-extended operands, so a following signed `icmp.slt`
    // MUST emit its own 16-bit `cmpw` rather than reusing `subl`'s flags.
    // Also tests `urem.i32` (`MI_IDIV`) under `greedy_ra::verify_code` (`fix_rd=RAX`, `RAF_EARLY_CLOB`).
    let src = M"(lir ptr 8
sym @narrow_sub_and_urem fn global
fn @narrow_sub_and_urem
  sig (i16, i16, i32, i32) -> i64
b0(v0: i16, v1: i16, v2: i32, v3: i32):
  v4 = sub.i16 v0, v1
  v5 = sub.i16 v1, v0
  v6 = icmp.slt v0, v1
  v7 = select.i16 v6, v5, v4
  v8 = zext.i64 v7
  v9 = urem.i32 v2, v3
  v10 = zext.i64 v9
  v11 = add.i64 v8, v10
  ret v11
)";
    // a = -8i16 (0xFFF8), b = 7i16 -> |(-8) - 7| = 15; 100u32 % 7u32 = 2 -> 17.
    let _ = check_mir_both_abis(src, "narrow_sub_and_urem", [0xFFF8u64, 7u64, 100u64, 7u64]);
    let _ = check_mir_both_abis(src, "narrow_sub_and_urem", [7u64, 0xFFF8u64, 100u64, 7u64]);
    let _ = check_mir_both_abis(src, "narrow_sub_and_urem", [0x8000u64, 0x7FFFu64, 100u64, 7u64]);
}

@test
fn mir_bmi1_andn_shift_mask_and_subcluster_switch() {
    // Regression for BMI1 `ANDN` vs shift-count-mask pass ordering:
    // `O_SHL(x, O_ZEXT(O_AND(O_NOT(s), 63)))` under `bmi1 + bmi2` must elide `& 63` without
    // leaving `O_NOT` skipped (`NO_REG` in `MI_SHX.src1`).
    let sh_src = M"(lir ptr 8
sym @shx_not_mask fn global
fn @shx_not_mask
  sig (i64, i32) -> i64
b0(v0: i64, v1: i32):
  v2 = not.i32 v1
  v3 = iconst.i32 63
  v4 = and.i32 v2, v3
  v5 = zext.i64 v4
  v6 = shl.i64 v0, v5
  ret v6
)";
    let mut p = parse_and_verify(sh_src);
    p.cpu.bmi1 = true;
    p.cpu.bmi2 = true;
    p.cpu.vector = 32;
    verify_elf_coff_objects(&p);
    let _ = check_mir_both_abis(sh_src, "shx_not_mask", [0x123456789ABCDEF0u64, 5u64]);
    let _ = check_mir_both_abis(sh_src, "shx_not_mask", [1u64, 63u64]);

    // Regression for sparse switch containing a dense sub-cluster (`10..=17` + outliers `0`, `200`, `900`):
    // exercises `emit_switch_tree` sub-cluster jump table and single-compare binary split.
    let sw_src = M"(lir ptr 8
sym @subcluster_sw fn global
fn @subcluster_sw
  sig (i64) -> i64
b0(v0: i64):
  switch v0 [0 -> b1, 10 -> b2, 11 -> b3, 12 -> b4, 13 -> b5, 14 -> b6, 15 -> b7, 16 -> b8, 17 -> b9, 200 -> b10, 900 -> b11] else b12
b1:
  v1 = iconst.i64 101
  ret v1
b2:
  v2 = iconst.i64 110
  ret v2
b3:
  v3 = iconst.i64 111
  ret v3
b4:
  v4 = iconst.i64 112
  ret v4
b5:
  v5 = iconst.i64 113
  ret v5
b6:
  v6 = iconst.i64 114
  ret v6
b7:
  v7 = iconst.i64 115
  ret v7
b8:
  v8 = iconst.i64 116
  ret v8
b9:
  v9 = iconst.i64 117
  ret v9
b10:
  v10 = iconst.i64 200
  ret v10
b11:
  v11 = iconst.i64 900
  ret v11
b12:
  v12 = iconst.i64 999
  ret v12
)";
    for k in [0u64, 1u64, 9u64, 10u64, 13u64, 17u64, 18u64, 200u64, 500u64, 900u64] {
        let _ = check_mir_both_abis(sw_src, "subcluster_sw", [k]);
    }
}

@test
fn mir_post_ra_spill_store_sinking_and_dead_elim() {
    // Directly test Pass 3.2 in `x64mir_emit::post_ra_opt`:
    //   b0: spill_st [slot0], rdi; spill_st [slot1], rsi; test rdx, rdx; jcc E, b2; jmp b1
    //   b1 (slow, pred=1): spill_ld rax, [slot0]; ret
    //   b2 (fast exit, pred=1): mov rax, 42; ret
    // Expected:
    //   - `slot1` is never read in any successor -> dead-eliminated (MIF_DEAD) and compacted away.
    //   - `slot0` is read ONLY in `b1` (not `b2`), `rdi` is live & unclobbered -> sunk from `b0` to start of `b1`.
    let mut mf = m::MirFn::new();
    mf.slot_off.push(0);
    mf.slot_off.push(8);
    mf.spill_bytes = 16;

    // b0
    let b0_lo = mf.insts.len() as u32;
    let mut st0 = m::minit(m::MI_SPILL_ST, 8);
    st0.src0 = x::RDI;
    st0.disp = 0;
    mf.insts.push(st0);
    let mut st1 = m::minit(m::MI_SPILL_ST, 8);
    st1.src0 = x::RSI;
    st1.disp = 1;
    mf.insts.push(st1);
    let mut tst = m::minit(m::MI_TEST_RR, 8);
    tst.src0 = x::RDX;
    tst.src1 = x::RDX;
    tst.fl = m::MIF_WFLAGS;
    mf.insts.push(tst);
    let mut jcc = m::minit(m::MI_JCC, 0);
    jcc.sub = x::CC_E as u8;
    jcc.disp = 2;
    jcc.fl = m::MIF_RFLAGS;
    mf.insts.push(jcc);
    let mut jmp = m::minit(m::MI_JMP, 0);
    jmp.disp = 1;
    mf.insts.push(jmp);
    let b0_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock { lo: b0_lo, hi: b0_hi, succ0: 2, succ1: 1, lir_blk: 0, freq: 100, loop_depth: 0, flags: 0 },
    );

    // b1 (slow path reads slot0)
    let b1_lo = mf.insts.len() as u32;
    let mut ld0 = m::minit(m::MI_SPILL_LD, 8);
    ld0.dst = x::RAX;
    ld0.disp = 0;
    mf.insts.push(ld0);
    mf.insts.push(m::minit(m::MI_RET, 8));
    let b1_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock {
            lo: b1_lo,
            hi: b1_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 1,
            freq: 10,
            loop_depth: 0,
            flags: 0,
        },
    );

    // b2 (fast exit reads neither slot)
    let b2_lo = mf.insts.len() as u32;
    let mut mi = m::minit(m::MI_MOVI, 8);
    mi.dst = x::RAX;
    mi.imm_idx = mf.push_imm(42);
    mi.disp = 42;
    mf.insts.push(mi);
    mf.insts.push(m::minit(m::MI_RET, 8));
    let b2_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock {
            lo: b2_lo,
            hi: b2_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 2,
            freq: 90,
            loop_depth: 0,
            flags: 0,
        },
    );

    mf.ret_mask = 1u64 << x::RAX as u64;
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: false,
        cpu: Package::new(8).cpu,
        fb: x::IN,
        max_align: 8,
        out_size: 0,
        tail_ok: false,
        opt_tail: true,
        verify: true,
    };
    emit::post_ra_opt(&mut mf, &cfg);
    // b0 must have 0 live MI_SPILL_ST instructions (slot1 killed, slot0 sunk into b1).
    let mut b0_st: u32 = 0;
    for i in mf.blocks[0].lo as usize..mf.blocks[0].hi as usize {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) == 0 && ins.op == m::MI_SPILL_ST {
            b0_st += 1;
        }
    }
    assert(b0_st == 0, "b0 must have 0 live MI_SPILL_ST after Pass 3.2 dead-elim and sinking");
    // b1 must now contain the sunk MI_SPILL_ST for slot0 before MI_SPILL_LD (or forwarded directly to RAX).
    assert(mf.spill_bytes <= 8, "dead slot1 must be reclaimed by Pass 3.5 compaction");
}

@test
fn mir_bitset_switch_bt_short_circuit() {
    // Ranged bitset switch `O_BR(O_AND(O_ICMP(ule, x, 5), O_TRUNC(O_LSHR(0x26, x & 63))))` and
    // unranged `O_BR(O_AND(O_TRUNC(O_LSHR(mask, x)), 1))` must short-circuit via `MI_BT_RR` with
    // zero `MI_SHIFT_CL` (`shrq %cl`) instructions.
    let src = M"(lir ptr 8
sym @ranged_bt fn global
sym @unranged_bt fn global
fn @ranged_bt
  sig (i8) -> i64
b0(v0: i8):
  v1 = zext.i64 v0
  v2 = iconst.i64 63
  v3 = and.i64 v1, v2
  v4 = iconst.i64 38
  v5 = lshr.i64 v4, v3
  v6 = trunc.i8 v5
  v7 = iconst.i8 5
  v8 = icmp.ule v0, v7
  v9 = and.i8 v8, v6
  br v9, b1, b2
b1:
  v10 = iconst.i64 111
  ret v10
b2:
  v11 = iconst.i64 222
  ret v11
fn @unranged_bt
  sig (i8) -> i64
b0(v0: i8):
  v1 = zext.i64 v0
  v2 = iconst.i64 1099511627814
  v3 = lshr.i64 v2, v1
  v4 = trunc.i8 v3
  v5 = iconst.i8 1
  v6 = and.i8 v4, v5
  br v6, b1, b2
b1:
  v7 = iconst.i64 7
  ret v7
b2:
  v8 = iconst.i64 9
  ret v8
)";
    let pk = parse_and_verify(src);
    for wi in 0..2u32 {
        let win = wi == 1;
        for name in ["ranged_bt", "unranged_bt"] {
            let sym = pk.find_symbol(name);
            assert(sym != NONE);
            let cf = compile_fn_mir(&pk, sym, win);
            verify_x64asm_decode(&cf.code.b, name);
            let mut has_bt = false;
            let mut has_shcl = false;
            for i in 0..cf.mf.insts.len() {
                let ins = cf.mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if ins.op == m::MI_BT_RR {
                    has_bt = true;
                }
                if ins.op == m::MI_SHIFT_CL {
                    has_shcl = true;
                }
            }
            assert(has_bt, "bitset switch must emit MI_BT_RR");
            assert(!has_shcl, "bitset switch must not emit variable shift-by-cl");
        }
    }
    let r_cases: [u64; 10] = [0, 1, 2, 3, 4, 5, 6, 33, 65, 255];
    for c in r_cases {
        let args: [u64; 1] = [c];
        let _ = check_mir_both_abis(src, "ranged_bt", args[0..1]);
    }
    let u_cases: [u64; 8] = [0, 1, 2, 5, 39, 40, 41, 63];
    for c in u_cases {
        let args: [u64; 1] = [c];
        let _ = check_mir_both_abis(src, "unranged_bt", args[0..1]);
    }
}

@test
fn mir_post_ra_diamond_spill_sink_and_local_rename() {
    // Verify Pass 3.2 sinks a spill store across a 2-predecessor short-circuit diamond
    // (`b0 -> {b1(mid), b3(slow)}`, `b1 -> {b2(fast), b3(slow)}`) even when `b1` clobbers the
    // spilled register with a dead local `MI_MOVI`, AND forwards sole-predecessor `MI_SPILL_LD`s.
    let mut mf = m::MirFn::new();
    mf.slot_off.push(0);
    mf.slot_off.push(8);
    mf.spill_bytes = 16;
    mf.used_csr = 1u64 << x::RBX as u64;

    // b0: spill R10 -> slot0, spill RSI -> slot1, cmp RDI, 5; ja b3(slow); jmp b1(mid)
    let b0_lo = mf.insts.len() as u32;
    let mut st0 = m::minit(m::MI_SPILL_ST, 8);
    st0.src0 = x::R10;
    st0.disp = 0;
    mf.insts.push(st0);
    let mut st1 = m::minit(m::MI_SPILL_ST, 8);
    st1.src0 = x::RSI;
    st1.disp = 1;
    mf.insts.push(st1);
    let mut cmp0 = m::minit(m::MI_CMP_RI, 4);
    cmp0.src0 = x::RDI;
    cmp0.imm_idx = mf.push_imm(5);
    cmp0.disp = 5;
    cmp0.fl |= m::MIF_WFLAGS;
    mf.insts.push(cmp0);
    let mut j0 = m::minit(m::MI_JCC, 0);
    j0.sub = x::CC_A as u8;
    j0.disp = 3;
    mf.insts.push(j0);
    let mut jmp0 = m::minit(m::MI_JMP, 0);
    jmp0.disp = 1;
    mf.insts.push(jmp0);
    let b0_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock { lo: b0_lo, hi: b0_hi, succ0: 3, succ1: 1, lir_blk: 0, freq: 100, loop_depth: 0, flags: 0 },
    );

    // b1 (mid): clobbers R10 with `mov $0x26, R10d; bt RDI, R10d; jb b2(fast); jmp b3(slow)`
    let b1_lo = mf.insts.len() as u32;
    let mut m_imm = m::minit(m::MI_MOVI, 4);
    m_imm.dst = x::R10;
    m_imm.imm_idx = mf.push_imm(0x26);
    m_imm.disp = 0x26;
    mf.insts.push(m_imm);
    let mut bt = m::minit(m::MI_BT_RR, 4);
    bt.src0 = x::R10;
    bt.src1 = x::RDI;
    bt.fl |= m::MIF_WFLAGS;
    mf.insts.push(bt);
    let mut j1 = m::minit(m::MI_JCC, 0);
    j1.sub = x::CC_B as u8;
    j1.disp = 2;
    mf.insts.push(j1);
    let mut jmp1 = m::minit(m::MI_JMP, 0);
    jmp1.disp = 3;
    mf.insts.push(jmp1);
    let b1_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock { lo: b1_lo, hi: b1_hi, succ0: 2, succ1: 3, lir_blk: 1, freq: 30, loop_depth: 0, flags: 0 },
    );

    // b2 (fast): reloads slot1 into RSI (sole-pred forwarded -> dead!), returns RAX = RSI
    let b2_lo = mf.insts.len() as u32;
    let mut ld1_f = m::minit(m::MI_SPILL_LD, 8);
    ld1_f.dst = x::RSI;
    ld1_f.disp = 1;
    mf.insts.push(ld1_f);
    let mut cp_f = m::minit(m::MI_COPY, 8);
    cp_f.dst = x::RAX;
    cp_f.src0 = x::RSI;
    mf.insts.push(cp_f);
    mf.insts.push(m::minit(m::MI_RET, 8));
    let b2_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock {
            lo: b2_lo,
            hi: b2_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 2,
            freq: 20,
            loop_depth: 0,
            flags: 0,
        },
    );

    // b3 (slow): reads both slot0 and slot1, returns sum in RAX
    let b3_lo = mf.insts.len() as u32;
    let mut ld0 = m::minit(m::MI_SPILL_LD, 8);
    ld0.dst = x::RAX;
    ld0.disp = 0;
    mf.insts.push(ld0);
    let mut ld1 = m::minit(m::MI_SPILL_LD, 8);
    ld1.dst = x::RCX;
    ld1.disp = 1;
    mf.insts.push(ld1);
    let mut add = m::minit(m::MI_ALU_RR, 8);
    add.sub = x::ADD as u8;
    add.dst = x::RAX;
    add.src0 = x::RAX;
    add.src1 = x::RCX;
    add.fl |= m::MIF_TIED | m::MIF_WFLAGS;
    mf.insts.push(add);
    mf.insts.push(m::minit(m::MI_RET, 8));
    let b3_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock {
            lo: b3_lo,
            hi: b3_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 3,
            freq: 80,
            loop_depth: 0,
            flags: 0,
        },
    );

    mf.ret_mask = 1u64 << x::RAX as u64;
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: false,
        cpu: Package::new(8).cpu,
        fb: x::IN,
        max_align: 8,
        out_size: 0,
        tail_ok: false,
        opt_tail: true,
        verify: true,
    };
    emit::post_ra_opt(&mut mf, &cfg);
    // b0 must have 0 live MI_SPILL_ST (both slot0 and slot1 sunk past the diamond into b3),
    // and b2 (fast) must have 0 live MI_SPILL_LD (slot1 forwarded across b0 -> b1 -> b2).
    let mut b0_st: u32 = 0;
    for i in mf.blocks[0].lo as usize..mf.blocks[0].hi as usize {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) == 0 && ins.op == m::MI_SPILL_ST {
            b0_st += 1;
        }
    }
    let mut b2_ld: u32 = 0;
    for i in mf.blocks[2].lo as usize..mf.blocks[2].hi as usize {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) == 0 && ins.op == m::MI_SPILL_LD {
            b2_ld += 1;
        }
    }
    assert(b0_st == 0, "both entry spill stores must sink past the short-circuit diamond into b3");
    assert(b2_ld == 0, "fast-path sole-predecessor spill load must be forwarded and deleted");
}

@test
fn test_post_ra_opt_spills_below_slots_shifts_low_disp_indexed_local() {
    // Regression test: when Pass 3.5 swaps RA spills ahead of local LIR slots (`[out_size..)`),
    // an indexed local-slot access folded with a negative constant offset (e.g. `a[i - 1]` ->
    // `[MEM_RSP + idx*8 + (slot_off - 8)]`, where `disp < out_size`) MUST still be shifted by
    // `sp_al`, while outgoing call args (`MEM_OUT`) MUST remain unshifted at `[0..out_size)`.
    let mut mf = m::MirFn::new();
    mf.spill_base = 0x100; // out_size = 0x50, local slots = [0x50..0x100)
    mf.slot_off.push(0);
    mf.slot_off.push(8);
    mf.nvregs = m::VREG_BASE;

    let b0_lo = mf.insts.len() as u32;
    // Hot spill store + reload of slot 0 (at spill_base=0x100 >= 128, moves to 0x50 < 128 -> disp8_gain > 0).
    let mut sst = m::minit(m::MI_SPILL_ST, 8);
    sst.src0 = x::RDI;
    sst.disp = 0;
    mf.insts.push(sst);
    // Outgoing stack arg at [MEM_OUT + 0x48] (< out_size = 0x50): must NOT shift!
    let mut ost = m::minit(m::MI_STORE, 8);
    ost.src0 = x::RSI;
    ost.base = m::MEM_OUT;
    ost.disp = 0x48;
    mf.insts.push(ost);
    // Call clobbers RDI so slot 0 stays live across the call and Pass 3.5 swaps spills below slots.
    mf.calls.push(
        m::MirCall {
            sym: 0,
            ext_kind: 0,
            is_indirect: false,
            is_tail: false,
            is_noret: false,
            has_al: false,
            al_count: 0,
            arg_mask: 1u64 << x::RDI as u64,
            ret_mask: 1u64 << x::RAX as u64,
            clob_mask: 1u64 << x::RDI as u64 | 1u64 << x::RSI as u64 | 1u64 << x::RCX as u64,
        },
    );
    let mut call = m::minit(m::MI_CALL, 8);
    call.imm_idx = 0;
    mf.insts.push(call);
    // Indexed local-slot load at [MEM_RSP + r8*8 + 0x48] (slot_off=0x50, offset=-8 -> disp=0x48 < out_size!): MUST shift!
    let mut lld = m::minit(m::MI_LOAD, 8);
    lld.dst = x::RAX;
    lld.base = m::MEM_RSP;
    lld.idx = x::R8;
    lld.scale = 3;
    lld.disp = 0x48;
    mf.insts.push(lld);
    let mut sld = m::minit(m::MI_SPILL_LD, 8);
    sld.dst = x::RCX;
    sld.disp = 0;
    mf.insts.push(sld);
    let mut add = m::minit(m::MI_ALU_RR, 8);
    add.sub = x::ADD as u8;
    add.dst = x::RAX;
    add.src0 = x::RAX;
    add.src1 = x::RCX;
    add.fl |= m::MIF_TIED | m::MIF_WFLAGS;
    mf.insts.push(add);
    mf.insts.push(m::minit(m::MI_RET, 8));
    let b0_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock {
            lo: b0_lo,
            hi: b0_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 0,
            freq: 1000,
            loop_depth: 1,
            flags: 0,
        },
    );

    mf.ret_mask = 1u64 << x::RAX as u64;
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: false,
        cpu: Package::new(8).cpu,
        fb: x::IN,
        max_align: 16,
        out_size: 0x50,
        tail_ok: false,
        opt_tail: true,
        verify: true,
    };
    emit::post_ra_opt(&mut mf, &cfg);
    assert(mf.spill_base == 0x50, "Pass 3.5 must swap spills below local slots (spill_base = out_size)");
    assert(mf.frame_bytes == 0x110, "frame_bytes must grow by sp_al (0x10)");
    let mut checked_out = false;
    let mut checked_loc = false;
    for i in mf.blocks[0].lo as usize..mf.blocks[0].hi as usize {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        if ins.op == m::MI_STORE && ins.base == m::MEM_OUT {
            assert(ins.disp == 0x48, "outgoing call arg MEM_OUT must remain unshifted at 0x48");
            checked_out = true;
        }
        if ins.op == m::MI_LOAD && ins.base == m::MEM_RSP {
            assert(
                ins.disp == 0x58,
                "indexed local slot MEM_RSP (disp=0x48 < out_size) must shift by sp_al (+0x10 -> 0x58)",
            );
            checked_loc = true;
        }
    }
    assert(checked_out && checked_loc, "both MEM_OUT and indexed MEM_RSP instructions must be present");
}

@test
fn post_ra_opt_pass29_does_not_rewrite_past_simd_write() {
    let mut mf = m::MirFn::new();
    let b0_lo = mf.insts.len() as u32;
    let imm16 = mf.push_imm(16);
    let mut mov16 = m::minit(m::MI_MOVI, 4);
    mov16.dst = x::RCX;
    mov16.imm_idx = imm16;
    mf.insts.push(mov16);
    let mut cp = m::minit(m::MI_COPY, 4);
    cp.dst = x::RBX;
    cp.src0 = x::RCX;
    mf.insts.push(cp);
    // `MI_SIMD` overwrites GP `RCX` (e.g. `vmovmskpd %ymm0, %ecx`): Pass 2.9 must not scan past it
    // and rewrite the trailing `MI_MOVZX RCX, RCX` to read `RBX`.
    let simd_idx = mf.simds.len() as u32;
    mf.simds.push(
        m::MirSimd {
            kind: m::MS_VOP_MASK,
            ty: 0,
            src_ty: 0,
            src_ty2: 0,
            aux: 0,
            clob: 0,
            imm0: 0,
            imm1: 0,
            w_lo: 0,
            w_len: 0,
        },
    );
    let mut mask = m::minit(m::MI_SIMD, 4);
    mask.dst = x::RCX;
    mask.src0 = 16;
    mask.src1 = 17;
    mask.imm_idx = simd_idx;
    mf.insts.push(mask);
    let mut zext = m::minit(m::MI_MOVZX, 8);
    zext.sub = 1;
    zext.dst = x::RCX;
    zext.src0 = x::RCX;
    mf.insts.push(zext);
    let mut add = m::minit(m::MI_ALU_RR, 8);
    add.sub = x::ADD as u8;
    add.dst = x::RAX;
    add.src0 = x::RAX;
    add.src1 = x::RCX;
    add.fl |= m::MIF_TIED | m::MIF_WFLAGS;
    mf.insts.push(add);
    let mut add2 = m::minit(m::MI_ALU_RR, 8);
    add2.sub = x::ADD as u8;
    add2.dst = x::RAX;
    add2.src0 = x::RAX;
    add2.src1 = x::RBX;
    add2.fl |= m::MIF_TIED | m::MIF_WFLAGS;
    mf.insts.push(add2);
    mf.insts.push(m::minit(m::MI_RET, 8));
    let b0_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock {
            lo: b0_lo,
            hi: b0_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 0,
            freq: 1000,
            loop_depth: 0,
            flags: 0,
        },
    );
    mf.ret_mask = 1u64 << x::RAX as u64;
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: true,
        cpu: Package::new(8).cpu,
        fb: x::IN,
        max_align: 16,
        out_size: 0,
        tail_ok: false,
        opt_tail: true,
        verify: true,
    };
    emit::post_ra_opt(&mut mf, &cfg);
    let mut found_zext = false;
    for i in mf.blocks[0].lo as usize..mf.blocks[0].hi as usize {
        let ins = mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 {
            continue;
        }
        if ins.op == m::MI_MOVZX {
            assert(ins.src0 == x::RCX, "MI_MOVZX after MI_SIMD must still read RCX, not RBX");
            found_zext = true;
        }
    }
    assert(found_zext, "MI_MOVZX after MI_SIMD must survive post_ra_opt");
}

@test
fn avx512_k1_cache_invalidates_across_intervening_vcmp() {
    let src = M"(lir ptr 8
sym @k1_clobber fn global
fn @k1_clobber
  sig (ptr, ptr, ptr) -> i64
b0(v0: ptr, v1: ptr, v2: ptr):
  v3 = load.v16i32 v0 align 0
  v4 = load.v16i32 v1 align 0
  v5 = vcmp.ult.v16i32 v3, v4
  v6 = vsel.v16i32 v5, v3, v4
  v7 = vcmp.ne.v16i32 v6, v4
  v8 = add.v16i32 v6, v7
  v9 = vcmp.ult.v16i32 v3, v4
  v10 = vsel.v16i32 v9, v8, v6
  store v10, v2 align 0
  v11 = iconst.i64 0
  ret v11
)";
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    pk.cpu.vector = 64;
    pk.cpu.sse41 = true;
    let sym = pk.find_symbol("k1_clobber");
    let cf = compile_fn_mir(&pk, sym, false);
    let mut k1_cmps: u32 = 0;
    let mut vsels: u32 = 0;
    let mut masked_bins: u32 = 0;
    for i in 0..cf.mf.insts.len() {
        let ins = cf.mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 || ins.op != m::MI_SIMD || ins.imm_idx as usize >= cf.mf.simds.len() {
            continue;
        }
        let ms = cf.mf.simds[ins.imm_idx as usize];
        if ms.kind == m::MS_K1_CMP {
            k1_cmps += 1;
        } else if ms.kind == m::MS_VSEL && (ms.aux & 2) != 0 {
            vsels += 1;
        } else if ms.kind == m::MS_VEC_BIN && (ms.aux & 0x400) != 0 {
            masked_bins += 1;
        }
    }
    assert_eq(vsels, 1);
    assert_eq(masked_bins, 1);
    assert_eq(k1_cmps, 1);
}

@test
fn mir_vextract_sse2_uses_sv0_not_sv1() {
    // Regression test: SSE2 non-zero-lane integer `emit_vextract` must use `SV0` (`xmm3`,
    // matching `CLOB_V1`) rather than `SV1` (`xmm4`), so live vectors allocated to `xmm4`
    // are never silently clobbered.
    let src = M"(lir ptr 8
sym @vext_sse2_live fn global
fn @vext_sse2_live
  sig (ptr, ptr) -> i64
b0(v0: ptr, v1: ptr):
  v2 = load.v4i32 v0 align 0
  v3 = load.v4i32 v0 +16 align 0
  v4 = load.v4i32 v0 +32 align 0
  v5 = load.v4i32 v0 +48 align 0
  v6 = load.v4i32 v0 +64 align 0
  v7 = load.v2i64 v0 +80 align 0
  v8 = vextract.1.i32 v2
  v9 = vextract.2.i32 v3
  v10 = vextract.3.i32 v4
  v11 = vextract.1.i32 v5
  v12 = vextract.2.i32 v6
  v13 = vextract.1.i64 v7
  v14 = add.v4i32 v2, v3
  v15 = add.v4i32 v4, v5
  v16 = add.v4i32 v14, v15
  v17 = add.v4i32 v16, v6
  store v17, v1 align 0
  store v7, v1 +16 align 0
  v18 = add.i32 v8, v9
  v19 = add.i32 v10, v11
  v20 = add.i32 v18, v19
  v21 = add.i32 v20, v12
  v22 = sext.i64 v21
  v23 = add.i64 v22, v13
  ret v23
)";
    let mut pk = parse_and_verify(src);
    pk.tail = true;
    pk.omit_fp = true;
    pk.cpu.vector = 16;
    pk.cpu.sse41 = false;
    let sym = pk.find_symbol("vext_sse2_live");
    let sv0 = m::FP_BASE + 3;
    let clob_v1 = 1u64 << sv0 as u64;
    for w in 0..2usize {
        let win = w == 1;
        let cf = compile_fn_mir(&pk, sym, win);
        let mut saw_vextract: u32 = 0;
        for i in 0..cf.mf.insts.len() {
            let ins = cf.mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 || ins.op != m::MI_SIMD {
                continue;
            }
            let ms = cf.mf.simds[ins.imm_idx as usize];
            if ms.kind == m::MS_VEXTRACT {
                saw_vextract += 1;
                assert_eq(ms.clob, clob_v1);
                assert(ins.src0 != sv0, "MS_VEXTRACT input aliased SV0");
            }
        }
        assert_eq(saw_vextract, 6);

        let mut obj = ob::Obj::new();
        let mut g = x64gen::Gen::new(&pk, &mut obj, win);
        assert(g.func(sym, false), "vext_sse2_live emission failed");
        let code = obj.secs[0].bytes[0..obj.secs[0].bytes.len()];
        let mut at: usize = 0;
        let mut line = String::new();
        let mut saw_pshufd_xmm3 = false;
        while at < code.len() {
            line.clear();
            let len = xa::disassemble(code, at, &mut line) as usize;
            assert(len > 0, "x64asm decode failed");
            let s = line.as_str();
            if s.starts_with("pshufd ") && s.ends_with(", %xmm3") {
                saw_pshufd_xmm3 = true;
            }
            assert(
                !(s.starts_with("pshufd ") && s.ends_with(", %xmm4")),
                format("SSE2 vextract clobbered SV1 (xmm4): {}", s).as_str(),
            );
            at += len;
        }
        assert(saw_pshufd_xmm3, "expected SSE2 vextract to use SV0 (xmm3)");
    }

    // AVX2 `nb > 16` `MS_VEXTRACT` also only requires `CLOB_V1`.
    let src_avx = M"(lir ptr 8
sym @vext_avx2 fn global
fn @vext_avx2
  sig (ptr) -> i32
b0(v0: ptr):
  v1 = load.v8i32 v0 align 0
  v2 = vextract.5.i32 v1
  ret v2
)";
    let mut pk2 = parse_and_verify(src_avx);
    pk2.tail = true;
    pk2.omit_fp = true;
    pk2.cpu.vector = 32;
    pk2.cpu.sse41 = true;
    let sym2 = pk2.find_symbol("vext_avx2");
    let cf2 = compile_fn_mir(&pk2, sym2, false);
    let mut saw_avx_ext = false;
    for i in 0..cf2.mf.insts.len() {
        let ins = cf2.mf.insts[i];
        if (ins.fl & m::MIF_DEAD) != 0 || ins.op != m::MI_SIMD {
            continue;
        }
        let ms = cf2.mf.simds[ins.imm_idx as usize];
        if ms.kind == m::MS_VEXTRACT {
            saw_avx_ext = true;
            assert_eq(ms.clob, clob_v1);
        }
    }
    assert(saw_avx_ext, "expected AVX2 MS_VEXTRACT");
}

@test
fn mir_vsel_const_mask_avx512_upper_uses_sg1() {
    // Regression test: `MS_VSEL` (`aux == 4`, constant mask) declares `CLOB_G1` (`SG1 = r11`)
    // on AVX-512; its upper-register path in `emit_vsel` must write `r11`, not `SG0` (`r10`).
    let src = M"(lir ptr 8
sym @vsel_dummy fn global
fn @vsel_dummy
  sig () -> i64
b0:
  v0 = iconst.i64 0
  ret v0
)";
    let mut pk = parse_and_verify(src);
    pk.cpu.vector = 64;
    pk.cpu.sse41 = true;
    let sym = pk.find_symbol("vsel_dummy");
    let mut obj = ob::Obj::new();
    let mut cr = place::Core::new(&pk, &mut obj, 48);
    let b = &pk.bodies[pk.syms[sym as usize].def as usize];
    cr.bp = b;

    let mut mf = m::MirFn::new();
    let ms = m::MirSimd {
        kind: m::MS_VSEL,
        ty: vec_type(T_I32, 8),
        src_ty: vec_type(T_I32, 8),
        src_ty2: T_NONE,
        aux: 4,
        clob: 1u64 << x::R11 as u64,
        imm0: 0xAA,
        imm1: 0,
        w_lo: 0,
        w_len: 0,
    };
    let sidx = mf.simds.len() as u32;
    mf.simds.push(ms);
    let mut ins = m::minit(m::MI_SIMD, 32);
    ins.dst = m::FP_BASE + 16;
    ins.src1 = m::FP_BASE + 1;
    ins.base = m::FP_BASE + 2;
    ins.imm_idx = sidx;
    ins.fl = m::MIF_FP;
    mf.insts.push(ins);
    mf.insts.push(m::minit(m::MI_RET, 0));
    mf.blocks.push(
        m::MBlock { lo: 0, hi: 2, succ0: m::NONE_BLK, succ1: m::NONE_BLK, lir_blk: 0, freq: 1, loop_depth: 0, flags: 0 },
    );

    let cfg = m::MirCfg {
        sym: sym,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: true,
        cpu: pk.cpu,
        fb: x::IN,
        max_align: 16,
        out_size: 0,
        tail_ok: false,
        opt_tail: false,
        verify: false,
    };
    let mut code = x::Code::new();
    let mut calls = Vector::<ob::OCall>::new();
    let mut jt = Vector::<(u32, u32, u32, u32)>::new();
    let mut cjt = Vector::<(u32, u32, u32, u32, u32, u32)>::new();
    let mut mem_stubs: [u32; 5] = [0; 5];
    let mut noret_rels = Vector::<u32>::new();
    let mut out = m::MirOut {
        called: false,
        has_ind_call: false,
        uses_ymm: false,
        warm_fall: false,
        stop: NONE,
        used_csr: 0,
        warm_csr: 0,
        spill_top: 0,
        frame_bytes: 0,
    };
    assert(
        emit::emit(
            &mf,
            &mut cr,
            &mut code,
            &mut calls,
            &mut jt,
            &mut cjt,
            &mut mem_stubs,
            &mut noret_rels,
            &cfg,
            &mut out,
        ),
        "emit_vsel upper path emission failed",
    );
    let bs = code.b[0..code.b.len()];
    // 1. `mov $0xaa, %r11d` (writes `SG1 = r11`, matching `CLOB_G1`; must not touch `SG0 = r10`).
    let mut line = String::new();
    let len0 = xa::disassemble(bs, 0, &mut line) as usize;
    assert(len0 > 0, "x64asm decode failed on mov_ri");
    let s0 = line.as_str();
    assert(s0.contains("r11"), format("expected emit_vsel upper path to write SG1 (r11), got: {}", s0).as_str());
    assert(!s0.contains("r10"), format("emit_vsel upper path clobbered SG0 (r10): {}", s0).as_str());
    // 2. `kmovb %r11d, %k1`: 3-byte VEX `C4 C1 79 92 CB` (R=1, X=1, B=0 -> r8..r15; ModRM 0xCB -> k1, r11).
    assert(len0 + 5 < bs.len(), "expected kmovb after mov_ri");
    assert_eq(bs[len0], 0xC4u8);
    assert_eq(bs[len0 + 1] & 0x20u8, 0u8); // VEX.B = 0 => high GP register (r8..r15)
    assert_eq(bs[len0 + 3], 0x92u8); // kmov{b,w,d,q} k, r32
    assert_eq(bs[len0 + 4] & 7u8, x::R11 & 7u8); // r/m == r11 (SG1), not r10 (SG0)
    // 3. `vpblendmd %ymm1, %ymm2, %ymm16 {%k1}`: 6-byte EVEX `62 E2 6D 29 64 C1`.
    let ev = len0 + 5;
    assert(ev + 6 <= bs.len(), "expected 6-byte EVEX vpblendmd after kmovb");
    assert_eq(bs[ev], 0x62u8); // EVEX prefix
    assert_eq(bs[ev + 1] & 0x10u8, 0u8); // R' = 0 => upper dst (ymm16..31)
    assert_eq(bs[ev + 3] & 7u8, 1u8); // opmask k1
    assert_eq(bs[ev + 4], 0x64u8); // vpblendmd
}

@test
fn mir_cvt_f2ui_preserves_full_ymm_zmm_scratch() {
    // Regression test: `CVT_F2UI` 64-bit slow path uses RA-clobbered scratch `SV0` (`xmm3`) rather than
    // spilling a live `xmm0`/`xmm1` onto the stack (which would otherwise zero upper YMM/ZMM lanes or
    // touch RSP in a red-zone / frame-pointerless function).
    let src = M"(lir ptr 8
sym @f2ui_dummy fn global
fn @f2ui_dummy
  sig () -> i64
b0:
  v0 = iconst.i64 0
  ret v0
)";
    let widths: [u32; 2] = [32, 64];
    for wi in 0..2usize {
        let vw = widths[wi];
        let mut pk = parse_and_verify(src);
        pk.cpu.vector = vw as u8;
        pk.cpu.sse41 = true;
        let sym = pk.find_symbol("f2ui_dummy");
        let mut obj = ob::Obj::new();
        let mut cr = place::Core::new(&pk, &mut obj, 48);
        let b = &pk.bodies[pk.syms[sym as usize].def as usize];
        cr.bp = b;

        let mut mf = m::MirFn::new();
        mf.uses_ymm = true;
        mf.uses_zmm = vw == 64;
        let mut ins = m::minit(m::MI_FP_CVT, 8);
        ins.sub = m::CVT_F2UI;
        ins.scale = 8;
        ins.dst = x::R8;
        ins.src0 = m::FP_BASE + 2;
        ins.disp = 1;
        mf.insts.push(ins);
        mf.insts.push(m::minit(m::MI_RET, 0));
        mf.blocks.push(
            m::MBlock {
                lo: 0,
                hi: 2,
                succ0: m::NONE_BLK,
                succ1: m::NONE_BLK,
                lir_blk: 0,
                freq: 1,
                loop_depth: 0,
                flags: 0,
            },
        );

        let cfg = m::MirCfg {
            sym: sym,
            win: true,
            sc_self: false,
            sc_wide_self: false,
            pm: false,
            omit_fp: true,
            avx: true,
            cpu: pk.cpu,
            fb: x::IN,
            max_align: 16,
            out_size: 0,
            tail_ok: false,
            opt_tail: false,
            verify: false,
        };
        let mut code = x::Code::new();
        let mut calls = Vector::<ob::OCall>::new();
        let mut jt = Vector::<(u32, u32, u32, u32)>::new();
        let mut cjt = Vector::<(u32, u32, u32, u32, u32, u32)>::new();
        let mut mem_stubs: [u32; 5] = [0; 5];
        let mut noret_rels = Vector::<u32>::new();
        let mut out = m::MirOut {
            called: false,
            has_ind_call: false,
            uses_ymm: false,
            warm_fall: false,
            stop: NONE,
            used_csr: 0,
            warm_csr: 0,
            spill_top: 0,
            frame_bytes: 0,
            max_slot_align: 0,
        };
        assert(
            emit::emit(
                &mf,
                &mut cr,
                &mut code,
                &mut calls,
                &mut jt,
                &mut cjt,
                &mut mem_stubs,
                &mut noret_rels,
                &cfg,
                &mut out,
            ),
            "CVT_F2UI emission failed",
        );
        let bs = code.b[0..code.b.len()];
        // Verify no `sub $imm8, %rsp` (`48 83 EC`) or `add $imm8, %rsp` (`48 83 C4`) scratch spill is emitted.
        let mut saw_rsp_adj = false;
        let mut off: usize = 0;
        while off + 3 <= bs.len() {
            if bs[off] == 0x48u8 && bs[off + 1] == 0x83u8 && (bs[off + 2] == 0xECu8 || bs[off + 2] == 0xC4u8) {
                saw_rsp_adj = true;
            }
            off += 1;
        }
        assert(!saw_rsp_adj, "CVT_F2UI should use SV0 scratch without touching rsp");
    }
}

// Regression test: `post_ra_opt` Pass 3 backward copy-destination retargeting must not rewrite an
// early-clobber / scratch-clobbering `BIT_POPCNT` destination into its scratch clobbers (`R10`,
// `R11`) or its read operand (`src0`), while still retargeting into a non-clobbered register.
@test
fn post_ra_opt_popcnt_early_clob_does_not_retarget_into_scratch() {
    let mut cpu = Package::new(8).cpu;
    cpu.vector = 16;
    cpu.popcnt = false;
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: false,
        cpu: cpu,
        fb: x::IN,
        max_align: 16,
        out_size: 0,
        tail_ok: false,
        opt_tail: false,
        verify: false,
    };

    // Case 1 & 2: `popcnt rdx, rdi` followed by `copy r10, rdx` (and `copy r11, rdx`) must keep
    // `popcnt.dst == rdx` and keep the copy alive.
    for target_reg in [x::R10 as u32, x::R11 as u32, x::RDI as u32] {
        let mut mf = m::MirFn::new();
        let mut p = m::minit(m::MI_BIT, 8);
        p.sub = m::BIT_POPCNT;
        p.dst = x::RDX;
        p.src0 = x::RDI;
        p.fl |= m::MIF_EARLY_CLOB | m::MIF_WFLAGS;
        mf.insts.push(p);

        let mut cp = m::minit(m::MI_COPY, 8);
        cp.dst = target_reg;
        cp.src0 = x::RDX;
        mf.insts.push(cp);

        mf.insts.push(m::minit(m::MI_RET, 8));
        mf.blocks.push(
            m::MBlock {
                lo: 0,
                hi: mf.insts.len() as u32,
                succ0: m::NONE_BLK,
                succ1: m::NONE_BLK,
                lir_blk: 0,
                freq: 1,
                loop_depth: 0,
                flags: 0,
            },
        );
        mf.ret_mask = 1u64 << target_reg as u64;

        emit::post_ra_opt(&mut mf, &cfg);
        assert_eq(mf.insts[0].dst, x::RDX as u32);
        assert((mf.insts[1].fl & m::MIF_DEAD) == 0, "copy into scratch/src must not be deleted");
    }

    // Case 3: `popcnt rdx, rdi; copy rcx, rdx; ret` (rcx live out) safely retargets into `rcx`.
    {
        let mut mf = m::MirFn::new();
        let mut p = m::minit(m::MI_BIT, 8);
        p.sub = m::BIT_POPCNT;
        p.dst = x::RDX;
        p.src0 = x::RDI;
        p.fl |= m::MIF_EARLY_CLOB | m::MIF_WFLAGS;
        mf.insts.push(p);

        let mut cp = m::minit(m::MI_COPY, 8);
        cp.dst = x::RCX;
        cp.src0 = x::RDX;
        mf.insts.push(cp);

        mf.insts.push(m::minit(m::MI_RET, 8));
        mf.blocks.push(
            m::MBlock {
                lo: 0,
                hi: mf.insts.len() as u32,
                succ0: m::NONE_BLK,
                succ1: m::NONE_BLK,
                lir_blk: 0,
                freq: 1,
                loop_depth: 0,
                flags: 0,
            },
        );
        mf.ret_mask = 1u64 << x::RCX as u64;

        emit::post_ra_opt(&mut mf, &cfg);
        assert_eq(mf.insts[0].dst, x::RCX as u32);
        assert((mf.insts[1].fl & m::MIF_DEAD) != 0, "copy into safe reg should be retargeted");
    }
}

// Regression test: `post_ra_opt` Pass 1c forward copy propagation must not substitute a scratch
// clobber register (`R10`/`R11` for `CVT_UI2F` u64->f64, `SV0` for `CVT_F2UI` f64->u64) into `src0`.
@test
fn post_ra_opt_pass1c_respects_fp_cvt_scratch_clobbers() {
    let mut cpu = Package::new(8).cpu;
    cpu.vector = 16;
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: false,
        cpu: cpu,
        fb: x::IN,
        max_align: 16,
        out_size: 0,
        tail_ok: false,
        opt_tail: false,
        verify: false,
    };

    // `copy rax, r10; cvt_ui2f xmm0, rax (scale=8)` must NOT propagate `r10` into `cvt.src0`.
    let mut mf = m::MirFn::new();
    let mut cp = m::minit(m::MI_COPY, 8);
    cp.dst = x::RAX;
    cp.src0 = x::R10;
    mf.insts.push(cp);

    let mut cvt = m::minit(m::MI_FP_CVT, 8);
    cvt.sub = m::CVT_UI2F;
    cvt.scale = 8;
    cvt.dst = m::FP_BASE;
    cvt.src0 = x::RAX;
    cvt.fl |= m::MIF_FP | m::MIF_WFLAGS;
    mf.insts.push(cvt);

    mf.insts.push(m::minit(m::MI_RET, 8));
    mf.blocks.push(
        m::MBlock {
            lo: 0,
            hi: mf.insts.len() as u32,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 0,
            freq: 1,
            loop_depth: 0,
            flags: 0,
        },
    );
    mf.ret_mask = 1u64 << m::FP_BASE as u64;

    emit::post_ra_opt(&mut mf, &cfg);
    assert_eq(mf.insts[1].src0, x::RAX as u32);
}

@test
fn x64mir_post_ra_opt_diamond_cse_64bit_movi_and_symaddr() {
    // Diamond CFG: b0 materializes 64-bit imm in RAX and symbol addr in RCX, branches to b1/b2
    // (neither clobbers RAX/RCX), merges at b3 which re-materializes the exact same 64-bit imm
    // into RAX (becomes dead) and same symbol addr into RDX (becomes 3-byte `MI_COPY RDX, RCX`).
    let mut mf = m::MirFn::new();
    let imm_big: i64 = 0x123456789ABCDEF0;
    let imm_i = mf.imm_pool.len() as u32;
    mf.imm_pool.push(imm_big);
    let sym_i = mf.syms.len() as u32;
    mf.syms.push(m::MirSym { lir_sym: 7, addend: 16, is_got: false });

    // b0: movabs rax, imm_big; lea rcx, [rip + sym7 + 16]; test rdi, rdi; jz b2
    let b0_lo = mf.insts.len() as u32;
    let mut i0 = m::minit(m::MI_MOVI, 8);
    i0.dst = x::RAX;
    i0.imm_idx = imm_i;
    mf.insts.push(i0);
    let mut i1 = m::minit(m::MI_SYMADDR, 8);
    i1.dst = x::RCX;
    i1.sub = 0;
    i1.disp = sym_i as i32;
    mf.insts.push(i1);
    let mut i2 = m::minit(m::MI_TEST_RR, 8);
    i2.src0 = x::RDI;
    i2.src1 = x::RDI;
    mf.insts.push(i2);
    let mut i3 = m::minit(m::MI_JCC, 0);
    i3.sub = x::CC_E as u8;
    i3.disp = 2;
    mf.insts.push(i3);
    let b0_hi = mf.insts.len() as u32;

    // b1: add rdi, 1; jmp b3
    let b1_lo = mf.insts.len() as u32;
    let mut i4 = m::minit(m::MI_ALU_RI, 8);
    i4.sub = x::ADD as u8;
    i4.dst = x::RDI;
    i4.src0 = x::RDI;
    i4.disp = 1;
    mf.insts.push(i4);
    let mut i5 = m::minit(m::MI_JMP, 0);
    i5.disp = 3;
    mf.insts.push(i5);
    let b1_hi = mf.insts.len() as u32;

    // b2: add rdi, 2; jmp b3
    let b2_lo = mf.insts.len() as u32;
    let mut i6 = m::minit(m::MI_ALU_RI, 8);
    i6.sub = x::ADD as u8;
    i6.dst = x::RDI;
    i6.src0 = x::RDI;
    i6.disp = 2;
    mf.insts.push(i6);
    let mut i7 = m::minit(m::MI_JMP, 0);
    i7.disp = 3;
    mf.insts.push(i7);
    let b2_hi = mf.insts.len() as u32;

    // b3: duplicate movabs rax, imm_big (must die); duplicate symaddr rdx (must become copy rdx, rcx);
    // add rax, rdx; ret
    let b3_lo = mf.insts.len() as u32;
    let dup_movi = mf.insts.len();
    let mut i8 = m::minit(m::MI_MOVI, 8);
    i8.dst = x::RAX;
    i8.imm_idx = imm_i;
    mf.insts.push(i8);
    let dup_sym = mf.insts.len();
    let mut i9 = m::minit(m::MI_SYMADDR, 8);
    i9.dst = x::RDX;
    i9.sub = 0;
    i9.disp = sym_i as i32;
    mf.insts.push(i9);
    let mut i10 = m::minit(m::MI_ALU_RR, 8);
    i10.sub = x::ADD as u8;
    i10.dst = x::RAX;
    i10.src0 = x::RAX;
    i10.src1 = x::RDX;
    mf.insts.push(i10);
    let i11 = m::minit(m::MI_RET, 8);
    mf.insts.push(i11);
    let b3_hi = mf.insts.len() as u32;

    mf.blocks.push(m::MBlock { lo: b0_lo, hi: b0_hi, succ0: 1, succ1: 2, lir_blk: 0, freq: 1, loop_depth: 0, flags: 0 });
    mf.blocks.push(
        m::MBlock { lo: b1_lo, hi: b1_hi, succ0: 3, succ1: m::NONE_BLK, lir_blk: 1, freq: 1, loop_depth: 0, flags: 0 },
    );
    mf.blocks.push(
        m::MBlock { lo: b2_lo, hi: b2_hi, succ0: 3, succ1: m::NONE_BLK, lir_blk: 2, freq: 1, loop_depth: 0, flags: 0 },
    );
    mf.blocks.push(
        m::MBlock {
            lo: b3_lo,
            hi: b3_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 3,
            freq: 1,
            loop_depth: 0,
            flags: 0,
        },
    );
    mf.ret_mask = 1u64 << x::RAX as u64;

    let mut cpu = Package::new(8).cpu;
    cpu.vector = 16;
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: false,
        cpu: cpu,
        fb: x::IN,
        max_align: 16,
        out_size: 0,
        tail_ok: false,
        opt_tail: false,
        verify: false,
    };
    emit::post_ra_opt(&mut mf, &cfg);

    assert((mf.insts[dup_movi].fl & m::MIF_DEAD) != 0, "duplicate 64-bit MI_MOVI across diamond merge must be deleted");
    assert_eq(mf.insts[dup_sym].op, m::MI_COPY);
    assert_eq(mf.insts[dup_sym].dst, x::RDX as u32);
    assert_eq(mf.insts[dup_sym].src0, x::RCX as u32);
}

// Verify scalar FP spill slots stay 8 bytes (never padded to 16-byte XMM slots) and
// `pre_ra_copy_prop` folds `MI_MOVZX`/`MI_MOVSX` of single-def `MI_MOVI` into direct `MI_MOVI`.
@test
fn mir_scalar_fp_spill_8b_and_movzx_movsx_const_fold() {
    let mut mf = m::MirFn::new();
    let v_src = mf.new_vreg(false);
    let v_neg = mf.new_vreg(false);
    let v_fp = mf.new_vreg(true);

    let b0_lo = mf.insts.len() as u32;
    let mut i0 = m::minit(m::MI_MOVI, 4);
    i0.dst = v_src;
    i0.imm_idx = mf.push_imm(0x120);
    i0.disp = 0x120;
    mf.insts.push(i0);

    let mut i1 = m::minit(m::MI_MOVI, 4);
    i1.dst = v_neg;
    i1.imm_idx = mf.push_imm(0xFF);
    i1.disp = 0xFF;
    mf.insts.push(i1);

    let zx_idx = mf.insts.len();
    let mut i2 = m::minit(m::MI_MOVZX, 4);
    i2.sub = 1;
    i2.dst = x::RSI;
    i2.src0 = v_src;
    mf.insts.push(i2);

    let sx32_idx = mf.insts.len();
    let mut i3 = m::minit(m::MI_MOVSX, 4);
    i3.sub = 1;
    i3.dst = x::RDX;
    i3.src0 = v_neg;
    mf.insts.push(i3);

    let sx64_idx = mf.insts.len();
    let mut i4 = m::minit(m::MI_MOVSX, 8);
    i4.sub = 1;
    i4.dst = x::RCX;
    i4.src0 = v_neg;
    mf.insts.push(i4);

    let mut i5 = m::minit(m::MI_COPY, 8);
    i5.dst = v_fp;
    i5.src0 = m::FP_BASE;
    i5.fl |= m::MIF_FP;
    mf.insts.push(i5);

    let ci = mf.calls.len() as u32;
    mf.calls.push(
        m::MirCall {
            sym: 0,
            ext_kind: 0,
            is_indirect: false,
            is_tail: false,
            is_noret: false,
            has_al: false,
            al_count: 0,
            arg_mask: 1u64 << x::RSI as u64 | 1u64 << x::RDX as u64 | 1u64 << x::RCX as u64,
            ret_mask: 0,
            clob_mask: 0xFFFF_0000u64,
        },
    );
    let mut i6 = m::minit(m::MI_CALL, 0);
    i6.imm_idx = ci;
    i6.fl |= m::MIF_WFLAGS;
    mf.insts.push(i6);

    let mut i7 = m::minit(m::MI_COPY, 8);
    i7.dst = m::FP_BASE;
    i7.src0 = v_fp;
    i7.fl |= m::MIF_FP;
    mf.insts.push(i7);

    let i8 = m::minit(m::MI_RET, 8);
    mf.insts.push(i8);
    let b0_hi = mf.insts.len() as u32;
    mf.blocks.push(
        m::MBlock {
            lo: b0_lo,
            hi: b0_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 0,
            freq: 1,
            loop_depth: 0,
            flags: 0,
        },
    );
    mf.ret_mask = 1u64 << m::FP_BASE as u64;

    let mut cpu = Package::new(8).cpu;
    cpu.vector = 16;
    let cfg = m::MirCfg {
        sym: 0,
        win: false,
        sc_self: false,
        sc_wide_self: false,
        pm: false,
        omit_fp: true,
        avx: false,
        cpu: cpu,
        fb: x::IN,
        max_align: 16,
        out_size: 0,
        tail_ok: false,
        opt_tail: false,
        verify: true,
    };
    isel::pre_ra_opt(&mut mf, &cfg);
    assert_eq(mf.insts[zx_idx].op, m::MI_MOVI);
    assert_eq(mf.imm_pool[mf.insts[zx_idx].imm_idx as usize], 0x20i64);
    assert_eq(mf.insts[sx32_idx].op, m::MI_MOVI);
    assert_eq(mf.imm_pool[mf.insts[sx32_idx].imm_idx as usize] as u64, 0xFFFFFFFFu64);
    assert_eq(mf.insts[sx64_idx].op, m::MI_MOVI);
    assert_eq(mf.imm_pool[mf.insts[sx64_idx].imm_idx as usize], -1i64);

    let mut ra_fn = gra::RaFunc::new();
    let mut ra_res = gra::RaResult::new();
    isel::build_ra_func(&mf, &mut ra_fn);
    let ra_cfg = m::build_ra_config(&mf, &cfg);
    assert(gra::solve(&mut ra_fn, &ra_cfg, &mut ra_res), "greedy_ra::solve succeeded");
    assert(gra::verify(&ra_fn, &ra_res, &ra_cfg), "greedy_ra::verify succeeded");
    assert_eq(ra_res.num_slots, 1u32);
    assert_eq(ra_res.slot_size[0], 8u8);
}

// Pure scalar branch edge copies to a strictly-forward non-rare, non-loop block hoist before
// `emit_cond` even when the other edge also has copies, avoiding a split edge trampoline block.
@test
fn test_branch_edge_copy_hoisting_x64() {
    let src = M"(lir ptr 8
sym @sink fn global
sym @guard_both_copies fn global
fn @guard_both_copies
  sig (i64) -> i64
b0(v0: i64):
  v1 = iconst.i64 1
  v2 = iconst.i64 0
  v3 = icmp.slt v0, v1
  br v3, b2(v2), b1(v1, v2)
b1(v4: i64, v5: i64):
  v6 = call.i64 @sink(v4, v5) : (i64, i64) -> i64
  jmp b2(v6)
b2(v7: i64):
  ret v7
)";
    let mut err = String::new();
    let pk_opt = lparse::parse(src, &mut err);
    assert(pk_opt.is_some(), err.as_str());
    let pk = pk_opt.unwrap();
    let sym = pk.find_symbol("guard_both_copies");
    // 3 LIR blocks + at most 1 edge block (for the fallthrough `b1` copies); the hoisted `b2`
    // edge must NOT allocate a 5th block.
    let cf_sysv = compile_fn_mir(&pk, sym, false);
    assert(cf_sysv.mf.blocks.len() <= 4, format("got {} blocks", cf_sysv.mf.blocks.len()).as_str());
    let cf_win = compile_fn_mir(&pk, sym, true);
    assert(cf_win.mf.blocks.len() <= 4, format("got {} blocks", cf_win.mf.blocks.len()).as_str());
}
