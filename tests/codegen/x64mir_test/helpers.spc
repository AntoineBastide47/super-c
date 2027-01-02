// Shared x86-64 MIR simulator (`Sim`), compilation/decode harnesses, and differential oracles.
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
import target::sysv as cc;
import target::win64 as w64;
import target::intrin as intrin;
import target::native as nat;
import target::table as tgt;
import ast::ast as ast;
import std::float as fl;

pub(module) const R14: u8 = 14;
pub(module) const R15: u8 = 15;

// SysV CSRs: rbx(3), rbp(5), r12..r15(12..15).
pub(module) const SYSV_CSR_MASK: u64 = 0x0000_F028u64;
// Win64 CSRs: rbx(3), rbp(5), rsi(6), rdi(7), r12..r15(12..15), xmm6..xmm15(22..31).
pub(module) const WIN64_CSR_MASK: u64 = 0xFFC0_F0E8u64;

pub(module) const SIM_MEM_SIZE: usize = 65536;
pub(module) const SIM_DATA_BASE: u64 = 256;
pub(module) const SIM_STACK_TOP: u64 = 64512; // leaves 1024B above for top-level stack args & sret buffers
pub(module) const SIM_DEFAULT_MAX_STEPS: u64 = 100000;

pub(module) const fn abi_csr_mask(win: bool) u64 {
    return ast::pick(win, WIN64_CSR_MASK, SYSV_CSR_MASK);
}

pub(module) const fn mask_sz(v: u64, sz: u8) u64 {
    return switch sz {
        1 => v & 0xFFu64,
        2 => v & 0xFFFFu64,
        4 => v & 0xFFFF_FFFFu64,
        _ => v,
    };
}

pub(module) const fn sext_sz(v: u64, sz: u8) i64 {
    return switch sz {
        1 => (v as u8) as i8,
        2 => (v as u16) as i16,
        4 => (v as u32) as i32,
        _ => v as i64,
    };
}

pub(module) const fn sign_bit(v: u64, sz: u8) bool {
    return switch sz {
        1 => (v & 0x80u64) != 0,
        2 => (v & 0x8000u64) != 0,
        4 => (v & 0x8000_0000u64) != 0,
        _ => (v & 0x8000_0000_0000_0000u64) != 0,
    };
}

pub(module) const fn even_parity(b: u8) bool {
    return ((b as u32).count_ones() & 1) == 0;
}

pub(module) const fn max_unsigned_sz(sz: u8) u64 {
    return switch sz {
        1 => 0xFFu64,
        2 => 0xFFFFu64,
        4 => 0xFFFF_FFFFu64,
        _ => 0xFFFF_FFFF_FFFF_FFFFu64,
    };
}

pub(module) const fn read_imm(mf: &m::MirFn, mi: &m::MInst) i64 {
    if mi.imm_idx != m::NO_REG && mi.imm_idx as usize < mf.imm_pool.len() {
        return mf.imm_pool[mi.imm_idx as usize];
    }
    return mi.disp;
}

pub(module) const fn read_store_imm(mf: &m::MirFn, mi: &m::MInst) i64 {
    if mi.imm_idx != m::NO_REG && mi.imm_idx as usize < mf.imm_pool.len() {
        return mf.imm_pool[mi.imm_idx as usize];
    }
    return mi.imm_idx as i32;
}

// One compiled MIR function plus its RA metrics, emitted machine code, and ABI layout.
pub(module) struct CompiledFn {
    pub(module) sym: u32,
    pub(module) ret_ty: u8,
    pub(module) mf: m::MirFn,
    pub(module) ra_res: gra::RaResult,
    pub(module) code: x::Code,
    pub(module) lay: ab::CallLayout,
    pub(module) body_syms: Vector<u32>, // copy of LIR `Body.syms` for resolving `MirCall.sym` / `MirSym.lir_sym`
}

pub(module) struct MirCheckStats {
    pub(module) spills: u32,
    pub(module) coalesced: u32,
    pub(module) remats: u32,
    pub(module) folded: u32,
}

extend MirCheckStats as Copy {}

// ---- Full Self-Contained x86-64 MIR Semantic Simulator ----

pub(module) struct Sim {
    pub(module) gp: [u64; 16],
    pub(module) xmm: [u64; 16],
    pub(module) xmm_hi: [u64; 16],
    pub(module) zf: bool,
    pub(module) sf: bool,
    pub(module) cf: bool,
    pub(module) of: bool,
    pub(module) pf: bool,
    pub(module) mem: Vector<u8>,
    pub(module) fb_addr: u64,
    pub(module) steps: u64,
    pub(module) max_steps: u64,
    pub(module) win: bool,
    pub(module) depth: u32,
    pub(module) sym_addr: Vector<u64>, // pkg_sym -> simulated address
    pub(module) sym_to_fn: Vector<u32>, // pkg_sym -> index in `fns` (NONE if not defined)
    pub(module) err: String,
}

extend Sim {
    pub(module) fn new(win: bool) Sim {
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

    pub(module) fn init_package(self: &mut Self, p: &Package, fns: &Vector<CompiledFn>) {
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

    pub(module) fn fail(self: &mut Self, msg: str) bool {
        if self.err.len() == 0 {
            self.err.push_str(msg);
        }
        return false;
    }

    pub(module) fn get_gp(self: &mut Self, r: u32) u64 {
        if r >= 16 {
            let _ = self.fail("sim: invalid GP register index");
            return 0;
        }
        return self.gp[r as usize];
    }

    pub(module) fn set_gp_full(self: &mut Self, r: u32, v: u64) bool {
        if r >= 16 {
            return self.fail("sim: invalid GP dst register index");
        }
        self.gp[r as usize] = v;
        return true;
    }

    pub(module) fn set_gp_sz(self: &mut Self, r: u32, v: u64, sz: u8) bool {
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

    pub(module) fn get_xmm(self: &mut Self, r: u32) u64 {
        if r < m::FP_BASE || r >= m::FP_BASE + 16 {
            let _ = self.fail("sim: invalid XMM register index");
            return 0;
        }
        return self.xmm[(r - m::FP_BASE) as usize];
    }

    pub(module) fn set_xmm(self: &mut Self, r: u32, v: u64) bool {
        if r < m::FP_BASE || r >= m::FP_BASE + 16 {
            return self.fail("sim: invalid XMM dst register index");
        }
        self.xmm[(r - m::FP_BASE) as usize] = v;
        self.xmm_hi[(r - m::FP_BASE) as usize] = 0;
        return true;
    }

    pub(module) fn set_xmm16(self: &mut Self, r: u32, lo: u64, hi: u64) bool {
        if r < m::FP_BASE || r >= m::FP_BASE + 16 {
            return self.fail("sim: invalid XMM dst register index");
        }
        self.xmm[(r - m::FP_BASE) as usize] = lo;
        self.xmm_hi[(r - m::FP_BASE) as usize] = hi;
        return true;
    }

    pub(module) fn load_le(self: &mut Self, addr: u64, sz: u8) u64 {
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

    pub(module) fn store_le(self: &mut Self, addr: u64, sz: u8, val: u64) bool {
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

    pub(module) fn resolve_mir_sym(self: &mut Self, mf: &m::MirFn, body_syms: []u32, sym_idx: i32) u64 {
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

    pub(module) fn eff_addr(self: &mut Self, mf: &m::MirFn, body_syms: []u32, mi: &m::MInst) u64 {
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

    pub(module) const fn eval_cc(self: &Self, cc: u8) bool {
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

    pub(module) const fn set_logic_flags(self: &mut Self, res: u64, sz: u8) {
        self.cf = false;
        self.of = false;
        self.zf = res == 0;
        self.sf = sign_bit(res, sz);
        self.pf = even_parity(res as u8);
    }

    // Execute two-address ALU op `sub` (x64::ADD..CMP) updating EFLAGS; returns `(res, writes_dst)`.
    pub(module) fn exec_alu(self: &mut Self, sub: u8, sz: u8, a_raw: u64, b_raw: u64) (u64, bool) {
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

    pub(module) fn exec_shift(self: &mut Self, sub: u8, sz: u8, a_raw: u64, raw_cnt: u64) u64 {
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

    pub(module) const fn exec_imul(self: &mut Self, sz: u8, fl: u16, a_raw: u64, b_raw: u64) u64 {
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

    pub(module) fn exec_fp_alu(self: &mut Self, sub: u8, sz: u8, a_bits: u64, b_bits: u64) u64 {
        if sz == 4 {
            if sub == m::FP_NEG {
                return a_bits & 0xFFFF_FFFFu64 ^ 0x8000_0000u64;
            }
            if sub == m::FP_ABS {
                return a_bits & 0x7FFF_FFFFu64;
            }
            if sub == m::FP_ANDPS {
                return a_bits & b_bits & 0xFFFF_FFFFu64;
            }
            if sub == m::FP_ANDNPS {
                return ~a_bits & b_bits & 0xFFFF_FFFFu64;
            }
            if sub == m::FP_ORPS {
                return (a_bits | b_bits) & 0xFFFF_FFFFu64;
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
        if sub == m::FP_ABS {
            return a_bits & 0x7FFF_FFFF_FFFF_FFFFu64;
        }
        if sub == m::FP_ANDPS {
            return a_bits & b_bits;
        }
        if sub == m::FP_ANDNPS {
            return ~a_bits & b_bits;
        }
        if sub == m::FP_ORPS {
            return a_bits | b_bits;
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

    pub(module) const fn exec_fp_cmp(self: &mut Self, sz: u8, a_bits: u64, b_bits: u64) {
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

    pub(module) fn exec_fp_cvt(self: &mut Self, mi: &m::MInst) bool {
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

    pub(module) fn exec_ext_call(self: &mut Self, kind: u8) bool {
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
    pub(module) fn exec_mir(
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
    pub(module) fn run_entry(self: &mut Self, fns: &Vector<CompiledFn>, entry_idx: usize, args: []u64) Option<u64> {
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

pub(module) fn parse_and_verify(text: str) Package {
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

pub(module) fn verify_x64asm_decode(bytes: []u8, label: str) {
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

pub(module) fn classify_sig(
    win: bool,
    sc: bool,
    sc_wide: bool,
    b: &Body,
    sig: u32,
    ptr: u32,
    vregs: u32,
    out: &mut ab::CallLayout,
) {
    if win {
        w64::classify(b, sig, ptr, sc, sc_wide, out);
    } else {
        cc::classify(b, sig, ptr, vregs, sc_wide, out);
    }
}

pub(module) fn compile_fn_mir(p: &Package, sym: u32, win: bool) CompiledFn {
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

pub(module) fn verify_elf_coff_objects(p: &Package) {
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

pub(module) fn check_mir_vs_eval(src: str, fn_name: str, args: []u64, win: bool) MirCheckStats {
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

pub(module) fn check_mir_both_abis(src: str, fn_name: str, args: []u64) (MirCheckStats, MirCheckStats) {
    let s_sysv = check_mir_vs_eval(src, fn_name, args, false);
    let s_win = check_mir_vs_eval(src, fn_name, args, true);
    let p = parse_and_verify(src);
    verify_elf_coff_objects(&p);
    return (s_sysv, s_win);
}
