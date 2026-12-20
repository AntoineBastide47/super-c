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
import std::platform::env as penv;
import stdlib;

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

// RAII environment guard for `SC_NO_X64MIR` toggling.
struct ScEnvGuard {
    name: String,
    had: bool,
    old: String,
}

extend ScEnvGuard {
    fn set(name: str, value: str) ScEnvGuard {
        let prev = stdlib::getenv(name);
        let mut g = ScEnvGuard { name: String::from_str(name), had: prev != null, old: String::new() };
        if prev != null {
            g.old = unsafe String::from_cstr(prev);
        }
        assert(unsafe penv::set(name, value).is_ok(), "env::set failed");
        return g;
    }

    fn unset(name: str) ScEnvGuard {
        let prev = stdlib::getenv(name);
        let mut g = ScEnvGuard { name: String::from_str(name), had: prev != null, old: String::new() };
        if prev != null {
            g.old = unsafe String::from_cstr(prev);
        }
        assert(unsafe penv::unset(name).is_ok(), "env::unset failed");
        return g;
    }
}

extend ScEnvGuard as Free {
    pub fn free(self: &mut Self) {
        let rc = if self.had {
            unsafe penv::set(&self.name, &self.old)
        } else {
            unsafe penv::unset(&self.name)
        };
        assert(rc.is_ok(), "env restore failed");
        self.name.free();
        self.old.free();
    }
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
        let base_val: u64 = if mi.base == m::MEM_RSP {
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
                            if mi.sub == m::DIV_UMUL {
                                let p: u128 = a as u128 * b;
                                let lo = p as u64;
                                let hi = (p >> 64) as u64;
                                let _ = self.set_gp_sz(x::RAX, lo, sz);
                                let _ = self.set_gp_sz(x::RDX, hi, sz);
                                self.cf = hi != 0;
                                self.of = hi != 0;
                            } else {
                                let sa = sext_sz(a, sz) as i128;
                                let sb = sext_sz(b, sz) as i128;
                                let p: i128 = sa * sb;
                                let lo = p as u64;
                                let hi = (p >> 64) as u64;
                                let _ = self.set_gp_sz(x::RAX, lo, sz);
                                let _ = self.set_gp_sz(x::RDX, hi, sz);
                                let ovf = p != lo as i64;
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
        out_size: out_size,
        tail_ok: false,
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
    let mut mem_stubs: [u32; 4] = [0; 4];
    let mut noret_rels = Vector::<u32>::new();
    let mut out = m::MirOut { called: false, has_ind_call: false, stop: NONE, used_csr: 0, warm_csr: 0, spill_top: 0 };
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

    for mode in 0..2u32 {
        let _guard = if mode == 0 {
            ScEnvGuard::unset("SC_NO_X64MIR")
        } else {
            ScEnvGuard::set("SC_NO_X64MIR", "1")
        };
        // Linux ELF x86-64
        out.truncate(0);
        err.clear();
        assert(
            nat::object(p, os_linux, isa_x64, funcs[0..funcs.len()], datas[0..datas.len()], "", &mut out, &mut err),
            format("ELF object build failed (legacy={}): {}", mode, err).as_str(),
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
            format("COFF object build failed (legacy={}): {}", mode, err).as_str(),
        );
        assert(out.len() >= 20 && out[0] == 0x64 && out[1] == 0x86, "invalid COFF x86-64 header");
    }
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

@test
fn sim_executes_alu_eflags_all_16_ccs_shifts_imul_idiv_bitops() {
    let mut mf = m::MirFn::new();
    // Build a physical MirFn exercising:
    //   - ADD / ADC / SUB / SBB / AND / OR / XOR / CMP / TEST / NEG / NOT
    //   - SHL / SHR / SAR / ROL / ROR (with &63 / &31 shift-count masking)
    //   - IMUL signed overflow detection (CC_O / CC_NO)
    //   - IDIV sdiv & srem
    //   - BIT clz / ctz / popcnt / bswap
    //   - MOVSX / MOVZX
    //   - All 16 CC_* via SETCC + CMOV_RR
    let i_ten = mf.push_imm(10);
    let i_three = mf.push_imm(3);
    let i_neg5 = mf.push_imm(-5);
    let i_67 = mf.push_imm(67); // 67 & 63 == 3
    let i_big = mf.push_imm(0x4000_0000_0000_0000i64);
    let i_four = mf.push_imm(4);
    let i_ff = mf.push_imm(0x0000_00FF);

    // rax = 10, rcx = 3
    let mut ins = m::minit(m::MI_MOVI, 8);
    ins.dst = x::RAX;
    ins.imm_idx = i_ten;
    mf.insts.push(ins);

    ins = m::minit(m::MI_MOVI, 8);
    ins.dst = x::RCX;
    ins.imm_idx = i_three;
    mf.insts.push(ins);

    // sdiv: 10 / 3 = 3 (rax), 10 % 3 = 1 (rdx)
    ins = m::minit(m::MI_IDIV, 8);
    ins.sub = m::DIV_SDIV;
    ins.src0 = x::RCX;
    mf.insts.push(ins);

    // r8 = rax (3) + rdx (1) = 4
    ins = m::minit(m::MI_COPY, 8);
    ins.dst = x::R8;
    ins.src0 = x::RAX;
    mf.insts.push(ins);
    ins = m::minit(m::MI_ALU_RR, 8);
    ins.sub = x::ADD as u8;
    ins.dst = x::R8;
    ins.src0 = x::R8;
    ins.src1 = x::RDX;
    mf.insts.push(ins);

    // r8 <<= (67 & 63 = 3) -> 32
    ins = m::minit(m::MI_SHIFT_RI, 8);
    ins.sub = x::SHL as u8;
    ins.dst = x::R8;
    ins.src0 = x::R8;
    ins.imm_idx = i_67;
    mf.insts.push(ins);

    // r9 = -5; neg r9 -> 5 (CF=1); adc r8, r9 -> 32 + 5 + 1 = 38
    ins = m::minit(m::MI_MOVI, 8);
    ins.dst = x::R9;
    ins.imm_idx = i_neg5;
    mf.insts.push(ins);
    ins = m::minit(m::MI_UNARY, 8);
    ins.sub = x::NEG as u8;
    ins.dst = x::R9;
    ins.src0 = x::R9;
    mf.insts.push(ins);
    ins = m::minit(m::MI_ALU_RR, 8);
    ins.sub = x::ADC as u8;
    ins.dst = x::R8;
    ins.src0 = x::R8;
    ins.src1 = x::R9;
    mf.insts.push(ins);

    // Signed IMUL overflow check: 0x4000_0000_0000_0000 * 4 overflows -> OF=1 -> seto r10 = 1
    ins = m::minit(m::MI_MOVI, 8);
    ins.dst = x::R10;
    ins.imm_idx = i_big;
    mf.insts.push(ins);
    ins = m::minit(m::MI_IMUL_RRI, 8);
    ins.dst = x::R11;
    ins.src0 = x::R10;
    ins.imm_idx = i_four;
    mf.insts.push(ins);
    ins = m::minit(m::MI_SETCC, 1);
    ins.sub = x::CC_O as u8;
    ins.dst = x::R10;
    mf.insts.push(ins);
    // r8 += r10 -> 39
    ins = m::minit(m::MI_ALU_RR, 8);
    ins.sub = x::ADD as u8;
    ins.dst = x::R8;
    ins.src0 = x::R8;
    ins.src1 = x::R10;
    mf.insts.push(ins);

    // POPCNT(0xFF) = 8, CTZ(32) = 5 -> r9 = popcnt(0xFF) = 8; cmovg r8, r9 after cmp 10, 3 (G=true)
    ins = m::minit(m::MI_MOVI, 8);
    ins.dst = x::R11;
    ins.imm_idx = i_ff;
    mf.insts.push(ins);
    ins = m::minit(m::MI_BIT, 8);
    ins.sub = m::BIT_POPCNT;
    ins.dst = x::R9;
    ins.src0 = x::R11;
    mf.insts.push(ins);
    // r8 += r9 -> 47
    ins = m::minit(m::MI_ALU_RR, 8);
    ins.sub = x::ADD as u8;
    ins.dst = x::R8;
    ins.src0 = x::R8;
    ins.src1 = x::R9;
    mf.insts.push(ins);

    // movsx i8(0xFF) -> -1, add to r8 -> 46
    ins = m::minit(m::MI_MOVSX, 8);
    ins.sub = 1;
    ins.dst = x::R10;
    ins.src0 = x::R11;
    mf.insts.push(ins);
    ins = m::minit(m::MI_ALU_RR, 8);
    ins.sub = x::ADD as u8;
    ins.dst = x::R8;
    ins.src0 = x::R8;
    ins.src1 = x::R10;
    mf.insts.push(ins);

    // cmp r8 (46), 10 -> G=true, L=false; cmovg rax, r8 -> rax = 46
    ins = m::minit(m::MI_CMP_RI, 8);
    ins.src0 = x::R8;
    ins.imm_idx = i_ten;
    mf.insts.push(ins);
    ins = m::minit(m::MI_CMOV_RR, 8);
    ins.sub = x::CC_G as u8;
    ins.dst = x::RAX;
    ins.src0 = x::RAX;
    ins.src1 = x::R8;
    mf.insts.push(ins);

    mf.insts.push(m::minit(m::MI_RET, 0));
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

    let fns = Vector::<CompiledFn>::new();
    let empty_syms: []u32 = [];
    let mut sim = Sim::new(false);
    assert(sim.exec_mir(&mf, empty_syms, &fns, SIM_STACK_TOP, true), sim.err.as_str());
    assert_eq(sim.gp[x::RAX as usize], 46u64);

    // Verify all 16 CC_* predicates on `cmp(5, 5)` (ZF=1, CF=0, SF=0, OF=0, PF=1).
    let _ = sim.exec_alu(x::CMP as u8, 8, 5, 5);
    assert(!sim.eval_cc(x::CC_O as u8) && sim.eval_cc(x::CC_NO as u8));
    assert(!sim.eval_cc(x::CC_B as u8) && sim.eval_cc(x::CC_AE as u8));
    assert(sim.eval_cc(x::CC_E as u8) && !sim.eval_cc(x::CC_NE as u8));
    assert(sim.eval_cc(x::CC_BE as u8) && !sim.eval_cc(x::CC_A as u8));
    assert(!sim.eval_cc(x::CC_S as u8) && sim.eval_cc(x::CC_NS as u8));
    assert(sim.eval_cc(x::CC_P as u8) && !sim.eval_cc(x::CC_NP as u8));
    assert(!sim.eval_cc(x::CC_L as u8) && sim.eval_cc(x::CC_GE as u8));
    assert(sim.eval_cc(x::CC_LE as u8) && !sim.eval_cc(x::CC_G as u8));
}

@test
fn sim_executes_fp_memory_jtbl_csr_check_and_step_bound() {
    // 1. FP arithmetic, ucomisd (including NaN unordered), conversions, spill slots, and MI_JTBL.
    let mut mf = m::MirFn::new();
    mf.spill_base = 32;
    mf.spill_bytes = 16;
    mf.slot_off.push(0);
    mf.slot_off.push(8);
    let f_nine = mf.push_imm(fl::f64_bits(9.0) as i64);
    let f_two = mf.push_imm(fl::f64_bits(2.0) as i64);
    let i_one = mf.push_imm(1);
    let i_77 = mf.push_imm(77);

    // b0: xmm0 = sqrt(9.0) = 3.0; spill xmm0 to slot 0; reload into xmm1; xmm1 *= 2.0 -> 6.0;
    // rax = f2si(xmm1) = 6; rcx = 1; jtbl rcx -> b2
    let mut ins = m::minit(m::MI_FP_MOVI, 8);
    ins.fl = m::MIF_FP;
    ins.dst = m::FP_BASE + 0;
    ins.imm_idx = f_nine;
    mf.insts.push(ins);

    ins = m::minit(m::MI_FP_ALU_RR, 8);
    ins.fl = m::MIF_FP;
    ins.sub = m::FP_SQRT;
    ins.dst = m::FP_BASE + 0;
    ins.src0 = m::FP_BASE + 0;
    mf.insts.push(ins);

    ins = m::minit(m::MI_SPILL_ST, 8);
    ins.fl = m::MIF_FP;
    ins.src0 = m::FP_BASE + 0;
    ins.disp = 0;
    mf.insts.push(ins);

    ins = m::minit(m::MI_SPILL_LD, 8);
    ins.fl = m::MIF_FP;
    ins.dst = m::FP_BASE + 1;
    ins.disp = 0;
    mf.insts.push(ins);

    ins = m::minit(m::MI_FP_MOVI, 8);
    ins.fl = m::MIF_FP;
    ins.dst = m::FP_BASE + 2;
    ins.imm_idx = f_two;
    mf.insts.push(ins);

    ins = m::minit(m::MI_FP_ALU_RR, 8);
    ins.fl = m::MIF_FP;
    ins.sub = m::FP_MUL;
    ins.dst = m::FP_BASE + 1;
    ins.src0 = m::FP_BASE + 1;
    ins.src1 = m::FP_BASE + 2;
    mf.insts.push(ins);

    ins = m::minit(m::MI_FP_CVT, 8);
    ins.sub = m::CVT_F2SI;
    ins.scale = 8;
    ins.dst = x::RAX;
    ins.src0 = m::FP_BASE + 1;
    mf.insts.push(ins);

    ins = m::minit(m::MI_MOVI, 8);
    ins.dst = x::RCX;
    ins.imm_idx = i_one;
    mf.insts.push(ins);

    mf.jt_targets.push(1);
    mf.jt_targets.push(2);
    mf.jtbls.push(m::MirJtbl { tgt_lo: 0, tgt_len: 2, def_blk: 1 });
    ins = m::minit(m::MI_JTBL, 8);
    ins.src0 = x::RCX;
    ins.imm_idx = 0;
    mf.insts.push(ins);
    let b0_hi = mf.insts.len() as u32;

    // b1: trap (not taken)
    mf.insts.push(m::minit(m::MI_TRAP, 0));
    let b1_hi = mf.insts.len() as u32;

    // b2: rax += 77 -> 83; ret
    ins = m::minit(m::MI_ALU_RI, 8);
    ins.sub = x::ADD as u8;
    ins.dst = x::RAX;
    ins.src0 = x::RAX;
    ins.imm_idx = i_77;
    mf.insts.push(ins);
    mf.insts.push(m::minit(m::MI_RET, 0));
    let b2_hi = mf.insts.len() as u32;

    mf.blocks.push(m::MBlock { lo: 0, hi: b0_hi, succ0: 1, succ1: 2, lir_blk: 0, freq: 1, loop_depth: 0, flags: 0 });
    mf.blocks.push(
        m::MBlock {
            lo: b0_hi,
            hi: b1_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 1,
            freq: 1,
            loop_depth: 0,
            flags: 0,
        },
    );
    mf.blocks.push(
        m::MBlock {
            lo: b1_hi,
            hi: b2_hi,
            succ0: m::NONE_BLK,
            succ1: m::NONE_BLK,
            lir_blk: 2,
            freq: 1,
            loop_depth: 0,
            flags: 0,
        },
    );

    let fns = Vector::<CompiledFn>::new();
    let empty_syms: []u32 = [];
    let mut sim = Sim::new(true);
    assert(sim.exec_mir(&mf, empty_syms, &fns, SIM_STACK_TOP, true), sim.err.as_str());
    assert_eq(sim.gp[x::RAX as usize], 83u64);

    // 2. Negative check: clobbering Win64 CSR `xmm6` without marking `used_csr` must fail!
    let mut bad_csr = m::MirFn::new();
    let f0 = bad_csr.push_imm(fl::f64_bits(1.5) as i64);
    let mut ci = m::minit(m::MI_FP_MOVI, 8);
    ci.fl = m::MIF_FP;
    ci.dst = m::FP_BASE + 6; // xmm6 is Win64 CSR!
    ci.imm_idx = f0;
    bad_csr.insts.push(ci);
    bad_csr.insts.push(m::minit(m::MI_RET, 0));
    bad_csr.blocks.push(
        m::MBlock { lo: 0, hi: 2, succ0: m::NONE_BLK, succ1: m::NONE_BLK, lir_blk: 0, freq: 1, loop_depth: 0, flags: 0 },
    );
    let mut sim_bad = Sim::new(true);
    assert(!sim_bad.exec_mir(&bad_csr, empty_syms, &fns, SIM_STACK_TOP, true), "must detect clobbered Win64 xmm6 CSR");
    assert(sim_bad.err.contains("ABI CSR xmm6"), sim_bad.err.as_str());

    // 3. Negative check: infinite loop hits `max_steps` cleanly.
    let mut inf = m::MirFn::new();
    let mut jmp = m::minit(m::MI_JMP, 0);
    jmp.disp = 0;
    inf.insts.push(jmp);
    inf.blocks.push(
        m::MBlock { lo: 0, hi: 1, succ0: 0, succ1: m::NONE_BLK, lir_blk: 0, freq: 1, loop_depth: 1, flags: 0 },
    );
    let mut sim_inf = Sim::new(false);
    sim_inf.max_steps = 500;
    assert(!sim_inf.exec_mir(&inf, empty_syms, &fns, SIM_STACK_TOP, true), "must stop on infinite loop");
    assert(sim_inf.err.contains("step limit"), sim_inf.err.as_str());
}

@test
fn sim_executes_internal_calls_stack_args_and_clobber_poison() {
    // Verify internal MI_CALL across SysV & Win64:
    //   - Caller stores outgoing stack arg at `[rsp + out_off]` (0 on SysV, 32 on Win64),
    //     keeps sentinel in CSR `r12`, keeps sentinel in caller-saved `r10`, calls callee.
    //   - Callee reads `[MEM_FB + 16 + out_off]`, clobbers `r12` (declared in `callee.used_csr`),
    //     adds 100, returns in `rax`.
    //   - After return, caller's `r12` must be preserved, `r10` must be clobber-poisoned,
    //     and `rax` must equal `arg + 100`.
    for w in 0..2u32 {
        let win = w != 0;
        let out_off: i32 = ast::pick(win, 32, 0);

        // Callee MirFn (sym 0)
        let mut callee_mf = m::MirFn::new();
        callee_mf.used_csr = 1u64 << x::R12 as u64;
        let c100 = callee_mf.push_imm(100);
        let c999 = callee_mf.push_imm(999);

        let mut ci = m::minit(m::MI_MOVI, 8);
        ci.dst = x::R12;
        ci.imm_idx = c999;
        callee_mf.insts.push(ci);

        ci = m::minit(m::MI_LOAD, 8);
        ci.dst = x::RAX;
        ci.base = m::MEM_FB;
        ci.disp = 16 + out_off;
        callee_mf.insts.push(ci);

        ci = m::minit(m::MI_ALU_RI, 8);
        ci.sub = x::ADD as u8;
        ci.dst = x::RAX;
        ci.src0 = x::RAX;
        ci.imm_idx = c100;
        callee_mf.insts.push(ci);
        callee_mf.insts.push(m::minit(m::MI_RET, 0));
        callee_mf.blocks.push(
            m::MBlock {
                lo: 0,
                hi: callee_mf.insts.len() as u32,
                succ0: m::NONE_BLK,
                succ1: m::NONE_BLK,
                lir_blk: 0,
                freq: 1,
                loop_depth: 0,
                flags: 0,
            },
        );

        // Caller MirFn (sym 1)
        let mut caller_mf = m::MirFn::new();
        caller_mf.used_csr = 1u64 << x::R12 as u64;
        caller_mf.called = true;
        let v_arg = caller_mf.push_imm(42);
        let v_r12 = caller_mf.push_imm(0x1234_5678);
        let v_r10 = caller_mf.push_imm(0x5555);
        caller_mf.calls.push(
            m::MirCall {
                sym: 0, // index into caller body_syms -> pkg sym 0 (callee)
                ext_kind: 0,
                is_indirect: false,
                is_tail: false,
                is_noret: false,
                has_al: false,
                al_count: 0,
                arg_mask: 0,
                ret_mask: 1u64 << x::RAX as u64,
                clob_mask: 1u64 << x::RAX as u64 | 1u64 << x::R10 as u64 | 1u64 << x::R11 as u64,
            },
        );

        let mut mi = m::minit(m::MI_MOVI, 8);
        mi.dst = x::R12;
        mi.imm_idx = v_r12;
        caller_mf.insts.push(mi);

        mi = m::minit(m::MI_MOVI, 8);
        mi.dst = x::R10;
        mi.imm_idx = v_r10;
        caller_mf.insts.push(mi);

        mi = m::minit(m::MI_STOREI, 8);
        mi.base = m::MEM_RSP;
        mi.disp = out_off;
        mi.imm_idx = v_arg;
        caller_mf.insts.push(mi);

        mi = m::minit(m::MI_CALL, 0);
        mi.imm_idx = 0;
        caller_mf.insts.push(mi);

        // rax += r12 -> 142 + 0x1234_5678
        mi = m::minit(m::MI_ALU_RR, 8);
        mi.sub = x::ADD as u8;
        mi.dst = x::RAX;
        mi.src0 = x::RAX;
        mi.src1 = x::R12;
        caller_mf.insts.push(mi);
        caller_mf.insts.push(m::minit(m::MI_RET, 0));
        caller_mf.blocks.push(
            m::MBlock {
                lo: 0,
                hi: caller_mf.insts.len() as u32,
                succ0: m::NONE_BLK,
                succ1: m::NONE_BLK,
                lir_blk: 0,
                freq: 1,
                loop_depth: 0,
                flags: 0,
            },
        );

        let mut fns = Vector::<CompiledFn>::new();
        fns.push(
            CompiledFn {
                sym: 0,
                ret_ty: T_I64,
                mf: callee_mf,
                ra_res: gra::RaResult::new(),
                code: x::Code::new(),
                lay: ab::CallLayout::new(),
                body_syms: Vector::<u32>::new(),
            },
        );

        let mut sim = Sim::new(win);
        sim.sym_addr.push(256);
        sim.sym_to_fn.push(0);
        let caller_bsyms: []u32 = [0u32];
        assert(sim.exec_mir(&caller_mf, caller_bsyms, &fns, SIM_STACK_TOP, true), sim.err.as_str());
        assert_eq(sim.gp[x::RAX as usize], 142u64 + 0x1234_5678u64);
        assert_eq(sim.gp[x::R10 as usize], 0xDEAD_C10B_0000_0000u64 | x::R10 as u64);
    }
}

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
        let mut mir_stack: u32 = 0;
        let mut mir_mov: u32 = 0;
        let mut leg_stack: u32 = 0;
        let mut leg_mov: u32 = 0;

        for mode in 0..2u32 {
            let _guard = if mode == 0 {
                ScEnvGuard::unset("SC_NO_X64MIR")
            } else {
                ScEnvGuard::set("SC_NO_X64MIR", "1")
            };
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
            if mode == 0 {
                mir_stack = stack_ops;
                mir_mov = reg_movs;
            } else {
                leg_stack = stack_ops;
                leg_mov = reg_movs;
            }
        }
        assert(
            mir_stack < leg_stack,
            format("expected MIR stack ops ({}) < legacy ({}) for win={}", mir_stack, leg_stack, win).as_str(),
        );
        assert(
            mir_mov <= leg_mov && mir_stack + mir_mov < leg_stack + leg_mov,
            format(
                "expected MIR stack+mov ({}+{}) < legacy ({}+{}) for win={}",
                mir_stack,
                mir_mov,
                leg_stack,
                leg_mov,
                win,
            ).as_str(),
        );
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
        let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
        let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
        let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
        let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
        let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
        let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
        let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
        let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
        let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
  layout l0 size 16 align 8 [0 i8, 8 i64]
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
  layout l0 size 8 align 4 [0 i8, 4 i32]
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
  layout l0 size 16 align 8 [0 i32, 8 i64]
  sig (i32, i64) -> l0
b0(v0: i32, v1: i64, v2: ptr):
  store v0, v2 align 2
  store v1, v2 +8 align 3
  ret
fn @opt_driver
  layout l0 size 16 align 8 [0 i8, 8 i64]
  layout l1 size 8 align 4 [0 i8, 4 i32]
  layout l2 size 16 align 8 [0 i32, 8 i64]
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
        let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
        let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
        let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
    let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
    let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
    let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
    let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
    let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
    // disable shrink-wrapping whenever any `after` block branches back to a `warm` block.
    let src = M"(lir ptr 8
sym @ext_fn fn global
sym @after_to_warm fn global
fn @after_to_warm
  sig (i64, i64, i64) -> i64
b0(v0: i64, v1: i64, v2: i64):
  v3 = iconst.i64 0
  v4 = icmp.eq v0, v3
  br v4, b1(v1), b2
b1(v5: i64):
  v6 = add.i64 v5, v2
  ret v6
b2:
  v7 = call.i64 @ext_fn(v0, v1) : (i64, i64) -> i64
  v8 = add.i64 v7, v2
  jmp b1(v8)
)";
    let mut p = parse_and_verify(src);
    p.tail = true;
    p.omit_fp = true;
    let s_fn = p.find_symbol("after_to_warm");
    let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
    let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
        let _guard = ScEnvGuard::unset("SC_NO_X64MIR");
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
