// x86-64 MIR machine-code encoder, panic/memory stubs, and bit/FP conversion emission.
import lir::ir as *;
import codegen::obj as ob;
import codegen::place as place;
import target::x64 as x;
import target::x64mir as m;
import target::x64mir_simd as xsimd;
import target::assembler as asmr;
import target::intrin as intrin;
import target::x64mir_emit::ra_apply as *;

fn reloc_rip(cr: &mut place::Core, c: &x::Code, kind: u8, sym: u32, addend: i64) {
    let at = c.rip_at;
    let end = c.len();
    cr.rels.push(place::CRel { at: at, kind: kind, sym: sym, addend: addend - (end - at) as i64 });
}

fn refptr(cr: &mut place::Core, os: u32) u32 {
    let o = cr.obj();
    let nm = format(".refptr.{}", o.name_of(os));
    let k = o.sym(&nm);
    if o.syms[k as usize].sec == ob::NOSEC {
        let at = o.define(k, ob::S_RELRO, 3, 8, 0);
        o.pad_to(ob::S_RELRO, at + 8);
        o.reloc(ob::S_RELRO, x::R_ABS64, at as u32, os, 0);
    }
    return k;
}
fn emit_panic_thunk(cr: &mut place::Core, cfg: &m::MirCfg, msg_idx: u32, prefix: str, target: str, r: u8) u32 {
    if cr.bp == null || msg_idx as usize >= cr.b().msgs.len() {
        return cr.obj().sym(target);
    }
    let text = String::from_str(cr.p().spell(cr.p().msgs[cr.b().msgs[msg_idx as usize] as usize]));
    let os = cr.cstr(&text);
    let weak_comdat = (cr.p().split & ob::SPLIT_FUNCS) != 0;
    let nm = if weak_comdat {
        place::panic_thunk_name(prefix, &text)
    } else {
        format("{}{}", prefix, os)
    };
    let k = cr.obj().sym(&nm);
    if cr.obj().syms[k as usize].sec != ob::NOSEC {
        return k;
    }
    let cold = if cfg.win {
        ".text$u"
    } else {
        ".text.unlikely"
    };
    let sec = cr.cold_sec(cold);
    let o = cr.obj();
    let sflags = if weak_comdat {
        ob::SF_FUNC | ob::SF_GLOBAL | ob::SF_HIDDEN | ob::SF_WEAK
    } else {
        ob::SF_FUNC
    };
    let at = o.define(k, sec, 4, 12, sflags);
    let ps = o.sym(target);
    let bs: [u8; 12] = [0x48 | (r >> 3 & 1) << 2, 0x8D, (r & 7) << 3 | 5, 0, 0, 0, 0, 0xE9, 0, 0, 0, 0];
    o.put(sec, bs);
    o.reloc(sec, x::R_PC32, at as u32 + 3, os, -4);
    o.reloc(sec, x::R_PLT32, at as u32 + 8, ps, -4);
    return k;
}

fn panic_thunk_sym(cr: &mut place::Core, cfg: &m::MirCfg, msg_idx: u32) u32 {
    return emit_panic_thunk(
        cr,
        cfg,
        msg_idx,
        "__sc_pk.",
        "__sc_panic",
        if cfg.win {
            x::RCX
        } else {
            x::RDI
        },
    );
}

fn lane_panic_thunk_sym(cr: &mut place::Core, cfg: &m::MirCfg, msg_idx: u32) u32 {
    return emit_panic_thunk(
        cr,
        cfg,
        msg_idx,
        "__sc_lpk.",
        "__sc_lane_panic",
        if cfg.win {
            x::RDX
        } else {
            x::RSI
        },
    );
}

fn const_call_thunk_sym(cr: &mut place::Core, cfg: &m::MirCfg, inst_i: u32) u32 {
    if cr.bp == null || cr.pkg == null {
        return 0;
    }
    let max_regs: u32 = if cfg.win {
        4u32
    } else {
        6u32
    };
    let t = cr.b().insts[inst_i as usize];
    let mut nm = String::new();
    if !place::const_call_key(cr, inst_i, t, max_regs, !cfg.win && cr.p().pic, &mut nm) {
        return cr.osym_of(t.a);
    }
    let k = cr.obj().sym(&nm);
    if cr.obj().syms[k as usize].sec != ob::NOSEC {
        return k;
    }
    let b = cr.b();
    let np = b.pool[t.b as usize];
    let callee = cr.osym_of(t.a);
    let mut sc = x::Code::new();
    let mut rels = Vector::<(u32, u32, i64)>::new();
    for q in 0..np {
        let pt = b.pool[(t.b + 3 + q) as usize] as u8;
        let v = b.pool[(t.c + q) as usize];
        let r: u8 = if cfg.win {
            switch q {
                0 => x::RCX,
                1 => x::RDX,
                2 => x::R8,
                _ => x::R9,
            }
        } else {
            switch q {
                0 => x::RDI,
                1 => x::RSI,
                2 => x::RDX,
                3 => x::RCX,
                4 => x::R8,
                _ => x::R9,
            }
        };
        let mut u: u64 = 0;
        if cr.const_of(v, &mut u) {
            let val = if pt == T_I32 {
                u & 0xFFFFFFFFu64
            } else {
                u
            };
            sc.mov_ri(r, val);
            continue;
        }
        let st = b.insts[v as usize];
        let os = cr.osym_of(st.a);
        let add = (st.b as i32) as i64;
        sc.lea(r, x::rip());
        rels.push((sc.len() - 4, os, add - 4));
    }
    let jmp_at = sc.len() + 1;
    sc.byte(0xE9);
    for _ in 0..4usize {
        sc.byte(0);
    }
    let cold = if cfg.win {
        ".text$u"
    } else {
        ".text.unlikely"
    };
    let sec = cr.cold_sec(cold);
    let o = cr.obj();
    let at = o.define(k, sec, 4, sc.len(), ob::SF_FUNC);
    o.put(sec, sc.b[0..sc.b.len()]);
    for j in 0..rels.len() {
        let (off, os, add) = rels[j];
        o.reloc(sec, x::R_PC32, at as u32 + off, os, add);
    }
    o.reloc(sec, x::R_PLT32, at as u32 + jmp_at, callee, -4);
    return k;
}

const MEM_FAST_SET: u32 = 2048;
const MEM_FAST_CPY: u32 = 512;
const MEM_FAST_MOVE: u32 = 64;

/// Emit once per object and return the object symbol for shared SSE2 memory helper stub `kind` (`0..4`: `mset0`, `mset`, `mcpy`, `mmov`, `mcmp0`).
pub(package) fn ensure_mem_stub(cr: &mut place::Core, win: bool, mem_stubs: &mut [u32; 5], kind: usize, name: str) u32 {
    let mut sym = mem_stubs[kind];
    if sym != 0 {
        return sym - 1;
    }
    let dst = if win {
        x::RCX
    } else {
        x::RDI
    };
    let val = if win {
        x::RDX
    } else {
        x::RSI
    };
    let len = if win {
        x::R8
    } else {
        x::RDX
    };
    let t0 = x::R10;
    let t1 = x::R11;
    let t2 = x::RAX;
    let t3 = x::R9;
    let mut sc = x::Code::new();
    let avx2 = cr.p().cpu.vector >= 32;
    let lim = if kind == 4 {
        32u32
    } else if kind <= 1 {
        if avx2 {
            MEM_FAST_SET
        } else {
            1024u32
        }
    } else if kind == 3 {
        MEM_FAST_MOVE
    } else if avx2 {
        MEM_FAST_CPY
    } else {
        128u32
    };
    sc.alu_ri(x::CMP, 8, len, lim as i32);
    let b_slow = sc.jcc32(x::CC_A);
    let mut b_zero: u32 = NONE;
    if kind == 4 {
        sc.alu_ri(x::CMP, 8, len, 16);
        let b_le16 = sc.jcc32(x::CC_BE);
        sc.vload(16, 0, x::at(dst, 0));
        sc.vload(16, 1, x::at(val, 0));
        sc.sse_rr(0x66, 0x0F74, 0, 1);
        sc.vload(16, 2, x::ix(dst, len, 0, -16));
        sc.vload(16, 3, x::ix(val, len, 0, -16));
        sc.sse_rr(0x66, 0x0F74, 2, 3);
        sc.sse_rr(0x66, 0x0FDB, 0, 2);
        sc.sse_rr(0x66, 0x0FD7, t2, 0);
        sc.alu_ri(x::XOR, 4, t2, 0xFFFF);
        sc.ret();
        sc.land(b_le16, sc.len());
        sc.alu_ri(x::CMP, 8, len, 8);
        let b_lt8 = sc.jcc32(x::CC_B);
        sc.load(8, false, t0, x::at(dst, 0));
        sc.alu_rm(x::XOR, 8, t0, x::at(val, 0));
        sc.load(8, false, t1, x::ix(dst, len, 0, -8));
        sc.alu_rm(x::XOR, 8, t1, x::ix(val, len, 0, -8));
        sc.alu_rr(x::XOR, 4, t2, t2);
        sc.alu_rr(x::OR, 8, t0, t1);
        sc.setcc(x::CC_NE, t2);
        sc.ret();
        sc.land(b_lt8, sc.len());
        sc.alu_ri(x::CMP, 8, len, 4);
        let b_lt4 = sc.jcc32(x::CC_B);
        sc.load(4, false, t2, x::at(dst, 0));
        sc.alu_rm(x::XOR, 4, t2, x::at(val, 0));
        sc.load(4, false, t0, x::ix(dst, len, 0, -4));
        sc.alu_rm(x::XOR, 4, t0, x::ix(val, len, 0, -4));
        sc.alu_rr(x::OR, 4, t2, t0);
        sc.ret();
        sc.land(b_lt4, sc.len());
        sc.alu_ri(x::CMP, 8, len, 2);
        let b_lt2 = sc.jcc32(x::CC_B);
        sc.load(2, false, t2, x::at(dst, 0));
        sc.load(2, false, t0, x::at(val, 0));
        sc.alu_rr(x::XOR, 4, t2, t0);
        sc.load(2, false, t1, x::ix(dst, len, 0, -2));
        sc.load(2, false, t3, x::ix(val, len, 0, -2));
        sc.alu_rr(x::XOR, 4, t1, t3);
        sc.alu_rr(x::OR, 4, t2, t1);
        sc.ret();
        sc.land(b_lt2, sc.len());
        sc.alu_rr(x::XOR, 4, t2, t2);
        sc.test_ri(4, len, 1);
        b_zero = sc.jcc32(x::CC_E);
        sc.load(1, false, t2, x::at(dst, 0));
        sc.load(1, false, t0, x::at(val, 0));
        sc.alu_rr(x::SUB, 4, t2, t0);
    } else if kind <= 1 {
        if kind != 0 {
            sc.ext(1, 4, false, t2, val);
            sc.mov_ri(t0, 0x0101010101010101);
            sc.imul_rr(8, t2, t0);
        }
        sc.lea(t1, x::ix(dst, len, 0, 0));
        sc.alu_ri(x::CMP, 8, len, 16);
        let b_lt16 = sc.jcc32(x::CC_B);
        sc.alu_ri(x::CMP, 8, len, 32);
        let b_gt32 = sc.jcc32(x::CC_A);
        if kind == 0 {
            sc.sse_rr(0x66, 0x0FEF, 0, 0);
        } else {
            sc.movd_to_x(8, 0, t2);
            sc.sse_rr(0x66, 0x0F6C, 0, 0);
        }
        sc.vstore(16, 0, x::at(dst, 0));
        sc.vstore(16, 0, x::at(t1, -16));
        sc.ret();
        sc.land(b_gt32, sc.len());
        if kind == 0 {
            if avx2 {
                sc.vex_rr(0x66, 1, 0xEF, false, true, 0, 0, 0);
            } else {
                sc.sse_rr(0x66, 0x0FEF, 0, 0);
            }
        } else {
            sc.movd_to_x(8, 0, t2);
            if avx2 {
                sc.vex_rr(0x66, 2, 0x78, false, true, 0, 0, 0);
            } else {
                sc.sse_rr(0x66, 0x0F6C, 0, 0);
            }
        }
        let mut b_gt64: u32 = NONE;
        if lim > 64 {
            sc.alu_ri(x::CMP, 8, len, 64);
            b_gt64 = sc.jcc32(x::CC_A);
        }
        if avx2 {
            sc.vstore(32, 0, x::at(dst, 0));
            sc.vstore(32, 0, x::at(t1, -32));
            sc.vzeroupper();
        } else {
            sc.vstore(16, 0, x::at(dst, 0));
            sc.vstore(16, 0, x::at(dst, 16));
            sc.vstore(16, 0, x::at(t1, -32));
            sc.vstore(16, 0, x::at(t1, -16));
        }
        sc.ret();
        if lim > 64 {
            sc.land(b_gt64, sc.len());
            if avx2 {
                sc.alu_ri(x::CMP, 8, len, 128);
                let b_gt128 = sc.jcc32(x::CC_A);
                sc.vstore(32, 0, x::at(dst, 0));
                sc.vstore(32, 0, x::at(dst, 32));
                sc.vstore(32, 0, x::at(t1, -64));
                sc.vstore(32, 0, x::at(t1, -32));
                sc.vzeroupper();
                sc.ret();
                sc.land(b_gt128, sc.len());
                sc.alu_ri(x::SUB, 8, t1, 128);
                let loop_at = sc.len();
                sc.vstore(32, 0, x::at(dst, 0));
                sc.vstore(32, 0, x::at(dst, 32));
                sc.vstore(32, 0, x::at(dst, 64));
                sc.vstore(32, 0, x::at(dst, 96));
                sc.alu_ri(x::ADD, 8, dst, 128);
                sc.alu_rr(x::CMP, 8, dst, t1);
                sc.jcc_back(x::CC_B, loop_at);
                sc.vstore(32, 0, x::at(t1, 0));
                sc.vstore(32, 0, x::at(t1, 32));
                sc.vstore(32, 0, x::at(t1, 64));
                sc.vstore(32, 0, x::at(t1, 96));
                sc.vzeroupper();
                sc.ret();
            } else {
                sc.alu_ri(x::SUB, 8, t1, 64);
                let loop_at = sc.len();
                sc.vstore(16, 0, x::at(dst, 0));
                sc.vstore(16, 0, x::at(dst, 16));
                sc.vstore(16, 0, x::at(dst, 32));
                sc.vstore(16, 0, x::at(dst, 48));
                sc.alu_ri(x::ADD, 8, dst, 64);
                sc.alu_rr(x::CMP, 8, dst, t1);
                sc.jcc_back(x::CC_B, loop_at);
                sc.vstore(16, 0, x::at(t1, 0));
                sc.vstore(16, 0, x::at(t1, 16));
                sc.vstore(16, 0, x::at(t1, 32));
                sc.vstore(16, 0, x::at(t1, 48));
                sc.ret();
            }
        }
        sc.land(b_lt16, sc.len());
        if kind == 0 {
            sc.alu_rr(x::XOR, 4, t2, t2);
        }
        sc.test_ri(4, len, 8);
        let b_lt8 = sc.jcc32(x::CC_E);
        sc.store(8, t2, x::at(dst, 0));
        sc.store(8, t2, x::at(t1, -8));
        sc.ret();
        sc.land(b_lt8, sc.len());
        sc.test_ri(4, len, 4);
        let b_lt4 = sc.jcc32(x::CC_E);
        sc.store(4, t2, x::at(dst, 0));
        sc.store(4, t2, x::at(t1, -4));
        sc.ret();
        sc.land(b_lt4, sc.len());
        sc.test_ri(4, len, 2);
        let b_lt2 = sc.jcc32(x::CC_E);
        sc.store(2, t2, x::at(dst, 0));
        sc.store(2, t2, x::at(t1, -2));
        sc.ret();
        sc.land(b_lt2, sc.len());
        sc.test_ri(4, len, 1);
        b_zero = sc.jcc32(x::CC_E);
        sc.store(1, t2, x::at(dst, 0));
    } else {
        let overlap = kind == 3;
        sc.lea(t0, x::ix(dst, len, 0, 0));
        sc.lea(t1, x::ix(val, len, 0, 0));
        sc.alu_ri(x::CMP, 8, len, 16);
        let b_lt16 = sc.jcc32(x::CC_B);
        sc.alu_ri(x::CMP, 8, len, 32);
        let b_gt32 = sc.jcc32(x::CC_A);
        sc.vload(16, 0, x::at(val, 0));
        sc.vload(16, 1, x::at(t1, -16));
        sc.vstore(16, 0, x::at(dst, 0));
        sc.vstore(16, 1, x::at(t0, -16));
        sc.ret();
        sc.land(b_gt32, sc.len());
        let mut b_gt64 = NONE;
        if !overlap && lim > 64 {
            sc.alu_ri(x::CMP, 8, len, 64);
            b_gt64 = sc.jcc32(x::CC_A);
        }
        if avx2 {
            sc.vload(32, 0, x::at(val, 0));
            sc.vload(32, 1, x::at(t1, -32));
            sc.vstore(32, 0, x::at(dst, 0));
            sc.vstore(32, 1, x::at(t0, -32));
            sc.vzeroupper();
        } else {
            sc.vload(16, 0, x::at(val, 0));
            sc.vload(16, 1, x::at(val, 16));
            sc.vload(16, 2, x::at(t1, -32));
            sc.vload(16, 3, x::at(t1, -16));
            sc.vstore(16, 0, x::at(dst, 0));
            sc.vstore(16, 1, x::at(dst, 16));
            sc.vstore(16, 2, x::at(t0, -32));
            sc.vstore(16, 3, x::at(t0, -16));
        }
        sc.ret();
        if !overlap && lim > 64 {
            sc.land(b_gt64, sc.len());
            if avx2 {
                sc.alu_ri(x::CMP, 8, len, 128);
                let b_gt128 = sc.jcc32(x::CC_A);
                sc.vload(32, 0, x::at(val, 0));
                sc.vload(32, 1, x::at(val, 32));
                sc.vload(32, 2, x::at(t1, -64));
                sc.vload(32, 3, x::at(t1, -32));
                sc.vstore(32, 0, x::at(dst, 0));
                sc.vstore(32, 1, x::at(dst, 32));
                sc.vstore(32, 2, x::at(t0, -64));
                sc.vstore(32, 3, x::at(t0, -32));
                sc.vzeroupper();
                sc.ret();
                sc.land(b_gt128, sc.len());
                sc.alu_ri(x::SUB, 8, t0, 128);
                sc.alu_ri(x::SUB, 8, t1, 128);
                let loop_at = sc.len();
                sc.vload(32, 0, x::at(val, 0));
                sc.vload(32, 1, x::at(val, 32));
                sc.vload(32, 2, x::at(val, 64));
                sc.vload(32, 3, x::at(val, 96));
                sc.vstore(32, 0, x::at(dst, 0));
                sc.vstore(32, 1, x::at(dst, 32));
                sc.vstore(32, 2, x::at(dst, 64));
                sc.vstore(32, 3, x::at(dst, 96));
                sc.alu_ri(x::ADD, 8, val, 128);
                sc.alu_ri(x::ADD, 8, dst, 128);
                sc.alu_rr(x::CMP, 8, dst, t0);
                sc.jcc_back(x::CC_B, loop_at);
                sc.vload(32, 0, x::at(t1, 0));
                sc.vload(32, 1, x::at(t1, 32));
                sc.vload(32, 2, x::at(t1, 64));
                sc.vload(32, 3, x::at(t1, 96));
                sc.vstore(32, 0, x::at(t0, 0));
                sc.vstore(32, 1, x::at(t0, 32));
                sc.vstore(32, 2, x::at(t0, 64));
                sc.vstore(32, 3, x::at(t0, 96));
                sc.vzeroupper();
                sc.ret();
            } else {
                sc.alu_ri(x::SUB, 8, t0, 64);
                sc.alu_ri(x::SUB, 8, t1, 64);
                let loop_at = sc.len();
                sc.vload(16, 0, x::at(val, 0));
                sc.vload(16, 1, x::at(val, 16));
                sc.vload(16, 2, x::at(val, 32));
                sc.vload(16, 3, x::at(val, 48));
                sc.vstore(16, 0, x::at(dst, 0));
                sc.vstore(16, 1, x::at(dst, 16));
                sc.vstore(16, 2, x::at(dst, 32));
                sc.vstore(16, 3, x::at(dst, 48));
                sc.alu_ri(x::ADD, 8, val, 64);
                sc.alu_ri(x::ADD, 8, dst, 64);
                sc.alu_rr(x::CMP, 8, dst, t0);
                sc.jcc_back(x::CC_B, loop_at);
                sc.vload(16, 0, x::at(t1, 0));
                sc.vload(16, 1, x::at(t1, 16));
                sc.vload(16, 2, x::at(t1, 32));
                sc.vload(16, 3, x::at(t1, 48));
                sc.vstore(16, 0, x::at(t0, 0));
                sc.vstore(16, 1, x::at(t0, 16));
                sc.vstore(16, 2, x::at(t0, 32));
                sc.vstore(16, 3, x::at(t0, 48));
                sc.ret();
            }
        }
        sc.land(b_lt16, sc.len());
        sc.test_ri(4, len, 8);
        let b_lt8 = sc.jcc32(x::CC_E);
        sc.load(8, false, t2, x::at(val, 0));
        sc.load(8, false, t3, x::at(t1, -8));
        sc.store(8, t2, x::at(dst, 0));
        sc.store(8, t3, x::at(t0, -8));
        sc.ret();
        sc.land(b_lt8, sc.len());
        sc.test_ri(4, len, 4);
        let b_lt4 = sc.jcc32(x::CC_E);
        sc.load(4, false, t2, x::at(val, 0));
        sc.load(4, false, t3, x::at(t1, -4));
        sc.store(4, t2, x::at(dst, 0));
        sc.store(4, t3, x::at(t0, -4));
        sc.ret();
        sc.land(b_lt4, sc.len());
        sc.test_ri(4, len, 2);
        let b_lt2 = sc.jcc32(x::CC_E);
        sc.load(2, false, t2, x::at(val, 0));
        sc.load(2, false, t3, x::at(t1, -2));
        sc.store(2, t2, x::at(dst, 0));
        sc.store(2, t3, x::at(t0, -2));
        sc.ret();
        sc.land(b_lt2, sc.len());
        sc.test_ri(4, len, 1);
        b_zero = sc.jcc32(x::CC_E);
        sc.load(1, false, t2, x::at(val, 0));
        sc.store(1, t2, x::at(dst, 0));
    }
    sc.land(b_zero, sc.len());
    sc.ret();
    sc.land(b_slow, sc.len());
    let mut ats = Vector::<u32>::new();
    let mut cfi_pts: [u32; 14] = [0; 14];
    let has_slow_cfi = kind == 0 && !win;
    if has_slow_cfi {
        sc.push(x::RCX);
        cfi_pts[0] = sc.len();
        sc.push(x::RDX);
        cfi_pts[1] = sc.len();
        sc.push(x::RSI);
        cfi_pts[2] = sc.len();
        sc.push(x::R8);
        cfi_pts[3] = sc.len();
        sc.push(x::R9);
        cfi_pts[4] = sc.len();
        sc.push(x::R10);
        cfi_pts[5] = sc.len();
        sc.alu_ri(x::SUB, 8, x::RSP, 8);
        cfi_pts[6] = sc.len();
        sc.alu_rr(x::XOR, 4, x::RSI, x::RSI);
        sc.byte(0xE8);
        ats.push(sc.len());
        sc.d32(0);
        sc.alu_ri(x::ADD, 8, x::RSP, 8);
        cfi_pts[7] = sc.len();
        sc.pop(x::R10);
        cfi_pts[8] = sc.len();
        sc.pop(x::R9);
        cfi_pts[9] = sc.len();
        sc.pop(x::R8);
        cfi_pts[10] = sc.len();
        sc.pop(x::RSI);
        cfi_pts[11] = sc.len();
        sc.pop(x::RDX);
        cfi_pts[12] = sc.len();
        sc.pop(x::RCX);
        cfi_pts[13] = sc.len();
        sc.ret();
        for ci in 0..14usize {
            ats.push(cfi_pts[ci]);
        }
    } else {
        if kind == 0 {
            sc.alu_rr(x::XOR, 4, val, val);
        }
        sc.byte(0xE9);
        ats.push(sc.len());
        sc.d32(0);
    }
    let no_heads = Vector::<u32>::new();
    let no_ins: [u8; 0] = [];
    sc.relax(&mut ats, &no_heads, 0, x::NO_INS, no_ins);
    let sname = if kind == 4 {
        "__sc_out.mcmp0"
    } else if avx2 {
        switch kind {
            0 => "__sc_out.mset0.avx2",
            1 => "__sc_out.mset.avx2",
            2 => "__sc_out.mcpy.avx2",
            _ => "__sc_out.mmov.avx2",
        }
    } else {
        switch kind {
            0 => "__sc_out.mset0",
            1 => "__sc_out.mset",
            2 => "__sc_out.mcpy",
            _ => "__sc_out.mmov",
        }
    };
    let weak_comdat = (cr.p().split & ob::SPLIT_FUNCS) != 0;
    let o_e = cr.obj();
    let esym = o_e.sym(sname);
    let ext = o_e.sym(name);
    let sz = sc.len();
    let sflags = if weak_comdat {
        ob::SF_FUNC | ob::SF_GLOBAL | ob::SF_HIDDEN | ob::SF_WEAK
    } else {
        ob::SF_FUNC
    };
    let at = o_e.define(esym, ob::S_TEXT, 4, sz, sflags);
    o_e.put(ob::S_TEXT, sc.b[0..sc.b.len()]);
    o_e.reloc(ob::S_TEXT, x::R_PLT32, at as u32 + ats[0], ext, -4);
    if !win {
        let c0 = o_e.cfi.len() as u32;
        if has_slow_cfi {
            let cfa_offs: [u32; 14] = [16, 24, 32, 40, 48, 56, 64, 56, 48, 40, 32, 24, 16, 8];
            let mut prev: u32 = 0;
            for ci in 0..14usize {
                let cur = ats[1 + ci];
                let d = cur - prev;
                if d != 0 {
                    if d < 64 {
                        o_e.cfi.push(0x40 | d as u8);
                    } else if d < 256 {
                        o_e.cfi.push(0x02);
                        o_e.cfi.push(d as u8);
                    } else {
                        o_e.cfi.push(0x03);
                        o_e.cfi.push((d & 0xFF) as u8);
                        o_e.cfi.push((d >> 8 & 0xFF) as u8);
                    }
                    prev = cur;
                }
                o_e.cfi.push(0x0E);
                ob::uleb(&mut o_e.cfi, cfa_offs[ci]);
            }
        }
        o_e.frames.push(ob::OFrame { sym: esym, size: sz, cfi_at: c0, cfi_len: o_e.cfi.len() as u32 - c0 });
    }
    sym = esym + 1;
    mem_stubs[kind] = sym;
    return esym;
}

fn resolve_call_sym(cr: &mut place::Core, cfg: &m::MirCfg, mc: &m::MirCall, mem_stubs: &mut [u32; 5]) (bool, u32) {
    if mc.ext_kind == 0 {
        if cr.bp == null || cr.pkg == null {
            return (false, 0);
        }
        return (true, cr.osym_of(mc.sym));
    }
    if mc.ext_kind == 4 {
        return (true, panic_thunk_sym(cr, cfg, mc.sym));
    }
    if mc.ext_kind == 17 {
        return (true, lane_panic_thunk_sym(cr, cfg, mc.sym));
    }
    if mc.ext_kind == 28 {
        return (true, const_call_thunk_sym(cr, cfg, mc.sym));
    }
    if mc.ext_kind == 27 {
        let fb = if cfg.win {
            "memcmp"
        } else {
            "bcmp"
        };
        return (true, ensure_mem_stub(cr, cfg.win, mem_stubs, 4, fb));
    }
    if mc.ext_kind >= 9 && mc.ext_kind <= 12 {
        let (kind, fallback) = switch mc.ext_kind {
            9 => (0usize, "memset"),
            10 => (1usize, "memset"),
            11 => (2usize, "memcpy"),
            _ => (3usize, "memmove"),
        };
        return (true, ensure_mem_stub(cr, cfg.win, mem_stubs, kind, fallback));
    }
    let name = switch mc.ext_kind {
        1 => "memcpy",
        2 => "memset",
        3 => "memmove",
        5 => place::TK_PRE_GP_SYM,
        6 => place::TK_BOTH_GP_SYM,
        7 => place::TK_PRE_SYM,
        8 => place::TK_BOTH_SYM,
        13 => if cfg.win {
            "__sc_divti3"
        } else {
            "__divti3"
        },
        14 => if cfg.win {
            "__sc_udivti3"
        } else {
            "__udivti3"
        },
        15 => if cfg.win {
            "__sc_modti3"
        } else {
            "__modti3"
        },
        16 => if cfg.win {
            "__sc_umodti3"
        } else {
            "__umodti3"
        },
        19 => "__floattisf",
        20 => "__floattidf",
        21 => "__floatuntisf",
        22 => "__floatuntidf",
        23 => if cfg.win {
            "__sc_fixsfti"
        } else {
            "__fixsfti"
        },
        24 => if cfg.win {
            "__sc_fixdfti"
        } else {
            "__fixdfti"
        },
        25 => if cfg.win {
            "__sc_fixunssfti"
        } else {
            "__fixunssfti"
        },
        26 => if cfg.win {
            "__sc_fixunsdfti"
        } else {
            "__fixunsdfti"
        },
        _ => "",
    };
    if name.len() == 0 {
        return (false, 0);
    }
    return (true, cr.obj().sym(name));
}

// Deferred relocation descriptor returned by `resolve_mem` for RIP-relative
// symbol or constant-pool memory operands (`MEM_RIP`, `MEM_CONST`).
struct MemReloc {
    has: bool, // True when caller must emit a relocation after encoding the instruction
    kind: u8, // x86-64 relocation kind (`R_PC32`, `R_GOT32`, etc.)
    sym: u32, // Target object symbol index
    addend: i64, // Signed addend folded into the emitted relocation
}

extend MemReloc as Copy {}

fn resolve_mem(mf: &m::MirFn, ins: &m::MInst, cr: &mut place::Core, cfg: &m::MirCfg) (bool, x::Mem, MemReloc) {
    return resolve_mem_fb(mf, ins, cr, cfg.fb);
}

fn resolve_mem_fb(mf: &m::MirFn, ins: &m::MInst, cr: &mut place::Core, fb: u8) (bool, x::Mem, MemReloc) {
    let no_rel = MemReloc { has: false, kind: 0, sym: 0, addend: 0 };
    if ins.base == m::MEM_SPILL {
        if ins.disp < 0 || ins.disp as usize >= mf.slot_off.len() {
            return (false, x::at(x::RSP, 0), no_rel);
        }
        let off = mf.spill_base as i32 + mf.slot_off[ins.disp as usize] as i32;
        return (true, x::at(x::RSP, off), no_rel);
    }
    if ins.base == m::MEM_RSP || ins.base == m::MEM_OUT || ins.base == m::MEM_FB {
        let base_r: u8 = if ins.base == m::MEM_FB {
            fb
        } else {
            x::RSP
        };
        if ins.idx == m::NO_REG {
            return (true, x::at(base_r, ins.disp), no_rel);
        }
        if !is_gp(ins.idx) || ins.idx == x::RSP {
            return (false, x::at(x::RSP, 0), no_rel);
        }
        return (true, x::ix(base_r, ins.idx as u8, ins.scale, ins.disp), no_rel);
    }
    if ins.base == m::MEM_CONST {
        let base_i = ins.imm_idx as usize;
        if ins.imm_idx == m::NO_REG {
            return (false, x::rip(), no_rel);
        }
        let k = if (ins.sz == 4 || ins.sz == 8) && base_i < mf.imm_pool.len() {
            let w0 = mf.imm_pool[base_i] as u64;
            cr.const_sym("__sc_tab.", [w0])
        } else if ins.sz == 16 && base_i + 2 <= mf.imm_pool.len() {
            let w0 = mf.imm_pool[base_i] as u64;
            let w1 = mf.imm_pool[base_i + 1] as u64;
            cr.const_sym("__sc_tab.", [w0, w1])
        } else if ins.sz == 32 && base_i + 4 <= mf.imm_pool.len() {
            let ws: [u64; 4] = [
                mf.imm_pool[base_i] as u64,
                mf.imm_pool[base_i + 1] as u64,
                mf.imm_pool[base_i + 2] as u64,
                mf.imm_pool[base_i + 3] as u64,
            ];
            cr.const_sym("__sc_tab.", ws[0..4])
        } else if ins.sz == 64 && base_i + 8 <= mf.imm_pool.len() {
            let mut ws: [u64; 8] = [0; 8];
            for wi in 0..8usize {
                ws[wi] = mf.imm_pool[base_i + wi] as u64;
            }
            cr.const_sym("__sc_tab.", ws[0..8])
        } else {
            return (false, x::rip(), no_rel);
        };
        return (true, x::rip(), MemReloc { has: true, kind: x::R_PC32, sym: k, addend: 0 });
    }
    if ins.base == m::MEM_RIP {
        if ins.disp < 0 || ins.disp as usize >= mf.syms.len() {
            return (false, x::rip(), no_rel);
        }
        let ms = mf.syms[ins.disp as usize];
        if cr.bp == null || cr.pkg == null {
            return (false, x::rip(), no_rel);
        }
        let ps = cr.p().syms[cr.b().syms[ms.lir_sym as usize] as usize];
        if ps.kind == SK_TLS {
            return (false, x::rip(), no_rel);
        }
        let os = cr.osym_of(ms.lir_sym);
        let kind = if ms.is_got {
            x::R_REX_GOTPCRELX
        } else {
            x::R_PC32
        };
        return (true, x::rip(), MemReloc { has: true, kind: kind, sym: os, addend: ms.addend });
    }
    if is_gp(ins.base) {
        let idx = if ins.idx == m::NO_REG {
            x::NOREG
        } else if is_gp(ins.idx) {
            ins.idx as u8
        } else {
            return (false, x::at(x::RSP, 0), no_rel);
        };
        return (true, x::ix(ins.base as u8, idx, ins.scale, ins.disp), no_rel);
    }
    if ins.base == m::NO_REG && is_gp(ins.idx) && ins.idx != x::RSP as u32 {
        return (true, x::ix(x::NOREG, ins.idx as u8, ins.scale, ins.disp), no_rel);
    }
    return (false, x::at(x::RSP, 0), no_rel);
}

pub(package) fn emit_tail_mem(mf: &m::MirFn, cr: &mut place::Core, c: &mut x::Code, inst_idx: u32) bool {
    if inst_idx as usize >= mf.insts.len() {
        return false;
    }
    let ins = mf.insts[inst_idx as usize];
    if ins.base == m::MEM_FB {
        return false;
    }
    let (ok, mem, rel) = resolve_mem_fb(mf, &ins, cr, x::RSP);
    if !ok {
        return false;
    }
    c.rm(0, 0xFF, false, 4, mem, false);
    if rel.has {
        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
    }
    return true;
}

pub(package) fn tail_mem_inline(mf: &m::MirFn, cr: &mut place::Core, inst_idx: u32, buf: &mut [u8; 5]) u32 {
    if inst_idx as usize >= mf.insts.len() {
        return 0;
    }
    let ins = mf.insts[inst_idx as usize];
    if ins.base == m::MEM_FB {
        return 0;
    }
    let (ok, mem, rel) = resolve_mem_fb(mf, &ins, cr, x::RSP);
    if !ok || rel.has {
        return 0;
    }
    let mut tc = x::Code::new();
    tc.rm(0, 0xFF, false, 4, mem, false);
    if tc.b.len() == 0 || tc.b.len() > 5 {
        return 0;
    }
    for k in 0..tc.b.len() {
        buf[k] = tc.b[k];
    }
    return tc.b.len() as u32;
}

const fn pick_two_gp(avoid0: u8, avoid1: u8) (u8, u8) {
    let cands: [u8; 4] = [x::RAX, x::RCX, x::RDX, x::RBX];
    let mut t0: u8 = x::RAX;
    let mut t1: u8 = x::RCX;
    let mut found: u32 = 0;
    for r in cands {
        if r != avoid0 && r != avoid1 {
            if found == 0 {
                t0 = r;
                found = 1;
            } else {
                t1 = r;
                break;
            }
        }
    }
    return (t0, t1);
}

fn emit_popcount_sw(c: &mut x::Code, dst: u8, src: u8, sz: u32, use_scratch: bool) {
    let (t0, t1) = if use_scratch {
        (x::R10, x::R11)
    } else {
        pick_two_gp(dst, src)
    };
    let wsz = if sz <= 4 {
        4u32
    } else {
        8u32
    };
    if !use_scratch {
        c.push(t0);
        c.push(t1);
    }
    if sz < 4 {
        c.ext(sz, 4, false, dst, src);
    } else if dst != src || sz == 4 {
        c.mov_rr(wsz, dst, src);
    }
    c.mov_rr(8, t0, dst);
    c.shift_ri(x::SHR, 8, t0, 1);
    c.mov_ri(t1, 0x5555555555555555u64);
    c.alu_rr(x::AND, 8, t0, t1);
    c.alu_rr(x::SUB, 8, dst, t0);
    c.mov_ri(t1, 0x3333333333333333u64);
    c.mov_rr(8, t0, dst);
    c.alu_rr(x::AND, 8, t0, t1);
    c.shift_ri(x::SHR, 8, dst, 2);
    c.alu_rr(x::AND, 8, dst, t1);
    c.alu_rr(x::ADD, 8, dst, t0);
    c.mov_rr(8, t0, dst);
    c.shift_ri(x::SHR, 8, t0, 4);
    c.alu_rr(x::ADD, 8, dst, t0);
    c.mov_ri(t1, 0x0F0F0F0F0F0F0F0Fu64);
    c.alu_rr(x::AND, 8, dst, t1);
    c.mov_ri(t1, 0x0101010101010101u64);
    c.imul_rr(8, dst, t1);
    c.shift_ri(x::SHR, 8, dst, 56);
    if !use_scratch {
        c.pop(t1);
        c.pop(t0);
    }
}

fn emit_bit_op(c: &mut x::Code, ins: &m::MInst, cfg: &m::MirCfg) bool {
    if !is_gp(ins.dst) || !is_gp(ins.src0) {
        return false;
    }
    let dst = ins.dst as u8;
    let src = ins.src0 as u8;
    let sz = ins.sz as u32;
    let bits = 8 * sz;
    let wsz = if sz <= 4 {
        4u32
    } else {
        8u32
    };
    if ins.sub == m::BIT_BLSR || ins.sub == m::BIT_BLSMSK || ins.sub == m::BIT_BLSI {
        let kind = if ins.sub == m::BIT_BLSR {
            x::BLSR
        } else if ins.sub == m::BIT_BLSMSK {
            x::BLSMSK
        } else {
            x::BLSI
        };
        c.bls(kind, wsz, dst, src);
        return true;
    }
    if ins.sub == m::BIT_RORX {
        c.rorx(wsz, dst, src, ins.disp as u32);
        return true;
    }
    if ins.sub == m::BIT_BSF {
        c.bsx(false, wsz, dst, src);
        return true;
    }
    if ins.sub == m::BIT_BSR {
        c.bsx(true, wsz, dst, src);
        return true;
    }
    if ins.sub == m::BIT_CLZ_NZ {
        if cfg.cpu.lzcnt {
            if sz < 4 {
                c.ext(sz, 4, false, dst, src);
                c.rr(0xF3, 0x0FBD, false, dst, dst, false);
                c.alu_ri(x::SUB, 4, dst, (32 - bits) as i32);
            } else {
                c.rr(0xF3, 0x0FBD, wsz == 8, dst, src, false);
            }
            return true;
        }
        c.bsx(true, wsz, dst, src);
        c.alu_ri(x::XOR, 4, dst, (bits - 1) as i32);
        return true;
    }
    if ins.sub == m::BIT_BTC_RI {
        if dst != src {
            return false;
        }
        c.btc_ri(dst, ins.disp as u32);
        return true;
    }
    if ins.sub == m::BIT_HI8 {
        if src < 4 && dst < 8 {
            // `movzbl {ah,ch,dh,bh}, r32` (`0F B6 /r`, `rm = 4 + src`) must omit REX or x86-64 decodes `rm = 4..7` as `spl/bpl/sil/dil`.
            c.mark_written(1u64 << dst as u64);
            c.byte(0x0F);
            c.byte(0xB6);
            c.byte(0xC0 | dst << 3 | 4 + src);
        } else {
            if dst != src {
                c.mov_rr(4, dst, src);
            }
            c.shift_ri(x::SHR, 4, dst, 8);
            c.alu_ri(x::AND, 4, dst, 255);
        }
        return true;
    }
    if ins.sub == m::BIT_BSWAP {
        if sz == 2 {
            if dst != src {
                c.mov_rr(4, dst, src);
            }
            c.shift_ri(x::ROL, 2, dst, 8);
            return true;
        }
        if sz == 4 || sz == 8 {
            if dst != src {
                c.mov_rr(sz, dst, src);
            }
            c.bswap(sz, dst);
            return true;
        }
        return false;
    }
    if ins.sub == m::BIT_POPCNT {
        if cfg.cpu.popcnt {
            if sz < 4 {
                c.ext(sz, 4, false, dst, src);
                c.rr(0xF3, 0x0FB8, false, dst, dst, false);
            } else {
                c.rr(0xF3, 0x0FB8, wsz == 8, dst, src, false);
            }
        } else {
            let use_scratch = (ins.fl & m::MIF_EARLY_CLOB) != 0;
            if use_scratch && (dst == x::R10 || dst == x::R11) {
                return false;
            }
            emit_popcount_sw(c, dst, src, sz, use_scratch);
        }
        return true;
    }
    if ins.sub == m::BIT_CLZ {
        if cfg.cpu.lzcnt {
            if sz < 4 {
                c.ext(sz, 4, false, dst, src);
                c.rr(0xF3, 0x0FBD, false, dst, dst, false);
                c.alu_ri(x::SUB, 4, dst, (32 - bits) as i32);
            } else {
                c.rr(0xF3, 0x0FBD, wsz == 8, dst, src, false);
            }
            return true;
        }
        let s = if sz < 4 {
            c.ext(sz, 4, false, dst, src);
            dst
        } else {
            src
        };
        c.test_rr(wsz, s, s);
        let z = c.jcc32(x::CC_E);
        c.bsx(true, wsz, dst, s);
        c.alu_ri(x::XOR, 4, dst, (bits - 1) as i32);
        let done = c.jmp32();
        c.land(z, c.len());
        c.mov_ri(dst, bits);
        c.land(done, c.len());
        return true;
    }
    if ins.sub == m::BIT_CTZ {
        if cfg.cpu.bmi1 && sz >= 4 {
            c.rr(0xF3, 0x0FBC, wsz == 8, dst, src, false);
            return true;
        }
        let s = if sz < 4 {
            c.ext(sz, 4, false, dst, src);
            dst
        } else {
            src
        };
        c.test_rr(wsz, s, s);
        let z = c.jcc32(x::CC_E);
        c.bsx(false, wsz, dst, s);
        let done = c.jmp32();
        c.land(z, c.len());
        c.mov_ri(dst, bits);
        c.land(done, c.len());
        return true;
    }
    return false;
}

fn emit_saturate_indefinite(c: &mut x::Code, d: bool, sz: u32, rd: u8, xs: u8) {
    c.alu_ri(x::CMP, sz, rd, 1);
    let ok = c.jcc32(x::CC_NO);
    let sw = c.written;
    c.sse_rr(
        if d {
            0x66u32
        } else {
            0u32
        },
        0x0F2E,
        xs,
        xs,
    );
    c.written = sw;
    let nan = c.jcc32(x::CC_P);
    let fb: u32 = if d {
        8u32
    } else {
        4u32
    };
    c.movd_from_x(fb, x::R11, xs);
    c.test_rr(fb, x::R11, x::R11);
    let neg = c.jcc32(x::CC_S);
    c.alu_ri(x::SUB, sz, rd, 1);
    let out = c.jmp32();
    c.land(nan, c.len());
    c.alu_rr(x::XOR, 4, rd, rd);
    c.land(neg, c.len());
    c.land(out, c.len());
    c.land(ok, c.len());
}

// Emit scalar floating-point <-> integer and float-width conversions
// (`CVT_SI2F`, `CVT_UI2F`, `CVT_F2SI`, `CVT_F2UI`, `CVT_F2F`). Uses `R10`/`R11`
// and `XMM15` as scratch registers for unsigned 64-bit range splitting and
// saturating/checked NaN/overflow clamping (`ins.disp != 0`).
fn emit_fp_cvt(cr: &mut place::Core, c: &mut x::Code, ins: &m::MInst) bool {
    if ins.sub == m::CVT_SI2F {
        if !is_fp(ins.dst) || !is_gp(ins.src0) {
            return false;
        }
        let d = ins.sz == 8;
        let src_sz = ins.scale as u32;
        let xd = (ins.dst - m::FP_BASE) as u8;
        let gp = ins.src0 as u8;
        if src_sz >= 4 {
            c.cvtsi2f(d, src_sz, xd, gp);
        } else {
            c.ext(src_sz, 4, true, x::R10, gp);
            c.cvtsi2f(d, 4, xd, x::R10);
        }
        return true;
    }
    if ins.sub == m::CVT_UI2F {
        if !is_fp(ins.dst) || !is_gp(ins.src0) {
            return false;
        }
        let d = ins.sz == 8;
        let src_sz = ins.scale as u32;
        let xd = (ins.dst - m::FP_BASE) as u8;
        let gp = ins.src0 as u8;
        if src_sz < 8 {
            c.ext(src_sz, 4, false, x::R10, gp);
            c.cvtsi2f(d, 8, xd, x::R10);
            return true;
        }
        if gp == x::R10 || gp == x::R11 {
            return false;
        }
        c.test_rr(8, gp, gp);
        let neg = c.jcc32(x::CC_S);
        c.cvtsi2f(d, 8, xd, gp);
        let done = c.jmp32();
        c.land(neg, c.len());
        c.mov_rr(8, x::R10, gp);
        c.shift_ri(x::SHR, 8, x::R10, 1);
        c.mov_rr(4, x::R11, gp);
        c.alu_ri(x::AND, 4, x::R11, 1);
        c.alu_rr(x::OR, 8, x::R10, x::R11);
        c.cvtsi2f(d, 8, xd, x::R10);
        c.sse_rr(
            if d {
                0xF2u32
            } else {
                0xF3u32
            },
            0x0F58,
            xd,
            xd,
        );
        c.land(done, c.len());
        return true;
    }
    if ins.sub == m::CVT_F2SI {
        if !is_gp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        let d = ins.scale == 8;
        let gp = ins.dst as u8;
        let xs = (ins.src0 - m::FP_BASE) as u8;
        let checked = ins.disp != 0;
        if checked && gp == x::R11 {
            return false;
        }
        if ins.sz >= 4 {
            let dst_sz = ins.sz as u32;
            c.cvtf2si(d, dst_sz, gp, xs);
            if checked {
                emit_saturate_indefinite(c, d, dst_sz, gp, xs);
            }
            return true;
        }
        c.cvtf2si(d, 8, gp, xs);
        if !checked {
            return true;
        }
        emit_saturate_indefinite(c, d, 8, gp, xs);
        let tb = ins.sz as u32 * 8;
        let lo = (1u64 << (tb - 1) as u64).wrapping_neg();
        let hi = (1u64 << (tb - 1) as u64) - 1;
        c.mov_ri(x::R11, hi);
        c.alu_rr(x::CMP, 8, gp, x::R11);
        c.cmov(x::CC_G, 8, gp, x::R11);
        c.mov_ri(x::R11, lo);
        c.alu_rr(x::CMP, 8, gp, x::R11);
        c.cmov(x::CC_L, 8, gp, x::R11);
        return true;
    }
    if ins.sub == m::CVT_F2UI {
        if !is_gp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        let d = ins.scale == 8;
        let gp = ins.dst as u8;
        let xs = (ins.src0 - m::FP_BASE) as u8;
        let checked = ins.disp != 0;
        if checked && gp == x::R11 || ins.sz == 8 && xs == xsimd::SV0 {
            return false;
        }
        if ins.sz < 8 {
            c.cvtf2si(d, 8, gp, xs);
            if !checked {
                return true;
            }
            emit_saturate_indefinite(c, d, 8, gp, xs);
            let hi: u64 = if ins.sz == 1 {
                0xFFu64
            } else if ins.sz == 2 {
                0xFFFFu64
            } else {
                0xFFFFFFFFu64
            };
            c.mov_ri(x::R11, hi);
            c.alu_rr(x::CMP, 8, gp, x::R11);
            c.cmov(x::CC_G, 8, gp, x::R11);
            c.alu_rr(x::XOR, 4, x::R11, x::R11);
            c.alu_rr(x::CMP, 8, gp, x::R11);
            c.cmov(x::CC_L, 8, gp, x::R11);
            return true;
        }
        let two63: u64 = if d {
            0x43E0000000000000u64
        } else {
            0x5F000000u64
        };
        let k = cr.const_sym("__sc_tab.", [two63]);
        let sw = c.written;
        c.rm(
            if d {
                0x66u32
            } else {
                0u32
            },
            0x0F2E,
            false,
            xs,
            x::rip(),
            false,
        );
        c.written = sw;
        reloc_rip(cr, c, x::R_PC32, k, 0);
        let big = c.jcc32(x::CC_AE);
        c.cvtf2si(d, 8, gp, xs);
        if checked {
            c.alu_rr(x::XOR, 4, x::R11, x::R11);
            c.test_rr(8, gp, gp);
            c.cmov(x::CC_S, 8, gp, x::R11);
        }
        let done = c.jmp32();
        c.land(big, c.len());
        let tx = xsimd::SV0;
        c.vmov(tx, xs);
        c.rm(
            if d {
                0xF2u32
            } else {
                0xF3u32
            },
            0x0F5C,
            false,
            tx,
            x::rip(),
            false,
        );
        reloc_rip(cr, c, x::R_PC32, k, 0);
        c.cvtf2si(d, 8, gp, tx);
        if checked {
            c.alu_ri(x::CMP, 8, gp, 1);
            let ok = c.jcc32(x::CC_NO);
            c.mov_ri(gp, 0xFFFFFFFFFFFFFFFFu64);
            let out = c.jmp32();
            c.land(ok, c.len());
            c.btc_ri(gp, 63);
            c.land(out, c.len());
        } else {
            c.btc_ri(gp, 63);
        }
        c.land(done, c.len());
        return true;
    }
    if ins.sub == m::CVT_F32_F64 {
        if !is_fp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        let xd = (ins.dst - m::FP_BASE) as u8;
        let xs = (ins.src0 - m::FP_BASE) as u8;
        if c.vex {
            c.vex_rr(0xF3, 1, 0x5A, false, false, xd, xs, xs);
        } else {
            c.sse_rr(0xF3, 0x0F5A, xd, xs);
        }
        return true;
    }
    if ins.sub == m::CVT_F64_F32 {
        if !is_fp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        let xd = (ins.dst - m::FP_BASE) as u8;
        let xs = (ins.src0 - m::FP_BASE) as u8;
        if c.vex {
            c.vex_rr(0xF2, 1, 0x5A, false, false, xd, xs, xs);
        } else {
            c.sse_rr(0xF2, 0x0F5A, xd, xs);
        }
        return true;
    }
    if ins.sub == m::CVT_GP_XMM {
        if !is_fp(ins.dst) || !is_gp(ins.src0) {
            return false;
        }
        c.movd_to_x(ins.sz, (ins.dst - m::FP_BASE) as u8, ins.src0 as u8);
        return true;
    }
    if ins.sub == m::CVT_XMM_GP {
        if !is_gp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        c.movd_from_x(ins.sz, ins.dst as u8, (ins.src0 - m::FP_BASE) as u8);
        return true;
    }
    if ins.sub == m::CVT_VEXTRACT {
        if !is_gp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        let rd = ins.dst as u8;
        let xs = (ins.src0 - m::FP_BASE) as u8;
        let lane = ins.disp as u32 & 0xFF;
        if ins.sz == 1 {
            c.rr(0x66, 0x0F3A14, false, xs, rd, false);
        } else if ins.sz == 2 {
            c.rr(0x66, 0x0FC5, false, rd, xs, false);
        } else if ins.sz == 4 {
            c.rr(0x66, 0x0F3A16, false, xs, rd, false);
        } else {
            c.rr(0x66, 0x0F3A16, true, xs, rd, false);
        }
        c.byte(lane);
        return true;
    }
    if ins.sub == m::CVT_HTOF {
        if !is_fp(ins.dst) || !is_gp(ins.src0) {
            return false;
        }
        let xd = (ins.dst - m::FP_BASE) as u8;
        c.movd_to_x(4, xd, ins.src0 as u8);
        c.vex_rr(0x66, 2, 0x13, false, false, xd, 0, xd);
        return true;
    }
    if ins.sub == m::CVT_FTOH {
        if !is_fp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        let xd = (ins.dst - m::FP_BASE) as u8;
        let xs = (ins.src0 - m::FP_BASE) as u8;
        c.vex_rr(0x66, 3, 0x1D, false, false, xs, 0, xd);
        c.byte(0);
        return true;
    }
    if ins.sub == m::CVT_PMOVMSKB || ins.sub == m::CVT_MOVMSKPS || ins.sub == m::CVT_MOVMSKPD {
        if !is_gp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        let (pfx, opc) = if ins.sub == m::CVT_PMOVMSKB {
            (0x66u32, 0x0FD7u32)
        } else if ins.sub == m::CVT_MOVMSKPS {
            (0u32, 0x0F50u32)
        } else {
            (0x66u32, 0x0F50u32)
        };
        c.rr(pfx, opc, false, ins.dst as u8, (ins.src0 - m::FP_BASE) as u8, false);
        return true;
    }
    if ins.sub == m::CVT_SPLAT_GP {
        if !is_fp(ins.dst) || !is_gp(ins.src0) {
            return false;
        }
        let xd = (ins.dst - m::FP_BASE) as u8;
        let eb = ins.sz;
        c.movd_to_x(
            if eb == 8 {
                8u32
            } else {
                4u32
            },
            xd,
            ins.src0 as u8,
        );
        if eb == 8 {
            c.sse_rr(0x66, 0x0F6C, xd, xd);
            return true;
        }
        if eb == 1 {
            c.sse_rr(0x66, 0x0F60, xd, xd);
        }
        if eb <= 2 {
            c.sse_rr(0xF2, 0x0F70, xd, xd);
            c.byte(0);
        }
        c.sse_rr(0x66, 0x0F70, xd, xd);
        c.byte(0);
        return true;
    }
    if ins.sub == m::CVT_SPLAT_FP {
        if !is_fp(ins.dst) || !is_fp(ins.src0) {
            return false;
        }
        let xd = (ins.dst - m::FP_BASE) as u8;
        let xs = (ins.src0 - m::FP_BASE) as u8;
        if xd != xs {
            c.vmov(xd, xs);
        }
        if ins.sz == 8 {
            c.sse_rr(0x66, 0x0F14, xd, xd);
        } else {
            c.sse_rr(0, 0x0FC6, xd, xd);
            c.byte(0);
        }
        return true;
    }
    return false;
}

/// Emit physical-register `mf` linearly into `c` and populate `cr`, `calls`, jump tables, and `out` for `x64gen::finish`; return false on unsupported MIR.
pub(package) fn emit(
    mf: &m::MirFn,
    cr: &mut place::Core,
    c: &mut x::Code,
    calls: &mut Vector<ob::OCall>,
    jt: &mut Vector<(u32, u32, u32, u32)>,
    cjt: &mut Vector<(u32, u32, u32, u32, u32, u32)>,
    mem_stubs: &mut [u32; 5],
    noret_rels: &mut Vector<u32>,
    cfg: &m::MirCfg,
    out: &mut m::MirOut,
) bool {
    let nblk = mf.blocks.len();
    c.vex = cfg.avx;
    out.uses_ymm = mf.uses_ymm;
    let blk_cap = if cr.blk_at.len() > nblk {
        cr.blk_at.len()
    } else {
        nblk
    };
    cr.blk_at.truncate(0);
    cr.blk_at.reserve(blk_cap);
    for _ in 0..blk_cap {
        cr.blk_at.push(NONE);
    }

    out.called = false;
    out.has_ind_call = false;
    out.warm_fall = false;
    out.stop = NONE;
    out.used_csr = mf.used_csr;
    out.warm_csr = 0;
    out.spill_top = mf.spill_bytes;
    out.frame_bytes = if mf.frame_bytes != 0 {
        mf.frame_bytes
    } else {
        mf.spill_base + mf.spill_bytes
    };
    out.max_slot_align = mf.max_slot_align;
    if cfg.verify {
        let fb_i64 = out.frame_bytes as i64;
        for b in 0..nblk {
            let bk = mf.blocks[b];
            for i in bk.lo as usize..bk.hi as usize {
                let ins = mf.insts[i];
                if (ins.fl & m::MIF_DEAD) != 0 {
                    continue;
                }
                if ins.base == m::MEM_RSP && ins.idx == m::NO_REG && ins.op != m::MI_LEA {
                    let msz: i64 = if ins.op == m::MI_MOVZX_M || ins.op == m::MI_MOVSX_M {
                        ins.sub
                    } else if ins.sz > 0 {
                        ins.sz
                    } else {
                        1i64
                    };
                    if ins.disp < 0 || ins.disp as i64 + msz > fb_i64 {
                        cr.err.format_into(
                            "x64mir verify: MEM_RSP access [{}..{}) exceeds frame_bytes {}",
                            ins.disp,
                            ins.disp as i64 + msz,
                            fb_i64,
                        );
                        return false;
                    }
                }
                if (ins.op == m::MI_SPILL_ST || ins.op == m::MI_SPILL_LD || ins.base == m::MEM_SPILL) && ins.disp >= 0 && ins.disp as usize < mf.slot_off.len() {
                    let off = mf.spill_base as i64 + mf.slot_off[ins.disp as usize] as i64;
                    let msz: i64 = if ins.op == m::MI_MOVZX_M || ins.op == m::MI_MOVSX_M {
                        ins.sub
                    } else if ins.sz > 0 {
                        ins.sz
                    } else {
                        1i64
                    };
                    if off + msz > fb_i64 {
                        cr.err.format_into(
                            "x64mir verify: MEM_SPILL access [{}..{}) exceeds frame_bytes {}",
                            off,
                            off + msz,
                            fb_i64,
                        );
                        return false;
                    }
                }
            }
        }
    }

    let mut flags_live = Vector::<bool>::new();
    let mut cf_live = Vector::<bool>::new();
    let mut mir_written: u64 = 0;
    let mut asm_written: u64 = 0;
    let mut warm_written: u64 = 0;
    let mut shrink_cfg_bad = false;
    if cr.shrink {
        // Shrink-wrap requires a monotonic `0..first_after` / `first_after..nblk` partition;
        // Win64 SEH additionally forbids any `after -> warm` edges, while SysV allows them
        // via `f.leave` stubs as long as no CSR is live-in across the merge.
        let mut first_after: usize = nblk;
        for b in 0..nblk {
            if (mf.blocks[b].flags & m::MBF_AFTER) != 0 {
                first_after = b;
                break;
            }
        }
        if first_after == 0 || first_after >= nblk {
            shrink_cfg_bad = true;
        } else {
            let mut has_after_to_warm = false;
            let mut blk_jtbl = Vector::<u32>::new();
            for b in first_after..nblk {
                let bk = mf.blocks[b];
                if (bk.flags & m::MBF_AFTER) == 0 {
                    shrink_cfg_bad = true;
                    break;
                }
                if bk.succ0 != m::NONE_BLK && bk.succ0 as usize < first_after || bk.succ1 != m::NONE_BLK && bk.succ1 as usize < first_after {
                    if cfg.win {
                        shrink_cfg_bad = true;
                        break;
                    }
                    has_after_to_warm = true;
                }
            }
            if !shrink_cfg_bad && mf.jtbls.len() > 0 {
                blk_jtbl.resize_default(nblk);
                for b in 0..nblk {
                    blk_jtbl[b] = m::NONE_BLK;
                    let bk = mf.blocks[b];
                    let mut bi = bk.hi as usize;
                    while bi > bk.lo as usize {
                        bi -= 1;
                        let ins = mf.insts[bi];
                        if (ins.fl & m::MIF_DEAD) != 0 {
                            continue;
                        }
                        if ins.op == m::MI_JTBL && ins.imm_idx as usize < mf.jtbls.len() {
                            blk_jtbl[b] = ins.imm_idx;
                            if b >= first_after {
                                let jt = mf.jtbls[ins.imm_idx as usize];
                                if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < first_after {
                                    if cfg.win {
                                        shrink_cfg_bad = true;
                                    } else {
                                        has_after_to_warm = true;
                                    }
                                } else {
                                    for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
                                        if mf.jt_targets[k as usize] as usize < first_after {
                                            if cfg.win {
                                                shrink_cfg_bad = true;
                                                break;
                                            }
                                            has_after_to_warm = true;
                                        }
                                    }
                                }
                            }
                        }
                        break;
                    }
                    if shrink_cfg_bad {
                        break;
                    }
                }
            }
            if !shrink_cfg_bad && has_after_to_warm {
                let mut use_m = Vector::<u64>::new();
                let mut def_m = Vector::<u64>::new();
                let mut in_m = Vector::<u64>::new();
                use_m.resize_default(nblk);
                def_m.resize_default(nblk);
                in_m.resize_default(nblk);
                for b in 0..nblk {
                    let bk = mf.blocks[b];
                    let mut um: u64 = 0;
                    let mut dm: u64 = 0;
                    for i in bk.lo as usize..bk.hi as usize {
                        let ins = mf.insts[i];
                        if (ins.fl & m::MIF_DEAD) != 0 {
                            continue;
                        }
                        let rd = inst_reads_mask(mf, &ins, cfg) & X64_PHYS_MASK;
                        um |= rd & ~dm;
                        dm |= inst_writes_mask(mf, &ins) & X64_PHYS_MASK;
                    }
                    use_m[b] = um;
                    def_m[b] = dm;
                    in_m[b] = um;
                }
                for _iter in 0..nblk + 2 {
                    let mut chg = false;
                    let mut b = nblk;
                    while b > 0 {
                        b -= 1;
                        let bk = mf.blocks[b];
                        let mut out_m: u64 = 0;
                        if bk.succ0 != m::NONE_BLK && bk.succ0 as usize < nblk {
                            out_m |= in_m[bk.succ0 as usize];
                        }
                        if bk.succ1 != m::NONE_BLK && bk.succ1 as usize < nblk {
                            out_m |= in_m[bk.succ1 as usize];
                        }
                        if blk_jtbl.len() == nblk && blk_jtbl[b] != m::NONE_BLK {
                            let jt = mf.jtbls[blk_jtbl[b] as usize];
                            if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nblk {
                                out_m |= in_m[jt.def_blk as usize];
                            }
                            for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
                                let t = mf.jt_targets[k as usize] as usize;
                                if t < nblk {
                                    out_m |= in_m[t];
                                }
                            }
                        }
                        let ni = use_m[b] | out_m & ~def_m[b];
                        if ni != in_m[b] {
                            in_m[b] = ni;
                            chg = true;
                        }
                    }
                    if !chg {
                        break;
                    }
                }
                for b in first_after..nblk {
                    let bk = mf.blocks[b];
                    if bk.succ0 != m::NONE_BLK && bk.succ0 as usize < first_after {
                        warm_written |= in_m[bk.succ0 as usize];
                    }
                    if bk.succ1 != m::NONE_BLK && bk.succ1 as usize < first_after {
                        warm_written |= in_m[bk.succ1 as usize];
                    }
                    if blk_jtbl.len() == nblk && blk_jtbl[b] != m::NONE_BLK {
                        let jt = mf.jtbls[blk_jtbl[b] as usize];
                        if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < first_after {
                            warm_written |= in_m[jt.def_blk as usize];
                        }
                        for k in jt.tgt_lo..jt.tgt_lo + jt.tgt_len {
                            let t = mf.jt_targets[k as usize] as usize;
                            if t < first_after {
                                warm_written |= in_m[t];
                            }
                        }
                    }
                }
            }
        }
    }

    let blk_in_z32 = compute_blk_in_z32(mf);
    for b in 0..nblk {
        let blk = mf.blocks[b];
        if cr.shrink && cr.fat == NONE && (blk.flags & m::MBF_AFTER) != 0 {
            cr.fat = c.len();
            out.warm_csr = if shrink_cfg_bad {
                X64_PHYS_MASK
            } else {
                c.written | warm_written
            };
            if !shrink_cfg_bad && b > 0 {
                let prev = mf.blocks[b - 1];
                let mut fall = true;
                let mut pk = prev.hi as usize;
                while pk > prev.lo as usize {
                    pk -= 1;
                    let pins = mf.insts[pk];
                    if (pins.fl & m::MIF_DEAD) != 0 {
                        continue;
                    }
                    if pins.op == m::MI_RET || pins.op == m::MI_TAILCALL || pins.op == m::MI_TRAP || pins.op == m::MI_JTBL {
                        fall = false;
                    } else if pins.op == m::MI_JMP {
                        fall = pins.disp as usize == b;
                    } else if pins.op == m::MI_CALL && pins.imm_idx as usize < mf.calls.len() && mf.calls[pins.imm_idx as usize].is_noret {
                        fall = false;
                    }
                    break;
                }
                out.warm_fall = fall;
            }
        }
        cr.blk_at[b] = c.len();
        let lo = blk.lo as usize;
        let hi = blk.hi as usize;
        if lo > hi || hi > mf.insts.len() {
            return false;
        }

        let blen = hi - lo;
        flags_live.truncate(0);
        flags_live.resize_default(blen);
        cf_live.truncate(0);
        cf_live.resize_default(blen);
        let mut last_live: usize = hi;
        let mut flive = (blk.flags & m::MBF_FLAGS_OUT) != 0;
        let mut cflive = flive;
        let mut k = hi;
        while k > lo {
            k -= 1;
            let ins = mf.insts[k];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if last_live == hi {
                last_live = k;
            }
            flags_live[k - lo] = flive;
            cf_live[k - lo] = cflive;
            if inst_writes_flags(&ins) {
                flive = false;
                cflive = false;
            }
            if inst_reads_flags(&ins) {
                flive = true;
                if ins.op == m::MI_JCC || ins.op == m::MI_SETCC || ins.op == m::MI_CMOV_RR || ins.op == m::MI_CMOV_RM {
                    let cc = ins.sub;
                    if cc == x::CC_B || cc == x::CC_AE || cc == x::CC_BE || cc == x::CC_A {
                        cflive = true;
                    }
                } else {
                    cflive = true;
                }
            }
        }

        let mut z32_e: u32 = if b < blk_in_z32.len() {
            blk_in_z32[b]
        } else {
            0
        };
        let mut setcc_prezeroed: usize = hi;
        for i in lo..hi {
            let ins = mf.insts[i];
            if (ins.fl & m::MIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::MI_CMP_RR || ins.op == m::MI_CMP_RI || ins.op == m::MI_CMP_RM || ins.op == m::MI_TEST_RR || ins.op == m::MI_TEST_RI || ins.op == m::MI_TEST_RM {
                let mut ni = i + 1;
                while ni < hi && (mf.insts[ni].fl & m::MIF_DEAD) != 0 {
                    ni += 1;
                }
                if ni < hi {
                    let nxt = mf.insts[ni];
                    if nxt.op == m::MI_SETCC && nxt.sz != 0 && is_gp(nxt.dst) && nxt.dst != x::RSP && (cfg.fb >= 16 || nxt.dst != cfg.fb) && (inst_reads_mask(
                        mf,
                        &ins,
                        cfg,
                    ) & rbit(nxt.dst)) == 0 {
                        c.alu_rr(x::XOR, 4, nxt.dst as u8, nxt.dst as u8);
                        setcc_prezeroed = ni;
                    }
                }
            }
            let prev_z32_e = z32_e;
            let wr_z = inst_writes_mask(mf, &ins);
            if wr_z != 0 {
                z32_e &= ~(wr_z as u32 & 0xFFFFu32);
            }
            if inst_produces_z32(mf, &ins, prev_z32_e) {
                z32_e |= 1u32 << ins.dst;
            }
            if ins.line_idx != 0 {
                place::row(&mut cr.rows, c.len(), ins.line_idx);
            }
            if ins.op != m::MI_CALL && ins.op != m::MI_TAILCALL {
                let wm = inst_writes_mask(mf, &ins);
                mir_written |= wm;
                if cr.shrink && cr.fat == NONE {
                    warm_written |= wm | inst_reads_mask(mf, &ins, cfg);
                }
            } else if cr.shrink && cr.fat == NONE {
                if ins.op == m::MI_TAILCALL {
                    warm_written |= inst_reads_mask(mf, &ins, cfg);
                } else {
                    warm_written |= X64_PHYS_MASK;
                }
            }
            let is_last = i == last_live;

            switch ins.op {
                m::MI_NOP => {},
                m::MI_COPY => {
                    if (ins.fl & m::MIF_FP) != 0 {
                        if !is_fp(ins.dst) || !is_fp(ins.src0) {
                            return false;
                        }
                        let xd = (ins.dst - m::FP_BASE) as u8;
                        let xs = (ins.src0 - m::FP_BASE) as u8;
                        if xd != xs {
                            if ins.sz == 64 {
                                c.evex_rr(0x66, 1, 0x6F, true, xd, 0, xs);
                            } else if ins.sz == 32 {
                                c.vex_rr(0, 1, 0x28, false, true, xd, 0, xs);
                            } else {
                                c.vmov(xd, xs);
                            }
                        }
                    } else {
                        if !is_gp(ins.dst) || !is_gp(ins.src0) {
                            cr.err.format_into("MI_COPY gp bad dst={} src0={} sz={}", ins.dst, ins.src0, ins.sz);
                            return false;
                        }
                        if ins.dst != ins.src0 {
                            let sz = if ins.sz <= 4 || ins.dst < 8 && ins.src0 < 8 && (prev_z32_e & 1u32 << ins.src0) != 0 {
                                4u32
                            } else {
                                8u32
                            };
                            c.mov_rr(sz, ins.dst as u8, ins.src0 as u8);
                        }
                    }
                },
                m::MI_MOVI => {
                    if !is_gp(ins.dst) {
                        return false;
                    }
                    let v = imm_of(mf, &ins) as u64;
                    if v == 0 && !flags_live[i - lo] {
                        c.alu_rr(x::XOR, 4, ins.dst as u8, ins.dst as u8);
                    } else {
                        c.mov_ri(ins.dst as u8, v);
                    }
                },
                m::MI_MOVSX => {
                    if !is_gp(ins.dst) || !is_gp(ins.src0) {
                        return false;
                    }
                    if ins.sub == 8 {
                        if ins.dst != ins.src0 {
                            c.mov_rr(8, ins.dst as u8, ins.src0 as u8);
                        }
                    } else {
                        let to = if ins.sz <= 4 {
                            4u32
                        } else {
                            8u32
                        };
                        c.ext(ins.sub, to, true, ins.dst as u8, ins.src0 as u8);
                    }
                },
                m::MI_MOVZX => {
                    if !is_gp(ins.dst) || !is_gp(ins.src0) {
                        return false;
                    }
                    if ins.sub == 8 {
                        if ins.dst != ins.src0 {
                            c.mov_rr(8, ins.dst as u8, ins.src0 as u8);
                        }
                    } else {
                        c.ext(ins.sub, 4, false, ins.dst as u8, ins.src0 as u8);
                    }
                },
                m::MI_MOVSX_M => {
                    if !is_gp(ins.dst) {
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    let from = if ins.sub == 0 {
                        ins.sz as u32
                    } else {
                        ins.sub as u32
                    };
                    if ins.sz <= 4 && from < 4 {
                        c.load_sx32(from, ins.dst as u8, mem);
                    } else {
                        c.load(from, from < 8 && (from != 4 || ins.sz == 8), ins.dst as u8, mem);
                    }
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_MOVZX_M => {
                    if !is_gp(ins.dst) {
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    let from = if ins.sub == 0 {
                        ins.sz as u32
                    } else {
                        ins.sub as u32
                    };
                    c.load(from, false, ins.dst as u8, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_LEA => {
                    if !is_gp(ins.dst) {
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    if ins.sz <= 4 {
                        c.lea32(ins.dst as u8, mem);
                    } else {
                        c.lea(ins.dst as u8, mem);
                    }
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_SYMADDR => {
                    if !is_gp(ins.dst) || ins.disp < 0 || ins.disp as usize >= mf.syms.len() {
                        return false;
                    }
                    if cr.bp == null || cr.pkg == null {
                        return false;
                    }
                    let ms = mf.syms[ins.disp as usize];
                    let dst = ins.dst as u8;
                    if ins.sub == 3 {
                        c.lea(dst, x::rip());
                        reloc_rip(cr, c, x::R_PC32, ms.lir_sym, ms.addend);
                        continue;
                    }
                    let ps = cr.p().syms[cr.b().syms[ms.lir_sym as usize] as usize];
                    let os = cr.osym_of(ms.lir_sym);
                    if ps.kind == SK_TLS {
                        if cfg.win {
                            if dst == x::R10 {
                                return false;
                            }
                            cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
                            let ti = cr.obj().sym("_tls_index");
                            c.rm(0, 0x8B, false, x::R10, x::rip(), false);
                            reloc_rip(cr, c, x::R_PC32, ti, 0);
                            c.mark_written(1u64 << dst as u64);
                            c.byte(0x65);
                            c.byte(0x48 | dst >> 3 << 2);
                            c.byte(0x8B);
                            c.byte((dst & 7) << 3 | 4);
                            c.byte(0x25);
                            c.d32(0x58);
                            c.rm(0, 0x8B, true, dst, x::ix(dst, x::R10, 3, 0), false);
                            c.mark_written(1u64 << dst as u64);
                            c.byte(0x48 | dst >> 3 << 2 | dst >> 3);
                            c.byte(0x8D);
                            c.byte(0x80 | (dst & 7) << 3 | dst & 7);
                            if (dst & 7) == 4 {
                                c.byte(0x24);
                            }
                            let at = c.len();
                            c.d32(0);
                            cr.rels.push(place::CRel { at: at, kind: x::R_SECREL, sym: os, addend: ms.addend });
                        } else if !cr.p().pic && !ps.ext {
                            cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
                            c.mark_written(1u64 << dst as u64);
                            c.byte(0x64);
                            c.byte(0x48 | dst >> 3 << 2);
                            c.byte(0x8B);
                            c.byte((dst & 7) << 3 | 4);
                            c.byte(0x25);
                            c.d32(0);
                            c.mark_written(1u64 << dst as u64);
                            c.byte(0x48 | dst >> 3 << 2 | dst >> 3);
                            c.byte(0x8D);
                            c.byte(0x80 | (dst & 7) << 3 | dst & 7);
                            if (dst & 7) == 4 {
                                c.byte(0x24);
                            }
                            let at = c.len();
                            c.d32(0);
                            cr.rels.push(place::CRel { at: at, kind: x::R_TPOFF32, sym: os, addend: ms.addend });
                        } else {
                            return false;
                        }
                        continue;
                    }
                    let use_got = (ins.fl & m::MIF_GOT) != 0 || ms.is_got || ps.ext || cr.p().pic && ps.linkage == SL_GLOBAL;
                    if use_got && cfg.win && ps.ext {
                        let rp = refptr(cr, os);
                        c.rm(0, 0x8B, true, dst, x::rip(), false);
                        reloc_rip(cr, c, x::R_PC32, rp, 0);
                        if ms.addend != 0 {
                            c.lea(dst, x::at(dst, ms.addend));
                        }
                    } else if use_got {
                        c.rm(0, 0x8B, true, dst, x::rip(), false);
                        reloc_rip(cr, c, x::R_REX_GOTPCRELX, os, 0);
                        if ms.addend != 0 {
                            c.lea(dst, x::at(dst, ms.addend));
                        }
                    } else {
                        c.lea(dst, x::rip());
                        reloc_rip(cr, c, x::R_PC32, os, ms.addend);
                    }
                },
                m::MI_LOAD => {
                    if !is_gp(ins.dst) {
                        return false;
                    }
                    if ins.base == m::MEM_RIP && ins.disp >= 0 && ins.disp as usize < mf.syms.len() && cr.bp != null && cr.pkg != null {
                        let ms = mf.syms[ins.disp as usize];
                        let ps = cr.p().syms[cr.b().syms[ms.lir_sym as usize] as usize];
                        if ps.kind == SK_TLS && !cfg.win && !cr.p().pic && !ps.ext {
                            let os = cr.osym_of(ms.lir_sym);
                            cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
                            let dst = ins.dst as u8;
                            c.mark_written(1u64 << dst as u64);
                            c.byte(0x64);
                            if ins.sz == 1 || ins.sz == 2 {
                                if dst >= 8 {
                                    c.byte(0x44);
                                }
                                c.byte(0x0F);
                                c.byte(
                                    if ins.sz == 1 {
                                        0xB6u8
                                    } else {
                                        0xB7u8
                                    },
                                );
                            } else {
                                let rex: u8 = if ins.sz == 8 {
                                    8u8
                                } else {
                                    0u8
                                } | dst >> 3 << 2;
                                if rex != 0 {
                                    c.byte(0x40 | rex);
                                }
                                c.byte(0x8B);
                            }
                            c.byte((dst & 7) << 3 | 4);
                            c.byte(0x25);
                            let at = c.len();
                            c.d32(0);
                            cr.rels.push(place::CRel { at: at, kind: x::R_TPOFF32, sym: os, addend: ms.addend });
                            continue;
                        }
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        cr.err.format_into("MI_LOAD resolve_mem base={} idx={} disp={}", ins.base, ins.idx, ins.disp);
                        return false;
                    }
                    c.load(ins.sz, false, ins.dst as u8, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_STORE => {
                    if !is_gp(ins.src0) {
                        cr.err.format_into("MI_STORE bad src0={}", ins.src0);
                        return false;
                    }
                    if ins.base == m::MEM_RIP && ins.disp >= 0 && ins.disp as usize < mf.syms.len() && cr.bp != null && cr.pkg != null {
                        let ms = mf.syms[ins.disp as usize];
                        let ps = cr.p().syms[cr.b().syms[ms.lir_sym as usize] as usize];
                        if ps.kind == SK_TLS && !cfg.win && !cr.p().pic && !ps.ext {
                            let os = cr.osym_of(ms.lir_sym);
                            cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
                            let src = ins.src0 as u8;
                            c.byte(0x64);
                            if ins.sz == 2 {
                                c.byte(0x66);
                            }
                            let rex: u8 = if ins.sz == 8 {
                                8u8
                            } else {
                                0u8
                            } | src >> 3 << 2;
                            if rex != 0 || ins.sz == 1 && src >= 4 {
                                c.byte(0x40 | rex);
                            }
                            c.byte(
                                if ins.sz == 1 {
                                    0x88u8
                                } else {
                                    0x89u8
                                },
                            );
                            c.byte((src & 7) << 3 | 4);
                            c.byte(0x25);
                            let at = c.len();
                            c.d32(0);
                            cr.rels.push(place::CRel { at: at, kind: x::R_TPOFF32, sym: os, addend: ms.addend });
                            continue;
                        }
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    c.store(ins.sz, ins.src0 as u8, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_RMW_MR => {
                    if !is_gp(ins.src0) {
                        cr.err.format_into("MI_RMW_MR bad src0={}", ins.src0);
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        cr.err.format_into("MI_RMW_MR resolve_mem base={} idx={} disp={}", ins.base, ins.idx, ins.disp);
                        return false;
                    }
                    c.alu_mr(ins.sub, ins.sz, mem, ins.src0 as u8);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_RMW_MI => {
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        cr.err.format_into("MI_RMW_MI resolve_mem base={} idx={} disp={}", ins.base, ins.idx, ins.disp);
                        return false;
                    }
                    let imm = imm_of(mf, &ins) as i32;
                    c.alu_mi(ins.sub, ins.sz, mem, imm);
                    if rel.has {
                        let isz: u32 = if ins.sz == 1 || imm >= -128 && imm < 128 {
                            1u32
                        } else if ins.sz == 2 {
                            2u32
                        } else {
                            4u32
                        };
                        cr.rels.push(
                            place::CRel {
                                at: c.len() - 4 - isz,
                                kind: rel.kind,
                                sym: rel.sym,
                                addend: rel.addend - (4 + isz) as i32,
                            },
                        );
                    }
                },
                m::MI_STOREI => {
                    let imm = imm_of(mf, &ins) as i32;
                    if ins.base == m::MEM_RIP && ins.disp >= 0 && ins.disp as usize < mf.syms.len() && cr.bp != null && cr.pkg != null {
                        let ms = mf.syms[ins.disp as usize];
                        let ps = cr.p().syms[cr.b().syms[ms.lir_sym as usize] as usize];
                        if ps.kind == SK_TLS && !cfg.win && !cr.p().pic && !ps.ext {
                            let os = cr.osym_of(ms.lir_sym);
                            cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
                            c.byte(0x64);
                            if ins.sz == 2 {
                                c.byte(0x66);
                            } else if ins.sz == 8 {
                                c.byte(0x48);
                            }
                            c.byte(
                                if ins.sz == 1 {
                                    0xC6u8
                                } else {
                                    0xC7u8
                                },
                            );
                            c.byte(0x04);
                            c.byte(0x25);
                            let at = c.len();
                            c.d32(0);
                            if ins.sz == 1 {
                                c.byte(imm as u8);
                            } else if ins.sz == 2 {
                                c.byte(imm as u8);
                                c.byte((imm >> 8) as u8);
                            } else {
                                c.d32(imm as u32);
                            }
                            cr.rels.push(place::CRel { at: at, kind: x::R_TPOFF32, sym: os, addend: ms.addend });
                            continue;
                        }
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    c.store_i(ins.sz, imm, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_ALU_RR => {
                    if !is_gp(ins.dst) || !is_gp(ins.src1) {
                        cr.err.format_into("MI_ALU_RR bad dst={} src1={}", ins.dst, ins.src1);
                        return false;
                    }
                    c.alu_rr(ins.sub, ins.sz, ins.dst as u8, ins.src1 as u8);
                },
                m::MI_ALU_RI => {
                    if !is_gp(ins.dst) {
                        cr.err.format_into("MI_ALU_RI bad dst={}", ins.dst);
                        return false;
                    }
                    let imm = imm_of(mf, &ins) as i32;
                    if !cf_live[i - lo] && (ins.sz == 4 || ins.sz == 8) && (ins.sub == x::ADD as u8 || ins.sub == x::SUB as u8) && (imm == 1 || imm == -1) {
                        c.inc_dec_r(ins.sz, ins.sub == x::SUB as u8 == (imm == 1), ins.dst as u8);
                    } else {
                        c.alu_ri(ins.sub, ins.sz, ins.dst as u8, imm);
                    }
                },
                m::MI_ALU_RM => {
                    if !is_gp(ins.dst) {
                        cr.err.format_into("MI_ALU_RM bad dst={}", ins.dst);
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    c.alu_rm(ins.sub, ins.sz, ins.dst as u8, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_CMP_RR => {
                    if !is_gp(ins.src0) || !is_gp(ins.src1) {
                        return false;
                    }
                    c.alu_rr(x::CMP, ins.sz, ins.src0 as u8, ins.src1 as u8);
                },
                m::MI_CMP_RI => {
                    if !is_gp(ins.src0) {
                        return false;
                    }
                    let imm = imm_of(mf, &ins) as i32;
                    if imm == 0 {
                        c.test_rr(ins.sz, ins.src0 as u8, ins.src0 as u8);
                    } else {
                        c.alu_ri(x::CMP, ins.sz, ins.src0 as u8, imm);
                    }
                },
                m::MI_CMP_RM => {
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    if ins.src0 == m::NO_REG {
                        let imm = imm_of(mf, &ins) as i32;
                        c.alu_mi(x::CMP, ins.sz, mem, imm);
                    } else if is_gp(ins.src0) {
                        c.alu_rm(x::CMP, ins.sz, ins.src0 as u8, mem);
                    } else {
                        return false;
                    }
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_TEST_RR => {
                    if !is_gp(ins.src0) || !is_gp(ins.src1) {
                        return false;
                    }
                    c.test_rr(ins.sz, ins.src0 as u8, ins.src1 as u8);
                },
                m::MI_BT_RR => {
                    if !is_gp(ins.src0) || !is_gp(ins.src1) {
                        return false;
                    }
                    c.bt_rr(ins.sz, ins.src0 as u8, ins.src1 as u8);
                },
                m::MI_BT_RI => {
                    if !is_gp(ins.src0) {
                        return false;
                    }
                    let k = imm_of(mf, &ins) as u32 & ins.sz as u32 * 8 - 1;
                    c.bt_ri(ins.sz, ins.src0 as u8, k);
                },
                m::MI_TEST_RI => {
                    if !is_gp(ins.src0) {
                        return false;
                    }
                    let imm = imm_of(mf, &ins) as u32;
                    if ins.sz == 2 {
                        let r = ins.src0 as u8;
                        c.byte(0x66);
                        if r == x::RAX {
                            c.byte(0xA9);
                        } else {
                            let sw = c.written;
                            c.rr(0, 0xF7, false, 0, r, false);
                            c.written = sw;
                        }
                        c.byte(imm);
                        c.byte(imm >> 8);
                    } else {
                        c.test_ri(ins.sz, ins.src0 as u8, imm);
                    }
                },
                m::MI_TEST_RM => {
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    if ins.src0 == m::NO_REG {
                        let imm = imm_of(mf, &ins) as u32;
                        c.test_mi(ins.sz, mem, imm);
                    } else if is_gp(ins.src0) {
                        let sz = ins.sz as u32;
                        let sw = c.written;
                        if sz == 2 {
                            c.byte(0x66);
                        }
                        c.rm(
                            0,
                            if sz == 1 {
                                0x84u32
                            } else {
                                0x85u32
                            },
                            sz == 8,
                            ins.src0 as u8,
                            mem,
                            sz == 1,
                        );
                        c.written = sw;
                    } else {
                        return false;
                    }
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_UNARY => {
                    if !is_gp(ins.dst) {
                        cr.err.format_into("MI_UNARY bad dst={}", ins.dst);
                        return false;
                    }
                    c.unary(ins.sub, ins.sz, ins.dst as u8);
                },
                m::MI_SHIFT_RI => {
                    if !is_gp(ins.dst) {
                        cr.err.format_into("MI_SHIFT_RI bad dst={}", ins.dst);
                        return false;
                    }
                    let mask = if ins.sz == 8 {
                        63u32
                    } else {
                        31u32
                    };
                    let amt = imm_of(mf, &ins) as u32 & mask;
                    if ins.sub == SHIFT_SHRD {
                        if !is_gp(ins.src1) {
                            cr.err.format_into("MI_SHIFT_RI shrd bad src1={}", ins.src1);
                            return false;
                        }
                        c.shrd_ri(ins.sz, ins.dst as u8, ins.src1 as u8, amt);
                    } else {
                        c.shift_ri(ins.sub, ins.sz, ins.dst as u8, amt);
                    }
                },
                m::MI_SHIFT_CL => {
                    if !is_gp(ins.dst) {
                        cr.err.format_into(
                            "MI_SHIFT_CL bad dst={} src0={} sub={} sz={}",
                            ins.dst,
                            ins.src0,
                            ins.sub,
                            ins.sz,
                        );
                        return false;
                    }
                    c.shift_cl(ins.sub, ins.sz, ins.dst as u8);
                },
                m::MI_IMUL_RR => {
                    if !is_gp(ins.dst) || !is_gp(ins.src1) {
                        return false;
                    }
                    let sz = if ins.sz == 1 {
                        4u32
                    } else {
                        ins.sz as u32
                    };
                    c.imul_rr(sz, ins.dst as u8, ins.src1 as u8);
                },
                m::MI_IMUL_RM => {
                    if !is_gp(ins.dst) {
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    let sz = if ins.sz == 1 {
                        4u32
                    } else {
                        ins.sz as u32
                    };
                    c.imul_rm(sz, ins.dst as u8, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_IMUL_RRI => {
                    if !is_gp(ins.dst) || !is_gp(ins.src0) {
                        return false;
                    }
                    let imm = imm_of(mf, &ins) as i32;
                    let sz = if ins.sz <= 4 {
                        4u32
                    } else {
                        8u32
                    };
                    c.imul_ri(sz, ins.dst as u8, ins.src0 as u8, imm);
                },
                m::MI_IDIV => {
                    let sz = if ins.sz <= 4 {
                        4u32
                    } else {
                        8u32
                    };
                    if ins.sub == DIV_MULX {
                        if !is_gp(ins.dst) || ins.imm_idx >= 16 {
                            return false;
                        }
                        let hi_dst = ins.dst as u8;
                        let lo_dst = ins.imm_idx as u8;
                        if ins.src0 == m::NO_REG && ins.base != m::NO_REG {
                            let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                            if !ok {
                                return false;
                            }
                            c.mulx_rm(sz, hi_dst, lo_dst, mem);
                            if rel.has {
                                reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                            }
                        } else {
                            if !is_gp(ins.src0) {
                                return false;
                            }
                            c.mulx_rr(sz, hi_dst, lo_dst, ins.src0 as u8);
                        }
                        continue;
                    }
                    let is_mul = ins.sub == m::DIV_UMUL || ins.sub == m::DIV_SMUL;
                    if is_mul && ins.src0 == m::NO_REG && ins.base != m::NO_REG {
                        let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                        if !ok {
                            return false;
                        }
                        c.unary_m(
                            if ins.sub == m::DIV_UMUL {
                                x::MUL
                            } else {
                                x::IMUL1
                            },
                            sz,
                            mem,
                        );
                        if rel.has {
                            reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                        }
                    } else {
                        if !is_gp(ins.src0) || !is_mul && ins.src0 == x::RDX as u32 {
                            return false;
                        }
                        if ins.sub == m::DIV_UMUL {
                            c.unary(x::MUL, sz, ins.src0 as u8);
                        } else if ins.sub == m::DIV_SMUL {
                            c.unary(x::IMUL1, sz, ins.src0 as u8);
                        } else if ins.sub == m::DIV_UDIV || ins.sub == m::DIV_UREM {
                            c.alu_rr(x::XOR, 4, x::RDX, x::RDX);
                            c.unary(x::DIV, sz, ins.src0 as u8);
                        } else {
                            c.cqo(sz);
                            c.unary(x::IDIV, sz, ins.src0 as u8);
                        }
                    }
                    if is_gp(ins.dst) {
                        let res_reg = if ins.sub == m::DIV_UDIV || ins.sub == m::DIV_SDIV || ins.sub == m::DIV_UMUL || ins.sub == m::DIV_SMUL {
                            x::RAX
                        } else {
                            x::RDX
                        };
                        if ins.dst as u8 != res_reg {
                            c.mov_rr(sz, ins.dst as u8, res_reg);
                        }
                    }
                },
                m::MI_BIT => {
                    if !emit_bit_op(c, &ins, cfg) {
                        cr.err.format_into("MI_BIT bad sub={} dst={} src0={} sz={}", ins.sub, ins.dst, ins.src0, ins.sz);
                        return false;
                    }
                },
                m::MI_SHX => {
                    if !is_gp(ins.dst) || !is_gp(ins.src0) || !is_gp(ins.src1) {
                        cr.err.format_into("MI_SHX bad sub={} dst={} s0={} s1={}", ins.sub, ins.dst, ins.src0, ins.src1);
                        return false;
                    }
                    let wsz = if ins.sz <= 4 {
                        4u32
                    } else {
                        8u32
                    };
                    if ins.sub == m::SHX_ANDN {
                        c.andn(wsz, ins.dst as u8, ins.src0 as u8, ins.src1 as u8);
                    } else {
                        c.shiftx(ins.sub, wsz, ins.dst as u8, ins.src0 as u8, ins.src1 as u8);
                    }
                },
                m::MI_CMOV_RR => {
                    if !is_gp(ins.dst) || !is_gp(ins.src1) {
                        return false;
                    }
                    let sz = if ins.sz <= 4 {
                        4u32
                    } else {
                        8u32
                    };
                    c.cmov(ins.sub, sz, ins.dst as u8, ins.src1 as u8);
                },
                m::MI_CMOV_RM => {
                    if !is_gp(ins.dst) {
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    let sz = if ins.sz <= 4 {
                        4u32
                    } else {
                        8u32
                    };
                    c.cmov_rm(ins.sub, sz, ins.dst as u8, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_SETCC => {
                    if !is_gp(ins.dst) {
                        return false;
                    }
                    c.setcc(ins.sub, ins.dst as u8);
                    if ins.sz != 0 && i != setcc_prezeroed {
                        c.ext(1, 4, false, ins.dst as u8, ins.dst as u8);
                    }
                },
                m::MI_FP_LOAD => {
                    if !is_fp(ins.dst) {
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    c.vload(ins.sz, (ins.dst - m::FP_BASE) as u8, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_FP_STORE => {
                    if !is_fp(ins.src0) {
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    c.vstore(ins.sz, (ins.src0 - m::FP_BASE) as u8, mem);
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_FP_MOVI => {
                    if !is_fp(ins.dst) {
                        return false;
                    }
                    let bits = imm_of(mf, &ins) as u64;
                    let xd = (ins.dst - m::FP_BASE) as u8;
                    if ins.sz == 64 {
                        let base_i = ins.imm_idx as usize;
                        if ins.imm_idx == m::NO_REG || base_i + 8 > mf.imm_pool.len() {
                            return false;
                        }
                        let mut all_z = true;
                        let mut all_1 = true;
                        let mut ws: [u64; 8] = [0; 8];
                        for k in 0..8usize {
                            ws[k] = mf.imm_pool[base_i + k] as u64;
                            all_z = all_z && ws[k] == 0;
                            all_1 = all_1 && ws[k] == ~0u64;
                        }
                        if all_z {
                            c.vex_rr(0, 1, 0x57, false, false, xd, xd, xd);
                        } else if all_1 {
                            c.vones(64, xd);
                        } else {
                            let k = cr.const_sym("__sc_tab.", ws[0..8]);
                            c.vload(64, xd, x::rip());
                            reloc_rip(cr, c, x::R_PC32, k, 0);
                        }
                    } else if ins.sz == 32 {
                        let base_i = ins.imm_idx as usize;
                        if ins.imm_idx == m::NO_REG || base_i + 4 > mf.imm_pool.len() {
                            return false;
                        }
                        let w0 = mf.imm_pool[base_i] as u64;
                        let w1 = mf.imm_pool[base_i + 1] as u64;
                        let w2 = mf.imm_pool[base_i + 2] as u64;
                        let w3 = mf.imm_pool[base_i + 3] as u64;
                        if w0 == 0 && w1 == 0 && w2 == 0 && w3 == 0 {
                            c.vex_rr(0, 1, 0x57, false, false, xd, xd, xd);
                        } else if w0 == ~0u64 && w1 == ~0u64 && w2 == ~0u64 && w3 == ~0u64 {
                            if xd >= 16 {
                                c.vones(32, xd);
                            } else {
                                c.vex_rr(0x66, 1, 0x76, false, true, xd, xd, xd);
                            }
                        } else {
                            let k = cr.const_sym("__sc_tab.", [w0, w1, w2, w3]);
                            c.vload(32, xd, x::rip());
                            reloc_rip(cr, c, x::R_PC32, k, 0);
                        }
                    } else if ins.sz == 16 {
                        let bits2 = if ins.imm_idx != m::NO_REG && ins.imm_idx as usize + 1 < mf.imm_pool.len() {
                            mf.imm_pool[ins.imm_idx as usize + 1] as u64
                        } else {
                            0u64
                        };
                        if bits == 0 && bits2 == 0 {
                            c.sse_rr(0, 0x0F57, xd, xd);
                        } else if bits == ~0u64 && bits2 == ~0u64 {
                            if xd >= 16 {
                                c.vones(16, xd);
                            } else {
                                c.sse_rr(0x66, 0x0F76, xd, xd);
                            }
                        } else {
                            let k = cr.const_sym("__sc_tab.", [bits, bits2]);
                            c.vload(16, xd, x::rip());
                            reloc_rip(cr, c, x::R_PC32, k, 0);
                        }
                    } else if bits == 0 {
                        c.sse_rr(0, 0x0F57, xd, xd);
                    } else {
                        let k = cr.const_sym("__sc_tab.", [bits]);
                        c.vload(ins.sz, xd, x::rip());
                        reloc_rip(cr, c, x::R_PC32, k, 0);
                    }
                },
                m::MI_FP_ALU_RR => {
                    if !is_fp(ins.dst) {
                        return false;
                    }
                    let d = ins.sz == 8;
                    let pfx: u32 = if d {
                        0xF2u32
                    } else {
                        0xF3u32
                    };
                    let xd = (ins.dst - m::FP_BASE) as u8;
                    if ins.sub == m::FP_NEG || ins.sub == m::FP_ABS {
                        let w: u64 = if ins.sub == m::FP_ABS {
                            if d {
                                0x7FFFFFFFFFFFFFFFu64
                            } else {
                                0x7FFFFFFF7FFFFFFFu64
                            }
                        } else if d {
                            0x8000000000000000u64
                        } else {
                            0x8000000080000000u64
                        };
                        let opc: u32 = if ins.sub == m::FP_ABS {
                            0x0F54u32
                        } else {
                            0x0F57u32
                        };
                        let k = cr.const_sym("__sc_tab.", [w, w]);
                        if c.vex && is_fp(ins.src0) {
                            c.vex_rm(0, 1, opc & 0xFF, false, false, xd, (ins.src0 - m::FP_BASE) as u8, x::rip());
                        } else {
                            if is_fp(ins.src0) && ins.dst != ins.src0 {
                                c.vmov(xd, (ins.src0 - m::FP_BASE) as u8);
                            }
                            c.rm(0, opc, false, xd, x::rip(), false);
                        }
                        reloc_rip(cr, c, x::R_PC32, k, 0);
                    } else if ins.sub == m::FP_ROUND {
                        if xd == xsimd::SV0 {
                            return false;
                        }
                        if is_fp(ins.src0) && ins.dst != ins.src0 {
                            c.vmov(xd, (ins.src0 - m::FP_BASE) as u8);
                        }
                        let sb: u64 = if d {
                            0x8000000000000000u64
                        } else {
                            0x8000000080000000u64
                        };
                        let half: u64 = if d {
                            0x3FDFFFFFFFFFFFFFu64
                        } else {
                            0x3EFFFFFF3EFFFFFFu64
                        };
                        let rpfx: u32 = if d {
                            0x66u32
                        } else {
                            0u32
                        };
                        let tx = xsimd::SV0;
                        let ks = cr.const_sym("__sc_tab.", [sb, sb]);
                        c.vload(16, tx, x::rip());
                        reloc_rip(cr, c, x::R_PC32, ks, 0);
                        c.sse_rr(rpfx, 0x0F54, tx, xd);
                        let kh = cr.const_sym("__sc_tab.", [half, half]);
                        c.rm(rpfx, 0x0F56, false, tx, x::rip(), false);
                        reloc_rip(cr, c, x::R_PC32, kh, 0);
                        c.sse_rr(pfx, 0x0F58, tx, xd);
                        c.sse_rr(
                            0x66,
                            if d {
                                0x0F3A0Bu32
                            } else {
                                0x0F3A0Au32
                            },
                            xd,
                            tx,
                        );
                        c.byte(11);
                    } else if ins.sub == m::FP_SQRT {
                        if !is_fp(ins.src0) {
                            return false;
                        }
                        let xs = (ins.src0 - m::FP_BASE) as u8;
                        if c.vex {
                            c.vex_rr(pfx, 1, 0x51, false, false, xd, xs, xs);
                        } else {
                            c.sse_rr(pfx, 0x0F51, xd, xs);
                        }
                    } else if ins.sub == m::FP_PINSR {
                        if !is_gp(ins.src1) {
                            return false;
                        }
                        let rs = ins.src1 as u8;
                        let lane = ins.disp as u32 & 0xFF;
                        if ins.sz == 1 {
                            c.rr(0x66, 0x0F3A20, false, xd, rs, false);
                        } else if ins.sz == 2 {
                            c.rr(0x66, 0x0FC4, false, xd, rs, false);
                        } else if ins.sz == 4 {
                            c.rr(0x66, 0x0F3A22, false, xd, rs, false);
                        } else {
                            c.rr(0x66, 0x0F3A22, true, xd, rs, false);
                        }
                        c.byte(lane);
                    } else if ins.sub == m::FP_PSHUFD || ins.sub == m::FP_PSHUFLW {
                        if !is_fp(ins.src0) {
                            return false;
                        }
                        let spfx: u32 = if ins.sub == m::FP_PSHUFD {
                            0x66u32
                        } else {
                            0xF2u32
                        };
                        c.sse_rr(spfx, 0x0F70, xd, (ins.src0 - m::FP_BASE) as u8);
                        c.byte(ins.disp as u32 & 0xFF);
                    } else if ins.sub >= m::FP_PSLLW_I && ins.sub <= m::FP_PSRLQ_I || ins.sub == m::FP_PSRLDQ_I {
                        let (opc, digit): (u32, u8) = switch ins.sub {
                            m::FP_PSLLW_I => (0x0F71u32, 6u8),
                            m::FP_PSRLW_I => (0x0F71u32, 2u8),
                            m::FP_PSRAW_I => (0x0F71u32, 4u8),
                            m::FP_PSLLD_I => (0x0F72u32, 6u8),
                            m::FP_PSRLD_I => (0x0F72u32, 2u8),
                            m::FP_PSRAD_I => (0x0F72u32, 4u8),
                            m::FP_PSLLQ_I => (0x0F73u32, 6u8),
                            m::FP_PSRLDQ_I => (0x0F73u32, 3u8),
                            _ => (0x0F73u32, 2u8),
                        };
                        c.sse_rr(0x66, opc, digit, xd);
                        c.byte(ins.disp as u32 & 0xFF);
                    } else if ins.sub == m::FP_ANDPS || ins.sub == m::FP_ANDNPS || ins.sub == m::FP_ORPS {
                        if !is_fp(ins.src1) {
                            return false;
                        }
                        let fp_pfx: u32 = if d {
                            0x66u32
                        } else {
                            0u32
                        };
                        let opc: u32 = switch ins.sub {
                            m::FP_ANDPS => 0x0F54u32,
                            m::FP_ANDNPS => 0x0F55u32,
                            _ => 0x0F56u32,
                        };
                        if c.vex && is_fp(ins.src0) {
                            c.vex_rr(
                                fp_pfx,
                                1,
                                opc & 0xFF,
                                false,
                                false,
                                xd,
                                (ins.src0 - m::FP_BASE) as u8,
                                (ins.src1 - m::FP_BASE) as u8,
                            );
                        } else {
                            c.sse_rr(fp_pfx, opc, xd, (ins.src1 - m::FP_BASE) as u8);
                        }
                    } else if ins.sub >= m::FP_PCMPEQB && ins.sub <= m::FP_PACKSSWB || ins.sub == m::FP_PUNPCKLQDQ {
                        if !is_fp(ins.src1) {
                            return false;
                        }
                        let opc: u32 = switch ins.sub {
                            m::FP_PCMPEQB => 0x0F74u32,
                            m::FP_PMINUB => 0x0FDAu32,
                            m::FP_PAND => 0x0FDBu32,
                            m::FP_POR => 0x0FEBu32,
                            m::FP_PXOR => 0x0FEFu32,
                            m::FP_PANDN => 0x0FDFu32,
                            m::FP_PADDB => 0x0FFCu32,
                            m::FP_PADDW => 0x0FFDu32,
                            m::FP_PADDD => 0x0FFEu32,
                            m::FP_PADDQ => 0x0FD4u32,
                            m::FP_PSUBB => 0x0FF8u32,
                            m::FP_PSUBW => 0x0FF9u32,
                            m::FP_PSUBD => 0x0FFAu32,
                            m::FP_PSUBQ => 0x0FFBu32,
                            m::FP_PCMPEQW => 0x0F75u32,
                            m::FP_PCMPEQD => 0x0F76u32,
                            m::FP_PCMPGTB => 0x0F64u32,
                            m::FP_PCMPGTW => 0x0F65u32,
                            m::FP_PCMPGTD => 0x0F66u32,
                            m::FP_PMAXUB => 0x0FDEu32,
                            m::FP_PMINSW => 0x0FEAu32,
                            m::FP_PMAXSW => 0x0FEEu32,
                            m::FP_PUNPCKLQDQ => 0x0F6Cu32,
                            _ => 0x0F63u32,
                        };
                        c.sse_rr(0x66, opc, xd, (ins.src1 - m::FP_BASE) as u8);
                    } else {
                        if !is_fp(ins.src1) {
                            return false;
                        }
                        let opc: u32 = switch ins.sub {
                            m::FP_ADD => 0x0F58u32,
                            m::FP_SUB => 0x0F5Cu32,
                            m::FP_MUL => 0x0F59u32,
                            m::FP_DIV => 0x0F5Eu32,
                            _ => {
                                return false;
                            },
                        };
                        if c.vex && is_fp(ins.src0) {
                            c.vex_rr(
                                pfx,
                                1,
                                opc & 0xFF,
                                false,
                                false,
                                xd,
                                (ins.src0 - m::FP_BASE) as u8,
                                (ins.src1 - m::FP_BASE) as u8,
                            );
                        } else {
                            c.sse_rr(pfx, opc, xd, (ins.src1 - m::FP_BASE) as u8);
                        }
                    }
                },
                m::MI_FP_ALU_RM => {
                    if !is_fp(ins.dst) {
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    let d = ins.sz == 8;
                    let pfx: u32 = if d {
                        0xF2u32
                    } else {
                        0xF3u32
                    };
                    let xd = (ins.dst - m::FP_BASE) as u8;
                    if ins.sub == m::FP_SQRT {
                        let sw = c.written;
                        c.rm(pfx, 0x0F51, false, xd, mem, false);
                        c.written = sw | 1u64 << 16 + xd as u64;
                    } else if ins.sub == m::FP_PCMPEQB || ins.sub == m::FP_PMINUB {
                        let sw = c.written;
                        let opc: u32 = if ins.sub == m::FP_PCMPEQB {
                            0x0F74u32
                        } else {
                            0x0FDAu32
                        };
                        c.rm(0x66, opc, false, xd, mem, false);
                        c.written = sw | 1u64 << 16 + xd as u64;
                    } else {
                        let opc: u32 = switch ins.sub {
                            m::FP_ADD => 0x0F58u32,
                            m::FP_SUB => 0x0F5Cu32,
                            m::FP_MUL => 0x0F59u32,
                            m::FP_DIV => 0x0F5Eu32,
                            _ => {
                                return false;
                            },
                        };
                        if c.vex && is_fp(ins.src0) {
                            c.vex_rm(pfx, 1, opc & 0xFF, false, false, xd, (ins.src0 - m::FP_BASE) as u8, mem);
                        } else {
                            c.rm(pfx, opc, false, xd, mem, false);
                        }
                    }
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_FP_CMP_RR => {
                    if !is_fp(ins.src0) || !is_fp(ins.src1) {
                        return false;
                    }
                    let pfx: u32 = if ins.sz == 8 {
                        0x66u32
                    } else {
                        0u32
                    };
                    c.sse_rr(pfx, 0x0F2E, (ins.src0 - m::FP_BASE) as u8, (ins.src1 - m::FP_BASE) as u8);
                },
                m::MI_FP_CMP_RM => {
                    if !is_fp(ins.src0) {
                        return false;
                    }
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    let pfx: u32 = if ins.sz == 8 {
                        0x66u32
                    } else {
                        0u32
                    };
                    let sw = c.written;
                    c.rm(pfx, 0x0F2E, false, (ins.src0 - m::FP_BASE) as u8, mem, false);
                    c.written = sw;
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_FP_CVT => {
                    if !emit_fp_cvt(cr, c, &ins) {
                        return false;
                    }
                },
                m::MI_CALL => {
                    if ins.imm_idx as usize >= mf.calls.len() {
                        return false;
                    }
                    let mc = mf.calls[ins.imm_idx as usize];
                    let is_ind_mem = mc.is_indirect && ins.src0 == m::NO_REG && ins.base != m::NO_REG;
                    let mut tgt_reg: u8 = x::R11;
                    if mc.is_indirect && !is_ind_mem {
                        if !is_gp(ins.src0) {
                            return false;
                        }
                        tgt_reg = ins.src0 as u8;
                        if mc.has_al && tgt_reg == x::RAX {
                            c.mov_rr(8, x::R11, x::RAX);
                            tgt_reg = x::R11;
                        }
                    }
                    if mc.has_al {
                        if mc.al_count == 0 {
                            c.alu_rr(x::XOR, 4, x::RAX, x::RAX);
                        } else {
                            c.mov_ri(x::RAX, mc.al_count);
                        }
                    }
                    if mf.uses_ymm && (ins.fl & m::MIF_YMM_CALL) == 0 {
                        c.vzeroupper();
                    }
                    if mc.ext_kind == 18 {
                        let os = cr.osym_of(mc.sym);
                        cr.obj().syms.index_mut(os as usize).flags |= ob::SF_TLS;
                        c.byte(0x66);
                        c.lea(x::RDI, x::rip());
                        reloc_rip(cr, c, x::R_TLSGD, os, 0);
                        c.byte(0x66);
                        c.byte(0x66);
                        c.byte(0x48);
                        let at = c.call32();
                        c.set_last_call(mc.arg_mask, mc.clob_mask);
                        let g = cr.obj().sym("__tls_get_addr");
                        cr.rels.push(place::CRel { at: at, kind: x::R_PLT32, sym: g, addend: -4 });
                        out.called = true;
                        continue;
                    }
                    if is_ind_mem {
                        out.has_ind_call = true;
                        let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                        if !ok {
                            return false;
                        }
                        c.rm(0, 0xFF, false, 2, mem, false);
                        if rel.has {
                            reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                        }
                        c.set_last_call(mc.arg_mask, mc.clob_mask);
                    } else if mc.is_indirect {
                        out.has_ind_call = true;
                        c.call_r(tgt_reg);
                        c.set_last_call(mc.arg_mask, mc.clob_mask);
                    } else {
                        let (ok, os) = resolve_call_sym(cr, cfg, &mc, mem_stubs);
                        if !ok {
                            return false;
                        }
                        let no_plt = mc.ext_kind == 0 && !cfg.win && cr.bp != null && cr.pkg != null && cr.p().no_plt && cr.p().syms[cr.b().syms[mc.sym as usize] as usize].ext;
                        if no_plt {
                            out.has_ind_call = true;
                            c.rm(0, 0xFF, false, 2, x::rip(), false);
                            reloc_rip(cr, c, x::R_GOTPCRELX, os, 0);
                        } else {
                            let at = c.call32();
                            c.set_last_call(mc.arg_mask, mc.clob_mask);
                            let rkind = if mc.ext_kind == 4 || mc.ext_kind == 17 || mc.ext_kind == 28 {
                                x::R_PC32
                            } else {
                                x::R_PLT32
                            };
                            cr.rels.push(place::CRel { at: at, kind: rkind, sym: os, addend: -4 });
                            if mc.is_noret {
                                noret_rels.push(cr.rels.len() as u32 - 1);
                            }
                        }
                        let ef: u64 = if mf.blocks.len() > 0 && mf.blocks[0].freq > 0 {
                            mf.blocks[0].freq
                        } else {
                            1024u64
                        };
                        let cw: u64 = (blk.freq as u64 * ob::CALL_UNIT as u64 + ef / 2) / ef;
                        if cw != 0 {
                            calls.push(ob::OCall { from: 0, to: os, w: cw.min(0xFFFFFFFFu64) as u32 });
                        }
                    }
                    out.called = true;
                    if mc.is_noret {
                        out.stop = c.len();
                    }
                },
                m::MI_JMP => {
                    let tgt = ins.disp as u32;
                    if tgt as usize >= nblk {
                        return false;
                    }
                    if !(is_last && tgt == b as u32 + 1) {
                        let at = c.jmp32();
                        cr.fix.push(at as u64 << 32 | tgt as u64);
                    }
                },
                m::MI_JCC => {
                    let tgt = ins.disp as u32;
                    if tgt as usize >= nblk {
                        return false;
                    }
                    if !(is_last && tgt == b as u32 + 1) {
                        let at = c.jcc32(ins.sub);
                        cr.fix.push(at as u64 << 32 | tgt as u64);
                    }
                },
                m::MI_JTBL => {
                    if !is_gp(ins.src0) || ins.imm_idx as usize >= mf.jtbls.len() {
                        return false;
                    }
                    let jtbl = mf.jtbls[ins.imm_idx as usize];
                    let span = jtbl.tgt_len;
                    if span == 0 || (jtbl.tgt_lo + span) as usize > mf.jt_targets.len() {
                        return false;
                    }
                    let src = ins.src0 as u8;
                    let sz = if ins.sz <= 4 {
                        4u32
                    } else {
                        8u32
                    };
                    if jtbl.def_blk != m::NONE_BLK {
                        if jtbl.def_blk as usize >= nblk {
                            return false;
                        }
                        c.alu_ri(x::CMP, sz, src, span as i32);
                        let at = c.jcc32(x::CC_AE);
                        cr.fix.push(at as u64 << 32 | jtbl.def_blk as u64);
                    }
                    let z32_safe = (prev_z32_e & 1u32 << src) != 0 || sz == 8 && jtbl.def_blk != m::NONE_BLK;
                    let direct_idx = z32_safe && src != x::R11 && src != x::RSP;
                    let idx_reg = if direct_idx {
                        src
                    } else {
                        x::R10
                    };
                    if !direct_idx {
                        c.mov_rr(4, x::R10, src);
                    }
                    if span >= 16 && span <= 256 {
                        let mut zs = Vector::<u8>::new();
                        zs.resize_default(span as usize);
                        let tk = cr.rodata_sym("__sc_tab.", &zs, 0);
                        let ro_off = cr.obj().syms[tk as usize].off as u32;
                        c.lea(x::R11, x::rip());
                        let rel_idx = cr.rels.len() as u32;
                        reloc_rip(cr, c, x::R_PC32, tk, 0);
                        let from = c.len();
                        c.byte(0x45u32 | (idx_reg as u32 >> 3 & 1) << 1);
                        c.byte(0x0F);
                        c.byte(0xB6);
                        c.byte(0x14);
                        c.byte((idx_reg as u32 & 7) << 3 | 3);
                        c.lea(x::R11, x::rip());
                        let lea_disp_at = c.len() - 4;
                        c.alu_rr(x::ADD, 8, x::R10, x::R11);
                        c.byte(0x41);
                        c.byte(0xFF);
                        c.byte(0xE2);
                        let jt_start = jt.len() as u32;
                        cjt.push((jt_start, span, ro_off, from, lea_disp_at, rel_idx));
                        for q in 0..span {
                            let tgt = mf.jt_targets[(jtbl.tgt_lo + q) as usize];
                            if tgt as usize >= nblk {
                                return false;
                            }
                            jt.push((NONE, 0, from, tgt));
                        }
                    } else {
                        let mut zs = Vector::<u8>::new();
                        zs.resize_default(4 * span as usize);
                        let tk = cr.rodata_sym("__sc_tab.", &zs, 2);
                        let tat = cr.obj().syms[tk as usize].off as u32;
                        c.lea(x::R11, x::rip());
                        reloc_rip(cr, c, x::R_PC32, tk, 0);
                        let from = c.len();
                        c.rm(0, 0x63, true, x::R10, x::ix(x::R11, idx_reg, 2, 0), false);
                        c.alu_rr(x::ADD, 8, x::R10, x::R11);
                        c.byte(0x41);
                        c.byte(0xFF);
                        c.byte(0xE2);
                        for q in 0..span {
                            let tgt = mf.jt_targets[(jtbl.tgt_lo + q) as usize];
                            if tgt as usize >= nblk {
                                return false;
                            }
                            jt.push((tat + 4 * q, tat, from, tgt));
                        }
                    }
                },
                m::MI_RET => {
                    if !(is_last && b + 1 == nblk) {
                        let at = c.jmp32();
                        cr.epi.push(at);
                    }
                },
                m::MI_TAILCALL => {
                    if ins.imm_idx as usize >= mf.calls.len() {
                        return false;
                    }
                    let mc = mf.calls[ins.imm_idx as usize];
                    let is_ind_mem = mc.is_indirect && ins.src0 == m::NO_REG && ins.base != m::NO_REG;
                    let mut tgt_reg: u8 = x::R11;
                    if mc.is_indirect && !is_ind_mem {
                        if !is_gp(ins.src0) {
                            return false;
                        }
                        tgt_reg = ins.src0 as u8;
                        if mc.has_al && tgt_reg == x::RAX {
                            c.mov_rr(8, x::R11, x::RAX);
                            tgt_reg = x::R11;
                        }
                    }
                    if mc.has_al {
                        if mc.al_count == 0 {
                            c.alu_rr(x::XOR, 4, x::RAX, x::RAX);
                        } else {
                            c.mov_ri(x::RAX, mc.al_count);
                        }
                    }
                    let os: u32 = if is_ind_mem {
                        if i >= 0x00FFFFFFusize {
                            return false;
                        }
                        TAIL_MEM | i as u32
                    } else if mc.is_indirect {
                        TAIL_REG | tgt_reg as u32
                    } else {
                        let (ok, sym) = resolve_call_sym(cr, cfg, &mc, mem_stubs);
                        if !ok {
                            return false;
                        }
                        sym
                    };
                    let at = c.jmp32();
                    let ty_flag = if (ins.fl & m::MIF_YMM_CALL) != 0 {
                        1u64 << 63
                    } else {
                        0u64
                    };
                    cr.tails.push(ty_flag | at as u64 << 32 | os as u64);
                },
                m::MI_TRAP => {
                    c.ud2();
                    out.stop = c.len();
                },
                m::MI_FENCE => {
                    c.fence_seqcst(!cfg.win);
                },
                m::MI_FMA => {
                    if !is_fp(ins.dst) || !is_fp(ins.src1) || !is_fp(ins.base) {
                        return false;
                    }
                    let xd = (ins.dst - m::FP_BASE) as u8;
                    let xs1 = (ins.src1 - m::FP_BASE) as u8;
                    let xb = (ins.base - m::FP_BASE) as u8;
                    if ins.sub == 1 {
                        c.vfma213(ins.sz == 8, xd, xs1, xb);
                    } else {
                        c.vfma231(ins.sz == 8, xd, xs1, xb);
                    }
                },
                m::MI_SIMD => {
                    if ins.imm_idx as usize >= mf.simds.len() {
                        return false;
                    }
                    let ms = &mf.simds[ins.imm_idx as usize];
                    if ms.clob != 0 && is_phys(ins.dst) && (ms.clob & rbit(ins.dst)) != 0 {
                        cr.err.format_into(
                            "x64mir MI_SIMD dst aliases clobber (kind={} aux=0x{:x} fl=0x{:x} dst={} clob=0x{:x})",
                            ms.kind,
                            ms.aux,
                            ins.fl,
                            ins.dst,
                            ms.clob,
                        );
                        return false;
                    }
                    let mut bad_in: u64 = ms.clob;
                    if (ins.fl & m::MIF_EARLY_CLOB) != 0 && is_phys(ins.dst) {
                        bad_in |= rbit(ins.dst);
                    }
                    if bad_in != 0 {
                        let mut in_m: u64 = 0;
                        if is_phys(ins.src0) {
                            in_m |= rbit(ins.src0);
                        }
                        if is_phys(ins.src1) {
                            in_m |= rbit(ins.src1);
                        }
                        if is_phys(ins.base) {
                            in_m |= rbit(ins.base);
                        }
                        if is_phys(ins.idx) {
                            in_m |= rbit(ins.idx);
                        }
                        if (in_m & bad_in) != 0 {
                            cr.err.format_into(
                                "x64mir MI_SIMD input aliases clobber/early-clob dst (kind={} aux=0x{:x} fl=0x{:x} dst={} s0={} s1={} b={} ix={} clob=0x{:x})",
                                ms.kind,
                                ms.aux,
                                ins.fl,
                                ins.dst,
                                ins.src0,
                                ins.src1,
                                ins.base,
                                ins.idx,
                                ms.clob,
                            );
                            return false;
                        }
                    }
                    if !xsimd::emit_simd(mf, &ins, cr, c, cfg) {
                        return false;
                    }
                },
                m::MI_ASM => {
                    if ins.imm_idx as usize >= mf.asms.len() {
                        return false;
                    }
                    let ma = &mf.asms[ins.imm_idx as usize];
                    let mut renamed = String::new();
                    let tx_ref: str = if ins.sub == 1 && is_fp(ins.dst) && is_fp(ins.src1) {
                        c.mark_written(1u64 << ins.dst as u64);
                        let from: [u32; 2] = [0u32, 1u32];
                        let to: [u32; 2] = [ins.dst - m::FP_BASE, ins.src1 - m::FP_BASE];
                        intrin::vrename(false, &ma.text, from[0..2], to[0..2], (99, 99), &mut renamed);
                        renamed.as_str()
                    } else {
                        ma.text.as_str()
                    };
                    let mut rels = Vector::<asmr::InlRel>::new();
                    let mut err = String::new();
                    if !asmr::Asm::inline_x64(tx_ref, ins.sub != 0 && cfg.avx, &mut c.b, &mut rels, &mut err) {
                        cr.err.format_into("inline assembly: {}", err.as_str());
                        return false;
                    }
                    for rk in 0..rels.len() {
                        let s = cr.obj().sym(&rels[rk].name);
                        cr.rels.push(
                            place::CRel { at: rels[rk].at, kind: rels[rk].kind, sym: s, addend: rels[rk].addend },
                        );
                    }
                    let wm = ma.out_mask | ma.clob_mask;
                    c.mark_written(wm);
                    asm_written |= wm;
                    out.used_csr |= wm;
                    if cr.shrink && cr.fat == NONE {
                        out.warm_csr |= wm;
                    }
                },
                m::MI_CANARY_ST => {
                    if !cfg.win {
                        c.mark_written(1u64 << x::R11 as u64);
                        c.byte(0x64);
                        c.byte(0x48 | (x::R11 as u32 >> 3 & 1) << 2);
                        c.byte(0x8B);
                        c.byte((x::R11 as u32 & 7) << 3 | 4);
                        c.byte(0x25);
                        c.d32(0x28);
                    } else {
                        let os = cr.obj().sym("__stack_chk_guard");
                        let rp = refptr(cr, os);
                        c.rm(0, 0x8B, true, x::R11, x::rip(), false);
                        reloc_rip(cr, c, x::R_PC32, rp, 0);
                        c.load(8, false, x::R11, x::at(x::R11, 0));
                    }
                    c.store(8, x::R11, x::at(x::RSP, ins.disp));
                },
                m::MI_SYS => {
                    let s = ins.sub as u16;
                    if s == SYS_SPIN {
                        c.byte(0xF3);
                        c.byte(0x90);
                    } else if s == SYS_SFENCE {
                        c.byte(0x0F);
                        c.byte(0xAE);
                        c.byte(0xF8);
                    } else if sys_is_prefetch(s) {
                        if !is_gp(ins.src0) {
                            return false;
                        }
                        let ra = ins.src0 as u8;
                        if s == SYS_PREFETCH_W0 && cfg.cpu.vector >= 64 {
                            c.rm(0, 0x0F0D, false, 1, x::at(ra, 0), false);
                        } else {
                            let reg_op = if s == SYS_PREFETCH_RNTA || s == SYS_PREFETCH_WNTA {
                                0u8
                            } else if s == SYS_PREFETCH_R0 || s == SYS_PREFETCH_W0 {
                                1u8
                            } else if s == SYS_PREFETCH_R1 || s == SYS_PREFETCH_W1 {
                                2u8
                            } else {
                                3u8
                            };
                            c.rm(0, 0x0F18, false, reg_op, x::at(ra, 0), false);
                        }
                    } else if s == SYS_CYCLES || s == SYS_XGETBV {
                        c.byte(0x0F);
                        if s == SYS_CYCLES {
                            c.byte(0x31);
                        } else {
                            c.byte(0x01);
                            c.byte(0xD0);
                        }
                        c.mark_written(1u64 << x::RAX as u64 | 1u64 << x::RDX as u64);
                        c.shift_ri(x::SHL, 8, x::RDX, 32);
                        c.alu_rr(x::OR, 8, x::RDX, x::RAX);
                    } else if s == SYS_FPSAVE {
                        if !is_gp(ins.src0) {
                            return false;
                        }
                        let ra = ins.src0 as u8;
                        c.rm(0, 0x0FAE, false, 3, x::at(ra, 0), false);
                        c.rm(0, 0xD9, false, 7, x::at(ra, 4), false);
                    } else if s == SYS_GSLOAD {
                        if !is_gp(ins.dst) || !is_gp(ins.src0) {
                            return false;
                        }
                        c.rm(0x65, 0x8B, true, ins.dst as u8, x::at(ins.src0 as u8, 0), false);
                    } else if s == SYS_GSSTORE {
                        if !is_gp(ins.src0) || !is_gp(ins.src1) {
                            return false;
                        }
                        c.rm(0x65, 0x89, true, ins.src1 as u8, x::at(ins.src0 as u8, 0), false);
                    } else if s == SYS_CPUID {
                        if !is_gp(ins.src0) {
                            return false;
                        }
                        let mut ra = ins.src0 as u8;
                        if ra == x::RBX || ra == x::RAX || ra == x::RCX || ra == x::RDX || ra == x::R11 {
                            c.mov_rr(8, x::R10, ra);
                            ra = x::R10;
                        }
                        c.mov_rr(8, x::R11, x::RBX);
                        c.byte(0x0F);
                        c.byte(0xA2);
                        c.mark_written(
                            1u64 << x::RAX as u64 | 1u64 << x::RBX as u64 | 1u64 << x::RCX as u64 | 1u64 << x::RDX as u64,
                        );
                        c.rm(0, 0x89, false, x::RAX, x::at(ra, 0), false);
                        c.rm(0, 0x89, false, x::RBX, x::at(ra, 4), false);
                        c.rm(0, 0x89, false, x::RCX, x::at(ra, 8), false);
                        c.rm(0, 0x89, false, x::RDX, x::at(ra, 12), false);
                        c.mov_rr(8, x::RBX, x::R11);
                    } else {
                        return false;
                    }
                },
                m::MI_ATOMIC => {
                    let (ok, mem, rel) = resolve_mem(mf, &ins, cr, cfg);
                    if !ok {
                        return false;
                    }
                    let sz = ins.sz as u32;
                    if ins.sub == m::AT_XCHG {
                        if !is_gp(ins.dst) {
                            return false;
                        }
                        c.xchg_m(sz, ins.dst as u8, mem);
                    } else if ins.sub == m::AT_XADD {
                        if !is_gp(ins.dst) {
                            return false;
                        }
                        c.lock_xadd(sz, ins.dst as u8, mem);
                    } else if ins.sub == m::AT_CAS {
                        if !is_gp(ins.src0) {
                            return false;
                        }
                        c.lock_cmpxchg(sz, ins.src0 as u8, mem);
                    } else {
                        if !is_gp(ins.src0) {
                            return false;
                        }
                        let aop = switch ins.sub {
                            m::AT_LOCK_ADD => x::ADD,
                            m::AT_LOCK_SUB => x::SUB,
                            m::AT_LOCK_AND => x::AND,
                            m::AT_LOCK_OR => x::OR,
                            _ => x::XOR,
                        };
                        c.byte(0xF0);
                        c.alu_mr(aop, sz, mem, ins.src0 as u8);
                    }
                    if rel.has {
                        reloc_rip(cr, c, rel.kind, rel.sym, rel.addend);
                    }
                },
                m::MI_SPILL_ST => {
                    if ins.disp < 0 || ins.disp as usize >= mf.slot_off.len() {
                        return false;
                    }
                    let off = mf.spill_base as i32 + mf.slot_off[ins.disp as usize] as i32;
                    let mem = x::at(x::RSP, off);
                    let sz = if ins.sz == 0 {
                        8u32
                    } else {
                        ins.sz as u32
                    };
                    if (ins.fl & m::MIF_FP) != 0 {
                        if !is_fp(ins.src0) {
                            return false;
                        }
                        c.vstore(sz, (ins.src0 - m::FP_BASE) as u8, mem);
                    } else {
                        if !is_gp(ins.src0) {
                            return false;
                        }
                        c.store(sz, ins.src0 as u8, mem);
                    }
                },
                m::MI_SPILL_LD => {
                    if ins.disp < 0 || ins.disp as usize >= mf.slot_off.len() {
                        return false;
                    }
                    let off = mf.spill_base as i32 + mf.slot_off[ins.disp as usize] as i32;
                    let mem = x::at(x::RSP, off);
                    let sz = if ins.sz == 0 {
                        8u32
                    } else {
                        ins.sz as u32
                    };
                    if (ins.fl & m::MIF_FP) != 0 {
                        if !is_fp(ins.dst) {
                            return false;
                        }
                        c.vload(sz, (ins.dst - m::FP_BASE) as u8, mem);
                    } else {
                        if !is_gp(ins.dst) {
                            return false;
                        }
                        c.load(sz, false, ins.dst as u8, mem);
                    }
                },
                _ => {
                    cr.err.format_into("unknown MI op={}", ins.op);
                    return false;
                },
            }
        }
    }

    if cr.shrink && cr.fat == NONE {
        out.warm_csr = if shrink_cfg_bad {
            X64_PHYS_MASK
        } else {
            c.written | warm_written
        };
    }
    out.used_csr = (c.written | mir_written) & (mf.used_csr | asm_written | if cfg.win {
        0xFFC00000u64
    } else {
        0u64
    });
    return true;
}
