// ARM64 VMIR isel state, emission primitives, driver, pre-RA passes, and RaFunc extraction.
import lir::ir as *;
import lir::ir as ir;
import codegen::abi as ab;
import codegen::greedy_ra as gra;
import codegen::live as lv;
import codegen::place;
import codegen::place as *;
import target::a64 as a;
import target::a64vmir as m;
import target::a64vmir_emit as aemit;
import lir::verify as lver;
import target::a64vmir_isel::scalar as *;
import target::a64vmir_isel::ctrl_call as *;
import target::a64vmir_isel::asm_lower as *;
import target::a64vmir_isel::simd as *;

// Rewrite `bsl <mask>, <yes>, <no>` into `bif <yes>, <no>, <mask>` (`k == 1`) or `bit <no>, <yes>, <mask>` (`k == 2`).
pub(module) fn a64_select_form(tx: str, k: u32) String {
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

// Parse a comma-separated vector-register operand (`v<n>.<arr>`) -> `(reg_num, suffix_start)`.
pub(module) const fn parse_vreg_op(op: str) (u32, usize) {
    if op.len() < 4 || op.byte_at(0) != b'v' {
        return (NONE, 0);
    }
    let dot = op.find(".");
    if dot < 2 {
        return (NONE, 0);
    }
    let r = switch op.slice(1, dot as usize).parse_u32() {
        Some(x) => x,
        None => 99u32,
    };
    if r > 31 {
        return (NONE, 0);
    }
    return (r, dot as usize);
}

// Whether an instruction of a loop reads narrow parameter `v` zero-extended.
const fn loop_zext(cr: &place::Core, v: Value) bool {
    let b = cr.b();
    for k in 0..b.blocks.len() {
        if cr.lv.inner[k] == NONE {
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

pub(module) const fn bit(r: u32) u64 {
    return 1u64 << r as u64;
}

pub(module) const fn in_vreg(ty: u8) bool {
    if !is_vec(ty) {
        return false;
    }
    let nb = type_bytes(ty, 8);
    return nb == 8 || nb == 16;
}

pub(module) const fn is_fp_ty(ty: u8) bool {
    return is_float(ty) || in_vreg(ty);
}

pub(module) const fn is_mem_ty(ty: u8) bool {
    return is_vec(ty) && !in_vreg(ty);
}

pub(module) const fn mask_of(bits: u32) u64 {
    return if bits >= 64 {
        ~0u64
    } else {
        (1u64 << bits as u64) - 1
    };
}

pub(module) const fn sign_ext_imm(v: u64, bits: u32) i64 {
    if bits >= 64 {
        return v as i64;
    }
    let s = (64 - bits) as u64;
    return (v << s) as i64 >> s as i64;
}

pub(module) const fn imm_fits_1inst(v0: u64, sf: bool) bool {
    let v = if sf {
        v0
    } else {
        v0 & 0xFFFFFFFFu64
    };
    let nh: u32 = if sf {
        4
    } else {
        2
    };
    let mut nz: u32 = 0;
    let mut nf: u32 = 0;
    for i in 0..nh {
        let h = v >> (i * 16) as u64 & 0xFFFFu64;
        if h != 0 {
            nz += 1;
        }
        if h != 0xFFFFu64 {
            nf += 1;
        }
    }
    return nz <= 1 || nf <= 1 || a::logical_imm(v, sf) != 0xFFFFFFFFu32;
}

pub(module) const fn is_noret_name(nm: str) bool {
    return nm == "abort" || nm == "__stack_chk_fail" || nm == "__sc_panic" || nm == "__sc_panic_str" || nm == "__sc_panic_str2" || nm == "__sc_assert_fail";
}

pub(module) const fn a64_clobber_reg(s: str) u32 {
    if s.len() < 2 {
        return NONE;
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
        return NONE;
    }
    let c = s.byte_at(0);
    if c == b'x' || c == b'w' {
        return n;
    }
    if c == b'v' || c == b'd' || c == b's' || c == b'q' || c == b'b' || c == b'h' || c == b'z' {
        return m::FP_BASE + n;
    }
    return NONE;
}

pub(module) const fn a64_cond(c: u16) u32 {
    return switch c {
        ir::C_EQ => a::EQ,
        ir::C_NE => a::NE,
        ir::C_SLT => a::LT,
        ir::C_SLE => a::LE,
        ir::C_SGT => a::GT,
        ir::C_SGE => a::GE,
        ir::C_ULT => a::LO,
        ir::C_ULE => a::LS,
        ir::C_UGT => a::HI,
        ir::C_UGE => a::HS,
        _ => a::AL,
    };
}

pub(module) const fn a64_fcond(c: u16) u32 {
    return switch c {
        ir::C_OEQ => a::EQ,
        ir::C_ONE => a::NE,
        ir::C_OLT => a::MI,
        ir::C_OLE => a::LS,
        ir::C_OGT => a::GT,
        ir::C_OGE => a::GE,
        ir::C_UNO => a::VS,
        ir::C_UEQ => a::EQ,
        ir::C_UNE => a::NE,
        ir::C_ULT => a::LT,
        ir::C_ULE => a::LE,
        ir::C_UGT => a::HI,
        ir::C_UGE => a::PL,
        _ => a::AL,
    };
}

pub(module) const fn swap_icmp(c: u16) u16 {
    return switch c {
        ir::C_SLT => C_SGT,
        ir::C_SLE => C_SGE,
        ir::C_SGT => C_SLT,
        ir::C_SGE => C_SLE,
        ir::C_ULT => C_UGT,
        ir::C_ULE => C_UGE,
        ir::C_UGT => C_ULT,
        ir::C_UGE => C_ULE,
        _ => c,
    };
}

// Immediate add/sub fit check for 12-bit unshifted or 12-bit << 12.
pub(module) const fn addsub_imm_enc(v: u64) (bool, u32, bool) {
    if v < 4096 {
        return (true, v as u32, false);
    }
    if (v & 0xFFF) == 0 && v >> 12 < 4096 {
        return (true, (v >> 12) as u32, true);
    }
    return (false, 0u32, false);
}

pub(module) const fn imm_insts_count(v0: u64, sf: bool) u32 {
    let v = if sf {
        v0
    } else {
        v0 & 0xFFFFFFFF
    };
    let nh: u32 = if sf {
        4
    } else {
        2
    };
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
    let best = if zeros > ones {
        zeros
    } else {
        ones
    };
    if best >= nh - 1 {
        return 1;
    }
    if a::logical_imm(v, sf) != NONE {
        return 1;
    }
    if sf && nh - best >= 3 {
        for k in 0..4u32 {
            for j in 0..4u32 {
                if j != k {
                    let c = v & ~(0xFFFFu64 << (16 * k) as u64) | (v >> (16 * j) as u64 & 0xFFFF) << (16 * k) as u64;
                    if a::logical_imm(c, true) != NONE {
                        return 2;
                    }
                }
            }
        }
    }
    return nh - best;
}

// Deferred edge-copy / switch split block appended after lowering the main LIR blocks.
pub(module) struct EdgeBlock {
    pub(module) succ0: u32,
    pub(module) succ1: u32,
    pub(module) freq: u32,
    pub(module) loop_depth: u16,
    pub(module) flags: u16,
    pub(module) insts: Vector<m::MInst>,
}

// Addressing mode extracted from a LIR pointer operand.
pub(module) struct Addr {
    pub(module) kind: u8, // 0=base+disp, 1=base+idx(ext/scale), 2=sym_direct
    pub(module) base: u32, // GP vreg, or MEM_SP_SLOT / MEM_ARG / MEM_OUT
    pub(module) idx: u32, // GP vreg (for kind==1)
    pub(module) disp: i32, // byte offset (kind==0) or mf.syms idx (kind==2)
    pub(module) sub: u8, // AI_LOAD_IX sub (0=lsl0,1=lslS,2=uxtw0,3=uxtwS,4=sxtw0,5=sxtwS)
}

// Per-function instruction selection state mapping LIR values to virtual registers and stack slots.
pub(module) struct Isel {
    pub(module) vmap: Vector<u32>,
    pub(module) vmap_hi: Vector<u32>,
    pub(module) flag_map: Vector<u32>,
    pub(module) vslot: Vector<i32>,
    pub(module) clean: Vector<bool>,
    pub(module) folded: Vector<bool>,
    pub(module) zext_vreg: Vector<u32>,
    pub(module) zext_blk: Vector<u32>,
    pub(module) sym_vreg: Vector<u32>,
    pub(module) sym_blk: Vector<u32>,
    pub(module) agg_part_base: Vector<u32>,
    pub(module) agg_part_cnt: Vector<u8>,
    pub(module) agg_part_off: Vector<u16>,
    pub(module) agg_part_sz: Vector<u8>,
    pub(module) agg_part_fp: Vector<bool>,
    pub(module) agg_part_vreg: Vector<u32>,
    pub(module) ref_vreg: Vector<u32>,
    pub(module) salias_ptr: Vector<u32>,
    pub(module) salias_x: Vector<u32>,
    pub(module) shared_mem: Vector<bool>,
    pub(module) ret_load: u32,
    pub(module) into_store: u32,
    pub(module) blk_to_mir: Vector<u32>,
    pub(module) edge_blks: Vector<EdgeBlock>,
    pub(module) sret_vreg: u32,
    pub(module) dit_vreg: u32,
    pub(module) tail_ret: u32,
    pub(module) cur_line: u32,
    pub(module) cur_mblk: u32,
    pub(module) in_warm: bool,
    pub(module) entry_called: bool,
    pub(module) entry_has_preds: bool,
    pub(module) has_ret_stores: bool,
    pub(module) ret_part_vreg: [u32; 4],
    pub(module) pv: Value,
    pub(module) psz: u32,
    pub(module) pc: u16,
    pub(module) pa: Value,
    pub(module) pb: Value,
    pub(module) live_cmp: u32,
    pub(module) live_cmp_cc: u32,
    pub(module) live_cmp_at: u32,
    pub(module) live_cmp_mblk: u32,
    pub(module) rem_q_op: Vector<u8>,
    pub(module) rem_q_ty: Vector<u8>,
    pub(module) rem_q_a: Vector<Value>,
    pub(module) rem_q_b: Vector<Value>,
    pub(module) rem_q_blk: Vector<u32>,
    pub(module) rem_q_reg: Vector<u32>,
    pub(module) ni: u32,
}

extend Isel {
    pub(module) fn new(ni: u32, np: u32, nb: u32, nslots: usize) Self {
        let nv = (ni + np) as usize;
        let mut s = Self {
            vmap: Vector::<u32>::new(),
            vmap_hi: Vector::<u32>::new(),
            flag_map: Vector::<u32>::new(),
            vslot: Vector::<i32>::new(),
            clean: Vector::<bool>::new(),
            folded: Vector::<bool>::new(),
            zext_vreg: Vector::<u32>::new(),
            zext_blk: Vector::<u32>::new(),
            sym_vreg: Vector::<u32>::new(),
            sym_blk: Vector::<u32>::new(),
            agg_part_base: Vector::<u32>::new(),
            agg_part_cnt: Vector::<u8>::new(),
            agg_part_off: Vector::<u16>::new(),
            agg_part_sz: Vector::<u8>::new(),
            agg_part_fp: Vector::<bool>::new(),
            agg_part_vreg: Vector::<u32>::new(),
            ref_vreg: Vector::<u32>::new(),
            salias_ptr: Vector::<u32>::new(),
            salias_x: Vector::<u32>::new(),
            shared_mem: Vector::<bool>::new(),
            ret_load: NONE,
            into_store: NONE,
            blk_to_mir: Vector::<u32>::new(),
            edge_blks: Vector::<EdgeBlock>::new(),
            sret_vreg: m::NO_REG,
            dit_vreg: m::NO_REG,
            tail_ret: NONE,
            cur_line: 0,
            cur_mblk: 0,
            in_warm: true,
            entry_called: false,
            entry_has_preds: false,
            has_ret_stores: false,
            ret_part_vreg: [m::NO_REG; 4],
            pv: VNONE,
            psz: 0,
            pc: 0,
            pa: VNONE,
            pb: VNONE,
            live_cmp: NONE,
            live_cmp_cc: 0,
            live_cmp_at: 0,
            live_cmp_mblk: m::NONE_BLK,
            rem_q_op: Vector::<u8>::new(),
            rem_q_ty: Vector::<u8>::new(),
            rem_q_a: Vector::<Value>::new(),
            rem_q_b: Vector::<Value>::new(),
            rem_q_blk: Vector::<u32>::new(),
            rem_q_reg: Vector::<u32>::new(),
            ni: ni,
        };
        fill(&mut s.vmap, nv, m::NO_REG);
        fill(&mut s.vmap_hi, nv, m::NO_REG);
        fill(&mut s.flag_map, ni as usize, m::NO_REG);
        fill(&mut s.vslot, nv, -1i32);
        fill(&mut s.clean, nv, false);
        fill(&mut s.folded, ni as usize, false);
        fill(&mut s.zext_vreg, nv, m::NO_REG);
        fill(&mut s.zext_blk, nv, m::NONE_BLK);
        fill(&mut s.sym_vreg, ni as usize, m::NO_REG);
        fill(&mut s.sym_blk, ni as usize, m::NONE_BLK);
        fill(&mut s.agg_part_base, nv, NONE);
        fill(&mut s.agg_part_cnt, nv, 0u8);
        fill(&mut s.ref_vreg, nv, m::NO_REG);
        fill(&mut s.salias_ptr, nslots, m::NO_REG);
        fill(&mut s.salias_x, nslots, NONE);
        fill(&mut s.shared_mem, nv, false);
        fill(&mut s.blk_to_mir, nb as usize, m::NONE_BLK);
        return s;
    }

    pub(module) const fn vx(self: &Self, v: Value) u32 {
        return if (v & VPARAM) != 0 {
            self.ni + (v & ~VPARAM)
        } else {
            v & ~(VPARAM | VFLAG)
        };
    }

    pub(module) fn ensure_vreg(self: &mut Self, mf: &mut m::MirFn, x: u32, ty: u8) u32 {
        if self.vmap[x as usize] == m::NO_REG {
            let fp = is_fp_ty(ty);
            let sz: u8 = if in_vreg(ty) {
                type_bytes(ty, 8) as u8
            } else {
                8u8
            };
            self.vmap[x as usize] = mf.new_vreg(fp, sz);
        }
        return self.vmap[x as usize];
    }

    pub(module) fn ensure_i128(self: &mut Self, mf: &mut m::MirFn, x: u32) (u32, u32) {
        if self.vmap[x as usize] == m::NO_REG {
            self.vmap[x as usize] = mf.new_vreg(false, 8);
            self.vmap_hi[x as usize] = mf.new_vreg(false, 8);
        }
        return (self.vmap[x as usize], self.vmap_hi[x as usize]);
    }

    pub(module) fn ensure_slot(self: &mut Self, cr: &mut place::Core, x: u32, ty: u8) i32 {
        if self.vslot[x as usize] < 0 {
            let sz = type_bytes(ty, 8);
            let al = type_align(ty, 8);
            self.vslot[x as usize] = cr.slot_alloc(
                sz,
                if al < 16 {
                    16
                } else {
                    al
                },
            ) as i32;
        }
        return self.vslot[x as usize];
    }

    pub(module) fn push_ins(self: &Self, mf: &mut m::MirFn, mut ins: m::MInst) u32 {
        ins.line_idx = self.cur_line;
        let idx = mf.insts.len() as u32;
        mf.insts.push(ins);
        return idx;
    }

    pub(module) fn emit_copy(self: &Self, mf: &mut m::MirFn, dst: u32, src: u32, fp: bool, sz: u8) u32 {
        let mut ins = m::minit(m::AI_COPY, sz);
        ins.dst = dst;
        ins.src0 = src;
        if fp {
            ins.fl |= m::AIF_FP;
        }
        return self.push_ins(mf, ins);
    }

    pub(module) fn emit_movi(self: &Self, mf: &mut m::MirFn, dst: u32, val: u64, sf: bool, remat: bool) u32 {
        let mut ins = m::minit(
            m::AI_MOVI,
            if sf {
                8u8
            } else {
                4u8
            },
        );
        ins.dst = dst;
        ins.imm_idx = mf.add_imm(val as i64);
        if sf {
            ins.fl |= m::AIF_64;
        }
        if remat {
            ins.fl |= m::AIF_REMAT;
        }
        let idx = self.push_ins(mf, ins);
        if remat && m::is_vreg(dst) {
            let vi = (dst - m::VREG_BASE) as usize;
            mf.vreg_remat[vi] = true;
            mf.vreg_def[vi] = idx;
        }
        return idx;
    }

    pub(module) fn emit_fmovi(self: &Self, mf: &mut m::MirFn, dst: u32, w0: u64, w1: u64, sz: u8, remat: bool) u32 {
        let mut ins = m::minit(m::AI_FMOVI, sz);
        ins.dst = dst;
        ins.fl |= m::AIF_FP;
        let idx_imm = mf.add_imm(w0 as i64);
        if sz == 16 {
            let _ = mf.add_imm(w1 as i64);
        }
        ins.imm_idx = idx_imm;
        if remat {
            ins.fl |= m::AIF_REMAT;
        }
        let idx = self.push_ins(mf, ins);
        if remat && m::is_vreg(dst) {
            let vi = (dst - m::VREG_BASE) as usize;
            mf.vreg_remat[vi] = true;
            mf.vreg_def[vi] = idx;
        }
        return idx;
    }

    pub(module) fn emit_adroff(self: &Self, mf: &mut m::MirFn, dst: u32, base: u32, disp: i32, remat: bool) u32 {
        let mut ins = m::minit(m::AI_ADROFF, 8);
        ins.dst = dst;
        ins.base = base;
        ins.disp = disp;
        ins.fl |= m::AIF_64;
        if remat && base >= m::MEM_OUT {
            ins.fl |= m::AIF_REMAT;
        }
        let idx = self.push_ins(mf, ins);
        if remat && base >= m::MEM_OUT && m::is_vreg(dst) {
            let vi = (dst - m::VREG_BASE) as usize;
            mf.vreg_remat[vi] = true;
            mf.vreg_def[vi] = idx;
        }
        return idx;
    }

    pub(module) fn emit_raw(
        self: &Self,
        mf: &mut m::MirFn,
        word: u32,
        raw_fl: u8,
        dst: u32,
        src0: u32,
        src1: u32,
        src2: u32,
        fl: u16,
    ) u32 {
        let mut ins = m::minit(m::AI_RAW, 8);
        ins.sub = raw_fl;
        ins.imm_idx = word;
        ins.dst = dst;
        ins.src0 = src0;
        ins.src1 = src1;
        ins.src2 = src2;
        ins.fl = fl;
        return self.push_ins(mf, ins);
    }

    pub(module) fn emit_raw1(self: &Self, mf: &mut m::MirFn, word: u32, dst: u32, src0: u32, fl: u16) u32 {
        return self.emit_raw(mf, word, m::RAW_RD | m::RAW_RN, dst, src0, m::NO_REG, m::NO_REG, fl);
    }

    pub(module) fn emit_raw2(self: &Self, mf: &mut m::MirFn, word: u32, dst: u32, src0: u32, src1: u32, fl: u16) u32 {
        return self.emit_raw(mf, word, m::RAW_RD | m::RAW_RN | m::RAW_RM, dst, src0, src1, m::NO_REG, fl);
    }

    pub(module) fn emit_raw3(
        self: &Self,
        mf: &mut m::MirFn,
        word: u32,
        dst: u32,
        src0: u32,
        src1: u32,
        src2: u32,
        fl: u16,
    ) u32 {
        return self.emit_raw(mf, word, m::RAW_RD | m::RAW_RN | m::RAW_RM | m::RAW_RA, dst, src0, src1, src2, fl);
    }

    pub(module) fn emit_raw_tied(
        self: &Self,
        mf: &mut m::MirFn,
        word: u32,
        raw_fl: u8,
        dst: u32,
        tied_in: u32,
        rn: u32,
        rm: u32,
        fl: u16,
    ) u32 {
        return self.emit_raw(mf, word, raw_fl | m::RAW_RD_TIED, dst, tied_in, rn, rm, fl | m::AIF_TIED);
    }

    pub(module) fn emit_load(
        self: &Self,
        mf: &mut m::MirFn,
        dst: u32,
        base: u32,
        disp: i32,
        sz: u8,
        fp: bool,
        signed: bool,
        fl: u16,
    ) u32 {
        let mut ins = m::minit(m::AI_LOAD, sz);
        ins.dst = dst;
        ins.base = base;
        ins.disp = disp;
        ins.fl = fl | if fp {
            m::AIF_FP
        } else {
            0u16
        } | if signed {
            m::AIF_SIGNED
        } else {
            0u16
        };
        return self.push_ins(mf, ins);
    }

    pub(module) fn emit_store(self: &Self, mf: &mut m::MirFn, src: u32, base: u32, disp: i32, sz: u8, fp: bool, fl: u16) u32 {
        let mut ins = m::minit(m::AI_STORE, sz);
        ins.src0 = src;
        ins.base = base;
        ins.disp = disp;
        ins.fl = fl | if fp {
            m::AIF_FP
        } else {
            0u16
        };
        return self.push_ins(mf, ins);
    }

    pub(module) fn emit_store_part(self: &Self, mf: &mut m::MirFn, pr: u32, base: u32, disp: i32, pa: ab::Part) {
        if pa.v || pa.size == 1 || pa.size == 2 || pa.size == 4 || pa.size == 8 || pa.size == 16 {
            self.emit_store(mf, pr, base, disp, pa.size, pa.v, 0);
            return;
        }
        let n: u32 = pa.size;
        let mut at: u32 = 0;
        let mut cur = pr;
        for _ in 0..3 {
            let left = n - at;
            if left == 0 {
                break;
            }
            let step: u32 = if left >= 4 {
                4
            } else if left >= 2 {
                2
            } else {
                1
            };
            self.emit_store(mf, cur, base, disp + at as i32, step as u8, false, 0);
            at += step;
            if at < n {
                let nxt = mf.new_vreg(false, 8);
                self.emit_raw1(mf, a::lsr_imm(true, 0, 0, 8 * step), nxt, cur, m::AIF_64);
                cur = nxt;
            }
        }
    }

    pub(module) fn emit_load_part(self: &Self, mf: &mut m::MirFn, pr: u32, base: u32, disp: i32, pa: ab::Part) {
        if pa.v || pa.size == 1 || pa.size == 2 || pa.size == 4 || pa.size == 8 || pa.size == 16 {
            self.emit_load(mf, pr, base, disp, pa.size, pa.v, false, 0);
            return;
        }
        let n: u32 = pa.size;
        let mut at: u32 = 0;
        let mut acc = m::NO_REG;
        for _ in 0..3 {
            let left = n - at;
            if left == 0 {
                break;
            }
            let step: u32 = if left >= 4 {
                4
            } else if left >= 2 {
                2
            } else {
                1
            };
            let piece = mf.new_vreg(false, 8);
            self.emit_load(mf, piece, base, disp + at as i32, step as u8, false, false, 0);
            if at == 0 {
                acc = piece;
            } else {
                let nxt = mf.new_vreg(false, 8);
                self.emit_raw2(mf, a::logic_reg(true, 1, false, 0, 0, 0, 0, 8 * at), nxt, acc, piece, m::AIF_64);
                acc = nxt;
            }
            at += step;
        }
        self.emit_copy(mf, pr, acc, false, 8);
    }

    pub(module) fn emit_copy_slots(
        self: &Self,
        mf: &mut m::MirFn,
        dst_base: u32,
        doff: i32,
        src_base: u32,
        soff: i32,
        len: u32,
    ) u32 {
        let mut ins = m::minit(m::AI_MEM_COPY_SLOTS, 8);
        ins.base = dst_base;
        ins.src0 = src_base;
        ins.disp = len as i32;
        let packed = (doff as u32) as u64 | (soff as u32) as u64 << 32;
        ins.imm_idx = mf.add_imm(packed as i64);
        return self.push_ins(mf, ins);
    }

    // Read a LIR scalar / in-vreg value into a virtual register (materializing folded constants/addrs on demand).
    pub(module) fn val_reg(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, v: Value) u32 {
        return self.val_reg_impl(cr, cfg, mf, v, true);
    }

    pub(module) fn val_reg_impl(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        v: Value,
        allow_cache: bool,
    ) u32 {
        if v == VNONE {
            return m::NO_REG;
        }
        if (v & VFLAG) != 0 {
            let fi = (v & ~VFLAG) as usize;
            if self.flag_map[fi] == m::NO_REG {
                self.flag_map[fi] = mf.new_vreg(false, 8);
            }
            return self.flag_map[fi];
        }
        let x = self.vx(v);
        if self.vmap[x as usize] != m::NO_REG && ((v & (VPARAM | VFLAG)) != 0 || !self.folded[x as usize]) {
            return self.vmap[x as usize];
        }
        // Materialize on-demand (e.g. a folded constant, slotaddr, or symaddr).
        let b = cr.b();
        if (v & (VPARAM | VFLAG)) == 0 {
            let t = b.insts[x as usize];
            if t.op == O_ICONST {
                if allow_cache && self.sym_blk[x as usize] == self.cur_mblk && self.sym_vreg[x as usize] != m::NO_REG {
                    return self.sym_vreg[x as usize];
                }
                let d = mf.new_vreg(false, 8);
                let u = t.b as u64 << 32 | t.a as u64;
                let sf = type_bytes(t.ty, 8) == 8;
                self.emit_movi(mf, d, u & mask_of(type_bits(t.ty, 8)), sf, true);
                if allow_cache {
                    self.sym_vreg[x as usize] = d;
                    self.sym_blk[x as usize] = self.cur_mblk;
                }
                return d;
            }
            if t.op == O_FCONST {
                let d = mf.new_vreg(true, 8);
                let u = t.b as u64 << 32 | t.a as u64;
                let sz = type_bytes(t.ty, 8) as u8;
                self.emit_fmovi(mf, d, u, 0, sz, true);
                return d;
            }
            if t.op == O_SLOTADDR {
                let s = t.a as usize;
                if s < self.salias_ptr.len() && self.salias_ptr[s] != m::NO_REG {
                    return self.salias_ptr[s];
                }
                let d = mf.new_vreg(false, 8);
                let off = cr.slot_off[s] as i32;
                self.emit_adroff(mf, d, m::MEM_SP_SLOT, off, true);
                return d;
            }
            if t.op == O_SYMADDR {
                if allow_cache && self.sym_blk[x as usize] == self.cur_mblk && self.sym_vreg[x as usize] != m::NO_REG {
                    return self.sym_vreg[x as usize];
                }
                let d = mf.new_vreg(false, 8);
                self.emit_symaddr_into(cr, cfg, mf, d, t.a, t.b as i32);
                if allow_cache {
                    self.sym_vreg[x as usize] = d;
                    self.sym_blk[x as usize] = self.cur_mblk;
                }
                return d;
            }
            if t.op == O_WCONST && in_vreg(t.ty) {
                let d = mf.new_vreg(true, type_bytes(t.ty, 8) as u8);
                let (w0, w1) = self.wconst_words(b, t);
                self.emit_fmovi(mf, d, w0, w1, type_bytes(t.ty, 8) as u8, true);
                return d;
            }
        }
        return self.ensure_vreg(mf, x, cr.vt(v));
    }

    // Read a LIR `i128` value as `(v_lo, v_hi)`.
    pub(module) fn val_i128(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, v: Value) (u32, u32) {
        let x = self.vx(v);
        if (v & (VPARAM | VFLAG)) == 0 && self.folded[x as usize] {
            let t = cr.b().insts[x as usize];
            if t.op == O_ICONST {
                let lo_val = t.b as u64 << 32 | t.a as u64;
                let hi_val = if lo_val as i64 < 0 {
                    ~0u64
                } else {
                    0u64
                };
                let vlo = mf.new_vreg(false, 8);
                let vhi = mf.new_vreg(false, 8);
                self.emit_movi(mf, vlo, lo_val, true, true);
                self.emit_movi(mf, vhi, hi_val, true, true);
                return (vlo, vhi);
            }
            if t.op == O_WCONST {
                let (lo_val, hi_val) = self.wconst_words(cr.b(), t);
                let vlo = mf.new_vreg(false, 8);
                let vhi = mf.new_vreg(false, 8);
                self.emit_movi(mf, vlo, lo_val, true, true);
                self.emit_movi(mf, vhi, hi_val, true, true);
                return (vlo, vhi);
            }
        }
        return self.ensure_i128(mf, x);
    }

    pub(module) const fn wconst_words(self: &Self, b: &Body, t: Inst) (u64, u64) {
        let nb = type_bytes(t.ty, 8);
        let base = t.a as usize;
        let w0: u64 = if base < b.words.len() {
            b.words[base]
        } else {
            0u64
        };
        let w1: u64 = if nb >= 16 && base + 1 < b.words.len() {
            b.words[base + 1]
        } else {
            0u64
        };
        return (w0, w1);
    }

    // Emit a 32->64 zero-extending move (`mov wD, wS`) unless `src_val` is already zero-extended to 64 bits.
    pub(module) fn emit_zext32_to_64(
        self: &Self,
        cr: &place::Core,
        mf: &mut m::MirFn,
        dst: u32,
        src_val: Value,
        rn: u32,
    ) {
        if type_bits(cr.vt(src_val), 8) <= 32 && (cr.is_clean_z(src_val, true) || (src_val & (VPARAM | VFLAG)) == 0 && self.clean[src_val as usize]) {
            self.emit_copy(mf, dst, rn, false, 8);
            return;
        }
        let id = self.emit_copy(mf, dst, rn, false, 4);
        mf.insts.index_mut(id as usize).fl |= m::AIF_NO_COALESCE;
    }

    // Ensure narrow integer (`i1`, `i8`, `i16`) is zero-extended in a 32-bit GP register.
    pub(module) fn val_zext(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, v: Value, ty: u8) u32 {
        let r = self.val_reg(cr, cfg, mf, v);
        let bits = type_bits(ty, 8);
        if bits >= 32 {
            return r;
        }
        let x = self.vx(v) as usize;
        if self.clean[x] || cr.is_clean_z(v, false) || cr.arrived_ext(v, false) {
            return r;
        }
        if (self.zext_blk[x] == self.cur_mblk || self.zext_blk[x] == 0) && self.zext_vreg[x] != m::NO_REG {
            return self.zext_vreg[x];
        }
        let d = mf.new_vreg(false, 8);
        if bits == 1 {
            self.emit_raw1(mf, a::logic_imm(false, 0, 0, 0, a::logical_imm(1u64, false)), d, r, 0);
        } else {
            self.emit_raw1(mf, a::uxt(0, 0, bits), d, r, 0);
        }
        self.zext_vreg[x] = d;
        self.zext_blk[x] = self.cur_mblk;
        return d;
    }

    // Ensure narrow integer (`i1`, `i8`, `i16`) is sign-extended to 32 (or 64 if `sf`) bits.
    pub(module) fn val_sext(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        v: Value,
        ty: u8,
        sf: bool,
    ) u32 {
        let r = self.val_reg(cr, cfg, mf, v);
        let bits = type_bits(ty, 8);
        if bits >= 64 || !sf && (bits >= 32 || cr.arrived_ext(v, true)) {
            return r;
        }
        let d = mf.new_vreg(false, 8);
        self.emit_raw1(
            mf,
            a::sxt(sf, 0, 0, bits),
            d,
            r,
            if sf {
                m::AIF_64
            } else {
                0u16
            },
        );
        return d;
    }

    fn emit_symaddr_into(
        self: &Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        dst: u32,
        lir_sym: u32,
        addend: i32,
    ) {
        let p = cr.p();
        let b = cr.b();
        let ps = p.syms[b.syms[lir_sym as usize] as usize];
        let sub: u8 = if ps.kind == SK_TLS {
            if cfg.elf {
                m::SYM_TLSDESC_ELF
            } else {
                m::SYM_TLV_MACHO
            }
        } else if ps.ext || cfg.elf && p.pic && ps.linkage == SL_GLOBAL {
            m::SYM_GOT
        } else {
            m::SYM_DIRECT
        };
        let sidx = mf.add_sym(lir_sym, NONE, addend);
        let mut ins = m::minit(m::AI_SYMADDR, 8);
        ins.dst = dst;
        ins.sub = sub;
        ins.disp = sidx as i32;
        ins.fl = m::AIF_64;
        let remat = sub != m::SYM_TLSDESC_ELF && sub != m::SYM_TLV_MACHO;
        if remat {
            ins.fl |= m::AIF_REMAT;
        }
        let idx = self.push_ins(mf, ins);
        if remat && m::is_vreg(dst) {
            let vi = (dst - m::VREG_BASE) as usize;
            mf.vreg_remat[vi] = true;
            mf.vreg_def[vi] = idx;
        }
    }

    // Resolve a LIR memory address (`v + extra_off`) into an ARM64 addressing mode (`Addr`).
    pub(module) fn resolve_addr(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        v: Value,
        extra_off: i32,
        acc_bytes: u32,
        allow_sym: bool,
        allow_ix: bool,
    ) Addr {
        let b = cr.b();
        let mut cur = v;
        let mut off: i64 = extra_off;
        // Chase constant `O_PTRADD` chains (bounded).
        let mut hops: u32 = 0;
        while (cur & (VPARAM | VFLAG)) == 0 && hops < 8 {
            let t = b.insts[cur as usize];
            if t.op == O_PTRADD {
                let mut delta: i64 = t.c as i32;
                let mut ok = t.b == VNONE;
                if !ok {
                    let mut k: u64 = 0;
                    if cr.const_of(t.b, &mut k) {
                        let scale = scale_of(t) as i64;
                        delta = delta.wrapping_add((k as i64).wrapping_mul(scale));
                        ok = true;
                    }
                }
                if ok {
                    let next = off.wrapping_add(delta);
                    if next >= -0x7FFFFFF0i64 && next <= 0x7FFFFFF0i64 {
                        off = next;
                        cur = t.a;
                        hops += 1;
                        continue;
                    }
                }
            }
            break;
        }
        // Check stack-allocated aggregate entry parameter / in-reg aggregate return slot -> direct `[sp, #slot_off + off]`.
        if (cur & VPARAM) != 0 {
            let x = self.vx(cur) as usize;
            if self.vslot[x] >= 0 && cr.xty(x as u32) == T_PTR {
                let total = self.vslot[x] as i64 + off;
                if total >= -0x7FFFFFF0i64 && total <= 0x7FFFFFF0i64 {
                    return Addr { kind: 0, base: m::MEM_SP_SLOT, idx: m::NO_REG, disp: total as i32, sub: 0 };
                }
            }
        }
        // Check `O_SLOTADDR` -> aliased caller pointer or direct `[sp, #slot_off + off]`.
        if (cur & (VPARAM | VFLAG)) == 0 {
            let t = b.insts[cur as usize];
            if t.op == O_SLOTADDR {
                let s = t.a as usize;
                if s < self.salias_ptr.len() && self.salias_ptr[s] != m::NO_REG {
                    return Addr { kind: 0, base: self.salias_ptr[s], idx: m::NO_REG, disp: off as i32, sub: 0 };
                }
                let total = cr.slot_off[s] as i64 + off;
                if total >= -0x7FFFFFF0i64 && total <= 0x7FFFFFF0i64 {
                    return Addr { kind: 0, base: m::MEM_SP_SLOT, idx: m::NO_REG, disp: total as i32, sub: 0 };
                }
            }
            // Check direct local `O_SYMADDR` -> `AI_LOAD_SYM`/`AI_STORE_SYM` (`adrp + ldr/str [pageoff]`).
            if allow_sym && t.op == O_SYMADDR && acc_bytes != 0 {
                let p = cr.p();
                let sy = b.syms[t.a as usize];
                let ps = p.syms[sy as usize];
                let direct = ps.kind == SK_DATA && !ps.ext && !(cfg.elf && p.pic && ps.linkage == SL_GLOBAL) && (acc_bytes == 1 || p.defines(
                    sy,
                ));
                let total_add = (t.b as i32) as i64 + off;
                let sym_al_ok = acc_bytes == 1 || 1u32 << p.data_align(sy) >= acc_bytes;
                let al_ok = sym_al_ok && (total_add & acc_bytes as i64 - 1) == 0;
                let range_ok = total_add >= 0 && (cfg.elf || total_add <= 0x7FFFFFi64);
                if direct && al_ok && range_ok {
                    let sidx = mf.add_sym(t.a, NONE, total_add as i32);
                    return Addr { kind: 2, base: m::NO_REG, idx: m::NO_REG, disp: sidx as i32, sub: 0 };
                }
            }
            // Check scaled/extended `O_PTRADD` -> `AI_LOAD_IX`/`AI_STORE_IX` (`[base, idx, lsl/uxtw/sxtw #s]`).
            let sc = if t.op == O_PTRADD {
                scale_of(t)
            } else {
                0u32
            };
            let total_off = off + (t.c as i32) as i64;
            if allow_ix && t.op == O_PTRADD && t.b != VNONE && (sc == 1 || sc == acc_bytes) {
                let mut can_ix = total_off == 0;
                let mut hoist_off = false;
                if !can_ix && total_off >= -0xFFF000 && total_off <= 0xFFF000 && mf.blocks[self.cur_mblk as usize].loop_depth > 0 {
                    let cur_d = mf.blocks[self.cur_mblk as usize].loop_depth;
                    let ax = self.vx(t.a) as usize;
                    let bx = self.vx(t.b) as usize;
                    let a_blk = if ax < cr.lv.def_blk.len() {
                        cr.lv.def_blk[ax]
                    } else {
                        NONE
                    };
                    let b_blk = if bx < cr.lv.def_blk.len() {
                        cr.lv.def_blk[bx]
                    } else {
                        NONE
                    };
                    let a_d = if a_blk != NONE && a_blk as usize < self.blk_to_mir.len() {
                        mf.blocks[self.blk_to_mir[a_blk as usize] as usize].loop_depth
                    } else {
                        cur_d
                    };
                    let b_d = if b_blk != NONE && b_blk as usize < self.blk_to_mir.len() {
                        mf.blocks[self.blk_to_mir[b_blk as usize] as usize].loop_depth
                    } else {
                        0u16
                    };
                    if a_d < cur_d && b_d >= cur_d {
                        can_ix = true;
                        hoist_off = true;
                    }
                }
                if can_ix {
                    let scaled = sc != 1 && acc_bytes > 1;
                    let mut ix_v = t.b;
                    let mut opt_sub: u8 = if scaled {
                        1u8
                    } else {
                        0u8
                    };
                    if (ix_v & (VPARAM | VFLAG)) == 0 {
                        let it = b.insts[ix_v as usize];
                        if it.op == O_ZEXT && cr.vt(it.a) == T_I32 {
                            ix_v = it.a;
                            opt_sub = if scaled {
                                3u8
                            } else {
                                2u8
                            };
                        } else if it.op == O_SEXT && cr.vt(it.a) == T_I32 {
                            ix_v = it.a;
                            opt_sub = if scaled {
                                5u8
                            } else {
                                4u8
                            };
                        }
                    }
                    let mut br = if (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_SLOTADDR && cr.slot_off[b.insts[t.a as usize].a as usize] == 0 {
                        m::MEM_SP_SLOT
                    } else {
                        self.val_reg(cr, cfg, mf, t.a)
                    };
                    if hoist_off {
                        let br2 = mf.new_vreg(false, 8);
                        self.emit_adroff(mf, br2, br, total_off as i32, false);
                        br = br2;
                    }
                    let ir = self.val_reg(cr, cfg, mf, ix_v);
                    return Addr { kind: 1, base: br, idx: ir, disp: 0, sub: opt_sub };
                }
            }
        }
        let br = self.val_reg(cr, cfg, mf, cur);
        return Addr { kind: 0, base: br, idx: m::NO_REG, disp: off as i32, sub: 0 };
    }

    // ---- Entry block: canary, DIT, variadic save area, sret, ABI params ----

    fn lower_entry(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn) {
        let b = cr.b();
        if cr.canary >= 0 {
            let mut ins = m::minit(m::AI_CANARY_ST, 8);
            ins.disp = cr.canary as i32;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
        }
        if cfg.dit_on {
            let dv = mf.new_vreg(false, 8);
            self.dit_vreg = dv;
            let mut ins = m::minit(m::AI_DIT_ON, 8);
            ins.dst = dv;
            ins.fl = m::AIF_VOLATILE;
            self.push_ins(mf, ins);
        }
        if cfg.va_save != NONE {
            for r in cr.self_lay.named_gp as u32..8 {
                mf.entry_mask |= bit(r);
                self.emit_store(mf, r, m::MEM_SP_SLOT, (cfg.va_save + 8 * r) as i32, 8, false, 0);
            }
            for r in cr.self_lay.named_vr as u32..8 {
                mf.entry_mask |= bit(m::FP_BASE + r);
                self.emit_store(mf, m::FP_BASE + r, m::MEM_SP_SLOT, (cfg.va_save + 64 + 16 * r) as i32, 16, true, 0);
            }
        }
        if cr.self_lay.ret.kind == ab::L_SRET {
            mf.entry_mask |= bit(8);
            self.sret_vreg = mf.new_vreg(false, 8);
            self.emit_copy(mf, self.sret_vreg, 8, false, 8);
        }
        let np = b.pool[b.sig as usize];
        let rt = b.pool[b.sig as usize + 2];
        let e0 = b.blocks[0].param_start;
        let arg_base: i32 = if cfg.sp_args {
            0
        } else {
            16
        };

        for k in 0..np {
            let x = self.ni + e0 + k;
            let pt = b.pool[(b.sig + 3 + k) as usize];
            let agg = (pt & AGG) != 0;
            let ty = cr.xty(x);
            let loc = cr.self_lay.locs[k as usize];

            if loc.kind == ab::L_REG {
                if agg {
                    // Keep register-passed aggregate params directly in virtual registers when every use is a
                    // non-volatile aligned load of one of its arrival parts (zero stack frame / zero spills).
                    let pv = VPARAM | e0 + k;
                    let mut all_part_loads = loc.n > 0;
                    if all_part_loads {
                        for j in 0..b.insts.len() {
                            let u = b.insts[j];
                            if u.op == O_LOAD && u.a == pv {
                                let lsz = type_bytes(u.ty, 8);
                                let lfp = is_fp_ty(u.ty);
                                let loff = u.c as i32;
                                if (u.aux & MEM_VOLATILE) != 0 || is_mem_ty(u.ty) || u.ty == T_I128 || loff < 0 {
                                    all_part_loads = false;
                                    break;
                                }
                                let mut matched = false;
                                for q in 0..loc.n as u32 {
                                    let pa = cr.self_lay.parts[(loc.p0 + q) as usize];
                                    let po = pa.off as i32;
                                    let ps = pa.size as i32;
                                    if loff >= po && loff + lsz as i32 <= po + ps && (pa.v == lfp && (!lfp || loff == po && lsz == pa.size as u32) || pa.v != lfp && !is_vec(
                                        u.ty,
                                    ) && loff == po && lsz == pa.size as u32 && (lsz == 4 || lsz == 8)) {
                                        matched = true;
                                        break;
                                    }
                                }
                                if !matched {
                                    all_part_loads = false;
                                    break;
                                }
                                continue;
                            }
                            if u.a == pv || u.b == pv || u.c == pv || is_terminator(u.op) || u.op == O_CALL || u.op == O_CALLIND || u.op == O_ASM || u.op == O_SYS || u.op == O_VOP {
                                let mut us = Vector::<Value>::new();
                                lver::uses_edges(b, u, &mut us);
                                for ui in 0..us.len() {
                                    if us[ui] == pv {
                                        all_part_loads = false;
                                        break;
                                    }
                                }
                                if !all_part_loads {
                                    break;
                                }
                            }
                        }
                    }
                    if all_part_loads {
                        let base_idx = self.agg_part_vreg.len() as u32;
                        self.agg_part_base[x as usize] = base_idx;
                        self.agg_part_cnt[x as usize] = loc.n;
                        for q in 0..loc.n as u32 {
                            let pa = cr.self_lay.parts[(loc.p0 + q) as usize];
                            let pr = if pa.v {
                                m::FP_BASE + pa.reg as u32
                            } else {
                                pa.reg as u32
                            };
                            mf.entry_mask |= bit(pr);
                            let sz: u8 = if pa.v {
                                pa.size
                            } else if pa.size > 4 {
                                8u8
                            } else {
                                4u8
                            };
                            let vr = mf.new_vreg(
                                pa.v,
                                if pa.v {
                                    sz
                                } else {
                                    8u8
                                },
                            );
                            self.emit_copy(mf, vr, pr, pa.v, sz);
                            self.agg_part_off.push(pa.off as u16);
                            self.agg_part_sz.push(pa.size);
                            self.agg_part_fp.push(pa.v);
                            self.agg_part_vreg.push(vr);
                        }
                    } else {
                        let (agg_sz, _) = ab::size_align(b, pt, cr.ptr);
                        let off = cr.slot_alloc(agg_sz, 16) as i32;
                        self.vslot[x as usize] = off;
                        for q in 0..loc.n as u32 {
                            let pa = cr.self_lay.parts[(loc.p0 + q) as usize];
                            let pr = if pa.v {
                                m::FP_BASE + pa.reg as u32
                            } else {
                                pa.reg as u32
                            };
                            mf.entry_mask |= bit(pr);
                            self.emit_store_part(mf, pr, m::MEM_SP_SLOT, off + pa.off as i32, pa);
                        }
                        let vr = self.ensure_vreg(mf, x, T_PTR);
                        self.emit_adroff(mf, vr, m::MEM_SP_SLOT, off, true);
                    }
                } else if ty == T_I128 {
                    let (vlo, vhi) = self.ensure_i128(mf, x);
                    let pa0 = cr.self_lay.parts[loc.p0 as usize];
                    let pa1 = cr.self_lay.parts[loc.p0 as usize + 1];
                    mf.entry_mask |= bit(pa0.reg) | bit(pa1.reg);
                    self.emit_copy(mf, vlo, pa0.reg, false, 8);
                    self.emit_copy(mf, vhi, pa1.reg, false, 8);
                } else if is_mem_ty(ty) {
                    let off = self.ensure_slot(cr, x, ty);
                    for q in 0..loc.n as u32 {
                        let pa = cr.self_lay.parts[(loc.p0 + q) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        mf.entry_mask |= bit(pr);
                        self.emit_store_part(mf, pr, m::MEM_SP_SLOT, off + pa.off as i32, pa);
                    }
                } else if is_vec(ty) && (loc.n > 1 || !cr.self_lay.parts[loc.p0 as usize].v) {
                    // `SC_SIMD_SCALAR=1` (`cr.vregs == 0`) passes <=16B vectors in GP regs (`x0..x1`).
                    let nb = type_bytes(ty, 8);
                    let off = cr.slot_alloc(nb, 16) as i32;
                    for q in 0..loc.n as u32 {
                        let pa = cr.self_lay.parts[(loc.p0 + q) as usize];
                        let pr = if pa.v {
                            m::FP_BASE + pa.reg as u32
                        } else {
                            pa.reg as u32
                        };
                        mf.entry_mask |= bit(pr);
                        self.emit_store_part(mf, pr, m::MEM_SP_SLOT, off + pa.off as i32, pa);
                    }
                    let vr = self.ensure_vreg(mf, x, ty);
                    self.emit_load(mf, vr, m::MEM_SP_SLOT, off, nb as u8, true, false, 0);
                } else {
                    let pa = cr.self_lay.parts[loc.p0 as usize];
                    let pr = if pa.v {
                        m::FP_BASE + pa.reg as u32
                    } else {
                        pa.reg as u32
                    };
                    mf.entry_mask |= bit(pr);
                    let vr = self.ensure_vreg(mf, x, ty);
                    let sz: u8 = if pa.v {
                        if in_vreg(ty) {
                            type_bytes(ty, 8) as u8
                        } else {
                            pa.size
                        }
                    } else if type_bytes(ty, 8) == 8 {
                        8u8
                    } else {
                        4u8
                    };
                    if !pa.v && (ty == T_I8 || ty == T_I16) && (pt & SIG_SEXT) == 0 && loop_zext(cr, VPARAM | e0 + k) {
                        self.emit_raw1(mf, a::uxt(0, 0, type_bits(ty, 8)), vr, pr, 0);
                        self.clean[x as usize] = true;
                    } else {
                        self.emit_copy(mf, vr, pr, pa.v, sz);
                        if cfg.apple && (ty == T_I8 || ty == T_I16) && (pt & SIG_SEXT) == 0 {
                            self.clean[x as usize] = true;
                        }
                    }
                }
            } else if loc.kind == ab::L_REF_REG {
                let pa = cr.self_lay.parts[loc.p0 as usize];
                let pr = pa.reg as u32;
                mf.entry_mask |= bit(pr);
                if agg {
                    let vr = self.ensure_vreg(mf, x, T_PTR);
                    self.emit_copy(mf, vr, pr, false, 8);
                } else if is_mem_ty(ty) {
                    let ptr_v = mf.new_vreg(false, 8);
                    self.emit_copy(mf, ptr_v, pr, false, 8);
                    if cr.stored_only(x) {
                        self.ref_vreg[x as usize] = ptr_v;
                        let sa = cr.slot_alias(x);
                        if sa != NONE && sa as usize < self.salias_ptr.len() && self.salias_ptr[sa as usize] == m::NO_REG {
                            self.salias_ptr[sa as usize] = ptr_v;
                            self.salias_x[sa as usize] = x;
                        }
                    } else {
                        let off = self.ensure_slot(cr, x, ty);
                        self.emit_copy_slots(mf, m::MEM_SP_SLOT, off, ptr_v, 0, type_bytes(ty, 8));
                    }
                } else if is_fp_ty(ty) {
                    let ptr_v = mf.new_vreg(false, 8);
                    self.emit_copy(mf, ptr_v, pr, false, 8);
                    let vr = self.ensure_vreg(mf, x, ty);
                    self.emit_load(mf, vr, ptr_v, 0, type_bytes(ty, 8) as u8, true, false, 0);
                } else {
                    let vr = self.ensure_vreg(mf, x, ty);
                    self.emit_copy(mf, vr, pr, false, 8);
                }
            } else if loc.kind == ab::L_STACK {
                let aoff = arg_base + loc.off as i32;
                if agg {
                    let vr = self.ensure_vreg(mf, x, T_PTR);
                    self.emit_adroff(mf, vr, m::MEM_ARG, aoff, true);
                } else if ty == T_I128 {
                    let (vlo, vhi) = self.ensure_i128(mf, x);
                    self.emit_load(mf, vlo, m::MEM_ARG, aoff, 8, false, false, 0);
                    self.emit_load(mf, vhi, m::MEM_ARG, aoff + 8, 8, false, false, 0);
                } else if is_mem_ty(ty) {
                    let off = self.ensure_slot(cr, x, ty);
                    self.emit_copy_slots(mf, m::MEM_SP_SLOT, off, m::MEM_ARG, aoff, type_bytes(ty, 8));
                } else {
                    let vr = self.ensure_vreg(mf, x, ty);
                    let sz = type_bytes(ty, 8) as u8;
                    self.emit_load(mf, vr, m::MEM_ARG, aoff, sz, is_fp_ty(ty), false, 0);
                    if !is_fp_ty(ty) && sz < 4 {
                        self.clean[x as usize] = true;
                    }
                }
            } else if loc.kind == ab::L_REF_STACK {
                let aoff = arg_base + loc.off as i32;
                if agg {
                    let vr = self.ensure_vreg(mf, x, T_PTR);
                    self.emit_load(mf, vr, m::MEM_ARG, aoff, 8, false, false, 0);
                } else if is_mem_ty(ty) {
                    let ptr_v = mf.new_vreg(false, 8);
                    self.emit_load(mf, ptr_v, m::MEM_ARG, aoff, 8, false, false, 0);
                    let off = self.ensure_slot(cr, x, ty);
                    self.emit_copy_slots(mf, m::MEM_SP_SLOT, off, ptr_v, 0, type_bytes(ty, 8));
                } else {
                    let vr = self.ensure_vreg(mf, x, ty);
                    self.emit_load(mf, vr, m::MEM_ARG, aoff, type_bytes(ty, 8) as u8, is_fp_ty(ty), false, 0);
                }
            }
        }

        // Hidden return aggregate parameter `VPARAM | e0 + np` when `(rt & AGG) != 0`.
        if (rt & AGG) != 0 {
            let rx = self.ni + e0 + np;
            if cr.self_lay.ret.kind == ab::L_SRET {
                let vr = self.ensure_vreg(mf, rx, T_PTR);
                self.emit_copy(mf, vr, self.sret_vreg, false, 8);
            } else if !self.has_ret_stores {
                let vr = self.ensure_vreg(mf, rx, T_PTR);
                let (agg_sz, _) = ab::size_align(b, rt, cr.ptr);
                let off = cr.slot_alloc(agg_sz, 16) as i32;
                self.vslot[rx as usize] = off;
                self.emit_adroff(mf, vr, m::MEM_SP_SLOT, off, true);
            }
        } else if cr.self_lay.ret.kind == ab::L_SRET && self.sret_vreg != m::NO_REG {
            let (rs, rl) = cr.result_slot();
            if rs != NONE && rs as usize < self.salias_ptr.len() && self.salias_ptr[rs as usize] == m::NO_REG && is_mem_ty(
                b.insts[rl as usize].ty,
            ) {
                self.salias_ptr[rs as usize] = self.sret_vreg;
                self.salias_x[rs as usize] = place::SLOT_RET;
                self.ret_load = rl;
            }
        }
    }

    // ---- Folding analysis pass (marks single-use foldables before block lowering) ----

    fn mark_folds(self: &mut Self, cr: &place::Core) {
        let b = cr.b();
        let ni = b.insts.len();
        let nb = b.blocks.len();
        for i in 0..cr.asm_skip_inst.len().min(ni) {
            if cr.asm_skip_inst[i] {
                self.folded[i] = true;
            }
        }
        // Compute per-block loop depth and per-instruction use block + max use loop depth.
        let mut blk_depth = Vector::<u16>::new();
        blk_depth.resize_default(nb);
        for lb in 0..nb {
            let mut d: u16 = 0;
            let mut lh = cr.lv.inner[lb];
            for _ in 0..nb {
                if lh == NONE {
                    break;
                }
                d += 1;
                lh = cr.lv.parent[lh as usize];
            }
            blk_depth[lb] = d;
        }
        let mut use_blk = Vector::<u32>::new();
        let mut max_udepth = Vector::<u16>::new();
        fill(&mut use_blk, ni, NONE);
        max_udepth.resize_default(ni);
        let mut us = Vector::<Value>::new();
        for lb in 0..nb {
            let bk = b.blocks[lb];
            let ld = blk_depth[lb];
            for j in bk.start..bk.start + bk.len {
                lver::uses_edges(b, b.insts[j as usize], &mut us);
                for ui in 0..us.len() {
                    let v = us[ui];
                    if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && v as usize < ni {
                        let vi = v as usize;
                        if use_blk[vi] == NONE {
                            use_blk[vi] = lb as u32;
                        } else if use_blk[vi] != lb as u32 {
                            use_blk[vi] = 0xFFFFFFFEu32;
                        }
                        if ld > max_udepth[vi] {
                            max_udepth[vi] = ld;
                        }
                    }
                }
            }
        }
        // Mark pure rematerializable leaves (`O_ICONST`, `O_FCONST`, `O_SLOTADDR`, `O_SYMADDR`, `O_WCONST`)
        // that materialize on demand at their uses instead of cluttering entry / warm blocks.
        for i in 0..ni {
            let t = b.insts[i];
            if cr.lv.count[i] == 0 && (t.op == O_ICONST || t.op == O_FCONST || t.op == O_SLOTADDR || t.op == O_SYMADDR || t.op == O_WCONST) {
                self.folded[i] = true;
                continue;
            }
            if t.op == O_VCMP && cr.lv.pfold[i] {
                self.folded[i] = true;
                continue;
            }
            let db = cr.lv.def_blk[i] as usize;
            let dd = if db < nb {
                blk_depth[db]
            } else {
                0u16
            };
            // Sink 1-instruction `O_ICONST` to its use block when not used in a deeper loop.
            if t.op == O_ICONST && t.ty != T_I128 && max_udepth[i] <= dd {
                let u = t.b as u64 << 32 | t.a as u64;
                let sf = type_bytes(t.ty, 8) == 8;
                if imm_insts_count(u & mask_of(type_bits(t.ty, 8)), sf) == 1 {
                    self.folded[i] = true;
                    continue;
                }
            }
            // Sink `O_SLOTADDR` at offset 0 (or single-inst add) when not used in a deeper loop.
            if t.op == O_SLOTADDR && max_udepth[i] <= dd && cr.slot_off[t.a as usize] < 4096 {
                self.folded[i] = true;
                continue;
            }
            // Sink `O_SYMADDR` when every use lies in a single later block at <= loop depth.
            if t.op == O_SYMADDR && use_blk[i] < nb as u32 && use_blk[i] as usize != db && blk_depth[use_blk[i] as usize] <= dd {
                self.folded[i] = true;
                continue;
            }
            // Single-use `O_ICMP` / `O_FCMP` / `conj` in the same block consumed directly by `O_BR`, `O_SELECT`, or parent `conj` / `join_part`.
            if (t.op == O_ICMP || t.op == O_FCMP || cr.lv.conj[i] != 0) && cr.lv.count[i] == 1 {
                let blk_i = cr.lv.def_blk[i];
                let bk = b.blocks[blk_i as usize];
                for j in i as u32 + 1..bk.start + bk.len {
                    let u = b.insts[j as usize];
                    if u.op == O_BR && u.a == i as u32 || u.op == O_SELECT && u.a == i as u32 || cr.lv.conj[j as usize] != 0 && (u.a == i as u32 || u.b == i as u32) || cr.lv.join_part(
                        b,
                        j,
                    ) == i as u32 {
                        if t.op == O_FCMP && (t.aux == C_ONE || t.aux == C_UEQ) {
                            break;
                        }
                        self.folded[i] = true;
                        break;
                    }
                    if u.op == O_CALL || u.op == O_CALLIND || u.op == O_ASM {
                        break;
                    }
                }
            }
            // Multi-use `O_ICMP` / single-flag `O_FCMP` in the same block whose every use is a
            // direct condition consumer (`cr.lv.pfold[i]`) with no intervening call/asm/sys:
            // emit the comparison once at the first consumer and share live NZCV across the rest.
            if (t.op == O_ICMP || t.op == O_FCMP) && cr.lv.pfold[i] && cr.lv.count[i] >= 2 && use_blk[i] == cr.lv.def_blk[i] {
                let mut can_multi = !(t.op == O_FCMP && (t.aux == C_ONE || t.aux == C_UEQ));
                if t.op == O_ICMP && (t.a & (VPARAM | VFLAG)) == 0 {
                    if cr.lv.carry[t.a as usize] == lv::CARRY_JOIN || cr.lv.pfold[t.a as usize] && b.insts[t.a as usize].op == O_VOP {
                        can_multi = false;
                    }
                }
                if can_multi {
                    let blk_i = cr.lv.def_blk[i];
                    let bk = b.blocks[blk_i as usize];
                    let mut seen: u32 = 0;
                    for j in i as u32 + 1..bk.start + bk.len {
                        let u = b.insts[j as usize];
                        if (u.op == O_BR || u.op == O_SELECT) && u.a == i as u32 {
                            seen += 1;
                            if seen == cr.lv.count[i] {
                                break;
                            }
                            continue;
                        }
                        if u.op == O_CALL || u.op == O_CALLIND || u.op == O_ASM || u.op == O_SYS {
                            can_multi = false;
                            break;
                        }
                    }
                    if can_multi && seen == cr.lv.count[i] {
                        self.folded[i] = true;
                    }
                }
            }
        }
        // Fold single-use `CARRY_JOIN` directly into a following `O_BR`/`O_SELECT` or folded `O_ICMP eq/ne 0`
        // when no intervening instruction can clobber NZCV flags.
        for i in 0..ni {
            if cr.lv.carry[i] != lv::CARRY_JOIN || cr.lv.count[i] != 1 {
                continue;
            }
            let blk_i = cr.lv.def_blk[i];
            let bk = b.blocks[blk_i as usize];
            for j in i as u32 + 1..bk.start + bk.len {
                let u = b.insts[j as usize];
                if (u.op == O_BR || u.op == O_SELECT) && u.a == i as u32 {
                    self.folded[i] = true;
                    break;
                }
                let mut kv: u64 = 1;
                if u.op == O_ICMP && self.folded[j as usize] && cr.lv.count[j as usize] == 1 && (u.aux == C_EQ || u.aux == C_NE) && u.a == i as u32 && cr.const_of(
                    u.b,
                    &mut kv,
                ) && (kv & mask_of(type_bits(cr.vt(u.a), 8))) == 0 {
                    self.folded[i] = true;
                    break;
                }
                if u.op != O_ICONST && u.op != O_FCONST && u.op != O_WCONST && u.op != O_SLOTADDR && u.op != O_LOAD && u.op != O_STORE && u.op != O_PTRADD {
                    break;
                }
            }
        }
    }

    fn lower_block(self: &mut Self, cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, lir_blk: u32, mblk: u32) bool {
        let b = cr.b();
        let bk = b.blocks[lir_blk as usize];
        self.cur_mblk = mblk;
        self.in_warm = (mf.blocks[mblk as usize].flags & m::MBF_AFTER) == 0;
        self.ret_part_vreg = [m::NO_REG; 4];
        self.pv = VNONE;
        self.pa = VNONE;
        self.live_cmp = NONE;
        let lo = mf.insts.len() as u32;
        mf.blocks.index_mut(mblk as usize).lo = lo;

        if lir_blk == 0 && !self.entry_has_preds {
            self.lower_entry(cr, cfg, mf);
        }

        let mut i = bk.start;
        let end = bk.start + bk.len;
        while i < end {
            if i as usize < b.locs.len() {
                self.cur_line = b.locs[i as usize];
            } else {
                self.cur_line = 0;
            }
            let t = b.insts[i as usize];
            if self.folded[i as usize] {
                i += 1;
                continue;
            }
            let ck = cr.lv.carry[i as usize];
            if ck == lv::CARRY_PART {
                i += 1;
                continue;
            }
            if ck == lv::CARRY_ADC || ck == lv::CARRY_ADCS {
                self.lower_carry_adc(cr, cfg, mf, i, t);
                i += 1;
                continue;
            }
            if ck == lv::CARRY_JOIN {
                let (l, eq) = lv::join_link(b, i);
                let sub = b.insts[l as usize].op == O_SUBO;
                let dst = self.ensure_vreg(mf, i, t.ty);
                let cc = if sub != eq {
                    a::LO
                } else {
                    a::HS
                };
                self.emit_raw(mf, a::cset(false, 0, cc), m::RAW_RD, dst, m::NO_REG, m::NO_REG, m::NO_REG, m::AIF_RFLAGS);
                self.clean[i as usize] = true;
                i += 1;
                continue;
            }
            let op = t.op;
            switch op {
                ir::O_ICONST => {
                    if t.ty == T_I128 {
                        let lo_val = t.b as u64 << 32 | t.a as u64;
                        let hi_val = if lo_val as i64 < 0 {
                            ~0u64
                        } else {
                            0u64
                        };
                        let (dlo, dhi) = self.ensure_i128(mf, i);
                        self.emit_movi(mf, dlo, lo_val, true, true);
                        self.emit_movi(mf, dhi, hi_val, true, true);
                    } else {
                        let d = self.ensure_vreg(mf, i, t.ty);
                        let u = t.b as u64 << 32 | t.a as u64;
                        let sf = type_bytes(t.ty, 8) == 8;
                        self.emit_movi(mf, d, u & mask_of(type_bits(t.ty, 8)), sf, true);
                        self.clean[i as usize] = true;
                    }
                },
                ir::O_FCONST => {
                    let d = self.ensure_vreg(mf, i, t.ty);
                    let u = t.b as u64 << 32 | t.a as u64;
                    self.emit_fmovi(mf, d, u, 0, type_bytes(t.ty, 8) as u8, true);
                },
                ir::O_WCONST => {
                    self.lower_wconst(cr, mf, i, t);
                },
                ir::O_SLOTADDR => {
                    let d = self.ensure_vreg(mf, i, T_PTR);
                    let off = cr.slot_off[t.a as usize] as i32;
                    self.emit_adroff(mf, d, m::MEM_SP_SLOT, off, true);
                },
                ir::O_SYMADDR => {
                    let d = self.ensure_vreg(mf, i, T_PTR);
                    self.emit_symaddr_into(cr, cfg, mf, d, t.a, t.b as i32);
                },
                ir::O_ADD | ir::O_SUB | ir::O_MUL | ir::O_SDIV | ir::O_UDIV | ir::O_SREM | ir::O_UREM | ir::O_AND | ir::O_OR | ir::O_XOR | ir::O_SHL | ir::O_LSHR | ir::O_ASHR | ir::O_MULHU | ir::O_MULHS => {
                    if is_vec(t.ty) {
                        self.lower_vec_arith(cr, cfg, mf, i, t);
                    } else {
                        let before_n = mf.insts.len();
                        self.lower_int_bin(cr, cfg, mf, i, t);
                        if type_bits(t.ty, 8) == 32 && mf.insts.len() > before_n {
                            let last = mf.insts[mf.insts.len() - 1];
                            if (last.fl & m::AIF_64) == 0 && !(last.op == m::AI_COPY && (last.sz == 8 || (last.fl & m::AIF_NO_COALESCE) == 0)) {
                                self.clean[i as usize] = true;
                            }
                        }
                    }
                },
                ir::O_NEG | ir::O_NOT => {
                    if is_vec(t.ty) {
                        self.lower_vec_arith(cr, cfg, mf, i, t);
                    } else {
                        let before_n = mf.insts.len();
                        self.lower_int_un(cr, cfg, mf, i, t);
                        if type_bits(t.ty, 8) == 32 && mf.insts.len() > before_n {
                            let last = mf.insts[mf.insts.len() - 1];
                            if (last.fl & m::AIF_64) == 0 && !(last.op == m::AI_COPY && (last.sz == 8 || (last.fl & m::AIF_NO_COALESCE) == 0)) {
                                self.clean[i as usize] = true;
                            }
                        }
                    }
                },
                ir::O_CLZ | ir::O_CTZ | ir::O_POPCNT | ir::O_BSWAP | ir::O_BITREV => {
                    let before_n = mf.insts.len();
                    self.lower_int_un(cr, cfg, mf, i, t);
                    if type_bits(t.ty, 8) == 32 && mf.insts.len() > before_n {
                        let last = mf.insts[mf.insts.len() - 1];
                        if (last.fl & m::AIF_64) == 0 && !(last.op == m::AI_COPY && (last.sz == 8 || (last.fl & m::AIF_NO_COALESCE) == 0)) {
                            self.clean[i as usize] = true;
                        }
                    }
                },
                ir::O_ADDO | ir::O_SUBO | ir::O_MULO => {
                    self.lower_ovf(cr, cfg, mf, i, t);
                },
                ir::O_FADD | ir::O_FSUB | ir::O_FMUL | ir::O_FDIV | ir::O_FNEG | ir::O_FSQRT | ir::O_FMA => {
                    if is_vec(t.ty) {
                        self.lower_vec_arith(cr, cfg, mf, i, t);
                    } else {
                        self.lower_fp_op(cr, cfg, mf, i, t);
                    }
                },
                ir::O_HTOF | ir::O_FTOH => {
                    self.lower_half_conv(cr, cfg, mf, i, t);
                },
                ir::O_SEXT | ir::O_ZEXT | ir::O_TRUNC | ir::O_FPEXT | ir::O_FPTRUNC | ir::O_FPTOSI | ir::O_FPTOUI | ir::O_SITOFP | ir::O_UITOFP | ir::O_BITCAST | ir::O_PTRTOINT | ir::O_INTTOPTR => {
                    self.lower_conv(cr, cfg, mf, i, t);
                },
                ir::O_PTRADD => {
                    self.lower_ptradd(cr, cfg, mf, i, t);
                },
                ir::O_LOAD => {
                    self.lower_load(cr, cfg, mf, i, t);
                },
                ir::O_STORE => {
                    i += self.lower_store(cr, cfg, mf, bk, i, t);
                },
                ir::O_MEMCPY | ir::O_MEMSET => {
                    self.lower_memcpy_memset(cr, cfg, mf, i, t);
                    self.pv = VNONE;
                    self.pa = VNONE;
                },
                ir::O_ALOAD | ir::O_ASTORE | ir::O_ARMW | ir::O_ACAS | ir::O_FENCE => {
                    self.lower_atomic(cr, cfg, mf, i, t);
                },
                ir::O_ICMP => {
                    self.lower_icmp(cr, cfg, mf, i, t);
                },
                ir::O_FCMP => {
                    self.lower_fcmp(cr, cfg, mf, i, t);
                },
                ir::O_SELECT => {
                    let before_n = mf.insts.len();
                    self.lower_select(cr, cfg, mf, i, t);
                    if !is_vec(t.ty) && !is_float(t.ty) && type_bits(t.ty, 8) == 32 && mf.insts.len() > before_n {
                        let last = mf.insts[mf.insts.len() - 1];
                        if (last.fl & m::AIF_64) == 0 && !(last.op == m::AI_COPY && (last.sz == 8 || (last.fl & m::AIF_NO_COALESCE) == 0)) {
                            self.clean[i as usize] = true;
                        }
                    }
                },
                ir::O_CALL | ir::O_CALLIND => {
                    let is_both_tick = op == O_CALL && cr.tick[i as usize] == place::TK_BOTH;
                    if !self.lower_call(cr, cfg, mf, lir_blk, bk, i, t) {
                        return false;
                    }
                    self.pv = VNONE;
                    self.pa = VNONE;
                    if is_both_tick {
                        i += 1;
                    }
                },
                ir::O_RET => {
                    self.lower_ret(cr, cfg, mf, i, t);
                },
                ir::O_JMP => {
                    self.lower_jmp(cr, cfg, mf, t);
                },
                ir::O_BR => {
                    self.lower_br(cr, cfg, mf, t);
                },
                ir::O_SWITCH => {
                    self.lower_switch(cr, cfg, mf, t);
                },
                ir::O_PANIC => {
                    self.lower_panic(cr, cfg, mf, t);
                },
                ir::O_UNREACHABLE => {
                    let mut omit = false;
                    if i > bk.start {
                        let prev = b.insts[i as usize - 1];
                        if prev.op == O_CALL && cr.intrinsic(prev.a).len() == 0 || prev.op == O_CALLIND {
                            omit = true;
                        }
                    }
                    if !omit {
                        self.push_ins(mf, m::minit(m::AI_TRAP, 8));
                    }
                    mf.blocks.index_mut(self.cur_mblk as usize).succ0 = m::NONE_BLK;
                    mf.blocks.index_mut(self.cur_mblk as usize).succ1 = m::NONE_BLK;
                },
                ir::O_ASM => {
                    if !self.lower_asm(cr, cfg, mf, i, t) {
                        return false;
                    }
                    self.pv = VNONE;
                    self.pa = VNONE;
                },
                ir::O_SYS => {
                    if !self.lower_sys(cr, cfg, mf, i, t) {
                        return false;
                    }
                    self.pv = VNONE;
                    self.pa = VNONE;
                },
                ir::O_RETADDR => {
                    self.lower_retaddr(cr, mf, i);
                },
                ir::O_VASTART => {
                    self.lower_vastart(cr, cfg, mf, t);
                },
                ir::O_VAARG => {
                    self.lower_vaarg(cr, cfg, mf, i, t);
                },
                ir::O_VAEND => {},
                ir::O_SPLAT => {
                    self.lower_splat(cr, cfg, mf, i, t);
                },
                ir::O_VCMP => {
                    self.lower_vcmp(cr, cfg, mf, i, t);
                },
                ir::O_VSEL => {
                    self.lower_vsel(cr, cfg, mf, i, t);
                },
                ir::O_VUNZIP | ir::O_VZIPLO | ir::O_VZIPHI => {
                    self.lower_vunzip_vzip(cr, cfg, mf, i, t);
                },
                ir::O_VEXTRACT | ir::O_VINSERT => {
                    self.lower_vextract_vinsert(cr, cfg, mf, i, t);
                },
                ir::O_VMULW | ir::O_VSUMW | ir::O_VDOT => {
                    self.lower_vmulw_vsumw_vdot(cr, cfg, mf, i, t);
                },
                ir::O_VOP => {
                    self.lower_vop(cr, cfg, mf, i, t);
                },
                ir::O_SECRET | ir::O_PUBLIC => {
                    // Identity barrier: pass through value unchanged.
                    let ty = t.ty;
                    if ty == T_I128 {
                        let (alo, ahi) = self.val_i128(cr, mf, t.a);
                        let (dlo, dhi) = self.ensure_i128(mf, i);
                        self.emit_copy(mf, dlo, alo, false, 8);
                        self.emit_copy(mf, dhi, ahi, false, 8);
                    } else if is_mem_ty(ty) {
                        self.vslot[i as usize] = self.vslot[self.vx(t.a) as usize];
                    } else {
                        let d = self.ensure_vreg(mf, i, ty);
                        let s = self.val_reg(cr, cfg, mf, t.a);
                        self.emit_copy(
                            mf,
                            d,
                            s,
                            is_fp_ty(ty),
                            if in_vreg(ty) {
                                type_bytes(ty, 8) as u8
                            } else {
                                8u8
                            },
                        );
                    }
                },
                ir::O_ASSUME => {},
                _ => {
                    cr.err.format_into("a64vmir_isel: unhandled LIR op {}", op);
                    return false;
                },
            }
            i += 1;
        }
        mf.blocks.index_mut(mblk as usize).hi = mf.insts.len() as u32;
        return true;
    }
}

// ============================================================================
// Public Entry Points: `lower`, `pre_ra_opt`, `build_ra_func`
// ============================================================================

/// Check whether an `L_REG` aggregate return slot (`ret_v`) is initialized exclusively by small
/// constant `O_MEMSET`s covering all return parts (optionally followed by direct `part_store`s)
/// immediately before `O_RET`, so the return can be materialized directly into return registers.
fn check_ret_direct_memset(cr: &mut place::Core) bool {
    let b = cr.b();
    let ni = b.insts.len();
    let rt = b.pool[b.sig as usize + 2];
    let rl = cr.self_lay.ret;
    if rl.kind != ab::L_REG || (rt & AGG) == 0 || rl.n == 0 || rl.n > 4 {
        return false;
    }
    let pv = VPARAM | b.blocks[0].param_start + b.pool[b.sig as usize];
    fill(&mut cr.rstore, ni, 0);
    let mut any_memset = false;
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        let end = bk.start + bk.len - 1;
        let ends_ret = b.insts[end as usize].op == O_RET;
        let mut saw_write = false;
        let mut saw_memset = false;
        for i in bk.start..end + 1 {
            let t = b.insts[i as usize];
            lv::each_use(b, t, &mut cr.uses);
            let mut reads = false;
            for q in 0..cr.uses.len() {
                reads = reads || cr.lv.seen(cr.uses[q]) == pv;
            }
            if !reads {
                continue;
            }
            if i == end && t.op == O_RET {
                continue;
            }
            if !ends_ret || i == end {
                fill(&mut cr.rstore, ni, 0);
                return false;
            }
            if t.op == O_MEMSET && t.a == pv && t.b != pv && t.c != pv && (t.aux & MEM_VOLATILE) == 0 {
                let mut bv: u64 = 0;
                let mut msz: u64 = 0;
                if cr.const_of(t.b, &mut bv) && cr.const_of(t.c, &mut msz) && msz <= 32 {
                    let mut cov = true;
                    for pq in 0..rl.n as u32 {
                        let pa = cr.self_lay.parts[(rl.p0 + pq) as usize];
                        if pa.size > 16 || pa.off + pa.size as u32 > msz as u32 {
                            cov = false;
                            break;
                        }
                    }
                    if cov {
                        any_memset = true;
                        saw_write = true;
                        saw_memset = true;
                        continue;
                    }
                }
                fill(&mut cr.rstore, ni, 0);
                return false;
            }
            let ps = cr.part_store(t, pv, false);
            if ps != NONE {
                if saw_memset {
                    let pa = cr.self_lay.parts[(rl.p0 + ps) as usize];
                    if type_bytes(cr.vt(t.b), cr.ptr) != pa.size as u32 {
                        fill(&mut cr.rstore, ni, 0);
                        return false;
                    }
                }
                cr.rstore[i as usize] = ps + 1;
                saw_write = true;
                continue;
            }
            fill(&mut cr.rstore, ni, 0);
            return false;
        }
        if saw_write && !ends_ret {
            fill(&mut cr.rstore, ni, 0);
            return false;
        }
    }
    if !any_memset {
        fill(&mut cr.rstore, ni, 0);
        return false;
    }
    return true;
}

/// Lower the current LIR function in `cr` into virtual-register ARM64 MIR `mf`.
pub(package) fn lower(cr: &mut place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn) bool {
    mf.clear();
    let b = cr.b();
    let ni = b.insts.len() as u32;
    let np = b.params.len() as u32;
    let nb_lir = b.blocks.len() as u32;
    let nq = cr.lv.order.len();
    let mut isel = Isel::new(ni, np, nb_lir, b.slots.len());
    isel.has_ret_stores = cr.ret_stores(false);
    if !isel.has_ret_stores {
        isel.has_ret_stores = check_ret_direct_memset(cr);
    }
    cr.plan_clean_z(true);
    isel.entry_has_preds = cr.lv.pat.len() > 1 && cr.lv.pat[1] > cr.lv.pat[0];
    let blk_off: u32 = if isel.entry_has_preds {
        1u32
    } else {
        0u32
    };

    if isel.entry_has_preds {
        let f0 = if cr.lv.freq.len() > 0 {
            (cr.lv.freq[0] >> 10).min(0xFFFFFFFFu64).max(1) as u32
        } else {
            1u32
        };
        mf.blocks.push(
            m::MBlock { lo: 0, hi: 0, succ0: 1, succ1: m::NONE_BLK, freq: f0, loop_depth: 0, flags: 0, lir_blk: NONE },
        );
    }

    // Pre-create MIR blocks in `cr.lv.order` layout order (preserving exact `cr.lv.after` flags).
    for p in 0..nq {
        let lb = cr.lv.order[p];
        isel.blk_to_mir[lb as usize] = p as u32 + blk_off;
        let f64_w = if lb as usize < cr.lv.freq.len() {
            cr.lv.freq[lb as usize]
        } else {
            1u64
        };
        let freq = (f64_w >> 10).min(0xFFFFFFFFu64).max(1) as u32;
        let mut depth: u16 = 0;
        let mut lh = cr.lv.inner[lb as usize];
        for _ in 0..nb_lir {
            if lh == NONE {
                break;
            }
            depth += 1;
            lh = cr.lv.parent[lh as usize];
        }
        let mut fl: u16 = if cr.shrink && lb as usize < cr.lv.after.len() && cr.lv.after[lb as usize] {
            m::MBF_AFTER
        } else {
            0u16
        };
        if lb as usize < cr.lv.rare.len() && cr.lv.rare[lb as usize] {
            fl |= m::MBF_COLD;
        }
        mf.blocks.push(
            m::MBlock {
                lo: 0,
                hi: 0,
                succ0: m::NONE_BLK,
                succ1: m::NONE_BLK,
                freq: freq,
                loop_depth: depth,
                flags: fl,
                lir_blk: lb,
            },
        );
    }

    // Mark single-use foldable comparisons and dead leaves.
    isel.mark_folds(cr);

    // Pre-allocate vregs/slots for all non-entry block parameters so forward/backward edge copies see them.
    for p in 1..nq {
        let lb = cr.lv.order[p];
        let bk = b.blocks[lb as usize];
        for k in 0..bk.param_len {
            let px = ni + bk.param_start + k;
            let ty = b.params[(bk.param_start + k) as usize];
            if ty == T_I128 {
                let _ = isel.ensure_i128(mf, px);
            } else if is_mem_ty(ty) {
                let _ = isel.ensure_slot(cr, px, ty);
            } else {
                let _ = isel.ensure_vreg(mf, px, ty);
            }
        }
    }

    if isel.entry_has_preds {
        isel.cur_mblk = 0;
        isel.in_warm = true;
        mf.blocks.index_mut(0).lo = mf.insts.len() as u32;
        isel.lower_entry(cr, cfg, mf);
        mf.blocks.index_mut(0).hi = mf.insts.len() as u32;
    }

    // Lower each ordered block.
    for p in 0..nq {
        let lb = cr.lv.order[p];
        if !isel.lower_block(cr, cfg, mf, lb, p as u32 + blk_off) {
            return false;
        }
    }

    // Append deferred critical-edge / sparse-switch split blocks.
    for ei in 0..isel.edge_blks.len() {
        let lo = mf.insts.len() as u32;
        let eb = &isel.edge_blks[ei];
        for k in 0..eb.insts.len() {
            mf.insts.push(eb.insts[k]);
        }
        let hi = mf.insts.len() as u32;
        mf.blocks.push(
            m::MBlock {
                lo: lo,
                hi: hi,
                succ0: eb.succ0,
                succ1: eb.succ1,
                freq: eb.freq,
                loop_depth: eb.loop_depth,
                flags: eb.flags,
                lir_blk: NONE,
            },
        );
    }

    // When shrink-wrapping is active, reorder `mf.blocks` so all warm blocks (including warm
    // edge trampolines) precede all `MBF_AFTER` blocks, then split warm-defined vregs crossing
    // into `MBF_AFTER` so `after` blocks can freely allocate CSRs (`x19..x28`, `v8..v15`) while
    // warm blocks remain CSR- and spill-free.
    if cr.shrink {
        // Keep small pure exit blocks (`AI_RET`/`AI_TAILCALL`, no vreg defs) targeted by any warm
        // block in the warm region so `split_shrink_warm_after` clones an `after` copy for `after`
        // predecessors and the warm path exits/tail-calls with zero frame.
        let nb0 = mf.blocks.len();
        let mut warm_pred = Vector::<bool>::new();
        warm_pred.resize_default(nb0);
        for b_i in 0..nb0 {
            if (mf.blocks[b_i].flags & m::MBF_AFTER) != 0 {
                continue;
            }
            let s0 = mf.blocks[b_i].succ0 as usize;
            let s1 = mf.blocks[b_i].succ1 as usize;
            if s0 < nb0 {
                warm_pred[s0] = true;
            }
            if s1 < nb0 {
                warm_pred[s1] = true;
            }
        }
        for b_i in 1..nb0 {
            let bk = mf.blocks[b_i];
            if (bk.flags & m::MBF_AFTER) == 0 || !warm_pred[b_i] || bk.succ0 != m::NONE_BLK || bk.succ1 != m::NONE_BLK || bk.hi < bk.lo || bk.hi - bk.lo > 8 {
                continue;
            }
            let mut has_exit = false;
            let mut has_vdef = false;
            for ci in bk.lo as usize..bk.hi as usize {
                let cins = mf.insts[ci];
                if (cins.fl & m::AIF_DEAD) != 0 {
                    continue;
                }
                if m::is_vreg(cins.dst) && !(cins.op == m::AI_RAW && (cins.sub & m::RAW_NO_WR) != 0) || m::is_vreg(
                    cins.dst2,
                ) {
                    has_vdef = true;
                }
                if cins.op == m::AI_RET || cins.op == m::AI_TAILCALL {
                    has_exit = true;
                }
            }
            if has_exit && !has_vdef {
                mf.blocks.index_mut(b_i).flags &= ~m::MBF_AFTER;
            }
        }
        partition_shrink_blocks(mf);
        split_shrink_warm_after(mf);
        partition_shrink_noret(mf);
    }

    // Populate `vreg_no_csr` for:
    // 1. 128-bit vector vregs when the function has calls (AAPCS64 `v8..v15` only preserve low 64 bits!).
    // 2. Warm-region vregs when shrink-wrapping is active (`cr.shrink`) AND exact warm-region CFG
    //    register pressure fits in caller-saved registers without forcing hot-loop spills.
    let nv = mf.nvregs as usize;
    if nv > 0 {
        if mf.has_call {
            for v in 0..nv {
                if mf.vreg_fp[v] && mf.vreg_size[v] == 16 {
                    mf.vreg_no_csr[v] = true;
                }
            }
        }
        if cr.shrink && warm_pressure_fits(mf, cfg) {
            for bi in 0..mf.blocks.len() {
                let bk = mf.blocks[bi];
                if (bk.flags & m::MBF_AFTER) != 0 {
                    continue;
                }
                for ii in bk.lo as usize..bk.hi as usize {
                    let ins = mf.insts[ii];
                    if (ins.fl & m::AIF_DEAD) != 0 {
                        continue;
                    }
                    if m::is_vreg(ins.dst) {
                        mf.vreg_no_csr[(ins.dst - m::VREG_BASE) as usize] = true;
                    }
                    if m::is_vreg(ins.dst2) {
                        mf.vreg_no_csr[(ins.dst2 - m::VREG_BASE) as usize] = true;
                    }
                    if m::is_vreg(ins.src0) {
                        mf.vreg_no_csr[(ins.src0 - m::VREG_BASE) as usize] = true;
                    }
                    if m::is_vreg(ins.src1) {
                        mf.vreg_no_csr[(ins.src1 - m::VREG_BASE) as usize] = true;
                    }
                    if m::is_vreg(ins.src2) {
                        mf.vreg_no_csr[(ins.src2 - m::VREG_BASE) as usize] = true;
                    }
                    if m::is_vreg(ins.base) {
                        mf.vreg_no_csr[(ins.base - m::VREG_BASE) as usize] = true;
                    }
                    if m::is_vreg(ins.idx) {
                        mf.vreg_no_csr[(ins.idx - m::VREG_BASE) as usize] = true;
                    }
                }
            }
        }
    }
    return true;
}

// Compute exact CFG backward liveness and per-instruction GP/FP live counts over warm blocks
// (`!MBF_AFTER`) to decide whether banning CSRs in warm code (`vreg_no_csr`) fits in caller-saved
// registers without spilling loop-invariant pointers/lengths/accumulators.
fn warm_pressure_fits(mf: &m::MirFn, cfg: &m::MirCfg) bool {
    let nb = mf.blocks.len();
    let nv = mf.nvregs as usize;
    if nb < 2 || nv == 0 {
        return true;
    }
    let mut first_after: usize = nb;
    for b in 0..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) != 0 {
            first_after = b;
            break;
        }
    }
    if first_after == 0 || first_after >= nb {
        return true;
    }
    let mut warm_has_loop = false;
    let mut in_warm = Vector::<bool>::new();
    fill(&mut in_warm, nv, false);
    for b in 0..first_after {
        let bk = mf.blocks[b];
        if bk.loop_depth > 0 {
            warm_has_loop = true;
        }
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            let ops: [u32; 7] = [ins.dst, ins.dst2, ins.src0, ins.src1, ins.src2, ins.base, ins.idx];
            for k in 0..7usize {
                if m::is_vreg(ops[k]) {
                    let v = (ops[k] - m::VREG_BASE) as usize;
                    if v < nv {
                        in_warm[v] = true;
                    }
                }
            }
        }
    }
    let mut track_id = Vector::<u32>::new();
    fill(&mut track_id, nv, m::NO_REG);
    let mut track_fp = Vector::<bool>::new();
    for v in 0..nv {
        if in_warm[v] && !mf.vreg_remat[v] {
            track_id[v] = track_fp.len() as u32;
            track_fp.push(mf.vreg_fp[v]);
        }
    }
    let nt = track_fp.len();
    if nt == 0 {
        return true;
    }
    let max_gp: i32 = if cfg.elf && !cfg.apple {
        if warm_has_loop {
            13
        } else {
            14
        }
    } else if warm_has_loop {
        12
    } else {
        13
    };
    let max_fp: i32 = if warm_has_loop {
        20
    } else {
        22
    };
    let words = (nt + 63) / 64;
    if nb * words > 16384 {
        return false;
    }
    let mut blk_jtbl = Vector::<u32>::new();
    fill(&mut blk_jtbl, nb, m::NONE_BLK);
    for b in 0..nb {
        let bk = mf.blocks[b];
        let mut bi = bk.hi as usize;
        while bi > bk.lo as usize {
            bi -= 1;
            let ins = mf.insts[bi];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::AI_JTBL && ins.imm_idx as usize < mf.jtbls.len() {
                blk_jtbl[b] = ins.imm_idx;
            }
            break;
        }
    }
    let mut use_bv = Vector::<u64>::new();
    let mut def_bv = Vector::<u64>::new();
    let mut in_bv = Vector::<u64>::new();
    fill(&mut use_bv, nb * words, 0u64);
    fill(&mut def_bv, nb * words, 0u64);
    fill(&mut in_bv, nb * words, 0u64);
    for b in 0..nb {
        let bk = mf.blocks[b];
        let base = b * words;
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            let rds: [u32; 5] = [ins.src0, ins.src1, ins.src2, ins.base, ins.idx];
            for k in 0..5usize {
                if m::is_vreg(rds[k]) {
                    let tid = track_id[(rds[k] - m::VREG_BASE) as usize];
                    if tid != m::NO_REG {
                        let w = (tid / 64) as usize;
                        let mbit = 1u64 << (tid & 63) as u64;
                        if (def_bv[base + w] & mbit) == 0 {
                            use_bv[base + w] |= mbit;
                        }
                    }
                }
            }
            if m::is_vreg(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
                let tid = track_id[(ins.dst - m::VREG_BASE) as usize];
                if tid != m::NO_REG {
                    def_bv[base + (tid / 64) as usize] |= 1u64 << (tid & 63) as u64;
                }
            }
            if m::is_vreg(ins.dst2) {
                let tid = track_id[(ins.dst2 - m::VREG_BASE) as usize];
                if tid != m::NO_REG {
                    def_bv[base + (tid / 64) as usize] |= 1u64 << (tid & 63) as u64;
                }
            }
        }
        for w in 0..words {
            in_bv[base + w] = use_bv[base + w];
        }
    }
    for _iter in 0..nb + 2 {
        let mut chg = false;
        let mut b = nb;
        while b > 0 {
            b -= 1;
            let base = b * words;
            let s0 = mf.blocks[b].succ0;
            let s1 = mf.blocks[b].succ1;
            let jt_idx = blk_jtbl[b];
            for w in 0..words {
                let mut out_w: u64 = 0;
                if s0 != m::NONE_BLK && s0 as usize < nb {
                    out_w |= in_bv[s0 as usize * words + w];
                }
                if s1 != m::NONE_BLK && s1 as usize < nb {
                    out_w |= in_bv[s1 as usize * words + w];
                }
                if jt_idx != m::NONE_BLK {
                    let jt = mf.jtbls[jt_idx as usize];
                    if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nb {
                        out_w |= in_bv[jt.def_blk as usize * words + w];
                    }
                    for k in jt.tgt_off..jt.tgt_off + jt.tgt_len {
                        let t = mf.jt_targets[k as usize] as usize;
                        if t < nb {
                            out_w |= in_bv[t * words + w];
                        }
                    }
                }
                let ni_w = use_bv[base + w] | out_w & ~def_bv[base + w];
                if ni_w != in_bv[base + w] {
                    in_bv[base + w] = ni_w;
                    chg = true;
                }
            }
        }
        if !chg {
            break;
        }
    }
    let mut cur_bv = Vector::<u64>::new();
    fill(&mut cur_bv, words, 0u64);
    for b in 0..first_after {
        let bk = mf.blocks[b];
        let s0 = bk.succ0;
        let s1 = bk.succ1;
        let jt_idx = blk_jtbl[b];
        for w in 0..words {
            let mut out_w: u64 = 0;
            if s0 != m::NONE_BLK && s0 as usize < nb {
                out_w |= in_bv[s0 as usize * words + w];
            }
            if s1 != m::NONE_BLK && s1 as usize < nb {
                out_w |= in_bv[s1 as usize * words + w];
            }
            if jt_idx != m::NONE_BLK {
                let jt = mf.jtbls[jt_idx as usize];
                if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nb {
                    out_w |= in_bv[jt.def_blk as usize * words + w];
                }
                for k in jt.tgt_off..jt.tgt_off + jt.tgt_len {
                    let t = mf.jt_targets[k as usize] as usize;
                    if t < nb {
                        out_w |= in_bv[t * words + w];
                    }
                }
            }
            cur_bv[w] = out_w;
        }
        let mut cur_gp: i32 = 0;
        let mut cur_fp: i32 = 0;
        for ti in 0..nt {
            if (cur_bv[ti / 64] >> (ti & 63) as u64 & 1u64) != 0 {
                if track_fp[ti] {
                    cur_fp += 1;
                } else {
                    cur_gp += 1;
                }
            }
        }
        if cur_gp > max_gp || cur_fp > max_fp {
            return false;
        }
        let mut i = bk.hi as usize;
        while i > bk.lo as usize {
            i -= 1;
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            let d1 = if m::is_vreg(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
                track_id[(ins.dst - m::VREG_BASE) as usize]
            } else {
                m::NO_REG
            };
            let d2 = if m::is_vreg(ins.dst2) {
                track_id[(ins.dst2 - m::VREG_BASE) as usize]
            } else {
                m::NO_REG
            };
            let ds: [u32; 2] = [d1, d2];
            for dk in 0..2usize {
                let tid = ds[dk];
                if tid != m::NO_REG {
                    let w = (tid / 64) as usize;
                    let mbit = 1u64 << (tid & 63) as u64;
                    if (cur_bv[w] & mbit) == 0 {
                        cur_bv[w] |= mbit;
                        if track_fp[tid as usize] {
                            cur_fp += 1;
                        } else {
                            cur_gp += 1;
                        }
                    }
                }
            }
            if cur_gp > max_gp || cur_fp > max_fp {
                return false;
            }
            let is_ec = (ins.fl & m::AIF_EARLY_CLOB) != 0;
            if !is_ec {
                for dk in 0..2usize {
                    let tid = ds[dk];
                    if tid != m::NO_REG {
                        let w = (tid / 64) as usize;
                        let mbit = 1u64 << (tid & 63) as u64;
                        if (cur_bv[w] & mbit) != 0 {
                            cur_bv[w] &= ~mbit;
                            if track_fp[tid as usize] {
                                cur_fp -= 1;
                            } else {
                                cur_gp -= 1;
                            }
                        }
                    }
                }
            }
            let rds: [u32; 5] = [ins.src0, ins.src1, ins.src2, ins.base, ins.idx];
            for rk in 0..5usize {
                if m::is_vreg(rds[rk]) {
                    let tid = track_id[(rds[rk] - m::VREG_BASE) as usize];
                    if tid != m::NO_REG {
                        let w = (tid / 64) as usize;
                        let mbit = 1u64 << (tid & 63) as u64;
                        if (cur_bv[w] & mbit) == 0 {
                            cur_bv[w] |= mbit;
                            if track_fp[tid as usize] {
                                cur_fp += 1;
                            } else {
                                cur_gp += 1;
                            }
                        }
                    }
                }
            }
            if cur_gp > max_gp || cur_fp > max_fp {
                return false;
            }
            if is_ec {
                for dk in 0..2usize {
                    let tid = ds[dk];
                    if tid != m::NO_REG {
                        let w = (tid / 64) as usize;
                        let mbit = 1u64 << (tid & 63) as u64;
                        if (cur_bv[w] & mbit) != 0 {
                            cur_bv[w] &= ~mbit;
                            if track_fp[tid as usize] {
                                cur_fp -= 1;
                            } else {
                                cur_gp -= 1;
                            }
                        }
                    }
                }
            }
        }
    }
    return true;
}

// Move warm-only pure `noreturn` panic/trap blocks in `MBF_AFTER` to the tail of `mf.blocks`
// so `a64gen::finish_in` can emit them with minimal frame setup (zero CSR saves).
fn partition_shrink_noret(mf: &mut m::MirFn) {
    let nb = mf.blocks.len();
    if nb < 2 {
        return;
    }
    let mut first_after: usize = nb;
    for b in 0..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) != 0 {
            first_after = b;
            break;
        }
    }
    if first_after == 0 || first_after >= nb {
        return;
    }
    for b in first_after..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) == 0 {
            return;
        }
    }
    let mut has_warm_pred = Vector::<bool>::new();
    let mut has_after_pred = Vector::<bool>::new();
    let mut has_jtbl_tgt = Vector::<bool>::new();
    fill(&mut has_warm_pred, nb, false);
    fill(&mut has_after_pred, nb, false);
    fill(&mut has_jtbl_tgt, nb, false);
    for b in 0..nb {
        let bk = mf.blocks[b];
        let is_a = b >= first_after;
        let s0 = bk.succ0 as usize;
        let s1 = bk.succ1 as usize;
        if s0 < nb {
            if is_a {
                has_after_pred[s0] = true;
            } else {
                has_warm_pred[s0] = true;
            }
        }
        if s1 < nb {
            if is_a {
                has_after_pred[s1] = true;
            } else {
                has_warm_pred[s1] = true;
            }
        }
    }
    for q in 0..mf.jtbls.len() {
        let jt = mf.jtbls[q];
        if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nb {
            has_jtbl_tgt[jt.def_blk as usize] = true;
        }
        for k in jt.tgt_off..jt.tgt_off + jt.tgt_len {
            let t = mf.jt_targets[k as usize] as usize;
            if t < nb {
                has_jtbl_tgt[t] = true;
            }
        }
    }
    let mut is_noret_blk = Vector::<bool>::new();
    fill(&mut is_noret_blk, nb, false);
    let mut n_noret: usize = 0;
    for b in first_after..nb {
        let bk = mf.blocks[b];
        if !has_warm_pred[b] || has_after_pred[b] || has_jtbl_tgt[b] || bk.succ0 != m::NONE_BLK || bk.succ1 != m::NONE_BLK {
            continue;
        }
        let mut ok = true;
        let mut n_calls: u32 = 0;
        let mut saw_call = false;
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if saw_call {
                ok = false;
                break;
            }
            if ins.op == m::AI_CALL {
                if ins.imm_idx as usize >= mf.calls.len() {
                    ok = false;
                    break;
                }
                let mc = mf.calls[ins.imm_idx as usize];
                if !mc.is_noret || mc.is_indirect {
                    ok = false;
                    break;
                }
                n_calls += 1;
                saw_call = true;
                continue;
            }
            if (ins.fl & m::AIF_FP) != 0 || m::is_vreg(ins.dst) || m::is_vreg(ins.dst2) || m::is_vreg(ins.src0) || m::is_vreg(
                ins.src1,
            ) || m::is_vreg(ins.src2) || m::is_vreg(ins.base) || m::is_vreg(ins.idx) {
                ok = false;
                break;
            }
            let pure_setup = ins.op == m::AI_MOVI || ins.op == m::AI_SYMADDR && ins.sub != m::SYM_TLV_MACHO && ins.sub != m::SYM_TLSDESC_ELF;
            if !pure_setup || ins.dst >= 16 {
                ok = false;
                break;
            }
        }
        if ok && n_calls == 1 {
            is_noret_blk[b] = true;
            n_noret += 1;
        }
    }
    if n_noret == 0 {
        return;
    }
    let mut need_reorder = false;
    let mut seen_noret = false;
    for b in first_after..nb {
        if is_noret_blk[b] {
            seen_noret = true;
        } else if seen_noret {
            need_reorder = true;
            break;
        }
    }
    if !need_reorder {
        return;
    }
    let mut order = Vector::<u32>::with_capacity(nb);
    let mut remap = Vector::<u32>::new();
    fill(&mut remap, nb, m::NONE_BLK);
    for b in 0..first_after {
        remap[b] = order.len() as u32;
        order.push(b as u32);
    }
    for b in first_after..nb {
        if !is_noret_blk[b] {
            remap[b] = order.len() as u32;
            order.push(b as u32);
        }
    }
    for b in first_after..nb {
        if is_noret_blk[b] {
            remap[b] = order.len() as u32;
            order.push(b as u32);
        }
    }
    let mut new_blocks = Vector::<m::MBlock>::with_capacity(nb);
    let mut new_insts = Vector::<m::MInst>::with_capacity(mf.insts.len() + 8);
    for ni in 0..nb {
        let ob = mf.blocks[order[ni] as usize];
        let lo = new_insts.len() as u32;
        let mut last_op: u8 = m::AI_NOP;
        for i in ob.lo as usize..ob.hi as usize {
            let mut ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) == 0 {
                last_op = ins.op;
                if (ins.op == m::AI_JMP || ins.op == m::AI_BCC || ins.op == m::AI_CBZ || ins.op == m::AI_TBZ) && ins.disp >= 0 && ins.disp as usize < nb {
                    ins.disp = remap[ins.disp as usize] as i32;
                }
            }
            new_insts.push(ins);
        }
        let s0 = if ob.succ0 as usize < nb {
            remap[ob.succ0 as usize]
        } else {
            ob.succ0
        };
        let s1 = if ob.succ1 as usize < nb {
            remap[ob.succ1 as usize]
        } else {
            ob.succ1
        };
        if s0 != m::NONE_BLK && s0 != (ni + 1) as u32 && last_op != m::AI_JMP && last_op != m::AI_RET && last_op != m::AI_TAILCALL && last_op != m::AI_TRAP && last_op != m::AI_JTBL {
            let mut jmp = m::minit(m::AI_JMP, 0);
            jmp.disp = s0 as i32;
            new_insts.push(jmp);
        }
        let hi = new_insts.len() as u32;
        new_blocks.push(
            m::MBlock {
                lo: lo,
                hi: hi,
                succ0: s0,
                succ1: s1,
                lir_blk: ob.lir_blk,
                freq: ob.freq,
                loop_depth: ob.loop_depth,
                flags: ob.flags,
            },
        );
    }
    for q in 0..mf.jtbls.len() {
        let jt = mf.jtbls[q];
        if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nb {
            mf.jtbls.index_mut(q).def_blk = remap[jt.def_blk as usize];
        }
        for k in jt.tgt_off..jt.tgt_off + jt.tgt_len {
            let t = mf.jt_targets[k as usize] as usize;
            if t < nb {
                mf.jt_targets[k as usize] = remap[t];
            }
        }
    }
    mf.blocks = new_blocks;
    mf.insts = new_insts;
    rebuild_vreg_defs(mf);
}

const fn rebuild_vreg_defs(mf: &mut m::MirFn) {
    let nv = mf.nvregs as usize;
    for v in 0..nv {
        mf.vreg_def[v] = m::NO_REG;
    }
    for i in 0..mf.insts.len() {
        let ins = mf.insts[i];
        if (ins.fl & m::AIF_DEAD) != 0 {
            continue;
        }
        if m::is_vreg(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
            let v = (ins.dst - m::VREG_BASE) as usize;
            if v < nv && mf.vreg_def[v] == m::NO_REG {
                mf.vreg_def[v] = i as u32;
            }
        }
        if m::is_vreg(ins.dst2) {
            let v = (ins.dst2 - m::VREG_BASE) as usize;
            if v < nv && mf.vreg_def[v] == m::NO_REG {
                mf.vreg_def[v] = i as u32;
            }
        }
    }
}

fn partition_shrink_blocks(mf: &mut m::MirFn) {
    let nb = mf.blocks.len();
    let mut seen_after = false;
    let mut need_reorder = false;
    for b in 0..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) != 0 {
            seen_after = true;
        } else if seen_after {
            need_reorder = true;
            break;
        }
    }
    if !need_reorder {
        return;
    }
    let mut order = Vector::<u32>::with_capacity(nb);
    let mut remap = Vector::<u32>::new();
    fill(&mut remap, nb, m::NONE_BLK);
    for b in 0..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) == 0 {
            remap[b] = order.len() as u32;
            order.push(b as u32);
        }
    }
    for b in 0..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) != 0 {
            remap[b] = order.len() as u32;
            order.push(b as u32);
        }
    }
    let mut new_blocks = Vector::<m::MBlock>::with_capacity(nb);
    let mut new_insts = Vector::<m::MInst>::with_capacity(mf.insts.len());
    for ni in 0..nb {
        let ob = mf.blocks[order[ni] as usize];
        let lo = new_insts.len() as u32;
        for i in ob.lo as usize..ob.hi as usize {
            let mut ins = mf.insts[i];
            if ins.op == m::AI_JMP || ins.op == m::AI_BCC || ins.op == m::AI_CBZ || ins.op == m::AI_TBZ {
                if ins.disp >= 0 && ins.disp as usize < nb {
                    ins.disp = remap[ins.disp as usize] as i32;
                }
            }
            new_insts.push(ins);
        }
        let hi = new_insts.len() as u32;
        let s0 = if ob.succ0 as usize < nb {
            remap[ob.succ0 as usize]
        } else {
            ob.succ0
        };
        let s1 = if ob.succ1 as usize < nb {
            remap[ob.succ1 as usize]
        } else {
            ob.succ1
        };
        new_blocks.push(
            m::MBlock {
                lo: lo,
                hi: hi,
                succ0: s0,
                succ1: s1,
                lir_blk: ob.lir_blk,
                freq: ob.freq,
                loop_depth: ob.loop_depth,
                flags: ob.flags,
            },
        );
    }
    for q in 0..mf.jtbls.len() {
        let d = mf.jtbls[q].def_blk;
        if d as usize < nb {
            mf.jtbls.index_mut(q).def_blk = remap[d as usize];
        }
    }
    for k in 0..mf.jt_targets.len() {
        let t = mf.jt_targets[k];
        if t as usize < nb {
            mf.jt_targets[k] = remap[t as usize];
        }
    }
    mf.blocks = new_blocks;
    mf.insts = new_insts;
    rebuild_vreg_defs(mf);
}

fn split_shrink_warm_after(mf: &mut m::MirFn) {
    let mut nb = mf.blocks.len();
    let mut nv = mf.nvregs as usize;
    if nb < 2 || nv == 0 {
        return;
    }
    let mut first_after: usize = nb;
    for b in 0..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) != 0 {
            first_after = b;
            break;
        }
    }
    if first_after == 0 || first_after >= nb {
        return;
    }
    let mut is_entry = Vector::<bool>::new();
    let mut has_after_pred = Vector::<bool>::new();
    fill(&mut is_entry, nb, false);
    fill(&mut has_after_pred, nb, false);
    // Clone small straight-line warm exit blocks (e.g. tail-call, return, or fast-push exit blocks
    // targeted from `after`) into `after` with fresh local vregs so `after` never jumps back into
    // warm code (keeping the warm path 100% frame-free and CSR-free while `after` uses CSRs).
    // When every `after` block is `MBF_COLD` (rare-only calls), keep the tighter no-vreg-def/8-inst
    // rule so rare calls use minimal caller-saved stack saves instead of duplicating exit blocks.
    let mut after_has_hot = false;
    for b in first_after..nb {
        if (mf.blocks[b].flags & m::MBF_COLD) == 0 {
            after_has_hot = true;
            break;
        }
    }
    let mut clone_of = Vector::<u32>::new();
    fill(&mut clone_of, first_after, m::NONE_BLK);
    let orig_nb = nb;
    let mut clone_abort = false;
    for b in first_after..orig_nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) == 0 {
            clone_abort = true;
            break;
        }
        let s0 = mf.blocks[b].succ0;
        let s1 = mf.blocks[b].succ1;
        let tgts: [u32; 2] = [s0, s1];
        for ti in 0..2usize {
            let t = tgts[ti];
            if t == m::NONE_BLK || t as usize >= first_after {
                continue;
            }
            if clone_of[t as usize] == m::NONE_BLK {
                let tbk = mf.blocks[t as usize];
                let max_clone: u32 = if after_has_hot {
                    24
                } else {
                    8
                };
                if tbk.succ0 != m::NONE_BLK || tbk.succ1 != m::NONE_BLK || tbk.hi < tbk.lo {
                    clone_abort = true;
                    break;
                }
                let mut can_clone = false;
                let mut pure_exit = true;
                let mut live_n: u32 = 0;
                for ci in tbk.lo as usize..tbk.hi as usize {
                    let cins = mf.insts[ci];
                    if (cins.fl & m::AIF_DEAD) != 0 {
                        continue;
                    }
                    live_n += 1;
                    if live_n > max_clone {
                        pure_exit = false;
                        break;
                    }
                    if !after_has_hot && (m::is_vreg(cins.dst) && !(cins.op == m::AI_RAW && (cins.sub & m::RAW_NO_WR) != 0) || m::is_vreg(
                        cins.dst2,
                    )) {
                        pure_exit = false;
                        break;
                    }
                    if cins.op == m::AI_RET || cins.op == m::AI_TAILCALL || cins.op == m::AI_TRAP {
                        can_clone = true;
                    } else if cins.op == m::AI_CALL || cins.op == m::AI_ASM || cins.op == m::AI_JTBL || cins.op == m::AI_JMP || cins.op == m::AI_BCC || cins.op == m::AI_CBZ || cins.op == m::AI_TBZ || cins.op >= m::AI_ATOMIC && cins.op <= m::AI_LD3 {
                        pure_exit = false;
                        break;
                    }
                }
                if !can_clone || !pure_exit {
                    clone_abort = true;
                    break;
                }
                let mut loc_from = Vector::<u32>::new();
                let mut loc_to = Vector::<u32>::new();
                let clo = mf.insts.len() as u32;
                for ci in tbk.lo as usize..tbk.hi as usize {
                    let mut cins = mf.insts[ci];
                    if (cins.fl & m::AIF_DEAD) == 0 {
                        let dst_is_read = cins.op == m::AI_RAW && (cins.sub & m::RAW_NO_WR) != 0;
                        let dst_is_rmw = (cins.fl & m::AIF_TIED) != 0 || cins.op == m::AI_RAW && (cins.sub & m::RAW_RD_TIED) != 0;
                        for li in 0..loc_from.len() {
                            let f = loc_from[li];
                            let r = loc_to[li];
                            if cins.src0 == f {
                                cins.src0 = r;
                            }
                            if cins.src1 == f {
                                cins.src1 = r;
                            }
                            if cins.src2 == f {
                                cins.src2 = r;
                            }
                            if cins.base == f {
                                cins.base = r;
                            }
                            if cins.idx == f {
                                cins.idx = r;
                            }
                            if dst_is_read && cins.dst == f {
                                cins.dst = r;
                            }
                        }
                        if !dst_is_read && m::is_vreg(cins.dst) {
                            let old_v = cins.dst;
                            let mut mapped = m::NO_REG;
                            if dst_is_rmw {
                                for li in 0..loc_from.len() {
                                    if loc_from[li] == old_v {
                                        mapped = loc_to[li];
                                        break;
                                    }
                                }
                            }
                            if mapped == m::NO_REG {
                                if dst_is_rmw {
                                    // RMW of a live-in warm vreg: leave uncloned so boundary split stays exact.
                                    clone_abort = true;
                                    break;
                                }
                                let ov = (old_v - m::VREG_BASE) as usize;
                                let nv_r = mf.new_vreg(mf.vreg_fp[ov], mf.vreg_size[ov]);
                                if mf.vreg_remat[ov] {
                                    mf.vreg_remat[(nv_r - m::VREG_BASE) as usize] = true;
                                }
                                let mut upd = false;
                                for li in 0..loc_from.len() {
                                    if loc_from[li] == old_v {
                                        loc_to[li] = nv_r;
                                        upd = true;
                                        break;
                                    }
                                }
                                if !upd {
                                    loc_from.push(old_v);
                                    loc_to.push(nv_r);
                                }
                                mapped = nv_r;
                            }
                            cins.dst = mapped;
                        }
                        if m::is_vreg(cins.dst2) {
                            let old_v = cins.dst2;
                            let ov = (old_v - m::VREG_BASE) as usize;
                            let nv_r = mf.new_vreg(mf.vreg_fp[ov], mf.vreg_size[ov]);
                            if mf.vreg_remat[ov] {
                                mf.vreg_remat[(nv_r - m::VREG_BASE) as usize] = true;
                            }
                            let mut upd = false;
                            for li in 0..loc_from.len() {
                                if loc_from[li] == old_v {
                                    loc_to[li] = nv_r;
                                    upd = true;
                                    break;
                                }
                            }
                            if !upd {
                                loc_from.push(old_v);
                                loc_to.push(nv_r);
                            }
                            cins.dst2 = nv_r;
                        }
                    }
                    mf.insts.push(cins);
                }
                if clone_abort {
                    mf.insts.truncate(clo as usize);
                    break;
                }
                let chi = mf.insts.len() as u32;
                let cidx = mf.blocks.len() as u32;
                mf.blocks.push(
                    m::MBlock {
                        lo: clo,
                        hi: chi,
                        succ0: m::NONE_BLK,
                        succ1: m::NONE_BLK,
                        freq: mf.blocks[b].freq,
                        loop_depth: 0,
                        flags: m::MBF_AFTER | mf.blocks[b].flags & m::MBF_COLD,
                        lir_blk: m::NONE_BLK,
                    },
                );
                clone_of[t as usize] = cidx;
                has_after_pred.push(false);
                is_entry.push(false);
            }
            let cidx = clone_of[t as usize];
            if ti == 0 {
                mf.blocks.index_mut(b).succ0 = cidx;
            } else {
                mf.blocks.index_mut(b).succ1 = cidx;
            }
            let blo = mf.blocks[b].lo as usize;
            let bhi = mf.blocks[b].hi as usize;
            for bi in blo..bhi {
                let bins = mf.insts[bi];
                if (bins.fl & m::AIF_DEAD) == 0 && (bins.op == m::AI_JMP || bins.op == m::AI_BCC || bins.op == m::AI_CBZ || bins.op == m::AI_TBZ) && bins.disp == t as i32 {
                    mf.insts.index_mut(bi).disp = cidx as i32;
                }
            }
        }
        if clone_abort {
            break;
        }
    }
    nv = mf.nvregs as usize;
    nb = mf.blocks.len();
    if nb != orig_nb {
        rebuild_vreg_defs(mf);
    }
    if clone_abort {
        return;
    }
    for b in first_after..nb {
        if (mf.blocks[b].flags & m::MBF_AFTER) == 0 {
            return;
        }
        let s0 = mf.blocks[b].succ0;
        let s1 = mf.blocks[b].succ1;
        if s0 != m::NONE_BLK {
            if s0 as usize < first_after {
                return;
            }
            has_after_pred[s0 as usize] = true;
        }
        if s1 != m::NONE_BLK {
            if s1 as usize < first_after {
                return;
            }
            has_after_pred[s1 as usize] = true;
        }
    }
    for b in 0..first_after {
        let s0 = mf.blocks[b].succ0;
        let s1 = mf.blocks[b].succ1;
        if s0 != m::NONE_BLK && s0 as usize >= first_after {
            is_entry[s0 as usize] = true;
        }
        if s1 != m::NONE_BLK && s1 as usize >= first_after {
            is_entry[s1 as usize] = true;
        }
    }
    let mut jtbl_blk = Vector::<u32>::new();
    let mut blk_jtbl = Vector::<u32>::new();
    fill(&mut jtbl_blk, mf.jtbls.len(), m::NONE_BLK);
    fill(&mut blk_jtbl, nb, m::NONE_BLK);
    for b in 0..nb {
        let bk = mf.blocks[b];
        let mut bi = bk.hi as usize;
        while bi > bk.lo as usize {
            bi -= 1;
            let ins = mf.insts[bi];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::AI_JTBL && ins.imm_idx as usize < mf.jtbls.len() {
                jtbl_blk[ins.imm_idx as usize] = b as u32;
                blk_jtbl[b] = ins.imm_idx;
            }
            break;
        }
    }
    for q in 0..mf.jtbls.len() {
        let jb = jtbl_blk[q];
        if jb == m::NONE_BLK {
            continue;
        }
        let jt = mf.jtbls[q];
        let in_warm = jb as usize < first_after;
        if jt.def_blk != m::NONE_BLK {
            let d = jt.def_blk as usize;
            if in_warm {
                if d >= first_after {
                    is_entry[d] = true;
                }
            } else if d < first_after {
                return;
            } else {
                has_after_pred[d] = true;
            }
        }
        for k in jt.tgt_off..jt.tgt_off + jt.tgt_len {
            let t = mf.jt_targets[k as usize] as usize;
            if in_warm {
                if t >= first_after {
                    is_entry[t] = true;
                }
            } else if t < first_after {
                return;
            } else {
                has_after_pred[t] = true;
            }
        }
    }
    let mut def_warm = Vector::<bool>::new();
    let mut def_warm_non0 = Vector::<bool>::new();
    let mut use_warm = Vector::<bool>::new();
    let mut def_after = Vector::<bool>::new();
    let mut use_after = Vector::<bool>::new();
    fill(&mut def_warm, nv, false);
    fill(&mut def_warm_non0, nv, false);
    fill(&mut use_warm, nv, false);
    fill(&mut def_after, nv, false);
    fill(&mut use_after, nv, false);
    for b in 0..nb {
        let is_a = b >= first_after;
        let bk = mf.blocks[b];
        let mut saw_br = false;
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if (ins.op == m::AI_BCC || ins.op == m::AI_CBZ || ins.op == m::AI_TBZ) && (b != 0 || ins.disp >= 0 && ins.disp as usize >= first_after) {
                saw_br = true;
            }
            if m::is_vreg(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
                let dv = (ins.dst - m::VREG_BASE) as usize;
                if is_a {
                    def_after[dv] = true;
                } else {
                    def_warm[dv] = true;
                    if b != 0 || saw_br {
                        def_warm_non0[dv] = true;
                    }
                }
            }
            if m::is_vreg(ins.dst2) {
                let dv = (ins.dst2 - m::VREG_BASE) as usize;
                if is_a {
                    def_after[dv] = true;
                } else {
                    def_warm[dv] = true;
                    if b != 0 || saw_br {
                        def_warm_non0[dv] = true;
                    }
                }
            }
            let rds: [u32; 5] = [ins.src0, ins.src1, ins.src2, ins.base, ins.idx];
            for rk in 0..5usize {
                if m::is_vreg(rds[rk]) {
                    let rv = (rds[rk] - m::VREG_BASE) as usize;
                    if is_a {
                        use_after[rv] = true;
                    } else {
                        use_warm[rv] = true;
                    }
                }
            }
        }
    }
    let mut n_entries: usize = 0;
    let mut sole_entry: usize = 0;
    for b in first_after..nb {
        if is_entry[b] {
            n_entries += 1;
            sole_entry = b;
        }
    }
    if n_entries == 1 && !has_after_pred[sole_entry] && mf.blocks[sole_entry].loop_depth == 0 {
        let mut sym_sink = Vector::<bool>::new();
        fill(&mut sym_sink, nv, false);
        let mut any_sym_sink = false;
        for v in 0..nv {
            if def_warm[v] && !def_after[v] && !use_warm[v] && use_after[v] && mf.vreg_remat[v] {
                let di = mf.vreg_def[v];
                if di != m::NO_REG && di as usize < mf.insts.len() {
                    let dins = mf.insts[di as usize];
                    if (dins.fl & m::AIF_DEAD) == 0 && dins.op == m::AI_SYMADDR && dins.sub != m::SYM_TLV_MACHO && dins.sub != m::SYM_TLSDESC_ELF {
                        sym_sink[v] = true;
                        any_sym_sink = true;
                    }
                }
            }
        }
        if any_sym_sink {
            let mut sunk = Vector::<m::MInst>::new();
            let mut out_s = Vector::<m::MInst>::with_capacity(mf.insts.len());
            for b in 0..nb {
                let bk = mf.blocks[b];
                let new_lo = out_s.len() as u32;
                if b == sole_entry {
                    for k in 0..sunk.len() {
                        out_s.push(sunk[k]);
                    }
                }
                for i in bk.lo as usize..bk.hi as usize {
                    let ins = mf.insts[i];
                    if b < first_after && (ins.fl & m::AIF_DEAD) == 0 && m::is_vreg(ins.dst) {
                        let dv = (ins.dst - m::VREG_BASE) as usize;
                        if dv < nv && sym_sink[dv] {
                            sunk.push(ins);
                            def_warm[dv] = false;
                            def_after[dv] = true;
                            continue;
                        }
                    }
                    out_s.push(ins);
                }
                mf.blocks.index_mut(b).lo = new_lo;
                mf.blocks.index_mut(b).hi = out_s.len() as u32;
            }
            mf.insts = out_s;
            rebuild_vreg_defs(mf);
        }
    }
    let mut warm_has_jtbl = false;
    for q in 0..mf.jtbls.len() {
        let jb = jtbl_blk[q];
        if jb != m::NONE_BLK && jb as usize < first_after {
            warm_has_jtbl = true;
            break;
        }
    }
    let mut n_gp: usize = 0;
    let mut n_fp: usize = 0;
    let mut split_id = Vector::<u8>::new();
    fill(&mut split_id, nv, 255u8);
    let mut split_vregs = Vector::<u32>::new();
    for v in 0..nv {
        if def_warm[v] && (!def_after[v] || !warm_has_jtbl && !def_warm_non0[v]) && use_after[v] && !mf.vreg_remat[v] {
            if split_vregs.len() >= 32 {
                return;
            }
            split_id[v] = split_vregs.len() as u8;
            split_vregs.push(v as u32);
            if mf.vreg_fp[v] {
                n_fp += 1;
            } else {
                n_gp += 1;
            }
        }
    }
    if n_gp > 14 || n_fp > 22 {
        return;
    }
    if n_gp + n_fp == 0 {
        mf.shrink_split = true;
        return;
    }
    // Compute exact per-block live-in bitmask of split vregs across `after` blocks.
    let mut use_m = Vector::<u32>::new();
    let mut def_all = Vector::<u32>::new();
    let mut def_pre_br = Vector::<u32>::new();
    let mut br_tgt = Vector::<u32>::new();
    let mut in_mask = Vector::<u32>::new();
    fill(&mut use_m, nb, 0u32);
    fill(&mut def_all, nb, 0u32);
    fill(&mut def_pre_br, nb, 0u32);
    fill(&mut br_tgt, nb, m::NONE_BLK);
    fill(&mut in_mask, nb, 0u32);
    for b in first_after..nb {
        let bk = mf.blocks[b];
        let mut um: u32 = 0;
        let mut dm: u32 = 0;
        let mut dpre: u32 = 0;
        let mut jt: u32 = m::NONE_BLK;
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            let rds: [u32; 5] = [ins.src0, ins.src1, ins.src2, ins.base, ins.idx];
            for k in 0..5usize {
                if m::is_vreg(rds[k]) {
                    let sid = split_id[(rds[k] - m::VREG_BASE) as usize];
                    if sid != 255u8 && (dm & 1u32 << sid) == 0 {
                        um |= 1u32 << sid;
                    }
                }
            }
            if (ins.op == m::AI_BCC || ins.op == m::AI_CBZ || ins.op == m::AI_TBZ) && jt == m::NONE_BLK {
                jt = ins.disp as u32;
                dpre = dm;
            }
            if m::is_vreg(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
                let sid = split_id[(ins.dst - m::VREG_BASE) as usize];
                if sid != 255u8 {
                    dm |= 1u32 << sid;
                }
            }
            if m::is_vreg(ins.dst2) {
                let sid = split_id[(ins.dst2 - m::VREG_BASE) as usize];
                if sid != 255u8 {
                    dm |= 1u32 << sid;
                }
            }
        }
        if jt == m::NONE_BLK {
            dpre = dm;
        }
        use_m[b] = um;
        def_all[b] = dm;
        def_pre_br[b] = dpre;
        br_tgt[b] = jt;
        in_mask[b] = um;
    }
    for _iter in 0..nb + 1 {
        let mut chg = false;
        let mut b = nb;
        while b > first_after {
            b -= 1;
            let s0 = mf.blocks[b].succ0;
            let s1 = mf.blocks[b].succ1;
            let mut out_live: u32 = 0;
            if s0 != m::NONE_BLK && s0 as usize >= first_after {
                let kill = if s0 == br_tgt[b] {
                    def_pre_br[b]
                } else {
                    def_all[b]
                };
                out_live |= in_mask[s0 as usize] & ~kill;
            }
            if s1 != m::NONE_BLK && s1 as usize >= first_after {
                let kill = if s1 == br_tgt[b] {
                    def_pre_br[b]
                } else {
                    def_all[b]
                };
                out_live |= in_mask[s1 as usize] & ~kill;
            }
            if blk_jtbl[b] != m::NONE_BLK {
                let jt = mf.jtbls[blk_jtbl[b] as usize];
                let mut jt_live: u32 = 0;
                if jt.def_blk != m::NONE_BLK && jt.def_blk as usize >= first_after {
                    jt_live |= in_mask[jt.def_blk as usize];
                }
                for k in jt.tgt_off..jt.tgt_off + jt.tgt_len {
                    let t = mf.jt_targets[k as usize] as usize;
                    if t >= first_after {
                        jt_live |= in_mask[t];
                    }
                }
                out_live |= jt_live & ~def_all[b];
            }
            let ni_m = use_m[b] | out_live;
            if ni_m != in_mask[b] {
                in_mask[b] = ni_m;
                chg = true;
            }
        }
        if !chg {
            break;
        }
    }
    // Only split warm vregs that actually live across a call/clobber in `after` (values only used
    // before any call in `after`, e.g. `sub w0, w0, #1; bl f`, stay in their arrival register with zero copy).
    let mut crosses_call: u32 = 0;
    for b in first_after..nb {
        let bk = mf.blocks[b];
        let mut live_m: u32 = 0;
        let s0 = mf.blocks[b].succ0;
        let s1 = mf.blocks[b].succ1;
        if s0 != m::NONE_BLK && s0 as usize >= first_after {
            live_m |= in_mask[s0 as usize];
        }
        if s1 != m::NONE_BLK && s1 as usize >= first_after {
            live_m |= in_mask[s1 as usize];
        }
        if blk_jtbl[b] != m::NONE_BLK {
            let jt = mf.jtbls[blk_jtbl[b] as usize];
            if jt.def_blk != m::NONE_BLK && jt.def_blk as usize >= first_after {
                live_m |= in_mask[jt.def_blk as usize];
            }
            for k in jt.tgt_off..jt.tgt_off + jt.tgt_len {
                let t = mf.jt_targets[k as usize] as usize;
                if t >= first_after {
                    live_m |= in_mask[t];
                }
            }
        }
        let mut i = bk.hi as usize;
        while i > bk.lo as usize {
            i -= 1;
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            let op = ins.op;
            if op == m::AI_CALL || op == m::AI_INTRIN || op == m::AI_ASM || op == m::AI_MEMCPY || op == m::AI_MEMSET || op == m::AI_MEM_COPY_SLOTS || op == m::AI_VAARG || op == m::AI_ATOMIC || op == m::AI_SYS || op == m::AI_SYMADDR && (ins.sub == m::SYM_TLV_MACHO || ins.sub == m::SYM_TLSDESC_ELF) {
                crosses_call |= live_m;
            }
            if m::is_vreg(ins.dst) && !(op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
                let sid = split_id[(ins.dst - m::VREG_BASE) as usize];
                if sid != 255u8 {
                    live_m &= ~(1u32 << sid);
                }
            }
            if m::is_vreg(ins.dst2) {
                let sid = split_id[(ins.dst2 - m::VREG_BASE) as usize];
                if sid != 255u8 {
                    live_m &= ~(1u32 << sid);
                }
            }
            let rds: [u32; 5] = [ins.src0, ins.src1, ins.src2, ins.base, ins.idx];
            for k in 0..5usize {
                if m::is_vreg(rds[k]) {
                    let sid = split_id[(rds[k] - m::VREG_BASE) as usize];
                    if sid != 255u8 {
                        live_m |= 1u32 << sid;
                    }
                }
            }
        }
    }
    for b in first_after..nb {
        in_mask[b] &= crosses_call;
    }
    let mut place_mask = Vector::<u32>::new();
    fill(&mut place_mask, nb, 0u32);
    let mut n_place: usize = 0;
    let mut pre_of = Vector::<u32>::new();
    fill(&mut pre_of, nb, m::NONE_BLK);
    let mut need_pre = false;
    for b in first_after..nb {
        if is_entry[b] && in_mask[b] != 0 {
            if has_after_pred[b] {
                need_pre = true;
            } else {
                place_mask[b] = in_mask[b];
            }
            n_place += 1;
        }
    }
    if n_place == 0 {
        mf.shrink_split = true;
        return;
    }
    let mut wb_jmp = Vector::<u32>::new();
    fill(&mut wb_jmp, first_after, m::NONE_BLK);
    if need_pre {
        for b in first_after..nb {
            if is_entry[b] && in_mask[b] != 0 && has_after_pred[b] {
                let p_lo = mf.insts.len() as u32;
                let mut jmp = m::minit(m::AI_JMP, 8);
                jmp.disp = b as i32;
                mf.insts.push(jmp);
                let p_hi = mf.insts.len() as u32;
                let pidx = mf.blocks.len() as u32;
                mf.blocks.push(
                    m::MBlock {
                        lo: p_lo,
                        hi: p_hi,
                        succ0: b as u32,
                        succ1: m::NONE_BLK,
                        lir_blk: m::NONE_BLK,
                        freq: mf.blocks[b].freq,
                        loop_depth: 0,
                        flags: m::MBF_AFTER | mf.blocks[b].flags & m::MBF_COLD,
                    },
                );
                place_mask.push(in_mask[b]);
                pre_of[b] = pidx;
            }
        }
        for wb in 0..first_after {
            let s0 = mf.blocks[wb].succ0;
            let s1 = mf.blocks[wb].succ1;
            if s0 != m::NONE_BLK && s0 as usize < pre_of.len() && pre_of[s0 as usize] != m::NONE_BLK {
                let np = pre_of[s0 as usize];
                mf.blocks.index_mut(wb).succ0 = np;
                let blo = mf.blocks[wb].lo as usize;
                let bhi = mf.blocks[wb].hi as usize;
                let mut patched = false;
                for bi in blo..bhi {
                    let bins = mf.insts[bi];
                    if (bins.fl & m::AIF_DEAD) == 0 && (bins.op == m::AI_JMP || bins.op == m::AI_BCC || bins.op == m::AI_CBZ || bins.op == m::AI_TBZ) && bins.disp == s0 as i32 {
                        mf.insts.index_mut(bi).disp = np as i32;
                        patched = true;
                    }
                }
                if !patched && wb + 1 == s0 as usize {
                    wb_jmp[wb] = np;
                }
            }
            if s1 != m::NONE_BLK && s1 as usize < pre_of.len() && pre_of[s1 as usize] != m::NONE_BLK {
                let np = pre_of[s1 as usize];
                mf.blocks.index_mut(wb).succ1 = np;
                let blo = mf.blocks[wb].lo as usize;
                let bhi = mf.blocks[wb].hi as usize;
                let mut patched = false;
                for bi in blo..bhi {
                    let bins = mf.insts[bi];
                    if (bins.fl & m::AIF_DEAD) == 0 && (bins.op == m::AI_JMP || bins.op == m::AI_BCC || bins.op == m::AI_CBZ || bins.op == m::AI_TBZ) && bins.disp == s1 as i32 {
                        mf.insts.index_mut(bi).disp = np as i32;
                        patched = true;
                    }
                }
                if !patched && wb + 1 == s1 as usize {
                    wb_jmp[wb] = np;
                }
            }
        }
        for q in 0..mf.jtbls.len() {
            let jb = jtbl_blk[q];
            if jb != m::NONE_BLK && jb as usize < first_after {
                let jt = mf.jtbls[q];
                if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < pre_of.len() && pre_of[jt.def_blk as usize] != m::NONE_BLK {
                    mf.jtbls.index_mut(q).def_blk = pre_of[jt.def_blk as usize];
                }
                for k in jt.tgt_off..jt.tgt_off + jt.tgt_len {
                    let t = mf.jt_targets[k as usize] as usize;
                    if t < pre_of.len() && pre_of[t] != m::NONE_BLK {
                        mf.jt_targets[k as usize] = pre_of[t];
                    }
                }
            }
        }
        nb = mf.blocks.len();
    }
    let mut split_map = Vector::<u32>::new();
    fill(&mut split_map, nv, m::NO_REG);
    let mut splits = Vector::<(u32, u32)>::new();
    for s in 0..split_vregs.len() {
        let v = split_vregs[s] as usize;
        if (crosses_call & 1u32 << s as u32) == 0 {
            splits.push((m::NO_REG, m::NO_REG));
            continue;
        }
        let vc = mf.new_vreg(mf.vreg_fp[v], mf.vreg_size[v]);
        split_map[v] = vc;
        splits.push((m::VREG_BASE + v as u32, vc));
    }
    let mut new_insts = Vector::<m::MInst>::with_capacity(mf.insts.len() + splits.len() * n_place);
    for b in 0..nb {
        let bk = mf.blocks[b];
        let new_lo = new_insts.len() as u32;
        if place_mask[b] != 0 {
            let pm = place_mask[b];
            let line0 = if bk.lo < bk.hi {
                mf.insts[bk.lo as usize].line_idx
            } else {
                0u32
            };
            for s in 0..splits.len() {
                if (pm & 1u32 << s as u32) == 0 {
                    continue;
                }
                let (vw, vc) = splits[s];
                let vi = (vw - m::VREG_BASE) as usize;
                let fp = mf.vreg_fp[vi];
                let csz = if fp {
                    mf.vreg_size[vi]
                } else {
                    8u8
                };
                let mut cp = m::minit(m::AI_COPY, csz);
                cp.dst = vc;
                cp.src0 = vw;
                cp.line_idx = line0;
                cp.fl = if fp {
                    m::AIF_FP
                } else {
                    0u16
                } | m::AIF_NO_COALESCE;
                new_insts.push(cp);
            }
        }
        let is_a = b >= first_after;
        for i in bk.lo as usize..bk.hi as usize {
            let mut ins = mf.insts[i];
            if is_a && (ins.fl & m::AIF_DEAD) == 0 {
                if m::is_vreg(ins.dst) && (ins.dst - m::VREG_BASE) as usize < nv && split_map[(ins.dst - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.dst = split_map[(ins.dst - m::VREG_BASE) as usize];
                }
                if m::is_vreg(ins.dst2) && (ins.dst2 - m::VREG_BASE) as usize < nv && split_map[(ins.dst2 - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.dst2 = split_map[(ins.dst2 - m::VREG_BASE) as usize];
                }
                if m::is_vreg(ins.src0) && (ins.src0 - m::VREG_BASE) as usize < nv && split_map[(ins.src0 - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.src0 = split_map[(ins.src0 - m::VREG_BASE) as usize];
                }
                if m::is_vreg(ins.src1) && (ins.src1 - m::VREG_BASE) as usize < nv && split_map[(ins.src1 - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.src1 = split_map[(ins.src1 - m::VREG_BASE) as usize];
                }
                if m::is_vreg(ins.src2) && (ins.src2 - m::VREG_BASE) as usize < nv && split_map[(ins.src2 - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.src2 = split_map[(ins.src2 - m::VREG_BASE) as usize];
                }
                if m::is_vreg(ins.base) && (ins.base - m::VREG_BASE) as usize < nv && split_map[(ins.base - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.base = split_map[(ins.base - m::VREG_BASE) as usize];
                }
                if m::is_vreg(ins.idx) && (ins.idx - m::VREG_BASE) as usize < nv && split_map[(ins.idx - m::VREG_BASE) as usize] != m::NO_REG {
                    ins.idx = split_map[(ins.idx - m::VREG_BASE) as usize];
                }
            }
            new_insts.push(ins);
        }
        if b < first_after && wb_jmp[b] != m::NONE_BLK {
            let mut jmp = m::minit(m::AI_JMP, 8);
            jmp.disp = wb_jmp[b] as i32;
            new_insts.push(jmp);
        }
        let new_hi = new_insts.len() as u32;
        mf.blocks.index_mut(b).lo = new_lo;
        mf.blocks.index_mut(b).hi = new_hi;
    }
    mf.insts = new_insts;
    mf.shrink_split = true;
    rebuild_vreg_defs(mf);
}

const LICM_MAX_GP_LIVE: u32 = 16;
const LICM_MAX_FP_LIVE: u32 = 16;

const fn is_licm_candidate(mf: &m::MirFn, idx: u32, ins: m::MInst, defs: []u32, vreg_def_blk: []u32, in_loop: []bool) (
    bool,
    bool,
    bool
) {
    if (ins.fl & (m::AIF_DEAD | m::AIF_WFLAGS | m::AIF_RFLAGS | m::AIF_VOLATILE | m::AIF_NO_COALESCE)) != 0 {
        return (false, false, false);
    }
    if !m::is_vreg(ins.dst) || ins.dst2 != m::NO_REG {
        return (false, false, false);
    }
    let dv = (ins.dst - m::VREG_BASE) as usize;
    if dv >= defs.len() || defs[dv] != 1 || mf.vreg_def[dv] != idx {
        return (false, false, false);
    }
    let is_fp = mf.vreg_fp[dv];
    if ins.op == m::AI_SYMADDR {
        let ok = ins.sub != m::SYM_TLV_MACHO && ins.sub != m::SYM_TLSDESC_ELF && ins.base == m::NO_REG;
        return (ok, is_fp, ok);
    }
    if ins.op == m::AI_ADROFF {
        if ins.base >= m::MEM_OUT {
            return (true, is_fp, false);
        }
        if m::is_vreg(ins.base) {
            let bv = (ins.base - m::VREG_BASE) as usize;
            let inv = bv < defs.len() && defs[bv] == 1 && vreg_def_blk[bv] != NONE && !in_loop[vreg_def_blk[bv] as usize];
            return (inv, is_fp, inv);
        }
        return (false, is_fp, false);
    }
    if ins.op == m::AI_MOVI && ins.imm_idx as usize < mf.imm_pool.len() {
        let v = mf.imm_pool[ins.imm_idx as usize] as u64;
        let heavy = imm_insts_count(v, (ins.fl & m::AIF_64) != 0) > 1;
        return (true, is_fp, heavy);
    }
    if ins.op == m::AI_FMOVI && ins.imm_idx as usize < mf.imm_pool.len() {
        let w0 = mf.imm_pool[ins.imm_idx as usize] as u64;
        let w1 = if ins.sz == 16 && ins.imm_idx as usize + 1 < mf.imm_pool.len() {
            mf.imm_pool[ins.imm_idx as usize + 1] as u64
        } else {
            0u64
        };
        let heavy = aemit::fconst_is_rodata(ins.sz, w0, w1);
        return (true, is_fp, heavy);
    }
    return (false, false, false);
}

// Hoist loop-invariant constants, `.rodata` vector loads, symbol addresses, and stack-slot
// base addresses out of single-entry natural loops into their preheader before RA.
fn pre_ra_licm(mf: &mut m::MirFn) {
    let nb = mf.blocks.len();
    let nv = mf.nvregs as usize;
    if nb < 2 || nv == 0 || mf.insts.len() == 0 {
        return;
    }
    let mut defs = Vector::<u32>::new();
    let mut vreg_def_blk = Vector::<u32>::new();
    defs.resize_default(nv);
    fill(&mut vreg_def_blk, nv, NONE);
    for b in 0..nb {
        let bk = mf.blocks[b];
        for i in bk.lo as usize..bk.hi as usize {
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if m::is_vreg(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
                let dv = (ins.dst - m::VREG_BASE) as usize;
                defs[dv] += 1;
                vreg_def_blk[dv] = b as u32;
            }
            if m::is_vreg(ins.dst2) {
                let dv = (ins.dst2 - m::VREG_BASE) as usize;
                defs[dv] += 1;
                vreg_def_blk[dv] = b as u32;
            }
        }
    }
    let mut succ_off = Vector::<u32>::with_capacity(nb + 1);
    let mut succs = Vector::<u32>::with_capacity(nb * 2);
    let mut pred_cnt = Vector::<u32>::new();
    fill(&mut pred_cnt, nb, 0);
    let mut seen_s = Vector::<u32>::new();
    fill(&mut seen_s, nb, 0);
    let mut sgen: u32 = 0;
    for b in 0..nb {
        succ_off.push(succs.len() as u32);
        sgen += 1;
        let bk = mf.blocks[b];
        if bk.succ0 != m::NONE_BLK && bk.succ0 as usize < nb {
            seen_s[bk.succ0 as usize] = sgen;
            succs.push(bk.succ0);
            pred_cnt[bk.succ0 as usize] += 1;
        }
        if bk.succ1 != m::NONE_BLK && bk.succ1 as usize < nb && seen_s[bk.succ1 as usize] != sgen {
            seen_s[bk.succ1 as usize] = sgen;
            succs.push(bk.succ1);
            pred_cnt[bk.succ1 as usize] += 1;
        }
        if bk.hi > bk.lo {
            let last = mf.insts[(bk.hi - 1) as usize];
            if last.op == m::AI_JTBL && last.imm_idx as usize < mf.jtbls.len() {
                let jt = mf.jtbls[last.imm_idx as usize];
                if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nb && seen_s[jt.def_blk as usize] != sgen {
                    seen_s[jt.def_blk as usize] = sgen;
                    succs.push(jt.def_blk);
                    pred_cnt[jt.def_blk as usize] += 1;
                }
                let tlo = jt.tgt_off as usize;
                let thi = tlo + jt.tgt_len as usize;
                if thi <= mf.jt_targets.len() {
                    for ti in tlo..thi {
                        let t = mf.jt_targets[ti];
                        if t != m::NONE_BLK && t as usize < nb && seen_s[t as usize] != sgen {
                            seen_s[t as usize] = sgen;
                            succs.push(t);
                            pred_cnt[t as usize] += 1;
                        }
                    }
                }
            }
        }
    }
    succ_off.push(succs.len() as u32);
    let mut pred_off = Vector::<u32>::with_capacity(nb + 1);
    let mut tot: u32 = 0;
    for b in 0..nb {
        pred_off.push(tot);
        tot += pred_cnt[b];
    }
    pred_off.push(tot);
    let mut preds = Vector::<u32>::new();
    fill(&mut preds, tot as usize, 0);
    let mut cur = Vector::<u32>::new();
    cur.extend_copy(&pred_off);
    for b in 0..nb {
        let slo = succ_off[b] as usize;
        let shi = succ_off[b + 1] as usize;
        for si in slo..shi {
            let s = succs[si] as usize;
            let p = cur[s] as usize;
            preds[p] = b as u32;
            cur[s] += 1;
        }
    }
    let mut reach = Vector::<bool>::new();
    fill(&mut reach, nb, false);
    let mut work = Vector::<u32>::new();
    reach[0] = true;
    work.push(0);
    let mut rwi: usize = 0;
    while rwi < work.len() {
        let x = work[rwi] as usize;
        rwi += 1;
        let slo = succ_off[x] as usize;
        let shi = succ_off[x + 1] as usize;
        for si in slo..shi {
            let s = succs[si] as usize;
            if !reach[s] {
                reach[s] = true;
                work.push(s as u32);
            }
        }
    }
    let mut is_hdr = Vector::<bool>::new();
    fill(&mut is_hdr, nb, false);
    for b in 0..nb {
        if !reach[b] {
            continue;
        }
        let slo = succ_off[b] as usize;
        let shi = succ_off[b + 1] as usize;
        for si in slo..shi {
            let s = succs[si] as usize;
            if s > 0 && s <= b && reach[s] && mf.blocks[s].loop_depth > 0 {
                is_hdr[s] = true;
            }
        }
    }
    let mut in_loop = Vector::<bool>::new();
    let mut seen_v = Vector::<u32>::new();
    fill(&mut seen_v, nv, 0);
    let mut gen: u32 = 0;
    let mut hoist_blk = Vector::<u32>::new();
    let mut hoist_inst = Vector::<m::MInst>::new();
    let mut moved = Vector::<bool>::new();
    fill(&mut moved, mf.insts.len(), false);
    for h in 0..nb {
        if !is_hdr[h] {
            continue;
        }
        fill(&mut in_loop, nb, false);
        work.truncate(0);
        in_loop[h] = true;
        for b in h..nb {
            if !reach[b] {
                continue;
            }
            let slo = succ_off[b] as usize;
            let shi = succ_off[b + 1] as usize;
            for si in slo..shi {
                if succs[si] == h as u32 && !in_loop[b] {
                    in_loop[b] = true;
                    work.push(b as u32);
                    break;
                }
            }
        }
        let mut wi: usize = 0;
        while wi < work.len() {
            let x = work[wi] as usize;
            wi += 1;
            let plo = pred_off[x] as usize;
            let phi = pred_off[x + 1] as usize;
            for pi in plo..phi {
                let pr = preds[pi] as usize;
                if reach[pr] && !in_loop[pr] {
                    in_loop[pr] = true;
                    work.push(pr as u32);
                }
            }
        }
        if in_loop[0] {
            continue;
        }
        let mut pre = m::NONE_BLK;
        let mut bad_entry = false;
        let hlo = pred_off[h] as usize;
        let hhi = pred_off[h + 1] as usize;
        for pi in hlo..hhi {
            let pr = preds[pi];
            if reach[pr as usize] && !in_loop[pr as usize] {
                if pre != m::NONE_BLK {
                    bad_entry = true;
                    break;
                }
                pre = pr;
            }
        }
        if bad_entry || pre == m::NONE_BLK {
            continue;
        }
        let pbk = mf.blocks[pre as usize];
        if pbk.succ0 != h as u32 || pbk.succ1 != m::NONE_BLK {
            continue;
        }
        if pbk.hi > pbk.lo {
            let lop = mf.insts[(pbk.hi - 1) as usize].op;
            if lop == m::AI_BCC || lop == m::AI_CBZ || lop == m::AI_TBZ || lop == m::AI_JTBL || lop == m::AI_RET || lop == m::AI_TAILCALL || lop == m::AI_TRAP {
                continue;
            }
        }
        let pre_after = pbk.flags & m::MBF_AFTER;
        gen += 1;
        let mut live_gp: u32 = 0;
        let mut live_fp: u32 = 0;
        for b in 0..nb {
            if !in_loop[b] {
                continue;
            }
            let bk = mf.blocks[b];
            for idx in bk.lo..bk.hi {
                let ins = mf.insts[idx as usize];
                if (ins.fl & m::AIF_DEAD) != 0 {
                    continue;
                }
                let ops: [u32; 7] = [ins.dst, ins.dst2, ins.src0, ins.src1, ins.src2, ins.base, ins.idx];
                for oi in 0..7 {
                    let r = ops[oi];
                    if m::is_vreg(r) {
                        let v = (r - m::VREG_BASE) as usize;
                        if seen_v[v] != gen {
                            seen_v[v] = gen;
                            if mf.vreg_fp[v] {
                                live_fp += 1;
                            } else {
                                live_gp += 1;
                            }
                        }
                    }
                }
            }
        }
        let mut heavy_hoisted: u32 = 0;
        for b in 0..nb {
            if !in_loop[b] || (mf.blocks[b].flags & m::MBF_AFTER) != pre_after {
                continue;
            }
            let bk = mf.blocks[b];
            for idx in bk.lo..bk.hi {
                if moved[idx as usize] {
                    continue;
                }
                let ins = mf.insts[idx as usize];
                let (ok, is_fp, heavy) = is_licm_candidate(mf, idx, ins, &defs, &vreg_def_blk, &in_loop);
                if !ok {
                    continue;
                }
                let under_cap = if is_fp {
                    live_fp < LICM_MAX_FP_LIVE
                } else {
                    live_gp < LICM_MAX_GP_LIVE
                };
                if under_cap {
                    moved[idx as usize] = true;
                    vreg_def_blk[(ins.dst - m::VREG_BASE) as usize] = pre;
                    hoist_blk.push(pre);
                    hoist_inst.push(ins);
                    if is_fp {
                        live_fp += 1;
                    } else {
                        live_gp += 1;
                    }
                } else if heavy && heavy_hoisted < 4 {
                    moved[idx as usize] = true;
                    vreg_def_blk[(ins.dst - m::VREG_BASE) as usize] = pre;
                    hoist_blk.push(pre);
                    hoist_inst.push(ins);
                    heavy_hoisted += 1;
                }
            }
        }
    }
    if hoist_blk.len() == 0 {
        return;
    }
    let mut new_insts = Vector::<m::MInst>::with_capacity(mf.insts.len());
    for b in 0..nb {
        let bk = mf.blocks[b];
        let lo = new_insts.len() as u32;
        let body_hi = if bk.hi > bk.lo && mf.insts[(bk.hi - 1) as usize].op == m::AI_JMP {
            bk.hi - 1
        } else {
            bk.hi
        };
        for idx in bk.lo..body_hi {
            if !moved[idx as usize] {
                new_insts.push(mf.insts[idx as usize]);
            }
        }
        for k in 0..hoist_blk.len() {
            if hoist_blk[k] == b as u32 {
                new_insts.push(hoist_inst[k]);
            }
        }
        if body_hi < bk.hi {
            new_insts.push(mf.insts[body_hi as usize]);
        }
        let hi = new_insts.len() as u32;
        mf.blocks.index_mut(b).lo = lo;
        mf.blocks.index_mut(b).hi = hi;
    }
    mf.insts = new_insts;
    rebuild_vreg_defs(mf);
}

// Intra-block CSE for pure constants, `.rodata` vector loads, symbol addresses, stack offsets, and pure ADDs.
fn pre_ra_cse(mf: &mut m::MirFn) {
    let nv = mf.nvregs as usize;
    if nv == 0 || mf.insts.len() == 0 {
        return;
    }
    let mut defs = Vector::<u32>::new();
    defs.resize_default(nv);
    for i in 0..mf.insts.len() {
        let ins = mf.insts[i];
        if (ins.fl & m::AIF_DEAD) != 0 {
            continue;
        }
        if m::is_vreg(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
            defs[(ins.dst - m::VREG_BASE) as usize] += 1;
        }
        if m::is_vreg(ins.dst2) {
            defs[(ins.dst2 - m::VREG_BASE) as usize] += 1;
        }
    }
    let mut k_op = Vector::<u8>::new();
    let mut k_sub = Vector::<u8>::new();
    let mut k_sz = Vector::<u8>::new();
    let mut k_a = Vector::<u64>::new();
    let mut k_b = Vector::<u64>::new();
    let mut k_s0 = Vector::<u32>::new();
    let mut k_s1 = Vector::<u32>::new();
    let mut k_dst = Vector::<u32>::new();
    let mut k_cheap = Vector::<bool>::new();
    let mut changed = false;
    for bi in 0..mf.blocks.len() {
        k_op.truncate(0);
        k_sub.truncate(0);
        k_sz.truncate(0);
        k_a.truncate(0);
        k_b.truncate(0);
        k_s0.truncate(0);
        k_s1.truncate(0);
        k_dst.truncate(0);
        k_cheap.truncate(0);
        let lo = mf.blocks[bi].lo as usize;
        let hi = mf.blocks[bi].hi as usize;
        for i in lo..hi {
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 {
                continue;
            }
            if ins.op == m::AI_CALL || ins.op == m::AI_TAILCALL || ins.op == m::AI_ASM || ins.op == m::AI_INTRIN {
                let mut wq: usize = 0;
                for q in 0..k_op.len() {
                    if !k_cheap[q] {
                        k_op[wq] = k_op[q];
                        k_sub[wq] = k_sub[q];
                        k_sz[wq] = k_sz[q];
                        k_a[wq] = k_a[q];
                        k_b[wq] = k_b[q];
                        k_s0[wq] = k_s0[q];
                        k_s1[wq] = k_s1[q];
                        k_dst[wq] = k_dst[q];
                        k_cheap[wq] = false;
                        wq += 1;
                    }
                }
                k_op.truncate(wq);
                k_sub.truncate(wq);
                k_sz.truncate(wq);
                k_a.truncate(wq);
                k_b.truncate(wq);
                k_s0.truncate(wq);
                k_s1.truncate(wq);
                k_dst.truncate(wq);
                k_cheap.truncate(wq);
                continue;
            }
            let wr0 = if ins.dst != m::NO_REG && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
                ins.dst
            } else {
                m::NO_REG
            };
            let wr1 = ins.dst2;
            let clob_phys = ins.op == m::AI_ATOMIC || ins.op == m::AI_MEMCPY || ins.op == m::AI_MEMSET || ins.op == m::AI_MEM_COPY_SLOTS || ins.op == m::AI_VAARG || ins.op == m::AI_VASTART || ins.op == m::AI_LOAD_SYM || ins.op == m::AI_STORE_SYM || ins.op == m::AI_SYS || ins.op == m::AI_DIT_ON || ins.op == m::AI_DIT_OFF || ins.op == m::AI_CANARY_ST || ins.op == m::AI_CANARY_CHK || ins.op == m::AI_MASKED_MEM || ins.op == m::AI_LD3;
            if wr0 != m::NO_REG || wr1 != m::NO_REG || clob_phys {
                let mut wq: usize = 0;
                for q in 0..k_op.len() {
                    let s0 = k_s0[q];
                    let s1 = k_s1[q];
                    let kill0 = s0 != m::NO_REG && (s0 == wr0 || s0 == wr1 || clob_phys && !m::is_vreg(s0));
                    let kill1 = s1 != m::NO_REG && (s1 == wr0 || s1 == wr1 || clob_phys && !m::is_vreg(s1));
                    if !kill0 && !kill1 {
                        k_op[wq] = k_op[q];
                        k_sub[wq] = k_sub[q];
                        k_sz[wq] = k_sz[q];
                        k_a[wq] = k_a[q];
                        k_b[wq] = k_b[q];
                        k_s0[wq] = s0;
                        k_s1[wq] = s1;
                        k_dst[wq] = k_dst[q];
                        k_cheap[wq] = k_cheap[q];
                        wq += 1;
                    }
                }
                k_op.truncate(wq);
                k_sub.truncate(wq);
                k_sz.truncate(wq);
                k_a.truncate(wq);
                k_b.truncate(wq);
                k_s0.truncate(wq);
                k_s1.truncate(wq);
                k_dst.truncate(wq);
                k_cheap.truncate(wq);
            }
            if !m::is_vreg(ins.dst) || ins.dst2 != m::NO_REG || (ins.fl & m::AIF_NO_COALESCE) != 0 {
                continue;
            }
            let dv = (ins.dst - m::VREG_BASE) as usize;
            if dv >= nv || defs[dv] != 1 {
                continue;
            }
            let mut elig = false;
            let mut ka: u64 = 0;
            let mut kb: u64 = 0;
            let mut ks0: u32 = m::NO_REG;
            let mut ks1: u32 = m::NO_REG;
            let mut ksub: u8 = ins.sub;
            let mut ksz: u8 = ins.sz;
            let mut cheap = true;
            if ins.op == m::AI_SYMADDR && ins.sub != m::SYM_TLV_MACHO && ins.sub != m::SYM_TLSDESC_ELF && ins.base == m::NO_REG && ins.disp as usize < mf.syms.len() {
                let ms = mf.syms[ins.disp as usize];
                elig = true;
                ka = ms.lir_sym as u64 << 32 | ms.obj_sym as u64;
                kb = ms.addend as u64;
                ksz = 8;
                cheap = false;
            } else if ins.op == m::AI_ADROFF && (ins.base >= m::MEM_OUT || m::is_vreg(ins.base) && defs[(ins.base - m::VREG_BASE) as usize] == 1) {
                elig = true;
                ka = ins.base;
                kb = ins.disp as u64;
                ksz = 8;
            } else if ins.op == m::AI_MOVI && ins.imm_idx as usize < mf.imm_pool.len() {
                let iv = mf.imm_pool[ins.imm_idx as usize] as u64;
                elig = true;
                ka = iv;
                kb = ins.fl & m::AIF_64;
                cheap = imm_insts_count(iv, (ins.fl & m::AIF_64) != 0) <= 1;
            } else if ins.op == m::AI_FMOVI && ins.imm_idx as usize < mf.imm_pool.len() {
                let w0 = mf.imm_pool[ins.imm_idx as usize] as u64;
                let w1 = if ins.sz == 16 && ins.imm_idx as usize + 1 < mf.imm_pool.len() {
                    mf.imm_pool[ins.imm_idx as usize + 1] as u64
                } else {
                    0u64
                };
                elig = true;
                ka = w0;
                kb = w1;
                ksub = 0;
                cheap = !aemit::fconst_is_rodata(ins.sz, w0, w1);
            } else if ins.op == m::AI_RAW && (ins.fl & ~m::AIF_64) == 0 && ins.base == m::NO_REG && ins.idx == m::NO_REG && ins.src2 == m::NO_REG && (ins.fl & m::AIF_64) != 0 == (ins.imm_idx >> 31 != 0) {
                let is_add_reg = ins.sub == (m::RAW_RD | m::RAW_RN | m::RAW_RM) && (ins.imm_idx & 0x7F000000) == 0x0B000000;
                let is_add_imm = ins.sub == (m::RAW_RD | m::RAW_RN) && (ins.imm_idx & 0x7F000000) == 0x11000000;
                if is_add_reg && (m::is_vreg(ins.src0) || ins.src0 < 31) && (m::is_vreg(ins.src1) || ins.src1 < 31) {
                    let mut s0 = ins.src0;
                    let mut s1 = ins.src1;
                    if (ins.imm_idx & 0x7FE0FC00) == 0x0B000000 && s0 > s1 {
                        let tmp = s0;
                        s0 = s1;
                        s1 = tmp;
                    }
                    elig = true;
                    ka = ins.imm_idx as u64 << 32 | ins.fl as u64;
                    kb = s0 as u64 << 32 | s1 as u64;
                    ksz = if (ins.fl & m::AIF_64) != 0 {
                        8u8
                    } else {
                        4u8
                    };
                    ks0 = s0;
                    ks1 = s1;
                } else if is_add_imm && (m::is_vreg(ins.src0) || ins.src0 < 31) {
                    elig = true;
                    ka = ins.imm_idx as u64 << 32 | ins.fl as u64;
                    kb = ins.src0;
                    ksz = if (ins.fl & m::AIF_64) != 0 {
                        8u8
                    } else {
                        4u8
                    };
                    ks0 = ins.src0;
                }
            }
            if !elig {
                continue;
            }
            let mut found = m::NO_REG;
            for q in 0..k_op.len() {
                if k_op[q] == ins.op && k_sub[q] == ksub && k_sz[q] == ksz && k_a[q] == ka && k_b[q] == kb {
                    found = k_dst[q];
                    break;
                }
            }
            if found != m::NO_REG {
                let mut cp = m::minit(m::AI_COPY, ksz);
                cp.dst = ins.dst;
                cp.src0 = found;
                cp.fl = if (ins.fl & m::AIF_FP) != 0 {
                    m::AIF_FP
                } else if ksz == 8 {
                    m::AIF_64
                } else {
                    0u16
                };
                cp.line_idx = ins.line_idx;
                mf.insts[i] = cp;
                mf.vreg_remat[dv] = false;
                changed = true;
            } else if k_op.len() < 64 {
                k_op.push(ins.op);
                k_sub.push(ksub);
                k_sz.push(ksz);
                k_a.push(ka);
                k_b.push(kb);
                k_s0.push(ks0);
                k_s1.push(ks1);
                k_dst.push(ins.dst);
                k_cheap.push(cheap);
            }
        }
    }
    if changed {
        rebuild_vreg_defs(mf);
    }
}

/// Return true when `blk` is a cold `noreturn` trap/panic block (no successors, ends in `AI_TRAP` or a `noreturn` call).
const fn is_cold_trap_blk(mf: &m::MirFn, blk: u32) bool {
    if blk as usize >= mf.blocks.len() {
        return false;
    }
    let bk = mf.blocks[blk as usize];
    if bk.succ0 != m::NONE_BLK || bk.succ1 != m::NONE_BLK {
        return false;
    }
    let mut has_term = false;
    for k in bk.lo as usize..bk.hi as usize {
        let ins = mf.insts[k];
        if (ins.fl & m::AIF_DEAD) != 0 {
            continue;
        }
        if ins.op == m::AI_RET || ins.op == m::AI_TAILCALL {
            return false;
        }
        if ins.op == m::AI_TRAP {
            has_term = true;
        } else if ins.op == m::AI_CALL && ins.imm_idx as usize < mf.calls.len() && mf.calls[ins.imm_idx as usize].is_noret {
            has_term = true;
        }
    }
    return has_term;
}

/// Return true when `AI_BCC` at `bcc_idx` with condition `cc` checks an arithmetic overflow flag set by `ADDS`/`SUBS`
/// (not a `CMP` bounds check or null check).
const fn is_ovf_bcc(mf: &m::MirFn, blk_lo: usize, bcc_idx: usize, cc: u8) bool {
    if cc != a::VS as u8 && cc != a::HS as u8 && cc != a::LO as u8 {
        return false;
    }
    let mut k = bcc_idx;
    while k > blk_lo {
        k -= 1;
        let ins = mf.insts[k];
        if (ins.fl & m::AIF_DEAD) != 0 {
            continue;
        }
        if (ins.fl & m::AIF_WFLAGS) != 0 {
            if ins.op != m::AI_RAW || (ins.sub & m::RAW_NO_WR) != 0 {
                return false;
            }
            let top = ins.imm_idx & 0x7F000000;
            let is_adds = top == 0x2B000000 || top == 0x31000000;
            let is_subs = top == 0x6B000000 || top == 0x71000000;
            if cc == a::VS as u8 {
                return is_adds || is_subs;
            }
            if cc == a::HS as u8 {
                return is_adds;
            }
            return is_subs;
        }
        if ins.op == m::AI_CALL || ins.op == m::AI_TAILCALL || ins.op == m::AI_ASM || ins.op == m::AI_INTRIN || ins.op == m::AI_ATOMIC || ins.op == m::AI_SYS {
            return false;
        }
    }
    return false;
}

/// Pre-RA virtual-register optimization: loop-invariant constant/address hoisting,
/// intra-block CSE, dead pure instruction elimination, copy propagation, and load pairing.
pub(package) fn pre_ra_opt(mf: &mut m::MirFn, _cfg: &m::MirCfg) {
    let nv = mf.nvregs as usize;
    if nv == 0 || mf.insts.len() == 0 {
        return;
    }
    pre_ra_cse(mf);
    pre_ra_licm(mf);
    pre_ra_cse(mf);
    // Count defs and uses of each vreg.
    let mut defs = Vector::<u32>::new();
    let mut uses = Vector::<u32>::new();
    let mut alias = Vector::<u32>::new();
    defs.resize_default(nv);
    uses.resize_default(nv);
    fill(&mut alias, nv, m::NO_REG);

    let ni = mf.insts.len();
    for i in 0..ni {
        let ins = mf.insts[i];
        if (ins.fl & m::AIF_DEAD) != 0 {
            continue;
        }
        if m::is_vreg(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
            defs[(ins.dst - m::VREG_BASE) as usize] += 1;
        }
        if m::is_vreg(ins.dst2) {
            defs[(ins.dst2 - m::VREG_BASE) as usize] += 1;
        }
    }
    // Fold single-def `fmov` GP<->FP roundtrips into direct copies before copy propagation.
    let fmov_g2f_32 = a::fmov_gv(false, true, 0, 0);
    let fmov_f2g_32 = a::fmov_gv(false, false, 0, 0);
    let fmov_g2f_64 = a::fmov_gv(true, true, 0, 0);
    let fmov_f2g_64 = a::fmov_gv(true, false, 0, 0);
    for i in 0..ni {
        let ins = mf.insts[i];
        if (ins.fl & m::AIF_DEAD) != 0 || ins.op != m::AI_RAW || ins.sub != (m::RAW_RD | m::RAW_RN) || !m::is_vreg(
            ins.dst,
        ) || !m::is_vreg(ins.src0) {
            continue;
        }
        let sv = (ins.src0 - m::VREG_BASE) as usize;
        if defs[sv] != 1 {
            continue;
        }
        let d_idx = mf.vreg_def[sv];
        if d_idx == m::NO_REG || d_idx as usize >= ni {
            continue;
        }
        let d_ins = mf.insts[d_idx as usize];
        if (d_ins.fl & m::AIF_DEAD) != 0 || d_ins.op != m::AI_RAW || d_ins.sub != (m::RAW_RD | m::RAW_RN) || !m::is_vreg(
            d_ins.src0,
        ) {
            continue;
        }
        let ov = (d_ins.src0 - m::VREG_BASE) as usize;
        if defs[ov] != 1 {
            continue;
        }
        let pair_f32 = ins.imm_idx == fmov_g2f_32 && d_ins.imm_idx == fmov_f2g_32;
        let pair_f64 = ins.imm_idx == fmov_g2f_64 && d_ins.imm_idx == fmov_f2g_64;
        let pair_g32 = ins.imm_idx == fmov_f2g_32 && d_ins.imm_idx == fmov_g2f_32;
        let pair_g64 = ins.imm_idx == fmov_f2g_64 && d_ins.imm_idx == fmov_g2f_64;
        if pair_f32 || pair_f64 || pair_g32 || pair_g64 {
            let dv = (ins.dst - m::VREG_BASE) as usize;
            let sz: u8 = if pair_f64 || pair_g64 {
                8u8
            } else {
                4u8
            };
            if (pair_f32 || pair_f64) && mf.vreg_size[dv] == sz && mf.vreg_size[ov] == sz || pair_g32 || pair_g64 {
                let mut cp = m::minit(m::AI_COPY, sz);
                cp.dst = ins.dst;
                cp.src0 = d_ins.src0;
                cp.fl = if pair_f32 || pair_f64 {
                    m::AIF_FP
                } else if pair_g64 {
                    m::AIF_64
                } else {
                    0u16
                };
                cp.line_idx = ins.line_idx;
                mf.insts[i] = cp;
            }
        }
    }
    // Identify single-def vreg <- single-def vreg full-width copies (`AI_COPY`, same reg class, same size).
    for i in 0..ni {
        let ins = mf.insts[i];
        if (ins.fl & m::AIF_DEAD) != 0 || ins.op != m::AI_COPY || (ins.fl & m::AIF_NO_COALESCE) != 0 {
            continue;
        }
        if m::is_vreg(ins.dst) && m::is_vreg(ins.src0) && ins.dst != ins.src0 {
            let dv = (ins.dst - m::VREG_BASE) as usize;
            let sv = (ins.src0 - m::VREG_BASE) as usize;
            let full_w = (ins.fl & m::AIF_FP) != 0 || ins.sz == 8;
            if full_w && defs[dv] == 1 && defs[sv] == 1 && mf.vreg_fp[dv] == mf.vreg_fp[sv] && mf.vreg_size[dv] == mf.vreg_size[sv] && mf.vreg_no_csr[dv] == mf.vreg_no_csr[sv] {
                alias[dv] = ins.src0;
                mf.insts.index_mut(i).fl |= m::AIF_DEAD;
            }
        }
    }
    // Resolve transitive alias chains (bounded).
    for v in 0..nv {
        let mut r = alias[v];
        let mut steps: u32 = 0;
        while m::is_vreg(r) && steps < 16 {
            let nxt = alias[(r - m::VREG_BASE) as usize];
            if nxt == m::NO_REG || nxt == m::VREG_BASE + v as u32 {
                break;
            }
            r = nxt;
            steps += 1;
        }
        alias[v] = r;
    }
    // Rewrite reads through `alias` and count uses.
    for i in 0..ni {
        let mut ins = mf.insts[i];
        if (ins.fl & m::AIF_DEAD) != 0 {
            continue;
        }
        let mut chg = false;
        if m::is_vreg(ins.src0) && alias[(ins.src0 - m::VREG_BASE) as usize] != m::NO_REG {
            ins.src0 = alias[(ins.src0 - m::VREG_BASE) as usize];
            chg = true;
        }
        if m::is_vreg(ins.src1) && alias[(ins.src1 - m::VREG_BASE) as usize] != m::NO_REG {
            ins.src1 = alias[(ins.src1 - m::VREG_BASE) as usize];
            chg = true;
        }
        if m::is_vreg(ins.src2) && alias[(ins.src2 - m::VREG_BASE) as usize] != m::NO_REG {
            ins.src2 = alias[(ins.src2 - m::VREG_BASE) as usize];
            chg = true;
        }
        if m::is_vreg(ins.base) && alias[(ins.base - m::VREG_BASE) as usize] != m::NO_REG {
            ins.base = alias[(ins.base - m::VREG_BASE) as usize];
            chg = true;
        }
        if m::is_vreg(ins.idx) && alias[(ins.idx - m::VREG_BASE) as usize] != m::NO_REG {
            ins.idx = alias[(ins.idx - m::VREG_BASE) as usize];
            chg = true;
        }
        if chg {
            mf.insts[i] = ins;
            // Also keep `AI_ASM` operand table in sync if rewritten.
            if ins.op == m::AI_ASM && ins.imm_idx as usize < mf.asms.len() {
                let ma = mf.asms[ins.imm_idx as usize];
                for oi in ma.op_off as usize..(ma.op_off + ma.op_len) as usize {
                    let ao = mf.asm_ops[oi];
                    if (ao.kind == 0 || ao.kind == 4) && m::is_vreg(ao.reg) && alias[(ao.reg - m::VREG_BASE) as usize] != m::NO_REG {
                        mf.asm_ops.index_mut(oi).reg = alias[(ao.reg - m::VREG_BASE) as usize];
                    }
                }
            }
        }
        if m::is_vreg(ins.src0) {
            uses[(ins.src0 - m::VREG_BASE) as usize] += 1;
        }
        if m::is_vreg(ins.src1) {
            uses[(ins.src1 - m::VREG_BASE) as usize] += 1;
        }
        if m::is_vreg(ins.src2) {
            uses[(ins.src2 - m::VREG_BASE) as usize] += 1;
        }
        if m::is_vreg(ins.base) {
            uses[(ins.base - m::VREG_BASE) as usize] += 1;
        }
        if m::is_vreg(ins.idx) {
            uses[(ins.idx - m::VREG_BASE) as usize] += 1;
        }
    }
    // Single backward pass: kill pure instructions whose single vreg dst has 0 uses.
    let mut i = ni;
    while i > 0 {
        i -= 1;
        let ins = mf.insts[i];
        if (ins.fl & (m::AIF_DEAD | m::AIF_VOLATILE | m::AIF_WFLAGS)) != 0 {
            continue;
        }
        let pure = ins.op == m::AI_COPY || ins.op == m::AI_MOVI || ins.op == m::AI_FMOVI || ins.op == m::AI_ADROFF || ins.op == m::AI_SYMADDR && ins.sub != m::SYM_TLV_MACHO && ins.sub != m::SYM_TLSDESC_ELF || ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) == 0;
        if pure && m::is_vreg(ins.dst) && ins.dst2 == m::NO_REG && uses[(ins.dst - m::VREG_BASE) as usize] == 0 {
            mf.insts.index_mut(i).fl |= m::AIF_DEAD;
            if m::is_vreg(ins.src0) && uses[(ins.src0 - m::VREG_BASE) as usize] > 0 {
                uses[(ins.src0 - m::VREG_BASE) as usize] -= 1;
            }
            if m::is_vreg(ins.src1) && uses[(ins.src1 - m::VREG_BASE) as usize] > 0 {
                uses[(ins.src1 - m::VREG_BASE) as usize] -= 1;
            }
            if m::is_vreg(ins.src2) && uses[(ins.src2 - m::VREG_BASE) as usize] > 0 {
                uses[(ins.src2 - m::VREG_BASE) as usize] -= 1;
            }
            if m::is_vreg(ins.base) && uses[(ins.base - m::VREG_BASE) as usize] > 0 {
                uses[(ins.base - m::VREG_BASE) as usize] -= 1;
            }
            if m::is_vreg(ins.idx) && uses[(ins.idx - m::VREG_BASE) as usize] > 0 {
                uses[(ins.idx - m::VREG_BASE) as usize] -= 1;
            }
        }
    }
    // Suppress `AI_LDP` / post-RA `ldp` across hot unpaired scalar stores to the same SSA base
    // register (e.g. `vec.len` updated by 64-bit `str [v, #8]` while `vec.cap` at `[v, #16]` is
    // read-only) to avoid ~15-cycle partial store-to-load forwarding stalls across iterations/calls.
    let mut st4_v = Vector::<u64>::new();
    let mut st8_v = Vector::<u64>::new();
    let mut st4_sp: u64 = 0;
    let mut st8_sp: u64 = 0;
    let mut any_unpaired_st = false;
    for b in 0..mf.blocks.len() {
        if (mf.blocks[b].flags & m::MBF_COLD) != 0 {
            continue;
        }
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        for i in lo..hi {
            let ins = mf.insts[i];
            if (ins.fl & m::AIF_DEAD) != 0 || ins.op != m::AI_STORE || ins.disp < 0 || ins.sz != 4 && ins.sz != 8 {
                continue;
            }
            let is_vr = m::is_vreg(ins.base);
            if !is_vr && ins.base != m::MEM_SP_SLOT {
                continue;
            }
            let sz_i = ins.sz as i32;
            let mut has_sib = false;
            let mut step: u32 = 0;
            let mut k = i;
            while k > lo && step < 4 {
                k -= 1;
                let pk = mf.insts[k];
                if (pk.fl & m::AIF_DEAD) != 0 {
                    continue;
                }
                step += 1;
                if pk.op == m::AI_STORE && pk.base == ins.base && pk.sz == ins.sz && (pk.disp == ins.disp + sz_i || pk.disp == ins.disp - sz_i) {
                    has_sib = true;
                    break;
                }
                if pk.op == m::AI_CALL || pk.op == m::AI_TAILCALL || pk.op == m::AI_ASM || pk.op == m::AI_JMP || pk.op == m::AI_BCC || pk.op == m::AI_CBZ || pk.op == m::AI_TBZ {
                    break;
                }
            }
            if !has_sib {
                step = 0;
                k = i + 1;
                while k < hi && step < 4 {
                    let pk = mf.insts[k];
                    k += 1;
                    if (pk.fl & m::AIF_DEAD) != 0 {
                        continue;
                    }
                    step += 1;
                    if pk.op == m::AI_STORE && pk.base == ins.base && pk.sz == ins.sz && (pk.disp == ins.disp + sz_i || pk.disp == ins.disp - sz_i) {
                        has_sib = true;
                        break;
                    }
                    if pk.op == m::AI_CALL || pk.op == m::AI_TAILCALL || pk.op == m::AI_ASM || pk.op == m::AI_JMP || pk.op == m::AI_BCC || pk.op == m::AI_CBZ || pk.op == m::AI_TBZ {
                        break;
                    }
                }
            }
            if has_sib {
                continue;
            }
            if ins.sz == 8 && ins.disp < 512 && (ins.disp & 7) == 0 {
                let bit = 1u64 << (ins.disp >> 3) as u64;
                if is_vr {
                    if st8_v.len() == 0 {
                        fill(&mut st8_v, nv, 0u64);
                    }
                    st8_v[(ins.base - m::VREG_BASE) as usize] |= bit;
                } else {
                    st8_sp |= bit;
                }
                any_unpaired_st = true;
            } else if ins.sz == 4 && ins.disp < 256 && (ins.disp & 3) == 0 {
                let bit = 1u64 << (ins.disp >> 2) as u64;
                if is_vr {
                    if st4_v.len() == 0 {
                        fill(&mut st4_v, nv, 0u64);
                    }
                    st4_v[(ins.base - m::VREG_BASE) as usize] |= bit;
                } else {
                    st4_sp |= bit;
                }
                any_unpaired_st = true;
            }
        }
    }
    if any_unpaired_st {
        for i in 0..mf.insts.len() {
            let ins = mf.insts[i];
            if (ins.fl & (m::AIF_DEAD | m::AIF_NO_LDP)) != 0 || ins.op != m::AI_LOAD || ins.disp < 0 || ins.sz != 4 && ins.sz != 8 {
                continue;
            }
            let (m4, m8) = if m::is_vreg(ins.base) {
                let bv = (ins.base - m::VREG_BASE) as usize;
                (
                    if bv < st4_v.len() {
                        st4_v[bv]
                    } else {
                        0u64
                    },
                    if bv < st8_v.len() {
                        st8_v[bv]
                    } else {
                        0u64
                    }
                )
            } else if ins.base == m::MEM_SP_SLOT {
                (st4_sp, st8_sp)
            } else {
                continue;
            };
            let hit = if ins.sz == 8 {
                (ins.disp & 7) == 0 && ins.disp < 512 && (m8 >> (ins.disp >> 3) as u64 & 1) != 0 || (ins.disp & 3) == 0 && ins.disp + 4 < 256 && (m4 >> (ins.disp >> 2) as u64 & 3) != 0
            } else {
                (ins.disp & 3) == 0 && ins.disp < 256 && (m4 >> (ins.disp >> 2) as u64 & 1) != 0
            };
            if hit {
                mf.insts.index_mut(i).fl |= m::AIF_NO_LDP;
            }
        }
    }
    // Pair adjacent non-volatile `AI_LOAD`s (same base/size/class, disp +/- sz, no intervening memory write
    // or base overwrite) into a single `AI_LDP` before RA so both dsts interfere and RA picks valid regs.
    // Also pairs across cold `noreturn` overflow-trap `AI_BCC` branches (intra-block or into a sole-predecessor
    // continuation block at the same loop depth and shrink-wrap region) when fault-safe.
    let nb = mf.blocks.len();
    let mut pred_cnt = Vector::<u32>::new();
    pred_cnt.resize_default(nb);
    if nb > 0 {
        pred_cnt[0] = 1;
    }
    for b in 0..nb {
        let bk = mf.blocks[b];
        if bk.succ0 as usize < nb {
            pred_cnt[bk.succ0 as usize] += 1;
        }
        if bk.succ1 as usize < nb && bk.succ1 != bk.succ0 {
            pred_cnt[bk.succ1 as usize] += 1;
        }
    }
    for q in 0..mf.jtbls.len() {
        let jt = mf.jtbls[q];
        if jt.def_blk as usize < nb {
            pred_cnt[jt.def_blk as usize] += 1;
        }
        for k in jt.tgt_off..jt.tgt_off + jt.tgt_len {
            let t = mf.jt_targets[k as usize] as usize;
            if t < nb {
                pred_cnt[t] += 1;
            }
        }
    }
    for b in 0..nb {
        let lo = mf.blocks[b].lo as usize;
        let hi = mf.blocks[b].hi as usize;
        let b_depth = mf.blocks[b].loop_depth;
        let b_after = mf.blocks[b].flags & m::MBF_AFTER;
        for i in lo..hi {
            let a_ins = mf.insts[i];
            if (a_ins.fl & (m::AIF_DEAD | m::AIF_VOLATILE | m::AIF_NO_LDP | m::AIF_SIGNED)) != 0 || a_ins.op != m::AI_LOAD {
                continue;
            }
            if a_ins.sz != 4 && a_ins.sz != 8 && a_ins.sz != 16 {
                continue;
            }
            if a_ins.base == m::MEM_ARG || a_ins.base == m::MEM_OUT || a_ins.base == m::NO_REG {
                continue;
            }
            if !m::is_vreg(a_ins.dst) || defs[(a_ins.dst - m::VREG_BASE) as usize] != 1 || uses[(a_ins.dst - m::VREG_BASE) as usize] == 0 {
                continue;
            }
            let sz_i = a_ins.sz as i32;
            let mut mid_idxs: [usize; 24] = [0; 24];
            let mut n_mid: usize = 0;
            let mut cur_blk = b;
            let mut j = i + 1;
            let mut steps: usize = 0;
            let mut hops: u32 = 0;
            let mut crossed_bcc = false;
            while steps < 24 {
                let cur_hi = mf.blocks[cur_blk].hi as usize;
                if j >= cur_hi {
                    if hops >= 2 {
                        break;
                    }
                    let cbk = mf.blocks[cur_blk];
                    let mut next_blk = m::NONE_BLK as usize;
                    if cbk.succ0 as usize < nb && cbk.succ1 == m::NONE_BLK {
                        next_blk = cbk.succ0 as usize;
                    } else if cbk.succ0 as usize < nb && cbk.succ1 as usize < nb {
                        if is_cold_trap_blk(mf, cbk.succ0) {
                            next_blk = cbk.succ1 as usize;
                        } else if is_cold_trap_blk(mf, cbk.succ1) {
                            next_blk = cbk.succ0 as usize;
                        }
                    }
                    if next_blk >= nb || next_blk == b || next_blk == cur_blk || pred_cnt[next_blk] != 1 || mf.blocks[next_blk].loop_depth != b_depth || (mf.blocks[next_blk].flags & m::MBF_AFTER) != b_after {
                        break;
                    }
                    cur_blk = next_blk;
                    j = mf.blocks[cur_blk].lo as usize;
                    hops += 1;
                    continue;
                }
                let b_ins = mf.insts[j];
                if (b_ins.fl & m::AIF_DEAD) != 0 {
                    j += 1;
                    continue;
                }
                if b_ins.op == m::AI_LOAD && (b_ins.fl & (m::AIF_VOLATILE | m::AIF_NO_LDP | m::AIF_SIGNED)) == 0 && b_ins.base == a_ins.base && b_ins.sz == a_ins.sz && (b_ins.fl & m::AIF_FP) == (a_ins.fl & m::AIF_FP) && m::is_vreg(
                    b_ins.dst,
                ) && defs[(b_ins.dst - m::VREG_BASE) as usize] == 1 && uses[(b_ins.dst - m::VREG_BASE) as usize] > 0 && b_ins.dst != a_ins.dst && b_ins.dst != a_ins.base && a_ins.dst != a_ins.base && (b_ins.disp == a_ins.disp + sz_i || b_ins.disp == a_ins.disp - sz_i) {
                    let lo_d = if a_ins.disp < b_ins.disp {
                        a_ins.disp
                    } else {
                        b_ins.disp
                    };
                    let range_ok = lo_d % sz_i == 0 && lo_d >= -64 * sz_i && lo_d <= 63 * sz_i && (a_ins.base != m::MEM_SP_SLOT && !crossed_bcc || lo_d >= 0);
                    if range_ok {
                        let mut safe = true;
                        for mk in 0..n_mid {
                            let mid = mf.insts[mid_idxs[mk]];
                            if mid.dst == b_ins.dst || mid.dst2 == b_ins.dst || mid.src0 == b_ins.dst || mid.src1 == b_ins.dst || mid.src2 == b_ins.dst || mid.base == b_ins.dst || mid.idx == b_ins.dst {
                                safe = false;
                                break;
                            }
                            if mid.dst == a_ins.dst || mid.dst2 == a_ins.dst {
                                safe = false;
                                break;
                            }
                        }
                        if safe {
                            let mut ldp = m::minit(m::AI_LDP, a_ins.sz);
                            ldp.base = a_ins.base;
                            ldp.disp = lo_d;
                            ldp.fl = a_ins.fl & (m::AIF_FP | m::AIF_64) | if (a_ins.fl & m::AIF_FP) == 0 && a_ins.sz == 8 {
                                m::AIF_64
                            } else {
                                0u16
                            };
                            ldp.line_idx = a_ins.line_idx;
                            if a_ins.disp < b_ins.disp {
                                ldp.dst = a_ins.dst;
                                ldp.dst2 = b_ins.dst;
                            } else {
                                ldp.dst = b_ins.dst;
                                ldp.dst2 = a_ins.dst;
                            }
                            mf.insts[i] = ldp;
                            mf.insts.index_mut(j).fl |= m::AIF_DEAD;
                            break;
                        }
                    }
                }
                let opj = b_ins.op;
                if opj == m::AI_BCC {
                    let bcc_ok = b_ins.disp >= 0 && is_cold_trap_blk(mf, b_ins.disp as u32) && (a_ins.base == m::MEM_SP_SLOT || b_depth > 0 && is_ovf_bcc(
                        mf,
                        mf.blocks[cur_blk].lo as usize,
                        j,
                        b_ins.sub,
                    ));
                    if !bcc_ok {
                        break;
                    }
                    crossed_bcc = true;
                    mid_idxs[n_mid] = j;
                    n_mid += 1;
                    steps += 1;
                    j += 1;
                    continue;
                }
                if opj == m::AI_JMP {
                    let next_blk = b_ins.disp as usize;
                    if hops >= 2 || b_ins.disp < 0 || next_blk >= nb || next_blk == b || next_blk == cur_blk || pred_cnt[next_blk] != 1 || mf.blocks[next_blk].loop_depth != b_depth || (mf.blocks[next_blk].flags & m::MBF_AFTER) != b_after {
                        break;
                    }
                    cur_blk = next_blk;
                    j = mf.blocks[cur_blk].lo as usize;
                    hops += 1;
                    continue;
                }
                if opj == m::AI_STORE || opj == m::AI_STP || opj == m::AI_STORE_IX || opj == m::AI_STORE_SYM || opj == m::AI_MEMCPY || opj == m::AI_MEMSET || opj == m::AI_MEM_COPY_SLOTS || opj == m::AI_CALL || opj == m::AI_TAILCALL || opj == m::AI_ASM || opj == m::AI_INTRIN || opj == m::AI_ATOMIC || opj == m::AI_SYS || opj == m::AI_VASTART || opj == m::AI_VAARG || opj == m::AI_CANARY_ST || opj == m::AI_DIT_ON || opj == m::AI_DIT_OFF || opj == m::AI_CBZ || opj == m::AI_TBZ || opj == m::AI_JTBL || opj == m::AI_RET || opj == m::AI_TRAP {
                    break;
                }
                if b_ins.dst == a_ins.base && !(opj == m::AI_RAW && (b_ins.sub & m::RAW_NO_WR) != 0) || b_ins.dst2 == a_ins.base {
                    break;
                }
                mid_idxs[n_mid] = j;
                n_mid += 1;
                steps += 1;
                j += 1;
            }
        }
    }
    rebuild_vreg_defs(mf);
}

// ============================================================================
// Exact `RaFunc` Extraction for 64-Register `greedy_ra` (`build_ra_func`)
// ============================================================================

const fn push_rd(ri: &mut gra::RaInst, r: u32) {
    if m::is_reg_op(r) && ri.nrd < 4 {
        ri.rd[ri.nrd as usize] = r;
        ri.nrd += 1;
    }
}

const fn push_wr(ri: &mut gra::RaInst, r: u32) {
    if m::is_reg_op(r) && ri.nwr < 2 {
        ri.wr[ri.nwr as usize] = r;
        ri.nwr += 1;
    }
}

/// Populate `ra` (`gra::RaFunc`) from `mf` using the exact canonical operand slot order
/// matched by `a64vmir_emit::apply_ra`:
///   wr: `[dst (if is_reg_op && !(AI_RAW && RAW_NO_WR)), dst2 (if is_reg_op)]`
///   rd: `[src0, src1, src2, base, idx]` (each if `is_reg_op`)
pub(package) fn build_ra_func(mf: &m::MirFn, ra: &mut gra::RaFunc) {
    ra.clear();
    ra.nvregs = mf.nvregs;
    ra.vreg_fp.extend_copy(&mf.vreg_fp);
    ra.vreg_remat.extend_copy(&mf.vreg_remat);
    ra.vreg_def.extend_copy(&mf.vreg_def);
    ra.vreg_size.extend_copy(&mf.vreg_size);
    ra.vreg_no_csr.extend_copy(&mf.vreg_no_csr);

    let nb = mf.blocks.len();
    for bi in 0..nb {
        let bk = mf.blocks[bi];
        ra.blocks.push(
            gra::RaBlock {
                lo: bk.lo,
                hi: bk.hi,
                succ0: bk.succ0,
                succ1: bk.succ1,
                freq: bk.freq,
                loop_depth: bk.loop_depth,
                flags: bk.flags,
            },
        );
    }

    let ni = mf.insts.len();
    for i in 0..ni {
        let ins = mf.insts[i];
        let mut ri = gra::RaInst {
            rd: [gra::NO_REG; 4],
            wr: [gra::NO_REG; 2],
            nrd: 0,
            nwr: 0,
            fold_idx: -1,
            fl: 0,
            clob: 0,
            fix_rd: 0,
            fix_wr: 0,
        };
        if (ins.fl & m::AIF_DEAD) != 0 {
            ri.fl |= gra::RAF_DEAD;
            ra.insts.push(ri);
            continue;
        }
        if (ins.fl & m::AIF_TIED) != 0 {
            ri.fl |= gra::RAF_TIED;
        }
        if (ins.fl & m::AIF_FP) != 0 {
            ri.fl |= gra::RAF_FP;
        }
        if (ins.fl & m::AIF_REMAT) != 0 {
            ri.fl |= gra::RAF_REMAT;
        }
        if (ins.fl & m::AIF_VOLATILE) != 0 {
            ri.fl |= gra::RAF_VOLATILE;
        }
        if (ins.fl & m::AIF_WFLAGS) != 0 {
            ri.fl |= gra::RAF_WFLAGS;
        }
        if (ins.fl & m::AIF_RFLAGS) != 0 {
            ri.fl |= gra::RAF_RFLAGS;
        }
        if (ins.fl & m::AIF_NO_COALESCE) != 0 {
            ri.fl |= gra::RAF_NO_COALESCE;
        }
        if (ins.fl & m::AIF_EARLY_CLOB) != 0 {
            ri.fl |= gra::RAF_EARLY_CLOB;
        }

        // Canonical operand slots (exact match with `a64vmir_emit::apply_ra`).
        if m::is_reg_op(ins.dst) && !(ins.op == m::AI_RAW && (ins.sub & m::RAW_NO_WR) != 0) {
            push_wr(&mut ri, ins.dst);
        }
        if m::is_reg_op(ins.dst2) {
            push_wr(&mut ri, ins.dst2);
        }
        push_rd(&mut ri, ins.src0);
        push_rd(&mut ri, ins.src1);
        push_rd(&mut ri, ins.src2);
        push_rd(&mut ri, ins.base);
        push_rd(&mut ri, ins.idx);

        // Opcode-specific flags, fixed masks, and clobbers.
        switch ins.op {
            m::AI_COPY => {
                if (ins.fl & m::AIF_NO_COALESCE) == 0 {
                    ri.fl |= gra::RAF_COPY;
                }
            },
            m::AI_JMP | m::AI_BCC | m::AI_CBZ | m::AI_TBZ | m::AI_TRAP => {
                ri.fl |= gra::RAF_BRANCH;
            },
            m::AI_JTBL => {
                ri.fl |= gra::RAF_BRANCH;
                ri.clob |= bit(a::IP0) | bit(a::IP1);
            },
            m::AI_CALL | m::AI_TAILCALL => {
                ri.fl |= gra::RAF_CALL;
                if ins.op == m::AI_TAILCALL {
                    ri.fl |= gra::RAF_BRANCH;
                }
                let mc = mf.calls[ins.imm_idx as usize];
                ri.fix_rd = mc.arg_mask & gra::PHYS_MASK;
                ri.fix_wr = mc.ret_mask & gra::PHYS_MASK;
                ri.clob = mc.clob_mask | mc.arg_mask | mc.ret_mask;
            },
            m::AI_RET => {
                ri.fl |= gra::RAF_BRANCH;
                let rm = if ins.imm_idx != m::NO_REG && ins.imm_idx as usize < mf.imm_pool.len() {
                    mf.imm_pool[ins.imm_idx as usize] as u64
                } else {
                    mf.ret_mask
                };
                ri.fix_rd = rm & gra::PHYS_MASK;
                ri.clob = rm;
            },
            m::AI_MOVI => {
                if (ins.fl & m::AIF_REMAT) != 0 && ins.imm_idx as usize < mf.imm_pool.len() {
                    let v = mf.imm_pool[ins.imm_idx as usize] as u64;
                    if imm_insts_count(v, (ins.fl & m::AIF_64) != 0) > 1 {
                        ri.fl |= gra::RAF_REMAT_HEAVY;
                    }
                }
            },
            m::AI_FMOVI => {
                if (ins.fl & m::AIF_REMAT) != 0 && ins.imm_idx as usize < mf.imm_pool.len() {
                    let w0 = mf.imm_pool[ins.imm_idx as usize] as u64;
                    let w1 = if ins.sz == 16 && ins.imm_idx as usize + 1 < mf.imm_pool.len() {
                        mf.imm_pool[ins.imm_idx as usize + 1] as u64
                    } else {
                        0u64
                    };
                    if aemit::fconst_is_rodata(ins.sz, w0, w1) {
                        ri.fl |= gra::RAF_REMAT_HEAVY;
                    }
                }
            },
            m::AI_SYMADDR => {
                if ins.sub == m::SYM_TLV_MACHO || ins.sub == m::SYM_TLSDESC_ELF {
                    ri.clob |= bit(0) | bit(a::IP0) | bit(a::IP1) | bit(a::LR);
                } else if (ins.fl & m::AIF_REMAT) != 0 {
                    ri.fl |= gra::RAF_REMAT_HEAVY;
                }
            },
            m::AI_MEMCPY | m::AI_MEMSET | m::AI_MEM_COPY_SLOTS | m::AI_VAARG => {
                ri.fl |= gra::RAF_VOLATILE;
                ri.clob |= bit(a::IP0) | bit(a::IP1) | bit(m::FP_BASE + 30) | bit(m::FP_BASE + 31);
            },
            m::AI_LD3 => {
                ri.fl |= gra::RAF_VOLATILE;
                ri.fix_wr |= bit(m::FP_BASE) | bit(m::FP_BASE + 1) | bit(m::FP_BASE + 2);
                ri.clob |= ri.fix_wr;
            },
            m::AI_INTRIN => {
                ri.fl |= gra::RAF_VOLATILE;
                let mi = mf.intrins[ins.imm_idx as usize];
                ri.fix_rd = mi.arg_mask & gra::PHYS_MASK;
                ri.fix_wr = mi.ret_mask & gra::PHYS_MASK;
                ri.clob = mi.clob_mask | mi.arg_mask | mi.ret_mask;
            },
            m::AI_ASM => {
                ri.fl |= gra::RAF_VOLATILE;
                let ma = mf.asms[ins.imm_idx as usize];
                let mut frd: u64 = 0;
                let mut fwr: u64 = 0;
                for oi in ma.op_off as usize..(ma.op_off + ma.op_len) as usize {
                    let ao = mf.asm_ops[oi];
                    if m::is_phys(ao.reg) {
                        if ao.kind == 0 || ao.kind == 2 || ao.kind == 4 {
                            frd |= bit(ao.reg);
                        }
                        if ao.kind == 1 || ao.kind == 2 {
                            fwr |= bit(ao.reg);
                        }
                    }
                }
                ri.fix_rd = frd;
                ri.fix_wr = fwr;
                ri.clob = ma.clob_mask | frd | fwr;
            },
            m::AI_ATOMIC | m::AI_FENCE | m::AI_SYS | m::AI_VASTART | m::AI_CANARY_ST | m::AI_CANARY_CHK | m::AI_DIT_ON | m::AI_DIT_OFF | m::AI_MASKED_MEM => {
                ri.fl |= gra::RAF_VOLATILE;
                ri.clob |= bit(a::IP0) | bit(a::IP1);
            },
            _ => {},
        }
        ra.insts.push(ri);
    }

    // Export jump-table extra successors so `greedy_ra` liveness sees all switch targets.
    if mf.jtbls.len() != 0 {
        ra.extra_succ_off.reserve(nb);
        ra.extra_succ_len.reserve(nb);
        let mut seen = Vector::<bool>::new();
        seen.resize_default(nb);
        for bi in 0..nb {
            let off = ra.extra_succs.len() as u32;
            let bk = mf.blocks[bi];
            if bk.hi > bk.lo {
                let last = mf.insts[bk.hi as usize - 1];
                if last.op == m::AI_JTBL && last.imm_idx as usize < mf.jtbls.len() {
                    let jt = mf.jtbls[last.imm_idx as usize];
                    let tlo = jt.tgt_off as usize;
                    let thi = tlo + jt.tgt_len as usize;
                    for k in tlo..thi {
                        let tg = mf.jt_targets[k];
                        if tg != m::NONE_BLK && tg as usize < nb && !seen[tg as usize] {
                            seen[tg as usize] = true;
                            ra.extra_succs.push(tg);
                        }
                    }
                    if jt.def_blk != m::NONE_BLK && jt.def_blk as usize < nb && !seen[jt.def_blk as usize] {
                        seen[jt.def_blk as usize] = true;
                        ra.extra_succs.push(jt.def_blk);
                    }
                    for k in off as usize..ra.extra_succs.len() {
                        seen[ra.extra_succs[k] as usize] = false;
                    }
                }
            }
            let len = ra.extra_succs.len() as u32 - off;
            ra.extra_succ_off.push(off);
            ra.extra_succ_len.push(len);
        }
    }
}
