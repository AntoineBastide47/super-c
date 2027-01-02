// x86-64 MIR vector and SIMD instruction selection.
import lir::ir as *;
import codegen::live as lv;
import codegen::place as place;
import codegen::gen_core as gc;
import target::x64 as x;
import target::x64mir as m;
import target::x64mir_simd as xsimd;
import ast::ast as ast;
import ir::core as core;
import target::x64mir_isel::core as *;

const fn can_vcmp_mem_cc(nb: u32, fl: bool, eb: u32, avx: bool, c2: u16) bool {
    if nb == 64 {
        return c2 != 0xFFFFu16;
    }
    if fl {
        return c2 == C_OEQ || c2 == C_UNE || c2 == C_OLT || c2 == C_OLE || (avx || nb == 32) && (c2 == C_OGT || c2 == C_OGE);
    }
    return (c2 == C_EQ || c2 == C_SGT) && (eb < 8 || avx || nb == 32);
}

pub(module) struct BlkAvxState {
    pub(module) ext_val: Vector<Value>,
    pub(module) ext_chunk: Vector<u8>,
    pub(module) ext_vreg: Vector<u32>,
    pub(module) blk_hi: u32,
    pub(module) ones16: u32,
    pub(module) ones32: u32,
    pub(module) vsel_malu: Vector<u32>,
    pub(module) andn_vcmp: Vector<u32>,
}

extend BlkAvxState {
    pub(module) fn new() Self {
        return Self {
            ext_val: Vector::<Value>::new(),
            ext_chunk: Vector::<u8>::new(),
            ext_vreg: Vector::<u32>::new(),
            blk_hi: 0,
            ones16: m::NO_REG,
            ones32: m::NO_REG,
            vsel_malu: Vector::<u32>::new(),
            andn_vcmp: Vector::<u32>::new(),
        };
    }

    pub(module) fn reset_blk(self: &mut Self, b_hi: u32, o16: u32, o32: u32) {
        self.ext_val.truncate(0);
        self.ext_chunk.truncate(0);
        self.ext_vreg.truncate(0);
        self.blk_hi = b_hi;
        self.ones16 = o16;
        self.ones32 = o32;
    }

    pub(module) const fn find_ext(self: &Self, v: Value, chunk: u8) u32 {
        for q in 0..self.ext_val.len() {
            if self.ext_val[q] == v && self.ext_chunk[q] == chunk {
                return self.ext_vreg[q];
            }
        }
        return m::NO_REG;
    }
}

extend Isel {
    // Upgrade a 16-byte `O_SPLAT` (`CVT_SPLAT_GP`/`CVT_SPLAT_FP`) to rematerializable
    // `MI_FP_MOVI` (for scalar constants) or AVX2/AVX-512 `MS_SPLAT` (`vpbroadcast*`).
    fn upgrade_splat(self: &mut Self, cr: &place::Core, cfg: &m::MirCfg, mf: &mut m::MirFn, v: Value) {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return;
        }
        let b = cr.b();
        let st = b.insts[v as usize];
        if st.op != O_SPLAT || v as usize >= cr.lv.def_blk.len() {
            return;
        }
        let ty = st.ty;
        let lt = lane_type(ty);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(ty, 8);
        if nb > 16 || !xsimd::in_reg_of(cfg.cpu, ty) {
            return;
        }
        let sb = self.lir_to_sb[cr.lv.def_blk[v as usize] as usize];
        if sb == m::NONE_BLK || sb > self.cur_sb {
            return;
        }
        let dst = self.inst_vreg[v as usize];
        let lo = self.sblks[sb as usize].insts_lo;
        let hi = if sb < self.cur_sb {
            self.sblks[sb as usize].insts_hi
        } else {
            self.sinsts.len() as u32
        };
        let mut found = NONE;
        let mut k = hi;
        while k > lo {
            k -= 1;
            let ins = self.sinsts[k as usize];
            if ins.dst == dst && ins.op == m::MI_FP_CVT && (ins.sub == m::CVT_SPLAT_GP || ins.sub == m::CVT_SPLAT_FP) {
                found = k;
                break;
            }
        }
        if found == NONE {
            return;
        }
        let mut cv: u64 = 0;
        if !is_float(lt) && lv::const_of(b, st.a, &mut cv) {
            let m = trunc_bits(cv, eb * 8);
            let mut w: u64 = 0;
            let mut sh: u32 = 0;
            while sh < 64 {
                w |= m << sh as u64;
                sh += eb * 8;
            }
            let base_idx = mf.imm_pool.len() as u32;
            let _ = mf.push_imm(w as i64);
            let _ = mf.push_imm(w as i64);
            let mut ins = m::minit(m::MI_FP_MOVI, 16);
            ins.dst = dst;
            ins.imm_idx = base_idx;
            ins.fl |= m::MIF_FP | m::MIF_REMAT;
            ins.line_idx = self.sinsts[found as usize].line_idx;
            mf.vreg_remat[(dst - m::VREG_BASE) as usize] = true;
            self.sinsts[found as usize] = ins;
            return;
        }
        if cfg.cpu.vector < 32 {
            return;
        }
        let ms = m::MirSimd {
            kind: m::MS_SPLAT,
            ty: ty,
            src_ty: lt,
            src_ty2: T_NONE,
            aux: 0,
            clob: 0,
            imm0: 0,
            imm1: 0,
            w_lo: 0,
            w_len: 0,
        };
        let idx = mf.simds.len() as u32;
        mf.simds.push(ms);
        let mut ins = self.sinsts[found as usize];
        ins.op = m::MI_SIMD;
        ins.sub = 0;
        ins.scale = 0;
        ins.sz = nb as u8;
        ins.imm_idx = idx;
        ins.fl = m::MIF_FP;
        self.sinsts[found as usize] = ins;
    }

    // Hoist a zero vector `MI_FP_MOVI` into the loop preheader (or reuse an existing one)
    // so `emit_vsumw` does not emit inline `vpxor`/`pxor` inside hot loops.
    fn hoist_zero_vec(self: &mut Self, cr: &place::Core, mf: &mut m::MirFn, nb: u32) u32 {
        let cur_sb = self.cur_sb;
        let cur_depth = self.sblks[cur_sb as usize].loop_depth;
        let cur_blk = self.sblks[cur_sb as usize].lir_blk;
        let mut target_sb = cur_sb;
        if cur_depth > 0 && cur_blk != NONE && cur_blk < cr.lv.npred.len() as u32 {
            let nblks = cr.b().blocks.len();
            let mut walk = cur_blk;
            for _ in 0..8usize {
                if walk as usize >= cr.lv.npred.len() {
                    break;
                }
                let wd = loop_depth_of(&cr.lv, walk, nblks);
                let np = cr.lv.npred[walk as usize];
                let p0 = cr.lv.pat[walk as usize] as usize;
                let mut pre = NONE;
                let mut out_cnt: u32 = 0;
                let mut in_prev = NONE;
                for pi in 0..np as usize {
                    let p = cr.lv.preds[p0 + pi];
                    let pd = loop_depth_of(&cr.lv, p, nblks);
                    if pd < wd {
                        pre = p;
                        out_cnt += 1;
                    } else if p != walk && self.lir_to_sb[p as usize] < self.lir_to_sb[walk as usize] {
                        in_prev = p;
                    }
                }
                if out_cnt == 1 && pre != NONE {
                    let psb = self.lir_to_sb[pre as usize];
                    let wsb = self.lir_to_sb[walk as usize];
                    if psb < cur_sb && self.sblks[psb as usize].succ0 == wsb && self.sblks[psb as usize].succ1 == m::NONE_BLK {
                        target_sb = psb;
                        if loop_depth_of(&cr.lv, pre, nblks) == 0 {
                            break;
                        }
                        walk = pre;
                        continue;
                    }
                    break;
                }
                if in_prev == NONE {
                    break;
                }
                walk = in_prev;
            }
        }
        let tlo = self.sblks[target_sb as usize].insts_lo;
        let thi = if target_sb < cur_sb {
            self.sblks[target_sb as usize].insts_hi
        } else {
            self.sinsts.len() as u32
        };
        for k in tlo..thi {
            let ins = self.sinsts[k as usize];
            if ins.op == m::MI_FP_MOVI && ins.sz == nb as u8 && ins.imm_idx != m::NO_REG && ins.dst >= m::VREG_BASE && ins.dst != m::NO_REG {
                let bi = ins.imm_idx as usize;
                let nw = (nb / 8).max(2) as usize;
                if bi + nw <= mf.imm_pool.len() {
                    let mut all_z = true;
                    for q in 0..nw {
                        if mf.imm_pool[bi + q] != 0 {
                            all_z = false;
                            break;
                        }
                    }
                    if all_z {
                        return ins.dst;
                    }
                }
            }
        }
        let zv = mf.new_vec_vreg(nb as u8);
        let mut zi = m::minit(m::MI_FP_MOVI, nb as u8);
        zi.dst = zv;
        let base_idx = mf.imm_pool.len() as u32;
        for _ in 0..(nb / 8).max(2) {
            let _ = mf.push_imm(0);
        }
        zi.imm_idx = base_idx;
        zi.fl |= m::MIF_FP | m::MIF_REMAT;
        mf.vreg_remat[(zv - m::VREG_BASE) as usize] = true;
        if target_sb == cur_sb {
            self.emit(zi);
            return zv;
        }
        let mut pos = thi;
        if pos > tlo && self.sinsts[(pos - 1) as usize].op == m::MI_JMP {
            pos -= 1;
        }
        zi.line_idx = if pos > tlo {
            self.sinsts[(pos - 1) as usize].line_idx
        } else {
            0
        };
        let old_len = self.sinsts.len();
        self.sinsts.push(zi);
        let mut m_i = old_len;
        while m_i > pos as usize {
            self.sinsts[m_i] = self.sinsts[m_i - 1];
            m_i -= 1;
        }
        self.sinsts[pos as usize] = zi;
        self.sblks.index_mut(target_sb as usize).insts_hi += 1;
        // Shift every already-emitted staging block at or after `pos` (including
        // synthetic edge-copy blocks allocated at indices above `cur_sb`).
        for b_i in 0..self.sblks.len() {
            if b_i == target_sb as usize {
                continue;
            }
            if b_i == cur_sb as usize {
                self.sblks.index_mut(b_i).insts_lo += 1;
            } else if self.sblks[b_i].insts_hi > self.sblks[b_i].insts_lo && self.sblks[b_i].insts_lo >= pos {
                self.sblks.index_mut(b_i).insts_lo += 1;
                self.sblks.index_mut(b_i).insts_hi += 1;
            }
        }
        return zv;
    }

    fn emit_ones_vec(self: &mut Self, mf: &mut m::MirFn, nb: u32, remat: bool) u32 {
        let v = mf.new_vec_vreg(nb as u8);
        let mut oi = m::minit(m::MI_FP_MOVI, nb as u8);
        oi.dst = v;
        let base_idx = mf.imm_pool.len() as u32;
        for _ in 0..(nb / 8).max(2) {
            let _ = mf.push_imm(-1);
        }
        oi.imm_idx = base_idx;
        oi.fl |= m::MIF_FP | ast::pick(remat, m::MIF_REMAT, 0u16);
        if remat {
            mf.vreg_remat[(v - m::VREG_BASE) as usize] = true;
        }
        self.emit(oi);
        return v;
    }

    fn get_ones_vec(self: &mut Self, mf: &mut m::MirFn, st: &mut BlkAvxState, nb: u32) u32 {
        if nb == 32 {
            if st.ones32 == m::NO_REG {
                st.ones32 = self.emit_ones_vec(mf, 32, false);
            }
            return st.ones32;
        }
        if st.ones16 == m::NO_REG {
            st.ones16 = self.emit_ones_vec(mf, 16, false);
        }
        return st.ones16;
    }

    fn emit_vec_fma(self: &mut Self, mf: &mut m::MirFn, i: u32, ty: u8, dst: u32, va: Value, vb: Value, vc: Value) {
        let nb = type_bytes(ty, 8);
        let (aux, s0, s1, sb) = if self.dies_at(vc, i) || !self.dies_at(va, i) && !self.dies_at(vb, i) {
            (1u32, self.use_vreg(vc), self.use_vreg(va), self.use_vreg(vb))
        } else if self.dies_at(va, i) {
            (2u32, self.use_vreg(va), self.use_vreg(vb), self.use_vreg(vc))
        } else {
            (3u32, self.use_vreg(vb), self.use_vreg(va), self.use_vreg(vc))
        };
        let ms = m::MirSimd {
            kind: m::MS_VEC_FMA,
            ty: ty,
            src_ty: ty,
            src_ty2: T_NONE,
            aux: aux,
            clob: 0,
            imm0: 0,
            imm1: 0,
            w_lo: 0,
            w_len: 0,
        };
        self.emit_simd(mf, ms, nb as u8, dst, s0, s1, sb, m::NO_REG, m::MIF_FP | m::MIF_TIED);
    }

    fn load_scalar_lane(self: &mut Self, mf: &mut m::MirFn, off: i32, k: u32, lt: u8, sg: bool, raw: bool) u32 {
        let eb = type_bytes(lt, 8);
        let disp = off + (k * eb) as i32;
        if is_float(lt) && !raw {
            let v = mf.new_vreg(true);
            let mut ld = m::minit(m::MI_FP_LOAD, eb as u8);
            ld.dst = v;
            ld.base = m::MEM_RSP;
            ld.disp = disp;
            ld.fl |= m::MIF_FP;
            self.emit(ld);
            return v;
        }
        let v = mf.new_vreg(false);
        if eb < 8 && sg && !raw {
            let mut ld = m::minit(m::MI_MOVSX_M, 8);
            ld.sub = eb as u8;
            ld.dst = v;
            ld.base = m::MEM_RSP;
            ld.disp = disp;
            self.emit(ld);
        } else {
            let mut ld = m::minit(m::MI_LOAD, eb as u8);
            ld.dst = v;
            ld.base = m::MEM_RSP;
            ld.disp = disp;
            self.emit(ld);
        }
        return v;
    }

    fn store_scalar_lane(self: &mut Self, val: u32, off: i32, k: u32, lt: u8, raw: bool) {
        let eb = type_bytes(lt, 8);
        let disp = off + (k * eb) as i32;
        if is_float(lt) && !raw {
            let mut st = m::minit(m::MI_FP_STORE, eb as u8);
            st.src0 = val;
            st.base = m::MEM_RSP;
            st.disp = disp;
            st.fl |= m::MIF_FP;
            self.emit(st);
        } else {
            let mut st = m::minit(m::MI_STORE, eb as u8);
            st.src0 = val;
            st.base = m::MEM_RSP;
            st.disp = disp;
            self.emit(st);
        }
    }

    fn emit_vec_bin_one(
        self: &mut Self,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        op: u8,
        ty: u8,
        dst: u32,
        va: u32,
        vb: u32,
        sh_imm: u32,
        rhs_splat: bool,
        tie_phi: bool,
    ) {
        let lt = lane_type(ty);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(ty, 8);
        let is_un = op == O_NEG || op == O_NOT || op == O_FNEG || op == O_FSQRT;
        let is_mulh32 = (op == O_MULHS || op == O_MULHU) && eb == 4 && !is_float(lt);
        let is_mul32_sse2 = op == O_MUL && eb == 4 && nb == 16 && !is_float(lt) && !cfg.avx && !cfg.cpu.sse41;
        let mut clob: u64 = 0;
        let mut fl: u16 = m::MIF_FP;
        if is_mulh32 {
            clob = xsimd::CLOB_V3 | xsimd::CLOB_G1;
            fl |= m::MIF_EARLY_CLOB;
        } else if is_mul32_sse2 {
            clob = xsimd::CLOB_V2;
            fl |= m::MIF_EARLY_CLOB;
        } else if op == O_FNEG {
            if !cfg.avx && nb <= 16 {
                fl |= m::MIF_TIED;
            }
        } else if op == O_NEG || op == O_NOT {
            clob = xsimd::CLOB_V1;
            fl |= m::MIF_EARLY_CLOB;
        } else if !is_un && (!cfg.avx && nb <= 16 && op != O_SHL && op != O_LSHR && op != O_ASHR || tie_phi && nb >= 32 && va != vb) {
            fl |= m::MIF_TIED;
        }
        let ms = m::MirSimd {
            kind: m::MS_VEC_BIN,
            ty: ty,
            src_ty: ty,
            src_ty2: T_NONE,
            aux: op as u32 | ast::pick(rhs_splat, 0x200u32, 0u32),
            clob: clob,
            imm0: sh_imm,
            imm1: 0,
            w_lo: 0,
            w_len: 0,
        };
        self.emit_simd(mf, ms, nb as u8, dst, va, ast::pick(is_un, m::NO_REG, vb), m::NO_REG, m::NO_REG, fl);
    }

    // Lower vector unary/binary arithmetic, shifts, `fma`, and `addsub` ops into
    // in-register `MS_BIN`/`MS_FMA` MIR nodes (splitting into paired 128-bit XMM
    // ops when 256-bit AVX is absent) or scalarized stack-slot loops as fallback.
    pub(module) fn lower_vec_arith(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
        st: &mut BlkAvxState,
    ) {
        self.upgrade_splat(cr, cfg, mf, t.a);
        self.upgrade_splat(cr, cfg, mf, t.b);
        self.upgrade_splat(cr, cfg, mf, t.c);
        let b = cr.b();
        let op = t.op;
        let ty = t.ty;
        let lt = lane_type(ty);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(ty, 8);
        let n = lanes(ty);

        if op == O_AND && i as usize < st.andn_vcmp.len() && st.andn_vcmp[i as usize] != NONE {
            let vi = st.andn_vcmp[i as usize];
            let vt_inst = b.insts[vi as usize];
            let other_v = if t.b == vi {
                t.a
            } else {
                t.b
            };
            let eq_v = mf.new_vec_vreg(nb as u8);
            self.emit_vcmp_eq_or_reg(cr, cfg, mf, vi, vt_inst, eq_v, C_EQ);
            let ms = m::MirSimd {
                kind: m::MS_VEC_BIN,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: 0x103,
                clob: 0,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            let fl = m::MIF_FP | ast::pick(!cfg.avx && nb <= 16, m::MIF_TIED, 0u16);
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                eq_v,
                self.use_vreg(other_v),
                m::NO_REG,
                m::NO_REG,
                fl,
            );
            return;
        }

        if op == O_MUL && eb == 4 && nb == 16 && !is_float(lt) && !cfg.avx && !cfg.cpu.sse41 && xsimd::in_reg_of(
            cfg.cpu,
            ty,
        ) {
            let mut k_val: u32 = 0;
            let mut var_v = VNONE;
            for side in 0..2u32 {
                let cv = ast::pick(side == 0, t.b, t.a);
                let vv = ast::pick(side == 0, t.a, t.b);
                if cv == VNONE || (cv & (VPARAM | VFLAG)) != 0 {
                    continue;
                }
                let ct = b.insts[cv as usize];
                if ct.op == O_WCONST && ct.b >= 2 {
                    let w0 = b.words[ct.a as usize];
                    let w1 = b.words[ct.a as usize + 1];
                    let lane = w0 as u32;
                    let rep = lane as u64 | lane as u64 << 32;
                    if w0 == rep && w1 == rep {
                        k_val = lane;
                        var_v = vv;
                        break;
                    }
                } else if ct.op == O_SPLAT && ct.a != VNONE && (ct.a & (VPARAM | VFLAG)) == 0 {
                    let mut kv: u64 = 0;
                    if lv::const_of(b, ct.a, &mut kv) {
                        k_val = kv as u32;
                        var_v = vv;
                        break;
                    }
                }
            }
            if var_v != VNONE && k_val >= 3 {
                let vx = self.use_vreg(var_v);
                if k_val == 3 {
                    let t2 = mf.new_vreg(true);
                    self.emit_vec_bin(m::FP_PADDD, t2, vx, vx);
                    self.emit_vec_bin(m::FP_PADDD, self.inst_vreg[i as usize], t2, vx);
                    return;
                }
                let km1 = k_val - 1;
                let kp1 = k_val + 1;
                if (km1 & km1 - 1) == 0 {
                    let mut sh_amt: i32 = 0;
                    while 1u32 << sh_amt as u32 < km1 {
                        sh_amt += 1;
                    }
                    let ts = mf.new_vreg(true);
                    let mut sh = m::minit(m::MI_FP_ALU_RR, 16);
                    sh.sub = m::FP_PSLLD_I;
                    sh.dst = ts;
                    sh.src0 = vx;
                    sh.disp = sh_amt;
                    sh.fl |= m::MIF_FP | m::MIF_TIED;
                    self.emit(sh);
                    self.emit_vec_bin(m::FP_PADDD, self.inst_vreg[i as usize], ts, vx);
                    return;
                }
                if kp1 != 0 && (kp1 & kp1 - 1) == 0 {
                    let mut sh_amt: i32 = 0;
                    while 1u32 << sh_amt as u32 < kp1 {
                        sh_amt += 1;
                    }
                    let ts = mf.new_vreg(true);
                    let mut sh = m::minit(m::MI_FP_ALU_RR, 16);
                    sh.sub = m::FP_PSLLD_I;
                    sh.dst = ts;
                    sh.src0 = vx;
                    sh.disp = sh_amt;
                    sh.fl |= m::MIF_FP | m::MIF_TIED;
                    self.emit(sh);
                    self.emit_vec_bin(m::FP_PSUBD, self.inst_vreg[i as usize], ts, vx);
                    return;
                }
            }
        }

        if op == O_NEG && cfg.avx && !is_float(lt) && xsimd::in_reg_of(cfg.cpu, ty) && (nb == 16 || nb == 32 || nb == 64) {
            let zv = mf.new_vec_vreg(nb as u8);
            let mut zi = m::minit(m::MI_FP_MOVI, nb as u8);
            zi.dst = zv;
            let base_idx = mf.imm_pool.len() as u32;
            for _ in 0..(nb / 8).max(2) {
                let _ = mf.push_imm(0);
            }
            zi.imm_idx = base_idx;
            zi.fl |= m::MIF_FP | m::MIF_REMAT;
            mf.vreg_remat[(zv - m::VREG_BASE) as usize] = true;
            self.emit(zi);
            self.emit_vec_bin_one(
                cfg,
                mf,
                O_SUB,
                ty,
                self.inst_vreg[i as usize],
                zv,
                self.use_vreg(t.a),
                NONE,
                false,
                false,
            );
            return;
        }

        if op == O_FMA {
            if xsimd::in_reg_of(cfg.cpu, ty) && cfg.cpu.fma {
                self.emit_vec_fma(mf, i, ty, self.inst_vreg[i as usize], t.a, t.b, t.c);
                return;
            }
            let oa = self.vec_to_slot(cr, cfg, mf, t.a, ty);
            let ob = self.vec_to_slot(cr, cfg, mf, t.b, ty);
            let oc = self.vec_to_slot(cr, cfg, mf, t.c, ty);
            let od = self.vec_dst_slot(cr, cfg, i, ty);
            for k in 0..n {
                let la = self.load_scalar_lane(mf, oa, k, lt, false, false);
                let lb = self.load_scalar_lane(mf, ob, k, lt, false, false);
                let lc = self.load_scalar_lane(mf, oc, k, lt, false, false);
                let res = mf.new_vreg(true);
                if cfg.cpu.fma {
                    let mut fi = m::minit(m::MI_FMA, eb as u8);
                    fi.dst = res;
                    fi.src0 = lc;
                    fi.src1 = la;
                    fi.base = lb;
                    fi.fl |= m::MIF_FP | m::MIF_TIED;
                    self.emit(fi);
                } else {
                    let prod = mf.new_vreg(true);
                    let mut m0 = m::minit(m::MI_FP_ALU_RR, eb as u8);
                    m0.sub = m::FP_MUL;
                    m0.dst = prod;
                    m0.src0 = la;
                    m0.src1 = lb;
                    m0.fl |= m::MIF_FP | ast::pick(!cfg.avx, m::MIF_TIED, 0u16);
                    self.emit(m0);
                    let mut a0 = m::minit(m::MI_FP_ALU_RR, eb as u8);
                    a0.sub = m::FP_ADD;
                    a0.dst = res;
                    a0.src0 = prod;
                    a0.src1 = lc;
                    a0.fl |= m::MIF_FP | ast::pick(!cfg.avx, m::MIF_TIED, 0u16);
                    self.emit(a0);
                }
                self.store_scalar_lane(res, od, k, lt, false);
            }
            self.vec_from_slot(cfg, mf, i, ty, od);
            return;
        }

        let sh_imm = if op == O_SHL || op == O_LSHR || op == O_ASHR {
            lv::vec_shift_amount(b, t)
        } else {
            NONE
        };

        if self.bcst_load[i as usize] != NONE {
            let ld_v = self.bcst_load[i as usize];
            let sp_v = self.bcst_splat[i as usize];
            let reg_v = if t.b == sp_v {
                t.a
            } else {
                t.b
            };
            let lt2 = b.insts[ld_v as usize];
            let mem = self.resolve_addr(cr, mf, lt2.a, lt2.c as i32);
            let ms = m::MirSimd {
                kind: m::MS_VEC_BIN_BCST,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: op,
                clob: 0,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd_mem(mf, ms, nb as u8, self.inst_vreg[i as usize], self.use_vreg(reg_v), mem, m::MIF_FP);
            return;
        }

        if xsimd::in_reg_of(cfg.cpu, ty) && nb >= 16 && t.b != VNONE && (op == O_ADD || op == O_SUB || op == O_AND || op == O_OR || op == O_XOR || op == O_FADD || op == O_FSUB || op == O_FMUL || op == O_FDIV || op == O_MUL && (eb == 2 || eb == 4 && (cfg.avx || cfg.cpu.sse41))) && xsimd::vec_bin_reg_of(
            cfg.cpu,
            b,
            t,
        ) {
            let comm = op == O_ADD || op == O_MUL || op == O_AND || op == O_OR || op == O_XOR || op == O_FADD || op == O_FMUL;
            let lb = (t.b & (VPARAM | VFLAG)) == 0 && self.fold_load[t.b as usize] == i;
            let la = !lb && comm && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.fold_load[t.a as usize] == i;
            if lb || la {
                let (ld_v, reg_v) = if lb {
                    (t.b, t.a)
                } else {
                    (t.a, t.b)
                };
                let lt2 = b.insts[ld_v as usize];
                let mem = self.resolve_addr(cr, mf, lt2.a, lt2.c as i32);
                let ms = m::MirSimd {
                    kind: m::MS_VEC_BIN_MEM,
                    ty: ty,
                    src_ty: ty,
                    src_ty2: T_NONE,
                    aux: op,
                    clob: 0,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                let fl = m::MIF_FP | ast::pick(!cfg.avx && nb <= 16, m::MIF_TIED, 0u16);
                self.emit_simd_mem(mf, ms, nb as u8, self.inst_vreg[i as usize], self.use_vreg(reg_v), mem, fl);
                return;
            }
            let cb = (t.b & (VPARAM | VFLAG)) == 0 && b.insts[t.b as usize].op == O_WCONST && !zero_vec(b, t.b);
            let ca = !cb && comm && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && b.insts[t.a as usize].op == O_WCONST && !zero_vec(
                b,
                t.a,
            );
            if cb || ca {
                let (wc_v, reg_v) = if cb {
                    (t.b, t.a)
                } else {
                    (t.a, t.b)
                };
                let wt = b.insts[wc_v as usize];
                let wn = (nb / 8).max(2) as usize;
                let mut all1 = true;
                let w_lo = mf.imm_pool.len() as u32;
                for wi in 0..wn {
                    let w = if wi < wt.b as usize {
                        b.words[wt.a as usize + wi]
                    } else {
                        0u64
                    };
                    if w != ~0u64 {
                        all1 = false;
                    }
                    let _ = mf.push_imm(w as i64);
                }
                if !all1 {
                    let ms = m::MirSimd {
                        kind: m::MS_VEC_BIN_MEM,
                        ty: ty,
                        src_ty: ty,
                        src_ty2: T_NONE,
                        aux: op,
                        clob: 0,
                        imm0: 0,
                        imm1: 0,
                        w_lo: w_lo,
                        w_len: wn as u16,
                    };
                    let fl = m::MIF_FP | ast::pick(!cfg.avx && nb <= 16, m::MIF_TIED, 0u16);
                    self.emit_simd_mem(
                        mf,
                        ms,
                        nb as u8,
                        self.inst_vreg[i as usize],
                        self.use_vreg(reg_v),
                        MemOp { base: m::MEM_CONST, idx: m::NO_REG, scale: 0, disp: 0 },
                        fl,
                    );
                    return;
                }
            }
        }

        if nb == 16 && !cfg.avx && !is_float(lt) && xsimd::in_reg_of(cfg.cpu, ty) {
            if op == O_ADD || op == O_SUB || op == O_AND || op == O_OR || op == O_XOR {
                let vsub = if op == O_AND {
                    m::FP_PAND
                } else if op == O_OR {
                    m::FP_POR
                } else if op == O_XOR {
                    m::FP_PXOR
                } else if op == O_ADD {
                    if eb == 1 {
                        m::FP_PADDB
                    } else if eb == 2 {
                        m::FP_PADDW
                    } else if eb == 4 {
                        m::FP_PADDD
                    } else {
                        m::FP_PADDQ
                    }
                } else if eb == 1 {
                    m::FP_PSUBB
                } else if eb == 2 {
                    m::FP_PSUBW
                } else if eb == 4 {
                    m::FP_PSUBD
                } else {
                    m::FP_PSUBQ
                };
                self.emit_vec_bin(vsub, self.inst_vreg[i as usize], self.use_vreg(t.a), self.use_vreg(t.b));
                return;
            }
            if op == O_NOT {
                let ones = mf.new_vreg(true);
                let mut oi = m::minit(m::MI_FP_MOVI, 16);
                oi.dst = ones;
                oi.imm_idx = mf.push_imm(-1);
                let _ = mf.push_imm(-1);
                oi.fl |= m::MIF_FP | m::MIF_REMAT;
                mf.vreg_remat[(ones - m::VREG_BASE) as usize] = true;
                self.emit(oi);
                self.emit_vec_bin(m::FP_PXOR, self.inst_vreg[i as usize], self.use_vreg(t.a), ones);
                return;
            }
            if (op == O_SHL || op == O_LSHR || op == O_ASHR) && sh_imm != NONE && eb >= 2 && !(op == O_ASHR && eb == 8) {
                let ssub = if op == O_SHL {
                    if eb == 2 {
                        m::FP_PSLLW_I
                    } else if eb == 4 {
                        m::FP_PSLLD_I
                    } else {
                        m::FP_PSLLQ_I
                    }
                } else if op == O_LSHR {
                    if eb == 2 {
                        m::FP_PSRLW_I
                    } else if eb == 4 {
                        m::FP_PSRLD_I
                    } else {
                        m::FP_PSRLQ_I
                    }
                } else if eb == 2 {
                    m::FP_PSRAW_I
                } else {
                    m::FP_PSRAD_I
                };
                let mut sh = m::minit(m::MI_FP_ALU_RR, 16);
                sh.sub = ssub;
                sh.dst = self.inst_vreg[i as usize];
                sh.src0 = self.use_vreg(t.a);
                sh.disp = sh_imm as i32;
                sh.fl |= m::MIF_FP | m::MIF_TIED;
                self.emit(sh);
                return;
            }
        }

        if xsimd::in_reg_of(cfg.cpu, ty) && xsimd::vec_bin_reg_of(cfg.cpu, b, t) {
            let comm = op == O_ADD || op == O_MUL || op == O_AND || op == O_OR || op == O_XOR || op == O_FADD || op == O_FMUL;
            let b_is_splat = t.b != VNONE && (t.b & (VPARAM | VFLAG)) == 0 && b.insts[t.b as usize].op == O_SPLAT;
            let a_is_splat = t.a != VNONE && (t.a & (VPARAM | VFLAG)) == 0 && b.insts[t.a as usize].op == O_SPLAT;
            let a_phi_dies = (t.a & VPARAM) != 0 && self.dies_at(t.a, i);
            let b_phi_dies = t.b != VNONE && (t.b & VPARAM) != 0 && self.dies_at(t.b, i);
            let swap_ab = t.b != VNONE && comm && (a_is_splat && !b_is_splat || !b_is_splat && (nb >= 32 && b_phi_dies && !a_phi_dies || !cfg.avx && nb <= 16 && self.dies_at(
                t.b,
                i,
            ) && !self.dies_at(t.a, i)));
            let (sa, sb, rhs_sp, tie_phi) = if swap_ab {
                (self.use_vreg(t.b), self.use_vreg(t.a), a_is_splat, b_phi_dies)
            } else {
                (
                    self.use_vreg(t.a),
                    if t.b != VNONE {
                        self.use_vreg(t.b)
                    } else {
                        m::NO_REG
                    },
                    b_is_splat,
                    a_phi_dies
                )
            };
            self.emit_vec_bin_one(cfg, mf, op, ty, self.inst_vreg[i as usize], sa, sb, sh_imm, rhs_sp, tie_phi);
            return;
        }

        if vec_is_pair(cfg.cpu, ty) {
            let hty = vec_type(lt, n / 2);
            let mut ht = t;
            ht.ty = hty;
            if xsimd::vec_bin_reg_of(cfg.cpu, b, ht) && !(op == O_SHL || op == O_LSHR || op == O_ASHR) || (op == O_SHL || op == O_LSHR || op == O_ASHR) && sh_imm != NONE && eb >= 2 && !(op == O_ASHR && eb == 8) {
                let vblo = if t.b != VNONE {
                    self.use_vreg(t.b)
                } else {
                    m::NO_REG
                };
                let vbhi = if t.b != VNONE {
                    self.use_vreg_hi(t.b)
                } else {
                    m::NO_REG
                };
                self.emit_vec_bin_one(
                    cfg,
                    mf,
                    op,
                    hty,
                    self.inst_vreg[i as usize],
                    self.use_vreg(t.a),
                    vblo,
                    sh_imm,
                    false,
                    false,
                );
                self.emit_vec_bin_one(
                    cfg,
                    mf,
                    op,
                    hty,
                    self.inst_vreg_hi[i as usize],
                    self.use_vreg_hi(t.a),
                    vbhi,
                    sh_imm,
                    false,
                    false,
                );
                return;
            }
        }

        let is_un = op == O_NEG || op == O_NOT || op == O_FNEG || op == O_FSQRT;
        let oa = self.vec_to_slot(cr, cfg, mf, t.a, ty);
        let ob = if !is_un && t.b != VNONE {
            self.vec_to_slot(cr, cfg, mf, t.b, ty)
        } else {
            0i32
        };
        let od = self.vec_dst_slot(cr, cfg, i, ty);
        if is_float(lt) {
            let fsub = if op == O_FADD {
                m::FP_ADD
            } else if op == O_FSUB {
                m::FP_SUB
            } else if op == O_FMUL {
                m::FP_MUL
            } else if op == O_FDIV {
                m::FP_DIV
            } else if op == O_FSQRT {
                m::FP_SQRT
            } else {
                m::FP_NEG
            };
            for k in 0..n {
                let la = self.load_scalar_lane(mf, oa, k, lt, false, false);
                let res = mf.new_vreg(true);
                let mut fi = m::minit(m::MI_FP_ALU_RR, eb as u8);
                fi.sub = fsub;
                fi.dst = res;
                fi.src0 = la;
                if !is_un {
                    fi.src1 = self.load_scalar_lane(mf, ob, k, lt, false, false);
                }
                fi.fl |= m::MIF_FP | ast::pick(op == O_FSQRT || cfg.avx, 0u16, m::MIF_TIED);
                self.emit(fi);
                self.store_scalar_lane(res, od, k, lt, false);
            }
            self.vec_from_slot(cfg, mf, i, ty, od);
            return;
        }
        let sg = op == O_ASHR || op == O_SDIV || op == O_SREM || op == O_MULHS;
        for k in 0..n {
            let la = self.load_scalar_lane(mf, oa, k, lt, sg, false);
            let res = mf.new_vreg(false);
            if op == O_NEG || op == O_NOT {
                let mut ui = m::minit(m::MI_UNARY, 8);
                ui.sub = ast::pick(op == O_NEG, x::NEG as u8, x::NOT as u8);
                ui.dst = res;
                ui.src0 = la;
                ui.fl |= m::MIF_TIED | ast::pick(op == O_NEG, m::MIF_WFLAGS, 0u16);
                self.emit(ui);
            } else {
                let lb = self.load_scalar_lane(mf, ob, k, lt, sg, false);
                if op == O_ADD || op == O_SUB || op == O_AND || op == O_OR || op == O_XOR {
                    let mut ai = m::minit(m::MI_ALU_RR, 8);
                    ai.sub = if op == O_ADD {
                        x::ADD as u8
                    } else if op == O_SUB {
                        x::SUB as u8
                    } else if op == O_AND {
                        x::AND as u8
                    } else if op == O_OR {
                        x::OR as u8
                    } else {
                        x::XOR as u8
                    };
                    ai.dst = res;
                    ai.src0 = la;
                    ai.src1 = lb;
                    ai.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(ai);
                } else if op == O_MUL {
                    let mut mi = m::minit(m::MI_IMUL_RR, 8);
                    mi.dst = res;
                    mi.src0 = la;
                    mi.src1 = lb;
                    mi.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(mi);
                } else if op == O_MULHS || op == O_MULHU {
                    if eb < 8 {
                        let prod = mf.new_vreg(false);
                        let mut mi = m::minit(m::MI_IMUL_RR, 8);
                        mi.dst = prod;
                        mi.src0 = la;
                        mi.src1 = lb;
                        mi.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        self.emit(mi);
                        let mut shi = m::minit(m::MI_SHIFT_RI, 8);
                        shi.sub = x::SHR as u8;
                        shi.dst = res;
                        shi.src0 = prod;
                        shi.imm_idx = mf.push_imm(eb * 8);
                        shi.disp = (eb * 8) as i32;
                        shi.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        self.emit(shi);
                    } else {
                        self.emit_copy(x::RAX, la, 8, false);
                        let mut mi = m::minit(m::MI_IDIV, 8);
                        mi.sub = ast::pick(op == O_MULHS, m::DIV_SMUL, m::DIV_UMUL);
                        mi.src0 = lb;
                        mi.fl |= m::MIF_WFLAGS;
                        self.emit(mi);
                        self.emit_copy(res, x::RDX, 8, false);
                    }
                } else if op == O_SHL || op == O_LSHR || op == O_ASHR {
                    let sop = if op == O_SHL {
                        x::SHL as u8
                    } else if op == O_LSHR {
                        x::SHR as u8
                    } else {
                        x::SAR as u8
                    };
                    self.emit_copy(x::RCX, lb, 4, false);
                    let mut shi = m::minit(m::MI_SHIFT_CL, 8);
                    shi.sub = sop;
                    shi.dst = res;
                    shi.src0 = la;
                    shi.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(shi);
                } else {
                    let dsub = if op == O_UDIV {
                        m::DIV_UDIV
                    } else if op == O_SDIV {
                        m::DIV_SDIV
                    } else if op == O_UREM {
                        m::DIV_UREM
                    } else {
                        m::DIV_SREM
                    };
                    self.emit_copy(x::RAX, la, 8, false);
                    let mut di = m::minit(m::MI_IDIV, 8);
                    di.sub = dsub;
                    di.src0 = lb;
                    di.fl |= m::MIF_WFLAGS;
                    self.emit(di);
                    self.emit_copy(res, ast::pick(op == O_SDIV || op == O_UDIV, x::RAX, x::RDX), 8, false);
                }
            }
            self.store_scalar_lane(res, od, k, lt, false);
        }
        self.vec_from_slot(cfg, mf, i, ty, od);
    }

    fn try_emit_vcmp_mem(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
        dst: u32,
        cc: u16,
    ) bool {
        let b = cr.b();
        let vt = b.type_of(t.a);
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(vt, 8);
        let fl = is_float(lt);
        if !xsimd::in_reg_of(cfg.cpu, vt) || nb != 16 && nb != 32 && nb != 64 {
            return false;
        }
        let mirror: u16 = if fl {
            if cc == C_OEQ {
                C_OEQ
            } else if cc == C_UNE {
                C_UNE
            } else if cc == C_OLT {
                C_OGT
            } else if cc == C_OGT {
                C_OLT
            } else if cc == C_OLE {
                C_OGE
            } else if cc == C_OGE {
                C_OLE
            } else {
                0xFFFFu16
            }
        } else if cc == C_EQ {
            C_EQ
        } else if cc == C_NE {
            C_NE
        } else if cc == C_SLT {
            C_SGT
        } else if cc == C_SGT {
            C_SLT
        } else if cc == C_SLE {
            C_SGE
        } else if cc == C_SGE {
            C_SLE
        } else if cc == C_ULT {
            C_UGT
        } else if cc == C_UGT {
            C_ULT
        } else if cc == C_ULE {
            C_UGE
        } else if cc == C_UGE {
            C_ULE
        } else {
            0xFFFFu16
        };
        let ok_cc = can_vcmp_mem_cc(nb, fl, eb, cfg.avx, cc);
        let ok_m = can_vcmp_mem_cc(nb, fl, eb, cfg.avx, mirror);
        let lb = ok_cc && (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.fold_load[t.b as usize] == i;
        let la = !lb && ok_m && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && self.fold_load[t.a as usize] == i;
        if lb || la {
            let (ld_v, reg_v, eff_cc) = if lb {
                (t.b, t.a, cc)
            } else {
                (t.a, t.b, mirror)
            };
            let lt2 = b.insts[ld_v as usize];
            let mem = self.resolve_addr(cr, mf, lt2.a, lt2.c as i32);
            let ms = m::MirSimd {
                kind: m::MS_VCMP_MEM,
                ty: t.ty,
                src_ty: vt,
                src_ty2: T_NONE,
                aux: eff_cc,
                clob: 0,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            let mfl = m::MIF_FP | ast::pick(!cfg.avx && nb <= 16, m::MIF_TIED, 0u16);
            self.emit_simd_mem(mf, ms, nb as u8, dst, self.use_vreg(reg_v), mem, mfl);
            return true;
        }
        let cb = ok_cc && (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && b.insts[t.b as usize].op == O_WCONST && !zero_vec(
            b,
            t.b,
        );
        let ca = !cb && ok_m && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && b.insts[t.a as usize].op == O_WCONST && !zero_vec(
            b,
            t.a,
        );
        if cb || ca {
            let (wc_v, reg_v, eff_cc) = if cb {
                (t.b, t.a, cc)
            } else {
                (t.a, t.b, mirror)
            };
            let wt = b.insts[wc_v as usize];
            let wn = (nb / 8).max(2) as usize;
            let mut all1 = true;
            let w_lo = mf.imm_pool.len() as u32;
            for wi in 0..wn {
                let w = if wi < wt.b as usize {
                    b.words[wt.a as usize + wi]
                } else {
                    0u64
                };
                if w != ~0u64 {
                    all1 = false;
                }
                let _ = mf.push_imm(w as i64);
            }
            if !all1 {
                let ms = m::MirSimd {
                    kind: m::MS_VCMP_MEM,
                    ty: t.ty,
                    src_ty: vt,
                    src_ty2: T_NONE,
                    aux: eff_cc,
                    clob: 0,
                    imm0: 0,
                    imm1: 0,
                    w_lo: w_lo,
                    w_len: wn as u16,
                };
                let mfl = m::MIF_FP | ast::pick(!cfg.avx && nb <= 16, m::MIF_TIED, 0u16);
                self.emit_simd_mem(
                    mf,
                    ms,
                    nb as u8,
                    dst,
                    self.use_vreg(reg_v),
                    MemOp { base: m::MEM_CONST, idx: m::NO_REG, scale: 0, disp: 0 },
                    mfl,
                );
                return true;
            }
        }
        return false;
    }

    fn emit_vcmp_eq_or_reg(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
        dst: u32,
        cc: u16,
    ) {
        if self.try_emit_vcmp_mem(cr, cfg, mf, i, t, dst, cc) {
            return;
        }
        let b = cr.b();
        let vt = b.type_of(t.a);
        let nb = type_bytes(vt, 8);
        if !cfg.avx && nb == 16 && !is_float(lane_type(vt)) {
            self.emit_vec_cmp(mf, dst, type_bytes(lane_type(vt), 8), cc, self.use_vreg(t.a), self.use_vreg(t.b));
            return;
        }
        let ms = m::MirSimd {
            kind: m::MS_VCMP,
            ty: t.ty,
            src_ty: vt,
            src_ty2: T_NONE,
            aux: cc,
            clob: 0,
            imm0: 0,
            imm1: 0,
            w_lo: 0,
            w_len: 0,
        };
        self.emit_simd(mf, ms, nb as u8, dst, self.use_vreg(t.a), self.use_vreg(t.b), m::NO_REG, m::NO_REG, m::MIF_FP);
    }

    // Lower elementwise vector comparison (`O_VCMP`) into an in-register mask
    // vector (folding memory operands or emitting directly to AVX-512 `k1` when
    // flagged by `analyze`), paired XMM halves, or scalarized fallback.
    pub(module) fn lower_vec_vcmp(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
        st: &mut BlkAvxState,
    ) {
        self.upgrade_splat(cr, cfg, mf, t.a);
        self.upgrade_splat(cr, cfg, mf, t.b);
        let b = cr.b();
        let vt = b.type_of(t.a);
        let lt = lane_type(vt);
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(vt, 8);
        let fl = is_float(lt);
        if cfg.avx && !fl && (nb == 16 || nb == 32) && t.aux == C_NE && xsimd::in_reg_of(cfg.cpu, vt) {
            let eq_v = mf.new_vec_vreg(nb as u8);
            self.emit_vcmp_eq_or_reg(cr, cfg, mf, i, t, eq_v, C_EQ);
            let ones_v = self.get_ones_vec(mf, st, nb);
            self.emit_vec_bin_one(cfg, mf, O_XOR, t.ty, self.inst_vreg[i as usize], eq_v, ones_v, NONE, false, false);
            return;
        }
        if self.try_emit_vcmp_mem(cr, cfg, mf, i, t, self.inst_vreg[i as usize], t.aux) {
            return;
        }
        let use_pmin_ord = eb < 8 && (t.aux == C_SGE || t.aux == C_SLE || t.aux == C_UGE || t.aux == C_ULE) && (cfg.cpu.sse41 || eb == 1 && (t.aux == C_UGE || t.aux == C_ULE) || eb == 2 && (t.aux == C_SGE || t.aux == C_SLE));
        if nb == 16 && !cfg.avx && !fl && !use_pmin_ord && xsimd::in_reg_of(cfg.cpu, vt) && is_supported_vcmp_cond(
            eb,
            t.aux,
        ) {
            self.emit_vec_cmp(mf, self.inst_vreg[i as usize], eb, t.aux, self.use_vreg(t.a), self.use_vreg(t.b));
            return;
        }
        if xsimd::in_reg_of(cfg.cpu, vt) && (nb >= 32 || fl || eb < 8 || cfg.avx || t.aux == C_EQ || t.aux == C_NE) {
            let simple_no_clob = nb == 64 || cfg.avx && (fl || t.aux == C_EQ || t.aux == C_SGT || t.aux == C_SLT);
            let pmin_1clob = !simple_no_clob && cfg.avx && !fl && eb < 8 && (t.aux == C_SGE || t.aux == C_SLE || t.aux == C_UGE || t.aux == C_ULE);
            let neg_sv1 = !simple_no_clob && cfg.avx && !fl && eb == 8 && (t.aux == C_SGE || t.aux == C_SLE);
            let clob = if simple_no_clob {
                0u64
            } else if pmin_1clob {
                xsimd::CLOB_V1
            } else if neg_sv1 {
                1u64 << (m::FP_BASE + xsimd::SV1 as u32) as u64
            } else {
                xsimd::CLOB_V3 | xsimd::CLOB_G1
            };
            let vfl = m::MIF_FP | ast::pick(clob != 0, m::MIF_EARLY_CLOB, 0u16);
            let saved_k1_cc = self.k1_cc;
            let saved_k1_a = self.k1_a;
            let saved_k1_b = self.k1_b;
            let saved_k1_ty = self.k1_ty;
            let ms = m::MirSimd {
                kind: m::MS_VCMP,
                ty: t.ty,
                src_ty: vt,
                src_ty2: T_NONE,
                aux: t.aux,
                clob: clob,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(t.a),
                self.use_vreg(t.b),
                m::NO_REG,
                m::NO_REG,
                vfl,
            );
            if nb == 64 {
                self.k1_cc = saved_k1_cc;
                self.k1_a = saved_k1_a;
                self.k1_b = saved_k1_b;
                self.k1_ty = saved_k1_ty;
            }
            return;
        }
        if vec_is_pair(cfg.cpu, vt) && (fl || eb < 8 || t.aux == C_EQ || t.aux == C_NE) {
            let hvt = vec_type(lt, lanes(vt) / 2);
            let hmt = mask_type(hvt);
            let ms = m::MirSimd {
                kind: m::MS_VCMP,
                ty: hmt,
                src_ty: hvt,
                src_ty2: T_NONE,
                aux: t.aux,
                clob: xsimd::CLOB_V3 | xsimd::CLOB_G1,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                16,
                self.inst_vreg[i as usize],
                self.use_vreg(t.a),
                self.use_vreg(t.b),
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            self.emit_simd(
                mf,
                ms,
                16,
                self.inst_vreg_hi[i as usize],
                self.use_vreg_hi(t.a),
                self.use_vreg_hi(t.b),
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        let oa = self.vec_to_slot(cr, cfg, mf, t.a, vt);
        let ob = self.vec_to_slot(cr, cfg, mf, t.b, vt);
        let od = self.vec_dst_slot(cr, cfg, i, t.ty);
        let ml = lane_type(t.ty);
        let n = lanes(vt);
        let cc = t.aux;
        let sg = cc >= C_SLT && cc <= C_SGE;
        for k in 0..n {
            if fl {
                let la = self.load_scalar_lane(mf, oa, k, lt, false, false);
                let lb = self.load_scalar_lane(mf, ob, k, lt, false, false);
                let msk = mf.new_vreg(false);
                if cc == C_OEQ || cc == C_UNE {
                    let mut cmp = m::minit(m::MI_FP_CMP_RR, eb as u8);
                    cmp.src0 = la;
                    cmp.src1 = lb;
                    cmp.fl |= m::MIF_FP | m::MIF_WFLAGS;
                    self.emit(cmp);
                    let b0 = mf.new_vreg(false);
                    let mut s0 = m::minit(m::MI_SETCC, 1);
                    s0.sub = ast::pick(cc == C_OEQ, x::CC_E as u8, x::CC_NE as u8);
                    s0.dst = b0;
                    s0.fl |= m::MIF_RFLAGS;
                    self.emit(s0);
                    let b1 = mf.new_vreg(false);
                    let mut s1 = m::minit(m::MI_SETCC, 1);
                    s1.sub = ast::pick(cc == C_OEQ, x::CC_NP as u8, x::CC_P as u8);
                    s1.dst = b1;
                    s1.fl |= m::MIF_RFLAGS;
                    self.emit(s1);
                    let mut cb = m::minit(m::MI_ALU_RR, 4);
                    cb.sub = ast::pick(cc == C_OEQ, x::AND as u8, x::OR as u8);
                    cb.dst = msk;
                    cb.src0 = b0;
                    cb.src1 = b1;
                    cb.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(cb);
                } else {
                    let swap = cc == C_OLT || cc == C_OLE;
                    let mut cmp = m::minit(m::MI_FP_CMP_RR, eb as u8);
                    cmp.src0 = ast::pick(swap, lb, la);
                    cmp.src1 = ast::pick(swap, la, lb);
                    cmp.fl |= m::MIF_FP | m::MIF_WFLAGS;
                    self.emit(cmp);
                    let mut s0 = m::minit(m::MI_SETCC, 1);
                    s0.sub = if cc == C_OGT || cc == C_OLT {
                        x::CC_A as u8
                    } else {
                        x::CC_AE as u8
                    };
                    s0.dst = msk;
                    s0.fl |= m::MIF_RFLAGS;
                    self.emit(s0);
                }
                let zx = mf.new_vreg(false);
                self.emit_movzx(zx, msk, 1, 8);
                let neg = mf.new_vreg(false);
                let mut ni = m::minit(m::MI_UNARY, 8);
                ni.sub = x::NEG as u8;
                ni.dst = neg;
                ni.src0 = zx;
                ni.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(ni);
                self.store_scalar_lane(neg, od, k, ml, true);
            } else {
                let la = self.load_scalar_lane(mf, oa, k, lt, sg, false);
                let lb = self.load_scalar_lane(mf, ob, k, lt, sg, false);
                let mut cmp = m::minit(m::MI_CMP_RR, 8);
                cmp.src0 = la;
                cmp.src1 = lb;
                cmp.fl |= m::MIF_WFLAGS;
                self.emit(cmp);
                let b0 = mf.new_vreg(false);
                let mut s0 = m::minit(m::MI_SETCC, 1);
                s0.sub = icond(cc) as u8;
                s0.dst = b0;
                s0.fl |= m::MIF_RFLAGS;
                self.emit(s0);
                let zx = mf.new_vreg(false);
                self.emit_movzx(zx, b0, 1, 8);
                let neg = mf.new_vreg(false);
                let mut ni = m::minit(m::MI_UNARY, 8);
                ni.sub = x::NEG as u8;
                ni.dst = neg;
                ni.src0 = zx;
                ni.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(ni);
                self.store_scalar_lane(neg, od, k, ml, true);
            }
        }
        self.vec_from_slot(cfg, mf, i, t.ty, od);
    }

    fn emit_k1_pred(self: &mut Self, mf: &mut m::MirFn, cc: u16, vt: u8, va: Value, vb: Value) {
        if self.k1_ty == vt && self.k1_cc == cc && self.k1_a == va && self.k1_b == vb {
            return;
        }
        let ms = m::MirSimd {
            kind: m::MS_K1_CMP,
            ty: T_NONE,
            src_ty: vt,
            src_ty2: T_NONE,
            aux: cc,
            clob: 0,
            imm0: 0,
            imm1: 0,
            w_lo: 0,
            w_len: 0,
        };
        self.emit_simd(
            mf,
            ms,
            type_bytes(vt, 8) as u8,
            m::NO_REG,
            self.use_vreg(va),
            self.use_vreg(vb),
            m::NO_REG,
            m::NO_REG,
            m::MIF_FP | m::MIF_VOLATILE,
        );
        self.k1_cc = cc;
        self.k1_a = va;
        self.k1_b = vb;
        self.k1_ty = vt;
    }

    // Lower vector lane-select (`O_VSEL`) using fused AVX-512 `k1` masked moves,
    // SSE4.1/AVX `pblendvb`/`blendvp*`, SSE2 bitwise `(a & m) | (b & ~m)`, paired
    // XMM halves, or scalarized slot fallback.
    pub(module) fn lower_vec_vsel(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
        st: &BlkAvxState,
    ) {
        self.upgrade_splat(cr, cfg, mf, t.a);
        self.upgrade_splat(cr, cfg, mf, t.b);
        self.upgrade_splat(cr, cfg, mf, t.c);
        let b = cr.b();
        let ty = t.ty;
        let nb = type_bytes(ty, 8);
        if self.vsel_kcmp[i as usize] != NONE {
            let ct = b.insts[self.vsel_kcmp[i as usize] as usize];
            self.upgrade_splat(cr, cfg, mf, ct.a);
            self.upgrade_splat(cr, cfg, mf, ct.b);
            self.emit_k1_pred(mf, ct.aux, b.type_of(ct.a), ct.a, ct.b);
            if i as usize < st.vsel_malu.len() && st.vsel_malu[i as usize] != NONE {
                let bi = st.vsel_malu[i as usize];
                let bt = b.insts[bi as usize];
                let other = if bt.a == t.c {
                    bt.b
                } else {
                    bt.a
                };
                let ms = m::MirSimd {
                    kind: m::MS_VEC_BIN,
                    ty: ty,
                    src_ty: ty,
                    src_ty2: T_NONE,
                    aux: bt.op as u32 | 0x400u32,
                    clob: 0,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    nb as u8,
                    self.inst_vreg[i as usize],
                    self.use_vreg(t.c),
                    self.use_vreg(other),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_TIED | m::MIF_VOLATILE,
                );
                return;
            }
            let ms = m::MirSimd {
                kind: m::MS_VSEL,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: 2,
                clob: 0,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                m::NO_REG,
                self.use_vreg(t.b),
                self.use_vreg(t.c),
                m::NO_REG,
                m::MIF_FP | m::MIF_VOLATILE,
            );
            return;
        }
        if self.addsub_fsub[i as usize] != NONE {
            let st = b.insts[self.addsub_fsub[i as usize] as usize];
            let ms = m::MirSimd {
                kind: m::MS_VEC_BIN,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: 0x100,
                clob: 0,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            let fl = m::MIF_FP | ast::pick(!cfg.avx && nb <= 16, m::MIF_TIED, 0u16);
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(st.a),
                self.use_vreg(st.b),
                m::NO_REG,
                m::NO_REG,
                fl,
            );
            return;
        }
        if nb == 16 && !cfg.avx && xsimd::in_reg_of(cfg.cpu, ty) {
            let vm = self.use_vreg(t.a);
            let va = self.use_vreg(t.b);
            let vb = self.use_vreg(t.c);
            let t1 = mf.new_vreg(true);
            self.emit_vec_bin(m::FP_PAND, t1, vm, va);
            let t2 = mf.new_vreg(true);
            self.emit_vec_bin(m::FP_PANDN, t2, vm, vb);
            self.emit_vec_bin(m::FP_POR, self.inst_vreg[i as usize], t1, t2);
            return;
        }
        if cfg.cpu.vector >= 32 && (nb == 16 || nb == 32) && xsimd::in_reg_of(cfg.cpu, ty) {
            let mut ma = t.a;
            while ma != VNONE && (ma & (VPARAM | VFLAG)) == 0 && b.insts[ma as usize].op == O_BITCAST {
                ma = b.insts[ma as usize].a;
            }
            if ma != VNONE && (ma & (VPARAM | VFLAG)) == 0 && b.insts[ma as usize].op == O_WCONST {
                let mt = b.insts[ma as usize];
                let nw = mt.b as usize;
                if nw * 8 == nb as usize {
                    let mut ok32 = true;
                    let mut imm: u32 = 0;
                    for wi in 0..nw {
                        let w = b.words[mt.a as usize + wi];
                        let lo32 = w & 0xFFFFFFFFu64;
                        let hi32 = w >> 32;
                        if lo32 != 0 && lo32 != 0xFFFFFFFFu64 || hi32 != 0 && hi32 != 0xFFFFFFFFu64 {
                            ok32 = false;
                            break;
                        }
                        if lo32 != 0 {
                            imm |= 1u32 << (wi * 2) as u32;
                        }
                        if hi32 != 0 {
                            imm |= 1u32 << (wi * 2 + 1) as u32;
                        }
                    }
                    if ok32 {
                        let ms = m::MirSimd {
                            kind: m::MS_VSEL,
                            ty: ty,
                            src_ty: b.type_of(t.a),
                            src_ty2: T_NONE,
                            aux: 4,
                            clob: ast::pick(cfg.cpu.vector == 64, xsimd::CLOB_G1, 0u64),
                            imm0: imm,
                            imm1: 0,
                            w_lo: 0,
                            w_len: 0,
                        };
                        self.emit_simd(
                            mf,
                            ms,
                            nb as u8,
                            self.inst_vreg[i as usize],
                            m::NO_REG,
                            self.use_vreg(t.b),
                            self.use_vreg(t.c),
                            m::NO_REG,
                            m::MIF_FP,
                        );
                        return;
                    }
                }
            }
        }
        let is_lm = lane_mask(b, t.a, lv::MASK_DEPTH);
        if xsimd::in_reg_of(cfg.cpu, ty) {
            let clob = if nb == 64 || (nb == 32 || cfg.avx) && is_lm {
                0u64
            } else {
                xsimd::CLOB_V1
            };
            let ms = m::MirSimd {
                kind: m::MS_VSEL,
                ty: ty,
                src_ty: b.type_of(t.a),
                src_ty2: T_NONE,
                aux: is_lm as u32,
                clob: clob,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(t.a),
                self.use_vreg(t.b),
                self.use_vreg(t.c),
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        if vec_is_pair(cfg.cpu, ty) {
            let hty = vec_type(lane_type(ty), lanes(ty) / 2);
            let ms = m::MirSimd {
                kind: m::MS_VSEL,
                ty: hty,
                src_ty: mask_type(hty),
                src_ty2: T_NONE,
                aux: is_lm as u32,
                clob: xsimd::CLOB_V1,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                16,
                self.inst_vreg[i as usize],
                self.use_vreg(t.a),
                self.use_vreg(t.b),
                self.use_vreg(t.c),
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            self.emit_simd(
                mf,
                ms,
                16,
                self.inst_vreg_hi[i as usize],
                self.use_vreg_hi(t.a),
                self.use_vreg_hi(t.b),
                self.use_vreg_hi(t.c),
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        let om = self.vec_to_slot(cr, cfg, mf, t.a, b.type_of(t.a));
        let oa = self.vec_to_slot(cr, cfg, mf, t.b, ty);
        let ob = self.vec_to_slot(cr, cfg, mf, t.c, ty);
        let od = self.vec_dst_slot(cr, cfg, i, ty);
        let lt = lane_type(ty);
        for k in 0..lanes(ty) {
            let lm = self.load_scalar_lane(mf, om, k, lt, false, true);
            let la = self.load_scalar_lane(mf, oa, k, lt, false, true);
            let lb = self.load_scalar_lane(mf, ob, k, lt, false, true);
            let x1 = mf.new_vreg(false);
            let mut i1 = m::minit(m::MI_ALU_RR, 8);
            i1.sub = x::XOR as u8;
            i1.dst = x1;
            i1.src0 = la;
            i1.src1 = lb;
            i1.fl |= m::MIF_TIED | m::MIF_WFLAGS;
            self.emit(i1);
            let x2 = mf.new_vreg(false);
            let mut i2 = m::minit(m::MI_ALU_RR, 8);
            i2.sub = x::AND as u8;
            i2.dst = x2;
            i2.src0 = x1;
            i2.src1 = lm;
            i2.fl |= m::MIF_TIED | m::MIF_WFLAGS;
            self.emit(i2);
            let x3 = mf.new_vreg(false);
            let mut i3 = m::minit(m::MI_ALU_RR, 8);
            i3.sub = x::XOR as u8;
            i3.dst = x3;
            i3.src0 = x2;
            i3.src1 = lb;
            i3.fl |= m::MIF_TIED | m::MIF_WFLAGS;
            self.emit(i3);
            self.store_scalar_lane(x3, od, k, lt, true);
        }
        self.vec_from_slot(cfg, mf, i, ty, od);
    }

    // Lower `O_VINSERT` and `O_VEXTRACT` single-lane updates/extractions into
    // in-register SIMD lane ops, paired 128-bit XMM half updates, or stack-slot
    // element loads/stores.
    pub(module) fn lower_vec_lane(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
        st: &mut BlkAvxState,
    ) {
        self.upgrade_splat(cr, cfg, mf, t.a);
        self.upgrade_splat(cr, cfg, mf, t.b);
        let b = cr.b();
        if t.op == O_VINSERT {
            let ty = t.ty;
            let lt = lane_type(ty);
            let eb = type_bytes(lt, 8);
            let nb = type_bytes(ty, 8);
            let fl = is_float(lt);
            if vec_is_pair(cfg.cpu, ty) && !fl && (eb == 2 || cfg.cpu.sse41) {
                let half = 16u32 / eb;
                let lane = t.aux as u32;
                let slo = self.use_vreg(t.a);
                let shi = self.use_vreg_hi(t.a);
                let dlo = self.inst_vreg[i as usize];
                let dhi = self.inst_vreg_hi[i as usize];
                let mut ins = m::minit(m::MI_FP_ALU_RR, eb as u8);
                ins.sub = m::FP_PINSR;
                ins.src1 = self.use_vreg(t.b);
                ins.fl |= m::MIF_FP | m::MIF_TIED;
                if lane < half {
                    ins.dst = dlo;
                    ins.src0 = slo;
                    ins.disp = lane as i32;
                    self.emit(ins);
                    self.emit_copy(dhi, shi, 16, true);
                } else {
                    self.emit_copy(dlo, slo, 16, true);
                    ins.dst = dhi;
                    ins.src0 = shi;
                    ins.disp = (lane - half) as i32;
                    self.emit(ins);
                }
                return;
            }
            if xsimd::in_reg_of(cfg.cpu, ty) && nb <= 16 {
                if t.aux == 0 && (eb == 4 || eb == 8) && (t.b & (VPARAM | VFLAG)) == 0 && t.b != VNONE && self.fold_load[t.b as usize] == i {
                    let lt2 = b.insts[t.b as usize];
                    let mem = self.resolve_addr(cr, mf, lt2.a, lt2.c as i32);
                    let mut ld = m::minit(m::MI_FP_LOAD, eb as u8);
                    ld.dst = self.inst_vreg[i as usize];
                    ld.base = mem.base;
                    ld.idx = mem.idx;
                    ld.scale = mem.scale;
                    ld.disp = mem.disp;
                    ld.fl |= m::MIF_FP;
                    self.emit(ld);
                    return;
                }
                if !fl && (eb == 2 || cfg.cpu.sse41) {
                    let mut ins = m::minit(m::MI_FP_ALU_RR, eb as u8);
                    ins.sub = m::FP_PINSR;
                    ins.dst = self.inst_vreg[i as usize];
                    ins.src0 = self.use_vreg(t.a);
                    ins.src1 = self.use_vreg(t.b);
                    ins.disp = t.aux;
                    ins.fl |= m::MIF_FP | m::MIF_TIED;
                    self.emit(ins);
                    return;
                }
                if fl && (lt == T_F64 || t.aux == 0 || cfg.cpu.sse41) {
                    let ms = m::MirSimd {
                        kind: m::MS_VINSERT,
                        ty: ty,
                        src_ty: lt,
                        src_ty2: T_NONE,
                        aux: t.aux,
                        clob: 0,
                        imm0: 0,
                        imm1: 0,
                        w_lo: 0,
                        w_len: 0,
                    };
                    self.emit_simd(
                        mf,
                        ms,
                        nb as u8,
                        self.inst_vreg[i as usize],
                        self.use_vreg(t.a),
                        self.use_vreg(t.b),
                        m::NO_REG,
                        m::NO_REG,
                        m::MIF_FP | m::MIF_TIED,
                    );
                    return;
                }
            }
            if xsimd::in_reg_of(cfg.cpu, ty) && nb > 16 && (fl && (lt == T_F64 || t.aux == 0 || cfg.cpu.sse41) || !fl && (eb == 2 || cfg.cpu.sse41)) {
                let ms = m::MirSimd {
                    kind: m::MS_VINSERT,
                    ty: ty,
                    src_ty: lt,
                    src_ty2: T_NONE,
                    aux: t.aux,
                    clob: xsimd::CLOB_V2,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    nb as u8,
                    self.inst_vreg[i as usize],
                    self.use_vreg(t.a),
                    self.use_vreg(t.b),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_EARLY_CLOB,
                );
                return;
            }
            let od = self.vec_dst_slot(cr, cfg, i, ty);
            self.store_vec_to_mem(cfg, mf, t.a, ty, MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: od }, 0);
            self.store_scalar_lane(self.use_vreg(t.b), od, t.aux, lt, false);
            self.vec_from_slot(cfg, mf, i, ty, od);
            return;
        }
        let vt = b.type_of(t.a);
        let lt = t.ty;
        let eb = type_bytes(lt, 8);
        let nb = type_bytes(vt, 8);
        let fl = is_float(lt);
        if vec_is_pair(cfg.cpu, vt) && (fl || eb >= 2 || cfg.cpu.sse41) {
            let half = 16u32 / eb;
            let raw_lane = t.aux as u32;
            let is_hi = raw_lane >= half;
            let lane = if is_hi {
                raw_lane - half
            } else {
                raw_lane
            };
            let vec = if is_hi {
                self.use_vreg_hi(t.a)
            } else {
                self.use_vreg(t.a)
            };
            self.emit_vextract16(cfg, mf, i, vec, lane, lt, vec_type(lt, half), eb, fl);
            return;
        }
        if xsimd::in_reg_of(cfg.cpu, vt) && nb <= 16 && (fl || eb >= 2 || cfg.cpu.sse41) {
            self.emit_vextract16(cfg, mf, i, self.use_vreg(t.a), t.aux, lt, vt, eb, fl);
            return;
        }
        if xsimd::in_reg_of(cfg.cpu, vt) && nb > 16 && (fl || eb >= 2 || cfg.cpu.sse41) {
            let lanes_128 = 16u32 / eb;
            let raw_lane = t.aux as u32;
            let chunk = (raw_lane / lanes_128) as u8;
            let sub_lane = raw_lane - chunk as u32 * lanes_128;
            let sub_vt = vec_type(lt, lanes_128);
            if chunk == 0 {
                self.emit_vextract16(cfg, mf, i, self.use_vreg(t.a), sub_lane, lt, sub_vt, eb, fl);
                return;
            }
            let mut sub_v = st.find_ext(t.a, chunk);
            if sub_v == m::NO_REG {
                let mut multi = false;
                for j in i + 1..st.blk_hi {
                    if self.skip_inst[j as usize] {
                        continue;
                    }
                    let u = b.insts[j as usize];
                    if u.op == O_VEXTRACT && u.a == t.a && (u.aux as u32 / lanes_128) as u8 == chunk {
                        multi = true;
                        break;
                    }
                }
                if !multi {
                    let ms = m::MirSimd {
                        kind: m::MS_VEXTRACT,
                        ty: lt,
                        src_ty: vt,
                        src_ty2: T_NONE,
                        aux: t.aux,
                        clob: xsimd::CLOB_V1,
                        imm0: 0,
                        imm1: 0,
                        w_lo: 0,
                        w_len: 0,
                    };
                    self.emit_simd(
                        mf,
                        ms,
                        eb as u8,
                        self.inst_vreg[i as usize],
                        self.use_vreg(t.a),
                        m::NO_REG,
                        m::NO_REG,
                        m::NO_REG,
                        m::MIF_FP | m::MIF_EARLY_CLOB,
                    );
                    return;
                }
                sub_v = mf.new_vec_vreg(16);
                let ms = m::MirSimd {
                    kind: m::MS_VEXTRACT,
                    ty: sub_vt,
                    src_ty: vt,
                    src_ty2: T_NONE,
                    aux: chunk,
                    clob: 0,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(mf, ms, 16, sub_v, self.use_vreg(t.a), m::NO_REG, m::NO_REG, m::NO_REG, m::MIF_FP);
                st.ext_val.push(t.a);
                st.ext_chunk.push(chunk);
                st.ext_vreg.push(sub_v);
            }
            self.emit_vextract16(cfg, mf, i, sub_v, sub_lane, lt, sub_vt, eb, fl);
            return;
        }
        let oa = self.vec_to_slot(cr, cfg, mf, t.a, vt);
        let disp = oa + (t.aux as u32 * eb) as i32;
        if fl {
            let mut ld = m::minit(m::MI_FP_LOAD, eb as u8);
            ld.dst = self.inst_vreg[i as usize];
            ld.base = m::MEM_RSP;
            ld.disp = disp;
            ld.fl |= m::MIF_FP;
            self.emit(ld);
        } else {
            let mut ld = m::minit(m::MI_LOAD, eb as u8);
            ld.dst = self.inst_vreg[i as usize];
            ld.base = m::MEM_RSP;
            ld.disp = disp;
            self.emit(ld);
        }
    }

    pub(module) fn lower_vec_zip(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        self.upgrade_splat(cr, cfg, mf, t.a);
        self.upgrade_splat(cr, cfg, mf, t.b);
        let ty = t.ty;
        let lt = lane_type(ty);
        let nb = type_bytes(ty, 8);
        let n = lanes(ty);
        if t.op == O_VUNZIP && xsimd::in_reg_of(cfg.cpu, ty) && nb >= 16 {
            let sse_tied = !cfg.avx && nb <= 16 && type_bytes(lt, 8) >= 4;
            let ms = m::MirSimd {
                kind: m::MS_VUNZIP,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: (t.aux != 0) as u32,
                clob: ast::pick(sse_tied, 0u64, xsimd::CLOB_V1),
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(t.a),
                self.use_vreg(t.b),
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | ast::pick(sse_tied, m::MIF_TIED, m::MIF_EARLY_CLOB),
            );
            return;
        }
        if (t.op == O_VZIPLO || t.op == O_VZIPHI) && xsimd::in_reg_of(cfg.cpu, ty) {
            let sse_tied = !cfg.avx && nb <= 16;
            let ms = m::MirSimd {
                kind: m::MS_VZIP,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: (t.op == O_VZIPHI) as u32,
                clob: ast::pick(nb == 64, xsimd::CLOB_V2, ast::pick(sse_tied, 0u64, xsimd::CLOB_V1)),
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(t.a),
                self.use_vreg(t.b),
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | ast::pick(sse_tied, m::MIF_TIED, m::MIF_EARLY_CLOB),
            );
            return;
        }
        let oa = self.vec_to_slot(cr, cfg, mf, t.a, ty);
        let ob = self.vec_to_slot(cr, cfg, mf, t.b, ty);
        let od = self.vec_dst_slot(cr, cfg, i, ty);
        if t.op == O_VUNZIP {
            for k in 0..n {
                let j = 2 * k + t.aux as u32;
                let v = if j < n {
                    self.load_scalar_lane(mf, oa, j, lt, false, true)
                } else {
                    self.load_scalar_lane(mf, ob, j - n, lt, false, true)
                };
                self.store_scalar_lane(v, od, k, lt, true);
            }
        } else {
            let h = ast::pick(t.op == O_VZIPHI, n / 2, 0u32);
            for k in 0..n / 2 {
                let va = self.load_scalar_lane(mf, oa, h + k, lt, false, true);
                self.store_scalar_lane(va, od, 2 * k, lt, true);
                let vb = self.load_scalar_lane(mf, ob, h + k, lt, false, true);
                self.store_scalar_lane(vb, od, 2 * k + 1, lt, true);
            }
        }
        self.vec_from_slot(cfg, mf, i, ty, od);
    }

    pub(module) fn lower_vec_conv(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        self.upgrade_splat(cr, cfg, mf, t.a);
        let b = cr.b();
        let ft = b.type_of(t.a);
        let tt = t.ty;
        if self.mask_narrow_a[i as usize] != VNONE {
            let ms = m::MirSimd {
                kind: m::MS_VCONV,
                ty: tt,
                src_ty: ft,
                src_ty2: T_NONE,
                aux: 1u32 << 25,
                clob: xsimd::CLOB_V2,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                16,
                self.inst_vreg[i as usize],
                self.use_vreg(self.mask_narrow_a[i as usize]),
                self.use_vreg(self.mask_narrow_b[i as usize]),
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        if xsimd::conv_reg_of(cfg.cpu, b, t) && xsimd::in_reg_of(cfg.cpu, ft) && xsimd::in_reg_of(cfg.cpu, tt) {
            let is_lm = lane_mask(b, t.a, lv::MASK_DEPTH);
            let ms = m::MirSimd {
                kind: m::MS_VCONV,
                ty: tt,
                src_ty: ft,
                src_ty2: T_NONE,
                aux: t.op as u32 | t.aux as u32 << 8 | is_lm as u32 << 24,
                clob: xsimd::CLOB_V3 | xsimd::CLOB_G1,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                type_bytes(tt, 8) as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(t.a),
                m::NO_REG,
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        let fl = lane_type(ft);
        let tl = lane_type(tt);
        let fb = type_bytes(fl, 8) as u8;
        let tb = type_bytes(tl, 8) as u8;
        let op = t.op;
        let oa = self.vec_to_slot(cr, cfg, mf, t.a, ft);
        let od = self.vec_dst_slot(cr, cfg, i, tt);
        for k in 0..lanes(tt) {
            let sg_in = op == O_SEXT || op == O_SITOFP;
            let sv = self.load_scalar_lane(mf, oa, k, fl, sg_in, false);
            if op == O_SEXT || op == O_ZEXT || op == O_TRUNC {
                self.store_scalar_lane(sv, od, k, tl, false);
            } else if op == O_FPEXT || op == O_FPTRUNC {
                let rv = mf.new_vreg(true);
                let mut cvt = m::minit(m::MI_FP_CVT, tb);
                cvt.sub = ast::pick(op == O_FPEXT, m::CVT_F32_F64, m::CVT_F64_F32);
                cvt.scale = fb;
                cvt.dst = rv;
                cvt.src0 = sv;
                cvt.fl |= m::MIF_FP;
                self.emit(cvt);
                self.store_scalar_lane(rv, od, k, tl, false);
            } else if op == O_SITOFP || op == O_UITOFP {
                let rv = mf.new_vreg(true);
                let mut cvt = m::minit(m::MI_FP_CVT, tb);
                cvt.sub = if op == O_SITOFP || fb < 8 {
                    m::CVT_SI2F
                } else {
                    m::CVT_UI2F
                };
                cvt.scale = 8;
                cvt.dst = rv;
                cvt.src0 = sv;
                cvt.fl |= m::MIF_FP | ast::pick(cvt.sub == m::CVT_UI2F, m::MIF_WFLAGS, 0u16);
                self.emit(cvt);
                self.store_scalar_lane(rv, od, k, tl, false);
            } else {
                let rv = mf.new_vreg(false);
                let mut cvt = m::minit(m::MI_FP_CVT, tb);
                cvt.sub = ast::pick(op == O_FPTOSI, m::CVT_F2SI, m::CVT_F2UI);
                cvt.scale = fb;
                cvt.disp = ast::pick(t.aux != CV_UNCHECKED, 1i32, 0i32);
                cvt.dst = rv;
                cvt.src0 = sv;
                cvt.fl |= m::MIF_FP | m::MIF_WFLAGS;
                self.emit(cvt);
                self.store_scalar_lane(rv, od, k, tl, false);
            }
        }
        self.vec_from_slot(cfg, mf, i, tt, od);
    }

    // Lower widening vector reductions and multiply-accumulate operations
    // (`O_VSUMW`, `O_VMULW`, `O_VDOT`) to dedicated in-register SIMD ops
    // (`MS_VSUMW`, `MS_VMULW`, `MS_VDOT`) or scalarized fallback loops.
    pub(module) fn lower_vec_widen(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
    ) {
        self.upgrade_splat(cr, cfg, mf, t.a);
        self.upgrade_splat(cr, cfg, mf, t.b);
        self.upgrade_splat(cr, cfg, mf, t.c);
        let b = cr.b();
        let ty = t.ty;
        let nb = type_bytes(ty, 8);
        if t.op == O_VSUMW {
            let zero = zero_vec(b, t.a);
            if xsimd::sumw_reg_of(cfg.cpu, b, t) && xsimd::in_reg_of(cfg.cpu, b.type_of(t.b)) {
                let zv = if !cfg.avx && nb == 16 {
                    m::NO_REG
                } else if zero && (self.sblks[self.cur_sb as usize].loop_depth == 0 || t.a as usize < cr.lv.def_blk.len() && cr.lv.def_blk[t.a as usize] != self.sblks[self.cur_sb as usize].lir_blk) {
                    self.use_vreg(t.a)
                } else {
                    self.hoist_zero_vec(cr, mf, nb)
                };
                let (clob, fl) = if zero && (cfg.avx || nb >= 32) {
                    (0u64, m::MIF_FP)
                } else if zero {
                    (xsimd::CLOB_V1, m::MIF_FP | m::MIF_EARLY_CLOB)
                } else {
                    (xsimd::CLOB_V2, m::MIF_FP | m::MIF_TIED)
                };
                let ms = m::MirSimd {
                    kind: m::MS_VSUMW,
                    ty: ty,
                    src_ty: b.type_of(t.b),
                    src_ty2: T_NONE,
                    aux: zero as u32,
                    clob: clob,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    nb as u8,
                    self.inst_vreg[i as usize],
                    ast::pick(zero, m::NO_REG, self.use_vreg(t.a)),
                    self.use_vreg(t.b),
                    zv,
                    m::NO_REG,
                    fl,
                );
                return;
            }
            let nt = b.type_of(t.b);
            let oa = if zero {
                0i32
            } else {
                self.vec_to_slot(cr, cfg, mf, t.a, ty)
            };
            let ob = self.vec_to_slot(cr, cfg, mf, t.b, nt);
            let od = self.vec_dst_slot(cr, cfg, i, ty);
            let lt = lane_type(ty);
            let n = lanes(ty);
            let g = lanes(nt) / n;
            for k in 0..n {
                let mut acc = mf.new_vreg(false);
                if zero {
                    self.emit_movi(mf, acc, 0, 4, false);
                } else {
                    acc = self.load_scalar_lane(mf, oa, k, lt, false, false);
                }
                for j in 0..g {
                    let lv_r = self.load_scalar_lane(mf, ob, k * g + j, lane_type(nt), false, false);
                    let nxt = mf.new_vreg(false);
                    let mut ad = m::minit(m::MI_ALU_RR, 8);
                    ad.sub = x::ADD as u8;
                    ad.dst = nxt;
                    ad.src0 = acc;
                    ad.src1 = lv_r;
                    ad.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(ad);
                    acc = nxt;
                }
                self.store_scalar_lane(acc, od, k, lt, false);
            }
            self.vec_from_slot(cfg, mf, i, ty, od);
            return;
        }
        if t.op == O_VMULW {
            let nt = b.type_of(t.a);
            if xsimd::mulw_reg_of(cfg.cpu, b, t) && xsimd::in_reg_of(cfg.cpu, ty) && xsimd::in_reg_of(cfg.cpu, nt) {
                let ms = m::MirSimd {
                    kind: m::MS_VMULW,
                    ty: ty,
                    src_ty: nt,
                    src_ty2: T_NONE,
                    aux: t.aux,
                    clob: xsimd::CLOB_V3,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    nb as u8,
                    self.inst_vreg[i as usize],
                    self.use_vreg(t.a),
                    self.use_vreg(t.b),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_EARLY_CLOB,
                );
                return;
            }
            let sg = (t.aux & MULW_SIGNED) != 0;
            let hi = (t.aux & MULW_HIGH) != 0;
            let oa = self.vec_to_slot(cr, cfg, mf, t.a, nt);
            let ob = self.vec_to_slot(cr, cfg, mf, t.b, nt);
            let od = self.vec_dst_slot(cr, cfg, i, ty);
            let lt = lane_type(ty);
            let n = lanes(ty);
            let h = ast::pick(hi, n, 0u32);
            for k in 0..n {
                let la = self.load_scalar_lane(mf, oa, h + k, lane_type(nt), sg, false);
                let lb = self.load_scalar_lane(mf, ob, h + k, lane_type(nt), sg, false);
                let res = mf.new_vreg(false);
                let mut mi = m::minit(m::MI_IMUL_RR, 8);
                mi.dst = res;
                mi.src0 = la;
                mi.src1 = lb;
                mi.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(mi);
                self.store_scalar_lane(res, od, k, lt, false);
            }
            self.vec_from_slot(cfg, mf, i, ty, od);
            return;
        }
        let nt = b.type_of(t.b);
        let sg = (t.aux & DOT_SIGNED) != 0;
        let zero = zero_vec(b, t.a);
        if xsimd::dot_reg_of(cfg.cpu, b, t) && xsimd::in_reg_of(cfg.cpu, ty) && xsimd::in_reg_of(cfg.cpu, nt) {
            let eb = type_bytes(lane_type(nt), 8);
            let mut vb = t.b;
            let mut vc = t.c;
            let mut mode: u32 = 0;
            if eb == 1 {
                let (cb, kb) = const_byte_vec(b, t.b);
                let (cc, kc) = const_byte_vec(b, t.c);
                let b_i7 = cb && kb <= 127;
                let c_i7 = cc && kc <= 127;
                if cfg.cpu.vnni && (b_i7 || c_i7) {
                    mode = 1;
                    if sg && !b_i7 || !sg && !c_i7 {
                        vb = t.c;
                        vc = t.b;
                    }
                } else {
                    let b_fast = cb && kb <= ast::pick(sg, 127u8, 64u8);
                    let c_fast = cc && kc <= ast::pick(sg, 127u8, 64u8);
                    if cfg.cpu.vtbl && (b_fast || c_fast) {
                        mode = 2;
                        if sg && !b_fast || !sg && !c_fast {
                            vb = t.c;
                            vc = t.b;
                        }
                    }
                }
            }
            let ms = m::MirSimd {
                kind: m::MS_VDOT,
                ty: ty,
                src_ty: nt,
                src_ty2: T_NONE,
                aux: sg as u32 | zero as u32 << 1 | mode << 8,
                clob: xsimd::CLOB_V3,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                ast::pick(zero && mode != 1, m::NO_REG, self.use_vreg(t.a)),
                self.use_vreg(vb),
                self.use_vreg(vc),
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        let oa = self.vec_to_slot(cr, cfg, mf, t.a, ty);
        let ob = self.vec_to_slot(cr, cfg, mf, t.b, nt);
        let oc = self.vec_to_slot(cr, cfg, mf, t.c, nt);
        let od = self.vec_dst_slot(cr, cfg, i, ty);
        let lt = lane_type(ty);
        let n = lanes(ty);
        let g = lanes(nt) / n;
        for k in 0..n {
            let mut acc = self.load_scalar_lane(mf, oa, k, lt, false, false);
            for j in 0..g {
                let lb = self.load_scalar_lane(mf, ob, k * g + j, lane_type(nt), sg, false);
                let lc = self.load_scalar_lane(mf, oc, k * g + j, lane_type(nt), sg, false);
                let pr = mf.new_vreg(false);
                let mut mi = m::minit(m::MI_IMUL_RR, 8);
                mi.dst = pr;
                mi.src0 = lb;
                mi.src1 = lc;
                mi.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(mi);
                let nxt = mf.new_vreg(false);
                let mut ad = m::minit(m::MI_ALU_RR, 8);
                ad.sub = x::ADD as u8;
                ad.dst = nxt;
                ad.src0 = acc;
                ad.src1 = pr;
                ad.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                self.emit(ad);
                acc = nxt;
            }
            self.store_scalar_lane(acc, od, k, lt, false);
        }
        self.vec_from_slot(cfg, mf, i, ty, od);
    }

    // Lower target-independent `O_VOP` SIMD intrinsics into x86-64 `MirSimd`
    // nodes (`MS_VOP_*`) or scalarized fallbacks: byte-swap, general permutes,
    // swizzle-zero, `clz`, gather/scatter, compress/expand, masked load/store,
    // horizontal reductions, float idioms, mask queries, min/max, and saturating ops.
    pub(module) fn lower_vec_vop(
        self: &mut Self,
        cr: &mut place::Core,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        t: Inst,
        st: &mut BlkAvxState,
    ) {
        let b = cr.b();
        let mut ops: [Value; 4] = [VNONE, VNONE, VNONE, VNONE];
        let mut tys: [u8; 4] = [T_NONE, T_NONE, T_NONE, T_NONE];
        let (code, sg) = gc::vop_unpack(cr, t, &mut ops, &mut tys);
        for k in 0..t.b as usize {
            self.upgrade_splat(cr, cfg, mf, ops[k]);
        }
        let c = (code - core::OP_SIMD) as u8;
        let rule = core::simd_op(c).rule;
        let ty = t.ty;

        if c == core::SIMD_BSWAP && t.b == 1 && is_vec(ty) && type_bytes(ty, 8) >= 16 && xsimd::in_reg_of(cfg.cpu, ty) {
            let nb = type_bytes(ty, 8);
            let ms = m::MirSimd {
                kind: m::MS_VOP_IDIOM,
                ty: ty,
                src_ty: tys[0],
                src_ty2: T_NONE,
                aux: c as u32 | 1u32 << 16,
                clob: xsimd::CLOB_V2,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(ops[0]),
                m::NO_REG,
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        let pp = lv::classify_perm(b, t);
        if pp.kind != lv::PK_NONE && xsimd::perm_reg_of(cfg.cpu, b, t) && xsimd::in_reg_of(cfg.cpu, ty) {
            let nb = type_bytes(ty, 8);
            let eb = type_bytes(lane_type(ty), 8);
            if pp.kind == lv::PK_ID {
                self.emit_copy(self.inst_vreg[i as usize], self.use_vreg(ops[pp.src as usize]), nb as u8, true);
                return;
            }
            if pp.kind == lv::PK_ZIP && (pp.arg == lv::PZIP_LO || pp.arg == lv::PZIP_HI) {
                let ms = m::MirSimd {
                    kind: m::MS_VZIP,
                    ty: ty,
                    src_ty: ty,
                    src_ty2: T_NONE,
                    aux: (pp.arg == lv::PZIP_HI) as u32,
                    clob: ast::pick(nb == 64, xsimd::CLOB_V2, xsimd::CLOB_V1),
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    nb as u8,
                    self.inst_vreg[i as usize],
                    self.use_vreg(ops[pp.src as usize]),
                    self.use_vreg(ops[pp.src2 as usize]),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_EARLY_CLOB,
                );
                return;
            }
            if pp.kind == lv::PK_ZIP && nb >= 16 {
                let ms = m::MirSimd {
                    kind: m::MS_VUNZIP,
                    ty: ty,
                    src_ty: ty,
                    src_ty2: T_NONE,
                    aux: (pp.arg == lv::PUZP_HI) as u32,
                    clob: xsimd::CLOB_V1,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    nb as u8,
                    self.inst_vreg[i as usize],
                    self.use_vreg(ops[pp.src as usize]),
                    self.use_vreg(ops[pp.src2 as usize]),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_EARLY_CLOB,
                );
                return;
            }
            let n = lanes(ty);
            let mut w_lo: u32 = 0;
            let mut w_len: u16 = 0;
            let mut imm0: u64 = pp.arg;
            let mut s0 = self.use_vreg(ops[pp.src as usize]);
            let mut s1 = m::NO_REG;
            let mut s2 = m::NO_REG;
            let mut clob: u64 = 0;
            let need_pshufb1 = pp.kind == lv::PK_DUP && nb < 32 && !(eb == 4 || eb == 8 || eb == 2 && nb == 16) || pp.kind == lv::PK_REV && eb < 2 || pp.kind == lv::PK_TBL1 && nb < 32 && !(nb == 16 && eb == 4) || pp.kind == lv::PK_ZIP && pp.src == pp.src2;
            let need_pshufb2 = nb < 32 && (pp.kind == lv::PK_TBL2 || pp.kind == lv::PK_ZIP && pp.src != pp.src2);
            if pp.kind == lv::PK_DUP && nb >= 32 {
                clob = xsimd::CLOB_V1;
            } else if pp.kind == lv::PK_ROT {
                s1 = if pp.src2 != pp.src {
                    self.use_vreg(ops[pp.src2 as usize])
                } else {
                    m::NO_REG
                };
                clob = xsimd::CLOB_V2;
            } else if pp.kind == lv::PK_TBL2 && nb == 32 && eb == 8 {
                let nsrc: u32 = if t.b >= 3 {
                    3u32
                } else {
                    2u32
                };
                s0 = self.use_vreg(ops[0]);
                s1 = self.use_vreg(ops[1]);
                if nsrc == 3 {
                    s2 = self.use_vreg(ops[2]);
                }
                let mut imms: [u32; 3] = [0; 3];
                let mut ids: [bool; 3] = [true; 3];
                let mut bmask_b: u32 = 0;
                let mut bmask_c: u32 = 0;
                for m_i in 0..4u32 {
                    let j = b.pool[(t.c + 1 + m_i) as usize];
                    let o = j / 4;
                    let ln = j % 4;
                    if o < 3 {
                        imms[o as usize] |= ln << 2 * m_i;
                        if ln != m_i {
                            ids[o as usize] = false;
                        }
                    }
                    if o == 1 {
                        bmask_b |= 3u32 << 2 * m_i;
                    } else if o == 2 {
                        bmask_c |= 3u32 << 2 * m_i;
                    }
                }
                let id_fl: u64 = ids[0] as u64 | ids[1] as u64 << 1 | ids[2] as u64 << 2;
                imm0 = imms[0] as u64 | imms[1] as u64 << 8 | imms[2] as u64 << 16 | bmask_b as u64 << 24 | bmask_c as u64 << 32 | nsrc as u64 << 40 | id_fl << 48;
                clob = xsimd::CLOB_V2;
            } else if pp.kind == lv::PK_TBL2 && nb == 32 && eb == 4 {
                let nsrc: u32 = if t.b >= 3 {
                    3u32
                } else {
                    2u32
                };
                s0 = self.use_vreg(ops[0]);
                s1 = self.use_vreg(ops[1]);
                if nsrc == 3 {
                    s2 = self.use_vreg(ops[2]);
                }
                w_lo = mf.imm_pool.len() as u32;
                let mut bmask_b: u32 = 0;
                let mut bmask_c: u32 = 0;
                let mut id_fl: u64 = 0;
                for o in 0..nsrc {
                    let mut w: [u64; 4] = [0; 4];
                    let mut is_id = true;
                    for m_i in 0..8u32 {
                        let j = b.pool[(t.c + 1 + m_i) as usize];
                        if j / 8 == o {
                            let ln = (j % 8) as u64;
                            if ln != m_i as u64 {
                                is_id = false;
                            }
                            w[(m_i / 2) as usize] |= ln << (m_i % 2 * 32) as u64;
                            if o == 1 {
                                bmask_b |= 1u32 << m_i;
                            } else if o == 2 {
                                bmask_c |= 1u32 << m_i;
                            }
                        }
                    }
                    if is_id {
                        id_fl |= 1u64 << o as u64;
                    }
                    for wi in 0..4usize {
                        let _ = mf.push_imm(w[wi] as i64);
                    }
                }
                w_len = (nsrc * 4) as u16;
                imm0 = bmask_b as u64 | bmask_c as u64 << 8 | id_fl << 16 | nsrc as u64 << 24;
                clob = xsimd::CLOB_V2;
            } else if nb == 32 && eb <= 2 && (pp.kind == lv::PK_TBL2 || pp.kind == lv::PK_TBL1 && !(eb == 2 && cfg.cpu.vector == 64)) {
                let nsrc: u32 = if pp.kind == lv::PK_TBL1 {
                    1u32
                } else if t.b >= 3 {
                    3u32
                } else {
                    2u32
                };
                if pp.kind == lv::PK_TBL2 {
                    s0 = self.use_vreg(ops[0]);
                    s1 = self.use_vreg(ops[1]);
                    if nsrc == 3 {
                        s2 = self.use_vreg(ops[2]);
                    }
                }
                w_lo = mf.imm_pool.len() as u32;
                let mut active: u64 = 0;
                let mut nw: u16 = 0;
                for o in 0..nsrc {
                    let mut same: [u64; 4] = [0x8080808080808080; 4];
                    let mut cross: [u64; 4] = [0x8080808080808080; 4];
                    let mut has_s = false;
                    let mut has_c = false;
                    for m_i in 0..n {
                        let j = b.pool[(t.c + 1 + m_i) as usize];
                        let o_eff = if pp.kind == lv::PK_TBL1 {
                            0u32
                        } else {
                            j / n
                        };
                        if o_eff != o {
                            continue;
                        }
                        let ln = j % n;
                        for y in 0..eb {
                            let at = m_i * eb + y;
                            let sb = ln * eb + y;
                            let bh = (sb % 16) as u64;
                            let shift = (at % 8 * 8) as u64;
                            let wi = (at / 8) as usize;
                            if sb / 16 == at / 16 {
                                same[wi] = same[wi] & ~(0xFFu64 << shift) | bh << shift;
                                has_s = true;
                            } else {
                                cross[wi] = cross[wi] & ~(0xFFu64 << shift) | bh << shift;
                                has_c = true;
                            }
                        }
                    }
                    if has_s {
                        active |= 1u64 << (2 * o) as u64;
                        for wi in 0..4usize {
                            let _ = mf.push_imm(same[wi] as i64);
                        }
                        nw += 4;
                    }
                    if has_c {
                        active |= 1u64 << (2 * o + 1) as u64;
                        for wi in 0..4usize {
                            let _ = mf.push_imm(cross[wi] as i64);
                        }
                        nw += 4;
                    }
                }
                w_len = nw;
                imm0 = active | nsrc as u64 << 8;
                clob = xsimd::CLOB_V2;
            } else if pp.kind == lv::PK_TBL1 && (nb == 16 && eb == 4 || nb == 32 && eb == 8) {
                let mut imm: u32 = 0;
                for m_i in 0..4u32 {
                    imm |= b.pool[(t.c + 1 + m_i) as usize] % n << 2 * m_i;
                }
                imm0 = imm;
            } else if pp.kind == lv::PK_TBL1 && nb >= 32 {
                let mut w: [u64; 8] = [0, 0, 0, 0, 0, 0, 0, 0];
                for m_i in 0..n {
                    let j = (b.pool[(t.c + 1 + m_i) as usize] % n) as u64;
                    let at = m_i * eb;
                    w[(at / 8) as usize] |= j << (at % 8 * 8) as u64;
                }
                w_lo = mf.imm_pool.len() as u32;
                let nw = (nb / 8) as usize;
                for wi in 0..nw {
                    let _ = mf.push_imm(w[wi] as i64);
                }
                w_len = nw as u16;
                clob = xsimd::CLOB_V1;
            } else if need_pshufb1 {
                let mut w: [u64; 2] = [0x8080808080808080, 0x8080808080808080];
                for m_i in 0..n {
                    let j = b.pool[(t.c + 1 + m_i) as usize] % n;
                    for y in 0..eb {
                        let at = m_i * eb + y;
                        let byte = (j * eb + y) as u64;
                        w[(at / 8) as usize] = w[(at / 8) as usize] & ~(0xFFu64 << (at % 8 * 8) as u64) | byte << (at % 8 * 8) as u64;
                    }
                }
                w_lo = mf.push_imm(w[0] as i64);
                let _ = mf.push_imm(w[1] as i64);
                w_len = 2;
            } else if need_pshufb2 {
                let nsrc: u32 = if pp.kind == lv::PK_TBL2 && t.b >= 3 {
                    3u32
                } else {
                    2u32
                };
                s0 = self.use_vreg(ops[0]);
                s1 = self.use_vreg(ops[1]);
                if nsrc == 3 {
                    s2 = self.use_vreg(ops[2]);
                }
                w_lo = mf.imm_pool.len() as u32;
                for o in 0..nsrc {
                    let mut w: [u64; 2] = [0x8080808080808080, 0x8080808080808080];
                    for m_i in 0..n {
                        let j = b.pool[(t.c + 1 + m_i) as usize];
                        for y in 0..eb {
                            let at = m_i * eb + y;
                            let byte = if j / n == o {
                                (j % n * eb + y) as u64
                            } else {
                                0x80
                            };
                            w[(at / 8) as usize] = w[(at / 8) as usize] & ~(0xFFu64 << (at % 8 * 8) as u64) | byte << (at % 8 * 8) as u64;
                        }
                    }
                    let _ = mf.push_imm(w[0] as i64);
                    let _ = mf.push_imm(w[1] as i64);
                }
                w_len = (nsrc * 2) as u16;
                clob = xsimd::CLOB_V2;
            }
            let ms = m::MirSimd {
                kind: m::MS_VOP_IDIOM,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: c as u32 | 5u32 << 16 | pp.kind as u32 << 24,
                clob: clob,
                imm0: imm0,
                imm1: 0,
                w_lo: w_lo,
                w_len: w_len,
            };
            self.emit_simd(
                mf,
                ms,
                nb as u8,
                self.inst_vreg[i as usize],
                s0,
                s1,
                s2,
                m::NO_REG,
                m::MIF_FP | ast::pick(clob != 0, m::MIF_EARLY_CLOB, 0u16),
            );
            return;
        }
        if c == core::SIMD_SWIZZLE_ZERO && t.b == 2 && is_vec(ty) {
            if xsimd::tbl_reg_of(cfg.cpu, b, t) && xsimd::in_reg_of(cfg.cpu, ty) {
                let sm = (t.aux & VOP_UNCHECKED) != 0 || small_bytes(b, ops[1]);
                let ms = m::MirSimd {
                    kind: m::MS_VOP_IDIOM,
                    ty: ty,
                    src_ty: ty,
                    src_ty2: T_NONE,
                    aux: c as u32 | sm as u32 << 8 | 4u32 << 16,
                    clob: xsimd::CLOB_V2 | xsimd::CLOB_G1,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    type_bytes(ty, 8) as u8,
                    self.inst_vreg[i as usize],
                    self.use_vreg(ops[0]),
                    self.use_vreg(ops[1]),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_EARLY_CLOB,
                );
                return;
            }
            if (t.aux & VOP_UNCHECKED) != 0 && cfg.cpu.vector >= 32 && tys[0] == ty && tys[1] == vec_type(T_I32, 8) && xsimd::in_reg_of(
                cfg.cpu,
                ty,
            ) {
                let ms = m::MirSimd {
                    kind: m::MS_VOP_IDIOM,
                    ty: ty,
                    src_ty: ty,
                    src_ty2: tys[1],
                    aux: c as u32 | 3u32 << 16,
                    clob: 0,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    32,
                    self.inst_vreg[i as usize],
                    self.use_vreg(ops[0]),
                    self.use_vreg(ops[1]),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP,
                );
                return;
            }
        }
        if c == core::SIMD_CLZ && t.b == 1 && is_vec(ty) && xsimd::in_reg_of(cfg.cpu, ty) {
            let ms = m::MirSimd {
                kind: m::MS_VOP_IDIOM,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: c as u32 | 2u32 << 16,
                clob: 0,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                type_bytes(ty, 8) as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(ops[0]),
                m::NO_REG,
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP,
            );
            return;
        }
        if xsimd::gather_reg_of(cfg.cpu, b, t) {
            let mut km: u64 = 0;
            let all_ones = lv::const_of(b, ops[2], &mut km) && trunc_bits(km, lanes(ty)) == trunc_bits(~0u64, lanes(ty));
            let zfb = all_ones || zero_vec(b, ops[3]);
            let ms = m::MirSimd {
                kind: m::MS_VOP_MASKED_MEM,
                ty: ty,
                src_ty: tys[1],
                src_ty2: T_NONE,
                aux: 4u32 | all_ones as u32 << 8 | zfb as u32 << 9,
                clob: xsimd::CLOB_V3 | xsimd::CLOB_G2,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            let mask_r = if cfg.cpu.vector != 64 && all_ones {
                m::NO_REG
            } else {
                self.use_vreg(ops[2])
            };
            let fb_r = if zfb {
                m::NO_REG
            } else {
                self.use_vreg(ops[3])
            };
            self.emit_simd(
                mf,
                ms,
                type_bytes(ty, 8) as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(ops[0]),
                self.use_vreg(ops[1]),
                mask_r,
                fb_r,
                m::MIF_FP | m::MIF_VOLATILE | m::MIF_EARLY_CLOB | m::MIF_WFLAGS,
            );
            return;
        }
        if xsimd::scatter_reg_of(cfg.cpu, b, t) {
            let ms = m::MirSimd {
                kind: m::MS_VOP_MASKED_MEM,
                ty: T_NONE,
                src_ty: tys[1],
                src_ty2: tys[3],
                aux: 7,
                clob: xsimd::CLOB_V1 | xsimd::CLOB_G2,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                type_bytes(tys[3], 8) as u8,
                m::NO_REG,
                self.use_vreg(ops[0]),
                self.use_vreg(ops[1]),
                self.use_vreg(ops[2]),
                self.use_vreg(ops[3]),
                m::MIF_FP | m::MIF_VOLATILE | m::MIF_EARLY_CLOB | m::MIF_WFLAGS,
            );
            return;
        }
        if xsimd::compress_expand_reg_of(cfg.cpu, b, t) {
            let ms = m::MirSimd {
                kind: m::MS_VOP_IDIOM,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: c as u32 | 9u32 << 16,
                clob: xsimd::CLOB_V3 | xsimd::CLOB_G2,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                type_bytes(ty, 8) as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(ops[1]),
                self.use_vreg(ops[2]),
                self.use_vreg(ops[0]),
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB | m::MIF_WFLAGS,
            );
            return;
        }
        // Masked loads and stores (AVX-512 opmask, AVX2 `vpmaskmov`, or leading-prefix split).
        if rule == core::SR_MLOAD || rule == core::SR_MSTORE {
            let store = rule == core::SR_MSTORE;
            let vt = tys[2];
            if xsimd::avx512_masked_reg_of(cfg.cpu, b, t) {
                let zfb = !store && zero_vec(b, ops[2]);
                let mv = ops[1];
                let use_k1 = (mv & (VPARAM | VFLAG)) == 0 && mv != VNONE && self.k1_pred[mv as usize];
                if use_k1 {
                    let mt = b.insts[mv as usize];
                    let va = b.pool[mt.a as usize];
                    let vb = b.pool[mt.a as usize + 1];
                    let vt_c = b.type_of(va);
                    let sg = (mt.aux & VOP_SIGNED) != 0;
                    let mcode = ((mt.aux & VOP_CODE) as u32 - core::OP_SIMD) as u8;
                    let cc = if mcode == core::SIMD_CMP_EQ {
                        C_EQ
                    } else if mcode == core::SIMD_CMP_NE {
                        C_NE
                    } else if mcode == core::SIMD_CMP_LT {
                        ast::pick(sg, C_SLT, C_ULT)
                    } else if mcode == core::SIMD_CMP_LE {
                        ast::pick(sg, C_SLE, C_ULE)
                    } else if mcode == core::SIMD_CMP_GT {
                        ast::pick(sg, C_SGT, C_UGT)
                    } else {
                        ast::pick(sg, C_SGE, C_UGE)
                    };
                    self.emit_k1_pred(mf, cc, vt_c, va, vb);
                }
                let ms = m::MirSimd {
                    kind: m::MS_VOP_MASKED_MEM,
                    ty: ast::pick(store, T_NONE, ty),
                    src_ty: vt,
                    src_ty2: T_NONE,
                    aux: store as u32 | zfb as u32 << 8 | use_k1 as u32 << 9,
                    clob: 0,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                let fb = if zfb {
                    m::NO_REG
                } else {
                    self.use_vreg(ops[2])
                };
                let s1_m = if use_k1 {
                    m::NO_REG
                } else {
                    self.use_vreg(mv)
                };
                self.emit_simd(
                    mf,
                    ms,
                    type_bytes(vt, 8) as u8,
                    ast::pick(store, m::NO_REG, self.inst_vreg[i as usize]),
                    self.use_vreg(ops[0]),
                    s1_m,
                    fb,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_VOLATILE | m::MIF_EARLY_CLOB,
                );
                return;
            }
            if xsimd::avx2_masked_reg_of(cfg.cpu, b, t) {
                let zfb = !store && zero_vec(b, ops[2]);
                let ms = m::MirSimd {
                    kind: m::MS_VOP_MASKED_MEM,
                    ty: ast::pick(store, T_NONE, ty),
                    src_ty: vt,
                    src_ty2: T_NONE,
                    aux: ast::pick(store, 6u32, 5u32) | zfb as u32 << 8,
                    clob: xsimd::CLOB_V2,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                let fb = if zfb {
                    m::NO_REG
                } else {
                    self.use_vreg(ops[2])
                };
                self.emit_simd(
                    mf,
                    ms,
                    type_bytes(vt, 8) as u8,
                    ast::pick(store, m::NO_REG, self.inst_vreg[i as usize]),
                    self.use_vreg(ops[0]),
                    self.use_vreg(ops[1]),
                    fb,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_VOLATILE | m::MIF_EARLY_CLOB,
                );
                return;
            }
            let pb = xsimd::front_reg_of(cfg.cpu, b, t);
            if pb != 0 {
                let ms = m::MirSimd {
                    kind: m::MS_VOP_MASKED_MEM,
                    ty: ast::pick(store, T_NONE, ty),
                    src_ty: vt,
                    src_ty2: T_NONE,
                    aux: ast::pick(store, 3u32, 2u32) | pb << 8,
                    clob: xsimd::CLOB_V2,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    type_bytes(vt, 8) as u8,
                    ast::pick(store, m::NO_REG, self.inst_vreg[i as usize]),
                    self.use_vreg(ops[0]),
                    m::NO_REG,
                    self.use_vreg(ops[2]),
                    m::NO_REG,
                    m::MIF_FP | m::MIF_VOLATILE | m::MIF_EARLY_CLOB,
                );
                return;
            }
            let mut km: u64 = 0;
            assert(lv::const_of(b, ops[1], &mut km), "x64mir: non-constant mask reached constant-mask fallback");
            let n = lanes(vt);
            let km_m = trunc_bits(km, n);
            let eb = type_bytes(lane_type(vt), 8);
            let nb = n * eb;
            let ptr_v = self.use_vreg(ops[0]);
            let v_off = self.vec_to_slot(cr, cfg, mf, ops[2], vt);
            let d_off = if store {
                0i32
            } else {
                let o = self.vec_dst_slot(cr, cfg, i, vt);
                if o != v_off {
                    self.copy_mem_inline(
                        mf,
                        MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: o },
                        MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: v_off },
                        nb,
                        false,
                    );
                }
                o
            };
            let mut k: u32 = 0;
            while k < n {
                if (km_m >> k as u64 & 1) == 0 {
                    k += 1;
                    continue;
                }
                let k0 = k;
                while k < n && (km_m >> k as u64 & 1) != 0 {
                    k += 1;
                }
                let at = (k0 * eb) as i32;
                let bytes = (k - k0) * eb;
                if store {
                    self.copy_mem_inline(
                        mf,
                        MemOp { base: ptr_v, idx: m::NO_REG, scale: 0, disp: at },
                        MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: v_off + at },
                        bytes,
                        false,
                    );
                } else {
                    self.copy_mem_inline(
                        mf,
                        MemOp { base: m::MEM_RSP, idx: m::NO_REG, scale: 0, disp: d_off + at },
                        MemOp { base: ptr_v, idx: m::NO_REG, scale: 0, disp: at },
                        bytes,
                        false,
                    );
                }
            }
            if !store {
                self.vec_from_slot(cfg, mf, i, vt, d_off);
            }
            return;
        }
        // Horizontal lane reductions (`add`, `min`, `max`, `and`, `or`, `xor`).
        if rule == core::SR_REDUCE {
            let vt = tys[0];
            let lt = lane_type(vt);
            let eb = type_bytes(lt, 8);
            if !cfg.avx && type_bytes(vt, 8) == 16 && !is_float(lt) && !((c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_TREE) && eb < 2) && (c == core::SIMD_REDUCE_OR || c == core::SIMD_REDUCE_AND || c == core::SIMD_REDUCE_XOR || c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_MIN && (eb == 1 && !sg || eb == 2 && sg) || c == core::SIMD_REDUCE_MAX && (eb == 1 && !sg || eb == 2 && sg)) {
                let rsub = if c == core::SIMD_REDUCE_OR {
                    m::FP_POR
                } else if c == core::SIMD_REDUCE_AND {
                    m::FP_PAND
                } else if c == core::SIMD_REDUCE_XOR {
                    m::FP_PXOR
                } else if c == core::SIMD_REDUCE_MIN {
                    ast::pick(eb == 1, m::FP_PMINUB, m::FP_PMINSW)
                } else if c == core::SIMD_REDUCE_MAX {
                    ast::pick(eb == 1, m::FP_PMAXUB, m::FP_PMAXSW)
                } else if eb == 2 {
                    m::FP_PADDW
                } else if eb == 4 {
                    m::FP_PADDD
                } else {
                    m::FP_PADDQ
                };
                let mut acc = self.use_vreg(ops[0]);
                let s1 = mf.new_vreg(true);
                self.emit_vec_shuf(m::FP_PSHUFD, s1, acc, 0x4Eu8);
                let a1 = mf.new_vreg(true);
                self.emit_vec_bin(rsub, a1, acc, s1);
                acc = a1;
                if eb <= 4 {
                    let s2 = mf.new_vreg(true);
                    self.emit_vec_shuf(m::FP_PSHUFD, s2, acc, 0xB1u8);
                    let a2 = mf.new_vreg(true);
                    self.emit_vec_bin(rsub, a2, acc, s2);
                    acc = a2;
                }
                if eb <= 2 {
                    let s3 = mf.new_vreg(true);
                    self.emit_vec_shuf(m::FP_PSHUFLW, s3, acc, 0xB1u8);
                    let a3 = mf.new_vreg(true);
                    self.emit_vec_bin(rsub, a3, acc, s3);
                    acc = a3;
                }
                if eb == 1 {
                    let s4 = mf.new_vreg(true);
                    let mut sh = m::minit(m::MI_FP_ALU_RR, 16);
                    sh.sub = m::FP_PSRLW_I;
                    sh.dst = s4;
                    sh.src0 = acc;
                    sh.disp = 8;
                    sh.fl |= m::MIF_TIED | m::MIF_FP;
                    self.emit(sh);
                    let a4 = mf.new_vreg(true);
                    self.emit_vec_bin(rsub, a4, acc, s4);
                    acc = a4;
                }
                let mut ex = m::minit(m::MI_FP_CVT, ast::pick(eb == 8, 8u8, 4u8));
                ex.sub = m::CVT_XMM_GP;
                ex.dst = self.inst_vreg[i as usize];
                ex.src0 = acc;
                ex.fl |= m::MIF_FP;
                self.emit(ex);
                return;
            }
            let ms = m::MirSimd {
                kind: m::MS_VOP_REDUCE,
                ty: ty,
                src_ty: vt,
                src_ty2: T_NONE,
                aux: c as u32 | sg as u32 << 8,
                clob: xsimd::CLOB_V3 | xsimd::CLOB_G2,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                eb as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(ops[0]),
                m::NO_REG,
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB | ast::pick(!is_float(lt) && eb == 8, m::MIF_WFLAGS, 0u16),
            );
            return;
        }
        if xsimd::float_reg_of(cfg.cpu, b, t) && xsimd::in_reg_of(cfg.cpu, ty) {
            if c == core::SIMD_FMA && t.b >= 3 {
                self.emit_vec_fma(mf, i, ty, self.inst_vreg[i as usize], ops[0], ops[1], ops[2]);
                return;
            }
            let vop_num = (t.aux & VOP_NUMBER) != 0;
            let vop_first = (t.aux & VOP_FIRST) != 0;
            let need_xmm0 = !cfg.avx && cfg.cpu.sse41 && type_bytes(ty, 8) <= 16 && (c == core::SIMD_MIN || c == core::SIMD_MAX) && !vop_num;
            let ms = m::MirSimd {
                kind: m::MS_VOP_IDIOM,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: c as u32 | 8u32 << 16 | vop_num as u32 << 24 | vop_first as u32 << 25,
                clob: xsimd::CLOB_V3 | ast::pick(need_xmm0, bit(m::FP_BASE), 0u64),
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            let s1 = if t.b >= 2 {
                self.use_vreg(ops[1])
            } else {
                m::NO_REG
            };
            let s2 = if t.b >= 3 {
                self.use_vreg(ops[2])
            } else {
                m::NO_REG
            };
            self.emit_simd(
                mf,
                ms,
                type_bytes(ty, 8) as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(ops[0]),
                s1,
                s2,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        if rule == core::SR_CHOOSE {
            let ms = m::MirSimd {
                kind: m::MS_VOP_CHOOSE,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: c,
                clob: xsimd::CLOB_V3 | xsimd::CLOB_G1,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                type_bytes(ty, 8) as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(ops[0]),
                self.use_vreg(ops[1]),
                self.use_vreg(ops[2]),
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        if rule == core::SR_HALF || rule == core::SR_CONCAT {
            let need_s = c == core::SIMD_CONCAT && !cfg.avx && type_bytes(ty, 8) == 16;
            let ms = m::MirSimd {
                kind: m::MS_VOP_HALF,
                ty: ty,
                src_ty: tys[0],
                src_ty2: T_NONE,
                aux: c,
                clob: ast::pick(need_s, xsimd::CLOB_V1, 0u64),
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            let mut s1 = m::NO_REG;
            if c == core::SIMD_CONCAT {
                s1 = self.use_vreg(ops[1]);
            }
            self.emit_simd(
                mf,
                ms,
                type_bytes(ty, 8) as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(ops[0]),
                s1,
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | ast::pick(need_s, m::MIF_EARLY_CLOB, 0u16),
            );
            return;
        }
        if rule == core::SR_MASK {
            let vt = tys[0];
            let lt = lane_type(vt);
            let eb = type_bytes(lt, 8);
            if !cfg.avx && type_bytes(vt, 8) == 16 && !is_float(lt) && c == core::SIMD_CMP_LT && sg && zero_vec(
                b,
                ops[1],
            ) {
                let v0 = self.use_vreg(ops[0]);
                if eb == 1 {
                    let mut mk = m::minit(m::MI_FP_CVT, 4);
                    mk.sub = m::CVT_PMOVMSKB;
                    mk.dst = self.inst_vreg[i as usize];
                    mk.src0 = v0;
                    mk.fl |= m::MIF_FP;
                    self.emit(mk);
                } else if eb == 2 {
                    let pk = mf.new_vreg(true);
                    self.emit_vec_bin(m::FP_PACKSSWB, pk, v0, v0);
                    let mv = mf.new_vreg(false);
                    let mut mk = m::minit(m::MI_FP_CVT, 4);
                    mk.sub = m::CVT_PMOVMSKB;
                    mk.dst = mv;
                    mk.src0 = pk;
                    mk.fl |= m::MIF_FP;
                    self.emit(mk);
                    let mut an = m::minit(m::MI_ALU_RI, 4);
                    an.sub = x::AND as u8;
                    an.dst = self.inst_vreg[i as usize];
                    an.src0 = mv;
                    an.imm_idx = mf.push_imm(0xFF);
                    an.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(an);
                } else {
                    let mut mk = m::minit(m::MI_FP_CVT, 4);
                    mk.sub = ast::pick(eb == 4, m::CVT_MOVMSKPS, m::CVT_MOVMSKPD);
                    mk.dst = self.inst_vreg[i as usize];
                    mk.src0 = v0;
                    mk.fl |= m::MIF_FP;
                    self.emit(mk);
                }
                return;
            }
            if !cfg.avx && type_bytes(vt, 8) == 16 && !is_float(lt) && c >= core::SIMD_CMP_EQ && c <= core::SIMD_CMP_GE && (eb <= 4 || c <= core::SIMD_CMP_NE) {
                let v0 = self.use_vreg(ops[0]);
                let v1 = self.use_vreg(ops[1]);
                if eb == 1 && (c == core::SIMD_CMP_EQ || c == core::SIMD_CMP_NE) {
                    let tmp = mf.new_vreg(true);
                    self.emit_vec_bin(m::FP_PCMPEQB, tmp, v0, v1);
                    if c == core::SIMD_CMP_NE {
                        let mv = mf.new_vreg(false);
                        let mut mk = m::minit(m::MI_FP_CVT, 4);
                        mk.sub = m::CVT_PMOVMSKB;
                        mk.dst = mv;
                        mk.src0 = tmp;
                        mk.fl |= m::MIF_FP;
                        self.emit(mk);
                        let mut xo = m::minit(m::MI_ALU_RI, 4);
                        xo.sub = x::XOR as u8;
                        xo.dst = self.inst_vreg[i as usize];
                        xo.src0 = mv;
                        xo.imm_idx = mf.push_imm(0xFFFF);
                        xo.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                        self.emit(xo);
                    } else {
                        let mut mk = m::minit(m::MI_FP_CVT, 4);
                        mk.sub = m::CVT_PMOVMSKB;
                        mk.dst = self.inst_vreg[i as usize];
                        mk.src0 = tmp;
                        mk.fl |= m::MIF_FP;
                        self.emit(mk);
                    }
                    return;
                }
                let cond = simd_cond(c, sg, false);
                let mvec = mf.new_vreg(true);
                self.emit_vec_cmp(mf, mvec, eb, cond, v0, v1);
                if eb == 1 {
                    let mut mk = m::minit(m::MI_FP_CVT, 4);
                    mk.sub = m::CVT_PMOVMSKB;
                    mk.dst = self.inst_vreg[i as usize];
                    mk.src0 = mvec;
                    mk.fl |= m::MIF_FP;
                    self.emit(mk);
                } else if eb == 2 {
                    let pk = mf.new_vreg(true);
                    self.emit_vec_bin(m::FP_PACKSSWB, pk, mvec, mvec);
                    let mv = mf.new_vreg(false);
                    let mut mk = m::minit(m::MI_FP_CVT, 4);
                    mk.sub = m::CVT_PMOVMSKB;
                    mk.dst = mv;
                    mk.src0 = pk;
                    mk.fl |= m::MIF_FP;
                    self.emit(mk);
                    let mut an = m::minit(m::MI_ALU_RI, 4);
                    an.sub = x::AND as u8;
                    an.dst = self.inst_vreg[i as usize];
                    an.src0 = mv;
                    an.imm_idx = mf.push_imm(0xFF);
                    an.fl |= m::MIF_TIED | m::MIF_WFLAGS;
                    self.emit(an);
                } else {
                    let mut mk = m::minit(m::MI_FP_CVT, 4);
                    mk.sub = ast::pick(eb == 4, m::CVT_MOVMSKPS, m::CVT_MOVMSKPD);
                    mk.dst = self.inst_vreg[i as usize];
                    mk.src0 = mvec;
                    mk.fl |= m::MIF_FP;
                    self.emit(mk);
                }
                return;
            }
            let ms = m::MirSimd {
                kind: m::MS_VOP_MASK,
                ty: ty,
                src_ty: vt,
                src_ty2: T_NONE,
                aux: c as u32 | sg as u32 << 8,
                clob: xsimd::CLOB_V3 | xsimd::CLOB_G1,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            let mut s1 = m::NO_REG;
            if t.b >= 2 {
                s1 = self.use_vreg(ops[1]);
            }
            self.emit_simd(
                mf,
                ms,
                wsz(type_bits(ty, 8)),
                self.inst_vreg[i as usize],
                self.use_vreg(ops[0]),
                s1,
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB | m::MIF_WFLAGS,
            );
            return;
        }
        // Lane-wise integer/float min/max, saturating add/sub, abs-diff, and wrapping ops.
        if c == core::SIMD_MIN || c == core::SIMD_MAX {
            let nb = type_bytes(ty, 8);
            let lt = lane_type(ty);
            let eb = type_bytes(lt, 8);
            if xsimd::in_reg_of(cfg.cpu, ty) {
                if !cfg.avx && nb == 16 && (eb == 1 && !sg || eb == 2 && sg) {
                    let msub = if c == core::SIMD_MIN {
                        ast::pick(eb == 1, m::FP_PMINUB, m::FP_PMINSW)
                    } else {
                        ast::pick(eb == 1, m::FP_PMAXUB, m::FP_PMAXSW)
                    };
                    self.emit_vec_bin(msub, self.inst_vreg[i as usize], self.use_vreg(ops[0]), self.use_vreg(ops[1]));
                    return;
                }
                let ms = m::MirSimd {
                    kind: m::MS_VOP_IDIOM,
                    ty: ty,
                    src_ty: ty,
                    src_ty2: T_NONE,
                    aux: c as u32 | sg as u32 << 8 | 6u32 << 16,
                    clob: xsimd::CLOB_V2,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    nb as u8,
                    self.inst_vreg[i as usize],
                    self.use_vreg(ops[0]),
                    self.use_vreg(ops[1]),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_EARLY_CLOB,
                );
                return;
            }
            if vec_is_pair(cfg.cpu, ty) {
                let hty = vec_type(lt, lanes(ty) / 2);
                let ms = m::MirSimd {
                    kind: m::MS_VOP_IDIOM,
                    ty: hty,
                    src_ty: hty,
                    src_ty2: T_NONE,
                    aux: c as u32 | sg as u32 << 8 | 6u32 << 16,
                    clob: xsimd::CLOB_V2,
                    imm0: 0,
                    imm1: 0,
                    w_lo: 0,
                    w_len: 0,
                };
                self.emit_simd(
                    mf,
                    ms,
                    16,
                    self.inst_vreg[i as usize],
                    self.use_vreg(ops[0]),
                    self.use_vreg(ops[1]),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_EARLY_CLOB,
                );
                self.emit_simd(
                    mf,
                    ms,
                    16,
                    self.inst_vreg_hi[i as usize],
                    self.use_vreg_hi(ops[0]),
                    self.use_vreg_hi(ops[1]),
                    m::NO_REG,
                    m::NO_REG,
                    m::MIF_FP | m::MIF_EARLY_CLOB,
                );
                return;
            }
            let oa = self.vec_to_slot(cr, cfg, mf, ops[0], ty);
            let ob = self.vec_to_slot(cr, cfg, mf, ops[1], ty);
            let od = self.vec_dst_slot(cr, cfg, i, ty);
            let cty = vec_type(lt, 16 / eb);
            let ms = m::MirSimd {
                kind: m::MS_VOP_IDIOM,
                ty: cty,
                src_ty: cty,
                src_ty2: T_NONE,
                aux: c as u32 | sg as u32 << 8 | 6u32 << 16,
                clob: xsimd::CLOB_V2,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            let mut at: u32 = 0;
            while at < nb {
                let va = mf.new_vec_vreg(16);
                let vb = mf.new_vec_vreg(16);
                let vd = mf.new_vec_vreg(16);
                let mut l0 = m::minit(m::MI_FP_LOAD, 16);
                l0.dst = va;
                l0.base = m::MEM_RSP;
                l0.disp = oa + at as i32;
                l0.fl |= m::MIF_FP;
                self.emit(l0);
                let mut l1 = m::minit(m::MI_FP_LOAD, 16);
                l1.dst = vb;
                l1.base = m::MEM_RSP;
                l1.disp = ob + at as i32;
                l1.fl |= m::MIF_FP;
                self.emit(l1);
                self.emit_simd(mf, ms, 16, vd, va, vb, m::NO_REG, m::NO_REG, m::MIF_FP | m::MIF_EARLY_CLOB);
                let mut st = m::minit(m::MI_FP_STORE, 16);
                st.src0 = vd;
                st.base = m::MEM_RSP;
                st.disp = od + at as i32;
                st.fl |= m::MIF_FP;
                self.emit(st);
                at += 16;
            }
            self.vec_from_slot(cfg, mf, i, ty, od);
            return;
        }
        if c == core::SIMD_SAT_ADD || c == core::SIMD_SAT_SUB || c == core::SIMD_ABS_DIFF {
            let ms = m::MirSimd {
                kind: m::MS_VOP_IDIOM,
                ty: ty,
                src_ty: ty,
                src_ty2: T_NONE,
                aux: c as u32 | sg as u32 << 8 | 7u32 << 16,
                clob: xsimd::CLOB_V3,
                imm0: 0,
                imm1: 0,
                w_lo: 0,
                w_len: 0,
            };
            self.emit_simd(
                mf,
                ms,
                type_bytes(ty, 8) as u8,
                self.inst_vreg[i as usize],
                self.use_vreg(ops[0]),
                self.use_vreg(ops[1]),
                m::NO_REG,
                m::NO_REG,
                m::MIF_FP | m::MIF_EARLY_CLOB,
            );
            return;
        }
        let mut synth = t;
        synth.a = ops[0];
        synth.b = ops[1];
        synth.op = if c == core::SIMD_WRAP_ADD {
            O_ADD
        } else if c == core::SIMD_WRAP_SUB {
            O_SUB
        } else if c == core::SIMD_WRAP_MUL {
            O_MUL
        } else if c == core::SIMD_WRAP_NEG {
            O_NEG
        } else {
            O_FSQRT
        };
        self.lower_vec_arith(cr, cfg, mf, i, synth, st);
    }
    fn emit_vextract16(
        self: &mut Self,
        cfg: &m::MirCfg,
        mf: &mut m::MirFn,
        i: u32,
        vec: u32,
        lane: u32,
        lt: u8,
        src_ty: u8,
        eb: u32,
        fl: bool,
    ) {
        let dst = self.inst_vreg[i as usize];
        if fl && lane == 0 {
            self.emit_copy(dst, vec, eb as u8, true);
            return;
        }
        if !fl && lane == 0 && (eb == 4 || eb == 8) {
            let mut ex = m::minit(m::MI_FP_CVT, eb as u8);
            ex.sub = m::CVT_XMM_GP;
            ex.dst = dst;
            ex.src0 = vec;
            ex.fl |= m::MIF_FP;
            self.emit(ex);
            return;
        }
        if !fl && (eb == 2 || cfg.cpu.sse41) {
            let mut ex = m::minit(m::MI_FP_CVT, eb as u8);
            ex.sub = m::CVT_VEXTRACT;
            ex.dst = dst;
            ex.src0 = vec;
            ex.disp = lane as i32;
            ex.fl |= m::MIF_FP;
            self.emit(ex);
            return;
        }
        let clob = if !fl && lane != 0 && eb >= 4 && !cfg.cpu.sse41 {
            xsimd::CLOB_V1
        } else {
            0u64
        };
        let ms = m::MirSimd {
            kind: m::MS_VEXTRACT,
            ty: lt,
            src_ty: src_ty,
            src_ty2: T_NONE,
            aux: lane,
            clob: clob,
            imm0: 0,
            imm1: 0,
            w_lo: 0,
            w_len: 0,
        };
        self.emit_simd(
            mf,
            ms,
            eb as u8,
            dst,
            vec,
            m::NO_REG,
            m::NO_REG,
            m::NO_REG,
            m::MIF_FP | ast::pick(clob != 0, m::MIF_EARLY_CLOB, 0u16),
        );
    }
}
