// ARM64 scalar ALU, comparison, conversion, memory, select, vararg, and atomic emission.
import target::a64gen::core as *;
import target::a64gen::ctrl_finish as *;
import target::a64gen::opt as *;
import target::a64gen::simd as *;
import lir::ir as *;
import lir::ir as ir;
import codegen::live as lv;
import codegen::place;
import codegen::place as *;
import codegen::gen_core as gc;
import codegen::obj as ob;
import target::a64 as a;
import target::aapcs64 as cc;
import ast::ast as ast;

pub(module) const fn size_kind(n: u32) u32 {
    return switch n {
        1 => a::M_B,
        2 => a::M_H,
        4 => a::M_W,
        _ => a::M_X,
    };
}

pub(module) const fn icond(c: u16) u32 {
    let cc: [u32; 10] = [a::EQ, a::NE, a::LT, a::LE, a::GT, a::GE, a::LO, a::LS, a::HI, a::HS];
    return cc[(c as usize).min(9)];
}

pub(module) const fn fcond(c: u16, c2: &mut u32) u32 {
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

pub(module) const fn signed_cond(c: u16) bool {
    return c >= C_SLT && c <= C_SGE;
}

extend Gen {
    pub(module) fn sync(self: &mut Self, v: Value) {
        if in_vreg(self.cr.vt(v)) {
            place::spill(self, self.cr.vx(v));
        }
    }

    pub(module) fn mloc(self: &mut Self, v: Value) (u32, i64) {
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

    pub(module) fn slot_mem(self: &mut Self, s: u32, off: i64) (u32, i64) {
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

    pub(module) fn addr(self: &mut Self, v: Value, off: i64) (u32, i64) {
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

    pub(module) fn ext(self: &mut Self, v: Value, signed: bool, bits: u32) u8 {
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

    pub(module) fn cond_value(self: &mut Self, i: u32, c: u32, c2: u32) {
        if c2 == NONE && self.cr.fusable(i, i) {
            self.cr.cond = Cond { inst: self.cr.vx(i), cc: c };
            return;
        }
        if c2 == NONE && self.code.len() != 0 {
            self.tested(self.cr.vx(i), c);
        }
        self.cr.lock &= ~self.cr.tmps;
        self.cr.tmps = 0;
        let rd = self.def_step(i);
        self.emit(a::cset(false, rd, c));
        if c2 != NONE {
            self.emit(a::csel(false, 0, 1, rd, rd, a::ZR, a::invert(c2)));
        } else if self.cr.next_reads(i, i) {
            self.cr.cond = Cond { inst: self.cr.vx(i), cc: c };
        }
        self.cr.va.index_mut(i as usize).clean = true;
    }

    pub(module) fn icmp(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true;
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

    pub(module) fn folded_cmp(self: &mut Self, v: Value) u32 {
        if (v & (VPARAM | VFLAG)) != 0 || !self.cr.lv.pfold[v as usize] {
            return NONE;
        }
        if self.cr.btest_x == self.cr.vx(v) && self.flags_kept(self.btest_at, self.btest_w) {
            return self.cr.btest_cc;
        }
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

    const fn tested(self: &mut Self, x: u32, cc: u32) {
        self.cr.btest_x = x;
        self.btest_at = self.code.len() as u32 - 1;
        self.btest_w = self.code[self.btest_at as usize];
        self.cr.btest_cc = cc;
        self.btest_cmp = false;
    }

    fn conj_flags(self: &mut Self, v: Value) u32 {
        let l0 = self.cr.lock;
        let t = self.cr.b().insts[v as usize];
        let b_leaf = self.cr.lv.conj[t.b as usize] == 0;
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

    pub(module) const fn any_test(self: &Self, v: Value) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || !self.cr.lv.pfold[v as usize] {
            return false;
        }
        let t = self.cr.b().insts[v as usize];
        return t.op == O_VOP || t.op == O_ICMP && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_VOP;
    }

    // Emit NZCV-setting comparison instructions (`cmp`/`cmn`/`tst`/`fcmp`,
    // 128-bit `subs`+`sbcs`, or folded vector-mask `umaxv`/`addp`) for LIR
    // compare `t` and return the ARM64 condition code. Sets `cmp_direct` when
    // the result can branch via `cbz`/`cbnz`/`tbz`/`tbnz` without flags.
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
            let neg = 0u64.wrapping_sub(k) & mask_of(bits);
            if !signed && !small && neg != 0 && neg < 4096 {
                self.emit_cmp(a::cmn_imm(sf, ra, neg as u32));
                self.cmp_direct = true;
                return icond(c);
            }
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
        self.code[n - 1] = w | ast::pick(arith, 0x20000000u32, 0x60000000u32);
        return cc;
    }

    fn emit_cmp(self: &mut Self, w: u32) {
        let k = self.cr.lv.order[self.cr.pos as usize];
        let n = self.code.len();
        let nf = self.cr.fix.len();
        if self.cr.blk_at[k as usize] == n as u32 && self.cr.lv.npred[k as usize] == 1 && n >= 2 && self.code[n - 2] == w && (self.code[n - 1] & 0xFF000010) == 0x54000000 && nf != 0 && (self.cr.fix[nf - 1] >> 32) as usize == n - 1 {
            return;
        }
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

    pub(module) fn bit_count(self: &mut Self, i: u32, t: Inst) {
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

    pub(module) fn ctz64(self: &mut Self, rd: u32, rn: u32) {
        if self.cpu().cssc {
            self.emit(a::dp1(true, a::DP1_CTZ, rd, rn));
            return;
        }
        self.emit(a::dp1(true, a::DP1_RBIT, rd, rn));
        self.emit(a::dp1(true, a::DP1_CLZ, rd, rd));
    }

    const fn folds_in(self: &Self, v: Value) bool {
        return v != VNONE && (v & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[v as usize];
    }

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

    // Emit scalar integer arithmetic, bitwise, shift, rotate, bitfield-extract,
    // multiply-add (`madd`/`msub`), and division/remainder ops (`O_ADD`..`O_UREM`).
    // Delegates vector types to `vec_arith` and matches folded shifts, negated
    // operands (`bic`/`orn`/`eon`), and constant power-of-two/shifted immediates.
    pub(module) fn int_op(self: &mut Self, i: u32, t: Inst) bool {
        let ty = t.ty;
        let op = t.op;
        if is_vec(ty) {
            return self.vec_arith(i, t);
        }
        if self.cr.lv.pfold[i as usize] {
            return true;
        }
        if self.cr.lv.conj[i as usize] != 0 {
            let c = self.conj_flags(i);
            self.cond_value(i, c, NONE);
            return true;
        }
        let jp = self.cr.lv.join_part(self.cr.b(), i);
        if jp != VNONE {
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
        let (mul_v, add_v, is_sub) = if op == O_ADD && (t.a & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.a as usize] && self.cr.b().insts[t.a as usize].op == O_MUL {
            (t.a, t.b, false)
        } else if (op == O_ADD || op == O_SUB) && (t.b & (VPARAM | VFLAG)) == 0 && self.cr.lv.pfold[t.b as usize] && self.cr.b().insts[t.b as usize].op == O_MUL {
            (t.b, t.a, op == O_SUB)
        } else {
            (VNONE, VNONE, false)
        };
        if mul_v != VNONE {
            let m = self.cr.b().insts[mul_v as usize];
            let mut km: u64 = 0;
            let kmb = self.cr.const_of(m.b, &mut km);
            let kma = !kmb && self.cr.const_of(m.a, &mut km);
            if kmb || kma {
                let cv = km & mask_of(bits);
                if cv >= 3 && can_mul_const(sf, cv) {
                    let ra = self.reg(add_v) as u32;
                    let rn = self.reg(ast::pick(kmb, m.a, m.b)) as u32;
                    let rd = self.def_step(i) as u32;
                    if self.emit_mul_add_const(sf, is_sub, rd, ra, rn, cv, a::IP0) {
                        return true;
                    }
                }
            }
            let ra = self.reg(add_v);
            let rn = self.reg(m.a);
            let rm = self.reg(m.b);
            let rd = self.def_step(i);
            self.emit(a::madd(sf, is_sub, rd, rn, rm, ra));
            return true;
        }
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

    fn shift128(self: &mut Self, op: u8, lo: u8, hi: u8, n: u8) {
        let l = lo as u32;
        let h = hi as u32;
        let c = n as u32;
        let t = a::IP0;
        let u = a::IP1;
        if op == O_SHL {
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

    // Emit checked integer arithmetic (`O_ADDO`, `O_SUBO`, `O_MULO`) across
    // 8/16/32/64/128-bit signed and unsigned widths, setting NZCV via `adds`/
    // `subs`/`smulh`/`umulh`+`cmp` and materializing the overflow flag when live.
    pub(module) fn ovf_op(self: &mut Self, i: u32, t: Inst) bool {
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

    fn flag_set(self: &mut Self, i: u32, cc: u32) {
        let f = self.cr.lv.flag_of[i as usize];
        if f != NONE {
            if self.cr.lv.carry[i as usize] == lv::CARRY_LO {} else if self.cr.fusable(i, VFLAG | i) {
                self.cr.cond = Cond { inst: f, cc: cc };
            } else if self.cr.lv.uses[f as usize] != 0 {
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

    pub(module) fn adc(self: &mut Self, i: u32, t: Inst) {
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

    pub(module) fn carry_set(self: &mut Self, i: u32) {
        let (l, eq) = lv::join_link(self.cr.b(), i);
        let sub = self.cr.b().insts[l as usize].op == O_SUBO;
        self.cond_value(i, ast::pick(sub != eq, a::LO, a::HS), NONE);
    }

    // Emit scalar and vector type conversions (`sext`, `zext`, `trunc`, `bitcast`,
    // `fpext`, `fptrunc`, `sitofp`, `uitofp`, and checked/saturating `fptosi`/`fptoui`).
    pub(module) fn convert(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true;
        }
        let op = t.op;
        let from = self.cr.vt(t.a);
        let to = t.ty;
        if is_vec(from) || is_vec(to) {
            if op == O_BITCAST && in_vreg(from) && in_vreg(to) {
                let ra = self.reg(t.a);
                let _ = self.def_from(i, t.a, ra);
                return true;
            }
            if op == O_BITCAST && in_vreg(from) && is_int(to) && type_bytes(to, 8) == 8 && type_bytes(from, 8) == 8 {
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
        let signed = op == O_FPTOSI;
        let ra = self.reg(t.a);
        let rd = self.def_step(i) as u32;
        self.emit(a::fcvtz(tb == 64, from == T_F64, signed, rd, ra - V0));
        if tb < 32 && t.aux != CV_UNCHECKED {
            self.clamp_lane(rd as u8, tb, signed);
        }
        return true;
    }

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

    pub(module) fn ptradd(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] {
            return true;
        }
        let off = (t.c as i32) as i64;
        let (has_sym, sym_a, sym_off) = self.cr.ptradd_sym(t);
        if has_sym {
            let rd = self.def(i);
            self.sym_addr(rd, sym_a, sym_off);
            return true;
        }
        let (base, boff) = self.addr(t.a, 0);
        self.frame_use(base);
        if t.b == VNONE && off + boff == 0 && base != a::SP && base != a::FP {
            let _ = self.def_from(i, t.a, base as u8);
            return true;
        }
        if t.b == VNONE {
            let rd = self.def_step(i);
            self.add_off(rd, base, boff + off);
            return true;
        }
        let scale = scale_of(t);
        let xi = self.ext_use(t.b);
        if xi != 0 {
            let rw = self.reg(self.cr.b().insts[t.b as usize].a) as u32;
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
                let s1 = scale.trailing_zeros() as u32;
                let s2 = (scale & scale - 1).trailing_zeros() as u32;
                self.emit(a::addsub_ext(true, 0, false, a::IP1, rb, rw, xi, s1));
                self.emit(a::addsub_ext(true, 0, false, rd, a::IP1, rw, xi, s2));
            } else if rw_z32 && self.emit_mul_add_const(true, false, rd, rb, rw, scale, a::IP1) {} else {
                self.mov_imm(a::IP1 as u8, scale, true);
                self.emit(a::maddl(xi != 2, rd, rw, a::IP1, rb));
            }
            self.add_imm_any(rd as u8, ast::pick(rb == base, boff, 0) + off);
            return true;
        }
        let ity = self.cr.vt(t.b);
        let ib = type_bits(ity, self.cr.ptr);
        let ri = self.reg(t.b) as u32;
        let rd = if base == a::SP || base == a::FP && boff != 0 {
            self.def(i)
        } else {
            self.def_step(i)
        } as u32;
        let mut idx = ri;
        if ib < 64 {
            self.emit(a::sxt(true, a::IP0, ri, ib));
            idx = a::IP0;
        }
        if (base == a::SP || base == a::FP) && scale != 0 && (scale & scale - 1) == 0 && scale <= 16 {
            self.emit(a::addsub_ext(true, 0, false, rd, base, idx, 3, scale.trailing_zeros() as u32));
            self.add_imm_any(rd as u8, boff + off);
            return true;
        }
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
        if scale != 0 && (scale & scale - 1) == 0 {
            self.emit(a::addsub_reg(true, 0, false, rd, rb, idx, 0, scale.trailing_zeros() as u32));
        } else if !self.emit_mul_add_const(true, false, rd, rb, idx, scale, a::IP1) {
            self.mov_imm(a::IP1 as u8, scale, true);
            self.emit(a::madd(true, false, rd, idx, a::IP1, rb));
        }
        self.add_imm_any(rd as u8, roff + off);
        return true;
    }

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
            (self.reg_or_zr(t.b, self.cr.vt(t.b)), self.reg_or_zr(u.b, self.cr.vt(u.b)))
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

    fn took_step(self: &mut Self, j: u32) {
        let b = self.cr.b();
        let s = b.insts[j as usize];
        let r = self.cr.va[(b.insts.len() as u32 + (s.a & ~VPARAM)) as usize].reg;
        let w = self.cr.va.index_mut(j as usize);
        w.reg = r;
        w.dirty = false;
        w.clean = false;
        self.stepped.push(j);
        if self.cr.lv.seg_val(j) {
            self.cr.seg_in(self.cr.lv.seg_of(j, self.cr.pos));
        }
    }

    const fn step_else(self: &Self, j: u32, r: u8) bool {
        if !self.cr.lv.seg_val(j) {
            return false;
        }
        let s = self.cr.lv.seg_of(j, self.cr.pos);
        return s == NONE || self.cr.seg_reg[s as usize] != r;
    }

    const fn zero_quads(self: &Self, i: u32) u32 {
        let b = self.cr.b();
        let bk = b.blocks[self.cr.lv.def_blk[i as usize] as usize];
        let t = b.insts[i as usize];
        let mut n: u32 = 0;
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

    pub(module) fn load(self: &mut Self, i: u32, t: Inst) bool {
        if self.cr.lv.pfold[i as usize] || i == self.cr.ret_load {
            return true;
        }
        let ty = t.ty;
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
                self.def(i)
            } else {
                self.def_step(i)
            };
            let rt = rd & 31;
            self.emit(a::ldst_post(mkind(ty, true), true, rt, base, self.cr.b().insts[step as usize].c as i32));
            self.cr.va.index_mut(i as usize).clean = !is_v(ty) && type_bits(ty, self.cr.ptr) < 64;
            self.took_step(step);
            return true;
        }
        if self.cr.lv.fold[i as usize] {
            let (rn, rm, sc, opt) = self.folded(i);
            let rd = if in_vreg(ty) {
                self.def(i)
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
                self.def(i)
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
            let rd = self.def(i);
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

    fn store_val_reg(self: &mut Self, ty: u8, v: Value) u8 {
        if in_vreg(ty) {
            return self.vec_use(v, V0 + 30);
        }
        return self.reg_or_zr(v, ty);
    }

    pub(module) fn store(self: &mut Self, t: Inst) bool {
        let ty = self.cr.vt(t.b);
        if self.cr.lv.relay.len() != 0 && self.cr.lv.relay[self.cr.cur as usize] != NONE {
            return true;
        }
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

    pub(module) fn mem_block(self: &mut Self, i: u32, t: Inst) bool {
        let mut n: u64 = 0;
        let known = self.cr.const_of(t.c, &mut n);
        let overlap = t.op == O_MEMCPY && t.aux == MEM_OVERLAP;
        if known && n == 0 {
            return true;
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
                    self.emit(a::uxt(a::IP0, rb, 8));
                    self.mov_imm(a::IP1 as u8, 0x0101010101010101, true);
                    self.emit(a::mul(true, a::IP0, a::IP0, a::IP1));
                    a::IP0 as u8
                } else {
                    self.mov_imm(a::IP0 as u8, byte * 0x0101010101010101, true);
                    a::IP0 as u8
                };
                let mut at: u32 = 0;
                if n >= 32 && qpair_fits(doff) && qpair_fits(doff + (n as i64 & ~31) - 32) {
                    if byte == 0 {
                        self.emit(0x6F00E41F);
                    } else {
                        self.emit(0x4E010C00 | a::IP0 << 5 | 31);
                    }
                    self.frame_use(db);
                    while n as u32 - at >= 32 {
                        self.emit(a::ldstp(a::M_VQ, false, 2, 31, 31, db, (doff + at as i64) as i32));
                        at += 32;
                    }
                }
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

    // Emit a call to an internal per-object ARM64 bulk memory helper stub
    // (`memcpy`, `memset`, `memmove`, `memcmp` selected by `kind`), lazily
    // synthesizing the NEON/16-byte loop stub into the object on first use.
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
                    ws.push(0x6F00E41F);
                } else {
                    ws.push(0x4E010C00 | 1u32 << 5 | 31);
                }
                ws.push(a::addsub_reg(true, 0, false, a::IP1, 0, 2, 0, 0));
                ws.push(a::cmp_imm(true, 2, 16));
                let b_lt16 = ws.len() as u32;
                ws.push(a::bcond(a::LO, 0));
                ws.push(a::cmp_imm(true, 2, 32));
                let b_gt32 = ws.len() as u32;
                ws.push(a::bcond(a::HI, 0));
                ws.push(a::ldst_uimm(a::M_VQ, false, 31, 0, 0));
                ws.push(a::ldst_unscaled(a::M_VQ, false, 31, a::IP1, -16));
                ws.push(a::RET);
                ws[b_gt32 as usize] = a::repatch(ws[b_gt32 as usize], ((ws.len() as u32 - b_gt32) * 4) as i32);
                ws.push(a::cmp_imm(true, 2, 64));
                let b_gt64 = ws.len() as u32;
                ws.push(a::bcond(a::HI, 0));
                ws.push(a::ldstp(a::M_VQ, false, 2, 31, 31, 0, 0));
                ws.push(a::ldstp(a::M_VQ, false, 2, 31, 31, a::IP1, -32));
                ws.push(a::RET);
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
                ws.push(a::addsub_reg(true, 0, false, a::IP0, 0, 2, 0, 0));
                ws.push(a::addsub_reg(true, 0, false, a::IP1, 1, 2, 0, 0));
                ws.push(a::cmp_imm(true, 2, 16));
                let b_lt16 = ws.len() as u32;
                ws.push(a::bcond(a::LO, 0));
                ws.push(a::cmp_imm(true, 2, 32));
                let b_gt32 = ws.len() as u32;
                ws.push(a::bcond(a::HI, 0));
                ws.push(a::ldst_uimm(a::M_VQ, true, 30, 1, 0));
                ws.push(a::ldst_unscaled(a::M_VQ, true, 31, a::IP1, -16));
                ws.push(a::ldst_uimm(a::M_VQ, false, 30, 0, 0));
                ws.push(a::ldst_unscaled(a::M_VQ, false, 31, a::IP0, -16));
                ws.push(a::RET);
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
        self.cr.va.index_mut(i as usize).clean = bits == 32 || bits < 32 && !signed;
        return true;
    }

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

    pub(module) const fn flags_kept(self: &Self, at: u32, w: u32) bool {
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

    pub(module) const fn is_bool_val(self: &Self, v: Value, depth: u32) bool {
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

    pub(module) const fn not_bool_src(self: &Self, v: Value) Value {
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

    pub(module) fn select_op(self: &mut Self, i: u32, t: Inst) bool {
        let ty = t.ty;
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
        if cb && cc2 && ((kb & m) == 1 && (kc & m) == 0 || (kb & m) == 0 && (kc & m) == 1) {
            let rd = self.def_step(i) as u32;
            self.emit(a::cset(sf, rd, ast::pick((kb & m) == 1, cc, a::invert(cc))));
            self.cr.va.index_mut(i as usize).clean = true;
            return true;
        }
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
        self.emit(a::csel(sf, (k != 1) as u32, (k == 1) as u32, rd, rx, a::ZR, cond));
        if bits == 32 || bits < 32 && k == 1 && self.val_clean(x, rx, bits) {
            self.cr.va.index_mut(i as usize).clean = true;
        }
        return true;
    }

    pub(module) const fn fzero(self: &Self, v: Value) bool {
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

    fn reg_or_zr(self: &mut Self, v: Value, ty: u8) u8 {
        let mut k: u64 = 0;
        if !is_v(ty) && self.cr.const_of(v, &mut k) && k == 0 {
            return a::ZR as u8;
        }
        return self.reg(v);
    }

    pub(module) fn va_arg(self: &mut Self, i: u32, t: Inst) bool {
        let ra = self.reg(t.a) as u32;
        let ty = t.ty;
        let ap = self.tmp(false);
        let sz = type_bytes(ty, self.cr.ptr);
        let al16 = type_align(ty, self.cr.ptr) == 16;
        if self.apple {
            self.mem(a::M_X, true, ap, ra, 0);
            if sz > 16 {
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
            let g = self.cr.slot_alloc(sz, 16);
            for k in 0..n {
                self.copy_mem(a::SP, g + k * es, ap, 16 * k, es);
            }
            self.add_off(ap, a::SP, g);
        }
        let w_done = self.code.len() as u32;
        self.emit(a::b(0));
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

    // Emit memory fences (`dmb ish`) and atomic load/store/RMW/CAS operations
    // using ARMv8.1 LSE (`ldadd`/`swp`/`cas`) when available or LL/SC `ldxr`/`stxr`
    // retry loops with acquire/release ordering barriers.
    pub(module) fn atomic(self: &mut Self, i: u32, t: Inst) bool {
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
            let rd = self.def_step(i) as u32;
            if !self.cpu().lse {
                let need_ip1 = base == a::SP || base == a::FP || off != 0;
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

    fn cmp_old(self: &mut Self, size: u32, re: u32) {
        let sf = size == 3;
        if size < 2 {
            self.emit(a::addsub_ext(false, 1, true, a::ZR, a::IP0, re, size, 0));
        } else {
            self.emit(a::addsub_reg(sf, 1, true, a::ZR, a::IP0, re, 0, 0));
        }
    }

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
