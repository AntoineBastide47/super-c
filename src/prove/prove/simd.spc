// Symbolic SIMD vector rvalue and method lowering (`simd_rvalue`, `simd_call`),
// SIMD lane/mask/approx/swizzle semantics, and SIMD float fact recording.
import prove::prove::core as *;
import prove::terms as *;
import prove::path_facts as *;
import prove::solver as *;
import ast::ast as *;
import lexer::token as tok;
import lexer::token_type as tt;
import ir::core as ir;
import build_system::manifest as bman;
import prove::prove::types as *;
import prove::prove::vc as *;
import prove::prove::quant as *;
import prove::prove::places as *;
import prove::prove::raw_mem as *;
import prove::prove::rvalues as *;
import prove::prove::arith as *;
import prove::prove::seq_dict as *;
import prove::prove::calls as *;

extend Prover {
    pub(module) fn simd_info(self: &Self, cm: ModuleId, ty: TypeId) (bool, ModuleId, TypeId, u32, u16, bool) {
        if ty == TYPE_NONE {
            return false, 0, TYPE_NONE, 0, W_OTHER, false;
        }
        let (rm, rt) = self.resolve(cm, ty);
        if rt == TYPE_NONE {
            return false, 0, TYPE_NONE, 0, W_OTHER, false;
        }
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_SIMD {
            return false, 0, TYPE_NONE, 0, W_OTHER, false;
        }
        let n = if y.arr_sym() {
            let (ok, nv) = self.eval_const_ty(rm, y.as_data.arr.len as TypeId);
            pick(ok && nv > 0 && nv <= 64, nv as u32, 0u32)
        } else if y.as_data.arr.len > 0 && y.as_data.arr.len <= 64 {
            y.as_data.arr.len
        } else {
            0u32
        };
        let et = y.as_data.arr.elem;
        let (ew, esg) = self.ty_of(rm, et);
        return true, rm, et, n, ew, esg;
    }

    pub(module) fn simd_cast_val(
        self: &mut Self,
        cm: ModuleId,
        pc: &mut Vector<u32>,
        x: u32,
        xty: TypeId,
        rm: ModuleId,
        rty: TypeId,
        unchecked: bool,
        rid: u32,
        own: bool,
        ovf: u8,
        key: u64,
        sp: tok::Span,
    ) u32 {
        let (is_ss, sm, set, sn, sw, ssg) = self.simd_info(cm, xty);
        let (is_ds, dm, det, dn, dw, dsg) = self.simd_info(rm, rty);
        if !is_ss || !is_ds || sn != dn {
            return NONE;
        }
        let sf = self.float_w(sm, set);
        let df = self.float_w(dm, det);
        if sf == 0 && df == 0 && sw > W_BOOL && !exact_w(sw) && sw != W_OTHER && dw > W_BOOL && !exact_w(dw) && dw != W_OTHER {
            if sn > 0 {
                let mut lanes = Vector::<u32>::with_capacity(sn as usize);
                for i in 0..sn {
                    let li = self.simd_lane(x, i, sw, ssg);
                    let wv = self.widened(li, dw, dsg);
                    lanes.push(
                        if wv != NONE {
                            wv
                        } else {
                            self.tm.unary(T_CAST, li, dw, dsg)
                        },
                    );
                }
                return self.tm.pool(T_AGG, &lanes, Num::zero());
            }
            let mut xs = self.take_u32();
            xs.push(x);
            let extra = sw as u64 | pick(ssg, 1u64 << 15, 0u64);
            let r = self.tm.call(SIMD_SYM_BASE | SS_CAST << 16 | extra, &xs, W_OTHER, false);
            self.put_u32(xs);
            return r;
        }
        if sn == 0 {
            return NONE;
        }
        if sf != 0 && df != 0 {
            let mut lanes = Vector::<u32>::with_capacity(sn as usize);
            let fd = host_fd(df) | host_fd(sf) << 32;
            for i in 0..sn {
                let li = self.simd_lane(x, i, sf, false);
                lanes.push(self.tm.fconv(T_FCVT, li, df, false, fd));
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        if sf == 0 && df != 0 && sw > W_BOOL && !exact_w(sw) && sw <= 64 {
            let mut lanes = Vector::<u32>::with_capacity(sn as usize);
            let dfd = host_fd(df);
            for i in 0..sn {
                let li = self.simd_lane(x, i, sw, ssg);
                lanes.push(self.tm.fconv(T_ITOF, li, df, false, dfd));
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        if sf != 0 && df == 0 && dw > W_BOOL && !exact_w(dw) && dw <= 64 {
            let mut lanes = Vector::<u32>::with_capacity(sn as usize);
            let sfd = host_fd(sf);
            let check_facts = !unchecked && own && self.facts_on && !self.facts_only && !self.cost_on && !self.in_ghost && self.chain_depth == 0 && rid < ir::FACT_VAL_MASK;
            let mut all_ok = check_facts;
            for i in 0..sn {
                let li = self.simd_lane(x, i, sf, false);
                lanes.push(self.tm.fconv(T_FTOI, li, dw, dsg, sfd));
                if unchecked {
                    let fits = self.float_fits_int(li, sf, dw, dsg);
                    if ovf != OVF_EXACT && ovf != OVF_PATH {
                        self.oblige(
                            pc,
                            fits,
                            key,
                            sp,
                            format(
                                "cannot prove that this lane is not NaN and that its truncation fits the integer type",
                            ),
                            String::from_str("unchecked float-to-int cast of NaN or out-of-range lane is undefined"),
                        );
                    }
                    pc.push(fits);
                } else if all_ok {
                    let fits = self.float_fits_int(li, sf, dw, dsg);
                    if !self.fact_holds(pc, fits, FACT_STEPS, false) {
                        all_ok = false;
                    }
                }
            }
            if check_facts {
                self.note_proved(true, ir::FACT_ARITH_NSW | rid, all_ok);
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        return NONE;
    }

    fn simd_cast_changed_val(self: &mut Self, cm: ModuleId, x: u32, xty: TypeId, dm0: ModuleId, dty: TypeId) u32 {
        let (is_ss, sm, set, sn, sw, ssg) = self.simd_info(cm, xty);
        let (is_ds, dm, det, dn, dw, dsg) = self.simd_info(dm0, dty);
        if !is_ss || !is_ds || sn == 0 || sn != dn {
            return NONE;
        }
        let sf = self.float_w(sm, set);
        let df = self.float_w(dm, det);
        if sf == 0 && df == 0 && sw > W_BOOL && !exact_w(sw) && sw != W_OTHER && dw > W_BOOL && !exact_w(dw) && dw != W_OTHER {
            let (dlo, dhi) = Terms::range(dw, dsg);
            let lo_t = self.tm.int(dlo, W_INT, true);
            let hi_t = self.tm.int(dhi, W_INT, true);
            let mut lanes = Vector::<u32>::with_capacity(sn as usize);
            for i in 0..sn {
                let ai = self.simd_lane(x, i, sw, ssg);
                let aw = self.widened(ai, W_INT, true);
                let ax = if aw != NONE {
                    aw
                } else {
                    self.tm.unary(T_CAST, ai, W_INT, true)
                };
                let ok = self.tm.and(self.tm.cmp(T_LE, lo_t, ax), self.tm.cmp(T_LE, ax, hi_t));
                lanes.push(self.tm.not(ok));
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        if sf != 0 && df == 0 && dw > W_BOOL && !exact_w(dw) && dw <= 64 {
            let sfd = host_fd(sf);
            let mut lanes = Vector::<u32>::with_capacity(sn as usize);
            for i in 0..sn {
                let ai = self.simd_lane(x, i, sf, false);
                let ait = self.tm.at(ai);
                let ok = if ait.op == T_FRINT && (self.tm.k0(&ait) >> 32) as u16 == FR_TRUNC {
                    self.float_fits_int(ait.a, sf, dw, dsg)
                } else {
                    let fits = self.float_fits_int(ai, sf, dw, dsg);
                    let tr = self.tm.frint(ai, FR_TRUNC, sf, sfd);
                    self.tm.and(fits, self.tm.fcmp(T_FEQ, tr, ai, sfd))
                };
                lanes.push(self.tm.not(ok));
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        if sf != 0 && df != 0 {
            let sfd = host_fd(sf);
            let fwd = host_fd(df) | sfd << 32;
            let bwd = sfd | host_fd(df) << 32;
            let mut lanes = Vector::<u32>::with_capacity(sn as usize);
            for i in 0..sn {
                let ai = self.simd_lane(x, i, sf, false);
                let nn = self.tm.fcmp(T_FEQ, ai, ai, sfd);
                let d = self.tm.fconv(T_FCVT, ai, df, false, fwd);
                let back = self.tm.fconv(T_FCVT, d, sf, false, bwd);
                let ok = self.tm.and(nn, self.tm.fcmp(T_FEQ, back, ai, sfd));
                lanes.push(self.tm.not(ok));
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        return NONE;
    }

    fn simd_fminmax_lane(self: &mut Self, is_min: bool, prop_nan: bool, a: u32, b: u32, fw: u16) u32 {
        if a == b {
            return a;
        }
        let fd = host_fd(fw);
        let na = self.float_class(FC_NAN, a, fw, fd);
        let nb = self.float_class(FC_NAN, b, fw, fd);
        let za = self.float_class(FC_ZERO, a, fw, fd);
        let zb = self.float_class(FC_ZERO, b, fw, fd);
        let neg_a = self.float_class(FC_NEG, a, fw, fd);
        let cmp = pick(is_min, self.tm.fcmp(T_FLT, a, b, fd), self.tm.fcmp(T_FLT, b, a, fd));
        let ztie = self.tm.and(self.tm.and(za, zb), pick(is_min, neg_a, self.tm.not(neg_a)));
        let pick_a = self.tm.or(cmp, ztie);
        let ord = self.tm.choose(pick_a, a, b, fw);
        if prop_nan {
            return self.tm.choose(na, a, self.tm.choose(nb, b, ord, fw), fw);
        }
        return self.tm.choose(na, b, self.tm.choose(nb, a, ord, fw), fw);
    }

    fn simd_byte_of(self: &mut Self, src: u32, j: u32, k: u32, sw: u16, ssg: bool) u32 {
        let mut xs = self.take_u32();
        xs.push(src);
        xs.push(self.tm.int(wide(j), 64, false));
        xs.push(self.tm.int(wide(k), 64, false));
        let b = self.tm.call(SIMD_BYTE_KEY, &xs, 8, false);
        self.put_u32(xs);
        if !self.tflag(b, TF_SELD) && sw == (k * 8) as u16 && !exact_w(sw) && sw <= 64 {
            self.tflag_set(b, TF_SELD);
            let usrc = pick(ssg, self.tm.unary(T_CAST, src, sw, false), src);
            let shift_i = pick(self.big, k - 1 - j, j);
            let sh = pick(
                shift_i == 0,
                usrc,
                self.tm.arith(T_SHR, usrc, self.tm.int(wide(shift_i * 8), sw, false), sw, false),
            );
            let bv = self.tm.unary(T_CAST, sh, 8, false);
            self.anchor(b, self.tm.cmp(T_EQ, b, bv));
        }
        return b;
    }

    // Evaluates a lane read `sel(v, key)` on a symbolic SIMD vector (`SS_IOTA`, `SS_SPLAT`, `SS_BIN`,
    // `SS_CMP`, `SS_CHOOSE`, `SS_SWIZZLE`, `SS_LOAD`, etc.) without eagerly materializing all N lanes,
    // returning the closed-form lane term at index `key` or `NONE` to fall back to opaque `T_SEL`.
    pub(module) fn simd_sym_sel(self: &mut Self, v: u32, ao: &Term, key: u32, w: u16, sg: bool) u32 {
        let tag = self.tm.k0(ao);
        let kind = tag >> 16 & 0xFFFF;
        let extra = tag & 0xFFFF;
        let n = ao.b;
        let base = ao.a as usize;
        if kind == SS_IOTA {
            if w > W_BOOL && !exact_w(w) && w != W_OTHER {
                let kt = self.tm.at(key);
                return pick(kt.w == w && kt.sg == sg, key, self.tm.unary(T_CAST, key, w, sg));
            }
        } else if kind == SS_FNEG {
            if n >= 1 && (w == 32 || w == 64) && !sg {
                let a0 = self.tm.args[base];
                return self.tm.fneg(self.sel(a0, key, w, false), w);
            }
        } else if kind == SS_FABS {
            if n >= 1 && (w == 32 || w == 64) && !sg {
                let a0 = self.tm.args[base];
                return self.tm.fabs(self.sel(a0, key, w, false), w);
            }
        } else if kind == SS_FSQRT {
            if n >= 1 && (w == 32 || w == 64) && !sg {
                let a0 = self.tm.args[base];
                return self.tm.fconv(T_FSQRT, self.sel(a0, key, w, false), w, false, host_fd(w));
            }
        } else if kind == SS_FRINT {
            if n >= 1 && (w == 32 || w == 64) && !sg {
                let a0 = self.tm.args[base];
                return self.tm.frint(self.sel(a0, key, w, false), extra as u16, w, host_fd(w));
            }
        } else if kind == SS_FCLASS {
            if n >= 1 && w == W_BOOL {
                let a0 = self.tm.args[base];
                let fc = (extra & 0xFF) as u8;
                let fw = (extra >> 8 & 0xFF) as u16;
                if fw == 32 || fw == 64 {
                    return self.float_class(fc, self.sel(a0, key, fw, false), fw, host_fd(fw));
                }
            }
        } else if kind == SS_FBIN {
            if n >= 2 {
                let a0 = self.tm.args[base];
                let a1 = self.tm.args[base + 1];
                let op = (extra & 0xFF) as u8;
                let fw = (extra >> 8 & 0xFF) as u16;
                if fw == 32 || fw == 64 {
                    let xi = self.sel(a0, key, fw, false);
                    let yi = self.sel(a1, key, fw, false);
                    let fd = host_fd(fw);
                    if op == tt::TokenType::Plus as u8 {
                        return self.tm.farith(T_FADD, xi, yi, fw, fd);
                    } else if op == tt::TokenType::Minus as u8 {
                        return self.tm.farith(T_FADD, xi, self.tm.fneg(yi, fw), fw, fd);
                    } else if op == tt::TokenType::Star as u8 {
                        return self.tm.farith(T_FMUL, xi, yi, fw, fd);
                    } else if op == tt::TokenType::Slash as u8 {
                        return self.tm.farith(T_FDIV, xi, yi, fw, fd);
                    } else if op == tt::TokenType::Percent as u8 {
                        return self.tm.farith(T_FREM, xi, yi, fw, fd);
                    } else if op == tt::TokenType::EqualEqual as u8 {
                        return self.tm.fcmp(T_FEQ, xi, yi, fd);
                    } else if op == tt::TokenType::BangEqual as u8 {
                        return self.tm.not(self.tm.fcmp(T_FEQ, xi, yi, fd));
                    } else if op == tt::TokenType::LessThan as u8 {
                        return self.tm.fcmp(T_FLT, xi, yi, fd);
                    } else if op == tt::TokenType::LessThanEqual as u8 {
                        return self.tm.fcmp(T_FLE, xi, yi, fd);
                    } else if op == tt::TokenType::GreaterThan as u8 {
                        return self.tm.fcmp(T_FLT, yi, xi, fd);
                    } else if op == tt::TokenType::GreaterThanEqual as u8 {
                        return self.tm.fcmp(T_FLE, yi, xi, fd);
                    }
                }
            }
        } else if kind == SS_FCOPYSIGN {
            if n >= 2 && (w == 32 || w == 64) && !sg {
                let a0 = self.tm.args[base];
                let a1 = self.tm.args[base + 1];
                let xi = self.sel(a0, key, w, false);
                let yi = self.sel(a1, key, w, false);
                return self.tm.fcopysign(xi, yi, w);
            }
        } else if kind == SS_FMINMAX {
            if n >= 2 && (w == 32 || w == 64) && !sg {
                let a0 = self.tm.args[base];
                let a1 = self.tm.args[base + 1];
                let xi = self.sel(a0, key, w, false);
                let yi = self.sel(a1, key, w, false);
                return self.simd_fminmax_lane((extra & 1) != 0, (extra & 2) != 0, xi, yi, w);
            }
        } else if kind == SS_FFMA {
            if n >= 3 && (w == 32 || w == 64) && !sg {
                let a0 = self.tm.args[base];
                let a1 = self.tm.args[base + 1];
                let a2 = self.tm.args[base + 2];
                let xi = self.sel(a0, key, w, false);
                let yi = self.sel(a1, key, w, false);
                let zi = self.sel(a2, key, w, false);
                let mut fv = self.take_u32();
                fv.push(xi);
                fv.push(yi);
                fv.push(zi);
                let r = self.tm.ffma(&fv, w, host_fd(w));
                self.put_u32(fv);
                return r;
            }
        } else if kind == SS_CHOOSE {
            if n >= 3 {
                let a0 = self.tm.args[base];
                let a1 = self.tm.args[base + 1];
                let a2 = self.tm.args[base + 2];
                let mi = self.sel(a0, key, W_BOOL, false);
                let xi = self.sel(a1, key, w, sg);
                let yi = self.sel(a2, key, w, sg);
                if w > W_BOOL && !exact_w(w) && w != W_OTHER && !sg {
                    return self.tm.choose(mi, xi, yi, w);
                }
                if w == W_BOOL {
                    return self.tm.or(self.tm.and(mi, xi), self.tm.and(self.tm.not(mi), yi));
                }
                let r = self.tm.var(w, sg);
                let f = self.tm.or(
                    self.tm.and(mi, self.tm.cmp(T_EQ, r, xi)),
                    self.tm.and(self.tm.not(mi), self.tm.cmp(T_EQ, r, yi)),
                );
                self.anchor(r, f);
                return r;
            }
        } else if kind == SS_MNOT {
            if n >= 1 && w == W_BOOL {
                let a0 = self.tm.args[base];
                return self.tm.not(self.sel(a0, key, W_BOOL, false));
            }
        } else if kind == SS_MBIN {
            if n >= 2 && w == W_BOOL {
                let a0 = self.tm.args[base];
                let a1 = self.tm.args[base + 1];
                let xi = self.sel(a0, key, W_BOOL, false);
                let yi = self.sel(a1, key, W_BOOL, false);
                let op = extra as u8;
                if op == tt::TokenType::Ampersand as u8 {
                    return self.tm.and(xi, yi);
                } else if op == tt::TokenType::Pipe as u8 {
                    return self.tm.or(xi, yi);
                } else if op == tt::TokenType::Caret as u8 {
                    return self.tm.cmp(T_NE, xi, yi);
                }
            }
        } else if kind == SS_MFROM_BITS {
            if n >= 1 && w == W_BOOL {
                let a0 = self.tm.args[base];
                let a0t = self.tm.at(a0);
                if a0t.op == T_INT && self.tm.k0(&a0t) == 0 {
                    return self.tm.boolean(false);
                }
                let xw = a0t.w;
                let xsg = a0t.sg;
                let kt = self.tm.at(key);
                let sh_k = pick(kt.w == xw && kt.sg == xsg, key, self.tm.unary(T_CAST, key, xw, xsg));
                let sh = self.tm.arith(T_SHR, a0, sh_k, xw, xsg);
                let b = self.tm.arith(T_BAND, sh, self.tm.int(Num::one(), xw, xsg), xw, xsg);
                return self.tm.cmp(T_NE, b, self.tm.int(Num::zero(), xw, xsg));
            }
        } else if kind == SS_ICMP {
            if n >= 2 && w == W_BOOL {
                let a0 = self.tm.args[base];
                let a1 = self.tm.args[base + 1];
                let c = (extra & 0xFF) as u8;
                let alw = (extra >> 8 & 0x7F) as u16;
                let alsg = (extra >> 15 & 1) != 0;
                let xi = self.sel(a0, key, alw, alsg);
                let yi = self.sel(a1, key, alw, alsg);
                return if c == ir::SIMD_CMP_EQ {
                    self.tm.cmp(T_EQ, xi, yi)
                } else if c == ir::SIMD_CMP_NE {
                    self.tm.cmp(T_NE, xi, yi)
                } else if c == ir::SIMD_CMP_LT {
                    self.tm.cmp(T_LT, xi, yi)
                } else if c == ir::SIMD_CMP_LE {
                    self.tm.cmp(T_LE, xi, yi)
                } else if c == ir::SIMD_CMP_GT {
                    self.tm.cmp(T_LT, yi, xi)
                } else {
                    self.tm.cmp(T_LE, yi, xi)
                };
            }
        } else if kind == SS_IMINMAX {
            if n >= 2 && w > W_BOOL && !exact_w(w) && w != W_OTHER {
                let a0 = self.tm.args[base];
                let a1 = self.tm.args[base + 1];
                let is_min = (extra & 1) != 0;
                let xi = self.sel(a0, key, w, sg);
                let yi = self.sel(a1, key, w, sg);
                let le = self.tm.cmp(T_LE, xi, yi);
                let pick_x = pick(is_min, le, self.tm.not(le));
                if !sg {
                    return self.tm.choose(pick_x, xi, yi, w);
                }
                let r = self.tm.var(w, sg);
                let f = self.tm.or(
                    self.tm.and(pick_x, self.tm.cmp(T_EQ, r, xi)),
                    self.tm.and(self.tm.not(pick_x), self.tm.cmp(T_EQ, r, yi)),
                );
                self.anchor(r, f);
                return r;
            }
        } else if kind == SS_IBNOT {
            if n >= 1 && w > W_BOOL && !exact_w(w) && w != W_OTHER {
                let a0 = self.tm.args[base];
                return self.tm.unary(T_BNOT, self.sel(a0, key, w, sg), w, sg);
            }
        } else if kind == SS_IBIT {
            if n >= 2 && w > W_BOOL && !exact_w(w) && w != W_OTHER {
                let a0 = self.tm.args[base];
                let a1 = self.tm.args[base + 1];
                let xi = self.sel(a0, key, w, sg);
                let yi = self.sel(a1, key, w, sg);
                let op = extra as u8;
                let bo = if op == tt::TokenType::Ampersand as u8 {
                    T_BAND
                } else if op == tt::TokenType::Pipe as u8 {
                    T_BOR
                } else {
                    T_BXOR
                };
                return self.tm.arith(bo, xi, yi, w, sg);
            }
        } else if kind == SS_IWRAP_BIN {
            if n >= 2 && w > W_BOOL && !exact_w(w) && w != W_OTHER {
                let a0 = self.tm.args[base];
                let a1 = self.tm.args[base + 1];
                let c = extra as u8;
                let xi = self.sel(a0, key, w, sg);
                let yi = self.sel(a1, key, w, sg);
                if c == ir::SIMD_WRAP_SHL || c == ir::SIMD_WRAP_SHR {
                    let sh = self.tm.arith(T_BAND, yi, self.tm.int(wide(w - 1), w, sg), w, sg);
                    return self.tm.arith(pick(c == ir::SIMD_WRAP_SHL, T_SHL, T_SHR), xi, sh, w, sg);
                }
                let to = pick(c == ir::SIMD_WRAP_ADD, T_ADD, pick(c == ir::SIMD_WRAP_SUB, T_SUB, T_MUL));
                return self.tm.arith(to, xi, yi, w, sg);
            }
        } else if kind == SS_IWRAP_NEG {
            if n >= 1 && w > W_BOOL && !exact_w(w) && w != W_OTHER {
                let a0 = self.tm.args[base];
                return self.tm.neg(self.sel(a0, key, w, sg), w, sg);
            }
        } else if kind == SS_BITCAST_EQ {
            if n >= 1 && w > W_BOOL && !exact_w(w) && w != W_OTHER {
                let a0 = self.tm.args[base];
                let alw = (extra & 0x7FFF) as u16;
                let alsg = (extra >> 15 & 1) != 0;
                if alw == w {
                    let xi = self.sel(a0, key, alw, alsg);
                    return pick(alsg == sg, xi, self.tm.unary(T_CAST, xi, w, sg));
                }
            }
        } else if kind == SS_LOAD {
            if n >= 2 {
                let a0 = self.tm.args[base];
                let a1 = self.tm.args[base + 1];
                let stx = self.tm.at(a1);
                let kt = self.tm.at(key);
                let kk = pick(kt.w == stx.w && kt.sg == stx.sg, key, self.tm.unary(T_CAST, key, stx.w, stx.sg));
                let ix = self.tm.arith(T_ADD, a1, kk, stx.w, stx.sg);
                return self.seq_at(a0, ix, w, sg);
            }
        } else if kind == SS_GICMP {
            if n >= 2 && w == W_BOOL {
                if let Some(etp) = self.simd_sym_elem.get(&v) {
                    let etv = *etp;
                    let sm = (etv >> 32) as ModuleId;
                    let set = (etv & 0xFFFFFFFFu64) as TypeId;
                    let a0 = self.tm.args[base];
                    let a1 = self.tm.args[base + 1];
                    let c = (extra & 0xFF) as u8;
                    let xi = self.sel(a0, key, W_OTHER, false);
                    let yi = self.sel(a1, key, W_OTHER, false);
                    return if c == ir::SIMD_CMP_EQ {
                        self.tm.cmp(T_EQ, xi, yi)
                    } else if c == ir::SIMD_CMP_NE {
                        self.tm.cmp(T_NE, xi, yi)
                    } else if c == ir::SIMD_CMP_LT {
                        self.less_term(sm, set, xi, yi)
                    } else if c == ir::SIMD_CMP_LE {
                        self.tm.not(self.less_term(sm, set, yi, xi))
                    } else if c == ir::SIMD_CMP_GT {
                        self.less_term(sm, set, yi, xi)
                    } else {
                        self.tm.not(self.less_term(sm, set, xi, yi))
                    };
                }
            }
        } else if kind == SS_GIMINMAX {
            if n >= 2 && w == W_OTHER {
                if let Some(etp) = self.simd_sym_elem.get(&v) {
                    let etv = *etp;
                    let sm = (etv >> 32) as ModuleId;
                    let set = (etv & 0xFFFFFFFFu64) as TypeId;
                    let a0 = self.tm.args[base];
                    let a1 = self.tm.args[base + 1];
                    let is_min = (extra & 1) != 0;
                    let xi = self.sel(a0, key, W_OTHER, false);
                    let yi = self.sel(a1, key, W_OTHER, false);
                    let lt = self.less_term(sm, set, xi, yi);
                    let r = self.tm.var(W_OTHER, false);
                    let f = self.tm.or(
                        self.tm.and(lt, self.tm.cmp(T_EQ, r, pick(is_min, xi, yi))),
                        self.tm.and(self.tm.not(lt), self.tm.cmp(T_EQ, r, pick(is_min, yi, xi))),
                    );
                    self.anchor(r, f);
                    return r;
                }
            }
        } else if kind == SS_CAST {
            if n >= 1 && w > W_BOOL && !exact_w(w) && w != W_OTHER {
                let a0 = self.tm.args[base];
                let alw = (extra & 0x7FFF) as u16;
                let alsg = (extra >> 15 & 1) != 0;
                let xi = self.sel(a0, key, alw, alsg);
                let wv = self.widened(xi, w, sg);
                return if wv != NONE {
                    wv
                } else {
                    self.tm.unary(T_CAST, xi, w, sg)
                };
            }
        }
        return NONE;
    }

    pub(module) fn mask_info(self: &Self, cm: ModuleId, ty: TypeId) (bool, u32) {
        if ty == TYPE_NONE {
            return false, 0;
        }
        let (rm, rt) = self.resolve(cm, ty);
        if rt == TYPE_NONE {
            return false, 0;
        }
        let y = *self.ast_of(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_MASK {
            return false, 0;
        }
        let n = if y.arr_sym() {
            let (ok, nv) = self.eval_const_ty(rm, y.as_data.arr.len as TypeId);
            pick(ok && nv > 0 && nv <= 64, nv as u32, 0u32)
        } else if y.as_data.arr.len > 0 && y.as_data.arr.len <= 64 {
            y.as_data.arr.len
        } else {
            0u32
        };
        return true, n;
    }

    pub(module) fn simd_lane(self: &mut Self, v: u32, i: u32, lw: u16, lsg: bool) u32 {
        let k = self.tm.int(wide(i), 64, false);
        return self.sel(v, k, lw, lsg);
    }

    fn unmodeled_trap(self: &mut Self, pc: &Vector<u32>, ovf: u8, is_ovf: bool, key: u64, sp: tok::Span) {
        let no = self.tm.boolean(false);
        if is_ovf {
            if ovf == OVF_PROVE {
                self.oblige(
                    pc,
                    no,
                    key,
                    sp,
                    String::from_str("cannot prove that this operation does not overflow"),
                    String::new(),
                );
            }
        } else if self.in_ghost || self.no_panic && self.chain_depth == 0 {
            self.oblige(
                pc,
                no,
                OB_PANIC << 56 | key & 0xFFFFFFFFFFFFFFu64,
                sp,
                String::from_str("cannot prove that this check holds"),
                String::from_str(
                    pick(self.in_ghost, "ghost code never runs: each of its checks is an obligation", NO_PANIC_NOTE),
                ),
            );
        }
        if self.def_walk {
            self.def_guard = true;
        }
    }

    fn simd_checked_lane(self: &mut Self, exact: u32, pc: &mut Vector<u32>, ovf: u8, key: u64, sp: tok::Span) (
        u32,
        bool
    ) {
        let ex0 = self.tm.at(exact);
        if !exact_w(ex0.w) && ex0.w > W_BOOL {
            if let Some((elo, ehi)) = self.lin_bounds(exact) {
                let (rlo, rhi) = Terms::range(ex0.w, ex0.sg);
                if rlo <= elo && ehi <= rhi {
                    return exact, true;
                }
            }
        }
        let fits = self.tm.in_range(exact);
        if self.tm.is_true(fits) {
            return exact, true;
        }
        if ovf == OVF_EXACT {
            return exact, false;
        }
        if ovf == OVF_PATH {
            self.def_guard = true;
            pc.push(fits);
            return exact, false;
        }
        if ovf == OVF_PROVE {
            let mut ex = self.excused();
            if ex && !self.tm.is_true(self.pan_cond) && self.holds_within(pc, self.tm.not(self.pan_cond), SPLIT_STEPS) {
                ex = false;
            }
            let ok = if !ex {
                false
            } else if self.tm.is_true(self.pan_cond) {
                self.holds_within(pc, fits, FACT_STEPS)
            } else {
                self.holds(pc, fits)
            };
            if ok {
                return exact, true;
            }
            self.oblige_str(pc, fits, key, sp, "cannot prove that this operation does not overflow", "");
            if !ex {
                return exact, self.ob_proved;
            }
            let x = self.tm.at(exact);
            let r = self.tm.var(x.w, x.sg);
            let nf = self.tm.not(fits);
            let eq = self.tm.cmp(T_EQ, r, exact);
            pc.push(self.tm.or(nf, eq));
            return r, false;
        }
        let ok = self.facts_on && !self.facts_only && self.fact_holds(pc, fits, FACT_STEPS_ONLY, false);
        let x = self.tm.at(exact);
        let r = self.tm.var(x.w, x.sg);
        let nf = self.tm.not(fits);
        let eq = self.tm.cmp(T_EQ, r, exact);
        pc.push(self.tm.or(nf, eq));
        return r, ok;
    }

    fn simd_check_lane(self: &mut Self, pc: &mut Vector<u32>, f: u32, key: u64, sp: tok::Span) bool {
        if self.tm.is_true(f) {
            return true;
        }
        let mut ok = false;
        if self.in_ghost {
            self.oblige(
                pc,
                f,
                OB_GHOST << 56 | 1 << 55 | key & 0x7FFFFFFFFFFFFFu64,
                sp,
                format("cannot prove that this check of ghost code holds"),
                String::from_str("ghost code never runs: each of its checks is an obligation"),
            );
        } else if self.no_panic && self.chain_depth == 0 {
            let mut ex = self.excused();
            if ex && !self.tm.is_true(self.pan_cond) && self.holds_within(pc, self.tm.not(self.pan_cond), SPLIT_STEPS) {
                ex = false;
            }
            self.oblige(
                pc,
                f,
                OB_PANIC << 56 | key & 0xFFFFFFFFFFFFFFu64,
                sp,
                format("cannot prove that this check holds"),
                String::from_str(NO_PANIC_NOTE),
            );
            ok = if !ex {
                self.ob_proved
            } else {
                self.fact_holds(pc, f, FACT_STEPS_ONLY, false)
            };
        } else if self.facts_on {
            ok = self.fact_holds(pc, f, FACT_STEPS_ONLY, false);
        }
        if self.def_walk && !self.tm.is_true(f) {
            self.def_guard = true;
        }
        pc.push(f);
        return ok;
    }

    pub(module) fn simd_minmax_lane(
        self: &mut Self,
        pc: &mut Vector<u32>,
        is_min: bool,
        a: u32,
        b: u32,
        lw: u16,
        lsg: bool,
    ) u32 {
        if a == b {
            return a;
        }
        let ax = self.tm.at(a);
        let bx = self.tm.at(b);
        if ax.op == T_INT && bx.op == T_INT {
            let av = self.tm.num(&ax);
            let bv = self.tm.num(&bx);
            return pick(is_min && av <= bv || !is_min && av >= bv, a, b);
        }
        let r = self.tm.var(lw, lsg);
        if is_min {
            let c1 = self.tm.cmp(T_LE, r, a);
            let c2 = self.tm.cmp(T_LE, r, b);
            self.derive(pc, c1, r);
            self.derive(pc, c2, r);
            let le = self.tm.cmp(T_LE, a, b);
            let ea = self.tm.cmp(T_EQ, r, a);
            let eb = self.tm.cmp(T_EQ, r, b);
            let nle = self.tm.not(le);
            let a1 = self.tm.and(le, ea);
            let a2 = self.tm.and(nle, eb);
            let f = self.tm.or(a1, a2);
            self.derive(pc, f, r);
        } else {
            let c1 = self.tm.cmp(T_LE, a, r);
            let c2 = self.tm.cmp(T_LE, b, r);
            self.derive(pc, c1, r);
            self.derive(pc, c2, r);
            let le = self.tm.cmp(T_LE, a, b);
            let ea = self.tm.cmp(T_EQ, r, a);
            let eb = self.tm.cmp(T_EQ, r, b);
            let nle = self.tm.not(le);
            let a1 = self.tm.and(le, eb);
            let a2 = self.tm.and(nle, ea);
            let f = self.tm.or(a1, a2);
            self.derive(pc, f, r);
        }
        return r;
    }

    fn simd_choose_lane(self: &mut Self, pc: &mut Vector<u32>, m: u32, a: u32, b: u32, lw: u16, lsg: bool) u32 {
        if a == b || self.tm.is_true(m) {
            return a;
        }
        if self.tm.is_false(m) {
            return b;
        }
        let r = self.tm.var(lw, lsg);
        let ea = self.tm.cmp(T_EQ, r, a);
        let eb = self.tm.cmp(T_EQ, r, b);
        let nm = self.tm.not(m);
        let a1 = self.tm.and(m, ea);
        let a2 = self.tm.and(nm, eb);
        let f = self.tm.or(a1, a2);
        self.derive(pc, f, r);
        let ax = self.tm.at(a);
        let bx = self.tm.at(b);
        if ax.op == T_INT && bx.op == T_INT {
            let av = self.tm.num(&ax);
            let bv = self.tm.num(&bx);
            let (lo, hi) = pick(av <= bv, (a, b), (b, a));
            let c1 = self.tm.cmp(T_LE, lo, r);
            let c2 = self.tm.cmp(T_LE, r, hi);
            self.derive(pc, c1, r);
            self.derive(pc, c2, r);
        }
        return r;
    }

    pub(module) fn simd_unary(
        self: &mut Self,
        cm: ModuleId,
        pc: &mut Vector<u32>,
        op: u8,
        x: u32,
        xty: TypeId,
        rid: u32,
        own: bool,
        ovf: u8,
        key: u64,
        sp: tok::Span,
    ) u32 {
        let (is_m, mn) = self.mask_info(cm, xty);
        if is_m {
            if op == tt::TokenType::Bang as u8 {
                if mn > 0 {
                    let mut lanes = Vector::<u32>::with_capacity(mn as usize);
                    for i in 0..mn {
                        lanes.push(self.tm.not(self.simd_lane(x, i, W_BOOL, false)));
                    }
                    return self.tm.pool(T_AGG, &lanes, Num::zero());
                }
                let mut xs = self.take_u32();
                xs.push(x);
                let r = self.tm.call(SIMD_SYM_BASE | SS_MNOT << 16, &xs, W_OTHER, false);
                self.put_u32(xs);
                return r;
            }
            return NONE;
        }
        let (is_s, sm, set, n, lw, lsg) = self.simd_info(cm, xty);
        if !is_s {
            return NONE;
        }
        let fw = self.float_w(sm, set);
        if fw != 0 {
            if op == tt::TokenType::Minus as u8 {
                if n > 0 {
                    let mut lanes = Vector::<u32>::with_capacity(n as usize);
                    for i in 0..n {
                        lanes.push(self.tm.fneg(self.simd_lane(x, i, fw, false), fw));
                    }
                    return self.tm.pool(T_AGG, &lanes, Num::zero());
                }
                let mut xs = self.take_u32();
                xs.push(x);
                let r = self.tm.call(SIMD_SYM_BASE | SS_FNEG << 16, &xs, W_OTHER, false);
                self.put_u32(xs);
                return r;
            }
            return NONE;
        }
        if op == tt::TokenType::Minus as u8 {
            if n == 0 || lw <= W_BOOL || exact_w(lw) || lw == W_OTHER {
                if lsg || n == 0 {
                    self.unmodeled_trap(pc, ovf, true, key, sp);
                }
                return NONE;
            }
            let mut lanes = Vector::<u32>::with_capacity(n as usize);
            let mut all_ok = true;
            for i in 0..n {
                let xi = self.simd_lane(x, i, lw, lsg);
                let e = self.tm.neg(xi, lw, lsg);
                let (r, ok) = self.simd_checked_lane(e, pc, ovf, key, sp);
                all_ok = all_ok && ok;
                lanes.push(r);
            }
            if own && lsg && self.facts_on && !self.facts_only && lw <= 64 && rid < ir::FACT_VAL_MASK {
                self.note_proved(true, ir::FACT_ARITH_NSW | rid, all_ok);
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        if (op == tt::TokenType::Tilde as u8 || op == tt::TokenType::Bang as u8) && lw > W_BOOL && !exact_w(lw) && lw != W_OTHER {
            if n > 0 {
                let mut lanes = Vector::<u32>::with_capacity(n as usize);
                for i in 0..n {
                    lanes.push(self.tm.unary(T_BNOT, self.simd_lane(x, i, lw, lsg), lw, lsg));
                }
                return self.tm.pool(T_AGG, &lanes, Num::zero());
            }
            let mut xs = self.take_u32();
            xs.push(x);
            let r = self.tm.call(SIMD_SYM_BASE | SS_IBNOT << 16, &xs, W_OTHER, false);
            self.put_u32(xs);
            return r;
        }
        return NONE;
    }

    // Evaluates lane-wise SIMD binary operations (`+`, `-`, `*`, `/`, `%`, shifts, bitwise, comparisons,
    // and boolean mask ops), discharging per-lane overflow/div-by-zero/shift-range checks when `ovf` requires it.
    pub(module) fn simd_binary(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        pc: &mut Vector<u32>,
        rv: &ir::Rvalue,
        op: u8,
        x: u32,
        y: u32,
        xty: TypeId,
        yty: TypeId,
        rid: u32,
        own: bool,
        ovf: u8,
        key: u64,
        sp: tok::Span,
    ) u32 {
        // Phase 1: SIMD mask boolean/equality operations (`&`, `|`, `^`, `==`, `!=`).
        let (is_m, mn) = self.mask_info(cm, xty);
        if is_m {
            if op == tt::TokenType::Ampersand as u8 || op == tt::TokenType::Pipe as u8 || op == tt::TokenType::Caret as u8 {
                if mn > 0 {
                    let mut lanes = Vector::<u32>::with_capacity(mn as usize);
                    for i in 0..mn {
                        let xi = self.simd_lane(x, i, W_BOOL, false);
                        let yi = self.simd_lane(y, i, W_BOOL, false);
                        let r = if op == tt::TokenType::Ampersand as u8 {
                            self.tm.and(xi, yi)
                        } else if op == tt::TokenType::Pipe as u8 {
                            self.tm.or(xi, yi)
                        } else {
                            self.tm.cmp(T_NE, xi, yi)
                        };
                        lanes.push(r);
                    }
                    return self.tm.pool(T_AGG, &lanes, Num::zero());
                }
                let mut xs = self.take_u32();
                xs.push(x);
                xs.push(y);
                let r = self.tm.call(SIMD_SYM_BASE | SS_MBIN << 16 | op as u64, &xs, W_OTHER, false);
                self.put_u32(xs);
                return r;
            }
            if mn > 0 && (op == tt::TokenType::EqualEqual as u8 || op == tt::TokenType::BangEqual as u8) {
                let mut eq = self.tm.boolean(true);
                for i in 0..mn {
                    let xi = self.simd_lane(x, i, W_BOOL, false);
                    let yi = self.simd_lane(y, i, W_BOOL, false);
                    eq = self.tm.and(eq, self.tm.cmp(T_EQ, xi, yi));
                }
                return pick(op == tt::TokenType::EqualEqual as u8, eq, self.tm.not(eq));
            }
            return NONE;
        }
        let (is_s, sm, set, n, lw, lsg) = self.simd_info(cm, xty);
        if !is_s {
            return NONE;
        }
        let fw = self.float_w(sm, set);
        if fw != 0 || self.is_simd_float_param(sm, set) {
            if fw != 0 && (op == tt::TokenType::Plus as u8 || op == tt::TokenType::Minus as u8 || op == tt::TokenType::Star as u8 || op == tt::TokenType::Slash as u8 || op == tt::TokenType::Percent as u8) {
                if n > 0 {
                    let mut lanes = Vector::<u32>::with_capacity(n as usize);
                    for i in 0..n {
                        let xi = self.simd_lane(x, i, fw, false);
                        let yi = self.simd_lane(y, i, fw, false);
                        lanes.push(self.float_binary(cb, op, xi, yi, fw, fw, false));
                    }
                    let r = self.tm.pool(T_AGG, &lanes, Num::zero());
                    if own && self.facts_on && !self.cost_on && !self.in_ghost && self.chain_depth == 0 && rid < 0x00FFFFFF {
                        self.note_simd_float_facts(cm, xty, ir::FACT_FLOAT_RV, rid, pc, r);
                    }
                    return r;
                }
                if self.fmath() == 0 {
                    let mut xs = self.take_u32();
                    xs.push(x);
                    xs.push(y);
                    let r = self.tm.call(
                        SIMD_SYM_BASE | SS_FBIN << 16 | fw as u64 << 8 | op as u64,
                        &xs,
                        W_OTHER,
                        false,
                    );
                    self.put_u32(xs);
                    return r;
                }
            }
            return NONE;
        }
        // Phase 2: checked integer arithmetic (`+`, `-`, `*`, `/`, `%`, `<<`, `>>`) with per-lane trap checks.
        let int_ok = n > 0 && lw > W_BOOL && !exact_w(lw) && lw != W_OTHER;
        if op == tt::TokenType::Plus as u8 || op == tt::TokenType::Minus as u8 || op == tt::TokenType::Star as u8 {
            if !int_ok {
                self.unmodeled_trap(pc, ovf, true, key, sp);
                return NONE;
            }
            let to = if op == tt::TokenType::Plus as u8 {
                T_ADD
            } else if op == tt::TokenType::Minus as u8 {
                T_SUB
            } else {
                T_MUL
            };
            let mut lanes = Vector::<u32>::with_capacity(n as usize);
            let mut all_ok = true;
            for i in 0..n {
                let xi = self.simd_lane(x, i, lw, lsg);
                let yi = self.simd_lane(y, i, lw, lsg);
                let e = self.tm.arith(to, xi, yi, lw, lsg);
                if to == T_MUL {
                    self.product_facts(pc, e);
                }
                let (r, ok) = self.simd_checked_lane(e, pc, ovf, key, sp);
                all_ok = all_ok && ok;
                lanes.push(r);
            }
            if own && self.facts_on && !self.facts_only && lw <= 64 && rid < ir::FACT_VAL_MASK {
                self.note_proved(true, pick(lsg, ir::FACT_ARITH_NSW, ir::FACT_ARITH_NUW) | rid, all_ok);
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        if op == tt::TokenType::Slash as u8 || op == tt::TokenType::Percent as u8 {
            if !int_ok {
                self.unmodeled_trap(pc, ovf, false, key, sp);
                return NONE;
            }
            let mut lanes = Vector::<u32>::with_capacity(n as usize);
            let mut all_ok = true;
            let z = self.tm.int(Num::zero(), lw, lsg);
            for i in 0..n {
                let xi = self.simd_lane(x, i, lw, lsg);
                let yi = self.simd_lane(y, i, lw, lsg);
                let nz = self.tm.cmp(T_NE, yi, z);
                let cond = if lsg {
                    let (lo, _hi) = Terms::range(lw, lsg);
                    let mn = self.tm.int(lo, lw, lsg);
                    let m1 = self.tm.int(wide(-1), lw, lsg);
                    let a = self.tm.cmp(T_NE, xi, mn);
                    let b = self.tm.cmp(T_NE, yi, m1);
                    let no_ovf = self.tm.or(a, b);
                    self.tm.and(nz, no_ovf)
                } else {
                    nz
                };
                let ok = self.simd_check_lane(pc, cond, key, sp);
                all_ok = all_ok && ok;
                lanes.push(self.divided(pc, op == tt::TokenType::Slash as u8, xi, yi, lw, lsg));
            }
            if own && self.bin_facts && lw <= 64 && rid < ir::FACT_VAL_MASK {
                self.note_proved(true, rid, all_ok);
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        if op == tt::TokenType::LeftShift as u8 || op == tt::TokenType::RightShift as u8 {
            if !int_ok {
                self.unmodeled_trap(pc, ovf, false, key, sp);
                return NONE;
            }
            let (y_is_s, _ym, _yet, yn, yw, ysg) = self.simd_info(cm, yty);
            if y_is_s && (yn != n || yw <= W_BOOL || exact_w(yw) || yw == W_OTHER) {
                self.unmodeled_trap(pc, ovf, false, key, sp);
                return NONE;
            }
            if !y_is_s && !self.tm.is_int(y) {
                self.unmodeled_trap(pc, ovf, false, key, sp);
                return NONE;
            }
            let bo = pick(op == tt::TokenType::LeftShift as u8, T_SHL, T_SHR);
            let mut lanes = Vector::<u32>::with_capacity(n as usize);
            let mut all_ok = true;
            for i in 0..n {
                let xi = self.simd_lane(x, i, lw, lsg);
                let yi = if y_is_s {
                    self.simd_lane(y, i, yw, ysg)
                } else {
                    y
                };
                let yx = self.tm.at(yi);
                let z = self.tm.int(Num::zero(), yx.w, yx.sg);
                let wv = self.tm.int(wide(lw), yx.w, yx.sg);
                let c1 = self.tm.cmp(T_LE, z, yi);
                let c2 = self.tm.cmp(T_LT, yi, wv);
                let sc = self.tm.and(c1, c2);
                let ok = self.simd_check_lane(pc, sc, key, sp);
                all_ok = all_ok && ok;
                let r = self.tm.arith(bo, xi, yi, lw, lsg);
                self.shifted(pc, r);
                lanes.push(r);
            }
            if own && self.bin_facts && lw <= 64 && cb.operand(rv.b).kind != ir::OP_CONST && rid < ir::FACT_VAL_MASK {
                self.note_proved(true, rid, all_ok);
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        if !int_ok {
            if n == 0 && lw > W_BOOL && !exact_w(lw) && lw != W_OTHER && (op == tt::TokenType::Ampersand as u8 || op == tt::TokenType::Pipe as u8 || op == tt::TokenType::Caret as u8) {
                let mut xs = self.take_u32();
                xs.push(x);
                xs.push(y);
                let r = self.tm.call(SIMD_SYM_BASE | SS_IBIT << 16 | op as u64, &xs, W_OTHER, false);
                self.put_u32(xs);
                return r;
            }
            return NONE;
        }
        // Phase 3: lane-wise bitwise (`&`, `|`, `^`) and vector equality (`==`, `!=`) operations.
        if op == tt::TokenType::Ampersand as u8 || op == tt::TokenType::Pipe as u8 || op == tt::TokenType::Caret as u8 {
            let bo = if op == tt::TokenType::Ampersand as u8 {
                T_BAND
            } else if op == tt::TokenType::Pipe as u8 {
                T_BOR
            } else {
                T_BXOR
            };
            let mut lanes = Vector::<u32>::with_capacity(n as usize);
            for i in 0..n {
                let xi = self.simd_lane(x, i, lw, lsg);
                let yi = self.simd_lane(y, i, lw, lsg);
                let r = self.tm.arith(bo, xi, yi, lw, lsg);
                self.bit_facts(pc, r);
                lanes.push(r);
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        if op == tt::TokenType::EqualEqual as u8 || op == tt::TokenType::BangEqual as u8 {
            let mut eq = self.tm.boolean(true);
            for i in 0..n {
                let xi = self.simd_lane(x, i, lw, lsg);
                let yi = self.simd_lane(y, i, lw, lsg);
                eq = self.tm.and(eq, self.tm.cmp(T_EQ, xi, yi));
            }
            return pick(op == tt::TokenType::EqualEqual as u8, eq, self.tm.not(eq));
        }
        return NONE;
    }

    pub(module) fn simd_mask_to_bits(self: &mut Self, mn: u32, x: u32, w: u16, sg: bool) u32 {
        let zero = self.tm.int(Num::zero(), w, sg);
        let mut acc = zero;
        let mut parts = Vector::<u32>::with_capacity(mn as usize);
        let mut conds = Vector::<u32>::with_capacity(mn as usize);
        for i in 0..mn {
            let mi = self.simd_lane(x, i, W_BOOL, false);
            let bit = self.tm.int(Num::one().shl(i as usize), w, sg);
            let part = if self.tm.is_true(mi) {
                bit
            } else if self.tm.is_false(mi) {
                zero
            } else {
                let p = self.tm.var(w, sg);
                let f = self.tm.or(
                    self.tm.and(mi, self.tm.cmp(T_EQ, p, bit)),
                    self.tm.and(self.tm.not(mi), self.tm.cmp(T_EQ, p, zero)),
                );
                self.anchor(p, f);
                parts.push(p);
                conds.push(f);
                p
            };
            acc = pick(i == 0, part, self.tm.arith(T_ADD, acc, part, w, sg));
        }
        for j in 0..conds.len() {
            self.anchor(acc, conds[j]);
        }
        let one = self.tm.int(Num::one(), w, sg);
        for i in 0..mn {
            let mi = self.simd_lane(x, i, W_BOOL, false);
            let sh = self.tm.arith(T_SHR, acc, self.tm.int(wide(i), w, sg), w, sg);
            let bit = self.tm.cmp(T_NE, self.tm.arith(T_BAND, sh, one, w, sg), zero);
            self.anchor(acc, self.tm.cmp(T_EQ, bit, mi));
        }
        if mn < w as u32 {
            let max_v = Num::one().shl(mn as usize) - Num::one();
            self.anchor(acc, self.tm.cmp(T_LE, acc, self.tm.int(max_v, w, sg)));
        }
        return acc;
    }

    pub(module) fn mask_bits_init(self: &mut Self, pc: &mut Vector<u32>, m: u32, bits: u32, nt: u32) {
        let n64 = self.widened(nt, 64, false);
        if n64 == NONE {
            return;
        }
        let z = self.tm.int(Num::zero(), 64, false);
        let one = self.tm.int(Num::one(), 64, false);
        let c64 = self.tm.int(wide(64), 64, false);
        let tz = self.zeros(pc, false, bits, self.pw, false);
        let tz64 = self.widened(tz, 64, false);
        if tz64 != NONE {
            let m_tz = self.sel(m, tz, W_BOOL, false);
            let nz = self.tm.cmp(T_NE, bits, z);
            let f1 = self.tm.or(self.tm.not(nz), self.tm.and(self.tm.cmp(T_LT, tz64, n64), m_tz));
            push_uniq(pc, f1);
            self.anchor(bits, f1);
        }
        let n_ok = self.tm.and(self.tm.cmp(T_LE, one, n64), self.tm.cmp(T_LE, n64, c64));
        let sh = self.tm.arith(T_SUB, c64, n64, 64, false);
        let all_m = self.tm.arith(T_SHR, self.tm.int(u64_val(~0u64), 64, false), sh, 64, false);
        let f_hi = self.tm.or(self.tm.not(n_ok), self.tm.cmp(T_EQ, self.tm.arith(T_BAND, bits, all_m, 64, false), bits));
        push_uniq(pc, f_hi);
        self.anchor(bits, f_hi);
        let inv = self.tm.arith(T_BXOR, all_m, bits, 64, false);
        let tz_inv = self.zeros(pc, false, inv, self.pw, false);
        let tz_inv64 = self.widened(tz_inv, 64, false);
        if tz_inv64 != NONE {
            let m_inv = self.sel(m, tz_inv, W_BOOL, false);
            let not_all = self.tm.and(n_ok, self.tm.cmp(T_NE, bits, all_m));
            let f2 = self.tm.or(self.tm.not(not_all), self.tm.and(self.tm.cmp(T_LT, tz_inv64, n64), self.tm.not(m_inv)));
            push_uniq(pc, f2);
            self.anchor(bits, f2);
        }
        self.mask_bits.insert(m, bits as u64 << 32 | nt as u64);
    }

    pub(module) fn mask_bits_anchor(self: &mut Self, m: u32, key: u32, res: u32) {
        let mut entry: u64 = 0;
        if let Some(ep) = self.mask_bits.get(&m) {
            entry = *ep;
        } else {
            return;
        }
        let bits = (entry >> 32) as u32;
        let nt = (entry & 0xFFFFFFFFu64) as u32;
        let k64 = self.widened(key, 64, false);
        let n64 = self.widened(nt, 64, false);
        if k64 == NONE || n64 == NONE {
            return;
        }
        let in_r = self.tm.cmp(T_LT, k64, n64);
        let z = self.tm.int(Num::zero(), 64, false);
        let one = self.tm.int(Num::one(), 64, false);
        let c64 = self.tm.int(wide(64), 64, false);
        let f1 = self.tm.or(self.tm.not(self.tm.and(in_r, res)), self.tm.cmp(T_NE, bits, z));
        let n_ok = self.tm.and(self.tm.cmp(T_LE, one, n64), self.tm.cmp(T_LE, n64, c64));
        let sh = self.tm.arith(T_SUB, c64, n64, 64, false);
        let all_m = self.tm.arith(T_SHR, self.tm.int(u64_val(~0u64), 64, false), sh, 64, false);
        let f2 = self.tm.or(
            self.tm.not(self.tm.and(self.tm.and(in_r, self.tm.not(res)), n_ok)),
            self.tm.cmp(T_NE, bits, all_m),
        );
        let bit = self.tm.cmp(
            T_NE,
            self.tm.arith(T_BAND, self.tm.arith(T_SHR, bits, k64, 64, false), one, 64, false),
            z,
        );
        let f = self.tm.and(self.tm.and(f1, f2), self.tm.or(self.tm.not(in_r), self.tm.cmp(T_EQ, res, bit)));
        self.anchor(res, f);
        self.anchor(bits, f);
    }

    pub(module) fn simd_bits_to_mask(self: &mut Self, mn: u32, x: u32) u32 {
        let xw = self.tm.at(x).w;
        let xsg = self.tm.at(x).sg;
        if mn > 0 && mn <= 64 {
            let mut lanes = Vector::<u32>::with_capacity(mn as usize);
            let one = self.tm.int(Num::one(), xw, xsg);
            let zero = self.tm.int(Num::zero(), xw, xsg);
            let xt = self.tm.at(x);
            let x_const = xt.op == T_INT;
            let xv = if x_const {
                self.tm.k0(&xt)
            } else {
                0u64
            };
            for i in 0..mn {
                if x_const {
                    lanes.push(self.tm.boolean((xv >> i as u64 & 1) != 0));
                } else {
                    let sh = pick(i == 0, x, self.tm.arith(T_SHR, x, self.tm.int(wide(i), xw, xsg), xw, xsg));
                    let b = self.tm.arith(T_BAND, sh, one, xw, xsg);
                    lanes.push(self.tm.cmp(T_NE, b, zero));
                }
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        let mut xs = self.take_u32();
        xs.push(x);
        let r = self.tm.call(SIMD_SYM_BASE | SS_MFROM_BITS << 16, &xs, W_OTHER, false);
        self.put_u32(xs);
        return r;
    }

    fn simd_fclass_val(self: &mut Self, cm: ModuleId, fc: u8, src: u32, sty: TypeId) u32 {
        let (is_s, sm, set, n, _lw, _lsg) = self.simd_info(cm, sty);
        let afw = pick(is_s, self.float_w(sm, set), 0u16);
        if !is_s || afw == 0 {
            return NONE;
        }
        if n > 0 {
            let fd = host_fd(afw);
            let mut lanes = Vector::<u32>::with_capacity(n as usize);
            for i in 0..n {
                lanes.push(self.float_class(fc, self.simd_lane(src, i, afw, false), afw, fd));
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        let mut xs = self.take_u32();
        xs.push(src);
        let extra = fc as u64 | afw as u64 << 8;
        let r = self.tm.call(SIMD_SYM_BASE | SS_FCLASS << 16 | extra, &xs, W_OTHER, false);
        self.put_u32(xs);
        return r;
    }

    fn simd_match_bytes_leaf(self: &mut Self, bytes: &Vector<u32>, k: u32, rlw: u16, rlsg: bool) u32 {
        let mut src = NONE;
        for j in 0..k {
            let bj = bytes[j as usize];
            let bt = self.tm.at(bj);
            if bt.op != T_CALL || bt.b != 3 || self.tm.k0(&bt) != SIMD_BYTE_KEY {
                return NONE;
            }
            let s0 = self.tm.args[bt.a as usize];
            let j0 = self.tm.args[(bt.a + 1) as usize];
            let k0 = self.tm.args[(bt.a + 2) as usize];
            let j0t = self.tm.at(j0);
            let k0t = self.tm.at(k0);
            if j0t.op != T_INT || self.tm.k0(&j0t) != j as u64 || k0t.op != T_INT || self.tm.k0(&k0t) != k as u64 {
                return NONE;
            }
            if j == 0 {
                src = s0;
            } else if s0 != src {
                return NONE;
            }
        }
        if src == NONE {
            return NONE;
        }
        let st = self.tm.at(src);
        if st.w == rlw && st.sg == rlsg {
            return src;
        }
        if rlw > W_BOOL && !exact_w(rlw) && rlw != W_OTHER && st.w == rlw {
            return self.tm.unary(T_CAST, src, rlw, rlsg);
        }
        return NONE;
    }

    // Reconstructs a `k`-byte little-endian integer SIMD lane (`rlw`, `rlsg`) from `k` symbolic byte
    // terms (`bytes[0..k]`), peeling shared `T_ITE` choice trees up to `depth <= 20` within `budget`
    // so unaligned/raw SIMD loads recover exact scalar values across conditional byte stores.
    fn simd_reconstruct_lane(
        self: &mut Self,
        pc: &mut Vector<u32>,
        bytes: &Vector<u32>,
        k: u32,
        rlw: u16,
        rlsg: bool,
        depth: u32,
        budget: &mut u32,
    ) u32 {
        if *budget == 0 || depth > 20 {
            return NONE;
        }
        // Phase 1: root fast path peeling shared linear `T_ITE` guard chains when all `k` bytes share conditions.
        *budget -= 1;
        if depth == 0 {
            let mut cur = Vector::<u32>::with_capacity(k as usize);
            for j in 0..k {
                cur.push(bytes[j as usize]);
            }
            let mut conds = Vector::<u32>::new();
            let mut vals = Vector::<u32>::new();
            let mut key_lhs = NONE;
            let mut def_val = NONE;
            let mut flat_ok = true;
            for _step in 0..17 {
                let mut c = NONE;
                for j in 0..k {
                    if let Some(ch) = self.tm.choice_of(cur[j as usize]) {
                        c = ch.0;
                        break;
                    }
                }
                if c == NONE {
                    def_val = self.simd_match_bytes_leaf(&cur, k, rlw, rlsg);
                    if def_val == NONE {
                        flat_ok = false;
                    }
                    break;
                }
                let ct = self.tm.at(c);
                if ct.op != T_EQ {
                    flat_ok = false;
                    break;
                }
                let lhs = if self.tm.at(ct.b).op == T_INT {
                    ct.a
                } else if self.tm.at(ct.a).op == T_INT {
                    ct.b
                } else {
                    NONE
                };
                if lhs == NONE || key_lhs != NONE && key_lhs != lhs {
                    flat_ok = false;
                    break;
                }
                key_lhs = lhs;
                let mut dup = false;
                for p in 0..conds.len() {
                    if conds[p] == c {
                        dup = true;
                        break;
                    }
                }
                if dup {
                    flat_ok = false;
                    break;
                }
                let mut tb = Vector::<u32>::with_capacity(k as usize);
                let mut eb = Vector::<u32>::with_capacity(k as usize);
                for j in 0..k {
                    let bj = cur[j as usize];
                    if let Some(ch) = self.tm.choice_of(bj) {
                        if ch.0 == c {
                            tb.push(ch.1);
                            eb.push(ch.2);
                            continue;
                        }
                    }
                    tb.push(bj);
                    eb.push(bj);
                }
                let lv = self.simd_match_bytes_leaf(&tb, k, rlw, rlsg);
                if lv == NONE {
                    flat_ok = false;
                    break;
                }
                conds.push(c);
                vals.push(lv);
                cur = eb;
            }
            if flat_ok && def_val != NONE {
                if conds.len() == 0 {
                    return def_val;
                }
                let mut same = true;
                for p in 0..vals.len() {
                    if vals[p] != def_val {
                        same = false;
                        break;
                    }
                }
                if same {
                    return def_val;
                }
                let r = self.tm.var(rlw, rlsg);
                let mut any_c = self.tm.boolean(false);
                for p in 0..conds.len() {
                    let cp = conds[p];
                    let imp = self.tm.or(self.tm.not(cp), self.tm.cmp(T_EQ, r, vals[p]));
                    self.derive(pc, imp, r);
                    any_c = self.tm.or(any_c, cp);
                }
                let def_imp = self.tm.or(any_c, self.tm.cmp(T_EQ, r, def_val));
                self.derive(pc, def_imp, r);
                return r;
            }
        }
        // Phase 2: split on the first remaining `T_ITE` condition `c` and reassemble the leaf byte tuple.
        let mut c = NONE;
        for j in 0..k {
            if let Some(ch) = self.tm.choice_of(bytes[j as usize]) {
                c = ch.0;
                break;
            }
        }
        if c == NONE {
            return self.simd_match_bytes_leaf(bytes, k, rlw, rlsg);
        }
        let mut tb = Vector::<u32>::with_capacity(k as usize);
        let mut eb = Vector::<u32>::with_capacity(k as usize);
        for j in 0..k {
            let bj = bytes[j as usize];
            if let Some(ch) = self.tm.choice_of(bj) {
                if ch.0 == c {
                    tb.push(ch.1);
                    eb.push(ch.2);
                    continue;
                }
            }
            tb.push(bj);
            eb.push(bj);
        }
        let rt = self.simd_reconstruct_lane(pc, &tb, k, rlw, rlsg, depth + 1, budget);
        if rt == NONE {
            return NONE;
        }
        let re = self.simd_reconstruct_lane(pc, &eb, k, rlw, rlsg, depth + 1, budget);
        if re == NONE {
            return NONE;
        }
        return self.simd_choose_lane(pc, c, rt, re, rlw, rlsg);
    }

    fn simd_bitcast_val(self: &mut Self, cm: ModuleId, pc: &mut Vector<u32>, src_v: u32, sty: TypeId, dty: TypeId) u32 {
        let (is_rs, _rsm, _rset, rn, rlw, rlsg) = self.simd_info(cm, dty);
        let (is_a, _am, _aset, an, alw, alsg) = self.simd_info(cm, sty);
        if !is_rs || !is_a {
            return NONE;
        }
        if an == rn && alw == rlw && alw > W_BOOL && !exact_w(alw) && alw != W_OTHER {
            if rn > 0 {
                let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                for i in 0..rn {
                    let ai = self.simd_lane(src_v, i, alw, alsg);
                    lanes.push(pick(alsg == rlsg, ai, self.tm.unary(T_CAST, ai, rlw, rlsg)));
                }
                return self.tm.pool(T_AGG, &lanes, Num::zero());
            }
            let mut xs = self.take_u32();
            xs.push(src_v);
            let extra = alw as u64 | pick(alsg, 1u64 << 15, 0u64);
            let r = self.tm.call(SIMD_SYM_BASE | SS_BITCAST_EQ << 16 | extra, &xs, W_OTHER, false);
            self.put_u32(xs);
            return r;
        }
        if an > 0 && rn > an && rn % an == 0 && rlw == 8 && !rlsg {
            let k = rn / an;
            let mut lanes = Vector::<u32>::with_capacity(rn as usize);
            for i in 0..an {
                let ai = self.simd_lane(src_v, i, alw, alsg);
                for j in 0..k {
                    lanes.push(self.simd_byte_of(ai, j, k, alw, alsg));
                }
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        if rn > 0 && an > rn && an % rn == 0 && alw == 8 && !alsg {
            let k = an / rn;
            let mut lanes = Vector::<u32>::with_capacity(rn as usize);
            for i in 0..rn {
                let mut bs = Vector::<u32>::with_capacity(k as usize);
                for j in 0..k {
                    bs.push(self.simd_lane(src_v, i * k + j, 8, false));
                }
                let mut budget: u32 = 64;
                let rec = self.simd_reconstruct_lane(pc, &bs, k, rlw, rlsg, 0, &mut budget);
                if rec != NONE {
                    lanes.push(rec);
                } else if rlw == (k * 8) as u16 && !exact_w(rlw) && rlw <= 64 {
                    let mut acc = NONE;
                    for j in 0..k {
                        let bj = bs[j as usize];
                        let c8 = self.tm.unary(T_CAST, bj, rlw, false);
                        let shift_i = pick(self.big, k - 1 - j, j);
                        let part = if shift_i == 0 {
                            c8
                        } else {
                            self.tm.arith(T_SHL, c8, self.tm.int(wide(shift_i * 8), rlw, false), rlw, false)
                        };
                        acc = if acc == NONE {
                            part
                        } else {
                            self.tm.arith(T_BOR, acc, part, rlw, false)
                        };
                    }
                    lanes.push(
                        if rlsg {
                            self.tm.unary(T_CAST, acc, rlw, true)
                        } else {
                            acc
                        },
                    );
                } else {
                    lanes.push(self.tm.var(rlw, rlsg));
                }
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        return NONE;
    }

    fn simd_float_rv(
        self: &mut Self,
        cm: ModuleId,
        c: u8,
        args: &Vector<u32>,
        atys: &Vector<TypeId>,
        is_rs: bool,
        rn: u32,
        rfw: u16,
    ) u32 {
        if c == ir::SIMD_COPYSIGN && args.len() == 2 && is_rs && rfw != 0 {
            if rn > 0 {
                let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                for i in 0..rn {
                    let ai = self.simd_lane(args[0], i, rfw, false);
                    let bi = self.simd_lane(args[1], i, rfw, false);
                    lanes.push(self.tm.fcopysign(ai, bi, rfw));
                }
                return self.tm.pool(T_AGG, &lanes, Num::zero());
            }
            let mut xs = self.take_u32();
            xs.push(args[0]);
            xs.push(args[1]);
            let r = self.tm.call(SIMD_SYM_BASE | SS_FCOPYSIGN << 16, &xs, W_OTHER, false);
            self.put_u32(xs);
            return r;
        }
        if c == ir::SIMD_SQRT && args.len() == 1 && is_rs && rfw != 0 {
            if rn > 0 {
                let fd = host_fd(rfw);
                let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                for i in 0..rn {
                    lanes.push(self.tm.fconv(T_FSQRT, self.simd_lane(args[0], i, rfw, false), rfw, false, fd));
                }
                return self.tm.pool(T_AGG, &lanes, Num::zero());
            }
            let mut xs = self.take_u32();
            xs.push(args[0]);
            let r = self.tm.call(SIMD_SYM_BASE | SS_FSQRT << 16, &xs, W_OTHER, false);
            self.put_u32(xs);
            return r;
        }
        if (c == ir::SIMD_CEIL || c == ir::SIMD_FLOOR || c == ir::SIMD_TRUNC || c == ir::SIMD_ROUND_EVEN) && args.len() == 1 && is_rs && rfw != 0 {
            let md = if c == ir::SIMD_CEIL {
                FR_CEIL
            } else if c == ir::SIMD_FLOOR {
                FR_FLOOR
            } else if c == ir::SIMD_TRUNC {
                FR_TRUNC
            } else {
                FR_EVEN
            };
            if rn > 0 {
                let fd = host_fd(rfw);
                let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                for i in 0..rn {
                    lanes.push(self.tm.frint(self.simd_lane(args[0], i, rfw, false), md, rfw, fd));
                }
                return self.tm.pool(T_AGG, &lanes, Num::zero());
            }
            let mut xs = self.take_u32();
            xs.push(args[0]);
            let r = self.tm.call(SIMD_SYM_BASE | SS_FRINT << 16 | md as u64, &xs, W_OTHER, false);
            self.put_u32(xs);
            return r;
        }
        if c == ir::SIMD_FMA && args.len() == 3 && is_rs && rfw != 0 {
            if rn > 0 {
                let fd = host_fd(rfw);
                let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                for i in 0..rn {
                    let mut fv = self.take_u32();
                    fv.push(self.simd_lane(args[0], i, rfw, false));
                    fv.push(self.simd_lane(args[1], i, rfw, false));
                    fv.push(self.simd_lane(args[2], i, rfw, false));
                    lanes.push(self.tm.ffma(&fv, rfw, fd));
                    self.put_u32(fv);
                }
                return self.tm.pool(T_AGG, &lanes, Num::zero());
            }
            let mut xs = self.take_u32();
            xs.push(args[0]);
            xs.push(args[1]);
            xs.push(args[2]);
            let r = self.tm.call(SIMD_SYM_BASE | SS_FFMA << 16, &xs, W_OTHER, false);
            self.put_u32(xs);
            return r;
        }
        if c >= ir::SIMD_IS_NAN && c <= ir::SIMD_IS_SIGN_NEG && args.len() == 1 {
            let fc = if c == ir::SIMD_IS_NAN {
                FC_NAN
            } else if c == ir::SIMD_IS_INF {
                FC_INF
            } else if c == ir::SIMD_IS_FINITE {
                FC_FINITE
            } else if c == ir::SIMD_IS_NORMAL {
                FC_NORMAL
            } else if c == ir::SIMD_IS_SUBNORMAL {
                FC_SUB
            } else {
                FC_NEG
            };
            return self.simd_fclass_val(cm, fc, args[0], atys[0]);
        }
        return NONE;
    }

    fn simd_swizzle_zero_lane(
        self: &mut Self,
        v_arg: u32,
        ix: u32,
        sn: u32,
        rlw: u16,
        rlsg: bool,
        z: u32,
        depth: u32,
        budget: &mut u32,
    ) u32 {
        if *budget == 0 || depth > 20 {
            return NONE;
        }
        *budget -= 1;
        let ixt = self.tm.at(ix);
        if ixt.op == T_INT {
            let iv = self.tm.num(&ixt);
            if !iv.is_negative() && iv < wide(sn) {
                return self.simd_lane(v_arg, iv.to_i64() as u32, rlw, rlsg);
            }
            return z;
        }
        if let Some(ch) = self.tm.choice_of(ix) {
            let rt = self.simd_swizzle_zero_lane(v_arg, ch.1, sn, rlw, rlsg, z, depth + 1, budget);
            if rt == NONE {
                return NONE;
            }
            let re = self.simd_swizzle_zero_lane(v_arg, ch.2, sn, rlw, rlsg, z, depth + 1, budget);
            if re == NONE {
                return NONE;
            }
            return self.tm.choose(ch.0, rt, re, rlw);
        }
        return NONE;
    }

    fn simd_swizzle_zero_val(
        self: &mut Self,
        cm: ModuleId,
        pc: &mut Vector<u32>,
        v_arg: u32,
        v_ty: TypeId,
        i_arg: u32,
        i_ty: TypeId,
        r_ty: TypeId,
    ) u32 {
        let (is_rs, _rsm, _rset, rn, rlw, rlsg) = self.simd_info(cm, r_ty);
        if !is_rs || rn == 0 {
            return NONE;
        }
        let (is_s, _sm, _set, sn, slw, slsg) = self.simd_info(cm, v_ty);
        let (is_i, _im, _iet, in_n, ilw, ilsg) = self.simd_info(cm, i_ty);
        if !is_s || !is_i || sn == 0 || in_n != rn || ilw <= W_BOOL || exact_w(ilw) || ilw == W_OTHER || slw != rlw || slsg != rlsg {
            return NONE;
        }
        let mut lanes = Vector::<u32>::with_capacity(rn as usize);
        let z = if rlw > W_BOOL && !exact_w(rlw) && rlw != W_OTHER {
            self.tm.int(Num::zero(), rlw, rlsg)
        } else {
            NONE
        };
        for k in 0..rn {
            let ix = self.simd_lane(i_arg, k, ilw, ilsg);
            let ixt = self.tm.at(ix);
            if ixt.op == T_INT {
                let iv = self.tm.num(&ixt);
                if !iv.is_negative() && iv < wide(sn) {
                    lanes.push(self.simd_lane(v_arg, iv.to_i64() as u32, rlw, rlsg));
                } else if z != NONE {
                    lanes.push(z);
                } else {
                    lanes.push(self.tm.var(rlw, rlsg));
                }
            } else if rlw > W_BOOL && !exact_w(rlw) && rlw != W_OTHER && !rlsg {
                let mut budget: u32 = 64;
                let pushed = self.simd_swizzle_zero_lane(v_arg, ix, sn, rlw, rlsg, z, 0, &mut budget);
                if pushed != NONE {
                    lanes.push(pushed);
                    continue;
                }
                let mut res = z;
                let mut j = sn;
                while j > 0 {
                    j -= 1;
                    let eq = self.tm.cmp(T_EQ, ix, self.tm.int(wide(j), ilw, ilsg));
                    let vj = self.simd_lane(v_arg, j, rlw, rlsg);
                    res = self.tm.choose(eq, vj, res, rlw);
                }
                lanes.push(res);
            } else {
                let r = self.tm.var(rlw, rlsg);
                let mut dis = if z != NONE {
                    let oob = self.tm.or(
                        self.tm.cmp(T_LT, ix, self.tm.int(Num::zero(), ilw, ilsg)),
                        self.tm.cmp(T_LE, self.tm.int(wide(sn), ilw, ilsg), ix),
                    );
                    self.tm.and(oob, self.tm.cmp(T_EQ, r, z))
                } else {
                    self.tm.boolean(false)
                };
                for j in 0..sn {
                    let eq = self.tm.cmp(T_EQ, ix, self.tm.int(wide(j), ilw, ilsg));
                    let vj = self.simd_lane(v_arg, j, rlw, rlsg);
                    dis = self.tm.or(dis, self.tm.and(eq, self.tm.cmp(T_EQ, r, vj)));
                }
                self.derive(pc, dis, r);
                lanes.push(r);
            }
        }
        return self.tm.pool(T_AGG, &lanes, Num::zero());
    }

    fn simd_swizzle2_zero_val(
        self: &mut Self,
        cm: ModuleId,
        pc: &mut Vector<u32>,
        a_arg: u32,
        b_arg: u32,
        v_ty: TypeId,
        i_arg: u32,
        i_ty: TypeId,
        r_ty: TypeId,
    ) u32 {
        let (is_rs, _rsm, _rset, rn, rlw, rlsg) = self.simd_info(cm, r_ty);
        if !is_rs || rn == 0 {
            return NONE;
        }
        let (is_s, _sm, _set, sn, slw, slsg) = self.simd_info(cm, v_ty);
        let (is_i, _im, _iet, in_n, ilw, ilsg) = self.simd_info(cm, i_ty);
        if !is_s || !is_i || sn == 0 || in_n != rn || ilw <= W_BOOL || exact_w(ilw) || ilw == W_OTHER || slw != rlw || slsg != rlsg {
            return NONE;
        }
        let mut lanes = Vector::<u32>::with_capacity(rn as usize);
        let z = if rlw > W_BOOL && !exact_w(rlw) && rlw != W_OTHER {
            self.tm.int(Num::zero(), rlw, rlsg)
        } else {
            NONE
        };
        let lim = 2 * sn;
        for k in 0..rn {
            let ix = self.simd_lane(i_arg, k, ilw, ilsg);
            let ixt = self.tm.at(ix);
            if ixt.op == T_INT {
                let iv = self.tm.num(&ixt);
                if !iv.is_negative() && iv < wide(sn) {
                    lanes.push(self.simd_lane(a_arg, iv.to_i64() as u32, rlw, rlsg));
                } else if !iv.is_negative() && iv < wide(lim) {
                    lanes.push(self.simd_lane(b_arg, iv.to_i64() as u32 - sn, rlw, rlsg));
                } else if z != NONE {
                    lanes.push(z);
                } else {
                    lanes.push(self.tm.var(rlw, rlsg));
                }
            } else {
                let r = self.tm.var(rlw, rlsg);
                let mut dis = if z != NONE {
                    let oob = self.tm.or(
                        self.tm.cmp(T_LT, ix, self.tm.int(Num::zero(), ilw, ilsg)),
                        self.tm.cmp(T_LE, self.tm.int(wide(lim), ilw, ilsg), ix),
                    );
                    self.tm.and(oob, self.tm.cmp(T_EQ, r, z))
                } else {
                    self.tm.boolean(false)
                };
                for j in 0..lim {
                    let eq = self.tm.cmp(T_EQ, ix, self.tm.int(wide(j), ilw, ilsg));
                    let vj = if j < sn {
                        self.simd_lane(a_arg, j, rlw, rlsg)
                    } else {
                        self.simd_lane(b_arg, j - sn, rlw, rlsg)
                    };
                    dis = self.tm.or(dis, self.tm.and(eq, self.tm.cmp(T_EQ, r, vj)));
                }
                self.derive(pc, dis, r);
                lanes.push(r);
            }
        }
        return self.tm.pool(T_AGG, &lanes, Num::zero());
    }

    fn simd_swizzle_rv(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        pc: &mut Vector<u32>,
        rv: &ir::Rvalue,
        args: &Vector<u32>,
        atys: &Vector<TypeId>,
        is_rs: bool,
        rn: u32,
        rlw: u16,
        rlsg: bool,
    ) u32 {
        let c = rv.c;
        if c == ir::SIMD_SWIZZLE_ZERO && args.len() == 2 {
            return self.simd_swizzle_zero_val(cm, pc, args[0], atys[0], args[1], atys[1], rv.target);
        }
        if c == ir::SIMD_SWIZZLE2_ZERO && args.len() == 3 {
            return self.simd_swizzle2_zero_val(cm, pc, args[0], args[1], atys[0], args[2], atys[2], rv.target);
        }
        if (c == ir::SIMD_SWIZZLE || c == ir::SIMD_SHUFFLE) && rv.item.node != ir::IR_NONE {
            let (is_s, _sm, _set, sn, slw, slsg) = self.simd_info(cm, atys[0]);
            let (is_m, smn) = self.mask_info(cm, atys[0]);
            let (src_n, lw, lsg) = if is_s && sn > 0 {
                (sn, slw, slsg)
            } else if is_m && smn > 0 {
                (smn, W_BOOL, false)
            } else {
                (0u32, W_OTHER, false)
            };
            if src_n > 0 {
                let out_n = cb.simd_aux[rv.item.node as usize];
                if out_n >= 1 && out_n <= 64 {
                    let mut lanes = Vector::<u32>::with_capacity(out_n as usize);
                    for k in 0..out_n {
                        let idx = ir::aux_lane(cb, rv.item.node, k);
                        if c == ir::SIMD_SWIZZLE && idx < src_n {
                            lanes.push(self.simd_lane(args[0], idx, lw, lsg));
                        } else if c == ir::SIMD_SHUFFLE && args.len() >= 2 && idx < 2 * src_n {
                            if idx < src_n {
                                lanes.push(self.simd_lane(args[0], idx, lw, lsg));
                            } else {
                                lanes.push(self.simd_lane(args[1], idx - src_n, lw, lsg));
                            }
                        } else {
                            lanes.push(self.tm.var(lw, lsg));
                        }
                    }
                    return self.tm.pool(T_AGG, &lanes, Num::zero());
                }
            }
            return NONE;
        }
        if (c == ir::SIMD_LOW_HALF || c == ir::SIMD_HIGH_HALF) && args.len() == 1 && is_rs && rn > 0 {
            let off = pick(c == ir::SIMD_HIGH_HALF, rn, 0u32);
            let mut lanes = Vector::<u32>::with_capacity(rn as usize);
            for i in 0..rn {
                lanes.push(self.simd_lane(args[0], off + i, rlw, rlsg));
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        if c == ir::SIMD_CONCAT && args.len() == 2 && is_rs && rn > 0 && rn % 2 == 0 {
            let half = rn / 2;
            let mut lanes = Vector::<u32>::with_capacity(rn as usize);
            for i in 0..half {
                lanes.push(self.simd_lane(args[0], i, rlw, rlsg));
            }
            for i in 0..half {
                lanes.push(self.simd_lane(args[1], i, rlw, rlsg));
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        return NONE;
    }

    // Models SIMD memory intrinsics (`SIMD_LOAD`, `SIMD_STORE`, `SIMD_LOAD_RAW`, `SIMD_STORE_RAW`)
    // against slice views and byte-level raw memory, reconstructing multi-byte lanes via `simd_reconstruct_lane`
    // and updating per-lane memory epochs on stores.
    fn simd_mem_rv(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pc: &mut Vector<u32>,
        rv: &ir::Rvalue,
        args: &Vector<u32>,
        atys: &Vector<TypeId>,
        all: bool,
        rw: u16,
        rsg: bool,
    ) u32 {
        let c = rv.c;
        // Phase 1: bounds-checked slice loads and stores (`SIMD_LOAD` / `SIMD_STORE`).
        let (is_rs, rsm, rset, rn, rlw, rlsg) = self.simd_info(cm, rv.target);
        if c == ir::SIMD_LOAD && args.len() == 2 && is_rs {
            let (_slen, view) = self.simd_slice_view(cm, state, args[0], atys[0]);
            if view != NONE && self.tm.is_int(args[1]) {
                if rn > 0 {
                    let st0 = self.key_int(args[1]);
                    let st = if st0 != NONE {
                        st0
                    } else {
                        args[1]
                    };
                    let stx = self.tm.at(st);
                    let (stw, stsg) = (stx.w, stx.sg);
                    let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                    for i in 0..rn {
                        let ix = self.step_lane_idx(st, stx, i, stw, stsg);
                        lanes.push(self.seq_at(view, ix, rlw, rlsg));
                    }
                    return self.tm.pool(T_AGG, &lanes, Num::zero());
                }
                let mut xs = self.take_u32();
                xs.push(view);
                xs.push(args[1]);
                let r = self.tm.call(SIMD_SYM_BASE | SS_LOAD << 16, &xs, W_OTHER, false);
                self.put_u32(xs);
                return r;
            }
            return self.tm.var(rw, rsg);
        }
        if c == ir::SIMD_STORE && args.len() == 3 {
            let (is_vs, _vm, _vet, vn, vlw, vlsg) = self.simd_info(cm, atys[2]);
            let (_slen, view0) = self.simd_slice_view(cm, state, args[0], atys[0]);
            let ep0 = state[state.len() - 1];
            let mut cur = view0;
            let updated = !all && is_vs && vn > 0 && view0 != NONE && self.tm.is_int(args[1]);
            if updated {
                let st0 = self.key_int(args[1]);
                let st = if st0 != NONE {
                    st0
                } else {
                    args[1]
                };
                let stx = self.tm.at(st);
                let (stw, stsg) = (stx.w, stx.sg);
                for i in 0..vn {
                    let ix = self.step_lane_idx(st, stx, i, stw, stsg);
                    let sqi = self.sq_index(ix);
                    let sl = self.simd_lane(args[2], i, vlw, vlsg);
                    cur = self.seq_make3(SQ_UPD, cur, sqi, sl);
                }
            }
            if !all {
                self.finish_simd_store_mem(cb, cm, state, ep0, updated, args[0], cur);
            }
            return self.tm.var(rw, rsg);
        }
        // Phase 2: raw-pointer byte-level loads (`SIMD_LOAD_RAW`) with multi-byte lane reconstruction.
        if c == ir::SIMD_LOAD_RAW && args.len() == 1 && is_rs {
            let es = self.size_term(rsm, rset);
            let (ss, si) = self.src_bytes(cb, state, args[0], es);
            let wi = if ss != NONE {
                self.key_int(si)
            } else {
                NONE
            };
            if wi != NONE {
                if rn > 0 {
                    let nt = self.tm.int(wide(rn), W_INT, true);
                    let hi = self.tm.arith(T_ADD, wi, nt, W_INT, true);
                    let lo_ok = self.tm.cmp(T_LE, self.tm.int(Num::zero(), W_INT, true), wi);
                    let inside = self.tm.and(lo_ok, self.tm.cmp(T_LE, hi, self.seq_len(ss)));
                    let ok = if self.def_walk {
                        self.rd_conds.push(inside);
                        true
                    } else {
                        self.holds_within(pc, inside, FACT_STEPS)
                    };
                    if ok {
                        let wix = self.tm.at(wi);
                        if wix.op != T_INT && rlw > W_BOOL && !exact_w(rlw) && rlw != W_OTHER && !rlsg && self.sq_of(ss) == SQ_VIEWA {
                            let a0 = self.tm.args[self.tm.at(ss).a as usize];
                            let arr = if let Some(src) = self.eta_src.get(&a0) {
                                *src
                            } else {
                                a0
                            };
                            if let Some(dn) = self.const_arr_def.get(&arr) {
                                let dn = *dn;
                                let alen = self.const_arr_len(dn);
                                if alen > 0 && alen % rn == 0 && alen / rn <= 16 {
                                    let rows = alen / rn;
                                    let mut is_aligned = false;
                                    if (rn & rn - 1) == 0 {
                                        let mut st = si;
                                        for _u in 0..4 {
                                            let sx = self.tm.at(st);
                                            if sx.op == T_CAST && !sx.sg && !self.tm.at(sx.a).sg && sx.w >= self.tm.at(
                                                sx.a,
                                            ).w {
                                                st = sx.a;
                                            } else if sx.op == T_ADD && self.tm.at(sx.a).op == T_INT && self.tm.ref_at(
                                                sx.a,
                                            ).k_ix == 0 {
                                                st = sx.b;
                                            } else if sx.op == T_ADD && self.tm.at(sx.b).op == T_INT && self.tm.ref_at(
                                                sx.b,
                                            ).k_ix == 0 {
                                                st = sx.a;
                                            } else {
                                                break;
                                            }
                                        }
                                        let sx = self.tm.at(st);
                                        if sx.op == T_MUL && !sx.sg && sx.w > W_BOOL && sx.w <= 64 {
                                            let c_op = if self.tm.at(sx.b).op == T_INT {
                                                sx.b
                                            } else if self.tm.at(sx.a).op == T_INT {
                                                sx.a
                                            } else {
                                                NONE
                                            };
                                            if c_op != NONE {
                                                let cv = self.tm.num_at(c_op);
                                                if !cv.is_negative() && cv.to_i64() as u64 % rn as u64 == 0 {
                                                    is_aligned = true;
                                                }
                                            }
                                        } else if sx.op == T_SHL && !sx.sg && sx.w > W_BOOL && sx.w <= 64 && self.tm.at(
                                            sx.b,
                                        ).op == T_INT {
                                            let sv = self.tm.num_at(sx.b);
                                            if !sv.is_negative() && sv < wide(64) && (1u64 << sv.to_i64() as u64) % rn as u64 == 0 {
                                                is_aligned = true;
                                            }
                                        }
                                    }
                                    if !is_aligned {
                                        let mut aligned = self.tm.boolean(false);
                                        for q in 0..rows {
                                            let eq = self.tm.cmp(T_EQ, wi, self.tm.int(wide(q * rn), W_INT, true));
                                            aligned = self.tm.or(aligned, eq);
                                        }
                                        is_aligned = self.holds_within(pc, aligned, FACT_STEPS);
                                    }
                                    if is_aligned {
                                        let mut all_ok = true;
                                        let mut table = Vector::<u32>::with_capacity(alen as usize);
                                        for p in 0..alen {
                                            let ev = self.const_arr_elem(dn, wide(p), rlw, rlsg);
                                            if ev == NONE {
                                                all_ok = false;
                                                break;
                                            }
                                            table.push(ev);
                                        }
                                        if all_ok {
                                            let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                                            for i in 0..rn {
                                                let mut acc = table[((rows - 1) * rn + i) as usize];
                                                let mut q = rows - 1;
                                                while q > 0 {
                                                    q -= 1;
                                                    let eq = self.tm.cmp(
                                                        T_EQ,
                                                        wi,
                                                        self.tm.int(wide(q * rn), W_INT, true),
                                                    );
                                                    acc = self.tm.choose(eq, table[(q * rn + i) as usize], acc, rlw);
                                                }
                                                lanes.push(acc);
                                            }
                                            return self.tm.pool(T_AGG, &lanes, Num::zero());
                                        }
                                    }
                                }
                            }
                        }
                        let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                        for i in 0..rn {
                            let ix = self.step_lane_idx(wi, wix, i, W_INT, true);
                            lanes.push(self.seq_at(ss, ix, rlw, rlsg));
                        }
                        return self.tm.pool(T_AGG, &lanes, Num::zero());
                    }
                } else {
                    let ln = self.arr_len_term(cm, rv.target);
                    let wn = if ln != NONE {
                        self.widened(ln, W_INT, true)
                    } else {
                        NONE
                    };
                    if wn != NONE {
                        let hi = self.tm.arith(T_ADD, wi, wn, W_INT, true);
                        let lo_ok = self.tm.cmp(T_LE, self.tm.int(Num::zero(), W_INT, true), wi);
                        let inside = self.tm.and(lo_ok, self.tm.cmp(T_LE, hi, self.seq_len(ss)));
                        let ok = if self.def_walk {
                            self.rd_conds.push(inside);
                            true
                        } else {
                            self.holds_within(pc, inside, FACT_STEPS)
                        };
                        if ok {
                            let mut xs = self.take_u32();
                            xs.push(ss);
                            xs.push(si);
                            let r = self.tm.call(SIMD_SYM_BASE | SS_LOAD << 16, &xs, W_OTHER, false);
                            self.put_u32(xs);
                            return r;
                        }
                    }
                }
            }
            return self.tm.var(rw, rsg);
        }
        // Phase 3: raw-pointer byte-level stores (`SIMD_STORE_RAW`) advancing the memory epoch.
        if c == ir::SIMD_STORE_RAW && args.len() == 2 {
            let (is_vs, vm, vet, vn, vlw, vlsg) = self.simd_info(cm, atys[1]);
            let mut updated = false;
            let mut sx = NONE;
            let mut ep0 = NONE;
            let mut cur = NONE;
            if !all && is_vs && vn > 0 {
                let es = self.size_term(vm, vet);
                let (tr, tidx, tblk, told) = self.ptr_target(cb, state, args[0], es);
                if tr != NONE && told != NONE {
                    let wi = self.key_int(tidx);
                    if wi != NONE {
                        let tseq = self.target_seq(cb, tr, told, tblk);
                        let nt = self.tm.int(wide(vn), W_INT, true);
                        let hi = self.tm.arith(T_ADD, wi, nt, W_INT, true);
                        let lo_ok = self.tm.cmp(T_LE, self.tm.int(Num::zero(), W_INT, true), wi);
                        let inside = self.tm.and(lo_ok, self.tm.cmp(T_LE, hi, self.seq_len(tseq)));
                        if self.holds_within(pc, inside, FACT_STEPS) {
                            let mut nv = told;
                            let tix = self.tm.at(tidx);
                            let (tiw, tisg) = (tix.w, tix.sg);
                            let wix = self.tm.at(wi);
                            for i in 0..vn {
                                let lane = self.simd_lane(args[1], i, vlw, vlsg);
                                if tblk {
                                    let wxi = self.step_lane_idx(wi, wix, i, W_INT, true);
                                    let sqi = self.sq_index(wxi);
                                    nv = self.seq_make3(SQ_UPD, nv, sqi, lane);
                                } else {
                                    let ix = self.step_lane_idx(tidx, tix, i, tiw, tisg);
                                    nv = self.tm.upd(nv, ix, lane);
                                }
                            }
                            self.ref_set(cb, state, tr, nv);
                            return self.tm.var(rw, rsg);
                        }
                    }
                }
                let (sx0, sty, si) = self.ptr_member(cb, state, args[0], es);
                if sx0 != NONE && self.mut_view_ty(cm, sty) == 1 {
                    let wi = self.key_int(si);
                    if wi != NONE {
                        ep0 = state[state.len() - 1];
                        let view0 = self.view_s(sx0, ep0);
                        let nt = self.tm.int(wide(vn), W_INT, true);
                        let hi = self.tm.arith(T_ADD, wi, nt, W_INT, true);
                        let lo_ok = self.tm.cmp(T_LE, self.tm.int(Num::zero(), W_INT, true), wi);
                        let inside = self.tm.and(lo_ok, self.tm.cmp(T_LE, hi, self.seq_len(view0)));
                        if self.holds_within(pc, inside, FACT_STEPS) {
                            sx = sx0;
                            cur = view0;
                            let wix = self.tm.at(wi);
                            for i in 0..vn {
                                let ix = self.step_lane_idx(wi, wix, i, W_INT, true);
                                let sqi = self.sq_index(ix);
                                let sl = self.simd_lane(args[1], i, vlw, vlsg);
                                cur = self.seq_make3(SQ_UPD, cur, sqi, sl);
                            }
                            updated = true;
                        }
                    }
                }
            }
            if !all {
                self.finish_simd_store_mem(cb, cm, state, ep0, updated, sx, cur);
            }
            return self.tm.var(rw, rsg);
        }
        return NONE;
    }

    fn step_lane_idx(self: &mut Self, base: u32, bx: Term, i: u32, w: u16, sg: bool) u32 {
        if i == 0 {
            return base;
        }
        if bx.op == T_INT {
            return self.tm.int(self.tm.num(&bx) + wide(i), w, sg);
        }
        return self.tm.arith(T_ADD, base, self.tm.int(wide(i), w, sg), w, sg);
    }

    fn finish_simd_store_mem(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        ep0: u32,
        updated: bool,
        target: u32,
        cur: u32,
    ) {
        self.mem_event(cb, cm, state);
        if updated {
            let mut pown: u64 = 0;
            for l in cb.returns..cb.returns + cb.args {
                if state[l as usize] == target {
                    pown |= param_bit(cb, l);
                }
            }
            if pown != 0 {
                self.keep_param_views(cb, cm, state, ep0, pown);
            }
            let ep1 = state[state.len() - 1];
            self.sdef.insert(target as u64 << 32 | ep1 as u64, cur);
        }
    }

    fn simd_mask_mem_rv(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pc: &mut Vector<u32>,
        rv: &ir::Rvalue,
        args: &Vector<u32>,
        atys: &Vector<TypeId>,
        rid: u32,
        own: bool,
        all: bool,
        ovf: u8,
        key: u64,
        sp: tok::Span,
        rw: u16,
        rsg: bool,
    ) u32 {
        let c = rv.c;
        if (c == ir::SIMD_GATHER || c == ir::SIMD_GATHER_UNCHECKED || c == ir::SIMD_SCATTER) && args.len() == 4 {
            let is_gath = c != ir::SIMD_SCATTER;
            let vty = pick(is_gath, rv.target, atys[3]);
            let (is_vs, _vm, _vet, vn, vlw, vlsg) = self.simd_info(cm, vty);
            let (is_is, _im, _iet, in_n, ilw, ilsg) = self.simd_info(cm, atys[1]);
            let (slen, view) = self.simd_slice_view(cm, state, args[0], atys[0]);
            if !is_vs || !is_is || vn == 0 || vn != in_n || slen == NONE || ilw <= W_BOOL || exact_w(ilw) || ilw == W_OTHER {
                if c != ir::SIMD_GATHER_UNCHECKED {
                    self.unmodeled_trap(pc, ovf, false, key, sp);
                }
                if !all && !is_gath {
                    self.mem_event(cb, cm, state);
                }
                return self.tm.var(rw, rsg);
            }
            let mut all_ok = true;
            let mut lanes = Vector::<u32>::with_capacity(vn as usize);
            for i in 0..vn {
                let mi = self.simd_lane(args[2], i, W_BOOL, false);
                let ix = self.simd_lane(args[1], i, ilw, ilsg);
                if c != ir::SIMD_GATHER_UNCHECKED {
                    let lt = self.tm.cmp(T_LT, ix, slen);
                    let nn = self.nonneg(ix);
                    let cond = self.imp(mi, self.tm.and(nn, lt));
                    all_ok = all_ok && self.simd_check_lane(pc, cond, key, sp);
                }
                if is_gath && vlw != W_OTHER && view != NONE {
                    let elem = self.seq_at(view, self.sq_index(ix), vlw, vlsg);
                    let fb = self.simd_lane(args[3], i, vlw, vlsg);
                    lanes.push(self.simd_choose_lane(pc, mi, elem, fb, vlw, vlsg));
                }
            }
            if c == ir::SIMD_GATHER && own && self.facts_on && rid < ir::FACT_VAL_MASK {
                self.note_proved(true, rid, all_ok);
            }
            if !is_gath {
                if !all {
                    self.mem_event(cb, cm, state);
                }
                return self.tm.var(rw, rsg);
            }
            if lanes.len() == vn as usize {
                return self.tm.pool(T_AGG, &lanes, Num::zero());
            }
            return self.tm.var(rw, rsg);
        }
        if (c == ir::SIMD_LOAD_MASKED || c == ir::SIMD_STORE_MASKED) && args.len() == 4 {
            let is_ld = c == ir::SIMD_LOAD_MASKED;
            let vty = pick(is_ld, rv.target, atys[3]);
            let (is_vs, _vm, _vet, vn, vlw, vlsg) = self.simd_info(cm, vty);
            let (slen, view) = self.simd_slice_view(cm, state, args[0], atys[0]);
            if !is_vs || vn == 0 || slen == NONE || !self.tm.is_int(args[1]) {
                self.unmodeled_trap(pc, ovf, false, key, sp);
                if !all && !is_ld {
                    self.mem_event(cb, cm, state);
                }
                return self.tm.var(rw, rsg);
            }
            let st = args[1];
            let (stw, stsg) = (self.tm.at(st).w, self.tm.at(st).sg);
            let nn = self.nonneg(st);
            let le_len = self.tm.cmp(T_LE, st, slen);
            let mut lanes = Vector::<u32>::with_capacity(vn as usize);
            for i in 0..vn {
                let mi = self.simd_lane(args[2], i, W_BOOL, false);
                let end = self.tm.arith(T_ADD, st, self.tm.int(wide(i + 1), stw, stsg), stw, stsg);
                let inb = self.tm.and(nn, self.tm.and(le_len, self.tm.cmp(T_LE, end, slen)));
                let _ = self.simd_check_lane(pc, self.imp(mi, inb), key, sp);
                if is_ld && vlw != W_OTHER && view != NONE {
                    let ix = if i == 0 {
                        st
                    } else {
                        self.tm.arith(T_ADD, st, self.tm.int(wide(i), stw, stsg), stw, stsg)
                    };
                    let elem = self.seq_at(view, self.sq_index(ix), vlw, vlsg);
                    let fb = self.simd_lane(args[3], i, vlw, vlsg);
                    lanes.push(self.simd_choose_lane(pc, mi, elem, fb, vlw, vlsg));
                }
            }
            if !is_ld {
                if !all {
                    self.mem_event(cb, cm, state);
                }
                return self.tm.var(rw, rsg);
            }
            if lanes.len() == vn as usize {
                return self.tm.pool(T_AGG, &lanes, Num::zero());
            }
            return self.tm.var(rw, rsg);
        }
        if c == ir::SIMD_COMPRESS_STORE && args.len() == 4 {
            let (is_vs, _vm, _vet, vn, _vlw, _vlsg) = self.simd_info(cm, atys[3]);
            let (slen, _view) = self.simd_slice_view(cm, state, args[0], atys[0]);
            if !is_vs || vn == 0 || slen == NONE || !self.tm.is_int(args[1]) {
                self.unmodeled_trap(pc, ovf, false, key, sp);
            } else {
                let st = args[1];
                let (stw, stsg) = (self.tm.at(st).w, self.tm.at(st).sg);
                let zero = self.tm.int(Num::zero(), stw, stsg);
                let one = self.tm.int(Num::one(), stw, stsg);
                let mut cnt = zero;
                for i in 0..vn {
                    let mi = self.simd_lane(args[2], i, W_BOOL, false);
                    let bit = self.simd_choose_lane(pc, mi, one, zero, stw, stsg);
                    cnt = self.tm.arith(T_ADD, cnt, bit, stw, stsg);
                }
                let nn = self.nonneg(st);
                let c1 = self.tm.cmp(T_LE, st, slen);
                let end = self.tm.arith(T_ADD, st, cnt, stw, stsg);
                let c2 = self.tm.cmp(T_LE, end, slen);
                let _ = self.simd_check_lane(pc, self.tm.and(nn, self.tm.and(c1, c2)), key, sp);
            }
            if !all {
                self.mem_event(cb, cm, state);
            }
            return self.tm.var(rw, rsg);
        }
        return NONE;
    }

    fn simd_slice_view(self: &mut Self, cm: ModuleId, state: &Vector<u32>, sv: u32, sty: TypeId) (u32, u32) {
        if sty == TYPE_NONE {
            return NONE, NONE;
        }
        let a = self.ast_of(cm);
        let ty = if a.type_at(sty).kind == TypeKind::TYPE_REFERENCE || a.type_at(sty).kind == TypeKind::TYPE_POINTER {
            a.type_at(sty).as_data.elem
        } else {
            sty
        };
        let (dm, dd) = self.decl_of(cm, ty);
        if dd != NODE_NONE && (dm == self.slice.mid && dd == self.slice.node || dm == self.smut.mid && dd == self.smut.node) {
            let ep = self.slice_ep(cm, ty, state);
            return self.sq1(SQ_SLEN, sv, self.pw, false), self.view_s(sv, ep);
        }
        return NONE, NONE;
    }

    // Symbolically lowers `RV_SIMD` intrinsics (iota, comparisons, choose, min/max, wrapping/saturating
    // arithmetic, swizzles/shuffles, widening/dot-product ops, approximate ops, and memory ops) into
    // symbolic `SS_*` vectors or lane aggregates while recording `FACT_VAL_MASK` proof facts.
    pub(module) fn simd_rvalue(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pc: &mut Vector<u32>,
        rv: &ir::Rvalue,
        rid: u32,
        all: bool,
        ovf: u8,
        key: u64,
        sp: tok::Span,
    ) u32 {
        let c = rv.c;
        let own = !all && cb as *const ir::CoreBody == self.b;
        let (rw, rsg) = self.ty_of(cm, rv.target);
        let mut args = Vector::<u32>::with_capacity(rv.b as usize);
        let mut atys = Vector::<TypeId>::with_capacity(rv.b as usize);
        for i in 0..rv.b {
            let oid = cb.oper_arg((rv.a + i) as usize);
            args.push(self.operand(cb, cm, state, oid, all));
            atys.push(cb.operand(oid).ty);
        }
        let (is_rs, rsm, rset, rn, rlw, rlsg) = self.simd_info(cm, rv.target);
        let rfw = pick(is_rs, self.float_w(rsm, rset), 0u16);
        let r_int_ty = is_rs && rlw > W_BOOL && !exact_w(rlw) && rlw != W_OTHER && rfw == 0;
        let r_int = r_int_ty && rn > 0;
        if c == ir::SIMD_IOTA && r_int_ty {
            if rn > 0 {
                let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                for i in 0..rn {
                    lanes.push(self.tm.int(wide(i), rlw, rlsg));
                }
                return self.tm.pool(T_AGG, &lanes, Num::zero());
            }
            let xs = Vector::<u32>::new();
            return self.tm.call(SIMD_SYM_BASE | SS_IOTA << 16, &xs, W_OTHER, false);
        }
        // Phase 1: lane-wise comparisons (`SIMD_CMP_*`), blends (`SIMD_CHOOSE`), and min/max.
        if c >= ir::SIMD_CMP_EQ && c <= ir::SIMD_CMP_GE && args.len() == 2 {
            let (is_s, sm, set, n, lw, lsg) = self.simd_info(cm, atys[0]);
            let afw = pick(is_s, self.float_w(sm, set), 0u16);
            if is_s && afw != 0 {
                let tok = if c == ir::SIMD_CMP_EQ {
                    tt::TokenType::EqualEqual as u8
                } else if c == ir::SIMD_CMP_NE {
                    tt::TokenType::BangEqual as u8
                } else if c == ir::SIMD_CMP_LT {
                    tt::TokenType::LessThan as u8
                } else if c == ir::SIMD_CMP_LE {
                    tt::TokenType::LessThanEqual as u8
                } else if c == ir::SIMD_CMP_GT {
                    tt::TokenType::GreaterThan as u8
                } else {
                    tt::TokenType::GreaterThanEqual as u8
                };
                if n > 0 {
                    let mut lanes = Vector::<u32>::with_capacity(n as usize);
                    for i in 0..n {
                        let xi = self.simd_lane(args[0], i, afw, false);
                        let yi = self.simd_lane(args[1], i, afw, false);
                        lanes.push(self.float_binary(cb, tok, xi, yi, afw, W_BOOL, false));
                    }
                    return self.tm.pool(T_AGG, &lanes, Num::zero());
                }
                if (self.fmath() & bman::CG_FINITE_MATH) == 0 || c == ir::SIMD_CMP_EQ || c == ir::SIMD_CMP_NE {
                    let mut xs = self.take_u32();
                    xs.push(args[0]);
                    xs.push(args[1]);
                    let r = self.tm.call(
                        SIMD_SYM_BASE | SS_FBIN << 16 | afw as u64 << 8 | tok as u64,
                        &xs,
                        W_OTHER,
                        false,
                    );
                    self.put_u32(xs);
                    return r;
                }
                return self.tm.var(rw, rsg);
            }
            if is_s && lw > W_BOOL && !exact_w(lw) && lw != W_OTHER && afw == 0 {
                if n > 0 {
                    let mut lanes = Vector::<u32>::with_capacity(n as usize);
                    for i in 0..n {
                        let xi = self.simd_lane(args[0], i, lw, lsg);
                        let yi = self.simd_lane(args[1], i, lw, lsg);
                        let cmp = if c == ir::SIMD_CMP_EQ {
                            self.tm.cmp(T_EQ, xi, yi)
                        } else if c == ir::SIMD_CMP_NE {
                            self.tm.cmp(T_NE, xi, yi)
                        } else if c == ir::SIMD_CMP_LT {
                            self.tm.cmp(T_LT, xi, yi)
                        } else if c == ir::SIMD_CMP_LE {
                            self.tm.cmp(T_LE, xi, yi)
                        } else if c == ir::SIMD_CMP_GT {
                            self.tm.cmp(T_LT, yi, xi)
                        } else {
                            self.tm.cmp(T_LE, yi, xi)
                        };
                        lanes.push(cmp);
                    }
                    return self.tm.pool(T_AGG, &lanes, Num::zero());
                }
                let mut xs = self.take_u32();
                xs.push(args[0]);
                xs.push(args[1]);
                let extra = c as u64 | (lw as u64 & 0x7F) << 8 | pick(lsg, 1u64 << 15, 0u64);
                let r = self.tm.call(SIMD_SYM_BASE | SS_ICMP << 16 | extra, &xs, W_OTHER, false);
                self.put_u32(xs);
                return r;
            }
            if is_s && lw == W_OTHER && afw == 0 && self.is_simd_int_param(sm, set) {
                if n > 0 {
                    let mut lanes = Vector::<u32>::with_capacity(n as usize);
                    for i in 0..n {
                        let xi = self.simd_lane(args[0], i, W_OTHER, false);
                        let yi = self.simd_lane(args[1], i, W_OTHER, false);
                        let cmp = if c == ir::SIMD_CMP_EQ {
                            self.tm.cmp(T_EQ, xi, yi)
                        } else if c == ir::SIMD_CMP_NE {
                            self.tm.cmp(T_NE, xi, yi)
                        } else if c == ir::SIMD_CMP_LT {
                            self.less_term(sm, set, xi, yi)
                        } else if c == ir::SIMD_CMP_LE {
                            self.tm.not(self.less_term(sm, set, yi, xi))
                        } else if c == ir::SIMD_CMP_GT {
                            self.less_term(sm, set, yi, xi)
                        } else {
                            self.tm.not(self.less_term(sm, set, xi, yi))
                        };
                        lanes.push(cmp);
                    }
                    return self.tm.pool(T_AGG, &lanes, Num::zero());
                }
                let mut xs = self.take_u32();
                xs.push(args[0]);
                xs.push(args[1]);
                let r = self.tm.call(SIMD_SYM_BASE | SS_GICMP << 16 | c as u64, &xs, W_OTHER, false);
                self.put_u32(xs);
                self.simd_sym_elem.insert(r, sm as u64 << 32 | set as u64);
                return r;
            }
            let mut xs = self.take_u32();
            xs.push(args[0]);
            xs.push(args[1]);
            let r = self.tm.call(SIMD_SYM_BASE | 0x3Fu64 << 16 | c as u64, &xs, rw, rsg);
            self.put_u32(xs);
            return r;
        }
        if c == ir::SIMD_CHOOSE && args.len() == 3 && is_rs {
            if rn > 0 {
                let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                for i in 0..rn {
                    let mi = self.simd_lane(args[0], i, W_BOOL, false);
                    let ai = self.simd_lane(args[1], i, rlw, rlsg);
                    let bi = self.simd_lane(args[2], i, rlw, rlsg);
                    if rfw != 0 {
                        lanes.push(self.tm.choose(mi, ai, bi, rfw));
                    } else {
                        lanes.push(self.simd_choose_lane(pc, mi, ai, bi, rlw, rlsg));
                    }
                }
                return self.tm.pool(T_AGG, &lanes, Num::zero());
            }
            let mut xs = self.take_u32();
            xs.push(args[0]);
            xs.push(args[1]);
            xs.push(args[2]);
            let r = self.tm.call(SIMD_SYM_BASE | SS_CHOOSE << 16, &xs, W_OTHER, false);
            self.put_u32(xs);
            return r;
        }
        if (c == ir::SIMD_MIN || c == ir::SIMD_MAX || c == ir::SIMD_MINIMUM || c == ir::SIMD_MAXIMUM) && args.len() == 2 && is_rs {
            let is_min = c == ir::SIMD_MIN || c == ir::SIMD_MINIMUM;
            let prop_nan = c == ir::SIMD_MINIMUM || c == ir::SIMD_MAXIMUM;
            if rfw != 0 {
                if rn > 0 {
                    let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                    for i in 0..rn {
                        let ai = self.simd_lane(args[0], i, rfw, false);
                        let bi = self.simd_lane(args[1], i, rfw, false);
                        lanes.push(self.simd_fminmax_lane(is_min, prop_nan, ai, bi, rfw));
                    }
                    return self.tm.pool(T_AGG, &lanes, Num::zero());
                }
                let mut xs = self.take_u32();
                xs.push(args[0]);
                xs.push(args[1]);
                let extra = pick(is_min, 1u64, 0u64) | pick(prop_nan, 2u64, 0u64);
                let r = self.tm.call(SIMD_SYM_BASE | SS_FMINMAX << 16 | extra, &xs, W_OTHER, false);
                self.put_u32(xs);
                return r;
            }
            if r_int_ty && !prop_nan {
                if rn > 0 {
                    let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                    for i in 0..rn {
                        let ai = self.simd_lane(args[0], i, rlw, rlsg);
                        let bi = self.simd_lane(args[1], i, rlw, rlsg);
                        lanes.push(self.simd_minmax_lane(pc, is_min, ai, bi, rlw, rlsg));
                    }
                    return self.tm.pool(T_AGG, &lanes, Num::zero());
                }
                let mut xs = self.take_u32();
                xs.push(args[0]);
                xs.push(args[1]);
                let r = self.tm.call(SIMD_SYM_BASE | SS_IMINMAX << 16 | pick(is_min, 1u64, 0u64), &xs, W_OTHER, false);
                self.put_u32(xs);
                return r;
            }
            if !prop_nan && rlw == W_OTHER && rfw == 0 && self.is_simd_int_param(rsm, rset) {
                if rn > 0 {
                    let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                    for i in 0..rn {
                        let ai = self.simd_lane(args[0], i, W_OTHER, false);
                        let bi = self.simd_lane(args[1], i, W_OTHER, false);
                        let lt = self.less_term(rsm, rset, ai, bi);
                        lanes.push(
                            self.simd_choose_lane(pc, lt, pick(is_min, ai, bi), pick(is_min, bi, ai), W_OTHER, false),
                        );
                    }
                    return self.tm.pool(T_AGG, &lanes, Num::zero());
                }
                let mut xs = self.take_u32();
                xs.push(args[0]);
                xs.push(args[1]);
                let r = self.tm.call(SIMD_SYM_BASE | SS_GIMINMAX << 16 | pick(is_min, 1u64, 0u64), &xs, W_OTHER, false);
                self.put_u32(xs);
                self.simd_sym_elem.insert(r, rsm as u64 << 32 | rset as u64);
                return r;
            }
        }
        // Phase 2: wrapping/saturating/abs integer arithmetic, checked narrowing, FP unary ops, and bitcasts.
        if (c == ir::SIMD_WRAP_ADD || c == ir::SIMD_WRAP_SUB || c == ir::SIMD_WRAP_MUL || c == ir::SIMD_WRAP_SHL || c == ir::SIMD_WRAP_SHR) && args.len() == 2 && r_int_ty {
            if rn > 0 {
                let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                if c == ir::SIMD_WRAP_SHL || c == ir::SIMD_WRAP_SHR {
                    let bo = pick(c == ir::SIMD_WRAP_SHL, T_SHL, T_SHR);
                    let mask = self.tm.int(wide(rlw - 1), rlw, rlsg);
                    for i in 0..rn {
                        let ai = self.simd_lane(args[0], i, rlw, rlsg);
                        let bi = self.simd_lane(args[1], i, rlw, rlsg);
                        let bxt = self.tm.at(bi);
                        let sh = if bxt.op == T_INT {
                            self.tm.int(wide((self.tm.k0(&bxt) & (rlw - 1) as u64) as i64), rlw, rlsg)
                        } else {
                            self.tm.arith(T_BAND, bi, mask, rlw, rlsg)
                        };
                        let r = self.tm.arith(bo, ai, sh, rlw, rlsg);
                        self.shifted(pc, r);
                        lanes.push(r);
                    }
                } else {
                    let to = pick(c == ir::SIMD_WRAP_ADD, T_ADD, pick(c == ir::SIMD_WRAP_SUB, T_SUB, T_MUL));
                    for i in 0..rn {
                        let ai = self.simd_lane(args[0], i, rlw, rlsg);
                        let bi = self.simd_lane(args[1], i, rlw, rlsg);
                        let e = self.tm.arith(to, ai, bi, rlw, rlsg);
                        let (r, _ok) = self.simd_checked_lane(e, pc, OVF_KEEP, key, sp);
                        lanes.push(r);
                    }
                }
                return self.tm.pool(T_AGG, &lanes, Num::zero());
            }
            let mut xs = self.take_u32();
            xs.push(args[0]);
            xs.push(args[1]);
            let r = self.tm.call(SIMD_SYM_BASE | SS_IWRAP_BIN << 16 | c as u64, &xs, W_OTHER, false);
            self.put_u32(xs);
            return r;
        }
        if c == ir::SIMD_WRAP_NEG && args.len() == 1 && r_int_ty {
            if rn > 0 {
                let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                for i in 0..rn {
                    let ai = self.simd_lane(args[0], i, rlw, rlsg);
                    let e = self.tm.neg(ai, rlw, rlsg);
                    let (r, _ok) = self.simd_checked_lane(e, pc, OVF_KEEP, key, sp);
                    lanes.push(r);
                }
                return self.tm.pool(T_AGG, &lanes, Num::zero());
            }
            let mut xs = self.take_u32();
            xs.push(args[0]);
            let r = self.tm.call(SIMD_SYM_BASE | SS_IWRAP_NEG << 16, &xs, W_OTHER, false);
            self.put_u32(xs);
            return r;
        }
        if (c == ir::SIMD_SAT_ADD || c == ir::SIMD_SAT_SUB) && args.len() == 2 && r_int {
            let to = pick(c == ir::SIMD_SAT_ADD, T_ADD, T_SUB);
            let (rlo, rhi) = Terms::range(rlw, rlsg);
            let lo_t = self.tm.int(rlo, rlw, rlsg);
            let hi_t = self.tm.int(rhi, rlw, rlsg);
            let mut lanes = Vector::<u32>::with_capacity(rn as usize);
            for i in 0..rn {
                let ai = self.simd_lane(args[0], i, rlw, rlsg);
                let bi = self.simd_lane(args[1], i, rlw, rlsg);
                let e = self.tm.arith(to, ai, bi, rlw, rlsg);
                let fits = self.tm.in_range(e);
                let r = self.tm.var(rlw, rlsg);
                let eq = self.tm.cmp(T_EQ, r, e);
                let nf = self.tm.not(fits);
                self.derive(pc, self.tm.or(nf, eq), r);
                let lt_lo = self.tm.cmp(T_LT, e, lo_t);
                let gt_hi = self.tm.cmp(T_LT, hi_t, e);
                self.derive(pc, self.imp(lt_lo, self.tm.cmp(T_EQ, r, lo_t)), r);
                self.derive(pc, self.imp(gt_hi, self.tm.cmp(T_EQ, r, hi_t)), r);
                lanes.push(r);
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        if c == ir::SIMD_ABS && args.len() == 1 {
            if is_rs && rfw != 0 {
                if rn > 0 {
                    let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                    for i in 0..rn {
                        lanes.push(self.tm.fabs(self.simd_lane(args[0], i, rfw, false), rfw));
                    }
                    return self.tm.pool(T_AGG, &lanes, Num::zero());
                }
                let mut xs = self.take_u32();
                xs.push(args[0]);
                let r = self.tm.call(SIMD_SYM_BASE | SS_FABS << 16, &xs, W_OTHER, false);
                self.put_u32(xs);
                return r;
            }
            if !r_int || !rlsg {
                if !is_rs || rlsg || rn == 0 {
                    self.unmodeled_trap(pc, ovf, true, key, sp);
                }
                return self.tm.var(rw, rsg);
            }
            let (rlo, _rhi) = Terms::range(rlw, true);
            let mn = self.tm.int(rlo, rlw, true);
            let z = self.tm.int(Num::zero(), rlw, true);
            let mut lanes = Vector::<u32>::with_capacity(rn as usize);
            let mut all_ok = true;
            for i in 0..rn {
                let ai = self.simd_lane(args[0], i, rlw, true);
                let ok_lane = self.tm.cmp(T_NE, ai, mn);
                if ovf == OVF_PROVE {
                    let (_v, ok) = self.simd_checked_lane(self.tm.neg(ai, rlw, true), pc, ovf, key, sp);
                    all_ok = all_ok && ok;
                } else {
                    all_ok = all_ok && self.fact_holds(pc, ok_lane, FACT_STEPS_ONLY, false);
                }
                let neg_m = self.tm.cmp(T_LT, ai, z);
                let na = self.tm.neg(ai, rlw, true);
                lanes.push(self.simd_choose_lane(pc, neg_m, na, ai, rlw, true));
            }
            if own && self.facts_on && !self.facts_only && rlw <= 64 && rid < ir::FACT_VAL_MASK {
                self.note_proved(true, ir::FACT_ARITH_NSW | rid, all_ok);
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        if c == ir::SIMD_CAST_CHANGED && args.len() == 2 {
            let cr = self.simd_cast_changed_val(cm, args[0], atys[0], cm, atys[1]);
            return if cr != NONE {
                cr
            } else {
                self.tm.var(rw, rsg)
            };
        }
        if c == ir::SIMD_NARROW_CHECKED && args.len() == 1 {
            let (is_s, sm, set, n, lw, lsg) = self.simd_info(cm, atys[0]);
            if !is_s || !r_int || n != rn || lw <= W_BOOL || exact_w(lw) || lw == W_OTHER || self.float_w(sm, set) != 0 {
                self.unmodeled_trap(pc, ovf, false, key, sp);
                return self.tm.var(rw, rsg);
            }
            let (dlo, dhi) = Terms::range(rlw, rlsg);
            let lo_t = self.tm.int(dlo, W_INT, true);
            let hi_t = self.tm.int(dhi, W_INT, true);
            let mut lanes = Vector::<u32>::with_capacity(rn as usize);
            let mut all_ok = true;
            for i in 0..rn {
                let ai = self.simd_lane(args[0], i, lw, lsg);
                let aw = self.widened(ai, W_INT, true);
                let ax = if aw != NONE {
                    aw
                } else {
                    self.tm.unary(T_CAST, ai, W_INT, true)
                };
                let c1 = self.tm.cmp(T_LE, lo_t, ax);
                let c2 = self.tm.cmp(T_LE, ax, hi_t);
                let ok = self.simd_check_lane(pc, self.tm.and(c1, c2), key, sp);
                all_ok = all_ok && ok;
                lanes.push(self.tm.unary(T_CAST, ai, rlw, rlsg));
            }
            if own && self.facts_on && !self.facts_only && !self.cost_on && !self.in_ghost && self.chain_depth == 0 && rid < ir::FACT_VAL_MASK {
                self.note_proved(true, ir::FACT_ARITH_NSW | rid, all_ok);
            }
            return self.tm.pool(T_AGG, &lanes, Num::zero());
        }
        if c == ir::SIMD_COPYSIGN || c == ir::SIMD_SQRT || c == ir::SIMD_CEIL || c == ir::SIMD_FLOOR || c == ir::SIMD_TRUNC || c == ir::SIMD_ROUND_EVEN || c == ir::SIMD_FMA || c >= ir::SIMD_IS_NAN && c <= ir::SIMD_IS_SIGN_NEG {
            let fr = self.simd_float_rv(cm, c, &args, &atys, is_rs, rn, rfw);
            return if fr != NONE {
                fr
            } else {
                self.tm.var(rw, rsg)
            };
        }
        if c == ir::SIMD_BITCAST && args.len() == 1 {
            let br = self.simd_bitcast_val(cm, pc, args[0], atys[0], rv.target);
            return if br != NONE {
                br
            } else {
                self.tm.var(rw, rsg)
            };
        }
        // Phase 3: lane permutations (swizzle/shuffle/halves/concat), widening/dot products, and approximate ops.
        if c == ir::SIMD_SWIZZLE_ZERO || c == ir::SIMD_SWIZZLE2_ZERO || c == ir::SIMD_SWIZZLE || c == ir::SIMD_SHUFFLE || c == ir::SIMD_LOW_HALF || c == ir::SIMD_HIGH_HALF || c == ir::SIMD_CONCAT {
            if c == ir::SIMD_SWIZZLE_ZERO && args.len() == 2 && own && self.facts_on && !self.facts_only && !self.cost_on && !self.in_ghost && self.chain_depth == 0 && rid < ir::FACT_VAL_MASK {
                let (is_s, _sm, _set, sn, _slw, _slsg) = self.simd_info(cm, atys[0]);
                let (is_i, _im, _iet, in_n, ilw, ilsg) = self.simd_info(cm, atys[1]);
                if is_s && is_i && sn > 0 && in_n == rn && ilw > W_BOOL && !exact_w(ilw) && ilw != W_OTHER {
                    let mut all_ok = true;
                    let lim_t = self.tm.int(wide(sn), ilw, ilsg);
                    let z_t = self.tm.int(Num::zero(), ilw, ilsg);
                    for k in 0..rn {
                        let ix = self.simd_lane(args[1], k, ilw, ilsg);
                        let ixt = self.tm.at(ix);
                        let ok = if ixt.op == T_INT {
                            let iv = self.tm.num(&ixt);
                            !iv.is_negative() && iv < wide(sn)
                        } else {
                            let lt = self.tm.cmp(T_LT, ix, lim_t);
                            let cond = if ilsg {
                                self.tm.and(self.tm.cmp(T_LE, z_t, ix), lt)
                            } else {
                                lt
                            };
                            self.fact_holds(pc, cond, FACT_STEPS, false)
                        };
                        if !ok {
                            all_ok = false;
                            break;
                        }
                    }
                    self.note_proved(true, ir::FACT_ARITH_NSW | rid, all_ok);
                }
            }
            let sr = self.simd_swizzle_rv(cb, cm, pc, rv, &args, &atys, is_rs, rn, rlw, rlsg);
            return if sr != NONE {
                sr
            } else {
                self.tm.var(rw, rsg)
            };
        }
        if c >= ir::SIMD_WIDEN_ADD_LO && c <= ir::SIMD_PAIRWISE_DOT && is_rs && rn > 0 && rlw > W_BOOL && !exact_w(rlw) && rlw != W_OTHER {
            let (is_s, _sm, _set, sn, slw, slsg) = self.simd_info(cm, atys[0]);
            if is_s && sn == 2 * rn && slw > W_BOOL && !exact_w(slw) && slw != W_OTHER {
                let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                let off = pick(c == ir::SIMD_WIDEN_ADD_HI || c == ir::SIMD_WIDEN_MUL_HI, rn, 0u32);
                for k in 0..rn {
                    let v = if c == ir::SIMD_WIDEN_ADD_LO || c == ir::SIMD_WIDEN_ADD_HI {
                        let a = self.tm.unary(T_CAST, self.simd_lane(args[0], off + k, slw, slsg), rlw, rlsg);
                        let bv = self.tm.unary(T_CAST, self.simd_lane(args[1], off + k, slw, slsg), rlw, rlsg);
                        self.tm.arith(T_ADD, a, bv, rlw, rlsg)
                    } else if c == ir::SIMD_WIDEN_MUL_LO || c == ir::SIMD_WIDEN_MUL_HI {
                        let a = self.tm.unary(T_CAST, self.simd_lane(args[0], off + k, slw, slsg), rlw, rlsg);
                        let bv = self.tm.unary(T_CAST, self.simd_lane(args[1], off + k, slw, slsg), rlw, rlsg);
                        self.tm.arith(T_MUL, a, bv, rlw, rlsg)
                    } else if c == ir::SIMD_PAIRWISE_ADD_WIDEN {
                        let a0 = self.tm.unary(T_CAST, self.simd_lane(args[0], 2 * k, slw, slsg), rlw, rlsg);
                        let a1 = self.tm.unary(T_CAST, self.simd_lane(args[0], 2 * k + 1, slw, slsg), rlw, rlsg);
                        self.tm.arith(T_ADD, a0, a1, rlw, rlsg)
                    } else {
                        let a0 = self.tm.unary(T_CAST, self.simd_lane(args[0], 2 * k, slw, slsg), rlw, rlsg);
                        let b0 = self.tm.unary(T_CAST, self.simd_lane(args[1], 2 * k, slw, slsg), rlw, rlsg);
                        let a1 = self.tm.unary(T_CAST, self.simd_lane(args[0], 2 * k + 1, slw, slsg), rlw, rlsg);
                        let b1 = self.tm.unary(T_CAST, self.simd_lane(args[1], 2 * k + 1, slw, slsg), rlw, rlsg);
                        let p0 = self.tm.arith(T_MUL, a0, b0, rlw, rlsg);
                        let p1 = self.tm.arith(T_MUL, a1, b1, rlw, rlsg);
                        let (r, _ok) = self.simd_checked_lane(
                            self.tm.arith(T_ADD, p0, p1, rlw, rlsg),
                            pc,
                            OVF_KEEP,
                            key,
                            sp,
                        );
                        r
                    };
                    lanes.push(v);
                }
                return self.tm.pool(T_AGG, &lanes, Num::zero());
            }
        }
        if c == ir::SIMD_DOT4_ADD && args.len() == 3 && is_rs && rn > 0 && rlw == 32 && rlsg {
            let (is_a, _am, _aet, an, alw, alsg) = self.simd_info(cm, atys[1]);
            let (is_b, _bm, _bet, bn, blw, blsg) = self.simd_info(cm, atys[2]);
            if is_a && is_b && an == 4 * rn && bn == an && alw == 8 && blw == 8 {
                let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                for k in 0..rn {
                    let mut acc = self.simd_lane(args[0], k, rlw, rlsg);
                    for j in 0..4u32 {
                        let av = self.tm.unary(T_CAST, self.simd_lane(args[1], 4 * k + j, alw, alsg), rlw, rlsg);
                        let bv = self.tm.unary(T_CAST, self.simd_lane(args[2], 4 * k + j, blw, blsg), rlw, rlsg);
                        let p = self.tm.arith(T_MUL, av, bv, rlw, rlsg);
                        let (nacc, _ok) = self.simd_checked_lane(
                            self.tm.arith(T_ADD, acc, p, rlw, rlsg),
                            pc,
                            OVF_KEEP,
                            key,
                            sp,
                        );
                        acc = nacc;
                    }
                    lanes.push(acc);
                }
                return self.tm.pool(T_AGG, &lanes, Num::zero());
            }
        }
        if (c == ir::SIMD_APPROX_MIN || c == ir::SIMD_APPROX_MAX) && args.len() == 2 && is_rs && rn > 0 && rfw != 0 {
            return self.simd_approx_minmax_val(pc, c == ir::SIMD_APPROX_MIN, args[0], args[1], rn, rfw);
        }
        if c == ir::SIMD_APPROX_TRUNC && args.len() == 1 && is_rs && rn > 0 && r_int {
            let (is_s, sm, set, sn, _slw, _slsg) = self.simd_info(cm, atys[0]);
            let sfw = if is_s {
                self.float_w(sm, set)
            } else {
                0u16
            };
            if is_s && sn == rn && sfw != 0 {
                let sfd = host_fd(sfw);
                let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                for k in 0..rn {
                    let ai = self.simd_lane(args[0], k, sfw, false);
                    let fits = self.float_fits_int(ai, sfw, rlw, rlsg);
                    let exact = self.tm.fconv(T_FTOI, ai, rlw, rlsg, sfd);
                    let r = self.tm.var(rlw, rlsg);
                    self.derive(pc, self.imp(fits, self.tm.cmp(T_EQ, r, exact)), r);
                    lanes.push(r);
                }
                return self.tm.pool(T_AGG, &lanes, Num::zero());
            }
        }
        if c == ir::SIMD_APPROX_SWIZZLE && args.len() == 2 && is_rs && rn > 0 {
            let sw = self.simd_approx_swizzle_val(cm, pc, args[0], atys[0], args[1], atys[1], rn);
            if sw != NONE {
                return sw;
            }
        }
        // Phase 4: SIMD load/store/gather/scatter memory operations (havocing memory on unmodeled writes).
        if c == ir::SIMD_LOAD || c == ir::SIMD_STORE || c == ir::SIMD_LOAD_RAW || c == ir::SIMD_STORE_RAW {
            let mr = self.simd_mem_rv(cb, cm, state, pc, rv, &args, &atys, all, rw, rsg);
            return if mr != NONE {
                mr
            } else {
                self.tm.var(rw, rsg)
            };
        }
        if c == ir::SIMD_GATHER || c == ir::SIMD_GATHER_UNCHECKED || c == ir::SIMD_SCATTER || c == ir::SIMD_LOAD_MASKED || c == ir::SIMD_STORE_MASKED || c == ir::SIMD_COMPRESS_STORE {
            let mm = self.simd_mask_mem_rv(cb, cm, state, pc, rv, &args, &atys, rid, own, all, ovf, key, sp, rw, rsg);
            return if mm != NONE {
                mm
            } else {
                self.tm.var(rw, rsg)
            };
        }
        let eff = ir::simd_op(c).effect;
        if !all && (eff == ir::SM_WRITE || eff == ir::SM_WRITE_LANES) {
            self.mem_event(cb, cm, state);
        }
        return self.tm.var(rw, rsg);
    }

    fn simd_approx_minmax_val(self: &mut Self, pc: &mut Vector<u32>, is_min: bool, a: u32, b: u32, rn: u32, rfw: u16) u32 {
        let fd = host_fd(rfw);
        let mut lanes = Vector::<u32>::with_capacity(rn as usize);
        for k in 0..rn {
            let ai = self.simd_lane(a, k, rfw, false);
            let bi = self.simd_lane(b, k, rfw, false);
            let na = self.tm.not(self.float_class(FC_NAN, ai, rfw, fd));
            let nb = self.tm.not(self.float_class(FC_NAN, bi, rfw, fd));
            let za = self.float_class(FC_ZERO, ai, rfw, fd);
            let zb = self.float_class(FC_ZERO, bi, rfw, fd);
            let both_z = self.tm.and(za, zb);
            let n_both_z = self.tm.not(both_z);
            let ok_exact = self.tm.and(self.tm.and(na, nb), n_both_z);
            let cmp = if is_min {
                self.tm.fcmp(T_FLT, ai, bi, fd)
            } else {
                self.tm.fcmp(T_FLT, bi, ai, fd)
            };
            let r = self.tm.var(rfw, false);
            self.derive(pc, self.imp(self.tm.and(ok_exact, cmp), self.tm.cmp(T_EQ, r, ai)), r);
            self.derive(pc, self.imp(self.tm.and(ok_exact, self.tm.not(cmp)), self.tm.cmp(T_EQ, r, bi)), r);
            let fa = self.float_class(FC_FINITE, ai, rfw, fd);
            let fb = self.float_class(FC_FINITE, bi, rfw, fd);
            let both_fin = self.tm.and(fa, fb);
            self.derive(pc, self.imp(both_fin, self.float_class(FC_FINITE, r, rfw, fd)), r);
            if is_min {
                self.derive(pc, self.imp(both_fin, self.tm.fcmp(T_FLE, r, ai, fd)), r);
                self.derive(pc, self.imp(both_fin, self.tm.fcmp(T_FLE, r, bi, fd)), r);
            } else {
                self.derive(pc, self.imp(both_fin, self.tm.fcmp(T_FLE, ai, r, fd)), r);
                self.derive(pc, self.imp(both_fin, self.tm.fcmp(T_FLE, bi, r, fd)), r);
            }
            lanes.push(r);
        }
        return self.tm.pool(T_AGG, &lanes, Num::zero());
    }

    fn simd_approx_swizzle_val(
        self: &mut Self,
        cm: ModuleId,
        pc: &mut Vector<u32>,
        v0: u32,
        t0: TypeId,
        v1: u32,
        t1: TypeId,
        rn: u32,
    ) u32 {
        let (is_s, _sm, _set, sn, slw, slsg) = self.simd_info(cm, t0);
        let (is_i, _im, _iet, in_n, ilw, ilsg) = self.simd_info(cm, t1);
        if !is_s || !is_i || sn == 0 || in_n != rn || ilw <= W_BOOL || exact_w(ilw) || ilw == W_OTHER {
            return NONE;
        }
        let mut src = Vector::<u32>::with_capacity(sn as usize);
        for j in 0..sn {
            src.push(self.simd_lane(v0, j, slw, slsg));
        }
        let mut lanes = Vector::<u32>::with_capacity(rn as usize);
        for k in 0..rn {
            let ix = self.simd_lane(v1, k, ilw, ilsg);
            let ixt = self.tm.at(ix);
            if ixt.op == T_INT {
                let iv = self.tm.num(&ixt);
                if !iv.is_negative() && iv < wide(sn) {
                    lanes.push(src[iv.to_i64() as usize]);
                    continue;
                }
            }
            let r = self.tm.var(slw, slsg);
            for j in 0..sn {
                let eq = self.tm.cmp(T_EQ, ix, self.tm.int(wide(j), ilw, ilsg));
                self.derive(pc, self.imp(eq, self.tm.cmp(T_EQ, r, src[j as usize])), r);
            }
            lanes.push(r);
        }
        return self.tm.pool(T_AGG, &lanes, Num::zero());
    }

    // Symbolically lowers `std::simd` and `std::simd::approx` method calls (`get`, `splat`, `from_array`,
    // `low_half`/`high_half`, `widen`, `cast_checked`, `bitcast`, FP classifiers, mask `to_bits`/`any`/`all`/`none`)
    // directly into `Terms` without unfolding stdlib SIMD wrappers.
    pub(module) fn simd_call(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pc: &mut Vector<u32>,
        t: &ir::Terminator,
        all: bool,
        in_chain: bool,
    ) u32 {
        let d = t.callee;
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || t.args_len == 0 || t.args_len > 3 || t.dests_len != 1 {
            return NONE;
        }
        let is_approx_mod = self.pkg().modules.at(d.module as usize).path.as_str() == "std::simd::approx";
        if !is_approx_mod && (self.wsimd.node == NODE_NONE || d.module != self.wsimd.mid) {
            return NONE;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return NONE;
        }
        let c = a.container_of(d.node);
        let sp_name = a.at_const(a.ext_name(d.node)).span;
        let name = self.pkg().source_of(d.module as usize).slice(sp_name.start as usize, sp_name.end as usize);
        // Phase 1: `std::simd::approx` calls (`swizzle`, `min`/`max`, `trunc`) and indexed lane `get`.
        let rty = cb.place(cb.dest_arg(t.dests_start as usize)).ty;
        if is_approx_mod {
            if c != NODE_NONE {
                return NONE;
            }
            if t.args_len == 2 && name == "swizzle" {
                let (is_rs, _rm, _ret, rn, _rlw, _rlsg) = self.simd_info(cm, rty);
                if is_rs && rn > 0 {
                    let o0 = cb.oper_arg(t.args_start as usize);
                    let o1 = cb.oper_arg((t.args_start + 1) as usize);
                    let v0 = self.operand(cb, cm, state, o0, all);
                    let v1 = self.operand(cb, cm, state, o1, all);
                    return self.simd_approx_swizzle_val(cm, pc, v0, cb.operand(o0).ty, v1, cb.operand(o1).ty, rn);
                }
            }
            if t.args_len == 3 && name == "clamp" {
                let (is_rs, rm, ret, rn, _rlw, _rlsg) = self.simd_info(cm, rty);
                let rfw = if is_rs {
                    self.float_w(rm, ret)
                } else {
                    0u16
                };
                if is_rs && rn > 0 && rfw != 0 {
                    let o0 = cb.oper_arg(t.args_start as usize);
                    let o1 = cb.oper_arg((t.args_start + 1) as usize);
                    let o2 = cb.oper_arg((t.args_start + 2) as usize);
                    let vx = self.operand(cb, cm, state, o0, all);
                    let vlo = self.operand(cb, cm, state, o1, all);
                    let vhi = self.operand(cb, cm, state, o2, all);
                    let mn = self.simd_approx_minmax_val(pc, true, vx, vhi, rn, rfw);
                    return self.simd_approx_minmax_val(pc, false, mn, vlo, rn, rfw);
                }
            }
            return NONE;
        }
        if t.args_len > 2 {
            return NONE;
        }
        if c == NODE_NONE {
            if t.args_len == 2 && name == "swizzle_or_zero" {
                let o0 = cb.oper_arg(t.args_start as usize);
                let o1 = cb.oper_arg((t.args_start + 1) as usize);
                let v0 = self.operand(cb, cm, state, o0, all);
                let v1 = self.operand(cb, cm, state, o1, all);
                return self.simd_swizzle_zero_val(cm, pc, v0, cb.operand(o0).ty, v1, cb.operand(o1).ty, rty);
            }
            return NONE;
        }
        if a.at_const(c).kind != NodeKind::NODE_EXTEND {
            return NONE;
        }
        if t.args_len == 2 && name == "get" {
            let o0 = cb.oper_arg(t.args_start as usize);
            let o1 = cb.oper_arg((t.args_start + 1) as usize);
            let t0 = cb.operand(o0).ty;
            let (m0, r0) = self.resolve(cm, t0);
            let y0 = *self.ast_of(m0).type_at(r0);
            let mt = pick(y0.kind == TypeKind::TYPE_REFERENCE, y0.as_data.elem, r0);
            let (is_m, mn) = self.mask_info(m0, mt);
            if is_m {
                let raw0 = self.operand(cb, cm, state, o0, all);
                let mv = if y0.kind == TypeKind::TYPE_REFERENCE {
                    self.deref(state, raw0, m0, mt)
                } else {
                    raw0
                };
                let iv = self.operand(cb, cm, state, o1, all);
                let n_term = if mn > 0 {
                    self.tm.int(wide(mn), self.pw, false)
                } else {
                    self.arr_len_term(m0, mt)
                };
                if n_term != NONE {
                    let nw = self.tm.at(n_term).w;
                    let nsg = self.tm.at(n_term).sg;
                    let ivt = self.tm.at(iv);
                    let in_r = if ivt.w == nw && ivt.sg == nsg && !nsg {
                        self.tm.cmp(T_LT, iv, n_term)
                    } else {
                        let wi = self.key_int(iv);
                        let wn = self.key_int(n_term);
                        if wi != NONE && wn != NONE {
                            self.tm.and(
                                self.tm.cmp(T_LE, self.tm.int(Num::zero(), W_INT, true), wi),
                                self.tm.cmp(T_LT, wi, wn),
                            )
                        } else {
                            NONE
                        }
                    };
                    if in_chain || all || in_r != NONE && self.holds_within(pc, in_r, FACT_STEPS) {
                        return self.sel(mv, iv, W_BOOL, false);
                    }
                }
            }
            return NONE;
        }
        if t.args_len != 1 {
            return NONE;
        }
        // Phase 2: unary SIMD constructors/conversions (`splat`, `from_array`, `low_half`/`high_half`, `widen`, `cast_checked`).
        let oid = cb.oper_arg(t.args_start as usize);
        if name == "splat" {
            let (is_s, _rm, _et, rn, rlw, _rlsg) = self.simd_info(cm, rty);
            if is_s {
                let v = self.operand(cb, cm, state, oid, all);
                if rn > 0 {
                    let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                    for _i in 0..rn {
                        lanes.push(v);
                    }
                    return self.tm.pool(T_AGG, &lanes, Num::zero());
                }
                if rn == 0 {
                    let mut xs = self.take_u32();
                    xs.push(v);
                    let r = self.tm.call(ARR_REP_KEY, &xs, W_OTHER, false);
                    self.put_u32(xs);
                    return r;
                }
            }
            let (is_m, mn) = self.mask_info(cm, rty);
            if is_m {
                let v = self.operand(cb, cm, state, oid, all);
                if mn > 0 {
                    let mut lanes = Vector::<u32>::with_capacity(mn as usize);
                    for _i in 0..mn {
                        lanes.push(v);
                    }
                    return self.tm.pool(T_AGG, &lanes, Num::zero());
                }
                let mut xs = self.take_u32();
                xs.push(v);
                let r = self.tm.call(ARR_REP_KEY, &xs, W_OTHER, false);
                self.put_u32(xs);
                return r;
            }
            return NONE;
        }
        if name == "from_array" || name == "to_array" {
            return self.operand(cb, cm, state, oid, all);
        }
        if name == "low_half" || name == "high_half" {
            let (is_s, _rm, _et, rn, rlw, rlsg) = self.simd_info(cm, rty);
            if is_s && rn > 0 {
                let v = self.operand(cb, cm, state, oid, all);
                let off = pick(name == "high_half", rn, 0u32);
                let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                for i in 0..rn {
                    lanes.push(self.simd_lane(v, off + i, rlw, rlsg));
                }
                return self.tm.pool(T_AGG, &lanes, Num::zero());
            }
            return NONE;
        }
        if name == "widen" {
            let (is_s, rsm, rset, rn, rlw, rlsg) = self.simd_info(cm, rty);
            let (is_a, am, aset, an, alw, alsg) = self.simd_info(cm, cb.operand(oid).ty);
            if is_s && is_a && rn > 0 && an == rn && rlw > W_BOOL && !exact_w(rlw) && rlw != W_OTHER && alw > W_BOOL && !exact_w(
                alw,
            ) && alw != W_OTHER && self.float_w(rsm, rset) == 0 && self.float_w(am, aset) == 0 {
                let v = self.operand(cb, cm, state, oid, all);
                let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                for i in 0..rn {
                    let ai = self.simd_lane(v, i, alw, alsg);
                    lanes.push(self.tm.unary(T_CAST, ai, rlw, rlsg));
                }
                return self.tm.pool(T_AGG, &lanes, Num::zero());
            }
            return NONE;
        }
        if name == "cast_checked" && self.is_tuple_ty(cm, rty) {
            let (m1, t1) = self.resolve(cm, rty);
            let it = *self.ast_of(m1).instance(self.ast_of(m1).type_at(t1).as_data.inst);
            if it.n == 2 {
                let v = self.operand(cb, cm, state, oid, all);
                let xty = cb.operand(oid).ty;
                let dty = it.args[0];
                let cv = self.simd_cast_val(cm, pc, v, xty, m1, dty, false, NONE, false, OVF_KEEP, 0, t.span);
                let ch = self.simd_cast_changed_val(cm, v, xty, m1, dty);
                if cv != NONE && ch != NONE {
                    let mut pair = Vector::<u32>::with_capacity(2);
                    pair.push(cv);
                    pair.push(ch);
                    return self.tm.pool(T_AGG, &pair, Num::zero());
                }
            }
            return NONE;
        }
        // Phase 3: bitcast, IEEE-754 lane classifiers (`is_nan`/`is_infinite`/`is_finite`), and mask bit/reduction ops.
        if name == "bitcast" {
            let v = self.operand(cb, cm, state, oid, all);
            return self.simd_bitcast_val(cm, pc, v, cb.operand(oid).ty, rty);
        }
        if name == "is_nan" || name == "is_infinite" || name == "is_finite" {
            let fc = if name == "is_nan" {
                FC_NAN
            } else if name == "is_infinite" {
                FC_INF
            } else {
                FC_FINITE
            };
            let v = self.operand(cb, cm, state, oid, all);
            return self.simd_fclass_val(cm, fc, v, cb.operand(oid).ty);
        }
        if name == "to_bits" {
            let (is_m, mn) = self.mask_info(cm, cb.operand(oid).ty);
            if is_m {
                let v = self.operand(cb, cm, state, oid, all);
                if mn > 0 && mn <= 64 {
                    return self.simd_mask_to_bits(mn, v, 64, false);
                }
                if mn == 0 {
                    let mut xs = self.take_u32();
                    xs.push(v);
                    let r = self.tm.call(skey_mix(MASK_BITS_KEY, 0u64), &xs, 64, false);
                    self.put_u32(xs);
                    let nt = self.arr_len_term(cm, cb.operand(oid).ty);
                    if nt != NONE {
                        self.mask_bits_init(pc, v, r, nt);
                    }
                    return r;
                }
            }
            return NONE;
        }
        if name == "from_bits_truncate" {
            let (is_m, mn) = self.mask_info(cm, rty);
            if is_m {
                let v = self.operand(cb, cm, state, oid, all);
                if self.tm.is_int(v) {
                    return self.simd_bits_to_mask(mn, v);
                }
            }
            return NONE;
        }
        if name == "any" || name == "all" || name == "none" {
            let (is_m, mn) = self.mask_info(cm, cb.operand(oid).ty);
            if is_m {
                let v = self.operand(cb, cm, state, oid, all);
                if mn > 0 && mn <= 64 {
                    let is_all = name == "all";
                    let mut acc = self.simd_lane(v, 0, W_BOOL, false);
                    for i in 1..mn {
                        let mi = self.simd_lane(v, i, W_BOOL, false);
                        acc = pick(is_all, self.tm.and(acc, mi), self.tm.or(acc, mi));
                    }
                    return pick(name == "none", self.tm.not(acc), acc);
                }
                let vx = self.tm.at(v);
                if vx.op == T_CALL && vx.b == 1 && self.tm.num(&vx) == u64_val(ARR_REP_KEY) {
                    let b = self.tm.args[vx.a as usize];
                    if self.tm.at(b).w == W_BOOL {
                        return pick(name == "none", self.tm.not(b), b);
                    }
                }
            }
            return NONE;
        }
        return NONE;
    }

    pub(module) fn note_simd_float_facts(
        self: &mut Self,
        cm: ModuleId,
        ty: TypeId,
        tag: u32,
        idx: u32,
        pc: &Vector<u32>,
        x: u32,
    ) {
        if self.facts_only || idx >= 0x00FFFFFF || x == NONE {
            return;
        }
        let (is_s, sm, set, sn, _lw, _lsg) = self.simd_info(cm, ty);
        if !is_s || sn == 0 || sn > 64 {
            return;
        }
        let fw = self.float_w(sm, set);
        if fw != 32 && fw != 64 {
            return;
        }
        let fd = host_fd(fw);
        let mut all_finite = true;
        for i in 0..sn {
            let li = self.simd_lane(x, i, fw, false);
            let f = self.float_class(FC_FINITE, li, fw, fd);
            if !self.fact_holds(pc, f, FACT_STEPS, false) {
                all_finite = false;
                break;
            }
        }
        self.note_proved(true, tag | ir::FF_FINITE << 24 | idx, all_finite);
        let mut all_nonnan = all_finite;
        if !all_nonnan {
            all_nonnan = true;
            for i in 0..sn {
                let li = self.simd_lane(x, i, fw, false);
                let f = self.tm.not(self.float_class(FC_NAN, li, fw, fd));
                if !self.fact_holds(pc, f, FACT_STEPS, false) {
                    all_nonnan = false;
                    break;
                }
            }
        }
        self.note_proved(true, tag | ir::FF_NONNAN << 24 | idx, all_nonnan);
        let zero = self.tm.int(Num::zero(), fw, false);
        let mut all_nonneg = true;
        for i in 0..sn {
            let li = self.simd_lane(x, i, fw, false);
            let f = self.tm.fcmp(T_FLE, zero, li, fd);
            if !self.fact_holds(pc, f, FACT_STEPS, false) {
                all_nonneg = false;
                break;
            }
        }
        self.note_proved(true, tag | ir::FF_NONNEG << 24 | idx, all_nonneg);
        let (sb, _mg) = Terms::fsign_num(fw);
        let neg0 = self.tm.int(sb, fw, false);
        let mut all_noneg0 = true;
        for i in 0..sn {
            let li = self.simd_lane(x, i, fw, false);
            let f = self.tm.cmp(T_NE, li, neg0);
            if !self.fact_holds(pc, f, FACT_STEPS, false) {
                all_noneg0 = false;
                break;
            }
        }
        self.note_proved(true, tag | ir::FF_NONEG0 << 24 | idx, all_noneg0);
    }
}
