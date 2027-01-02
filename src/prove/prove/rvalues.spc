// Scalar and floating-point rvalue/statement symbolic lowering (`rvalue`, `float_binary`,
// `checked`, `switch_edges`), wide-integer laws, soft-float helpers, and `Secret` ops.
import prove::prove::core as *;
import prove::terms as *;
import prove::path_facts as *;
import prove::solver as *;
import ast::ast as *;
import lexer::token as tok;
import lexer::token_type as tt;
import ir::core as ir;
import ir::cpu_features as cf;
import ir::facts as fx;
import ir::layout as lay;
import build_system::manifest as bman;
import utils::diag_codes as dc;
import typechecker::render as rnd;
import prove::prove::types as *;
import prove::prove::invariants as *;
import prove::prove::vc as *;
import prove::prove::quant as *;
import prove::prove::unfold as *;
import prove::prove::places as *;
import prove::prove::footprint as *;
import prove::prove::claims as *;
import prove::prove::raw_mem as *;
import prove::prove::simd as *;
import prove::prove::arith as *;
import prove::prove::seq_dict as *;
import prove::prove::calls as *;

extend Prover {
    // Over-approximate build fast-math flags (`-ffinite-math-only`, `-fno-signed-zeros`,
    // `-ffp-contract=fast`, reassociation) so every optimizer rewrite remains covered by the proof.
    pub(module) fn float_binary(self: &mut Self, cb: &ir::CoreBody, op: u8, x: u32, y: u32, fw: u16, w: u16, sg: bool) u32 {
        let fd = host_fd(fw);
        if op == tt::TokenType::Plus as u8 || op == tt::TokenType::Minus as u8 {
            let y2 = if op == tt::TokenType::Minus as u8 {
                self.tm.fneg(y, fw)
            } else {
                y
            };
            let r0 = self.fsum(x, y2, fw, fd);
            let r = self.reassoc(cb, T_FADD, r0, x, y2, fw, fd);
            let e = self.tm.farith(T_FADD, x, y2, fw, fd);
            self.tm.set_shape(r, e);
            return r;
        }
        if op == tt::TokenType::Star as u8 {
            let e = self.tm.farith(T_FMUL, x, y, fw, fd);
            let v = self.finite_only(e, x, y, true, fw, fd);
            let r0 = if (self.fmath() & bman::CG_FINITE_MATH) != 0 {
                self.zero_sign(v, fw, fd)
            } else {
                v
            };
            let r = self.reassoc(cb, T_FMUL, r0, x, y, fw, fd);
            self.tm.set_shape(r, e);
            return r;
        }
        if op == tt::TokenType::Slash as u8 {
            let r = self.fquot(x, y, fw, fd);
            let e = self.tm.farith(T_FDIV, x, y, fw, fd);
            self.tm.set_shape(r, e);
            return r;
        }
        if op == tt::TokenType::Percent as u8 {
            return self.tm.farith(T_FREM, x, y, fw, fd);
        }
        if op == tt::TokenType::LessThan as u8 || op == tt::TokenType::LessThanEqual as u8 || op == tt::TokenType::GreaterThan as u8 || op == tt::TokenType::GreaterThanEqual as u8 {
            let less = op == tt::TokenType::LessThan as u8 || op == tt::TokenType::LessThanEqual as u8;
            let strict = op == tt::TokenType::LessThan as u8 || op == tt::TokenType::GreaterThan as u8;
            let (a, b) = pick(less, (x, y), (y, x));
            let c = self.tm.fcmp(pick(strict, T_FLT, T_FLE), a, b, fd);
            if (self.fmath() & bman::CG_FINITE_MATH) == 0 {
                return c;
            }
            let na = self.float_class(FC_NAN, a, fw, fd);
            let nb = self.float_class(FC_NAN, b, fw, fd);
            let nn = self.tm.or(na, nb);
            let ok = self.tm.not(nn);
            return self.known_if(ok, c);
        }
        if op == tt::TokenType::EqualEqual as u8 || op == tt::TokenType::BangEqual as u8 {
            let e = self.tm.fcmp(T_FEQ, x, y, fd);
            return if op == tt::TokenType::EqualEqual as u8 {
                e
            } else {
                self.tm.not(e)
            };
        }
        return self.tm.var(w, sg);
    }

    fn known_if(self: &mut Self, c: u32, e: u32) u32 {
        if self.tm.is_true(c) {
            return e;
        }
        let x = self.tm.at(e);
        let u = self.tm.var(x.w, x.sg);
        if x.w == W_BOOL {
            let k = self.tm.and(c, e);
            let nc = self.tm.not(c);
            let o = self.tm.and(nc, u);
            return self.tm.or(k, o);
        }
        return self.tm.choose(c, e, u, x.w);
    }

    fn finite_only(self: &mut Self, e: u32, x: u32, y: u32, mul: bool, fw: u16, fd: u64) u32 {
        let both = bman::CG_FINITE_MATH | bman::CG_NO_SIGNED_ZEROS;
        if (self.fmath() & both) != both {
            return e;
        }
        let fx = self.float_class(FC_FINITE, x, fw, fd);
        let fy = self.float_class(FC_FINITE, y, fw, fd);
        let ok = if mul {
            let zx = self.float_class(FC_ZERO, x, fw, fd);
            let zy = self.float_class(FC_ZERO, y, fw, fd);
            let nzy = self.tm.not(zy);
            let nzx = self.tm.not(zx);
            let ox = self.tm.or(fx, nzy);
            let oy = self.tm.or(fy, nzx);
            self.tm.and(ox, oy)
        } else {
            self.tm.or(fx, fy)
        };
        return self.known_if(ok, e);
    }

    fn zero_sign(self: &mut Self, x: u32, fw: u16, fd: u64) u32 {
        if (self.fmath() & bman::CG_NO_SIGNED_ZEROS) == 0 {
            return x;
        }
        let zero = self.tm.int(Num::zero(), fw, false);
        let zx = self.tm.fcmp(T_FEQ, x, zero, fd);
        if self.tm.is_false(zx) {
            return x;
        }
        let (sb, _mg) = Terms::fsign_num(fw);
        let u = self.tm.var(fw, false);
        let m = self.tm.int(sb, fw, false);
        let z = self.tm.arith(T_BAND, u, m, fw, false);
        return self.tm.choose(zx, z, x, fw);
    }

    fn fquot(self: &mut Self, x: u32, y: u32, fw: u16, fd: u64) u32 {
        let e = self.tm.farith(T_FDIV, x, y, fw, fd);
        let mut r = e;
        if (self.fmath() & bman::CG_RECIP_MATH) != 0 {
            let one = self.tm.int(u64_val(pick(fw == 32, 1.0f32.to_bits(), 1.0f64.to_bits())), fw, false);
            let rc = self.tm.farith(T_FDIV, one, y, fw, fd);
            let alt = self.tm.farith(T_FMUL, x, rc, fw, fd);
            let b = self.tm.var(W_BOOL, false);
            r = self.tm.choose(b, e, alt, fw);
        }
        return r;
    }

    fn fsum(self: &mut Self, x: u32, y: u32, fw: u16, fd: u64) u32 {
        let e = self.tm.farith(T_FADD, x, y, fw, fd);
        let mut r = e;
        if (self.fmath() & bman::CG_FP_CONTRACT) != 0 {
            let mut alt = NONE;
            for side in 0..2 {
                let (p, o) = pick(side == 0, (x, y), (y, x));
                if self.may_fuse(p) {
                    let f = self.fused(p, o, fw, fd);
                    alt = if alt == NONE {
                        f
                    } else {
                        let b = self.tm.var(W_BOOL, false);
                        self.tm.choose(b, alt, f, fw)
                    };
                }
            }
            if alt != NONE {
                let b = self.tm.var(W_BOOL, false);
                r = self.tm.choose(b, e, alt, fw);
            }
        }
        let v = self.finite_only(r, x, y, false, fw, fd);
        return self.zero_sign(v, fw, fd);
    }

    fn reassoc(self: &mut Self, cb: &ir::CoreBody, op: u8, r: u32, x: u32, y: u32, fw: u16, fd: u64) u32 {
        if self.float_sums_exact(cb) {
            return r;
        }
        let mut alt = NONE;
        for side in 0..2 {
            let (p, o) = pick(side == 0, (x, y), (y, x));
            if self.may_chain(op, p) {
                let f = self.chained(op, p, o, fw, fd);
                alt = if alt == NONE {
                    f
                } else {
                    let b = self.tm.var(W_BOOL, false);
                    self.tm.choose(b, alt, f, fw)
                };
            }
        }
        if alt == NONE {
            return r;
        }
        let b = self.tm.var(W_BOOL, false);
        return self.tm.choose(b, r, alt, fw);
    }

    fn may_chain(self: &Self, op: u8, p0: u32) bool {
        let p = self.tm.shape(p0);
        let t = self.tm.at(p);
        if t.op == T_BXOR {
            return self.may_chain(op, t.a) || self.may_chain(op, t.b);
        }
        return t.op == op || self.tm.is_choice(p) || t.op != T_INT && !float_op(t.op) && t.op != T_BAND && t.op != T_BOR;
    }

    fn chained(self: &mut Self, op: u8, p: u32, o: u32, fw: u16, fd: u64) u32 {
        let e = self.tm.farith(op, p, o, fw, fd);
        let zero = self.tm.int(Num::zero(), fw, false);
        let u = self.tm.var(fw, false);
        let mut ok = if op == T_FADD {
            self.sum_kept(p, o, fw, fd)
        } else {
            let fp = self.float_class(FC_FINITE, p, fw, fd);
            let fo = self.float_class(FC_FINITE, o, fw, fd);
            self.tm.and(fp, fo)
        };
        let keeps = if op == T_FADD {
            let up = self.tm.fcmp(T_FLE, zero, o, fd);
            let dn = self.tm.fcmp(T_FLE, o, zero, fd);
            let ge = self.tm.fcmp(T_FLE, p, u, fd);
            let le = self.tm.fcmp(T_FLE, u, p, fd);
            let nup = self.tm.not(up);
            let ndn = self.tm.not(dn);
            let c1 = self.tm.or(nup, ge);
            let c2 = self.tm.or(ndn, le);
            self.tm.and(c1, c2)
        } else {
            let pz = self.float_class(FC_ZERO, p, fw, fd);
            let npz = self.tm.not(pz);
            ok = self.tm.and(ok, npz);
            let one = self.tm.int(u64_val(pick(fw == 32, 1.0f32.to_bits(), 1.0f64.to_bits())), fw, false);
            let ma = self.tm.fabs(o, fw);
            let mp = self.tm.fabs(p, fw);
            let mu = self.tm.fabs(u, fw);
            let big = self.tm.fcmp(T_FLE, one, ma, fd);
            let small = self.tm.fcmp(T_FLE, ma, one, fd);
            let ge = self.tm.fcmp(T_FLE, mp, mu, fd);
            let le = self.tm.fcmp(T_FLE, mu, mp, fd);
            let nbig = self.tm.not(big);
            let nsmall = self.tm.not(small);
            let c1 = self.tm.or(nbig, ge);
            let c2 = self.tm.or(nsmall, le);
            let sp = self.float_class(FC_NEG, p, fw, fd);
            let so = self.float_class(FC_NEG, o, fw, fd);
            let su = self.float_class(FC_NEG, u, fw, fd);
            let sx = self.tm.cmp(T_NE, sp, so);
            let sign = self.tm.cmp(T_EQ, su, sx);
            let c12 = self.tm.and(c1, c2);
            self.tm.and(c12, sign)
        };
        let nok = self.tm.not(ok);
        let take = self.tm.or(nok, keeps);
        return self.tm.choose(take, u, e, fw);
    }

    fn sum_kept(self: &mut Self, p: u32, o: u32, fw: u16, fd: u64) u32 {
        let zero = self.tm.int(Num::zero(), fw, false);
        let inf = pick(fw == 32, 0x7F800000u64, 0x7FF0000000000000u64);
        let pinf = self.tm.int(u64_val(inf), fw, false);
        let ninf = self.tm.int(u64_val(inf | fsign(fw)), fw, false);
        let ip = self.tm.cmp(T_EQ, p, pinf);
        let in0 = self.tm.cmp(T_EQ, p, ninf);
        let olt = self.tm.fcmp(T_FLT, o, zero, fd);
        let ogt = self.tm.fcmp(T_FLT, zero, o, fd);
        let b1 = self.tm.and(ip, olt);
        let b2 = self.tm.and(in0, ogt);
        let bad = self.tm.or(b1, b2);
        let np = self.float_class(FC_NAN, p, fw, fd);
        let bad2 = self.tm.or(bad, np);
        return self.tm.not(bad2);
    }

    fn may_fuse(self: &Self, p0: u32) bool {
        let p = self.tm.shape(p0);
        let t = self.tm.at(p);
        if t.op == T_BXOR {
            return self.may_fuse(t.a) || self.may_fuse(t.b);
        }
        return t.op == T_FMUL || self.tm.is_choice(p) || t.op != T_INT && !float_op(t.op) && t.op != T_BAND && t.op != T_BOR;
    }

    fn fused(self: &mut Self, p: u32, o: u32, fw: u16, fd: u64) u32 {
        let t = self.tm.at(self.tm.shape(p));
        let mut xs = Vector::<u32>::with_capacity(3);
        let (ta, tb) = if t.op == T_BXOR {
            (self.tm.shape(t.a), self.tm.shape(t.b))
        } else {
            (NONE, NONE)
        };
        if t.op == T_FMUL {
            xs.push(t.a);
            xs.push(t.b);
        } else if t.op == T_BXOR && (self.tm.at(ta).op == T_FMUL || self.tm.at(tb).op == T_FMUL) {
            let m = self.tm.at(pick(self.tm.at(ta).op == T_FMUL, ta, tb));
            xs.push(self.tm.fneg(m.a, fw));
            xs.push(m.b);
        }
        if xs.len() == 2 {
            xs.push(o);
            return self.tm.ffma(&xs, fw, fd);
        }
        let lo = self.tm.fmid(p, o, false, fw, fd);
        let hi = self.tm.fmid(p, o, true, fw, fd);
        let no = self.float_class(FC_NAN, o, fw, fd);
        let nno = self.tm.not(no);
        let kept = self.sum_kept(p, o, fw, fd);
        let ok = self.tm.and(kept, nno);
        let u = self.tm.var(fw, false);
        let l = self.tm.fcmp(T_FLE, lo, u, fd);
        let h = self.tm.fcmp(T_FLE, u, hi, fd);
        let inside = self.tm.and(l, h);
        let nok = self.tm.not(ok);
        let take = self.tm.or(nok, inside);
        return self.tm.choose(take, u, lo, fw);
    }

    fn float_cast(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        pc: &mut Vector<u32>,
        rv: &ir::Rvalue,
        x: u32,
        w: u16,
        sg: bool,
        ovf: u8,
        key: u64,
        sp: tok::Span,
    ) u32 {
        let sf = self.float_w(cm, cb.operand(rv.a).ty);
        let tf = self.float_w(cm, rv.target);
        let xs = self.tm.at(x);
        if sf != 0 && tf != 0 {
            return self.tm.fconv(T_FCVT, x, tf, false, host_fd(tf) | host_fd(sf) << 32);
        }
        if tf != 0 {
            return if xs.w > W_BOOL && xs.w <= 64 {
                self.tm.fconv(T_ITOF, x, tf, false, host_fd(tf))
            } else {
                self.tm.var(w, sg)
            };
        }
        if w <= W_BOOL || w > 64 {
            return self.tm.var(w, sg);
        }
        let sfd = host_fd(sf);
        let v = self.tm.fconv(T_FTOI, x, w, sg, sfd);
        if rv.b == ir::CAST_UNCHECKED as u32 {
            let fits = self.float_fits_int(x, sf, w, sg);
            if ovf != OVF_EXACT && ovf != OVF_PATH {
                self.oblige(
                    pc,
                    fits,
                    key,
                    sp,
                    format("cannot prove that this value is not NaN and that its truncation fits the integer type"),
                    String::from_str("'to_int_unchecked' of NaN or of a value outside the type is undefined"),
                );
            }
            pc.push(fits);
        }
        return v;
    }

    pub(module) fn float_fits_int(self: &mut Self, x: u32, sf: u16, w: u16, sg: bool) u32 {
        let sfd = host_fd(sf);
        let nn = self.tm.fcmp(T_FEQ, x, x, sfd);
        let top = self.float_pow2(w as i64 - sg as i64, false, false, sf);
        let below = self.tm.fcmp(T_FLT, x, top, sfd);
        let k = pick(sg, w as i64 - 1, 0i64);
        let above = if sg && k > pick(sf == 32, 23i64, 52i64) {
            let lo = self.float_pow2(k, false, true, sf);
            self.tm.fcmp(T_FLE, lo, x, sfd)
        } else {
            let lo1 = self.float_pow2(k, sg, true, sf);
            self.tm.fcmp(T_FLT, lo1, x, sfd)
        };
        let r0 = self.tm.and(nn, below);
        return self.tm.and(r0, above);
    }

    fn float_pow2(self: &mut Self, k: i64, one: bool, neg: bool, fw: u16) u32 {
        let (bias, m) = pick(fw == 32, (127i64, 23i64), (1023i64, 52i64));
        let frac = if one {
            1u64 << (m - k) as u64
        } else {
            0u64
        };
        let bits = (k + bias) as u64 << m as u64 | frac | pick(neg, fsign(fw), 0u64);
        return self.tm.int(u64_val(bits), fw, false);
    }

    pub(module) fn checked(
        self: &mut Self,
        exact: u32,
        pc: &mut Vector<u32>,
        ovf: u8,
        key: u64,
        sp: tok::Span,
        fact_rid: u32,
    ) u32 {
        let ex0 = self.tm.at(exact);
        if !exact_w(ex0.w) && ex0.w > W_BOOL {
            if let Some((elo, ehi)) = self.lin_bounds(exact) {
                let (rlo, rhi) = Terms::range(ex0.w, ex0.sg);
                if rlo <= elo && ehi <= rhi {
                    if fact_rid != NONE {
                        self.note_proved(true, fact_rid, true);
                    }
                    return exact;
                }
            }
        }
        let fits = self.tm.in_range(exact);
        if self.tm.is_true(fits) {
            if fact_rid != NONE {
                self.note_proved(true, fact_rid, true);
            }
            return exact;
        }
        if ovf == OVF_EXACT {
            return exact;
        }
        if ovf == OVF_PATH {
            self.def_guard = true;
            pc.push(fits);
            return exact;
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
                if fact_rid != NONE {
                    self.note_proved(true, fact_rid, true);
                }
                return exact;
            }
            self.oblige_str(pc, fits, key, sp, "cannot prove that this operation does not overflow", "");
            if fact_rid != NONE {
                self.note_proved(true, fact_rid, !ex && self.ob_proved);
            }
            if !ex {
                return exact;
            }
        } else if fact_rid != NONE {
            self.note_check(true, fact_rid, pc, fits);
        }
        let x = self.tm.at(exact);
        let r = self.tm.var(x.w, x.sg);
        let nf = self.tm.not(fits);
        let eq = self.tm.cmp(T_EQ, r, exact);
        pc.push(self.tm.or(nf, eq));
        return r;
    }

    pub(module) fn rvalue(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pc: &mut Vector<u32>,
        rid: u32,
        all: bool,
        ovf: u8,
        key: u64,
        sp: tok::Span,
    ) u32 {
        let r = self.rvalue_in(cb, cm, state, pc, rid, all, ovf, key, sp);
        if cb.rvalue(rid).kind == ir::RV_ADDR && r != NONE && self.tm.at(r).w == W_OTHER && !self.tflag(r, TF_PTRD) {
            self.tflag_set(r, TF_PTRD);
            let nl = self.null_ptr();
            let f = self.tm.cmp(T_NE, r, nl);
            self.anchor(r, f);
        }
        return r;
    }

    // Symbolically evaluates Core IR rvalue `rid` under `state`/`pc`, discharging arithmetic overflow,
    // div-by-zero, shift-range, cast-narrowing, and pointer/SIMD safety proof obligations according to `ovf`.
    // Returns the resulting `Terms` ID, or `NONE` for unmodeled values (caller havocs destination).
    fn rvalue_in(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pc: &mut Vector<u32>,
        rid: u32,
        all: bool,
        ovf: u8,
        key: u64,
        sp: tok::Span,
    ) u32 {
        // Phase 1: discriminants, direct uses (`RV_USE`), and escape tracking for address/ref/closure formation.
        let rv = cb.rvalue(rid);
        let (w, sg) = self.ty_of(cm, rv.target);
        if rv.kind == ir::RV_DISCRIMINANT && w > W_BOOL && w <= 64 {
            let x = self.read_place(cb, cm, state, rv.a, all);
            let xt = self.tm.at(x);
            if xt.op == T_AGG && xt.k_ix != 0 {
                let (dm, dn) = self.decl_of(cm, cb.place(rv.a).ty);
                let vi = (self.tm.num(&xt) - Num::one()).to_i64();
                let mut tag = vi;
                let mut neg = false;
                if dn != NODE_NONE && (!self.enum_explicit_cached(dm, dn) || lay::variant_tag(
                    self.pkg(),
                    dm,
                    dn,
                    vi,
                    &mut tag,
                    &mut neg,
                )) {
                    return self.tm.int(wide(tag), w, sg);
                }
            }
            let xl = self.tm.at(x);
            let tx = if xl.op == T_LOAD && self.sref.contains(&xl.a) {
                let f = self.tm.boolean(false);
                self.tm.make_kix(T_LOAD, xl.a, f, xl.w, xl.sg, xl.k_ix)
            } else {
                x
            };
            let t = self.tm.make0(T_TAG, tx, 0, w, sg);
            let (dm, dn) = self.decl_of(cm, cb.place(rv.a).ty);
            if self.vleaf.contains_key(&x) {
                self.variant_facts(x, t, NONE, 0, dm, dn);
            }
            if dn != NODE_NONE && self.pkg().modules.at(dm as usize).has_ast && self.ast_of(dm).at_const(dn).kind == NodeKind::NODE_ENUM && !self.enum_explicit_cached(
                dm,
                dn,
            ) {
                let n = self.ast_of(dm).ext(dn).aggregate.members.len;
                let z = self.tm.int(Num::zero(), w, sg);
                let hi = self.tm.int(wide(n), w, sg);
                let lo = self.tm.cmp(T_LE, z, t);
                let up = self.tm.cmp(T_LT, t, hi);
                let f = self.tm.and(lo, up);
                self.anchor(t, f);
            }
            return t;
        }
        if rv.kind == ir::RV_USE {
            let x = self.operand(cb, cm, state, rv.a, all);
            let op = cb.operand(rv.a);
            if rv.b == 2 && op.kind != ir::OP_CONST {
                self.write_place(cb, cm, state, op.data, NONE, all);
            }
            let n = self.array_len(cm, op.ty);
            if rv.b == 1 && n >= 0 {
                return self.tm.make_k(T_VIEW, x, 0, W_OTHER, false, wide(n));
            }
            if rv.b != 0 {
                let l = if op.kind == ir::OP_CONST {
                    self.arr_len_term(cm, op.ty)
                } else {
                    self.arr_len_place(cb, cm, op.data)
                };
                if l != NONE {
                    let sv = self.array_view(state, pc, x, l, rv.b == 2);
                    if rv.b == 2 && op.kind != ir::OP_CONST {
                        self.links.push(op.data as u64 << 32 | sv as u64);
                    }
                    return sv;
                }
            }
            let own = !all && cb as *const ir::CoreBody == self.b;
            if own && self.facts_on && !self.cost_on && !self.in_ghost && self.chain_depth == 0 && rv.b == 0 && rid < 0x00FFFFFF {
                let fw = self.float_w(cm, rv.target);
                if fw != 0 && x != NONE {
                    self.note_float_facts(ir::FACT_FLOAT_RV, rid, pc, x, fw);
                } else if x != NONE {
                    self.note_simd_float_facts(cm, rv.target, ir::FACT_FLOAT_RV, rid, pc, x);
                }
            }
            return x;
        }
        if !all && (rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_SLICE) {
            let p = cb.place(rv.a);
            self.static_ref(cb, pc, &p, sp);
            let mut rd = NONE;
            if self.omi_lend && rv.kind == ir::RV_REF && rv.b != 0 {
                for j in 0..p.proj_len {
                    if cb.proj(p.proj_start + j).kind == ir::PJ_DEREF && self.raw_ptr_ty(
                        cm,
                        self.proj_base_ty(cb, &p, j),
                    ) {
                        rd = j;
                    }
                }
            }
            if rd != NONE {
                let q = self.read_prefix(cb, cm, state, &p, rd, false);
                let g = self.own_cover(q, cm, cb.proj(p.proj_start + rd).ty);
                self.oblige(
                    pc,
                    g,
                    OB_TYPE_INV << 56 | INV_SUB_OMI_BORROW << INV_SUB_SHIFT | sp.start as u64,
                    sp,
                    String::from_str(
                        "cannot prove that this mutable borrow lies outside the blocks a shared parameter lends",
                    ),
                    String::from_str("a shared parameter's invariant reads the memory of its blocks"),
                );
            }
        }
        let rpl = if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_SLICE {
            cb.place(rv.a)
        } else {
            ir::Place { base: 0, proj_start: 0, proj_len: 0, ty: TYPE_NONE }
        };
        let lent = !all && rv.kind == ir::RV_REF && (rv.b != 0 && member_place(cb, &rpl) && self.dest_tmp != NONE && self.scoped[self.dest_tmp as usize] || self.in_vborrow);
        let lazy = rv.kind == ir::RV_REF && self.dest_tmp != NONE && self.lazy[self.dest_tmp as usize];
        let ghost_ro = !all && rv.kind == ir::RV_REF && rv.b == 0 && self.dest_tmp != NONE && self.ghost_tmp[self.dest_tmp as usize];
        let ro = ghost_ro || !all && rv.kind == ir::RV_REF && rv.b == 0 && !self.ptr_cast && (self.cell_free_of(
            cm,
            rpl.ty,
            NODE_NONE,
        ) || self.dest_tmp != NONE && self.cell_tmp[self.dest_tmp as usize]);
        if !all && !lent && !lazy && !ro && (rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_SLICE) && !self.owned_elem(
            cb,
            &rpl,
        ) {
            self.borrow_reach(cb, cm, state, &rpl);
        }
        if !all && rv.kind == ir::RV_CAST {
            let x = self.operand(cb, cm, state, rv.a, all);
            self.leak(x);
        }
        if !all && rv.kind == ir::RV_CLOSURE {
            for j in rv.a..rv.a + rv.b {
                let op = cb.operand(cb.oper_arg(j as usize));
                if op.kind != ir::OP_CONST {
                    self.escape(cb.place(op.data).base);
                }
            }
        }
        if rv.kind == ir::RV_SLICE && !all {
            return self.slice_of(cb, cm, state, pc, &rv);
        }
        // Phase 2: pointer/reference/slice construction (`RV_ADDR`, `RV_REF`, `RV_SLICE`).
        if rv.kind == ir::RV_ADDR {
            let p = cb.place(rv.a);
            let pr = self.place_ref_in(cb, cm, state, &p, all);
            if pr != NONE {
                return pr;
            }
            let vp = self.shared_elem_addr(cb, cm, state, &p, all);
            if vp != NONE {
                return vp;
            }
            let ma = self.maddr_of(cb, cm, state, &p, all);
            if ma != NONE {
                return ma;
            }
            if rv.b == 0 && (self.in_ghost || self.ghost_blk || self.chain_depth > 0) {
                let v = self.read_place(cb, cm, state, rv.a, all);
                return self.tm.unary(T_REF, v, W_OTHER, false);
            }
        }
        if rv.kind == ir::RV_REF && rv.b == 0 && (self.in_ghost || self.ghost_blk || self.chain_depth > 0) {
            let v = self.read_place(cb, cm, state, rv.a, all);
            return self.tm.unary(T_REF, v, W_OTHER, false);
        }
        if rv.kind == ir::RV_REF {
            let p = cb.place(rv.a);
            if rv.b != 0 {
                let ma = self.maddr_of(cb, cm, state, &p, all);
                if ma != NONE {
                    return ma;
                }
            }
            let own = all && self.def_walk && rv.b != 0;
            if own && p.proj_len == 1 && cb.proj(p.proj_start).kind == ir::PJ_DEREF && self.byval.contains(&p.base) {
                return self.tm.make0(T_MREF, p.base, 1, W_OTHER, false);
            }
            if p.proj_len == 0 && (all || self.tracked[p.base as usize]) {
                let v = self.local_val(cb, cm, state, p.base);
                if rv.b != 0 {
                    return self.tm.make(
                        Term { a: p.base, b: pick(own, 1u32, 0u32), k_ix: 0, w: W_OTHER, op: T_MREF, sg: false },
                    );
                }
                if !self.ptr_cast && (self.frozen(cm, cb.local(p.base).ty) || self.container(cm, cb.local(p.base).ty)) {
                    return self.tm.unary(T_REF, v, W_OTHER, false);
                }
            }
            if rv.b == 0 && p.proj_len != 0 && !self.ptr_cast && (all || self.tracked[p.base as usize]) && self.frozen(
                cm,
                cb.local(p.base).ty,
            ) {
                let mut direct = true;
                for j in 0..p.proj_len {
                    direct = direct && cb.proj(p.proj_start + j).kind != ir::PJ_DEREF;
                }
                if direct {
                    let v = self.read_place(cb, cm, state, rv.a, all);
                    return self.tm.unary(T_REF, v, W_OTHER, false);
                }
            }
            if rv.b == 0 && p.proj_len >= 2 && cb.proj(p.proj_start).kind == ir::PJ_DEREF && !self.ptr_cast && (all || self.tracked[p.base as usize]) && !self.has_deref(
                cb,
                &p,
                1,
            ) {
                let v0 = self.local_val(cb, cm, state, p.base);
                if v0 != NONE && self.tm.at(v0).op == T_REF && self.frozen(cm, cb.proj(p.proj_start).ty) {
                    let v = self.read_place(cb, cm, state, rv.a, all);
                    return self.tm.unary(T_REF, v, W_OTHER, false);
                }
            }
            if rv.b == 0 && p.proj_len == 1 && cb.proj(p.proj_start).kind == ir::PJ_DEREF && (all || self.tracked[p.base as usize]) {
                let v = self.local_val(cb, cm, state, p.base);
                if v != NONE && self.tm.at(v).op == T_REF {
                    return v;
                }
            }
            let pr = self.place_ref_in(cb, cm, state, &p, all);
            if pr != NONE {
                return pr;
            }
            if rv.b == 0 && self.ptr_cast {
                let vp = self.shared_elem_addr(cb, cm, state, &p, all);
                if vp != NONE {
                    return vp;
                }
            }
            let r = self.tm.var(W_OTHER, false);
            let mut plain = rv.b == 0 && !all && self.b == cb as *const ir::CoreBody && p.base as usize < state.len() && state[p.base as usize] != NONE;
            let at = self.ref_locals.len();
            self.ref_locals.push(0);
            self.ref_locals.push(p.base as u64 << 32 | state[p.base as usize] as u64);
            for j in 0..p.proj_len {
                let pj = cb.proj(p.proj_start + j);
                if pj.kind == ir::PJ_INDEX_OP {
                    let op = cb.operand(pj.data);
                    let l = cb.place(op.data).base as usize;
                    plain = plain && (op.kind == ir::OP_CONST || cb.place(op.data).proj_len == 0 && l < state.len() && state[l] != NONE);
                    if plain && op.kind != ir::OP_CONST {
                        self.ref_locals.push(l as u64 << 32 | state[l] as u64);
                    }
                } else {
                    plain = plain && (pj.kind == ir::PJ_DEREF || pj.kind == ir::PJ_FIELD || pj.kind == ir::PJ_DOWNCAST || pj.kind == ir::PJ_INDEX_CONST);
                }
            }
            if plain {
                self.ref_locals.set(at, (self.ref_locals.len() - at - 1) as u64);
                self.ref_place.insert(r, rv.a as u64 << 32 | at as u64);
            } else {
                self.ref_locals.truncate_copy(at);
            }
            return r;
        }
        // Phase 3: aggregates, repeats, and slice/array `RV_LEN` queries.
        if rv.kind == ir::RV_AGGREGATE && !all {
            for j in rv.a..rv.a + rv.b {
                let o = cb.oper_arg(j as usize);
                if o != ir::IR_NONE && cb.operand(o).kind != ir::OP_CONST {
                    let x = self.operand(cb, cm, state, o, all);
                    self.leak(x);
                }
            }
        }
        if rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_VARIANT {
            let vi = self.variant_index(rv.item);
            if vi >= 0 {
                let mut xs = self.take_u32();
                for j in rv.a..rv.a + rv.b {
                    let o = cb.oper_arg(j as usize);
                    xs.push(
                        if o == ir::IR_NONE {
                            self.tm.var(W_OTHER, false)
                        } else {
                            self.operand(cb, cm, state, o, all)
                        },
                    );
                }
                let r = self.tm.pool(T_AGG, &xs, wide(vi + 1));
                self.put_u32(xs);
                return r;
            }
        }
        if rv.kind == ir::RV_AGGREGATE && (rv.c == ir::AGG_TUPLE || rv.c == ir::AGG_ARRAY || rv.c == ir::AGG_STRUCT && (rv.item.node != NODE_NONE || self.frozen(
            cm,
            rv.target,
        ))) {
            let ay = *self.ast_of(cm).type_at(rv.target);
            let ety = if rv.c == ir::AGG_ARRAY && ay.kind == TypeKind::TYPE_ARRAY {
                ay.as_data.arr.elem
            } else {
                TYPE_NONE
            };
            let mut xs = self.take_u32();
            let mut mtys = Vector::<u64>::new();
            let mut have_mtys = false;
            let un = rv.c == ir::AGG_STRUCT && self.is_union_ty(cm, rv.target);
            for j in rv.a..rv.a + rv.b {
                let o = cb.oper_arg(j as usize);
                let z = if o != ir::IR_NONE || un {
                    NONE
                } else if rv.c == ir::AGG_ARRAY {
                    self.zero_value(cm, ety, 0)
                } else {
                    if !have_mtys && rv.c == ir::AGG_STRUCT {
                        mtys = self.take_u64();
                        self.member_types(cm, rv.target, &mut mtys);
                        have_mtys = true;
                    }
                    if (j - rv.a) as usize < mtys.len() {
                        let mt = mtys[(j - rv.a) as usize];
                        self.zero_value((mt >> 32) as ModuleId, (mt & 0xFFFFFFFFu64) as TypeId, 0)
                    } else {
                        NONE
                    }
                };
                xs.push(
                    if o == ir::IR_NONE {
                        if z != NONE {
                            z
                        } else {
                            self.tm.var(W_OTHER, false)
                        }
                    } else if ety != TYPE_NONE && cb.operand(o).kind == ir::OP_CONST {
                        self.constant(cb, cm, cb.operand(o).data, ety)
                    } else {
                        self.operand(cb, cm, state, o, all)
                    },
                );
            }
            if rv.c == ir::AGG_STRUCT && xs.len() == 1 && self.soft_fmt(cm, rv.target).0 != 0 {
                let r0 = xs[0];
                if have_mtys {
                    self.put_u64(mtys);
                }
                self.put_u32(xs);
                return r0;
            }
            let agg = self.tm.pool(T_AGG, &xs, Num::zero());
            if un {
                self.union_coherence(cm, rv.target, agg);
            }
            let is_sl = !all && rv.c == ir::AGG_STRUCT && xs.len() == 2 && self.is_slice_ty(cm, rv.target);
            let is_st = !all && rv.c == ir::AGG_STRUCT && xs.len() == 2 && !is_sl && self.is_str_ty(cm, rv.target);
            if (is_sl || is_st) && !have_mtys {
                mtys = self.take_u64();
                self.member_types(cm, rv.target, &mut mtys);
                have_mtys = true;
            }
            let sl = is_sl && mtys.len() == 2;
            let mut e: u64 = 0;
            if sl && self.ptr_slice.contains_key(&xs[0]) {
                e = *self.ptr_slice.get(&xs[0]).unwrap();
            }
            if (e & 0xFF) as u8 == RK_STR {
                let sx = (e >> 8 & 0xFFFFFFFFu64) as u32;
                let one = self.tm.int(Num::one(), 64, false);
                if xs[1] == self.sel(sx, one, self.pw, false) {
                    let ep = self.slice_ep(cm, rv.target, state);
                    let vv = self.view_v(sx);
                    self.sdef.insert(agg as u64 << 32 | ep as u64, vv);
                    let out = self.literal_blocks(cb, cm, state, &rv, &xs, agg);
                    if have_mtys {
                        self.put_u64(mtys);
                    }
                    self.put_u32(xs);
                    return out;
                }
            }
            if sl {
                let (pm, pt) = self.resolve((mtys[0] >> 32) as ModuleId, (mtys[0] & 0xFFFFFFFFu64) as TypeId);
                let py = *self.ast_of(pm).type_at(pt);
                if py.kind == TypeKind::TYPE_POINTER {
                    let (em, et) = self.slice_elem(cm, rv.target);
                    let es = if et != TYPE_NONE {
                        self.size_term(em, et)
                    } else {
                        self.size_term(pm, py.as_data.elem)
                    };
                    let (ss, si) = self.src_bytes(cb, state, xs[0], es);
                    let wi = if ss != NONE {
                        self.key_int(si)
                    } else {
                        NONE
                    };
                    let wn = self.widened(xs[1], W_INT, true);
                    if wi != NONE && wn != NONE {
                        let ep = self.slice_ep(cm, rv.target, state);
                        let (sx0, sty0, si0) = self.ptr_member(cb, state, xs[0], es);
                        let full_same = sx0 != NONE && self.is_slice_ty(cb.module, sty0) && self.tm.at(si0).op == T_INT && self.tm.ref_at(
                            si0,
                        ).k_ix == 0 && xs[1] == self.sq1(SQ_SLEN, sx0, self.pw, false);
                        if full_same {
                            self.sdef.insert(agg as u64 << 32 | ep as u64, ss);
                            if self.mut_view_ty(cm, rv.target) == 1 && self.mut_view_ty(cb.module, sty0) == 1 {
                                self.slice_alias.push(agg as u64 << 32 | sx0 as u64);
                            }
                        } else {
                            let hi = self.tm.arith(T_ADD, wi, wn, W_INT, true);
                            let sub = self.seq_make3(SQ_SUB, ss, wi, hi);
                            self.sdef.insert(agg as u64 << 32 | ep as u64, sub);
                        }
                    }
                }
            }
            if is_st && mtys.len() == 2 {
                self.str_view_from_parts(cb, cm, state, agg, xs[0], xs[1]);
            }
            let out = if rv.c == ir::AGG_STRUCT {
                self.literal_blocks(cb, cm, state, &rv, &xs, agg)
            } else {
                agg
            };
            if have_mtys {
                self.put_u64(mtys);
            }
            self.put_u32(xs);
            return out;
        }
        if rv.kind == ir::RV_REPEAT {
            let mut n = self.array_len(cm, rv.target);
            let (is_s, _sm, _set, sn, _sw, _ssg) = self.simd_info(cm, rv.target);
            if n < 0 && is_s && sn > 0 {
                n = sn;
            }
            if n >= 1 && n <= 64 {
                let (rm, rt) = self.resolve(cm, rv.target);
                let ry = *self.ast_of(rm).type_at(rt);
                let ety = if ry.kind == TypeKind::TYPE_ARRAY || ry.kind == TypeKind::TYPE_SIMD {
                    ry.as_data.arr.elem
                } else {
                    TYPE_NONE
                };
                let val = if ety != TYPE_NONE && cb.operand(rv.a).kind == ir::OP_CONST {
                    self.constant(cb, cm, cb.operand(rv.a).data, ety)
                } else {
                    self.operand(cb, cm, state, rv.a, all)
                };
                let mut xs = Vector::<u32>::with_capacity(n as usize);
                for _k in 0..n as usize {
                    xs.push(val);
                }
                return self.tm.pool(T_AGG, &xs, Num::zero());
            } else if n > 64 || n < 0 {
                let (rm, rt) = self.resolve(cm, rv.target);
                let ry = *self.ast_of(rm).type_at(rt);
                if ry.kind == TypeKind::TYPE_ARRAY || ry.kind == TypeKind::TYPE_SIMD {
                    let ety = ry.as_data.arr.elem;
                    let val = if ety != TYPE_NONE && cb.operand(rv.a).kind == ir::OP_CONST {
                        self.constant(cb, cm, cb.operand(rv.a).data, ety)
                    } else {
                        self.operand(cb, cm, state, rv.a, all)
                    };
                    let mut xs = Vector::<u32>::with_capacity(1);
                    xs.push(val);
                    return self.tm.call(ARR_REP_KEY, &xs, W_OTHER, false);
                }
            }
        }
        if rv.kind == ir::RV_LEN {
            let at = cb.place(rv.a).ty;
            let n = self.array_len(cm, at);
            if n >= 0 && w > W_BOOL {
                return self.tm.int(wide(n), w, sg);
            }
            if w > W_BOOL {
                let l = self.arr_len_place(cb, cm, rv.a);
                if l != NONE {
                    return if self.tm.at(l).w == w && self.tm.at(l).sg == sg {
                        l
                    } else {
                        self.tm.unary(T_CAST, l, w, sg)
                    };
                }
                if at != TYPE_NONE {
                    let a = self.ast_of(cm);
                    let is_ref = a.type_at(at).kind == TypeKind::TYPE_REFERENCE;
                    let ty = if is_ref || a.type_at(at).kind == TypeKind::TYPE_POINTER {
                        a.type_at(at).as_data.elem
                    } else {
                        at
                    };
                    let (dm, dd) = self.decl_of(cm, ty);
                    if dd != NODE_NONE {
                        let is_slice = dm == self.slice.mid && dd == self.slice.node || dm == self.smut.mid && dd == self.smut.node;
                        let is_vec = dm == self.vecl.mid && dd == self.vecl.node || dm == self.strl.mid && dd == self.strl.node || dm == self.strv.mid && dd == self.strv.node;
                        if is_slice || is_vec {
                            let raw = self.read_place(cb, cm, state, rv.a, all);
                            let v = if is_ref {
                                self.deref(state, raw, cm, ty)
                            } else {
                                raw
                            };
                            let sl = if is_slice {
                                self.sq1(SQ_SLEN, v, self.pw, false)
                            } else {
                                if dm == self.vecl.mid && dd == self.vecl.node {
                                    self.vec_fields(v);
                                }
                                self.vlen(v, self.pw, false)
                            };
                            return pick(
                                self.tm.at(sl).w == w && self.tm.at(sl).sg == sg,
                                sl,
                                self.tm.unary(T_CAST, sl, w, sg),
                            );
                        }
                        if dm == self.arrl.mid && dd == self.arrl.node {
                            let (rm, rt) = self.resolve(cm, ty);
                            let ry = *self.ast_of(rm).type_at(rt);
                            if ry.kind == TypeKind::TYPE_INSTANCE {
                                let inst = self.ast_of(rm).instance(ry.as_data.inst);
                                if inst.n >= 2 {
                                    let sl = self.const_type_term(rm, inst.args[1]);
                                    if sl != NONE {
                                        return pick(
                                            self.tm.at(sl).w == w && self.tm.at(sl).sg == sg,
                                            sl,
                                            self.tm.unary(T_CAST, sl, w, sg),
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // Phase 4: unary and binary arithmetic/logical/comparison/pointer/SIMD operators with overflow checks.
        if rv.kind == ir::RV_UNARY {
            let x = self.operand(cb, cm, state, rv.a, all);
            let op = rv.b as u8;
            let fw = self.float_w(cm, cb.operand(rv.a).ty);
            if fw != 0 {
                if op == tt::TokenType::Minus as u8 {
                    let r = self.tm.fneg(x, fw);
                    let own = !all && cb as *const ir::CoreBody == self.b;
                    if own && self.facts_on && !self.cost_on && !self.in_ghost && self.chain_depth == 0 && self.float_w(
                        cm,
                        rv.target,
                    ) == fw && rid < 0x00FFFFFF {
                        self.note_float_facts(ir::FACT_FLOAT_RV, rid, pc, r, fw);
                    }
                    return r;
                }
                return self.tm.var(w, sg);
            }
            if op == tt::TokenType::Bang as u8 && self.tm.is_bool(x) {
                return self.tm.not(x);
            }
            if op == tt::TokenType::Minus as u8 && self.tm.is_int(x) && w > W_BOOL {
                let e = self.tm.neg(x, w, sg);
                let own = !all && cb as *const ir::CoreBody == self.b;
                let fid = if own && sg && self.facts_on && !self.facts_only && !exact_w(w) && w <= 64 && rid < ir::FACT_VAL_MASK {
                    ir::FACT_ARITH_NSW | rid
                } else {
                    NONE
                };
                return self.checked(e, pc, ovf, key, sp, fid);
            }
            if op == tt::TokenType::Tilde as u8 && self.tm.is_int(x) && w > W_BOOL && !exact_w(w) {
                return self.tm.unary(T_BNOT, x, w, sg);
            }
            let xty = cb.operand(rv.a).ty;
            let own = !all && cb as *const ir::CoreBody == self.b;
            let sr = self.simd_unary(cm, pc, op, x, xty, rid, own, ovf, key, sp);
            if sr != NONE {
                return sr;
            }
            return self.tm.var(w, sg);
        }
        if rv.kind == ir::RV_BINARY {
            let x = self.operand(cb, cm, state, rv.a, all);
            let y = self.operand(cb, cm, state, rv.b, all);
            let op = rv.c;
            let xty = cb.operand(rv.a).ty;
            let fw = self.float_w(cm, xty);
            if fw != 0 {
                let r = self.float_binary(cb, op, x, y, fw, w, sg);
                let own = !all && cb as *const ir::CoreBody == self.b;
                if own && self.facts_on && !self.cost_on && !self.in_ghost && self.chain_depth == 0 && self.float_w(
                    cm,
                    rv.target,
                ) == fw && rid < 0x00FFFFFF {
                    self.note_float_facts(ir::FACT_FLOAT_RV, rid, pc, r, fw);
                }
                return r;
            }
            if (op == tt::TokenType::Plus as u8 || op == tt::TokenType::Minus as u8) && xty != TYPE_NONE && self.ast_of(
                cm,
            ).type_at(xty).kind == TypeKind::TYPE_POINTER && self.tm.is_int(y) {
                let es = self.size_term(cm, self.ast_of(cm).type_at(xty).as_data.elem);
                return self.ptr_offset(pick(op == tt::TokenType::Plus as u8, T_ADD, T_SUB), x, y, es);
            }
            let ints = self.tm.is_int(x) && self.tm.is_int(y);
            let bools = self.tm.is_bool(x) && self.tm.is_bool(y);
            let own = !all && cb as *const ir::CoreBody == self.b;
            if ints && w > W_BOOL {
                if op == tt::TokenType::Plus as u8 || op == tt::TokenType::Minus as u8 || op == tt::TokenType::Star as u8 {
                    let to = if op == tt::TokenType::Plus as u8 {
                        T_ADD
                    } else if op == tt::TokenType::Minus as u8 {
                        T_SUB
                    } else {
                        T_MUL
                    };
                    let e = self.tm.arith(to, x, y, w, sg);
                    if to == T_MUL {
                        self.product_facts(pc, e);
                    }
                    let fid = if own && self.facts_on && !self.facts_only && !exact_w(w) && w <= 64 && rid < ir::FACT_VAL_MASK {
                        pick(sg, ir::FACT_ARITH_NSW, ir::FACT_ARITH_NUW) | rid
                    } else {
                        NONE
                    };
                    return self.checked(e, pc, ovf, key, sp, fid);
                }
                if op == tt::TokenType::Slash as u8 || op == tt::TokenType::Percent as u8 {
                    let z = self.tm.int(Num::zero(), self.tm.at(y).w, self.tm.at(y).sg);
                    let nz = self.tm.cmp(T_NE, y, z);
                    let want = own && self.bin_facts && !exact_w(w) && cb.operand(rv.b).kind != ir::OP_CONST;
                    if want && !sg {
                        self.check_fact_id(true, rid, pc, nz, key, sp);
                    } else {
                        if want {
                            let (lo, _hi) = Terms::range(w, sg);
                            let xx = self.tm.at(x);
                            let yx = self.tm.at(y);
                            let mn = self.tm.int(lo, xx.w, xx.sg);
                            let m1 = self.tm.int(wide(-1), yx.w, yx.sg);
                            let a = self.tm.cmp(T_NE, x, mn);
                            let b = self.tm.cmp(T_NE, y, m1);
                            let no_ovf = self.tm.or(a, b);
                            let safe = self.tm.and(nz, no_ovf);
                            self.note_check(true, rid, pc, safe);
                        }
                        self.check_fact(pc, nz, key, sp);
                    }
                    let qr = self.divided(pc, op == tt::TokenType::Slash as u8, x, y, w, sg);
                    if op == tt::TokenType::Slash as u8 && own && self.facts_on && !self.facts_only && !exact_w(w) && w <= 64 && rid < ir::FACT_VAL_MASK {
                        let qy = self.tm.arith(T_MUL, qr, y, w, sg);
                        let ex = self.tm.cmp(T_EQ, x, qy);
                        self.note_check(true, ir::FACT_DIV_EXACT | rid, pc, ex);
                    }
                    return qr;
                }
                let bo = if op == tt::TokenType::Ampersand as u8 {
                    T_BAND
                } else if op == tt::TokenType::Pipe as u8 {
                    T_BOR
                } else if op == tt::TokenType::Caret as u8 {
                    T_BXOR
                } else if op == tt::TokenType::LeftShift as u8 {
                    T_SHL
                } else if op == tt::TokenType::RightShift as u8 {
                    T_SHR
                } else {
                    0
                };
                if bo != 0 && exact_w(w) {
                    return self.tm.var(w, sg);
                }
                let (bw, bsg) = if (bo == T_SHL || bo == T_SHR) && xty != TYPE_NONE {
                    let (lw, lsg) = self.ty_of(cm, xty);
                    pick(lw > W_BOOL && !exact_w(lw) && lw != W_OTHER, (lw, lsg), (w, sg))
                } else {
                    (w, sg)
                };
                if bo == T_SHL || bo == T_SHR {
                    let yx = self.tm.at(y);
                    let z = self.tm.int(Num::zero(), yx.w, yx.sg);
                    let wv = self.tm.int(wide(bw), yx.w, yx.sg);
                    let c1 = self.tm.cmp(T_LE, z, y);
                    let c2 = self.tm.cmp(T_LT, y, wv);
                    let want = own && self.bin_facts && !exact_w(bw) && cb.operand(rv.b).kind != ir::OP_CONST;
                    if want && self.no_panic && self.chain_depth == 0 && !self.in_ghost {
                        let mut ex = self.excused();
                        if ex && !self.tm.is_true(self.pan_cond) && self.holds_within(
                            pc,
                            self.tm.not(self.pan_cond),
                            SPLIT_STEPS,
                        ) {
                            ex = false;
                        }
                        if ex {
                            let sc = self.tm.and(c1, c2);
                            self.note_check(true, rid, pc, sc);
                        }
                        self.check_fact(pc, c1, key, sp);
                        let ok1 = self.ob_proved;
                        self.check_fact(pc, c2, key, sp);
                        let ok2 = self.ob_proved;
                        if !ex {
                            self.note_proved(true, rid, ok1 && ok2);
                        }
                    } else {
                        if want {
                            let sc = self.tm.and(c1, c2);
                            self.note_check(true, rid, pc, sc);
                        }
                        self.check_fact(pc, c1, key, sp);
                        self.check_fact(pc, c2, key, sp);
                    }
                }
                if bo != 0 {
                    let r = self.tm.arith(bo, x, y, bw, bsg);
                    if bo == T_SHL || bo == T_SHR {
                        self.shifted(pc, r);
                    } else {
                        self.bit_facts(pc, r);
                    }
                    return r;
                }
            }
            if ints || bools && (op == tt::TokenType::EqualEqual as u8 || op == tt::TokenType::BangEqual as u8) {
                if op == tt::TokenType::LessThan as u8 {
                    return self.tm.cmp(T_LT, x, y);
                }
                if op == tt::TokenType::LessThanEqual as u8 {
                    return self.tm.cmp(T_LE, x, y);
                }
                if op == tt::TokenType::GreaterThan as u8 {
                    return self.tm.cmp(T_LT, y, x);
                }
                if op == tt::TokenType::GreaterThanEqual as u8 {
                    return self.tm.cmp(T_LE, y, x);
                }
                if op == tt::TokenType::EqualEqual as u8 {
                    return self.tm.cmp(T_EQ, x, y);
                }
                if op == tt::TokenType::BangEqual as u8 {
                    return self.tm.cmp(T_NE, x, y);
                }
            }
            if !ints && !bools && (op == tt::TokenType::LessThan as u8 || op == tt::TokenType::LessThanEqual as u8 || op == tt::TokenType::GreaterThan as u8 || op == tt::TokenType::GreaterThanEqual as u8) {
                let (m2, t2) = self.resolve(cm, cb.operand(rv.a).ty);
                if self.is_simd_int_param(m2, t2) {
                    if op == tt::TokenType::LessThan as u8 {
                        return self.less_term(m2, t2, x, y);
                    }
                    if op == tt::TokenType::GreaterThan as u8 {
                        return self.less_term(m2, t2, y, x);
                    }
                    if op == tt::TokenType::LessThanEqual as u8 {
                        return self.tm.not(self.less_term(m2, t2, y, x));
                    }
                    return self.tm.not(self.less_term(m2, t2, x, y));
                }
            }
            let ghost_eq = self.clause_cb == cb as *const ir::CoreBody || self.is_ghost(cb.owner) || self.in_ghost && self.b == cb as *const ir::CoreBody;
            if !ghost_eq && !ints && !bools && (op == tt::TokenType::EqualEqual as u8 || op == tt::TokenType::BangEqual as u8) {
                let (m2, t2) = self.resolve(cm, cb.operand(rv.a).ty);
                if t2 != TYPE_NONE && self.ast_of(m2).type_at(t2).kind == TypeKind::TYPE_GENERIC {
                    let e = self.equiv_term(m2, t2, x, y);
                    return if op == tt::TokenType::EqualEqual as u8 {
                        e
                    } else {
                        self.tm.not(e)
                    };
                }
            }
            if !ints && !bools && (op == tt::TokenType::EqualEqual as u8 || op == tt::TokenType::BangEqual as u8) && self.tm.at(
                x,
            ).w == W_OTHER && self.tm.at(y).w == W_OTHER {
                let ot = cb.operand(rv.a).ty;
                let et = self.seq_elem(cm, ot);
                let (kt, vt) = self.dict_types(cm, ot);
                let e = if et == TYPE_NONE && kt == TYPE_NONE {
                    self.struct_ext(cm, ot, x, y)
                } else {
                    self.tm.cmp(T_EQ, x, y)
                };
                if et != TYPE_NONE {
                    let (ew, esg) = self.ty_of(cm, et);
                    self.seq_ext(e, x, y, ew, esg, cm, et);
                }
                if kt != TYPE_NONE {
                    let (kw, ksg) = self.ty_of(cm, kt);
                    let (vw, vsg) = self.ty_of(cm, vt);
                    self.dict_ext(cm, kt, e, x, y, kw, ksg, vw, vsg);
                }
                return if op == tt::TokenType::EqualEqual as u8 {
                    e
                } else {
                    self.tm.not(e)
                };
            }
            if bools {
                if op == tt::TokenType::Ampersand as u8 {
                    return self.tm.and(x, y);
                }
                if op == tt::TokenType::Pipe as u8 {
                    return self.tm.or(x, y);
                }
                if op == tt::TokenType::Caret as u8 {
                    return self.tm.cmp(T_NE, x, y);
                }
            }
            let sr = self.simd_binary(cb, cm, pc, &rv, op, x, y, xty, cb.operand(rv.b).ty, rid, own, ovf, key, sp);
            if sr != NONE {
                return sr;
            }
            return self.tm.var(w, sg);
        }
        let wk = pick(rv.kind == ir::RV_CAST && rv.b == ir::CAST_COERCE_FROM as u32, self.wide_kind(rv.item), 0);
        if wk == WK_TO && w == 64 || wk == WK_CAST && w > W_BOOL && !exact_w(w) {
            let x = self.operand(cb, cm, state, rv.a, all);
            if self.tm.is_int(x) && !exact_w(self.tm.at(x).w) {
                return self.wide_cast(pc, x, w, sg);
            }
        }
        if rv.kind == ir::RV_CAST && rv.b == ir::CAST_COERCE_FROM as u32 && self.wide_kind(rv.item) == WK_FROM {
            let x = self.operand(cb, cm, state, rv.a, all);
            if self.tm.is_int(x) {
                let v = self.widened(x, w, sg);
                if v != NONE {
                    return v;
                }
            }
        }
        if rv.kind == ir::RV_CAST && rv.target != TYPE_NONE && cb.operand(rv.a).ty != TYPE_NONE && self.ast_of(cm).type_at(
            rv.target,
        ).kind == TypeKind::TYPE_POINTER {
            let sk = self.ast_of(cm).type_at(cb.operand(rv.a).ty).kind;
            if sk == TypeKind::TYPE_POINTER {
                return self.operand(cb, cm, state, rv.a, all);
            }
            if sk == TypeKind::TYPE_REFERENCE {
                let x = self.operand(cb, cm, state, rv.a, all);
                if !self.tflag(x, TF_PTRD) {
                    self.tflag_set(x, TF_PTRD);
                    let nl = self.null_ptr();
                    let f = self.tm.cmp(T_NE, x, nl);
                    self.anchor(x, f);
                }
                return x;
            }
        }
        // Phase 5: numeric, float, pointer, mask, and SIMD casts (`RV_CAST`).
        if rv.kind == ir::RV_CAST && (rv.b == ir::CAST_NUMERIC as u32 || rv.b == ir::CAST_UNCHECKED as u32) && (self.float_w(
            cm,
            rv.target,
        ) != 0 || self.float_w(cm, cb.operand(rv.a).ty) != 0) {
            let x = self.operand(cb, cm, state, rv.a, all);
            return self.float_cast(cb, cm, pc, &rv, x, w, sg, ovf, key, sp);
        }
        if rv.kind == ir::RV_CAST && rv.b == ir::CAST_SIMD_ARRAY as u32 {
            return self.operand(cb, cm, state, rv.a, all);
        }
        if rv.kind == ir::RV_CAST && rv.b == ir::CAST_MASK_BITS as u32 {
            let x = self.operand(cb, cm, state, rv.a, all);
            if w != W_OTHER {
                let (is_m, mn) = self.mask_info(cm, cb.operand(rv.a).ty);
                if is_m && mn > 0 && mn <= 64 {
                    return self.simd_mask_to_bits(mn, x, w, sg);
                }
                let mut xs = self.take_u32();
                xs.push(x);
                let r = self.tm.call(skey_mix(MASK_BITS_KEY, 0u64), &xs, w, sg);
                self.put_u32(xs);
                if is_m && mn == 0 && w == 64 && !sg {
                    let nt = self.arr_len_term(cm, cb.operand(rv.a).ty);
                    if nt != NONE {
                        self.mask_bits_init(pc, x, r, nt);
                    }
                }
                return r;
            } else {
                let (is_m, mn) = self.mask_info(cm, rv.target);
                if is_m && self.tm.is_int(x) {
                    return self.simd_bits_to_mask(mn, x);
                }
            }
            let mut xs = self.take_u32();
            xs.push(x);
            let r = self.tm.call(skey_mix(MASK_BITS_KEY, 1u64), &xs, w, sg);
            self.put_u32(xs);
            return r;
        }
        if rv.kind == ir::RV_CAST && rv.b == ir::CAST_NUMERIC as u32 && w == self.pw && !sg && cb.operand(rv.a).ty != TYPE_NONE && self.ast_of(
            cm,
        ).type_at(cb.operand(rv.a).ty).kind == TypeKind::TYPE_POINTER {
            let x = self.operand(cb, cm, state, rv.a, all);
            return self.ptr_addr(x);
        }
        if rv.kind == ir::RV_CAST && (rv.b == ir::CAST_NUMERIC as u32 || rv.b == ir::CAST_UNCHECKED as u32) {
            let x = self.operand(cb, cm, state, rv.a, all);
            let xs = self.tm.at(x);
            let own = !all && cb as *const ir::CoreBody == self.b;
            let sc = self.simd_cast_val(
                cm,
                pc,
                x,
                cb.operand(rv.a).ty,
                cm,
                rv.target,
                rv.b == ir::CAST_UNCHECKED as u32,
                rid,
                own,
                ovf,
                key,
                sp,
            );
            if sc != NONE {
                return sc;
            }
            if rv.b == ir::CAST_UNCHECKED as u32 {
                return self.tm.var(w, sg);
            }
            if self.tm.is_bool(x) && w > W_BOOL && w != W_OTHER {
                let c = self.tm.unary(T_CAST, x, w, sg);
                let one = self.tm.int(Num::one(), w, sg);
                let zero = self.tm.int(Num::zero(), w, sg);
                let e1 = self.tm.cmp(T_EQ, c, one);
                let e0 = self.tm.cmp(T_EQ, c, zero);
                let a1 = self.tm.and(x, e1);
                let nx = self.tm.not(x);
                let a0 = self.tm.and(nx, e0);
                let f = self.tm.or(a1, a0);
                self.derive(pc, f, c);
                let le1 = self.tm.cmp(T_LE, c, one);
                self.derive(pc, le1, c);
                if sg {
                    let ge0 = self.tm.cmp(T_LE, zero, c);
                    self.derive(pc, ge0, c);
                }
                return c;
            }
            if xs.w > W_BOOL && w > W_BOOL {
                let v = self.widened(x, w, sg);
                if v != NONE {
                    return v;
                }
                if w == W_NAT {
                    let z = self.tm.int(Num::zero(), xs.w, xs.sg);
                    let fits = self.tm.cmp(T_LE, z, x);
                    if ovf == OVF_PROVE {
                        self.oblige(
                            pc,
                            fits,
                            key,
                            sp,
                            format("cannot prove that this value is at least 0"),
                            String::new(),
                        );
                    }
                    pc.push(fits);
                    return x;
                }
                let (lo1, hi1) = Terms::range(w, sg);
                let c = self.tm.unary(T_CAST, x, w, sg);
                let l = self.tm.int(lo1, xs.w, xs.sg);
                let h = self.tm.int(hi1, xs.w, xs.sg);
                let below = self.tm.cmp(T_LT, x, l);
                let above = self.tm.cmp(T_LT, h, x);
                let eq = self.tm.cmp(T_EQ, c, x);
                let out = self.tm.or(below, above);
                let f = self.tm.or(out, eq);
                if ovf != OVF_PATH {
                    pc.push(f);
                    if !self.tflag(c, TF_SELD) {
                        self.tflag_set(c, TF_SELD);
                        self.anchor(c, f);
                    }
                }
                return c;
            }
        }
        // Phase 6: compile-time/runtime intrinsics (`sizeof`, `type_info`, `zeroed`, `chunk`, checked ops) and `RV_SIMD`.
        if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_SIZEOF {
            return self.size_term(cm, rv.b as TypeId);
        }
        if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_TYPE_INFO && rv.b as TypeId != TYPE_NONE {
            return self.type_info_term(cm, rv.b as TypeId, cm, rv.target);
        }
        if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_TYPE_ID && rv.b as TypeId != TYPE_NONE {
            let (rm, rt) = self.resolve(cm, rv.b as TypeId);
            let ry = *self.ast_of(rm).type_at(rt);
            if ry.kind != TypeKind::TYPE_GENERIC {
                let tid = rnd::canon_type_id(self.pkg(), rm, rt);
                return self.tm.int(wide(tid as i64), 64, false);
            }
        }
        if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_SIMD_NATIVE_LANES && rv.b as TypeId != TYPE_NONE {
            let (rm, rt) = self.resolve(cm, rv.b as TypeId);
            let ry = *self.ast_of(rm).type_at(rt);
            if ry.kind == TypeKind::TYPE_BUILTIN {
                let fs = self.pkg().fn_set(cb.owner.module, cb.owner.node);
                let pb = lay::target_for(self.pkg().arch).ptr as u32;
                let nl = cf::native_lanes(fs, self.pkg().simd_width, cf::simd_elem_bytes(ry.builtin(), pb));
                return self.tm.int(wide(nl), self.pw, false);
            }
        }
        if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_ALIGNOF {
            return self.align_term(cm, rv.b as TypeId);
        }
        if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_ZEROED {
            let z = self.zeroed_value(cm, rv.target);
            if z != NONE {
                return z;
            }
        }
        if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_DANGLING {
            let r = self.tm.var(W_OTHER, false);
            let nl = self.null_ptr();
            pc.push(self.tm.cmp(T_NE, r, nl));
            let at = self.ptr_addr(r);
            let al = self.align_term(cm, rv.b as TypeId);
            pc.push(self.tm.cmp(T_EQ, at, al));
            return r;
        }
        if rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_LIKELY || rv.c == ir::IN_UNLIKELY) && rv.b == 1 {
            return self.operand(cb, cm, state, cb.oper_arg(rv.a as usize), all);
        }
        if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_SIMD_LOAD_INTERLEAVED && rv.b == 1 {
            let (am, art) = self.resolve(cm, rv.target);
            if art != TYPE_NONE {
                let ay = *self.ast_of(am).type_at(art);
                if ay.kind == TypeKind::TYPE_ARRAY && !ay.arr_sym() {
                    let k = ay.as_data.arr.len;
                    let vty = ay.as_data.arr.elem;
                    let (is_rs, rsm, rset, rn, rlw, rlsg) = self.simd_info(am, vty);
                    if k >= 2 && k <= 4 && is_rs && rn > 0 {
                        let ptr = self.operand(cb, cm, state, cb.oper_arg(rv.a as usize), all);
                        let es = self.size_term(rsm, rset);
                        let (ss, si) = self.src_bytes(cb, state, ptr, es);
                        let wi = if ss != NONE {
                            self.key_int(si)
                        } else {
                            NONE
                        };
                        if wi != NONE {
                            let tot = self.tm.int(wide(k * rn), W_INT, true);
                            let hi = self.tm.arith(T_ADD, wi, tot, W_INT, true);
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
                                let mut chs = Vector::<u32>::with_capacity(k as usize);
                                for ch in 0..k {
                                    let mut lanes = Vector::<u32>::with_capacity(rn as usize);
                                    for i in 0..rn {
                                        let off = i * k + ch;
                                        let ix = if off == 0 {
                                            wi
                                        } else if wix.op == T_INT {
                                            self.tm.int(self.tm.num(&wix) + wide(off), W_INT, true)
                                        } else {
                                            self.tm.arith(T_ADD, wi, self.tm.int(wide(off), W_INT, true), W_INT, true)
                                        };
                                        lanes.push(self.seq_at(ss, ix, rlw, rlsg));
                                    }
                                    chs.push(self.tm.pool(T_AGG, &lanes, Num::zero()));
                                }
                                return self.tm.pool(T_AGG, &chs, Num::zero());
                            }
                        }
                    }
                }
            }
        }
        if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_SAFEPOINT_C && w > W_BOOL {
            return self.tm.int(Num::zero(), w, sg);
        }
        if rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_CHUNK && rv.b == 2 && w > W_BOOL {
            let x = self.operand(cb, cm, state, cb.oper_arg(rv.a as usize), all);
            let y = self.operand(cb, cm, state, cb.oper_arg((rv.a + 1) as usize), all);
            if self.def_walk {
                return y;
            }
            let r = self.tm.var(w, sg);
            let lt = self.tm.cmp(T_LT, x, y);
            let a1 = self.tm.cmp(T_LT, x, r);
            let a2 = self.tm.cmp(T_LE, r, y);
            let inr = self.tm.and(a1, a2);
            pc.push(self.imp(lt, inr));
            return r;
        }
        if rv.kind == ir::RV_INTRINSIC && ir::is_check(rv.c) && rv.b >= 2 {
            let x = self.operand(cb, cm, state, cb.oper_arg(rv.a as usize), all);
            let y = self.operand(cb, cm, state, cb.oper_arg((rv.a + 1) as usize), all);
            let z = if rv.b >= 3 {
                self.operand(cb, cm, state, cb.oper_arg((rv.a + 2) as usize), all)
            } else {
                NONE
            };
            let ints = self.tm.is_int(x) && self.tm.is_int(y) && (z == NONE || self.tm.is_int(z));
            let own = !all && cb as *const ir::CoreBody == self.b;
            if ints && (rv.c == ir::IN_BOUNDS || rv.c == ir::IN_BOUNDS_PROVEN) {
                let lt = self.tm.cmp(T_LT, x, y);
                let nn = self.nonneg(x);
                let f = self.tm.and(nn, lt);
                self.check_fact_id(own && rv.c == ir::IN_BOUNDS, rid, pc, f, key, sp);
                return x;
            }
            if ints && z != NONE && (rv.c == ir::IN_RANGE_BOUNDS || rv.c == ir::IN_RANGE_BOUNDS_PROVEN) {
                let c1 = self.tm.cmp(T_LE, x, y);
                let c2 = self.tm.cmp(T_LE, y, z);
                let nn = self.nonneg(x);
                let c12 = self.tm.and(c1, c2);
                let f = self.tm.and(nn, c12);
                self.check_fact_id(own && rv.c == ir::IN_RANGE_BOUNDS, rid, pc, f, key, sp);
                return y;
            }
            if ints && z != NONE && (rv.c == ir::IN_BOUNDS_GROUP || rv.c == ir::IN_BOUNDS_GROUP_PROVEN) {
                let (xw, xsg) = (self.tm.at(x).w, self.tm.at(x).sg);
                let c1 = self.tm.cmp(T_LE, x, y);
                let end = self.tm.arith(T_ADD, x, z, xw, xsg);
                let c2 = self.tm.cmp(T_LE, end, y);
                let nn = self.nonneg(x);
                let c12 = self.tm.and(c1, c2);
                let f = self.tm.and(nn, c12);
                self.check_fact_id(own && rv.c == ir::IN_BOUNDS_GROUP, rid, pc, f, key, sp);
                return x;
            }
            if !ints && (self.in_ghost || self.no_panic && self.chain_depth == 0) && (rv.c == ir::IN_BOUNDS || rv.c == ir::IN_RANGE_BOUNDS || rv.c == ir::IN_BOUNDS_GROUP) {
                let no = self.tm.boolean(false);
                self.oblige_str(
                    pc,
                    no,
                    OB_PANIC << 56 | key & 0xFFFFFFFFFFFFFFu64,
                    sp,
                    "cannot prove that this check holds",
                    pick(self.in_ghost, "ghost code never runs: each of its checks is an obligation", NO_PANIC_NOTE),
                );
            }
            if !ints && self.def_walk && (rv.c == ir::IN_BOUNDS || rv.c == ir::IN_RANGE_BOUNDS || rv.c == ir::IN_BOUNDS_GROUP) {
                self.def_guard = true;
            }
        }
        if rv.kind == ir::RV_SIMD {
            return self.simd_rvalue(cb, cm, state, pc, &rv, rid, all, ovf, key, sp);
        }
        return self.tm.var(w, sg);
    }

    // Structural non-negativity without path assumptions: unsigned `T_SUB` is excluded because
    // arithmetic terms are unbounded mathematical integers before their range check.
    pub(module) fn known_nonneg(self: &Self, x: u32, depth: u32) bool {
        let t = self.tm.ref_at(x);
        if t.op == T_INT {
            return !self.tm.num_ref(t).is_negative();
        }
        if t.w == W_NAT && self.tm.nat_valued(x, 0) || !t.sg && bounded_atom(t) {
            return true;
        }
        if depth >= 4 {
            return false;
        }
        if t.op == T_ADD || t.op == T_MUL {
            return self.known_nonneg(t.a, depth + 1) && self.known_nonneg(t.b, depth + 1);
        }
        if t.op == T_CAST && exact_w(t.w) {
            return self.known_nonneg(t.a, depth + 1);
        }
        return false;
    }

    pub(module) fn known_lt_pow2(self: &Self, x: u32, p: u16, depth: u32) bool {
        let t = self.tm.ref_at(x);
        if t.op == T_INT {
            return self.tm.num(t) < Num::one().shl(p as usize);
        }
        if bounded_atom(t) {
            return t.w <= p;
        }
        if depth >= 4 {
            return false;
        }
        if t.op == T_SUB {
            return self.known_lt_pow2(t.a, p, depth + 1) && self.known_nonneg(t.b, depth + 1);
        }
        if t.op == T_ADD {
            return p > 0 && self.known_lt_pow2(t.a, p - 1, depth + 1) && self.known_lt_pow2(t.b, p - 1, depth + 1);
        }
        if t.op == T_MUL {
            let h = p / 2;
            return h > 0 && self.known_nonneg(t.a, depth + 1) && self.known_nonneg(t.b, depth + 1) && self.known_lt_pow2(
                t.a,
                h,
                depth + 1,
            ) && self.known_lt_pow2(t.b, p - h, depth + 1);
        }
        return false;
    }

    pub(module) fn nonneg(self: &mut Self, x: u32) u32 {
        let t = self.tm.at(x);
        if !t.sg {
            return self.tm.boolean(true);
        }
        let z = self.tm.int(Num::zero(), t.w, t.sg);
        return self.tm.cmp(T_LE, z, x);
    }

    fn cont_view(self: &mut Self, cb: &ir::CoreBody, cm: ModuleId, state: &mut Vector<u32>, pl: u32) (u32, u32) {
        let ty = cb.place(pl).ty;
        let n = self.array_len(cm, ty);
        let v = self.read_place(cb, cm, state, pl, false);
        if n >= 0 {
            let wn = self.tm.int(wide(n), W_NAT, false);
            return self.tm.int(wide(n), self.pw, false), self.seq_make2(SQ_VIEWA, v, wn);
        }
        let (dm, dd) = self.decl_of(cm, ty);
        if dd == NODE_NONE {
            return NONE, NONE;
        }
        if dm == self.slice.mid && dd == self.slice.node || dm == self.smut.mid && dd == self.smut.node {
            let l = self.sq1(SQ_SLEN, v, self.pw, false);
            let ep = self.slice_ep(cm, ty, state);
            return l, self.view_s(v, ep);
        }
        if dm == self.vecl.mid && dd == self.vecl.node {
            self.vec_fields(v);
        }
        if dm == self.vecl.mid && dd == self.vecl.node || dm == self.strl.mid && dd == self.strl.node {
            return self.vlen(v, self.pw, false), self.view_v(v);
        }
        return NONE, NONE;
    }

    fn slice_of(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pc: &mut Vector<u32>,
        rv: &ir::Rvalue,
    ) u32 {
        let s = self.fresh(cm, rv.target);
        let (n, cv) = self.cont_view(cb, cm, state, rv.a);
        if n == NONE {
            return s;
        }
        let lo = if rv.b != ir::IR_NONE {
            self.operand(cb, cm, state, rv.b, false)
        } else {
            self.tm.int(Num::zero(), self.pw, false)
        };
        let mut hi = if rv.item.node != ir::IR_NONE {
            self.operand(cb, cm, state, rv.item.node, false)
        } else {
            n
        };
        if !self.tm.is_int(lo) || !self.tm.is_int(hi) {
            return s;
        }
        if (rv.c & 1) != 0 && rv.item.node != ir::IR_NONE {
            let one = self.tm.int(Num::one(), W_INT, true);
            hi = self.tm.arith(T_ADD, hi, one, W_INT, true);
        }
        let l = self.sq1(SQ_SLEN, s, self.pw, false);
        let d = self.tm.arith(T_SUB, hi, lo, W_INT, true);
        pc.push(self.tm.cmp(T_EQ, l, d));
        let slo = self.sq_index(lo);
        let shi = self.sq_index(hi);
        let sub = self.seq_make3(SQ_SUB, cv, slo, shi);
        let ep = self.slice_ep(cm, rv.target, state);
        self.sdef.insert(s as u64 << 32 | ep as u64, sub);
        return s;
    }

    pub(module) fn statement(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pc: &mut Vector<u32>,
        sid: u32,
        all: bool,
        ovf: u8,
    ) {
        let w0 = self.wpc;
        let s0 = self.wsp;
        if !all {
            self.wpc = pc;
            self.wsp = cb.stmt(sid).span;
        }
        self.statement_in(cb, cm, state, pc, sid, all, ovf);
        self.wpc = w0;
        self.wsp = s0;
    }

    // Symbolically executes one Core IR statement `sid` (`ST_STORAGE_LIVE` / `ST_ASSIGN`):
    // evaluates its rvalue, enforces panic/safepoint invariant re-establishment, guards counter/field-invariant
    // writes, performs `write_place`, and tracks ownership/invariant transfer on whole-local moves.
    fn statement_in(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pc: &mut Vector<u32>,
        sid: u32,
        all: bool,
        ovf: u8,
    ) {
        let s = cb.stmt(sid);
        if s.kind == ir::ST_STORAGE_LIVE && !all {
            self.unescape(s.a);
        }
        if s.kind != ir::ST_ASSIGN {
            return;
        }

        let rv = cb.rvalue(s.rvalue);
        if !all && rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_ASM || rv.c == ir::IN_VOLATILE_STORE || rv.c == ir::IN_NT_STORE || rv.c == ir::IN_SIMD_STORE_NT || rv.c == ir::IN_SIMD_STORE_INTERLEAVED) {
            self.mem_event(cb, cm, state);
        }
        if !all && rv.kind == ir::RV_REF {
            if let Some(e) = self.chain_end.get(&sid) {
                let l = cb.place(rv.a).base;
                if self.chain_only[l as usize] {
                    self.copen.push(l as u64 << 32 | (*e) as u64);
                }
            }
        }
        // Phase 1: check invariant preservation before potentially panicking rvalues or safepoints, then evaluate RHS.
        if !all && (!self.no_panic || self.pan_cond != NONE) && self.inv_locs.len() != 0 && Self::may_panic(&rv) {
            let pcond = if self.no_panic {
                NONE
            } else {
                self.op_panics(cb, cm, state, &rv)
            };
            if pcond == NONE {
                let fs = self.inv_unwind(
                    cb,
                    state,
                    pc,
                    INV_SUB_STMT_UNWIND << INV_SUB_SHIFT | sid as u64,
                    s.span,
                    "where this operation may panic",
                    NONE,
                );
                Self::inv_proved(pc, &fs);
            } else if !self.tm.is_false(pcond) && !self.holds_within(pc, self.tm.not(pcond), PANIC_STEPS) {
                let mut pc2 = self.take_u32();
                pc2.extend_copy(pc);
                pc2.push(pcond);
                let _ = self.inv_unwind(
                    cb,
                    state,
                    &pc2,
                    INV_SUB_STMT_UNWIND << INV_SUB_SHIFT | sid as u64,
                    s.span,
                    "where this operation may panic",
                    NONE,
                );
                self.put_u32(pc2);
            }
        }
        if !all && self.inv_locs.len() != 0 && rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_SAFEPOINT_C {
            let fs = self.inv_unwind(
                cb,
                state,
                pc,
                INV_SUB_SAFEPOINT_UNWIND << INV_SUB_SHIFT | sid as u64,
                s.span,
                "where this loop may be cancelled",
                NONE,
            );
            Self::inv_proved(pc, &fs);
        }
        let dp = cb.place(s.place);
        self.dest_tmp = pick(dp.proj_len == 0, dp.base, NONE);
        self.in_vborrow = self.vborrow.contains_key(&sid);
        let v0 = self.rvalue(cb, cm, state, pc, s.rvalue, all, ovf, OB_OVERFLOW << 56 | sid as u64, s.span);
        self.dest_tmp = NONE;
        self.in_vborrow = false;
        let v = if !all && (rv.kind == ir::RV_USE || rv.kind == ir::RV_CAST) && cb.operand(rv.a).kind != ir::OP_CONST {
            let sp = cb.place(cb.operand(rv.a).data);
            let sty = if sp.proj_len == 0 && sp.base as usize < cb.locals_len() {
                cb.local(sp.base).ty
            } else {
                sp.ty
            };
            self.share_arg(cm, sty, cm, dp.ty, v0, state, pc)
        } else {
            v0
        };
        if !all && rv.kind == ir::RV_CAST && v != NONE {
            let x = self.operand(cb, cm, state, rv.a, all);
            if let Some(ix) = self.alloc_of.get(&x) {
                let i = *ix;
                self.alloc_of.insert(v, i);
            }
        }
        let fk = if !all && !self.ghost_fn && cm == cb.module {
            self.foreign_deref(cb, state, &dp)
        } else {
            dp.proj_len
        };
        let fty = if fk < dp.proj_len && !self.has_deref(cb, &dp, fk + 1) && !self.mem_from(cb, &dp, fk + 1) {
            cb.proj(dp.proj_start + fk).ty
        } else {
            TYPE_NONE
        };
        let finv = fty != TYPE_NONE && self.inv_here(cm, fty) && self.decl_of(cm, fty).0 != cb.module;
        let mut fx0 = NONE;
        // Phase 2: validate field-invariant and counter-guard obligations on destination writes before updating `state`.
        let mut fx1 = NONE;
        if finv {
            let x0 = self.read_prefix(cb, cm, state, &dp, fk + 1, false);
            fx0 = self.inv_of(cm, fty, x0, state);
            let y = if v == NONE {
                self.fresh(cm, dp.ty)
            } else {
                v
            };
            fx1 = self.update(cb, cm, state, &dp, fk + 1, x0, y, false);
        }
        let (cty, cfi) = if all || self.ghost_fn {
            (TYPE_NONE, NONE)
        } else {
            self.counter_place(cb, cm, &dp, false)
        };
        let (wty, _wfi) = if all || self.ghost_fn || cty != TYPE_NONE {
            (TYPE_NONE, NONE)
        } else {
            self.counter_place(cb, cm, &dp, true)
        };
        if cty == TYPE_NONE && wty == TYPE_NONE && !all && !self.ghost_fn && self.guard_place(cb, cm, &dp) {
            self.report(
                OB_COUNTER << 56 | 6 << 40 | sid as u64,
                dc::COUNTER_STEP,
                s.span,
                format("a member a counter's guard reads is written only where its struct starts"),
                String::from_str("write the whole struct (`*p = S { .. }`) where the body holds the guard"),
            );
        }
        let (cp, co) = if cty != TYPE_NONE {
            (
                self.read_prefix(cb, cm, state, &dp, dp.proj_len - 2, false),
                self.read_place(cb, cm, state, s.place, false)
            )
        } else if wty != TYPE_NONE {
            (self.read_prefix(cb, cm, state, &dp, dp.proj_len - 1, false), NONE)
        } else {
            (NONE, NONE)
        };
        self.write_place(cb, cm, state, s.place, v, all);
        if cty != TYPE_NONE {
            let t = self.tm.boolean(true);
            self.count_step(cb, cm, state, pc, cty, cfi, cp, co, v, NONE, t, CS_PLAIN, s.span, sid);
        } else if wty != TYPE_NONE && v != NONE {
            self.count_start(cb, cm, state, pc, wty, cp, v, s.span, sid);
        }
        if !all {
            self.st_report(pc, s.span);
        }
        // Phase 3: clear moved-from invariant locals and re-check field/mutable invariants post-write.
        if !all && self.inv_locs.len() != 0 {
            if rv.kind == ir::RV_USE && rv.b == 0 {
                let op = cb.operand(rv.a);
                if op.kind != ir::OP_CONST && cb.place(op.data).proj_len == 0 {
                    let l = cb.place(op.data).base;
                    let lt = cb.local(l).ty;
                    if l != cb.place(s.place).base && self.inv_locs.contains(&l) && self.ast_of(cm).type_at(lt).kind != TypeKind::TYPE_REFERENCE && self.inv_owns(
                        cm,
                        lt,
                    ) {
                        state.set(l as usize, NONE);
                    }
                }
            }
        }
        if !all {
            self.own_check(pc, s.span);
            if finv {
                let x = if fx1 != NONE {
                    fx1
                } else {
                    self.read_prefix(cb, cm, state, &dp, fk + 1, false)
                };
                let mut pc1 = self.take_u32();
                pc1.extend_copy(pc);
                if fx0 != NONE {
                    pc1.push(fx0);
                }
                let _ = self.inv_need(
                    cb,
                    state,
                    &pc1,
                    fty,
                    x,
                    INV_SUB_FOREIGN_WRITE << INV_SUB_SHIFT | sid as u64,
                    s.span,
                    "after this write",
                );
                self.put_u32(pc1);
            }
        }
    }

    pub(module) fn switch_edges(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        t: &ir::Terminator,
        all: bool,
        out: &mut Vector<u64>,
    ) {
        let d = self.operand(cb, cm, state, t.a, all);
        let dx = if self.float_w(cm, cb.operand(t.a).ty) != 0 {
            Term { a: 0, b: 0, k_ix: 0, w: W_OTHER, op: T_VAR, sg: false }
        } else {
            self.tm.at(d)
        };
        let mut other = self.tm.boolean(true);
        for j in t.sw_start..t.sw_start + t.sw_len {
            let pr = cb.switch_pair(j as usize);
            let tgt = (pr & 0xFFFFFFFFu64) as u32;
            let val = (pr >> 32) as u32;
            let c = if dx.w == W_BOOL {
                if val == 0 {
                    self.tm.not(d)
                } else {
                    d
                }
            } else if dx.w > W_BOOL {
                let k = if dx.sg {
                    wide(val as i32)
                } else {
                    wide(val)
                };
                let kv = self.tm.int(k, dx.w, dx.sg);
                self.tm.cmp(T_EQ, d, kv)
            } else {
                self.tm.var(W_BOOL, false)
            };
            out.push(tgt as u64 << 32 | c as u64);
            let nc = self.tm.not(c);
            other = self.tm.and(other, nc);
        }
        out.push(t.t0 as u64 << 32 | other as u64);
    }

    pub(module) fn wide_law(self: &Self, d: DefId) bool {
        let wide = self.wuint.node != NODE_NONE && (d.module == self.wuint.mid || d.module == self.wint.mid);
        let soft = self.wflt.node != NODE_NONE && d.module == self.wflt.mid;
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !wide && !soft || !self.pkg().modules.at(
            d.module as usize,
        ).has_ast {
            return false;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION || !a.ext(d.node).function.is_lemma() {
            return false;
        }
        let c = a.container_of(d.node);
        if c == NODE_NONE || a.at_const(c).kind != NodeKind::NODE_EXTEND {
            return false;
        }
        let name = self.text(d.module, a.at_const(a.ext_name(d.node)).span);
        return name.starts_with("less_") || soft && (name.starts_with("equiv_") || name == "hash_equiv");
    }

    pub(module) fn wide_kind(self: &Self, d: DefId) u8 {
        let core = self.wcore.node != NODE_NONE && d.module == self.wcore.mid;
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || self.wuint.node == NODE_NONE || d.module != self.wuint.mid && d.module != self.wint.mid && !core || !self.pkg().modules.at(
            d.module as usize,
        ).has_ast {
            return 0;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return 0;
        }
        let c = a.container_of(d.node);
        if c == NODE_NONE || a.at_const(c).kind != NodeKind::NODE_EXTEND {
            return 0;
        }
        let name = self.text(d.module, a.at_const(a.ext_name(d.node)).span);
        if core {
            return if name == "wrapping_add" {
                WK_WADD
            } else if name == "wrapping_sub" {
                WK_WSUB
            } else if name == "wrapping_mul" {
                WK_WMUL
            } else if name == "wrapping_neg" {
                WK_WNEG
            } else if name == "rotate_left" {
                WK_ROTL
            } else if name == "rotate_right" {
                WK_ROTR
            } else if name == "leading_zeros" {
                WK_CLZ
            } else if name == "trailing_zeros" {
                WK_CTZ
            } else if name == "count_ones" {
                WK_POPCNT
            } else {
                0
            };
        }
        return if name == "from" {
            WK_FROM
        } else if name == "to_u64" || name == "to_i64" {
            WK_TO
        } else if name == "cast_unsigned" || name == "cast_signed" {
            WK_CAST
        } else if name == "zero" {
            WK_ZERO
        } else if name == "one" {
            WK_ONE
        } else if name == "max" {
            WK_MAX
        } else if name == "min" {
            WK_MIN
        } else if name == "from_u64" {
            WK_FROM_U64
        } else if name == "is_zero" {
            WK_IS_ZERO
        } else if name == "is_negative" {
            WK_IS_NEG
        } else if name == "to_unsigned" {
            WK_TO_U
        } else if name == "from_unsigned" {
            WK_FROM_U
        } else if name == "bit" {
            WK_BIT
        } else if name == "bit_length" {
            WK_BIT_LEN
        } else if name == "limb" {
            WK_LIMB
        } else if name == "set_limb" {
            WK_SET_LIMB
        } else if name == "divmod" {
            WK_DIVMOD
        } else if name == "wrapping_add" {
            WK_WADD
        } else if name == "wrapping_sub" {
            WK_WSUB
        } else if name == "wrapping_mul" {
            WK_WMUL
        } else if name == "wrapping_neg" {
            WK_WNEG
        } else if name == "eq" {
            WK_EQ
        } else if name == "cmp" {
            WK_CMP
        } else if name == "add" {
            WK_ADD
        } else if name == "sub" {
            WK_SUB
        } else if name == "mul" {
            WK_MUL
        } else if name == "div" {
            WK_DIV
        } else if name == "rem" {
            WK_REM
        } else if name == "bit_and" {
            WK_AND
        } else if name == "bit_or" {
            WK_OR
        } else if name == "bit_xor" {
            WK_XOR
        } else if name == "bit_not" {
            WK_NOT
        } else if name == "shl" {
            WK_SHL
        } else if name == "shr" {
            WK_SHR
        } else {
            0
        };
    }

    fn wide_mut_target(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        t: &ir::Terminator,
        j: u32,
        all: bool,
    ) (u64, TypeId) {
        let oid = cb.oper_arg((t.args_start + j) as usize);
        let op = cb.operand(oid);
        if op.kind == ir::OP_CONST || op.ty == TYPE_NONE {
            return MA_UNKNOWN, TYPE_NONE;
        }
        let oy = *self.ast_of(cm).type_at(op.ty);
        if oy.kind != TypeKind::TYPE_REFERENCE {
            return MA_PLACE << 32 | op.data as u64, op.ty;
        }
        let x = self.operand(cb, cm, state, oid, all);
        if self.tm.at(x).op == T_MREF && self.tm.at(x).a as usize < state.len() {
            return MA_SLOT << 32 | self.tm.at(x).a as u64, oy.as_data.elem;
        }
        return MA_UNKNOWN, TYPE_NONE;
    }

    pub(module) fn wide_mut_op(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pc: &mut Vector<u32>,
        t: &ir::Terminator,
        all: bool,
        _ovf: u8,
        key: u64,
        sp: tok::Span,
    ) bool {
        let k = self.wide_kind(t.callee);
        if k != WK_SET_LIMB && k != WK_DIVMOD {
            return false;
        }
        if t.args_len != 3 {
            return false;
        }
        if k == WK_SET_LIMB {
            let (ma, sty) = self.wide_mut_target(cb, cm, state, t, 0, all);
            if ma == MA_UNKNOWN {
                return false;
            }
            let (sw, ssg) = self.ty_of(cm, sty);
            if sw <= W_BOOL || exact_w(sw) {
                return false;
            }
            let cur = if ma >> 32 == MA_PLACE {
                self.read_place(cb, cm, state, (ma & 0xFFFFFFFFu64) as u32, all)
            } else {
                state[(ma & 0xFFFFFFFFu64) as usize]
            };
            let idx = self.operand(cb, cm, state, cb.oper_arg((t.args_start + 1) as usize), all);
            let val = self.operand(cb, cm, state, cb.oper_arg((t.args_start + 2) as usize), all);
            if !self.tm.is_int(cur) || !self.tm.is_int(idx) || !self.tm.is_int(val) {
                return false;
            }
            let ucur = pick(ssg, self.tm.unary(T_CAST, cur, sw, false), cur);
            let limbs = (sw as usize + 63) / 64;
            let it = self.tm.at(idx);
            let mut nv = NONE;
            if it.op == T_INT {
                let ix = self.tm.num(&it).to_i64();
                if ix < 0 || ix as usize >= limbs {
                    nv = cur;
                } else if sw <= 64 && ix == 0 {
                    nv = self.wide_cast(pc, val, sw, ssg);
                } else {
                    let lo = ix as usize * 64;
                    let hi = (lo + 64).min(sw as usize);
                    let one = Num::one();
                    let lm = (one << hi - lo) - one << lo;
                    let all_ones = (one << sw as usize) - one;
                    let clr_mask = self.tm.int(all_ones ^ lm, sw, false);
                    let keep_mask = self.tm.int(lm, sw, false);
                    let cleared = self.tm.arith(T_BAND, ucur, clr_mask, sw, false);
                    let vwide = self.wide_cast(pc, val, sw, false);
                    let placed = if lo == 0 {
                        self.tm.arith(T_BAND, vwide, keep_mask, sw, false)
                    } else {
                        let sh = self.tm.int(wide(lo as i64), self.pw, false);
                        let sl = self.tm.make_kix(T_SHL, vwide, sh, sw, false, 1);
                        self.tm.arith(T_BAND, sl, keep_mask, sw, false)
                    };
                    let ures = self.tm.arith(T_BOR, cleared, placed, sw, false);
                    nv = pick(ssg, self.tm.unary(T_CAST, ures, sw, true), ures);
                }
            }
            if nv == NONE {
                return false;
            }
            if ma >> 32 == MA_PLACE {
                self.write_place(cb, cm, state, (ma & 0xFFFFFFFFu64) as u32, nv, all);
            } else {
                state.set((ma & 0xFFFFFFFFu64) as usize, nv);
            }
            if t.dests_len == 1 {
                self.write_place(cb, cm, state, cb.dest_arg(t.dests_start as usize), NONE, all);
            }
            return true;
        }
        if t.dests_len != 1 {
            return false;
        }
        let rty = cb.place(cb.dest_arg(t.dests_start as usize)).ty;
        let (w, sg) = self.ty_of(cm, rty);
        if w <= W_BOOL || exact_w(w) {
            return false;
        }
        let (ma, mty) = self.wide_mut_target(cb, cm, state, t, 2, all);
        let (mw, msg) = self.ty_of(cm, mty);
        if ma == MA_UNKNOWN || mw != w || msg != sg {
            return false;
        }
        let mut xs: [u32; 2] = [NONE, NONE];
        for j in 0u32..2 {
            let oid = cb.oper_arg((t.args_start + j) as usize);
            let mut x = self.operand(cb, cm, state, oid, all);
            let oy = *self.ast_of(cm).type_at(cb.operand(oid).ty);
            if oy.kind == TypeKind::TYPE_REFERENCE && (!self.autoref(cb, cm, t, j) || !self.tm.is_int(x)) {
                x = self.deref(state, x, cm, oy.as_data.elem);
            }
            if !self.tm.is_int(x) {
                return false;
            }
            xs[j as usize] = x;
        }
        let (a, b) = (xs[0], xs[1]);
        let z = self.tm.int(Num::zero(), self.tm.at(b).w, self.tm.at(b).sg);
        let nz = self.tm.cmp(T_NE, b, z);
        self.check_fact(pc, nz, key, sp);
        let q = self.divided(pc, true, a, b, w, sg);
        let r = self.divided(pc, false, a, b, w, sg);
        if ma >> 32 == MA_PLACE {
            self.write_place(cb, cm, state, (ma & 0xFFFFFFFFu64) as u32, r, all);
        } else {
            state.set((ma & 0xFFFFFFFFu64) as usize, r);
        }
        self.write_place(cb, cm, state, cb.dest_arg(t.dests_start as usize), q, all);
        return true;
    }

    // Symbolically interprets `std::wide` fixed-width big-integer calls (`u128`/`i128`/`u256`/`i256`:
    // constants, conversions, bit/limb queries, comparisons, wrapping/checked arithmetic, shifts, and bit ops),
    // discharging overflow/div-by-zero/shift-range proof obligations according to `ovf`.
    pub(module) fn wide_op(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pc: &mut Vector<u32>,
        t: &ir::Terminator,
        all: bool,
        ovf: u8,
        key: u64,
        sp: tok::Span,
    ) u32 {
        let k = self.wide_kind(t.callee);
        if k == 0 || k == WK_SET_LIMB || k == WK_DIVMOD || t.dests_len != 1 {
            return NONE;
        }
        let n: u32 = if k >= WK_ZERO && k <= WK_MIN {
            0
        } else if k == WK_FROM || k == WK_TO || k == WK_CAST || k == WK_NOT || k == WK_WNEG || k == WK_CLZ || k == WK_CTZ || k == WK_POPCNT || k == WK_FROM_U64 || k == WK_IS_ZERO || k == WK_IS_NEG || k == WK_TO_U || k == WK_FROM_U || k == WK_BIT_LEN {
            1
        } else {
            2
        };
        if t.args_len != n {
            return NONE;
        }
        let rty = cb.place(cb.dest_arg(t.dests_start as usize)).ty;
        // Phase 1: nullary constants (`zero`, `one`, `max`, `min`), conversions, bit/limb queries, and comparisons.
        let (w, sg) = self.ty_of(cm, rty);
        if k >= WK_ZERO && k <= WK_MIN {
            if w <= W_BOOL || exact_w(w) {
                return NONE;
            }
            let one = Num::one();
            let v = if k == WK_ZERO || k == WK_MIN && !sg {
                Num::zero()
            } else if k == WK_ONE {
                one
            } else if k == WK_MAX {
                pick(sg, (one << w as usize - 1) - one, (one << w as usize) - one)
            } else {
                Num::zero() - (one << w as usize - 1)
            };
            return self.tm.int(v, w, sg);
        }
        let mut xs: [u32; 2] = [NONE, NONE];
        for j in 0..n {
            let oid = cb.oper_arg((t.args_start + j) as usize);
            let mut x = self.operand(cb, cm, state, oid, all);
            let oy = *self.ast_of(cm).type_at(cb.operand(oid).ty);
            if oy.kind == TypeKind::TYPE_REFERENCE && (!self.autoref(cb, cm, t, j) || !self.tm.is_int(x)) {
                x = self.deref(state, x, cm, oy.as_data.elem);
            }
            if !self.tm.is_int(x) {
                return NONE;
            }
            xs[j as usize] = x;
        }
        let a = xs[0];
        let b = xs[1];
        if k == WK_FROM {
            return self.widened(a, w, sg);
        }
        if k == WK_TO && w == 64 || (k == WK_CAST || k == WK_FROM_U64) && w > W_BOOL && !exact_w(w) {
            return self.wide_cast(pc, a, w, sg);
        }
        if k == WK_TO_U || k == WK_FROM_U {
            let aw = self.tm.at(a).w;
            return pick(w > W_BOOL && !exact_w(w) && aw == w, self.tm.unary(T_CAST, a, w, sg), NONE);
        }
        if k == WK_IS_ZERO || k == WK_IS_NEG {
            let at = self.tm.at(a);
            if at.w <= W_BOOL || exact_w(at.w) {
                return NONE;
            }
            let z = self.tm.int(Num::zero(), at.w, at.sg);
            return pick(k == WK_IS_ZERO, self.tm.cmp(T_EQ, a, z), self.tm.cmp(T_LT, a, z));
        }
        if k == WK_BIT {
            let at = self.tm.at(a);
            if at.w <= W_BOOL || exact_w(at.w) {
                return NONE;
            }
            let u = pick(at.sg, self.tm.unary(T_CAST, a, at.w, false), a);
            let sh = self.tm.make_kix(T_SHR, u, b, at.w, false, 1);
            let one = self.tm.int(Num::one(), at.w, false);
            let z = self.tm.int(Num::zero(), at.w, false);
            let bit = self.tm.arith(T_BAND, sh, one, at.w, false);
            return self.tm.cmp(T_NE, bit, z);
        }
        if k == WK_BIT_LEN {
            let at = self.tm.at(a);
            if at.w <= W_BOOL || exact_w(at.w) || w <= W_BOOL {
                return NONE;
            }
            let u = pick(at.sg, self.tm.unary(T_CAST, a, at.w, false), a);
            return self.tm.clz(u, 1, w, sg);
        }
        if k == WK_LIMB {
            let at = self.tm.at(a);
            if at.w <= W_BOOL || exact_w(at.w) || w != 64 || sg {
                return NONE;
            }
            let u = pick(at.sg, self.tm.unary(T_CAST, a, at.w, false), a);
            let bt = self.tm.at(b);
            if bt.op == T_INT {
                let ix = self.tm.num(&bt).to_i64();
                if ix < 0 || ix * 64 >= at.w as i64 {
                    return self.tm.int(Num::zero(), 64, false);
                }
                if ix == 0 {
                    return self.wide_cast(pc, u, 64, false);
                }
                let sh = self.tm.int(wide(ix * 64), self.pw, false);
                let sr = self.tm.make_kix(T_SHR, u, sh, at.w, false, 1);
                return self.wide_cast(pc, sr, 64, false);
            }
            return NONE;
        }
        if k == WK_EQ {
            return self.tm.cmp(T_EQ, a, b);
        }
        if k == WK_CMP {
            return pick(w > W_BOOL, self.tm.ord(a, b, w, sg), NONE);
        }
        if w <= W_BOOL || exact_w(w) || w > 64 && k >= WK_ROTL && k <= WK_POPCNT {
            return NONE;
        }
        // Phase 2: wrapping/bit-rotation/counting ops and checked arithmetic (`+`, `-`, `*`, `/`, `%`, shifts).
        if k >= WK_WADD && k <= WK_WNEG {
            let e = if k == WK_WNEG {
                self.tm.neg(a, w, sg)
            } else {
                self.tm.arith(pick(k == WK_WADD, T_ADD, pick(k == WK_WSUB, T_SUB, T_MUL)), a, b, w, sg)
            };
            if k == WK_WMUL {
                self.product_facts(pc, e);
            }
            let r = self.tm.unary(T_CAST, e, w, sg);
            let _ = self.wrap_facts(pc, r);
            return r;
        }
        if k == WK_ROTL || k == WK_ROTR {
            return self.rotated(k == WK_ROTL, a, b, w, sg);
        }
        if k == WK_CLZ || k == WK_CTZ {
            return self.zeros(pc, k == WK_CLZ, a, w, sg);
        }
        if k == WK_POPCNT {
            return self.ones(pc, a, w, sg);
        }
        if k == WK_ADD || k == WK_SUB || k == WK_MUL {
            let op = if k == WK_ADD {
                T_ADD
            } else if k == WK_SUB {
                T_SUB
            } else {
                T_MUL
            };
            let e = self.tm.arith(op, a, b, w, sg);
            return self.checked(e, pc, ovf, key, sp, NONE);
        }
        if k == WK_DIV || k == WK_REM {
            let z = self.tm.int(Num::zero(), self.tm.at(b).w, self.tm.at(b).sg);
            let nz = self.tm.cmp(T_NE, b, z);
            self.check_fact(pc, nz, key, sp);
            return self.divided(pc, k == WK_DIV, a, b, w, sg);
        }
        if k == WK_NOT {
            return self.tm.unary(T_BNOT, a, w, sg);
        }
        if k == WK_SHL || k == WK_SHR {
            let at = self.tm.at(a);
            let bt = self.tm.at(b);
            if at.op == T_INT && bt.op == T_INT {
                if bt.k_ix == 0 || at.k_ix == 0 {
                    return a;
                }
                if self.tm.num(&bt).is_negative() || self.tm.num(&bt) >= wide(w) {
                    let v = pick(k == WK_SHR && sg && self.tm.num(&at).is_negative(), wide(-1), Num::zero());
                    return self.tm.int(v, w, sg);
                }
                if w as usize < NUM_BITS {
                    let c = self.tm.num(&bt).to_i64() as usize;
                    let base = Num::one().shl(w as usize);
                    let mask = base - Num::one();
                    let raw = if self.tm.num(&at).is_negative() {
                        self.tm.num(&at) + base
                    } else {
                        self.tm.num(&at)
                    };
                    let res = if k == WK_SHL {
                        let u = raw.shl(c) & mask;
                        if sg && u.bit(w as usize - 1) {
                            u - base
                        } else {
                            u
                        }
                    } else if sg && self.tm.num(&at).is_negative() {
                        let d = Num::one().shl(c);
                        self.tm.num(&at).div_euclid(&d)
                    } else {
                        raw.shr(c)
                    };
                    return self.tm.int(res, w, sg);
                }
            }
            let r = self.tm.make_kix(pick(k == WK_SHL, T_SHL, T_SHR), a, b, w, sg, 1);
            self.shifted(pc, r);
            return r;
        }
        let op = if k == WK_AND {
            T_BAND
        } else if k == WK_OR {
            T_BOR
        } else {
            T_BXOR
        };
        return self.tm.arith(op, a, b, w, sg);
    }

    fn secret_elem(self: &Self, m: ModuleId, ty: TypeId) (u16, bool) {
        if self.secd == NODE_NONE || ty == TYPE_NONE {
            return W_OTHER, false;
        }
        let (m1, t1) = self.resolve(m, ty);
        let mut y = *self.ast_of(m1).type_at(t1);
        if y.kind == TypeKind::TYPE_REFERENCE {
            y = *self.ast_of(m1).type_at(y.as_data.elem);
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return W_OTHER, false;
        }
        let inst = self.ast_of(m1).instance(y.as_data.inst);
        if inst.module != self.secm as ModuleId || inst.decl != self.secd || inst.n != 1 || self.float_w(
            m1,
            inst.args[0],
        ) != 0 {
            return W_OTHER, false;
        }
        return self.ty_of(m1, inst.args[0]);
    }

    pub(module) fn float_call(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        t: &ir::Terminator,
        all: bool,
    ) u32 {
        let d = t.callee;
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || t.args_len == 0 || t.args_len > 3 {
            return NONE;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return NONE;
        }
        let ext = a.ext(d.node).function.is_extern();
        let c = a.container_of(d.node);
        let method = self.wcore.node != NODE_NONE && d.module == self.wcore.mid && c != NODE_NONE && a.at_const(c).kind == NodeKind::NODE_EXTEND;
        let in_flt = self.wflt.node != NODE_NONE && d.module == self.wflt.mid && c == NODE_NONE;
        if !ext && !method && !in_flt {
            return NONE;
        }
        let sp_name = a.at_const(a.ext_name(d.node)).span;
        let full = self.pkg().source_of(d.module as usize).slice(sp_name.start as usize, sp_name.end as usize);
        if in_flt && t.args_len == 1 {
            let oid = cb.oper_arg(t.args_start as usize);
            if full == "f32_bits" || full == "f32_from_bits" || full == "f64_bits" || full == "f64_from_bits" {
                return self.operand(cb, cm, state, oid, all);
            }
            if full == "sc_f16_to_f32" {
                let x = self.operand(cb, cm, state, oid, all);
                return pick(
                    self.tm.at(x).w == 16 && !self.tm.at(x).sg,
                    self.tm.fconv(T_FCVT, x, 32, false, host_fd(32) | 10u64 << 32),
                    NONE,
                );
            }
            if full == "sc_f32_to_f16" {
                let x = self.operand(cb, cm, state, oid, all);
                return pick(self.tm.at(x).w == 32, self.tm.fconv(T_FCVT, x, 16, false, 10u64 | host_fd(32) << 32), NONE);
            }
            if !ext {
                return NONE;
            }
        }
        if method && t.args_len == 1 && (full == "to_bits" || full == "from_bits") {
            let oid = cb.oper_arg(t.args_start as usize);
            let rty = cb.place(cb.dest_arg(t.dests_start as usize)).ty;
            let (fty, ity) = pick(full == "to_bits", (cb.operand(oid).ty, rty), (rty, cb.operand(oid).ty));
            let fw = self.float_w(cm, fty);
            let (iw, isg) = self.ty_of(cm, ity);
            if fw == 0 || iw != fw || isg {
                return NONE;
            }
            return self.operand(cb, cm, state, oid, all);
        }
        let fw = self.float_w(cm, cb.operand(cb.oper_arg(t.args_start as usize)).ty);
        if fw == 0 {
            return NONE;
        }
        let name = if method {
            if full == "abs" {
                "fabs"
            } else if full == "mul_add" {
                "fma"
            } else if full == "round_ties_even" {
                "nearbyint"
            } else {
                full
            }
        } else if fw == 32 && full.ends_with("f") {
            full.slice(0, full.len() - 1)
        } else if fw == 32 {
            return NONE;
        } else {
            full
        };
        let n = t.args_len;
        let one_arg = name == "sqrt" || name == "fabs" || name == "round" || name == "nearbyint" || name == "floor" || name == "ceil" || name == "trunc";
        let want: u32 = if one_arg || method && (name == "recip" || name == "fract" || class_of(name) != 0) {
            1
        } else if name == "copysign" {
            2
        } else if name == "fma" {
            3
        } else {
            0
        };
        if want == 0 || n != want {
            return NONE;
        }
        let mut xs: [u32; 3] = [0; 3];
        for j in 0..n {
            let oid = cb.oper_arg((t.args_start + j) as usize);
            if self.float_w(cm, cb.operand(oid).ty) != fw {
                return NONE;
            }
            xs[j as usize] = self.operand(cb, cm, state, oid, all);
        }
        let fd = host_fd(fw);
        return if name == "sqrt" {
            self.tm.fconv(T_FSQRT, xs[0], fw, false, fd)
        } else if name == "round" || name == "nearbyint" || name == "floor" || name == "ceil" || name == "trunc" {
            let md = pick(
                name == "round",
                FR_ROUND,
                pick(
                    name == "nearbyint",
                    FR_EVEN,
                    pick(name == "floor", FR_FLOOR, pick(name == "ceil", FR_CEIL, FR_TRUNC)),
                ),
            );
            self.tm.frint(xs[0], md, fw, fd)
        } else if name == "fabs" {
            self.tm.fabs(xs[0], fw)
        } else if name == "copysign" {
            self.tm.fcopysign(xs[0], xs[1], fw)
        } else if name == "recip" {
            let one = self.tm.int(u64_val(pick(fw == 32, 1.0f32.to_bits(), 1.0f64.to_bits())), fw, false);
            let r = self.fquot(one, xs[0], fw, fd);
            let e = self.tm.farith(T_FDIV, one, xs[0], fw, fd);
            self.tm.set_shape(r, e);
            r
        } else if name == "fract" {
            let tr = self.tm.frint(xs[0], FR_TRUNC, fw, fd);
            let nt = self.tm.fneg(tr, fw);
            let r0 = self.fsum(xs[0], nt, fw, fd);
            let r = self.reassoc(cb, T_FADD, r0, xs[0], nt, fw, fd);
            let e = self.tm.farith(T_FADD, xs[0], nt, fw, fd);
            self.tm.set_shape(r, e);
            r
        } else if name == "fma" {
            let mut fv = self.take_u32();
            fv.push(xs[0]);
            fv.push(xs[1]);
            fv.push(xs[2]);
            let r = self.tm.ffma(&fv, fw, fd);
            self.put_u32(fv);
            r
        } else {
            self.float_class(class_of(name), xs[0], fw, fd)
        };
    }

    pub(module) fn soft_kind(self: &Self, d: DefId) u8 {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || self.wflt.node == NODE_NONE || d.module != self.wflt.mid || !self.pkg().modules.at(
            d.module as usize,
        ).has_ast {
            return 0;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return 0;
        }
        let c = a.container_of(d.node);
        if c == NODE_NONE || a.at_const(c).kind != NodeKind::NODE_EXTEND {
            return 0;
        }
        let ty = a.type_at(a.type_of(a.ext(c).extend_def.target_type));
        if ty.kind != TypeKind::TYPE_INSTANCE || a.instance(ty.as_data.inst).decl != self.wflt.node {
            return 0;
        }
        return soft_of(self.text(d.module, a.at_const(a.ext_name(d.node)).span));
    }

    pub(module) fn soft_op(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        t: &ir::Terminator,
        all: bool,
    ) u32 {
        let k = self.soft_kind(t.callee);
        if k == 0 || t.dests_len != 1 || t.args_len > 3 {
            return NONE;
        }
        if self.soft_rank_cap != 0 && soft_rank(k) >= self.soft_rank_cap {
            return NONE;
        }
        let rty = cb.place(cb.dest_arg(t.dests_start as usize)).ty;
        let (rw, rfd) = self.soft_fmt(cm, rty);
        let mut xs = Vector::<u32>::with_capacity(3);
        let mut fw: [u16; 3] = [0, 0, 0];
        let mut fds: [u64; 3] = [0, 0, 0];
        for j in 0..t.args_len {
            let oid = cb.oper_arg((t.args_start + j) as usize);
            let mut x = self.operand(cb, cm, state, oid, all);
            let mut oty = cb.operand(oid).ty;
            let oy = *self.ast_of(cm).type_at(oty);
            if oy.kind == TypeKind::TYPE_REFERENCE && (!self.autoref(cb, cm, t, j) || !self.tm.is_int(x) && !self.tm.is_bool(
                x,
            )) {
                x = self.deref(state, x, cm, oy.as_data.elem);
                oty = oy.as_data.elem;
            } else if oy.kind == TypeKind::TYPE_REFERENCE {
                oty = oy.as_data.elem;
            }
            let (w0, f0) = self.soft_fmt(cm, oty);
            fw[j as usize] = w0;
            fds[j as usize] = f0;
            if !self.tm.is_int(x) && !self.tm.is_bool(x) {
                return NONE;
            }
            xs.push(x);
        }
        return self.soft_model_of(k, &xs, &fw, &fds, rw, rfd, cm, rty);
    }

    pub(module) fn soft_model_of(
        self: &mut Self,
        k: u8,
        xs: &Vector<u32>,
        fw: &[u16; 3],
        fds: &[u64; 3],
        rw: u16,
        rfd: u64,
        cm: ModuleId,
        rty: TypeId,
    ) u32 {
        let n = xs.len();
        if k >= SK_CLASS {
            return pick(n == 1 && fw[0] != 0, self.float_class(k - SK_CLASS, xs[0], fw[0], fds[0]), NONE);
        }
        if k == SK_NEG || k == SK_ABS || k == SK_COPYSIGN {
            if rw == 0 || fw[0] != rw || n != pick(k == SK_COPYSIGN, 2usize, 1) {
                return NONE;
            }
            return if k == SK_NEG {
                self.tm.fneg(xs[0], rw)
            } else if k == SK_ABS {
                self.tm.fabs(xs[0], rw)
            } else {
                self.tm.fcopysign(xs[0], xs[1], rw)
            };
        }
        if k == SK_EQ || k == SK_CMP {
            if n != 2 || fw[0] == 0 || fw[1] != fw[0] {
                return NONE;
            }
            if k == SK_EQ {
                return self.tm.cmp(T_EQ, xs[0], xs[1]);
            }
            let (w, sg) = self.ty_of(cm, rty);
            let ka = self.tm.fkey(xs[0], fw[0], fds[0]);
            let kb = self.tm.fkey(xs[1], fw[0], fds[0]);
            return pick(w > W_BOOL, self.tm.ord(ka, kb, w, sg), NONE);
        }
        if k == SK_TO_RAW || k == SK_FROM_RAW {
            let (w, sg) = self.ty_of(cm, rty);
            let xw = self.tm.at(xs[0]).w;
            return pick(n == 1 && w == xw && !sg && !self.tm.at(xs[0]).sg, xs[0], NONE);
        }
        if k >= SK_ZERO {
            return self.soft_const(k, xs, rw, rfd);
        }
        if self.fmath() != 0 {
            return NONE;
        }
        if k == SK_IEQ || k == SK_ILT || k == SK_ILE {
            if n != 2 || fw[0] == 0 || fw[1] != fw[0] {
                return NONE;
            }
            let op = pick(k == SK_IEQ, T_FEQ, pick(k == SK_ILT, T_FLT, T_FLE));
            return self.tm.fcmp(op, xs[0], xs[1], fds[0]);
        }
        if k == SK_TO_F32 || k == SK_TO_F64 {
            let hw = pick(k == SK_TO_F32, 32u16, 64u16);
            return pick(n == 1 && fw[0] != 0, self.tm.fconv(T_FCVT, xs[0], hw, false, host_fd(hw) | fds[0] << 32), NONE);
        }
        if rw == 0 {
            return NONE;
        }
        if k == SK_FROM_F32 || k == SK_FROM_F64 {
            let hw = pick(k == SK_FROM_F32, 32u16, 64u16);
            return pick(
                n == 1 && self.tm.at(xs[0]).w == hw,
                self.tm.fconv(T_FCVT, xs[0], rw, false, rfd | host_fd(hw) << 32),
                NONE,
            );
        }
        if k == SK_CONVERT {
            return pick(n == 1 && fw[0] != 0, self.tm.fconv(T_FCVT, xs[0], rw, false, rfd | fds[0] << 32), NONE);
        }
        if k == SK_FROM_UINT || k == SK_FROM_INT {
            let xw = self.tm.at(xs[0]).w;
            return pick(n == 1 && xw > W_BOOL && !exact_w(xw), self.tm.fconv(T_ITOF, xs[0], rw, false, rfd), NONE);
        }
        for j in 0..n {
            if fw[j] != rw || fds[j] != rfd {
                return NONE;
            }
        }
        return if k >= SK_ADD && k <= SK_REM && n == 2 {
            if k == SK_SUB {
                let nb = self.tm.fneg(xs[1], rw);
                self.tm.farith(T_FADD, xs[0], nb, rw, rfd)
            } else {
                let op = if k == SK_ADD {
                    T_FADD
                } else if k == SK_MUL {
                    T_FMUL
                } else if k == SK_DIV {
                    T_FDIV
                } else {
                    T_FREM
                };
                self.tm.farith(op, xs[0], xs[1], rw, rfd)
            }
        } else if k == SK_SQRT && n == 1 {
            self.tm.fconv(T_FSQRT, xs[0], rw, false, rfd)
        } else if k == SK_FMA && n == 3 {
            self.tm.ffma(xs, rw, rfd)
        } else if k >= SK_TRUNC && k <= SK_EVEN && n == 1 {
            let md = if k == SK_TRUNC {
                FR_TRUNC
            } else if k == SK_FLOOR {
                FR_FLOOR
            } else if k == SK_CEIL {
                FR_CEIL
            } else if k == SK_ROUND {
                FR_ROUND
            } else {
                FR_EVEN
            };
            self.tm.frint(xs[0], md, rw, rfd)
        } else {
            NONE
        };
    }

    fn soft_const(self: &mut Self, k: u8, xs: &Vector<u32>, w: u16, fd: u64) u32 {
        if w == 0 {
            return NONE;
        }
        let m = (fd & 0xFFFF) as usize;
        let e = w as usize - 1 - m;
        let fo = (fd & FD_FINITE) != 0;
        let (sb, mg) = Terms::fsign_num(w);
        let one = Num::one();
        let ef = (one << e) - one << m;
        let mut neg = false;
        let mut neg_sym = NONE;
        if k == SK_INF || k == SK_MAX {
            if xs.len() != 1 || !self.tm.is_bool(xs[0]) {
                return NONE;
            }
            if self.tm.at(xs[0]).op == T_BOOL {
                neg = !(self.tm.ref_at(xs[0]).k_ix == 0);
            } else {
                neg_sym = xs[0];
            }
        } else if xs.len() != 0 {
            return NONE;
        }
        let v = if k == SK_ZERO {
            Num::zero()
        } else if k == SK_NEG_ZERO {
            sb
        } else if k == SK_ONE {
            (one << e - 1) - one << m
        } else if k == SK_INF {
            if fo {
                return NONE;
            }
            ef
        } else if k == SK_NAN {
            pick(fo, mg, ef | one << m - 1)
        } else if k == SK_MAX {
            pick(fo, mg - one, ef - one)
        } else {
            one
        };
        if neg_sym != NONE {
            let base = self.tm.int(v, w, false);
            let bit = self.tm.unary(T_CAST, neg_sym, w, false);
            let sh = self.tm.int(wide(w as i64 - 1), self.pw, false);
            let sbit = self.tm.make_kix(T_SHL, bit, sh, w, false, 1);
            return self.tm.arith(T_BOR, base, sbit, w, false);
        }
        return self.tm.int(pick(neg, v | sb, v), w, false);
    }

    pub(module) fn float_class(self: &mut Self, c: u8, x: u32, w: u16, fd: u64) u32 {
        let m = (fd & 0xFFFF) as usize;
        let e = w as usize - 1 - m;
        let fo = (fd & FD_FINITE) != 0;
        let (sb, _mg) = Terms::fsign_num(w);
        if c == FC_NEG || c == FC_POS {
            let s = self.tm.int(sb, w, false);
            return pick(c == FC_NEG, self.tm.cmp(T_LE, s, x), self.tm.cmp(T_LT, x, s));
        }
        let one = Num::one();
        let mag = self.tm.fabs(x, w);
        let zero = self.tm.int(Num::zero(), w, false);
        let inf = self.tm.int((one << e) - one << m, w, false);
        let norm = self.tm.int(one << m, w, false);
        let num = self.tm.fcmp(T_FEQ, x, x, fd);
        return if c == FC_NAN {
            self.tm.not(num)
        } else if c == FC_INF {
            pick(fo, self.tm.boolean(false), self.tm.fcmp(T_FEQ, mag, inf, fd))
        } else if c == FC_FINITE {
            pick(fo, num, self.tm.fcmp(T_FLT, mag, inf, fd))
        } else if c == FC_ZERO {
            self.tm.fcmp(T_FEQ, mag, zero, fd)
        } else if c == FC_NORMAL {
            let lo = self.tm.fcmp(T_FLE, norm, mag, fd);
            let hi = pick(fo, num, self.tm.fcmp(T_FLT, mag, inf, fd));
            self.tm.and(lo, hi)
        } else {
            let lo = self.tm.fcmp(T_FLT, zero, mag, fd);
            let hi = self.tm.fcmp(T_FLT, mag, norm, fd);
            self.tm.and(lo, hi)
        };
    }

    pub(module) fn secret_op(
        self: &mut Self,
        cb: &ir::CoreBody,
        cm: ModuleId,
        state: &mut Vector<u32>,
        pc: &mut Vector<u32>,
        t: &ir::Terminator,
        all: bool,
    ) u32 {
        let d = t.callee;
        if self.secm < 0 || d.module != self.secm as ModuleId || d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || t.args_len == 0 || t.args_len > 3 {
            return NONE;
        }
        let a = self.ast_of(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
            return NONE;
        }
        let sp_name = a.at_const(a.ext_name(d.node)).span;
        let name = self.pkg().source_of(d.module as usize).slice(sp_name.start as usize, sp_name.end as usize);
        let rty = cb.place(cb.dest_arg(t.dests_start as usize)).ty;
        let (rw, _rsg) = self.secret_elem(cm, rty);
        let mut xs: [u32; 3] = [NONE, NONE, NONE];
        let mut ws: [u16; 3] = [W_OTHER, W_OTHER, W_OTHER];
        for j in 0..t.args_len {
            let oid = cb.oper_arg((t.args_start + j) as usize);
            let mut x = self.operand(cb, cm, state, oid, all);
            let oty = cb.operand(oid).ty;
            let oy = *self.ast_of(cm).type_at(oty);
            if !self.autoref(cb, cm, t, j) && oy.kind == TypeKind::TYPE_REFERENCE {
                x = self.deref(state, x, cm, oy.as_data.elem);
            }
            let (ew, _esg) = self.secret_elem(cm, oty);
            if ew != W_OTHER {
                let k0 = self.tm.int(Num::zero(), 64, false);
                x = self.sel(x, k0, ew, false);
            }
            xs[j as usize] = x;
            ws[j as usize] = ew;
        }
        let w = ws[0];
        let x = xs[0];
        let y = xs[1];
        let n = t.args_len;
        let v = if name == "new" && n == 1 && rw != W_OTHER {
            x
        } else if name == "declassify" && n == 1 && w != W_OTHER {
            return x;
        } else if n == 2 && w != W_OTHER && ws[1] == w && (name == "eq" || name == "ne" || name == "lt" || name == "le" || name == "gt" || name == "ge") {
            if name == "eq" {
                self.tm.cmp(T_EQ, x, y)
            } else if name == "ne" {
                self.tm.cmp(T_NE, x, y)
            } else if name == "lt" {
                self.tm.cmp(T_LT, x, y)
            } else if name == "le" {
                self.tm.cmp(T_LE, x, y)
            } else if name == "gt" {
                self.tm.cmp(T_LT, y, x)
            } else {
                self.tm.cmp(T_LE, y, x)
            }
        } else if name == "pick" && n == 3 && w == W_BOOL && ws[1] == rw && ws[2] == rw && rw != W_OTHER {
            let r = self.tm.var(rw, false);
            let e1 = self.tm.cmp(T_EQ, r, y);
            let e2 = self.tm.cmp(T_EQ, r, xs[2]);
            let nc = self.tm.not(x);
            let f1 = self.tm.or(nc, e1);
            let f2 = self.tm.or(x, e2);
            let f = self.tm.and(f1, f2);
            self.derive(pc, f, r);
            r
        } else if w == W_BOOL && rw == W_BOOL && (name == "bit_and" || name == "bit_or" || name == "bit_xor") && n == 2 {
            if name == "bit_and" {
                self.tm.and(x, y)
            } else if name == "bit_or" {
                self.tm.or(x, y)
            } else {
                self.tm.cmp(T_NE, x, y)
            }
        } else if w == W_BOOL && rw == W_BOOL && name == "bit_not" && n == 1 {
            self.tm.not(x)
        } else if w <= W_BOOL || w > 64 || rw == W_OTHER {
            return NONE;
        } else if (name == "rotate_left" || name == "rotate_right") && n == 2 && self.tm.is_int(y) {
            self.rotated(name == "rotate_left", x, y, w, false)
        } else if name == "cast" && n == 1 {
            if rw >= w {
                self.widened(x, rw, false)
            } else {
                self.tm.unary(T_CAST, x, rw, false)
            }
        } else if (name == "add" || name == "sub" || name == "mul") && n == 2 && ws[1] == w {
            let op = if name == "add" {
                T_ADD
            } else if name == "sub" {
                T_SUB
            } else {
                T_MUL
            };
            let e = self.tm.arith(op, x, y, w, false);
            self.tm.unary(T_CAST, e, w, false)
        } else if name == "neg" && n == 1 {
            let e = self.tm.neg(x, w, false);
            self.tm.unary(T_CAST, e, w, false)
        } else if (name == "bit_and" || name == "bit_or" || name == "bit_xor") && n == 2 && ws[1] == w {
            let op = if name == "bit_and" {
                T_BAND
            } else if name == "bit_or" {
                T_BOR
            } else {
                T_BXOR
            };
            self.tm.arith(op, x, y, w, false)
        } else if name == "bit_not" && n == 1 {
            self.tm.unary(T_BNOT, x, w, false)
        } else if (name == "shl" || name == "shr") && n == 2 && self.tm.is_int(y) {
            let yx = self.tm.at(y);
            let wv = self.tm.int(wide(w), yx.w, yx.sg);
            let c = self.tm.cmp(T_LT, y, wv);
            self.check_fact(pc, c, (cm as u64 & 0xFFFF) << 40 | 1 << 38 | t.span.start as u64, t.span);
            let r = self.tm.arith(pick(name == "shl", T_SHL, T_SHR), x, y, w, false);
            self.shifted(pc, r);
            r
        } else {
            return NONE;
        };
        let mut one = Vector::<u32>::with_capacity(1);
        one.push(v);
        return self.tm.pool(T_AGG, &one, Num::zero());
    }

    pub(module) fn note_float_facts(self: &mut Self, tag: u32, idx: u32, pc: &Vector<u32>, x: u32, fw: u16) {
        if self.facts_only || fw != 32 && fw != 64 || idx >= 0x00FFFFFF || x == NONE || self.tm.at(x).w != fw {
            return;
        }
        let fd = host_fd(fw);
        let nonnan = self.tm.not(self.float_class(FC_NAN, x, fw, fd));
        self.note_check(true, tag | ir::FF_NONNAN << 24 | idx, pc, nonnan);
        let finite = self.float_class(FC_FINITE, x, fw, fd);
        self.note_check(true, tag | ir::FF_FINITE << 24 | idx, pc, finite);
        let zero = self.tm.int(Num::zero(), fw, false);
        let nonneg = self.tm.fcmp(T_FLE, zero, x, fd);
        self.note_check(true, tag | ir::FF_NONNEG << 24 | idx, pc, nonneg);
        let (sb, _mg) = Terms::fsign_num(fw);
        let neg0 = self.tm.int(sb, fw, false);
        let no_neg0 = self.tm.cmp(T_NE, x, neg0);
        self.note_check(true, tag | ir::FF_NONEG0 << 24 | idx, pc, no_neg0);
    }
}
