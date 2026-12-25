// Legalization pass splitting `i128` SSA values into `(lo, hi)` `i64` pairs for arm64 and x86-64
// (`Package.pairs`). Consumes a `Body` and its RPO order; rebuilds into `out` with word-level
// arithmetic and little-endian paired accesses. Entry parameters and call results stay whole `i128`
// at ABI boundaries and are split or rejoined at use sites.
import lir::ir as *;
import lir::rebuild as rb;
import lir::eval as le;

/// Reusable state for splitting `i128` SSA values into `(lo, hi)` `i64` pairs.
/// Tables `lo`, `hi`, and `whole` are indexed by `rb::val_ix(ni, v)` and cleared per body;
/// non-`i128` values store their rewritten `Value` in `lo`.
pub(package) struct Pairs {
    ni: usize, // instruction count of source body (offset for `VPARAM` indices)
    lo: Vector<Value>, // low 64-bit word for `i128` values, or mapped value for other types
    hi: Vector<Value>, // high 64-bit word for `i128` values (`VNONE` otherwise)
    whole: Vector<Value>, // cached whole `i128` value at ABI boundaries (entry params, calls)
    w64: u32, // `out.words` offset of 128-bit constant `64`, or `NONE`
}

extend Pairs as rb::Rebuilder {
    fn is_split(self: &Self, t: u8) bool {
        return t == T_I128;
    }

    fn push_split_types(self: &Self, _t: u8, types: &mut Vector<u8>) {
        types.push(T_I64);
        types.push(T_I64);
    }

    fn bind_param(self: &mut Self, x: usize, t: u8, split: bool, p: u32) u32 {
        self.lo[x] = VPARAM | p;
        if split {
            self.hi[x] = VPARAM | p + 1;
            return 2;
        }
        if t == T_I128 {
            self.whole[x] = VPARAM | p;
        }
        return 1;
    }

    fn whole_val(self: &mut Self, b: &Body, out: &mut Body, i: u32, v: Value) Value {
        return self.arg(b, out, i, v);
    }

    fn push_edge_parts(self: &mut Self, _b: &Body, _out: &mut Body, _i: u32, a: Value, vs: &mut Vector<Value>) {
        let x = rb::val_ix(self.ni, a);
        vs.push(self.lo[x]);
        vs.push(self.hi[x]);
    }
}

extend Pairs {
    pub(package) fn new() Pairs {
        return Pairs {
            ni: 0,
            lo: Vector::<Value>::new(),
            hi: Vector::<Value>::new(),
            whole: Vector::<Value>::new(),
            w64: NONE,
        };
    }

    /// Split `i128` values in `b` (non-naked, `has_i128(b)`) into `out` in reverse postorder `order`
    /// (`rpo[k] == NONE` marks unreachable blocks, which become `O_UNREACHABLE`).
    pub(package) fn run(self: &mut Self, b: &Body, order: []u32, rpo: []u32, out: &mut Body) {
        let ni = b.insts.len();
        let n = ni + b.params.len();
        self.ni = ni;
        fill(&mut self.lo, n, VNONE);
        fill(&mut self.hi, n, VNONE);
        fill(&mut self.whole, n, VNONE);
        self.w64 = NONE;
        let mut sc = rb::Scratch::new();
        rb::init_blocks(self, &mut sc, b, rpo, out);
        for k_idx in 0..order.len() {
            let k = order[k_idx];
            let bk = b.blocks[k as usize];
            out.begin(k);
            if k == 0 {
                for q in bk.param_start..bk.param_start + bk.param_len as u32 {
                    let x = ni + q as usize;
                    if b.params[q as usize] == T_I128 {
                        let v = self.whole[x];
                        self.lo[x] = rb::un(b, out, bk.start, O_TRUNC, T_I64, v);
                        self.hi[x] = self.high(b, out, bk.start, v);
                    }
                }
            }
            for i in bk.start..bk.start + bk.len {
                self.inst(&mut sc, b, out, i);
            }
        }
        rb::remap_scopes(b, out, ni, &self.lo);
    }

    const fn ix(self: &Self, v: Value) usize {
        return rb::val_ix(self.ni, v);
    }

    const fn val(self: &Self, v: Value) Value {
        if v == VNONE {
            return VNONE;
        }
        if (v & VFLAG) != 0 {
            return VFLAG | self.lo[self.ix(v)];
        }
        return self.lo[self.ix(v)];
    }

    fn arg(self: &mut Self, b: &Body, out: &mut Body, i: u32, v: Value) Value {
        if v == VNONE || (v & VFLAG) != 0 || b.type_of(v) != T_I128 {
            return self.val(v);
        }
        let x = self.ix(v);
        if self.whole[x] != VNONE {
            return self.whole[x];
        }
        // Rejoin at each use site because another use's block need not dominate this block.
        let zl = rb::un(b, out, i, O_ZEXT, T_I128, self.lo[x]);
        let zh = rb::un(b, out, i, O_ZEXT, T_I128, self.hi[x]);
        let sh = rb::bin(b, out, i, O_SHL, T_I128, zh, self.c64(b, out, i));
        return rb::bin(b, out, i, O_OR, T_I128, sh, zl);
    }

    fn cmp(self: &Self, b: &Body, out: &mut Body, i: u32, c: u16, x: Value, y: Value) Value {
        return rb::bin_aux(b, out, i, O_ICMP, T_I8, c, x, y);
    }

    fn sel(self: &Self, b: &Body, out: &mut Body, i: u32, ty: u8, c: Value, x: Value, y: Value) Value {
        return rb::put(b, out, i, Inst { op: O_SELECT, ty: ty, aux: 0, a: c, b: x, c: y });
    }

    fn c64(self: &mut Self, b: &Body, out: &mut Body, i: u32) Value {
        if self.w64 == NONE {
            self.w64 = out.words.len() as u32;
            out.words.push(64);
            out.words.push(0);
        }
        return rb::put(b, out, i, Inst { op: O_WCONST, ty: T_I128, aux: 0, a: self.w64, b: 2, c: VNONE });
    }

    fn high(self: &mut Self, b: &Body, out: &mut Body, i: u32, v: Value) Value {
        let sh = rb::bin(b, out, i, O_LSHR, T_I128, v, self.c64(b, out, i));
        return rb::un(b, out, i, O_TRUNC, T_I64, sh);
    }

    fn inst(self: &mut Self, sc: &mut rb::Scratch, b: &Body, out: &mut Body, i: u32) {
        let t = b.insts[i as usize];
        let x = i as usize;
        if self.words(b, out, i, t) {
            return;
        }
        let v = rb::rewrite_inst(self, sc, b, out, i, t);
        self.lo[x] = v;
        if t.ty == T_I128 {
            self.whole[x] = v;
            self.lo[x] = rb::un(b, out, i, O_TRUNC, T_I64, v);
            self.hi[x] = self.high(b, out, i, v);
        }
    }

    // Lower `i128`-producing or `i128`-consuming instruction `t` directly into `i64` word ops.
    // Returns false for operations that must stay whole (divisions, volatile/overflowing-offset
    // memory accesses, calls) so the caller falls back to `rb::rewrite_inst` with lazy rejoins.
    fn words(self: &mut Self, b: &Body, out: &mut Body, i: u32, t: Inst) bool {
        let x = i as usize;
        let op = t.op;
        let wide = t.ty == T_I128;
        // Lower scalar-result or memory consumers of `i128` values (`trunc`, `icmp`, `store`).
        if op == O_TRUNC && b.type_of(t.a) == T_I128 {
            let l = self.lo[self.ix(t.a)];
            self.lo[x] = if t.ty == T_I64 {
                l
            } else {
                rb::un(b, out, i, O_TRUNC, t.ty, l)
            };
            return true;
        }
        if op == O_ICMP && b.type_of(t.a) == T_I128 {
            let (al, ah) = (self.lo[self.ix(t.a)], self.hi[self.ix(t.a)]);
            let (bl, bh) = (self.lo[self.ix(t.b)], self.hi[self.ix(t.b)]);
            let same_hi = ah == bh || const_word(out, ah).is_some() && const_word(out, ah) == const_word(out, bh);
            if t.aux == C_EQ || t.aux == C_NE {
                if same_hi {
                    self.lo[x] = self.cmp(b, out, i, t.aux, al, bl);
                    return true;
                }
                if is_zero(out, bl) && is_zero(out, bh) {
                    let d = rb::bin(b, out, i, O_OR, T_I64, al, ah);
                    self.lo[x] = self.cmp(b, out, i, t.aux, d, rb::iconst(b, out, i, T_I64, 0));
                    return true;
                }
                if is_zero(out, al) && is_zero(out, ah) {
                    let d = rb::bin(b, out, i, O_OR, T_I64, bl, bh);
                    self.lo[x] = self.cmp(b, out, i, t.aux, d, rb::iconst(b, out, i, T_I64, 0));
                    return true;
                }
                let d = rb::bin(
                    b,
                    out,
                    i,
                    O_OR,
                    T_I64,
                    rb::bin(b, out, i, O_XOR, T_I64, al, bl),
                    rb::bin(b, out, i, O_XOR, T_I64, ah, bh),
                );
                self.lo[x] = self.cmp(b, out, i, t.aux, d, rb::iconst(b, out, i, T_I64, 0));
                return true;
            }
            // Low words always compare unsigned regardless of the 128-bit comparison's signedness.
            let uc = if t.aux >= C_SLT && t.aux <= C_SGE {
                t.aux + 4
            } else {
                t.aux
            };
            if same_hi {
                self.lo[x] = self.cmp(b, out, i, uc, al, bl);
                return true;
            }
            let he = self.cmp(b, out, i, C_EQ, ah, bh);
            let lc = self.cmp(b, out, i, uc, al, bl);
            let hc = self.cmp(b, out, i, t.aux, ah, bh);
            self.lo[x] = self.sel(b, out, i, T_I8, he, lc, hc);
            return true;
        }
        if op == O_STORE && (t.b & VFLAG) == 0 && b.type_of(t.b) == T_I128 {
            if !word_access(t) {
                return false;
            }
            let a = self.val(t.a);
            let v = self.ix(t.b);
            let al = t.aux & ~15u16 | (t.aux & 15).min(3);
            let _ = rb::put(b, out, i, Inst { op: O_STORE, ty: T_NONE, aux: al, a: a, b: self.lo[v], c: t.c });
            let _ = rb::put(
                b,
                out,
                i,
                Inst { op: O_STORE, ty: T_NONE, aux: al, a: a, b: self.hi[v], c: (t.c as i32 + 8) as u32 },
            );
            return true;
        }
        // Lower `i128`-producing constants, little-endian paired loads, extensions, selects, and ALU ops.
        if !wide {
            return false;
        }
        let mut l = VNONE;
        let mut h = VNONE;
        if op == O_WCONST {
            l = rb::iconst(b, out, i, T_I64, b.words[t.a as usize]);
            h = rb::iconst(b, out, i, T_I64, b.words[t.a as usize + 1]);
        } else if op == O_LOAD {
            if !word_access(t) {
                return false;
            }
            let a = self.val(t.a);
            let al = t.aux & ~15u16 | (t.aux & 15).min(3);
            l = rb::put(b, out, i, Inst { op: O_LOAD, ty: T_I64, aux: al, a: a, b: VNONE, c: t.c });
            h = rb::put(b, out, i, Inst { op: O_LOAD, ty: T_I64, aux: al, a: a, b: VNONE, c: (t.c as i32 + 8) as u32 });
        } else if op == O_ZEXT || op == O_SEXT {
            let a = self.val(t.a);
            l = if b.type_of(t.a) == T_I64 {
                a
            } else {
                rb::un(b, out, i, op, T_I64, a)
            };
            h = if op == O_ZEXT {
                rb::iconst(b, out, i, T_I64, 0)
            } else {
                rb::bin(b, out, i, O_ASHR, T_I64, l, rb::iconst(b, out, i, T_I64, 63))
            };
        } else if op == O_SELECT {
            let c = self.val(t.a);
            let (yl, yh) = (self.lo[self.ix(t.b)], self.hi[self.ix(t.b)]);
            let (zl, zh) = (self.lo[self.ix(t.c)], self.hi[self.ix(t.c)]);
            l = self.sel(b, out, i, T_I64, c, yl, zl);
            h = self.sel(b, out, i, T_I64, c, yh, zh);
        } else if op >= O_ADD && op <= O_NOT && op != O_SDIV && op != O_UDIV && op != O_SREM && op != O_UREM {
            // Word-level arithmetic with carry/borrow propagation and `O_MULHU` high-product accumulation.
            let (al, ah) = (self.lo[self.ix(t.a)], self.hi[self.ix(t.a)]);
            if op == O_NOT {
                l = rb::un(b, out, i, O_NOT, T_I64, al);
                h = rb::un(b, out, i, O_NOT, T_I64, ah);
            } else if op == O_NEG {
                if is_zero(out, al) {
                    l = al;
                    h = if is_zero(out, ah) {
                        ah
                    } else {
                        rb::un(b, out, i, O_NEG, T_I64, ah)
                    };
                } else {
                    l = rb::un(b, out, i, O_NEG, T_I64, al);
                    let nz = self.cmp(b, out, i, C_NE, al, rb::iconst(b, out, i, T_I64, 0));
                    let nw = rb::un(b, out, i, O_ZEXT, T_I64, nz);
                    h = rb::bin(b, out, i, O_SUB, T_I64, rb::un(b, out, i, O_NEG, T_I64, ah), nw);
                }
            } else if op == O_SHL || op == O_LSHR || op == O_ASHR {
                let (l2, h2) = self.shift(b, out, i, op, al, ah, self.lo[self.ix(t.b)]);
                l = l2;
                h = h2;
            } else {
                let (bl, bh) = (self.lo[self.ix(t.b)], self.hi[self.ix(t.b)]);
                if op == O_ADD {
                    if is_zero(out, al) {
                        l = bl;
                        h = add_word(b, out, i, ah, bh);
                    } else if is_zero(out, bl) {
                        l = al;
                        h = add_word(b, out, i, ah, bh);
                    } else {
                        l = rb::bin(b, out, i, O_ADD, T_I64, al, bl);
                        let c = rb::un(b, out, i, O_ZEXT, T_I64, self.cmp(b, out, i, C_ULT, l, al));
                        h = add_word(b, out, i, add_word(b, out, i, ah, bh), c);
                    }
                } else if op == O_SUB {
                    if is_zero(out, bl) {
                        l = al;
                        h = sub_word(b, out, i, ah, bh);
                    } else {
                        l = rb::bin(b, out, i, O_SUB, T_I64, al, bl);
                        let c = rb::un(b, out, i, O_ZEXT, T_I64, self.cmp(b, out, i, C_ULT, al, bl));
                        h = rb::bin(b, out, i, O_SUB, T_I64, sub_word(b, out, i, ah, bh), c);
                    }
                } else if op == O_MUL {
                    if is_zero(out, al) {
                        l = al;
                        h = mul_word(b, out, i, ah, bl);
                    } else if is_zero(out, bl) {
                        l = bl;
                        h = mul_word(b, out, i, al, bh);
                    } else {
                        l = rb::bin(b, out, i, O_MUL, T_I64, al, bl);
                        let mut acc = rb::bin(b, out, i, O_MULHU, T_I64, al, bl);
                        if !is_zero(out, bh) {
                            acc = rb::bin(b, out, i, O_ADD, T_I64, acc, rb::bin(b, out, i, O_MUL, T_I64, al, bh));
                        }
                        if !is_zero(out, ah) {
                            acc = rb::bin(b, out, i, O_ADD, T_I64, acc, rb::bin(b, out, i, O_MUL, T_I64, ah, bl));
                        }
                        h = acc;
                    }
                } else {
                    l = bit_word(b, out, i, op, al, bl);
                    h = bit_word(b, out, i, op, ah, bh);
                }
            }
        } else {
            return false;
        }
        self.lo[x] = l;
        self.hi[x] = h;
        return true;
    }

    fn shift(self: &mut Self, b: &Body, out: &mut Body, i: u32, op: u8, l: Value, h: Value, n: Value) (Value, Value) {
        let kn = const_word(out, n);
        if kn.is_some() && kn.unwrap() < 128 {
            let k = kn.unwrap();
            if k == 0 {
                return (l, h);
            }
            if k == 64 {
                if op == O_SHL {
                    return (rb::iconst(b, out, i, T_I64, 0), l);
                }
                let fill = if op == O_ASHR && !is_zero(out, h) {
                    rb::bin(b, out, i, O_ASHR, T_I64, h, rb::iconst(b, out, i, T_I64, 63))
                } else {
                    rb::iconst(b, out, i, T_I64, 0)
                };
                return (h, fill);
            }
            if k > 64 {
                let sk = rb::iconst(b, out, i, T_I64, k - 64);
                if op == O_SHL {
                    let hi = if is_zero(out, l) {
                        l
                    } else {
                        rb::bin(b, out, i, O_SHL, T_I64, l, sk)
                    };
                    return (rb::iconst(b, out, i, T_I64, 0), hi);
                }
                let lo = if is_zero(out, h) {
                    h
                } else {
                    rb::bin(b, out, i, op, T_I64, h, sk)
                };
                let fill = if op == O_ASHR && !is_zero(out, h) {
                    rb::bin(b, out, i, O_ASHR, T_I64, h, rb::iconst(b, out, i, T_I64, 63))
                } else {
                    rb::iconst(b, out, i, T_I64, 0)
                };
                return (lo, fill);
            }
            let sk = rb::iconst(b, out, i, T_I64, k);
            let rk = rb::iconst(b, out, i, T_I64, 64 - k);
            if op == O_SHL {
                let lw = if is_zero(out, l) {
                    l
                } else {
                    rb::bin(b, out, i, O_SHL, T_I64, l, sk)
                };
                let hw = if is_zero(out, l) {
                    if is_zero(out, h) {
                        h
                    } else {
                        rb::bin(b, out, i, O_SHL, T_I64, h, sk)
                    }
                } else if is_zero(out, h) {
                    rb::bin(b, out, i, O_LSHR, T_I64, l, rk)
                } else {
                    rb::bin(
                        b,
                        out,
                        i,
                        O_OR,
                        T_I64,
                        rb::bin(b, out, i, O_SHL, T_I64, h, sk),
                        rb::bin(b, out, i, O_LSHR, T_I64, l, rk),
                    )
                };
                return (lw, hw);
            }
            let hw = if is_zero(out, h) {
                h
            } else {
                rb::bin(b, out, i, op, T_I64, h, sk)
            };
            let lw = if is_zero(out, h) {
                if is_zero(out, l) {
                    l
                } else {
                    rb::bin(b, out, i, O_LSHR, T_I64, l, sk)
                }
            } else if is_zero(out, l) {
                rb::bin(b, out, i, O_SHL, T_I64, h, rk)
            } else {
                rb::bin(
                    b,
                    out,
                    i,
                    O_OR,
                    T_I64,
                    rb::bin(b, out, i, O_LSHR, T_I64, l, sk),
                    rb::bin(b, out, i, O_SHL, T_I64, h, rk),
                )
            };
            return (lw, hw);
        }
        let s = rb::bin(b, out, i, O_AND, T_I64, n, rb::iconst(b, out, i, T_I64, 63));
        let r = rb::bin(b, out, i, O_XOR, T_I64, s, rb::iconst(b, out, i, T_I64, 63));
        let big = self.cmp(
            b,
            out,
            i,
            C_NE,
            rb::bin(b, out, i, O_AND, T_I64, n, rb::iconst(b, out, i, T_I64, 64)),
            rb::iconst(b, out, i, T_I64, 0),
        );
        let one = rb::iconst(b, out, i, T_I64, 1);
        if op == O_SHL {
            let lw = rb::bin(b, out, i, O_SHL, T_I64, l, s);
            let cross = rb::bin(b, out, i, O_LSHR, T_I64, rb::bin(b, out, i, O_LSHR, T_I64, l, one), r);
            let hw = rb::bin(b, out, i, O_OR, T_I64, rb::bin(b, out, i, O_SHL, T_I64, h, s), cross);
            let z = rb::iconst(b, out, i, T_I64, 0);
            return (self.sel(b, out, i, T_I64, big, z, lw), self.sel(b, out, i, T_I64, big, lw, hw));
        }
        let hw = rb::bin(b, out, i, op, T_I64, h, s);
        let cross = rb::bin(b, out, i, O_SHL, T_I64, rb::bin(b, out, i, O_SHL, T_I64, h, one), r);
        let lw = rb::bin(b, out, i, O_OR, T_I64, rb::bin(b, out, i, O_LSHR, T_I64, l, s), cross);
        let fill = if op == O_ASHR {
            rb::bin(b, out, i, O_ASHR, T_I64, h, rb::iconst(b, out, i, T_I64, 63))
        } else {
            rb::iconst(b, out, i, T_I64, 0)
        };
        return (self.sel(b, out, i, T_I64, big, hw, lw), self.sel(b, out, i, T_I64, big, fill, hw));
    }
}

const fn const_word(out: &Body, v: Value) Option<u64> {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || out.insts[v as usize].op != O_ICONST {
        return None;
    }
    let t = out.insts[v as usize];
    return Some(t.b as u64 << 32 | t.a as u64);
}

const fn is_zero(out: &Body, v: Value) bool {
    return const_word(out, v) == Some(0u64);
}

fn add_word(b: &Body, out: &mut Body, i: u32, x: Value, y: Value) Value {
    if is_zero(out, x) {
        return y;
    }
    if is_zero(out, y) {
        return x;
    }
    return rb::bin(b, out, i, O_ADD, T_I64, x, y);
}

fn sub_word(b: &Body, out: &mut Body, i: u32, x: Value, y: Value) Value {
    if is_zero(out, y) {
        return x;
    }
    return rb::bin(b, out, i, O_SUB, T_I64, x, y);
}

fn mul_word(b: &Body, out: &mut Body, i: u32, x: Value, y: Value) Value {
    if is_zero(out, x) {
        return x;
    }
    if is_zero(out, y) {
        return y;
    }
    return rb::bin(b, out, i, O_MUL, T_I64, x, y);
}

fn bit_word(b: &Body, out: &mut Body, i: u32, op: u8, x: Value, y: Value) Value {
    let cx = const_word(out, x);
    let cy = const_word(out, y);
    if op == O_AND {
        if cx == Some(0u64) || cy == Some(~0u64) {
            return x;
        }
        if cy == Some(0u64) || cx == Some(~0u64) {
            return y;
        }
    } else if op == O_OR {
        if cx == Some(~0u64) || cy == Some(0u64) {
            return x;
        }
        if cy == Some(~0u64) || cx == Some(0u64) {
            return y;
        }
    } else if op == O_XOR {
        if cy == Some(0u64) {
            return x;
        }
        if cx == Some(0u64) {
            return y;
        }
    }
    return rb::bin(b, out, i, op, T_I64, x, y);
}

pub(package) const fn has_i128(b: &Body) bool {
    for q in 0..b.params.len() {
        if b.params[q] == T_I128 {
            return true;
        }
    }
    for i in 0..b.insts.len() {
        if b.insts[i].ty == T_I128 {
            return true;
        }
    }
    return false;
}

const fn word_access(t: Inst) bool {
    return (t.aux & MEM_VOLATILE) == 0 && (t.c as i32) as i64 + 8 <= 0x7FFFFFFF;
}

spec fn w64(op: u8, x: u64, y: u64) u64 {
    let mut r: u64 = 0;
    let _ = le::int_fold(op, T_I64, 8, x, y, &mut r);
    return r;
}

spec fn c64(c: u16, x: u64, y: u64) u64 {
    return if le::icmp(c, T_I64, 8, x, y) {
        1
    } else {
        0
    };
}

spec fn lo128(op: u8, xl: u64, xh: u64, yl: u64, yh: u64) u64 {
    let (_, l, _) = le::int128_fold(op, xl, xh, yl, yh);
    return l;
}

spec fn hi128(op: u8, xl: u64, xh: u64, yl: u64, yh: u64) u64 {
    let (_, _, h) = le::int128_fold(op, xl, xh, yl, yh);
    return h;
}

lemma add_sub_words(al: u64, ah: u64, bl: u64, bh: u64)
    ensures w64(O_ADD, al, bl) == lo128(O_ADD, al, ah, bl, bh)
    ensures w64(O_ADD, w64(O_ADD, ah, bh), c64(C_ULT, w64(O_ADD, al, bl), al)) == hi128(O_ADD, al, ah, bl, bh)
    ensures w64(O_SUB, al, bl) == lo128(O_SUB, al, ah, bl, bh)
    ensures w64(O_SUB, w64(O_SUB, ah, bh), c64(C_ULT, al, bl)) == hi128(O_SUB, al, ah, bl, bh)
{}

lemma mul_words(al: u64, ah: u64, bl: u64, bh: u64)
    ensures w64(O_MUL, al, bl) == lo128(O_MUL, al, ah, bl, bh)
    ensures w64(O_ADD, w64(O_ADD, le::mul_high(false, al, bl, 64), w64(O_MUL, al, bh)), w64(O_MUL, ah, bl)) == hi128(
        O_MUL,
        al,
        ah,
        bl,
        bh,
    )
{
    le::mul64_holds(al, bl);
}

lemma bit_words(al: u64, ah: u64, bl: u64, bh: u64)
    ensures w64(O_AND, al, bl) == lo128(O_AND, al, ah, bl, bh) && w64(O_AND, ah, bh) == hi128(O_AND, al, ah, bl, bh)
    ensures w64(O_OR, al, bl) == lo128(O_OR, al, ah, bl, bh) && w64(O_OR, ah, bh) == hi128(O_OR, al, ah, bl, bh)
    ensures w64(O_XOR, al, bl) == lo128(O_XOR, al, ah, bl, bh) && w64(O_XOR, ah, bh) == hi128(O_XOR, al, ah, bl, bh)
    ensures w64(O_NOT, al, 0) == lo128(O_NOT, al, ah, bl, bh) && w64(O_NOT, ah, 0) == hi128(O_NOT, al, ah, bl, bh)
    ensures w64(O_NEG, al, 0) == lo128(O_NEG, al, ah, bl, bh)
    ensures w64(O_SUB, w64(O_NEG, ah, 0), c64(C_NE, al, 0)) == hi128(O_NEG, al, ah, bl, bh)
{}

lemma shl_words_in(l: u64, h: u64, n: u64)
    requires n < 64
    ensures w64(O_SHL, l, w64(O_AND, n, 63)) == lo128(O_SHL, l, h, n, 0)
    ensures w64(
        O_OR,
        w64(O_SHL, h, w64(O_AND, n, 63)),
        w64(O_LSHR, w64(O_LSHR, l, 1), w64(O_XOR, w64(O_AND, n, 63), 63)),
    ) == hi128(O_SHL, l, h, n, 0)
{}

lemma shl_words_past(l: u64, h: u64, n: u64)
    requires n >= 64 && n < 128
    ensures 0 == lo128(O_SHL, l, h, n, 0)
    ensures w64(O_SHL, l, w64(O_AND, n, 63)) == hi128(O_SHL, l, h, n, 0)
{}

lemma lshr_words_in(l: u64, h: u64, n: u64)
    requires n < 64
    ensures w64(
        O_OR,
        w64(O_LSHR, l, w64(O_AND, n, 63)),
        w64(O_SHL, w64(O_SHL, h, 1), w64(O_XOR, w64(O_AND, n, 63), 63)),
    ) == lo128(O_LSHR, l, h, n, 0)
    ensures w64(O_LSHR, h, w64(O_AND, n, 63)) == hi128(O_LSHR, l, h, n, 0)
{}

lemma ashr_hi_word_in(l: u64, h: u64, n: u64)
    requires n < 64
    ensures hi128(O_ASHR, l, h, n, 0) == (h as i64 >> n as i64) as u64
{}

lemma ashr_words_in(l: u64, h: u64, n: u64)
    requires n < 64
    ensures w64(
        O_OR,
        w64(O_LSHR, l, w64(O_AND, n, 63)),
        w64(O_SHL, w64(O_SHL, h, 1), w64(O_XOR, w64(O_AND, n, 63), 63)),
    ) == lo128(O_ASHR, l, h, n, 0)
    ensures w64(O_ASHR, h, w64(O_AND, n, 63)) == hi128(O_ASHR, l, h, n, 0)
{
    lshr_words_in(l, h, n);
    assert lo128(O_ASHR, l, h, n, 0) == lo128(O_LSHR, l, h, n, 0) by {};
    assert w64(O_AND, n, 63) == n by {};
    assert w64(O_ASHR, h, n) == (h as i64 >> n as i64) as u64 by {};
    ashr_hi_word_in(l, h, n);
}

lemma lshr_words_past(l: u64, h: u64, n: u64)
    requires n >= 64 && n < 128
    ensures w64(O_LSHR, h, w64(O_AND, n, 63)) == lo128(O_LSHR, l, h, n, 0) && 0 == hi128(O_LSHR, l, h, n, 0)
{}

lemma ashr_words_past(l: u64, h: u64, n: u64)
    requires n >= 64 && n < 128
    ensures w64(O_ASHR, h, w64(O_AND, n, 63)) == lo128(O_ASHR, l, h, n, 0)
    ensures w64(O_ASHR, h, 63) == hi128(O_ASHR, l, h, n, 0)
{
    assert w64(O_AND, n, 63) == n - 64 by {};
}

lemma cmp_words_eq(c: u16, al: u64, ah: u64, bl: u64, bh: u64)
    requires c <= C_NE
    ensures le::icmp(c, T_I64, 8, w64(O_OR, w64(O_XOR, al, bl), w64(O_XOR, ah, bh)), 0) == le::icmp128(
        c,
        al,
        ah,
        bl,
        bh,
    )
{}

lemma cmp_words_order(c: u16, al: u64, ah: u64, bl: u64, bh: u64)
    requires c >= C_SLT && c <= C_UGE
    ensures if le::icmp(C_EQ, T_I64, 8, ah, bh) {
        le::icmp(
            if c <= C_SGE {
                c + 4
            } else {
                c
            },
            T_I64,
            8,
            al,
            bl,
        )
    } else {
        le::icmp(c, T_I64, 8, ah, bh)
    } == le::icmp128(c, al, ah, bl, bh)
{
    if c <= C_SGE {} else {}
}

spec fn fits(ty: u8, x: u64) bool {
    return ty >= T_I8 && ty <= T_I64 && x == trunc_bits(x, type_bits(ty, 8));
}

lemma ext_words(from: u8, x: u64)
    requires fits(from, x)
    ensures le::int_convert(O_ZEXT, from, T_I64, 8, x) == trunc_bits(x, type_bits(from, 8))
    ensures le::int_convert(O_SEXT, from, T_I64, 8, x) == sign_extend(x, type_bits(from, 8)) as u64
    ensures w64(O_ASHR, sign_extend(x, type_bits(from, 8)) as u64, 63) == if sign_extend(x, type_bits(from, 8)) as u64 >> 63 != 0 {
        0xFFFFFFFFFFFFFFFFu64
    } else {
        0
    }
{}

lemma trunc_words(ty: u8, l: u64)
    requires ty >= T_I8 && ty <= T_I64
    ensures le::int_convert(O_TRUNC, T_I64, ty, 8, l) == trunc_bits(l, type_bits(ty, 8))
{}

lemma select_words(c: bool, yl: u64, yh: u64, zl: u64, zh: u64)
    ensures if c {
        yl
    } else {
        zl
    } == if c {
        (yl, yh)
    } else {
        (zl, zh)
    }.0
    ensures if c {
        yh
    } else {
        zh
    } == if c {
        (yl, yh)
    } else {
        (zl, zh)
    }.1
{}

lemma byte_words(l: u64, h: u64, k: usize)
    requires k < 16
    ensures k >= 8 || (((h as u128 << 64usize | l) >> 8 * k) as u64 & 0xFF) == (l >> 8 * k as u64 & 0xFF)
    ensures k < 8 || (((h as u128 << 64usize | l) >> 8 * k) as u64 & 0xFF) == (h >> 8 * (k - 8) as u64 & 0xFF)
{}

lemma add_sub_neg_zero_words(al: u64, ah: u64, bl: u64, bh: u64)
    ensures bl == lo128(O_ADD, 0, ah, bl, bh) && w64(O_ADD, ah, bh) == hi128(O_ADD, 0, ah, bl, bh)
    ensures al == lo128(O_ADD, al, ah, 0, bh) && w64(O_ADD, ah, bh) == hi128(O_ADD, al, ah, 0, bh)
    ensures al == lo128(O_SUB, al, ah, 0, bh) && w64(O_SUB, ah, bh) == hi128(O_SUB, al, ah, 0, bh)
    ensures 0 == lo128(O_NEG, 0, ah, 0, 0) && w64(O_NEG, ah, 0) == hi128(O_NEG, 0, ah, 0, 0)
{}

lemma mul_zero_both_hi(al: u64, bl: u64)
    ensures w64(O_MUL, al, bl) == lo128(O_MUL, al, 0, bl, 0)
    ensures le::mul_high(false, al, bl, 64) == hi128(O_MUL, al, 0, bl, 0)
{
    mul_words(al, 0, bl, 0);
}

lemma mul_zero_a_hi(al: u64, bl: u64, bh: u64)
    ensures w64(O_ADD, le::mul_high(false, al, bl, 64), w64(O_MUL, al, bh)) == hi128(O_MUL, al, 0, bl, bh)
{
    mul_words(al, 0, bl, bh);
}

lemma mul_zero_b_hi(al: u64, ah: u64, bl: u64)
    ensures w64(O_ADD, le::mul_high(false, al, bl, 64), w64(O_MUL, ah, bl)) == hi128(O_MUL, al, ah, bl, 0)
{
    mul_words(al, ah, bl, 0);
}

lemma mul_zero_lo_words(al: u64, ah: u64, bl: u64, bh: u64)
    ensures 0 == lo128(O_MUL, 0, ah, bl, bh) && w64(O_MUL, ah, bl) == hi128(O_MUL, 0, ah, bl, bh)
    ensures 0 == lo128(O_MUL, al, ah, 0, bh) && w64(O_MUL, al, bh) == hi128(O_MUL, al, ah, 0, bh)
{
    mul_words(0, ah, bl, bh);
    mul_words(al, ah, 0, bh);
}

lemma cmp_fast_words(c: u16, al: u64, ah: u64, bl: u64)
    requires c <= C_UGE
    ensures c > C_NE || le::icmp(c, T_I64, 8, al, bl) == le::icmp128(c, al, ah, bl, ah)
    ensures c > C_NE || le::icmp(c, T_I64, 8, w64(O_OR, al, ah), 0) == le::icmp128(c, al, ah, 0, 0)
    ensures c > C_NE || le::icmp(c, T_I64, 8, w64(O_OR, al, ah), 0) == le::icmp128(c, 0, 0, al, ah)
    ensures c <= C_NE || le::icmp(
        if c <= C_SGE {
            c + 4
        } else {
            c
        },
        T_I64,
        8,
        al,
        bl,
    ) == le::icmp128(c, al, ah, bl, ah)
{
    if c <= C_NE {
        cmp_words_eq(c, al, ah, bl, ah);
        cmp_words_eq(c, al, ah, 0, 0);
        cmp_words_eq(c, 0, 0, al, ah);
    } else {
        cmp_words_order(c, al, ah, bl, ah);
    }
}

lemma shift_const_zero_and_64(l: u64, h: u64)
    ensures l == lo128(O_SHL, l, h, 0, 0) && h == hi128(O_SHL, l, h, 0, 0)
    ensures l == lo128(O_LSHR, l, h, 0, 0) && h == hi128(O_LSHR, l, h, 0, 0)
    ensures l == lo128(O_ASHR, l, h, 0, 0) && h == hi128(O_ASHR, l, h, 0, 0)
    ensures 0 == lo128(O_SHL, l, h, 64, 0) && l == hi128(O_SHL, l, h, 64, 0)
    ensures h == lo128(O_LSHR, l, h, 64, 0) && 0 == hi128(O_LSHR, l, h, 64, 0)
    ensures h == lo128(O_ASHR, l, h, 64, 0) && w64(O_ASHR, h, 63) == hi128(O_ASHR, l, h, 64, 0)
{}

lemma shl_const_in(l: u64, h: u64, k: u64)
    requires k >= 1 && k < 64
    ensures w64(O_SHL, l, k) == lo128(O_SHL, l, h, k, 0)
    ensures w64(O_OR, w64(O_SHL, h, k), w64(O_LSHR, l, 64 - k)) == hi128(O_SHL, l, h, k, 0)
{}

lemma shr_const_in(l: u64, h: u64, k: u64)
    requires k >= 1 && k < 64
    ensures w64(O_OR, w64(O_LSHR, l, k), w64(O_SHL, h, 64 - k)) == lo128(O_LSHR, l, h, k, 0)
    ensures w64(O_LSHR, h, k) == hi128(O_LSHR, l, h, k, 0)
    ensures w64(O_OR, w64(O_LSHR, l, k), w64(O_SHL, h, 64 - k)) == lo128(O_ASHR, l, h, k, 0)
    ensures w64(O_ASHR, h, k) == hi128(O_ASHR, l, h, k, 0)
{
    ashr_hi_word_in(l, h, k);
}

lemma shift_const_past(l: u64, h: u64, k: u64)
    requires k > 64 && k < 128
    ensures 0 == lo128(O_SHL, l, h, k, 0) && w64(O_SHL, l, k - 64) == hi128(O_SHL, l, h, k, 0)
    ensures w64(O_LSHR, h, k - 64) == lo128(O_LSHR, l, h, k, 0) && 0 == hi128(O_LSHR, l, h, k, 0)
    ensures w64(O_ASHR, h, k - 64) == lo128(O_ASHR, l, h, k, 0) && w64(O_ASHR, h, 63) == hi128(O_ASHR, l, h, k, 0)
{}

lemma bit_word_identities(x: u64)
    ensures w64(O_AND, x, 0) == 0 && w64(O_AND, 0, x) == 0 && w64(O_AND, x, ~0u64) == x && w64(O_AND, ~0u64, x) == x
    ensures w64(O_OR, x, 0) == x && w64(O_OR, 0, x) == x && w64(O_OR, x, ~0u64) == ~0u64 && w64(O_OR, ~0u64, x) == ~0u64
    ensures w64(O_XOR, x, 0) == x && w64(O_XOR, 0, x) == x
{}
