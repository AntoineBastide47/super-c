// LIR known-bits tnum/assume ingestion, store/load combining, and exit/check coalescing.
import lir::opt::core as *;
import lir::opt::dce_dedup as *;
import lir::opt::analysis as *;
import lir::opt::ranges as *;
import lir::opt::joins_order as *;
import lir::opt::thread as *;
import lir::opt::simd_fold as *;
import lir::opt::mem_hoist as *;
import lir::opt::simplify as *;
import lir::opt::const_fold as *;
import lir::opt::pkg_fx as *;
import lir::opt::pkg_xform as *;
import lir::ir as *;
import lir::eval as le;
import ast::ast as ast;

extend Opt {
    pub(module) fn ingest_assume(self: &mut Self, pk: &Package, b: &Body, t: Inst) {
        if t.a == VNONE || (t.a & VFLAG) != 0 {
            return;
        }
        if t.aux == AK_COND {
            self.enter(LOG_COND, t.a, 1);
            self.cond_parts(pk, b, t.a, true, 4);
            self.assume_cond_extra(pk, b, t.a, 4);
        } else if (t.aux & AK_MASK) == AK_FLOAT {
            let ff = (t.aux & 0xF) as u32;
            let prev = switch self.ub.get(&(FKNOWN_KEY | t.a as u64)) {
                Some(v) => *v,
                None => 0u32,
            };
            self.enter(LOG_UB, FKNOWN_KEY | t.a as u64, prev | ff);
        } else if (t.aux & AK_MASK) == AK_ALIGN {
            let al = (t.aux & 0x3F) as u32;
            let prev = switch self.ub.get(&(ALIGN_KEY | t.a as u64)) {
                Some(v) => *v,
                None => 0u32,
            };
            if al > prev {
                self.enter(LOG_UB, ALIGN_KEY | t.a as u64, al);
            }
        }
    }

    @noinline
    pub(module) fn note_kzero(self: &mut Self, v: Value, mask: u64) {
        if v == VNONE || (v & VFLAG) != 0 || mask == 0 {
            return;
        }
        let lo = (mask & 0xFFFFFFFFu64) as u32;
        let hi = (mask >> 32) as u32;
        let hit = self.nkzero != 0 && (self.kzero_bloom & bloom_bit(v)) != 0;
        if lo != 0 {
            let prev = if hit && self.ub_has(KZERO_LO_KEY) {
                switch self.ub.get(&(KZERO_LO_KEY | v as u64)) {
                    Some(x) => *x,
                    None => 0u32,
                }
            } else {
                0u32
            };
            if (prev | lo) != prev {
                self.enter(LOG_UB, KZERO_LO_KEY | v as u64, prev | lo);
            }
        }
        if hi != 0 {
            let prev = if hit && self.ub_has(KZERO_HI_KEY) {
                switch self.ub.get(&(KZERO_HI_KEY | v as u64)) {
                    Some(x) => *x,
                    None => 0u32,
                }
            } else {
                0u32
            };
            if (prev | hi) != prev {
                self.enter(LOG_UB, KZERO_HI_KEY | v as u64, prev | hi);
            }
        }
    }

    pub(module) const fn known_zero_bits(self: &Self, v: Value) u64 {
        if self.nkzero == 0 || v == VNONE || (v & VFLAG) != 0 || (self.kzero_bloom & bloom_bit(v)) == 0 {
            return 0;
        }
        let lo = if self.ub_has(KZERO_LO_KEY) {
            switch self.ub.get(&(KZERO_LO_KEY | v as u64)) {
                Some(x) => (*x) as u64,
                None => 0u64,
            }
        } else {
            0u64
        };
        let hi = if self.ub_has(KZERO_HI_KEY) {
            switch self.ub.get(&(KZERO_HI_KEY | v as u64)) {
                Some(x) => (*x) as u64,
                None => 0u64,
            }
        } else {
            0u64
        };
        return hi << 32 | lo;
    }

    @noinline
    fn note_kone(self: &mut Self, v: Value, mask: u64) {
        if v == VNONE || (v & VFLAG) != 0 || mask == 0 {
            return;
        }
        let lo = (mask & 0xFFFFFFFFu64) as u32;
        let hi = (mask >> 32) as u32;
        let hit = self.nkzero != 0 && (self.kzero_bloom & bloom_bit(v)) != 0;
        if lo != 0 {
            let prev = if hit && self.ub_has(KONE_LO_KEY) {
                switch self.ub.get(&(KONE_LO_KEY | v as u64)) {
                    Some(x) => *x,
                    None => 0u32,
                }
            } else {
                0u32
            };
            if (prev | lo) != prev {
                self.enter(LOG_UB, KONE_LO_KEY | v as u64, prev | lo);
            }
        }
        if hi != 0 {
            let prev = if hit && self.ub_has(KONE_HI_KEY) {
                switch self.ub.get(&(KONE_HI_KEY | v as u64)) {
                    Some(x) => *x,
                    None => 0u32,
                }
            } else {
                0u32
            };
            if (prev | hi) != prev {
                self.enter(LOG_UB, KONE_HI_KEY | v as u64, prev | hi);
            }
        }
    }

    const fn known_one_bits(self: &Self, v: Value) u64 {
        if self.nkzero == 0 || v == VNONE || (v & VFLAG) != 0 || (self.kzero_bloom & bloom_bit(v)) == 0 {
            return 0;
        }
        let lo = if self.ub_has(KONE_LO_KEY) {
            switch self.ub.get(&(KONE_LO_KEY | v as u64)) {
                Some(x) => (*x) as u64,
                None => 0u64,
            }
        } else {
            0u64
        };
        let hi = if self.ub_has(KONE_HI_KEY) {
            switch self.ub.get(&(KONE_HI_KEY | v as u64)) {
                Some(x) => (*x) as u64,
                None => 0u64,
            }
        } else {
            0u64
        };
        return hi << 32 | lo;
    }

    pub(module) const fn tnum_add(kz_a: u64, ko_a: u64, kz_b: u64, ko_b: u64, m: u64) (u64, u64) {
        let ma = m & ~(kz_a | ko_a);
        let mb = m & ~(kz_b | ko_b);
        let sm = ma.wrapping_add(mb);
        let sv = ko_a.wrapping_add(ko_b);
        let sigma = sm.wrapping_add(sv);
        let chi = sigma ^ sv;
        let mu = (chi | ma | mb) & m;
        let ko = sv & ~mu & m;
        let kz = m & ~mu & ~sv;
        return (kz, ko);
    }

    const fn tnum_has_leaf(self: &Self, b: &Body, v: Value) bool {
        if v == VNONE || (v & VFLAG) != 0 {
            return false;
        }
        if self.nkzero != 0 && (self.kzero_bloom & bloom_bit(v)) != 0 {
            return true;
        }
        if (v & VPARAM) != 0 {
            return false;
        }
        let op = b.insts[v as usize].op;
        return op == O_ICONST || op == O_AND || op == O_OR || op == O_XOR || op == O_SHL || op == O_LSHR || op == O_ASHR || op == O_ZEXT || op == O_TRUNC || op == O_NOT || op == O_ADD || op == O_SUB || op == O_MUL || op == O_SELECT || op == O_ICMP;
    }

    pub(module) const fn tnum_has_signal(self: &Self, b: &Body, v: Value) bool {
        if v == VNONE || (v & VFLAG) != 0 {
            return false;
        }
        if self.nkzero != 0 && (self.kzero_bloom & bloom_bit(v)) != 0 {
            return true;
        }
        if (v & VPARAM) != 0 {
            return false;
        }
        let op = b.insts[v as usize].op;
        if op == O_ICONST || op == O_AND || op == O_OR || op == O_XOR || op == O_SHL || op == O_LSHR || op == O_ZEXT || op == O_NOT || op == O_ICMP {
            return true;
        }
        if op == O_TRUNC || op == O_ASHR {
            return self.tnum_has_leaf(b, b.insts[v as usize].a);
        }
        if op == O_ADD || op == O_SUB {
            let t = b.insts[v as usize];
            return self.tnum_has_leaf(b, t.a) && self.tnum_has_leaf(b, t.b);
        }
        if op == O_MUL {
            let t = b.insts[v as usize];
            return self.tnum_has_leaf(b, t.a) || self.tnum_has_leaf(b, t.b);
        }
        if op == O_SELECT {
            let t = b.insts[v as usize];
            return self.tnum_has_leaf(b, t.b) && self.tnum_has_leaf(b, t.c);
        }
        return false;
    }

    pub(module) fn tnum_of(self: &Self, pk: &Package, b: &Body, v: Value, depth: u32) (u64, u64) {
        if v == VNONE || (v & VFLAG) != 0 {
            return (0u64, 0u64);
        }
        let ty = b.type_of(v);
        if !is_int(ty) || is_vec(ty) || ty == T_I128 {
            return (0u64, 0u64);
        }
        let m = width_mask(ty, pk.ptr_bytes);
        if let Some(kc) = int_bits(b, v) {
            let km = kc & m;
            return (m & ~km, km);
        }
        let mut kz = 0u64;
        let mut ko = 0u64;
        if self.nkzero != 0 && (self.kzero_bloom & bloom_bit(v)) != 0 {
            kz = self.known_zero_bits(v) & m;
            ko = self.known_one_bits(v) & m;
        }
        if depth != 0 && (v & VPARAM) == 0 {
            let t = b.insts[v as usize];
            let mut skz = 0u64;
            let mut sko = 0u64;
            if t.op == O_AND {
                let (zb, ob) = self.tnum_of(pk, b, t.b, depth - 1);
                let (za, oa) = self.tnum_of(pk, b, t.a, depth - 1);
                skz = za | zb;
                sko = oa & ob;
            } else if t.op == O_OR {
                let (zb, ob) = self.tnum_of(pk, b, t.b, depth - 1);
                let (za, oa) = self.tnum_of(pk, b, t.a, depth - 1);
                skz = za & zb;
                sko = oa | ob;
            } else if t.op == O_XOR {
                let (zb, ob) = self.tnum_of(pk, b, t.b, depth - 1);
                if (zb | ob) != 0 {
                    let (za, oa) = self.tnum_of(pk, b, t.a, depth - 1);
                    skz = za & zb | oa & ob;
                    sko = za & ob | oa & zb;
                }
            } else if t.op == O_NOT {
                let (za, oa) = self.tnum_of(pk, b, t.a, depth - 1);
                skz = oa;
                sko = za;
            } else if t.op == O_ZEXT {
                let st = b.type_of(t.a);
                if is_int(st) && !is_vec(st) && st != T_I128 {
                    let sm = width_mask(st, pk.ptr_bytes);
                    let (za, oa) = self.tnum_of(pk, b, t.a, depth - 1);
                    skz = za & sm | m & ~sm;
                    sko = oa & sm;
                }
            } else if t.op == O_TRUNC {
                let (za, oa) = self.tnum_of(pk, b, t.a, depth - 1);
                skz = za & m;
                sko = oa & m;
            } else if t.op == O_SHL || t.op == O_LSHR || t.op == O_ASHR {
                if let Some(ks) = int_bits(b, t.b) {
                    let bits = type_bits(ty, pk.ptr_bytes) as u64;
                    if ks < bits {
                        let (za, oa) = self.tnum_of(pk, b, t.a, depth - 1);
                        if t.op == O_SHL {
                            let low = if ks == 0 {
                                0u64
                            } else {
                                (1u64 << ks) - 1
                            };
                            skz = (za << ks | low) & m;
                            sko = oa << ks & m;
                        } else if t.op == O_LSHR {
                            let top = m & ~(m >> ks);
                            skz = (za >> ks | top) & m;
                            sko = oa >> ks & m;
                        } else {
                            let top = m & ~(m >> ks);
                            let sbit = 1u64 << bits - 1;
                            skz = (za >> ks | ast::pick((za & sbit) != 0, top, 0u64)) & m;
                            sko = (oa >> ks | ast::pick((oa & sbit) != 0, top, 0u64)) & m;
                        }
                    }
                }
            } else if t.op == O_ADD {
                let (zb, ob) = self.tnum_of(pk, b, t.b, depth - 1);
                if (zb | ob) != 0 {
                    let (za, oa) = self.tnum_of(pk, b, t.a, depth - 1);
                    if (za | oa) != 0 {
                        let (rz, ro) = Opt::tnum_add(za, oa, zb, ob, m);
                        skz = rz;
                        sko = ro;
                    }
                }
            } else if t.op == O_SUB {
                let (zb, ob) = self.tnum_of(pk, b, t.b, depth - 1);
                if (zb | ob) != 0 {
                    let (za, oa) = self.tnum_of(pk, b, t.a, depth - 1);
                    if (za | oa) != 0 {
                        let (nz, no) = Opt::tnum_add(ob & m, zb & m, m & ~1u64, 1u64, m);
                        let (rz, ro) = Opt::tnum_add(za, oa, nz, no, m);
                        skz = rz;
                        sko = ro;
                    }
                }
            } else if t.op == O_MUL {
                let (zb, ob) = self.tnum_of(pk, b, t.b, depth - 1);
                let (za, oa) = self.tnum_of(pk, b, t.a, depth - 1);
                let tz = (za.trailing_ones() as u64 + zb.trailing_ones() as u64).min(type_bits(ty, pk.ptr_bytes));
                skz = if tz >= 64 {
                    m
                } else if tz == 0 {
                    0u64
                } else {
                    (1u64 << tz) - 1 & m
                };
                sko = oa & ob & 1;
            } else if t.op == O_SELECT {
                let (zb, ob) = self.tnum_of(pk, b, t.b, depth - 1);
                if (zb | ob) != 0 {
                    let (zc, oc) = self.tnum_of(pk, b, t.c, depth - 1);
                    skz = zb & zc;
                    sko = ob & oc;
                }
            } else if t.op == O_ICMP && !is_vec(t.ty) {
                skz = m & ~1u64;
            }
            kz = (kz | skz) & m;
            ko = (ko | sko) & m;
        }
        if (kz & ko) != 0 {
            return (0u64, 0u64);
        }
        return (kz, ko);
    }

    fn note_align_ptr(self: &mut Self, b: &Body, v: Value, align: u64) {
        if align < 2 || (align & align - 1) != 0 {
            return;
        }
        let al = align.trailing_zeros().min(30) as u32;
        if (v & (VPARAM | VFLAG)) == 0 && v != VNONE && b.insts[v as usize].op == O_PTRTOINT {
            let pv = b.insts[v as usize].a;
            if pv != VNONE && (pv & VFLAG) == 0 {
                let prev = switch self.ub.get(&(ALIGN_KEY | pv as u64)) {
                    Some(x) => *x,
                    None => 0u32,
                };
                if al > prev {
                    self.enter(LOG_UB, ALIGN_KEY | pv as u64, al);
                }
            }
        }
    }

    // Extracts known-bit (`tnum`), pointer non-null/alignment, and floating-point non-NaN/non-neg
    // facts from a path-true condition `c` into scoped `ub` tables. Recurses through `O_AND` up to
    // `depth`; sound only when `c` dominates the current dominator-tree scope.
    fn assume_cond_extra(self: &mut Self, pk: &Package, b: &Body, c: Value, depth: u32) {
        if c == VNONE || (c & (VPARAM | VFLAG)) != 0 {
            return;
        }
        let t = b.insts[c as usize];
        if t.op == O_AND && depth != 0 {
            self.assume_cond_extra(pk, b, t.a, depth - 1);
            self.assume_cond_extra(pk, b, t.b, depth - 1);
            return;
        }
        if t.op == O_ICMP && !is_vec(b.type_of(t.a)) {
            if t.aux == C_NE && b.type_of(t.a) == T_PTR {
                if int_bits(b, t.b) == Some(0u64) && (t.a & VFLAG) == 0 {
                    self.enter(LOG_UB, NONNULL_KEY | t.a as u64, 1);
                } else if int_bits(b, t.a) == Some(0u64) && (t.b & VFLAG) == 0 {
                    self.enter(LOG_UB, NONNULL_KEY | t.b as u64, 1);
                }
            }
            if t.aux == C_EQ {
                let (lhs, rhs_c) = if let Some(kc) = int_bits(b, t.b) {
                    (t.a, Some(kc))
                } else if let Some(kc) = int_bits(b, t.a) {
                    (t.b, Some(kc))
                } else {
                    (VNONE, Option::<u64>::None)
                };
                if lhs != VNONE && rhs_c.is_some() && (lhs & VFLAG) == 0 && is_int(b.type_of(lhs)) && b.type_of(lhs) != T_I128 {
                    let m = width_mask(b.type_of(lhs), pk.ptr_bytes);
                    let cc = rhs_c.unwrap() & m;
                    self.note_kzero(lhs, m & ~cc);
                    self.note_kone(lhs, cc);
                    if (lhs & VPARAM) == 0 {
                        let lt = b.insts[lhs as usize];
                        if lt.op == O_AND {
                            if let Some(km) = int_bits(b, lt.b) {
                                let mk = km & m;
                                if (cc & ~mk) == 0 {
                                    self.note_kzero(lt.a, mk & ~cc);
                                    self.note_kone(lt.a, mk & cc);
                                    if cc == 0 && mk > 0 && (mk + 1 & mk) == 0 {
                                        self.note_align_ptr(b, lt.a, mk + 1);
                                    }
                                }
                            } else if let Some(km) = int_bits(b, lt.a) {
                                let mk = km & m;
                                if (cc & ~mk) == 0 {
                                    self.note_kzero(lt.b, mk & ~cc);
                                    self.note_kone(lt.b, mk & cc);
                                    if cc == 0 && mk > 0 && (mk + 1 & mk) == 0 {
                                        self.note_align_ptr(b, lt.b, mk + 1);
                                    }
                                }
                            }
                        } else if lt.op == O_OR {
                            if let Some(km) = int_bits(b, lt.b) {
                                let mk = km & m;
                                if (mk & ~cc) == 0 {
                                    let free = m & ~mk;
                                    self.note_kzero(lt.a, free & ~cc);
                                    self.note_kone(lt.a, free & cc);
                                }
                            } else if let Some(km) = int_bits(b, lt.a) {
                                let mk = km & m;
                                if (mk & ~cc) == 0 {
                                    let free = m & ~mk;
                                    self.note_kzero(lt.b, free & ~cc);
                                    self.note_kone(lt.b, free & cc);
                                }
                            }
                        } else if cc == 0 && (lt.op == O_UREM || lt.op == O_SREM) {
                            if let Some(kd) = int_bits(b, lt.b) {
                                let d = kd & m;
                                if d >= 2 && (d & d - 1) == 0 {
                                    self.note_kzero(lt.a, d - 1);
                                    self.note_align_ptr(b, lt.a, d);
                                }
                            }
                        }
                    }
                }
            }
            if (t.aux == C_UGE || t.aux == C_UGT) && (t.a & VFLAG) == 0 && is_int(b.type_of(t.a)) && b.type_of(t.a) != T_I128 {
                if let Some(kc) = int_bits(b, t.b) {
                    let m = width_mask(b.type_of(t.a), pk.ptr_bytes);
                    let cc = kc & m;
                    let lo = if t.aux == C_UGE {
                        cc
                    } else if cc == m {
                        m
                    } else {
                        cc + 1
                    };
                    let diff = lo ^ m;
                    let common = if diff == 0 {
                        m
                    } else {
                        let lz = diff.leading_zeros() as u32;
                        if lz == 0 {
                            0u64
                        } else {
                            m & ~((1u64 << (64 - lz) as u64) - 1)
                        }
                    };
                    if common != 0 {
                        self.note_kone(t.a, common & lo);
                    }
                }
            }
            if (t.aux == C_ULT || t.aux == C_ULE) && (t.a & VFLAG) == 0 {
                if let Some(kc) = int_bits(b, t.b) {
                    let m = width_mask(b.type_of(t.a), pk.ptr_bytes);
                    let hi = if t.aux == C_ULT {
                        if (kc & m) == 0 {
                            0u64
                        } else {
                            (kc & m) - 1
                        }
                    } else {
                        kc & m
                    };
                    if hi < m {
                        let bits = 64 - hi.leading_zeros() as u32;
                        if bits < 64 {
                            self.note_kzero(t.a, m & ~((1u64 << bits as u64) - 1));
                        }
                    }
                }
            }
        } else if t.op == O_FCMP && !is_vec(b.type_of(t.a)) {
            if t.aux >= C_OEQ && t.aux <= C_OGE {
                let mut fa = AF_NONNAN as u32;
                let mut fb = AF_NONNAN as u32;
                let fty = b.type_of(t.a);
                let zero_a = const_bits(b, t.a).is_some() && (const_bits(b, t.a).unwrap() & ~(1u64 << (type_bits(fty, 8) - 1) as u64)) == 0;
                let zero_b = const_bits(b, t.b).is_some() && (const_bits(b, t.b).unwrap() & ~(1u64 << (type_bits(fty, 8) - 1) as u64)) == 0;
                if zero_b && t.aux == C_OGE {
                    fa |= AF_NONNEG;
                } else if zero_b && t.aux == C_OGT {
                    fa |= AF_NONNEG | AF_NO_NEG0;
                } else if zero_a && t.aux == C_OLE {
                    fb |= AF_NONNEG;
                } else if zero_a && t.aux == C_OLT {
                    fb |= AF_NONNEG | AF_NO_NEG0;
                }
                if (t.a & VFLAG) == 0 {
                    let pa = switch self.ub.get(&(FKNOWN_KEY | t.a as u64)) {
                        Some(v) => *v,
                        None => 0u32,
                    };
                    self.enter(LOG_UB, FKNOWN_KEY | t.a as u64, pa | fa);
                }
                if (t.b & VFLAG) == 0 {
                    let pb = switch self.ub.get(&(FKNOWN_KEY | t.b as u64)) {
                        Some(v) => *v,
                        None => 0u32,
                    };
                    self.enter(LOG_UB, FKNOWN_KEY | t.b as u64, pb | fb);
                }
            }
        }
    }

    pub(module) fn ingest_ret_rel(self: &mut Self, pk: &Package, b: &Body, res: Value, arg: Value, lc: u16) {
        if res == VNONE || arg == VNONE || (arg & VFLAG) != 0 || b.type_of(res) != b.type_of(arg) {
            return;
        }
        if lc == C_EQ {
            self.enter(LOG_EQ, eq_key(res, arg), 1);
            self.note_le(res, arg);
            self.note_le(arg, res);
        } else if lc == C_NE {
            self.enter(LOG_EQ, eq_key(res, arg), 0);
        } else if lc == C_ULT {
            self.enter(LOG_REL, rel_key(res, arg), 1);
            self.enter(LOG_UB, NZ_KEY | arg as u64, 1);
            self.note_le(res, arg);
        } else if lc == C_ULE {
            self.note_le(res, arg);
        } else if lc == C_UGT {
            self.enter(LOG_REL, rel_key(arg, res), 1);
            self.enter(LOG_UB, NZ_KEY | res as u64, 1);
            self.note_le(arg, res);
        } else if lc == C_UGE {
            self.note_le(arg, res);
        } else if lc == C_SLT && self.nonneg(pk, b, res) {
            self.enter(LOG_REL, rel_key(res, arg), 1);
            self.note_le(res, arg);
        } else if lc == C_SLE && self.nonneg(pk, b, res) {
            self.note_le(res, arg);
        }
    }

    pub(module) fn wconstant(self: &mut Self, b: &mut Body, lo: u64, hi: u64) Value {
        let h = mix(mix(O_WCONST as u64 | T_I128 as u64 << 8, lo), hi);
        let f = switch self.made.get(&h) {
            Some(y) => *y,
            None => NONE,
        };
        if f != NONE && wide_of(b, f) == Some((lo, hi)) {
            return f;
        }
        let w = b.words.len() as u32;
        b.words.push(lo);
        b.words.push(hi);
        return self.add_const(b, Inst { op: O_WCONST, ty: T_I128, aux: 0, a: w, b: 2, c: VNONE }, h);
    }

    // Assumes all native targets are little-endian; reverse-order byte runs require `Package.bswap`.
    pub(module) fn combine_stores(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        let (x, s0, n0) = stored_piece(b, t.b, pk.ptr_bytes);
        if x == VNONE {
            return false;
        }
        let xt = b.type_of(x);
        let w = type_bytes(xt, pk.ptr_bytes);
        if !is_int(xt) || xt == T_PTR || xt == T_I128 {
            return false;
        }
        let bk = b.blocks[k as usize];
        let end = bk.start + bk.len;
        let mut j = i + 1;
        for _ in 0..3 * w {
            if j >= end {
                break;
            }
            if self.blk_of[j as usize] == k && self.repl[j as usize] != DROPPED {
                let u = b.insts[j as usize];
                if u.op == O_STORE {
                    if u.a == t.a && stored_piece(b, u.b, pk.ptr_bytes).0 == x {
                        return false;
                    }
                    break;
                }
                if u.op == O_LOAD || writes_memory(u) || is_terminator(u.op) {
                    break;
                }
            }
            j += 1;
        }
        let mut at = [i64::MIN; 8];
        for q in 0..n0 {
            at[(s0 + q) as usize] = t.c as i32 + q as i64;
        }
        let mut run = StaticVector::<u32, 8>::new();
        let mut bytes = n0 == 1;
        j = i;
        for _ in 0..3 * w {
            if j == bk.start {
                break;
            }
            j -= 1;
            if self.blk_of[j as usize] != k || self.repl[j as usize] == DROPPED {
                continue;
            }
            let u = b.insts[j as usize];
            if u.op == O_STORE {
                let (y, s, n) = stored_piece(b, u.b, pk.ptr_bytes);
                if y != x || u.a != t.a || u.aux != t.aux || run.len() == 7 {
                    break;
                }
                for q in s..s + n {
                    if at[q as usize] != i64::MIN {
                        return false;
                    }
                    at[q as usize] = u.c as i32 + (q - s) as i64;
                }
                bytes = bytes && n == 1;
                run.push(j);
                continue;
            }
            if u.op == O_LOAD || writes_memory(u) || is_terminator(u.op) {
                break;
            }
        }
        if run.len() == 0 {
            return false;
        }
        let mut lo = w;
        let mut hi: u32 = 0;
        for q in 0..w {
            if at[q as usize] != i64::MIN {
                lo = lo.min(q);
                hi = q;
            }
        }
        let n = hi - lo + 1;
        if n != 2 && n != 4 && n != 8 {
            return false;
        }
        let mut le = true;
        let mut be = pk.bswap && bytes;
        for q in lo..hi + 1 {
            let a = at[q as usize];
            le = le && a != i64::MIN && a == at[lo as usize] + (q - lo) as i64;
            be = be && a != i64::MIN && a == at[hi as usize] + (hi - q) as i64;
        }
        if !le && !be {
            return false;
        }
        let pt = if n == 2 {
            T_I16
        } else if n == 4 {
            T_I32
        } else {
            T_I64
        };
        let mut v = x;
        if lo != 0 {
            let sh = self.constant(b, xt, 8 * lo as u64);
            v = self.made(pk, b, k, i, Inst { op: O_LSHR, ty: xt, aux: 0, a: v, b: sh, c: VNONE });
        }
        if pt != xt {
            v = self.made(pk, b, k, i, Inst { op: O_TRUNC, ty: pt, aux: 0, a: v, b: VNONE, c: VNONE });
        }
        if !le {
            v = self.made(pk, b, k, i, Inst { op: O_BSWAP, ty: pt, aux: 0, a: v, b: VNONE, c: VNONE });
        }
        for q in 0..run.len() {
            self.repl[run[q] as usize] = DROPPED;
        }
        let off = if le {
            at[lo as usize]
        } else {
            at[hi as usize]
        };
        b.insts[i as usize] = Inst {
            op: O_STORE,
            ty: T_NONE,
            aux: t.aux & ~MEM_TBAA,
            a: t.a,
            b: v,
            c: (off as i32) as u32,
        };
        return true;
    }

    const fn load_addr_key(self: &Self, pk: &Package, b: &Body, ptr: Value, disp: i64) (Value, Value, u16, i64, Value) {
        let mut base = self.val(ptr);
        let mut didx = VNONE;
        let mut dscale: u16 = 0;
        let mut off = disp;
        let mut dyn_ptr = VNONE;
        let pb = pk.ptr_bytes;
        for _ in 0..4 {
            if (base & (VPARAM | VFLAG)) != 0 || base == VNONE {
                break;
            }
            let p = b.insts[base as usize];
            if p.op != O_PTRADD {
                break;
            }
            let pc: i64 = p.c as i32;
            if p.b == VNONE {
                if pc < -0x40000000 || pc > 0x3FFFFFFF {
                    break;
                }
                off += pc;
                base = self.val(p.a);
                dyn_ptr = VNONE;
                continue;
            }
            let sc = scale_of(p);
            if sc == 0 {
                if pc < -0x40000000 || pc > 0x3FFFFFFF {
                    break;
                }
                off += pc;
                base = self.val(p.a);
                dyn_ptr = VNONE;
                continue;
            }
            let idx = self.val(p.b);
            if let Some(c) = int_bits(b, idx) {
                let cv = c as i64;
                if cv < -0x100000 || cv > 0x100000 || pc < -0x40000000 || pc > 0x3FFFFFFF {
                    break;
                }
                off += cv * sc as i64 + pc;
                base = self.val(p.a);
                dyn_ptr = VNONE;
                continue;
            }
            if didx != VNONE || pc < -0x40000000 || pc > 0x3FFFFFFF {
                break;
            }
            if (idx & (VPARAM | VFLAG)) == 0 && idx != VNONE {
                let ai = b.insts[idx as usize];
                if (ai.op == O_ADD || ai.op == O_SUB) && is_int(ai.ty) && type_bytes(ai.ty, pb) == pb {
                    if let Some(c) = int_bits(b, ai.b) {
                        let cv = c as i64;
                        if cv >= -0x100000 && cv <= 0x100000 {
                            didx = self.val(ai.a);
                            dscale = sc as u16;
                            off += ast::pick(ai.op == O_ADD, cv, -cv) * sc as i64 + pc;
                            base = self.val(p.a);
                            continue;
                        }
                    } else {
                        if ai.op == O_ADD {
                            if let Some(c) = int_bits(b, ai.a) {
                                let cv = c as i64;
                                if cv >= -0x100000 && cv <= 0x100000 {
                                    didx = self.val(ai.b);
                                    dscale = sc as u16;
                                    off += cv * sc as i64 + pc;
                                    base = self.val(p.a);
                                    continue;
                                }
                            }
                        }
                    }
                }
            }
            if p.c == 0 {
                dyn_ptr = base;
            }
            didx = idx;
            dscale = sc as u16;
            off += pc;
            base = self.val(p.a);
        }
        return base, didx, dscale, off, dyn_ptr;
    }

    // Coalesces shift/or/add trees of adjacent same-block non-volatile loads (two half-width loads
    // or 2/4/8 byte loads in little- or big-endian order) into a single wide `O_LOAD` (plus
    // `O_BSWAP` when big-endian and `pk.bswap` is set). Rejects if any intervening instruction
    // between the earliest component load and `i` writes memory. Also collapses shift/mask/or
    // trees of adjacent byte-extracts from a single wider integer value `src`.
    pub(module) fn combine_loads(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        return self.combine_load_tree(pk, b, k, i) || self.combine_byte_extracts(pk, b, k, i);
    }

    const fn byte_extract_piece(self: &Self, b: &Body, pb: u32, tty: u8, n: u32, v0: Value) (Value, u32, u32, u32) {
        let v = self.val(v0);
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return (VNONE, 0, 0, 0);
        }
        let mut dst_byte: u32 = 0;
        let mut u = v;
        let mut shifted = false;
        let vx = b.insts[v as usize];
        if vx.op == O_SHL && vx.ty == tty {
            let sh = int_bits(b, vx.b);
            if sh.is_none() || sh.unwrap() % 8 != 0 || sh.unwrap() >= 8 * n as u64 {
                return (VNONE, 0, 0, 0);
            }
            dst_byte = (sh.unwrap() / 8) as u32;
            u = self.val(vx.a);
            shifted = true;
            if (u & (VPARAM | VFLAG)) != 0 || u == VNONE {
                return (VNONE, 0, 0, 0);
            }
        }
        let ux = b.insts[u as usize];
        let mut w: u32 = 0;
        let mut bias: u32 = 0;
        let mut cur = u;
        if ux.op == O_ZEXT && ux.ty == tty {
            cur = self.val(ux.a);
            let it = b.type_of(cur);
            let ib = type_bytes(it, pb);
            if !is_int(it) || ib != 1 && ib != 2 && ib != 4 {
                return (VNONE, 0, 0, 0);
            }
            w = ib.min(n - dst_byte);
            if w > 1 && (cur & (VPARAM | VFLAG)) == 0 && cur != VNONE && b.insts[cur as usize].op == O_LSHR {
                let lx = b.insts[cur as usize];
                if let Some(ls) = int_bits(b, lx.b) {
                    if ls % 8 == 0 && ls / 8 + 1 == type_bytes(lx.ty, pb) as u64 {
                        w = 1;
                    }
                }
            }
        } else if ux.op == O_AND && ux.ty == tty {
            let cb = int_bits(b, ux.b);
            let (m_opt, other) = if cb.is_some() {
                (cb, ux.a)
            } else {
                (int_bits(b, ux.a), ux.b)
            };
            if m_opt.is_none() {
                return (VNONE, 0, 0, 0);
            }
            let m = m_opt.unwrap() & width_mask(tty, pb);
            if m == 0xFF {
                w = 1;
                cur = self.val(other);
            } else if shifted && (m == 0xFFFF || m == 0xFFFFFFFF) {
                w = ast::pick(m == 0xFFFF, 2u32, 4u32).min(n - dst_byte);
                cur = self.val(other);
            } else if !shifted && m != 0 && m.trailing_zeros() % 8 == 0 {
                let dk = m.trailing_zeros() as u32 / 8;
                let sm = m >> (8 * dk) as u64;
                let sw = if sm == 0xFF {
                    1u32
                } else if sm == 0xFFFF {
                    2u32
                } else if sm == 0xFFFFFFFF {
                    4u32
                } else {
                    0u32
                };
                if sw == 0 || dk + sw > n {
                    return (VNONE, 0, 0, 0);
                }
                dst_byte = dk;
                bias = dk;
                w = sw;
                cur = self.val(other);
            } else {
                return (VNONE, 0, 0, 0);
            }
        } else if shifted && dst_byte == n - 1 {
            w = 1;
        } else if !shifted && (ux.op == O_LSHR || ux.op == O_TRUNC) {
            let mut probe = u;
            for _ in 0..4u32 {
                if (probe & (VPARAM | VFLAG)) != 0 || probe == VNONE || b.insts[probe as usize].op != O_TRUNC {
                    break;
                }
                probe = self.val(b.insts[probe as usize].a);
            }
            if (probe & (VPARAM | VFLAG)) != 0 || probe == VNONE || b.insts[probe as usize].op != O_LSHR {
                return (VNONE, 0, 0, 0);
            }
            let lx = b.insts[probe as usize];
            let ls = int_bits(b, lx.b);
            if ls.is_none() || ls.unwrap() % 8 != 0 || ls.unwrap() / 8 + 1 != type_bytes(lx.ty, pb) as u64 {
                return (VNONE, 0, 0, 0);
            }
            w = 1;
        } else {
            return (VNONE, 0, 0, 0);
        }
        let mut cur_byte = bias;
        for _ in 0..6u32 {
            if (cur & (VPARAM | VFLAG)) != 0 || cur == VNONE {
                break;
            }
            let cx = b.insts[cur as usize];
            if cx.op == O_TRUNC {
                let tb = type_bytes(cx.ty, pb);
                if cur_byte + w > tb {
                    return (VNONE, 0, 0, 0);
                }
                cur = self.val(cx.a);
                continue;
            }
            if cx.op == O_ZEXT {
                let xa = self.val(cx.a);
                let xb = type_bytes(b.type_of(xa), pb);
                if !is_int(b.type_of(xa)) || cur_byte + w > xb {
                    return (VNONE, 0, 0, 0);
                }
                cur = xa;
                continue;
            }
            if cx.op == O_AND {
                let cb = int_bits(b, cx.b);
                let (m_opt, other) = if cb.is_some() {
                    (cb, cx.a)
                } else {
                    (int_bits(b, cx.a), cx.b)
                };
                let need = (1u64 << 8 * w as u64) - 1 << 8 * cur_byte as u64;
                if m_opt.is_some() && (m_opt.unwrap() & need) == need {
                    cur = self.val(other);
                    continue;
                }
                break;
            }
            if cx.op == O_LSHR {
                let sh = int_bits(b, cx.b);
                if sh.is_none() || sh.unwrap() % 8 != 0 {
                    break;
                }
                let s = (sh.unwrap() / 8) as u32;
                let ctb = type_bytes(cx.ty, pb);
                if cur_byte + s + w > ctb {
                    return (VNONE, 0, 0, 0);
                }
                cur_byte += s;
                cur = self.val(cx.a);
                continue;
            }
            break;
        }
        return (cur, cur_byte, dst_byte, w);
    }

    fn combine_byte_extracts(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        let pb = pk.ptr_bytes;
        let n = type_bytes(t.ty, pb);
        if t.op != O_OR && t.op != O_ADD || !is_int(t.ty) || n != 2 && n != 4 && n != 8 {
            return false;
        }
        let mut stack = [VNONE; 16];
        stack[0] = t.a;
        stack[1] = t.b;
        let mut sp: usize = 2;
        let mut seen: u32 = 0;
        let mut src = VNONE;
        let mut src_of_dst = [0u32; 8];
        let mut rev_ok = pk.bswap;
        let mut pieces: u32 = 0;
        for _ in 0..4 * n {
            if sp == 0 {
                break;
            }
            sp -= 1;
            let v = self.val(stack[sp]);
            if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
                return false;
            }
            let x = b.insts[v as usize];
            if (x.op == O_OR || x.op == O_ADD) && x.ty == t.ty {
                if sp + 2 > 16 {
                    return false;
                }
                stack[sp] = x.a;
                stack[sp + 1] = x.b;
                sp += 2;
                continue;
            }
            let (psrc, psb, pdb, pw) = self.byte_extract_piece(b, pb, t.ty, n, v);
            if psrc == VNONE || pw == 0 || pdb + pw > n {
                return false;
            }
            let sty = b.type_of(psrc);
            if !is_int(sty) || is_vec(sty) || sty == T_PTR || sty == T_I128 {
                return false;
            }
            if src == VNONE {
                src = psrc;
            } else if psrc != src {
                return false;
            }
            let lmask = (1u32 << pw) - 1 << pdb;
            if (seen & lmask) != 0 {
                return false;
            }
            seen |= lmask;
            if pw > 1 {
                rev_ok = false;
            }
            for q in 0..pw {
                src_of_dst[(pdb + q) as usize] = psb + q;
            }
            pieces += 1;
        }
        if sp != 0 || pieces < 2 || src == VNONE {
            return false;
        }
        let wn: u32 = if seen == (1u32 << n) - 1 {
            n
        } else if seen == 0xF && n == 8 {
            4
        } else if seen == 0x3 && n >= 4 {
            2
        } else {
            0
        };
        if wn <= 1 {
            return false;
        }
        if wn < n {
            let bk = b.blocks[k as usize];
            let end = bk.start + bk.len;
            for q in i + 1..end {
                let u = b.insts[q as usize];
                if u.op != O_OR && u.op != O_ADD || u.ty != t.ty {
                    continue;
                }
                let ua = self.val(u.a);
                let ub = self.val(u.b);
                if ua != i && ub != i {
                    continue;
                }
                let other = ast::pick(ua == i, ub, ua);
                if other == VNONE || (other & (VPARAM | VFLAG)) != 0 {
                    continue;
                }
                let oop = b.insts[other as usize].op;
                if oop == O_OR || oop == O_ADD || oop == O_SHL || oop == O_ZEXT || oop == O_AND || oop == O_LSHR || oop == O_TRUNC {
                    return false;
                }
            }
        }
        let base_fwd = src_of_dst[0];
        let base_rev = src_of_dst[(wn - 1) as usize];
        let mut fwd = true;
        let mut rev = rev_ok;
        for j in 0..wn {
            fwd = fwd && src_of_dst[j as usize] == base_fwd + j;
            rev = rev && src_of_dst[j as usize] == base_rev + (wn - 1 - j);
        }
        if !fwd && !rev {
            return false;
        }
        let base_byte = ast::pick(fwd, base_fwd, base_rev);
        let src_ty = b.type_of(src);
        if base_byte + wn > type_bytes(src_ty, pb) {
            return false;
        }
        let wt = if wn == 2 {
            T_I16
        } else if wn == 4 {
            T_I32
        } else {
            T_I64
        };
        let mut cur = src;
        if base_byte == 0 && wt == src_ty && fwd && wn == n {
            self.repl[i as usize] = src;
            return true;
        }
        if base_byte > 0 {
            let sh = self.constant(b, src_ty, 8 * base_byte as u64);
            let sh_inst = Inst { op: O_LSHR, ty: src_ty, aux: 0, a: cur, b: sh, c: VNONE };
            if wt == src_ty && fwd && wn == n {
                b.insts[i as usize] = sh_inst;
                self.refold = true;
                return true;
            }
            cur = self.before(b, k, i, sh_inst);
        }
        if wt != src_ty {
            let tr_inst = Inst { op: O_TRUNC, ty: wt, aux: 0, a: cur, b: VNONE, c: VNONE };
            if fwd && wn == n {
                b.insts[i as usize] = tr_inst;
                self.refold = true;
                return true;
            }
            cur = self.before(b, k, i, tr_inst);
        }
        if !fwd {
            let bs_inst = Inst { op: O_BSWAP, ty: wt, aux: 0, a: cur, b: VNONE, c: VNONE };
            if wn == n {
                b.insts[i as usize] = bs_inst;
                self.refold = true;
                return true;
            }
            cur = self.before(b, k, i, bs_inst);
        }
        b.insts[i as usize] = Inst { op: O_ZEXT, ty: t.ty, aux: 0, a: cur, b: VNONE, c: VNONE };
        self.refold = true;
        return true;
    }

    fn combine_load_tree(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        let n = type_bytes(t.ty, pk.ptr_bytes);
        if t.op != O_OR && t.op != O_ADD || !is_int(t.ty) || n != 2 && n != 4 && n != 8 {
            return false;
        }
        let ra = self.val(t.a);
        let rb = self.val(t.b);
        if (ra & (VPARAM | VFLAG)) != 0 || (rb & (VPARAM | VFLAG)) != 0 || ra == VNONE || rb == VNONE {
            return false;
        }
        let opa = b.insts[ra as usize].op;
        let opb = b.insts[rb as usize].op;
        if opa != O_SHL && opa != O_ZEXT && opa != O_OR && opa != O_ADD || opb != O_SHL && opb != O_ZEXT && opb != O_OR && opb != O_ADD {
            return false;
        }
        if (n == 4 || n == 8) && (opa == O_ZEXT && opb == O_SHL || opb == O_ZEXT && opa == O_SHL) {
            let hty = ast::pick(n == 8, T_I32, T_I16);
            let hsh = (n * 4) as u64;
            let hb = (n / 2) as i64;
            for side in 0..2 {
                let lo_v = self.val(ast::pick(side == 0, t.a, t.b));
                let hi_v = self.val(ast::pick(side == 0, t.b, t.a));
                if (lo_v & (VPARAM | VFLAG)) != 0 || (hi_v & (VPARAM | VFLAG)) != 0 || lo_v == VNONE || hi_v == VNONE {
                    continue;
                }
                let lz = b.insts[lo_v as usize];
                let hs = b.insts[hi_v as usize];
                if lz.op != O_ZEXT || lz.ty != t.ty || hs.op != O_SHL || hs.ty != t.ty || int_bits(b, hs.b) != Some(hsh) {
                    continue;
                }
                let hzv = self.val(hs.a);
                if (hzv & (VPARAM | VFLAG)) != 0 || hzv == VNONE {
                    continue;
                }
                let hz = b.insts[hzv as usize];
                if hz.op != O_ZEXT || hz.ty != t.ty {
                    continue;
                }
                let lv0 = self.val(lz.a);
                let lv1 = self.val(hz.a);
                if (lv0 & (VPARAM | VFLAG)) != 0 || (lv1 & (VPARAM | VFLAG)) != 0 || lv0 >= i || lv1 >= i || lv0 as usize >= self.blk_of.len() || lv1 as usize >= self.blk_of.len() || self.blk_of[lv0 as usize] != k || self.blk_of[lv1 as usize] != k || self.moved[lv0 as usize] || self.moved[lv1 as usize] {
                    continue;
                }
                let l0 = b.insts[lv0 as usize];
                let l1 = b.insts[lv1 as usize];
                if l0.op != O_LOAD || l1.op != O_LOAD || l0.ty != hty || l1.ty != hty || ((l0.aux | l1.aux) & (MEM_VOLATILE | MEM_BLOCK)) != 0 {
                    continue;
                }
                let (b0, d0, s0, o0, dp0) = self.load_addr_key(pk, b, l0.a, l0.c as i32);
                let (b1, d1, s1, o1, dp1) = self.load_addr_key(pk, b, l1.a, l1.c as i32);
                if b0 != b1 || d0 != d1 || s0 != s1 || o1 != o0 + hb || o0 < -0x80000000 || o0 > 0x7FFFFFFF {
                    continue;
                }
                let first = ast::pick(lv0 < lv1, lv0, lv1);
                let mut clean = true;
                for q in first + 1..i {
                    if writes_memory(b.insts[q as usize]) {
                        clean = false;
                        break;
                    }
                }
                if clean {
                    let al = (l0.aux & 15).min(n.trailing_zeros() as u16);
                    let same_ptr = self.val(l0.a) == self.val(l1.a) && (l1.c as i32) as i64 == (l0.c as i32) as i64 + hb;
                    let addr = if same_ptr {
                        self.val(l0.a)
                    } else if d0 == VNONE {
                        b0
                    } else if dp0 != VNONE {
                        dp0
                    } else if dp1 != VNONE {
                        dp1
                    } else {
                        self.before(b, k, i, Inst { op: O_PTRADD, ty: T_PTR, aux: s0, a: b0, b: d0, c: 0 })
                    };
                    let disp = ast::pick(same_ptr, l0.c, o0 as u32);
                    b.insts[i as usize] = Inst { op: O_LOAD, ty: t.ty, aux: al, a: addr, b: VNONE, c: disp };
                    return true;
                }
            }
        }
        let mut stack = [VNONE; 16];
        stack[0] = t.a;
        stack[1] = t.b;
        let mut sp: usize = 2;
        let mut seen: u32 = 0;
        let mut base = VNONE;
        let mut didx = VNONE;
        let mut dscale: u16 = 0;
        let mut dyn_ptr = VNONE;
        let mut boff: i64 = 0;
        let mut roff: i64 = 0;
        let mut fwd = true;
        let mut rev = pk.bswap;
        let mut first = i;
        let single_pred = if k != 0 && self.pred_at[k as usize + 1] - self.pred_at[k as usize] == 1 {
            let p = self.preds[self.pred_at[k as usize] as usize];
            ast::pick(p != k, p, NONE)
        } else {
            NONE
        };
        let mut pred_first = NONE;
        // Each step takes one node of the tree: at most 2n of them before the bytes run out.
        for _ in 0..4 * n {
            if sp == 0 {
                break;
            }
            sp -= 1;
            let v = self.val(stack[sp]);
            if (v & (VPARAM | VFLAG)) != 0 {
                return false;
            }
            let x = b.insts[v as usize];
            if (x.op == O_OR || x.op == O_ADD) && x.ty == t.ty {
                if sp + 2 > 16 {
                    return false;
                }
                stack[sp] = x.a;
                stack[sp + 1] = x.b;
                sp += 2;
                continue;
            }
            let mut sh: u64 = 0;
            let mut zv = v;
            if x.op == O_SHL && x.ty == t.ty {
                let c = int_bits(b, x.b);
                if c.is_none() {
                    return false;
                }
                sh = c.unwrap();
                zv = self.val(x.a);
            }
            if (zv & (VPARAM | VFLAG)) != 0 || b.insts[zv as usize].op != O_ZEXT || b.insts[zv as usize].ty != t.ty {
                return false;
            }
            let lv = self.val(b.insts[zv as usize].a);
            if (lv & (VPARAM | VFLAG)) != 0 || lv as usize >= self.blk_of.len() {
                return false;
            }
            let l = b.insts[lv as usize];
            let lw = if l.ty == T_I8 {
                1u64
            } else if l.ty == T_I16 {
                2u64
            } else if l.ty == T_I32 {
                4u64
            } else {
                0u64
            };
            let j = sh / 8;
            let lbk = self.blk_of[lv as usize];
            let in_k = lbk == k;
            let in_p = !in_k && single_pred != NONE && lbk == single_pred;
            let lmask = if lw != 0 && j + lw <= n as u64 {
                (1u32 << lw as u32) - 1 << j as u32
            } else {
                0u32
            };
            if l.op != O_LOAD || lw == 0 || (l.aux & (MEM_VOLATILE | MEM_BLOCK)) != 0 || sh % 8 != 0 || j + lw > n as u64 || (seen & lmask) != 0 || !in_k && !in_p || self.moved[lv as usize] {
                return false;
            }
            seen |= lmask;
            if lw > 1 {
                rev = false;
            }
            let (lb, ld_idx, ld_sc, loff, ldp) = self.load_addr_key(pk, b, l.a, l.c as i32);
            let o = loff - j as i64;
            let ro = loff + j as i64 - (n - 1) as i64;
            if base == VNONE {
                base = lb;
                didx = ld_idx;
                dscale = ld_sc;
                dyn_ptr = ldp;
                boff = o;
                roff = ro;
            } else if lb != base || ld_idx != didx || ld_sc != dscale {
                return false;
            } else if dyn_ptr == VNONE && ldp != VNONE {
                dyn_ptr = ldp;
            }
            fwd = fwd && o == boff;
            rev = rev && ro == roff;
            if !fwd && !rev {
                return false;
            }
            if in_k && lv < first {
                first = lv;
            } else if in_p && (pred_first == NONE || lv < pred_first) {
                pred_first = lv;
            }
        }
        let wn: u32 = if seen == (1u32 << n) - 1 {
            n
        } else if seen == 0xF && n == 8 {
            4
        } else if seen == 0x3 && n >= 4 {
            2
        } else {
            0
        };
        if wn < n {
            rev = false;
            // Wait for the top of an `or`/`add` load-assembly tree before emitting a sub-word load so a
            // full 4- or 8-byte assembly folds in one pass instead of prematurely splitting into narrower
            // loads, while still folding when the enclosing `or`/`add` merges a non-load value.
            let bk = b.blocks[k as usize];
            let end = bk.start + bk.len;
            for q in i + 1..end {
                let u = b.insts[q as usize];
                if u.op != O_OR && u.op != O_ADD || u.ty != t.ty {
                    continue;
                }
                let ua = self.val(u.a);
                let ub = self.val(u.b);
                if ua != i && ub != i {
                    continue;
                }
                let other = ast::pick(ua == i, ub, ua);
                if other == VNONE || (other & (VPARAM | VFLAG)) != 0 {
                    continue;
                }
                let mut ox = b.insts[other as usize];
                if ox.op == O_SHL && ox.ty == t.ty {
                    let sa = self.val(ox.a);
                    if sa == VNONE || (sa & (VPARAM | VFLAG)) != 0 {
                        continue;
                    }
                    ox = b.insts[sa as usize];
                }
                if ox.op == O_OR || ox.op == O_ADD {
                    return false;
                }
                if ox.op == O_ZEXT && ox.ty == t.ty {
                    let la = self.val(ox.a);
                    if la != VNONE && (la & (VPARAM | VFLAG)) == 0 && b.insts[la as usize].op == O_LOAD {
                        return false;
                    }
                }
            }
        }
        if sp != 0 || wn <= 1 || !fwd && !rev {
            return false;
        }
        let off = ast::pick(fwd, boff, roff);
        if off < -0x80000000 || off > 0x7FFFFFFF {
            return false;
        }
        if pred_first != NONE {
            let pbk = b.blocks[single_pred as usize];
            for q in pred_first..pbk.start + pbk.len {
                if writes_memory(b.insts[q as usize]) {
                    return false;
                }
            }
            for q in b.blocks[k as usize].start..i {
                if writes_memory(b.insts[q as usize]) {
                    return false;
                }
            }
        } else {
            for q in first..i {
                if writes_memory(b.insts[q as usize]) {
                    return false;
                }
            }
        }
        let addr = if didx == VNONE {
            base
        } else if dyn_ptr != VNONE {
            dyn_ptr
        } else {
            self.before(b, k, i, Inst { op: O_PTRADD, ty: T_PTR, aux: dscale, a: base, b: didx, c: 0 })
        };
        if wn < n {
            let ld_ty = ast::pick(wn == 4, T_I32, T_I16);
            let w = self.before(b, k, i, Inst { op: O_LOAD, ty: ld_ty, aux: 0, a: addr, b: VNONE, c: off as u32 });
            b.insts[i as usize] = Inst { op: O_ZEXT, ty: t.ty, aux: 0, a: w, b: VNONE, c: VNONE };
            self.refold = true;
            return true;
        }
        let ld = Inst { op: O_LOAD, ty: t.ty, aux: 0, a: addr, b: VNONE, c: off as u32 };
        if fwd {
            b.insts[i as usize] = ld;
            return true;
        }
        let w = self.before(b, k, i, ld);
        b.insts[i as usize] = Inst { op: O_BSWAP, ty: t.ty, aux: 0, a: w, b: VNONE, c: VNONE };
        return true;
    }

    // Collapses chains of constant equality (`O_OR` of `C_EQ`) or inequality (`O_AND` of `C_NE`)
    // comparisons against a common integer `x` into a single range check, 1-bit-difference mask
    // test, or 64-bit constant bitmask membership test (`(mask >> (x - lo)) & 1`). Defers to the
    // outer chain root (`in_or` / adjacent `O_AND`) so multi-term trees fold as one bitset.
    pub(module) fn bit_set(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if is_vec(t.ty) || t.op != O_OR && t.op != O_AND {
            return false;
        }
        let is_and = t.op == O_AND;
        let cmp_aux = ast::pick(is_and, C_NE, C_EQ);
        let ca_ok = (t.a & (VPARAM | VFLAG)) == 0 && (b.insts[t.a as usize].op == t.op || is_and && b.insts[t.a as usize].op == O_XOR || !is_and && b.insts[t.a as usize].op == O_AND) && b.insts[t.a as usize].ty == t.ty;
        let cb_ok = (t.b & (VPARAM | VFLAG)) == 0 && (b.insts[t.b as usize].op == t.op || is_and && b.insts[t.b as usize].op == O_XOR || !is_and && b.insts[t.b as usize].op == O_AND) && b.insts[t.b as usize].ty == t.ty;
        if !ca_ok && !cb_ok {
            if (t.a & (VPARAM | VFLAG)) != 0 || (t.b & (VPARAM | VFLAG)) != 0 {
                return false;
            }
            let ua = b.insts[t.a as usize];
            let ub = b.insts[t.b as usize];
            if ua.op != O_ICMP || ub.op != O_ICMP || ua.aux != cmp_aux || ub.aux != cmp_aux || ua.ty != t.ty || ub.ty != t.ty || ua.a != ub.a {
                return false;
            }
            let x = ua.a;
            let ty = b.type_of(x);
            if !is_int(ty) || is_vec(ty) || ty == T_I128 {
                return false;
            }
            let ca = int_bits(b, ua.b);
            let cb = int_bits(b, ub.b);
            if ca.is_none() || cb.is_none() {
                return false;
            }
            let m = width_mask(ty, pk.ptr_bytes);
            let k0 = ca.unwrap() & m;
            let k1 = cb.unwrap() & m;
            if k0 == k1 {
                return false;
            }
            let lo = k0.min(k1);
            let hi = k0.max(k1);
            let diff = k0 ^ k1;
            let is_adj = hi - lo == 1;
            let is_bit1 = (diff & diff - 1) == 0;
            if !is_adj && !is_bit1 {
                return false;
            }
            self.readers(b);
            if !is_and && i as usize < self.in_or.len() && self.in_or[i as usize] {
                return false;
            }
            if is_and {
                let bk = b.blocks[k as usize];
                let lim = (i + 5).min(bk.start + bk.len);
                for j in i + 1..lim {
                    let nxt = b.insts[j as usize];
                    if nxt.op == O_AND && nxt.ty == t.ty && (nxt.a == i || nxt.b == i) {
                        return false;
                    }
                }
            }
            if t.a as usize >= self.icount.len() || self.icount[t.a as usize] != 1 || t.b as usize >= self.icount.len() || self.icount[t.b as usize] != 1 {
                return false;
            }
            if is_adj && lo == 0 {
                let k_one = self.constant(b, ty, 1);
                b.insts[i as usize] = Inst {
                    op: O_ICMP,
                    ty: t.ty,
                    aux: ast::pick(is_and, C_UGT, C_ULE),
                    a: x,
                    b: k_one,
                    c: VNONE,
                };
            } else if is_bit1 {
                let dv = self.constant(b, ty, diff);
                let ov = self.before(b, k, i, Inst { op: O_OR, ty: ty, aux: 0, a: x, b: dv, c: VNONE });
                let kv = self.constant(b, ty, k0 | diff);
                b.insts[i as usize] = Inst { op: O_ICMP, ty: t.ty, aux: cmp_aux, a: ov, b: kv, c: VNONE };
            } else {
                let lv = self.constant(b, ty, lo);
                let dv = self.before(b, k, i, Inst { op: O_SUB, ty: ty, aux: 0, a: x, b: lv, c: VNONE });
                let k_one = self.constant(b, ty, 1);
                b.insts[i as usize] = Inst {
                    op: O_ICMP,
                    ty: t.ty,
                    aux: ast::pick(is_and, C_UGT, C_ULE),
                    a: dv,
                    b: k_one,
                    c: VNONE,
                };
            }
            return true;
        }
        self.readers(b);
        if !is_and && i as usize < self.in_or.len() && self.in_or[i as usize] {
            return false;
        }
        if is_and {
            let bk = b.blocks[k as usize];
            let lim = (i + 5).min(bk.start + bk.len);
            for j in i + 1..lim {
                let nxt = b.insts[j as usize];
                if nxt.op == O_AND && nxt.ty == t.ty && (nxt.a == i || nxt.b == i) {
                    return false;
                }
            }
        }
        // Flatten the comparison chain (including nested bitset tests) up to `SET_MAX` leaves.
        let mut eq_x = StaticVector::<Value, SET_MAX>::new();
        let mut eq_c = StaticVector::<u64, SET_MAX>::new();
        let mut eq_v = StaticVector::<Value, SET_MAX>::new();
        let mut extras = StaticVector::<Value, SET_MAX>::new();
        let mut stack = StaticVector::<Value, SET_MAX>::new();
        stack.push(t.a);
        stack.push(t.b);
        let mut had_bs = false;
        for _ in 0..2 * SET_MAX {
            if stack.len() == 0 {
                break;
            }
            let v = stack.pop().unwrap();
            if (v & (VPARAM | VFLAG)) == 0 {
                let u = b.insts[v as usize];
                if u.op == t.op && u.ty == t.ty && v as usize < self.icount.len() && self.icount[v as usize] == 1 {
                    if stack.len() + 2 > SET_MAX {
                        return false;
                    }
                    stack.push(u.a);
                    stack.push(u.b);
                    continue;
                }
                if u.op == O_ICMP && u.aux == cmp_aux && u.ty == t.ty {
                    let c = int_bits(b, u.b);
                    if c.is_some() {
                        if eq_x.len() == SET_MAX {
                            return false;
                        }
                        eq_x.push(u.a);
                        eq_c.push(c.unwrap());
                        eq_v.push(v);
                        continue;
                    }
                }
                let mut hit_v = v;
                let mut bs_ok = !is_and;
                if is_and && u.op == O_XOR && u.ty == t.ty && int_bits(b, u.b) == Some(1) && (u.a & (VPARAM | VFLAG)) == 0 && v as usize < self.icount.len() && self.icount[v as usize] == 1 {
                    hit_v = u.a;
                    bs_ok = true;
                }
                if bs_ok && hit_v as usize < self.icount.len() && self.icount[hit_v as usize] == 1 {
                    let hu = b.insts[hit_v as usize];
                    if hu.op == O_AND && hu.ty == t.ty && (hu.a & (VPARAM | VFLAG)) == 0 && (hu.b & (VPARAM | VFLAG)) == 0 {
                        let ia = b.insts[hu.a as usize];
                        let ib = b.insts[hu.b as usize];
                        let (inr, shv) = if ia.op == O_ICMP && ia.aux == C_ULE {
                            (ia, hu.b)
                        } else if ib.op == O_ICMP && ib.aux == C_ULE {
                            (ib, hu.a)
                        } else {
                            (Inst { op: 0, ty: 0, aux: 0, a: VNONE, b: VNONE, c: VNONE }, VNONE)
                        };
                        if shv != VNONE {
                            let mut sh_i = b.insts[shv as usize];
                            if sh_i.op == O_TRUNC && (sh_i.a & (VPARAM | VFLAG)) == 0 {
                                sh_i = b.insts[sh_i.a as usize];
                            }
                            if sh_i.op == O_LSHR {
                                let m1 = int_bits(b, sh_i.a);
                                let sp1 = int_bits(b, inr.b);
                                let mut amt = sh_i.b;
                                if (amt & (VPARAM | VFLAG)) == 0 && b.insts[amt as usize].op == O_AND && int_bits(
                                    b,
                                    b.insts[amt as usize].b,
                                ) == Some(63) {
                                    amt = b.insts[amt as usize].a;
                                }
                                if (amt & (VPARAM | VFLAG)) == 0 && b.insts[amt as usize].op == O_ZEXT {
                                    amt = b.insts[amt as usize].a;
                                }
                                if m1.is_some() && sp1.is_some() && amt == inr.a && sp1.unwrap() < 64 {
                                    let mut bx = inr.a;
                                    let mut blo: u64 = 0;
                                    if (bx & (VPARAM | VFLAG)) == 0 && b.insts[bx as usize].op == O_SUB {
                                        let sb = b.insts[bx as usize];
                                        if let Some(lk) = int_bits(b, sb.b) {
                                            bx = sb.a;
                                            blo = lk;
                                        }
                                    }
                                    let bty = b.type_of(bx);
                                    if is_int(bty) && bty != T_I128 {
                                        let bm = width_mask(bty, pk.ptr_bytes);
                                        let mut mm = m1.unwrap();
                                        let sp = sp1.unwrap();
                                        if sp < 63 {
                                            mm &= (1u64 << sp + 1) - 1;
                                        }
                                        let bc = mm.count_ones();
                                        if bc >= 2 && blo <= bm && sp <= bm - blo && eq_x.len() + bc <= SET_MAX {
                                            while mm != 0 {
                                                let bit_i = mm.trailing_zeros() as u64;
                                                mm &= mm - 1;
                                                eq_x.push(bx);
                                                eq_c.push(blo + bit_i);
                                                eq_v.push(v);
                                            }
                                            had_bs = true;
                                            continue;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if extras.len() == SET_MAX {
                return false;
            }
            extras.push(v);
        }
        // Select the most frequent variable spanning `< 64` values and emit range or bitmask check.
        let min_cnt = ast::pick(is_and && !had_bs, 6u32, 3u32);
        if stack.len() != 0 || eq_x.len() < min_cnt as usize {
            return false;
        }
        let mut best_x = VNONE;
        let mut best_n: u32 = 0;
        let mut best_lo = u64::MAX;
        let mut best_hi: u64 = 0;
        for p in 0..eq_x.len() {
            let cx = eq_x[p];
            if cx == best_x {
                continue;
            }
            let ty = b.type_of(cx);
            if !is_int(ty) || ty == T_I128 {
                continue;
            }
            let m = width_mask(ty, pk.ptr_bytes);
            let mut cnt: u32 = 0;
            let mut lo = u64::MAX;
            let mut hi: u64 = 0;
            for q in 0..eq_x.len() {
                if eq_x[q] == cx {
                    let v = eq_c[q] & m;
                    lo = lo.min(v);
                    hi = hi.max(v);
                    cnt += 1;
                }
            }
            if cnt >= min_cnt && hi - lo < 64 && cnt > best_n {
                best_x = cx;
                best_n = cnt;
                best_lo = lo;
                best_hi = hi;
            }
        }
        if best_x == VNONE {
            return false;
        }
        let x = best_x;
        let ty = b.type_of(x);
        let m = width_mask(ty, pk.ptr_bytes);
        let lo = ast::pick(best_hi < 64, 0u64, best_lo);
        let mut mask: u64 = 0;
        let mut dead_cmps: u32 = 0;
        for q in 0..eq_x.len() {
            if eq_x[q] == x {
                mask |= 1u64 << (eq_c[q] & m) - lo;
                let v = eq_v[q];
                if v as usize < self.icount.len() && self.icount[v as usize] == 1 {
                    dead_cmps += 1;
                }
            } else {
                if q == 0 || eq_v[q] != eq_v[q - 1] {
                    if extras.len() == SET_MAX {
                        return false;
                    }
                    extras.push(eq_v[q]);
                }
            }
        }
        if mask.count_ones() < min_cnt as usize {
            return false;
        }
        let min_saved = ast::pick(lo == 0, 4u32, 5u32);
        if dead_cmps < best_n && dead_cmps + best_n - 1 < min_saved {
            return false;
        }
        let tz = mask.trailing_zeros() as u64;
        let msh = mask >> tz;
        if msh != ~0u64 && (msh & msh + 1) == 0 {
            let lo_bit = lo + tz;
            let mut d = x;
            if lo_bit != 0 {
                let lv = self.constant(b, ty, lo_bit);
                d = self.before(b, k, i, Inst { op: O_SUB, ty: ty, aux: 0, a: x, b: lv, c: VNONE });
            }
            let sv = self.constant(b, ty, best_hi - lo_bit);
            let cmp = ast::pick(is_and, C_UGT, C_ULE);
            if extras.len() == 0 {
                b.insts[i as usize] = Inst { op: O_ICMP, ty: t.ty, aux: cmp, a: d, b: sv, c: VNONE };
            } else {
                let mut acc = self.before(b, k, i, Inst { op: O_ICMP, ty: t.ty, aux: cmp, a: d, b: sv, c: VNONE });
                for q in 0..extras.len() - 1 {
                    acc = self.before(b, k, i, Inst { op: t.op, ty: t.ty, aux: 0, a: acc, b: extras[q], c: VNONE });
                }
                b.insts[i as usize] = Inst { op: t.op, ty: t.ty, aux: 0, a: acc, b: extras[extras.len() - 1], c: VNONE };
            }
            return true;
        }
        let mut d = x;
        if lo != 0 {
            let lv = self.constant(b, ty, lo);
            d = self.before(b, k, i, Inst { op: O_SUB, ty: ty, aux: 0, a: x, b: lv, c: VNONE });
        }
        let sv = self.constant(b, ty, best_hi - lo);
        let inr = self.before(b, k, i, Inst { op: O_ICMP, ty: t.ty, aux: C_ULE, a: d, b: sv, c: VNONE });
        let mut d64 = d;
        if type_bits(ty, pk.ptr_bytes) < 64 {
            d64 = self.before(b, k, i, Inst { op: O_ZEXT, ty: T_I64, aux: 0, a: d, b: VNONE, c: VNONE });
        }
        let k63 = self.constant(b, T_I64, 63);
        let amt = self.before(b, k, i, Inst { op: O_AND, ty: T_I64, aux: 0, a: d64, b: k63, c: VNONE });
        let mv = self.constant(b, T_I64, mask);
        let sh = self.before(b, k, i, Inst { op: O_LSHR, ty: T_I64, aux: 0, a: mv, b: amt, c: VNONE });
        let low = self.before(b, k, i, Inst { op: O_TRUNC, ty: t.ty, aux: 0, a: sh, b: VNONE, c: VNONE });
        if is_and {
            let hit = self.before(b, k, i, Inst { op: O_AND, ty: t.ty, aux: 0, a: inr, b: low, c: VNONE });
            let k1 = self.constant(b, t.ty, 1);
            if extras.len() == 0 {
                b.insts[i as usize] = Inst { op: O_XOR, ty: t.ty, aux: 0, a: hit, b: k1, c: VNONE };
            } else {
                let mut acc = self.before(b, k, i, Inst { op: O_XOR, ty: t.ty, aux: 0, a: hit, b: k1, c: VNONE });
                for q in 0..extras.len() - 1 {
                    acc = self.before(b, k, i, Inst { op: O_AND, ty: t.ty, aux: 0, a: acc, b: extras[q], c: VNONE });
                }
                b.insts[i as usize] = Inst {
                    op: O_AND,
                    ty: t.ty,
                    aux: 0,
                    a: acc,
                    b: extras[extras.len() - 1],
                    c: VNONE,
                };
            }
        } else if extras.len() == 0 {
            b.insts[i as usize] = Inst { op: O_AND, ty: t.ty, aux: 0, a: inr, b: low, c: VNONE };
        } else {
            let mut acc = self.before(b, k, i, Inst { op: O_AND, ty: t.ty, aux: 0, a: inr, b: low, c: VNONE });
            for q in 0..extras.len() - 1 {
                acc = self.before(b, k, i, Inst { op: O_OR, ty: t.ty, aux: 0, a: acc, b: extras[q], c: VNONE });
            }
            b.insts[i as usize] = Inst { op: O_OR, ty: t.ty, aux: 0, a: acc, b: extras[extras.len() - 1], c: VNONE };
        }
        if dead_cmps < best_n {
            self.refold = true;
        }
        return true;
    }

    pub(module) fn coalesce_checks(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: Inst) Value {
        let (f, on_true, code, l, r) = check_parts(b, t);
        if f == NONE {
            return VNONE;
        }
        self.cmap.truncate(0);
        let (n, x, c0) = self.check_form(pk, b, code, l, r);
        if n == VNONE {
            return VNONE;
        }
        if x != VNONE {
            let hi_n = self.ubound(pk, b, n, UB_DEPTH);
            if hi_n.is_none() || hi_n.unwrap() > width_mask(b.type_of(n), pk.ptr_bytes) >> 1 {
                return VNONE;
            }
        }
        let mut cmax = c0;
        let mut later = StaticVector::<u32, COALESCE_BLOCKS>::new();
        let mut later_on = StaticVector::<bool, COALESCE_BLOCKS>::new();
        let mut ok = ast::pick(on_true, t.c, t.b);
        for _ in 0..COALESCE_BLOCKS * 2 {
            let s = b.edge_target(ok);
            if s == k || self.pred_at[s as usize + 1] - self.pred_at[s as usize] != 1 || (b.blocks[s as usize].flags & BLOCK_RARE) != 0 || later.len() == COALESCE_BLOCKS {
                break;
            }
            let sb = b.blocks[s as usize];
            for q in 0..b.edge_nargs(ok) {
                if self.cmap.len() < COALESCE_PARAMS {
                    let v = self.resolved(b.edge_arg(ok, q));
                    self.cmap.push((sb.param_start + q, v));
                }
            }
            let mut free = true;
            for j in sb.start..sb.start + sb.len - 1 {
                let u = b.insts[j as usize];
                free = free && !writes_memory(u) && !(u.op >= O_SDIV && u.op <= O_UREM) && u.op != O_PANIC && (u.op != O_LOAD || (u.aux & MEM_VOLATILE) == 0);
            }
            let u = term(b, s);
            if free && u.op == O_JMP {
                ok = u.a;
                continue;
            }
            if !free || u.op != O_BR || u.a < sb.start || u.a >= sb.start + sb.len {
                break;
            }
            let (g, gt, gcode, gl, gr) = check_parts(b, u);
            if g == NONE || g != f && !self.dead_twins(b, f, g) {
                break;
            }
            let (gn, gx, gc) = self.check_form(pk, b, gcode, gl, gr);
            if gn == VNONE || !self.same_read(b, k, n, gn) || x == VNONE != (gx == VNONE) || x != VNONE && !self.same_read(
                b,
                k,
                x,
                gx,
            ) {
                break;
            }
            later.push(u.a);
            later_on.push(gt);
            cmax = cmax.max(gc);
            ok = ast::pick(gt, u.c, u.b);
        }
        if later.len() == 0 || cmax == c0 {
            return VNONE;
        }
        for q in 0..later.len() {
            let j = later[q];
            b.insts[j as usize] = iconst(T_I8, later_on[q] as u64 ^ 1);
        }
        let ty = b.type_of(n);
        let cv = self.constant(b, ty, cmax);
        if x == VNONE {
            return self.placed_at(
                b,
                k,
                i,
                Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(on_true, C_ULE, C_UGT), a: n, b: cv, c: VNONE },
            );
        }
        let sum = self.placed_at(b, k, i, Inst { op: O_ADD, ty: ty, aux: 0, a: x, b: cv, c: VNONE });
        let top = self.placed_at(
            b,
            k,
            i,
            Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(on_true, C_UGE, C_ULT), a: sum, b: n, c: VNONE },
        );
        return self.placed_at(
            b,
            k,
            i,
            Inst { op: ast::pick(on_true, O_OR, O_AND), ty: T_I8, aux: 0, a: t.a, b: top, c: VNONE },
        );
    }

    const fn resolved(self: &Self, v: Value) Value {
        let mut x = self.val(v);
        for _ in 0..COALESCE_PARAMS {
            if (x & VPARAM) == 0 || (x & VFLAG) != 0 || x == VNONE {
                return x;
            }
            let mut next = VNONE;
            for q in 0..self.cmap.len() {
                if (VPARAM | self.cmap[q].0) == x {
                    next = self.cmap[q].1;
                }
            }
            if next == VNONE {
                return x;
            }
            x = self.val(next);
        }
        return x;
    }

    const fn same_read(self: &Self, b: &Body, k: u32, x: Value, y: Value) bool {
        if x == y {
            return true;
        }
        if (x & (VPARAM | VFLAG)) != 0 || (y & (VPARAM | VFLAG)) != 0 || x == VNONE || y == VNONE {
            return false;
        }
        let p = b.insts[x as usize];
        let q = b.insts[y as usize];
        let bk = b.blocks[k as usize];
        if p.op != O_LOAD || q.op != O_LOAD || p.ty != q.ty || p.c != q.c || ((p.aux | q.aux) & MEM_VOLATILE) != 0 || x < bk.start || x >= bk.start + bk.len || self.resolved(
            p.a,
        ) != self.resolved(q.a) {
            return false;
        }
        for j in x + 1..bk.start + bk.len - 1 {
            if writes_memory(b.insts[j as usize]) {
                return false;
            }
        }
        return true;
    }

    fn check_form(self: &Self, pk: &Package, b: &Body, code: u16, l: Value, r: Value) (Value, Value, u64) {
        return check_shape(b, pk.ptr_bytes, code, self.resolved(l), self.resolved(r), |v: Value| self.resolved(v));
    }

    fn range_emit(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, v: Value, in_place: bool) Value {
        let t = b.insts[v as usize];
        let (x, lo, span, empty) = range_of(pk, b, t);
        if x == VNONE {
            return VNONE;
        }
        let neg = t.op == O_OR;
        if empty {
            if in_place {
                b.insts[i as usize] = iconst(t.ty, neg as u64);
                return i;
            }
            return self.constant(b, t.ty, neg as u64);
        }
        let ty = b.type_of(x);
        let lv = self.constant(b, ty, lo);
        let sub = Inst { op: O_SUB, ty: ty, aux: 0, a: x, b: lv, c: VNONE };
        let d = if in_place {
            self.before(b, k, i, sub)
        } else {
            self.placed_at(b, k, i, sub)
        };
        let sv = self.constant(b, ty, span);
        let cmp = Inst { op: O_ICMP, ty: t.ty, aux: ast::pick(neg, C_UGT, C_ULE), a: d, b: sv, c: VNONE };
        if in_place {
            b.insts[i as usize] = cmp;
            return i;
        }
        return self.placed_at(b, k, i, cmp);
    }

    pub(module) fn range_check(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        return self.range_emit(pk, b, k, i, i, true) != VNONE;
    }

    pub(module) fn range_placed(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, v: Value) Value {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return VNONE;
        }
        return self.range_emit(pk, b, k, i, v, false);
    }

    pub(module) fn placed_at(self: &mut Self, b: &mut Body, k: u32, i: u32, t: Inst) Value {
        let v = b.push_at(t, i);
        self.repl.push(VNONE);
        self.frepl.push(VNONE);
        self.moved.push(true);
        self.blk_of.push(k);
        self.hoisted.push(k as u64 << 32 | v as u64);
        return v;
    }

    pub(module) fn bound_min(self: &mut Self, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if !is_op(b, t.a, O_ICMP) || !is_op(b, t.b, O_ICMP) || t.a == t.b {
            return false;
        }
        let p = b.insts[t.a as usize];
        let q = b.insts[t.b as usize];
        let (x, pc, pa, qc, qa) = if p.a == q.a {
            (p.a, p.aux, p.b, q.aux, q.b)
        } else if p.b == q.b {
            (p.b, mirror(p.aux), p.a, mirror(q.aux), q.a)
        } else if p.a == q.b {
            (p.a, p.aux, p.b, mirror(q.aux), q.a)
        } else if p.b == q.a {
            (p.b, mirror(p.aux), p.a, q.aux, q.b)
        } else {
            (VNONE, 0u16, VNONE, 0u16, VNONE)
        };
        if x == VNONE || pc != qc || pc == C_EQ || pc == C_NE || pa == qa || !is_int(b.type_of(x)) || b.type_of(x) == T_I128 {
            return false;
        }
        let below = pc == C_ULT || pc == C_ULE || pc == C_SLT || pc == C_SLE;
        let min = below == (t.op == O_AND);
        let signed = pc >= C_SLT && pc <= C_SGE;
        let ty = b.type_of(pa);
        let c = Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(signed, C_SLT, C_ULT), a: pa, b: qa, c: VNONE };
        let h = self.inner[k as usize];
        let m = if h != NONE && self.preh[h as usize] != NONE && self.outside(pa, h) && self.outside(qa, h) {
            let pb = self.preh[h as usize];
            let at = b.blocks[pb as usize].start + b.blocks[pb as usize].len - 1;
            let lt = self.placed(b, pb, at, c, false);
            self.placed(
                b,
                pb,
                at,
                Inst { op: O_SELECT, ty: ty, aux: 0, a: lt, b: ast::pick(min, pa, qa), c: ast::pick(min, qa, pa) },
                false,
            )
        } else {
            let lt = self.before(b, k, i, c);
            let m = self.before(
                b,
                k,
                i,
                Inst { op: O_SELECT, ty: ty, aux: 0, a: lt, b: ast::pick(min, pa, qa), c: ast::pick(min, qa, pa) },
            );
            self.refold = true;
            m
        };
        b.insts[i as usize] = Inst { op: O_ICMP, ty: t.ty, aux: pc, a: x, b: m, c: VNONE };
        return true;
    }

    // Branch `i` of block `k` that leaves for block `x`, its other side block `s` (no other predecessor, no
    // effect but its branch), whose branch leaves for `x` with the same arguments or goes on: one branch
    // in `k` on both conditions (`c1 || c2` when both leave where they hold, `c1 && c2` when both stay
    // where they hold, the second comparison's opposite when they differ), `s` going on alone; the
    // second condition, a comparison of values from outside `s`, copied to `k`'s end. Two exits of a loop
    // (a `zip`'s two ends) become one test. Whether it did.
    pub(module) fn merge_exits(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
            return false;
        }
        let tb = b.edge_target(t.b);
        let tc = b.edge_target(t.c);
        if tb == tc {
            return false;
        }
        let cand0 = tc != k && b.edge_nargs(t.c) == 0 && self.pred_at[tc as usize + 1] - self.pred_at[tc as usize] == 1 && term(
            b,
            tc,
        ).op == O_BR;
        let cand1 = tb != k && b.edge_nargs(t.b) == 0 && self.pred_at[tb as usize + 1] - self.pred_at[tb as usize] == 1 && term(
            b,
            tb,
        ).op == O_BR;
        if likely(!cand0 && !cand1) {
            return false;
        }
        return self.merge_exits_slow(pk, b, k, i);
    }

    const fn merge_exits_outside(self: &Self, s: u32, v: Value) bool {
        return v != VNONE && if (v & VPARAM) != 0 {
            self.pblock[(v & ~VPARAM) as usize] != s
        } else {
            self.blk_of[(v & ~VFLAG) as usize] != s
        };
    }

    const fn merge_exits_ready(self: &Self, b: &Body, s: u32, v: Value) bool {
        return self.merge_exits_outside(s, v) || v != VNONE && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_ICONST;
    }

    const fn merge_exits_alu_ok(self: &Self, pk: &Package, b: &Body, s: u32, v: Value) bool {
        if !pk.ccmp || v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let di = b.insts[v as usize];
        let cheap = di.op == O_ADD || di.op == O_SUB || di.op == O_AND || di.op == O_OR || di.op == O_XOR || di.op == O_SHL || di.op == O_LSHR || di.op == O_ASHR;
        return cheap && is_int(di.ty) && di.ty != T_I128 && self.merge_exits_ready(b, s, di.a) && self.merge_exits_ready(
            b,
            s,
            di.b,
        );
    }

    fn merge_exits_leaf(self: &mut Self, b: &mut Body, s: u32, v: Value) Value {
        if self.merge_exits_outside(s, v) {
            return self.val(v);
        }
        let ci = b.insts[v as usize];
        return self.constant(b, ci.ty, ci.a as u64 | ci.b as u64 << 32);
    }

    @noinline
    fn merge_exits_slow(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if same_edge(b, t.b, t.c) || !zero_one(b, t.a, ZO_DEPTH) {
            return false;
        }
        for side in 0..2u32 {
            let (ex, stay) = if side == 0 {
                (t.b, t.c)
            } else {
                (t.c, t.b)
            };
            let s = b.edge_target(stay);
            let x = b.edge_target(ex);
            if s == k || s == x || b.edge_nargs(stay) != 0 || self.pred_at[s as usize + 1] - self.pred_at[s as usize] != 1 {
                continue;
            }
            let ts = term(b, s);
            if ts.op != O_BR || same_edge(b, ts.b, ts.c) || (ts.a & (VPARAM | VFLAG)) != 0 || ts.a == VNONE || !is_op(
                b,
                ts.a,
                O_ICMP,
            ) {
                continue;
            }
            let ex2_true = b.edge_target(ts.b) == x && self.args_alike(b, ts.b, ex);
            let ex2_false = b.edge_target(ts.c) == x && self.args_alike(b, ts.c, ex);
            if !ex2_true && !ex2_false {
                continue;
            }
            let sb = b.blocks[s as usize];
            let mut quiet = true;
            for j in sb.start..sb.start + sb.len - 1 {
                quiet = quiet && (droppable(b.insts[j as usize]) || self.repl[j as usize] != VNONE);
            }
            let c2 = b.insts[ts.a as usize];
            let a_ready = self.merge_exits_ready(b, s, c2.a);
            let b_ready = self.merge_exits_ready(b, s, c2.b);
            // Cloning a cheap ALU op (`sub`) across `k -> s` for `ccmp` is only profitable for warm
            // non-panic exits (preserving separate bounds checks for loop versioning) and when `k -> s`
            // is not an equality branch (which lets `s` fold `sub(a, b)` to 0 under `a == b`).
            let tx = term(b, x);
            let stay_eq = is_op(b, t.a, O_ICMP) && b.insts[t.a as usize].aux == ast::pick(side == 0, C_NE, C_EQ);
            let alu_allow = !stay_eq && (b.blocks[x as usize].flags & BLOCK_RARE) == 0 && tx.op != O_PANIC && tx.op != O_UNREACHABLE;
            if !quiet || !a_ready && !(alu_allow && self.merge_exits_alu_ok(pk, b, s, c2.a)) || !b_ready && !(alu_allow && self.merge_exits_alu_ok(
                pk,
                b,
                s,
                c2.b,
            )) || !a_ready && !b_ready {
                continue;
            }
            let va = if a_ready {
                self.merge_exits_leaf(b, s, c2.a)
            } else {
                let di = b.insts[c2.a as usize];
                let da = self.merge_exits_leaf(b, s, di.a);
                let db = self.merge_exits_leaf(b, s, di.b);
                self.placed(b, k, i, Inst { op: di.op, ty: di.ty, aux: di.aux, a: da, b: db, c: VNONE }, false)
            };
            let vb = if b_ready {
                self.merge_exits_leaf(b, s, c2.b)
            } else {
                let di = b.insts[c2.b as usize];
                let da = self.merge_exits_leaf(b, s, di.a);
                let db = self.merge_exits_leaf(b, s, di.b);
                self.placed(b, k, i, Inst { op: di.op, ty: di.ty, aux: di.aux, a: da, b: db, c: VNONE }, false)
            };
            // Where `k` leaves: on `c1` true (side 0) or false; `s` alike. The second condition in `k`'s sense,
            // of the values the walk gave its operands: `s` comes after `k`, and the copy, made at the end of
            // `k`, no visit reads (`placed`).
            let k_true = side == 0;
            let same = k_true == ex2_true;
            let c2k = self.placed(
                b,
                k,
                i,
                Inst {
                    op: O_ICMP,
                    ty: T_I8,
                    aux: if same {
                        c2.aux
                    } else {
                        opposite(c2.aux)
                    },
                    a: va,
                    b: vb,
                    c: VNONE,
                },
                false,
            );
            let both = self.placed(
                b,
                k,
                i,
                Inst { op: ast::pick(k_true, O_OR, O_AND), ty: T_I8, aux: 0, a: t.a, b: c2k, c: VNONE },
                false,
            );
            b.insts.index_mut(i as usize).a = both;
            let on = self.constant(b, T_I8, (!ex2_true) as u64);
            let ti = sb.start + sb.len - 1;
            b.insts.index_mut(ti as usize).a = on;
            self.set_jat(x, JOIN_BAD);
            return true;
        }
        return false;
    }

    const fn args_alike(self: &Self, b: &Body, e: u32, f: u32) bool {
        if b.edge_nargs(e) != b.edge_nargs(f) {
            return false;
        }
        for q in 0..b.edge_nargs(e) {
            if self.val(b.edge_arg(e, q)) != self.val(b.edge_arg(f, q)) {
                return false;
            }
        }
        return true;
    }

    pub(module) fn pow2_test(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        let neg = t.op == O_OR;
        for q in 0..2u32 {
            let (p, z) = if q == 0 {
                (t.a, t.b)
            } else {
                (t.b, t.a)
            };
            let x = zero_test(b, p, neg);
            let d = low_clear(b, pk.ptr_bytes, z, neg, x);
            if x != VNONE && d != VNONE && pk.cpu_of(b).popcnt && b.type_of(x) != T_I128 {
                let ty = b.type_of(x);
                let c = self.before(b, k, i, Inst { op: O_POPCNT, ty: ty, aux: 0, a: x, b: VNONE, c: VNONE });
                let one = self.constant(b, ty, 1);
                b.insts[i as usize] = Inst {
                    op: O_ICMP,
                    ty: t.ty,
                    aux: ast::pick(neg, C_NE, C_EQ),
                    a: c,
                    b: one,
                    c: VNONE,
                };
                return true;
            }
            if x != VNONE && d != VNONE {
                let ty = b.type_of(x);
                let xd = self.before(b, k, i, Inst { op: O_XOR, ty: ty, aux: 0, a: x, b: d, c: VNONE });
                b.insts[i as usize] = Inst {
                    op: O_ICMP,
                    ty: t.ty,
                    aux: ast::pick(neg, C_ULE, C_UGT),
                    a: xd,
                    b: d,
                    c: VNONE,
                };
                return true;
            }
        }
        return false;
    }

    pub(module) fn narrow_cmp(self: &mut Self, pk: &Package, b: &mut Body, i: u32) bool {
        let t = b.insts[i as usize];
        if (t.aux == C_EQ || t.aux == C_NE) && !is_vec(b.type_of(t.a)) && int_bits(b, t.b) == Some(0u64) && is_op(
            b,
            t.a,
            O_TRUNC,
        ) {
            let a = b.insts[t.a as usize].a;
            let at = b.type_of(a);
            if is_int(at) && at != T_PTR && at != T_I128 && (~zero_bits(b, a, pk.ptr_bytes, ZB_DEPTH) & width_mask(
                at,
                pk.ptr_bytes,
            ) & ~width_mask(b.type_of(t.a), pk.ptr_bytes)) == 0 {
                let z = self.constant(b, at, 0);
                b.insts[i as usize] = Inst { op: O_ICMP, ty: t.ty, aux: t.aux, a: a, b: z, c: VNONE };
                return true;
            }
        }
        let (ea, eb) = (extension(b, t.a), extension(b, t.b));
        let e = ast::pick(ea.op != O_ICONST, ea, eb);
        if e.op == O_ICONST || is_vec(b.type_of(t.a)) {
            return false;
        }
        let nt = b.type_of(e.a);
        let sg = e.op == O_SEXT;
        let eq = t.aux == C_EQ || t.aux == C_NE;
        let ok = eq || sg == (t.aux == C_SLT || t.aux == C_SLE || t.aux == C_SGT || t.aux == C_SGE);
        if !ok || !is_int(nt) || nt == T_I128 {
            return false;
        }
        if ea.op == e.op && eb.op == e.op && b.type_of(eb.a) == nt {
            b.insts[i as usize] = Inst { op: O_ICMP, ty: t.ty, aux: t.aux, a: ea.a, b: eb.a, c: VNONE };
            return true;
        }
        let kv = int_bits(b, ast::pick(ea.op != O_ICONST, t.b, t.a));
        if kv.is_none() {
            return false;
        }
        let wt = b.type_of(t.a);
        let wb = type_bits(wt, pk.ptr_bytes);
        let nb = type_bits(nt, pk.ptr_bytes);
        let c = kv.unwrap() & width_mask(wt, pk.ptr_bytes);
        let low = c & width_mask(nt, pk.ptr_bytes);
        let fits = if sg {
            let top = (low >> (nb - 1) as u64 & 1) != 0;
            let ext = if top {
                low | width_mask(wt, pk.ptr_bytes) & ~width_mask(nt, pk.ptr_bytes)
            } else {
                low
            };
            ext == c
        } else {
            low == c
        };
        if !fits || nb >= wb {
            return false;
        }
        let n = self.constant(b, nt, low);
        b.insts[i as usize] = if ea.op != O_ICONST {
            Inst { op: O_ICMP, ty: t.ty, aux: t.aux, a: ea.a, b: n, c: VNONE }
        } else {
            Inst { op: O_ICMP, ty: t.ty, aux: t.aux, a: n, b: eb.a, c: VNONE }
        };
        return true;
    }

    pub(module) fn narrow_const(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if !is_int(t.ty) || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
            return false;
        }
        let w = b.insts[t.a as usize];
        let shl = w.op == O_SHL && int_bits(b, w.b).is_some() && int_bits(b, w.b).unwrap() < type_bits(
            t.ty,
            pk.ptr_bytes,
        ) as u64;
        if (w.op < O_ADD || w.op > O_XOR || w.op >= O_SDIV && w.op <= O_UREM) && !shl || !is_int(w.ty) || w.ty == T_I128 {
            return false;
        }
        let (e, c) = if int_bits(b, w.b).is_some() {
            (w.a, int_bits(b, w.b))
        } else {
            (w.b, int_bits(b, w.a))
        };
        if c.is_none() || (e & (VPARAM | VFLAG)) != 0 || e == VNONE {
            return false;
        }
        let x = b.insts[e as usize];
        let xt = if x.op == O_ZEXT || x.op == O_SEXT {
            b.type_of(x.a)
        } else {
            T_NONE
        };
        if !is_int(xt) || type_bits(xt, pk.ptr_bytes) > type_bits(t.ty, pk.ptr_bytes) {
            return false;
        }
        let v = if xt == t.ty {
            x.a
        } else {
            self.before(b, k, i, Inst { op: x.op, ty: t.ty, aux: 0, a: x.a, b: VNONE, c: VNONE })
        };
        let kv = self.constant(b, t.ty, c.unwrap() & width_mask(t.ty, pk.ptr_bytes));
        let sub_first = w.op == O_SUB && int_bits(b, w.b).is_none();
        b.insts[i as usize] = if sub_first {
            Inst { op: w.op, ty: t.ty, aux: 0, a: kv, b: v, c: VNONE }
        } else {
            Inst { op: w.op, ty: t.ty, aux: 0, a: v, b: kv, c: VNONE }
        };
        let r = simplify(pk, b, i);
        if r != VNONE {
            self.repl[i as usize] = r;
        }
        return true;
    }

    pub(module) fn narrow_count(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if !is_int(t.ty) || t.ty == T_I128 || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
            return false;
        }
        let mut x = b.insts[t.a as usize];
        let wide = type_bits(t.ty, pk.ptr_bytes);
        let mut aux = t.aux;
        if t.op == O_CTZ && x.op == O_OR {
            aux = 0;
            let (e, c) = if int_bits(b, x.b).is_some() {
                (x.a, int_bits(b, x.b))
            } else {
                (x.b, int_bits(b, x.a))
            };
            if c.is_none() || (e & (VPARAM | VFLAG)) != 0 || e == VNONE || b.insts[e as usize].op != O_ZEXT {
                return false;
            }
            let nt = b.type_of(b.insts[e as usize].a);
            if c.unwrap() != 1u64 << type_bits(nt, pk.ptr_bytes) as u64 {
                return false;
            }
            x = b.insts[e as usize];
        } else if x.op != O_ZEXT || t.op == O_CTZ && (t.aux & CNT_NONZERO) == 0 {
            return false;
        }
        let nt = b.type_of(x.a);
        let narrow = type_bits(nt, pk.ptr_bytes);
        if !is_int(nt) || narrow < 8 || narrow >= wide || nt == T_I128 {
            return false;
        }
        if t.op == O_POPCNT {
            self.readers(b);
            if t.a as usize < self.icount.len() && self.icount[t.a as usize] > 1 {
                return false;
            }
        }
        let n = self.before(b, k, i, Inst { op: t.op, ty: nt, aux: aux, a: x.a, b: VNONE, c: VNONE });
        let z = self.before(b, k, i, Inst { op: O_ZEXT, ty: t.ty, aux: 0, a: n, b: VNONE, c: VNONE });
        if t.op != O_CLZ {
            self.repl[i as usize] = z;
            return true;
        }
        let d = self.constant(b, t.ty, wide - narrow);
        self.repl[i as usize] = self.before(b, k, i, Inst { op: O_ADD, ty: t.ty, aux: 0, a: z, b: d, c: VNONE });
        return true;
    }

    pub(module) fn srem_cmp(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if t.aux != C_EQ && t.aux != C_NE || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
            return false;
        }
        let c = int_bits(b, t.b);
        let r = b.insts[t.a as usize];
        let ty = r.ty;
        if c.is_none() || r.op != O_SUB || !is_int(ty) || ty == T_I128 || (r.b & (VPARAM | VFLAG)) != 0 || r.b == VNONE {
            return false;
        }
        let n = r.a;
        let w = type_bits(ty, pk.ptr_bytes) as u64;
        let wm = width_mask(ty, pk.ptr_bytes);
        let low = b.insts[r.b as usize];
        if low.op != O_AND || (low.a & (VPARAM | VFLAG)) != 0 || low.a == VNONE {
            return false;
        }
        let m = int_bits(b, low.b);
        if m.is_none() {
            return false;
        }
        let p = 0u64.wrapping_sub(m.unwrap()) & wm;
        let up = b.insts[low.a as usize];
        if p < 2 || (p & p - 1) != 0 || up.op != O_ADD || up.a != n || (up.b & (VPARAM | VFLAG)) != 0 || up.b == VNONE {
            return false;
        }
        let s = p.trailing_zeros() as u64;
        let bias = b.insts[up.b as usize];
        if bias.op != O_LSHR {
            return false;
        }
        let sgn_ok = if s == 1 {
            bias.a == n
        } else {
            (bias.a & (VPARAM | VFLAG)) == 0 && bias.a != VNONE && b.insts[bias.a as usize].op == O_ASHR && b.insts[bias.a as usize].a == n && int_bits(
                b,
                b.insts[bias.a as usize].b,
            ) == Some(s - 1)
        };
        if int_bits(b, bias.b) != Some(w - s) || !sgn_ok {
            return false;
        }
        let cv = c.unwrap() & wm;
        let sign = 1u64 << w - 1;
        let mask = p - 1;
        let neg = (cv & sign) != 0;
        let mag = if neg {
            0u64.wrapping_sub(cv) & wm
        } else {
            cv
        };
        if mag >= p {
            b.insts[i as usize] = iconst(t.ty, (t.aux == C_NE) as u64);
            return true;
        }
        let (mv, want) = if cv == 0 {
            (mask, 0u64)
        } else if neg {
            (sign | mask, sign | cv & mask)
        } else {
            (sign | mask, cv)
        };
        let mk = self.constant(b, ty, mv);
        let a = self.before(b, k, i, Inst { op: O_AND, ty: ty, aux: 0, a: n, b: mk, c: VNONE });
        let wv = self.constant(b, ty, want);
        b.insts[i as usize] = Inst { op: O_ICMP, ty: t.ty, aux: t.aux, a: a, b: wv, c: VNONE };
        return true;
    }

    pub(module) fn masked_eq_cmp(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if t.aux != C_EQ && t.aux != C_NE || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE || (t.b & (VPARAM | VFLAG)) != 0 || t.b == VNONE {
            return false;
        }
        if t.a as usize >= self.blk_of.len() || t.b as usize >= self.blk_of.len() || self.blk_of[t.a as usize] != k || self.blk_of[t.b as usize] != k {
            return false;
        }
        let la = b.insts[t.a as usize];
        let lb = b.insts[t.b as usize];
        if la.op != O_AND || lb.op != O_AND || !is_int(la.ty) || la.ty == T_I128 || la.ty != lb.ty {
            return false;
        }
        let ma = int_bits(b, la.b);
        let mb = int_bits(b, lb.b);
        if ma.is_none() || ma != mb {
            return false;
        }
        let m = ma.unwrap() & width_mask(la.ty, pk.ptr_bytes);
        if m == 0 {
            return false;
        }
        let xv = self.before(b, k, i, Inst { op: O_XOR, ty: la.ty, aux: 0, a: la.a, b: lb.a, c: VNONE });
        let av = self.before(b, k, i, Inst { op: O_AND, ty: la.ty, aux: 0, a: xv, b: la.b, c: VNONE });
        let z = self.constant(b, la.ty, 0);
        b.insts[i as usize] = Inst { op: O_ICMP, ty: t.ty, aux: t.aux, a: av, b: z, c: VNONE };
        return true;
    }

    pub(module) fn byte_perm(self: &mut Self, pk: &Package, b: &mut Body, i: u32) bool {
        let t = b.insts[i as usize];
        let n = type_bytes(t.ty, pk.ptr_bytes);
        if t.op != O_OR || !is_int(t.ty) || n != 2 && n != 4 && n != 8 || !byte_part(b, self.val(t.a)) || !byte_part(
            b,
            self.val(t.b),
        ) {
            return false;
        }
        let mut src = VNONE;
        let mut budget: u32 = 16 * n;
        let mut by = [NOBYTE; 8];
        if !self.bytes_of(b, n, i, &mut src, &mut by, &mut budget) {
            return false;
        }
        let mut same = true;
        let mut mirror = pk.bswap;
        for j in 0..n {
            same = same && by[j as usize] == j as u8;
            mirror = mirror && by[j as usize] == (n - 1 - j) as u8;
        }
        if same {
            self.repl[i as usize] = src;
            return true;
        }
        if !mirror {
            return false;
        }
        b.insts[i as usize] = Inst { op: O_BSWAP, ty: t.ty, aux: 0, a: src, b: VNONE, c: VNONE };
        return true;
    }

    fn bytes_of(self: &Self, b: &Body, n: u32, v0: Value, src: &mut Value, by: &mut [u8; 8], budget: &mut u32) bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        let v = self.val(v0);
        if let Some(c) = int_bits(b, v) {
            if c == 0 {
                for j in 0..8 {
                    by[j] = NOBYTE;
                }
                return true;
            }
        }
        if (v & (VPARAM | VFLAG)) == 0 && v != VNONE {
            let x = b.insts[v as usize];
            let bin = x.op == O_OR || x.op == O_SHL || x.op == O_LSHR || x.op == O_AND;
            let s = if bin {
                int_bits(b, x.b)
            } else {
                Option::<u64>::None
            };
            if x.op == O_OR {
                let mut r = [NOBYTE; 8];
                if !self.bytes_of(b, n, x.a, src, by, budget) || !self.bytes_of(b, n, x.b, src, &mut r, budget) {
                    return false;
                }
                for j in 0..n as usize {
                    if by[j] != NOBYTE && r[j] != NOBYTE {
                        return false;
                    }
                    if by[j] == NOBYTE {
                        by[j] = r[j];
                    }
                }
                return true;
            }
            if (x.op == O_SHL || x.op == O_LSHR) && s.is_some() && s.unwrap() % 8 == 0 && s.unwrap() < 8 * n as u64 {
                let mut r = [NOBYTE; 8];
                if !self.bytes_of(b, n, x.a, src, &mut r, budget) {
                    return false;
                }
                let d = (s.unwrap() / 8) as usize;
                for j in 0..n as usize {
                    by[j] = if x.op == O_SHL {
                        if j >= d {
                            r[j - d]
                        } else {
                            NOBYTE
                        }
                    } else if j + d < n as usize {
                        r[j + d]
                    } else {
                        NOBYTE
                    };
                }
                return true;
            }
            if x.op == O_AND {
                let (m, o) = if s.is_some() {
                    (s, x.a)
                } else {
                    (int_bits(b, x.a), x.b)
                };
                if m.is_some() && whole_bytes(m.unwrap(), n) {
                    if !self.bytes_of(b, n, o, src, by, budget) {
                        return false;
                    }
                    for j in 0..n as usize {
                        if (m.unwrap() >> (8 * j) as u64 & 0xFF) == 0 {
                            by[j] = NOBYTE;
                        }
                    }
                    return true;
                }
            }
        }
        if *src == VNONE {
            *src = v;
        } else if *src != v {
            return false;
        }
        for j in 0..n as usize {
            by[j] = j as u8;
        }
        return true;
    }
}

@always_inline
pub(module) const fn same(t: Inst, u: Inst) bool {
    return t.op == u.op && t.ty == u.ty && t.aux == u.aux && t.a == u.a && t.b == u.b && t.c == u.c;
}

@always_inline
pub(module) const fn bloom_bit(v: u32) u64 {
    return 1u64 << ((v ^ v >> 6 ^ v >> 12) & 63) as u64;
}

pub(module) const fn clamp_i64(v: i128, lo: i64, hi: i64) i64 {
    if v < lo {
        return lo;
    }
    return ast::pick(v > hi, hi, v as i64);
}

pub(module) const fn signed_bound(b: &Body, f: u32, w: u32) i128 {
    if f >= SB_MIN_P {
        let tmax64 = (mask_of(w) >> 1) as i64;
        let tmin64 = -tmax64 - 1;
        let d = (f & 3) as i64 + 1;
        if f >= SB_MAX_M {
            return tmax64 as i128 - d;
        }
        return tmin64 as i128 + d;
    }
    return sign_extend(int_bits(b, f >> 2).unwrap(), w) as i128 + (f & 3) - 1;
}

pub(module) const fn extreme_arms(b: &Body, s: Value, max: bool) (Value, Value) {
    if (s & (VPARAM | VFLAG)) != 0 || s == VNONE || !is_op(b, s, O_SELECT) || is_vec(b.insts[s as usize].ty) {
        return (VNONE, VNONE);
    }
    let t = b.insts[s as usize];
    let (x, y, neg) = Opt::as_slt(b, t.a);
    let small_first = t.b == x && t.c == y && !neg || t.b == y && t.c == x && neg;
    let large_first = t.b == y && t.c == x && !neg || t.b == x && t.c == y && neg;
    return if x != VNONE && ast::pick(max, large_first, small_first) {
        (x, y)
    } else {
        (VNONE, VNONE)
    };
}

pub(module) const fn step_of(b: &Body, a: Value, p: Value) i64 {
    if a == VNONE || (a & (VPARAM | VFLAG)) != 0 || is_vec(b.insts[a as usize].ty) || b.insts[a as usize].ty == T_I128 {
        return 0;
    }
    let t = b.insts[a as usize];
    let is_add = t.op == O_ADD || t.op == O_ADDO;
    let is_sub = t.op == O_SUB || t.op == O_SUBO;
    if !is_add && !is_sub {
        return 0;
    }
    let kv = if t.a == p {
        t.b
    } else if is_add && t.b == p {
        t.a
    } else {
        return 0;
    };
    let k = int_bits(b, kv);
    if k.is_none() {
        return 0;
    }
    let s = sign_extend(k.unwrap(), type_bits(t.ty, 8));
    if s > 1i64 << 32 || s < -(1i64 << 32) {
        return 0;
    }
    return ast::pick(is_add, s, -s);
}

pub(module) const fn minus_one(b: &Body, a: Value, p: Value) bool {
    if a == VNONE || (a & (VPARAM | VFLAG)) != 0 || b.insts[a as usize].a != p || is_vec(b.insts[a as usize].ty) || b.insts[a as usize].ty == T_I128 {
        return false;
    }
    let t = b.insts[a as usize];
    let k = int_bits(b, t.b);
    let m = mask_of(type_bits(t.ty, 8));
    return k.is_some() && ((t.op == O_SUB || t.op == O_SUBO) && (k.unwrap() & m) == 1 || (t.op == O_ADD || t.op == O_ADDO) && (k.unwrap() & m) == m);
}

pub(module) const fn low_bits_only(b: &Body, v: Value, ptr: u32, k: u64, depth: u32) bool {
    if k >= 64 {
        return true;
    }
    if v == VNONE {
        return false;
    }
    if let Some(c) = int_bits(b, v) {
        return c >> k == 0;
    }
    if (v & (VPARAM | VFLAG)) != 0 {
        let ty = b.type_of(v);
        return is_int(ty) && ty != T_I128 && !is_vec(ty) && type_bits(ty, ptr) as u64 <= k;
    }
    let u = b.insts[v as usize];
    if !is_int(u.ty) || u.ty == T_I128 || is_vec(u.ty) {
        return false;
    }
    let wb = type_bits(u.ty, ptr) as u64;
    if wb <= k {
        return true;
    }
    if u.op == O_ZEXT {
        let st = b.type_of(u.a);
        return is_int(st) && st != T_I128 && type_bits(st, ptr) as u64 <= k;
    }
    if u.op == O_AND {
        if let Some(m) = int_bits(b, u.b) {
            if m >> k == 0 {
                return true;
            }
        }
        if let Some(m) = int_bits(b, u.a) {
            if m >> k == 0 {
                return true;
            }
        }
        return depth > 0 && (low_bits_only(b, u.a, ptr, k, depth - 1) || low_bits_only(b, u.b, ptr, k, depth - 1));
    }
    if u.op == O_LSHR {
        if let Some(sh) = int_bits(b, u.b) {
            return sh < wb && wb - sh <= k;
        }
        return false;
    }
    if depth == 0 {
        return false;
    }
    if u.op == O_OR || u.op == O_XOR {
        return low_bits_only(b, u.a, ptr, k, depth - 1) && low_bits_only(b, u.b, ptr, k, depth - 1);
    }
    if u.op == O_SHL {
        if let Some(sh) = int_bits(b, u.b) {
            return sh < k && low_bits_only(b, u.a, ptr, k - sh, depth - 1);
        }
    }
    return false;
}

pub(module) const fn high_bits_only(b: &Body, v: Value, k: u64, depth: u32) bool {
    if k == 0 {
        return true;
    }
    if v == VNONE {
        return false;
    }
    if k >= 64 {
        return int_bits(b, v) == Some(0u64);
    }
    let mask = (1u64 << k) - 1;
    if let Some(c) = int_bits(b, v) {
        return (c & mask) == 0;
    }
    if (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let u = b.insts[v as usize];
    if !is_int(u.ty) || u.ty == T_I128 || is_vec(u.ty) {
        return false;
    }
    if u.op == O_SHL {
        if let Some(sh) = int_bits(b, u.b) {
            return sh >= k;
        }
        return false;
    }
    if u.op == O_AND {
        if let Some(m) = int_bits(b, u.b) {
            if (m & mask) == 0 {
                return true;
            }
        }
        if let Some(m) = int_bits(b, u.a) {
            if (m & mask) == 0 {
                return true;
            }
        }
        return depth > 0 && (high_bits_only(b, u.a, k, depth - 1) || high_bits_only(b, u.b, k, depth - 1));
    }
    if depth > 0 && (u.op == O_OR || u.op == O_XOR) {
        return high_bits_only(b, u.a, k, depth - 1) && high_bits_only(b, u.b, k, depth - 1);
    }
    return false;
}

@always_inline
pub(module) const fn value_hash(b: &Body, t: Inst) u64 {
    if t.op == O_PTRADD {
        return hash(Inst { op: t.op, ty: t.ty, aux: t.aux & PTR_SCALE, a: t.a, b: t.b, c: t.c });
    }
    if t.op == O_ADD || t.op == O_SUB || t.op == O_MUL || t.op == O_SHL || t.op == O_NEG || t.op == O_SDIV || t.op == O_UDIV {
        return hash(Inst { op: t.op, ty: t.ty, aux: 0, a: t.a, b: t.b, c: t.c });
    }
    if unlikely(t.op == O_VOP || t.op == O_WCONST) {
        return value_hash_wide(b, t);
    }
    return hash(t);
}

@noinline
const fn value_hash_wide(b: &Body, t: Inst) u64 {
    if t.op == O_VOP {
        let mut h = mix(O_VOP as u64 | t.ty as u64 << 8 | t.aux as u64 << 16, t.b);
        for q in 0..t.b {
            h = mix(h, b.pool[(t.a + q) as usize]);
        }
        return h;
    }
    let mut h = mix(O_WCONST as u64 | t.ty as u64 << 8, t.b);
    for q in 0..t.b {
        h = mix(h, b.words[(t.a + q) as usize]);
    }
    return h;
}

pub(module) const fn flag_of(b: &Body, t: Inst) (Value, bool, bool) {
    let none = (VNONE, false, false);
    if t.op != O_ICMP || t.aux < C_SLT || t.aux > C_UGE {
        return none;
    }
    if t.aux < C_ULT {
        return signed_flag_of(b, t);
    }
    for side in 0..2 {
        let (s, x, code) = if side == 0 {
            (t.a, t.b, t.aux)
        } else {
            (t.b, t.a, mirror(t.aux))
        };
        if (code == C_ULT || code == C_UGE) && is_op(b, s, O_ADD) {
            let a = b.insts[s as usize];
            if is_int(a.ty) && a.ty != T_PTR && a.ty != T_I128 && (a.a == x || a.b == x) {
                return (s, false, code == C_UGE);
            }
        }
    }
    return none;
}

const BORROW_REACH: u32 = 4;

pub(module) const fn borrow_of(b: &Body, start: u32, i: u32) (Value, bool) {
    let t = b.insts[i as usize];
    let (x, y, negated) = if t.aux == C_ULT {
        (t.a, t.b, false)
    } else if t.aux == C_UGT {
        (t.b, t.a, false)
    } else if t.aux == C_UGE {
        (t.a, t.b, true)
    } else if t.aux == C_ULE {
        (t.b, t.a, true)
    } else {
        return (VNONE, false);
    };
    let mut j = i;
    while j > start && j + BORROW_REACH > i {
        j -= 1;
        let d = b.insts[j as usize];
        if d.op == O_SUB && d.a == x && d.b == y && is_int(d.ty) && d.ty != T_PTR && d.ty != T_I128 {
            return (j, negated);
        }
    }
    return (VNONE, false);
}

const fn signed_flag_of(b: &Body, t: Inst) (Value, bool, bool) {
    let none = (VNONE, false, false);
    let (m, code) = if int_bits(b, t.b) == Some(0u64) {
        (t.a, t.aux)
    } else if int_bits(b, t.a) == Some(0u64) {
        (t.b, mirror(t.aux))
    } else {
        return none;
    };
    if code != C_SLT && code != C_SGE || !is_op(b, m, O_AND) {
        return none;
    }
    let mi = b.insts[m as usize];
    if !is_int(mi.ty) || mi.ty == T_PTR || mi.ty == T_I128 || !is_op(b, mi.a, O_XOR) || !is_op(b, mi.b, O_XOR) {
        return none;
    }
    let p = b.insts[mi.a as usize];
    let q = b.insts[mi.b as usize];
    for e in 0..4 {
        let (c, po) = if e < 2 {
            (p.a, p.b)
        } else {
            (p.b, p.a)
        };
        let (qc, qo) = if e % 2 == 0 {
            (q.a, q.b)
        } else {
            (q.b, q.a)
        };
        if c != qc {
            continue;
        }
        let mut s = VNONE;
        if is_op(b, c, O_ADD) && (b.insts[c as usize].a == po && b.insts[c as usize].b == qo || b.insts[c as usize].a == qo && b.insts[c as usize].b == po) {
            s = c;
        } else if is_op(b, po, O_SUB) && b.insts[po as usize].a == c && b.insts[po as usize].b == qo {
            s = po;
        } else if is_op(b, qo, O_SUB) && b.insts[qo as usize].a == c && b.insts[qo as usize].b == po {
            s = qo;
        }
        if s != VNONE && b.insts[s as usize].ty == mi.ty {
            return (s, true, code == C_SGE);
        }
    }
    return none;
}

const BIT_DEPTH: u32 = 12;

fn bit_sources(b: &Body, v: Value, bits: u32, depth: u32, src: &mut [u8; 64]) Value {
    let t = if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        Inst { op: O_ICONST, ty: T_NONE, aux: 0, a: VNONE, b: VNONE, c: VNONE }
    } else {
        b.insts[v as usize]
    };
    let c = if t.op == O_AND || t.op == O_SHL || t.op == O_LSHR {
        int_bits(b, t.b)
    } else {
        Option::<u64>::None
    };
    let moves = t.op == O_OR || t.op == O_BSWAP || c.is_some() && (t.op == O_AND || c.unwrap() < bits as u64);
    if depth == 0 || !moves || b.type_of(v) != b.type_of(t.a) {
        for j in 0..bits {
            src[j as usize] = j as u8;
        }
        return v;
    }
    let mut x = [0xFFu8; 64];
    let base = bit_sources(b, t.a, bits, depth - 1, &mut x);
    if base == VNONE {
        return VNONE;
    }
    if t.op == O_OR {
        let mut y = [0xFFu8; 64];
        let other = bit_sources(b, t.b, bits, depth - 1, &mut y);
        if other != base {
            return VNONE;
        }
        for j in 0..bits as usize {
            if x[j] != 0xFF && y[j] != 0xFF {
                return VNONE;
            }
            src[j] = if x[j] != 0xFF {
                x[j]
            } else {
                y[j]
            };
        }
        return base;
    }
    for j in 0..bits {
        let s = if t.op == O_AND {
            if (c.unwrap() >> j as u64 & 1) != 0 {
                x[j as usize]
            } else {
                0xFF
            }
        } else if t.op == O_SHL {
            if j >= c.unwrap() as u32 {
                x[(j - c.unwrap() as u32) as usize]
            } else {
                0xFF
            }
        } else if t.op == O_LSHR {
            if j + c.unwrap() as u32 < bits {
                x[(j + c.unwrap() as u32) as usize]
            } else {
                0xFF
            }
        } else {
            x[((bits / 8 - 1 - j / 8) * 8 + j % 8) as usize]
        };
        src[j as usize] = s;
    }
    return base;
}

const fn moves_bits(b: &Body, v: Value) bool {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let op = b.insts[v as usize].op;
    return op == O_SHL || op == O_LSHR || op == O_AND || op == O_BSWAP;
}

pub(module) fn bit_reverse(pk: &Package, b: &mut Body, i: u32) bool {
    let t = b.insts[i as usize];
    if !is_int(t.ty) || t.ty == T_PTR || t.ty == T_I128 || !moves_bits(b, t.a) || !moves_bits(b, t.b) {
        return false;
    }
    let bits = type_bits(t.ty, pk.ptr_bytes);
    let mut src = [0xFFu8; 64];
    let x = bit_sources(b, i, bits, BIT_DEPTH, &mut src);
    if x == VNONE || x == i {
        return false;
    }
    for j in 0..bits {
        if src[j as usize] != (bits - 1 - j) as u8 {
            return false;
        }
    }
    b.insts[i as usize] = Inst { op: O_BITREV, ty: t.ty, aux: 0, a: x, b: VNONE, c: VNONE };
    return true;
}

pub(module) const fn as_plain(t: Inst) Inst {
    let op = if t.op == O_ADDO {
        O_ADD
    } else if t.op == O_SUBO {
        O_SUB
    } else if t.op == O_MULO {
        O_MUL
    } else {
        return t;
    };
    return Inst { op: op, ty: t.ty, aux: 0, a: t.a, b: t.b, c: VNONE };
}

pub(module) const fn same_value(b: &Body, t: Inst, u: Inst) bool {
    if t.op == O_PTRADD && u.op == O_PTRADD {
        return same(
            Inst { op: t.op, ty: t.ty, aux: t.aux & PTR_SCALE, a: t.a, b: t.b, c: t.c },
            Inst { op: u.op, ty: u.ty, aux: u.aux & PTR_SCALE, a: u.a, b: u.b, c: u.c },
        );
    }
    if t.op == u.op && (t.op == O_ADD || t.op == O_SUB || t.op == O_MUL || t.op == O_SHL || t.op == O_NEG || t.op == O_SDIV || t.op == O_UDIV) {
        return same(
            Inst { op: t.op, ty: t.ty, aux: 0, a: t.a, b: t.b, c: t.c },
            Inst { op: u.op, ty: u.ty, aux: 0, a: u.a, b: u.b, c: u.c },
        );
    }
    if t.op == O_VOP && u.op == O_VOP {
        let mut eq = t.ty == u.ty && t.aux == u.aux && t.b == u.b && t.c == u.c;
        for q in 0..ast::pick(eq, t.b, 0u32) {
            eq = eq && b.pool[(t.a + q) as usize] == b.pool[(u.a + q) as usize];
        }
        return eq;
    }
    if t.op != O_WCONST || u.op != O_WCONST {
        return same(t, u);
    }
    if t.ty != u.ty || t.b != u.b {
        return false;
    }
    for q in 0..t.b {
        if b.words[(t.a + q) as usize] != b.words[(u.a + q) as usize] {
            return false;
        }
    }
    return true;
}

pub(module) const fn eq_key(x: Value, y: Value) u64 {
    return if x < y {
        rel_key(x, y)
    } else {
        rel_key(y, x)
    };
}

pub(module) const fn rel_key(x: Value, y: Value) u64 {
    return y as u64 << 32 | x as u64;
}

pub(module) const SC_VALUE: u8 = 2;
const SC_NONE: u8 = 3;
pub(module) const SEL_CMP_DEPTH: u32 = 3;

pub(module) fn sel_cmp(b: &Body, t: Inst, ptr: u32, left: bool, depth: u32) (u8, Value) {
    let v = ast::pick(left, t.a, t.b);
    let ty = b.type_of(t.a);
    let k = int_bits(b, v);
    if k.is_some() {
        let o = if left {
            int_bits(b, t.b).unwrap()
        } else {
            int_bits(b, t.a).unwrap()
        };
        let r = if left {
            le::icmp(t.aux, ty, ptr, k.unwrap(), o)
        } else {
            le::icmp(t.aux, ty, ptr, o, k.unwrap())
        };
        return (r as u8, VNONE);
    }
    if depth == 0 || (v & (VPARAM | VFLAG)) != 0 {
        return (SC_NONE, VNONE);
    }
    let z = b.insts[v as usize];
    if z.op == O_ZEXT && (z.a & (VPARAM | VFLAG)) == 0 && b.insts[z.a as usize].op == O_ICMP {
        let o = if left {
            int_bits(b, t.b)
        } else {
            int_bits(b, t.a)
        };
        if o.is_none() {
            return (SC_NONE, VNONE);
        }
        let (x, y) = if left {
            (le::icmp(t.aux, ty, ptr, 1, o.unwrap()) as u8, le::icmp(t.aux, ty, ptr, 0, o.unwrap()) as u8)
        } else {
            (le::icmp(t.aux, ty, ptr, o.unwrap(), 1) as u8, le::icmp(t.aux, ty, ptr, o.unwrap(), 0) as u8)
        };
        if x == y {
            return (x, VNONE);
        }
        if x == 1 {
            return (SC_VALUE, z.a);
        }
        return (SC_NONE, VNONE);
    }
    if z.op != O_SELECT {
        return (SC_NONE, VNONE);
    }
    let sel = z;
    let mut tx = t;
    let mut ty2 = t;
    if left {
        tx.a = sel.b;
        ty2.a = sel.c;
    } else {
        tx.b = sel.b;
        ty2.b = sel.c;
    }
    let (x, _) = sel_cmp(b, tx, ptr, left, depth - 1);
    let (y, _) = sel_cmp(b, ty2, ptr, left, depth - 1);
    if x <= 1 && x == y {
        return (x, VNONE);
    }
    let c = sel.a;
    if x == 1 && y == 0 && (c & (VPARAM | VFLAG)) == 0 && b.insts[c as usize].op == O_ICMP {
        return (SC_VALUE, c);
    }
    return (SC_NONE, VNONE);
}

pub(module) const fn remap_e0(v: Value, e0: Block, ne_ps: u32, emap: &Vector<Value>) Value {
    if v == VNONE {
        return VNONE;
    }
    if (v & VPARAM) != 0 {
        let p = v & ~VPARAM;
        if p >= e0.param_start && p < e0.param_start + e0.param_len as u32 {
            return VPARAM | ne_ps + (p - e0.param_start);
        }
        return v;
    }
    if (v & VFLAG) == 0 && v >= e0.start && v < e0.start + e0.len - 1 {
        return emap[(v - e0.start) as usize];
    }
    return v;
}

const NOBYTE: u8 = 0xFF;

pub(module) const fn chain_val(lmap: &Vector<Value>, v: Value) Value {
    return if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && v as usize < lmap.len() && lmap[v as usize] != NONE {
        lmap[v as usize]
    } else {
        v
    };
}

pub(module) const fn check_shape<F: fn(Value) Value>(b: &Body, ptr: u32, code: u16, l: Value, r: Value, res: F) (
    Value,
    Value,
    u64
) {
    let none = (VNONE, VNONE, 0u64);
    let kl = int_bits(b, l);
    let kr = int_bits(b, r);
    if kl.is_some() != kr.is_some() {
        let (y, k, cd) = if kr.is_some() {
            (l, kr.unwrap(), code)
        } else {
            (r, kl.unwrap(), mirror(code))
        };
        if cd == C_ULE || cd == C_ULT && k != 0 || cd == C_EQ && k == 0 {
            return (y, VNONE, ast::pick(cd == C_ULT, k.wrapping_sub(1), k));
        }
        return none;
    }
    let (ix, n) = if code == C_UGE {
        (l, r)
    } else if code == C_ULE {
        (r, l)
    } else {
        return none;
    };
    if (ix & (VPARAM | VFLAG)) == 0 && ix != VNONE && b.insts[ix as usize].op == O_ADD {
        let a = b.insts[ix as usize];
        let kb = int_bits(b, res(a.b));
        if kb.is_some() && kb.unwrap() < COALESCE_OFFSET && kb.unwrap() <= width_mask(b.type_of(ix), ptr) >> 1 {
            return (n, res(a.a), kb.unwrap());
        }
    }
    return (n, ix, 0);
}

pub(module) const fn check_parts(b: &Body, t: Inst) (u32, bool, u16, Value, Value) {
    let none = (NONE, false, 0u16, VNONE, VNONE);
    if t.op != O_BR || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE || b.edge_target(t.b) == b.edge_target(t.c) {
        return none;
    }
    let mut f = NONE;
    let mut on_true = false;
    for side in 0..2u32 {
        let e = ast::pick(side == 0, t.b, t.c);
        let fb = b.blocks[b.edge_target(e) as usize];
        let fop = term(b, b.edge_target(e)).op;
        if b.edge_nargs(e) == 0 && fb.param_len == 0 && (fop == O_UNREACHABLE || fop == O_PANIC) {
            f = b.edge_target(e);
            on_true = side == 0;
        }
    }
    let c = b.insts[t.a as usize];
    if f == NONE || c.op != O_ICMP || !is_int(b.type_of(c.a)) || b.type_of(c.a) == T_I128 {
        return none;
    }
    return (f, on_true, ast::pick(on_true, c.aux, opposite(c.aux)), c.a, c.b);
}

const fn range_of(pk: &Package, b: &Body, t: Inst) (Value, u64, u64, bool) {
    if t.op != O_AND && t.op != O_OR || t.a == t.b {
        return (VNONE, 0, 0, false);
    }
    let neg = t.op == O_OR;
    let (x, sg, lo1, hi1) = bound_by(pk, b, t.a, neg);
    let (y, sg2, lo2, hi2) = bound_by(pk, b, t.b, neg);
    if x == VNONE || x != y || sg != sg2 {
        return (VNONE, 0, 0, false);
    }
    let ty = b.type_of(x);
    let w = type_bits(ty, pk.ptr_bytes);
    let bias = if sg {
        1u64 << (w - 1) as u64
    } else {
        0u64
    };
    let m = width_mask(ty, pk.ptr_bytes);
    let lo = (lo1 ^ bias).max(lo2 ^ bias) ^ bias;
    let hi = (hi1 ^ bias).min(hi2 ^ bias) ^ bias;
    return (x, lo, hi.wrapping_sub(lo) & m, (lo ^ bias) > (hi ^ bias));
}

const fn bound_by(pk: &Package, b: &Body, v: Value, neg: bool) (Value, bool, u64, u64) {
    let none = (VNONE, false, 0u64, 0u64);
    if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || b.insts[v as usize].op != O_ICMP {
        return none;
    }
    let c = b.insts[v as usize];
    let ty = b.type_of(c.a);
    if !is_int(ty) || ty == T_I128 {
        return none;
    }
    let (x, k, cond) = if int_bits(b, c.b).is_some() {
        (c.a, int_bits(b, c.b).unwrap(), c.aux)
    } else if int_bits(b, c.a).is_some() {
        (c.b, int_bits(b, c.a).unwrap(), mirror(c.aux))
    } else {
        return none;
    };
    if int_bits(b, x).is_some() {
        return none;
    }
    let cond2 = if neg {
        opposite(cond)
    } else {
        cond
    };
    let w = type_bits(ty, pk.ptr_bytes);
    let m = width_mask(ty, pk.ptr_bytes);
    let sg = cond2 == C_SLT || cond2 == C_SLE || cond2 == C_SGT || cond2 == C_SGE;
    let (min, max) = if sg {
        (1u64 << (w - 1) as u64, (1u64 << (w - 1) as u64) - 1)
    } else {
        (0u64, m)
    };
    let kc = k & m;
    return if (cond2 == C_ULT || cond2 == C_SLT) && kc != min {
        (x, sg, min, kc.wrapping_sub(1) & m)
    } else if cond2 == C_ULE || cond2 == C_SLE {
        (x, sg, min, kc)
    } else if (cond2 == C_UGT || cond2 == C_SGT) && kc != max {
        (x, sg, kc.wrapping_add(1) & m, max)
    } else if cond2 == C_UGE || cond2 == C_SGE {
        (x, sg, kc, max)
    } else {
        none
    };
}

const fn byte_part(b: &Body, v: Value) bool {
    if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
        return false;
    }
    let op = b.insts[v as usize].op;
    return op == O_OR || op == O_SHL || op == O_LSHR || op == O_AND;
}

const fn whole_bytes(m: u64, n: u32) bool {
    for j in 0..n {
        let x = m >> (8 * j) as u64 & 0xFF;
        if x != 0 && x != 0xFF {
            return false;
        }
    }
    return true;
}

pub(module) const fn other_edge(t: Inst, e: u32) u32 {
    return ast::pick(t.b == e, t.c, t.b);
}
