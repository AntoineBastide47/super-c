// LIR signed/unsigned range analysis, order facts, and dominance bound queries.
import lir::opt::core as *;
import lir::opt::dce_dedup as *;
import lir::opt::analysis as *;
import lir::opt::joins_order as *;
import lir::opt::simd_fold as *;
import lir::opt::combines as *;
import lir::opt::mem_hoist as *;
import lir::opt::simplify as *;
import lir::opt::pkg_fx as *;
import lir::ir as *;
import lir::ir as ir;
import ast::ast as ast;

// Scoped interior-window keys in `Opt.ub` (bits 57..61 are free in `ub_tags`).
const WIN_LIM_KEY: u64 = 1u64 << 57;
const WIN_GAP_KEY: u64 = 1u64 << 58;
const WIN2_LIM_KEY: u64 = 1u64 << 59;
const WIN2_GAP_KEY: u64 = 1u64 << 60;
const WIN_LB_KEY: u64 = 1u64 << 61;

extend Opt {
    @inline
    pub(module) const fn as_ult(b: &Body, c: Value) (Value, Value, bool) {
        if (c & (VPARAM | VFLAG)) != 0 {
            return (VNONE, VNONE, false);
        }
        let t = b.insts[c as usize];
        if t.op != O_ICMP || is_vec(t.ty) {
            return (VNONE, VNONE, false);
        }
        if t.aux == C_ULT {
            return (t.a, t.b, false);
        }
        if t.aux == C_UGE {
            return (t.a, t.b, true);
        }
        if t.aux == C_UGT {
            return (t.b, t.a, false);
        }
        if t.aux == C_ULE {
            return (t.b, t.a, true);
        }
        return (VNONE, VNONE, false);
    }

    @inline
    pub(module) const fn as_slt(b: &Body, c: Value) (Value, Value, bool) {
        if (c & (VPARAM | VFLAG)) != 0 || c == VNONE {
            return (VNONE, VNONE, false);
        }
        let t = b.insts[c as usize];
        if t.op != O_ICMP || is_vec(t.ty) || t.aux < C_SLT || t.aux > C_SGE {
            return (VNONE, VNONE, false);
        }
        return if t.aux == C_SLT {
            (t.a, t.b, false)
        } else if t.aux == C_SGE {
            (t.a, t.b, true)
        } else if t.aux == C_SGT {
            (t.b, t.a, false)
        } else {
            (t.b, t.a, true)
        };
    }

    pub(module) fn nonneg(self: &Self, pk: &Package, b: &Body, v: Value) bool {
        let ty = b.type_of(v);
        if !is_int(ty) || ty == T_I128 {
            return false;
        }
        let hi = self.ubound(pk, b, v, UB_DEPTH);
        return hi.is_some() && hi.unwrap() <= width_mask(ty, pk.ptr_bytes) >> 1;
    }

    fn seed_rel_pair(self: &mut Self, pk: &Package, b: &Body, v1: Value, v2: Value, sg: bool, op: u64) {
        if v1 == VNONE || v2 == VNONE || v1 == v2 {
            return;
        }
        if op == REL_EQ {
            self.enter(LOG_EQ, eq_key(v1, v2), 1);
            self.enter(LOG_SREL, rel_key(v1, v2), 0);
            self.enter(LOG_SREL, rel_key(v2, v1), 0);
            self.note_le(v1, v2);
            self.note_le(v2, v1);
        } else if op == REL_NE {
            self.enter(LOG_EQ, eq_key(v1, v2), 0);
            self.enter(LOG_UB, NE_KEY | v1 as u64, v2);
            self.enter(LOG_UB, NE_KEY | v2 as u64, v1);
        } else if op == REL_LT {
            self.enter(LOG_EQ, eq_key(v1, v2), 0);
            if sg {
                self.enter(LOG_SREL, rel_key(v1, v2), 1);
                self.note_signed_raw(pk, b, v1, false, SB_MAX_M);
                self.note_signed_raw(pk, b, v2, true, SB_MIN_P);
            }
            if !sg || self.nonneg(pk, b, v1) {
                if sg {
                    self.enter(LOG_UB, NN_KEY | v2 as u64, 1);
                }
                self.enter(LOG_REL, rel_key(v1, v2), 1);
                self.enter(LOG_UB, NZ_KEY | v2 as u64, 1);
                self.note_le(v1, v2);
            }
        } else if op == REL_LE {
            if sg {
                self.enter(LOG_SREL, rel_key(v2, v1), 0);
            }
            if !sg || self.nonneg(pk, b, v1) {
                if sg {
                    self.enter(LOG_UB, NN_KEY | v2 as u64, 1);
                }
                self.enter(LOG_REL, rel_key(v2, v1), 0);
                self.note_le(v1, v2);
            }
        }
    }

    pub(module) fn seed_field_load(
        self: &mut Self,
        pk: &Package,
        b: &Body,
        blk: u32,
        i: u32,
        pk_idx: u32,
        off: u32,
        mty: u8,
    ) Option<u64> {
        let mut pinned = Option::<u64>::None;
        if b.field_ranges.len() != 0 {
            for x in 0..b.field_ranges.len() / 3 {
                let head = b.field_ranges[3 * x];
                if (head >> 40) as u32 == pk_idx && (head >> 8 & 0xFFFFFFFF) as u32 == off && (head >> 1 & 0x7F) as u8 == mty {
                    if unlikely(i as usize >= self.entry_fload.len()) {
                        self.entry_fload.resize_default(b.insts.len());
                    }
                    if self.entry_fload[i as usize] == 0 {
                        self.entry_fload[i as usize] = 1;
                        self.efload_dirty.push(i);
                    }
                    let sg = (head & 1) != 0;
                    let lo = b.field_ranges[3 * x + 1];
                    let hi = b.field_ranges[3 * x + 2];
                    if mty == T_PTR {
                        if !sg && lo >= 1 {
                            self.enter(LOG_UB, NONNULL_KEY | i as u64, 1);
                            self.enter(LOG_UB, NZ_KEY | i as u64, 1);
                        }
                    } else {
                        if lo == hi {
                            pinned = Some(lo);
                        }
                        let nz = if sg {
                            lo as i64 >= 1 || hi as i64 <= -1
                        } else {
                            lo >= 1
                        };
                        if nz {
                            self.enter(LOG_UB, NZ_KEY | i as u64, 1);
                        }
                    }
                    break;
                }
            }
        }
        if self.frel_params == 0 || mty == T_PTR || pk_idx < 64 && (self.frel_params >> pk_idx as u64 & 1) == 0 {
            return pinned;
        }
        let e0 = b.blocks[0];
        let np = e0.param_len as u32;
        let fkey = pk_idx as u64 << 40 | off as u64 << 16 | mty as u64;
        let mut pushed_el = false;
        for x in 0..b.field_rels.len() / 2 {
            let w0 = b.field_rels[2 * x];
            let w1 = b.field_rels[2 * x + 1];
            if (w0 >> 9 & 0x7F) as u8 != mty {
                continue;
            }
            let f1 = (w0 & FREL_IS_FIELD) != 0;
            let f2 = (w1 & FREL_IS_FIELD) != 0;
            let k1 = (w0 >> FREL_K_SHIFT & FREL_K_MASK) as u32;
            let k2 = (w1 >> FREL_K_SHIFT & FREL_K_MASK) as u32;
            if !f1 && k1 == FREL_RET || !f2 && k2 == FREL_RET {
                continue;
            }
            let off1 = (w0 >> FREL_OFF_SHIFT & FREL_OFF_MASK) as u32;
            let off2 = (w1 >> FREL_OFF_SHIFT & FREL_OFF_MASK) as u32;
            let hit1 = f1 && k1 == pk_idx && off1 == off;
            let hit2 = f2 && k2 == pk_idx && off2 == off;
            if !hit1 && !hit2 {
                continue;
            }
            if !pushed_el {
                self.entry_loads.push(fkey);
                self.entry_loads.push(i);
                pushed_el = true;
            }
            let v1 = self.resolve_entry_rel_val(i, blk, e0.param_start, np, mty, hit1, f1, k1, off1);
            let v2 = self.resolve_entry_rel_val(i, blk, e0.param_start, np, mty, hit2, f2, k2, off2);
            if v1 != VNONE && v2 != VNONE {
                self.seed_rel_pair(pk, b, v1, v2, (w0 >> 8 & 1) != 0, w0 & 0xFF);
            }
        }
        return pinned;
    }

    const fn resolve_entry_rel_val(
        self: &Self,
        i: u32,
        blk: u32,
        param_start: u32,
        np: u32,
        mty: u8,
        hit: bool,
        is_f: bool,
        k: u32,
        off: u32,
    ) Value {
        if hit {
            return i;
        }
        if !is_f {
            return ast::pick(k < np, VPARAM | param_start + k, VNONE);
        }
        let want = k as u64 << 40 | off as u64 << 16 | mty as u64;
        for q in 0..self.entry_loads.len() / 2 {
            if self.entry_loads[2 * q] == want {
                let ev = self.entry_loads[2 * q + 1] as u32;
                let eb = self.blk_of[ev as usize];
                if eb == blk || self.dominates(eb, blk) {
                    return self.val(ev);
                }
            }
        }
        return VNONE;
    }

    pub(module) fn seed_call_ret_rel(self: &mut Self, pk: &Package, b: &Body, i: u32, u: Inst, rec: u64) {
        let is_field = rec >> 63 != 0;
        let arg_k = (rec >> 48 & 0x7FFF) as u32;
        if arg_k >= u.aux as u32 {
            return;
        }
        let arg = self.val(b.pool[(u.c + arg_k) as usize]);
        if arg == VNONE {
            return;
        }
        let other = if !is_field {
            arg
        } else {
            let off = (rec >> 24 & 0xFFFFFF) as u32;
            let mty = (rec >> 16 & 0xFF) as u8;
            let mut got = self.recall(arg, off, mty, self.tprior, 0);
            if got == VNONE {
                got = self.recall(arg, off, mty, KEPT_STATE, 0);
            }
            if got != VNONE {
                self.val(got)
            } else {
                VNONE
            }
        };
        if other == VNONE {
            return;
        }
        let ret_is_rhs = (rec >> 9 & 1) != 0;
        let sg = (rec >> 8 & 1) != 0;
        let op = rec & 0xFF;
        let (v1, v2) = if ret_is_rhs {
            (other, i)
        } else {
            (i, other)
        };
        self.seed_rel_pair(pk, b, v1, v2, sg, op);
    }

    pub(module) fn seed_entry_facts(self: &mut Self, pk: &Package, b: &Body) {
        if b.blocks.len() == 0 || b.rels.len() == 0 && b.ranges.len() == 0 {
            return;
        }
        let e0 = b.blocks[0];
        let np = e0.param_len as u32;
        for r in 0..b.ranges.len() / 3 {
            let head = b.ranges[3 * r];
            let k = head >> 1;
            if k == RET_RANGE_PARAM || k >= np as u64 {
                continue;
            }
            let sg = (head & 1) != 0;
            let lo = b.ranges[3 * r + 1];
            let hi = b.ranges[3 * r + 2];
            let nz = if sg {
                lo as i64 >= 1 || hi as i64 <= -1
            } else {
                lo >= 1
            };
            if nz {
                let v = VPARAM | e0.param_start + k as u32;
                self.enter(LOG_UB, NZ_KEY | v as u64, 1);
            }
        }
        for r in 0..b.rels.len() {
            let rec = b.rels[r];
            let k1 = (rec >> 36 & 0xFFFFFF) as u32;
            let k2 = (rec >> 12 & 0xFFFFFF) as u32;
            if k1 as u64 == REL_RET_PARAM || k2 as u64 == REL_RET_PARAM || k1 >= np || k2 >= np || k1 == k2 {
                continue;
            }
            let v1 = VPARAM | e0.param_start + k1;
            let v2 = VPARAM | e0.param_start + k2;
            self.seed_rel_pair(pk, b, v1, v2, (rec >> 8 & 1) != 0, rec & 0xFF);
        }
    }

    pub(module) fn cond_val(self: &Self, b: &Body, v: Value) Option<u64> {
        if v == VNONE {
            return None;
        }
        if let Some(x) = self.cond.get(&(v as u64)) {
            if *x == 0 {
                return Some(0u64);
            }
            if zero_one(b, v, ZO_DEPTH) {
                return Some(1u64);
            }
        }
        if (v & (VPARAM | VFLAG)) == 0 {
            let t = b.insts[v as usize];
            if t.op == O_XOR && t.ty == T_I8 && int_bits(b, t.b) == Some(1u64) && zero_one(b, t.a, ZO_DEPTH) {
                if let Some(x) = self.cond.get(&(t.a as u64)) {
                    return Some((*x == 0) as u64);
                }
            }
        }
        return None;
    }

    @noinline
    fn cond_parts_phi(self: &mut Self, pk: &Package, b: &Body, c: Value, holds: bool, depth: u32) bool {
        let pidx = (c & ~VPARAM) as usize;
        if pidx < self.pblock.len() {
            let pb = self.pblock[pidx];
            if pb != 0 && pb != NONE && pb as usize < b.blocks.len() && self.pred_at[pb as usize + 1] - self.pred_at[pb as usize] == 2 {
                let p0 = self.preds[self.pred_at[pb as usize] as usize];
                let p1 = self.preds[self.pred_at[pb as usize] as usize + 1];
                let dom = self.idom[pb as usize];
                let (pc, po) = if p0 == dom {
                    (p0, p1)
                } else if p1 == dom {
                    (p1, p0)
                } else {
                    (NONE, NONE)
                };
                if pc != NONE && !self.dominates(pb, po) {
                    let bt = term(b, pc);
                    if bt.op == O_BR && b.edge_target(bt.b) != b.edge_target(bt.c) && int_bits(b, bt.a).is_none() {
                        let (ec, other_taken) = if b.edge_target(bt.b) == pb {
                            (bt.b, 0u32)
                        } else if b.edge_target(bt.c) == pb {
                            (bt.c, 1u32)
                        } else {
                            (NONE, 0u32)
                        };
                        if ec != NONE {
                            let q = (c & ~VPARAM) - b.blocks[pb as usize].param_start;
                            if q < b.edge_nargs(ec) {
                                let ac = self.val(b.edge_arg(ec, q));
                                if let Some(kc) = int_bits(b, ac) {
                                    if holds && kc == 0 || !holds && kc != 0 {
                                        self.enter(LOG_COND, bt.a, other_taken);
                                        self.cond_parts(pk, b, bt.a, other_taken != 0, depth - 1);
                                        let ot = term(b, po);
                                        let mut eo = NONE;
                                        let nec = edge_count(ot);
                                        for ei in 0..nec {
                                            let ex = edge_of(b, ot, ei);
                                            if b.edge_target(ex) == pb {
                                                if eo != NONE {
                                                    eo = NONE;
                                                    break;
                                                }
                                                eo = ex;
                                            }
                                        }
                                        if eo != NONE && q < b.edge_nargs(eo) {
                                            let ao = self.val(b.edge_arg(eo, q));
                                            if ao != VNONE && int_bits(b, ao).is_none() {
                                                self.enter(LOG_COND, ao, holds as u32);
                                                self.cond_parts(pk, b, ao, holds, depth - 1);
                                            }
                                        }
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        return false;
    }

    pub(module) fn cond_parts(self: &mut Self, pk: &Package, b: &Body, c: Value, holds: bool, depth: u32) {
        if depth != 0 && c != VNONE {
            if (c & (VPARAM | VFLAG)) == 0 && b.insts[c as usize].ty == T_I8 {
                let t = b.insts[c as usize];
                if t.op == O_AND && holds || t.op == O_OR && !holds {
                    self.enter(LOG_COND, t.a, holds as u32);
                    self.enter(LOG_COND, t.b, holds as u32);
                    self.cond_parts(pk, b, t.a, holds, depth - 1);
                    self.cond_parts(pk, b, t.b, holds, depth - 1);
                    return;
                }
                if t.op == O_XOR && int_bits(b, t.b) == Some(1u64) && zero_one(b, t.a, ZO_DEPTH) {
                    self.enter(LOG_COND, t.a, (!holds) as u32);
                    self.cond_parts(pk, b, t.a, !holds, depth - 1);
                    return;
                }
            } else if unlikely((c & VPARAM) != 0 && (c & VFLAG) == 0 && b.type_of(c) == T_I8) {
                if self.cond_parts_phi(pk, b, c, holds, depth) {
                    return;
                }
            }
        }
        self.order_facts(pk, b, c, holds);
    }

    @noinline
    fn order_facts_ovf(self: &mut Self, pk: &Package, b: &Body, c: Value) {
        let d = c & ~VFLAG;
        if d as usize < b.insts.len() {
            let t = b.insts[d as usize];
            if !is_vec(t.ty) && t.ty != T_I128 && (t.a & VFLAG) == 0 && (t.b & VFLAG) == 0 {
                let signed = (t.aux & OV_SIGNED) != 0;
                let w = type_bits(t.ty, pk.ptr_bytes);
                if w >= 8 && w <= 64 {
                    let m = mask_of(w);
                    if t.op == O_SUBO && !signed {
                        if let Some(kb) = int_bits(b, t.b) {
                            let km = kb & m;
                            if int_bits(b, t.a).is_none() && self.lbound(pk, b, t.a, 0).unwrap_or(0) < km {
                                self.enter(LOG_UB, LB_KEY | t.a as u64, t.b << 1);
                            }
                            if km >= 1 {
                                let rk = km.min(0x7FFFFFFF) as u32;
                                let prev = if self.ub_has(ROOM_KEY) {
                                    switch self.ub.get(&(ROOM_KEY | d as u64)) {
                                        Some(p) => *p,
                                        None => 0u32,
                                    }
                                } else {
                                    0u32
                                };
                                if rk > prev {
                                    self.enter(LOG_UB, ROOM_KEY | d as u64, rk);
                                }
                            }
                        } else {
                            if int_bits(b, t.a).is_none() {
                                self.enter(LOG_REL, rel_key(t.a, t.b), 0);
                                self.note_le(t.b, t.a);
                            }
                        }
                    } else if t.op == O_ADDO && !signed {
                        if let Some(kb) = int_bits(b, t.b) {
                            let km = kb & m;
                            if self.lbound(pk, b, d, 0).unwrap_or(0) < km {
                                self.enter(LOG_UB, LB_KEY | d as u64, t.b << 1);
                            }
                            if km >= 1 && int_bits(b, t.a).is_none() {
                                let rk = km.min(0x7FFFFFFF) as u32;
                                let prev = if self.ub_has(ROOM_KEY) {
                                    switch self.ub.get(&(ROOM_KEY | t.a as u64)) {
                                        Some(p) => *p,
                                        None => 0u32,
                                    }
                                } else {
                                    0u32
                                };
                                if rk > prev {
                                    self.enter(LOG_UB, ROOM_KEY | t.a as u64, rk);
                                }
                            }
                        } else if let Some(ka) = int_bits(b, t.a) {
                            let km = ka & m;
                            if self.lbound(pk, b, d, 0).unwrap_or(0) < km {
                                self.enter(LOG_UB, LB_KEY | d as u64, t.a << 1);
                            }
                            if km >= 1 && int_bits(b, t.b).is_none() {
                                let rk = km.min(0x7FFFFFFF) as u32;
                                let prev = if self.ub_has(ROOM_KEY) {
                                    switch self.ub.get(&(ROOM_KEY | t.b as u64)) {
                                        Some(p) => *p,
                                        None => 0u32,
                                    }
                                } else {
                                    0u32
                                };
                                if rk > prev {
                                    self.enter(LOG_UB, ROOM_KEY | t.b as u64, rk);
                                }
                            }
                        }
                        if int_bits(b, t.a).is_none() {
                            self.note_le(t.a, d);
                        }
                        if int_bits(b, t.b).is_none() {
                            self.note_le(t.b, d);
                        }
                    } else if (t.op == O_SUBO || t.op == O_ADDO) && signed {
                        let kb = int_bits(b, t.b);
                        let ka = int_bits(b, t.a);
                        let kv = if kb.is_some() {
                            Some(sign_extend(kb.unwrap(), w))
                        } else if t.op == O_ADDO && ka.is_some() {
                            Some(sign_extend(ka.unwrap(), w))
                        } else {
                            Option::<i64>::None
                        };
                        if let Some(k) = kv {
                            let x = ast::pick(kb.is_some(), t.a, t.b);
                            if t.op == O_ADDO {
                                if k >= 1 && k <= 4 {
                                    let idx = (k - 1) as u32;
                                    self.note_signed_raw(pk, b, x, false, SB_MAX_M | idx);
                                    self.note_signed_raw(pk, b, d, true, SB_MIN_P | idx);
                                } else if k <= -1 && k >= -4 {
                                    let idx = (-k - 1) as u32;
                                    self.note_signed_raw(pk, b, x, true, SB_MIN_P | idx);
                                    self.note_signed_raw(pk, b, d, false, SB_MAX_M | idx);
                                }
                            } else if k >= 1 && k <= 4 {
                                let idx = (k - 1) as u32;
                                self.note_signed_raw(pk, b, t.a, true, SB_MIN_P | idx);
                                self.note_signed_raw(pk, b, d, false, SB_MAX_M | idx);
                            } else if k <= -1 && k >= -4 {
                                let idx = (-k - 1) as u32;
                                self.note_signed_raw(pk, b, t.a, false, SB_MAX_M | idx);
                                self.note_signed_raw(pk, b, d, true, SB_MIN_P | idx);
                            }
                        }
                    }
                }
            }
        }
    }

    @noinline
    fn order_facts_slt(self: &mut Self, pk: &Package, b: &Body, sx: Value, sy: Value, holds: bool, sneg: bool) bool {
        let slt = holds != sneg;
        self.enter(LOG_SREL, rel_key(sx, sy), slt as u32);
        if slt {
            self.enter(LOG_EQ, eq_key(sx, sy), 0);
        }
        let ax = extreme_arms(b, sx, slt);
        let ay = extreme_arms(b, sy, !slt);
        let vs: [Value; 6] = [sx, ax.0, ax.1, sy, ay.0, ay.1];
        for j in 0..6usize {
            let v = vs[j];
            if v != VNONE && j < 3 && int_bits(b, sy).is_some() {
                self.note_signed(pk, b, v, !slt, sy, ast::pick(slt, -1i32, 0i32));
            }
            if v != VNONE && j >= 3 && int_bits(b, sx).is_some() {
                self.note_signed(pk, b, v, slt, sx, ast::pick(slt, 1i32, 0i32));
            }
        }
        for j in 0..6usize {
            if vs[j] != VNONE {
                self.shv_le(pk, b, vs[j]);
            }
        }
        if int_bits(b, sx).is_none() && int_bits(b, sy).is_none() && type_bits(b.type_of(sx), pk.ptr_bytes) <= 64 {
            let (lo, hi) = ast::pick(slt, (sx, sy), (sy, sx));
            let d: i32 = ast::pick(slt, 1i32, 0i32);
            let fl = switch self.ub.get(&(SLO_KEY | lo as u64)) {
                Some(f) => *f,
                None => NONE,
            };
            let fh = switch self.ub.get(&(SHI_KEY | hi as u64)) {
                Some(f) => *f,
                None => NONE,
            };
            if fl != NONE && fl < SB_MIN_P {
                let (fc, fa) = (fl >> 2, (fl & 3) as i32 - 1);
                if fa + d <= 2 {
                    self.note_signed(pk, b, hi, true, fc, fa + d);
                }
            } else if fl != NONE && fl >= SB_MIN_P && fl < SB_MAX_M {
                let nd = (fl & 3) + d as u32;
                if nd <= 3 {
                    self.note_signed_raw(pk, b, hi, true, SB_MIN_P | nd);
                }
            } else if slt {
                self.note_signed_raw(pk, b, hi, true, SB_MIN_P);
            }
            if fh != NONE && fh < SB_MIN_P {
                let (fc, fa) = (fh >> 2, (fh & 3) as i32 - 1);
                if fa - d >= -1 {
                    self.note_signed(pk, b, lo, false, fc, fa - d);
                }
            } else if fh != NONE && fh >= SB_MAX_M {
                let nd = (fh & 3) + d as u32;
                if nd <= 3 {
                    self.note_signed_raw(pk, b, lo, false, SB_MAX_M | nd);
                }
            } else if slt {
                self.note_signed_raw(pk, b, lo, false, SB_MAX_M);
            }
        }
        return self.nonneg(pk, b, ast::pick(slt, sx, sy));
    }

    fn order_facts(self: &mut Self, pk: &Package, b: &Body, c: Value, holds: bool) {
        if (c & VFLAG) != 0 && !holds {
            self.order_facts_ovf(pk, b, c);
            return;
        }
        if (c & (VPARAM | VFLAG)) == 0 && b.insts[c as usize].op == O_ICMP && !is_vec(b.insts[c as usize].ty) {
            let t = b.insts[c as usize];
            if t.aux == C_EQ && holds || t.aux == C_NE && !holds {
                self.enter(LOG_EQ, eq_key(t.a, t.b), 1);
                if (t.a & VFLAG) == 0 && (t.b & VFLAG) == 0 && is_int(b.type_of(t.a)) {
                    self.enter(LOG_SREL, rel_key(t.a, t.b), 0);
                    self.enter(LOG_SREL, rel_key(t.b, t.a), 0);
                }
                if (t.a & VFLAG) == 0 && (t.b & VFLAG) == 0 && b.type_of(t.a) != T_I128 {
                    if int_bits(b, t.b).is_some() && int_bits(b, t.a).is_none() {
                        self.enter(LOG_UB, t.a, t.b << 1);
                        self.enter(LOG_UB, LB_KEY | t.a as u64, t.b << 1);
                        self.equal_const(pk, b, t.a, t.b);
                        if let Some(cval) = int_bits(b, t.b) {
                            if is_op(b, t.a, O_AND) {
                                let da = b.insts[t.a as usize];
                                if !is_vec(da.ty) && da.ty != T_I128 {
                                    if let Some(kc) = int_bits(b, da.b) {
                                        let kz = kc & ~cval & width_mask(da.ty, pk.ptr_bytes);
                                        if kz != 0 {
                                            self.note_kzero(da.a, kz);
                                        }
                                    }
                                }
                            }
                        }
                    } else if int_bits(b, t.a).is_none() {
                        self.note_le(t.a, t.b);
                        self.note_le(t.b, t.a);
                    }
                }
            }
            if t.aux == C_NE && holds || t.aux == C_EQ && !holds {
                self.enter(LOG_EQ, eq_key(t.a, t.b), 0);
                if (t.a & VFLAG) == 0 && (t.b & VFLAG) == 0 && is_int(b.type_of(t.a)) && b.type_of(t.a) != T_I128 && int_bits(
                    b,
                    t.a,
                ).is_none() {
                    if int_bits(b, t.b).is_some() {
                        self.not_bound(pk, b, t.a, int_bits(b, t.b).unwrap());
                    } else {
                        self.enter(LOG_UB, NE_KEY | t.a as u64, t.b);
                        self.enter(LOG_UB, NE_KEY | t.b as u64, t.a);
                        if self.known_le(t.a, t.b) {
                            self.enter(LOG_REL, rel_key(t.a, t.b), 1);
                        }
                        if self.known_le(t.b, t.a) {
                            self.enter(LOG_REL, rel_key(t.b, t.a), 1);
                        }
                        if let Some(r) = self.srel.get(&rel_key(t.b, t.a)) {
                            if *r == 0 {
                                self.enter(LOG_SREL, rel_key(t.a, t.b), 1);
                            }
                        }
                        if let Some(r) = self.srel.get(&rel_key(t.a, t.b)) {
                            if *r == 0 {
                                self.enter(LOG_SREL, rel_key(t.b, t.a), 1);
                            }
                        }
                    }
                }
            }
            if (t.aux == C_NE && holds || t.aux == C_EQ && !holds) && int_bits(b, t.b) == Some(0u64) && (t.a & VFLAG) == 0 {
                self.enter(LOG_UB, LB_KEY | t.a as u64, t.b << 1 | 1);
                let mut nz = t.a;
                for _ in 0..3 {
                    if is_op(b, nz, O_LSHR) && (b.insts[nz as usize].a & VFLAG) == 0 {
                        nz = b.insts[nz as usize].a;
                        self.enter(LOG_UB, LB_KEY | nz as u64, t.b << 1 | 1);
                    } else if is_op(b, nz, O_AND) {
                        let at = b.insts[nz as usize];
                        if (at.a & VFLAG) == 0 && int_bits(b, at.a).is_none() {
                            nz = at.a;
                            self.enter(LOG_UB, LB_KEY | nz as u64, t.b << 1 | 1);
                        } else if (at.b & VFLAG) == 0 && int_bits(b, at.b).is_none() {
                            nz = at.b;
                            self.enter(LOG_UB, LB_KEY | nz as u64, t.b << 1 | 1);
                        } else {
                            break;
                        }
                    } else {
                        break;
                    }
                }
            }
        }
        let (mut x, mut y, mut neg) = Opt::as_ult(b, c);
        if x == VNONE {
            let (sx, sy, sneg) = Opt::as_slt(b, c);
            if sx == VNONE || (sx & VFLAG) != 0 || (sy & VFLAG) != 0 || !self.order_facts_slt(
                pk,
                b,
                sx,
                sy,
                holds,
                sneg,
            ) {
                return;
            }
            x = sx;
            y = sy;
            neg = sneg;
        }
        let lt = holds != neg;
        self.enter(LOG_REL, rel_key(x, y), lt as u32);
        if lt {
            if is_op(b, y, O_LSHR) && (b.insts[y as usize].a & VFLAG) == 0 {
                let z = self.known_const(b, b.type_of(y), 0);
                if z != NONE {
                    self.enter(LOG_UB, LB_KEY | b.insts[y as usize].a as u64, z << 1 | 1);
                }
            }
            self.upper_parts(pk, b, x, y, MIN_DEPTH);
            if (x & (VPARAM | VFLAG)) == 0 && is_op(b, x, O_SELECT) && !is_vec(b.type_of(x)) {
                let t = b.insts[x as usize];
                let (u, w, neg) = Opt::as_ult(b, t.a);
                if u != VNONE && (u == t.c && w == t.b && !neg || u == t.b && w == t.c && neg) {
                    self.enter(LOG_REL, rel_key(t.b, y), 1);
                    self.enter(LOG_REL, rel_key(t.c, y), 1);
                }
            }
        }
        if (x & VFLAG) == 0 && (y & VFLAG) == 0 && int_bits(b, x).is_none() && int_bits(b, y).is_none() {
            if lt {
                self.enter(LOG_UB, NZ_KEY | y as u64, 1);
                self.note_le(x, y);
            } else {
                self.note_le(y, x);
            }
        }
        if lt && int_bits(b, y).is_some() && (x & VFLAG) == 0 {
            self.enter(LOG_UB, x, y << 1 | 1);
            let m = width_mask(b.type_of(x), pk.ptr_bytes);
            let cv = int_bits(b, y).unwrap() & m;
            if cv > 0 {
                self.add_upper_back(pk, b, x, cv - 1);
                self.sub_upper_back(pk, b, x, cv - 1);
            }
        } else if !lt && int_bits(b, x).is_some() && (y & VFLAG) == 0 {
            self.enter(LOG_UB, y, x << 1);
            let m = width_mask(b.type_of(y), pk.ptr_bytes);
            let cv = int_bits(b, x).unwrap() & m;
            self.add_upper_back(pk, b, y, cv);
            self.sub_upper_back(pk, b, y, cv);
        }
        if lt && int_bits(b, x).is_some() && (y & VFLAG) == 0 {
            self.enter(LOG_UB, LB_KEY | y as u64, x << 1 | 1);
            // Both values of a minimum `select(u <u w, u, w)` are above what it is above (`k <u min(u, w)`).
            if (y & VPARAM) == 0 && is_op(b, y, O_SELECT) && !is_vec(b.type_of(y)) {
                let t = b.insts[y as usize];
                let (u, w, sneg) = Opt::as_ult(b, t.a);
                if u != VNONE && (u == t.b && w == t.c && !sneg || u == t.c && w == t.b && sneg) {
                    if (t.b & VFLAG) == 0 {
                        self.enter(LOG_UB, LB_KEY | t.b as u64, x << 1 | 1);
                    }
                    if (t.c & VFLAG) == 0 {
                        self.enter(LOG_UB, LB_KEY | t.c as u64, x << 1 | 1);
                    }
                }
            }
        } else if !lt && int_bits(b, y).is_some() && (x & VFLAG) == 0 {
            self.enter(LOG_UB, LB_KEY | x as u64, y << 1);
            // Both values of a minimum `select(u <u w, u, w)` are at least what it is at least (`min(u, w) >=u k`).
            if (x & VPARAM) == 0 && is_op(b, x, O_SELECT) && !is_vec(b.type_of(x)) {
                let t = b.insts[x as usize];
                let (u, w, sneg) = Opt::as_ult(b, t.a);
                if u != VNONE && (u == t.b && w == t.c && !sneg || u == t.c && w == t.b && sneg) {
                    if (t.b & VFLAG) == 0 {
                        self.enter(LOG_UB, LB_KEY | t.b as u64, y << 1);
                    }
                    if (t.c & VFLAG) == 0 {
                        self.enter(LOG_UB, LB_KEY | t.c as u64, y << 1);
                    }
                }
            }
        }
        self.order_facts_window(pk, b, x, y, lt);
    }

    // Records a direct unsigned lower bound `v >= lb` (`lb >= 1`) without requiring a materialized constant.
    fn note_win_lb(self: &mut Self, v: Value, lb: u64) {
        if v == VNONE || (v & VFLAG) != 0 || lb == 0 {
            return;
        }
        let lb32 = lb.min(0x7FFFFFFFu64) as u32;
        let prev = if self.ub_has(WIN_LB_KEY) {
            switch self.ub.get(&(WIN_LB_KEY | v as u64)) {
                Some(p) => *p,
                None => 0u32,
            }
        } else {
            0u32
        };
        if lb32 <= prev {
            return;
        }
        self.enter(LOG_UB, WIN_LB_KEY | v as u64, lb32);
        // Set `NZ_KEY` so `lb_bloom` tracks `v` for `lbound`'s fast path.
        self.enter(LOG_UB, NZ_KEY | v as u64, 1);
    }

    // Records a proven non-overflowing interior window `pos + gap <= lim` (`gap >= 1`).
    fn note_window(self: &mut Self, pk: &Package, b: &Body, pos0: Value, lim0: Value, gap: u64) {
        let pos = self.val_known(pos0);
        let lim = self.val_known(lim0);
        if pos == VNONE || lim == VNONE || (pos & VFLAG) != 0 || (lim & VFLAG) != 0 || pos == lim {
            return;
        }
        let ty = b.type_of(pos);
        if ty != b.type_of(lim) || !is_int(ty) || is_vec(ty) || ty == T_I128 {
            return;
        }
        let m = width_mask(ty, pk.ptr_bytes);
        if gap == 0 || gap > (m >> 1) + 1 {
            return;
        }
        let g32 = gap.min(0x7FFFFFFFu64) as u32;
        if g32 == 0 {
            return;
        }
        let p1_lim = if self.ub_has(WIN_LIM_KEY) {
            switch self.ub.get(&(WIN_LIM_KEY | pos as u64)) {
                Some(p) => *p,
                None => VNONE,
            }
        } else {
            VNONE
        };
        if p1_lim == VNONE || p1_lim == lim {
            let p1_g = if p1_lim == lim {
                switch self.ub.get(&(WIN_GAP_KEY | pos as u64)) {
                    Some(g) => *g,
                    None => 0u32,
                }
            } else {
                0u32
            };
            if g32 > p1_g {
                self.enter(LOG_UB, WIN_LIM_KEY | pos as u64, lim);
                self.enter(LOG_UB, WIN_GAP_KEY | pos as u64, g32);
            }
        } else {
            let p2_lim = if self.ub_has(WIN2_LIM_KEY) {
                switch self.ub.get(&(WIN2_LIM_KEY | pos as u64)) {
                    Some(p) => *p,
                    None => VNONE,
                }
            } else {
                VNONE
            };
            let p2_g = if p2_lim == lim {
                switch self.ub.get(&(WIN2_GAP_KEY | pos as u64)) {
                    Some(g) => *g,
                    None => 0u32,
                }
            } else {
                0u32
            };
            if p2_lim != lim || g32 > p2_g {
                self.enter(LOG_UB, WIN2_LIM_KEY | pos as u64, lim);
                self.enter(LOG_UB, WIN2_GAP_KEY | pos as u64, g32);
            }
        }
        let prev_room = if self.ub_has(ROOM_KEY) {
            switch self.ub.get(&(ROOM_KEY | pos as u64)) {
                Some(r) => *r,
                None => 0u32,
            }
        } else {
            0u32
        };
        if g32 > prev_room {
            self.enter(LOG_UB, ROOM_KEY | pos as u64, g32);
        }
        self.enter(LOG_REL, rel_key(pos, lim), 1);
        self.note_le(pos, lim);
        self.note_win_lb(lim, g32);
    }

    // Proves `v = pos + k` did not unsigned-overflow.
    fn add_no_overflow(self: &Self, pk: &Package, b: &Body, v: Value, pos: Value, k: u64, m: u64) bool {
        let t = b.insts[v as usize];
        if t.op == O_ADDO {
            if (t.aux & OV_SIGNED) != 0 {
                return false;
            }
            if let Some(f) = self.cond.get(&((VFLAG | v) as u64)) {
                if *f == 0 {
                    return true;
                }
            }
        }
        if t.op == O_ADD && (t.aux & ARITH_NUW) != 0 {
            return true;
        }
        if self.room(pk, b, pos, ROOM_DEPTH) >= k {
            return true;
        }
        if let Some(u) = self.ubound(pk, b, pos, UB_DEPTH) {
            if u <= m - k {
                return true;
            }
        }
        if let Some(lb) = self.lbound(pk, b, v, UB_DEPTH) {
            if lb >= k {
                return true;
            }
        }
        return false;
    }

    // Proves `v = lim - k` did not unsigned-underflow.
    fn sub_no_underflow(self: &Self, pk: &Package, b: &Body, v: Value, lim: Value, k: u64, m: u64) bool {
        let t = b.insts[v as usize];
        if t.op == O_SUBO {
            if (t.aux & OV_SIGNED) != 0 {
                return false;
            }
            if let Some(f) = self.cond.get(&((VFLAG | v) as u64)) {
                if *f == 0 {
                    return true;
                }
            }
        }
        if t.op == O_SUB && (t.aux & ARITH_NUW) != 0 {
            return true;
        }
        if let Some(lb) = self.lbound(pk, b, lim, UB_DEPTH) {
            if lb >= k {
                return true;
            }
        }
        if let Some(ub) = self.ubound(pk, b, v, UB_DEPTH) {
            if ub <= m - k {
                return true;
            }
        }
        return false;
    }

    // Matches `select(cond, lim - k_sub, 0)` (either arm zero) where the `sub` arm implies `lim >= k_sub`.
    // Returns `(lim, k_sub)` when matched, or `(VNONE, 0)`.
    const fn select_sub_window(self: &Self, pk: &Package, b: &Body, sel: Value) (Value, u64) {
        if sel == VNONE || (sel & (VPARAM | VFLAG)) != 0 {
            return (VNONE, 0);
        }
        let t = b.insts[sel as usize];
        if t.op != O_SELECT || !is_int(t.ty) || is_vec(t.ty) || t.ty == T_I128 {
            return (VNONE, 0);
        }
        let m = width_mask(t.ty, pk.ptr_bytes);
        let half = m >> 1;
        let (u0, w0, neg) = Opt::as_ult(b, self.val_known(t.a));
        if u0 == VNONE {
            return (VNONE, 0);
        }
        let u = self.val_known(u0);
        let w = self.val_known(w0);
        for side in 0..2u32 {
            let d = self.val_known(ast::pick(side == 0, t.b, t.c));
            let z = self.val_known(ast::pick(side == 0, t.c, t.b));
            if int_bits(b, z) != Some(0u64) || d == VNONE || (d & (VPARAM | VFLAG)) != 0 {
                continue;
            }
            let st = b.insts[d as usize];
            if st.ty != t.ty || st.op != O_SUB && !(st.op == O_SUBO && (st.aux & OV_SIGNED) == 0) {
                continue;
            }
            let kb = int_bits(b, st.b);
            if kb.is_none() {
                continue;
            }
            let k_sub = kb.unwrap() & m;
            if k_sub > half {
                continue;
            }
            let lim = self.val_known(st.a);
            if lim == VNONE || (lim & VFLAG) != 0 || int_bits(b, lim).is_some() {
                continue;
            }
            // `d` is chosen when `(u <u w) == lt_on_d`.
            let on_true = side == 0;
            let lt_on_d = neg != on_true;
            let mut lb_sel: u64 = 0;
            let mut ok = false;
            if !lt_on_d && u == lim {
                if let Some(kw) = int_bits(b, w) {
                    lb_sel = kw & m;
                    ok = true;
                }
            } else if lt_on_d && w == lim {
                if let Some(ku) = int_bits(b, u) {
                    let k = ku & m;
                    if k < m {
                        lb_sel = k + 1;
                        ok = true;
                    }
                }
            }
            if ok && lb_sel >= k_sub {
                return (lim, k_sub);
            }
        }
        return (VNONE, 0);
    }

    // Derives proven non-overflowing interior windows `pos + gap <= lim` from branch guards.
    @noinline
    fn order_facts_window(self: &mut Self, pk: &Package, b: &Body, x0: Value, y0: Value, lt: bool) {
        let lo = self.val_known(ast::pick(lt, x0, y0));
        let hi = self.val_known(ast::pick(lt, y0, x0));
        if lo == VNONE || hi == VNONE || (lo & VFLAG) != 0 || (hi & VFLAG) != 0 {
            return;
        }
        let ty = b.type_of(lo);
        if ty != b.type_of(hi) || !is_int(ty) || is_vec(ty) || ty == T_I128 {
            return;
        }
        let m = width_mask(ty, pk.ptr_bytes);
        let half = m >> 1;
        let strict_inc = lt as u64;
        let lo_c = int_bits(b, lo);
        let hi_c = int_bits(b, hi);

        // Idiom 1: `add/addo.u(pos, K) <= hi` (or `< hi`) with proven no-overflow.
        if hi_c.is_none() && (lo & VPARAM) == 0 {
            let lt_inst = b.insts[lo as usize];
            if lt_inst.ty == ty && (lt_inst.op == O_ADD || lt_inst.op == O_ADDO && (lt_inst.aux & OV_SIGNED) == 0) {
                let mut pos = VNONE;
                let mut k: u64 = 0;
                if let Some(kb) = int_bits(b, lt_inst.b) {
                    if int_bits(b, lt_inst.a).is_none() {
                        pos = self.val_known(lt_inst.a);
                        k = kb & m;
                    }
                } else if let Some(ka) = int_bits(b, lt_inst.a) {
                    if int_bits(b, lt_inst.b).is_none() {
                        pos = self.val_known(lt_inst.b);
                        k = ka & m;
                    }
                }
                if pos != VNONE && (pos & VFLAG) == 0 && k >= 1 && k <= half && self.add_no_overflow(
                    pk,
                    b,
                    lo,
                    pos,
                    k,
                    m,
                ) {
                    self.note_window(pk, b, pos, hi, k + strict_inc);
                }
            }
        }

        // Idiom 2: `lo <= sub/subo.u(lim, K)` (or `<`) with proven no-underflow.
        if (hi & VPARAM) == 0 {
            let ht = b.insts[hi as usize];
            if ht.ty == ty && (ht.op == O_SUB || ht.op == O_SUBO && (ht.aux & OV_SIGNED) == 0) {
                if let Some(kb) = int_bits(b, ht.b) {
                    let k = kb & m;
                    let lim = self.val_known(ht.a);
                    if lim != VNONE && (lim & VFLAG) == 0 && int_bits(b, lim).is_none() && k >= 1 && k <= half && self.sub_no_underflow(
                        pk,
                        b,
                        hi,
                        lim,
                        k,
                        m,
                    ) {
                        let gap = k + strict_inc;
                        if let Some(pv) = lo_c {
                            let p = pv & m;
                            if p <= m - gap {
                                self.note_win_lb(lim, p + gap);
                            }
                        } else {
                            self.note_window(pk, b, lo, lim, gap);
                        }
                    }
                } else if let Some(kv) = lo_c {
                    // Idiom 4: `K <= sub/subo.u(lim, pos)` (or `K < ...`) with `pos <= lim` (no underflow).
                    let lim = self.val_known(ht.a);
                    let pos = self.val_known(ht.b);
                    let k0 = kv & m;
                    let k = if lt {
                        if k0 < m {
                            k0 + 1
                        } else {
                            0u64
                        }
                    } else {
                        k0
                    };
                    if lim != VNONE && pos != VNONE && (lim & VFLAG) == 0 && (pos & VFLAG) == 0 && int_bits(b, lim).is_none() && int_bits(
                        b,
                        pos,
                    ).is_none() && k >= 1 && k <= half {
                        let no_uf = ht.op == O_SUBO && (ht.aux & OV_SIGNED) == 0 && (switch self.cond.get(
                            &((VFLAG | hi) as u64),
                        ) {
                            Some(f) => *f == 0,
                            None => false,
                        }) || ht.op == O_SUB && (ht.aux & ARITH_NUW) != 0 || self.known_le(pos, lim) || self.le_holds(
                            pk,
                            b,
                            pos,
                            lim,
                            2,
                        );
                        if no_uf {
                            self.note_window(pk, b, pos, lim, k);
                        }
                    }
                }
            }
        }

        // Idiom 3: `lo < select(cond, lim - K, 0)` (or `lo <= ...` when select result is non-zero).
        if (hi & VPARAM) == 0 {
            let (lim, k_sub) = self.select_sub_window(pk, b, hi);
            if lim != VNONE && (lt || self.lbound(pk, b, hi, 1).unwrap_or(0) >= 1) {
                let gap = k_sub + strict_inc;
                if gap >= 1 {
                    if let Some(pv) = lo_c {
                        let p = pv & m;
                        if p <= m - gap {
                            self.note_win_lb(lim, p + gap);
                        }
                    } else {
                        self.note_window(pk, b, lo, lim, gap);
                    }
                }
            }
        }
    }

    fn add_upper_back(self: &mut Self, pk: &Package, b: &Body, v: Value, hi: u64) {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return;
        }
        let t = b.insts[v as usize];
        if t.op != O_ADD || is_vec(t.ty) || t.ty == T_I128 || (t.a & VFLAG) != 0 || int_bits(b, t.b).is_none() || int_bits(
            b,
            t.a,
        ).is_some() {
            return;
        }
        let m = width_mask(t.ty, pk.ptr_bytes);
        let kb = int_bits(b, t.b).unwrap() & m;
        if hi < kb {
            return;
        }
        let ua = self.ubound(pk, b, t.a, UB_DEPTH);
        if ua.is_none() || ua.unwrap() > m - kb {
            return;
        }
        let top = hi - kb;
        if top >= ua.unwrap() {
            return;
        }
        let c = self.known_const(b, t.ty, top);
        if c != NONE {
            self.enter(LOG_UB, t.a, c << 1);
        } else if top < m {
            let c1 = self.known_const(b, t.ty, top + 1);
            if c1 != NONE {
                self.enter(LOG_UB, t.a, c1 << 1 | 1);
            }
        }
    }

    // From unsigned `(a - lo) <= hi` with `lo + hi <= m` (no wraparound), deduce `lo <= a <= lo + hi`
    // and that unsigned `O_SUBO(a, lo)` cannot underflow.
    fn sub_upper_back(self: &mut Self, pk: &Package, b: &Body, v: Value, hi: u64) {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE {
            return;
        }
        let t = b.insts[v as usize];
        if !(t.op == O_SUB || t.op == O_SUBO && (t.aux & OV_SIGNED) == 0) || is_vec(t.ty) || t.ty == T_I128 || (t.a & VFLAG) != 0 || int_bits(
            b,
            t.a,
        ).is_some() {
            return;
        }
        let kb = int_bits(b, t.b);
        if kb.is_none() {
            return;
        }
        let m = width_mask(t.ty, pk.ptr_bytes);
        let lo = kb.unwrap() & m;
        if hi > m - lo {
            return;
        }
        if lo > 0 && self.lbound(pk, b, t.a, 0).unwrap_or(0) < lo {
            self.enter(LOG_UB, LB_KEY | t.a as u64, t.b << 1);
        }
        let top = lo + hi;
        if top < m {
            let c = self.known_const(b, t.ty, top);
            if c != NONE {
                self.enter(LOG_UB, t.a, c << 1);
            } else {
                let c1 = self.known_const(b, t.ty, top + 1);
                if c1 != NONE {
                    self.enter(LOG_UB, t.a, c1 << 1 | 1);
                }
            }
        }
        if t.op == O_SUBO {
            self.enter(LOG_COND, VFLAG | v, 0);
        }
    }

    @noinline
    fn equal_const(self: &mut Self, pk: &Package, b: &Body, x: Value, c: Value) {
        let m = width_mask(b.type_of(x), pk.ptr_bytes);
        let cv = int_bits(b, c).unwrap() & m;
        for key in [UP_KEY, UP2_KEY] {
            let f = switch self.ub.get(&(key | x as u64)) {
                Some(f) => *f,
                None => VNONE,
            };
            if f == VNONE || f == x || (f & VFLAG) != 0 || int_bits(b, f).is_some() || b.type_of(f) != b.type_of(x) {
                continue;
            }
            if self.lbound(pk, b, f, 0).unwrap_or(0) < cv {
                self.enter(LOG_UB, LB_KEY | f as u64, c << 1);
            }
            let back = self.known_le(f, x);
            if back && self.ub.get(&(f as u64)).is_none() {
                self.enter(LOG_UB, f, c << 1);
            }
        }
        if type_bits(b.type_of(x), pk.ptr_bytes) <= 64 {
            self.note_signed(pk, b, x, true, c, 0);
            self.note_signed(pk, b, x, false, c, 0);
            self.shv_le(pk, b, x);
        }
        let y = switch self.ub.get(&(NE_KEY | x as u64)) {
            Some(f) => *f,
            None => VNONE,
        };
        if y != VNONE && b.type_of(y) == b.type_of(x) {
            self.not_bound(pk, b, y, cv);
        }
    }

    fn not_bound(self: &mut Self, pk: &Package, b: &Body, x: Value, k: u64) {
        let mut cur = x;
        let mut raw = k;
        for _ in 0..4 {
            if cur == VNONE || (cur & VFLAG) != 0 || int_bits(b, cur).is_some() {
                break;
            }
            let ty = b.type_of(cur);
            if !is_int(ty) || ty == T_I128 {
                break;
            }
            let m = width_mask(ty, pk.ptr_bytes);
            let kv = raw & m;
            if self.lbound(pk, b, cur, UB_DEPTH) == Some(kv) && kv < m {
                let c = self.known_const(b, ty, kv + 1);
                if c != NONE {
                    self.enter(LOG_UB, LB_KEY | cur as u64, c << 1);
                } else {
                    let ck = self.known_const(b, ty, kv);
                    if ck != NONE {
                        self.enter(LOG_UB, LB_KEY | cur as u64, ck << 1 | 1);
                    }
                }
            }
            if self.ubound(pk, b, cur, UB_DEPTH) == Some(kv) && kv > 0 {
                let c = self.known_const(b, ty, kv - 1);
                if c != NONE {
                    self.enter(LOG_UB, cur, c << 1);
                } else {
                    let ck = self.known_const(b, ty, kv);
                    if ck != NONE {
                        self.enter(LOG_UB, cur, ck << 1 | 1);
                    }
                }
            }
            if (cur & VPARAM) != 0 {
                break;
            }
            let u = b.insts[cur as usize];
            if u.op == O_SUB && int_bits(b, u.a).is_some() {
                cur = u.b;
                raw = (int_bits(b, u.a).unwrap() & m).wrapping_sub(kv) & m;
            } else if u.op == O_SUB && int_bits(b, u.b).is_some() {
                cur = u.a;
                raw = kv.wrapping_add(int_bits(b, u.b).unwrap() & m) & m;
            } else if u.op == O_ADD && int_bits(b, u.b).is_some() {
                cur = u.a;
                raw = kv.wrapping_sub(int_bits(b, u.b).unwrap() & m) & m;
            } else if u.op == O_XOR && int_bits(b, u.b).is_some() {
                cur = u.a;
                raw = (kv ^ int_bits(b, u.b).unwrap() & m) & m;
            } else if u.op == O_NEG {
                cur = u.a;
                raw = 0u64.wrapping_sub(kv) & m;
            } else {
                break;
            }
        }
    }

    @always_inline
    pub(module) const fn no_srange(self: &Self, b: &Body, v: Value, depth: u32) bool {
        if v == VNONE || (v & VFLAG) != 0 {
            return true;
        }
        if self.nsigned != 0 && (self.sr_bloom & bloom_bit(v)) != 0 {
            return false;
        }
        if (v & VPARAM) != 0 {
            return b.ranges.len() == 0 || param_range(b, v).is_none();
        }
        let t = b.insts[v as usize];
        let op = t.op;
        if op == O_LOAD {
            return (t.aux & (MEM_BOOL | MEM_RANGE)) == 0 && ((t.a & VPARAM) == 0 || b.refs.len() == 0 || t.c != 8 && t.c != 4) && (b.field_ranges.len() == 0 || !(v as usize < self.frz.len() && self.frz[v as usize] || v as usize < self.entry_fload.len() && self.entry_fload[v as usize] != 0));
        }
        if op == O_CALL {
            return t.a as usize >= self.has_csum.len() || !self.has_csum[t.a as usize] || (self.csums[t.a as usize].ret_flags & (RET_RANGE | RET_BOOL)) == 0;
        }
        if op >= O_SDIV && op <= O_UREM || op == O_LSHR || op == O_ASHR {
            return int_bits(b, t.b).is_none() || depth == 0 && op == O_SDIV;
        }
        return op != O_ICONST && op != O_ZEXT && op != O_SEXT && op != O_AND && op != O_ICMP && op != O_FCMP && (depth == 0 || op != O_SELECT && op != O_ADD && op != O_SUB && op != O_MUL && op != O_NEG);
    }

    const fn may_lbound_pos(self: &Self, b: &Body, v: Value) bool {
        if v == VNONE || (v & VFLAG) != 0 {
            return false;
        }
        let bb = bloom_bit(v);
        if ((self.lb_bloom | self.sr_bloom) & bb) != 0 {
            return true;
        }
        if (v & VPARAM) != 0 {
            return b.ranges.len() != 0;
        }
        let t = b.insts[v as usize];
        let op = t.op;
        if op == O_ICONST || op == O_OR || op == O_ADD || op == O_SUB || op == O_XOR || op == O_SHL || op == O_ZEXT || op == O_SEXT || op == O_SELECT || op == O_MUL || op == O_NEG || op == O_SDIV {
            return true;
        }
        if op == O_CALL {
            return t.a as usize < self.has_csum.len() && self.has_csum[t.a as usize] && (self.csums[t.a as usize].ret_flags & (RET_RANGE | RET_BOOL)) != 0;
        }
        if op == O_LOAD && b.field_ranges.len() != 0 && (v as usize < self.frz.len() && self.frz[v as usize] || v as usize < self.entry_fload.len() && self.entry_fload[v as usize] != 0) {
            return true;
        }
        return false;
    }

    pub(module) fn srange(self: &Self, pk: &Package, b: &Body, v: Value, depth: u32) Option<(i64, i64)> {
        if v == VNONE || (v & VFLAG) != 0 {
            return None;
        }
        let ty = b.type_of(v);
        if is_vec(ty) {
            return None;
        }
        let w = type_bits(ty, pk.ptr_bytes);
        if w == 0 || w > 64 {
            return None;
        }
        let k = int_bits(b, v);
        if k.is_some() {
            let c = sign_extend(k.unwrap(), w);
            return Some((c, c));
        }
        if (v & VPARAM) != 0 && b.ranges.len() == 0 && (self.nsigned == 0 || (self.sr_bloom & bloom_bit(v)) == 0) {
            return None;
        }
        return self.srange_slow(pk, b, v, depth, w);
    }

    @noinline
    fn srange_slow(self: &Self, pk: &Package, b: &Body, v: Value, depth: u32, w: u32) Option<(i64, i64)> {
        let tmax = (mask_of(w) >> 1) as i64;
        let tmin = -tmax - 1;
        let mut lo = tmin;
        let mut hi = tmax;
        let mut known = false;
        if self.nsigned != 0 && (self.sr_bloom & bloom_bit(v)) != 0 {
            if let Some(f) = self.ub.get(&(SLO_KEY | v as u64)) {
                lo = lo.max(clamp_i64(signed_bound(b, *f, w), tmin, tmax));
                known = true;
            }
            if let Some(f) = self.ub.get(&(SHI_KEY | v as u64)) {
                hi = hi.min(clamp_i64(signed_bound(b, *f, w), tmin, tmax));
                known = true;
            }
        }
        if (v & VPARAM) != 0 && b.ranges.len() != 0 {
            if let Some((sg, plo, phi)) = param_range(b, v) {
                if sg {
                    lo = lo.max(sign_extend(plo, w));
                    hi = hi.min(sign_extend(phi, w));
                    known = true;
                } else if phi <= tmax as u64 {
                    lo = lo.max(plo as i64);
                    hi = hi.min(phi as i64);
                    known = true;
                }
            }
        }
        if (v & VPARAM) != 0 {
            if known && lo >= 0 && (self.lb_bloom & bloom_bit(v)) != 0 && self.ub_has(LB_KEY) {
                if let Some(f) = self.ub.get(&(LB_KEY | v as u64)) {
                    let c = int_bits(b, *f >> 1).unwrap() & mask_of(w);
                    let c1 = c + (*f & 1) as u64;
                    if c1 <= tmax as u64 && c1 as i64 > lo {
                        lo = c1 as i64;
                    }
                }
            }
            return ast::pick(known, Some((lo, hi)), Option::<(i64, i64)>::None);
        }
        let t = b.insts[v as usize];
        let m = mask_of(w);
        if t.op == O_CALL {
            if let Some((rlo, rhi)) = self.call_ret_range(t) {
                let clo = clamp_i64(rlo, tmin, tmax);
                let chi = clamp_i64(rhi, tmin, tmax);
                if clo <= chi {
                    lo = lo.max(clo);
                    hi = hi.min(chi);
                    known = true;
                }
            }
            if known && lo >= 0 && (self.lb_bloom & bloom_bit(v)) != 0 && self.ub_has(LB_KEY) {
                if let Some(f) = self.ub.get(&(LB_KEY | v as u64)) {
                    let c = int_bits(b, *f >> 1).unwrap() & m;
                    let c1 = c + (*f & 1) as u64;
                    if c1 <= tmax as u64 && c1 as i64 > lo {
                        lo = c1 as i64;
                    }
                }
            }
            return ast::pick(known, Some((lo, hi)), Option::<(i64, i64)>::None);
        }
        if t.op == O_LOAD {
            let mut r = load_bound(t, m);
            if r.is_none() {
                r = view_len_max(b, t, pk.ptr_bytes);
            }
            if r.is_some() && r.unwrap() <= tmax as u64 {
                lo = lo.max(0);
                hi = hi.min(r.unwrap() as i64);
                known = true;
            }
            if b.field_ranges.len() != 0 && (v as usize < self.frz.len() && self.frz[v as usize] || self.efload_dirty.len() != 0 && v as usize < self.entry_fload.len() && self.entry_fload[v as usize] != 0) {
                if let Some((sg, flo, fhi)) = field_range_of(b, t) {
                    if sg {
                        lo = lo.max(sign_extend(flo, w));
                        hi = hi.min(sign_extend(fhi, w));
                        known = true;
                    } else if fhi <= tmax as u64 {
                        lo = lo.max(flo as i64);
                        hi = hi.min(fhi as i64);
                        known = true;
                    }
                }
            }
            if known && lo >= 0 && (self.lb_bloom & bloom_bit(v)) != 0 && self.ub_has(LB_KEY) {
                if let Some(f) = self.ub.get(&(LB_KEY | v as u64)) {
                    let c = int_bits(b, *f >> 1).unwrap() & m;
                    let c1 = c + (*f & 1) as u64;
                    if c1 <= tmax as u64 && c1 as i64 > lo {
                        lo = c1 as i64;
                    }
                }
            }
            return ast::pick(known, Some((lo, hi)), Option::<(i64, i64)>::None);
        }
        if known && lo >= 0 && (self.lb_bloom & bloom_bit(v)) != 0 && self.ub_has(LB_KEY) {
            if let Some(f) = self.ub.get(&(LB_KEY | v as u64)) {
                let c = int_bits(b, *f >> 1).unwrap() & m;
                let c1 = c + (*f & 1) as u64;
                if c1 <= tmax as u64 && c1 as i64 > lo {
                    lo = c1 as i64;
                }
            }
        }
        let r = self.srange_op(pk, b, v, depth, w);
        if r.is_some() && r.unwrap().0 >= tmin && r.unwrap().1 <= tmax && r.unwrap().0 <= r.unwrap().1 {
            lo = lo.max(r.unwrap().0);
            hi = hi.min(r.unwrap().1);
            known = true;
        }
        return ast::pick(known, Some((lo, hi)), Option::<(i64, i64)>::None);
    }

    // Derives a sound signed interval `(lo, hi)` for `v` by propagating operand ranges across
    // scalar arithmetic, extensions, shifts, masks, and select min/max patterns.
    // Bounded by `depth`; returns `None` when the narrowed interval still spans `[tmin, tmax]`.
    @noinline
    fn srange_op(self: &Self, pk: &Package, b: &Body, v: Value, depth: u32, w: u32) Option<(i64, i64)> {
        let m = mask_of(w);
        let tmax = (m >> 1) as i64;
        let tmin = -tmax - 1;
        let t = b.insts[v as usize];
        let mut r = Option::<(i64, i64)>::None;
        switch t.op {
            ir::O_SELECT => {
                if depth != 0 {
                    let (xa, _) = extreme_arms(b, v, true);
                    let (na, _) = extreme_arms(b, v, false);
                    let ra = self.srange(pk, b, t.b, depth - 1);
                    let rb = self.srange(pk, b, t.c, depth - 1);
                    let (al, ah) = switch ra {
                        Some(rr) => rr,
                        None => (tmin, tmax),
                    };
                    let (bl, bh) = switch rb {
                        Some(rr) => rr,
                        None => (tmin, tmax),
                    };
                    let (sl, sh) = if xa != VNONE {
                        (al.max(bl), ah.max(bh))
                    } else if na != VNONE {
                        (al.min(bl), ah.min(bh))
                    } else {
                        (al.min(bl), ah.max(bh))
                    };
                    if sl > tmin || sh < tmax {
                        r = Some((sl, sh));
                    }
                }
            },
            ir::O_ICMP | ir::O_FCMP => {
                r = Some((0, 1));
            },
            ir::O_ZEXT => {
                let w0 = type_bits(b.type_of(t.a), pk.ptr_bytes);
                if w0 > 0 && w0 < w {
                    let mut zlo: i64 = 0;
                    let mut zhi: i64 = mask_of(w0) as i64;
                    if depth != 0 && !self.no_srange(b, t.a, depth - 1) {
                        if let Some(a) = self.srange(pk, b, t.a, depth - 1) {
                            if a.0 >= 0 {
                                zlo = a.0;
                                zhi = zhi.min(a.1);
                            }
                        }
                    }
                    r = Some((zlo, zhi));
                }
            },
            ir::O_SEXT => {
                let w0 = type_bits(b.type_of(t.a), pk.ptr_bytes);
                if w0 > 0 && w0 < w {
                    let smax0 = (mask_of(w0) >> 1) as i64;
                    let mut slo: i64 = -smax0 - 1;
                    let mut shi: i64 = smax0;
                    if depth != 0 && !self.no_srange(b, t.a, depth - 1) {
                        if let Some(a) = self.srange(pk, b, t.a, depth - 1) {
                            slo = slo.max(a.0);
                            shi = shi.min(a.1);
                        }
                    }
                    r = Some((slo, shi));
                }
            },
            ir::O_AND => {
                let ka = int_bits(b, t.a);
                let kb = int_bits(b, t.b);
                let mut ahi = Option::<u64>::None;
                if kb.is_some() && (kb.unwrap() & m) <= tmax as u64 {
                    ahi = Some(kb.unwrap() & m);
                } else if ka.is_some() && (ka.unwrap() & m) <= tmax as u64 {
                    ahi = Some(ka.unwrap() & m);
                }
                if depth != 0 {
                    for opnd in [t.a, t.b] {
                        if int_bits(b, opnd).is_none() && !self.no_srange(b, opnd, depth - 1) {
                            if let Some(a) = self.srange(pk, b, opnd, depth - 1) {
                                if a.0 >= 0 {
                                    let u = a.1 as u64;
                                    ahi = Some(
                                        if ahi.is_some() {
                                            ahi.unwrap().min(u)
                                        } else {
                                            u
                                        },
                                    );
                                }
                            }
                        }
                    }
                }
                if let Some(h) = ahi {
                    r = Some((0, h as i64));
                }
            },
            ir::O_LSHR => {
                if let Some(s0) = int_bits(b, t.b) {
                    let s = s0 & m;
                    if s > 0 && s < w as u64 {
                        let mut slo: i64 = 0;
                        let mut shi: i64 = (m >> s) as i64;
                        if depth != 0 && !self.no_srange(b, t.a, depth - 1) {
                            if let Some(a) = self.srange(pk, b, t.a, depth - 1) {
                                if a.0 >= 0 {
                                    slo = a.0 >> s as u32;
                                    shi = shi.min(a.1 >> s as u32);
                                }
                            }
                        }
                        r = Some((slo, shi));
                    }
                }
            },
            ir::O_ASHR => {
                if let Some(s0) = int_bits(b, t.b) {
                    let s = s0 & m;
                    if s > 0 && s < w as u64 {
                        let (alo, ahi) = if depth != 0 && !self.no_srange(b, t.a, depth - 1) {
                            self.srange(pk, b, t.a, depth - 1).unwrap_or((tmin, tmax))
                        } else {
                            (tmin, tmax)
                        };
                        r = Some((alo >> s as u32, ahi >> s as u32));
                    }
                }
            },
            ir::O_UREM => {
                if let Some(d0) = int_bits(b, t.b) {
                    let d = d0 & m;
                    if d > 0 && d - 1 <= tmax as u64 {
                        r = Some((0, (d - 1) as i64));
                    }
                }
            },
            ir::O_UDIV => {
                if let Some(d0) = int_bits(b, t.b) {
                    let d = d0 & m;
                    if d >= 2 {
                        let mut slo: i64 = 0;
                        let mut shi: i64 = (m / d) as i64;
                        if depth != 0 && !self.no_srange(b, t.a, depth - 1) {
                            if let Some(a) = self.srange(pk, b, t.a, depth - 1) {
                                if a.0 >= 0 {
                                    slo = (a.0 as u64 / d) as i64;
                                    shi = shi.min((a.1 as u64 / d) as i64);
                                }
                            }
                        }
                        r = Some((slo, shi));
                    }
                }
            },
            ir::O_SREM => {
                if let Some(d0) = int_bits(b, t.b) {
                    let c = sign_extend(d0, w);
                    if c != 0 && c != tmin {
                        let mag = ast::pick(c < 0, -c, c);
                        let mut slo = -(mag - 1);
                        if depth != 0 && !self.no_srange(b, t.a, depth - 1) {
                            if let Some(a) = self.srange(pk, b, t.a, depth - 1) {
                                if a.0 >= 0 {
                                    slo = 0;
                                }
                            }
                        }
                        r = Some((slo, mag - 1));
                    }
                }
            },
            ir::O_NEG => {
                if depth != 0 && !self.no_srange(b, t.a, depth - 1) {
                    if let Some(a) = self.srange(pk, b, t.a, depth - 1) {
                        if a.0 > tmin {
                            r = Some((-a.1, -a.0));
                        }
                    }
                }
            },
            ir::O_SDIV => {
                if depth != 0 {
                    if let Some(kb) = int_bits(b, t.b) {
                        let c = sign_extend(kb, w);
                        if c > 0 {
                            let (al, ah) = switch self.srange(pk, b, t.a, depth - 1) {
                                Some(a) => a,
                                None => (tmin, tmax),
                            };
                            r = Some((al / c, ah / c));
                        }
                    }
                }
            },
            ir::O_ADD | ir::O_SUB | ir::O_MUL => {
                if depth != 0 && !self.no_srange(b, t.a, depth - 1) && !self.no_srange(b, t.b, depth - 1) {
                    if let Some(a) = self.srange(pk, b, t.a, depth - 1) {
                        if let Some(bv) = self.srange(pk, b, t.b, depth - 1) {
                            let (la, ha) = (a.0 as i128, a.1 as i128);
                            let (lb, hb) = (bv.0 as i128, bv.1 as i128);
                            if t.op == O_ADD {
                                let rl = la + lb;
                                let rh = ha + hb;
                                if rl >= tmin && rh <= tmax {
                                    r = Some((rl as i64, rh as i64));
                                } else if (t.aux & ARITH_NSW) != 0 {
                                    let tmin128 = tmin as i128;
                                    let tmax128 = tmax as i128;
                                    let cl = ast::pick(rl < tmin128, tmin128, ast::pick(rl > tmax128, tmax128, rl)) as i64;
                                    let ch = ast::pick(rh > tmax128, tmax128, ast::pick(rh < tmin128, tmin128, rh)) as i64;
                                    if cl <= ch {
                                        r = Some((cl, ch));
                                    }
                                }
                            } else if t.op == O_SUB {
                                let rl = la - hb;
                                let rh = ha - lb;
                                if rl >= tmin && rh <= tmax {
                                    r = Some((rl as i64, rh as i64));
                                } else if (t.aux & ARITH_NSW) != 0 {
                                    let tmin128 = tmin as i128;
                                    let tmax128 = tmax as i128;
                                    let cl = ast::pick(rl < tmin128, tmin128, ast::pick(rl > tmax128, tmax128, rl)) as i64;
                                    let ch = ast::pick(rh > tmax128, tmax128, ast::pick(rh < tmin128, tmin128, rh)) as i64;
                                    if cl <= ch {
                                        r = Some((cl, ch));
                                    }
                                }
                            } else {
                                let p0 = la * lb;
                                let p1 = la * hb;
                                let p2 = ha * lb;
                                let p3 = ha * hb;
                                if p0 >= tmin && p0 <= tmax && p1 >= tmin && p1 <= tmax && p2 >= tmin && p2 <= tmax && p3 >= tmin && p3 <= tmax {
                                    let (q0, q1, q2, q3) = (p0 as i64, p1 as i64, p2 as i64, p3 as i64);
                                    r = Some((q0.min(q1).min(q2).min(q3), q0.max(q1).max(q2).max(q3)));
                                }
                            }
                        }
                    }
                }
            },
            _ => {},
        }
        return r;
    }

    pub(module) fn note_signed_raw(self: &mut Self, pk: &Package, b: &Body, x: Value, low: bool, f: u32) {
        if (x & VFLAG) != 0 || int_bits(b, x).is_some() || is_vec(b.type_of(x)) || type_bits(b.type_of(x), pk.ptr_bytes) > 64 {
            return;
        }
        let w = type_bits(b.type_of(x), pk.ptr_bytes);
        if w == 0 {
            return;
        }
        let key = ast::pick(low, SLO_KEY, SHI_KEY) | x as u64;
        if let Some(o) = self.ub.get(&key) {
            let (ov, nv) = (signed_bound(b, *o, w), signed_bound(b, f, w));
            if low && ov >= nv || !low && ov <= nv {
                return;
            }
        }
        self.enter(LOG_UB, key, f);
    }

    pub(module) fn note_signed(self: &mut Self, pk: &Package, b: &Body, x: Value, low: bool, c: Value, adj: i32) {
        if c >= SB_MIN_P >> 2 {
            return;
        }
        self.note_signed_raw(pk, b, x, low, c << 2 | (adj + 1) as u32);
    }

    pub(module) fn lbound(self: &Self, pk: &Package, b: &Body, v0: Value, depth: u32) Option<u64> {
        let v = self.val_known(v0);
        if v == VNONE || (v & VFLAG) != 0 {
            return None;
        }
        let m = width_mask(b.type_of(v), pk.ptr_bytes);
        let k = int_bits(b, v);
        if k.is_some() {
            return Some(k.unwrap() & m);
        }
        let bit = bloom_bit(v);
        if (v & VPARAM) != 0 && b.ranges.len() == 0 && (self.lb_bloom & bit) == 0 && (self.nsigned == 0 || (self.sr_bloom & bit) == 0) {
            return None;
        }
        return self.lbound_slow(pk, b, v, depth, m);
    }

    @noinline
    fn lbound_slow(self: &Self, pk: &Package, b: &Body, v: Value, depth: u32, m: u64) Option<u64> {
        let mut best = Option::<u64>::None;
        let lb_hit = (self.lb_bloom & bloom_bit(v)) != 0;
        if lb_hit && self.ub_has(LB_KEY) {
            if let Some(f) = self.ub.get(&(LB_KEY | v as u64)) {
                let c = int_bits(b, *f >> 1).unwrap() & width_mask(b.type_of(*f >> 1), pk.ptr_bytes);
                best = Some(
                    if (*f & 1) == 0 || c == m {
                        c
                    } else {
                        c + 1
                    },
                );
            }
        }
        if lb_hit && (best.is_none() || best.unwrap() == 0) && self.ub_has(NZ_KEY) && self.ub.get(&(NZ_KEY | v as u64)).is_some() {
            best = Some(1);
        }
        if lb_hit && self.ub_has(WIN_LB_KEY) {
            if let Some(wlb) = self.ub.get(&(WIN_LB_KEY | v as u64)) {
                let wv = ((*wlb) as u64).min(m);
                if best.is_none() || wv > best.unwrap() {
                    best = Some(wv);
                }
            }
        }
        if (v & VPARAM) != 0 && b.ranges.len() != 0 {
            if let Some((sg, plo, _)) = param_range(b, v) {
                if !sg && (best.is_none() || plo > best.unwrap()) {
                    best = Some(plo);
                }
            }
        }
        if !self.no_srange(b, v, depth) {
            if let Some(sr) = self.srange(pk, b, v, depth) {
                if sr.0 >= 0 && (best.is_none() || sr.0 as u64 > best.unwrap()) {
                    best = Some(sr.0 as u64);
                }
            }
        }
        if (v & VPARAM) != 0 || depth == 0 {
            return best;
        }
        let op = b.insts[v as usize].op;
        if op == O_ADD || op == O_SUB || op == O_XOR || op == O_SHL || op == O_ZEXT || op == O_OR || op == O_SELECT {
            return self.lbound_op(pk, b, v, depth, m, best);
        }
        return best;
    }

    @noinline
    fn lbound_op(self: &Self, pk: &Package, b: &Body, v: Value, depth: u32, m: u64, mut best: Option<u64>) Option<u64> {
        let t = b.insts[v as usize];
        switch t.op {
            ir::O_ADD | ir::O_SUB => {
                if !is_vec(t.ty) && t.ty != T_I128 {
                    let ta = self.val_known(t.a);
                    let tb = self.val_known(t.b);
                    if int_bits(b, tb).is_some() {
                        let kb = int_bits(b, tb).unwrap() & m;
                        let d = if t.op == O_SUB {
                            kb
                        } else {
                            (m - kb).wrapping_add(1) & m
                        };
                        let x = self.lbound(pk, b, ta, depth - 1);
                        if x.is_some() && x.unwrap() >= d {
                            let r = x.unwrap() - d;
                            if best.is_none() || r > best.unwrap() {
                                best = Some(r);
                            }
                        }
                        if t.op == O_ADD {
                            let hi = self.ubound(pk, b, ta, depth - 1);
                            if hi.is_some() && hi.unwrap() <= m - kb {
                                let lo = x.unwrap_or(0);
                                if lo <= hi.unwrap() {
                                    let r = lo + kb;
                                    if best.is_none() || r > best.unwrap() {
                                        best = Some(r);
                                    }
                                }
                            }
                        }
                    } else if t.op == O_SUB && int_bits(b, ta).is_some() {
                        let ka = int_bits(b, ta).unwrap() & m;
                        let hi = self.ubound(pk, b, tb, depth - 1);
                        if hi.is_some() && hi.unwrap() <= ka {
                            let r = ka - hi.unwrap();
                            if best.is_none() || r > best.unwrap() {
                                best = Some(r);
                            }
                        }
                    }
                    if t.op == O_SUB && (ta & VFLAG) == 0 && (tb & VFLAG) == 0 {
                        if self.known_ne(ta, tb) && (best.is_none() || best.unwrap() == 0) {
                            best = Some(1);
                        }
                        if int_bits(b, tb).is_none() && (best.is_none() || best.unwrap() == 0) {
                            let lo = self.lbound(pk, b, ta, depth - 1);
                            if lo.is_some() && lo.unwrap() > 0 {
                                let hi = self.ubound(pk, b, tb, depth - 1);
                                if hi.is_some() && lo.unwrap() > hi.unwrap() {
                                    best = Some(lo.unwrap() - hi.unwrap());
                                }
                            }
                        }
                    }
                }
            },
            ir::O_XOR => {
                if !is_vec(t.ty) && t.ty != T_I128 {
                    if let Some(kb) = int_bits(b, t.b) {
                        let kv = kb & m;
                        if (kv & kv.wrapping_add(1)) == 0 {
                            let hi = self.ubound(pk, b, t.a, depth - 1);
                            if hi.is_some() && hi.unwrap() <= kv {
                                let r = kv - hi.unwrap();
                                if best.is_none() || r > best.unwrap() {
                                    best = Some(r);
                                }
                            }
                        }
                    }
                    let ta = self.val_known(t.a);
                    let tb = self.val_known(t.b);
                    if (ta & VFLAG) == 0 && (tb & VFLAG) == 0 && self.known_ne(ta, tb) && (best.is_none() || best.unwrap() == 0) {
                        best = Some(1);
                    }
                }
            },
            ir::O_ZEXT => {
                if !is_vec(t.ty) {
                    let x = self.lbound(pk, b, t.a, depth - 1);
                    if x.is_some() && (best.is_none() || x.unwrap() > best.unwrap()) {
                        return x;
                    }
                }
            },
            ir::O_SHL => {
                if !is_vec(t.ty) && t.ty != T_I128 {
                    if let Some(ka0) = int_bits(b, self.val_known(t.a)) {
                        let ka = ka0 & m;
                        if ka != 0 {
                            let bits = type_bits(t.ty, pk.ptr_bytes) as u64;
                            let tz = ka.trailing_zeros() as u64;
                            let hb = self.ubound(pk, b, self.val_known(t.b), depth - 1);
                            if tz == 0 || hb.is_some() && tz + hb.unwrap() < bits {
                                let lb = self.lbound(pk, b, self.val_known(t.b), depth - 1).unwrap_or(0);
                                let sh = (tz + lb).min(bits - 1);
                                let r = 1u64 << sh;
                                if best.is_none() || r > best.unwrap() {
                                    best = Some(r);
                                }
                            }
                        }
                    }
                }
            },
            ir::O_OR => {
                if !is_vec(t.ty) && t.ty != T_I128 {
                    for v2 in [t.a, t.b] {
                        let x = self.lbound(pk, b, v2, depth - 1);
                        if x.is_some() && (best.is_none() || x.unwrap() > best.unwrap()) {
                            best = x;
                        }
                    }
                }
            },
            ir::O_SELECT => {
                if !is_vec(t.ty) && t.ty != T_I128 {
                    let x = self.lbound(pk, b, t.b, depth - 1);
                    let y = self.lbound(pk, b, t.c, depth - 1);
                    let (u0, w0, neg) = Opt::as_ult(b, self.val_known(t.a));
                    let (u, w) = (self.val_known(u0), self.val_known(w0));
                    let (tb, tc) = (self.val_known(t.b), self.val_known(t.c));
                    let umax = u != VNONE && (u == tc && w == tb && !neg || u == tb && w == tc && neg);
                    let lo: Option<u64> = if x.is_some() && y.is_some() {
                        Some(ast::pick(umax, x.unwrap().max(y.unwrap()), x.unwrap().min(y.unwrap())))
                    } else if umax {
                        ast::pick(x.is_some(), x, y)
                    } else {
                        None
                    };
                    if lo.is_some() && (best.is_none() || lo.unwrap() > best.unwrap()) {
                        best = lo;
                    }
                }
            },
            _ => {},
        }
        return best;
    }

    pub(module) fn ubound(self: &Self, pk: &Package, b: &Body, v0: Value, depth: u32) Option<u64> {
        let v = self.val_known(v0);
        if v == VNONE || (v & VFLAG) != 0 {
            return None;
        }
        let k = int_bits(b, v);
        if k.is_some() {
            return Some(k.unwrap() & width_mask(b.type_of(v), pk.ptr_bytes));
        }
        let bit = bloom_bit(v);
        let no_bloom = (self.ub.len() == 0 || (self.ub_bloom & bit) == 0) && (self.nkzero == 0 || (self.kzero_bloom & bit) == 0) && (self.nsigned == 0 || (self.sr_bloom & bit) == 0);
        if no_bloom {
            if (v & VPARAM) != 0 {
                if b.ranges.len() == 0 {
                    return None;
                }
            } else {
                let t = b.insts[v as usize];
                let op = t.op;
                if op == O_LOAD {
                    if (t.aux & (MEM_BOOL | MEM_RANGE)) == 0 && ((t.a & VPARAM) == 0 || b.refs.len() == 0 || t.c != 8 && t.c != 4) && (b.field_ranges.len() == 0 || !(v as usize < self.frz.len() && self.frz[v as usize] || self.efload_dirty.len() != 0 && v as usize < self.entry_fload.len() && self.entry_fload[v as usize] != 0)) {
                        return None;
                    }
                } else if op == O_CALL {
                    if t.a as usize >= self.has_csum.len() || !self.has_csum[t.a as usize] || (self.csums[t.a as usize].ret_flags & (RET_RANGE | RET_BOOL)) == 0 {
                        return None;
                    }
                } else if op == O_ICMP && !is_vec(t.ty) {
                    return Some(1);
                } else if op == O_PTRADD || op == O_SLOTADDR || op == O_SYMADDR || op == O_CALLIND || op == O_PTRTOINT || op == O_INTTOPTR || op == O_BITCAST || op == O_ALOAD {
                    return None;
                }
            }
        }
        return self.ubound_slow(pk, b, v, depth);
    }

    @noinline
    fn ubound_slow(self: &Self, pk: &Package, b: &Body, v: Value, depth: u32) Option<u64> {
        let mut best = Option::<u64>::None;
        let has_ub = self.ub.len() != 0 && (self.ub_bloom & bloom_bit(v)) != 0;
        if has_ub && (self.ub_tags & UB_PLAIN_TAG) != 0 {
            if let Some(f) = self.ub.get(&(v as u64)) {
                let c = int_bits(b, *f >> 1).unwrap() & width_mask(b.type_of(*f >> 1), pk.ptr_bytes);
                best = if (*f & 1) == 0 {
                    Some(c)
                } else if c == 0 {
                    Some(0)
                } else {
                    Some(c - 1)
                };
            }
        }
        if self.nkzero != 0 && (self.kzero_bloom & bloom_bit(v)) != 0 {
            let vty = b.type_of(v);
            if is_int(vty) && vty != T_I128 {
                let kz = self.known_zero_bits(v);
                if kz != 0 {
                    let hi = width_mask(vty, pk.ptr_bytes) & ~kz;
                    if best.is_none() || hi < best.unwrap() {
                        best = Some(hi);
                    }
                }
            }
        }
        if (v & VPARAM) != 0 && b.ranges.len() != 0 {
            if let Some((sg, _, phi)) = param_range(b, v) {
                if !sg && (best.is_none() || phi < best.unwrap()) {
                    best = Some(phi);
                }
            }
        }
        if has_ub && (self.ub_tags & (NN_KEY >> 40) as u32) != 0 && self.ub.get(&(NN_KEY | v as u64)).is_some() {
            let h = width_mask(b.type_of(v), pk.ptr_bytes) >> 1;
            if best.is_none() || h < best.unwrap() {
                best = Some(h);
            }
        }
        if depth != 0 && has_ub && (self.ub_tags & ((UP_KEY | UP2_KEY) >> 40) as u32) != 0 {
            if (self.ub_tags & (UP_KEY >> 40) as u32) != 0 {
                if let Some(f) = self.ub.get(&(UP_KEY | v as u64)) {
                    let mut u = self.ubound(pk, b, *f, depth - 1);
                    if u.is_some() && self.below(v, *f) {
                        u = Some(u.unwrap().max(1) - 1);
                    }
                    if u.is_some() && (best.is_none() || u.unwrap() < best.unwrap()) {
                        best = u;
                    }
                }
            }
            if (self.ub_tags & (UP2_KEY >> 40) as u32) != 0 {
                if let Some(f) = self.ub.get(&(UP2_KEY | v as u64)) {
                    let mut u = self.ubound(pk, b, *f, depth - 1);
                    if u.is_some() && self.below(v, *f) {
                        u = Some(u.unwrap().max(1) - 1);
                    }
                    if u.is_some() && (best.is_none() || u.unwrap() < best.unwrap()) {
                        best = u;
                    }
                }
            }
        }
        if !self.no_srange(b, v, depth) {
            if let Some(sr) = self.srange(pk, b, v, depth) {
                if sr.0 >= 0 && (best.is_none() || sr.1 as u64 < best.unwrap()) {
                    best = Some(sr.1 as u64);
                }
            }
        }
        if (v & VPARAM) != 0 {
            return best;
        }
        let t = b.insts[v as usize];
        let m = width_mask(t.ty, pk.ptr_bytes);
        let mut r = Option::<u64>::None;
        if t.op == O_LOAD {
            r = load_bound(t, m);
            if r.is_none() {
                r = view_len_max(b, t, pk.ptr_bytes);
            }
            if b.field_ranges.len() != 0 && (v as usize < self.frz.len() && self.frz[v as usize] || self.efload_dirty.len() != 0 && v as usize < self.entry_fload.len() && self.entry_fload[v as usize] != 0) {
                if let Some((sg, _flo, fhi)) = field_range_of(b, t) {
                    if !sg {
                        r = Some(
                            if r.is_some() {
                                r.unwrap().min(fhi)
                            } else {
                                fhi
                            },
                        );
                    }
                }
            }
            if r.is_some() && best.is_some() {
                return Some(r.unwrap().min(best.unwrap()));
            }
            return ast::pick(r.is_some(), r, best);
        }
        if depth == 0 {
            return best;
        }
        r = self.ubound_op(pk, b, v, depth, m);
        if r.is_some() && best.is_some() {
            return Some(r.unwrap().min(best.unwrap()));
        }
        return ast::pick(r.is_some(), r, best);
    }

    // Computes a sound unsigned upper bound for non-vector scalar `v` masked to `m`.
    // Guards `O_SHL`, `O_MUL`, `O_ADD`, and `O_SUB` against wraparound via recursive `ubound`/
    // `lbound` queries up to `depth`, and tightens `O_SELECT` when it forms an unsigned minimum.
    @noinline
    fn ubound_op(self: &Self, pk: &Package, b: &Body, v: Value, depth: u32, m: u64) Option<u64> {
        let t = b.insts[v as usize];
        let mut r = Option::<u64>::None;
        switch t.op {
            ir::O_AND => {
                let x = self.ubound(pk, b, t.a, depth - 1);
                let y = self.ubound(pk, b, t.b, depth - 1);
                if x.is_some() && y.is_some() {
                    r = Some(x.unwrap().min(y.unwrap()));
                } else if x.is_some() {
                    r = x;
                } else {
                    r = y;
                }
            },
            ir::O_LSHR => {
                let x = self.ubound(pk, b, t.a, depth - 1);
                let s = int_bits(b, t.b);
                if s.is_some() && (s.unwrap() & m) < type_bits(t.ty, pk.ptr_bytes) as u64 {
                    let hi = if x.is_some() {
                        x.unwrap()
                    } else {
                        m
                    };
                    r = Some(hi >> (s.unwrap() & m));
                }
            },
            ir::O_UREM | ir::O_UDIV => {
                let d = int_bits(b, t.b);
                if d.is_some() && (d.unwrap() & m) != 0 {
                    let dv = d.unwrap() & m;
                    if t.op == O_UREM {
                        r = Some(dv - 1);
                    } else {
                        let x = self.ubound(pk, b, t.a, depth - 1);
                        r = Some(
                            if x.is_some() {
                                x.unwrap()
                            } else {
                                m
                            } / dv,
                        );
                    }
                }
            },
            ir::O_SHL | ir::O_MUL | ir::O_ADD | ir::O_ADDO | ir::O_MULO => {
                if !is_vec(t.ty) && t.ty != T_I128 && (t.op != O_ADDO && t.op != O_MULO || (t.aux & OV_SIGNED) == 0) {
                    let x = self.ubound(pk, b, t.a, depth - 1);
                    let y = if t.op != O_SHL {
                        self.ubound(pk, b, t.b, depth - 1)
                    } else {
                        int_bits(b, t.b)
                    };
                    if x.is_some() && y.is_some() {
                        let (xv, yv) = (x.unwrap(), y.unwrap() & m);
                        if t.op == O_SHL && yv < type_bits(t.ty, pk.ptr_bytes) as u64 && xv <= m >> yv {
                            r = Some(xv << yv);
                        } else if (t.op == O_MUL || t.op == O_MULO) && (yv == 0 || xv <= m / yv) {
                            r = Some(xv * yv);
                        } else if (t.op == O_ADD || t.op == O_ADDO) && xv <= m - yv {
                            r = Some(xv + yv);
                        }
                    }
                }
            },
            ir::O_SUB | ir::O_SUBO => {
                if !is_vec(t.ty) && t.ty != T_I128 && (t.op == O_SUB || (t.aux & OV_SIGNED) == 0) {
                    let no_uf_flag = t.op == O_SUBO && (switch self.cond.get(&((VFLAG | v) as u64)) {
                        Some(f) => *f == 0,
                        None => false,
                    });
                    if let Some(kb) = int_bits(b, t.b) {
                        let k = kb & m;
                        let lo = self.lbound(pk, b, t.a, depth - 1);
                        let hi = self.ubound(pk, b, t.a, depth - 1);
                        if (no_uf_flag || lo.is_some() && lo.unwrap() >= k) && hi.is_some() && hi.unwrap() >= k {
                            r = Some(hi.unwrap() - k);
                        }
                    } else if let Some(ka0) = int_bits(b, t.a) {
                        let ka = ka0 & m;
                        let hi = self.ubound(pk, b, t.b, depth - 1);
                        if no_uf_flag || hi.is_some() && hi.unwrap() <= ka {
                            let lo = self.lbound(pk, b, t.b, depth - 1).unwrap_or(0);
                            if lo <= ka {
                                r = Some(ka - lo);
                            }
                        }
                    } else {
                        if (t.a & VFLAG) == 0 && (t.b & VFLAG) == 0 {
                            let ta = self.val_known(t.a);
                            let tb = self.val_known(t.b);
                            let no_uf = no_uf_flag || self.le_holds(pk, b, tb, ta, 2);
                            if no_uf {
                                if self.ub_has(UP_KEY | UP2_KEY) && (self.ub_bloom & bloom_bit(ta)) != 0 {
                                    for key in [UP_KEY, UP2_KEY] {
                                        if let Some(uf) = self.ub.get(&(key | ta as u64)) {
                                            let u = self.val_known(*uf);
                                            if u == VNONE || (u & (VPARAM | VFLAG)) != 0 {
                                                continue;
                                            }
                                            let ut = b.insts[u as usize];
                                            if !(ut.op == O_ADD || ut.op == O_ADDO && (ut.aux & OV_SIGNED) == 0) || is_vec(
                                                ut.ty,
                                            ) || ut.ty != t.ty {
                                                continue;
                                            }
                                            let (base_v, kv_opt) = if self.val_known(ut.a) == tb {
                                                (ut.a, int_bits(b, ut.b))
                                            } else if self.val_known(ut.b) == tb {
                                                (ut.b, int_bits(b, ut.a))
                                            } else {
                                                (VNONE, Option::<u64>::None)
                                            };
                                            if base_v == VNONE || kv_opt.is_none() {
                                                continue;
                                            }
                                            let km = kv_opt.unwrap() & m;
                                            let no_ovf = (ut.aux & ARITH_NUW) != 0 || ut.op == O_ADDO && (switch self.cond.get(
                                                &((VFLAG | u) as u64),
                                            ) {
                                                Some(f) => *f == 0,
                                                None => false,
                                            }) || self.room(pk, b, tb, 2) >= km || self.lbound(pk, b, u, 1).is_some_and(
                                                |lu| lu >= km,
                                            );
                                            if !no_ovf {
                                                continue;
                                            }
                                            let strict = self.below(ta, u) || self.below(ta, *uf);
                                            if strict && km >= 1 {
                                                let cand = km - 1;
                                                if r.is_none() || cand < r.unwrap() {
                                                    r = Some(cand);
                                                }
                                            } else if !strict {
                                                if r.is_none() || km < r.unwrap() {
                                                    r = Some(km);
                                                }
                                            }
                                        }
                                    }
                                }
                                if let Some(ua) = self.ubound(pk, b, ta, depth - 1) {
                                    let lb = self.lbound(pk, b, tb, depth - 1).unwrap_or(0);
                                    if ua >= lb {
                                        let cand = ua - lb;
                                        if r.is_none() || cand < r.unwrap() {
                                            r = Some(cand);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            },
            ir::O_NEG => {
                if !is_vec(t.ty) && t.ty != T_I128 && self.ubound(pk, b, t.a, depth - 1) == Some(0u64) {
                    r = Some(0);
                }
            },
            ir::O_XOR | ir::O_OR => {
                if !is_vec(t.ty) && t.ty != T_I128 {
                    let x = self.ubound(pk, b, t.a, depth - 1);
                    let y = self.ubound(pk, b, t.b, depth - 1);
                    if x.is_some() && y.is_some() {
                        let (xv, yv) = (x.unwrap(), y.unwrap());
                        let kb = int_bits(b, t.b);
                        if t.op == O_XOR && kb.is_some() {
                            let kv = kb.unwrap() & m;
                            if (kv & kv.wrapping_add(1)) == 0 && xv <= kv {
                                let lo = self.lbound(pk, b, t.a, depth - 1).unwrap_or(0);
                                if lo <= kv {
                                    r = Some(kv - lo);
                                }
                            }
                        }
                        if r.is_none() {
                            let u = xv | yv;
                            r = Some(
                                if u == 0 {
                                    0
                                } else {
                                    u64::MAX >> u.leading_zeros() as u64 & m
                                },
                            );
                        }
                    }
                }
            },
            ir::O_ICMP => {
                if !is_vec(t.ty) {
                    r = Some(1);
                }
            },
            ir::O_ZEXT => {
                let x = self.ubound(pk, b, t.a, depth - 1);
                r = if x.is_some() {
                    x
                } else {
                    Some(width_mask(b.type_of(t.a), pk.ptr_bytes))
                };
            },
            ir::O_SEXT => {
                let x = self.ubound(pk, b, t.a, depth - 1);
                if x.is_some() && x.unwrap() >> (type_bits(b.type_of(t.a), pk.ptr_bytes) - 1) as u64 == 0 {
                    r = x;
                }
            },
            ir::O_TRUNC => {
                let x = self.ubound(pk, b, t.a, depth - 1);
                r = if x.is_some() && x.unwrap() <= m {
                    x
                } else {
                    Some(m)
                };
            },
            ir::O_CLZ | ir::O_CTZ => {
                if !is_vec(t.ty) && t.ty != T_I128 {
                    let w = type_bits(t.ty, pk.ptr_bytes) as u64;
                    let lo = self.lbound(pk, b, t.a, depth - 1);
                    r = Some(
                        if lo.is_none() || lo.unwrap() == 0 {
                            w
                        } else if t.op == O_CTZ {
                            w - 1
                        } else {
                            lo.unwrap().leading_zeros() as u64 - (64 - w)
                        },
                    );
                }
            },
            ir::O_SELECT => {
                if !is_vec(t.ty) && t.ty != T_I128 {
                    let x = self.ubound(pk, b, t.b, depth - 1);
                    let y = self.ubound(pk, b, t.c, depth - 1);
                    let (u0, w0, neg) = Opt::as_ult(b, self.val_known(t.a));
                    let (u, w) = (self.val_known(u0), self.val_known(w0));
                    let (tb, tc) = (self.val_known(t.b), self.val_known(t.c));
                    let umin = u != VNONE && (u == tb && w == tc && !neg || u == tc && w == tb && neg);
                    if x.is_some() && y.is_some() {
                        r = Some(ast::pick(umin, x.unwrap().min(y.unwrap()), x.unwrap().max(y.unwrap())));
                    } else if umin {
                        r = ast::pick(x.is_some(), x, y);
                    }
                }
            },
            _ => {},
        }
        return r;
    }

    // Rewrites instruction `i` in place using proved signed/unsigned bounds from scoped `ub`/`rel`.
    // Strength-reduces masked `O_SUB` to `O_XOR`, collapses in-range `O_UREM`/`O_UDIV`/`O_LSHR`/
    // `O_AND`, lowers non-negative `O_SDIV`/`O_SREM`/`O_ASHR`/`O_SEXT` to unsigned forms, and folds
    // `O_ICMP` when operand intervals or offset orderings decide the predicate.
    // Returns a replacement `Value` for identity folds (`VNONE` when mutated in place or unchanged).
    pub(module) fn range_fold(self: &mut Self, pk: &Package, b: &mut Body, i: u32) Value {
        let t = b.insts[i as usize];
        if is_vec(t.ty) || t.ty == T_I128 {
            return VNONE;
        }
        if t.op == O_SUB {
            let k = int_bits(b, t.a);
            let m = width_mask(t.ty, pk.ptr_bytes);
            let kv = k.unwrap_or(1) & m;
            if k.is_some() && (kv & kv.wrapping_add(1)) == 0 {
                let x = self.ubound(pk, b, t.b, UB_DEPTH);
                if kv == m || x.is_some() && x.unwrap() <= kv {
                    b.insts[i as usize] = Inst { op: O_XOR, ty: t.ty, aux: 0, a: t.b, b: t.a, c: VNONE };
                }
            }
            return VNONE;
        }
        if t.op == O_UREM || t.op == O_UDIV || t.op == O_LSHR || t.op == O_AND {
            let k = int_bits(b, t.b);
            if k.is_none() {
                return VNONE;
            }
            let m = width_mask(t.ty, pk.ptr_bytes);
            let c = k.unwrap() & m;
            let x = self.ubound(pk, b, t.a, UB_DEPTH);
            if x.is_none() {
                return VNONE;
            }
            let hi = x.unwrap();
            if (t.op == O_UREM || t.op == O_UDIV) && c != 0 && hi < c {
                if t.op == O_UREM {
                    return t.a;
                }
                b.insts[i as usize] = iconst(t.ty, 0);
                return VNONE;
            }
            if t.op == O_LSHR && c < type_bits(t.ty, pk.ptr_bytes) as u64 && hi >> c == 0 {
                b.insts[i as usize] = iconst(t.ty, 0);
                return VNONE;
            }
            if t.op == O_AND {
                let cover = if hi == 0 {
                    0u64
                } else {
                    ~0u64 >> hi.leading_zeros() as u64
                };
                if (c & cover) == 0 {
                    b.insts[i as usize] = iconst(t.ty, 0);
                    return VNONE;
                }
                if (c & cover) == cover {
                    return t.a;
                }
            }
            return VNONE;
        }
        if t.op == O_SDIV || t.op == O_SREM {
            let m = width_mask(t.ty, pk.ptr_bytes);
            let half = m >> 1;
            let a_ub = self.ubound(pk, b, t.a, UB_DEPTH);
            if a_ub.is_some() && a_ub.unwrap() <= half {
                let b_ub = self.ubound(pk, b, t.b, UB_DEPTH);
                if b_ub.is_some() && b_ub.unwrap() <= half {
                    let uop = ast::pick(t.op == O_SDIV, O_UDIV, O_UREM);
                    b.insts[i as usize] = Inst {
                        op: uop,
                        ty: t.ty,
                        aux: ast::pick(uop == O_UDIV, t.aux, 0u16),
                        a: t.a,
                        b: t.b,
                        c: VNONE,
                    };
                    let k = int_bits(b, t.b);
                    if k.is_some() {
                        let c = k.unwrap() & m;
                        if c != 0 && a_ub.unwrap() < c {
                            if uop == O_UREM {
                                return t.a;
                            }
                            b.insts[i as usize] = iconst(t.ty, 0);
                        }
                    }
                    return VNONE;
                }
            }
            let k = int_bits(b, t.b);
            if k.is_some() && (k.unwrap() & m) == m && !self.no_srange(b, t.a, UB_DEPTH) {
                if let Some(sr) = self.srange(pk, b, t.a, UB_DEPTH) {
                    let tmin = -((m >> 1) as i64) - 1;
                    if sr.0 > tmin {
                        b.insts[i as usize] = if t.op == O_SDIV {
                            Inst { op: O_NEG, ty: t.ty, aux: 0, a: t.a, b: VNONE, c: VNONE }
                        } else {
                            iconst(t.ty, 0)
                        };
                    }
                }
            }
            return VNONE;
        }
        if t.op == O_ASHR {
            let m = width_mask(t.ty, pk.ptr_bytes);
            if let Some(hi) = self.ubound(pk, b, t.a, 2) {
                if hi <= m >> 1 {
                    let k = int_bits(b, t.b);
                    if k.is_some() && (k.unwrap() & m) < type_bits(t.ty, pk.ptr_bytes) as u64 && hi >> (k.unwrap() & m) == 0 {
                        b.insts[i as usize] = iconst(t.ty, 0);
                    } else {
                        b.insts[i as usize] = Inst { op: O_LSHR, ty: t.ty, aux: 0, a: t.a, b: t.b, c: VNONE };
                    }
                }
            }
            return VNONE;
        }
        if t.op == O_SEXT && is_int(t.ty) {
            let ft = b.type_of(t.a);
            if is_int(ft) && ft != T_I128 && ft != T_PTR {
                let try_ub = self.ub_has(UB_PLAIN_KEY | NN_KEY | UP_KEY | UP2_KEY | SLO_KEY | SHI_KEY | SHV_KEY) || b.ranges.len() != 0 || b.field_ranges.len() != 0 && (self.efload_dirty.len() != 0 || self.frz.len() != 0) || (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE && {
                    let aop = b.insts[t.a as usize].op;
                    aop == O_AND || aop == O_LSHR || aop == O_ZEXT || aop == O_UREM || aop == O_UDIV || aop == O_LOAD || aop == O_ICMP || aop == O_FCMP || aop == O_CALL || aop == O_SELECT || aop >= O_CLZ && aop <= O_POPCNT
                };
                if try_ub {
                    let fm = width_mask(ft, pk.ptr_bytes);
                    if let Some(hi) = self.ubound(pk, b, t.a, 2) {
                        if hi <= fm >> 1 {
                            b.insts[i as usize] = Inst { op: O_ZEXT, ty: t.ty, aux: 0, a: t.a, b: VNONE, c: VNONE };
                        }
                    }
                }
            }
            return VNONE;
        }
        // Fold integer comparisons via signed intervals, unsigned bounds, and offset orderings.
        if t.op == O_ICMP && t.aux <= C_UGE {
            let k = int_bits(b, t.b);
            let at = b.type_of(t.a);
            if is_vec(at) || at == T_I128 {
                return VNONE;
            }
            if k.is_none() {
                let c = t.aux;
                if c <= C_NE && !self.ub_has(LB_KEY | SLO_KEY | SHI_KEY | SHV_KEY | UB_PLAIN_KEY) && b.ranges.len() == 0 {
                    return VNONE;
                }
                let d1: u32 = 1;
                if (c <= C_NE || c >= C_SLT && c <= C_SGE) && !self.no_srange(b, t.a, d1) && !self.no_srange(b, t.b, d1) {
                    if let Some((al, ah)) = self.srange(pk, b, t.a, d1) {
                        if let Some((bl, bh)) = self.srange(pk, b, t.b, d1) {
                            let yes = c == C_NE && (ah < bl || al > bh) || c == C_SLT && ah < bl || c == C_SLE && ah <= bl || c == C_SGT && al > bh || c == C_SGE && al >= bh;
                            let no = c == C_EQ && (ah < bl || al > bh) || c == C_SLT && al >= bh || c == C_SLE && al > bh || c == C_SGT && ah <= bl || c == C_SGE && ah < bl;
                            if yes || no {
                                b.insts[i as usize] = iconst(t.ty, yes as u64);
                                return VNONE;
                            }
                        }
                    }
                }
                if c <= C_NE || c >= C_ULT && c <= C_UGE {
                    let mut ab = false;
                    let mut ale = false;
                    if self.may_lbound_pos(b, t.b) {
                        if let Some(lbv) = self.lbound(pk, b, t.b, d1) {
                            if lbv > 0 {
                                if let Some(uav) = self.ubound(pk, b, t.a, 2) {
                                    ab = uav < lbv;
                                    ale = uav <= lbv;
                                }
                            }
                        }
                    }
                    let mut ba = false;
                    let mut age = false;
                    if !ab && !ale && self.may_lbound_pos(b, t.a) {
                        if let Some(lav) = self.lbound(pk, b, t.a, d1) {
                            if lav > 0 {
                                if let Some(ubv) = self.ubound(pk, b, t.b, 2) {
                                    ba = lav > ubv;
                                    age = lav >= ubv;
                                }
                            }
                        }
                    }
                    let yes = c == C_NE && (ab || ba) || c == C_ULT && ab || c == C_ULE && ale || c == C_UGT && ba || c == C_UGE && age;
                    let no = c == C_EQ && (ab || ba) || c == C_ULT && age || c == C_ULE && ba || c == C_UGT && ale || c == C_UGE && ab;
                    if yes || no {
                        b.insts[i as usize] = iconst(t.ty, yes as u64);
                        return VNONE;
                    }
                    if self.ub_has(LB_KEY | NZ_KEY | UP_KEY | UP2_KEY | UB_PLAIN_KEY | ROOM_KEY | WIN_LIM_KEY) || b.ranges.len() != 0 {
                        if c == C_ULT || c == C_UGE {
                            if let Some(lt) = self.offset_order(pk, b, t.a, t.b) {
                                b.insts[i as usize] = iconst(t.ty, (lt == (c == C_ULT)) as u64);
                                return VNONE;
                            }
                        } else if c == C_UGT || c == C_ULE {
                            if let Some(gt) = self.offset_order(pk, b, t.b, t.a) {
                                b.insts[i as usize] = iconst(t.ty, (gt == (c == C_UGT)) as u64);
                                return VNONE;
                            }
                        } else if c == C_EQ || c == C_NE {
                            if self.offset_order(pk, b, t.a, t.b) == Some(true) || self.offset_order(pk, b, t.b, t.a) == Some(
                                true,
                            ) {
                                b.insts[i as usize] = iconst(t.ty, (c == C_NE) as u64);
                                return VNONE;
                            }
                        }
                        if let Some(wr) = self.window_cmp(pk, b, c, t.a, t.b) {
                            b.insts[i as usize] = iconst(t.ty, wr as u64);
                            return VNONE;
                        }
                    }
                }
                return VNONE;
            }
            // Compare against a constant RHS using signed range, unsigned bounds, or 0/1 normalization.
            if t.aux >= C_SLT && t.aux <= C_SGE && !self.no_srange(b, t.a, UB_DEPTH) {
                if let Some((lo, hi)) = self.srange(pk, b, t.a, UB_DEPTH) {
                    let kv = sign_extend(k.unwrap(), type_bits(at, pk.ptr_bytes));
                    let c = t.aux;
                    let yes = c == C_SLT && hi < kv || c == C_SLE && hi <= kv || c == C_SGT && lo > kv || c == C_SGE && lo >= kv;
                    let no = c == C_SLT && lo >= kv || c == C_SLE && lo > kv || c == C_SGT && hi <= kv || c == C_SGE && hi < kv;
                    if yes || no {
                        b.insts[i as usize] = iconst(t.ty, yes as u64);
                        return VNONE;
                    }
                }
            }
            let x = self.ubound(pk, b, t.a, UB_DEPTH);
            let m = width_mask(at, pk.ptr_bytes);
            let kv = k.unwrap() & m;
            let mut c = t.aux;
            let mut r = Option::<u64>::None;
            if x.is_some() {
                let hi = x.unwrap();
                if c >= C_SLT && c <= C_SGE {
                    if hi > m >> 1 {
                        return VNONE;
                    }
                    if kv > m >> 1 {
                        b.insts[i as usize] = iconst(t.ty, (c == C_SGT || c == C_SGE) as u64);
                        return VNONE;
                    }
                    c += C_ULT - C_SLT;
                }
                r = if c <= C_NE {
                    if kv > hi {
                        Some((c == C_NE) as u64)
                    } else {
                        None
                    }
                } else if c == C_ULT || c == C_UGE {
                    if hi < kv {
                        Some((c == C_ULT) as u64)
                    } else {
                        None
                    }
                } else if hi <= kv {
                    Some((c == C_ULE) as u64)
                } else {
                    None
                };
            }
            if r.is_none() && (c <= C_NE || c >= C_ULT && c <= C_UGE) {
                if let Some(lv) = self.lbound(pk, b, t.a, UB_DEPTH) {
                    r = if c <= C_NE {
                        if kv < lv {
                            Some((c == C_NE) as u64)
                        } else {
                            None
                        }
                    } else if c == C_ULT || c == C_UGE {
                        if lv >= kv {
                            Some((c == C_UGE) as u64)
                        } else {
                            None
                        }
                    } else if lv > kv {
                        Some((c == C_UGT) as u64)
                    } else {
                        None
                    };
                }
            }
            if r.is_some() {
                b.insts[i as usize] = iconst(t.ty, r.unwrap());
                return VNONE;
            }
            if x == Some(1u64) && at != T_I128 {
                let mut ncond: u16 = 0xFFFF;
                if (c == C_EQ || c == C_NE) && kv == 1 {
                    ncond = ast::pick(c == C_EQ, C_NE, C_EQ);
                } else if (c == C_ULT || c == C_UGE) && kv == 1 {
                    ncond = ast::pick(c == C_ULT, C_EQ, C_NE);
                } else if (c == C_ULE || c == C_UGT) && kv == 0 {
                    ncond = ast::pick(c == C_ULE, C_EQ, C_NE);
                }
                if ncond != 0xFFFF {
                    let b0 = b.blocks[0];
                    let lim0 = (b0.start + b0.len).min(b.insts.len() as u32);
                    let mut z = VNONE;
                    for q in b0.start..lim0 {
                        let qi = b.insts[q as usize];
                        if qi.op == O_ICONST && qi.ty == at && qi.a == 0 && qi.b == 0 {
                            z = q;
                            break;
                        }
                    }
                    if z != VNONE {
                        b.insts[i as usize] = Inst { op: O_ICMP, ty: t.ty, aux: ncond, a: t.a, b: z, c: VNONE };
                    }
                }
            }
        }
        return VNONE;
    }

    pub(module) fn at_most_of(self: &Self, pk: &Package, b: &Body, v: Value) (Value, bool) {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return (VNONE, false);
        }
        let t = b.insts[v as usize];
        if is_vec(t.ty) || t.ty == T_I128 || (t.a & VFLAG) != 0 {
            return (VNONE, false);
        }
        let m = width_mask(t.ty, pk.ptr_bytes);
        if t.op == O_SUB {
            let k = int_bits(b, t.b);
            if k.is_some() {
                let kv = k.unwrap() & m;
                let lo = self.lbound(pk, b, t.a, UB_DEPTH);
                return ast::pick(lo.is_some() && lo.unwrap() >= kv, (t.a, kv != 0), (VNONE, false));
            }
            let ge = switch self.rel.get(&rel_key(t.a, t.b)) {
                Some(r) => *r == 0,
                None => false,
            };
            return ast::pick(ge, (t.a, false), (VNONE, false));
        }
        if t.op == O_LSHR || t.op == O_UDIV {
            let k = int_bits(b, t.b);
            return ast::pick(k.is_some() && (k.unwrap() & m) != 0, (t.a, false), (VNONE, false));
        }
        return ast::pick(t.op == O_AND, (t.a, false), (VNONE, false));
    }

    // Matches unsigned scaled affine form `k * i + d` (including `i << s`, `k * i`, and `+ d`
    // with `k >= 2`, `0 <= d <= m`). Returns `(i, k, d)` or `(VNONE, 0, 0)`.
    pub(module) const fn scaled_affine(self: &Self, pk: &Package, b: &Body, v0: Value) (Value, u64, u64) {
        let none = (VNONE, 0u64, 0u64);
        let mut v = self.val_known(v0);
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return none;
        }
        let t0 = b.insts[v as usize];
        if is_vec(t0.ty) || t0.ty == T_I128 || !is_int(t0.ty) {
            return none;
        }
        let w = type_bits(t0.ty, pk.ptr_bytes) as u64;
        let m = mask_of(w as u32);
        let mut d: u64 = 0;
        if t0.op == O_ADD || t0.op == O_ADDO && (t0.aux & OV_SIGNED) == 0 {
            if let Some(kb) = int_bits(b, t0.b) {
                d = kb & m;
                v = self.val_known(t0.a);
            } else if let Some(ka) = int_bits(b, t0.a) {
                d = ka & m;
                v = self.val_known(t0.b);
            } else {
                return none;
            }
            if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
                return none;
            }
        }
        let t = b.insts[v as usize];
        if t.ty != t0.ty {
            return none;
        }
        if t.op == O_SHL {
            let sv = int_bits(b, t.b);
            if sv.is_none() || sv.unwrap() == 0 || sv.unwrap() >= w || (t.a & VFLAG) != 0 {
                return none;
            }
            return (self.val_known(t.a), 1u64 << sv.unwrap(), d);
        }
        if t.op == O_MUL || t.op == O_MULO && (t.aux & OV_SIGNED) == 0 {
            if let Some(kb) = int_bits(b, t.b) {
                let k = kb & m;
                if k >= 2 && (t.a & VFLAG) == 0 {
                    return (self.val_known(t.a), k, d);
                }
            } else if let Some(ka) = int_bits(b, t.a) {
                let k = ka & m;
                if k >= 2 && (t.b & VFLAG) == 0 {
                    return (self.val_known(t.b), k, d);
                }
            }
        }
        return none;
    }

    // Matches strength-reduced unsigned division `n / k` lowered via `O_MULHU` (with or
    // without Granlund-Montgomery add-back and right shift), returning `n` when the
    // computed value is proved `<= floor(n / k)` for all `w`-bit unsigned `n`.
    const fn mulhu_div_base(self: &Self, b: &Body, f: Value, w: u64, m: u64, k: u64) Value {
        if f == VNONE || (f & (VPARAM | VFLAG)) != 0 || w == 0 || w > 64 || k < 2 {
            return VNONE;
        }
        let mut q = f;
        let mut sh: u64 = 0;
        let ft = b.insts[q as usize];
        if ft.op == O_LSHR {
            let sv = int_bits(b, ft.b);
            if sv.is_none() || (sv.unwrap() & m) >= w {
                return VNONE;
            }
            sh = sv.unwrap() & m;
            q = self.val_known(ft.a);
            if q == VNONE || (q & (VPARAM | VFLAG)) != 0 {
                return VNONE;
            }
        }
        let mut add = false;
        let mut h = q;
        let mut expected_n = VNONE;
        let qt = b.insts[q as usize];
        if qt.op == O_ADD {
            for side in 0..2u32 {
                let half_v = self.val_known(ast::pick(side == 0, qt.a, qt.b));
                let hv = self.val_known(ast::pick(side == 0, qt.b, qt.a));
                if half_v == VNONE || (half_v & (VPARAM | VFLAG)) != 0 || hv == VNONE || (hv & (VPARAM | VFLAG)) != 0 {
                    continue;
                }
                let ht = b.insts[half_v as usize];
                if ht.op != O_LSHR {
                    continue;
                }
                let one = int_bits(b, ht.b);
                if one.is_none() || (one.unwrap() & m) != 1 {
                    continue;
                }
                let diff_v = self.val_known(ht.a);
                if diff_v == VNONE || (diff_v & (VPARAM | VFLAG)) != 0 {
                    continue;
                }
                let dt = b.insts[diff_v as usize];
                if dt.op == O_SUB && self.val_known(dt.b) == hv {
                    add = true;
                    h = hv;
                    expected_n = self.val_known(dt.a);
                    break;
                }
            }
            if !add {
                return VNONE;
            }
        }
        let mt = b.insts[h as usize];
        if mt.op != O_MULHU || mt.ty != ft.ty {
            return VNONE;
        }
        let mut n = VNONE;
        let mut magic: u64 = 0;
        if let Some(kb) = int_bits(b, mt.b) {
            n = self.val_known(mt.a);
            magic = kb & m;
        } else if let Some(ka) = int_bits(b, mt.a) {
            n = self.val_known(mt.b);
            magic = ka & m;
        } else {
            return VNONE;
        }
        if n == VNONE || (n & VFLAG) != 0 || add && n != expected_n {
            return VNONE;
        }
        let eff_sh = sh + if add {
            1u64
        } else {
            0u64
        };
        if w + eff_sh >= 128 {
            return VNONE;
        }
        let eff_magic: u128 = if add {
            1u128 << w as usize
        } else {
            0u128
        } + magic;
        let k128 = k as u128;
        let max128: u128 = ~0u128;
        if eff_magic == 0 || k128 > max128 / eff_magic {
            return VNONE;
        }
        let p2: u128 = 1u128 << (w + eff_sh) as usize;
        let km = k128 * eff_magic;
        if km <= p2 {
            return n;
        }
        let r_term = (k - 1) as u128 * eff_magic;
        if r_term >= p2 {
            return VNONE;
        }
        let rem = p2 - r_term;
        let q_max = (m / k) as u128;
        let diff = km - p2;
        if q_max == 0 || diff <= (rem - 1) / q_max {
            return n;
        }
        return VNONE;
    }

    // Proves `i < len / k` (or `i <= len / k` when `strict == false`) for some `len` with
    // `y == VNONE || len <= y`, using `i`'s upper bounds or `self.pure` lookup for `y / k`.
    pub(module) fn div_bound_le(self: &Self, pk: &Package, b: &Body, i0: Value, k: u64, y0: Value, strict: bool) bool {
        let i = self.val_known(i0);
        let y = ast::pick(y0 == VNONE, VNONE, self.val_known(y0));
        if i == VNONE || (i & VFLAG) != 0 || k < 2 {
            return false;
        }
        let ty = b.type_of(i);
        if is_vec(ty) || ty == T_I128 || !is_int(ty) {
            return false;
        }
        let w = type_bits(ty, pk.ptr_bytes) as u64;
        let m = mask_of(w as u32);
        let pow2 = (k & k - 1) == 0;
        let sh = k.trailing_zeros() as u64;
        if self.ub_has(UP_KEY | UP2_KEY) && (self.ub_bloom & bloom_bit(i)) != 0 {
            for key in [UP_KEY, UP2_KEY] {
                if let Some(fp) = self.ub.get(&(key | i as u64)) {
                    let f = self.val_known(*fp);
                    if f == VNONE || (f & (VPARAM | VFLAG)) != 0 {
                        continue;
                    }
                    if strict && !self.below(i, f) && !self.below(i, *fp) {
                        continue;
                    }
                    let ft = b.insts[f as usize];
                    let mut len = VNONE;
                    if ft.ty == ty {
                        if pow2 && sh > 0 && sh < w && ft.op == O_LSHR {
                            if let Some(sv) = int_bits(b, ft.b) {
                                let s = sv & m;
                                if s >= sh && s < w {
                                    len = self.val_known(ft.a);
                                }
                            }
                        } else if ft.op == O_UDIV {
                            if let Some(dv) = int_bits(b, ft.b) {
                                if (dv & m) >= k {
                                    len = self.val_known(ft.a);
                                }
                            }
                        }
                        if len == VNONE {
                            len = self.mulhu_div_base(b, f, w, m, k);
                        }
                    }
                    if len != VNONE && (y == VNONE || len == y || self.known_le(len, y) || self.le_holds(
                        pk,
                        b,
                        len,
                        y,
                        2,
                    )) {
                        return true;
                    }
                }
            }
        }
        if y == VNONE {
            return false;
        }
        if pow2 && sh > 0 && sh < w {
            let sc = self.known_const(b, ty, sh);
            if sc != NONE {
                let q = Inst { op: O_LSHR, ty: ty, aux: 0, a: y, b: sc, c: VNONE };
                if let Some(z) = self.pure.get(&value_hash(b, q)) {
                    if same_value(b, b.insts[(*z) as usize], q) && if strict {
                        self.below(i, *z)
                    } else {
                        self.known_le(i, *z)
                    } {
                        return true;
                    }
                }
            }
        }
        let kc = self.known_const(b, ty, k);
        if kc != NONE {
            let q = Inst { op: O_UDIV, ty: ty, aux: 0, a: y, b: kc, c: VNONE };
            if let Some(z) = self.pure.get(&value_hash(b, q)) {
                if same_value(b, b.insts[(*z) as usize], q) && if strict {
                    self.below(i, *z)
                } else {
                    self.known_le(i, *z)
                } {
                    return true;
                }
            }
        }
        return false;
    }

    pub(module) fn product_no_ovf(self: &Self, pk: &Package, b: &Body, w: Value, h: Value) bool {
        if w == VNONE || h == VNONE || (w & VFLAG) != 0 || (h & VFLAG) != 0 {
            return false;
        }
        let ty = b.type_of(w);
        if b.type_of(h) != ty || is_vec(ty) || ty == T_I128 {
            return false;
        }
        let m = width_mask(ty, pk.ptr_bytes);
        for side in 0..2u32 {
            let t = Inst {
                op: O_MUL,
                ty: ty,
                aux: 0,
                a: ast::pick(side == 0, w, h),
                b: ast::pick(side == 0, h, w),
                c: VNONE,
            };
            let z = switch self.pure.get(&value_hash(b, t)) {
                Some(v) => *v,
                None => NONE,
            };
            if z == NONE || !same_value(b, as_plain(b.insts[z as usize]), t) {
                continue;
            }
            let u = b.insts[z as usize];
            if u.op == O_MULO {
                let clear = switch self.cond.get(&((VFLAG | z) as u64)) {
                    Some(f) => *f == 0,
                    None => false,
                };
                if (u.aux & OV_SIGNED) == 0 && clear {
                    return true;
                }
            } else if (u.aux & ARITH_NUW) != 0 {
                return true;
            }
        }
        let x = self.ubound(pk, b, w, UB_DEPTH);
        let v = self.ubound(pk, b, h, UB_DEPTH);
        return x.is_some() && v.is_some() && (x.unwrap() == 0 || v.unwrap() <= m / x.unwrap());
    }

    pub(module) fn sum_no_ovf(self: &Self, pk: &Package, b: &Body, w: Value, h: Value) bool {
        if w == VNONE || h == VNONE || (w & VFLAG) != 0 || (h & VFLAG) != 0 {
            return false;
        }
        let ty = b.type_of(w);
        if b.type_of(h) != ty || is_vec(ty) || ty == T_I128 {
            return false;
        }
        let m = width_mask(ty, pk.ptr_bytes);
        for side in 0..2u32 {
            let t = Inst {
                op: O_ADD,
                ty: ty,
                aux: 0,
                a: ast::pick(side == 0, w, h),
                b: ast::pick(side == 0, h, w),
                c: VNONE,
            };
            let z = switch self.pure.get(&value_hash(b, t)) {
                Some(v) => *v,
                None => NONE,
            };
            if z == NONE || !same_value(b, as_plain(b.insts[z as usize]), t) {
                continue;
            }
            let u = b.insts[z as usize];
            if u.op == O_ADDO {
                let clear = switch self.cond.get(&((VFLAG | z) as u64)) {
                    Some(f) => *f == 0,
                    None => false,
                };
                if (u.aux & OV_SIGNED) == 0 && clear {
                    return true;
                }
            } else if (u.aux & ARITH_NUW) != 0 {
                return true;
            }
        }
        let x = self.ubound(pk, b, w, UB_DEPTH);
        let v = self.ubound(pk, b, h, UB_DEPTH);
        return x.is_some() && v.is_some() && x.unwrap() <= m - v.unwrap();
    }

    pub(module) fn lt_holds(self: &Self, pk: &Package, b: &Body, u0: Value, y0: Value, depth: u32) bool {
        let u = self.val_known(u0);
        let y = self.val_known(y0);
        if u == VNONE || y == VNONE || (u & VFLAG) != 0 || (y & VFLAG) != 0 {
            return false;
        }
        if self.below(u, y) {
            return true;
        }
        if self.ub_has(UP_KEY | UP2_KEY) && (self.ub_bloom & bloom_bit(u)) != 0 {
            for key in [UP_KEY, UP2_KEY] {
                if let Some(fp) = self.ub.get(&(key | u as u64)) {
                    let f = self.val_known(*fp);
                    if f == u || f == VNONE || (f & VFLAG) != 0 {
                        continue;
                    }
                    if (self.below(u, f) || self.below(u, *fp)) && self.le_holds(pk, b, f, y, depth) {
                        return true;
                    }
                    if self.below(f, y) {
                        return true;
                    }
                }
            }
        }
        if self.ub_has(WIN_LIM_KEY | UP_KEY | UP2_KEY) {
            let ty = b.type_of(u);
            if ty == b.type_of(y) && is_int(ty) && !is_vec(ty) && ty != T_I128 {
                let (ubase, uc) = self.split_add_const(b, u, width_mask(ty, pk.ptr_bytes));
                if self.window_gap(pk, b, ubase, y) > uc {
                    return true;
                }
            }
        }
        return self.offset_order(pk, b, u, y) == Some(true);
    }

    // Splits `v = base + c` (`O_ADD` or unsigned `O_ADDO`, `1 <= c <= m >> 1`) without requiring
    // `v` itself to be proven non-overflowing; callers prove non-overflow from a window/room fact.
    const fn split_add_const(self: &Self, b: &Body, v0: Value, m: u64) (Value, u64) {
        let v = self.val_known(v0);
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return (v, 0);
        }
        let t = b.insts[v as usize];
        if t.op != O_ADD && !(t.op == O_ADDO && (t.aux & OV_SIGNED) == 0) {
            return (v, 0);
        }
        let half = m >> 1;
        if let Some(kb) = int_bits(b, t.b) {
            let k = kb & m;
            if k >= 1 && k <= half && (t.a & VFLAG) == 0 && int_bits(b, t.a).is_none() {
                return (self.val_known(t.a), k);
            }
        } else if let Some(ka) = int_bits(b, t.a) {
            let k = ka & m;
            if k >= 1 && k <= half && (t.b & VFLAG) == 0 && int_bits(b, t.b).is_none() {
                return (self.val_known(t.b), k);
            }
        }
        return (v, 0);
    }

    // Returns the largest proven `gap` with `pos + gap <= lim` (exact unsigned, no overflow).
    // When `lim0 == VNONE`, returns the largest proven window gap against any limit (headroom).
    fn window_gap(self: &Self, pk: &Package, b: &Body, pos0: Value, lim0: Value) u64 {
        let pos = self.val_known(pos0);
        let any_lim = lim0 == VNONE;
        let lim = ast::pick(any_lim, VNONE, self.val_known(lim0));
        if pos == VNONE || (pos & VFLAG) != 0 || !any_lim && (lim == VNONE || (lim & VFLAG) != 0 || pos == lim) {
            return 0;
        }
        let ty = b.type_of(pos);
        if !is_int(ty) || is_vec(ty) || ty == T_I128 || !any_lim && ty != b.type_of(lim) {
            return 0;
        }
        let m = width_mask(ty, pk.ptr_bytes);
        let half = m >> 1;
        let mut best: u64 = 0;
        if self.ub_has(WIN_GAP_KEY) {
            let mut match1 = any_lim;
            if !match1 && self.ub_has(WIN_LIM_KEY) {
                if let Some(wl0) = self.ub.get(&(WIN_LIM_KEY | pos as u64)) {
                    let wl = self.val_known(*wl0);
                    match1 = wl == lim || self.known_eq(wl, lim) || self.known_le(wl, lim);
                }
            }
            if match1 {
                if let Some(wg) = self.ub.get(&(WIN_GAP_KEY | pos as u64)) {
                    if *wg > best {
                        best = *wg;
                    }
                }
            }
        }
        if self.ub_has(WIN2_GAP_KEY) {
            let mut match2 = any_lim;
            if !match2 && self.ub_has(WIN2_LIM_KEY) {
                if let Some(wl0) = self.ub.get(&(WIN2_LIM_KEY | pos as u64)) {
                    let wl = self.val_known(*wl0);
                    match2 = wl == lim || self.known_eq(wl, lim) || self.known_le(wl, lim);
                }
            }
            if match2 {
                if let Some(wg) = self.ub.get(&(WIN2_GAP_KEY | pos as u64)) {
                    if *wg > best {
                        best = *wg;
                    }
                }
            }
        }
        if self.ub_has(UP_KEY | UP2_KEY) && (self.ub_bloom & bloom_bit(pos)) != 0 {
            for key in [UP_KEY, UP2_KEY] {
                if let Some(fp) = self.ub.get(&(key | pos as u64)) {
                    let f = self.val_known(*fp);
                    if f == pos || f == VNONE || (f & (VPARAM | VFLAG)) != 0 || b.type_of(f) != ty {
                        continue;
                    }
                    let strict = self.below(pos, f) || self.below(pos, *fp);
                    let (slim, k_sub) = self.select_sub_window(pk, b, f);
                    if slim != VNONE && (strict || self.lbound(pk, b, f, 1).unwrap_or(0) >= 1) {
                        let g = k_sub + strict as u64;
                        if g > best && (any_lim || slim == lim || self.known_eq(slim, lim) || self.known_le(slim, lim)) {
                            best = g;
                        }
                    } else {
                        let ft = b.insts[f as usize];
                        if ft.ty == ty && (ft.op == O_SUB || ft.op == O_SUBO && (ft.aux & OV_SIGNED) == 0) {
                            if let Some(kb) = int_bits(b, ft.b) {
                                let k = kb & m;
                                let dlim = self.val_known(ft.a);
                                if dlim != VNONE && (dlim & VFLAG) == 0 && int_bits(b, dlim).is_none() && k >= 1 && k <= half && self.sub_no_underflow(
                                    pk,
                                    b,
                                    f,
                                    dlim,
                                    k,
                                    m,
                                ) {
                                    let g = k + strict as u64;
                                    if g > best && (any_lim || dlim == lim || self.known_eq(dlim, lim) || self.known_le(
                                        dlim,
                                        lim,
                                    )) {
                                        best = g;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        return best;
    }

    // Folds unsigned comparisons `(pos + c) cmp lim`, `lim cmp (pos + c)`, and `(pos + c1) cmp (pos + c2)`
    // using proven non-overflowing interior window bounds.
    fn window_cmp(self: &Self, pk: &Package, b: &Body, cmp: u16, a0: Value, b0: Value) Option<bool> {
        let ty = b.type_of(a0);
        if ty != b.type_of(b0) || !is_int(ty) || is_vec(ty) || ty == T_I128 {
            return None;
        }
        let m = width_mask(ty, pk.ptr_bytes);
        let (pa, ca) = self.split_add_const(b, a0, m);
        let (pb, cb) = self.split_add_const(b, b0, m);
        if pa == VNONE || pb == VNONE {
            return None;
        }
        if pa == pb && ca != cb {
            let mx = ca.max(cb);
            let rm = self.room(pk, b, pa, ROOM_DEPTH).max(self.window_gap(pk, b, pa, VNONE));
            if mx <= rm {
                return Some(
                    if cmp == C_ULT {
                        ca < cb
                    } else if cmp == C_ULE {
                        ca <= cb
                    } else if cmp == C_UGT {
                        ca > cb
                    } else if cmp == C_UGE {
                        ca >= cb
                    } else if cmp == C_EQ {
                        false
                    } else {
                        true
                    },
                );
            }
            return None;
        }
        if cb == 0 {
            let w = self.window_gap(pk, b, pa, pb);
            if w > 0 {
                if ca < w {
                    return Some(cmp == C_ULT || cmp == C_ULE || cmp == C_NE);
                }
                if ca == w {
                    if cmp == C_ULE {
                        return Some(true);
                    }
                    if cmp == C_UGT {
                        return Some(false);
                    }
                }
            }
        }
        if ca == 0 {
            let w = self.window_gap(pk, b, pb, pa);
            if w > 0 {
                if cb < w {
                    return Some(cmp == C_UGT || cmp == C_UGE || cmp == C_NE);
                }
                if cb == w {
                    if cmp == C_UGE {
                        return Some(true);
                    }
                    if cmp == C_ULT {
                        return Some(false);
                    }
                }
            }
        }
        return None;
    }

    pub(module) const fn below(self: &Self, x: Value, y: Value) bool {
        return switch self.rel.get(&rel_key(x, y)) {
            Some(r) => *r != 0,
            None => false,
        };
    }

    pub(module) const fn known_eq(self: &Self, x: Value, y: Value) bool {
        return switch self.eqs.get(&eq_key(x, y)) {
            Some(v) => *v != 0,
            None => false,
        };
    }

    pub(module) const fn known_ne(self: &Self, x: Value, y: Value) bool {
        if let Some(v) = self.eqs.get(&eq_key(x, y)) {
            if *v == 0 {
                return true;
            }
        }
        return self.below(x, y) || self.below(y, x);
    }

    pub(module) fn product_le(self: &Self, pk: &Package, b: &Body, w: Value, h: Value, y: Value) bool {
        let ty = b.type_of(w);
        let m = width_mask(ty, pk.ptr_bytes);
        for side in 0..2u32 {
            let t = Inst {
                op: O_MUL,
                ty: ty,
                aux: 0,
                a: ast::pick(side == 0, w, h),
                b: ast::pick(side == 0, h, w),
                c: VNONE,
            };
            let z = switch self.pure.get(&value_hash(b, t)) {
                Some(v) => *v,
                None => NONE,
            };
            if z == NONE || !same_value(b, as_plain(b.insts[z as usize]), t) || !self.known_le(z, y) {
                continue;
            }
            let u = b.insts[z as usize];
            if u.op == O_MULO {
                let clear = switch self.cond.get(&((VFLAG | z) as u64)) {
                    Some(f) => *f == 0,
                    None => false,
                };
                if (u.aux & OV_SIGNED) == 0 && clear {
                    return true;
                }
                continue;
            }
            if (u.aux & ARITH_NUW) != 0 {
                return true;
            }
            let x = self.ubound(pk, b, w, UB_DEPTH);
            let v = self.ubound(pk, b, h, UB_DEPTH);
            if x.is_some() && v.is_some() && (x.unwrap() == 0 || v.unwrap() <= m / x.unwrap()) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn sum_le(self: &Self, pk: &Package, b: &Body, w: Value, h: Value, y: Value) bool {
        if w == VNONE || h == VNONE || (w & VFLAG) != 0 || (h & VFLAG) != 0 {
            return false;
        }
        let ty = b.type_of(w);
        if b.type_of(h) != ty {
            return false;
        }
        let m = width_mask(ty, pk.ptr_bytes);
        for side in 0..2u32 {
            let t = Inst {
                op: O_ADD,
                ty: ty,
                aux: 0,
                a: ast::pick(side == 0, w, h),
                b: ast::pick(side == 0, h, w),
                c: VNONE,
            };
            let z = switch self.pure.get(&value_hash(b, t)) {
                Some(v) => *v,
                None => NONE,
            };
            if z == NONE || !same_value(b, as_plain(b.insts[z as usize]), t) || !self.known_le(z, y) {
                continue;
            }
            let u = b.insts[z as usize];
            if u.op == O_ADDO {
                let clear = switch self.cond.get(&((VFLAG | z) as u64)) {
                    Some(f) => *f == 0,
                    None => false,
                };
                if (u.aux & OV_SIGNED) == 0 && clear {
                    return true;
                }
                continue;
            }
            if (u.aux & ARITH_NUW) != 0 {
                return true;
            }
            let x = self.ubound(pk, b, w, UB_DEPTH);
            let v = self.ubound(pk, b, h, UB_DEPTH);
            if x.is_some() && v.is_some() && x.unwrap() <= m - v.unwrap() {
                return true;
            }
        }
        return false;
    }

    pub(module) const fn known_le(self: &Self, u: Value, y: Value) bool {
        if u == y {
            return true;
        }
        if let Some(r) = self.rel.get(&rel_key(u, y)) {
            if *r != 0 {
                return true;
            }
        }
        if let Some(r) = self.rel.get(&rel_key(y, u)) {
            if *r == 0 {
                return true;
            }
        }
        if self.ub_has(UP_KEY | UP2_KEY) && (self.ub_bloom & bloom_bit(u)) != 0 {
            for key in [UP_KEY, UP2_KEY] {
                if let Some(f) = self.ub.get(&(key | u as u64)) {
                    if *f == y {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    pub(module) fn le_holds(self: &Self, pk: &Package, b: &Body, u0: Value, y0: Value, depth: u32) bool {
        let u = self.val_known(u0);
        let y = self.val_known(y0);
        if u == VNONE || y == VNONE || (u & VFLAG) != 0 || (y & VFLAG) != 0 {
            return false;
        }
        if u == y || self.known_eq(u, y) || self.known_le(u, y) {
            return true;
        }
        if depth == 0 {
            return false;
        }
        let ty = b.type_of(u);
        if ty != b.type_of(y) || is_vec(ty) || ty == T_I128 {
            return false;
        }
        for key in [UP_KEY, UP2_KEY] {
            if let Some(f) = self.ub.get(&(key | u as u64)) {
                if *f != u && (*f & VFLAG) == 0 && self.le_holds(pk, b, *f, y, depth - 1) {
                    return true;
                }
            }
        }
        if (u & VPARAM) == 0 {
            let t = b.insts[u as usize];
            if t.op == O_AND || t.op == O_UREM {
                if self.le_holds(pk, b, t.a, y, depth - 1) || self.le_holds(pk, b, t.b, y, depth - 1) {
                    return true;
                }
            } else if t.op == O_LSHR || t.op == O_UDIV {
                if self.le_holds(pk, b, t.a, y, depth - 1) {
                    return true;
                }
            } else if t.op == O_SELECT {
                let (cu, cw, neg) = Opt::as_ult(b, self.val_known(t.a));
                let (su, sw) = (self.val_known(cu), self.val_known(cw));
                let (tb, tc) = (self.val_known(t.b), self.val_known(t.c));
                let umin = su != VNONE && (su == tb && sw == tc && !neg || su == tc && sw == tb && neg);
                if umin {
                    if self.le_holds(pk, b, tb, y, depth - 1) || self.le_holds(pk, b, tc, y, depth - 1) {
                        return true;
                    }
                } else if self.le_holds(pk, b, tb, y, depth - 1) && self.le_holds(pk, b, tc, y, depth - 1) {
                    return true;
                }
            }
        }
        if (y & VPARAM) == 0 {
            let t = b.insts[y as usize];
            if t.op == O_OR {
                if self.le_holds(pk, b, u, t.a, depth - 1) || self.le_holds(pk, b, u, t.b, depth - 1) {
                    return true;
                }
            } else if t.op == O_SUB || t.op == O_SUBO && (t.aux & OV_SIGNED) == 0 {
                if let Some(cv) = int_bits(b, t.b) {
                    if (cv & width_mask(ty, pk.ptr_bytes)) == 1 {
                        let ta = self.val_known(t.a);
                        if self.below(u, ta) {
                            return true;
                        }
                        for key in [UP_KEY, UP2_KEY] {
                            if let Some(f) = self.ub.get(&(key | u as u64)) {
                                if *f != u && (*f & VFLAG) == 0 && self.below(u, *f) && self.le_holds(
                                    pk,
                                    b,
                                    *f,
                                    ta,
                                    depth - 1,
                                ) {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
        }
        if self.ub_has(WIN_LIM_KEY | UP_KEY | UP2_KEY) {
            let (ubase, uc) = self.split_add_const(b, u, width_mask(ty, pk.ptr_bytes));
            let w = self.window_gap(pk, b, ubase, y);
            if w > 0 && uc <= w {
                return true;
            }
        }
        return false;
    }

    pub(module) fn note_le(self: &mut Self, x: Value, w: Value) {
        let prev = switch self.ub.get(&(UP_KEY | x as u64)) {
            Some(f) => *f,
            None => VNONE,
        };
        if prev == w {
            return;
        }
        if prev != VNONE {
            self.enter(LOG_UB, UP2_KEY | x as u64, prev);
        }
        self.enter(LOG_UB, UP_KEY | x as u64, w);
    }

    @noinline
    fn upper_parts(self: &mut Self, pk: &Package, b: &Body, x: Value, y: Value, depth: u32) {
        if depth == 0 || (y & VFLAG) != 0 || y == VNONE {
            return;
        }
        let mut ups: [Value; 4] = [VNONE; 4];
        let mut nu: usize = 0;
        for key in [UP_KEY, UP2_KEY] {
            if let Some(f) = self.ub.get(&(key | y as u64)) {
                ups[nu] = *f;
                nu += 1;
            }
        }
        if (y & VPARAM) == 0 {
            let t = b.insts[y as usize];
            let m = width_mask(t.ty, pk.ptr_bytes);
            if t.op == O_SELECT && !is_vec(t.ty) {
                let (u, w, neg) = Opt::as_ult(b, t.a);
                if u == t.b && w == t.c && !neg || u == t.c && w == t.b && neg {
                    ups[nu] = t.b;
                    ups[nu + 1] = t.c;
                    nu += 2;
                } else if u != VNONE {
                    for side in 0..2u32 {
                        let (d, z) = ast::pick(side == 0, (t.b, t.c), (t.c, t.b));
                        if !is_op(b, d, O_SUB) || int_bits(b, z) != Some(0u64) {
                            continue;
                        }
                        let s = b.insts[d as usize];
                        let on_true = side == 0;
                        if u == s.a && w == s.b && neg == on_true || u == s.b && w == s.a && neg != on_true {
                            ups[nu] = s.a;
                            nu += 1;
                            break;
                        }
                    }
                }
            } else if t.op == O_SUB && !is_vec(t.ty) && t.ty != T_I128 {
                let k = int_bits(b, t.b);
                let lo = self.lbound(pk, b, t.a, UB_DEPTH);
                let below = if k.is_some() {
                    lo.is_some() && lo.unwrap() >= (k.unwrap() & m)
                } else {
                    switch self.rel.get(&rel_key(t.a, t.b)) {
                        Some(r) => *r == 0,
                        None => false,
                    }
                };
                if below {
                    ups[nu] = t.a;
                    nu += 1;
                }
            } else if (t.op == O_LSHR || t.op == O_UDIV) && !is_vec(t.ty) && t.ty != T_I128 {
                let c = int_bits(b, t.b);
                if c.is_some() && (c.unwrap() & m) != 0 && (t.op == O_UDIV || (c.unwrap() & m) < type_bits(
                    t.ty,
                    pk.ptr_bytes,
                ) as u64) {
                    ups[nu] = t.a;
                    nu += 1;
                }
            } else if t.op == O_AND && !is_vec(t.ty) {
                ups[nu] = t.a;
                ups[nu + 1] = t.b;
                nu += 2;
            } else if t.op == O_UREM && !is_vec(t.ty) && t.ty != T_I128 {
                let lo = self.lbound(pk, b, t.b, UB_DEPTH);
                if lo.is_some() && lo.unwrap() != 0 {
                    ups[nu] = t.b;
                    ups[nu + 1] = t.a;
                    nu += 2;
                }
            }
        }
        for q in 0..nu {
            let u = ups[q];
            if u == x {
                continue;
            }
            self.enter(LOG_REL, rel_key(x, u), 1);
            if int_bits(b, u).is_none() {
                self.upper_parts(pk, b, x, u, depth - 1);
            }
        }
    }

    // Infers loop-invariant bounds, non-zero facts, and monotonicity relations for block parameters
    // of loop header `h`, recording them in the scoped `ub`/`rel` tables for the header's dominator
    // subtree. Checks every incoming preheader and backedge so wraparound or unguarded decrements
    // cannot assert unsound bounds.
}
