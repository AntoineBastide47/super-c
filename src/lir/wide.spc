// Wide-vector legalization pass: splits vectors wider than a target register (`rb` bytes) into
// register-wide parts and lane masks into per-part masks for native backends. Consumes a `Body`
// and its RPO order; emits split instructions into `out` while keeping ABI boundaries (entry
// parameters, calls) whole via lazy stack-slot splits and rejoins. Runs crowded lane-wise chains
// part-by-part to limit register pressure.
import lir::ir as *;
import lir::rebuild as rb;
import lir::verify as lv;
import ir::core as core;
import ast::ast as ast;
import std::spec::arith as arith;

/// Reusable legalization state for splitting wide vectors into `rb`-byte hardware parts.
/// Value-indexed tables (`val`, `at`, `slot`, `mask`, `sat`, `sblk`) use `rb::val_ix(ni, v)`
/// and reset per body. During part-by-part chain scheduling, `pj` selects the single active
/// slice index (`NONE` when emitting all parts together).
pub(package) struct Wide {
    ni: usize, // instruction count of source body
    rb: u32, // target hardware vector register width in bytes
    val: Vector<Value>, // rewritten scalar/narrow value, or lazy rejoined whole vector
    at: Vector<u32>, // start index into `parts` for split vectors (`NONE` if unsplit)
    parts: Vector<Value>, // flat pool of `rb`-byte part values for split vectors
    slot: Vector<u32>, // lazy stack slot used to split/rejoin an ABI-whole vector (`NONE` if none)
    mask: Vector<u32>, // start index into `parts` for split lane-mask integers (`NONE` if unsplit)
    tmp: Vector<Value>, // scratch buffer filled by `parts_of`
    pj: u32, // active part index during part-by-part emission, or `NONE` for all parts
    accs: u32, // target vector accumulator budget (`Package.vec_accs`, 0 = unbounded)
    seen: Vector<Value>, // dedup/worklist scratch for part-by-part chain detection
    mk: Vector<Value>, // scratch mask parts
    sat: Vector<u32>, // start index into `sparts` for cached block-local stack-split parts
    sblk: Vector<u32>, // block ID where `sat[x]` was populated (invalidated on block change)
    sparts: Vector<Value>, // cached parts loaded from stack slots in `blk`
    blk: u32, // current block ID during RPO emission
}

extend Wide as rb::Rebuilder {
    fn is_split(self: &Self, t: u8) bool {
        return wide_type(t, self.rb);
    }

    fn push_split_types(self: &Self, t: u8, types: &mut Vector<u8>) {
        let pt = self.part_type(t);
        for _ in 0..self.count(t) {
            types.push(pt);
        }
    }

    fn bind_param(self: &mut Self, x: usize, t: u8, split: bool, p: u32) u32 {
        if split {
            let n = self.count(t);
            self.at[x] = self.parts.len() as u32;
            for j in 0..n {
                self.parts.push(VPARAM | p + j);
            }
            return n;
        }
        self.val[x] = VPARAM | p;
        return 1;
    }

    fn whole_val(self: &mut Self, b: &Body, out: &mut Body, i: u32, v: Value) Value {
        return self.whole(b, out, i, v);
    }

    fn push_edge_parts(self: &mut Self, b: &Body, out: &mut Body, i: u32, a: Value, vs: &mut Vector<Value>) {
        self.parts_of(b, out, i, a);
        vs.extend_copy(&self.tmp);
    }
}

extend Wide {
    pub(package) const fn new() Wide {
        return Wide { pj: NONE };
    }

    /// Split vectors wider than `rb` bytes in non-naked body `b` into `out` in reverse postorder
    /// `order` (`rpo[k] == NONE` marks unreachable blocks). `accs` is `Package.vec_accs` (0: unbounded).
    pub(package) fn run(self: &mut Self, b: &Body, rb: u32, accs: u32, order: []u32, rpo: []u32, out: &mut Body) {
        let ni = b.insts.len();
        let n = ni + b.params.len();
        self.ni = ni;
        self.rb = rb;
        self.accs = accs;
        fill(&mut self.val, n, VNONE);
        fill(&mut self.at, n, NONE);
        fill(&mut self.slot, n, NONE);
        fill(&mut self.mask, n, 0);
        fill(&mut self.sat, n, NONE);
        fill(&mut self.sblk, n, NONE);
        self.sparts.truncate(0);
        self.parts.truncate(0);
        let mut sc = rb::Scratch::new();
        rb::init_blocks(self, &mut sc, b, rpo, out);
        for k_idx in 0..order.len() {
            let k = order[k_idx];
            let bk = b.blocks[k as usize];
            out.begin(k);
            self.blk = k;
            let end = bk.start + bk.len;
            let mut i = bk.start;
            while i < end {
                let e = self.riders(b, i, end);
                if e > i + 1 && self.crowded(b, i, e) {
                    self.run_parts(b, out, i, e);
                    i = e;
                } else {
                    self.inst(&mut sc, b, out, i);
                    i += 1;
                }
            }
        }
        rb::remap_scopes(b, out, ni, &self.val);
    }

    const fn splits(self: &Self, t: u8) bool {
        return wide_type(t, self.rb);
    }

    const fn count(self: &Self, t: u8) u32 {
        return type_bytes(t, 8) / self.rb;
    }

    const fn part_type(self: &Self, t: u8) u8 {
        return vec_type(lane_type(t), lanes(t) / self.count(t));
    }

    const fn riders(self: &Self, b: &Body, i0: u32, end: u32) u32 {
        let mut n: u32 = 0;
        for j in i0..end {
            let t = b.insts[j as usize];
            if !self.splits(t.ty) {
                return j;
            }
            if j == i0 {
                n = self.count(t.ty);
            }
            if self.count(t.ty) != n || !self.rides(b, t, i0, j, n) {
                return j;
            }
        }
        return end;
    }

    fn crowded(self: &mut Self, b: &Body, i0: u32, i1: u32) bool {
        self.seen.truncate(0);
        let mut us = Vector::<Value>::with_capacity(4);
        for i in i0..i1 {
            let t = b.insts[i as usize];
            self.seen.push(i);
            lv::uses_edges(b, t, &mut us);
            for q in 0..us.len() {
                let v = us[q];
                if (v & VFLAG) == 0 && self.splits(b.type_of(v)) && !self.seen.contains(&v) {
                    self.seen.push(v);
                }
            }
        }
        return self.accs != 0 && self.seen.len() as u32 * self.count(b.insts[i0 as usize].ty) > 2 * self.accs;
    }

    const fn rides(self: &Self, b: &Body, t: Inst, i0: u32, j: u32, n: u32) bool {
        let op = t.op;
        if op == O_LOAD {
            return (t.aux & MEM_VOLATILE) == 0 && (t.c as i32) as i64 + (n * self.rb) as i64 <= 0x7FFFFFFF && self.at_hand(
                b,
                t.a,
                i0,
                j,
                n,
            );
        }
        if op == O_VOP {
            let code = (t.aux & VOP_CODE) as u32;
            if t.c != VNONE || t.b == 0 || t.b > 4 || code < core::OP_SIMD || code >= core::OP_CMP_LANES {
                return false;
            }
            let so = core::simd_op((code - core::OP_SIMD) as u8);
            let signed_abs = code == core::OP_SIMD + core::SIMD_ABS as u32 && !is_float(lane_type(t.ty)) && (t.aux & VOP_SIGNED) != 0;
            if so.rule != core::SR_VEC || so.effect != core::SM_NONE || signed_abs {
                return false;
            }
            for q in 0..t.b {
                let v = b.pool[(t.a + q) as usize];
                if (v & VFLAG) != 0 || b.type_of(v) != t.ty || !self.at_hand(b, v, i0, j, n) {
                    return false;
                }
            }
            return true;
        }
        let lane = op >= O_ADD && op <= O_MUL || op >= O_AND && op <= O_NOT || op >= O_FADD && op <= O_FNEG || op == O_FSQRT || op == O_FMA || op == O_VCMP || op == O_VSEL || op == O_SELECT;
        if !lane {
            return false;
        }
        let f = op_info(op).form;
        return (!lv::operand_a(f) || t.a == VNONE || self.at_hand(b, t.a, i0, j, n)) && (!lv::operand_b(f) || t.b == VNONE || self.at_hand(
            b,
            t.b,
            i0,
            j,
            n,
        )) && (!lv::operand_c(f) || t.c == VNONE || self.at_hand(b, t.c, i0, j, n));
    }

    const fn at_hand(self: &Self, b: &Body, v: Value, i0: u32, j: u32, n: u32) bool {
        if (v & VFLAG) != 0 {
            return false;
        }
        let t = b.type_of(v);
        if self.splits(t) {
            return self.count(t) == n && (self.at[self.ix(v)] != NONE || (v & VPARAM) == 0 && v >= i0 && v < j);
        }
        return self.at[self.ix(v)] == NONE;
    }

    fn run_parts(self: &mut Self, b: &Body, out: &mut Body, i0: u32, i1: u32) {
        let n = self.count(b.insts[i0 as usize].ty);
        for i in i0..i1 {
            self.at[i as usize] = self.parts.len() as u32;
            for _ in 0..n {
                self.parts.push(VNONE);
            }
        }
        for j in 0..n {
            self.pj = j;
            for i in i0..i1 {
                let _ = self.by_parts(b, out, i, b.insts[i as usize]);
            }
        }
        self.pj = NONE;
    }

    const fn span(self: &Self, n: u32) (u32, u32) {
        if self.pj == NONE {
            return (0, n);
        }
        return (self.pj, self.pj + 1);
    }

    fn set_part(self: &mut Self, first: u32, j: u32, p: Value) {
        if self.pj == NONE {
            self.parts.push(p);
        } else {
            self.parts[(first + j) as usize] = p;
        }
    }

    const fn ix(self: &Self, v: Value) usize {
        return rb::val_ix(self.ni, v);
    }

    fn unzip_pair(self: &Self, b: &Body, out: &mut Body, i: u32, ty: u8, a: Value, b2: Value) Value {
        let p0 = rb::un(b, out, i, O_BITCAST, ty, a);
        let p1 = rb::un(b, out, i, O_BITCAST, ty, b2);
        return rb::bin(b, out, i, O_VUNZIP, ty, p0, p1);
    }

    fn slot_of(self: &mut Self, out: &mut Body, v: Value, t: u8) u32 {
        let x = self.ix(v);
        if self.slot[x] == NONE {
            self.slot[x] = out.slot(type_bytes(t, 8), self.rb.trailing_zeros() as u8);
        }
        return self.slot[x];
    }

    fn whole(self: &mut Self, b: &Body, out: &mut Body, i: u32, v: Value) Value {
        if v == VNONE {
            return v;
        }
        if (v & VFLAG) != 0 {
            return VFLAG | self.val[self.ix(v)];
        }
        let x = self.ix(v);
        if self.at[x] == NONE {
            return self.val[x];
        }
        let t = b.type_of(v);
        if !is_vec(t) {
            let n = self.mask[x] >> 16;
            self.mk.truncate(0);
            for j in 0..n {
                self.mk.push(self.parts[(self.at[x] + j) as usize]);
            }
            let l = self.mask_packs(b, out, i, self.mask[x] & 0xFFFF);
            let mut acc = VNONE;
            for j in 0..self.mk.len() as u32 {
                let mut pv = self.mk[j as usize];
                if out.type_of(pv) != t {
                    pv = rb::un(b, out, i, O_ZEXT, t, pv);
                }
                if j != 0 {
                    let k = rb::iconst(b, out, i, t, j * l);
                    pv = rb::bin(b, out, i, O_SHL, t, pv, k);
                    pv = rb::bin(b, out, i, O_OR, t, acc, pv);
                }
                acc = pv;
            }
            return acc;
        }
        let s = self.slot_of(out, v, t);
        let a = rb::un(b, out, i, O_SLOTADDR, T_PTR, s);
        let al = self.rb.trailing_zeros() as u16;
        for j in 0..self.count(t) {
            let pv = self.parts[(self.at[x] + j) as usize];
            let _ = rb::put(b, out, i, Inst { op: O_STORE, ty: T_NONE, aux: al, a: a, b: pv, c: j * self.rb });
        }
        return rb::put(b, out, i, Inst { op: O_LOAD, ty: t, aux: al, a: a, b: VNONE, c: 0 });
    }

    fn mask_packs(self: &mut Self, b: &Body, out: &mut Body, i: u32, l: u32) u32 {
        if self.rb != 16 || self.mk.len() < 2 || !self.mk.len().is_power_of_two() || l >= 16 {
            return l;
        }
        for j in 0..self.mk.len() {
            let v = self.mk[j];
            if (v & (VPARAM | VFLAG)) != 0 {
                return l;
            }
            let mc = mask_cmp_of(out, out.insts[v as usize]);
            if mc.is_none() {
                return l;
            }
            let tp = out.type_of(mc.unwrap().1);
            if type_bytes(tp, 8) != 16 || lanes(tp) != l {
                return l;
            }
        }
        for j in 0..self.mk.len() {
            let (c, x, y) = mask_cmp_of(out, out.insts[self.mk[j] as usize]).unwrap();
            let mt = mask_type(out.type_of(x));
            self.mk[j] = rb::bin_aux(b, out, i, O_VCMP, mt, c, x, y);
        }
        let mut w = 16 / l;
        while w > 1 && self.mk.len() > 1 {
            w /= 2;
            let nt = vec_type(int_type(w), 16 / w);
            let n = self.mk.len();
            for k in 0..n / 2 {
                self.mk[k] = self.unzip_pair(b, out, i, nt, self.mk[2 * k], self.mk[2 * k + 1]);
            }
            self.mk.truncate(n / 2);
        }
        let nt = vec_type(int_type(w), 16 / w);
        let (zw, nw) = splat_words(out, nt, 0);
        let z = rb::bin(b, out, i, O_WCONST, nt, zw, nw);
        let code = (core::OP_SIMD + core::SIMD_CMP_LT as u32) as u16 | VOP_SIGNED;
        for j in 0..self.mk.len() {
            let at = out.pool_list([self.mk[j], z]);
            let bt = ast::pick(16 / w > 8, T_I16, T_I8);
            self.mk[j] = rb::bin_aux(b, out, i, O_VOP, bt, code, at, 2);
        }
        return 16 / w;
    }

    fn parts_of(self: &mut Self, b: &Body, out: &mut Body, i: u32, v: Value) {
        self.tmp.truncate(0);
        let x = self.ix(v);
        let t = b.type_of(v);
        if self.at[x] != NONE {
            for j in 0..self.count(t) {
                self.tmp.push(self.parts[(self.at[x] + j) as usize]);
            }
            return;
        }
        if self.sat[x] != NONE && (self.sblk[x] == self.blk || self.sblk[x] == 0) {
            for j in 0..self.count(t) {
                self.tmp.push(self.sparts[(self.sat[x] + j) as usize]);
            }
            return;
        }
        let s = self.slot_of(out, v, t);
        let a = rb::un(b, out, i, O_SLOTADDR, T_PTR, s);
        let al = self.rb.trailing_zeros() as u16;
        let _ = rb::put(b, out, i, Inst { op: O_STORE, ty: T_NONE, aux: al, a: a, b: self.val[x], c: 0 });
        let pt = self.part_type(t);
        self.sat[x] = self.sparts.len() as u32;
        self.sblk[x] = self.blk;
        for j in 0..self.count(t) {
            let p = rb::put(b, out, i, Inst { op: O_LOAD, ty: pt, aux: al, a: a, b: VNONE, c: j * self.rb });
            self.tmp.push(p);
            self.sparts.push(p);
        }
    }

    fn conv_parts(self: &mut Self, b: &Body, out: &mut Body, i: u32, t: Inst) bool {
        let op = t.op;
        let ft = b.type_of(t.a);
        let ws = self.splits(ft);
        let wd = self.splits(t.ty);
        let fb = type_bytes(ft, 8);
        let tb = type_bytes(t.ty, 8);
        let first = self.parts.len() as u32;
        if ws && wd && fb == tb {
            let n = self.count(t.ty);
            let pt = self.part_type(t.ty);
            self.parts_of(b, out, i, t.a);
            for j in 0..n {
                self.parts.push(rb::un_aux(b, out, i, op, pt, t.aux, self.tmp[j as usize]));
            }
            self.at[i as usize] = first;
            return true;
        }
        if (op == O_SEXT || op == O_ZEXT) && (ws || fb == self.rb || 2 * fb == self.rb) && wd && tb > fb && (tb / fb).is_power_of_two() {
            let mut cur = Vector::<Value>::new();
            let mut st = ft;
            if ws {
                self.parts_of(b, out, i, t.a);
                cur.extend_copy(&self.tmp);
            } else {
                let mut s = self.whole(b, out, i, t.a);
                if fb < self.rb {
                    st = vec_type(T_I8 + (2 * type_bytes(lane_type(ft), 8)).trailing_zeros() as u8, lanes(ft));
                    s = rb::un(b, out, i, op, st, s);
                }
                cur.push(s);
            }
            let mask = op == O_SEXT && lane_mask(b, t.a, 4);
            let mut lb = type_bytes(lane_type(st), 8);
            while lb < type_bytes(lane_type(t.ty), 8) {
                let lt = vec_type(T_I8 + lb.trailing_zeros() as u8, self.rb / lb);
                let wt = vec_type(T_I8 + (2 * lb).trailing_zeros() as u8, self.rb / (2 * lb));
                let z = rb::iconst(b, out, i, lane_type(lt), 0);
                let zs = rb::un(b, out, i, O_SPLAT, lt, z);
                let mut next = Vector::<Value>::with_capacity(2 * cur.len());
                for k in 0..cur.len() {
                    let v = cur[k];
                    let hi = if mask {
                        v
                    } else if op == O_SEXT {
                        rb::put(b, out, i, Inst { op: O_VCMP, ty: mask_type(lt), aux: C_SLT, a: v, b: zs, c: 0 })
                    } else {
                        zs
                    };
                    for zop in [O_VZIPLO, O_VZIPHI] {
                        let zv = rb::bin(b, out, i, zop, lt, v, hi);
                        next.push(rb::un(b, out, i, O_BITCAST, wt, zv));
                    }
                }
                cur = next;
                lb *= 2;
            }
            for k in 0..cur.len() {
                self.parts.push(cur[k]);
            }
            self.at[i as usize] = first;
            return true;
        }
        if (op == O_FPEXT && lane_type(ft) == T_F32 || (op == O_SITOFP || op == O_UITOFP) && lane_type(ft) == T_I32 && lane_type(
            t.ty,
        ) == T_F64) && wd && (ws || fb == self.rb) {
            let mut src = Vector::<Value>::new();
            if ws {
                self.parts_of(b, out, i, t.a);
                src.extend_copy(&self.tmp);
            } else {
                src.push(self.whole(b, out, i, t.a));
            }
            let ht = vec_type(lane_type(ft), self.rb / 8);
            let pt = vec_type(T_F64, self.rb / 8);
            for k in 0..src.len() {
                for c in [core::SIMD_LOW_HALF, core::SIMD_HIGH_HALF] {
                    let one = out.pool_list([src[k]]);
                    let code = (core::OP_SIMD + c as u32) as u16;
                    let h = rb::bin_aux(b, out, i, O_VOP, ht, code, one, 1);
                    self.parts.push(rb::un(b, out, i, op, pt, h));
                }
            }
            self.at[i as usize] = first;
            return true;
        }
        if (op == O_FPTRUNC || (op == O_FPTOSI || op == O_FPTOUI) && lane_type(ft) == T_F64 && lane_type(t.ty) == T_I32) && ws && (wd || tb == self.rb) {
            self.parts_of(b, out, i, t.a);
            let mut cur = Vector::<Value>::with_capacity(self.tmp.len());
            cur.extend_copy(&self.tmp);
            let tl = lane_type(t.ty);
            let ht = vec_type(tl, self.rb / 8);
            let pt = ast::pick(wd, self.part_type(t.ty), t.ty);
            let cat = (core::OP_SIMD + core::SIMD_CONCAT as u32) as u16;
            for k in 0..cur.len() / 2 {
                let lo = rb::un_aux(b, out, i, op, ht, t.aux, cur[2 * k]);
                let hi = rb::un_aux(b, out, i, op, ht, t.aux, cur[2 * k + 1]);
                let pair = out.pool_list([lo, hi]);
                let p = rb::bin_aux(b, out, i, O_VOP, pt, cat, pair, 2);
                if wd {
                    self.parts.push(p);
                } else {
                    self.val[i as usize] = p;
                }
            }
            if wd {
                self.at[i as usize] = first;
            }
            return true;
        }
        if op == O_TRUNC && ws && (wd || tb == self.rb) && (fb == 2 * tb || fb == 4 * tb) {
            self.parts_of(b, out, i, t.a);
            let mut cur = Vector::<Value>::with_capacity(self.tmp.len());
            cur.extend_copy(&self.tmp);
            if fb == 4 * tb {
                let mb = 2 * type_bytes(lane_type(t.ty), 8);
                let mt = vec_type(int_type(mb), self.rb / mb);
                let mut mid = Vector::<Value>::with_capacity(cur.len() / 2);
                for k in 0..cur.len() / 2 {
                    mid.push(self.unzip_pair(b, out, i, mt, cur[2 * k], cur[2 * k + 1]));
                }
                cur = mid;
            }
            let pt = ast::pick(wd, self.part_type(t.ty), t.ty);
            for k in 0..cur.len() / 2 {
                let p = self.unzip_pair(b, out, i, pt, cur[2 * k], cur[2 * k + 1]);
                if wd {
                    self.parts.push(p);
                } else {
                    self.val[i as usize] = p;
                }
            }
            if wd {
                self.at[i as usize] = first;
            }
            return true;
        }
        return false;
    }

    fn inst(self: &mut Self, sc: &mut rb::Scratch, b: &Body, out: &mut Body, i: u32) {
        let t = b.insts[i as usize];
        if self.by_parts(b, out, i, t) {
            return;
        }
        self.val[i as usize] = rb::rewrite_inst(self, sc, b, out, i, t);
    }

    fn mulw_parts(self: &mut Self, b: &Body, out: &mut Body, i: u32, t: Inst) bool {
        let ot = b.type_of(t.a);
        if (t.aux & MULW_HIGH) != 0 || !self.splits(ot) && type_bytes(ot, 8) != self.rb {
            return false;
        }
        let n = self.count(t.ty);
        let pt = self.part_type(t.ty);
        let mut xs = Vector::<Value>::with_capacity(n as usize);
        let mut ys = Vector::<Value>::with_capacity(n as usize);
        self.operand_parts(b, out, i, t.a, 1, &mut xs);
        self.operand_parts(b, out, i, t.b, 1, &mut ys);
        let first = self.parts.len() as u32;
        for p in 0..n {
            let q = (p / 2) as usize;
            let aux = t.aux | ast::pick(p % 2 == 1, MULW_HIGH, 0u16);
            self.parts.push(rb::bin_aux(b, out, i, O_VMULW, pt, aux, xs[q], ys[q]));
        }
        self.at[i as usize] = first;
        return true;
    }

    fn operand_parts(self: &mut Self, b: &Body, out: &mut Body, i: u32, v: Value, n: u32, ops: &mut Vector<Value>) {
        if (v & VFLAG) == 0 && self.splits(b.type_of(v)) {
            self.parts_of(b, out, i, v);
            ops.extend_copy(&self.tmp);
            return;
        }
        let w = self.whole(b, out, i, v);
        for _ in 0..n {
            ops.push(w);
        }
    }

    fn mask_parts(self: &mut Self, b: &Body, out: &mut Body, i: u32, v: Value, n: u32, l: u32, ops: &mut Vector<Value>) {
        let x = self.ix(v);
        if self.at[x] != NONE && self.mask[x] == (n << 16 | l) {
            for j in 0..n {
                ops.push(self.parts[(self.at[x] + j) as usize]);
            }
            return;
        }
        let w = self.whole(b, out, i, v);
        let t = b.type_of(v);
        let pt = mask_int(l);
        let low = rb::iconst(b, out, i, pt, (1u64 << l as u64) - 1);
        for j in 0..n {
            let mut pv = w;
            if j != 0 {
                let k = rb::iconst(b, out, i, t, j * l);
                pv = rb::bin(b, out, i, O_LSHR, t, pv, k);
            }
            if pt != t {
                pv = rb::un(b, out, i, O_TRUNC, pt, pv);
            }
            if l < type_bits(pt, 8) {
                pv = rb::bin(b, out, i, O_AND, pt, pv, low);
            }
            ops.push(pv);
        }
    }

    fn slide_parts(self: &mut Self, b: &Body, out: &mut Body, i: u32, t: Inst) bool {
        if (t.aux & VOP_CODE) as u32 != core::OP_SIMD + core::SIMD_SHUFFLE as u32 || t.b != 2 || t.c == VNONE || !self.splits(
            t.ty,
        ) {
            return false;
        }
        let x = b.pool[t.a as usize];
        let y = b.pool[(t.a + 1) as usize];
        let n = lanes(t.ty);
        if b.type_of(x) != t.ty || b.type_of(y) != t.ty || b.pool[t.c as usize] != n {
            return false;
        }
        let s = b.pool[(t.c + 1) as usize];
        if s > n {
            return false;
        }
        for k in 0..n {
            if b.pool[(t.c + 1 + k) as usize] != s + k {
                return false;
            }
        }
        let m = self.count(t.ty);
        let pl = n / m;
        let pt = self.part_type(t.ty);
        let mut xs = Vector::<Value>::with_capacity(2 * m as usize);
        self.parts_of(b, out, i, x);
        xs.extend_copy(&self.tmp);
        self.parts_of(b, out, i, y);
        xs.extend_copy(&self.tmp);
        let q = s / pl;
        let r = s % pl;
        let first = self.parts.len() as u32;
        for j in 0..m {
            let part = if r == 0 {
                xs[(j + q) as usize]
            } else {
                let ix = out.pool.len() as u32;
                out.pool.push(pl);
                for k in 0..pl {
                    out.pool.push(r + k);
                }
                let ops = out.pool_list([xs[(j + q) as usize], xs[(j + q + 1) as usize]]);
                rb::put(b, out, i, Inst { op: O_VOP, ty: pt, aux: t.aux, a: ops, b: 2, c: ix })
            };
            self.parts.push(part);
        }
        self.at[i as usize] = first;
        return true;
    }

    fn vop_parts(self: &mut Self, b: &Body, out: &mut Body, i: u32, t: Inst) bool {
        let code = (t.aux & VOP_CODE) as u32;
        let k = t.b;
        if t.c != VNONE || k == 0 || k > 4 {
            return false;
        }
        for q in 0..k {
            if (b.pool[(t.a + q) as usize] & VFLAG) != 0 {
                return false;
            }
        }
        let t0 = b.type_of(b.pool[t.a as usize]);
        let rule = if code >= core::OP_SIMD && code < core::OP_CMP_LANES {
            core::simd_op((code - core::OP_SIMD) as u8).rule
        } else {
            NONE as u8
        };
        let shift = (code == core::OP_SHL_SCALAR || code == core::OP_SHR_SCALAR) && k == 2 && t0 == t.ty && !is_vec(
            b.type_of(b.pool[(t.a + 1) as usize]),
        );
        let signed_abs = code == core::OP_SIMD + core::SIMD_ABS as u32 && !is_float(lane_type(t.ty)) && (t.aux & VOP_SIGNED) != 0;
        let mut same = true;
        for q in 0..k {
            same = same && b.type_of(b.pool[(t.a + q) as usize]) == t0;
        }
        let ad = code == core::OP_SIMD + core::SIMD_ABS_DIFF as u32 && same && lanes(t0) == lanes(t.ty) && type_bytes(
            t0,
            8,
        ) == type_bytes(t.ty, 8);
        let vec = rule == core::SR_VEC && !signed_abs && same && t0 == t.ty || ad;
        let cmp = rule == core::SR_MASK && same && is_int(t.ty);
        let choose = rule == core::SR_CHOOSE && k == 3 && is_int(t0) && b.type_of(b.pool[(t.a + 1) as usize]) == t.ty && b.type_of(
            b.pool[(t.a + 2) as usize],
        ) == t.ty;
        let cast = rule == core::SR_BITCAST && k == 1 && self.splits(t0) && type_bytes(t0, 8) == type_bytes(t.ty, 8);
        let gather = code == core::OP_SIMD + core::SIMD_GATHER_UNCHECKED as u32 && k == 4 && !is_vec(t0) && lanes(
            b.type_of(b.pool[(t.a + 1) as usize]),
        ) == lanes(t.ty) && type_bytes(b.type_of(b.pool[(t.a + 1) as usize]), 8) == type_bytes(t.ty, 8) && self.splits(
            b.type_of(b.pool[(t.a + 1) as usize]),
        ) && is_int(b.type_of(b.pool[(t.a + 2) as usize])) && b.type_of(b.pool[(t.a + 3) as usize]) == t.ty;
        let wt = ast::pick(cmp, t0, t.ty);
        if !(shift || vec || cmp || choose || cast || gather) || !self.splits(wt) {
            return false;
        }
        let n = self.count(wt);
        let l = lanes(wt) / n;
        let pt = if cmp {
            mask_int(l)
        } else {
            self.part_type(t.ty)
        };
        let mut ops = Vector::<Value>::with_capacity((k * n) as usize);
        for q in 0..k {
            let v = b.pool[(t.a + q) as usize];
            if choose && q == 0 || gather && q == 2 {
                self.mask_parts(b, out, i, v, n, l, &mut ops);
            } else {
                self.operand_parts(b, out, i, v, n, &mut ops);
            }
        }
        let first = ast::pick(self.pj == NONE, self.parts.len() as u32, self.at[i as usize]);
        let mut vs = Vector::<Value>::with_capacity(k as usize);
        let (lo, hi) = self.span(n);
        for j in lo..hi {
            vs.truncate(0);
            for q in 0..k {
                vs.push(ops[(q * n + j) as usize]);
            }
            let list = out.pool_list(&vs);
            let p = rb::bin_aux(b, out, i, O_VOP, pt, t.aux, list, k);
            self.set_part(first, j, p);
        }
        self.at[i as usize] = first;
        if cmp {
            self.mask[i as usize] = n << 16 | l;
        }
        return true;
    }

    fn half_parts(self: &mut Self, b: &Body, out: &mut Body, i: u32, t: Inst) bool {
        let code = (t.aux & VOP_CODE) as u32;
        let lo = code == core::OP_SIMD + core::SIMD_LOW_HALF as u32;
        let hi = code == core::OP_SIMD + core::SIMD_HIGH_HALF as u32;
        let cat = code == core::OP_SIMD + core::SIMD_CONCAT as u32;
        if !(lo || hi || cat) || t.c != VNONE || t.b != ast::pick(cat, 2u32, 1u32) {
            return false;
        }
        let v0 = b.pool[t.a as usize];
        let t0 = b.type_of(v0);
        if (v0 & VFLAG) != 0 || !is_vec(t0) {
            return false;
        }
        if !cat {
            if !self.splits(t0) || 2 * type_bytes(t.ty, 8) != type_bytes(t0, 8) || self.count(t0) % 2 != 0 {
                return false;
            }
            self.parts_of(b, out, i, v0);
            let h = self.tmp.len() / 2;
            let from = ast::pick(hi, h, 0);
            if h == 1 {
                self.val[i as usize] = self.tmp[from];
                return true;
            }
            let first = self.parts.len() as u32;
            for j in 0..h {
                self.parts.push(self.tmp[from + j]);
            }
            self.at[i as usize] = first;
            return true;
        }
        let v1 = b.pool[(t.a + 1) as usize];
        let one = !self.splits(t0) && type_bytes(t0, 8) == self.rb;
        if (v1 & VFLAG) != 0 || b.type_of(v1) != t0 || 2 * type_bytes(t0, 8) != type_bytes(t.ty, 8) || !self.splits(
            t.ty,
        ) || !(one || self.splits(t0)) {
            return false;
        }
        let first = self.parts.len() as u32;
        for v in [v0, v1] {
            if one {
                let w = self.whole(b, out, i, v);
                self.parts.push(w);
            } else {
                self.parts_of(b, out, i, v);
                for j in 0..self.tmp.len() {
                    self.parts.push(self.tmp[j]);
                }
            }
        }
        self.at[i as usize] = first;
        return true;
    }

    fn masked_parts(self: &mut Self, b: &Body, out: &mut Body, i: u32, t: Inst) bool {
        let code = (t.aux & VOP_CODE) as u32;
        let ld = code == core::OP_SIMD + core::SIMD_LOAD_MASKED_PTR as u32;
        let st = code == core::OP_SIMD + core::SIMD_STORE_MASKED_PTR as u32;
        if !(ld || st) || t.b != 3 || t.c != VNONE {
            return false;
        }
        let pv = b.pool[t.a as usize];
        let m = b.pool[(t.a + 1) as usize];
        let v = b.pool[(t.a + 2) as usize];
        if ((pv | m | v) & VFLAG) != 0 || !self.splits(b.type_of(v)) {
            return false;
        }
        let vt = b.type_of(v);
        let n = self.count(vt);
        let l = lanes(vt) / n;
        let pt = self.part_type(vt);
        let full = (1u64 << l as u64) - 1;
        let km = if (m & VPARAM) == 0 && b.insts[m as usize].op == O_ICONST {
            Option::<u64>::Some(b.insts[m as usize].b as u64 << 32 | b.insts[m as usize].a as u64)
        } else {
            Option::<u64>::None
        };
        let base = self.whole(b, out, i, pv);
        let mut mp = Vector::<Value>::with_capacity(n as usize);
        if km.is_none() {
            self.mask_parts(b, out, i, m, n, l, &mut mp);
        }
        let mut vp = Vector::<Value>::with_capacity(n as usize);
        self.operand_parts(b, out, i, v, n, &mut vp);
        let first = self.parts.len() as u32;
        for j in 0..n {
            let bits = if km.is_some() {
                km.unwrap() >> (j * l) as u64 & full
            } else {
                1u64
            };
            let a = if j == 0 {
                base
            } else {
                rb::put(b, out, i, Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: base, b: VNONE, c: j * self.rb })
            };
            let mut part = vp[j as usize];
            if km.is_some() && bits == full {
                if ld {
                    part = rb::put(b, out, i, Inst { op: O_LOAD, ty: pt, aux: 0, a: a, b: VNONE, c: 0 });
                } else {
                    let _ = rb::put(b, out, i, Inst { op: O_STORE, ty: T_NONE, aux: 0, a: a, b: part, c: 0 });
                }
            } else if km.is_none() || bits != 0 {
                let mk = if km.is_some() {
                    rb::iconst(b, out, i, mask_int(l), bits)
                } else {
                    mp[j as usize]
                };
                let list = out.pool_list([a, mk, part]);
                let r = rb::bin_aux(b, out, i, O_VOP, ast::pick(ld, pt, T_NONE), t.aux, list, 3);
                if ld {
                    part = r;
                }
            }
            if ld {
                self.parts.push(part);
            }
        }
        if ld {
            self.at[i as usize] = first;
        }
        return true;
    }

    fn mask_op(self: &mut Self, b: &Body, out: &mut Body, i: u32, t: Inst) bool {
        if t.op == O_NOT {
            if (t.a & VFLAG) != 0 {
                return false;
            }
            let xa = self.ix(t.a);
            let m = self.mask[xa];
            if self.at[xa] == NONE || m == 0 {
                return false;
            }
            let n = m >> 16;
            let l = m & 0xFFFF;
            // Re-check width: splitting `~x` preserves all bits of `t.ty` only if parts cover the full type.
            if n * l != type_bits(t.ty, 8) {
                return false;
            }
            let pt = mask_int(l);
            let low = rb::iconst(b, out, i, pt, (1u64 << l as u64) - 1);
            let first = self.parts.len() as u32;
            for j in 0..n {
                let mut pv = rb::un_aux(b, out, i, O_NOT, pt, t.aux, self.parts[(self.at[xa] + j) as usize]);
                if l < type_bits(pt, 8) {
                    pv = rb::bin(b, out, i, O_AND, pt, pv, low);
                }
                self.parts.push(pv);
            }
            self.at[i as usize] = first;
            self.mask[i as usize] = m;
            return true;
        }
        let mut m: u32 = 0;
        for v in [t.a, t.b] {
            if (v & VFLAG) == 0 && self.at[self.ix(v)] != NONE && self.mask[self.ix(v)] != 0 {
                m = self.mask[self.ix(v)];
            }
        }
        if m == 0 {
            return false;
        }
        let n = m >> 16;
        let l = m & 0xFFFF;
        let mut oa = Vector::<Value>::new();
        let mut ob = Vector::<Value>::new();
        self.mask_parts(b, out, i, t.a, n, l, &mut oa);
        self.mask_parts(b, out, i, t.b, n, l, &mut ob);
        let first = self.parts.len() as u32;
        for j in 0..n as usize {
            self.parts.push(rb::bin_aux(b, out, i, t.op, mask_int(l), t.aux, oa[j], ob[j]));
        }
        self.at[i as usize] = first;
        self.mask[i as usize] = m;
        return true;
    }

    fn reduce_parts(self: &mut Self, b: &Body, out: &mut Body, i: u32, t: Inst) bool {
        let code = (t.aux & VOP_CODE) as u32;
        if t.b != 1 || t.c != VNONE || code < core::OP_SIMD || code >= core::OP_CMP_LANES {
            return false;
        }
        let v = b.pool[t.a as usize];
        let vt = b.type_of(v);
        if (v & VFLAG) != 0 || !self.splits(vt) || !self.count(vt).is_power_of_two() {
            return false;
        }
        let c = (code - core::OP_SIMD) as u8;
        let tree = c == core::SIMD_REDUCE_ADD_TREE || c == core::SIMD_REDUCE_MUL_TREE;
        let add = c == core::SIMD_REDUCE_ADD || c == core::SIMD_REDUCE_ADD_ORD || c == core::SIMD_REDUCE_ADD_TREE;
        let mul = c == core::SIMD_REDUCE_MUL || c == core::SIMD_REDUCE_MUL_ORD || c == core::SIMD_REDUCE_MUL_TREE;
        let minmax = c == core::SIMD_REDUCE_MIN || c == core::SIMD_REDUCE_MAX;
        let fl = is_float(lane_type(vt));
        let lop = if add {
            ast::pick(fl, O_FADD, O_ADD)
        } else if mul {
            ast::pick(fl, O_FMUL, O_MUL)
        } else if c == core::SIMD_REDUCE_AND {
            O_AND
        } else if c == core::SIMD_REDUCE_OR {
            O_OR
        } else if c == core::SIMD_REDUCE_XOR {
            O_XOR
        } else if minmax && !fl {
            O_VOP
        } else {
            return false;
        };
        if fl && !tree || !fl && !is_int(lane_type(vt)) {
            return false;
        }
        let n = self.count(vt);
        let pt = self.part_type(vt);
        let mut ops = Vector::<Value>::with_capacity(n as usize);
        self.operand_parts(b, out, i, v, n, &mut ops);
        let mm_aux = (core::OP_SIMD + ast::pick(c == core::SIMD_REDUCE_MIN, core::SIMD_MIN, core::SIMD_MAX) as u32) as u16 | t.aux & VOP_SIGNED;
        let mut h = n / 2;
        while h != 0 {
            for j in 0..h as usize {
                ops[j] = if lop == O_VOP {
                    let pair = out.pool_list([ops[j], ops[j + h as usize]]);
                    rb::bin_aux(b, out, i, O_VOP, pt, mm_aux, pair, 2)
                } else {
                    rb::bin(b, out, i, lop, pt, ops[j], ops[j + h as usize])
                };
            }
            h /= 2;
        }
        let list = out.pool_list(ops[0..1]);
        self.val[i as usize] = rb::bin_aux(b, out, i, O_VOP, t.ty, t.aux, list, 1);
        return true;
    }

    // Attempt to lower instruction `t` directly into `rb`-byte part operations.
    // Respects `self.pj` when emitting a single slice of a register-pressure-bounded chain;
    // returns false for volatile/offset-overflowing accesses or unsupported ops so the caller
    // falls back to `rb::rewrite_inst` with lazy stack-slot splits/rejoins.
    fn by_parts(self: &mut Self, b: &Body, out: &mut Body, i: u32, t: Inst) bool {
        // Dispatch specialized vector ops, split integer lane masks, lane extract/insert, and wide stores.
        let op = t.op;
        if op == O_VOP {
            return self.half_parts(b, out, i, t) || self.masked_parts(b, out, i, t) || self.vop_parts(b, out, i, t) || self.reduce_parts(
                b,
                out,
                i,
                t,
            ) || self.slide_parts(b, out, i, t);
        }
        if (op == O_AND || op == O_OR || op == O_XOR || op == O_NOT) && is_int(t.ty) {
            return self.mask_op(b, out, i, t);
        }
        if op == O_VEXTRACT && self.at[self.ix(t.a)] != NONE {
            let vt = b.type_of(t.a);
            let l = lanes(vt) / self.count(vt);
            let p = self.parts[(self.at[self.ix(t.a)] + t.aux as u32 / l) as usize];
            self.val[i as usize] = rb::un_aux(b, out, i, O_VEXTRACT, t.ty, (t.aux as u32 % l) as u16, p);
            return true;
        }
        if op == O_VINSERT && self.splits(t.ty) {
            let n = self.count(t.ty);
            let l = lanes(t.ty) / n;
            let s = self.whole(b, out, i, t.b);
            let mut ops = Vector::<Value>::with_capacity(n as usize);
            self.operand_parts(b, out, i, t.a, n, &mut ops);
            let j = t.aux as u32 / l;
            ops[j as usize] = rb::bin_aux(
                b,
                out,
                i,
                O_VINSERT,
                self.part_type(t.ty),
                (t.aux as u32 % l) as u16,
                ops[j as usize],
                s,
            );
            self.at[i as usize] = self.parts.len() as u32;
            self.parts.extend_copy(&ops);
            return true;
        }
        if op == O_STORE && (t.b & VFLAG) == 0 && self.splits(b.type_of(t.b)) && self.at[self.ix(t.b)] != NONE && (t.aux & MEM_VOLATILE) == 0 {
            let n = self.count(b.type_of(t.b));
            if (t.c as i32) as i64 + (n * self.rb) as i64 > 0x7FFFFFFF {
                return false;
            }
            let a = self.whole(b, out, i, t.a);
            self.parts_of(b, out, i, t.b);
            let paux = t.aux & ~15u16 | (t.aux & 15u16).min(self.rb.trailing_zeros() as u16);
            for j in 0..n {
                let pv = self.tmp[j as usize];
                let _ = rb::put(
                    b,
                    out,
                    i,
                    Inst {
                        op: O_STORE,
                        ty: T_NONE,
                        aux: paux,
                        a: a,
                        b: pv,
                        c: (t.c as i32 + (j * self.rb) as i32) as u32,
                    },
                );
            }
            return true;
        }
        // Handle wide vector conversions and widening multiplies before uniform lane-wise splitting.
        if op >= O_SEXT && op <= O_UITOFP && is_vec(t.ty) && (t.a & VFLAG) == 0 {
            return self.conv_parts(b, out, i, t);
        }
        if op == O_VMULW && self.splits(t.ty) {
            return self.mulw_parts(b, out, i, t);
        }
        if !self.splits(t.ty) {
            return false;
        }
        let n = self.count(t.ty);
        let pt = self.part_type(t.ty);
        let cast = op == O_BITCAST && (t.a & VFLAG) == 0 && self.splits(b.type_of(t.a)) && type_bytes(b.type_of(t.a), 8) == type_bytes(
            t.ty,
            8,
        );
        let lane_op = op >= O_ADD && op <= O_NOT || op >= O_FADD && op <= O_FNEG || op == O_FSQRT || op == O_FMA || op == O_VCMP || op == O_VSEL || op == O_SELECT || cast;
        let load = op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 && (t.c as i32) as i64 + (n * self.rb) as i64 <= 0x7FFFFFFF;
        if !lane_op && !load && op != O_SPLAT && op != O_WCONST {
            return false;
        }
        // Emit `lo..hi` slices for uniform lane-wise ops, non-volatile loads, splats, and wide constants.
        let x = i as usize;
        let first = ast::pick(self.pj == NONE, self.parts.len() as u32, self.at[x]);
        let (lo, hi) = self.span(n);
        if load {
            let a = self.whole(b, out, i, t.a);
            let paux = t.aux & ~15u16 | (t.aux & 15u16).min(self.rb.trailing_zeros() as u16);
            for j in lo..hi {
                let p = rb::put(
                    b,
                    out,
                    i,
                    Inst {
                        op: O_LOAD,
                        ty: pt,
                        aux: paux,
                        a: a,
                        b: VNONE,
                        c: (t.c as i32 + (j * self.rb) as i32) as u32,
                    },
                );
                self.set_part(first, j, p);
            }
        } else if op == O_SPLAT {
            let s = self.whole(b, out, i, t.a);
            let p = rb::un(b, out, i, O_SPLAT, pt, s);
            for _ in 0..n {
                self.parts.push(p);
            }
        } else if op == O_WCONST {
            let w = self.rb / 8;
            for j in 0..n {
                self.parts.push(rb::bin(b, out, i, O_WCONST, pt, t.a + j * w, w));
            }
        } else {
            let f = op_info(op).form;
            let mut oa = Vector::<Value>::new();
            let mut ob = Vector::<Value>::new();
            let mut oc = Vector::<Value>::new();
            if lv::operand_a(f) && t.a != VNONE {
                self.operand_parts(b, out, i, t.a, n, &mut oa);
            }
            if lv::operand_b(f) && t.b != VNONE {
                self.operand_parts(b, out, i, t.b, n, &mut ob);
            }
            if lv::operand_c(f) && t.c != VNONE {
                self.operand_parts(b, out, i, t.c, n, &mut oc);
            }
            for j in lo..hi {
                let mut u = t;
                u.ty = if op == O_VCMP {
                    mask_type(self.part_type(b.type_of(t.a)))
                } else {
                    pt
                };
                if oa.len() != 0 {
                    u.a = oa[j as usize];
                }
                if ob.len() != 0 {
                    u.b = ob[j as usize];
                }
                if oc.len() != 0 {
                    u.c = oc[j as usize];
                }
                let p = rb::put(b, out, i, u);
                self.set_part(first, j, p);
            }
        }
        self.at[x] = first;
        return true;
    }
}

const fn wide_type(t: u8, rb: u32) bool {
    if !is_vec(t) {
        return false;
    }
    let n = type_bytes(t, 8);
    return n > rb && n % rb == 0 && lanes(t) % (n / rb) == 0;
}

/// Return true if `b` contains any vector wider than `rb` bytes that divides cleanly into `rb`-byte parts.
pub(package) const fn has_wide(b: &Body, rb: u32) bool {
    for q in 0..b.params.len() {
        if wide_type(b.params[q], rb) {
            return true;
        }
    }
    for i in 0..b.insts.len() {
        if wide_type(b.insts[i].ty, rb) {
            return true;
        }
    }
    return false;
}

lemma lane_index_split(k: u32, n: u32, l: u32)
    requires n >= 2 && l >= 1 && k as int < n as int * l as int
    ensures (k / l) as int * l as int + (k % l) as int == k as int
    ensures k / l < n && k % l < l
{}

lemma slide_index_map(j: u32, k: u32, s: u32, pl: u32, m: u32)
    requires pl >= 1 && pl <= 64 && m >= 2 && m <= 64 && j < m && k < pl && s <= m * pl
    ensures (j + s / pl) as int * pl as int + (s % pl) as int + k as int == j as int * pl as int + s as int + k as int
    ensures j + s / pl < 2 * m
    ensures s % pl == 0 || j + s / pl + 1 < 2 * m
{
    arith::div_mod(s as int, pl as int);
    let q = (s / pl) as int;
    assert q * pl as int <= m as int * pl as int by {};
    if q > m as int {
        assert q >= m as int + 1 by {};
        assert q * pl as int >= (m as int + 1) * pl as int by {};
    }
    if s % pl != 0 && q >= m as int {
        assert q * pl as int + (s % pl) as int > m as int * pl as int by {};
    }
}

lemma mask_split_join_2(m: u64, l: u64)
    requires l >= 1 && l <= 32
    ensures (m & (1u64 << l) - 1 | (m >> l & (1u64 << l) - 1) << l) == trunc_bits(m, (2 * l) as u32)
{}

lemma mask_split_join_4(m: u64, l: u64)
    requires l >= 1 && l <= 16
    ensures (m & (1u64 << l) - 1 | (m >> l & (1u64 << l) - 1) << l | (m >> 2 * l & (1u64 << l) - 1) << 2 * l | (m >> 3 * l & (1u64 << l) - 1) << 3 * l) == trunc_bits(
        m,
        (4 * l) as u32,
    )
{}

lemma lshr_step(x: u64, sh: u64)
    requires sh >= 1 && sh < 64
    ensures x >> sh == x >> 1 >> sh - 1
{}

lemma shift_bit_dist(a: u64, b: u64, sh: u64)
    requires sh < 64
    decreases sh
    ensures (a & b) >> sh == (a >> sh & b >> sh)
    ensures (a | b) >> sh == (a >> sh | b >> sh)
    ensures (a ^ b) >> sh == (a >> sh ^ b >> sh)
{
    if sh > 0 {
        lshr_step(a & b, sh);
        lshr_step(a | b, sh);
        lshr_step(a ^ b, sh);
        lshr_step(a, sh);
        lshr_step(b, sh);
        assert (a & b) >> 1 == (a >> 1 & b >> 1) by {};
        assert (a | b) >> 1 == (a >> 1 | b >> 1) by {};
        assert (a ^ b) >> 1 == (a >> 1 ^ b >> 1) by {};
        shift_bit_dist(a >> 1, b >> 1, sh - 1);
    }
}

lemma shift_not_mask(a: u64, mask: u64, sh: u64)
    requires sh < 64 && (sh == 0 || mask >> 64 - sh == 0)
    decreases sh
    ensures (~a >> sh & mask) == (~(a >> sh) & mask)
{
    if sh > 0 {
        lshr_step(~a, sh);
        lshr_step(a, sh);
        assert ~a >> 1 == (~(a >> 1) & 0x7FFFFFFFFFFFFFFF) by {};
        shift_bit_dist(~(a >> 1), 0x7FFFFFFFFFFFFFFF, sh - 1);
        assert (0x7FFFFFFFFFFFFFFFu64 >> sh - 1 & mask) == mask by {};
        if sh > 1 {
            assert mask >> 64 - (sh - 1) == 0 by {
                lshr_step(mask, 64 - (sh - 1));
            };
        }
        shift_not_mask(a >> 1, mask, sh - 1);
    }
}

lemma mask_op_distributes(a: u64, b: u64, mask: u64, sh: u64)
    requires sh < 64 && (sh == 0 || mask >> 64 - sh == 0)
    ensures ((a & b) >> sh & mask) == (a >> sh & mask & (b >> sh & mask))
    ensures ((a | b) >> sh & mask) == (a >> sh & mask | b >> sh & mask)
    ensures ((a ^ b) >> sh & mask) == (a >> sh & mask ^ b >> sh & mask)
    ensures (~a >> sh & mask) == (~(a >> sh & mask) & mask)
{
    shift_bit_dist(a, b, sh);
    shift_not_mask(a, mask, sh);
}

lemma mask_low_fits(l: u64, sh: u64)
    requires l >= 1 && l <= 32 && sh < 64 && sh + l <= 64
    ensures sh == 0 || (1u64 << l) - 1 >> 64 - sh == 0
{}

lemma conv_narrow_and_widen(x: u64)
    ensures (x & 0xFFFFFFFF & 0xFFFF) == (x & 0xFFFF)
    ensures (x & 0xFFFF & 0xFF) == (x & 0xFF)
    ensures (x & 0xFFFFFFFF & 0xFFFF & 0xFF) == (x & 0xFF)
    ensures (x & 0xFF | if (x & 0x80) != 0 {
        0xFFu64
    } else {
        0u64
    } << 8) == trunc_bits(sign_extend(x & 0xFF, 8) as u64, 16)
    ensures (x & 0xFFFF | if (x & 0x8000) != 0 {
        0xFFFFu64
    } else {
        0u64
    } << 16) == trunc_bits(sign_extend(x & 0xFFFF, 16) as u64, 32)
    ensures (x & 0xFFFFFFFF | if (x & 0x80000000) != 0 {
        0xFFFFFFFFu64
    } else {
        0u64
    } << 32) == sign_extend(x & 0xFFFFFFFF, 32) as u64
{}

lemma reduce_tree_holds(a0: u64, a1: u64, b0: u64, b1: u64)
    ensures a0.wrapping_add(b0).wrapping_add(a1.wrapping_add(b1)) == a0.wrapping_add(a1).wrapping_add(
        b0.wrapping_add(b1),
    )
    ensures a0.wrapping_mul(b0).wrapping_mul(a1.wrapping_mul(b1)) == a0.wrapping_mul(a1).wrapping_mul(
        b0.wrapping_mul(b1),
    )
    ensures (a0 & b0 & (a1 & b1)) == (a0 & a1 & (b0 & b1))
    ensures (a0 | b0 | (a1 | b1)) == (a0 | a1 | (b0 | b1))
    ensures (a0 ^ b0 ^ (a1 ^ b1)) == (a0 ^ a1 ^ (b0 ^ b1))
    ensures a0.min(b0).min(a1.min(b1)) == a0.min(a1).min(b0.min(b1))
    ensures a0.max(b0).max(a1.max(b1)) == a0.max(a1).max(b0.max(b1))
    ensures (a0 as i64).min(b0 as i64).min((a1 as i64).min(b1 as i64)) == (a0 as i64).min(a1 as i64).min(
        (b0 as i64).min(b1 as i64),
    )
    ensures (a0 as i64).max(b0 as i64).max((a1 as i64).max(b1 as i64)) == (a0 as i64).max(a1 as i64).max(
        (b0 as i64).max(b1 as i64),
    )
{}

lemma masked_const_part(l: u64, k: u64)
    requires l >= 1 && l <= 64 && k < l
    ensures (if l == 64 {
        ~0u64
    } else {
        (1u64 << l) - 1
    } >> k & 1) == 1
    ensures (0u64 >> k & 1) == 0
{}
