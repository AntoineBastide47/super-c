// LIR memory forwarding (recall/remember), loop/join carry, copy sinking, and hoisting.
import lir::opt::core as *;
import lir::opt::dce_dedup as *;
import lir::opt::analysis as *;
import lir::opt::walk_ifconv as *;
import lir::opt::ranges as *;
import lir::opt::thread as *;
import lir::opt::simplify as *;
import lir::opt::const_fold as *;
import lir::opt::pkg_fx as *;
import lir::opt::pkg_xform as *;
import lir::ir as *;
import lir::verify as lv;
import lir::loops as lu;
import ast::ast as ast;

extend Opt {
    pub(module) fn slot_writes(self: &mut Self, pk: &Package, b: &Body) {
        let ns = b.slots.len() + b.blocks[0].param_len as usize;
        let ni = b.insts.len();
        self.wr.truncate(0);
        let mut has_agg = false;
        if b.sig != NONE {
            for p in 0..b.pool[b.sig as usize] {
                if (b.pool[(b.sig + 3 + p) as usize] & AGG) != 0 {
                    has_agg = true;
                    break;
                }
            }
        }
        if (b.slots.len() == 0 || (self.body_ops & OF_SLOTADDR) == 0) && !has_agg {
            self.sbase.truncate(0);
            self.soff.truncate(0);
            fill(&mut self.sesc, ns, false);
            fill(&mut self.wat, ns + 1, 0);
            self.wl.truncate(0);
            return;
        }
        self.slot_writes_slow(pk, b, ns, ni, has_agg);
    }

    @noinline
    fn slot_writes_slow(self: &mut Self, pk: &Package, b: &Body, ns: usize, ni: usize, has_agg: bool) {
        fill(&mut self.sbase, ni, NONE);
        fill(&mut self.soff, ni, 0i64);
        fill(&mut self.sesc, ns, false);
        fill(&mut self.slot_mask, (ni + 63) / 64, 0);
        let ni32 = ni as u32;
        for q in 0..self.order.len() {
            let k = self.order[q];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let op = b.insts[i as usize].op;
                if op == O_SLOTADDR {
                    self.sbase[i as usize] = b.insts[i as usize].a;
                    self.slot_mask[(i >> 6) as usize] |= 1u64 << (i & 63) as u64;
                    continue;
                }
                if op == O_PTRADD {
                    let ta = b.insts[i as usize].a;
                    let sb = if has_agg || (ta & (VPARAM | VFLAG)) == 0 {
                        self.base(b, ta)
                    } else {
                        NONE
                    };
                    if sb != NONE {
                        let tb = b.insts[i as usize].b;
                        if tb == VNONE {
                            self.sbase[i as usize] = sb;
                            self.soff[i as usize] = self.base_off(ta) + (b.insts[i as usize].c as i32) as i64;
                            self.slot_mask[(i >> 6) as usize] |= 1u64 << (i & 63) as u64;
                            continue;
                        }
                        let ix = int_bits(b, tb);
                        if ix.is_some() {
                            let t = b.insts[i as usize];
                            let at = sign_extend(ix.unwrap(), type_bits(b.type_of(tb), pk.ptr_bytes)) as i128 * scale_of(
                                t,
                            );
                            if at >= -0x80000000 && at <= 0x7FFFFFFF {
                                self.sbase[i as usize] = sb;
                                self.soff[i as usize] = self.base_off(ta) + (t.c as i32) as i64 + at as i64;
                                self.slot_mask[(i >> 6) as usize] |= 1u64 << (i & 63) as u64;
                                continue;
                            }
                        }
                    }
                }
                if op <= O_UITOFP && op != O_ICMP || op == O_INTTOPTR || op >= O_CLZ && op <= O_POPCNT {
                    continue;
                }
                let u0 = self.ops_at[i as usize];
                let u1 = self.ops_at[i as usize + 1];
                for u in u0..u1 {
                    let v = self.ops[u as usize];
                    let s = if !has_agg {
                        if (v & (VPARAM | VFLAG)) == 0 && v < ni32 && (self.slot_mask[(v >> 6) as usize] >> (v & 63) as u64 & 1) != 0 {
                            self.sbase[v as usize]
                        } else {
                            NONE
                        }
                    } else {
                        self.base(b, v)
                    };
                    if likely(s == NONE) || op == O_LOAD {
                        continue;
                    }
                    let t = b.insts[i as usize];
                    if op == O_STORE && t.a == v && t.b != v && (t.aux & MEM_VOLATILE) == 0 {
                        let o = self.base_off(v);
                        let at = o + (t.c as i32) as i64;
                        self.wr.push(
                            SlotWrite {
                                slot: s,
                                off: at,
                                end: at + type_bytes(b.type_of(t.b), pk.ptr_bytes) as i64,
                                inst: i,
                                blk: k,
                                copy: NONE,
                                fill: NONE,
                            },
                        );
                    } else if op == O_MEMCPY && t.b == v && t.a != v || op == O_VOP && header_read(b, t, v) || self.lends(
                        pk,
                        b,
                        t,
                        v,
                    ) {} else if op == O_MEMCPY && t.a == v && t.b != v || op == O_MEMSET && t.a == v {
                        let o = self.base_off(v);
                        let size = int_bits(b, t.c);
                        let end = if size.is_some() && size.unwrap() < 1u64 << 40 {
                            o + size.unwrap() as i64
                        } else {
                            0x7FFFFFFFFFFFFFFF
                        };
                        let copy = ast::pick(op == O_MEMCPY, i, NONE);
                        let fill = ast::pick(op == O_MEMSET, i, NONE);
                        self.wr.push(
                            SlotWrite { slot: s, off: o, end: end, inst: NONE, blk: k, copy: copy, fill: fill },
                        );
                    } else {
                        self.sesc[s as usize] = true;
                    }
                }
            }
        }
        fill(&mut self.wat, ns + 1, 0);
        if self.wr.len() == 0 {
            self.wl.truncate(0);
            return;
        }
        for w in 0..self.wr.len() {
            self.wat[self.wr[w].slot as usize + 1] += 1;
        }
        for s in 0..ns {
            self.wat[s + 1] += self.wat[s];
        }
        fill(&mut self.work, ns, 0);
        self.wl.truncate(0);
        self.wl.extend_copy(&self.wr);
        for w in 0..self.wr.len() {
            let s = self.wr[w].slot as usize;
            self.wl[(self.wat[s] + self.work[s]) as usize] = self.wr[w];
            self.work[s] += 1;
        }
    }

    pub(module) const fn slot_copy(self: &Self, b: &Body, v: Value) bool {
        let s = self.base(b, v);
        return s != NONE && s as usize < b.slots.len() && !self.sesc[s as usize];
    }

    @always_inline
    pub(module) const fn base(self: &Self, b: &Body, v: Value) u32 {
        if (v & VFLAG) != 0 {
            return NONE;
        }
        if likely((v & VPARAM) == 0) {
            return if v as usize < self.sbase.len() {
                self.sbase[v as usize]
            } else {
                NONE
            };
        }
        return Opt::base_param(b, v);
    }

    @noinline
    const fn base_param(b: &Body, v: Value) u32 {
        let p = v & ~VPARAM;
        let e = b.blocks[0];
        if b.sig == NONE || p < e.param_start || p >= e.param_start + b.pool[b.sig as usize] || (b.pool[(b.sig + 3 + p - e.param_start) as usize] & AGG) == 0 {
            return NONE;
        }
        return b.slots.len() as u32 + p - e.param_start;
    }

    pub(module) const fn base_off(self: &Self, v: Value) i64 {
        if (v & (VPARAM | VFLAG)) != 0 {
            return 0;
        }
        return self.soff[v as usize];
    }

    pub(module) fn private_load(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: Inst) Value {
        let s = self.base(b, t.a) as usize;
        if s == NONE as usize || self.sesc[s] || self.wat[s + 1] - self.wat[s] > SLOT_WRITES_MAX {
            return PRIV_NONE;
        }
        let off = self.base_off(t.a) + (t.c as i32) as i64;
        let sz = type_bytes(t.ty, pk.ptr_bytes) as i64;
        let end = off + sz;
        let mut v = VNONE;
        let mut first = false;
        let mut has_fill = false;
        let mut exact = true;
        for q in self.wat[s]..self.wat[s + 1] {
            let w = self.wl[q as usize];
            if w.copy != NONE {
                if w.off < end && off < w.end {
                    exact = false;
                    break;
                }
                continue;
            }
            if w.fill != NONE && w.inst == NONE {
                if self.repl[w.fill as usize] == DROPPED {
                    continue;
                }
                let f = b.insts[w.fill as usize];
                if f.op == O_MEMSET {
                    if w.off < end && off < w.end {
                        has_fill = true;
                    }
                    continue;
                }
                if f.op == O_STORE {
                    let fa = self.val_known(f.a);
                    let roff = if fa != VNONE {
                        self.base_off(fa) + (f.c as i32) as i64
                    } else {
                        w.off
                    };
                    let rend = roff + type_bytes(b.type_of(f.b), pk.ptr_bytes) as i64;
                    if roff < end && off < rend {
                        exact = false;
                        break;
                    }
                }
                continue;
            }
            if w.inst == NONE || self.repl[w.inst as usize] == DROPPED {
                continue;
            }
            let st = b.insts[w.inst as usize];
            if st.op != O_STORE {
                if w.off < end && off < w.end {
                    return PRIV_NONE;
                }
                continue;
            }
            let sa = self.val_known(st.a);
            let roff = if sa != VNONE && self.base(b, sa) == s as u32 {
                self.base_off(sa) + (st.c as i32) as i64
            } else {
                w.off
            };
            let rend = roff + type_bytes(b.type_of(st.b), pk.ptr_bytes) as i64;
            if roff < end && off < rend {
                if roff != off || rend != end {
                    exact = false;
                    break;
                }
                let x = self.val(st.b);
                if b.type_of(st.b) != t.ty || v != VNONE && x != v {
                    exact = false;
                    break;
                }
                v = x;
                first = first || w.blk == k && w.inst < i || w.blk != k && self.dominates(w.blk, k);
            }
        }
        if exact {
            if v == VNONE {
                return ast::pick(has_fill, PRIV_NONE, PRIV_KEPT);
            }
            if !first {
                return PRIV_NONE;
            }
            if has_fill {
                for q in self.wat[s]..self.wat[s + 1] {
                    let wf = self.wl[q as usize];
                    if wf.off < end && off < wf.end && wf.fill != NONE && wf.inst == NONE && self.repl[wf.fill as usize] != DROPPED && b.insts[wf.fill as usize].op == O_MEMSET {
                        if wf.blk == k && wf.fill > i {
                            continue;
                        }
                        let mut covered = false;
                        for q2 in self.wat[s]..self.wat[s + 1] {
                            let w2 = self.wl[q2 as usize];
                            if w2.inst != NONE && self.repl[w2.inst as usize] != DROPPED && w2.blk == wf.blk && w2.inst > wf.fill && (wf.blk != k || w2.inst < i) {
                                let st2 = b.insts[w2.inst as usize];
                                if st2.op == O_STORE {
                                    let sa2 = self.val_known(st2.a);
                                    let r2off = if sa2 != VNONE && self.base(b, sa2) == s as u32 {
                                        self.base_off(sa2) + (st2.c as i32) as i64
                                    } else {
                                        w2.off
                                    };
                                    let r2end = r2off + type_bytes(b.type_of(st2.b), pk.ptr_bytes) as i64;
                                    if r2off == off && r2end == end {
                                        covered = true;
                                        break;
                                    }
                                }
                            }
                        }
                        if !covered {
                            return PRIV_NONE;
                        }
                    }
                }
            }
            return v;
        }
        if sz <= 0 || sz > 8 || is_vec(t.ty) || !(is_int(t.ty) && t.ty != T_I128 || t.ty == T_PTR) {
            return PRIV_NONE;
        }
        let mut bytes: [u8; 8] = [0; 8];
        let mut got: u8 = 0;
        let want: u8 = ((1u32 << sz as u32) - 1) as u8;
        let k_acyclic = self.inner[k as usize] == NONE;
        for q in self.wat[s]..self.wat[s + 1] {
            let w = self.wl[q as usize];
            if w.copy != NONE {
                if w.off < end && off < w.end {
                    return PRIV_NONE;
                }
                continue;
            }
            let widx = ast::pick(w.fill != NONE, w.fill, w.inst);
            if widx == NONE {
                return PRIV_NONE;
            }
            if self.repl[widx as usize] == DROPPED {
                continue;
            }
            let inst = b.insts[widx as usize];
            let is_fill = w.fill != NONE && inst.op == O_MEMSET;
            let (roff, rend) = if is_fill {
                (w.off, w.end)
            } else if inst.op == O_STORE {
                let sa = self.val_known(inst.a);
                let ro = if sa != VNONE && self.base(b, sa) == s as u32 {
                    self.base_off(sa) + (inst.c as i32) as i64
                } else {
                    w.off
                };
                (ro, ro + type_bytes(b.type_of(inst.b), pk.ptr_bytes) as i64)
            } else {
                if w.off < end && off < w.end {
                    return PRIV_NONE;
                }
                continue;
            };
            if roff >= end || off >= rend {
                continue;
            }
            let is_after = w.blk == k && widx > i && k_acyclic || w.blk != k && k_acyclic && self.inner[w.blk as usize] == NONE && self.dominates(
                k,
                w.blk,
            );
            if is_after {
                continue;
            }
            let is_before = w.blk == k && widx < i || w.blk != k && self.dominates(w.blk, k);
            if !is_before {
                return PRIV_NONE;
            }
            if is_fill {
                if (inst.aux & MEM_VOLATILE) != 0 {
                    return PRIV_NONE;
                }
                let fb = int_bits(b, self.val(inst.b));
                if fb.is_none() {
                    return PRIV_NONE;
                }
                let bv = (fb.unwrap() & 0xFF) as u8;
                for bi in 0..sz {
                    let p = off + bi;
                    if p >= roff && p < rend {
                        bytes[bi as usize] = bv;
                        got |= 1u8 << bi as u8;
                    }
                }
            } else {
                let wsz = rend - roff;
                if wsz <= 0 || wsz > 8 {
                    return PRIV_NONE;
                }
                let cv = int_bits(b, self.val(inst.b));
                if cv.is_none() {
                    return PRIV_NONE;
                }
                let kv = cv.unwrap();
                for bi in 0..sz {
                    let p = off + bi;
                    if p >= roff && p < rend {
                        bytes[bi as usize] = (kv >> ((p - roff) * 8) as u64 & 0xFF) as u8;
                        got |= 1u8 << bi as u8;
                    }
                }
            }
        }
        if got != want {
            return PRIV_NONE;
        }
        let mut out: u64 = 0;
        for bi in 0..sz as usize {
            out |= bytes[bi] as u64 << (bi * 8) as u64;
        }
        return self.constant(b, t.ty, out);
    }

    pub(module) fn private_fill(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: Inst) Value {
        if is_vec(t.ty) || !(is_int(t.ty) || t.ty == T_PTR) {
            return PRIV_NONE;
        }
        let sz = type_bytes(t.ty, pk.ptr_bytes) as i64;
        if sz > 8 {
            return PRIV_NONE;
        }
        let s = self.base(b, t.a) as usize;
        if s == NONE as usize || self.sesc[s] || self.wat[s + 1] - self.wat[s] > SLOT_WRITES_MAX {
            return PRIV_NONE;
        }
        let off = self.base_off(t.a) + (t.c as i32) as i64;
        let end = off + sz;
        let mut have = false;
        let mut byte: u64 = 0;
        let mut dom = false;
        for q in self.wat[s]..self.wat[s + 1] {
            let w = self.wl[q as usize];
            if w.off < end && off < w.end {
                if w.fill == NONE || w.off > off || w.end < end {
                    return PRIV_NONE;
                }
                let f = b.insts[w.fill as usize];
                if f.op != O_MEMSET || (f.aux & MEM_VOLATILE) != 0 {
                    return PRIV_NONE;
                }
                let fb = int_bits(b, self.val(f.b));
                if fb.is_none() {
                    return PRIV_NONE;
                }
                let bv = fb.unwrap() & 0xFF;
                if have && bv != byte {
                    return PRIV_NONE;
                }
                have = true;
                byte = bv;
                dom = dom || w.blk == k && w.fill < i || w.blk != k && self.dominates(w.blk, k);
            }
        }
        if !have || !dom {
            return PRIV_NONE;
        }
        return self.constant(b, t.ty, byte * 0x0101010101010101u64 & width_mask(t.ty, pk.ptr_bytes));
    }

    pub(module) const fn copy_source(self: &Self, pk: &Package, b: &Body, k: u32, i: u32, t: Inst) (Value, u32) {
        let (src, rel, _) = self.copy_of(b, k, i, t.a, t.c as i32, type_bytes(t.ty, pk.ptr_bytes));
        return (src, rel);
    }

    pub(module) fn copy_fed(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: Inst) Value {
        let s = self.base(b, t.a) as usize;
        if s == NONE as usize || self.sesc[s] || self.wat[s + 1] - self.wat[s] > SLOT_WRITES_MAX || (t.aux & MEM_BLOCK) != 0 {
            return PRIV_NONE;
        }
        let off = self.base_off(t.a) + (t.c as i32) as i64;
        let end = off + type_bytes(t.ty, pk.ptr_bytes) as i64;
        let mut one = NONE;
        for q in self.wat[s]..self.wat[s + 1] {
            let w = self.wl[q as usize];
            if w.off < end && off < w.end {
                if one != NONE || w.copy == NONE || off < w.off || w.end < end {
                    return PRIV_NONE;
                }
                one = q;
            }
        }
        if one == NONE {
            return PRIV_NONE;
        }
        let w = self.wl[one as usize];
        if w.blk == k && w.copy >= i || w.blk != k && !self.dominates(w.blk, k) {
            return PRIV_NONE;
        }
        let c = b.insts[w.copy as usize];
        let rel = off - w.off;
        if c.op != O_MEMCPY || self.repl[w.copy as usize] != VNONE || self.base(b, c.a) != s as u32 || (c.aux & MEM_VOLATILE) != 0 || int_bits(
            b,
            c.c,
        ).is_none() || w.end - w.off >= 1i64 << 31 || self.base(b, c.b) == s as u32 {
            return PRIV_NONE;
        }
        let src = self.val(c.b);
        if w.blk != k && src != VNONE && self.inner[k as usize] == self.inner[w.blk as usize] && self.copy_src_clean(
            pk,
            b,
            w.copy,
            w.blk,
            k,
            i,
            src,
            w.end - w.off,
            true,
        ) {
            let mut u = t;
            u.aux = u.aux & ~(MEM_TBAA | 15);
            u.a = src;
            u.c = rel as u32;
            b.insts[i as usize] = u;
            self.his_ready = false;
            self.rewrote = true;
            return PRIV_REWRITTEN;
        }
        let key = w.copy as u64 << 32 | rel as u64;
        for q in 0..self.fed_key.len() {
            if self.fed_key[q] == key && self.fed_ty[q] == t.ty {
                let fv = self.fed_v[q];
                let fb = self.blk_of[fv as usize];
                if (fb == w.blk || fb != k && self.dominates(fb, k)) && (w.blk != k || (b.insts[fv as usize].aux & (MEM_BOOL | MEM_RANGE)) == (t.aux & (MEM_BOOL | MEM_RANGE)) && b.insts[fv as usize].b == t.b) {
                    return fv;
                }
            }
        }
        let mut hoist_blk = w.blk;
        if w.blk != k && src != VNONE && self.inner[k as usize] == self.inner[w.blk as usize] {
            let mut dk = self.idom[k as usize];
            for _ in 0..16u32 {
                if dk == NONE || dk == w.blk || !self.dominates(w.blk, dk) {
                    break;
                }
                if self.inner[dk as usize] == self.inner[w.blk as usize] && self.dom_chain_intact(b, w.blk, dk, true) {
                    let bdk = b.blocks[dk as usize];
                    let tdk = bdk.start + bdk.len - 1;
                    if self.copy_src_clean(pk, b, w.copy, w.blk, dk, tdk, src, w.end - w.off, false) {
                        hoist_blk = dk;
                        break;
                    }
                }
                dk = self.idom[dk as usize];
            }
        }
        let mut u = if w.blk == k {
            t
        } else {
            unguarded(t)
        };
        u.aux = u.aux & ~(MEM_TBAA | 15);
        u.a = self.val(c.b);
        u.c = rel as u32;
        let v = if hoist_blk == w.blk {
            self.before(b, w.blk, w.copy, u)
        } else {
            let bdk = b.blocks[hoist_blk as usize];
            let tdk = bdk.start + bdk.len - 1;
            let nv = b.push_at(u, tdk);
            self.repl.push(VNONE);
            self.frepl.push(VNONE);
            self.moved.push(true);
            self.blk_of.push(hoist_blk);
            self.hoisted.push(hoist_blk as u64 << 32 | nv as u64);
            nv
        };
        self.fed_key.push(key);
        self.fed_ty.push(t.ty);
        self.fed_v.push(v);
        self.rewrote = true;
        return v;
    }

    pub(module) const fn copy_of(self: &Self, b: &Body, k: u32, i: u32, a: Value, at: i64, n: i64) (Value, u32, u32) {
        let s = self.base(b, a) as usize;
        if s == NONE as usize || self.sesc[s] || self.wat[s + 1] - self.wat[s] > SLOT_WRITES_MAX {
            return (VNONE, 0u32, NONE);
        }
        let off = self.base_off(a) + at;
        let end = off + n;
        let mut one = NONE;
        for q in self.wat[s]..self.wat[s + 1] {
            let w = self.wl[q as usize];
            if w.off < end && off < w.end {
                if one != NONE || w.copy == NONE || off < w.off || w.end < end {
                    return (VNONE, 0u32, NONE);
                }
                one = q;
            }
        }
        if one == NONE {
            return (VNONE, 0u32, NONE);
        }
        let w = self.wl[one as usize];
        if w.blk == k && w.copy >= i || w.blk != k && !self.dominates(w.blk, k) {
            return (VNONE, 0u32, NONE);
        }
        let c = b.insts[w.copy as usize];
        let s2 = self.base(b, c.b) as usize;
        if s2 == NONE as usize || self.sesc[s2] || (c.aux & MEM_VOLATILE) != 0 {
            return (VNONE, 0u32, NONE);
        }
        let rel = off - w.off;
        let so = self.base_off(c.b) + rel;
        let se = so + (end - off);
        for q in self.wat[s2]..self.wat[s2 + 1] {
            let x = self.wl[q as usize];
            if x.off < se && so < x.end {
                return (VNONE, 0u32, NONE);
            }
        }
        if rel > 0x7FFFFFFF {
            return (VNONE, 0u32, NONE);
        }
        return (c.b, rel as u32, w.copy);
    }

    pub(module) fn private_splat(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: Inst) Value {
        let n = lanes(t.ty);
        if !is_vec(t.ty) || n == 0 || n > 64 {
            return VNONE;
        }
        let s = self.base(b, t.a) as usize;
        if s == NONE as usize || self.sesc[s] || self.wat[s + 1] - self.wat[s] > SLOT_WRITES_MAX {
            return VNONE;
        }
        let lt = lane_type(t.ty);
        let eb = type_bytes(lt, pk.ptr_bytes) as i64;
        if eb <= 0 {
            return VNONE;
        }
        let off = self.base_off(t.a) + (t.c as i32) as i64;
        let end = off + type_bytes(t.ty, pk.ptr_bytes) as i64;
        let mut v = VNONE;
        let mut cvalid = false;
        let mut cval: u64 = 0;
        let mut seen: u64 = 0;
        let all_lanes = ~0u64 >> (64 - n) as u64;
        for q in self.wat[s]..self.wat[s + 1] {
            let w = self.wl[q as usize];
            if w.copy != NONE {
                if w.off < end && off < w.end {
                    return VNONE;
                }
                continue;
            }
            let widx = ast::pick(w.fill != NONE, w.fill, w.inst);
            if widx == NONE {
                return VNONE;
            }
            if self.repl[widx as usize] == DROPPED {
                continue;
            }
            let wi = b.insts[widx as usize];
            if w.fill != NONE && wi.op == O_MEMSET {
                if w.off >= end || off >= w.end {
                    continue;
                }
                let f = wi;
                if (f.aux & MEM_VOLATILE) != 0 || w.blk == k && w.fill >= i || w.blk != k && !self.dominates(w.blk, k) {
                    return VNONE;
                }
                let lo = w.off.max(off);
                let hi = w.end.min(end);
                if (lo - off) % eb != 0 || (hi - off) % eb != 0 {
                    return VNONE;
                }
                let l0 = ((lo - off) / eb) as u32;
                let l1 = ((hi - off) / eb) as u32;
                let lmask = ~0u64 >> (64 - (l1 - l0)) as u64 << l0 as u64;
                let fv = self.val(f.b);
                if eb == 1 && !cvalid && seen == 0 {
                    v = fv;
                } else {
                    let fb = int_bits(b, fv);
                    if fb.is_none() {
                        return VNONE;
                    }
                    let b0 = fb.unwrap() & 0xFF;
                    if b0 != 0 && !is_int(lt) {
                        return VNONE;
                    }
                    let lv = if b0 == 0 {
                        0u64
                    } else {
                        b0 * 0x0101010101010101u64 & width_mask(lt, pk.ptr_bytes)
                    };
                    if cvalid && cval != lv {
                        return VNONE;
                    }
                    if v != VNONE && int_bits(b, v) != Some(lv) && float_const(b, v) != Some(lv) {
                        return VNONE;
                    }
                    cvalid = true;
                    cval = lv;
                }
                if (seen & lmask) != 0 {
                    return VNONE;
                }
                seen |= lmask;
                continue;
            }
            if wi.op != O_STORE {
                if w.off < end && off < w.end {
                    return VNONE;
                }
                continue;
            }
            let st = wi;
            let sa = self.val_known(st.a);
            let roff = if sa != VNONE && self.base(b, sa) == s as u32 {
                self.base_off(sa) + (st.c as i32) as i64
            } else {
                w.off
            };
            let rend = roff + type_bytes(b.type_of(st.b), pk.ptr_bytes) as i64;
            if roff >= end || off >= rend {
                continue;
            }
            if roff < off || rend > end || (roff - off) % eb != 0 || (rend - off) % eb != 0 {
                return VNONE;
            }
            if w.blk == k && widx >= i || w.blk != k && !self.dominates(w.blk, k) {
                return VNONE;
            }
            let l0 = ((roff - off) / eb) as u32;
            let l1 = ((rend - off) / eb) as u32;
            let lmask = ~0u64 >> (64 - (l1 - l0)) as u64 << l0 as u64;
            if (seen & lmask) != 0 {
                return VNONE;
            }
            let x = self.val(st.b);
            let xty = b.type_of(st.b);
            if rend - roff == eb && xty == lt {
                if let Some(kc) = int_bits(b, x) {
                    let km = kc & width_mask(lt, pk.ptr_bytes);
                    if cvalid && cval != km || v != VNONE && int_bits(b, v) != Some(km) {
                        return VNONE;
                    }
                    cvalid = true;
                    cval = km;
                    if v == VNONE {
                        v = x;
                    }
                } else if let Some(fc) = float_const(b, x) {
                    if cvalid && cval != fc || v != VNONE && float_const(b, v) != Some(fc) {
                        return VNONE;
                    }
                    cvalid = true;
                    cval = fc;
                    if v == VNONE {
                        v = x;
                    }
                } else {
                    if cvalid || v != VNONE && x != v {
                        return VNONE;
                    }
                    v = x;
                }
                seen |= lmask;
                continue;
            }
            if !is_vec(xty) || (x & (VPARAM | VFLAG)) != 0 || x == VNONE {
                return VNONE;
            }
            let xi = b.insts[x as usize];
            if xi.op == O_SPLAT && b.type_of(xi.a) == lt {
                let sv = self.val(xi.a);
                if let Some(kc) = int_bits(b, sv) {
                    let km = kc & width_mask(lt, pk.ptr_bytes);
                    if cvalid && cval != km || v != VNONE && int_bits(b, v) != Some(km) {
                        return VNONE;
                    }
                    cvalid = true;
                    cval = km;
                } else if let Some(fc) = float_const(b, sv) {
                    if cvalid && cval != fc || v != VNONE && float_const(b, v) != Some(fc) {
                        return VNONE;
                    }
                    cvalid = true;
                    cval = fc;
                } else {
                    if cvalid || v != VNONE && sv != v {
                        return VNONE;
                    }
                    v = sv;
                }
                seen |= lmask;
                continue;
            }
            if lane_type(xty) == lt {
                let kv = if is_int(lt) {
                    splat_of(b, x)
                } else if lt == T_F32 || lt == T_F64 {
                    float_splat(b, x)
                } else {
                    Option::<u64>::None
                };
                if let Some(sv) = kv {
                    let km = if is_int(lt) {
                        sv & width_mask(lt, pk.ptr_bytes)
                    } else {
                        sv
                    };
                    if cvalid && cval != km || v != VNONE && int_bits(b, v) != Some(km) && float_const(b, v) != Some(km) {
                        return VNONE;
                    }
                    cvalid = true;
                    cval = km;
                    seen |= lmask;
                    continue;
                }
            }
            if zero_vec(b, x) && (is_int(lt) || lt == T_F32 || lt == T_F64) {
                if cvalid && cval != 0 || v != VNONE && int_bits(b, v) != Some(0) && float_const(b, v) != Some(0) {
                    return VNONE;
                }
                cvalid = true;
                cval = 0;
                seen |= lmask;
                continue;
            }
            return VNONE;
        }
        if seen != all_lanes {
            return VNONE;
        }
        if v != VNONE {
            return v;
        }
        if !cvalid {
            return VNONE;
        }
        if lt == T_F32 || lt == T_F64 {
            return self.fconst_of(b, lt, cval);
        }
        if is_int(lt) {
            return self.constant(b, lt, cval);
        }
        return VNONE;
    }

    pub(module) fn privates(self: &mut Self, pk: &Package, b: &Body) {
        let ni = b.insts.len();
        fill(&mut self.pesc, b.slots.len(), false);
        fill(&mut self.pleak, b.slots.len(), false);
        self.sl_ev_i.truncate(0);
        self.sl_ev_k.truncate(0);
        self.sl_ev_m.truncate(0);
        if b.slots.len() == 0 || (self.body_ops & OF_SLOTADDR) == 0 {
            self.pder.truncate(0);
            return;
        }
        fill(&mut self.pder, ni, NONE);
        fill(&mut self.slot_mask, (ni + 63) / 64, 0);
        let sm_mut = self.slot_mask.as_mut_slice();
        let mut any_slot = false;
        for q in 0..self.order.len() {
            let k = self.order[q] as usize;
            if (self.blk_ops[k] & (OF_SLOTADDR | OF_PTRADD)) == 0 {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_SLOTADDR {
                    self.pder[i as usize] = t.a;
                    sm_mut[(i >> 6) as usize] |= 1u64 << (i & 63) as u64;
                    any_slot = true;
                } else if t.op == O_PTRADD && (t.a & (VPARAM | VFLAG)) == 0 && t.a < ni as u32 {
                    let pd = self.pder[t.a as usize];
                    if pd != NONE {
                        self.pder[i as usize] = pd;
                        sm_mut[(i >> 6) as usize] |= 1u64 << (i & 63) as u64;
                    }
                }
            }
        }
        if !any_slot {
            self.pder.truncate(0);
            return;
        }
        let sm_p = self.slot_mask.as_slice();
        let ops_p = self.ops.as_slice();
        let ni32 = ni as u32;
        let nb = b.blocks.len();
        for k in 0..nb {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let u0 = self.ops_at[i as usize];
                let u1 = self.ops_at[i as usize + 1];
                if u0 == u1 {
                    continue;
                }
                let mut hit = false;
                let mut t = Inst { op: 0, ty: 0, aux: 0, a: 0, b: 0, c: 0 };
                let mut fl: u32 = 0;
                let mut priv_addr = false;
                let mut is_call = false;
                let mut call_loaded = false;
                let mut call_esc: u64 = 0;
                let mut call_np: u32 = 0;
                let mut se_mask: u64 = 0;
                for u in u0..u1 {
                    let v = ops_p[u as usize];
                    if likely(
                        (v & (VPARAM | VFLAG)) != 0 || v >= ni32 || (sm_p[(v >> 6) as usize] >> (v & 63) as u64 & 1) == 0,
                    ) {
                        continue;
                    }
                    let q = self.pder[v as usize];
                    if !hit {
                        t = b.insts[i as usize];
                        fl = op_flags(t.op);
                        priv_addr = (fl & OF_PRIV_ADDR_OP) != 0;
                        is_call = t.op == O_CALL;
                        hit = true;
                    }
                    let addr = priv_addr && (t.op == O_LOAD && t.a == v && u == u0 || t.op == O_STORE && t.a == v && t.b != v || t.op == O_MEMCPY && (t.a == v || t.b == v) && t.c != v || t.op == O_MEMSET && t.a == v && t.b != v && t.c != v || t.op == O_PTRADD && t.a == v && t.b != v);
                    if !addr || (fl & (OF_LOAD | OF_STORE)) != 0 && (t.aux & MEM_VOLATILE) != 0 {
                        self.pesc[q as usize] = true;
                        let sys_nocap = t.op == O_SYS && sys_no_escape_ptr(t.aux) && u == u0 && v == t.a;
                        if !sys_nocap && !arg_copied(pk, b, t, v) && !self.call_no_escape(pk, b, t, v) && t.op != O_VOP {
                            self.pleak[q as usize] = true;
                        }
                    }
                    if q < 64 {
                        let addr_s = priv_addr && (t.op == O_LOAD || t.op == O_STORE || t.op == O_PTRADD) && u == u0 && v == t.a;
                        let mem_s = priv_addr && (t.op == O_MEMCPY && u < u0 + 2 || t.op == O_MEMSET && u == u0) && (v == t.a || v == t.b && t.op == O_MEMCPY);
                        let sys_s = t.op == O_SYS && sys_no_escape_ptr(t.aux) && u == u0 && v == t.a;
                        if !addr_s && !mem_s && !sys_s {
                            let mut esc_s = true;
                            if is_call {
                                if !call_loaded {
                                    call_esc = self.call_esc(pk, b, t);
                                    call_np = b.pool[t.b as usize];
                                    call_loaded = true;
                                }
                                let ak = u - u0;
                                let byval = ak < call_np && (b.pool[(t.b + 3 + ak) as usize] & AGG) != 0 && b.pool[(b.pool[(t.b + 3 + ak) as usize] & ~AGG) as usize] <= pk.arg_copy;
                                let nocap = ak < 64 && (call_esc >> ak as u64 & 1) == 0;
                                if byval || nocap {
                                    esc_s = false;
                                }
                            }
                            if esc_s {
                                se_mask |= 1u64 << q as u64;
                            }
                        }
                    }
                }
                if se_mask != 0 {
                    self.sl_ev_i.push(i);
                    self.sl_ev_k.push(k as u32);
                    self.sl_ev_m.push(se_mask);
                }
            }
        }
    }

    pub(module) const fn object(self: &Self, pk: &Package, b: &Body, a: Value) u32 {
        if (a & (VPARAM | VFLAG)) != 0 {
            return NONE;
        }
        let s = if a as usize < self.pder.len() {
            self.pder[a as usize]
        } else {
            NONE
        };
        if s != NONE {
            return s | ast::pick(self.pesc[s as usize], lu::OBJ_SLOT, lu::OBJ_PRIVATE);
        }
        let mut v = a;
        for _ in 0..FRAME_DEPTH {
            let t = b.insts[v as usize];
            if t.op == O_SYMADDR {
                let s = b.syms[t.a as usize];
                let y = pk.syms[s as usize];
                return ast::pick(y.kind != SK_FUNC && !y.ext, s, NONE);
            }
            if named_alloc(pk, b, t) == ALLOC_FRESH && !grows_block(pk, b, t) && t.ty == T_PTR && v < lu::OBJ_FRESH {
                return v | lu::OBJ_FRESH;
            }
            if t.op != O_PTRADD || (t.a & (VPARAM | VFLAG)) != 0 {
                return NONE;
            }
            v = t.a;
        }
        return NONE;
    }

    pub(module) const fn der_slot(self: &Self, b: &Body, v: Value) u32 {
        let mut x = v;
        for _ in 0..8 {
            if x == VNONE || (x & (VPARAM | VFLAG)) != 0 {
                return NONE;
            }
            if x as usize < self.pder.len() {
                return self.pder[x as usize];
            }
            let t = b.insts[x as usize];
            if t.op == O_SLOTADDR {
                return t.a;
            }
            if t.op != O_PTRADD {
                return NONE;
            }
            x = t.a;
        }
        return NONE;
    }

    @always_inline
    pub(module) const fn private(self: &Self, t: Inst) bool {
        if (op_flags(t.op) & OF_PRIVATE_OP) == 0 || (t.a & (VPARAM | VFLAG)) != 0 || t.a as usize >= self.pder.len() {
            return false;
        }
        let s = self.pder[t.a as usize];
        return s != NONE && !self.pesc[s as usize] && (t.aux & MEM_VOLATILE) == 0;
    }

    @always_inline
    pub(module) const fn recall(self: &Self, addr: u32, off: u32, ty: u8, state: u32, tag: u8) Value {
        if self.mem.len() == 0 {
            return VNONE;
        }
        return self.recall_nonempty(addr, off, ty, state, tag);
    }

    @noinline
    const fn recall_nonempty(self: &Self, addr: u32, off: u32, ty: u8, state: u32, tag: u8) Value {
        let found = switch self.mem.get(&place_hash(addr, off, ty, state, tag)) {
            Some(v) => *v,
            None => NONE,
        };
        if found == NONE {
            return VNONE;
        }
        let p = self.places[found as usize];
        return ast::pick(p.addr == addr && p.off == off && p.ty == ty && p.tag == tag && p.state == state, p.val, VNONE);
    }

    pub(module) fn recall_part(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: Inst, st: u32) Value {
        let n = type_bytes(t.ty, pk.ptr_bytes) as i64;
        if !(is_int(t.ty) || t.ty == T_PTR || t.ty == T_F32) || n > 4 {
            return VNONE;
        }
        let off = (t.c as i32) as i64;
        if (self.wide_mask >> (t.a & 63) as u64 & 1) != 0 {
            let wides: [u8; 3] = [T_I64, T_I32, T_I16];
            for w in wides {
                let m = type_bytes(w, pk.ptr_bytes) as i64;
                if m <= n {
                    continue;
                }
                for d in 0..m - n + 1 {
                    let o0 = off + n - m + d;
                    let v0 = self.recall(t.a, (o0 as i32) as u32, w, st, 0);
                    if v0 == VNONE {
                        continue;
                    }
                    let v = self.val(v0);
                    if v == VNONE || v == DROPPED {
                        continue;
                    }
                    let mut x = v;
                    if off != o0 {
                        let sh = self.constant(b, w, ((off - o0) * 8) as u64);
                        x = self.before(b, k, i, Inst { op: O_LSHR, ty: w, aux: 0, a: v, b: sh, c: VNONE });
                    }
                    let ity = if is_int(t.ty) {
                        t.ty
                    } else {
                        int_type(n as u32)
                    };
                    x = self.before(b, k, i, Inst { op: O_TRUNC, ty: ity, aux: 0, a: x, b: VNONE, c: VNONE });
                    if t.ty == T_PTR {
                        return self.before(
                            b,
                            k,
                            i,
                            Inst { op: O_INTTOPTR, ty: T_PTR, aux: 0, a: x, b: VNONE, c: VNONE },
                        );
                    }
                    if t.ty == T_F32 {
                        return self.before(b, k, i, Inst { op: O_BITCAST, ty: T_F32, aux: 0, a: x, b: VNONE, c: VNONE });
                    }
                    return x;
                }
            }
        }
        if !is_int(t.ty) {
            return VNONE;
        }
        if (t.aux & MEM_VOLATILE) == 0 && t.a != VNONE && (t.a & VFLAG) == 0 && !view_word(b, t) {
            let bk = b.blocks[k as usize];
            let end = bk.start + bk.len - 1;
            let mut j = i + 1;
            let mut steps: u32 = 0;
            while j < end && steps < 16 {
                if self.moved[j as usize] || self.repl[j as usize] != VNONE {
                    j += 1;
                    continue;
                }
                steps += 1;
                let u = b.insts[j as usize];
                if u.op == O_LOAD && (u.aux & MEM_VOLATILE) == 0 && self.val(u.a) == t.a {
                    if is_int(u.ty) && u.ty != T_I128 && u.ty != T_PTR && tbaa(u) == tbaa(t) {
                        let m = type_bytes(u.ty, pk.ptr_bytes) as i64;
                        let uoff = (u.c as i32) as i64;
                        if m > n && uoff <= off && off + n <= uoff + m {
                            let w = self.before(
                                b,
                                k,
                                i,
                                Inst { op: O_LOAD, ty: u.ty, aux: u.aux, a: t.a, b: VNONE, c: u.c },
                            );
                            self.remember(t.a, u.c, u.ty, w, st, self.member(i), 0);
                            let mut x = w;
                            if off != uoff {
                                let sh = self.constant(b, u.ty, ((off - uoff) * 8) as u64);
                                x = self.before(b, k, i, Inst { op: O_LSHR, ty: u.ty, aux: 0, a: w, b: sh, c: VNONE });
                            }
                            return self.before(
                                b,
                                k,
                                i,
                                Inst { op: O_TRUNC, ty: t.ty, aux: 0, a: x, b: VNONE, c: VNONE },
                            );
                        }
                    }
                    j += 1;
                    continue;
                }
                if pure_op(u.op) && speculable(pk, b, u) {
                    j += 1;
                    continue;
                }
                break;
            }
        }
        return VNONE;
    }

    pub(module) fn remember(self: &mut Self, addr: u32, off: u32, ty: u8, v: Value, state: u32, mem: u64, tag: u8) {
        if tag == 0 && (ty == T_I16 || ty == T_I32 || ty == T_I64) {
            self.wide_mask |= 1u64 << (addr & 63) as u64;
        }
        let idx = self.places.len() as u32;
        if unlikely(self.recent_cap > RECENT_MAX) {
            let mut slot = self.recent.len();
            for r in 0..self.recent.len() {
                let q = self.places[self.recent[r] as usize];
                if q.addr == addr && q.off == off && q.ty == ty && q.tag == tag {
                    slot = r;
                    break;
                }
            }
            if slot < self.recent.len() {
                self.recent[slot] = idx;
            } else {
                if self.recent.len() >= self.recent_cap {
                    let _ = self.recent.remove(0);
                }
                self.recent.push(idx);
            }
        } else {
            if self.recent.len() == RECENT_MAX {
                let _ = self.recent.remove(0);
            }
            self.recent.push(idx);
        }
        self.enter(LOG_MEM, place_hash(addr, off, ty, state, tag), idx);
        self.places.push(Place { addr: addr, off: off, ty: ty, tag: tag, state: state, val: v, mem: mem });
    }

    // Carries unaffected `recent` places across write `i` strictly within each place's own TBAA tag (`0` for untagged)
    // so an untagged place killed by a tagged write cannot be resurrected by a later untagged write.
    @always_inline
    pub(module) fn carry(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32) {
        let n = self.recent.len();
        if n == 0 {
            return;
        }
        let mut first: usize = n;
        for r in 0..n {
            let p = self.places[self.recent[r] as usize];
            let g1 = p.tag as usize;
            if self.tbefore[g1] == p.state && self.tstate[g1] != p.state {
                first = r;
                break;
            }
        }
        if first == n {
            return;
        }
        self.carry_slow(pk, b, k, i, first, n);
    }

    @noinline
    fn carry_slow(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, first: usize, n: usize) {
        let t = b.insts[i as usize];
        let wb = self.read_bits(pk, b, i, t);
        let inside = wb & self.sbits & self.member(i);
        let is_store = t.op == O_STORE;
        let is_memop = (t.op == O_MEMCPY || t.op == O_MEMSET) && (t.aux & MEM_VOLATILE) == 0;
        let mem_sz = if is_memop {
            int_bits(b, t.c)
        } else {
            Option::<u64>::None
        };
        let is_call = t.op == O_CALL;
        let is_plain_store = is_store && (t.aux & MEM_VOLATILE) == 0;
        let has_range = is_plain_store || mem_sz.is_some() && mem_sz.unwrap() <= 1u64 << 48;
        let tlo = if is_store {
            (t.c as i32) as i64
        } else {
            0i64
        };
        let t_bytes = if is_store {
            type_bytes(b.type_of(t.b), pk.ptr_bytes) as i64
        } else if mem_sz.is_some() && mem_sz.unwrap() <= 1u64 << 48 {
            mem_sz.unwrap() as i64
        } else {
            0i64
        };
        let (tbase, toff) = if has_range {
            address_of(b, t.a)
        } else {
            (VNONE, 0i64)
        };
        let has_sl = self.pder.len() != 0 && (self.sl_at.len() == 0 || i as usize < self.sl_at.len());
        for r in first..n {
            let p = self.places[self.recent[r] as usize];
            let g1 = p.tag as usize;
            let to = ast::pick(self.tbefore[g1] == p.state && self.tstate[g1] != p.state, self.tstate[g1], NONE);
            if to == NONE {
                continue;
            }
            let c = self.class(p.addr);
            let other_class = c < CL_MANY && (class_bit(c) & self.sbits) == 0 && (wb & class_bit(c)) == 0 && (inside & ~p.mem) == 0;
            let mut ok = other_class;
            let mut lo: i64 = 0;
            let mut hi: i64 = 0;
            if !ok {
                lo = p.off as i32;
                let p_bytes = type_bytes(p.ty, pk.ptr_bytes) as i64;
                hi = lo + p_bytes;
                let mut other_bytes = is_store && t.a == p.addr && (tlo >= hi || lo >= tlo + t_bytes);
                if has_range && !other_bytes {
                    let (pbase, poff) = address_of(b, p.addr);
                    other_bytes = tbase == pbase && (toff + tlo >= poff + hi || poff + lo >= toff + tlo + t_bytes);
                }
                ok = other_bytes || is_call && self.call_apart(pk, b, i, t, p.addr, lo, hi) || has_sl && self.slot_apart(
                    pk,
                    b,
                    i,
                    t,
                    p.addr,
                    lo,
                    hi,
                );
            }
            if ok {
                if !is_store || t.a != p.addr || self.recall(p.addr, p.off, p.ty, to, p.tag) == VNONE {
                    self.remember(p.addr, p.off, p.ty, p.val, to, p.mem, p.tag);
                }
            } else if is_store && t.a == p.addr && g1 == 0 {
                let mid0 = tlo.max(lo).min(hi);
                let mid1 = (tlo + t_bytes).max(lo).min(hi);
                self.constant_rest(b, p, lo, mid0);
                self.constant_rest(b, p, mid1, hi);
                self.value_rest(b, k, i, p, lo, mid0);
                self.value_rest(b, k, i, p, mid1, hi);
            }
        }
    }

    @noinline
    pub(module) fn carry_private(self: &mut Self, pk: &Package, b: &Body, i: u32, pbefore: u32) {
        let n = self.recent.len();
        let to = self.pstate;
        if n == 0 || to == pbefore {
            return;
        }
        let t = b.insts[i as usize];
        let ts = self.der_slot(b, t.a);
        if ts == NONE {
            return;
        }
        let is_store = t.op == O_STORE;
        let mem_sz = if t.op == O_MEMCPY || t.op == O_MEMSET {
            int_bits(b, t.c)
        } else {
            Option::<u64>::None
        };
        let has_range = is_store || mem_sz.is_some() && mem_sz.unwrap() <= 1u64 << 48;
        let tlo = if is_store {
            (t.c as i32) as i64
        } else {
            0i64
        };
        let t_bytes = if is_store {
            type_bytes(b.type_of(t.b), pk.ptr_bytes) as i64
        } else if mem_sz.is_some() && mem_sz.unwrap() <= 1u64 << 48 {
            mem_sz.unwrap() as i64
        } else {
            0i64
        };
        let (tbase, toff) = if has_range {
            address_of(b, t.a)
        } else {
            (VNONE, 0i64)
        };
        let mut keep: [u32; 32] = [0; 32];
        let mut nk: usize = 0;
        for r in 0..n {
            let pidx = self.recent[r];
            let p = self.places[pidx as usize];
            if p.state != pbefore || p.tag != 0 || p.ty == T_NONE {
                continue;
            }
            let ps = self.der_slot(b, p.addr);
            let mut ok = ps != NONE && ps != ts;
            if !ok && has_range && ps == ts {
                let lo = p.off as i32;
                let hi = lo + type_bytes(p.ty, pk.ptr_bytes) as i64;
                let (pbase, poff) = address_of(b, p.addr);
                ok = tbase == pbase && (toff + tlo >= poff + hi || poff + lo >= toff + tlo + t_bytes);
            }
            if ok && nk < 32 {
                keep[nk] = pidx;
                nk += 1;
            }
        }
        for q in 0..nk {
            let p = self.places[keep[q] as usize];
            if !is_store || t.a != p.addr || self.recall(p.addr, p.off, p.ty, to, 0) == VNONE {
                self.remember(p.addr, p.off, p.ty, p.val, to, p.mem, 0);
            }
        }
    }

    const fn call_only_other_slots(self: &Self, pk: &Package, b: &Body, u: Inst, addr: Value) bool {
        if u.op != O_CALL {
            return false;
        }
        let cfx = self.call_fx(pk, b, u);
        if (cfx & FX_WRITE) != 0 {
            return false;
        }
        let aslot = self.der_slot(b, addr);
        if (cfx & FX_PREEMPT) != 0 && (aslot == NONE || self.pleak[aslot as usize]) {
            return false;
        }
        let cwargs = self.call_wargs(pk, b, u);
        let np = b.pool[u.b as usize];
        let agg_ret = (b.pool[u.b as usize + 2] & AGG) != 0;
        for q in 0..u.aux as u32 {
            let writes_q = if q < np {
                q >= 64 || (cwargs >> q as u64 & 1) != 0
            } else {
                agg_ret && q == np || q >= 64
            };
            if !writes_q {
                continue;
            }
            let v = b.pool[(u.c + q) as usize];
            let vs = self.der_slot(b, v);
            if vs == NONE || self.pleak[vs as usize] || vs == aslot {
                return false;
            }
        }
        return true;
    }

    const fn write_apart_range(
        self: &Self,
        pk: &Package,
        b: &Body,
        wi: u32,
        addr: Value,
        lo: i64,
        hi: i64,
        mem: u64,
        g1: usize,
        tagged: bool,
    ) bool {
        if wi as usize < self.repl.len() && self.repl[wi as usize] == DROPPED {
            return true;
        }
        let u = b.insts[wi as usize];
        if u.op == O_CALL && self.call_only_other_slots(pk, b, u, addr) {
            return true;
        }
        let wg = if (u.aux & MEM_VOLATILE) != 0 && (u.op == O_LOAD || u.op == O_STORE) {
            0usize
        } else {
            write_tag(pk, b, u)
        };
        if tagged && g1 != 0 && wg != 0 && wg != g1 {
            return true;
        }
        let c = self.class(addr);
        let wb = self.read_bits(pk, b, wi, u);
        let inside = wb & self.sbits & self.member(wi);
        if c < CL_MANY && (class_bit(c) & self.sbits) == 0 && (wb & class_bit(c)) == 0 && (inside & ~mem) == 0 {
            return true;
        }
        if u.op == O_STORE && (u.aux & MEM_VOLATILE) == 0 {
            let u_bytes = type_bytes(b.type_of(u.b), pk.ptr_bytes) as i64;
            let ulo = (u.c as i32) as i64;
            if u.a == addr && (ulo >= hi || lo >= ulo + u_bytes) {
                return true;
            }
            let (ubase, uoff) = address_of(b, u.a);
            let (pbase, poff) = address_of(b, addr);
            if ubase == pbase && (uoff + ulo >= poff + hi || poff + lo >= uoff + ulo + u_bytes) {
                return true;
            }
        } else if (u.op == O_MEMCPY || u.op == O_MEMSET) && (u.aux & MEM_VOLATILE) == 0 {
            if let Some(usz) = int_bits(b, u.c) {
                if usz <= 1u64 << 48 {
                    let (ubase, uoff) = address_of(b, u.a);
                    let (pbase, poff) = address_of(b, addr);
                    if ubase == pbase && (uoff >= poff + hi || poff + lo >= uoff + usz as i64) {
                        return true;
                    }
                }
            }
        }
        if (u.op == O_STORE || u.op == O_MEMCPY || u.op == O_MEMSET) && (u.aux & MEM_VOLATILE) == 0 {
            let ou = self.object(pk, b, u.a);
            if ou != NONE {
                let oa = self.object(pk, b, addr);
                if oa != NONE && ou != oa {
                    return true;
                }
            }
        }
        return u.op == O_CALL && self.call_apart(pk, b, wi, u, addr, lo, hi) || self.slot_apart(
            pk,
            b,
            wi,
            u,
            addr,
            lo,
            hi,
        );
    }

    // Proves an integer block parameter `v` is strictly nonzero at block `k`, either because every
    // incoming edge passes a nonzero value, or because every entry edge passes a positive constant
    // below a non-wrapping upper bound `bound` and every self-backedge increments `v` by a positive
    // constant step guarded by `arg <u bound` (or `NUW`).
    pub(module) fn param_nonzero(self: &Self, b: &Body, k: u32, v: Value, ptr: u32) bool {
        if v == VNONE || (v & VPARAM) == 0 {
            return false;
        }
        let ty = b.type_of(v);
        let bits = type_bits(ty, ptr);
        if !is_int(ty) || bits == 0 || bits > 64 {
            return false;
        }
        let mask = width_mask(ty, ptr);
        let p = v & ~VPARAM;
        let mut hk = k;
        let mut found = false;
        for _ in 0..5 {
            if hk as usize >= b.blocks.len() {
                break;
            }
            let hbk = b.blocks[hk as usize];
            if p >= hbk.param_start && p < hbk.param_start + hbk.param_len {
                found = true;
                break;
            }
            if hk == 0 || hk as usize >= self.idom.len() {
                break;
            }
            let next = self.idom[hk as usize];
            if next == NONE || next == hk {
                break;
            }
            hk = next;
        }
        if !found || hk == 0 || hk as usize + 1 >= self.pred_at.len() {
            return false;
        }
        let q = p - b.blocks[hk as usize].param_start;
        let mut pe = PredEdges::new(self, hk);
        let mut has_entry = false;
        let mut max_entry: u64 = 0;
        let mut entry_const_only = true;
        let mut max_step: u64 = 0;
        let mut bound_limit: u64 = u64::MAX;
        let mut need_bound = false;
        while pe.next(self, b, hk) {
            let e = pe.ed;
            let src = pe.pb;
            if q >= b.edge_nargs(e) {
                return false;
            }
            let raw_arg = b.edge_arg(e, q);
            let arg = self.val(raw_arg);
            if arg == VNONE || arg == DROPPED {
                return false;
            }
            if arg == v {
                continue;
            }
            if (arg & (VPARAM | VFLAG)) == 0 && arg as usize < b.insts.len() {
                let ai = b.insts[arg as usize];
                let aa = self.val(ai.a);
                let ab = self.val(ai.b);
                if ai.op == O_ADD && !is_vec(ai.ty) && (aa == v || ab == v) {
                    let other = ast::pick(aa == v, ab, aa);
                    if let Some(sc) = int_bits(b, other) {
                        let step = sc & mask;
                        if step != 0 {
                            if step > max_step {
                                max_step = step;
                            }
                            if (ai.aux & ARITH_NUW) != 0 {
                                continue;
                            }
                            // Check if `src` guards edge `e` with `arg <u bound` or `arg <=u bound - 1`.
                            let sbk = b.blocks[src as usize];
                            if sbk.len != 0 {
                                let st = b.insts[(sbk.start + sbk.len - 1) as usize];
                                let cond = self.val(st.a);
                                if st.op == O_BR && (st.b == e || st.c == e) && is_op(b, cond, O_ICMP) {
                                    let ci = b.insts[cond as usize];
                                    let ca = self.val(ci.a);
                                    let cb = self.val(ci.b);
                                    let taken_t = st.b == e;
                                    let mut ub: u64 = 0;
                                    let mut ok_b = false;
                                    if ca == arg {
                                        if let Some(bc) = int_bits(b, cb) {
                                            let bv = bc & mask;
                                            if taken_t && ci.aux == C_ULT || !taken_t && ci.aux == C_UGE {
                                                ub = bv;
                                                ok_b = true;
                                            } else if (taken_t && ci.aux == C_ULE || !taken_t && ci.aux == C_UGT) && bv < mask {
                                                ub = bv + 1;
                                                ok_b = true;
                                            } else if (taken_t && ci.aux == C_SLT || !taken_t && ci.aux == C_SGE) && bv <= mask >> 1 {
                                                ub = bv;
                                                ok_b = true;
                                            }
                                        }
                                    } else if cb == arg {
                                        if let Some(bc) = int_bits(b, ca) {
                                            let bv = bc & mask;
                                            if taken_t && ci.aux == C_UGT || !taken_t && ci.aux == C_ULE {
                                                ub = bv;
                                                ok_b = true;
                                            } else if (taken_t && ci.aux == C_UGE || !taken_t && ci.aux == C_ULT) && bv < mask {
                                                ub = bv + 1;
                                                ok_b = true;
                                            } else if (taken_t && ci.aux == C_SGT || !taken_t && ci.aux == C_SLE) && bv <= mask >> 1 {
                                                ub = bv;
                                                ok_b = true;
                                            }
                                        }
                                    }
                                    if ok_b && ub > 0 && ub - 1 <= mask - step {
                                        if ub < bound_limit {
                                            bound_limit = ub;
                                        }
                                        need_bound = true;
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if let Some(ec) = int_bits(b, arg) {
                let ev = ec & mask;
                if ev == 0 {
                    return false;
                }
                has_entry = true;
                if ev > max_entry {
                    max_entry = ev;
                }
            } else {
                if nonzero_int(b, arg, ptr) {
                    has_entry = true;
                    entry_const_only = false;
                } else {
                    return false;
                }
            }
        }
        if !has_entry {
            return false;
        }
        if need_bound {
            return entry_const_only && max_entry < bound_limit && max_step > 0 && bound_limit - 1 <= mask - max_step;
        }
        return true;
    }

    pub(module) fn recall_back(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: Inst, g: usize) Value {
        let bk = b.blocks[k as usize];
        if self.pre.len() > 32 {
            return VNONE;
        }
        for pe in 0..self.pre.len() {
            let e = self.pre[pe];
            let at = (e >> 32) as u32;
            if at >= bk.start && at <= i {
                let ins = b.insts[(e & 0xFFFFFFFF) as usize];
                if (op_flags(ins.op) & OF_MEM_WRITE) != 0 {
                    return VNONE;
                }
            }
        }
        let mem = self.member(i);
        let mut j = i;
        let mut steps: u32 = 0;
        let mut msteps: u32 = 0;
        while j > bk.start && steps < 128 && msteps < 32 {
            j -= 1;
            if self.moved[j as usize] || self.repl[j as usize] == DROPPED {
                continue;
            }
            let u = b.insts[j as usize];
            if u.op != O_LOAD && u.op != O_STORE && (op_flags(u.op) & OF_MEM_WRITE) == 0 {
                if self.repl[j as usize] == VNONE {
                    steps += 1;
                }
                continue;
            }
            steps += 1;
            msteps += 1;
            if u.op == O_STORE && (u.aux & MEM_VOLATILE) == 0 && self.val(u.a) == t.a && u.c == t.c {
                let uv = self.val(u.b);
                if uv == VNONE || uv == DROPPED {
                    return VNONE;
                }
                let uty = b.type_of(uv);
                if uty == t.ty {
                    return uv;
                }
                if t.ty == T_PTR && uty == int_type(pk.ptr_bytes) && int_bits(b, uv) == Some(0u64) {
                    return self.constant(b, T_PTR, 0);
                }
                return VNONE;
            }
            if u.op == O_LOAD && (u.aux & MEM_VOLATILE) == 0 && self.val(u.a) == t.a && u.c == t.c && u.ty == t.ty {
                let uv = self.val(j);
                if uv != VNONE && uv != DROPPED {
                    return uv;
                }
            }
            if u.op == O_LOAD && (u.aux & MEM_VOLATILE) != 0 {
                return VNONE;
            }
            if (op_flags(u.op) & OF_MEM_WRITE) != 0 && self.writes_inst(pk, b, u) {
                if !self.write_apart_place(pk, b, j, t.a, t.c, t.ty, mem, g) {
                    return VNONE;
                }
            }
        }
        if j == bk.start {
            return self.recall_join_global(pk, b, k, i, t, g, mem);
        }
        return VNONE;
    }

    const fn sym_place(b: &Body, ptr: Value, off: u32) (u32, i64) {
        let (base, poff) = address_of(b, ptr);
        if base != VNONE && (base & (VPARAM | VFLAG)) == 0 && base as usize < b.insts.len() {
            let bi = b.insts[base as usize];
            if bi.op == O_SYMADDR {
                return (b.syms[bi.a as usize], poff + (off as i32) as i64);
            }
        }
        return (NONE, 0);
    }

    const fn global_write_apart(
        self: &Self,
        pk: &Package,
        b: &Body,
        wi: u32,
        sym: u32,
        lo: i64,
        hi: i64,
        addr_k: Value,
        off_k: u32,
        ty: u8,
        mem: u64,
        g: usize,
    ) bool {
        if wi as usize < self.repl.len() && self.repl[wi as usize] == DROPPED {
            return true;
        }
        let u = b.insts[wi as usize];
        if !self.writes_inst(pk, b, u) || self.private(u) {
            return true;
        }
        if u.op == O_STORE && (u.aux & MEM_VOLATILE) == 0 {
            let (usym, uoff) = Opt::sym_place(b, self.val(u.a), u.c);
            if usym != NONE {
                if usym != sym {
                    return true;
                }
                let uend = uoff + type_bytes(b.type_of(u.b), pk.ptr_bytes) as i64;
                return uoff >= hi || lo >= uend;
            }
        } else if (u.op == O_MEMCPY || u.op == O_MEMSET) && (u.aux & MEM_VOLATILE) == 0 {
            let (usym, uoff) = Opt::sym_place(b, self.val(u.a), 0);
            if usym != NONE {
                if usym != sym {
                    return true;
                }
                if let Some(usz) = int_bits(b, u.c) {
                    if usz <= 1u64 << 48 {
                        return uoff >= hi || lo >= uoff + usz as i64;
                    }
                }
            }
        } else if u.op == O_CALL {
            if named_alloc(pk, b, u) == ALLOC_FREE || call_alloc(pk, b, u) == ALLOC_FREE {
                return true;
            }
            let cfx = self.call_fx(pk, b, u);
            if (cfx & (FX_WRITE | FX_PREEMPT)) == 0 {
                let mut safe = true;
                for q in 0..u.aux as u32 {
                    let av = self.val(b.pool[(u.c + q) as usize]);
                    if av == VNONE || (av & VFLAG) != 0 {
                        safe = false;
                        break;
                    }
                    if (av & VPARAM) == 0 && av as usize < b.insts.len() {
                        let aslot = self.der_slot(b, av);
                        if aslot != NONE && !self.pesc[aslot as usize] {
                            continue;
                        }
                        let (asym, _) = Opt::sym_place(b, av, 0);
                        if asym != NONE && asym != sym {
                            continue;
                        }
                    }
                    if !self.call_apart(pk, b, wi, u, addr_k, off_k as i32, (off_k as i32) as i64 + (hi - lo)) {
                        safe = false;
                        break;
                    }
                }
                if safe {
                    return true;
                }
            }
        }
        return self.write_apart_place(pk, b, wi, addr_k, off_k, ty, mem, g);
    }

    const fn blk_has_extra_writes(self: &Self, pk: &Package, b: &Body, blk: u32) bool {
        let bk = b.blocks[blk as usize];
        for pe in 0..self.pre.len() {
            let e = self.pre[pe];
            let at = (e >> 32) as u32;
            if at >= bk.start && at < bk.start + bk.len {
                let ins = b.insts[(e & 0xFFFFFFFF) as usize];
                if self.writes_inst(pk, b, ins) {
                    return true;
                }
            }
        }
        for he in 0..self.hoisted.len() {
            let e = self.hoisted[he];
            if (e >> 32) as u32 == blk {
                let ins = b.insts[(e & 0xFFFFFFFF) as usize];
                if self.writes_inst(pk, b, ins) {
                    return true;
                }
            }
        }
        return false;
    }

    fn pred_global_store(
        self: &mut Self,
        pk: &Package,
        b: &mut Body,
        k: u32,
        p0: u32,
        sym: u32,
        total_off: i64,
        ty: u8,
        g: usize,
        addr_k: Value,
        off_k: u32,
        mem: u64,
    ) Value {
        let nbytes = type_bytes(ty, pk.ptr_bytes) as i64;
        let lo = total_off;
        let hi = total_off + nbytes;
        let dom = self.idom[k as usize];
        let mut cur = p0;
        for hop in 0..4u32 {
            if cur == NONE || self.rpo[cur as usize] == NONE || cur == k || self.dominates(k, cur) || self.blk_has_extra_writes(
                pk,
                b,
                cur,
            ) {
                return VNONE;
            }
            let cb = b.blocks[cur as usize];
            if cb.len == 0 {
                return VNONE;
            }
            let mut j = cb.start + cb.len;
            let mut steps: u32 = 0;
            while j > cb.start && steps < 32 {
                j -= 1;
                if self.moved[j as usize] || self.repl[j as usize] == DROPPED {
                    continue;
                }
                steps += 1;
                let u = b.insts[j as usize];
                if u.op == O_STORE && (u.aux & MEM_VOLATILE) == 0 {
                    let (usym, uoff) = Opt::sym_place(b, self.val(u.a), u.c);
                    if usym == sym && uoff == total_off {
                        let uv = self.val(u.b);
                        if uv == VNONE || uv == DROPPED || (uv & VFLAG) != 0 {
                            return VNONE;
                        }
                        let uty = b.type_of(uv);
                        if uty == ty {
                            return uv;
                        }
                        if ty == T_PTR && uty == int_type(pk.ptr_bytes) && int_bits(b, uv) == Some(0u64) {
                            return self.constant(b, T_PTR, 0);
                        }
                        if (ty == T_F32 || ty == T_F64) && uty == ast::pick(ty == T_F64, T_I64, T_I32) {
                            if let Some(bits) = int_bits(b, uv) {
                                return self.fconst_of(b, ty, bits);
                            }
                        }
                        return VNONE;
                    }
                    if usym == sym {
                        let uend = uoff + type_bytes(b.type_of(u.b), pk.ptr_bytes) as i64;
                        if uoff < hi && lo < uend {
                            return VNONE;
                        }
                        continue;
                    }
                    if !self.global_write_apart(pk, b, j, sym, lo, hi, addr_k, off_k, ty, mem, g) {
                        return VNONE;
                    }
                    continue;
                }
                if u.op == O_LOAD && (u.aux & MEM_VOLATILE) != 0 {
                    return VNONE;
                }
                if (op_flags(u.op) & OF_MEM_WRITE) != 0 && self.writes_inst(pk, b, u) {
                    if !self.global_write_apart(pk, b, j, sym, lo, hi, addr_k, off_k, ty, mem, g) {
                        return VNONE;
                    }
                }
            }
            if j != cb.start || cur == dom || cur == 0 || hop == 3 {
                return VNONE;
            }
            let ps = self.pred_at[cur as usize];
            let pe = self.pred_at[cur as usize + 1];
            if pe == ps {
                return VNONE;
            }
            let nxt = self.preds[ps as usize];
            let mut same_p = true;
            for px in ps + 1..pe {
                if self.preds[px as usize] != nxt {
                    same_p = false;
                    break;
                }
            }
            if !same_p || nxt != dom && !self.dominates(dom, nxt) {
                return VNONE;
            }
            cur = nxt;
        }
        return VNONE;
    }

    @noinline
    fn recall_join_global(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: Inst, g: usize, mem: u64) Value {
        if k == 0 || self.inner[k as usize] == k || (t.aux & MEM_BLOCK) != 0 {
            return VNONE;
        }
        if !(is_int(t.ty) && t.ty != T_I128 || t.ty == T_PTR || t.ty == T_F32 || t.ty == T_F64) {
            return VNONE;
        }
        let (sym, total_off) = Opt::sym_place(b, t.a, t.c);
        if sym == NONE {
            return VNONE;
        }
        let p0 = self.pred_at[k as usize];
        let p1 = self.pred_at[k as usize + 1];
        if p1 - p0 < 2 || p1 - p0 > JOIN_PREDS {
            return VNONE;
        }
        let mut preds_u = StaticVector::<u32, 8>::new();
        for px in p0..p1 {
            let pr = self.preds[px as usize];
            if pr == k || self.rpo[pr as usize] == NONE || self.dominates(k, pr) {
                return VNONE;
            }
            if !preds_u.contains(&pr) {
                if preds_u.len() >= 8 {
                    return VNONE;
                }
                preds_u.push(pr);
            }
        }
        if preds_u.len() < 2 {
            return VNONE;
        }
        let mut vals = StaticVector::<Value, 8>::new();
        for r in 0..preds_u.len() {
            let v = self.pred_global_store(pk, b, k, preds_u[r], sym, total_off, t.ty, g, t.a, t.c, mem);
            if v == VNONE {
                return VNONE;
            }
            vals.push(v);
        }
        let v0 = vals[0];
        let c0 = const_bits(b, v0);
        let mut all_same = true;
        for r in 1..vals.len() {
            if vals[r] == v0 {
                continue;
            }
            if c0.is_some() && const_bits(b, vals[r]) == c0 {
                continue;
            }
            all_same = false;
            break;
        }
        if all_same {
            if c0.is_some() {
                if is_float(t.ty) {
                    return self.fconst_of(b, t.ty, c0.unwrap());
                }
                return self.constant(b, t.ty, c0.unwrap());
            }
            if self.val_dom(v0, k) {
                return v0;
            }
        }
        let cur_n = b.blocks[k as usize].param_len as u32;
        if cur_n >= 6 || cur_n + 1 > lv::MAX_ARGS || self.pre_d_args.len() != 0 {
            return VNONE;
        }
        let old_p0 = b.blocks[k as usize].param_start;
        for q in 0..cur_n {
            if self.prepl[(old_p0 + q) as usize] != VNONE {
                return VNONE;
            }
        }
        for r in 0..preds_u.len() {
            let pr = preds_u[r];
            let pbk = b.blocks[pr as usize];
            if pbk.len == 0 {
                return VNONE;
            }
            let pt = b.insts[(pbk.start + pbk.len - 1) as usize];
            b.succ_edges(pt, &mut self.edges);
            let mut has_edge = false;
            for ei in 0..self.edges.len() {
                let ed = self.edges[ei];
                if b.edge_target(ed) == k {
                    if b.edge_nargs(ed) != cur_n {
                        return VNONE;
                    }
                    has_edge = true;
                }
            }
            if !has_edge {
                return VNONE;
            }
        }
        if cur_n != 0 && old_p0 + cur_n != b.params.len() as u32 {
            let mut sub = StaticVector::<u32, 64>::new();
            sub.push(k);
            let mut si: usize = 0;
            while si < sub.len() {
                let sb = sub[si];
                si += 1;
                let sblk = b.blocks[sb as usize];
                for ix in sblk.start..sblk.start + sblk.len {
                    let op = b.insts[ix as usize].op;
                    if op == O_ASM || op == O_VOP {
                        return VNONE;
                    }
                }
                for ci in self.kid_at[sb as usize]..self.kid_at[sb as usize + 1] {
                    if sub.len() == 64 {
                        return VNONE;
                    }
                    sub.push(self.kids[ci as usize]);
                }
            }
            let new_p0 = b.params.len() as u32;
            for q in 0..cur_n {
                let op = (old_p0 + q) as usize;
                let ty_q = b.params[op];
                b.params.push(ty_q);
                self.pblock.push(k);
                if self.pcls.len() == (new_p0 + q) as usize {
                    let cl = self.pcls[op];
                    self.pcls.push(cl);
                }
                self.prepl.push(VNONE);
                if self.aggal.len() == (new_p0 + q) as usize {
                    let al = self.aggal[op];
                    self.aggal.push(al);
                }
                self.prepl[op] = VPARAM | new_p0 + q;
            }
            b.blocks.index_mut(k as usize).param_start = new_p0;
            for sj in 0..sub.len() {
                let sblk = b.blocks[sub[sj] as usize];
                for ix in sblk.start..sblk.start + sblk.len {
                    self.reloc_param_inst(b, ix, old_p0, cur_n, new_p0);
                }
            }
            for q in 0..self.pre.len() {
                self.reloc_param_inst(b, self.pre[q] as u32, old_p0, cur_n, new_p0);
            }
            for q in 0..self.hoisted.len() {
                self.reloc_param_inst(b, self.hoisted[q] as u32, old_p0, cur_n, new_p0);
            }
        }
        let pid = b.params.len() as u32;
        if b.blocks[k as usize].param_len == 0 {
            b.blocks.index_mut(k as usize).param_start = pid;
        }
        b.params.push(t.ty);
        b.blocks.index_mut(k as usize).param_len += 1;
        self.pblock.push(k);
        if self.pcls.len() == pid as usize {
            self.pcls.push(self.class(i));
        }
        self.prepl.push(VNONE);
        if self.aggal.len() == pid as usize {
            self.aggal.push(NONE);
        }
        for r in 0..preds_u.len() {
            let pr = preds_u[r];
            let pbk = b.blocks[pr as usize];
            let pt_i = pbk.start + pbk.len - 1;
            let mut pt = b.insts[pt_i as usize];
            b.succ_edges(pt, &mut self.edges);
            let mut changed = false;
            for ei in 0..self.edges.len() {
                let ed = self.edges[ei];
                if b.edge_target(ed) != k {
                    continue;
                }
                self.uses.truncate(0);
                for q in 0..cur_n {
                    self.uses.push(b.edge_arg(ed, q));
                }
                self.uses.push(vals[r]);
                let ne = b.edge(k, &self.uses);
                if pt.op == O_JMP {
                    pt.a = ne;
                } else if pt.op == O_BR {
                    if ei == 0 {
                        pt.b = ne;
                    } else {
                        pt.c = ne;
                    }
                } else {
                    b.pool[(pt.c + ei as u32) as usize] = ne;
                }
                changed = true;
            }
            if changed {
                b.insts[pt_i as usize] = pt;
            }
        }
        return VPARAM | pid;
    }

    const fn write_apart_place(
        self: &Self,
        pk: &Package,
        b: &Body,
        wi: u32,
        addr: Value,
        off: u32,
        ty: u8,
        mem: u64,
        g1: usize,
    ) bool {
        let lo = (off as i32) as i64;
        let hi = lo + type_bytes(ty, pk.ptr_bytes) as i64;
        return self.write_apart_range(pk, b, wi, addr, lo, hi, mem, g1, g1 != 0);
    }

    fn emit_start(self: &mut Self, b: &mut Body, k: u32, t: Inst) Value {
        let bk = b.blocks[k as usize];
        if bk.len > 1 {
            return self.before(b, k, bk.start, t);
        }
        let v = b.push_at(t, bk.start);
        self.repl.push(VNONE);
        self.frepl.push(VNONE);
        self.moved.push(true);
        self.blk_of.push(k);
        self.hoisted.push(k as u64 << 32 | v as u64);
        return v;
    }

    pub(module) fn loop_carry(self: &mut Self, pk: &Package, b: &Body, k: u32, d: usize) {
        let mut wb = self.writes[k as usize];
        if self.sbits != 0 && (wb & self.sbits) != 0 {
            let mut sm = wb & self.sbits;
            while sm != 0 {
                let cb = sm.trailing_zeros() as u8;
                sm &= sm - 1;
                wb |= self.under_bits(cb);
            }
        }
        let tg = self.tags[k as usize];
        let n = self.recent.len();
        for r in 0..n {
            let p = self.places[self.recent[r] as usize];
            let ps = self.der_slot(b, p.addr);
            if ps != NONE && !self.pesc[ps as usize] {
                continue;
            }
            let g1 = p.tag as usize;
            if g1 >= TBAA_COUNT_DELTA as usize {
                continue;
            }
            let to = if g1 == 0 {
                ast::pick(self.end_state[d] == p.state && self.tstate[0] != p.state, self.tstate[0], NONE)
            } else {
                ast::pick(self.end_state[d + g1] == p.state && self.tstate[g1] != p.state, self.tstate[g1], NONE)
            };
            if to == NONE {
                continue;
            }
            let c0 = self.class(p.addr);
            let mut ac = if c0 < CL_MANY && (class_bit(c0) & self.sbits) != 0 {
                self.base_at(c0, p.mem, self.sbits)
            } else {
                let m = p.mem & self.sbits;
                if m == 0 {
                    c0
                } else {
                    let (base, _) = address_of(b, p.addr);
                    let mut left = m & ~class_bit(CL_OTHER);
                    let mut found = c0;
                    while left != 0 {
                        let s = left.trailing_zeros();
                        if self.smulti[s] || self.sroot[s] == base || self.sroot[s] != VNONE && self.val(self.sroot[s]) == base {
                            found = s as u8;
                            break;
                        }
                        left &= left - 1;
                    }
                    found
                }
            };
            if ac < CL_MANY && (class_bit(ac) & self.sbits) != 0 && (self.croot[ac as usize] == NONE || self.in_loop(
                k,
                self.croot[ac as usize],
            )) {
                ac = CL_MANY;
            }
            let mut cls = self.scope_overlap(ac, p.mem);
            if self.sbits != 0 {
                let mut sm = self.writes[k as usize] & self.sbits;
                while sm != 0 {
                    let cb = sm.trailing_zeros() as u8;
                    sm &= sm - 1;
                    if (self.under_bits(cb) & cls) != 0 {
                        cls |= class_bit(cb);
                    }
                }
                if ac < CL_MANY && (class_bit(ac) & self.sbits) != 0 {
                    let ub = self.under_bits(ac);
                    cls |= self.writes[k as usize] & ub;
                }
            }
            let mut apart = ac < CL_MANY && (wb & cls) == 0;
            if !apart && g1 != 0 && (tg & (1u16 << g1 as u16 | 1)) == 0 {
                apart = true;
            }
            if !apart {
                let ld = Inst { op: O_LOAD, ty: p.ty, aux: 0, a: p.addr, b: VNONE, c: p.off };
                apart = self.fields_apart(pk, b, k, ld, cls);
            }
            if apart && self.recall(p.addr, p.off, p.ty, to, p.tag) == VNONE {
                self.remember(p.addr, p.off, p.ty, p.val, to, p.mem, p.tag);
            }
        }
    }

    pub(module) fn join_carry(self: &mut Self, pk: &Package, b: &mut Body, k: u32, d: usize) {
        let n = self.recent.len();
        if n == 0 {
            return;
        }
        let mut first: usize = n;
        for r in 0..n {
            let p = self.places[self.recent[r] as usize];
            let g1 = p.tag as usize;
            if self.end_state[d + g1] == p.state && self.tstate[g1] != p.state {
                first = r;
                break;
            }
        }
        if first == n {
            return;
        }
        self.join_carry_slow(pk, b, k, d, first, n);
    }

    @noinline
    fn join_carry_slow(self: &mut Self, pk: &Package, b: &mut Body, k: u32, d: usize, first: usize, n: usize) {
        self.bw_writes.truncate(0);
        for q in 0..self.bw_blks.len() {
            let bk = b.blocks[self.bw_blks[q] as usize];
            for wi in bk.start..bk.start + bk.len {
                let u = b.insts[wi as usize];
                if self.writes_inst(pk, b, u) && !self.private(u) {
                    if self.bw_writes.len() >= 16 {
                        return;
                    }
                    self.bw_writes.push(wi);
                }
            }
        }
        if self.bw_writes.len() == 0 {
            return;
        }
        for r in first..n {
            let p = self.places[self.recent[r] as usize];
            let ps = self.der_slot(b, p.addr);
            if ps != NONE && !self.pesc[ps as usize] {
                continue;
            }
            let g1 = p.tag as usize;
            let tagged = g1 != 0;
            let to = if !tagged {
                ast::pick(self.end_state[d] == p.state && self.tstate[0] != p.state, self.tstate[0], NONE)
            } else {
                ast::pick(self.end_state[d + g1] == p.state && self.tstate[g1] != p.state, self.tstate[g1], NONE)
            };
            if to == NONE {
                continue;
            }
            let mut ok = true;
            for w in 0..self.bw_writes.len() {
                if !self.write_apart_place(pk, b, self.bw_writes[w], p.addr, p.off, p.ty, p.mem, g1) {
                    ok = false;
                    break;
                }
            }
            if ok {
                if self.recall(p.addr, p.off, p.ty, to, p.tag) == VNONE {
                    self.remember(p.addr, p.off, p.ty, p.val, to, p.mem, p.tag);
                }
            } else if Opt::sym_place(b, p.addr, p.off).0 != NONE && self.recall(p.addr, p.off, p.ty, to, p.tag) == VNONE {
                let common = self.join_global_common(pk, b, k, p, g1);
                if common != VNONE {
                    self.remember(p.addr, p.off, p.ty, common, to, p.mem, p.tag);
                }
            } else if !tagged && p.ty == T_I64 {
                let pv = self.val(p.val);
                if pv != VNONE && pv != DROPPED && b.type_of(pv) == T_I64 && self.val_dom(pv, k) {
                    let kv = int_bits(b, pv);
                    let st0 = self.tstate[0];
                    for h in 0..2u32 {
                        let hoff = (p.off as i32 + (h * 4) as i32) as u32;
                        if self.recall(p.addr, hoff, T_I32, st0, 0) != VNONE {
                            continue;
                        }
                        let mut hok = true;
                        for w in 0..self.bw_writes.len() {
                            if !self.write_apart_place(pk, b, self.bw_writes[w], p.addr, hoff, T_I32, p.mem, 0) {
                                hok = false;
                                break;
                            }
                        }
                        if !hok {
                            continue;
                        }
                        let hv = if kv.is_some() {
                            self.constant(b, T_I32, kv.unwrap() >> (h * 32) as u64 & 0xFFFFFFFF)
                        } else if h == 1 {
                            let sh = self.constant(b, T_I64, 32);
                            let hi_v = self.emit_start(
                                b,
                                k,
                                Inst { op: O_LSHR, ty: T_I64, aux: 0, a: pv, b: sh, c: VNONE },
                            );
                            self.emit_start(b, k, Inst { op: O_TRUNC, ty: T_I32, aux: 0, a: hi_v, b: VNONE, c: VNONE })
                        } else {
                            self.emit_start(b, k, Inst { op: O_TRUNC, ty: T_I32, aux: 0, a: pv, b: VNONE, c: VNONE })
                        };
                        self.remember(p.addr, hoff, T_I32, hv, st0, p.mem, 0);
                    }
                }
            }
        }
    }

    fn join_global_common(self: &mut Self, pk: &Package, b: &mut Body, k: u32, p: Place, g: usize) Value {
        let (sym, total_off) = Opt::sym_place(b, p.addr, p.off);
        if sym == NONE {
            return VNONE;
        }
        let p0 = self.pred_at[k as usize];
        let p1 = self.pred_at[k as usize + 1];
        if p1 - p0 < 2 || p1 - p0 > JOIN_PREDS {
            return VNONE;
        }
        let mut preds_u = StaticVector::<u32, 8>::new();
        for px in p0..p1 {
            let pr = self.preds[px as usize];
            if pr == k || self.rpo[pr as usize] == NONE || self.dominates(k, pr) {
                return VNONE;
            }
            if !preds_u.contains(&pr) {
                if preds_u.len() >= 8 {
                    return VNONE;
                }
                preds_u.push(pr);
            }
        }
        if preds_u.len() < 2 {
            return VNONE;
        }
        let mut v0 = VNONE;
        let mut c0 = Option::<u64>::None;
        for r in 0..preds_u.len() {
            let v = self.pred_global_store(pk, b, k, preds_u[r], sym, total_off, p.ty, g, p.addr, p.off, p.mem);
            if v == VNONE {
                return VNONE;
            }
            if r == 0 {
                v0 = v;
                c0 = const_bits(b, v0);
            } else if v != v0 && !(c0.is_some() && const_bits(b, v) == c0) {
                return VNONE;
            }
        }
        if c0.is_some() {
            return if is_float(p.ty) {
                self.fconst_of(b, p.ty, c0.unwrap())
            } else {
                self.constant(b, p.ty, c0.unwrap())
            };
        }
        return if self.val_dom(v0, k) {
            v0
        } else {
            VNONE
        };
    }

    const fn val_dom(self: &Self, v: Value, dom: u32) bool {
        if v == VNONE || (v & VFLAG) != 0 {
            return false;
        }
        if (v & VPARAM) != 0 {
            let p = (v & ~VPARAM) as usize;
            return p < self.pblock.len() && self.pblock[p] != NONE && self.dominates(self.pblock[p], dom);
        }
        return v as usize < self.blk_of.len() && self.blk_of[v as usize] != NONE && self.dominates(
            self.blk_of[v as usize],
            dom,
        );
    }

    pub(module) fn remember_diamond_params(
        self: &mut Self,
        pk: &Package,
        b: &Body,
        k: u32,
        cold: u32,
        ed: u32,
        ec: u32,
        d: usize,
    ) {
        let bk = b.blocks[k as usize];
        let bc = b.blocks[cold as usize];
        let n = bk.param_len as u32;
        if b.edge_nargs(ed) != n || b.edge_nargs(ec) != n {
            return;
        }
        for q in 0..n {
            let ac = self.val(b.edge_arg(ec, q));
            if ac == VNONE || (ac & (VPARAM | VFLAG)) != 0 || ac < bc.start || ac >= bc.start + bc.len - 1 {
                continue;
            }
            let ld = b.insts[ac as usize];
            if ld.op != O_LOAD || (ld.aux & MEM_VOLATILE) != 0 || self.private(ld) {
                continue;
            }
            let g = tbaa(ld);
            let d_st = if g != 0 {
                self.end_state[d + g]
            } else {
                self.end_state[d]
            };
            let ad = self.val(b.edge_arg(ed, q));
            let mut known = self.recall(ld.a, ld.c, ld.ty, d_st, g as u8);
            if known == VNONE && g != 0 && g < TBAA_COUNT_DELTA as usize {
                known = self.recall(ld.a, ld.c, ld.ty, self.end_state[d], 0);
            }
            if known == VNONE || self.val(known) != ad {
                continue;
            }
            let mem = self.member(ac);
            let mut clean = true;
            for j in ac + 1..bc.start + bc.len - 1 {
                let u = b.insts[j as usize];
                if self.writes_inst(pk, b, u) && !self.private(u) && !self.write_apart_place(
                    pk,
                    b,
                    j,
                    ld.a,
                    ld.c,
                    ld.ty,
                    mem,
                    g,
                ) {
                    clean = false;
                    break;
                }
            }
            if !clean {
                continue;
            }
            let k_st = if g != 0 {
                self.tstate[g]
            } else {
                self.tstate[0]
            };
            let pv = VPARAM | bk.param_start + q;
            if self.recall(ld.a, ld.c, ld.ty, k_st, g as u8) == VNONE {
                self.remember(ld.a, ld.c, ld.ty, pv, k_st, mem, g as u8);
            }
        }
    }

    const fn val_in_blk(self: &Self, v: Value, blk: u32) bool {
        if v == VNONE || (v & VFLAG) != 0 {
            return false;
        }
        if (v & VPARAM) != 0 {
            let p = (v & ~VPARAM) as usize;
            return p < self.pblock.len() && self.pblock[p] == blk;
        }
        return v as usize < self.blk_of.len() && self.blk_of[v as usize] == blk;
    }

    const fn reloc_param_inst(self: &mut Self, b: &mut Body, ix: u32, old_p0: u32, cur_n: u32, new_p0: u32) {
        let mut inst = b.insts[ix as usize];
        let m = lv::op_use_mask(inst.op);
        if (m & lv::U_A) != 0 && (inst.a & VPARAM) != 0 && (inst.a & ~VPARAM) >= old_p0 && (inst.a & ~VPARAM) < old_p0 + cur_n {
            inst.a = VPARAM | new_p0 + ((inst.a & ~VPARAM) - old_p0);
        }
        if (m & lv::U_B) != 0 && (inst.b & VPARAM) != 0 && (inst.b & ~VPARAM) >= old_p0 && (inst.b & ~VPARAM) < old_p0 + cur_n {
            inst.b = VPARAM | new_p0 + ((inst.b & ~VPARAM) - old_p0);
        }
        if (m & lv::U_C) != 0 && (inst.c & VPARAM) != 0 && (inst.c & ~VPARAM) >= old_p0 && (inst.c & ~VPARAM) < old_p0 + cur_n {
            inst.c = VPARAM | new_p0 + ((inst.c & ~VPARAM) - old_p0);
        }
        b.insts[ix as usize] = inst;
        if (m & lv::U_POOL) != 0 {
            let (s, n) = if inst.op == O_CALL || inst.op == O_CALLIND {
                (inst.c as usize, inst.aux as usize)
            } else {
                (inst.a as usize, inst.b as usize)
            };
            for pq in s..s + n {
                let av = b.pool[pq];
                if (av & VPARAM) != 0 && (av & ~VPARAM) >= old_p0 && (av & ~VPARAM) < old_p0 + cur_n {
                    b.pool[pq] = VPARAM | new_p0 + ((av & ~VPARAM) - old_p0);
                }
            }
        }
        if inst.op == O_JMP || inst.op == O_BR || inst.op == O_SWITCH {
            for ei in 0..edge_count(inst) {
                let ed = edge_of(b, inst, ei);
                let na = b.edge_nargs(ed);
                for pq in 0..na {
                    let av = b.pool[(ed + 2 + pq) as usize];
                    if (av & VPARAM) != 0 && (av & ~VPARAM) >= old_p0 && (av & ~VPARAM) < old_p0 + cur_n {
                        b.pool[(ed + 2 + pq) as usize] = VPARAM | new_p0 + ((av & ~VPARAM) - old_p0);
                    }
                }
            }
        }
        if ix as usize < self.repl.len() {
            let rv = self.repl[ix as usize];
            if (rv & VPARAM) != 0 && (rv & ~VPARAM) >= old_p0 && (rv & ~VPARAM) < old_p0 + cur_n {
                self.repl[ix as usize] = VPARAM | new_p0 + ((rv & ~VPARAM) - old_p0);
            }
        }
    }

    // Performs partial redundancy elimination on load `i` in join block `k` when `t` is already
    // available on the hot edge from `pre_dom` and missing only on the cold edge `pre_cold`.
    // Clones the load into `pre_cold`, threads the hot and cold values as a new block parameter on
    // `k` (relocating existing params if needed), and verifies no intervening `pre_j_writes` alias.
    pub(module) fn pre_cold_load(self: &mut Self, pk: &Package, b: &mut Body, k: u32, i: u32, t: Inst, st: u32) bool {
        if self.inner[k as usize] == NONE && t.ty != T_PTR && t.ty != T_I64 {
            return false;
        }
        let cur_n = b.blocks[k as usize].param_len as u32;
        if cur_n >= 6 || self.inner[k as usize] == NONE && self.pre_d_args.len() >= 4 || self.pre_j_writes.len() > 16 || !(is_int(
            t.ty,
        ) && t.ty != T_I128 || t.ty == T_PTR || t.ty == T_F32 || t.ty == T_F64) {
            return false;
        }
        let mut load_safe = self.safe_load(pk, b, t);
        if !load_safe && self.inner[k as usize] != NONE && self.pre_j_writes.len() == 0 {
            let cbk = b.blocks[self.pre_cold as usize];
            let mut no_wr = true;
            for ci in cbk.start..cbk.start + cbk.len {
                let cu = b.insts[ci as usize];
                if cu.op == O_CALL {
                    if (self.call_fx(pk, b, cu) & FX_WRITE) != 0 {
                        no_wr = false;
                        break;
                    }
                } else if !pure_op(cu.op) && cu.op != O_JMP && cu.op != O_BR && cu.op != O_ICONST && cu.op != O_FCONST {
                    no_wr = false;
                    break;
                }
            }
            load_safe = no_wr;
        }
        if !load_safe {
            return false;
        }
        let g = tbaa(t);
        let d_st = if g != 0 {
            self.end_state[self.pre_d + g]
        } else {
            self.end_state[self.pre_d]
        };
        let mut val_d0 = self.recall(t.a, t.c, t.ty, d_st, g as u8);
        if val_d0 == VNONE && g != 0 && g < TBAA_COUNT_DELTA as usize {
            val_d0 = self.recall(t.a, t.c, t.ty, self.end_state[self.pre_d], 0);
        }
        if val_d0 == VNONE {
            return false;
        }
        let val_d = self.val(val_d0);
        let ac = self.class(t.a);
        let na_dom = ac >= CL_NOALIAS && ac < CL_FROZEN && (class_bit(ac) & self.sbits) == 0 && self.val_dom(
            val_d,
            self.pre_dom,
        );
        let in_dom = self.val_in_blk(val_d, self.pre_dom) || int_bits(b, val_d).is_some() || na_dom || self.idom[self.pre_dom as usize] != NONE && self.val_in_blk(
            val_d,
            self.idom[self.pre_dom as usize],
        ) && (self.inner[k as usize] == NONE || b.blocks[self.pre_dom as usize].len <= 8 && self.inner[self.idom[self.pre_dom as usize] as usize] == self.inner[k as usize]);
        if !self.val_dom(t.a, self.pre_dom) || !in_dom {
            return false;
        }
        let mem = self.member(i);
        for w in 0..self.pre_j_writes.len() {
            if !self.write_apart_place(pk, b, self.pre_j_writes[w], t.a, t.c, t.ty, mem, g) {
                return false;
            }
        }
        let td_i = b.blocks[self.pre_dom as usize].start + b.blocks[self.pre_dom as usize].len - 1;
        let tc_i = b.blocks[self.pre_cold as usize].start + b.blocks[self.pre_cold as usize].len - 1;
        let mut td = b.insts[td_i as usize];
        let mut tc = b.insts[tc_i as usize];
        let ec_old = if tc.op == O_JMP {
            tc.a
        } else {
            ast::pick(b.edge_target(tc.b) == k, tc.b, tc.c)
        };
        if self.pre_d_args.len() == 0 && cur_n != 0 {
            let old_p0 = b.blocks[k as usize].param_start;
            let ed_old = ast::pick(b.edge_target(td.b) == k, td.b, td.c);
            if b.edge_nargs(ed_old) != cur_n || b.edge_nargs(ec_old) != cur_n {
                return false;
            }
            for q in 0..cur_n {
                if self.prepl[(old_p0 + q) as usize] != VNONE {
                    return false;
                }
            }
            for q in 0..cur_n {
                self.pre_d_args.push(b.edge_arg(ed_old, q));
                self.pre_c_args.push(b.edge_arg(ec_old, q));
            }
            if old_p0 + cur_n != b.params.len() as u32 {
                let mut sub = StaticVector::<u32, 64>::new();
                sub.push(k);
                let mut si: usize = 0;
                let mut reloc_ok = true;
                while si < sub.len() {
                    let sb = sub[si];
                    si += 1;
                    let sblk = b.blocks[sb as usize];
                    for ix in sblk.start..sblk.start + sblk.len {
                        let op = b.insts[ix as usize].op;
                        if op == O_ASM || op == O_VOP {
                            reloc_ok = false;
                            break;
                        }
                    }
                    if !reloc_ok {
                        break;
                    }
                    for ci in self.kid_at[sb as usize]..self.kid_at[sb as usize + 1] {
                        if sub.len() == 64 {
                            reloc_ok = false;
                            break;
                        }
                        sub.push(self.kids[ci as usize]);
                    }
                    if !reloc_ok {
                        break;
                    }
                }
                if !reloc_ok {
                    self.pre_d_args.truncate(0);
                    self.pre_c_args.truncate(0);
                    return false;
                }
                let new_p0 = b.params.len() as u32;
                for q in 0..cur_n {
                    let op = (old_p0 + q) as usize;
                    let ty_q = b.params[op];
                    b.params.push(ty_q);
                    self.pblock.push(k);
                    if self.pcls.len() == (new_p0 + q) as usize {
                        let cl = self.pcls[op];
                        self.pcls.push(cl);
                    }
                    self.prepl.push(VNONE);
                    if self.aggal.len() == (new_p0 + q) as usize {
                        let al = self.aggal[op];
                        self.aggal.push(al);
                    }
                    self.prepl[op] = VPARAM | new_p0 + q;
                }
                b.blocks.index_mut(k as usize).param_start = new_p0;
                for sj in 0..sub.len() {
                    let sblk = b.blocks[sub[sj] as usize];
                    for ix in sblk.start..sblk.start + sblk.len {
                        self.reloc_param_inst(b, ix, old_p0, cur_n, new_p0);
                    }
                }
                for q in 0..self.pre.len() {
                    self.reloc_param_inst(b, self.pre[q] as u32, old_p0, cur_n, new_p0);
                }
                for q in 0..self.hoisted.len() {
                    self.reloc_param_inst(b, self.hoisted[q] as u32, old_p0, cur_n, new_p0);
                }
            }
        }
        let new_ld = b.push_at(t, i);
        self.repl.push(VNONE);
        self.frepl.push(VNONE);
        self.moved.push(true);
        self.blk_of.push(self.pre_cold);
        self.hoisted.push(self.pre_cold as u64 << 32 | new_ld as u64);
        let pid = b.params.len() as u32;
        if b.blocks[k as usize].param_len == 0 {
            b.blocks.index_mut(k as usize).param_start = pid;
        }
        b.params.push(t.ty);
        b.blocks.index_mut(k as usize).param_len += 1;
        self.pblock.push(k);
        if self.pcls.len() == pid as usize {
            self.pcls.push(self.class(i));
        }
        self.prepl.push(VNONE);
        if self.aggal.len() == pid as usize {
            self.aggal.push(NONE);
        }
        let pv = VPARAM | pid;
        self.pre_d_args.push(val_d);
        self.pre_c_args.push(new_ld);
        let ed = b.edge(k, &self.pre_d_args);
        if b.edge_target(td.b) == k {
            td.b = ed;
        } else {
            td.c = ed;
        }
        b.insts[td_i as usize] = td;
        let ec = b.edge(k, &self.pre_c_args);
        if tc.op == O_JMP {
            b.insts[tc_i as usize] = jump(ec);
        } else {
            if b.edge_target(tc.b) == k {
                tc.b = ec;
            } else {
                tc.c = ec;
            }
            b.insts[tc_i as usize] = tc;
        }
        self.repl[i as usize] = pv;
        self.remember(t.a, t.c, t.ty, pv, st, mem, g as u8);
        return true;
    }

    @noinline
    fn constant_rest(self: &mut Self, b: &mut Body, p: Place, lo: i64, hi: i64) {
        let n = hi - lo;
        let kv = int_bits(b, p.val);
        if n != 1 && n != 2 && n != 4 && n != 8 || kv.is_none() || !is_int(p.ty) || p.ty == T_PTR || p.ty == T_I128 {
            return;
        }
        let ty = int_type(n as u32);
        let sh = 8 * (lo - (p.off as i32) as i64) as u64;
        let v = self.constant(b, ty, kv.unwrap() >> sh & ~0u64 >> 64 - 8 * n as u64);
        let off = (lo as i32) as u32;
        let st0 = self.tstate[0];
        if self.recall(p.addr, off, ty, st0, 0) == VNONE {
            self.remember(p.addr, off, ty, v, st0, p.mem, 0);
        }
    }

    @noinline
    fn value_rest(self: &mut Self, b: &mut Body, k: u32, i: u32, p: Place, lo: i64, hi: i64) {
        if hi - lo != 4 || p.ty != T_I64 {
            return;
        }
        let pv = self.val(p.val);
        if pv == VNONE || pv == DROPPED || int_bits(b, pv).is_some() || b.type_of(pv) != T_I64 {
            return;
        }
        let sh = (lo - (p.off as i32) as i64) * 8;
        if sh != 0 && sh != 32 {
            return;
        }
        let off = (lo as i32) as u32;
        let st0 = self.tstate[0];
        if self.recall(p.addr, off, T_I32, st0, 0) != VNONE {
            return;
        }
        let x = if sh == 32 {
            let c32 = self.constant(b, T_I64, 32);
            self.before(b, k, i, Inst { op: O_LSHR, ty: T_I64, aux: 0, a: pv, b: c32, c: VNONE })
        } else {
            pv
        };
        let hv = self.before(b, k, i, Inst { op: O_TRUNC, ty: T_I32, aux: 0, a: x, b: VNONE, c: VNONE });
        self.remember(p.addr, off, T_I32, hv, st0, p.mem, 0);
    }

    const fn copy_src_write_ok(
        self: &Self,
        pk: &Package,
        b: &Body,
        j: u32,
        src: Value,
        size: i64,
        mem: u64,
        ss: u32,
        src_priv: bool,
        checks: &mut u32,
    ) bool {
        if self.repl[j as usize] != VNONE || self.moved[j as usize] {
            return true;
        }
        let u = b.insts[j as usize];
        if !self.writes_inst(pk, b, u) {
            return true;
        }
        if src_priv {
            return !self.private(u) || self.der_slot(b, u.a) != ss;
        }
        if self.private(u) {
            return true;
        }
        *checks += 1;
        if *checks > 16 {
            return false;
        }
        return self.write_apart_range(pk, b, j, src, 0, size, mem, 0, false);
    }

    pub(module) fn copy_src_clean(
        self: &mut Self,
        pk: &Package,
        b: &Body,
        ci: u32,
        cb: u32,
        tgt_blk: u32,
        tgt_inst: u32,
        src: Value,
        size: i64,
        in_walk: bool,
    ) bool {
        if cb == tgt_blk {
            return false;
        }
        let ss = self.der_slot(b, src);
        let src_priv = ss != NONE && !self.pesc[ss as usize];
        if in_walk && self.copy_dirty.len() != 0 && ci as usize < self.copy_st.len() && self.copy_st[ci as usize] != 0 {
            if src_priv {
                if self.pstate == self.copy_pst[ci as usize] {
                    return true;
                }
            } else if self.tstate[0] == self.copy_st[ci as usize] {
                return true;
            }
        }
        let mem = self.member(ci);
        let mut checks: u32 = 0;
        let bcb = b.blocks[cb as usize];
        if src_priv || self.bwrites[cb as usize] != 0 {
            for j in ci + 1..bcb.start + bcb.len {
                if !self.copy_src_write_ok(pk, b, j, src, size, mem, ss, src_priv, &mut checks) {
                    return false;
                }
            }
        }
        let bt = b.blocks[tgt_blk as usize];
        if src_priv || self.bwrites[tgt_blk as usize] != 0 {
            for j in bt.start..tgt_inst {
                if !self.copy_src_write_ok(pk, b, j, src, size, mem, ss, src_priv, &mut checks) {
                    return false;
                }
            }
        }
        let nb = b.blocks.len();
        if unlikely(self.cmark.len() < nb) {
            fill(&mut self.cmark, nb, 0);
        }
        self.cmark_id += 1;
        if unlikely(self.cmark_id == 0) {
            fill(&mut self.cmark, nb, 0);
            self.cmark_id = 1;
        }
        let stamp = self.cmark_id;
        self.cstack.truncate(0);
        for q in self.pred_at[tgt_blk as usize]..self.pred_at[tgt_blk as usize + 1] {
            self.cstack.push(self.preds[q as usize]);
        }
        let mut visited: u32 = 0;
        while self.cstack.len() != 0 {
            let x = self.cstack.pop().unwrap();
            if x == cb {
                continue;
            }
            if x == 0 || x == tgt_blk || self.cmark[x as usize] == stamp {
                if x == 0 || x == tgt_blk {
                    return false;
                }
                continue;
            }
            self.cmark[x as usize] = stamp;
            visited += 1;
            if unlikely(visited > 128) {
                return false;
            }
            if src_priv || self.bwrites[x as usize] != 0 {
                let bx = b.blocks[x as usize];
                for j in bx.start..bx.start + bx.len {
                    if !self.copy_src_write_ok(pk, b, j, src, size, mem, ss, src_priv, &mut checks) {
                        return false;
                    }
                }
            }
            for q in self.pred_at[x as usize]..self.pred_at[x as usize + 1] {
                self.cstack.push(self.preds[q as usize]);
            }
        }
        return true;
    }

    const fn dom_chain_intact(self: &Self, b: &Body, top: u32, tgt: u32, in_walk: bool) bool {
        let mut x = tgt;
        for _ in 0..32u32 {
            if x == top {
                return true;
            }
            if x == NONE || !self.dominates(top, x) {
                return false;
            }
            let ps = self.pred_at[x as usize];
            let pe = self.pred_at[x as usize + 1];
            if ps == pe {
                return false;
            }
            for q in ps..pe {
                let p = self.preds[q as usize];
                if q > ps && self.preds[q as usize - 1] == p {
                    continue;
                }
                if b.blocks[p as usize].len == 0 {
                    return false;
                }
                let pt = term(b, p);
                let mut hits = false;
                for ei in 0..edge_count(pt) {
                    if b.edge_target(edge_of(b, pt, ei)) == x {
                        hits = true;
                        break;
                    }
                }
                if !hits {
                    return false;
                }
                if in_walk && pt.op != O_JMP && !self.dominates(p, x) {
                    return false;
                }
            }
            x = self.idom[x as usize];
        }
        return false;
    }

    const fn slot_base_off(self: &Self, b: &Body, v: Value) (u32, i64) {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || v as usize >= b.insts.len() {
            return (NONE, 0);
        }
        let sb = self.base(b, v);
        if sb != NONE {
            return (sb, self.base_off(v));
        }
        let (bp, off) = address_of(b, v);
        let sb2 = self.base(b, bp);
        if sb2 != NONE {
            return (sb2, self.base_off(bp) + off);
        }
        return (NONE, 0);
    }

    const fn mid_write_overlaps(self: &Self, pk: &Package, b: &Body, j: u32, mid_s: u32, lo: i64, hi: i64) bool {
        let u = b.insts[j as usize];
        if !self.writes_inst(pk, b, u) {
            return false;
        }
        if u.op == O_CALL {
            let cw = self.call_wargs(pk, b, u) | self.call_esc(pk, b, u);
            for q in 0..u.aux as u32 {
                let av = self.val(b.pool[(u.c + q) as usize]);
                if self.der_slot(b, av) == mid_s && (q >= 64 || (cw >> q as u64 & 1) != 0) {
                    return true;
                }
            }
            return false;
        }
        if u.op == O_STORE && (u.aux & MEM_VOLATILE) == 0 {
            if self.der_slot(b, u.a) != mid_s {
                return false;
            }
            let (sb, off) = self.slot_base_off(b, u.a);
            if sb != mid_s {
                return true;
            }
            let ulo = off + (u.c as i32) as i64;
            let uhi = ulo + type_bytes(b.type_of(u.b), pk.ptr_bytes) as i64;
            return ulo < hi && lo < uhi;
        }
        if (u.op == O_MEMCPY || u.op == O_MEMSET) && (u.aux & MEM_VOLATILE) == 0 {
            if self.der_slot(b, u.a) != mid_s {
                return false;
            }
            let (sb, off) = self.slot_base_off(b, u.a);
            if sb != mid_s {
                return true;
            }
            if let Some(sz) = int_bits(b, u.c) {
                if sz <= 1u64 << 48 {
                    return off < hi && lo < off + sz as i64;
                }
            }
            return true;
        }
        if u.op == O_STORE || u.op == O_MEMCPY || u.op == O_MEMSET || u.op == O_ASTORE || u.op == O_ARMW || u.op == O_ACAS {
            return self.der_slot(b, u.a) == mid_s;
        }
        return true;
    }

    const fn src_write_overlaps(
        self: &Self,
        pk: &Package,
        b: &Body,
        j: u32,
        src_v: Value,
        rel: i64,
        sz2: i64,
        mem_i1: u64,
        ss: u32,
        src_priv: bool,
    ) bool {
        let u = b.insts[j as usize];
        if !self.writes_inst(pk, b, u) {
            return false;
        }
        if src_priv {
            if u.op == O_STORE || u.op == O_MEMCPY || u.op == O_MEMSET {
                if !self.private(u) || self.der_slot(b, u.a) != ss {
                    return false;
                }
                if u.op == O_STORE && (u.aux & MEM_VOLATILE) == 0 {
                    let (ub, uoff) = address_of(b, u.a);
                    let (sb, soff) = address_of(b, src_v);
                    if ub == sb {
                        let ulo = uoff + (u.c as i32) as i64;
                        let uhi = ulo + type_bytes(b.type_of(u.b), pk.ptr_bytes) as i64;
                        return ulo < soff + rel + sz2 && soff + rel < uhi;
                    }
                }
                return true;
            }
            if u.op == O_CALL {
                let cw = self.call_wargs(pk, b, u) | self.call_esc(pk, b, u);
                for q in 0..u.aux as u32 {
                    let av = self.val(b.pool[(u.c + q) as usize]);
                    if self.der_slot(b, av) == ss && (q >= 64 || (cw >> q as u64 & 1) != 0) {
                        return true;
                    }
                }
                return false;
            }
            return true;
        }
        if self.private(u) {
            return false;
        }
        return !self.write_apart_range(pk, b, j, src_v, rel, rel + sz2, mem_i1, 0, false);
    }

    const fn disjoint_mem_slice(self: &Self, pk: &Package, b: &Body, i2: u32, t: Inst, src_v: Value, rel: i64, sz2: i64) bool {
        let dst = t.a;
        let (sd, doff_s) = self.slot_base_off(b, dst);
        let (ss, soff_s) = self.slot_base_off(b, src_v);
        if sd != NONE && ss != NONE {
            if sd != ss {
                return true;
            }
            return doff_s >= soff_s + rel + sz2 || soff_s + rel >= doff_s + sz2;
        }
        let nsl = b.slots.len() as u32;
        let dsd = self.der_slot(b, dst);
        let dss = self.der_slot(b, src_v);
        if dsd != NONE && dsd < nsl && !self.pesc[dsd as usize] && dss != dsd {
            return true;
        }
        if dss != NONE && dss < nsl && !self.pesc[dss as usize] && dsd != dss {
            return true;
        }
        let e0 = b.blocks[0];
        let dst_entry = (dst & VPARAM) != 0 && (dst & ~VPARAM) >= e0.param_start && (dst & ~VPARAM) < e0.param_start + e0.param_len as u32;
        let src_entry = (src_v & VPARAM) != 0 && (src_v & ~VPARAM) >= e0.param_start && (src_v & ~VPARAM) < e0.param_start + e0.param_len as u32;
        let dst_sym = Opt::sym_place(b, dst, 0).0 != NONE;
        let src_sym = Opt::sym_place(b, src_v, 0).0 != NONE;
        if sd != NONE && sd < nsl && (src_entry || src_sym) || ss != NONE && ss < nsl && (dst_entry || dst_sym) {
            return true;
        }
        let od = self.object(pk, b, dst);
        let os = self.object(pk, b, src_v);
        if od != NONE && os != NONE && od != os {
            return true;
        }
        let (db, doff) = address_of(b, dst);
        let (sb, soff) = address_of(b, src_v);
        if db != VNONE && db == sb {
            return doff >= soff + rel + sz2 || soff + rel >= doff + sz2;
        }
        if rel >= 0 && rel <= 0x7FFFFFFF && ro_span(pk, b, src_v, rel as u32, sz2).0 != NONE {
            return true;
        }
        return ss != NONE && ss < 64 && self.slot_apart(pk, b, i2, t, src_v, rel, rel + sz2);
    }

    const fn has_pre_write_between(self: &Self, pk: &Package, b: &Body, i1: u32, i2: u32) bool {
        for pe in 0..self.pre.len() {
            let e = self.pre[pe];
            let at = (e >> 32) as u32;
            if at > i1 && at <= i2 {
                let ins = b.insts[(e & 0xFFFFFFFF) as usize];
                if self.writes_inst(pk, b, ins) {
                    return true;
                }
            }
        }
        return false;
    }

    // Forwards intra-block `O_MEMCPY(mid, src, sz1)` and `O_MEMSET(src_slot, val, sz1)`
    // sub-slices into subsequent `O_MEMCPY(dst, ptradd(mid, off), sz2)` when `mid`/`src_slot`
    // is a non-aliased private stack slot and neither `mid` nor `src` is overwritten in between.
    @noinline
    fn forward_block_copies(self: &mut Self, pk: &Package, b: &mut Body) bool {
        let mut any = false;
        let nb = b.blocks.len();
        for k in 0..nb {
            if self.rpo[k] == NONE {
                continue;
            }
            let bk = b.blocks[k];
            for i2 in bk.start..bk.start + bk.len - 1 {
                if self.repl[i2 as usize] != VNONE || self.moved[i2 as usize] {
                    continue;
                }
                let t = b.insts[i2 as usize];
                if t.op != O_MEMCPY || (t.aux & MEM_VOLATILE) != 0 {
                    continue;
                }
                let sz2_opt = int_bits(b, t.c);
                if sz2_opt.is_none() || sz2_opt.unwrap() == 0 || sz2_opt.unwrap() > 0x7FFFFFFF {
                    continue;
                }
                let sz2 = sz2_opt.unwrap() as i64;
                let (mid_s, mid_off2) = self.slot_base_off(b, t.b);
                if mid_s == NONE || mid_s as usize >= b.slots.len() || self.sesc[mid_s as usize] {
                    continue;
                }
                let lo2 = mid_off2;
                let hi2 = mid_off2 + sz2;
                let mut i1 = i2;
                let mut steps: u32 = 0;
                while i1 > bk.start && steps < 64 {
                    i1 -= 1;
                    if self.repl[i1 as usize] == DROPPED || self.moved[i1 as usize] {
                        continue;
                    }
                    steps += 1;
                    let c = b.insts[i1 as usize];
                    if c.op == O_MEMCPY && (c.aux & MEM_VOLATILE) == 0 {
                        let (c_s, mid_off1) = self.slot_base_off(b, c.a);
                        if c_s == mid_s {
                            let sz1_opt = int_bits(b, c.c);
                            if sz1_opt.is_some() && sz1_opt.unwrap() <= 0x7FFFFFFF {
                                let rel = mid_off2 - mid_off1;
                                if rel >= 0 && rel + sz2 <= sz1_opt.unwrap() as i64 {
                                    let src_v = self.val(c.b);
                                    if src_v != VNONE && self.slot_base_off(b, src_v).0 != mid_s && !self.has_pre_write_between(
                                        pk,
                                        b,
                                        i1,
                                        i2,
                                    ) {
                                        let ss = self.der_slot(b, src_v);
                                        let src_priv = ss != NONE && !self.pesc[ss as usize];
                                        let mem_i1 = self.member(i1);
                                        let mut clean = true;
                                        for j in i1 + 1..i2 {
                                            if self.repl[j as usize] == DROPPED || self.moved[j as usize] {
                                                continue;
                                            }
                                            if self.mid_write_overlaps(pk, b, j, mid_s, lo2, hi2) || self.src_write_overlaps(
                                                pk,
                                                b,
                                                j,
                                                src_v,
                                                rel,
                                                sz2,
                                                mem_i1,
                                                ss,
                                                src_priv,
                                            ) {
                                                clean = false;
                                                break;
                                            }
                                        }
                                        if clean && self.disjoint_mem_slice(pk, b, i2, t, src_v, rel, sz2) {
                                            let new_src = if rel == 0 {
                                                src_v
                                            } else {
                                                self.before(
                                                    b,
                                                    k as u32,
                                                    i2,
                                                    Inst {
                                                        op: O_PTRADD,
                                                        ty: T_PTR,
                                                        aux: PTR_INBOUNDS,
                                                        a: src_v,
                                                        b: VNONE,
                                                        c: rel as u32,
                                                    },
                                                )
                                            };
                                            b.insts[i2 as usize] = Inst {
                                                op: O_MEMCPY,
                                                ty: T_NONE,
                                                aux: 0,
                                                a: t.a,
                                                b: new_src,
                                                c: t.c,
                                            };
                                            any = true;
                                            break;
                                        }
                                    }
                                }
                            }
                            if self.mid_write_overlaps(pk, b, i1, mid_s, lo2, hi2) {
                                break;
                            }
                            continue;
                        }
                    } else if c.op == O_MEMSET && (c.aux & MEM_VOLATILE) == 0 {
                        let (c_s, mid_off1) = self.slot_base_off(b, c.a);
                        if c_s == mid_s {
                            let sz1_opt = int_bits(b, c.c);
                            if sz1_opt.is_some() && sz1_opt.unwrap() <= 0x7FFFFFFF {
                                let rel = mid_off2 - mid_off1;
                                if rel >= 0 && rel + sz2 <= sz1_opt.unwrap() as i64 {
                                    let fill_v = self.val(c.b);
                                    if fill_v != VNONE && fill_v != DROPPED && !self.has_pre_write_between(
                                        pk,
                                        b,
                                        i1,
                                        i2,
                                    ) {
                                        let mut clean = true;
                                        for j in i1 + 1..i2 {
                                            if self.repl[j as usize] == DROPPED || self.moved[j as usize] {
                                                continue;
                                            }
                                            if self.mid_write_overlaps(pk, b, j, mid_s, lo2, hi2) {
                                                clean = false;
                                                break;
                                            }
                                        }
                                        if clean {
                                            b.insts[i2 as usize] = Inst {
                                                op: O_MEMSET,
                                                ty: T_NONE,
                                                aux: 0,
                                                a: t.a,
                                                b: fill_v,
                                                c: t.c,
                                            };
                                            any = true;
                                            break;
                                        }
                                    }
                                }
                            }
                            if self.mid_write_overlaps(pk, b, i1, mid_s, lo2, hi2) {
                                break;
                            }
                            continue;
                        }
                    }
                    if self.mid_write_overlaps(pk, b, i1, mid_s, lo2, hi2) {
                        break;
                    }
                }
            }
        }
        return any;
    }

    pub(module) fn sink_copies(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.slots.len() == 0 {
            return false;
        }
        if self.forward_block_copies(pk, b) {
            self.refold = true;
            return true;
        }
        let ns = b.slots.len();
        let nb = b.blocks.len();
        self.sc_cs.truncate(0);
        self.sc_ci.truncate(0);
        self.sc_cb.truncate(0);
        self.sc_sz.truncate(0);
        for s in 0..ns {
            if self.sesc[s] || self.wat[s + 1] - self.wat[s] != 1 {
                continue;
            }
            let w = self.wl[self.wat[s] as usize];
            if w.copy == NONE {
                continue;
            }
            let ci = w.copy;
            if self.moved[ci as usize] || self.repl[ci as usize] != VNONE {
                continue;
            }
            let c = b.insts[ci as usize];
            let sz = int_bits(b, c.c);
            if c.op != O_MEMCPY || (c.aux & MEM_VOLATILE) != 0 || sz.is_none() || sz.unwrap() == 0 || self.wait_copies && sz.unwrap() <= 16 {
                continue;
            }
            if self.base(b, c.a) != s as u32 || self.base(b, c.b) == s as u32 || self.val(c.a) != c.a || self.val(c.b) == VNONE {
                continue;
            }
            self.sc_cs.push(s as u32);
            self.sc_ci.push(ci);
            self.sc_cb.push(w.blk);
            self.sc_sz.push(sz.unwrap() as i64);
        }
        if self.sc_cs.len() == 0 {
            return false;
        }
        return self.sink_copies_slow(pk, b, ns, nb);
    }

    // Sinks dominating `O_MEMCPY` initializers of private stack slots down to the dominator-tree
    // LCA of their uses (or clones copies `<= 128` bytes into two disjoint immediate dominator
    // subtrees) whenever `copy_src_clean` proves the source memory is unmodified along every path
    // from the original copy to the sink point(s).
    @noinline
    fn sink_copies_slow(self: &mut Self, pk: &Package, b: &mut Body, ns: usize, nb: usize) bool {
        let nc = self.sc_cs.len();
        fill(&mut self.sc_slot_to_c, ns, NONE);
        for q in 0..nc {
            self.sc_slot_to_c[self.sc_cs[q] as usize] = q as u32;
        }
        fill(&mut self.sc_lca, nc, NONE);
        fill(&mut self.sc_first, nc, NONE);
        fill(&mut self.sc_bad, nc, false);
        fill(&mut self.sc_uhead, nc, NONE);
        self.sc_unext.truncate(0);
        self.sc_uk.truncate(0);
        self.sc_uj.truncate(0);
        for q in 0..self.pre.len() + self.hoisted.len() {
            let j = if q < self.pre.len() {
                self.pre[q] as u32
            } else {
                self.hoisted[q - self.pre.len()] as u32
            };
            if self.repl[j as usize] != VNONE {
                continue;
            }
            let mu = b.insts[j as usize];
            if self.writes_inst(pk, b, mu) {
                return false;
            }
            lv::uses_edges(b, mu, &mut self.uses);
            for u in 0..self.uses.len() {
                let s = self.der_slot(b, self.val(self.uses[u]));
                if s != NONE && s as usize < ns && self.sc_slot_to_c[s as usize] != NONE {
                    self.sc_bad[self.sc_slot_to_c[s as usize] as usize] = true;
                }
            }
        }
        for k in 0..nb {
            if self.rpo[k] == NONE {
                continue;
            }
            let bk = b.blocks[k];
            for j in bk.start..bk.start + bk.len {
                if self.repl[j as usize] != VNONE || self.moved[j as usize] {
                    continue;
                }
                let u = b.insts[j as usize];
                if u.op == O_SLOTADDR || u.op == O_PTRADD {
                    continue;
                }
                lv::uses_edges(b, u, &mut self.uses);
                for x in 0..self.uses.len() {
                    let s = self.der_slot(b, self.val(self.uses[x]));
                    if s == NONE || s as usize >= ns {
                        continue;
                    }
                    let ci_idx = self.sc_slot_to_c[s as usize];
                    if ci_idx == NONE || self.sc_bad[ci_idx as usize] || j == self.sc_ci[ci_idx as usize] {
                        continue;
                    }
                    let idx = ci_idx as usize;
                    if !self.dominates(self.sc_cb[idx], k as u32) {
                        self.sc_bad[idx] = true;
                        continue;
                    }
                    if self.sc_sz[idx] <= 128 {
                        let ui = self.sc_uk.len() as u32;
                        self.sc_uk.push(k as u32);
                        self.sc_uj.push(j);
                        self.sc_unext.push(self.sc_uhead[idx]);
                        self.sc_uhead[idx] = ui;
                    }
                    let (nl, nf) = self.update_dom_lca(nb, self.sc_lca[idx], self.sc_first[idx], k as u32, j);
                    self.sc_lca[idx] = nl;
                    self.sc_first[idx] = nf;
                }
            }
        }
        let mut any = false;
        for q in 0..nc {
            if self.sc_bad[q] || self.sc_lca[q] == NONE {
                continue;
            }
            let tgt = self.sc_lca[q];
            let cb = self.sc_cb[q];
            let ci = self.sc_ci[q];
            let c = b.insts[ci as usize];
            let src = self.val(c.b);
            let src_s = self.der_slot(b, src);
            if src_s != NONE && src_s as usize < ns && self.sc_slot_to_c[src_s as usize] != NONE {
                continue;
            }
            if self.sc_first[q] == NONE && self.sc_sz[q] <= 128 {
                let mut c1 = NONE;
                let mut s1 = NONE;
                let mut f1 = NONE;
                let mut c2 = NONE;
                let mut s2 = NONE;
                let mut f2 = NONE;
                let mut two_ok = true;
                let mut ux = self.sc_uhead[q];
                let ulim = self.sc_uk.len();
                for _ in 0..ulim {
                    if ux == NONE {
                        break;
                    }
                    let uk = self.sc_uk[ux as usize];
                    let uj = self.sc_uj[ux as usize];
                    ux = self.sc_unext[ux as usize];
                    let mut ch = uk;
                    for _ in 0..nb {
                        let ip = self.idom[ch as usize];
                        if ip == tgt || ip == NONE {
                            break;
                        }
                        ch = ip;
                    }
                    if ch == tgt || self.idom[ch as usize] != tgt {
                        two_ok = false;
                        break;
                    }
                    if c1 == NONE || c1 == ch {
                        c1 = ch;
                        let (ns1, nf1) = self.update_dom_lca(nb, s1, f1, uk, uj);
                        s1 = ns1;
                        f1 = nf1;
                    } else if c2 == NONE || c2 == ch {
                        c2 = ch;
                        let (ns2, nf2) = self.update_dom_lca(nb, s2, f2, uk, uj);
                        s2 = ns2;
                        f2 = nf2;
                    } else {
                        two_ok = false;
                        break;
                    }
                }
                if two_ok && c1 != NONE && c2 != NONE && s1 != cb && s2 != cb && s1 != tgt && s2 != tgt && self.dominates(
                    cb,
                    s1,
                ) && self.dominates(cb, s2) && self.inner[s1 as usize] == self.inner[cb as usize] && self.inner[s2 as usize] == self.inner[cb as usize] {
                    let tr = term(b, tgt);
                    let both_imm = tr.op == O_BR && (b.edge_target(tr.b) == s1 && b.edge_target(tr.c) == s2 || b.edge_target(
                        tr.b,
                    ) == s2 && b.edge_target(tr.c) == s1);
                    if !both_imm {
                        let bt1 = b.blocks[s1 as usize];
                        let term1 = bt1.start + bt1.len - 1;
                        let ins1 = ast::pick(f1 != NONE, f1, term1);
                        let bt2 = b.blocks[s2 as usize];
                        let term2 = bt2.start + bt2.len - 1;
                        let ins2 = ast::pick(f2 != NONE, f2, term2);
                        let ok1 = self.copy_src_clean(pk, b, ci, cb, s1, ins1, src, self.sc_sz[q], false);
                        let disj1 = ok1 && self.cmark[s2 as usize] != self.cmark_id;
                        let ok2 = disj1 && self.copy_src_clean(pk, b, ci, cb, s2, ins2, src, self.sc_sz[q], false);
                        let disj2 = ok2 && self.cmark[s1 as usize] != self.cmark_id;
                        if disj2 {
                            self.moved[ci as usize] = true;
                            self.blk_of[ci as usize] = s1;
                            if ins1 == term1 {
                                self.hoisted.push(s1 as u64 << 32 | ci as u64);
                            } else {
                                self.pre.push(ins1 as u64 << 32 | ci as u64);
                            }
                            let ci2 = b.push_at(c, ci);
                            self.repl.push(VNONE);
                            self.frepl.push(VNONE);
                            self.moved.push(true);
                            self.blk_of.push(s2);
                            if ins2 == term2 {
                                self.hoisted.push(s2 as u64 << 32 | ci2 as u64);
                            } else {
                                self.pre.push(ins2 as u64 << 32 | ci2 as u64);
                            }
                            any = true;
                            continue;
                        }
                    }
                }
            }
            if tgt != cb && self.dominates(cb, tgt) {
                let mut cur_t = tgt;
                let mut cur_ins = if self.sc_first[q] != NONE {
                    self.sc_first[q]
                } else {
                    let bt = b.blocks[cur_t as usize];
                    bt.start + bt.len - 1
                };
                let mut found = false;
                for _ in 0..32u32 {
                    if cur_t == NONE || cur_t == cb || !self.dominates(cb, cur_t) {
                        break;
                    }
                    if self.inner[cur_t as usize] == self.inner[cb as usize] && self.dom_chain_intact(
                        b,
                        cb,
                        cur_t,
                        false,
                    ) && self.copy_src_clean(pk, b, ci, cb, cur_t, cur_ins, src, self.sc_sz[q], false) {
                        found = true;
                        break;
                    }
                    cur_t = self.idom[cur_t as usize];
                    if cur_t != NONE && cur_t != cb {
                        let bt = b.blocks[cur_t as usize];
                        cur_ins = bt.start + bt.len - 1;
                    }
                }
                if !found {
                    continue;
                }
                let bt = b.blocks[cur_t as usize];
                let term_i = bt.start + bt.len - 1;
                self.moved[ci as usize] = true;
                self.blk_of[ci as usize] = cur_t;
                if cur_ins == term_i {
                    self.hoisted.push(cur_t as u64 << 32 | ci as u64);
                } else {
                    self.pre.push(cur_ins as u64 << 32 | ci as u64);
                }
                any = true;
            }
        }
        return any;
    }

    pub(module) fn sink_load(self: &mut Self, pk: &Package, b: &Body, k: u32, i: u32, t: Inst) bool {
        let bk = b.blocks[k as usize];
        let lo = (t.c as i32) as i64;
        let hi = lo + type_bytes(t.ty, pk.ptr_bytes) as i64;
        for j in i + 1..bk.start + bk.len - 1 {
            let u = b.insts[j as usize];
            if self.moved[j as usize] || self.repl[j as usize] != VNONE {
                return false;
            }
            lv::uses(b, u, &mut self.uses);
            for q in 0..self.uses.len() {
                if self.uses[q] == i {
                    return false;
                }
            }
            if u.op == O_CALL {
                if !self.call_apart(pk, b, j, u, t.a, lo, hi) {
                    return false;
                }
                self.moved[i as usize] = true;
                if j + 1 == bk.start + bk.len - 1 {
                    self.hoisted.push(k as u64 << 32 | i as u64);
                } else {
                    self.pre.push((j + 1) as u64 << 32 | i as u64);
                }
                return true;
            }
            if u.op == O_LOAD || writes_memory(u) {
                return false;
            }
        }
        return false;
    }

    pub(module) fn slot_escapes(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        let ni = b.insts.len();
        if self.sl_ev_i.len() == 0 {
            self.sl_at.truncate(0);
            self.sl_in.truncate(0);
            return;
        }
        fill(&mut self.sl_at, ni, 0);
        fill(&mut self.sl_in, nb, 0);
        let mut bgen = replace(&mut self.sl_bgen, Vector::<u64>::new());
        fill(&mut bgen, nb, 0);
        for ev in 0..self.sl_ev_i.len() {
            let m = self.sl_ev_m[ev];
            bgen[self.sl_ev_k[ev] as usize] |= m;
            self.sl_at[self.sl_ev_i[ev] as usize] |= m;
        }
        let n = self.order.len();
        for _ in 0..nb + 1 {
            let mut changed = false;
            for q in 0..n {
                let k = self.order[q] as usize;
                let out = self.sl_in[k] | bgen[k];
                if out == 0 {
                    continue;
                }
                for x in self.succ_at[k]..self.succ_at[k + 1] {
                    let s = self.succs[x as usize] as usize;
                    let nxt = self.sl_in[s] | out;
                    if nxt != self.sl_in[s] {
                        self.sl_in[s] = nxt;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        for k in 0..nb {
            let mut acc = self.sl_in[k];
            if acc == 0 && bgen[k] == 0 {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let e = self.sl_at[i as usize];
                self.sl_at[i as usize] = acc;
                acc |= e;
            }
        }
        self.sl_bgen = bgen;
    }

    pub(module) const fn arg_span_apart(
        pk: &Package,
        b: &Body,
        sy: Sym,
        base: Value,
        off: i64,
        lo: i64,
        hi: i64,
        k: u32,
        v: Value,
    ) bool {
        let (vb, vo) = address_of(b, v);
        let s = if sy.span != NONE && k as u64 < pk.spans[sy.span as usize] {
            pk.spans[(sy.span + 1 + k) as usize]
        } else {
            SPAN_ANY
        };
        if s == SPAN_NONE {
            return true;
        }
        return vb == base && s != SPAN_ANY && !(span_lo(s) + vo < off + hi && off + lo < span_hi(s) + vo);
    }

    pub(module) const fn slot_apart(self: &Self, pk: &Package, b: &Body, i: u32, t: Inst, a: Value, lo: i64, hi: i64) bool {
        let q = self.der_slot(b, a);
        if q >= 64 || self.pder.len() == 0 {
            return false;
        }
        if self.sl_at.len() != 0 && (i as usize >= self.sl_at.len() || (self.sl_at[i as usize] >> q as u64 & 1) != 0) {
            return false;
        }
        if t.op == O_STORE || t.op == O_LOAD || t.op == O_MEMCPY || t.op == O_MEMSET {
            return self.der_slot(b, t.a) != q;
        }
        if t.op != O_CALL {
            return false;
        }
        let sy = pk.syms[b.syms[t.a as usize] as usize];
        let np = b.pool[t.b as usize];
        let (base, off) = address_of(b, a);
        for k in 0..t.aux as u32 {
            let v = b.pool[(t.c + k) as usize];
            if self.der_slot(b, v) != q {
                continue;
            }
            if k < np {
                let pt = b.pool[(t.b + 3 + k) as usize];
                if (pt & AGG) != 0 && b.pool[(pt & ~AGG) as usize] <= pk.arg_copy {
                    continue;
                }
                if k < 64 && ((self.call_wargs(pk, b, t) | self.call_esc(pk, b, t)) >> k as u64 & 1) == 0 {
                    continue;
                }
            }
            if !Opt::arg_span_apart(pk, b, sy, base, off, lo, hi, k, v) {
                return false;
            }
        }
        return true;
    }

    pub(module) const fn call_apart(self: &Self, pk: &Package, b: &Body, i: u32, t: Inst, a: Value, lo: i64, hi: i64) bool {
        let c = self.class(a);
        if c < CL_NOALIAS || c >= CL_FROZEN || (class_bit(c) & self.sbits) != 0 || (self.owned_args(pk, b, t) & class_bit(
            c,
        )) != 0 {
            return false;
        }
        let sy = pk.syms[b.syms[t.a as usize] as usize];
        let (base, off) = address_of(b, a);
        for q in 0..t.aux as u32 {
            let v = b.pool[(t.c + q) as usize];
            if (self.under_bits(self.acc(b, i, v)) & class_bit(c)) != 0 && !Opt::arg_span_apart(
                pk,
                b,
                sy,
                base,
                off,
                lo,
                hi,
                q,
                v,
            ) {
                return false;
            }
        }
        return true;
    }

    const fn rodata_bounds(self: &Self, pk: &Package, b: &Body, v0: Value, off0: i64, need: i64, depth: u32) bool {
        let mut v = v0;
        let mut off = off0;
        for _ in 0..4usize {
            if v == VNONE || (v & VFLAG) != 0 {
                return false;
            }
            if (v & VPARAM) != 0 {
                if depth == 0 {
                    return false;
                }
                let p = v & ~VPARAM;
                let e = b.blocks[0];
                if p >= e.param_start && p < e.param_start + e.param_len as u32 {
                    return false;
                }
                let mut bk_i = NONE;
                for bi in 1..b.blocks.len() {
                    let bk = b.blocks[bi];
                    if p >= bk.param_start && p < bk.param_start + bk.param_len as u32 {
                        bk_i = bi as u32;
                        break;
                    }
                }
                if bk_i == NONE {
                    return false;
                }
                let qi = p - b.blocks[bk_i as usize].param_start;
                let p0 = self.pred_at[bk_i as usize];
                let p1 = self.pred_at[bk_i as usize + 1];
                if p0 == p1 {
                    return false;
                }
                for pe in p0..p1 {
                    let u = self.preds[pe as usize];
                    let ub = b.blocks[u as usize];
                    if ub.len == 0 {
                        return false;
                    }
                    let tm = b.insts[(ub.start + ub.len - 1) as usize];
                    if tm.op == O_JMP {
                        if b.edge_target(tm.a) != bk_i || !self.rodata_bounds(
                            pk,
                            b,
                            b.edge_arg(tm.a, qi),
                            off,
                            need,
                            depth - 1,
                        ) {
                            return false;
                        }
                    } else if tm.op == O_BR {
                        let mut matched = false;
                        if b.edge_target(tm.b) == bk_i {
                            matched = true;
                            if !self.rodata_bounds(pk, b, b.edge_arg(tm.b, qi), off, need, depth - 1) {
                                return false;
                            }
                        }
                        if b.edge_target(tm.c) == bk_i {
                            matched = true;
                            if !self.rodata_bounds(pk, b, b.edge_arg(tm.c, qi), off, need, depth - 1) {
                                return false;
                            }
                        }
                        if !matched {
                            return false;
                        }
                    } else {
                        return false;
                    }
                }
                return true;
            }
            let a = b.insts[v as usize];
            if a.op == O_SYMADDR {
                let s = pk.syms[b.syms[a.a as usize] as usize];
                if s.kind != SK_DATA || s.def == NONE || !pk.data[s.def as usize].readonly {
                    return false;
                }
                let o = off + a.b as i32;
                return o >= 0 && o + need <= pk.data[s.def as usize].size;
            }
            if a.op == O_PTRADD && a.b == VNONE {
                off += a.c as i32;
                v = a.a;
                continue;
            }
            if a.op == O_SELECT && depth != 0 {
                return self.rodata_bounds(pk, b, a.b, off, need, depth - 1) && self.rodata_bounds(
                    pk,
                    b,
                    a.c,
                    off,
                    need,
                    depth - 1,
                );
            }
            return false;
        }
        return false;
    }

    const fn rodata_load(self: &Self, pk: &Package, b: &Body, t: Inst) bool {
        if t.op != O_LOAD || (t.a & VFLAG) != 0 {
            return false;
        }
        let (base, off0) = address(b, t);
        return self.rodata_bounds(pk, b, base, off0, type_bytes(t.ty, pk.ptr_bytes), 2);
    }

    pub(module) const fn safe_load(self: &Self, pk: &Package, b: &Body, t: Inst) bool {
        if (t.a & VFLAG) != 0 {
            return false;
        }
        if self.rodata_load(pk, b, t) {
            return true;
        }
        let mut size: i64 = -1;
        let (base, off0) = address(b, t);
        let mut off = off0;
        if (base & VFLAG) != 0 {
            return false;
        }
        if (base & VPARAM) != 0 {
            let p = base & ~VPARAM;
            let e = b.blocks[0];
            if b.sig != NONE && p >= e.param_start && p < e.param_start + b.pool[b.sig as usize] {
                let k = p - e.param_start;
                let code = b.pool[(b.sig + 3 + k) as usize];
                if (code & AGG) != 0 {
                    size = b.pool[(code & ~AGG) as usize];
                } else if k as usize < b.refs.len() {
                    size = b.refs[k as usize] & REF_BYTES;
                }
            }
        } else {
            let a = b.insts[base as usize];
            if a.op == O_SLOTADDR {
                size = b.slots[a.a as usize].size;
            } else if a.op == O_SYMADDR {
                let s = pk.syms[b.syms[a.a as usize] as usize];
                if (s.kind == SK_DATA || s.kind == SK_TLS) && s.def != NONE {
                    size = pk.data[s.def as usize].size;
                    off += a.b as i32;
                }
            }
        }
        return off >= 0 && off + type_bytes(t.ty, pk.ptr_bytes) as i64 <= size;
    }

    const fn dom_latches(self: &Self, b: &Body, k: u32, h: u32) bool {
        if k == h {
            return true;
        }
        if (b.blocks[k as usize].flags & BLOCK_RARE) != 0 {
            return false;
        }
        let mut any = false;
        for p in self.pred_at[h as usize]..self.pred_at[h as usize + 1] {
            let u = self.preds[p as usize];
            if self.dominates(h, u) {
                any = true;
                if !self.dominates(k, u) {
                    return false;
                }
            }
        }
        return any;
    }

    @always_inline
    pub(module) fn hoist(self: &mut Self, pk: &Package, b: &Body, k: u32, i: u32, load: bool, kept: bool, one: bool) bool {
        let h = self.inner[k as usize];
        if h == NONE || self.preh[h as usize] == NONE {
            return false;
        }
        let fl: u32 = load as u32 | kept as u32 << 1 | one as u32 << 2;
        return self.hoist_slow(pk, b, k, i, fl);
    }

    @noinline
    fn hoist_slow(self: &mut Self, pk: &Package, b: &Body, k: u32, i: u32, fl: u32) bool {
        let load = (fl & 1) != 0;
        let frozen_load = load && i as usize < self.acls.len() && self.acls[i as usize] == CL_FROZEN;
        let kept = (fl & 2) != 0 || frozen_load;
        let one = (fl & 4) != 0;
        let t = b.insts[i as usize];
        let tls = tls_addr(pk, b, t);
        let konst = t.op == O_ICONST || t.op == O_FCONST || t.op == O_WCONST || t.op == O_SLOTADDR || t.op == O_SYMADDR && !tls;
        let div_op = t.op >= O_SDIV && t.op <= O_UREM;
        if !load && !konst && !tls && !div_op && !speculable(pk, b, t) {
            return false;
        }
        let mut target = k;
        let private = load && self.private(t);
        let delta_load = load && tbaa(t) == TBAA_COUNT_DELTA as usize;
        let rodata = load && self.rodata_load(pk, b, t);
        let spec_safe_load = load && !one && (rodata || private || frozen_load || {
            let ac = self.class(t.a);
            ac >= CL_NOALIAS && ac < CL_FROZEN && (class_bit(ac) & self.sbits) == 0
        }) && self.safe_load(pk, b, t);
        loop {
            let h = self.inner[target as usize];
            if h == NONE || self.preh[h as usize] == NONE || !self.invariant(b, t, h) || (tls || delta_load) && self.moves_task(
                pk,
                b,
                h,
            ) {
                break;
            }
            if load && !self.dom_latches(b, target, h) && !(spec_safe_load && (b.blocks[target as usize].flags & BLOCK_RARE) == 0) {
                break;
            }
            if load && !kept && !delta_load && !rodata {
                if private {
                    if self.pwrite[h as usize] {
                        break;
                    }
                } else {
                    let mem = if self.sbits != 0 {
                        self.member(i)
                    } else {
                        0u64
                    };
                    let cls = self.scope_overlap(self.loop_acc(i, h), mem);
                    if (self.writes[h as usize] & cls) != 0 && (tbaa(t) == 0 && (self.tags[h as usize] & ~(1u16 << TBAA_COUNT)) != 0 || tbaa(
                        t,
                    ) != 0 && (self.tags[h as usize] & (1u16 << tbaa(t) as u16 | 1)) != 0) && !self.fields_apart(
                        pk,
                        b,
                        h,
                        t,
                        cls,
                    ) {
                        break;
                    }
                }
            }
            let p = self.preh[h as usize];
            let mut stop = one;
            if div_op {
                if (b.blocks[target as usize].flags & BLOCK_RARE) != 0 {
                    break;
                }
                if !self.safe_div_at(pk, b, t, self.ub_end[p as usize]) {
                    if target == k && k == h && self.runs_first_pure(pk, b, k, i) {
                        stop = true;
                    } else {
                        break;
                    }
                }
            }
            target = p;
            if stop {
                break;
            }
        }
        if target == k {
            return false;
        }
        self.moved[i as usize] = true;
        self.blk_of[i as usize] = target;
        self.hoisted.push(target as u64 << 32 | i as u64);
        return true;
    }

    fn build_his_index(self: &mut Self, b: &Body) {
        let nsl = b.slots.len();
        fill(&mut self.his_at, nsl + 1, 0u32);
        let nb = b.blocks.len();
        for ob in 0..nb {
            if self.rpo[ob] == NONE {
                continue;
            }
            let bk = b.blocks[ob];
            if bk.len <= 1 {
                continue;
            }
            for j in bk.start..bk.start + bk.len - 1 {
                let u = b.insts[j as usize];
                let op = u.op;
                if op == O_STORE || op == O_LOAD || op == O_MEMCPY || op == O_MEMSET || op == O_ALOAD || op == O_ASTORE || op == O_ARMW || op == O_ACAS {
                    let sa = self.der_slot(b, u.a);
                    if sa != NONE && sa as usize < nsl && !self.pesc[sa as usize] {
                        self.his_at[sa as usize + 1] += 1;
                    }
                    if op == O_MEMCPY {
                        let sb = self.der_slot(b, u.b);
                        if sb != NONE && sb != sa && sb as usize < nsl && !self.pesc[sb as usize] {
                            self.his_at[sb as usize + 1] += 1;
                        }
                    }
                }
            }
        }
        for s in 0..nsl {
            self.his_at[s + 1] += self.his_at[s];
        }
        let tot = self.his_at[nsl] as usize;
        if self.his_inst.len() < tot {
            self.his_inst.resize_default(tot);
            self.his_blk.resize_default(tot);
        }
        let mut cur = Vector::<u32>::with_capacity(nsl);
        cur.extend_from_slice(self.his_at.as_slice()[0..nsl]);
        for ob in 0..nb {
            if self.rpo[ob] == NONE {
                continue;
            }
            let bk = b.blocks[ob];
            if bk.len <= 1 {
                continue;
            }
            for j in bk.start..bk.start + bk.len - 1 {
                let u = b.insts[j as usize];
                let op = u.op;
                if op == O_STORE || op == O_LOAD || op == O_MEMCPY || op == O_MEMSET || op == O_ALOAD || op == O_ASTORE || op == O_ARMW || op == O_ACAS {
                    let sa = self.der_slot(b, u.a);
                    if sa != NONE && sa as usize < nsl && !self.pesc[sa as usize] {
                        let at = cur[sa as usize] as usize;
                        self.his_inst[at] = j;
                        self.his_blk[at] = ob as u32;
                        cur[sa as usize] = (at + 1) as u32;
                    }
                    if op == O_MEMCPY {
                        let sb = self.der_slot(b, u.b);
                        if sb != NONE && sb != sa && sb as usize < nsl && !self.pesc[sb as usize] {
                            let at = cur[sb as usize] as usize;
                            self.his_inst[at] = j;
                            self.his_blk[at] = ob as u32;
                            cur[sb as usize] = (at + 1) as u32;
                        }
                    }
                }
            }
        }
        self.his_ready = true;
    }

    // Hoist a non-volatile loop-invariant `O_STORE` into a non-escaping private stack slot `s`
    // out of loop `h` into its preheader when no other write in `h` aliases the written byte
    // range `[lo, hi)`, every read of `[lo, hi)` inside `h` is dominated by `i`, and either
    // `i` executes unconditionally at loop header entry before any exit/side-effect or `[lo, hi)`
    // is never read outside loop `h`.
    @noinline
    pub(module) fn hoist_inv_store(self: &mut Self, pk: &Package, b: &Body, k: u32, i: u32) bool {
        let t = b.insts[i as usize];
        if t.op != O_STORE || (t.aux & MEM_VOLATILE) != 0 {
            return false;
        }
        let h0 = self.inner[k as usize];
        if h0 == NONE || self.preh[h0 as usize] == NONE || !self.invariant(b, t, h0) {
            return false;
        }
        let (s, off_base) = self.slot_base_off(b, t.a);
        if s == NONE || s as usize >= b.slots.len() || self.pesc[s as usize] {
            return false;
        }
        let lo = off_base + (t.c as i32) as i64;
        let sz = type_bytes(b.type_of(t.b), pk.ptr_bytes) as i64;
        let hi = lo + sz;
        if lo < 0 || hi > b.slots[s as usize].size as i64 {
            return false;
        }
        if !self.his_ready {
            self.build_his_index(b);
        }
        let nsl = b.slots.len();
        if self.his_pre_end < self.pre.len() {
            if self.his_pre_slot.len() < nsl {
                fill(&mut self.his_pre_slot, nsl, false);
            }
            for pe in self.his_pre_end..self.pre.len() {
                let pj = self.pre[pe] as u32;
                let pu = b.insts[pj as usize];
                if pu.op == O_STORE || pu.op == O_MEMCPY || pu.op == O_MEMSET || pu.op == O_ASTORE || pu.op == O_ARMW || pu.op == O_ACAS {
                    let ps = self.der_slot(b, pu.a);
                    if ps != NONE && ps as usize < nsl {
                        self.his_pre_slot[ps as usize] = true;
                    }
                }
            }
            self.his_pre_end = self.pre.len();
        }
        if s as usize < self.his_pre_slot.len() && self.his_pre_slot[s as usize] {
            return false;
        }
        let p0 = self.his_at[s as usize] as usize;
        let p1 = self.his_at[s as usize + 1] as usize;
        let mut target = k;
        loop {
            let h = self.inner[target as usize];
            if h == NONE || self.preh[h as usize] == NONE || !self.invariant(b, t, h) {
                break;
            }
            let mut ok = true;
            for p in p0..p1 {
                let lb = self.his_blk[p];
                if !self.in_loop(h, lb) {
                    continue;
                }
                let j = self.his_inst[p];
                if j == i || self.repl[j as usize] != VNONE {
                    continue;
                }
                let u = b.insts[j as usize];
                let op = u.op;
                if op == O_STORE {
                    if self.der_slot(b, u.a) == s {
                        let (su, uo) = self.slot_base_off(b, u.a);
                        if su != s {
                            ok = false;
                            break;
                        }
                        let ulo = uo + (u.c as i32) as i64;
                        let uhi = ulo + type_bytes(b.type_of(u.b), pk.ptr_bytes) as i64;
                        if !(uhi <= lo || ulo >= hi) {
                            ok = false;
                            break;
                        }
                    }
                } else if op == O_MEMCPY || op == O_MEMSET || op == O_ASTORE || op == O_ARMW || op == O_ACAS {
                    if self.der_slot(b, u.a) == s {
                        ok = false;
                        break;
                    }
                }
                if self.moved[j as usize] {
                    continue;
                }
                let mut reads_s = false;
                if op == O_LOAD && self.der_slot(b, u.a) == s {
                    let (su, uo) = self.slot_base_off(b, u.a);
                    if su != s {
                        reads_s = true;
                    } else {
                        let rlo = uo + (u.c as i32) as i64;
                        let rhi = rlo + type_bytes(u.ty, pk.ptr_bytes) as i64;
                        reads_s = !(rhi <= lo || rlo >= hi);
                    }
                } else if op == O_MEMCPY && self.der_slot(b, u.b) == s {
                    reads_s = true;
                } else if (op == O_ALOAD || op == O_ARMW || op == O_ACAS) && self.der_slot(b, u.a) == s {
                    reads_s = true;
                }
                if reads_s {
                    if target == lb {
                        if target != k || j < i {
                            ok = false;
                            break;
                        }
                    } else if !self.dominates(target, lb) {
                        ok = false;
                        break;
                    }
                }
            }
            if !ok {
                break;
            }
            let runs_entry = target == k && k == h && self.runs_first_pure(pk, b, k, i);
            let mut dead_out = runs_entry;
            if !dead_out {
                dead_out = true;
                for p in p0..p1 {
                    let ob = self.his_blk[p];
                    if self.in_loop(h, ob) {
                        continue;
                    }
                    let j = self.his_inst[p];
                    if self.repl[j as usize] != VNONE {
                        continue;
                    }
                    let u = b.insts[j as usize];
                    let op = u.op;
                    if op == O_LOAD && self.der_slot(b, u.a) == s {
                        let (su, uo) = self.slot_base_off(b, u.a);
                        if su != s {
                            dead_out = false;
                            break;
                        }
                        let rlo = uo + (u.c as i32) as i64;
                        let rhi = rlo + type_bytes(u.ty, pk.ptr_bytes) as i64;
                        if !(rhi <= lo || rlo >= hi) {
                            dead_out = false;
                            break;
                        }
                    } else if op == O_MEMCPY && self.der_slot(b, u.b) == s {
                        dead_out = false;
                        break;
                    } else if (op == O_ALOAD || op == O_ARMW || op == O_ACAS) && self.der_slot(b, u.a) == s {
                        dead_out = false;
                        break;
                    }
                }
            }
            if !dead_out {
                break;
            }
            target = self.preh[h as usize];
        }
        if target == k {
            return false;
        }
        self.moved[i as usize] = true;
        self.blk_of[i as usize] = target;
        self.hoisted.push(target as u64 << 32 | i as u64);
        return true;
    }

    @noinline
    const fn moves_task(self: &Self, pk: &Package, b: &Body, h: u32) bool {
        if pk.no_coro_migrate {
            return false;
        }
        let r = self.lb_at[h as usize];
        for q in (r >> 32) as u32..r as u32 {
            let bk = b.blocks[self.lbs[q as usize] as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_CALL {
                    let sy = pk.syms[b.syms[t.a as usize] as usize];
                    let cfx = self.call_fx(pk, b, t);
                    if (cfx & FX_PREEMPT) != 0 || (cfx & FX_WRITE) != 0 && !no_preempt_libc(pk.spell(sy.name)) {
                        return true;
                    }
                } else if (t.op == O_CALLIND || t.op == O_ASM || t.op == O_SYS) && self.writes_inst(pk, b, t) {
                    return true;
                }
            }
        }
        return false;
    }

    pub(module) fn offset_test(self: &mut Self, pk: &Package, b: &mut Body, h: u32) bool {
        let p = self.preh[h as usize];
        let th = term(b, h);
        if p == NONE || th.op != O_BR || (th.a & (VPARAM | VFLAG)) != 0 || th.a == VNONE || b.edge_target(th.b) == h || b.edge_target(
            th.c,
        ) == h {
            return false;
        }
        if !self.in_loop(h, b.edge_target(th.b)) || self.in_loop(h, b.edge_target(th.c)) {
            return false;
        }
        let c = b.insts[th.a as usize];
        let ule = c.aux == C_ULE;
        if c.op != O_ICMP || c.aux != C_ULT && !ule || (c.a & (VPARAM | VFLAG)) != 0 || c.a == VNONE || !self.outside(
            c.b,
            h,
        ) {
            return false;
        }
        let s = b.insts[c.a as usize];
        let hb = b.blocks[h as usize];
        let checked = s.op == O_ADDO && (s.aux & OV_SIGNED) == 0;
        if s.op != O_ADD && !checked || !is_int(s.ty) || s.ty == T_I128 || (s.a & VPARAM) == 0 || s.a == VNONE || (s.a & ~VPARAM) < hb.param_start || (s.a & ~VPARAM) >= hb.param_start + hb.param_len as u32 {
            return false;
        }
        let off = int_bits(b, s.b);
        let bits = type_bits(s.ty, 8);
        let top = if bits >= 64 {
            ~0u64
        } else {
            (1u64 << bits as u64) - 1
        };
        if off.is_none() || off.unwrap() == 0 || off.unwrap() > top {
            return false;
        }
        let kc = off.unwrap();
        let qi = (s.a & ~VPARAM) - hb.param_start;
        let mut d: u64 = 0;
        for j in self.pred_at[h as usize]..self.pred_at[h as usize + 1] {
            let pb = self.preds[j as usize];
            b.succ_edges(term(b, pb), &mut self.edges);
            for e in 0..self.edges.len() {
                let ed = self.edges[e];
                if b.edge_target(ed) != h {
                    continue;
                }
                let x = self.val(b.edge_arg(ed, qi));
                if pb == p {
                    let st = int_bits(b, x);
                    if st.is_none() || st.unwrap() > top - kc {
                        return false;
                    }
                    continue;
                }
                if (x & (VPARAM | VFLAG)) != 0 || x == VNONE {
                    return false;
                }
                let u = b.insts[x as usize];
                let u_add = u.op == O_ADD || u.op == O_ADDO && (u.aux & OV_SIGNED) == 0;
                let k = if !u_add || u.ty != s.ty {
                    0u64
                } else if u.a == s.a {
                    int_bits(b, u.b).unwrap_or(0) & top
                } else if u.b == s.a {
                    int_bits(b, u.a).unwrap_or(0) & top
                } else {
                    0u64
                };
                if k == 0 || d != 0 && k != d {
                    return false;
                }
                d = k;
            }
        }
        let n = self.val(c.b);
        let slack = ast::pick(ule, 0u64, 1u64);
        if d == 0 || (d != 1 || ule) && self.ubound(pk, b, n, UB_DEPTH).unwrap_or(top) > top - d + slack {
            return false;
        }
        let n2 = if ule && kc == 1 {
            n
        } else {
            let at = b.blocks[p as usize].start + b.blocks[p as usize].len - 1;
            let kv = self.constant(b, s.ty, kc);
            let zv = self.constant(b, s.ty, 0);
            let ge = self.placed(b, p, at, Inst { op: O_ICMP, ty: T_I8, aux: C_UGE, a: n, b: kv, c: VNONE }, false);
            let kd = ast::pick(ule, self.constant(b, s.ty, kc - 1), kv);
            let dv = self.placed(b, p, at, Inst { op: O_SUB, ty: s.ty, aux: 0, a: n, b: kd, c: VNONE }, false);
            self.placed(b, p, at, Inst { op: O_SELECT, ty: s.ty, aux: 0, a: ge, b: dv, c: zv }, false)
        };
        b.insts[th.a as usize] = Inst { op: O_ICMP, ty: c.ty, aux: C_ULT, a: s.a, b: n2, c: VNONE };
        if checked {
            b.insts[c.a as usize] = Inst { op: O_ADD, ty: s.ty, aux: 0, a: s.a, b: s.b, c: VNONE };
            self.frepl[c.a as usize] = self.constant(b, T_I8, 0);
        }
        return true;
    }

    pub(module) fn hoist_call(self: &mut Self, pk: &Package, b: &Body, k: u32, i: u32) bool {
        let h = self.inner[k as usize];
        let t = b.insts[i as usize];
        let back = (self.call_fx(pk, b, t) & FX_STALL) == 0;
        if h == NONE || h != k && !back || self.preh[h as usize] == NONE || self.writes[h as usize] != 0 || self.tags[h as usize] != 0 {
            return false;
        }
        for q in 0..t.aux as u32 {
            if !self.outside(b.pool[(t.c + q) as usize], h) {
                return false;
            }
        }
        for j in b.blocks[k as usize].start..i {
            if self.repl[j as usize] == VNONE && !self.moved[j as usize] && writes_memory(b.insts[j as usize]) {
                return false;
            }
        }
        let target = self.preh[h as usize];
        self.moved[i as usize] = true;
        self.blk_of[i as usize] = target;
        self.hoisted.push(target as u64 << 32 | i as u64);
        return true;
    }

    pub(module) const fn runs_first(self: &Self, b: &Body, k: u32, i: u32) bool {
        if self.inner[k as usize] != k {
            return false;
        }
        for j in b.blocks[k as usize].start..i {
            let t = b.insts[j as usize];
            let op = t.op;
            if op == O_CALL || op == O_CALLIND || op == O_ASM || op == O_SYS && !sys_is_prefetch(t.aux) || op >= O_SDIV && op <= O_UREM || op == O_VAARG {
                return false;
            }
        }
        return true;
    }

    @noinline
    pub(module) fn runs_first_pure(self: &Self, pk: &Package, b: &Body, k: u32, i: u32) bool {
        if self.inner[k as usize] != k {
            return false;
        }
        for j in b.blocks[k as usize].start..i {
            if self.moved[j as usize] || self.repl[j as usize] != VNONE {
                continue;
            }
            if !self.arm_barrier_free(pk, b, b.insts[j as usize]) {
                return false;
            }
        }
        return true;
    }

    // Instruction `i` of block `k` in a loop, `(x + a) + b`, `(x + a) - b`, `(x - a) + b` or `(x - a) - b`
    // of plain integers with `x` varying in the loop and `a`, `b` from outside it: `x` plus or minus the one
    // value of `a` and `b` (made before `i`, which a later walk moves out of the loop), so an index
    // `i + m - j - 1` of an inner loop is its counter plus an invariant (LLVM's Reassociate ranks loop
    // invariants together). Exact modulo the type's bits.
    pub(module) fn ensure_wuse(self: &mut Self, b: &Body) {
        if self.wuse_ok {
            return;
        }
        self.wuse_ok = true;
        let ni = b.insts.len().min(self.ops_at.len().saturating_sub(1));
        fill(&mut self.wuse, ni, 0u8);
        for j in 0..ni {
            let non_pa: u8 = ast::pick(b.insts[j].op != O_PTRADD, 0x80u8, 0u8);
            let a = self.ops_at[j] as usize;
            let e = self.ops_at[j + 1] as usize;
            for q in a..e {
                let v = self.ops[q];
                if (v & (VPARAM | VFLAG)) == 0 && v as usize < ni {
                    let cur = self.wuse[v as usize];
                    let cnt = (cur & 0x7Fu8).saturating_add(1).min(127u8);
                    self.wuse[v as usize] = cur & 0x80u8 | non_pa | cnt;
                }
            }
        }
    }

    pub(module) fn invariant_sum(self: &mut Self, b: &mut Body, k: u32, i: u32) {
        let t = b.insts[i as usize];
        let h = self.inner[k as usize];
        if h == NONE || t.op != O_ADD && t.op != O_SUB || t.aux != 0 || !is_int(t.ty) || t.ty == T_I128 || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE || !self.inv_val(
            b,
            t.b,
            h,
            INV_DEPTH,
        ) || self.inv_val(b, t.a, h, INV_DEPTH) {
            return;
        }
        let u = b.insts[t.a as usize];
        if u.op != O_ADD && u.op != O_SUB || u.aux != 0 || u.ty != t.ty {
            return;
        }
        let (x, a) = if self.inv_val(b, u.b, h, INV_DEPTH) && !self.inv_val(b, u.a, h, INV_DEPTH) {
            (u.a, u.b)
        } else if u.op == O_ADD && self.inv_val(b, u.a, h, INV_DEPTH) && !self.inv_val(b, u.b, h, INV_DEPTH) {
            (u.b, u.a)
        } else {
            (VNONE, VNONE)
        };
        if x == VNONE {
            return;
        }
        // If combining `a` and `t.b` creates a runtime loop-invariant (not a constant fold) while `u` has
        // other uses in the body, reassociation saves no loop instruction and adds a live-through register.
        if !(int_bits(b, a).is_some() && int_bits(b, t.b).is_some()) {
            self.ensure_wuse(b);
            if t.a as usize < self.wuse.len() && (self.wuse[t.a as usize] & 0x7F) > 1 {
                return;
            }
        }
        // x + a + b = x + (a + b); x + a - b = x + (a - b); x - a + b = x + (b - a); x - a - b = x - (a + b).
        let (op, p, q, top) = if u.op == O_ADD {
            (t.op, a, t.b, O_ADD)
        } else if t.op == O_ADD {
            (O_SUB, t.b, a, O_ADD)
        } else {
            (O_ADD, a, t.b, O_SUB)
        };
        let w = self.before(b, k, i, Inst { op: op, ty: t.ty, aux: 0, a: p, b: q, c: 0 });
        b.insts[i as usize] = Inst { op: top, ty: t.ty, aux: 0, a: x, b: w, c: 0 };
    }

    fn inv_val(self: &Self, b: &Body, v: Value, h: u32, d: u32) bool {
        if self.outside(v, h) {
            return true;
        }
        if d == 0 || (v & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let t = b.insts[v as usize];
        return (t.op == O_ADD || t.op == O_SUB) && self.inv_val(b, t.a, h, d - 1) && self.inv_val(b, t.b, h, d - 1);
    }

    pub(module) const fn invariant(self: &Self, b: &Body, t: Inst, h: u32) bool {
        let f = op_form(t.op);
        if f == F_VOP {
            for q in 0..t.b {
                if !self.outside(b.pool[(t.a + q) as usize], h) {
                    return false;
                }
            }
            return true;
        }
        return (!lv::operand_a(f) || self.outside(t.a, h)) && (!lv::operand_b(f) || self.outside(t.b, h)) && (!lv::operand_c(
            f,
        ) || self.outside(t.c, h));
    }

    pub(module) const fn outside(self: &Self, v: Value, h: u32) bool {
        if v == VNONE {
            return true;
        }
        let d = if (v & VPARAM) != 0 {
            self.pblock[(v & ~VPARAM) as usize]
        } else {
            self.blk_of[(v & ~VFLAG) as usize]
        };
        return !self.in_loop(h, d);
    }
}
