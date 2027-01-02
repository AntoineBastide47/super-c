// LIR tail deduplication, slot DSE, switch-chain folding, tail-rec, and SSA rebuild.
import lir::opt::core as *;
import lir::opt::analysis as *;
import lir::opt::walk_ifconv as *;
import lir::opt::thread as *;
import lir::opt::combines as *;
import lir::opt::mem_hoist as *;
import lir::opt::simplify as *;
import lir::opt::simd_fold as *;
import lir::opt::const_fold as *;
import lir::opt::pkg_fx as *;
import lir::opt::pkg_xform as *;
import lir::ir as *;
import ir::core as core;
import lir::verify as lv;
import lir::inline as il;
import lir::pairs as pa;
import lir::wide as wd;
import ast::ast as ast;

fn can_narrow_shift_op(b: &Body, ptr: u32, v: Value, nt: u8, nbits: u64, icount: &Vector<u8>) (bool, Value) {
    if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || v as usize >= icount.len() || icount[v as usize] != 1 {
        return (false, VNONE);
    }
    let s = b.insts[v as usize];
    if s.op != O_SHL && s.op != O_LSHR || !is_int(s.ty) || s.ty == T_I128 || s.ty == T_PTR {
        return (false, VNONE);
    }
    let sx = if s.op == O_SHL {
        ext_from(b, s.a, nt)
    } else if (s.a & (VPARAM | VFLAG)) == 0 && s.a != VNONE && b.insts[s.a as usize].op == O_ZEXT && b.type_of(
        b.insts[s.a as usize].a,
    ) == nt {
        b.insts[s.a as usize].a
    } else {
        VNONE
    };
    if sx == VNONE {
        return (false, VNONE);
    }
    let wm = width_mask(s.ty, ptr);
    if (~zero_bits(b, s.b, ptr, ZB_DEPTH) & wm) >= nbits {
        return (false, VNONE);
    }
    if ext_from(b, s.b, nt) != VNONE {
        return (true, sx);
    }
    if (s.b & (VPARAM | VFLAG)) == 0 && s.b != VNONE && s.b as usize < icount.len() && icount[s.b as usize] == 1 {
        let sb = b.insts[s.b as usize];
        if sb.op == O_ICONST {
            return (true, sx);
        }
        if sb.op == O_ZEXT || sb.op == O_SEXT {
            let ity = b.type_of(sb.a);
            if is_int(ity) && ity != T_PTR && ity != T_I128 {
                return (true, sx);
            }
        }
    }
    return (false, VNONE);
}

const fn apply_narrow_shift_amt(b: &mut Body, ptr: u32, amt: Value, nt: u8) Value {
    let ex = ext_from(b, amt, nt);
    if ex != VNONE {
        return ex;
    }
    let sb = b.insts[amt as usize];
    if sb.op == O_ICONST {
        b.insts[amt as usize] = Inst { op: O_ICONST, ty: nt, aux: 0, a: sb.a, b: 0, c: VNONE };
        return amt;
    }
    let ity = b.type_of(sb.a);
    let nop = if type_bytes(ity, ptr) > type_bytes(nt, ptr) {
        O_TRUNC
    } else {
        O_ZEXT
    };
    b.insts[amt as usize] = Inst { op: nop, ty: nt, aux: 0, a: sb.a, b: VNONE, c: VNONE };
    return amt;
}

extend Opt {
    fn tail_collect(
        self: &mut Self,
        pk: &Package,
        b: &Body,
        e: u32,
        rpos: &mut Vector<u32>,
        blks: &mut Vector<u32>,
        boff: &mut Vector<u32>,
        insts: &mut Vector<u32>,
    ) bool {
        let be0 = b.blocks[e as usize];
        if be0.len == 1 {
            let tm0 = b.insts[be0.start as usize];
            if tm0.op == O_RET || tm0.op == O_JMP && b.edge_nargs(tm0.a) == 0 {
                return false;
            }
        }
        let loop_e = self.inner[e as usize];
        let b0 = blks.len();
        let i0 = insts.len();
        let o0 = boff.len();
        blks.push(e);
        rpos[e as usize] = 0;
        let mut cur = b0;
        let mut ok = true;
        while cur < blks.len() {
            let u = blks[cur];
            cur += 1;
            let bu = b.blocks[u as usize];
            boff.push(insts.len() as u32);
            for j in 0..bu.len {
                let idx = bu.start + j;
                let t = b.insts[idx as usize];
                if pure_const(pk, b, t) {
                    continue;
                }
                let f = op_form(t.op);
                if f == F_ASM || f == F_SWITCH {
                    ok = false;
                    break;
                }
                if insts.len() - i0 >= TAIL_INSTS_MAX {
                    ok = false;
                    break;
                }
                insts.push(idx);
            }
            if !ok {
                break;
            }
            let tm = term(b, u);
            let ne = if tm.op == O_JMP {
                1u32
            } else if tm.op == O_BR {
                2u32
            } else {
                0u32
            };
            for ei in 0..ne {
                let ed = if tm.op == O_JMP {
                    tm.a
                } else {
                    ast::pick(ei == 0, tm.b, tm.c)
                };
                let s = b.edge_target(ed);
                if self.dominates(e, s) {
                    if s == e || self.rpo[s as usize] <= self.rpo[u as usize] {
                        ok = false;
                        break;
                    }
                    if rpos[s as usize] == NONE {
                        if s == 0 || b.blocks[s as usize].param_len != 0 || self.inner[s as usize] != loop_e || self.inner[s as usize] == s || blks.len() - b0 >= TAIL_BLOCKS_MAX {
                            ok = false;
                            break;
                        }
                        rpos[s as usize] = (blks.len() - b0) as u32;
                        blks.push(s);
                    }
                } else {
                    let ls = self.inner[s as usize];
                    let safe_loop = ls == NONE || ls == loop_e || loop_e != NONE && self.dominates(ls, loop_e);
                    if s == 0 || !safe_loop && (b.blocks[e as usize].flags & BLOCK_RARE) == 0 {
                        ok = false;
                        break;
                    }
                }
            }
            if !ok {
                break;
            }
        }
        if ok && blks.len() - b0 == 1 {
            let be = b.blocks[e as usize];
            let tm = term(b, e);
            if be.len == 1 && (tm.op == O_RET || tm.op == O_JMP && b.edge_nargs(tm.a) == 0) {
                ok = false;
            }
        }
        for q in b0..blks.len() {
            rpos[blks[q] as usize] = NONE;
        }
        if !ok {
            blks.truncate(b0);
            boff.truncate(o0);
            insts.truncate(i0);
            return false;
        }
        boff.push(insts.len() as u32);
        return true;
    }

    const fn tail_loc(
        b: &Body,
        blks: &Vector<u32>,
        boff: &Vector<u32>,
        insts: &Vector<u32>,
        b0: usize,
        b1: usize,
        o0: usize,
        idx: u32,
    ) (u32, u32) {
        for bi in 0..b1 - b0 {
            let bk = b.blocks[blks[b0 + bi] as usize];
            if idx >= bk.start && idx < bk.start + bk.len {
                let s = boff[o0 + bi] as usize;
                let e = boff[o0 + bi + 1] as usize;
                for ji in s..e {
                    if insts[ji] == idx {
                        return (bi as u32, (ji - s) as u32);
                    }
                }
                return (bi as u32, NONE);
            }
        }
        return (NONE, NONE);
    }

    const fn tail_blk_idx(blks: &Vector<u32>, b0: usize, b1: usize, blk: u32) u32 {
        for bi in 0..b1 - b0 {
            if blks[b0 + bi] == blk {
                return bi as u32;
            }
        }
        return NONE;
    }

    @noinline
    const fn tail_hash_val(
        pk: &Package,
        b: &Body,
        blks: &Vector<u32>,
        boff: &Vector<u32>,
        insts: &Vector<u32>,
        span: u64,
        h: u64,
        v: Value,
    ) u64 {
        if v == VNONE || (v & VPARAM) != 0 {
            return mix(h, v);
        }
        let vi = v & ~VFLAG;
        let c = b.insts[vi as usize];
        if pure_const(pk, b, c) {
            return mix(mix(h, c.op as u64 | c.ty as u64 << 8), c.a as u64 | c.b as u64 << 32);
        }
        let b0 = (span & 0xFFFFFu64) as usize;
        let nb = (span >> 20 & 0xFFFFFu64) as usize;
        let o0 = (span >> 40) as usize;
        for bi in 0..nb {
            let bk = b.blocks[blks[b0 + bi] as usize];
            if vi >= bk.start && vi < bk.start + bk.len {
                let s = boff[o0 + bi] as usize;
                let e = boff[o0 + bi + 1] as usize;
                let mut rj = NONE;
                for ji in s..e {
                    if insts[ji] == vi {
                        rj = (ji - s) as u32;
                        break;
                    }
                }
                return mix(h, bi as u64 << 32 | rj as u64 | (v & VFLAG) as u64);
            }
        }
        return mix(h, v as u64 | 1u64 << 48);
    }

    fn tail_hash(
        self: &mut Self,
        pk: &Package,
        b: &Body,
        blks: &Vector<u32>,
        boff: &Vector<u32>,
        insts: &Vector<u32>,
        b0: usize,
        b1: usize,
        o0: usize,
    ) u64 {
        let nb = b1 - b0;
        let span = b0 as u64 | nb as u64 << 20 | o0 as u64 << 40;
        let mut h: u64 = mix(0x9E3779B97F4A7C15u64, nb as u64);
        h = mix(h, b.blocks[blks[b0] as usize].flags & BLOCK_RARE);
        for bi in 0..nb {
            let s = boff[o0 + bi] as usize;
            let e = boff[o0 + bi + 1] as usize;
            h = mix(h, (e - s) as u64);
            for ji in s..e {
                let t = b.insts[insts[ji] as usize];
                h = mix(h, t.op as u64 | t.ty as u64 << 8 | t.aux as u64 << 16);
                let f = op_form(t.op);
                if f == F_CALL || f == F_PANIC {
                    h = mix(h, t.a);
                } else if t.op == O_SYMADDR {
                    h = mix(h, t.a as u64 | t.b as u64 << 32);
                } else if f == F_JMP {
                    let tg = b.edge_target(t.a);
                    let ri = Opt::tail_blk_idx(blks, b0, b1, tg);
                    h = mix(
                        h,
                        if ri != NONE {
                            ri
                        } else {
                            tg as u64 | 1u64 << 32
                        },
                    );
                    h = mix(h, b.edge_nargs(t.a));
                } else if f == F_BR {
                    let tg0 = b.edge_target(t.b);
                    let ri0 = Opt::tail_blk_idx(blks, b0, b1, tg0);
                    let tg1 = b.edge_target(t.c);
                    let ri1 = Opt::tail_blk_idx(blks, b0, b1, tg1);
                    h = mix(
                        h,
                        if ri0 != NONE {
                            ri0
                        } else {
                            tg0 as u64 | 1u64 << 32
                        },
                    );
                    h = mix(
                        h,
                        if ri1 != NONE {
                            ri1
                        } else {
                            tg1 as u64 | 1u64 << 32
                        },
                    );
                }
                let um = lv::op_use_mask(t.op);
                if (um & (lv::U_POOL | lv::U_EDGE)) == 0 {
                    if (um & lv::U_A) != 0 && t.a != VNONE {
                        h = Opt::tail_hash_val(pk, b, blks, boff, insts, span, h, t.a);
                    }
                    if (um & lv::U_B) != 0 && t.b != VNONE {
                        h = Opt::tail_hash_val(pk, b, blks, boff, insts, span, h, t.b);
                    }
                    if (um & lv::U_C) != 0 && t.c != VNONE {
                        h = Opt::tail_hash_val(pk, b, blks, boff, insts, span, h, t.c);
                    }
                } else {
                    lv::uses_edges(b, t, &mut self.duse);
                    for q in 0..self.duse.len() {
                        h = Opt::tail_hash_val(pk, b, blks, boff, insts, span, h, self.duse[q]);
                    }
                }
            }
        }
        return h | 1;
    }

    const fn tail_val(
        pk: &Package,
        b: &Body,
        blks: &Vector<u32>,
        boff: &Vector<u32>,
        insts: &Vector<u32>,
        b10: usize,
        b11: usize,
        o10: usize,
        b20: usize,
        b21: usize,
        o20: usize,
        v: Value,
        w: Value,
    ) bool {
        if v == VNONE || w == VNONE || ((v | w) & VPARAM) != 0 {
            return v == w;
        }
        if (v & VFLAG) != (w & VFLAG) {
            return false;
        }
        let i = v & ~VFLAG;
        let j = w & ~VFLAG;
        let s = b.insts[i as usize];
        let u = b.insts[j as usize];
        if pure_const(pk, b, s) {
            return pure_const(pk, b, u) && s.op == u.op && s.ty == u.ty && s.aux == u.aux && s.a == u.a && s.b == u.b;
        }
        if pure_const(pk, b, u) {
            return false;
        }
        let (r1b, r1j) = Opt::tail_loc(b, blks, boff, insts, b10, b11, o10, i);
        let (r2b, r2j) = Opt::tail_loc(b, blks, boff, insts, b20, b21, o20, j);
        if r1b != NONE || r2b != NONE {
            return r1b == r2b && r1j == r2j && r1j != NONE;
        }
        return v == w;
    }

    const fn tail_edge_equal(
        pk: &Package,
        b: &Body,
        blks: &Vector<u32>,
        boff: &Vector<u32>,
        insts: &Vector<u32>,
        b10: usize,
        b11: usize,
        o10: usize,
        b20: usize,
        b21: usize,
        o20: usize,
        e1: u32,
        e2: u32,
    ) bool {
        let t1 = b.edge_target(e1);
        let t2 = b.edge_target(e2);
        let i1 = Opt::tail_blk_idx(blks, b10, b11, t1);
        let i2 = Opt::tail_blk_idx(blks, b20, b21, t2);
        if i1 != NONE || i2 != NONE {
            if i1 != i2 {
                return false;
            }
        } else if t1 != t2 {
            return false;
        }
        let n = b.edge_nargs(e1);
        if n != b.edge_nargs(e2) {
            return false;
        }
        for q in 0..n {
            if !Opt::tail_val(
                pk,
                b,
                blks,
                boff,
                insts,
                b10,
                b11,
                o10,
                b20,
                b21,
                o20,
                b.edge_arg(e1, q),
                b.edge_arg(e2, q),
            ) {
                return false;
            }
        }
        return true;
    }

    // Checks structural equivalence of two single-entry CFG tail regions (`b10..b11` vs `b20..b21`)
    // for tail deduplication (`dedup_tails`). Requires identical `BLOCK_RARE` flags, matching block
    // lengths, opcodes/types/aux fields, call signatures, and alpha-equivalent internal SSA values
    // and edge arguments via `tail_val`/`tail_edge_equal`.
    const fn tail_equal(
        pk: &Package,
        b: &Body,
        blks: &Vector<u32>,
        boff: &Vector<u32>,
        insts: &Vector<u32>,
        b10: usize,
        b11: usize,
        o10: usize,
        b20: usize,
        b21: usize,
        o20: usize,
    ) bool {
        let nb = b11 - b10;
        if nb != b21 - b20 {
            return false;
        }
        if (b.blocks[blks[b10] as usize].flags & BLOCK_RARE) != (b.blocks[blks[b20] as usize].flags & BLOCK_RARE) {
            return false;
        }
        for bi in 0..nb {
            let s1 = boff[o10 + bi] as usize;
            let e1 = boff[o10 + bi + 1] as usize;
            let s2 = boff[o20 + bi] as usize;
            let e2 = boff[o20 + bi + 1] as usize;
            if e1 - s1 != e2 - s2 {
                return false;
            }
            for k in 0..e1 - s1 {
                let s = b.insts[insts[s1 + k] as usize];
                let u = b.insts[insts[s2 + k] as usize];
                if s.op != u.op || s.ty != u.ty || s.aux != u.aux {
                    return false;
                }
                let f = op_form(s.op);
                if f == F_CALL || f == F_CALLIND {
                    if f == F_CALL && s.a != u.a {
                        return false;
                    }
                    if f == F_CALLIND && !Opt::tail_val(
                        pk,
                        b,
                        blks,
                        boff,
                        insts,
                        b10,
                        b11,
                        o10,
                        b20,
                        b21,
                        o20,
                        s.a,
                        u.a,
                    ) {
                        return false;
                    }
                    if !same_call_sig(b, s.b, u.b) {
                        return false;
                    }
                    for q in 0..s.aux as u32 {
                        if !Opt::tail_val(
                            pk,
                            b,
                            blks,
                            boff,
                            insts,
                            b10,
                            b11,
                            o10,
                            b20,
                            b21,
                            o20,
                            b.pool[(s.c + q) as usize],
                            b.pool[(u.c + q) as usize],
                        ) {
                            return false;
                        }
                    }
                    continue;
                }
                if f == F_JMP {
                    if !Opt::tail_edge_equal(pk, b, blks, boff, insts, b10, b11, o10, b20, b21, o20, s.a, u.a) {
                        return false;
                    }
                    continue;
                }
                if f == F_BR {
                    if !Opt::tail_val(pk, b, blks, boff, insts, b10, b11, o10, b20, b21, o20, s.a, u.a) || !Opt::tail_edge_equal(
                        pk,
                        b,
                        blks,
                        boff,
                        insts,
                        b10,
                        b11,
                        o10,
                        b20,
                        b21,
                        o20,
                        s.b,
                        u.b,
                    ) || !Opt::tail_edge_equal(pk, b, blks, boff, insts, b10, b11, o10, b20, b21, o20, s.c, u.c) {
                        return false;
                    }
                    continue;
                }
                let a = !lv::operand_a(f) && s.a == u.a || lv::operand_a(f) && Opt::tail_val(
                    pk,
                    b,
                    blks,
                    boff,
                    insts,
                    b10,
                    b11,
                    o10,
                    b20,
                    b21,
                    o20,
                    s.a,
                    u.a,
                );
                let bb = !lv::operand_b(f) && s.b == u.b || lv::operand_b(f) && Opt::tail_val(
                    pk,
                    b,
                    blks,
                    boff,
                    insts,
                    b10,
                    b11,
                    o10,
                    b20,
                    b21,
                    o20,
                    s.b,
                    u.b,
                );
                let c = !lv::operand_c(f) && s.c == u.c || lv::operand_c(f) && Opt::tail_val(
                    pk,
                    b,
                    blks,
                    boff,
                    insts,
                    b10,
                    b11,
                    o10,
                    b20,
                    b21,
                    o20,
                    s.c,
                    u.c,
                );
                if !a || !bb || !c {
                    return false;
                }
            }
        }
        return true;
    }

    fn tail_reaches(
        self: &mut Self,
        pk: &Package,
        b: &Body,
        blks: &Vector<u32>,
        boff: &Vector<u32>,
        insts: &Vector<u32>,
        b0: usize,
        b1: usize,
        o0: usize,
        e2: u32,
        dead: &Vector<bool>,
    ) bool {
        let e1 = blks[b0];
        for bi in 0..b1 - b0 {
            let s = boff[o0 + bi] as usize;
            let e = boff[o0 + bi + 1] as usize;
            for ji in s..e {
                lv::uses_edges(b, b.insts[insts[ji] as usize], &mut self.duse);
                for q in 0..self.duse.len() {
                    let v = self.duse[q];
                    if v == VNONE {
                        continue;
                    }
                    if (v & VPARAM) == 0 && pure_const(pk, b, b.insts[(v & ~VFLAG) as usize]) {
                        continue;
                    }
                    let d = self.def_blk(v);
                    if d == NONE || d == 0 || self.dominates(e1, d) {
                        continue;
                    }
                    for pq in self.pred_at[e2 as usize]..self.pred_at[e2 as usize + 1] {
                        let p = self.preds[pq as usize];
                        if !dead[p as usize] && !self.dominates(d, p) {
                            return false;
                        }
                    }
                }
            }
        }
        return true;
    }

    fn tail_entry_const(self: &mut Self, pk: &Package, b: &mut Body, e1: u32, v: Value, hmap: &mut Map<u32, u32>) Value {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
            return v;
        }
        let d = self.def_blk(v);
        if d == 0 || d == NONE || self.dominates(e1, d) {
            return v;
        }
        let t = b.insts[v as usize];
        if !pure_const(pk, b, t) {
            return v;
        }
        let have = switch hmap.get(&v) {
            Some(x) => *x,
            None => NONE,
        };
        if have != NONE {
            return have;
        }
        let ni = b.insts.len() as u32;
        b.insts.push(t);
        b.locs.push(0);
        if b.inl.len() != 0 {
            b.inl.push(0);
        }
        self.repl.push(VNONE);
        self.frepl.push(VNONE);
        self.moved.push(false);
        if self.nofx.len() != 0 {
            self.nofx.push(false);
        }
        self.blk_of.push(0);
        self.extra.push(ni);
        hmap.insert(v, ni);
        return ni;
    }

    fn tail_hoist(
        self: &mut Self,
        pk: &Package,
        b: &mut Body,
        blks: &Vector<u32>,
        boff: &Vector<u32>,
        insts: &Vector<u32>,
        b0: usize,
        b1: usize,
        o0: usize,
        hmap: &mut Map<u32, u32>,
    ) {
        let e1 = blks[b0];
        let mut args = Vector::<Value>::new();
        for bi in 0..b1 - b0 {
            let s = boff[o0 + bi] as usize;
            let e = boff[o0 + bi + 1] as usize;
            for ji in s..e {
                let idx = insts[ji];
                let mut t = b.insts[idx as usize];
                let f = op_form(t.op);
                let mut any = false;
                if f == F_CALL || f == F_CALLIND {
                    if f == F_CALLIND {
                        let v = self.tail_entry_const(pk, b, e1, t.a, hmap);
                        any = any || v != t.a;
                        t.a = v;
                    }
                    for q in 0..t.aux as u32 {
                        let at = (t.c + q) as usize;
                        let v = self.tail_entry_const(pk, b, e1, b.pool[at], hmap);
                        b.pool[at] = v;
                    }
                } else if f == F_JMP {
                    let n = b.edge_nargs(t.a);
                    if n != 0 {
                        let mut changed_e = false;
                        args.truncate(0);
                        for q in 0..n {
                            let old = b.edge_arg(t.a, q);
                            let nv = self.tail_entry_const(pk, b, e1, old, hmap);
                            changed_e = changed_e || nv != old;
                            args.push(nv);
                        }
                        if changed_e {
                            t.a = b.edge(b.edge_target(t.a), &args);
                            any = true;
                        }
                    }
                } else if f == F_BR {
                    let va = self.tail_entry_const(pk, b, e1, t.a, hmap);
                    any = any || va != t.a;
                    t.a = va;
                    for side in 0..2u32 {
                        let ed = ast::pick(side == 0, t.b, t.c);
                        let n = b.edge_nargs(ed);
                        if n != 0 {
                            let mut changed_e = false;
                            args.truncate(0);
                            for q in 0..n {
                                let old = b.edge_arg(ed, q);
                                let nv = self.tail_entry_const(pk, b, e1, old, hmap);
                                changed_e = changed_e || nv != old;
                                args.push(nv);
                            }
                            if changed_e {
                                let ned = b.edge(b.edge_target(ed), &args);
                                if side == 0 {
                                    t.b = ned;
                                } else {
                                    t.c = ned;
                                }
                                any = true;
                            }
                        }
                    }
                } else {
                    if lv::operand_a(f) {
                        let v = self.tail_entry_const(pk, b, e1, t.a, hmap);
                        any = any || v != t.a;
                        t.a = v;
                    }
                    if lv::operand_b(f) {
                        let v = self.tail_entry_const(pk, b, e1, t.b, hmap);
                        any = any || v != t.b;
                        t.b = v;
                    }
                    if lv::operand_c(f) {
                        let v = self.tail_entry_const(pk, b, e1, t.c, hmap);
                        any = any || v != t.c;
                        t.c = v;
                    }
                }
                if any {
                    b.insts[idx as usize] = t;
                }
            }
        }
    }

    // Eliminates dead stores, `O_MEMSET`, and `O_MEMCPY` to non-escaping local stack slots via
    // Intra-block dead store elimination for non-volatile stores overwritten through the same base pointer.
    fn dse_ptr_stores(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked || (self.kept & KB_INSTS) != 0 && (self.body_ops & OF_STORE) == 0 {
            return false;
        }
        let has_blk_ops = (self.kept & KB_INSTS) != 0 && self.blk_ops.len() >= b.blocks.len();
        let mut killed = false;
        let dead_inst = Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: VNONE };
        let mut pw_base: [Value; 32] = [VNONE; 32];
        let mut pw_lo: [i64; 32] = [0; 32];
        let mut pw_hi: [i64; 32] = [0; 32];
        for k in 0..b.blocks.len() {
            if has_blk_ops && (self.blk_ops[k] & OF_STORE) == 0 {
                continue;
            }
            let mut npw: usize = 0;
            let bk = b.blocks[k];
            let mut i = bk.start + bk.len;
            while i > bk.start {
                i -= 1;
                let t = b.insts[i as usize];
                if t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 {
                    let (pbase, pboff) = address_of(b, t.a);
                    let plo = pboff + (t.c as i32) as i64;
                    let psz = type_bytes(b.type_of(t.b), pk.ptr_bytes) as i64;
                    let phi = plo + psz;
                    if psz > 0 && plo >= -0x40000000 && phi <= 0x40000000 {
                        let mut covered = false;
                        for w in 0..npw {
                            if pw_base[w] == pbase && pw_lo[w] <= plo && pw_hi[w] >= phi {
                                covered = true;
                                break;
                            }
                        }
                        if covered {
                            b.insts[i as usize] = dead_inst;
                            killed = true;
                            continue;
                        }
                        if npw < 32 {
                            pw_base[npw] = pbase;
                            pw_lo[npw] = plo;
                            pw_hi[npw] = phi;
                            npw += 1;
                        }
                    }
                    continue;
                }
                if t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 {
                    if npw != 0 {
                        let (lbase, lboff) = address_of(b, t.a);
                        let llo = lboff + (t.c as i32) as i64;
                        let lhi = llo + type_bytes(t.ty, pk.ptr_bytes) as i64;
                        let ok_off = llo >= -0x40000000 && lhi <= 0x40000000;
                        let mut dst_w: usize = 0;
                        for w in 0..npw {
                            if ok_off && pw_base[w] == lbase && (pw_hi[w] <= llo || pw_lo[w] >= lhi) {
                                pw_base[dst_w] = pw_base[w];
                                pw_lo[dst_w] = pw_lo[w];
                                pw_hi[dst_w] = pw_hi[w];
                                dst_w += 1;
                            }
                        }
                        npw = dst_w;
                    }
                    continue;
                }
                if t.op == O_SECRET || t.op == O_PUBLIC || t.op == O_PTRADD || (op_flags(t.op) & OF_PURE) != 0 && !(t.op >= O_SDIV && t.op <= O_UREM) {
                    continue;
                }
                npw = 0;
            }
        }
        if killed {
            self.renumber(pk, b);
        }
        return killed;
    }

    // Narrow `O_TRUNC` of widened single-use shifts (`O_SHL`/`O_LSHR`) and bitwise/add combinations of them
    // (e.g. rotated narrow integers widened to `i64`) when shift counts are proven `< bits(nt)`.
    pub(module) fn narrow_trunc_shifts(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked || b.insts.len() == 0 || (self.kept & KB_INSTS) != 0 && (self.body_ext & BX_TRUNC) == 0 {
            return false;
        }
        self.tables(pk, b, K_SLOTS);
        self.readers(b);
        let ni = b.insts.len();
        let ptr = pk.ptr_bytes;
        let dead_inst = Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: VNONE };
        let mut changed = false;
        for i in 0..ni {
            let t = b.insts[i];
            if t.op != O_TRUNC || !is_int(t.ty) || t.ty == T_PTR || t.ty == T_I128 || (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
                continue;
            }
            let nt = t.ty;
            let nbits = type_bits(nt, ptr) as u64;
            let wi = t.a as usize;
            if wi >= self.icount.len() || self.icount[wi] != 1 {
                continue;
            }
            let w = b.insts[wi];
            if !is_int(w.ty) || w.ty == T_I128 || w.ty == T_PTR || w.ty == nt {
                continue;
            }
            if w.op == O_SHL || w.op == O_LSHR {
                let (ok, sx) = can_narrow_shift_op(b, ptr, t.a, nt, nbits, &self.icount);
                if ok {
                    let ns = apply_narrow_shift_amt(b, ptr, w.b, nt);
                    b.insts[i] = Inst { op: w.op, ty: nt, aux: 0, a: sx, b: ns, c: VNONE };
                    b.insts[wi] = dead_inst;
                    changed = true;
                }
                continue;
            }
            if (w.op == O_OR || w.op == O_XOR || w.op == O_AND || w.op == O_ADD) && w.a != w.b {
                let (sa_ok, sa_x) = can_narrow_shift_op(b, ptr, w.a, nt, nbits, &self.icount);
                let (sb_ok, sb_x) = can_narrow_shift_op(b, ptr, w.b, nt, nbits, &self.icount);
                if !sa_ok && !sb_ok {
                    continue;
                }
                let ea = if sa_ok {
                    w.a
                } else {
                    ext_from(b, w.a, nt)
                };
                let eb = if sb_ok {
                    w.b
                } else {
                    ext_from(b, w.b, nt)
                };
                if ea == VNONE || eb == VNONE {
                    continue;
                }
                if sa_ok {
                    let sh = b.insts[w.a as usize];
                    let ns = apply_narrow_shift_amt(b, ptr, sh.b, nt);
                    b.insts[w.a as usize] = Inst { op: sh.op, ty: nt, aux: 0, a: sa_x, b: ns, c: VNONE };
                }
                if sb_ok {
                    let sh = b.insts[w.b as usize];
                    let ns = apply_narrow_shift_amt(b, ptr, sh.b, nt);
                    b.insts[w.b as usize] = Inst { op: sh.op, ty: nt, aux: 0, a: sb_x, b: ns, c: VNONE };
                }
                b.insts[i] = Inst { op: w.op, ty: nt, aux: 0, a: ea, b: eb, c: VNONE };
                b.insts[wi] = dead_inst;
                changed = true;
            }
        }
        if changed {
            self.renumber_insts(pk, b);
        }
        return changed;
    }

    // backward bitset liveness (up to 64 slots, bounded by `nb + 8` iterations) combined with
    // intra-block byte-interval kill tracking for partial overwrites.
    pub(module) fn dse_slots(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked {
            return false;
        }
        let pkilled = self.dse_ptr_stores(pk, b);
        if b.slots.len() == 0 || (self.kept & KB_INSTS) != 0 && (self.body_ops & (OF_STORE | OF_MEMBLOCK)) == 0 && (self.body_ext & BX_SYS) == 0 {
            return pkilled;
        }
        self.tables(pk, b, K_SLOTS);
        if self.pder.len() == 0 {
            return pkilled;
        }
        let nsl_all = b.slots.len();
        fill(&mut self.dse_sbit, nsl_all, 255u8);
        let mut nc: u32 = 0;
        let mut cand: u64 = 0;
        let mut leaked_m: u64 = 0;
        for q in 0..nsl_all {
            if !self.pleak[q] && nc < 64 {
                self.dse_sbit[q] = nc as u8;
                cand |= 1u64 << nc as u64;
                nc += 1;
            }
        }
        // Also track leaked local stack slots for dead stores after the last observable read/call
        // before function return (no local stack slot can be observed after `O_RET`).
        let mut always_esc_m: u64 = 0;
        for q in 0..nsl_all {
            if self.pleak[q] && nc < 64 {
                self.dse_sbit[q] = nc as u8;
                let bit_q = 1u64 << nc as u64;
                cand |= bit_q;
                leaked_m |= bit_q;
                if q >= 64 {
                    always_esc_m |= bit_q;
                }
                nc += 1;
            }
        }
        if cand == 0 {
            return pkilled;
        }
        let nb = b.blocks.len();
        let ni32 = b.insts.len() as u32;
        let n_ord = self.order.len();
        fill(&mut self.dse_in, nb, 0);
        fill(&mut self.dse_out, nb, 0);
        fill(&mut self.dse_gen, nb, 0);
        fill(&mut self.dse_kill, nb, 0);
        for oi in 0..n_ord {
            let k = self.order[oi] as usize;
            let mut gk: u64 = 0;
            let mut kk: u64 = 0;
            let bk = b.blocks[k];
            let mut i = bk.start + bk.len;
            while i > bk.start {
                i -= 1;
                let t = b.insts[i as usize];
                if t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 {
                    if (t.a & (VPARAM | VFLAG)) == 0 && t.a < ni32 && b.insts[t.a as usize].op == O_SLOTADDR && t.c == 0 {
                        let qa = b.insts[t.a as usize].a as usize;
                        if qa < nsl_all && !self.pleak[qa] && self.dse_sbit[qa] < 64 && type_bytes(
                            b.type_of(t.b),
                            pk.ptr_bytes,
                        ) >= b.slots[qa].size {
                            let bit = 1u64 << self.dse_sbit[qa] as u64;
                            gk &= ~bit;
                            kk |= bit;
                        }
                    }
                    if (t.b & (VPARAM | VFLAG)) == 0 && t.b < ni32 {
                        let qb = self.pder[t.b as usize] as usize;
                        if qb < nsl_all && self.dse_sbit[qb] < 64 {
                            let bit = 1u64 << self.dse_sbit[qb] as u64;
                            gk |= bit;
                            kk &= ~bit;
                        }
                    }
                    continue;
                }
                if t.op == O_MEMSET && (t.aux & MEM_VOLATILE) == 0 {
                    if (t.a & (VPARAM | VFLAG)) == 0 && t.a < ni32 && b.insts[t.a as usize].op == O_SLOTADDR {
                        let qa = b.insts[t.a as usize].a as usize;
                        if qa < nsl_all && !self.pleak[qa] && self.dse_sbit[qa] < 64 {
                            if let Some(sz) = int_bits(b, t.c) {
                                if sz >= b.slots[qa].size as u64 {
                                    let bit = 1u64 << self.dse_sbit[qa] as u64;
                                    gk &= ~bit;
                                    kk |= bit;
                                }
                            }
                        }
                    }
                    continue;
                }
                if t.op == O_SYS {
                    let wb = sys_write_bytes(t.aux);
                    if wb != 0 && (t.a & (VPARAM | VFLAG)) == 0 && t.a < ni32 && b.insts[t.a as usize].op == O_SLOTADDR {
                        let qa = b.insts[t.a as usize].a as usize;
                        if qa < nsl_all && !self.pleak[qa] && self.dse_sbit[qa] < 64 && wb >= b.slots[qa].size {
                            let bit = 1u64 << self.dse_sbit[qa] as u64;
                            gk &= ~bit;
                            kk |= bit;
                        }
                    }
                    if wb != 0 && sys_no_escape_ptr(t.aux) {
                        continue;
                    }
                    gk |= leaked_m;
                    kk &= ~leaked_m;
                }
                if t.op == O_PTRADD {
                    continue;
                }
                if t.op == O_MEMCPY && (t.aux & MEM_VOLATILE) == 0 {
                    if (t.a & (VPARAM | VFLAG)) == 0 && t.a < ni32 && b.insts[t.a as usize].op == O_SLOTADDR {
                        let qa = b.insts[t.a as usize].a as usize;
                        if qa < nsl_all && !self.pleak[qa] && self.dse_sbit[qa] < 64 {
                            if let Some(sz) = int_bits(b, t.c) {
                                if sz >= b.slots[qa].size as u64 {
                                    let bit = 1u64 << self.dse_sbit[qa] as u64;
                                    gk &= ~bit;
                                    kk |= bit;
                                }
                            }
                        }
                    }
                    let mut known_src = false;
                    if (t.b & (VPARAM | VFLAG)) == 0 && t.b < ni32 {
                        let qb = self.pder[t.b as usize] as usize;
                        if qb < nsl_all {
                            known_src = true;
                            if self.dse_sbit[qb] < 64 {
                                let bit = 1u64 << self.dse_sbit[qb] as u64;
                                gk |= bit;
                                kk &= ~bit;
                            }
                        }
                    }
                    if !known_src && leaked_m != 0 {
                        let rm = self.dse_escaped_at(nsl_all, i, leaked_m, always_esc_m);
                        gk |= rm;
                        kk &= ~rm;
                    }
                    continue;
                }
                if leaked_m != 0 {
                    let rm = self.dse_revive_leaked(pk, b, nsl_all, ni32, i, t, leaked_m, always_esc_m);
                    gk |= rm;
                    kk &= ~rm;
                }
                let u0 = self.ops_at[i as usize];
                let u1 = self.ops_at[i as usize + 1];
                for u in u0..u1 {
                    let v = self.ops[u as usize];
                    if (v & (VPARAM | VFLAG)) == 0 && v < ni32 {
                        let q = self.pder[v as usize] as usize;
                        if q < nsl_all && self.dse_sbit[q] < 64 {
                            let bit = 1u64 << self.dse_sbit[q] as u64;
                            gk |= bit;
                            kk &= ~bit;
                        }
                    }
                }
            }
            self.dse_gen[k] = gk;
            self.dse_kill[k] = kk;
        }
        let mut converged = false;
        for _ in 0..nb + 8 {
            let mut any = false;
            let mut oi = n_ord;
            while oi > 0 {
                oi -= 1;
                let k = self.order[oi] as usize;
                let mut out_m: u64 = 0;
                for x in self.succ_at[k]..self.succ_at[k + 1] {
                    out_m |= self.dse_in[self.succs[x as usize] as usize];
                }
                let cur = self.dse_gen[k] | out_m & ~self.dse_kill[k];
                if out_m != self.dse_out[k] || cur != self.dse_in[k] {
                    self.dse_out[k] = out_m;
                    self.dse_in[k] = cur;
                    any = true;
                }
            }
            if !any {
                converged = true;
                break;
            }
        }
        if !converged {
            return false;
        }
        // Backward sweep per block: delete writes to dead slots and shadow overwritten byte intervals.
        let mut killed = false;
        let dead_inst = Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: VNONE };
        // Per-byte read-mask sweep for non-escaping local slots up to 256 bytes (e.g., HVA/tuple
        // return/local staging slots where only a subset of vector lanes/fields are ever read).
        let mut rbytes = Vector::<[u64; 4]>::with_capacity(nsl_all);
        for _ in 0..nsl_all {
            rbytes.push([0u64, 0u64, 0u64, 0u64]);
        }
        let mark_all = |rb: &mut Vector<[u64; 4]>, q: usize| {
            rb[q] = [~0u64, ~0u64, ~0u64, ~0u64];
        };
        let mark_span = |rb: &mut Vector<[u64; 4]>, q: usize, lo: i64, hi: i64| {
            if lo < 0 || hi > 256 || lo >= hi {
                mark_all(rb, q);
                return;
            }
            for byte in lo..hi {
                let b_u = byte as usize;
                rb[q][b_u >> 6] |= 1u64 << (b_u & 63) as u64;
            }
        };
        for oi in 0..n_ord {
            let k = self.order[oi] as usize;
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_PTRADD {
                    continue;
                }
                if t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 {
                    if (t.b & (VPARAM | VFLAG)) == 0 && t.b < ni32 {
                        let qb = self.pder[t.b as usize] as usize;
                        if qb < nsl_all && !self.pleak[qb] {
                            mark_all(&mut rbytes, qb);
                        }
                    }
                    continue;
                }
                if t.op == O_MEMSET && (t.aux & MEM_VOLATILE) == 0 {
                    continue;
                }
                if t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 {
                    if (t.a & (VPARAM | VFLAG)) == 0 && t.a < ni32 {
                        let qa = self.pder[t.a as usize] as usize;
                        if qa < nsl_all && !self.pleak[qa] && b.slots[qa].size <= 256 {
                            let (base, boff) = address_of(b, t.a);
                            if (base & (VPARAM | VFLAG)) == 0 && base < ni32 && b.insts[base as usize].op == O_SLOTADDR && b.insts[base as usize].a as usize == qa {
                                let lo = boff + (t.c as i32) as i64;
                                let hi = lo + type_bytes(t.ty, pk.ptr_bytes) as i64;
                                mark_span(&mut rbytes, qa, lo, hi);
                            } else {
                                mark_all(&mut rbytes, qa);
                            }
                        }
                    }
                    continue;
                }
                if t.op == O_MEMCPY && (t.aux & MEM_VOLATILE) == 0 {
                    if (t.b & (VPARAM | VFLAG)) == 0 && t.b < ni32 {
                        let qb = self.pder[t.b as usize] as usize;
                        if qb < nsl_all && !self.pleak[qb] && b.slots[qb].size <= 256 {
                            let (base, boff) = address_of(b, t.b);
                            let sz = int_bits(b, t.c);
                            if (base & (VPARAM | VFLAG)) == 0 && base < ni32 && b.insts[base as usize].op == O_SLOTADDR && b.insts[base as usize].a as usize == qb && sz.is_some() && sz.unwrap() <= 256 {
                                mark_span(&mut rbytes, qb, boff, boff + sz.unwrap() as i64);
                            } else {
                                mark_all(&mut rbytes, qb);
                            }
                        }
                    }
                    continue;
                }
                let u0 = self.ops_at[i as usize];
                let u1 = self.ops_at[i as usize + 1];
                for u in u0..u1 {
                    let v = self.ops[u as usize];
                    if (v & (VPARAM | VFLAG)) == 0 && v < ni32 {
                        let q = self.pder[v as usize] as usize;
                        if q < nsl_all && !self.pleak[q] {
                            mark_all(&mut rbytes, q);
                        }
                    }
                }
            }
        }
        let mut w_slot: [u32; 16] = [0; 16];
        let mut w_lo: [i64; 16] = [0; 16];
        let mut w_hi: [i64; 16] = [0; 16];
        let mut w_mask: [u64; 16] = [0; 16];
        for oi in 0..n_ord {
            let k = self.order[oi] as usize;
            let mut cur = self.dse_out[k];
            let mut nw: usize = 0;
            let bk = b.blocks[k];
            let mut i = bk.start + bk.len;
            while i > bk.start {
                i -= 1;
                let t = b.insts[i as usize];
                if t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 {
                    if (t.a & (VPARAM | VFLAG)) == 0 && t.a < ni32 {
                        let qa = self.pder[t.a as usize];
                        if qa as usize < nsl_all && !self.pleak[qa as usize] && b.slots[qa as usize].size <= 256 {
                            let (base, boff) = address_of(b, t.a);
                            if (base & (VPARAM | VFLAG)) == 0 && base < ni32 && b.insts[base as usize].op == O_SLOTADDR && b.insts[base as usize].a == qa {
                                let lo = boff + (t.c as i32) as i64;
                                let hi = lo + type_bytes(b.type_of(t.b), pk.ptr_bytes) as i64;
                                if lo >= 0 && hi <= 256 && lo < hi {
                                    let mut any_read = false;
                                    for byte in lo..hi {
                                        let b_u = byte as usize;
                                        if (rbytes[qa as usize][b_u >> 6] >> (b_u & 63) as u64 & 1) != 0 {
                                            any_read = true;
                                            break;
                                        }
                                    }
                                    if !any_read {
                                        b.insts[i as usize] = dead_inst;
                                        killed = true;
                                        continue;
                                    }
                                }
                            }
                        }
                        if qa as usize < nsl_all && self.dse_sbit[qa as usize] < 64 {
                            let sb = self.dse_sbit[qa as usize] as u64;
                            if (cur >> sb & 1) == 0 {
                                b.insts[i as usize] = dead_inst;
                                killed = true;
                                continue;
                            }
                            if !self.pleak[qa as usize] {
                                let (base, boff) = address_of(b, t.a);
                                if (base & (VPARAM | VFLAG)) == 0 && base < ni32 && b.insts[base as usize].op == O_SLOTADDR && b.insts[base as usize].a == qa {
                                    let lo = boff + (t.c as i32) as i64;
                                    let hi = lo + type_bytes(b.type_of(t.b), pk.ptr_bytes) as i64;
                                    let mut covered = false;
                                    let lim = nw.min(16);
                                    for w in 0..lim {
                                        if w_slot[w] == qa && w_lo[w] <= lo && w_hi[w] >= hi {
                                            covered = true;
                                            break;
                                        }
                                    }
                                    if covered {
                                        b.insts[i as usize] = dead_inst;
                                        killed = true;
                                        continue;
                                    }
                                    if nw < 16 {
                                        w_slot[nw] = qa;
                                        w_lo[nw] = lo;
                                        w_hi[nw] = hi;
                                        w_mask[nw] = 1u64 << sb;
                                        nw += 1;
                                    }
                                    if lo == 0 && hi >= b.slots[qa as usize].size as i64 {
                                        cur &= ~(1u64 << sb);
                                    }
                                }
                            }
                        }
                    }
                    if (t.b & (VPARAM | VFLAG)) == 0 && t.b < ni32 {
                        let qb = self.pder[t.b as usize] as usize;
                        if qb < nsl_all && self.dse_sbit[qb] < 64 {
                            cur |= 1u64 << self.dse_sbit[qb] as u64;
                        }
                    }
                    continue;
                }
                if t.op == O_MEMSET && (t.aux & MEM_VOLATILE) == 0 {
                    if (t.a & (VPARAM | VFLAG)) == 0 && t.a < ni32 {
                        let qa = self.pder[t.a as usize];
                        if qa as usize < nsl_all && self.dse_sbit[qa as usize] < 64 {
                            let sb = self.dse_sbit[qa as usize] as u64;
                            if (cur >> sb & 1) == 0 {
                                b.insts[i as usize] = dead_inst;
                                killed = true;
                                continue;
                            }
                            if !self.pleak[qa as usize] && b.insts[t.a as usize].op == O_SLOTADDR {
                                if let Some(sz) = int_bits(b, t.c) {
                                    if sz >= b.slots[qa as usize].size as u64 {
                                        cur &= ~(1u64 << sb);
                                    }
                                }
                            }
                        }
                    }
                    continue;
                }
                if t.op == O_SYS {
                    let wb = sys_write_bytes(t.aux);
                    if wb != 0 && (t.a & (VPARAM | VFLAG)) == 0 && t.a < ni32 && b.insts[t.a as usize].op == O_SLOTADDR {
                        let qa = b.insts[t.a as usize].a;
                        if qa as usize < nsl_all && !self.pleak[qa as usize] && self.dse_sbit[qa as usize] < 64 {
                            let sb = self.dse_sbit[qa as usize] as u64;
                            if nw < 16 {
                                w_slot[nw] = qa;
                                w_lo[nw] = 0;
                                w_hi[nw] = wb;
                                w_mask[nw] = 1u64 << sb;
                                nw += 1;
                            }
                            if wb >= b.slots[qa as usize].size {
                                cur &= ~(1u64 << sb);
                            }
                        }
                    }
                    if wb != 0 && sys_no_escape_ptr(t.aux) {
                        continue;
                    }
                    cur |= leaked_m;
                }
                if t.op == O_PTRADD {
                    continue;
                }
                if t.op == O_MEMCPY && (t.aux & MEM_VOLATILE) == 0 {
                    if (t.a & (VPARAM | VFLAG)) == 0 && t.a < ni32 {
                        let qa = self.pder[t.a as usize];
                        if qa as usize < nsl_all && self.dse_sbit[qa as usize] < 64 {
                            let sb = self.dse_sbit[qa as usize] as u64;
                            if (cur >> sb & 1) == 0 {
                                let src_local = (t.b & (VPARAM | VFLAG)) == 0 && t.b < ni32 && self.pder[t.b as usize] != NONE;
                                let zero_len = int_bits(b, t.c) == Some(0);
                                if src_local || zero_len {
                                    b.insts[i as usize] = dead_inst;
                                    killed = true;
                                    continue;
                                }
                            }
                            if !self.pleak[qa as usize] && b.insts[t.a as usize].op == O_SLOTADDR {
                                if let Some(sz) = int_bits(b, t.c) {
                                    if sz >= b.slots[qa as usize].size as u64 {
                                        cur &= ~(1u64 << sb);
                                    }
                                }
                            }
                        }
                    }
                    let mut known_src = false;
                    if (t.b & (VPARAM | VFLAG)) == 0 && t.b < ni32 {
                        let qb = self.pder[t.b as usize];
                        if qb as usize < nsl_all {
                            known_src = true;
                            if self.dse_sbit[qb as usize] < 64 {
                                cur |= 1u64 << self.dse_sbit[qb as usize] as u64;
                                let lim = nw.min(16);
                                let mut dst_w: usize = 0;
                                for w in 0..lim {
                                    if w_slot[w] != qb {
                                        w_slot[dst_w] = w_slot[w];
                                        w_lo[dst_w] = w_lo[w];
                                        w_hi[dst_w] = w_hi[w];
                                        w_mask[dst_w] = w_mask[w];
                                        dst_w += 1;
                                    }
                                }
                                nw = dst_w;
                            }
                        }
                    }
                    if !known_src && leaked_m != 0 {
                        cur |= self.dse_escaped_at(nsl_all, i, leaked_m, always_esc_m);
                    }
                    continue;
                }
                if leaked_m != 0 {
                    cur |= self.dse_revive_leaked(pk, b, nsl_all, ni32, i, t, leaked_m, always_esc_m);
                }
                let u0 = self.ops_at[i as usize];
                let u1 = self.ops_at[i as usize + 1];
                let mut touched: u64 = 0;
                for u in u0..u1 {
                    let v = self.ops[u as usize];
                    if (v & (VPARAM | VFLAG)) == 0 && v < ni32 {
                        let q = self.pder[v as usize];
                        if q as usize < nsl_all && self.dse_sbit[q as usize] < 64 {
                            let sb = self.dse_sbit[q as usize] as u64;
                            cur |= 1u64 << sb;
                            touched |= 1u64 << sb;
                        }
                    }
                }
                if touched != 0 && nw != 0 {
                    let lim = nw.min(16);
                    let mut dst_w: usize = 0;
                    for w in 0..lim {
                        if (touched & w_mask[w]) == 0 {
                            w_slot[dst_w] = w_slot[w];
                            w_lo[dst_w] = w_lo[w];
                            w_hi[dst_w] = w_hi[w];
                            w_mask[dst_w] = w_mask[w];
                            dst_w += 1;
                        }
                    }
                    nw = dst_w;
                }
            }
        }
        if !killed {
            return pkilled;
        }
        self.renumber(pk, b);
        return true;
    }

    const fn dse_escaped_at(self: &Self, nsl_all: usize, i: u32, leaked_m: u64, always_esc_m: u64) u64 {
        if self.sl_ev_i.len() != 0 && i as usize >= self.sl_at.len() {
            return leaked_m;
        }
        let mut esc = always_esc_m;
        if i as usize < self.sl_at.len() {
            let mut sm = self.sl_at[i as usize];
            while sm != 0 {
                let q = sm.trailing_zeros();
                sm &= sm - 1;
                if q < nsl_all && self.pleak[q] && self.dse_sbit[q] < 64 {
                    esc |= 1u64 << self.dse_sbit[q] as u64;
                }
            }
        }
        return esc;
    }

    const fn dse_revive_leaked(
        self: &Self,
        pk: &Package,
        b: &Body,
        nsl_all: usize,
        ni32: u32,
        i: u32,
        t: Inst,
        leaked_m: u64,
        always_esc_m: u64,
    ) u64 {
        if t.op == O_LOAD {
            if (t.aux & MEM_VOLATILE) != 0 {
                return leaked_m;
            }
            if (t.a & (VPARAM | VFLAG)) == 0 && t.a < ni32 {
                let qa = self.pder[t.a as usize] as usize;
                if qa < nsl_all {
                    return 0;
                }
            }
            return self.dse_escaped_at(nsl_all, i, leaked_m, always_esc_m);
        }
        if t.op == O_CALL {
            let na = named_alloc(pk, b, t);
            let ca = call_alloc(pk, b, t);
            if na == ALLOC_FREE || ca == ALLOC_FREE || ca == ALLOC_FRESH && !grows_block(pk, b, t) {
                return 0;
            }
            if (self.call_fx(pk, b, t) & FX_READ) == 0 {
                return 0;
            }
            if na == ALLOC_MEMCMP {
                if t.aux >= 3 && int_bits(b, b.pool[(t.c + 2) as usize]) == Some(0) {
                    return 0;
                }
                if t.aux >= 2 {
                    let p0 = b.pool[t.c as usize];
                    let p1 = b.pool[(t.c + 1) as usize];
                    let s0 = (p0 & (VPARAM | VFLAG)) == 0 && p0 < ni32 && self.pder[p0 as usize] as usize < nsl_all;
                    let s1 = (p1 & (VPARAM | VFLAG)) == 0 && p1 < ni32 && self.pder[p1 as usize] as usize < nsl_all;
                    if s0 && s1 {
                        return 0;
                    }
                }
            }
            return self.dse_escaped_at(nsl_all, i, leaked_m, always_esc_m);
        }
        if t.op == O_CALLIND || t.op >= O_ALOAD && t.op <= O_FENCE {
            return self.dse_escaped_at(nsl_all, i, leaked_m, always_esc_m);
        }
        if t.op == O_ASM || t.op == O_PANIC || t.op == O_STORE || t.op == O_MEMSET || t.op == O_MEMCPY || t.op == O_VASTART || t.op == O_VAARG || t.op == O_VAEND {
            return leaked_m;
        }
        return 0;
    }

    // Deduplicates dominating deterministic `SYS_CPUID` writes into write-once non-leaking stack
    // slots: when `i0: sys.cpuid(q0, leaf, sub)` dominates `i1: sys.cpuid(q1, leaf, sub)` with
    // identical core-invariant `(leaf, sub)` and both `q0`, `q1` are only written by those ops
    // (with `i1` dominating all reads of `q1`), deletes `i1` and redirects `slotaddr q1` to `q0`.
    pub(module) fn cse_det_sys(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked || b.slots.len() < 2 || (self.kept & KB_INSTS) != 0 && (self.body_ext & BX_SYS_CPUID) == 0 {
            return false;
        }
        let nb = b.blocks.len();
        let ni32 = b.insts.len() as u32;
        let mut c_inst = Vector::<u32>::new();
        let mut c_blk = Vector::<u32>::new();
        let mut c_slot = Vector::<u32>::new();
        let mut c_key = Vector::<u64>::new();
        for k in 0..nb {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_SYS || t.aux != SYS_CPUID {
                    continue;
                }
                if (t.a & (VPARAM | VFLAG)) != 0 || t.a >= ni32 || b.insts[t.a as usize].op != O_SLOTADDR {
                    continue;
                }
                if let Some(leaf) = int_bits(b, t.b) {
                    if let Some(sub) = int_bits(b, t.c) {
                        if sys_cpuid_det_leaf(leaf) {
                            let q = b.insts[t.a as usize].a;
                            if q as usize < b.slots.len() && b.slots[q as usize].size >= 16 {
                                c_inst.push(i);
                                c_blk.push(k as u32);
                                c_slot.push(q);
                                c_key.push((leaf & 0xFFFFFFFFu64) << 32 | sub & 0xFFFFFFFFu64);
                            }
                        }
                    }
                }
            }
        }
        let nc = c_inst.len();
        if nc < 2 {
            return false;
        }
        self.tables(pk, b, K_SLOTS);
        if self.pder.len() == 0 {
            return false;
        }
        let nsl = b.slots.len();
        let mut slot_cand = Vector::<u32>::new();
        fill(&mut slot_cand, nsl, NONE);
        let mut slot_ok = Vector::<bool>::new();
        fill(&mut slot_ok, nsl, false);
        for c in 0..nc {
            let q = c_slot[c] as usize;
            if self.pleak[q] {
                continue;
            }
            if slot_cand[q] != NONE {
                slot_ok[q] = false;
            } else {
                slot_cand[q] = c as u32;
                slot_ok[q] = true;
            }
        }
        for oi in 0..self.order.len() {
            let k = self.order[oi];
            let bk = b.blocks[k as usize];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                let u0 = self.ops_at[i as usize];
                let u1 = self.ops_at[i as usize + 1];
                for u in u0..u1 {
                    let v = self.ops[u as usize];
                    if (v & (VPARAM | VFLAG)) != 0 || v >= ni32 {
                        continue;
                    }
                    let q = self.pder[v as usize] as usize;
                    if q >= nsl || !slot_ok[q] {
                        continue;
                    }
                    let ci = slot_cand[q] as usize;
                    if i == c_inst[ci] {
                        continue;
                    }
                    if t.op == O_PTRADD && t.a == v {
                        continue;
                    }
                    if t.op == O_LOAD && (t.aux & MEM_VOLATILE) == 0 && t.a == v {
                        let ck = c_blk[ci];
                        let dom_ok = ck == k && c_inst[ci] < i || ck != k && self.dpre[ck as usize] <= self.dpre[k as usize] && self.dpost[k as usize] <= self.dpost[ck as usize];
                        if dom_ok {
                            continue;
                        }
                    }
                    slot_ok[q] = false;
                }
            }
        }
        let mut remap = Vector::<u32>::new();
        fill(&mut remap, nsl, NONE);
        let dead_inst = Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: VNONE };
        let mut changed = false;
        for c1 in 0..nc {
            let q1 = c_slot[c1] as usize;
            if !slot_ok[q1] || remap[q1] != NONE {
                continue;
            }
            let k1 = c_blk[c1];
            let i1 = c_inst[c1];
            for c0 in 0..nc {
                if c0 == c1 || c_key[c0] != c_key[c1] {
                    continue;
                }
                let q0 = c_slot[c0] as usize;
                if q0 == q1 || !slot_ok[q0] || remap[q0] != NONE {
                    continue;
                }
                let k0 = c_blk[c0];
                let i0 = c_inst[c0];
                if k0 == k1 && i0 < i1 || k0 != k1 && self.dpre[k0 as usize] <= self.dpre[k1 as usize] && self.dpost[k1 as usize] <= self.dpost[k0 as usize] {
                    b.insts[i1 as usize] = dead_inst;
                    if b.slots[q1].align_log2 > b.slots[q0].align_log2 {
                        b.slots[q0].align_log2 = b.slots[q1].align_log2;
                    }
                    remap[q1] = q0 as u32;
                    changed = true;
                    break;
                }
            }
        }
        if !changed {
            return false;
        }
        for k in 0..nb {
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_SLOTADDR && t.a as usize < nsl {
                    let r = remap[t.a as usize];
                    if r != NONE {
                        b.insts[i as usize].a = r;
                    }
                }
            }
        }
        return true;
    }

    // Deduplicates structurally identical, non-dominating single-entry tail CFG regions outside
    // loops by hashing/comparing normalized block sequences and redirecting duplicate entry edges
    // to the surviving canonical tail (hoisting shared constants to entry as needed).
    pub(module) fn dedup_tails(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked || b.blocks.len() < 3 || self.cl_dedup == self.ep {
            return false;
        }
        self.tables(pk, b, K_NEST);
        let nb = b.blocks.len();
        let mut rpos = replace(&mut self.dedup.rpos, Vector::<u32>::new());
        let mut dead = replace(&mut self.dedup.dead, Vector::<bool>::new());
        let mut blks = replace(&mut self.dedup.blks, Vector::<u32>::new());
        let mut boff = replace(&mut self.dedup.boff, Vector::<u32>::new());
        let mut insts = replace(&mut self.dedup.insts, Vector::<u32>::new());
        let mut reg_b0 = replace(&mut self.dedup.reg_b0, Vector::<u32>::new());
        let mut reg_b1 = replace(&mut self.dedup.reg_b1, Vector::<u32>::new());
        let mut reg_o0 = replace(&mut self.dedup.reg_o0, Vector::<u32>::new());
        let mut reg_next = replace(&mut self.dedup.reg_next, Vector::<u32>::new());
        let mut hmap = replace(&mut self.dedup.hmap, Map::<u64, u32>::new());
        let mut merges = replace(&mut self.dedup.merges, Vector::<(u32, u32)>::new());
        defer {
            self.dedup.rpos = rpos;
            self.dedup.dead = dead;
            self.dedup.blks = blks;
            self.dedup.boff = boff;
            self.dedup.insts = insts;
            self.dedup.reg_b0 = reg_b0;
            self.dedup.reg_b1 = reg_b1;
            self.dedup.reg_o0 = reg_o0;
            self.dedup.reg_next = reg_next;
            self.dedup.hmap = hmap;
            self.dedup.merges = merges;
        }
        fill(&mut rpos, nb, NONE);
        fill(&mut dead, nb, false);
        blks.truncate(0);
        boff.truncate(0);
        insts.truncate(0);
        reg_b0.truncate(0);
        reg_b1.truncate(0);
        reg_o0.truncate(0);
        reg_next.truncate(0);
        hmap.clear_keeping(KEEP_SLOTS);
        merges.truncate(0);
        let n_ord = self.order.len();
        for q in 0..n_ord {
            let e = self.order[q];
            if e == 0 || dead[e as usize] || b.blocks[e as usize].param_len != 0 || self.inner[e as usize] == e {
                continue;
            }
            if self.pred_at[e as usize + 1] - self.pred_at[e as usize] == 0 {
                continue;
            }
            let b0 = blks.len();
            let o0 = boff.len();
            let i0 = insts.len();
            if !self.tail_collect(pk, b, e, &mut rpos, &mut blks, &mut boff, &mut insts) {
                continue;
            }
            let b1 = blks.len();
            let h = self.tail_hash(pk, b, &blks, &boff, &insts, b0, b1, o0);
            let mut matched = NONE;
            let mut cur = switch hmap.get(&h) {
                Some(v) => *v,
                None => NONE,
            };
            while cur != NONE {
                let ci = cur as usize;
                let e1 = blks[reg_b0[ci] as usize];
                let mut alive = !dead[e1 as usize];
                if alive {
                    for bi in reg_b0[ci] as usize + 1..reg_b1[ci] as usize {
                        if dead[blks[bi] as usize] {
                            alive = false;
                            break;
                        }
                    }
                }
                if e1 != e && alive && self.inner[e1 as usize] == self.inner[e as usize] && !self.dominates(e1, e) && !self.dominates(
                    e,
                    e1,
                ) && Opt::tail_equal(
                    pk,
                    b,
                    &blks,
                    &boff,
                    &insts,
                    reg_b0[ci] as usize,
                    reg_b1[ci] as usize,
                    reg_o0[ci] as usize,
                    b0,
                    b1,
                    o0,
                ) && self.tail_reaches(
                    pk,
                    b,
                    &blks,
                    &boff,
                    &insts,
                    reg_b0[ci] as usize,
                    reg_b1[ci] as usize,
                    reg_o0[ci] as usize,
                    e,
                    &dead,
                ) {
                    matched = cur;
                    break;
                }
                cur = reg_next[ci];
            }
            if matched != NONE {
                for bi in b0..b1 {
                    dead[blks[bi] as usize] = true;
                }
                merges.push((e, matched));
                blks.truncate(b0);
                boff.truncate(o0);
                insts.truncate(i0);
            } else {
                let id = reg_b0.len() as u32;
                let prev = switch hmap.get(&h) {
                    Some(v) => *v,
                    None => NONE,
                };
                reg_b0.push(b0 as u32);
                reg_b1.push(b1 as u32);
                reg_o0.push(o0 as u32);
                reg_next.push(prev);
                hmap.insert(h, id);
            }
        }
        if merges.len() == 0 {
            self.cl_dedup = self.ep;
            return false;
        }
        self.tables(pk, b, K_MEM);
        self.fresh(b);
        let mut hoisted_reg = replace(&mut self.dedup.hoisted_reg, Vector::<bool>::new());
        let mut reg_edge = replace(&mut self.dedup.reg_edge, Vector::<u32>::new());
        let mut const_map = replace(&mut self.dedup.const_map, Map::<u32, u32>::new());
        defer {
            self.dedup.hoisted_reg = hoisted_reg;
            self.dedup.reg_edge = reg_edge;
            self.dedup.const_map = const_map;
        }
        fill(&mut hoisted_reg, reg_b0.len(), false);
        fill(&mut reg_edge, reg_b0.len(), NONE);
        const_map.clear_keeping(KEEP_SLOTS);
        let noargs: []Value = [];
        let have_counts = b.counts.len() == b.blocks.len();
        for m in 0..merges.len() {
            let (e2, rid) = merges[m];
            let ci = rid as usize;
            let e1 = blks[reg_b0[ci] as usize];
            if have_counts {
                let c2 = b.counts[e2 as usize];
                b.counts[e1 as usize] = b.counts[e1 as usize].saturating_add(c2);
            }
            if !hoisted_reg[ci] {
                hoisted_reg[ci] = true;
                self.tail_hoist(
                    pk,
                    b,
                    &blks,
                    &boff,
                    &insts,
                    reg_b0[ci] as usize,
                    reg_b1[ci] as usize,
                    reg_o0[ci] as usize,
                    &mut const_map,
                );
            }
            if reg_edge[ci] == NONE {
                reg_edge[ci] = b.edge(e1, noargs);
            }
            let ed1 = reg_edge[ci];
            for pq in self.pred_at[e2 as usize]..self.pred_at[e2 as usize + 1] {
                let p = self.preds[pq as usize];
                if dead[p as usize] {
                    continue;
                }
                let ti = b.blocks[p as usize].start + b.blocks[p as usize].len - 1;
                let mut t = b.insts[ti as usize];
                if t.op == O_JMP {
                    if b.edge_target(t.a) == e2 {
                        t.a = ed1;
                        b.insts[ti as usize] = t;
                    }
                } else if t.op == O_BR {
                    let mut ch = false;
                    if b.edge_target(t.b) == e2 {
                        t.b = ed1;
                        ch = true;
                    }
                    if b.edge_target(t.c) == e2 {
                        t.c = ed1;
                        ch = true;
                    }
                    if ch {
                        if same_edge(b, t.b, t.c) {
                            t = jump(t.b);
                        }
                        b.insts[ti as usize] = t;
                    }
                } else if t.op == O_SWITCH {
                    for q in 0..t.aux as u32 + 1 {
                        let at = (t.c + q) as usize;
                        if b.edge_target(b.pool[at]) == e2 {
                            b.pool[at] = ed1;
                        }
                    }
                }
            }
        }
        self.rebuild(pk, b);
        return true;
    }

    fn match_br_eq(b: &Body, ptr_bytes: u32, br: Inst, want_x: Value, vals: &mut Vector<u64>) (bool, Value, u32, u32) {
        vals.truncate(0);
        if br.op != O_BR || br.a == VNONE || (br.a & (VPARAM | VFLAG)) != 0 {
            return (false, VNONE, 0, 0);
        }
        let ct = b.insts[br.a as usize];
        let is_or = ct.op == O_OR;
        let is_and = ct.op == O_AND;
        let want_cmp: u16 = if is_or {
            C_EQ
        } else if is_and {
            C_NE
        } else if ct.op == O_ICMP && (ct.aux == C_EQ || ct.aux == C_NE) {
            ct.aux
        } else {
            return (false, VNONE, 0, 0);
        };
        let mut stk: [Value; 8] = [VNONE; 8];
        let mut sp: usize = 0;
        stk[0] = br.a;
        sp = 1;
        let mut xv = want_x;
        let mut mask: u64 = 0;
        let mut steps: u32 = 0;
        while sp > 0 {
            sp -= 1;
            steps += 1;
            if steps > 15 {
                return (false, VNONE, 0, 0);
            }
            let v = stk[sp];
            if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
                return (false, VNONE, 0, 0);
            }
            let st = b.insts[v as usize];
            if (is_or && st.op == O_OR || is_and && st.op == O_AND) && sp + 2 <= 8 {
                stk[sp] = st.b;
                sp += 1;
                stk[sp] = st.a;
                sp += 1;
                continue;
            }
            if st.op != O_ICMP || st.aux != want_cmp {
                return (false, VNONE, 0, 0);
            }
            let mut cand_x = VNONE;
            let mut kv: u64 = 0;
            if let Some(k) = int_bits(b, st.b) {
                cand_x = st.a;
                kv = k;
            } else if let Some(k) = int_bits(b, st.a) {
                cand_x = st.b;
                kv = k;
            } else {
                return (false, VNONE, 0, 0);
            }
            if cand_x == VNONE {
                return (false, VNONE, 0, 0);
            }
            let xty = b.type_of(cand_x);
            if !is_int(xty) || xty == T_I128 {
                return (false, VNONE, 0, 0);
            }
            if xv == VNONE {
                xv = cand_x;
                mask = width_mask(xty, ptr_bytes);
            } else if cand_x != xv {
                return (false, VNONE, 0, 0);
            } else if mask == 0 {
                mask = width_mask(xty, ptr_bytes);
            }
            if vals.len() >= 8 {
                return (false, VNONE, 0, 0);
            }
            vals.push(kv & mask);
        }
        if xv == VNONE || vals.len() == 0 {
            return (false, VNONE, 0, 0);
        }
        let eq_branch = want_cmp == C_EQ;
        return (true, xv, ast::pick(eq_branch, br.b, br.c), ast::pick(eq_branch, br.c, br.b));
    }

    // Collapses linear chains of single-predecessor equality branches on the same integer value `xv`
    // (up to 256 cases across 128 blocks, optionally ending in an existing `O_SWITCH`) into a single
    // `O_SWITCH` terminator when intermediate comparison blocks have no external uses.
    pub(module) fn fold_switch_chains(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if b.naked || b.blocks.len() < 4 || (self.kept & KB_INSTS) != 0 && (self.body_ops & OF_BR) == 0 {
            return false;
        }
        self.tables(pk, b, K_GRAPH);
        if (self.body_ops & OF_BR) == 0 {
            return false;
        }
        let nb = b.blocks.len();
        let ni = b.insts.len();
        let mut total_uses = Vector::<u32>::new();
        fill(&mut total_uses, ni, 0);
        for q in 0..self.ops.len() {
            let v = self.ops[q];
            if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && v as usize < ni {
                total_uses[v as usize] += 1;
            }
        }
        let mut absorbed = Vector::<bool>::new();
        fill(&mut absorbed, nb, false);
        let mut step_vals = Vector::<u64>::new();
        let mut case_vals = Vector::<u64>::new();
        let mut case_edges = Vector::<u32>::new();
        let mut chain_blks = Vector::<u32>::new();
        let mut changed = false;

        for q in 0..self.order.len() {
            let root = self.order[q];
            if absorbed[root as usize] {
                continue;
            }
            let rbk = b.blocks[root as usize];
            if rbk.len == 0 {
                continue;
            }
            let rti = rbk.start + rbk.len - 1;
            let rt = b.insts[rti as usize];
            if rt.op != O_BR {
                continue;
            }
            let (ok0, xv, m0, f0) = Opt::match_br_eq(b, pk.ptr_bytes, rt, VNONE, &mut step_vals);
            if !ok0 {
                continue;
            }
            case_vals.truncate(0);
            case_edges.truncate(0);
            chain_blks.truncate(0);
            for vi in 0..step_vals.len() {
                let kv = step_vals[vi];
                let mut dup = false;
                for ci in 0..case_vals.len() {
                    if case_vals[ci] == kv {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    case_vals.push(kv);
                    case_edges.push(m0);
                }
            }
            let xmask = width_mask(b.type_of(xv), pk.ptr_bytes);
            let mut prev_blk = root;
            let mut cur_fall = f0;
            while case_vals.len() < 256 && chain_blks.len() < 128 {
                if b.edge_nargs(cur_fall) != 0 {
                    break;
                }
                let nxt = b.edge_target(cur_fall);
                if nxt == 0 || nxt == root || nxt as usize >= nb || absorbed[nxt as usize] {
                    break;
                }
                let mut in_chain = false;
                for ci in 0..chain_blks.len() {
                    if chain_blks[ci] == nxt {
                        in_chain = true;
                        break;
                    }
                }
                if in_chain {
                    break;
                }
                let plo = self.pred_at[nxt as usize];
                let phi = self.pred_at[nxt as usize + 1];
                if phi - plo != 1 || self.preds[plo as usize] != prev_blk {
                    break;
                }
                let nbk = b.blocks[nxt as usize];
                if nbk.param_len != 0 || nbk.len == 0 || nbk.len > 16 {
                    break;
                }
                let nterm_i = nbk.start + nbk.len - 1;
                let nterm = b.insts[nterm_i as usize];
                if nterm.op != O_BR && (nterm.op != O_SWITCH || nterm.a != xv) {
                    break;
                }
                let mut local_ok = true;
                let n_body = (nbk.len - 1) as usize;
                let mut in_uses: [u32; 16] = [0; 16];
                for j in nbk.start..nterm_i {
                    let jt = b.insts[j as usize];
                    if jt.op != O_ICONST && jt.op != O_ICMP && jt.op != O_OR && jt.op != O_AND {
                        local_ok = false;
                        break;
                    }
                    if jt.op != O_ICONST {
                        if jt.a >= nbk.start && jt.a < nterm_i {
                            in_uses[(jt.a - nbk.start) as usize] += 1;
                        }
                        if jt.b >= nbk.start && jt.b < nterm_i {
                            in_uses[(jt.b - nbk.start) as usize] += 1;
                        }
                    }
                }
                if !local_ok {
                    break;
                }
                if nterm.a >= nbk.start && nterm.a < nterm_i {
                    in_uses[(nterm.a - nbk.start) as usize] += 1;
                }
                for o in 0..n_body {
                    if in_uses[o] != total_uses[(nbk.start + o as u32) as usize] {
                        local_ok = false;
                        break;
                    }
                }
                if !local_ok {
                    break;
                }
                if nterm.op == O_SWITCH {
                    let sn = nterm.aux as u32;
                    if case_vals.len() + sn as usize > 256 {
                        break;
                    }
                    for sk in 0..sn {
                        let kv = b.words[(nterm.b + sk) as usize] & xmask;
                        let mut dup = false;
                        for ci in 0..case_vals.len() {
                            if case_vals[ci] == kv {
                                dup = true;
                                break;
                            }
                        }
                        if !dup {
                            case_vals.push(kv);
                            case_edges.push(b.switch_edge(nterm, sk));
                        }
                    }
                    cur_fall = b.switch_edge(nterm, sn);
                    chain_blks.push(nxt);
                    break;
                }
                let (okn, _, mn, fn_e) = Opt::match_br_eq(b, pk.ptr_bytes, nterm, xv, &mut step_vals);
                if !okn {
                    break;
                }
                for vi in 0..step_vals.len() {
                    let kv = step_vals[vi];
                    let mut dup = false;
                    for ci in 0..case_vals.len() {
                        if case_vals[ci] == kv {
                            dup = true;
                            break;
                        }
                    }
                    if !dup {
                        case_vals.push(kv);
                        case_edges.push(mn);
                    }
                }
                chain_blks.push(nxt);
                prev_blk = nxt;
                cur_fall = fn_e;
            }
            if chain_blks.len() == 0 || case_vals.len() < 3 || case_vals.len() > 256 {
                continue;
            }
            let mut min_k = case_vals[0];
            let mut max_k = case_vals[0];
            let mut same_tgt = true;
            let e0 = case_edges[0];
            let t0 = b.edge_target(e0);
            let n0 = b.edge_nargs(e0);
            for ci in 1..case_vals.len() {
                let kv = case_vals[ci];
                if kv < min_k {
                    min_k = kv;
                }
                if kv > max_k {
                    max_k = kv;
                }
                if same_tgt {
                    let ec = case_edges[ci];
                    if b.edge_target(ec) != t0 || b.edge_nargs(ec) != n0 {
                        same_tgt = false;
                    } else {
                        for ai in 0..n0 {
                            if b.edge_arg(ec, ai) != b.edge_arg(e0, ai) {
                                same_tgt = false;
                                break;
                            }
                        }
                    }
                }
            }
            let span = max_k - min_k;
            let ok_bitmask = same_tgt && span < 64;
            let mut ok_small_value = false;
            if !ok_bitmask && case_vals.len() >= 4 && case_vals.len() < 6 && span < 16 && span + 1 <= 2 * case_vals.len() as u64 {
                ok_small_value = true;
                for ci in 0..case_edges.len() {
                    let ec = case_edges[ci];
                    let tbk = b.blocks[b.edge_target(ec) as usize];
                    if !(b.edge_nargs(ec) == 1 || b.edge_nargs(ec) == 0 && tbk.param_len == 0 && tbk.len == 2 && b.insts[tbk.start as usize].op == O_PTRADD && b.insts[(tbk.start + 1) as usize].op == O_JMP) {
                        ok_small_value = false;
                        break;
                    }
                }
            }
            let ok_table = case_vals.len() >= 6 && span < 256 && span + 1 <= 4 * case_vals.len() as u64;
            if !ok_bitmask && !ok_small_value && !ok_table {
                continue;
            }
            for ci in 0..chain_blks.len() {
                absorbed[chain_blks[ci] as usize] = true;
            }
            let w0 = b.words.len() as u32;
            for ci in 0..case_vals.len() {
                b.words.push(case_vals[ci]);
            }
            let p0 = b.pool.len() as u32;
            for ci in 0..case_edges.len() {
                b.pool.push(case_edges[ci]);
            }
            b.pool.push(cur_fall);
            b.insts[rti as usize] = Inst { op: O_SWITCH, ty: T_NONE, aux: case_vals.len() as u16, a: xv, b: w0, c: p0 };
            changed = true;
        }
        if !changed {
            return false;
        }
        self.fresh(b);
        self.rebuild(pk, b);
        return true;
    }

    /// Convert self-recursive tail calls (and associative/checked-add accumulator tail recursion)
    /// into a loop header with block parameters, peeling pure base-case entry checks when profitable.
    /// Soundness: skips variadic/aggregate-ABI functions and bodies whose stack frame escapes.
    pub(package) fn tail_self(self: &mut Self, pk: &Package, b: &mut Body, j: u32) bool {
        if !(pk.tail || b.tail_call) || b.naked || b.sig == NONE || (b.pool[b.sig as usize + 1] & SIG_VARIADIC) != 0 || !self.may_self_call(
            pk,
            b,
            j,
        ) {
            return false;
        }
        let np = b.pool[b.sig as usize];
        for k in 0..np + 1 {
            let code = b.pool[(b.sig + 2 + k) as usize];
            if (code & AGG) != 0 {
                return false;
            }
        }
        let nb = b.blocks.len() as u32;
        let mut sites = Vector::<(u32, u32, bool, u32)>::new();
        let mut aop: u8 = 0;
        let mut trap_blk = NONE;
        let mut accs = false;
        let mut mixed = false;
        for k in 0..nb {
            let bk = b.blocks[k as usize];
            if bk.len < 2 {
                continue;
            }
            let ri = bk.start + bk.len - 1;
            let r = b.insts[ri as usize];
            if r.op == O_BR && bk.len >= 3 {
                let (ai, tb, okb) = acc_checked_call(pk, b, j, k, bk.start, ri);
                if ai != NONE {
                    let c = b.insts[ai as usize];
                    if same_sig(b, c.b, b.sig) {
                        mixed = mixed || accs && aop != O_ADDO;
                        aop = O_ADDO;
                        if trap_blk == NONE {
                            trap_blk = tb;
                        }
                        accs = true;
                        sites.push((k, ai, true, okb));
                    }
                }
                continue;
            }
            if r.op != O_RET {
                continue;
            }
            let ai = acc_call(pk, b, j, bk.start, ri);
            let acc = ai != NONE;
            let ci = if acc {
                ai
            } else {
                ri - 1
            };
            let c = b.insts[ci as usize];
            if !self_call(pk, b, j, c) || !same_sig(b, c.b, b.sig) || !acc && r.a != ci && !(c.ty == T_NONE && r.a == VNONE) {
                continue;
            }
            if acc {
                let op = b.insts[ri as usize - 1].op;
                mixed = mixed || accs && aop != op;
                aop = op;
                accs = true;
            }
            sites.push((k, ci, acc, NONE));
        }
        if accs && aop == O_ADDO && !body_pure_for_checked_acc(
            pk,
            b,
            j,
            b.insts[b.blocks[trap_blk as usize].start as usize].a,
        ) {
            mixed = true;
        }
        if mixed {
            sites.retain(|s: &(u32, u32, bool, u32)| !s.2);
            accs = false;
        }
        if sites.len() == 0 || lv::frame_escapes(pk, b, []) {
            return false;
        }
        let e0 = b.blocks[0];
        let mut types = Vector::<u8>::with_capacity(e0.param_len as usize + 1);
        for q in 0..e0.param_len as u32 {
            types.push(b.params[(e0.param_start + q) as usize]);
        }
        let have_counts = b.counts.len() == b.blocks.len();
        let c0 = if have_counts {
            b.counts[0]
        } else {
            0u64
        };
        let mut loop_c = c0;
        if have_counts {
            for x in 0..sites.len() {
                loop_c = loop_c.saturating_add(b.counts[sites[x].0 as usize]);
            }
        }
        // Build loop header block (with optional accumulator parameter and peeled base-case check).
        let ne = b.add_block(&types);
        if have_counts {
            b.counts.push(loop_c);
        }
        let mut args = Vector::<Value>::with_capacity(types.len() + 1);
        for q in 0..e0.param_len as u32 {
            args.push(b.param(ne, q));
        }
        let at = b.locs[e0.start as usize];
        let rty = b.pool[(b.sig + 2) as usize] as u8;
        let mut into = ne;
        let mut accv = VNONE;
        let mut early_ret_blk = NONE;
        if accs {
            types.push(rty);
            let h = b.add_block(&types);
            if have_counts {
                b.counts.push(loop_c);
            }
            let bits = type_bytes(rty, pk.ptr_bytes) * 8;
            let id = if aop == O_MUL {
                1u64
            } else if aop != O_AND {
                0u64
            } else if bits == 64 {
                ~0u64
            } else {
                (1u64 << bits as u64) - 1
            };
            let mut peeled = false;
            if e0.len >= 2 && e0.len <= 8 {
                let et = b.insts[(e0.start + e0.len - 1) as usize];
                if et.op == O_BR && b.edge_nargs(et.b) == 0 && b.edge_nargs(et.c) == 0 {
                    let mut e_pure = true;
                    for ii in e0.start..e0.start + e0.len - 1 {
                        let it = b.insts[ii as usize];
                        let form = OPS[it.op as usize].form;
                        let traps = it.op >= O_SDIV && it.op <= O_UREM || it.op >= O_ADDO && it.op <= O_MULO || it.op == O_FPTOSI || it.op == O_FPTOUI;
                        if !pure_op(it.op) || traps || form == F_WIDE || form > F_PTRADD {
                            e_pure = false;
                            break;
                        }
                    }
                    if e_pure {
                        for eside in 0..2 {
                            let cand = b.edge_target(ast::pick(eside == 0, et.b, et.c));
                            if cand == 0 {
                                continue;
                            }
                            let cbk = b.blocks[cand as usize];
                            if cbk.len != 1 || cbk.param_len != 0 {
                                continue;
                            }
                            let cr = b.insts[cbk.start as usize];
                            if cr.op != O_RET {
                                continue;
                            }
                            let rv = cr.a;
                            let is_e0_param = (rv & VPARAM) != 0 && (rv & ~VPARAM) >= e0.param_start && (rv & ~VPARAM) < e0.param_start + e0.param_len as u32;
                            let is_e0_inst = (rv & (VPARAM | VFLAG)) == 0 && rv >= e0.start && rv < e0.start + e0.len - 1;
                            let rv_const: Option<u64> = if !is_e0_param && !is_e0_inst {
                                int_bits(b, rv)
                            } else {
                                None
                            };
                            if !is_e0_param && !is_e0_inst && rv_const.is_none() {
                                continue;
                            }
                            let no_types: []u8 = [];
                            let no_vals: []Value = [];
                            let er = b.add_block(no_types);
                            let eh = b.add_block(no_types);
                            if have_counts {
                                b.counts.push(c0);
                                b.counts.push(c0);
                            }
                            let ne_ps = b.blocks[ne as usize].param_start;
                            let mut emap = Vector::<Value>::with_capacity(e0.len as usize);
                            b.begin(ne);
                            for ii in e0.start..e0.start + e0.len - 1 {
                                let mut it = b.insts[ii as usize];
                                let form = OPS[it.op as usize].form;
                                if form >= F_UN && form <= F_PTRADD {
                                    it.a = remap_e0(it.a, e0, ne_ps, &emap);
                                }
                                if form == F_BIN || form == F_CMP || form == F_TRI || form == F_PTRADD {
                                    it.b = remap_e0(it.b, e0, ne_ps, &emap);
                                }
                                if form == F_TRI {
                                    it.c = remap_e0(it.c, e0, ne_ps, &emap);
                                }
                                let nv = b.emit(it, b.locs[ii as usize]);
                                emap.push(nv);
                                if b.inl.len() != 0 {
                                    b.inl.push(0);
                                }
                            }
                            let cond = remap_e0(et.a, e0, ne_ps, &emap);
                            let eb_t = ast::pick(eside == 0, er, eh);
                            let eb_f = ast::pick(eside == 0, eh, er);
                            let _ = b.emit(
                                Inst {
                                    op: O_BR,
                                    ty: T_NONE,
                                    aux: 0,
                                    a: cond,
                                    b: b.edge(eb_t, no_vals),
                                    c: b.edge(eb_f, no_vals),
                                },
                                at,
                            );
                            b.begin(er);
                            let er_v = if let Some(k) = rv_const {
                                let cv = b.emit(iconst(rty, k), at);
                                if b.inl.len() != 0 {
                                    b.inl.push(0);
                                }
                                cv
                            } else {
                                remap_e0(rv, e0, ne_ps, &emap)
                            };
                            let _ = b.emit(Inst { op: O_RET, ty: T_NONE, aux: 0, a: er_v, b: VNONE, c: VNONE }, at);
                            b.begin(eh);
                            args.push(b.emit(iconst(rty, id), at));
                            let _ = b.emit(jump(b.edge(h, &args)), at);
                            if b.inl.len() != 0 {
                                b.inl.push(0);
                                b.inl.push(0);
                                b.inl.push(0);
                                b.inl.push(0);
                            }
                            early_ret_blk = er;
                            peeled = true;
                            break;
                        }
                    }
                }
            }
            if !peeled {
                b.begin(ne);
                args.push(b.emit(iconst(rty, id), at));
                let _ = b.emit(jump(b.edge(h, &args)), at);
                if b.inl.len() != 0 {
                    b.inl.push(0);
                    b.inl.push(0);
                }
            }
            args.truncate(0);
            for q in 0..e0.param_len as u32 {
                args.push(b.param(h, q));
            }
            b.begin(h);
            let _ = b.emit(jump(b.edge(ne, &args)), at);
            if b.inl.len() != 0 {
                b.inl.push(0);
            }
            into = h;
            accv = b.param(h, e0.param_len);
        } else {
            b.begin(ne);
            let _ = b.emit(jump(b.edge(ne, &args)), at);
            if b.inl.len() != 0 {
                b.inl.push(0);
            }
        }
        let old = b.blocks[0];
        b.blocks.set(0, b.blocks[ne as usize]);
        b.blocks.set(ne as usize, old);
        for x in 0..sites.len() {
            let (k0, ci, acc, okb0) = sites[x];
            let k = ast::pick(k0 == 0, ne, k0);
            let okb = ast::pick(okb0 == 0, ne, okb0);
            let c = b.insts[ci as usize];
            args.truncate(0);
            for q in 0..np {
                args.push(b.pool[(c.c + q) as usize]);
            }
            if !acc {
                if accs {
                    args.push(accv);
                }
                b.insts[ci as usize] = jump(b.edge(into, &args));
                b.blocks.index_mut(k as usize).len -= 1;
                continue;
            }
            let bk = b.blocks[k as usize];
            let oi = bk.start + bk.len - 2;
            let mut o = b.insts[oi as usize];
            let v = ast::pick(o.a == ci, o.b, o.a);
            o.a = accv;
            o.b = v;
            b.insts[oi as usize] = o;
            b.insts[ci as usize] = iconst(c.ty, 0);
            args.push(oi);
            if okb != NONE {
                let tb = b.edge_target(b.insts[oi as usize + 1].b);
                let no_types: []u8 = [];
                let no_vals: []Value = [];
                let cont = b.add_block(no_types);
                if have_counts {
                    b.counts.push(b.counts[k as usize]);
                }
                b.begin(cont);
                let _ = b.emit(jump(b.edge(into, &args)), b.locs[oi as usize]);
                if b.inl.len() != 0 {
                    b.inl.push(0);
                }
                b.insts[oi as usize + 1] = Inst {
                    op: O_BR,
                    ty: T_NONE,
                    aux: 0,
                    a: oi | VFLAG,
                    b: b.edge(tb, no_vals),
                    c: b.edge(cont, no_vals),
                };
                b.insts[b.blocks[okb as usize].start as usize] = Inst {
                    op: O_UNREACHABLE,
                    ty: T_NONE,
                    aux: 0,
                    a: VNONE,
                    b: VNONE,
                    c: VNONE,
                };
            } else {
                b.insts[oi as usize + 1] = jump(b.edge(into, &args));
            }
        }
        if accs {
            let rt: []u8 = [rty];
            let xb = b.add_block(rt);
            if have_counts {
                b.counts.push(c0);
            }
            for k in 0..xb {
                if k == early_ret_blk {
                    continue;
                }
                let bk = b.blocks[k as usize];
                let ri = bk.start + bk.len - 1;
                if bk.len != 0 && b.insts[ri as usize].op == O_RET {
                    let v: []Value = [b.insts[ri as usize].a];
                    b.insts[ri as usize] = jump(b.edge(xb, v));
                }
            }
            if aop == O_ADDO {
                let no_types: []u8 = [];
                let no_vals: []Value = [];
                let rb = b.add_block(no_types);
                if have_counts {
                    b.counts.push(c0);
                }
                b.begin(xb);
                let s = b.emit(Inst { op: O_ADDO, ty: rty, aux: 0, a: accv, b: b.param(xb, 0), c: VNONE }, at);
                let _ = b.emit(
                    Inst {
                        op: O_BR,
                        ty: T_NONE,
                        aux: 0,
                        a: s | VFLAG,
                        b: b.edge(trap_blk, no_vals),
                        c: b.edge(rb, no_vals),
                    },
                    at,
                );
                b.begin(rb);
                let _ = b.emit(Inst { op: O_RET, ty: T_NONE, aux: 0, a: s, b: VNONE, c: VNONE }, at);
                if b.inl.len() != 0 {
                    b.inl.push(0);
                    b.inl.push(0);
                    b.inl.push(0);
                }
            } else {
                b.begin(xb);
                let s = b.emit(Inst { op: aop, ty: rty, aux: 0, a: accv, b: b.param(xb, 0), c: VNONE }, at);
                let _ = b.emit(Inst { op: O_RET, ty: T_NONE, aux: 0, a: s, b: VNONE, c: VNONE }, at);
                if b.inl.len() != 0 {
                    b.inl.push(0);
                    b.inl.push(0);
                }
            }
        }
        self.forget();
        return true;
    }

    pub(package) fn narrow_ints(self: &mut Self, pk: &Package, b: &mut Body, allow_vec: bool) bool {
        if b.naked || b.blocks.len() == 0 || (self.kept & KB_INSTS) != 0 && (self.body_ext & BX_INT16_128) == 0 {
            return false;
        }
        self.tables(pk, b, K_NEST);
        if !self.narrow.run(
            b,
            &self.order,
            &self.rpo,
            &self.pred_at,
            &self.preds,
            &self.inner,
            &self.lparent,
            &self.idom,
            &self.has_csum,
            &self.csums,
            allow_vec,
            &mut self.pbody,
        ) {
            return false;
        }
        let nb = replace(&mut self.pbody, Body::empty());
        self.pbody = replace(b, nb);
        if (self.kept & KB_CFG) != 0 && self.order.len() == b.blocks.len() {
            self.forget_insts();
        } else {
            self.forget();
        }
        return true;
    }

    pub(package) fn split_pairs(self: &mut Self, pk: &Package, b: &mut Body) bool {
        if !pk.pairs || b.naked || !self.has_i128(b) {
            return false;
        }
        if (self.kept & KB_CFG) == 0 {
            self.cfg(b);
            self.kept |= KB_CFG;
        }
        self.pairs.run(b, &self.order, &self.rpo, &mut self.pbody);
        let nb = replace(&mut self.pbody, Body::empty());
        self.pbody = replace(b, nb);
        if self.order.len() == b.blocks.len() {
            self.forget_insts();
        } else {
            self.forget();
        }
        return true;
    }

    pub(package) fn split_wide(self: &mut Self, pk: &Package, b: &mut Body) bool {
        let vector = pk.cpu_of(b).vector;
        if vector == 0 || b.naked || !self.has_wide(b, vector) {
            return false;
        }
        if (self.kept & KB_CFG) == 0 {
            self.cfg(b);
            self.kept |= KB_CFG;
        }
        self.wide.run(b, vector, pk.vec_accs, &self.order, &self.rpo, &mut self.pbody);
        let nb = replace(&mut self.pbody, Body::empty());
        self.pbody = replace(b, nb);
        if self.order.len() == b.blocks.len() {
            self.forget_insts();
        } else {
            self.forget();
        }
        return true;
    }

    fn edges_in(self: &mut Self, b: &Body) {
        let nb = b.blocks.len();
        self.reach(b);
        fill(&mut self.in_at, nb + 1, 0);
        for k in 0..nb {
            if self.bmap[k] != NONE {
                let t = term(b, k as u32);
                let nec = edge_count(t);
                for e in 0..nec {
                    self.in_at[b.edge_target(edge_of(b, t, e)) as usize + 1] += 1;
                }
            }
        }
        for k in 0..nb {
            self.in_at[k + 1] += self.in_at[k];
        }
        fill(&mut self.ins, self.in_at[nb] as usize, 0);
        fill(&mut self.insrc, self.in_at[nb] as usize, 0);
        fill(&mut self.work, nb, 0);
        for k in 0..nb {
            if self.bmap[k] != NONE {
                let t = term(b, k as u32);
                let nec = edge_count(t);
                for e in 0..nec {
                    let ed = edge_of(b, t, e);
                    let s = b.edge_target(ed) as usize;
                    self.ins[(self.in_at[s] + self.work[s]) as usize] = ed;
                    self.insrc[(self.in_at[s] + self.work[s]) as usize] = k as u32;
                    self.work[s] += 1;
                }
            }
        }
    }

    pub(module) fn dead_writes(self: &mut Self, pk: &Package, b: &Body) bool {
        if b.slots.len() == 0 {
            return false;
        }
        self.edges_in(b);
        fill(&mut self.live, b.insts.len() + b.params.len(), false);
        if self.slot_reads(pk, b) {
            return true;
        }
        let nofx = replace(&mut self.nofx, Vector::<bool>::new());
        self.live_walk(pk, b, &nofx, true);
        self.nofx = nofx;
        let dead = self.dead_slot_loads(b);
        self.sskip.truncate(0);
        return dead;
    }

    fn live_walk(self: &mut Self, pk: &Package, b: &Body, nofx: &Vector<bool>, have_slots: bool) {
        let ni = b.insts.len();
        let nb = b.blocks.len();
        let npar = b.params.len();
        if !have_slots {
            fill(&mut self.live, ni + npar, false);
            let _ = self.slot_reads(pk, b);
        }
        let wcap = ni + npar + 1;
        if unlikely(self.work.len() < wcap) {
            self.work.resize_default(wcap);
        }
        let mut wlen: usize = 0;
        let has_slots = b.slots.len() != 0;
        let has_nofx = nofx.len() != 0;
        let e0 = b.blocks[0];
        for q in e0.param_start..e0.param_start + e0.param_len as u32 {
            let x = ni as u32 + q;
            let was = self.live[x as usize];
            self.live[x as usize] = true;
            self.work[wlen] = x;
            wlen += (!was) as usize;
        }
        for k in 0..nb {
            if self.bmap[k] == NONE {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let op = b.insts[i as usize].op;
                if unlikely((op_flags(op) & OF_PURE) == 0) {
                    let t = b.insts[i as usize];
                    if self.repl[i as usize] == VNONE && !droppable(t) && !(has_slots && self.dead_store(b, t)) && !(has_nofx && op == O_CALL && i as usize < nofx.len() && nofx[i as usize]) {
                        let was = self.live[i as usize];
                        self.live[i as usize] = true;
                        self.work[wlen] = i;
                        wlen += (!was) as usize;
                    }
                }
            }
        }
        for q in 0..self.pre.len() + self.hoisted.len() {
            let v = if q < self.pre.len() {
                self.pre[q] as u32
            } else {
                self.hoisted[q - self.pre.len()] as u32
            };
            let t = b.insts[v as usize];
            if self.bmap[self.blk_of[v as usize] as usize] != NONE && self.repl[v as usize] == VNONE && !droppable(t) && !(has_slots && self.dead_store(
                b,
                t,
            )) {
                let was = self.live[v as usize];
                self.live[v as usize] = true;
                self.work[wlen] = v;
                wlen += (!was) as usize;
            }
        }
        self.live_drain(b, wlen);
    }

    @noinline
    fn live_drain(self: &mut Self, b: &Body, mut wlen: usize) {
        let insts = b.insts.as_slice();
        let ni32 = insts.len() as u32;
        let wp = self.work.as_mut_slice();
        let lp = self.live.as_mut_slice();
        while wlen != 0 {
            wlen -= 1;
            let x = wp[wlen];
            if likely(x < ni32) {
                let op = insts[x as usize].op;
                let m = lv::op_use_mask(op);
                if (m & lv::U_A) != 0 {
                    let v = insts[x as usize].a;
                    if v != VNONE {
                        let idx = ast::pick((v & VPARAM) != 0, ni32.wrapping_add(v & ~VPARAM), v & ~VFLAG);
                        let was = lp[idx as usize];
                        lp[idx as usize] = true;
                        wp[wlen] = idx;
                        wlen = wlen.wrapping_add((!was) as usize);
                    }
                }
                if (m & lv::U_B) != 0 {
                    let v = insts[x as usize].b;
                    if v != VNONE {
                        let idx = ast::pick((v & VPARAM) != 0, ni32.wrapping_add(v & ~VPARAM), v & ~VFLAG);
                        let was = lp[idx as usize];
                        lp[idx as usize] = true;
                        wp[wlen] = idx;
                        wlen = wlen.wrapping_add((!was) as usize);
                    }
                }
                if unlikely((m & (lv::U_C | lv::U_POOL)) != 0) {
                    let t = insts[x as usize];
                    if (m & lv::U_C) != 0 && t.c != VNONE {
                        let v = t.c;
                        let idx = ast::pick((v & VPARAM) != 0, ni32.wrapping_add(v & ~VPARAM), v & ~VFLAG);
                        let was = lp[idx as usize];
                        lp[idx as usize] = true;
                        wp[wlen] = idx;
                        wlen = wlen.wrapping_add((!was) as usize);
                    }
                    if (m & lv::U_POOL) != 0 {
                        let (s, n) = if t.op == O_CALL || t.op == O_CALLIND {
                            (t.c as usize, t.aux as usize)
                        } else {
                            (t.a as usize, t.b as usize)
                        };
                        for q in s..s + n {
                            let v = b.pool[q];
                            let idx = ast::pick((v & VPARAM) != 0, ni32.wrapping_add(v & ~VPARAM), v & ~VFLAG);
                            let was = lp[idx as usize];
                            lp[idx as usize] = true;
                            wp[wlen] = idx;
                            wlen = wlen.wrapping_add((!was) as usize);
                        }
                    }
                }
                continue;
            }
            let p = x - ni32;
            let k = self.pblock[p as usize] as usize;
            let q = p - b.blocks[k].param_start;
            for j in self.in_at[k]..self.in_at[k + 1] {
                let v = b.edge_arg(self.ins[j as usize], q);
                let idx = ast::pick((v & VPARAM) != 0, ni32.wrapping_add(v & ~VPARAM), v & ~VFLAG);
                let was = lp[idx as usize];
                lp[idx as usize] = true;
                wp[wlen] = idx;
                wlen = wlen.wrapping_add((!was) as usize);
            }
        }
        self.work.truncate(0);
    }

    fn dead_slot_loads(self: &mut Self, b: &Body) bool {
        if b.slots.len() == 0 || self.slot_mask.len() == 0 {
            return false;
        }
        let ni = b.insts.len();
        fill(&mut self.sskip, ni, false);
        let mut any = false;
        for k in 0..b.blocks.len() {
            if self.bmap[k] == NONE {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op != O_LOAD || self.live[i as usize] || self.repl[i as usize] != VNONE || (t.a & (VPARAM | VFLAG)) != 0 {
                    continue;
                }
                if (self.slot_mask[(t.a >> 6) as usize] >> (t.a & 63) as u64 & 1) != 0 {
                    self.sskip[i as usize] = true;
                    any = true;
                }
            }
        }
        return any;
    }

    pub(module) fn rebuild(self: &mut Self, pk: &Package, b: &mut Body) {
        self.rebuild_with(pk, b, false);
    }

    // Compacts `b` after an optimization pass: runs backward liveness (`live_walk`) and dead-slot-
    // load pruning, coalesces single-predecessor `O_JMP` chains without live params, splices `pre`/
    // `hoisted`/`extra` instructions into their target blocks, renumbers surviving values/params/
    // slots densely, and rewrites all operands, edges, and metadata tables to the compacted IDs.
    pub(module) fn rebuild_with(self: &mut Self, pk: &Package, b: &mut Body, have_edges: bool) {
        let ni = b.insts.len();
        let nb = b.blocks.len();
        let mut nofx = replace(&mut self.nofx, Vector::<bool>::new());
        let npar = b.params.len();
        fill(&mut self.sused, b.slots.len(), NONE);
        if !have_edges {
            self.edges_in(b);
        }
        let prev_kept = self.kept;
        self.live_walk(pk, b, &nofx, false);
        if self.dead_slot_loads(b) {
            self.live_walk(pk, b, &nofx, false);
        }
        self.sskip.truncate(0);
        fill(&mut self.nxt, nb, NONE);
        for k in 1..nb {
            if self.bmap[k] == NONE || self.in_at[k + 1] - self.in_at[k] != 1 {
                continue;
            }
            let bk = b.blocks[k];
            let mut kept = false;
            for q in bk.param_start..bk.param_start + bk.param_len as u32 {
                kept = kept || self.live[ni + q as usize];
            }
            let p = self.insrc[self.in_at[k] as usize];
            if !kept && p != k as u32 && term(b, p).op == O_JMP {
                self.nxt[p as usize] = k as u32;
            }
        }
        fill(&mut self.done, nb, false);
        for k in 0..nb {
            if self.nxt[k] != NONE {
                self.done[self.nxt[k] as usize] = true;
            }
        }
        self.merged = false;
        for k in 1..nb {
            if self.bmap[k] != NONE && self.in_at[k + 1] - self.in_at[k] == 1 && (k + 1 >= self.pred_at.len() || self.pred_at[k + 1] - self.pred_at[k] != 1) {
                self.merged = true;
                break;
            }
            if self.bmap[k] != NONE && !self.done[k] && self.nxt[k] != NONE && self.in_at[k + 1] - self.in_at[k] == 1 && term(
                b,
                self.insrc[self.in_at[k] as usize],
            ).op == O_BR {
                let mut cur = self.nxt[k];
                for _ in 0..nb {
                    if self.nxt[cur as usize] == NONE {
                        break;
                    }
                    cur = self.nxt[cur as usize];
                }
                let end_op = term(b, cur).op;
                if end_op == O_JMP || end_op == O_RET {
                    self.merged = true;
                    break;
                }
            }
        }
        let mut nk: u32 = 0;
        for k in 0..nb {
            if self.bmap[k] != NONE && !self.done[k] {
                self.bmap[k] = nk;
                let mut cur = self.nxt[k];
                while cur != NONE {
                    self.bmap[cur as usize] = nk;
                    cur = self.nxt[cur as usize];
                }
                nk += 1;
            }
        }
        let has_hoisted = self.hoisted.len() != 0;
        if has_hoisted {
            fill(&mut self.work, nb + 1, 0);
            for q in 0..self.hoisted.len() {
                if self.live[(self.hoisted[q] as u32) as usize] {
                    self.work[(self.hoisted[q] >> 32) as usize + 1] += 1;
                }
            }
            for k in 0..nb {
                self.work[k + 1] += self.work[k];
            }
            fill(&mut self.into, self.work[nb] as usize, 0);
            fill(&mut self.newidx, nb, 0);
            for q in 0..self.hoisted.len() {
                let i = self.hoisted[q] as u32;
                if self.live[i as usize] {
                    let k = (self.hoisted[q] >> 32) as usize;
                    self.into[(self.work[k] + self.newidx[k]) as usize] = i;
                    self.newidx[k] += 1;
                }
            }
        }
        let has_pre = self.pre.len() != 0;
        if has_pre {
            fill(&mut self.pre_at, ni + 2, 0);
            for q in 0..self.pre.len() {
                self.pre_at[(self.pre[q] >> 32) as usize + 2] += 1;
            }
            for x in 0..ni {
                self.pre_at[x + 2] += self.pre_at[x + 1];
            }
            fill(&mut self.pre_list, self.pre.len(), 0);
            for q in 0..self.pre.len() {
                let at = (self.pre[q] >> 32) as usize;
                self.pre_list[self.pre_at[at + 1] as usize] = self.pre[q] as u32;
                self.pre_at[at + 1] += 1;
            }
        }
        fill(&mut self.newidx, ni + npar, NONE);
        self.params.truncate(0);
        let lp = self.live.as_slice();
        let mp = self.moved.as_slice();
        let ni_p = self.newidx.as_mut_slice();
        let mut n: u32 = 0;
        for k in 0..nb {
            if self.bmap[k] == NONE || self.done[k] {
                continue;
            }
            let bk = b.blocks[k];
            for q in bk.param_start..bk.param_start + bk.param_len as u32 {
                if lp[ni + q as usize] {
                    ni_p[ni + q as usize] = VPARAM | self.params.len() as u32;
                    self.params.push(b.params[q as usize]);
                }
            }
            if k == 0 {
                for q in 0..self.extra.len() {
                    let ex = self.extra[q] as usize;
                    let keep = lp[ex];
                    let old = ni_p[ex];
                    ni_p[ex] = ast::pick(keep, n, old);
                    n += keep as u32;
                }
            }
            let mut cur = k as u32;
            while cur != NONE {
                let ck = b.blocks[cur as usize];
                if !has_pre {
                    for i in ck.start..ck.start + ck.len - 1 {
                        let keep = lp[i as usize] && !mp[i as usize];
                        let old = ni_p[i as usize];
                        ni_p[i as usize] = ast::pick(keep, n, old);
                        n += keep as u32;
                    }
                } else {
                    for i in ck.start..ck.start + ck.len - 1 {
                        for q in self.pre_at[i as usize]..self.pre_at[i as usize + 1] {
                            let x = self.pre_list[q as usize] as usize;
                            let keep = lp[x];
                            let old = ni_p[x];
                            ni_p[x] = ast::pick(keep, n, old);
                            n += keep as u32;
                        }
                        let keep = lp[i as usize] && !mp[i as usize];
                        let old = ni_p[i as usize];
                        ni_p[i as usize] = ast::pick(keep, n, old);
                        n += keep as u32;
                    }
                }
                if has_hoisted {
                    for q in self.work[cur as usize]..self.work[cur as usize + 1] {
                        ni_p[self.into[q as usize] as usize] = n;
                        n += 1;
                    }
                }
                if has_pre {
                    let ti = (ck.start + ck.len - 1) as usize;
                    for q in self.pre_at[ti]..self.pre_at[ti + 1] {
                        let x = self.pre_list[q as usize] as usize;
                        let keep = lp[x];
                        let old = ni_p[x];
                        ni_p[x] = ast::pick(keep, n, old);
                        n += keep as u32;
                    }
                }
                if self.nxt[cur as usize] == NONE {
                    ni_p[(ck.start + ck.len - 1) as usize] = n;
                    n += 1;
                }
                cur = self.nxt[cur as usize];
            }
        }
        let have_counts = b.counts.len() == nb;
        self.pbody.insts.truncate(0);
        self.pbody.locs.truncate(0);
        self.pbody.inl.truncate(0);
        self.pbody.blocks.truncate(0);
        self.pbody.counts.truncate(0);
        self.pbody.insts.reserve(n as usize);
        self.pbody.locs.reserve(n as usize);
        if b.inl.len() != 0 {
            self.pbody.inl.reserve(n as usize);
        }
        let npool = b.pool.len();
        if unlikely(self.done_pool.len() < npool) {
            self.done_pool.resize_default(npool);
        }
        self.dp_gen += 1;
        if unlikely(self.dp_gen == 0) {
            fill(&mut self.done_pool, self.done_pool.len(), 0);
            self.dp_gen = 1;
        }
        let mut np: u32 = 0;
        for k in 0..nb {
            if self.bmap[k] == NONE || self.done[k] {
                continue;
            }
            let bk = b.blocks[k];
            let start = self.pbody.insts.len() as u32;
            let ps = np;
            for q in bk.param_start..bk.param_start + bk.param_len as u32 {
                if self.live[ni + q as usize] {
                    np += 1;
                }
            }
            if k == 0 {
                for q in 0..self.extra.len() {
                    if self.live[self.extra[q] as usize] {
                        self.emit(b, self.extra[q]);
                    }
                }
            }
            let mut cur = k as u32;
            let mut flags = bk.flags;
            while cur != NONE {
                let ck = b.blocks[cur as usize];
                flags &= ck.flags;
                for i in ck.start..ck.start + ck.len - 1 {
                    if has_pre {
                        for q in self.pre_at[i as usize]..self.pre_at[i as usize + 1] {
                            let x = self.pre_list[q as usize];
                            if self.live[x as usize] {
                                self.emit(b, x);
                            }
                        }
                    }
                    if self.live[i as usize] && !self.moved[i as usize] {
                        self.emit(b, i);
                    }
                }
                if has_hoisted {
                    for q in self.work[cur as usize]..self.work[cur as usize + 1] {
                        self.emit(b, self.into[q as usize]);
                    }
                }
                if has_pre {
                    let ti = (ck.start + ck.len - 1) as usize;
                    for q in self.pre_at[ti]..self.pre_at[ti + 1] {
                        let x = self.pre_list[q as usize];
                        if self.live[x as usize] {
                            self.emit(b, x);
                        }
                    }
                }
                if self.nxt[cur as usize] == NONE {
                    self.emit(b, ck.start + ck.len - 1);
                }
                cur = self.nxt[cur as usize];
            }
            self.pbody.blocks.push(
                Block {
                    start: start,
                    len: self.pbody.insts.len() as u32 - start,
                    param_start: ps,
                    param_len: (np - ps) as u16,
                    flags: flags & ~BLOCK_RARE | bk.flags & BLOCK_RARE,
                },
            );
            if have_counts {
                self.pbody.counts.push(b.counts[k]);
            }
        }
        let mut ns: usize = 0;
        for x in 0..b.scopes.len() {
            let sc = b.scopes[x];
            let v = self.val(sc.root);
            let live = v != VNONE && (v & VFLAG) == 0 && if (v & VPARAM) != 0 {
                self.live[ni + (v & ~VPARAM) as usize]
            } else {
                self.live[v as usize]
            };
            if live {
                b.scopes[ns] = Scope { site: sc.site, group: sc.group, root: self.renum(ni, v) };
                ns += 1;
            }
        }
        b.scopes.truncate(ns);
        assign(&mut b.insts, &self.pbody.insts);
        assign(&mut b.locs, &self.pbody.locs);
        if b.inl.len() != 0 {
            assign(&mut b.inl, &self.pbody.inl);
        }
        assign(&mut b.blocks, &self.pbody.blocks);
        if have_counts {
            assign(&mut b.counts, &self.pbody.counts);
        }
        assign(&mut b.params, &self.params);
        self.drop_slots(b);
        let mut keep_cfg = (prev_kept & KB_CFG) != 0 && nk as usize == nb && self.succ_at.len() == nb + 1 && self.order.len() == nb;
        if keep_cfg {
            for k in 0..nb {
                let t = term(b, k as u32);
                let s0 = self.succ_at[k] as usize;
                let s1 = self.succ_at[k + 1] as usize;
                if t.op == O_BR {
                    if s1 - s0 != 2 || self.succs[s0] != b.edge_target(t.b) || self.succs[s0 + 1] != b.edge_target(t.c) {
                        keep_cfg = false;
                        break;
                    }
                } else if t.op == O_JMP {
                    if s1 - s0 != 1 || self.succs[s0] != b.edge_target(t.a) {
                        keep_cfg = false;
                        break;
                    }
                } else if unlikely(t.op == O_SWITCH) {
                    let nec = edge_count(t) as usize;
                    if s1 - s0 != nec {
                        keep_cfg = false;
                        break;
                    }
                    for e in 0..nec {
                        if self.succs[s0 + e] != b.edge_target(edge_of(b, t, e as u32)) {
                            keep_cfg = false;
                            break;
                        }
                    }
                    if !keep_cfg {
                        break;
                    }
                } else if s1 != s0 {
                    keep_cfg = false;
                    break;
                }
            }
        }
        if keep_cfg {
            self.kept = prev_kept;
            self.forget_insts();
        } else {
            self.forget();
        }
        nofx.truncate(0);
        self.nofx = nofx;
    }

    fn drop_slots(self: &mut Self, b: &mut Body) {
        let mut n: u32 = 0;
        for s in 0..b.slots.len() {
            if self.sused[s] != NONE {
                self.sused[s] = n;
                b.slots[n as usize] = b.slots[s];
                n += 1;
            }
        }
        if n as usize == b.slots.len() {
            return;
        }
        b.slots.truncate(n as usize);
        for i in 0..b.insts.len() {
            if b.insts[i].op == O_SLOTADDR {
                let t = b.insts[i].a;
                b.insts.index_mut(i).a = self.sused[t as usize];
            }
        }
    }

    fn slot_reads(self: &mut Self, pk: &Package, b: &Body) bool {
        fill(&mut self.sread, b.slots.len(), false);
        if b.slots.len() == 0 {
            self.slot_mask.truncate(0);
            return false;
        }
        let ni = b.insts.len();
        let nw = (ni + 63) / 64;
        fill(&mut self.slot_mask, nw + 1, 0);
        let mut any_slot = false;
        let sm_mut = self.slot_mask.as_mut_slice();
        for i in 0..ni {
            let op = b.insts[i].op;
            if unlikely(op == O_SLOTADDR || op == O_PTRADD) {
                if op == O_SLOTADDR {
                    sm_mut[i >> 6] |= 1u64 << (i & 63) as u64;
                    any_slot = true;
                } else {
                    let r = b.insts[i].a;
                    if (r & (VPARAM | VFLAG)) == 0 && (r as usize >= i || (sm_mut[(r >> 6) as usize] >> (r & 63) as u64 & 1) != 0) {
                        sm_mut[i >> 6] |= 1u64 << (i & 63) as u64;
                    }
                }
            }
        }
        if !any_slot {
            self.slot_mask.truncate(0);
            return false;
        }
        self.strk.truncate(0);
        for s in 0..b.slots.len() {
            self.strk.push(b.slots[s].size != 0);
        }
        self.suse.truncate(0);
        self.splaced = false;
        for q in 0..self.hoisted.len() {
            self.live[(self.hoisted[q] as u32) as usize] = true;
        }
        for q in 0..self.pre.len() {
            self.live[(self.pre[q] as u32) as usize] = true;
        }
        for k in 0..b.blocks.len() {
            if self.bmap[k] == NONE {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                let at = if !self.moved[i as usize] {
                    2 * (i - bk.start) + 1
                } else if self.live[i as usize] {
                    SU_LISTED
                } else {
                    NONE
                };
                self.slot_reads_of(pk, b, k as u32, at, i);
            }
        }
        for q in 0..self.hoisted.len() {
            let k = (self.hoisted[q] >> 32) as u32;
            self.live[(self.hoisted[q] as u32) as usize] = false;
            if self.bmap[k as usize] != NONE {
                self.slot_reads_of(pk, b, k, 2 * (b.blocks[k as usize].len - 1), self.hoisted[q] as u32);
            }
        }
        for q in 0..self.pre.len() {
            let v = self.pre[q] as u32;
            self.live[v as usize] = false;
            if self.bmap[self.blk_of[v as usize] as usize] != NONE {
                let j = (self.pre[q] >> 32) as u32;
                let k = self.blk_of[j as usize];
                let bk = b.blocks[k as usize];
                let at = if j >= bk.start && j < bk.start + bk.len {
                    2 * (j - bk.start)
                } else {
                    NONE
                };
                self.slot_reads_of(pk, b, k, at, v);
            }
        }
        return self.suse.len() != 0 && self.path_dead(b);
    }

    @noinline
    fn slot_read_val(self: &mut Self, pk: &Package, b: &Body, k: u32, at: u32, i: u32, v: Value) {
        if (self.kept & KB_MEM) != 0 && v as usize < self.pder.len() && self.pder[v as usize] == NONE {
            return;
        }
        let d = b.insts[v as usize].op;
        if d != O_SLOTADDR && d != O_PTRADD {
            return;
        }
        let r = b.insts[v as usize].a;
        if d == O_PTRADD && ((r & (VPARAM | VFLAG)) != 0 || b.insts[r as usize].op != O_SLOTADDR && b.insts[r as usize].op != O_PTRADD) {
            return;
        }
        if d == O_SLOTADDR {
            let t = b.insts[i as usize];
            let into = (op_flags(t.op) & OF_DEAD_STORE_OP) != 0 && t.a == v && t.b != v && (t.op == O_STORE || t.c != v);
            if !into {
                self.sread[r as usize] = true;
            }
        }
        if at == SU_LISTED {
            return;
        }
        let (s, off, exact) = if d == O_SLOTADDR {
            (r, 0i64, true)
        } else if (self.kept & KB_SLOTS) != 0 && v as usize < self.sbase.len() && self.sbase[v as usize] != NONE && self.sbase[v as usize] as usize < b.slots.len() {
            (self.sbase[v as usize], self.soff[v as usize], true)
        } else {
            slot_at(pk, b, v)
        };
        if s != NONE && self.strk[s as usize] {
            self.slot_use(pk, b, k, at, i, v, s, off, exact);
        }
    }

    @noinline
    fn slot_reads_extra(self: &mut Self, pk: &Package, b: &Body, k: u32, at: u32, i: u32, m: u8) {
        let t = b.insts[i as usize];
        if (m & lv::U_POOL) != 0 {
            let (s, n) = if t.op == O_CALL || t.op == O_CALLIND {
                (t.c as usize, t.aux as usize)
            } else {
                (t.a as usize, t.b as usize)
            };
            for q in s..s + n {
                let v = b.pool[q];
                if (v & (VPARAM | VFLAG)) == 0 && (self.slot_mask[(v >> 6) as usize] >> (v & 63) as u64 & 1) != 0 {
                    self.slot_read_val(pk, b, k, at, i, v);
                }
            }
        }
        if (m & lv::U_EDGE) != 0 {
            let nec = edge_count(t);
            for e in 0..nec {
                let ed = edge_of(b, t, e);
                let na = b.edge_nargs(ed) as usize;
                let s = ed as usize + 2;
                for q in s..s + na {
                    let v = b.pool[q];
                    if (v & (VPARAM | VFLAG)) == 0 && (self.slot_mask[(v >> 6) as usize] >> (v & 63) as u64 & 1) != 0 {
                        self.slot_read_val(pk, b, k, at, i, v);
                    }
                }
            }
        }
    }

    @always_inline
    fn slot_reads_of(self: &mut Self, pk: &Package, b: &Body, k: u32, at: u32, i: u32) {
        if unlikely(self.repl[i as usize] != VNONE || i as usize < self.sskip.len() && self.sskip[i as usize]) {
            return;
        }
        let t = b.insts[i as usize];
        if t.op <= O_UITOFP && t.op != O_ICMP || t.op == O_INTTOPTR || t.op >= O_CLZ && t.op <= O_POPCNT {
            return;
        }
        let m = lv::op_use_mask(t.op);
        if (m & lv::U_A) != 0 && (t.a & (VPARAM | VFLAG)) == 0 && (self.slot_mask[(t.a >> 6) as usize] >> (t.a & 63) as u64 & 1) != 0 {
            self.slot_read_val(pk, b, k, at, i, t.a);
        }
        if (m & lv::U_B) != 0 && (t.b & (VPARAM | VFLAG)) == 0 && (self.slot_mask[(t.b >> 6) as usize] >> (t.b & 63) as u64 & 1) != 0 {
            self.slot_read_val(pk, b, k, at, i, t.b);
        }
        if unlikely((m & lv::U_C) != 0) && (t.c & (VPARAM | VFLAG)) == 0 && (self.slot_mask[(t.c >> 6) as usize] >> (t.c & 63) as u64 & 1) != 0 {
            self.slot_read_val(pk, b, k, at, i, t.c);
        }
        if (m & (lv::U_POOL | lv::U_EDGE)) != 0 {
            self.slot_reads_extra(pk, b, k, at, i, m);
        }
    }

    @noinline
    fn slot_use(
        self: &mut Self,
        pk: &Package,
        b: &Body,
        k: u32,
        at: u32,
        i: u32,
        v: Value,
        s: u32,
        off: i64,
        exact: bool,
    ) {
        let t = b.insts[i as usize];
        let size = b.slots[s as usize].size as i64;
        let dst = t.a == v;
        let src = t.op == O_MEMCPY && t.b == v;
        let mut lo: i64 = off;
        let mut hi: i64 = -1;
        let mut kind = SU_READ;
        let mut ok = true;
        if t.op == O_PTRADD && dst && t.b != v {
            return;
        }
        if t.op == O_LOAD && dst {
            lo += t.c as i32;
            hi = lo + type_bytes(t.ty, pk.ptr_bytes) as i64;
        } else if t.op == O_STORE && dst && t.b != v && (t.aux & MEM_VOLATILE) == 0 {
            lo += t.c as i32;
            hi = lo + type_bytes(b.type_of(t.b), pk.ptr_bytes) as i64;
            kind = SU_WRITE;
        } else if (t.op == O_MEMCPY || t.op == O_MEMSET) && t.c != v && (dst || src) && (t.op == O_MEMCPY || t.b != v) {
            let c = int_bits(b, t.c);
            if c.is_some() && c.unwrap() < 1u64 << 31 {
                hi = lo + c.unwrap() as i64;
            }
            if !src {
                kind = ast::pick(t.op == O_MEMCPY && slot_at(pk, b, t.b).0 == s, SU_WEAK, SU_WRITE);
                ok = t.op == O_MEMSET || (t.aux & MEM_VOLATILE) == 0;
            }
        } else if !(t.op == O_VOP && header_read(b, t, v) || self.lends(pk, b, t, v)) {
            ok = false;
        }
        if !ok || at == NONE {
            self.strk[s as usize] = false;
            return;
        }
        if !exact || lo < 0 || hi <= lo || hi > size {
            lo = 0;
            hi = size;
            kind = ast::pick(kind == SU_READ, SU_READ, SU_WEAK);
        }
        self.splaced = self.splaced || (at & 1) == 0;
        self.suse.push(SlotUse { slot: s, inst: i, blk: k, at: at, lo: lo as u32, hi: hi as u32, kind: kind });
    }

    fn path_dead(self: &mut Self, b: &Body) bool {
        let ns = b.slots.len();
        let nb = b.blocks.len();
        fill(&mut self.sat, ns + 1, 0);
        for q in 0..self.suse.len() {
            let u = self.suse[q];
            if u.kind != SU_READ && self.strk[u.slot as usize] && self.sread[u.slot as usize] {
                self.sat[u.slot as usize + 1] = 1;
            }
        }
        let mut any = false;
        for s in 0..ns {
            self.strk[s] = self.sat[s + 1] != 0;
            any = any || self.strk[s];
            self.sat[s + 1] = 0;
        }
        if !any {
            return false;
        }
        return self.path_dead_slow(b, ns, nb);
    }

    @noinline
    fn path_dead_slow(self: &mut Self, b: &Body, ns: usize, nb: usize) bool {
        for q in 0..self.suse.len() {
            self.sat[self.suse[q].slot as usize + 1] += self.strk[self.suse[q].slot as usize] as u32;
        }
        for s in 0..ns {
            self.sat[s + 1] += self.sat[s];
        }
        self.sbuf.truncate(0);
        for _ in 0..self.sat[ns] {
            self.sbuf.push(self.suse[0]);
        }
        for q in 0..self.suse.len() {
            let u = self.suse[q];
            if self.strk[u.slot as usize] {
                self.sbuf[self.sat[u.slot as usize] as usize] = u;
                self.sat[u.slot as usize] += 1;
            }
        }
        let mut dropped = false;
        let mut qa: usize = 0;
        let mut cells: u32 = 0;
        for s in 0..ns {
            let q0 = if s == 0 {
                0
            } else {
                self.sat[s - 1] as usize
            };
            let q1 = self.sat[s] as usize;
            if q0 == q1 {
                continue;
            }
            if self.splaced {
                for q in q0 + 1..q1 {
                    let u = self.sbuf[q];
                    let mut x = q;
                    while x > q0 && (self.sbuf[x - 1].blk > u.blk || self.sbuf[x - 1].blk == u.blk && self.sbuf[x - 1].at > u.at) {
                        self.sbuf[x] = self.sbuf[x - 1];
                        x -= 1;
                    }
                    self.sbuf[x] = u;
                }
            }
            self.sbnd.truncate(0);
            self.sbnd.push(0);
            self.sbnd.push(b.slots[s].size);
            for q in q0..q1 {
                self.sbnd.push(self.sbuf[q].lo);
                self.sbnd.push(self.sbuf[q].hi);
            }
            self.sbnd.sort();
            let mut nc: usize = 1;
            for q in 1..self.sbnd.len() {
                if self.sbnd[q] != self.sbnd[nc - 1] {
                    self.sbnd[nc] = self.sbnd[q];
                    nc += 1;
                }
            }
            self.sbnd.truncate(nc);
            let whole = nb * ((nc + 62) / 64) > CELLS_WORDS;
            let n = ast::pick(whole, 1u32, nc as u32 - 1);
            if cells != 0 && cells + n > CELLS_BATCH {
                dropped = self.cells_flow(nb, qa, q0, cells) || dropped;
                qa = q0;
                cells = 0;
            }
            for q in q0..q1 {
                let mut u = self.sbuf[q];
                if whole {
                    u.kind = ast::pick(u.kind == SU_READ, SU_READ, SU_WEAK);
                    u.lo = cells;
                    u.hi = cells + 1;
                } else {
                    u.lo = cells + cell_of(&self.sbnd, u.lo);
                    u.hi = cells + cell_of(&self.sbnd, u.hi);
                }
                self.sbuf[q] = u;
            }
            cells += n;
        }
        return self.cells_flow(nb, qa, self.sbuf.len(), cells) || dropped;
    }

    fn cells_flow(self: &mut Self, nb: usize, qa: usize, qb: usize, cells: u32) bool {
        if unlikely(cells == 0) {
            return false;
        }
        if unlikely(cells > 64) {
            return self.cells_flow_wide(nb, qa, qb, cells);
        }
        if unlikely(self.sout.len() < nb) {
            fill(&mut self.sgen, nb, 0);
            fill(&mut self.skill, nb, 0);
            fill(&mut self.sout, nb, 0);
        }
        let mut q = qb;
        while q > qa {
            q -= 1;
            let u = self.sbuf[q];
            if u.lo < u.hi {
                let at = u.blk as usize;
                let lo = (u.lo & 63) as u64;
                let sh = (63 - (u.hi - 1 & 63) + (u.lo & 63)) as u64 & 63;
                let m = ~0u64 >> sh << lo;
                if u.kind == SU_WRITE {
                    self.skill[at] |= m;
                    self.sgen[at] &= ~m;
                } else if u.kind == SU_READ {
                    self.sgen[at] |= m;
                    self.skill[at] &= ~m;
                }
            }
        }
        self.work.truncate(0);
        for i in qa..qb {
            let u = self.sbuf[i];
            if (i == qa || self.sbuf[i - 1].blk != u.blk || self.sbuf[i - 1].slot != u.slot) && self.sgen[u.blk as usize] != 0 {
                self.work.push(u.blk);
            }
        }
        let mut h: usize = 0;
        while h < self.work.len() {
            let k = self.work[h] as usize;
            h += 1;
            let liv = self.sgen[k] | self.sout[k] & ~self.skill[k];
            for e in self.in_at[k]..self.in_at[k + 1] {
                let p = self.insrc[e as usize] as usize;
                let prev = self.sout[p];
                let next = prev | liv;
                if next != prev {
                    self.sout[p] = next;
                    self.work.push(p as u32);
                }
            }
        }
        let mut dropped = false;
        let mut liv: u64 = 0;
        q = qb;
        while q > qa {
            q -= 1;
            let u = self.sbuf[q];
            if q + 1 == qb || self.sbuf[q + 1].blk != u.blk || self.sbuf[q + 1].slot != u.slot {
                liv = self.sout[u.blk as usize];
            }
            let m = if u.lo < u.hi {
                let lo = (u.lo & 63) as u64;
                let sh = (63 - (u.hi - 1 & 63) + (u.lo & 63)) as u64 & 63;
                ~0u64 >> sh << lo
            } else {
                0u64
            };
            if u.kind == SU_READ {
                liv |= m;
                continue;
            }
            if (liv & m) == 0 {
                self.repl[u.inst as usize] = DROPPED;
                dropped = true;
            }
            if u.kind == SU_WRITE {
                liv &= ~m;
            }
        }
        for i in qa..qb {
            let k = self.sbuf[i].blk as usize;
            if i == qa || self.sbuf[i - 1].blk as usize != k {
                self.sgen[k] = 0;
                self.skill[k] = 0;
            }
        }
        for i in 0..self.work.len() {
            self.sout[self.work[i] as usize] = 0;
        }
        return dropped;
    }

    @noinline
    fn cells_flow_wide(self: &mut Self, nb: usize, qa: usize, qb: usize, cells: u32) bool {
        let w = (cells as usize + 63) / 64;
        if unlikely(self.sout.len() < nb * w) {
            fill(&mut self.sgen, nb * w, 0);
            fill(&mut self.skill, nb * w, 0);
            fill(&mut self.sout, nb * w, 0);
        }
        fill(&mut self.sliv, w, 0);
        let mut q = qb;
        while q > qa {
            q -= 1;
            let u = self.sbuf[q];
            let at = u.blk as usize * w;
            if u.kind == SU_WRITE {
                cells_set(&mut self.skill, at, u.lo, u.hi);
                cells_clear(&mut self.sgen, at, u.lo, u.hi);
            } else if u.kind == SU_READ {
                cells_set(&mut self.sgen, at, u.lo, u.hi);
                cells_clear(&mut self.skill, at, u.lo, u.hi);
            }
        }
        self.work.truncate(0);
        for i in qa..qb {
            let u = self.sbuf[i];
            if (i == qa || self.sbuf[i - 1].blk != u.blk || self.sbuf[i - 1].slot != u.slot) && cells_any(
                &self.sgen,
                u.blk as usize * w,
                0,
                cells,
            ) {
                self.work.push(u.blk);
            }
        }
        let mut h: usize = 0;
        while h < self.work.len() {
            let k = self.work[h] as usize;
            h += 1;
            let kw = k * w;
            for j in 0..w {
                self.sliv[j] = self.sgen[kw + j] | self.sout[kw + j] & ~self.skill[kw + j];
            }
            for e in self.in_at[k]..self.in_at[k + 1] {
                let p = self.insrc[e as usize] as usize;
                let pw = p * w;
                let mut grew = false;
                for j in 0..w {
                    let prev = self.sout[pw + j];
                    let next = prev | self.sliv[j];
                    if next != prev {
                        self.sout[pw + j] = next;
                        grew = true;
                    }
                }
                if grew {
                    self.work.push(p as u32);
                }
            }
        }
        let mut dropped = false;
        q = qb;
        while q > qa {
            q -= 1;
            let u = self.sbuf[q];
            if q + 1 == qb || self.sbuf[q + 1].blk != u.blk || self.sbuf[q + 1].slot != u.slot {
                let bw = u.blk as usize * w;
                for j in 0..w {
                    self.sliv[j] = self.sout[bw + j];
                }
            }
            if u.kind == SU_READ {
                cells_set(&mut self.sliv, 0, u.lo, u.hi);
                continue;
            }
            if !cells_any(&self.sliv, 0, u.lo, u.hi) {
                self.repl[u.inst as usize] = DROPPED;
                dropped = true;
            }
            if u.kind == SU_WRITE {
                cells_clear(&mut self.sliv, 0, u.lo, u.hi);
            }
        }
        for i in qa..qb {
            let k = self.sbuf[i].blk as usize;
            if i == qa || self.sbuf[i - 1].blk as usize != k {
                let kw = k * w;
                for j in 0..w {
                    self.sgen[kw + j] = 0;
                    self.skill[kw + j] = 0;
                }
            }
        }
        for i in 0..self.work.len() {
            let kw = self.work[i] as usize * w;
            for j in 0..w {
                self.sout[kw + j] = 0;
            }
        }
        return dropped;
    }

    @always_inline
    const fn dead_store(self: &Self, b: &Body, t: Inst) bool {
        if (op_flags(t.op) & OF_DEAD_STORE_OP) == 0 || (t.op == O_STORE || t.op == O_MEMCPY) && (t.aux & MEM_VOLATILE) != 0 || (t.a & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let a = b.insts[t.a as usize];
        return a.op == O_SLOTADDR && !self.sread[a.a as usize];
    }

    pub(module) fn reach(self: &mut Self, b: &Body) {
        fill(&mut self.bmap, b.blocks.len(), NONE);
        self.bmap[0] = 0;
        self.work.truncate(0);
        self.work.push(0);
        while self.work.len() != 0 {
            let k = self.work.pop().unwrap();
            let tm = term(b, k);
            let nec = edge_count(tm);
            for e in 0..nec {
                let s = b.edge_target(edge_of(b, tm, e));
                if self.bmap[s as usize] == NONE {
                    self.bmap[s as usize] = 0;
                    self.work.push(s);
                }
            }
        }
    }

    @always_inline
    const fn renum(self: &Self, ni: usize, v: Value) Value {
        if unlikely(v == VNONE) {
            return v;
        }
        let idx = ast::pick((v & VPARAM) != 0, ni + (v & ~VPARAM) as usize, (v & ~VFLAG) as usize);
        return self.newidx[idx] | v & VFLAG;
    }

    pub(module) fn emit(self: &mut Self, b: &mut Body, i: u32) {
        let ni = b.insts.len();
        let mut t = b.insts[i as usize];
        let m = lv::op_use_mask(t.op);
        if (m & lv::U_A) != 0 {
            t.a = self.renum(ni, t.a);
        }
        if (m & lv::U_B) != 0 {
            t.b = self.renum(ni, t.b);
        }
        if (m & lv::U_C) != 0 {
            t.c = self.renum(ni, t.c);
        }
        if unlikely(t.op == O_SLOTADDR) {
            self.sused[t.a as usize] = 0;
        }
        self.pbody.insts.push(t);
        self.pbody.locs.push(b.locs[i as usize]);
        if b.inl.len() != 0 {
            self.pbody.inl.push(b.inl[i as usize]);
        }
        if (m & (lv::U_POOL | lv::U_EDGE)) != 0 {
            self.emit_extra(b, ni, m, t);
        }
    }

    @noinline
    const fn emit_extra(self: &mut Self, b: &mut Body, ni: usize, m: u8, t: Inst) {
        if (m & lv::U_POOL) != 0 {
            if t.op == O_CALL || t.op == O_CALLIND {
                for q in 0..t.aux as u32 {
                    self.renum_pool(b, ni, t.c + q);
                }
            } else {
                for q in 0..t.b {
                    self.renum_pool(b, ni, t.a + q);
                }
            }
        }
        if (m & lv::U_EDGE) != 0 {
            let gen = self.dp_gen;
            let nec = edge_count(t);
            for e in 0..nec {
                let x = edge_of(b, t, e);
                if self.done_pool[x as usize] == gen {
                    continue;
                }
                self.done_pool[x as usize] = gen;
                let tk = b.pool[x as usize];
                let tb = b.blocks[tk as usize];
                let mut kept: u32 = 0;
                for q in 0..b.pool[x as usize + 1] {
                    if self.live[ni + (tb.param_start + q) as usize] {
                        b.pool[(x + 2 + kept) as usize] = self.renum(ni, b.pool[(x + 2 + q) as usize]);
                        kept += 1;
                    }
                }
                b.pool[x as usize] = self.bmap[tk as usize];
                b.pool[x as usize + 1] = kept;
            }
        }
    }

    @always_inline
    const fn renum_pool(self: &mut Self, b: &mut Body, ni: usize, at: u32) {
        if self.done_pool[at as usize] != self.dp_gen {
            self.done_pool[at as usize] = self.dp_gen;
            b.pool[at as usize] = self.renum(ni, b.pool[at as usize]);
        }
    }
}

pub(package) const fn call_target(p: &Package, b: &Body, t: Inst) u32 {
    if t.op != O_CALL {
        return NONE;
    }
    let sy = p.syms[b.syms[t.a as usize] as usize];
    return ast::pick(sy.kind == SK_FUNC && sy.def != NONE, sy.def, NONE);
}

@always_inline
const fn slot_at(pk: &Package, b: &Body, v: Value) (u32, i64, bool) {
    if (v & (VPARAM | VFLAG)) != 0 {
        return (NONE, 0, false);
    }
    let op = b.insts[v as usize].op;
    if op == O_SLOTADDR {
        return (b.insts[v as usize].a, 0, true);
    }
    if op != O_PTRADD {
        return (NONE, 0, false);
    }
    return slot_at_slow(pk, b, v);
}

@noinline
const fn slot_at_slow(pk: &Package, b: &Body, v: Value) (u32, i64, bool) {
    let mut x = v;
    for _ in 0..b.insts.len() {
        if (x & (VPARAM | VFLAG)) != 0 || b.insts[x as usize].op != O_PTRADD {
            break;
        }
        x = b.insts[x as usize].a;
    }
    if (x & (VPARAM | VFLAG)) != 0 || b.insts[x as usize].op != O_SLOTADDR {
        return (NONE, 0, false);
    }
    x = v;
    let mut off: i128 = 0;
    let mut exact = true;
    for _ in 0..b.insts.len() {
        if (x & (VPARAM | VFLAG)) != 0 {
            break;
        }
        let t = b.insts[x as usize];
        if t.op == O_SLOTADDR {
            exact = exact && off >= 0 && off <= 0x7FFFFFFF;
            return (t.a, ast::pick(exact, off as i64, 0i64), exact);
        }
        if t.op != O_PTRADD {
            break;
        }
        if t.b != VNONE {
            let ix = int_bits(b, t.b);
            if ix.is_some() {
                off += sign_extend(ix.unwrap(), type_bits(b.type_of(t.b), pk.ptr_bytes)) as i128 * scale_of(t);
            } else {
                exact = false;
            }
        }
        off += t.c as i32;
        x = t.a;
    }
    return (NONE, 0, false);
}

const fn cell_of(bnd: &Vector<u32>, x: u32) u32 {
    let mut lo: usize = 0;
    let mut hi = bnd.len();
    while lo + 1 < hi {
        let mid = (lo + hi) / 2;
        if bnd[mid] <= x {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    return lo as u32;
}

@always_inline
const fn cells_set(v: &mut Vector<u64>, at: usize, c0: u32, c1: u32) {
    if c0 < c1 {
        let w0 = (c0 >> 6) as usize;
        let last = c1 - 1;
        let w1 = (last >> 6) as usize;
        if likely(w0 == w1) {
            let lo = (c0 & 63) as u64;
            let sh = (63 - (last & 63) + (c0 & 63)) as u64 & 63;
            v[at + w0] |= ~0u64 >> sh << lo;
            return;
        }
        v[at + w0] |= ~0u64 << (c0 & 63) as u64;
        for j in w0 + 1..w1 {
            v[at + j] = ~0u64;
        }
        v[at + w1] |= ~0u64 >> (63 - (last & 63)) as u64;
    }
}

@always_inline
const fn cells_clear(v: &mut Vector<u64>, at: usize, c0: u32, c1: u32) {
    if c0 < c1 {
        let w0 = (c0 >> 6) as usize;
        let last = c1 - 1;
        let w1 = (last >> 6) as usize;
        if likely(w0 == w1) {
            let lo = (c0 & 63) as u64;
            let sh = (63 - (last & 63) + (c0 & 63)) as u64 & 63;
            v[at + w0] &= ~(~0u64 >> sh << lo);
            return;
        }
        v[at + w0] &= ~(~0u64 << (c0 & 63) as u64);
        for j in w0 + 1..w1 {
            v[at + j] = 0;
        }
        v[at + w1] &= ~(~0u64 >> (63 - (last & 63)) as u64);
    }
}

@always_inline
const fn cells_any(v: &Vector<u64>, at: usize, c0: u32, c1: u32) bool {
    if c0 < c1 {
        let w0 = (c0 >> 6) as usize;
        let last = c1 - 1;
        let w1 = (last >> 6) as usize;
        if likely(w0 == w1) {
            let lo = (c0 & 63) as u64;
            let sh = (63 - (last & 63) + (c0 & 63)) as u64 & 63;
            return (v[at + w0] & ~0u64 >> sh << lo) != 0;
        }
        if (v[at + w0] & ~0u64 << (c0 & 63) as u64) != 0 {
            return true;
        }
        for j in w0 + 1..w1 {
            if v[at + j] != 0 {
                return true;
            }
        }
        return (v[at + w1] & ~0u64 >> (63 - (last & 63)) as u64) != 0;
    }
    return false;
}

@always_inline
pub(module) const fn droppable(t: Inst) bool {
    let fl = op_flags(t.op);
    if (fl & OF_PURE) != 0 {
        return true;
    }
    if t.op == O_LOAD {
        return (t.aux & MEM_VOLATILE) == 0;
    }
    if t.op == O_VOP {
        let sc = core::op_simd_code(t.aux & VOP_CODE);
        if sc < 0 {
            return false;
        }
        let s = sc as u8;
        return s <= core::SIMD_CONCAT || s >= core::SIMD_SWIZZLE && s <= core::SIMD_DOT || s >= core::SIMD_SWIZZLE2_ZERO && s <= core::SIMD_APPROX_SWIZZLE;
    }
    return false;
}

pub(module) fn writes_homes(pk: &Package, b: &Body) bool {
    let mut copies = Vector::<u64>::new();
    let _ = il::dispatch_of(pk, b, true, &mut copies);
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        let end = bk.start + bk.len - 1;
        for i in bk.start..end {
            let t = b.insts[i as usize];
            let op = t.op;
            let code = (t.aux & VOP_CODE) as u32;
            let wide = (op >= O_SDIV && op <= O_UREM || op >= O_FPTOSI && op <= O_UITOFP) && (t.ty == T_I128 || b.type_of(
                t.a,
            ) == T_I128);
            let mut call = op == O_CALL || op == O_CALLIND || op == O_ASM || op == O_MEMCPY || op == O_MEMSET || wide || op == O_VOP && (code == core::OP_REM || code == core::OP_SIMD + core::SIMD_FMA as u32);
            for q in 0..copies.len() {
                call = call && !(op == O_CALL && bk.len == 2 && copies[q] as u32 == t.a);
            }
            if call && !(i + 1 == end && b.insts[end as usize].op == O_UNREACHABLE) || op == O_SYS && !sys_is_light(
                t.aux,
            ) || op == O_VASTART || op == O_VAARG || is_tls_sym(pk, b, t) {
                return true;
            }
        }
    }
    return false;
}

pub(module) const fn arg_copied(pk: &Package, b: &Body, t: Inst, v: Value) bool {
    if t.op != O_CALL && t.op != O_CALLIND || t.op == O_CALLIND && t.a == v {
        return false;
    }
    let np = b.pool[t.b as usize];
    for k in 0..t.aux as u32 {
        if b.pool[(t.c + k) as usize] != v {
            continue;
        }
        let pt = if k < np {
            b.pool[(t.b + 3 + k) as usize]
        } else {
            0
        };
        if (pt & AGG) == 0 || b.pool[(pt & ~AGG) as usize] > pk.arg_copy {
            return false;
        }
    }
    return true;
}

pub(module) const fn result_slot(b: &Body, t: Inst, hops: &Vector<u32>, s: u32) bool {
    if b.insts[t.b as usize].a == s {
        return true;
    }
    for h in 0..hops.len() {
        if b.insts[b.insts[hops[h] as usize].b as usize].a == s {
            return true;
        }
    }
    return false;
}

pub(module) const fn result_addr(b: &Body, t: Inst, hops: &Vector<u32>, v: Value) bool {
    if v == t.b {
        return true;
    }
    for h in 0..hops.len() {
        if b.insts[hops[h] as usize].b == v {
            return true;
        }
    }
    return false;
}

pub(module) const fn twins(b: &Body, x: u32, y: u32) bool {
    let bx = b.blocks[x as usize];
    let by = b.blocks[y as usize];
    if x == y || bx.len != by.len || bx.len > TWIN_MAX || bx.param_len != 0 || by.param_len != 0 {
        return false;
    }
    for j in 0..bx.len {
        let s = b.insts[(bx.start + j) as usize];
        let u = b.insts[(by.start + j) as usize];
        if s.op != u.op || s.ty != u.ty || s.aux != u.aux {
            return false;
        }
        let f = op_form(s.op);
        if f == F_JMP {
            if b.edge_target(s.a) != b.edge_target(u.a) {
                return false;
            }
            for q in 0..b.edge_nargs(s.a) {
                if !twin_val(bx, by, b.edge_arg(s.a, q), b.edge_arg(u.a, q)) {
                    return false;
                }
            }
            continue;
        }
        if f > F_STORE && f != F_OVF && f != F_RET {
            return false;
        }
        let a = !lv::operand_a(f) && s.a == u.a || lv::operand_a(f) && twin_val(bx, by, s.a, u.a);
        let bb = !lv::operand_b(f) && s.b == u.b || lv::operand_b(f) && twin_val(bx, by, s.b, u.b);
        let c = !lv::operand_c(f) && s.c == u.c || lv::operand_c(f) && twin_val(bx, by, s.c, u.c);
        if !a || !bb || !c {
            return false;
        }
    }
    return true;
}

pub(module) const fn twin_val(bx: Block, by: Block, v: Value, w: Value) bool {
    if v == VNONE || w == VNONE || (v & VPARAM) != 0 || (w & VPARAM) != 0 {
        return v == w;
    }
    let i = v & ~VFLAG;
    let j = w & ~VFLAG;
    if i >= bx.start && i < bx.start + bx.len {
        return (v & VFLAG) == (w & VFLAG) && j == by.start + i - bx.start;
    }
    return v == w && !(j >= by.start && j < by.start + by.len);
}

pub(module) const fn stored_piece(b: &Body, v: Value, ptr: u32) (Value, u32, u32) {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_TRUNC || !is_int(b.insts[v as usize].ty) {
        return (VNONE, 0, 0);
    }
    let n = type_bytes(b.insts[v as usize].ty, ptr);
    let x = b.insts[v as usize].a;
    if (x & (VPARAM | VFLAG)) == 0 && x != VNONE && b.insts[x as usize].op == O_LSHR {
        let s = int_bits(b, b.insts[x as usize].b);
        let xn = type_bytes(b.type_of(x), ptr) as u64;
        if s.is_some() && s.unwrap() % 8 == 0 && s.unwrap() / 8 + n as u64 <= xn {
            return (b.insts[x as usize].a, (s.unwrap() / 8) as u32, n);
        }
        return (VNONE, 0, 0);
    }
    return (x, 0, n);
}

pub(module) fn nonzero_arm(b: &mut Body, i: u32) {
    let t = b.insts[i as usize];
    if !is_op(b, t.a, O_ICMP) {
        return;
    }
    let c = b.insts[t.a as usize];
    if c.aux != C_EQ && c.aux != C_NE || int_bits(b, c.b) != Some(0u64) {
        return;
    }
    let arm = ast::pick(c.aux == C_EQ, t.c, t.b);
    if !is_op(b, arm, O_CLZ) && !is_op(b, arm, O_CTZ) || b.insts[arm as usize].a != c.a || b.insts[arm as usize].aux != 0 || !only_use(
        b,
        arm,
        i,
    ) {
        return;
    }
    b.insts.index_mut(arm as usize).aux = CNT_NONZERO;
}

pub(module) fn only_use(b: &Body, v: Value, at: u32) bool {
    let mut us = Vector::<Value>::new();
    let mut es = Vector::<u32>::new();
    for j in 0..b.insts.len() as u32 {
        let t = b.insts[j as usize];
        if j != at {
            lv::uses(b, t, &mut us);
            for q in 0..us.len() {
                if us[q] == v {
                    return false;
                }
            }
        }
        if t.op == O_JMP || t.op == O_BR || t.op == O_SWITCH {
            b.succ_edges(t, &mut es);
            for e in 0..es.len() {
                for q in 0..b.edge_nargs(es[e]) {
                    if b.edge_arg(es[e], q) == v {
                        return false;
                    }
                }
            }
        }
    }
    return true;
}

pub(module) fn own_edge(b: &mut Body, i: u32, q: u32) u32 {
    let t = b.insts[i as usize];
    let e = ast::pick(q == 0, t.b, t.c);
    let mut args = Vector::<Value>::with_capacity(b.edge_nargs(e) as usize);
    for k in 0..b.edge_nargs(e) {
        args.push(b.edge_arg(e, k));
    }
    let n = b.edge(b.edge_target(e), &args);
    if q == 0 {
        b.insts.index_mut(i as usize).b = n;
    } else {
        b.insts.index_mut(i as usize).c = n;
    }
    return n;
}

pub(module) const fn side(t: Inst, c: u64) u32 {
    return ast::pick(c != 0, t.b, t.c);
}

@always_inline
pub(module) const fn width_mask(ty: u8, ptr: u32) u64 {
    return mask_of(type_bits(ty, ptr));
}

pub(module) const fn decided(b: &Body, t: Inst, c: u64) u32 {
    if t.op == O_BR {
        return side(t, c);
    }
    let m = width_mask(b.type_of(t.a), 8);
    let cv = c & m;
    for q in 0..t.aux as u32 {
        if (b.words[(t.b + q) as usize] & m) == cv {
            return b.switch_edge(t, q);
        }
    }
    return b.switch_edge(t, t.aux);
}
