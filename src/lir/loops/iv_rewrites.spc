// LIR standalone pointer-IV, down-counter, and wide-IV loop rewrites.
import lir::loops::core as *;
import lir::loops::vec_ops as *;
import lir::loops::transform as *;
import lir::ir as *;
import lir::verify as lv;
import ast::ast as ast;

const PIV_MAX: usize = 8;
const WIDE_MAX: usize = 4;
const PIV_MANY: u32 = NONE - 1;

const fn piv_within(inner: []u32, lparent: []u32, h: u32, x: u32) bool {
    if x as usize >= inner.len() {
        return false;
    }
    let mut l = inner[x as usize];
    while l != NONE {
        if l == h {
            return true;
        }
        l = lparent[l as usize];
    }
    return false;
}

fn piv_retarget_entry(b: &mut Body, e: u32, te: Inst, ee: u32, pre: u32) {
    let noargs: []Value = [];
    let to_pre = b.edge(pre, noargs);
    let ek = b.blocks[e as usize];
    let ti = (ek.start + ek.len - 1) as usize;
    if te.op == O_JMP {
        b.insts.index_mut(ti).a = to_pre;
    } else if ee == te.b {
        b.insts.index_mut(ti).b = to_pre;
    } else {
        b.insts.index_mut(ti).c = to_pre;
    }
}

fn piv_count_into(b: &Body, ni: usize, npar: usize, es: &mut Vector<u32>, cnt: &mut Vector<u32>) {
    fill(cnt, ni + npar, 0);
    for k in 0..b.blocks.len() {
        piv_count(b, k as u32, cnt, ni, npar, true, es);
    }
}

/// Reusable CFG predecessor and latch summary built once per body for pointer-IV and loop-latch passes.
pub(package) struct LoopLatches {
    into: Vector<u32>, // total incoming edge count per block
    psum: Vector<u32>, // wrapping sum of predecessor block ids (recovers unique pred when `into == 1`)
    latch: Vector<u32>, // unique back-edge source block per header, `NONE`, or `PIV_MANY`
    es: Vector<u32>,
    pblk: Vector<u32>,
    read: Vector<bool>,
    has_loops: bool,
}

extend LoopLatches {
    pub(package) const fn new() Self {
        return LoopLatches {};
    }

    fn build_into(self: &mut Self, b: &Body, inner: []u32, lparent: []u32) {
        let nb = b.blocks.len();
        self.has_loops = false;
        fill(&mut self.into, nb, 0);
        fill(&mut self.psum, nb, 0);
        fill(&mut self.latch, nb, NONE);
        for k in 0..nb {
            b.succ_edges(term(b, k as u32), &mut self.es);
            for e in 0..self.es.len() {
                let tg = b.edge_target(self.es[e]) as usize;
                self.into[tg] += 1;
                self.psum[tg] = self.psum[tg].wrapping_add(k as u32);
                if tg == k || piv_within(inner, lparent, tg as u32, k as u32) {
                    self.latch[tg] = ast::pick(self.latch[tg] == NONE, k as u32, PIV_MANY);
                    self.has_loops = true;
                }
            }
        }
    }
}

fn piv_apply_map(b: &mut Body, map: &Vector<Value>, ni: usize, npar: usize, skip: []u32, es: &mut Vector<u32>) {
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        for i in bk.start..bk.start + bk.len {
            if !skip.contains(&i) {
                let t = piv_mapped(b, b.insts[i as usize], map, ni, npar, es);
                b.insts[i as usize] = t;
            }
        }
    }
}

/// Convert counted-loop indexed addresses into stepped pointer IVs for targets with post-index
/// addressing (`Package.postinc`). Run on final loop shapes; caller rebuilds `b`.
pub(package) fn pointer_ivs(
    b: &mut Body,
    inner: []u32,
    lparent: []u32,
    map: &mut Vector<Value>,
    ll: &mut LoopLatches,
    cnt: &mut Vector<u32>,
) bool {
    let nb = b.blocks.len();
    ll.build_into(b, inner, lparent);
    if !ll.has_loops {
        return false;
    }
    let ni = b.insts.len();
    let npar = b.params.len();
    fill(map, ni + npar, NONE);
    piv_count_into(b, ni, npar, &mut ll.es, cnt);
    let mut any = false;
    for h in 0..nb as u32 {
        let u = ll.latch[h as usize];
        if ll.into[h as usize] == 2 && u != NONE && u != PIV_MANY && piv_loop(
            b,
            h,
            ll.psum[h as usize].wrapping_sub(u),
            u,
            ll.into[u as usize],
            map,
            ni,
            npar,
            cnt,
        ) {
            any = true;
        }
    }
    if any {
        let empty: []u32 = [];
        piv_apply_map(b, map, ni, npar, empty, &mut ll.es);
    }
    return any;
}

/// Rewrite single-step upward counters used only by their step and exit test to count down to 0
/// so the bound leaves live registers and the decrement sets exit flags directly.
pub(package) fn down_counts(b: &mut Body, inner: []u32, lparent: []u32, ll: &mut LoopLatches, cnt: &mut Vector<u32>) bool {
    let nb = b.blocks.len();
    ll.build_into(b, inner, lparent);
    if !ll.has_loops {
        return false;
    }
    let ni = b.insts.len();
    let npar = b.params.len();
    piv_count_into(b, ni, npar, &mut ll.es, cnt);
    let mut any = false;
    for h in 0..nb as u32 {
        let u = ll.latch[h as usize];
        if ll.into[h as usize] == 2 && u != NONE && u != PIV_MANY {
            let e = ll.psum[h as usize].wrapping_sub(u);
            let g = ast::pick(ll.into[e as usize] == 1, ll.psum[e as usize], NONE);
            if e != u && down_loop(b, h, e, g, u, cnt, ni) {
                any = true;
            }
        }
    }
    return any;
}

pub(module) const fn cf_ptr_addr(b: &Body, a0: Value, piv: Value, disp0: i64) (bool, i64) {
    let mut a = a0;
    let mut disp = disp0;
    for _ in 0..4u32 {
        if a == piv {
            return (true, disp);
        }
        if a == VNONE || (a & (VPARAM | VFLAG)) != 0 {
            return (false, 0);
        }
        let t = b.insts[a as usize];
        if t.op != O_PTRADD || t.b != VNONE {
            return (false, 0);
        }
        disp += t.c as i32;
        a = t.a;
    }
    return (a == piv, disp);
}

/// Rebase loop memory accesses after a constant `ptradd p, c` onto the bumped pointer so `p`
/// dies at the bump without a back-edge register copy.
pub(package) fn bump_loop_ptrs(
    b: &mut Body,
    ptr: u32,
    dpre: []u32,
    dpost: []u32,
    blk_of: []u32,
    ops_at: []u32,
    ops: []Value,
    ll: &LoopLatches,
) bool {
    if !ll.has_loops {
        return false;
    }
    let nb = b.blocks.len();
    let ni = b.insts.len();
    let mut any = false;
    let mut rws = Vector::<u32>::new();
    for h in 0..nb as u32 {
        let u = ll.latch[h as usize];
        if ll.into[h as usize] != 2 || u == NONE || u == PIV_MANY {
            continue;
        }
        let tu = term(b, u);
        let back = if tu.op == O_JMP && b.edge_target(tu.a) == h {
            tu.a
        } else if tu.op == O_BR && b.edge_target(tu.b) == h && b.edge_target(tu.c) != h {
            tu.b
        } else if tu.op == O_BR && b.edge_target(tu.c) == h && b.edge_target(tu.b) != h {
            tu.c
        } else {
            NONE
        };
        if back == NONE {
            continue;
        }
        let hb = b.blocks[h as usize];
        for q in 0..hb.param_len as u32 {
            if b.params[(hb.param_start + q) as usize] != T_PTR {
                continue;
            }
            let p = VPARAM | hb.param_start + q;
            let n = b.edge_arg(back, q);
            if n == VNONE || (n & (VPARAM | VFLAG)) != 0 || n as usize >= ni {
                continue;
            }
            let nt = b.insts[n as usize];
            if nt.op != O_PTRADD || nt.a != p || nt.b != VNONE {
                continue;
            }
            let step = (nt.c as i32) as i64;
            if step == 0 || step < -256 || step > 256 {
                continue;
            }
            let nbk = blk_of[n as usize];
            if dpre[nbk as usize] > dpre[u as usize] || dpost[u as usize] > dpost[nbk as usize] {
                continue;
            }
            rws.truncate(0);
            let mut ok = true;
            for i in 0..ni as u32 {
                if !ok {
                    break;
                }
                if i == n {
                    continue;
                }
                let mut uses_p = false;
                for ox in ops_at[i as usize]..ops_at[i as usize + 1] {
                    if ops[ox as usize] == p {
                        uses_p = true;
                        break;
                    }
                }
                if !uses_p {
                    continue;
                }
                let k = blk_of[i as usize];
                if k == nbk && i < n {
                    continue;
                }
                if k != nbk && dpre[k as usize] < dpre[nbk as usize] && dpost[k as usize] >= dpost[nbk as usize] {
                    continue;
                }
                let dom_by_n = k == nbk && i > n || k != nbk && dpre[nbk as usize] <= dpre[k as usize] && dpost[k as usize] <= dpost[nbk as usize];
                if !dom_by_n {
                    ok = false;
                    break;
                }
                let t = b.insts[i as usize];
                if t.op != O_LOAD && t.op != O_STORE || t.a != p || t.op == O_STORE && t.b == p {
                    ok = false;
                    break;
                }
                let old_off = (t.c as i32) as i64;
                let new_off = old_off - step;
                let fits = if ptr == 4 {
                    step > 0 && old_off >= step && new_off >= 0 && new_off <= 0x7FFFFFFF
                } else {
                    new_off >= -256 && new_off <= 255
                };
                if !fits {
                    ok = false;
                    break;
                }
                rws.push(i);
            }
            if ok && rws.len() != 0 {
                for r in 0..rws.len() {
                    let i = rws[r] as usize;
                    let new_off = (((b.insts[i].c as i32) as i64 - step) as i32) as u32;
                    b.insts[i].a = n;
                    b.insts[i].c = new_off;
                }
                any = true;
            }
        }
    }
    return any;
}
fn down_loop(b: &mut Body, h: u32, e: u32, g: u32, u: u32, cnt: &Vector<u32>, ni: usize) bool {
    let tu = term(b, u);
    let te = term(b, e);
    if tu.op != O_BR || tu.a == VNONE || (tu.a & (VPARAM | VFLAG)) != 0 || te.op != O_BR && te.op != O_JMP {
        return false;
    }
    let on_true = b.edge_target(tu.b) == h;
    if on_true == (b.edge_target(tu.c) == h) || cnt[tu.a as usize] != 1 {
        return false;
    }
    let back = ast::pick(on_true, tu.b, tu.c);
    let c = b.insts[tu.a as usize];
    if c.op != O_ICMP {
        return false;
    }
    let hb = b.blocks[h as usize];
    let mut cd = ast::pick(on_true, c.aux, opposite(c.aux));
    let mut q = stepped_param(b, hb, back, c.a);
    let (x, n) = if q != NONE {
        (c.a, c.b)
    } else {
        q = stepped_param(b, hb, back, c.b);
        cd = mirror(cd);
        (c.b, c.a)
    };
    let ty = b.type_of(x);
    if q == NONE || cd != C_ULT && cd != C_SLT && cd != C_NE || !is_int(ty) || ty == T_PTR || ty == T_I128 || cnt[ni + (hb.param_start + q) as usize] != 1 || cnt[x as usize] != 2 {
        return false;
    }
    let ee = if te.op == O_JMP {
        te.a
    } else {
        ast::pick(b.edge_target(te.b) == h, te.b, te.c)
    };
    let (gt, ge) = if te.op == O_BR {
        (te, ee)
    } else if g != NONE && term(b, g).op == O_BR {
        let t = term(b, g);
        (t, ast::pick(b.edge_target(t.b) == e, t.b, t.c))
    } else {
        (te, NONE)
    };
    let i0 = b.edge_arg(ee, q);
    let w = type_bits(ty, 8);
    let m = mask_of(w);
    let ki = int_bits(b, i0);
    let kn = int_bits(b, n);
    let mut below = ki.is_some() && kn.is_some() && (cd == C_NE && (ki.unwrap() & m) != (kn.unwrap() & m) || cd == C_ULT && (ki.unwrap() & m) < (kn.unwrap() & m) || cd == C_SLT && sign_extend(
        ki.unwrap(),
        w,
    ) < sign_extend(kn.unwrap(), w));
    let guarded = ge != NONE && b.edge_target(gt.b) != b.edge_target(gt.c) && gt.a != VNONE && (gt.a & (VPARAM | VFLAG)) == 0 && b.insts[gt.a as usize].op == O_ICMP;
    if !below && guarded {
        let gc = b.insts[gt.a as usize];
        let gcd = ast::pick(ge == gt.b, gc.aux, opposite(gc.aux));
        below = entry_below(b, cd, i0, n, gcd, gc.a, gc.b);
    }
    if !below {
        return false;
    }
    let one = ast::pick(
        b.insts[x as usize].a == (VPARAM | hb.param_start + q),
        b.insts[x as usize].b,
        b.insts[x as usize].a,
    );
    let mut args = Vector::<Value>::new();
    for a in 0..b.edge_nargs(ee) {
        args.push(b.edge_arg(ee, a));
    }
    let ek = b.blocks[e as usize];
    let ti = ek.start + ek.len - 1;
    let (ne, zero) = if ki == Some(0u64) && kn.is_none() {
        args[q as usize] = n;
        (b.edge(h, &args), i0)
    } else {
        let none: []u8 = [];
        let pre = b.add_block(none);
        push_count(b, e);
        b.begin(pre);
        let j0 = if kn.is_some() && ki.is_some() {
            piv_put(b, iconst(ty, kn.unwrap().wrapping_sub(ki.unwrap()) & m), ti)
        } else {
            piv_put(b, Inst { op: O_SUB, ty: ty, aux: 0, a: n, b: i0, c: VNONE }, ti)
        };
        let z = piv_put(b, iconst(ty, 0), ti);
        args[q as usize] = j0;
        let to_h = b.edge(h, &args);
        let _ = piv_put(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_h, b: 0, c: 0 }, ti);
        let noargs: []Value = [];
        (b.edge(pre, noargs), z)
    };
    if te.op == O_JMP {
        b.insts.index_mut(ti as usize).a = ne;
    } else if ee == te.b {
        b.insts.index_mut(ti as usize).b = ne;
    } else {
        b.insts.index_mut(ti as usize).c = ne;
    }
    b.insts[x as usize] = Inst { op: O_SUB, ty: ty, aux: 0, a: VPARAM | hb.param_start + q, b: one, c: VNONE };
    b.insts[tu.a as usize] = Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(on_true, C_NE, C_EQ), a: x, b: zero, c: VNONE };
    return true;
}

const fn stepped_param(b: &Body, hb: Block, back: u32, x: Value) u32 {
    if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || b.insts[x as usize].op != O_ADD {
        return NONE;
    }
    let t = b.insts[x as usize];
    let p = ast::pick(piv_param(hb, t.a), t.a, t.b);
    let k = ast::pick(p == t.a, t.b, t.a);
    if !piv_param(hb, p) || int_bits(b, k).is_none() || (int_bits(b, k).unwrap() & mask_of(type_bits(t.ty, 8))) != 1 {
        return NONE;
    }
    let q = (p & ~VPARAM) - hb.param_start;
    return ast::pick(b.edge_arg(back, q) == x, q, NONE);
}

const fn entry_below(b: &Body, cd: u16, i0: Value, n: Value, cd0: u16, l: Value, r: Value) bool {
    let (gc, v) = if l == n {
        (cd0, r)
    } else if r == n {
        (mirror(cd0), l)
    } else {
        return false;
    };
    let w = type_bits(b.type_of(n), 8);
    let m = mask_of(w);
    let kv = int_bits(b, v);
    let ki = int_bits(b, i0);
    let both = kv.is_some() && ki.is_some();
    let kv0 = kv.unwrap_or(0) & m;
    let ki0 = ki.unwrap_or(0) & m;
    let signed = gc == C_SGT && (v == i0 || both && sign_extend(kv0, w) >= sign_extend(ki0, w)) || gc == C_SGE && both && sign_extend(
        kv0,
        w,
    ) > sign_extend(ki0, w);
    let unsigned = gc == C_UGT && (v == i0 || both && kv0 >= ki0) || gc == C_UGE && both && kv0 > ki0 || gc == C_NE && both && kv0 == 0 && ki0 == 0;
    let differ = gc == C_NE && (v == i0 || both && kv0 == ki0);
    return cd == C_SLT && signed || cd == C_ULT && unsigned || cd == C_NE && (signed || unsigned || differ);
}

/// Carry 32-bit loop counters extended to 64 bits across loop edges on targets whose 32-bit ops
/// zero-extend (`Package.wide_ivs`), eliminating per-iteration address zero-extensions.
pub(package) fn wide_ivs(b: &mut Body, inner: []u32, lparent: []u32, map: &mut Vector<Value>, ll: &mut LoopLatches) bool {
    let nb = b.blocks.len();
    ll.build_into(b, inner, lparent);
    if !ll.has_loops {
        return false;
    }
    let ni = b.insts.len();
    let npar = b.params.len();
    fill(&mut ll.pblk, npar, NONE);
    for h in 0..nb {
        let hb = b.blocks[h];
        for q in hb.param_start..hb.param_start + hb.param_len as u32 {
            ll.pblk[q as usize] = h as u32;
        }
    }
    fill(&mut ll.read, npar, false);
    let mut any_read = false;
    for k in 0..nb {
        let bk = b.blocks[k];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if t.op != O_ZEXT || t.ty != T_I64 || (t.a & VPARAM) == 0 || (t.a & VFLAG) != 0 || t.a == VNONE || b.params[(t.a & ~VPARAM) as usize] != T_I32 {
                continue;
            }
            let q = t.a & ~VPARAM;
            let h = ll.pblk[q as usize];
            if h != NONE && (h == k as u32 || piv_within(inner, lparent, h, k as u32)) {
                ll.read[q as usize] = true;
                any_read = true;
            }
        }
    }
    if !any_read {
        return false;
    }
    fill(map, ni + npar, NONE);
    let mut touched = Vector::<bool>::new();
    touched.resize_default(nb);
    let mut skip = Vector::<u32>::new();
    let mut any = false;
    for h in 0..nb as u32 {
        let u = ll.latch[h as usize];
        if ll.into[h as usize] != 2 || u == NONE || u == PIV_MANY {
            continue;
        }
        let e = ll.psum[h as usize].wrapping_sub(u);
        if e == u || touched[h as usize] || touched[u as usize] || touched[e as usize] {
            continue;
        }
        if wide_loop(b, h, e, u, &ll.read, map, ni, &mut skip) {
            touched[h as usize] = true;
            touched[u as usize] = true;
            touched[e as usize] = true;
            any = true;
        }
    }
    if !any {
        return false;
    }
    piv_apply_map(b, map, ni, npar, skip[0..skip.len()], &mut ll.es);
    return true;
}

fn wide_loop(
    b: &mut Body,
    h: u32,
    e: u32,
    u: u32,
    read: &Vector<bool>,
    map: &mut Vector<Value>,
    ni: usize,
    skip: &mut Vector<u32>,
) bool {
    let te = term(b, e);
    let tu = term(b, u);
    if te.op != O_JMP && te.op != O_BR || tu.op != O_JMP && tu.op != O_BR {
        return false;
    }
    let back = if tu.op == O_JMP {
        tu.a
    } else {
        ast::pick(b.edge_target(tu.b) == h, tu.b, tu.c)
    };
    let ee = if te.op == O_JMP {
        te.a
    } else {
        ast::pick(b.edge_target(te.b) == h, te.b, te.c)
    };
    if b.edge_target(back) != h || b.edge_target(ee) != h || tu.op == O_BR && b.edge_target(tu.b) == b.edge_target(tu.c) || te.op == O_BR && b.edge_target(
        te.b,
    ) == b.edge_target(te.c) {
        return false;
    }
    let hb = b.blocks[h as usize];
    let mut qs = StaticVector::<u32, WIDE_MAX>::new();
    for q in 0..hb.param_len as u32 {
        let x = b.edge_arg(back, q);
        if read[(hb.param_start + q) as usize] && x != VNONE && (x & (VPARAM | VFLAG)) == 0 && x as usize < ni && qs.len() < WIDE_MAX {
            qs.push(q);
        }
    }
    if qs.len() == 0 {
        return false;
    }
    let none: []u8 = [];
    let mut args = Vector::<Value>::new();
    let at = hb.start;
    let pre = b.add_block(none);
    push_count(b, e);
    b.begin(pre);
    for a in 0..b.edge_nargs(ee) {
        args.push(b.edge_arg(ee, a));
    }
    for g in 0..qs.len() {
        let q = qs[g];
        let x = args[q as usize];
        args[q as usize] = if int_bits(b, x).is_some() {
            piv_put(b, iconst(T_I64, int_bits(b, x).unwrap() & 0xFFFFFFFF), at)
        } else {
            piv_put(b, Inst { op: O_ZEXT, ty: T_I64, aux: 0, a: x, b: VNONE, c: VNONE }, at)
        };
    }
    let to_h = b.edge(h, &args);
    let _ = piv_put(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_h, b: 0, c: 0 }, at);
    piv_retarget_entry(b, e, te, ee, pre);
    for g in 0..qs.len() {
        let p = hb.param_start + qs[g];
        b.params[p as usize] = T_I64;
    }
    wide_block(b, h, h, u, back, &qs, map, ni, skip, true);
    if u != h {
        wide_block(b, u, h, u, back, &qs, map, ni, skip, false);
    }
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        for i in bk.start..bk.start + bk.len {
            let t = b.insts[i as usize];
            if i as usize < ni && t.op == O_ZEXT && t.ty == T_I64 && wide_param(hb, &qs, t.a) {
                map[i as usize] = t.a;
            }
        }
    }
    return true;
}

const fn wide_param(hb: Block, qs: &StaticVector<u32, WIDE_MAX>, v: Value) bool {
    if v == VNONE || (v & VFLAG) != 0 || (v & VPARAM) == 0 {
        return false;
    }
    for g in 0..qs.len() {
        if v == (VPARAM | hb.param_start + qs[g]) {
            return true;
        }
    }
    return false;
}

fn wide_block(
    b: &mut Body,
    k: u32,
    h: u32,
    u: u32,
    back: u32,
    qs: &StaticVector<u32, WIDE_MAX>,
    map: &mut Vector<Value>,
    ni: usize,
    skip: &mut Vector<u32>,
    head: bool,
) {
    let kb = b.blocks[k as usize];
    let hb = b.blocks[h as usize];
    b.begin(k);
    if head {
        for g in 0..qs.len() {
            let p = VPARAM | hb.param_start + qs[g];
            let tq = piv_put(b, Inst { op: O_TRUNC, ty: T_I32, aux: 0, a: p, b: VNONE, c: VNONE }, kb.start);
            skip.push(tq);
            map[ni + (p & ~VPARAM) as usize] = tq;
        }
    }
    for i in kb.start..kb.start + kb.len {
        let t = b.insts[i as usize];
        if t.op == O_ZEXT && t.ty == T_I64 && wide_param(hb, qs, t.a) {
            map[i as usize] = t.a;
            continue;
        }
        if i + 1 < kb.start + kb.len || k != u {
            map[i as usize] = piv_put(b, t, i);
            continue;
        }
        let mut args = Vector::<Value>::new();
        for a in 0..b.edge_nargs(back) {
            args.push(b.edge_arg(back, a));
        }
        for g in 0..qs.len() {
            let q = qs[g];
            args[q as usize] = piv_put(
                b,
                Inst { op: O_ZEXT, ty: T_I64, aux: 0, a: args[q as usize], b: VNONE, c: VNONE },
                i,
            );
        }
        let nb = b.edge(h, &args);
        let mut tt = t;
        if t.op == O_JMP {
            tt.a = nb;
        } else if back == t.b {
            tt.b = nb;
        } else {
            tt.c = nb;
        }
        map[i as usize] = piv_put(b, tt, i);
    }
}

fn piv_count(b: &Body, k: u32, cnt: &mut Vector<u32>, ni: usize, npar: usize, up: bool, es: &mut Vector<u32>) {
    let bk = b.blocks[k as usize];
    for i in bk.start..bk.start + bk.len {
        lv::uses_edges(b, b.insts[i as usize], es);
        for q in 0..es.len() {
            let v = es[q];
            if v == VNONE || (v & VFLAG) != 0 {
                continue;
            }
            let x = if (v & VPARAM) != 0 {
                ni + (v & ~VPARAM) as usize
            } else {
                v as usize
            };
            if (v & VPARAM) != 0 && (v & ~VPARAM) as usize >= npar || (v & VPARAM) == 0 && x >= ni {
                continue;
            }
            cnt[x] = if up {
                cnt[x] + 1
            } else {
                cnt[x] - 1
            };
        }
    }
}

// Candidate pointer induction variable group `(base + iv * scale)` collected by `piv_loop`.
struct Piv {
    base: Value,
    q: u32, // header parameter slot of the integer counter `iv`
    scale: u16,
    k: i64, // constant counter step per iteration
    bias: i64, // last observed load/store byte offset for adjacent-pair coalescing
    size: u32, // last observed access byte width
    n: u32, // count of memory accesses sharing this `(base, q, scale)` group
}

// Strength-reduces scaled base+index addressing (`O_PTRADD(base, iv, scale)`) in a tight loop into
// pointer induction variables stepped by `k * scale`, optionally converting the exit comparison to
// a pointer bound when `iv` has no remaining uses. Soundness: checks in-bounds slot safety via `piv_in_slot`.
fn piv_loop(
    b: &mut Body,
    h: u32,
    e: u32,
    u: u32,
    into_u: u32,
    map: &mut Vector<Value>,
    ni: usize,
    npar: usize,
    cnt: &mut Vector<u32>,
) bool {
    let th = term(b, h);
    let te = term(b, e);
    let tu = term(b, u);
    let single = u == h;
    if te.op != O_JMP && te.op != O_BR || tu.op != O_BR && (single || tu.op != O_JMP) {
        return false;
    }
    let back = if tu.op == O_JMP || b.edge_target(tu.b) == h {
        ast::pick(tu.op == O_JMP, tu.a, tu.b)
    } else {
        tu.c
    };
    let out = if tu.op == O_JMP {
        NONE
    } else if back == tu.b {
        tu.c
    } else {
        tu.b
    };
    if b.edge_target(back) != h || out != NONE && b.edge_target(out) == h {
        return false;
    }
    let hb = b.blocks[h as usize];
    let ub = b.blocks[u as usize];
    let mut es = Vector::<u32>::new();
    let mut ps = StaticVector::<Piv, PIV_MAX>::new();
    let mut scan_blk = h;
    let mut sb = hb;
    let mut of = Vector::<u32>::new();
    of.resize_default(sb.len as usize);
    for i in sb.start..sb.start + sb.len {
        of[(i - sb.start) as usize] = NONE;
        let t = b.insts[i as usize];
        if t.op != O_PTRADD || !piv_param(hb, t.b) || t.a == VNONE || piv_param(hb, t.a) || piv_inst(hb, t.a) {
            continue;
        }
        let q = (t.b & ~VPARAM) - hb.param_start;
        let k = counter_step(b, h, back, q, single);
        if k == 0 {
            continue;
        }
        let mut g = NONE;
        for x in 0..ps.len() {
            if ps[x].base == t.a && ps[x].q == q && ps[x].scale == (t.aux & PTR_SCALE) {
                g = x as u32;
            }
        }
        if g == NONE && ps.len() < PIV_MAX {
            g = ps.len() as u32;
            ps.push(Piv { base: t.a, q: q, scale: t.aux & PTR_SCALE, k: k, bias: 0, size: 0, n: 0 });
        }
        of[(i - sb.start) as usize] = g;
    }
    let mut in_u = false;
    if ps.len() == 0 && !single && into_u == 1 && ub.param_len == 0 && th.op == O_BR && (b.edge_target(th.b) == u && b.edge_target(
        th.c,
    ) != h && b.edge_target(th.c) != u || b.edge_target(th.c) == u && b.edge_target(th.b) != h && b.edge_target(th.b) != u) {
        in_u = true;
        scan_blk = u;
        sb = ub;
        of.truncate(0);
        of.resize_default(sb.len as usize);
        for i in sb.start..sb.start + sb.len {
            of[(i - sb.start) as usize] = NONE;
            let t = b.insts[i as usize];
            if t.op != O_PTRADD || !piv_param(hb, t.b) || t.a == VNONE || piv_param(hb, t.a) || piv_inst(hb, t.a) || piv_inst(
                ub,
                t.a,
            ) {
                continue;
            }
            let q = (t.b & ~VPARAM) - hb.param_start;
            let k = counter_step(b, h, back, q, false);
            if k == 0 {
                continue;
            }
            let mut g = NONE;
            for x in 0..ps.len() {
                if ps[x].base == t.a && ps[x].q == q && ps[x].scale == (t.aux & PTR_SCALE) {
                    g = x as u32;
                }
            }
            if g == NONE && ps.len() < PIV_MAX {
                g = ps.len() as u32;
                ps.push(Piv { base: t.a, q: q, scale: t.aux & PTR_SCALE, k: k, bias: 0, size: 0, n: 0 });
            }
            of[(i - sb.start) as usize] = g;
        }
    }
    let _ = scan_blk;
    let mut pend = StaticVector::<u32, PIV_MAX>::new();
    for _ in 0..ps.len() {
        pend.push(NONE);
    }
    for i in sb.start..sb.start + sb.len {
        let t = b.insts[i as usize];
        if t.op != O_LOAD && t.op != O_STORE || !piv_inst(sb, t.a) || of[(t.a - sb.start) as usize] == NONE {
            continue;
        }
        let g = of[(t.a - sb.start) as usize] as usize;
        let size = type_bytes(
            if t.op == O_LOAD {
                t.ty
            } else {
                b.type_of(t.b)
            },
            8,
        );
        let off = (b.insts[t.a as usize].c as i32) as i64 + (t.c as i32) as i64;
        let pv = pend[g];
        if pv != NONE && pv + 1 == i && b.insts[pv as usize].op == t.op && ps[g].size == size && ps[g].bias + size as i64 == off && (size == 4 || size == 8 || size == 16) {
            pend[g] = NONE;
        } else {
            ps[g].bias = off;
            ps[g].size = size;
            pend[g] = i;
        }
        ps[g].n += 1;
    }
    let mut first = NONE;
    for x in 0..ps.len() {
        if first == NONE && ps[x].n != 0 {
            first = x as u32;
        }
    }
    let mut test = VNONE;
    let mut bound = VNONE;
    let mut tq = NONE;
    if first != NONE && (single || in_u) {
        let f = ps[first as usize];
        let c = VPARAM | hb.param_start + f.q;
        let n = b.edge_arg(back, f.q);
        if f.k > 0 && f.scale > 0 && piv_inst(hb, th.a) && b.insts[th.a as usize].op == O_ICMP {
            let ct = b.insts[th.a as usize];
            let cmp_v = ast::pick(single, n, c);
            let other = if ct.a == cmp_v {
                ct.b
            } else if ct.b == cmp_v {
                ct.a
            } else {
                VNONE
            };
            let pred = ct.aux == C_EQ || ct.aux == C_NE || ct.aux >= C_ULT && ct.aux <= C_UGE;
            if pred && other != VNONE && other != cmp_v && (other & VFLAG) == 0 && !piv_inst(hb, other) && !piv_param(
                hb,
                other,
            ) && (!in_u || !piv_inst(ub, other)) {
                let mut mc: u32 = if single {
                    1
                } else {
                    2
                };
                for i in sb.start..sb.start + sb.len {
                    let g = of[(i - sb.start) as usize];
                    mc += (g != NONE && ps[g as usize].q == f.q) as u32;
                }
                let (uc, un, ut) = piv_uses(cnt, ni, npar, c, n, th.a);
                let un_want: u32 = ast::pick(single, 2, 1);
                if uc == mc && un == un_want && ut == 1 {
                    test = th.a;
                    bound = other;
                    tq = f.q;
                }
            }
        }
    }
    let ee = if te.op == O_JMP {
        te.a
    } else if b.edge_target(te.b) == h {
        te.b
    } else {
        te.c
    };
    if test != VNONE {
        let f = ps[first as usize];
        if !piv_in_slot(b, f, bound) || !piv_in_slot(b, f, b.edge_arg(ee, f.q)) {
            test = VNONE;
            tq = NONE;
        }
    }
    let mut used = StaticVector::<u32, PIV_MAX>::new();
    let mut np: u32 = 0;
    for x in 0..ps.len() {
        let step_b = ps[x].k * ps[x].scale as i64;
        let scaled_ok = ps[x].scale == ps[x].size && (ps[x].scale == 1 || ps[x].scale == 2 || ps[x].scale == 4 || ps[x].scale == 8);
        let post_idx_ok = ps[x].n == 1 && ps[x].bias == 0 && !scaled_ok && step_b != 0 && step_b >= -256 && step_b <= 255 && np < 4;
        let vec_no_scale = ps[x].n == 1 && ps[x].size == 16 && ps[x].scale != 16;
        if (ps[x].n >= 2 || ps[x].q == tq || vec_no_scale || post_idx_ok) && piv_in_slot(
            b,
            ps[x],
            b.edge_arg(ee, ps[x].q),
        ) {
            used.push(np);
            np += 1;
        } else {
            used.push(NONE);
        }
    }
    if np == 0 {
        return false;
    }
    piv_count(b, h, cnt, ni, npar, false, &mut es);
    piv_count(b, e, cnt, ni, npar, false, &mut es);
    if !single {
        piv_count(b, u, cnt, ni, npar, false, &mut es);
    }
    let last = hb.start + hb.len - 1;
    let none: []u8 = [];
    let pre = b.add_block(none);
    push_count(b, e);
    b.begin(pre);
    let mut args = Vector::<Value>::new();
    for q in 0..b.edge_nargs(ee) {
        args.push(b.edge_arg(ee, q));
    }
    for x in 0..ps.len() {
        if used[x] != NONE {
            let p = ps[x];
            let v = piv_at(b, p, b.edge_arg(ee, p.q), hb.start);
            args.push(v);
        }
    }
    let end = if test != VNONE {
        piv_at(b, ps[first as usize], bound, test)
    } else {
        VNONE
    };
    let to_h = b.edge(h, &args);
    let _ = piv_put(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_h, b: 0, c: 0 }, last);
    piv_retarget_entry(b, e, te, ee, pre);
    let start = b.params.len() as u32;
    for q in 0..hb.param_len as u32 {
        let pt = b.params[(hb.param_start + q) as usize];
        b.params.push(pt);
    }
    for _ in 0..np {
        b.params.push(T_PTR);
    }
    for q in 0..hb.param_len as u32 {
        map[ni + (hb.param_start + q) as usize] = VPARAM | start + q;
    }
    let p0 = start + hb.param_len as u32;
    b.blocks.index_mut(h as usize).param_start = start;
    b.blocks.index_mut(h as usize).param_len = hb.param_len + np as u16;
    if in_u {
        b.begin(h);
        for i in hb.start..last {
            if i == test {
                continue;
            }
            let t = piv_mapped(b, b.insts[i as usize], map, ni, npar, &mut es);
            map[i as usize] = piv_put(b, t, i);
        }
        let mut tt = piv_mapped(b, th, map, ni, npar, &mut es);
        if test != VNONE {
            let ct = b.insts[test as usize];
            let pf = VPARAM | p0 + used[first as usize];
            let c_old = VPARAM | hb.param_start + tq;
            let (x, y) = if ct.a == c_old {
                (pf, end)
            } else {
                (end, pf)
            };
            tt.a = piv_put(b, Inst { op: O_ICMP, ty: ct.ty, aux: ct.aux, a: x, b: y, c: VNONE }, test);
        }
        let _ = piv_put(b, tt, last);
        let ulast = ub.start + ub.len - 1;
        b.begin(u);
        for i in ub.start..ulast {
            let s = b.insts[i as usize];
            let g = of[(i - ub.start) as usize];
            let mut t = if g != NONE && used[g as usize] != NONE {
                let off = (s.c as i32) as i64 - ps[g as usize].bias;
                Inst {
                    op: O_PTRADD,
                    ty: T_PTR,
                    aux: 0,
                    a: VPARAM | p0 + used[g as usize],
                    b: VNONE,
                    c: (off as i32) as u32,
                }
            } else {
                piv_mapped(b, s, map, ni, npar, &mut es)
            };
            if (s.op == O_LOAD || s.op == O_STORE) && piv_inst(ub, s.a) {
                let ga = of[(s.a - ub.start) as usize];
                if ga != NONE && used[ga as usize] != NONE {
                    let off = (b.insts[s.a as usize].c as i32) as i64 - ps[ga as usize].bias + (s.c as i32) as i64;
                    if off >= -0x80000000 && off <= 0x7FFFFFFF {
                        t.a = VPARAM | p0 + used[ga as usize];
                        t.c = (off as i32) as u32;
                    }
                }
            }
            map[i as usize] = piv_put(b, t, i);
        }
        let mut steps = Vector::<Value>::new();
        for x in 0..ps.len() {
            if used[x] != NONE {
                let step = (ps[x].k * ps[x].scale as i64) as i32;
                steps.push(
                    piv_put(
                        b,
                        Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: VPARAM | p0 + used[x], b: VNONE, c: step as u32 },
                        ulast,
                    ),
                );
            }
        }
        args.truncate(0);
        for q in 0..b.edge_nargs(back) {
            args.push(piv_map(b.edge_arg(back, q), map, ni, npar));
        }
        args.extend_from_slice(&steps);
        let nback = b.edge(h, &args);
        let mut ut = piv_mapped(b, tu, map, ni, npar, &mut es);
        if ut.op == O_JMP {
            ut.a = nback;
        } else if back == tu.b {
            ut.b = nback;
        } else {
            ut.c = nback;
        }
        let _ = piv_put(b, ut, ulast);
        piv_count(b, h, cnt, ni, npar, true, &mut es);
        piv_count(b, e, cnt, ni, npar, true, &mut es);
        piv_count(b, u, cnt, ni, npar, true, &mut es);
        piv_count(b, pre, cnt, ni, npar, true, &mut es);
        return true;
    }
    b.begin(h);
    for i in hb.start..last {
        if i == test {
            continue;
        }
        let s = b.insts[i as usize];
        let g = of[(i - hb.start) as usize];
        let mut t = if g != NONE && used[g as usize] != NONE {
            let off = (s.c as i32) as i64 - ps[g as usize].bias;
            Inst {
                op: O_PTRADD,
                ty: T_PTR,
                aux: 0,
                a: VPARAM | p0 + used[g as usize],
                b: VNONE,
                c: (off as i32) as u32,
            }
        } else {
            piv_mapped(b, s, map, ni, npar, &mut es)
        };
        if (s.op == O_LOAD || s.op == O_STORE) && piv_inst(hb, s.a) {
            let ga = of[(s.a - hb.start) as usize];
            if ga != NONE && used[ga as usize] != NONE {
                let off = (b.insts[s.a as usize].c as i32) as i64 - ps[ga as usize].bias + (s.c as i32) as i64;
                if off >= -0x80000000 && off <= 0x7FFFFFFF {
                    t.a = VPARAM | p0 + used[ga as usize];
                    t.c = (off as i32) as u32;
                }
            }
        }
        map[i as usize] = piv_put(b, t, i);
    }
    let mut steps = Vector::<Value>::new();
    for x in 0..ps.len() {
        if used[x] != NONE {
            let step = (ps[x].k * ps[x].scale as i64) as i32;
            steps.push(
                piv_put(
                    b,
                    Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: VPARAM | p0 + used[x], b: VNONE, c: step as u32 },
                    last,
                ),
            );
        }
    }
    args.truncate(0);
    for q in 0..b.edge_nargs(back) {
        args.push(piv_map(b.edge_arg(back, q), map, ni, npar));
    }
    args.extend_from_slice(&steps);
    let nback = b.edge(h, &args);
    if !single {
        let tt = piv_mapped(b, th, map, ni, npar, &mut es);
        let _ = piv_put(b, tt, last);
        let uk = b.blocks[u as usize];
        let ui = (uk.start + uk.len - 1) as usize;
        if tu.op == O_JMP {
            b.insts.index_mut(ui).a = nback;
        } else if back == tu.b {
            b.insts.index_mut(ui).b = nback;
        } else {
            b.insts.index_mut(ui).c = nback;
        }
        piv_count(b, h, cnt, ni, npar, true, &mut es);
        piv_count(b, e, cnt, ni, npar, true, &mut es);
        piv_count(b, u, cnt, ni, npar, true, &mut es);
        piv_count(b, pre, cnt, ni, npar, true, &mut es);
        return true;
    }
    args.truncate(0);
    for q in 0..b.edge_nargs(out) {
        args.push(piv_map(b.edge_arg(out, q), map, ni, npar));
    }
    let nout = b.edge(b.edge_target(out), &args);
    let mut tt = th;
    tt.a = if test != VNONE {
        let ct = b.insts[test as usize];
        let sf = steps[used[first as usize] as usize];
        let (x, y) = if ct.a == b.edge_arg(back, tq) {
            (sf, end)
        } else {
            (end, sf)
        };
        piv_put(b, Inst { op: O_ICMP, ty: ct.ty, aux: ct.aux, a: x, b: y, c: VNONE }, test)
    } else {
        piv_map(th.a, map, ni, npar)
    };
    if back == th.b {
        tt.b = nback;
        tt.c = nout;
    } else {
        tt.b = nout;
        tt.c = nback;
    }
    let _ = piv_put(b, tt, last);
    piv_count(b, h, cnt, ni, npar, true, &mut es);
    piv_count(b, e, cnt, ni, npar, true, &mut es);
    piv_count(b, pre, cnt, ni, npar, true, &mut es);
    return true;
}

const fn piv_in_slot(b: &Body, p: Piv, x: Value) bool {
    if x == VNONE || (x & (VPARAM | VFLAG)) != 0 || b.insts[x as usize].op != O_ICONST {
        return true;
    }
    let k = raw_const(b, x) as i64;
    if k <= -0x80000000 || k >= 0x80000000 {
        return true;
    }
    let mut off = k * p.scale as i64 + p.bias;
    let mut v = p.base;
    for _ in 0..b.insts.len() {
        if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_PTRADD || b.insts[v as usize].b != VNONE {
            break;
        }
        off += b.insts[v as usize].c as i32;
        v = b.insts[v as usize].a;
    }
    if v == VNONE || (v & VFLAG) != 0 {
        return true;
    }
    if (v & VPARAM) != 0 {
        let ep = entry_param(b, v);
        if ep == NONE {
            return true;
        }
        let mut sz: i64 = 0;
        if ep as usize < b.refs.len() {
            sz = b.refs[ep as usize] & REF_BYTES;
        }
        if sz == 0 && b.sig != NONE && ep < b.pool[b.sig as usize] {
            let pt = b.pool[(b.sig + 3 + ep) as usize];
            if (pt & AGG) != 0 {
                sz = b.pool[(pt & ~AGG) as usize];
            }
        }
        return sz == 0 || off >= 0 && off <= sz;
    }
    if b.insts[v as usize].op != O_SLOTADDR {
        return true;
    }
    return off >= 0 && off <= b.slots[b.insts[v as usize].a as usize].size as i64;
}

fn piv_at(b: &mut Body, p: Piv, x: Value, from: u32) Value {
    if x != VNONE && (x & (VPARAM | VFLAG)) == 0 && b.insts[x as usize].op == O_ICONST {
        let k = raw_const(b, x) as i64;
        if k > -0x80000000 && k < 0x80000000 {
            let off = k * p.scale as i64 + p.bias;
            if off == 0 {
                return p.base;
            }
            if off >= -0x80000000 && off <= 0x7FFFFFFF {
                return piv_put(
                    b,
                    Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: p.base, b: VNONE, c: (off as i32) as u32 },
                    from,
                );
            }
        }
    }
    return piv_put(b, Inst { op: O_PTRADD, ty: T_PTR, aux: p.scale, a: p.base, b: x, c: (p.bias as i32) as u32 }, from);
}

const fn piv_param(hb: Block, v: Value) bool {
    return v != VNONE && (v & VFLAG) == 0 && (v & VPARAM) != 0 && (v & ~VPARAM) >= hb.param_start && (v & ~VPARAM) < hb.param_start + hb.param_len as u32;
}

const fn piv_inst(hb: Block, v: Value) bool {
    return v != VNONE && (v & (VPARAM | VFLAG)) == 0 && v >= hb.start && v < hb.start + hb.len;
}

fn piv_put(b: &mut Body, t: Inst, from: u32) Value {
    let v = b.push_at(t, from);
    let k = b.current();
    b.blocks.index_mut(k as usize).len += 1;
    return v;
}

/// Normalize pointer-stepping loops (`while p < end` / `p != end`) into integer-counted form
/// so vectorization and final-value replacement apply; [`pointer_ivs`] restores pointer stepping
/// for loops that remain scalar.
pub(package) fn pointer_counts(b: &mut Body, ptr: u32, pa: []u32, ps: []u32, map: &mut Vector<Value>) bool {
    let mut any = false;
    for h in 1..b.blocks.len() as u32 {
        if pc_in(pa, h) == 2 && pc_loop(b, h, ptr, pa, ps, map) {
            any = true;
        }
    }
    return any;
}

const fn pc_in(pa: []u32, k: u32) u32 {
    return if k as usize + 1 < pa.len() {
        pa[k as usize + 1] - pa[k as usize]
    } else {
        0
    };
}

const fn pc_first(pa: []u32, ps: []u32, k: u32) u32 {
    return ps[pa[k as usize] as usize];
}

const fn pc_last(pa: []u32, ps: []u32, k: u32) u32 {
    return ps[pa[k as usize + 1] as usize - 1];
}

const fn pc_body(b: &Body, h: u32, s: u32, pa: []u32, ps: []u32) (u32, u32) {
    if s == h || pc_in(pa, s) != 1 {
        return (NONE, NONE);
    }
    if pc_first(pa, ps, h) == s || pc_last(pa, ps, h) == s {
        return (s, s);
    }
    let ts = term(b, s);
    if ts.op != O_BR {
        return (NONE, NONE);
    }
    for side in 0..2u32 {
        let t = b.edge_target(ast::pick(side == 0, ts.b, ts.c));
        let o = b.edge_target(ast::pick(side == 0, ts.c, ts.b));
        let tt = term(b, t);
        let back = pc_first(pa, ps, h) == t || pc_last(pa, ps, h) == t;
        if t != h && t != s && o != h && o != s && o != t && pc_in(pa, t) == 1 && back && tt.op == O_JMP && b.edge_target(
            tt.a,
        ) == h {
            return (s, t);
        }
    }
    return (NONE, NONE);
}

// Canonicalizes a pointer-compared loop (`while p < end` / `while p != end`) into an integer-counted
// loop (`0..n`) with indexed `O_PTRADD` accesses so downstream loop optimizations (BCE, vectorization,
// unrolling) observe a standard zero-based integer counter.
fn pc_loop(b: &mut Body, h: u32, ptr: u32, pa: []u32, ps: []u32, map: &mut Vector<Value>) bool {
    let hb = b.blocks[h as usize];
    let th = term(b, h);
    if hb.len != 2 || th.op != O_BR || th.a != hb.start || b.insts[th.a as usize].op != O_ICMP {
        return false;
    }
    let (sb, sc) = (b.edge_target(th.b), b.edge_target(th.c));
    if sb == sc {
        return false;
    }
    let (u0, l0) = pc_body(b, h, sb, pa, ps);
    let (u, lat) = if u0 != NONE {
        (u0, l0)
    } else {
        pc_body(b, h, sc, pa, ps)
    };
    if u == NONE {
        return false;
    }
    let x = ast::pick(u == sb, sc, sb);
    let e = ast::pick(pc_first(pa, ps, h) == lat, pc_last(pa, ps, h), pc_first(pa, ps, h));
    if x == h || x == lat || e == lat || e == h || e == u {
        return false;
    }
    let ub = b.blocks[u as usize];
    let lb = b.blocks[lat as usize];
    let tu = term(b, u);
    let back = if lat == u {
        pc_edge(b, tu, h, u)
    } else {
        term(b, lat).a
    };
    let te = term(b, e);
    let ee = pc_edge(b, te, h, h);
    if back == NONE || ee == NONE {
        return false;
    }
    let ct = b.insts[th.a as usize];
    let p = if pc_ptr(b, hb, ub, lb, back, ct.a) {
        ct.a
    } else if pc_ptr(b, hb, ub, lb, back, ct.b) {
        ct.b
    } else {
        VNONE
    };
    if p == VNONE {
        return false;
    }
    let mut rel = ast::pick(p == ct.a, ct.aux, mirror(ct.aux));
    if sb != u {
        rel = opposite(rel);
    }
    let q = (p & ~VPARAM) - hb.param_start;
    let ks = pc_step(b, ub, lb, p, b.edge_arg(back, q));
    let down = ks < 0;
    let k = ast::pick(down, 0i64 - ks, ks);
    let ne = rel == C_NE;
    if !ne && rel != ast::pick(down, C_UGT, C_ULT) {
        return false;
    }
    let end = ast::pick(p == ct.a, ct.b, ct.a);
    let inside = piv_param(hb, end) || piv_param(ub, end) || piv_param(lb, end) || piv_inst(hb, end) || piv_inst(
        ub,
        end,
    ) || piv_inst(lb, end);
    if end == VNONE || (end & VFLAG) != 0 || inside {
        return false;
    }
    let p0 = b.edge_arg(ee, q);
    let cty = ast::pick(ptr == 8, T_I64, T_I32);
    let (hi, lo) = if down {
        (p0, end)
    } else {
        (end, p0)
    };
    let et = if (hi & (VPARAM | VFLAG)) == 0 {
        b.insts[hi as usize]
    } else {
        th
    };
    let direct = et.op == O_PTRADD && et.a == lo && et.b != VNONE && (et.aux & PTR_SCALE) as i64 == k && et.c == 0 && (et.aux & PTR_INBOUNDS) != 0 && b.type_of(
        et.b,
    ) == cty;
    if !direct && ne && k != 1 {
        return false;
    }
    let ni = b.insts.len();
    let npar = b.params.len();
    let none: []u8 = [];
    let pre = b.add_block(none);
    push_count(b, e);
    b.begin(pre);
    let zero = piv_put(b, iconst(cty, 0), th.a);
    let cnt = if direct {
        et.b
    } else {
        let near = et.op == O_PTRADD && et.a == lo && (et.aux & PTR_INBOUNDS) != 0 && (et.b == VNONE || b.type_of(et.b) == cty);
        let d = if near {
            let off = piv_put(b, iconst(cty, ((et.c as i32) as i64) as u64), th.a);
            if et.b == VNONE {
                off
            } else {
                let sv = piv_put(b, iconst(cty, et.aux & PTR_SCALE), th.a);
                let m = piv_put(b, Inst { op: O_MUL, ty: cty, aux: 0, a: et.b, b: sv, c: 0 }, th.a);
                piv_put(b, Inst { op: O_ADD, ty: cty, aux: 0, a: m, b: off, c: 0 }, th.a)
            }
        } else {
            let pe = piv_put(b, Inst { op: O_PTRTOINT, ty: cty, aux: 0, a: hi, b: VNONE, c: VNONE }, th.a);
            let ps = piv_put(b, Inst { op: O_PTRTOINT, ty: cty, aux: 0, a: lo, b: VNONE, c: VNONE }, th.a);
            piv_put(b, Inst { op: O_SUB, ty: cty, aux: 0, a: pe, b: ps, c: 0 }, th.a)
        };
        if k == 1 {
            d
        } else {
            let kv = piv_put(b, iconst(cty, k as u64), th.a);
            let qu = piv_put(b, Inst { op: O_UDIV, ty: cty, aux: 0, a: d, b: kv, c: 0 }, th.a);
            let re = piv_put(b, Inst { op: O_UREM, ty: cty, aux: 0, a: d, b: kv, c: 0 }, th.a);
            let nz = piv_put(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: re, b: zero, c: 0 }, th.a);
            let up = piv_put(b, Inst { op: O_ZEXT, ty: cty, aux: 0, a: nz, b: VNONE, c: VNONE }, th.a);
            piv_put(b, Inst { op: O_ADD, ty: cty, aux: 0, a: qu, b: up, c: 0 }, th.a)
        }
    };
    let n = if ne || direct && !down {
        cnt
    } else {
        let ent = piv_put(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: lo, b: hi, c: 0 }, th.a);
        piv_put(b, Inst { op: O_SELECT, ty: cty, aux: 0, a: ent, b: cnt, c: zero }, th.a)
    };
    let one = piv_put(b, iconst(cty, 1), th.a);
    let mut bases = Vector::<Value>::new();
    for y in 0..hb.param_len as u32 {
        let r = VPARAM | hb.param_start + y;
        let kr = if down && b.params[(hb.param_start + y) as usize] == T_PTR {
            pc_step(b, ub, lb, r, b.edge_arg(back, y))
        } else {
            0i64
        };
        let v = if kr >= 0 {
            VNONE
        } else if direct && y == q {
            lo
        } else {
            let kv = piv_put(b, iconst(cty, (0i64 - kr) as u64), th.a);
            let nk = piv_put(b, Inst { op: O_MUL, ty: cty, aux: 0, a: n, b: kv, c: 0 }, th.a);
            let neg = piv_put(b, Inst { op: O_SUB, ty: cty, aux: 0, a: zero, b: nk, c: 0 }, th.a);
            piv_put(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 1, a: b.edge_arg(ee, y), b: neg, c: 0 }, th.a)
        };
        bases.push(v);
    }
    let mut args = Vector::<Value>::new();
    for y in 0..b.edge_nargs(ee) {
        args.push(b.edge_arg(ee, y));
    }
    args.push(ast::pick(down, n, zero));
    let to_h = b.edge(h, &args);
    let _ = piv_put(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_h, b: 0, c: 0 }, th.a);
    piv_retarget_entry(b, e, te, ee, pre);
    let start = b.params.len() as u32;
    for y in 0..hb.param_len as u32 {
        let pt = b.params[(hb.param_start + y) as usize];
        b.params.push(pt);
    }
    b.params.push(cty);
    fill(map, ni + npar, NONE);
    for y in 0..hb.param_len as u32 {
        map[ni + (hb.param_start + y) as usize] = VPARAM | start + y;
    }
    let ci = VPARAM | start + hb.param_len as u32;
    b.blocks.index_mut(h as usize).param_start = start;
    b.blocks.index_mut(h as usize).param_len = hb.param_len + 1;
    let mut nt = ct;
    if direct && !ne && !down {
        nt.aux = ct.aux - C_ULT + C_SLT;
    }
    let bound = ast::pick(down, zero, n);
    if p == ct.a {
        nt.a = ci;
        nt.b = bound;
    } else {
        nt.a = bound;
        nt.b = ci;
    }
    b.insts[th.a as usize] = nt;
    let mut es = Vector::<u32>::new();
    let hbr = piv_mapped(b, th, map, ni, npar, &mut es);
    b.insts[(hb.start + 1) as usize] = hbr;
    b.begin(u);
    let mut addrs = Vector::<Value>::new();
    for y in 0..hb.param_len as u32 {
        let r = VPARAM | hb.param_start + y;
        let kr = if b.params[(hb.param_start + y) as usize] == T_PTR {
            pc_step(b, ub, lb, r, b.edge_arg(back, y))
        } else {
            0i64
        };
        let a = if kr > 0 && !down {
            piv_put(
                b,
                Inst { op: O_PTRADD, ty: T_PTR, aux: kr as u16 | PTR_INBOUNDS, a: b.edge_arg(ee, y), b: ci, c: 0 },
                ub.start,
            )
        } else if kr < 0 && down {
            let ib = ast::pick(bases[y as usize] == lo && y == q, PTR_INBOUNDS, 0u16);
            piv_put(
                b,
                Inst { op: O_PTRADD, ty: T_PTR, aux: (0i64 - kr) as u16 | ib, a: bases[y as usize], b: ci, c: 0 },
                ub.start,
            )
        } else {
            VPARAM | start + y
        };
        addrs.push(a);
        map[ni + (hb.param_start + y) as usize] = a;
    }
    for i in ub.start..ub.start + ub.len - 1 {
        let t = piv_mapped(b, b.insts[i as usize], map, ni, npar, &mut es);
        map[i as usize] = piv_put(b, t, i);
    }
    let lu = lb.start + lb.len - 1;
    if lat != u {
        let t = piv_mapped(b, tu, map, ni, npar, &mut es);
        let _ = piv_put(b, t, ub.start + ub.len - 1);
        b.begin(lat);
        for i in lb.start..lu {
            let t = piv_mapped(b, b.insts[i as usize], map, ni, npar, &mut es);
            map[i as usize] = piv_put(b, t, i);
        }
    }
    let inc = piv_put(b, Inst { op: ast::pick(down, O_SUB, O_ADD), ty: cty, aux: 0, a: ci, b: one, c: 0 }, lu);
    args.truncate(0);
    for y in 0..b.edge_nargs(back) {
        args.push(piv_map(b.edge_arg(back, y), map, ni, npar));
    }
    args.push(inc);
    let nback = b.edge(h, &args);
    let mut tt = tu;
    if lat != u || tu.op == O_JMP {
        tt = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: nback, b: 0, c: 0 };
    } else {
        let out = ast::pick(back == tu.b, tu.c, tu.b);
        args.truncate(0);
        for y in 0..b.edge_nargs(out) {
            args.push(piv_map(b.edge_arg(out, y), map, ni, npar));
        }
        let nout = b.edge(b.edge_target(out), &args);
        tt.a = piv_map(tu.a, map, ni, npar);
        tt.b = ast::pick(back == tu.b, nback, nout);
        tt.c = ast::pick(back == tu.b, nout, nback);
    }
    let _ = piv_put(b, tt, lu);
    for k in 0..b.blocks.len() as u32 {
        if k == h || k == u || k == lat || k == pre {
            continue;
        }
        let quit = pc_in(pa, k) == 1 && pc_first(pa, ps, k) == u;
        for y in 0..hb.param_len as u32 {
            map[ni + (hb.param_start + y) as usize] = ast::pick(quit, addrs[y as usize], VPARAM | start + y);
        }
        let bk = b.blocks[k as usize];
        for i in bk.start..bk.start + bk.len {
            let t = piv_mapped(b, b.insts[i as usize], map, ni, npar, &mut es);
            b.insts[i as usize] = t;
        }
    }
    return true;
}

const fn pc_edge(b: &Body, t: Inst, h: u32, u: u32) u32 {
    if t.op == O_JMP {
        return ast::pick(b.edge_target(t.a) == h, t.a, NONE);
    }
    if t.op != O_BR {
        return NONE;
    }
    let (x, y) = (b.edge_target(t.b), b.edge_target(t.c));
    return if x == h && y != h && y != u {
        t.b
    } else if y == h && x != h && x != u {
        t.c
    } else {
        NONE
    };
}

const fn pc_ptr(b: &Body, hb: Block, ub: Block, lb: Block, back: u32, v: Value) bool {
    return piv_param(hb, v) && b.params[(v & ~VPARAM) as usize] == T_PTR && pc_step(
        b,
        ub,
        lb,
        v,
        b.edge_arg(back, (v & ~VPARAM) - hb.param_start),
    ) != 0;
}

const fn pc_step(b: &Body, ub: Block, lb: Block, r: Value, v: Value) i64 {
    if !piv_inst(ub, v) && !piv_inst(lb, v) {
        return 0;
    }
    let t = b.insts[v as usize];
    let k = (t.c as i32) as i64;
    return ast::pick(
        t.op == O_PTRADD && t.a == r && t.b == VNONE && (t.aux & PTR_INBOUNDS) != 0 && k != 0 && k >= -(PTR_SCALE as i64) && k <= PTR_SCALE as i64,
        k,
        0i64,
    );
}

fn counter_step(b: &Body, h: u32, back: u32, q: u32, single: bool) i64 {
    let hb = b.blocks[h as usize];
    let c = VPARAM | hb.param_start + q;
    let n = b.edge_arg(back, q);
    if b.params[(hb.param_start + q) as usize] != T_I64 || n == VNONE || (n & (VPARAM | VFLAG)) != 0 || single && !piv_inst(
        hb,
        n,
    ) {
        return 0;
    }
    let t = b.insts[n as usize];
    let kc = |v: Value| v != VNONE && (v & (VPARAM | VFLAG)) == 0 && b.insts[v as usize].op == O_ICONST;
    let k = if t.op == O_ADD && t.a == c && kc(t.b) {
        raw_const(b, t.b) as i64
    } else if t.op == O_ADD && t.b == c && kc(t.a) {
        raw_const(b, t.a) as i64
    } else if t.op == O_SUB && t.a == c && kc(t.b) {
        0i64.wrapping_sub(raw_const(b, t.b) as i64)
    } else {
        0i64
    };
    return ast::pick(k > -0x10000 && k < 0x10000, k, 0);
}

const fn piv_uses(cnt: &Vector<u32>, ni: usize, npar: usize, x: Value, y: Value, z: Value) (u32, u32, u32) {
    return (piv_reads(cnt, ni, npar, x), piv_reads(cnt, ni, npar, y), piv_reads(cnt, ni, npar, z));
}

const fn piv_reads(cnt: &Vector<u32>, ni: usize, npar: usize, v: Value) u32 {
    if v == VNONE || (v & VFLAG) != 0 {
        return 0;
    }
    if (v & VPARAM) != 0 {
        let p = (v & ~VPARAM) as usize;
        return if p < npar {
            cnt[ni + p]
        } else {
            0u32
        };
    }
    return if v as usize < ni {
        cnt[v as usize]
    } else {
        0u32
    };
}

const fn piv_map(v: Value, map: &Vector<Value>, ni: usize, npar: usize) Value {
    if v == VNONE {
        return v;
    }
    if (v & VPARAM) != 0 {
        let p = (v & ~VPARAM) as usize;
        return if p < npar && map[ni + p] != NONE {
            map[ni + p]
        } else {
            v
        };
    }
    let x = (v & ~VFLAG) as usize;
    return if x < ni && map[x] != NONE {
        map[x] | v & VFLAG
    } else {
        v
    };
}

pub(package) fn piv_mapped(b: &mut Body, t0: Inst, map: &Vector<Value>, ni: usize, npar: usize, es: &mut Vector<u32>) Inst {
    let mut t = t0;
    let f = op_form(t.op);
    if lv::operand_a(f) {
        t.a = piv_map(t.a, map, ni, npar);
    }
    if lv::operand_b(f) {
        t.b = piv_map(t.b, map, ni, npar);
    }
    if lv::operand_c(f) {
        t.c = piv_map(t.c, map, ni, npar);
    }
    if f == F_CALL || f == F_CALLIND {
        for q in 0..t.aux as u32 {
            b.pool[(t.c + q) as usize] = piv_map(b.pool[(t.c + q) as usize], map, ni, npar);
        }
    } else if f == F_VOP || f == F_ASM {
        for q in 0..t.b {
            b.pool[(t.a + q) as usize] = piv_map(b.pool[(t.a + q) as usize], map, ni, npar);
        }
    } else if f == F_JMP || f == F_BR || f == F_SWITCH {
        b.succ_edges(t, es);
        for x in 0..es.len() {
            let e = es[x];
            for q in 0..b.edge_nargs(e) {
                b.pool[(e + 2 + q) as usize] = piv_map(b.edge_arg(e, q), map, ni, npar);
            }
        }
    }
    return t;
}

const fn db_const_like(op: u8) bool {
    return op == O_ICONST || op == O_FCONST || op == O_SYMADDR || op == O_SLOTADDR;
}

extend LoopOpt {
    // Normalize a 3-block dual-bound loop (`h: if i < end1 -> b1; b1: if j < end2 -> u; u: ... -> h(i+1, j+1)`)
    // such as `iter::eq(a.iter(), b.iter())` into a single-bound 2-block loop `while k < min(rem1, rem2)`
    // so early-exit SIMD vectorization (`vplan` + `vexit_test`) vectorizes both unit-strided streams together.
    pub(module) fn normalize_dual_bound(self: &mut Self, b: &mut Body, ptr: u32, h: u32, p: u32, u: u32) bool {
        let _ = ptr;
        if self.lblocks.len() != 3 || u == h {
            return false;
        }
        let tp = term(b, p);
        if tp.op != O_JMP || b.edge_target(tp.a) != h {
            return false;
        }
        let th = term(b, h);
        if th.op != O_BR || (th.a & (VPARAM | VFLAG)) != 0 || !self.defined_in(th.a) || b.insts[th.a as usize].op != O_ICMP {
            return false;
        }
        let th_tin = self.inl[b.edge_target(th.b) as usize];
        let th_fin = self.inl[b.edge_target(th.c) as usize];
        if th_tin == th_fin {
            return false;
        }
        let in1 = ast::pick(th_tin, th.b, th.c);
        let ex1 = ast::pick(th_tin, th.c, th.b);
        let b1 = b.edge_target(in1);
        if b1 == h || b1 == u || b.blocks[b1 as usize].param_len != 0 || b.edge_nargs(in1) != 0 {
            return false;
        }
        let tb1 = term(b, b1);
        if tb1.op != O_BR || (tb1.a & (VPARAM | VFLAG)) != 0 || !self.defined_in(tb1.a) || b.insts[tb1.a as usize].op != O_ICMP {
            return false;
        }
        let t1_tin = self.inl[b.edge_target(tb1.b) as usize];
        let t1_fin = self.inl[b.edge_target(tb1.c) as usize];
        if t1_tin == t1_fin {
            return false;
        }
        let in2 = ast::pick(t1_tin, tb1.b, tb1.c);
        let ex2 = ast::pick(t1_tin, tb1.c, tb1.b);
        if b.edge_target(in2) != u || b.blocks[u as usize].param_len != 0 || b.edge_nargs(in2) != 0 {
            return false;
        }
        let hb = b.blocks[h as usize];
        let b1b = b.blocks[b1 as usize];
        let ub = b.blocks[u as usize];
        for i in hb.start..hb.start + hb.len - 1 {
            if !cf_pure(b, b.insts[i as usize]) {
                return false;
            }
        }
        for i in b1b.start..b1b.start + b1b.len - 1 {
            if !cf_pure(b, b.insts[i as usize]) {
                return false;
            }
        }
        let tu = term(b, u);
        let mut be = NONE;
        let mut ex3 = NONE;
        let mut u_true_back = false;
        if tu.op == O_JMP && b.edge_target(tu.a) == h {
            be = tu.a;
        } else if tu.op == O_BR && (tu.a & VFLAG) == 0 {
            let ub_t = b.edge_target(tu.b);
            let ub_f = b.edge_target(tu.c);
            if ub_t == h && !self.inl[ub_f as usize] {
                be = tu.b;
                ex3 = tu.c;
                u_true_back = true;
            } else if ub_f == h && !self.inl[ub_t as usize] {
                be = tu.c;
                ex3 = tu.b;
                u_true_back = false;
            } else {
                return false;
            }
        } else {
            return false;
        }
        let np = hb.param_len as usize;
        if np < 2 || np > 8 {
            return false;
        }
        let c1 = b.insts[th.a as usize];
        let p1 = ast::pick(th_tin, c1.aux, opposite(c1.aux));
        let (v1, end1, st1) = if self.defined_in(c1.a) && !self.defined_in(c1.b) {
            (c1.a, c1.b, p1)
        } else if self.defined_in(c1.b) && !self.defined_in(c1.a) {
            (c1.b, c1.a, mirror(p1))
        } else {
            return false;
        };
        let c2 = b.insts[tb1.a as usize];
        let p2 = ast::pick(t1_tin, c2.aux, opposite(c2.aux));
        let (v2, end2, st2) = if self.defined_in(c2.a) && !self.defined_in(c2.b) {
            (c2.a, c2.b, p2)
        } else if self.defined_in(c2.b) && !self.defined_in(c2.a) {
            (c2.b, c2.a, mirror(p2))
        } else {
            return false;
        };
        if st1 != C_ULT || st2 != C_ULT || !self.header_param(v1) || !self.header_param(v2) {
            return false;
        }
        let q1 = ((v1 & ~VPARAM) - hb.param_start) as usize;
        let q2 = ((v2 & ~VPARAM) - hb.param_start) as usize;
        if q1 == q2 {
            return false;
        }
        let ty = b.params[(hb.param_start + q1 as u32) as usize];
        if ty != b.params[(hb.param_start + q2 as u32) as usize] || ty != T_I64 && ty != T_I32 {
            return false;
        }
        let n1 = b.edge_arg(be, q1 as u32);
        let n2 = b.edge_arg(be, q2 as u32);
        let is_inc1 = |v: Value, pv: Value| {
            if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || !self.defined_in(v) {
                return false;
            }
            let t = b.insts[v as usize];
            return t.op == O_ADD && (t.a == pv && is_const(b, t.b) && raw_const(b, t.b) == 1 || t.b == pv && is_const(
                b,
                t.a,
            ) && raw_const(b, t.a) == 1);
        };
        if !is_inc1(n1, v1) || !is_inc1(n2, v2) {
            return false;
        }
        for k in 0..b.blocks.len() {
            if self.inl[k] {
                continue;
            }
            let bk = b.blocks[k];
            for i in bk.start..bk.start + bk.len {
                lv::uses_edges(b, b.insts[i as usize], &mut self.uses);
                for qi in 0..self.uses.len() {
                    if self.uses[qi] != VNONE && self.defined_in(self.uses[qi]) {
                        return false;
                    }
                }
            }
        }
        for i in ub.start..ub.start + ub.len {
            lv::uses_edges(b, b.insts[i as usize], &mut self.uses);
            for qi in 0..self.uses.len() {
                let v = self.uses[qi];
                if v == VNONE || !self.defined_in(v) || self.header_param(v) {
                    continue;
                }
                if (v & (VPARAM | VFLAG)) != 0 {
                    return false;
                }
                if !(v >= ub.start && v < ub.start + ub.len) && !db_const_like(b.insts[v as usize].op) {
                    return false;
                }
            }
        }
        let exs: [u32; 2] = [ex1, ex2];
        for r in 0..2 {
            for j in 0..b.edge_nargs(exs[r]) {
                let a = b.edge_arg(exs[r], j);
                if a != VNONE && self.defined_in(a) && !self.header_param(a) {
                    if (a & (VPARAM | VFLAG)) != 0 || !db_const_like(b.insts[a as usize].op) {
                        return false;
                    }
                }
            }
        }
        let pe = tp.a;
        let i0 = b.edge_arg(pe, q1 as u32);
        let j0 = b.edge_arg(pe, q2 as u32);
        let z0 = is_const(b, i0) && raw_const(b, i0) == 0;
        let z1 = is_const(b, j0) && raw_const(b, j0) == 0;
        let loc = b.blocks[p as usize].start + b.blocks[p as usize].len - 1;
        let mut h_ptys = StaticVector::<u8, 8>::new();
        h_ptys.push(ty);
        for q in 0..np {
            if q != q1 && q != q2 {
                h_ptys.push(b.params[(hb.param_start + q as u32) as usize]);
            }
        }
        let none_tys: []u8 = [];
        let pre_new = b.add_block(none_tys);
        push_count(b, p);
        let h_new = b.add_block(&h_ptys);
        push_count(b, h);
        let u_new = b.add_block(none_tys);
        push_count(b, u);
        let done = b.add_block(&h_ptys);
        push_count(b, p);
        b.begin(pre_new);
        let zero = piv_put(b, iconst_of(ty, 0), loc);
        let (rem1, rem2) = if z0 && z1 {
            (end1, end2)
        } else {
            let r1 = if z0 {
                end1
            } else {
                let c = piv_put(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: i0, b: end1, c: VNONE }, loc);
                let d = piv_put(b, bin(O_SUB, ty, end1, i0), loc);
                piv_put(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: c, b: d, c: zero }, loc)
            };
            let r2 = if z1 {
                end2
            } else {
                let c = piv_put(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: j0, b: end2, c: VNONE }, loc);
                let d = piv_put(b, bin(O_SUB, ty, end2, j0), loc);
                piv_put(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: c, b: d, c: zero }, loc)
            };
            (r1, r2)
        };
        let le1 = piv_put(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: rem1, b: rem2, c: VNONE }, loc);
        let n_v = piv_put(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: le1, b: rem1, c: rem2 }, loc);
        let mut h_args = StaticVector::<Value, 8>::new();
        h_args.push(zero);
        for q in 0..np {
            if q != q1 && q != q2 {
                h_args.push(b.edge_arg(pe, q as u32));
            }
        }
        let e_to_h = b.edge(h_new, &h_args);
        let _ = piv_put(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_to_h, b: 0, c: 0 }, loc);
        let h_p0 = b.blocks[h_new as usize].param_start;
        let kv = VPARAM | h_p0;
        b.begin(h_new);
        let hk_cmp = piv_put(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: kv, b: n_v, c: VNONE }, hb.start);
        let e_to_u = b.edge(u_new, []);
        let mut d_args = StaticVector::<Value, 8>::new();
        for q in 0..h_ptys.len() {
            d_args.push(VPARAM | h_p0 + q as u32);
        }
        let e_to_done = b.edge(done, &d_args);
        let _ = piv_put(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: hk_cmp, b: e_to_u, c: e_to_done }, hb.start);
        b.begin(u_new);
        let q1_v = if z0 {
            kv
        } else {
            piv_put(b, bin(O_ADD, ty, i0, kv), ub.start)
        };
        let q2_v = if z1 {
            kv
        } else {
            piv_put(b, bin(O_ADD, ty, j0, kv), ub.start)
        };
        let mut h_pmap: [Value; 8] = [VNONE; 8];
        let mut op_idx: u32 = 1;
        for q in 0..np {
            if q == q1 {
                h_pmap[q] = q1_v;
            } else if q == q2 {
                h_pmap[q] = q2_v;
            } else {
                h_pmap[q] = VPARAM | h_p0 + op_idx;
                op_idx += 1;
            }
        }
        let mut umap = Vector::<Value>::new();
        fill(&mut umap, ub.len as usize, VNONE);
        let mut ck_src = Vector::<Value>::new();
        let mut ck_dst = Vector::<Value>::new();
        let map_u = |b2: &mut Body, v: Value, um: &Vector<Value>, cs: &mut Vector<Value>, cd: &mut Vector<Value>| {
            if v == VNONE || !self.defined_in(v) {
                return v;
            }
            if self.header_param(v) {
                return h_pmap[((v & ~VPARAM) - hb.param_start) as usize];
            }
            if v >= ub.start && v < ub.start + ub.len {
                return um[(v - ub.start) as usize];
            }
            for x in 0..cs.len() {
                if (*cs)[x] == v {
                    return (*cd)[x];
                }
            }
            let nv = piv_put(b2, b2.insts[v as usize], ub.start);
            cs.push(v);
            cd.push(nv);
            return nv;
        };
        for i in ub.start..ub.start + ub.len - 1 {
            let mut t = b.insts[i as usize];
            let f = op_form(t.op);
            if f == F_CALL || f == F_CALLIND {
                let ap = b.pool.len() as u32;
                for q in 0..t.aux as u32 {
                    let mv = map_u(b, b.pool[(t.c + q) as usize], &umap, &mut ck_src, &mut ck_dst);
                    b.pool.push(mv);
                }
                t.c = ap;
                if f == F_CALLIND {
                    t.a = map_u(b, t.a, &umap, &mut ck_src, &mut ck_dst);
                }
            } else if f == F_VOP {
                let ap = b.pool.len() as u32;
                for q in 0..t.b {
                    let mv = map_u(b, b.pool[(t.a + q) as usize], &umap, &mut ck_src, &mut ck_dst);
                    b.pool.push(mv);
                }
                t.a = ap;
            } else {
                if lv::operand_a(f) {
                    t.a = map_u(b, t.a, &umap, &mut ck_src, &mut ck_dst);
                }
                if lv::operand_b(f) {
                    t.b = map_u(b, t.b, &umap, &mut ck_src, &mut ck_dst);
                }
                if lv::operand_c(f) {
                    t.c = map_u(b, t.c, &umap, &mut ck_src, &mut ck_dst);
                }
            }
            umap[(i - ub.start) as usize] = piv_put(b, t, i);
        }
        let one = piv_put(b, iconst_of(ty, 1), ub.start + ub.len - 1);
        let k1 = piv_put(b, bin(O_ADD, ty, kv, one), ub.start + ub.len - 1);
        let mut b_args = StaticVector::<Value, 8>::new();
        b_args.push(k1);
        for q in 0..np {
            if q != q1 && q != q2 {
                b_args.push(map_u(b, b.edge_arg(be, q as u32), &umap, &mut ck_src, &mut ck_dst));
            }
        }
        let be_new = b.edge(h_new, &b_args);
        if ex3 == NONE {
            let _ = piv_put(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: be_new, b: 0, c: 0 }, ub.start + ub.len - 1);
        } else {
            let n3 = b.edge_nargs(ex3);
            let mut a3 = Vector::<Value>::with_capacity(n3 as usize);
            for j in 0..n3 {
                a3.push(map_u(b, b.edge_arg(ex3, j), &umap, &mut ck_src, &mut ck_dst));
            }
            let ex3_new = b.edge(b.edge_target(ex3), &a3);
            let uc = map_u(b, tu.a, &umap, &mut ck_src, &mut ck_dst);
            let (eb, ec) = if u_true_back {
                (be_new, ex3_new)
            } else {
                (ex3_new, be_new)
            };
            let _ = piv_put(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: uc, b: eb, c: ec }, ub.start + ub.len - 1);
        }
        let d_p0 = b.blocks[done as usize].param_start;
        let dk = VPARAM | d_p0;
        b.begin(done);
        let q1_fin = if z0 {
            dk
        } else {
            piv_put(b, bin(O_ADD, ty, i0, dk), loc)
        };
        let q2_fin = if z1 {
            dk
        } else {
            piv_put(b, bin(O_ADD, ty, j0, dk), loc)
        };
        let mut d_pmap: [Value; 8] = [VNONE; 8];
        let mut dp_i: u32 = 1;
        for q in 0..np {
            if q == q1 {
                d_pmap[q] = q1_fin;
            } else if q == q2 {
                d_pmap[q] = q2_fin;
            } else {
                d_pmap[q] = VPARAM | d_p0 + dp_i;
                dp_i += 1;
            }
        }
        let map_d = |b2: &mut Body, v: Value| {
            if v == VNONE || !self.defined_in(v) {
                return v;
            }
            if self.header_param(v) {
                return d_pmap[((v & ~VPARAM) - hb.param_start) as usize];
            }
            return piv_put(b2, b2.insts[v as usize], loc);
        };
        let n_e1 = b.edge_nargs(ex1);
        let n_e2 = b.edge_nargs(ex2);
        let mut ae1 = Vector::<Value>::with_capacity(n_e1 as usize);
        let mut ae2 = Vector::<Value>::with_capacity(n_e2 as usize);
        for j in 0..n_e1 {
            ae1.push(map_d(b, b.edge_arg(ex1, j)));
        }
        for j in 0..n_e2 {
            ae2.push(map_d(b, b.edge_arg(ex2, j)));
        }
        let ex1_new = b.edge(b.edge_target(ex1), &ae1);
        let ex2_new = b.edge(b.edge_target(ex2), &ae2);
        let _ = piv_put(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: le1, b: ex1_new, c: ex2_new }, loc);
        let pe_new = b.edge(pre_new, []);
        b.insts[loc as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: pe_new, b: 0, c: 0 };
        while self.inl.len() < b.blocks.len() {
            self.inl.push(false);
        }
        while self.owner.len() < b.insts.len() {
            self.owner.push(NONE);
        }
        while self.powner.len() < b.params.len() {
            self.powner.push(NONE);
        }
        return true;
    }
}
