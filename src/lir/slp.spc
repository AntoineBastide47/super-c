// Bottom-up superword-level parallelism (SLP) vectorizer: packs isomorphic scalar stores,
// loop-carried block parameters, horizontal reductions, vector builds, and independent `fdiv`/`fsqrt`
// operations into register-wide vectors (`Package.vector`, >= 16 bytes). `plan` scores packs
// without mutating `b`; `emit` materializes vectors when weighted savings outweigh gather/splat cost.
import lir::ir as *;
import lir::verify as lv;
import lir::loops as lu;
import ir::core as core;
import ast::ast as ast;
import std::spec::arith as arith;

const VBYTES: u32 = 16;
const PACKS_MAX: usize = 1024;
const DEPTH_MAX: u32 = 32;
const ARGS_MAX: u32 = 64;
const SPAN_MAX: u32 = 128;
const GATHER_COST: u64 = 8;

const PK_OP: u8 = 1;
const PK_LOAD: u8 = 2;
const PK_PARAM: u8 = 3;
const PK_SPLAT: u8 = 4;
const PK_GATHER: u8 = 5;
const PK_PERM: u8 = 6;
const RK_OP: u8 = 0;
const RK_SMIN: u8 = 1;
const RK_SMAX: u8 = 2;
const RK_UMIN: u8 = 3;
const RK_UMAX: u8 = 4;
const PK_EXTR: u8 = 7;
const PK_ALTOP: u8 = 8;
const PK_LOAD2: u8 = 9;

// One node in the SLP vectorization DAG (`Slp.packs`), representing `n` scalar lanes of type `ty`.
// `lane` indexes `Slp.lv[lane..lane + n]`; `a`/`b`/`c` hold child pack indices (or perm/unzip
// metadata); `vec` is populated during `Slp::emit` with the materialized vector `Value`.
struct Pack {
    pub(package) kind: u8, // `PK_OP`, `PK_ALTOP`, `PK_LOAD`, `PK_LOAD2`, `PK_PARAM`, `PK_PERM`, `PK_EXTR`, `PK_SPLAT`, `PK_GATHER`
    pub(package) ty: u8, // scalar lane machine type
    pub(package) n: u32, // lane count (power of two)
    pub(package) lane: u32, // start index into `Slp.lv`
    pub(package) a: u32, // child pack A, source vector (`PK_EXTR`), or odd/even offset (`PK_LOAD2`)
    pub(package) b: u32, // child pack B, permutation code (`PK_PERM`), or second source (`PK_EXTR`)
    pub(package) c: u32, // child pack C (for `O_FMA`)
    pub(package) blk: u32, // placement block for gathers/perms/extracts
    pub(package) at: u32, // placement instruction anchor (`NONE` = block end)
    pub(package) vec: Value, // materialized vector SSA value (`VNONE` before `emit`)
    pub(package) tpl: Value, // template scalar instruction index for opcode/flags/location
    pub(package) real: u32, // count of real (non-identity-padded) scalar ops replaced
}

extend Pack as Copy {}

/// Reusable SLP planner and emitter state. After [`plan`] returns true, `paid` holds weighted
/// instruction savings and `wants` indicates whether alias classes could unlock more packs.
pub(package) struct Slp {
    ptr: u32,
    vb: u32,
    pub(package) late_terms: bool,
    pub(package) pairs: bool,
    pub(package) red_step: u64,
    packs: Vector<Pack>,
    lv: Vector<Value>,
    tmp: Vector<Value>,
    tsign: Vector<bool>,
    tuse: Vector<u8>,
    opened: Vector<bool>,
    open: Vector<Value>,
    osign: Vector<bool>,
    iown: Vector<u32>,
    pown: Vector<u32>,
    iblk: Vector<u32>,
    pblk: Vector<u32>,
    acls: Vector<u8>,
    aobj: Vector<u32>,
    scoped: u64,
    pub(package) wants: bool,
    pub(package) paid: i64,
    in_at: Vector<u32>,
    ins: Vector<u32>,
    insrc: Vector<u32>,
    cur: Vector<u32>,
    eargs: Vector<(u32, u32, u32)>,
    esrc: Vector<u32>,
    eown: Vector<(u32, u32, u32)>,
    stores: Vector<u32>,
    groups: Vector<(u32, u32)>,
    reds: Vector<(u32, u32, u32)>,
    rkind: Vector<u8>,
    bvs: Vector<(u32, u32)>,
    froots: Vector<u32>,
    ins_a: Vector<u32>,
    rpk: Vector<u32>,
    rpneg: Vector<u64>,
    rrest: Vector<(u32, u32)>,
    rterm: Vector<Value>,
    rtneg: Vector<bool>,
    uses: Vector<u32>,
    inuse: Vector<u32>,
    kept: Vector<bool>,
    wgt: Vector<u64>,
    assoc: bool,
    hfa: bool,
    sclaim: Vector<bool>,
    extr: Vector<Value>,
    iextr: Vector<Value>,
    edges: Vector<u32>,
    fixed: Vector<bool>,
    vec_at: Vector<u32>,
    pub(package) pre: Vector<u64>,
    pub(package) tail: Vector<u64>,
    pub(package) blk: Vector<u32>,
    pub(package) cand: bool,
}

extend Slp {
    pub(package) const fn new() Slp {
        return Slp { ptr: 8, vb: VBYTES };
    }

    pub(package) const fn is_large(self: &Self) bool {
        return self.iown.capacity() > 4096 || self.inuse.capacity() > 4096;
    }

    /// Discover and cost-model vector packs in `b` without mutating it. Returns true if weighted
    /// savings outweigh splat/gather overhead; callers then invoke [`emit`].
    pub(package) fn plan(
        self: &mut Self,
        b: &Body,
        ptr: u32,
        vb: u32,
        assoc: bool,
        hfa: bool,
        w: []u64,
        iblk: []u32,
        pblk: []u32,
        ops_at: []u32,
        ops: []Value,
        acls: []u8,
        aobj: []u32,
        scoped: u64,
    ) bool {
        if !has_any_seed(b, ptr, vb) {
            self.wants = false;
            self.paid = 0;
            return false;
        }
        self.ptr = ptr;
        self.vb = vb;
        self.assoc = assoc;
        self.hfa = hfa;
        self.reds.truncate(0);
        self.rkind.truncate(0);
        self.bvs.truncate(0);
        self.froots.truncate(0);
        self.rrest.truncate(0);
        self.rterm.truncate(0);
        self.rtneg.truncate(0);
        self.rpk.truncate(0);
        self.rpneg.truncate(0);
        let ni = b.insts.len();
        let np = b.params.len();
        let nb = b.blocks.len();
        self.packs.truncate(0);
        self.lv.truncate(0);
        self.tmp.truncate(0);
        self.eargs.truncate(0);
        self.esrc.truncate(0);
        self.stores.truncate(0);
        self.groups.truncate(0);
        fill(&mut self.iown, ni, NONE);
        fill(&mut self.pown, np, NONE);
        self.iblk.truncate(0);
        self.iblk.extend_from_slice(iblk);
        self.pblk.truncate(0);
        self.pblk.extend_from_slice(pblk);
        self.acls.truncate(0);
        self.acls.extend_from_slice(acls);
        self.aobj.truncate(0);
        self.aobj.extend_from_slice(aobj);
        self.scoped = scoped;
        self.wants = false;
        self.paid = 0;
        self.cand = false;
        fill(&mut self.sclaim, ni, false);
        // Phase 1: build predecessor edge CSR and instruction use counts.
        fill(&mut self.in_at, nb + 1, 0);
        for k in 0..nb {
            b.succ_edges(term(b, k as u32), &mut self.edges);
            for e in 0..self.edges.len() {
                self.in_at[b.edge_target(self.edges[e]) as usize + 1] += 1;
            }
        }
        for k in 0..nb {
            self.in_at[k + 1] += self.in_at[k];
        }
        fill(&mut self.ins, self.in_at[nb] as usize, 0);
        fill(&mut self.insrc, self.in_at[nb] as usize, 0);
        fill(&mut self.cur, nb, 0);
        for k in 0..nb {
            b.succ_edges(term(b, k as u32), &mut self.edges);
            for e in 0..self.edges.len() {
                let s = b.edge_target(self.edges[e]) as usize;
                let at = (self.in_at[s] + self.cur[s]) as usize;
                self.ins[at] = self.edges[e];
                self.insrc[at] = k as u32;
                self.cur[s] += 1;
            }
        }
        self.wgt.truncate(0);
        self.wgt.extend_from_slice(w);
        fill(&mut self.uses, ni, 0);
        fill(&mut self.inuse, ni, 0);
        fill(&mut self.kept, ni, false);
        fill(&mut self.ins_a, ni, 0);
        let mut has_fdiv_sqrt = false;
        for i in 0..ni {
            for q in ops_at[i]..ops_at[i + 1] {
                let v = ops[q as usize];
                if v != VNONE && (v & (VPARAM | VFLAG)) == 0 {
                    self.uses[v as usize] += 1;
                }
            }
            let t = b.insts[i];
            if t.op == O_VINSERT && (t.a & (VPARAM | VFLAG)) == 0 && t.a != VNONE {
                self.ins_a[t.a as usize] += 1;
            }
            if t.op == O_FDIV || t.op == O_FSQRT {
                has_fdiv_sqrt = true;
            }
        }
        // Phase 2: grow candidate SLP trees from edge args, adjacent stores, horizontal reductions, inserts, and fdiv/fsqrt.
        for k in 1..nb {
            self.edge_seeds(b, k as u32);
        }
        let edge_packs = self.packs.len();
        for k in 0..nb {
            self.store_seeds(b, k as u32);
        }
        for k in 0..nb {
            self.red_seeds(b, k as u32);
        }
        for k in 0..nb {
            self.insert_seeds(b, k as u32);
        }
        if has_fdiv_sqrt {
            for k in 0..nb {
                self.fdiv_seeds(b, k as u32);
            }
        }
        let _ = self.pays_of(b, 0, edge_packs, 0);
        for k in 0..nb * (self.reds.len() != 0) as usize {
            self.store_seeds(b, k as u32);
        }
        self.cand = self.cand || self.packs.len() != 0;
        // Phase 3: evaluate global weighted gain vs splat/gather/perm/reduction cost model.
        let mut gain: u64 = 0;
        let mut cost: u64 = 0;
        for p in 0..self.packs.len() {
            let pk = self.packs[p];
            let l0 = self.lv[pk.lane as usize];
            if pk.kind == PK_OP || pk.kind == PK_ALTOP || pk.kind == PK_LOAD || pk.kind == PK_LOAD2 {
                let op_w = if pk.kind == PK_OP && (b.insts[pk.tpl as usize].op == O_FDIV || b.insts[pk.tpl as usize].op == O_FSQRT) {
                    6u64
                } else {
                    1u64
                };
                gain += (pk.real - 1) as u64 * op_w * w[self.iblk[pk.tpl as usize] as usize];
                if pk.kind == PK_ALTOP {
                    cost += ast::pick(is_int(pk.ty), 2u64, 1u64) * w[self.iblk[pk.tpl as usize] as usize];
                } else if pk.kind == PK_LOAD2 {
                    cost += 2u64 * w[self.iblk[pk.tpl as usize] as usize];
                }
            } else if pk.kind == PK_SPLAT || pk.kind == PK_GATHER {
                let mut again = false;
                for x in 0..p * (pk.kind == PK_SPLAT) as usize {
                    let o = self.packs[x];
                    again = again || o.kind == PK_SPLAT && o.n == pk.n && o.ty == pk.ty && self.lv[o.lane as usize] == l0;
                }
                if again {
                    continue;
                }
                let k = if pk.kind == PK_GATHER {
                    pk.blk
                } else {
                    self.def_block(l0)
                };
                let c = if pk.kind == PK_SPLAT {
                    let xc = self.splat_xfer_cost(b, pk);
                    ast::pick(xc != 0, xc, 1u64)
                } else if self.consts(b, pk) {
                    self.const_gather_cost()
                } else if is_float(pk.ty) && pk.n <= 8 {
                    pk.n as u64
                } else {
                    pk.n as u64 + 1 + GATHER_COST
                };
                cost += c * w[k as usize];
            } else if pk.kind == PK_PERM {
                cost += perm_cost(pk) * w[pk.blk as usize];
            } else if pk.kind == PK_EXTR {
                cost += self.extr_cost(b, pk) * w[pk.blk as usize];
            }
        }
        for x in 0..self.bvs.len() {
            let (i, vp) = self.bvs[x];
            gain += self.packs[vp as usize].n as u64 * w[self.iblk[i as usize] as usize];
        }
        for x in 0..self.froots.len() {
            let pk = self.packs[self.froots[x] as usize];
            cost += pk.n as u64 * w[self.iblk[pk.tpl as usize] as usize];
        }
        for g in 0..self.groups.len() {
            let (s0, vp) = self.groups[g];
            gain += (self.packs[vp as usize].n - 1) as u64 * w[self.iblk[self.stores[s0 as usize] as usize] as usize] / if self.pairs {
                2u64
            } else {
                1u64
            };
        }
        for x in 0..self.reds.len() {
            let (r, p0, np) = self.reds[x];
            let rt = b.insts[r as usize];
            let rk = self.rkind[x];
            let per = self.packs[self.rpk[p0 as usize] as usize].n;
            let per_op = ast::pick(rk != RK_OP, 2u64, 1u64);
            let rw = w[self.iblk[r as usize] as usize];
            gain += (np * per - np) as u64 * per_op * rw;
            cost += self.red_cost(rt.ty, per) * rw;
        }
        return gain > cost;
    }

    /// Materialize the planned packs in `b`, appending new instructions and populating `pre`,
    /// `tail`, and `blk` placement tables for the caller's rebuild pass.
    pub(package) fn emit(self: &mut Self, b: &mut Body) {
        let ni = b.insts.len();
        self.pre.truncate(0);
        self.tail.truncate(0);
        self.blk.truncate(0);
        self.fixed.truncate(0);
        self.vec_at.truncate(0);
        fill(&mut self.extr, b.params.len(), VNONE);
        fill(&mut self.iextr, ni, VNONE);
        for p in 0..self.packs.len() {
            if self.packs[p].kind == PK_PARAM {
                self.param(b, p as u32);
            }
        }
        let mut term = Vector::<bool>::new();
        term.resize_default(self.packs.len());
        for x in 0..self.reds.len() * self.late_terms as usize {
            let (_, p0, np) = self.reds[x];
            for q in 0..np {
                term[self.rpk[(p0 + q) as usize] as usize] = true;
            }
        }
        for p in 0..self.packs.len() {
            if !term[p] {
                let _ = self.vector(b, p as u32);
            }
        }
        self.eown.truncate(0);
        for x in 0..self.eargs.len() {
            let (pp, e0, ap) = self.eargs[x];
            let e = self.own_edge(b, e0, self.esrc[x]);
            let v = self.vector(b, ap);
            let p0 = self.lv[self.packs[pp as usize].lane as usize] & ~VPARAM;
            let q0 = p0 - b.blocks[self.pblk[p0 as usize] as usize].param_start;
            b.pool[(e + 2 + q0) as usize] = v;
        }
        for x in 0..self.reds.len() {
            let (r, p0, np) = self.reds[x];
            let t = b.insts[r as usize];
            let k = self.iblk[r as usize];
            let rk = self.rkind[x];
            if rk != RK_OP {
                let sg = ast::pick(rk == RK_SMIN || rk == RK_SMAX, VOP_SIGNED, 0u16);
                let mn = rk == RK_SMIN || rk == RK_UMIN;
                let vcode = (core::OP_SIMD + ast::pick(mn, core::SIMD_MIN, core::SIMD_MAX) as u32) as u16 | sg;
                let rcode = (core::OP_SIMD + ast::pick(mn, core::SIMD_REDUCE_MIN, core::SIMD_REDUCE_MAX) as u32) as u16 | sg;
                let cc = if rk == RK_SMIN {
                    C_SLT
                } else if rk == RK_SMAX {
                    C_SGT
                } else if rk == RK_UMIN {
                    C_ULT
                } else {
                    C_UGT
                };
                let pk0 = self.rpk[p0 as usize];
                let mut v = self.term(b, pk0, k, r);
                for q in 1..np {
                    let pkq = self.rpk[(p0 + q) as usize];
                    let w = self.term(b, pkq, k, r);
                    let two = [v, w];
                    let at2 = b.pool_list(two[0..2]);
                    v = self.make(
                        b,
                        Inst { op: O_VOP, ty: b.type_of(v), aux: vcode, a: at2, b: 2, c: VNONE },
                        k,
                        r,
                        true,
                    );
                }
                let one = [v];
                let at1 = b.pool_list(one[0..1]);
                let mut red = self.make(b, Inst { op: O_VOP, ty: t.ty, aux: rcode, a: at1, b: 1, c: VNONE }, k, r, true);
                let (r0, nr) = self.rrest[x];
                for q in r0..r0 + nr {
                    let rv = self.rterm[q as usize];
                    let cmp = self.make(b, Inst { op: O_ICMP, ty: T_I8, aux: cc, a: red, b: rv, c: VNONE }, k, r, false);
                    red = self.make(b, Inst { op: O_SELECT, ty: t.ty, aux: 0, a: cmp, b: red, c: rv }, k, r, false);
                }
                let c = self.make(b, Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 1, b: 0, c: VNONE }, k, r, false);
                b.insts[r as usize] = Inst { op: O_SELECT, ty: t.ty, aux: 0, a: c, b: red, c: red };
                continue;
            }
            let base_op = red_base_op(t.op);
            let sub_op = ast::pick(base_op == O_FADD, O_FSUB, O_SUB);
            let pk0 = self.rpk[p0 as usize];
            let mut v = self.term(b, pk0, k, r);
            v = self.neg_lanes(b, v, t.ty, self.packs[pk0 as usize].n, self.rpneg[p0 as usize], k, r);
            for q in 1..np {
                let pkq = self.rpk[(p0 + q) as usize];
                let mut w = self.term(b, pkq, k, r);
                w = self.neg_lanes(b, w, t.ty, self.packs[pkq as usize].n, self.rpneg[(p0 + q) as usize], k, r);
                v = self.make(b, Inst { op: base_op, ty: b.type_of(v), aux: 0, a: v, b: w, c: VNONE }, k, r, true);
            }
            let one = [v];
            let at = b.pool_list(one[0..1]);
            let code = red_simd_code(base_op);
            let mut red = self.make(b, Inst { op: O_VOP, ty: t.ty, aux: code, a: at, b: 1, c: VNONE }, k, r, true);
            let (r0, nr) = self.rrest[x];
            for q in r0..r0 + nr {
                let rop = ast::pick(self.rtneg[q as usize], sub_op, base_op);
                red = self.make(
                    b,
                    Inst { op: rop, ty: t.ty, aux: 0, a: red, b: self.rterm[q as usize], c: VNONE },
                    k,
                    r,
                    false,
                );
            }
            let c = self.make(b, Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 1, b: 0, c: VNONE }, k, r, false);
            b.insts[r as usize] = Inst { op: O_SELECT, ty: t.ty, aux: 0, a: c, b: red, c: red };
        }
        for x in 0..self.bvs.len() {
            let (i, vp) = self.bvs[x];
            let t = b.insts[i as usize];
            let k = self.iblk[i as usize];
            let v = self.vector(b, vp);
            let c = self.make(b, Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 1, b: 0, c: VNONE }, k, i, false);
            let w = self.make(b, Inst { op: O_SELECT, ty: t.ty, aux: 0, a: c, b: v, c: v }, k, i, true);
            b.insts[i as usize] = Inst { op: O_SELECT, ty: t.ty, aux: 0, a: c, b: w, c: w };
        }
        for g in 0..self.groups.len() {
            let (s0, vp) = self.groups[g];
            let n = self.packs[vp as usize].n;
            let first = self.stores[s0 as usize];
            let mut last: u32 = 0;
            for q in 0..n {
                last = last.max(self.stores[(s0 + q) as usize]);
            }
            let t = b.insts[first as usize];
            let (root, off) = address(b, t);
            let v = self.vector(b, vp);
            let _ = self.make(
                b,
                Inst { op: O_STORE, ty: T_NONE, aux: t.aux, a: root, b: v, c: off as u32 },
                self.iblk[last as usize],
                last,
                true,
            );
            for q in 0..n {
                let s = self.stores[(s0 + q) as usize];
                b.insts[s as usize] = Inst { op: O_ICONST, ty: T_I32, aux: 0, a: 0, b: 0, c: VNONE };
            }
        }
        self.extract_lanes(b, ni);
        self.remap(b, ni);
    }

    fn extract_lanes(self: &mut Self, b: &mut Body, ni: usize) {
        let cur_n = b.insts.len();
        for p in 0..self.packs.len() {
            let pk = self.packs[p];
            if pk.vec == VNONE || pk.kind != PK_OP && pk.kind != PK_ALTOP && pk.kind != PK_LOAD && pk.kind != PK_LOAD2 {
                continue;
            }
            if pk.vec as usize < ni || pk.n < 2 || type_bytes(pk.ty, self.ptr) * pk.n > self.vb {
                continue;
            }
            let mut is_froot = false;
            for fi in 0..self.froots.len() {
                if self.froots[fi] == p as u32 {
                    is_froot = true;
                    break;
                }
            }
            let vi = pk.vec as usize - ni;
            let pb = self.blk[vi];
            let pat = self.vec_at[vi];
            if pat == NONE || pat as usize >= ni {
                continue;
            }
            for q in 0..pk.n {
                let v = self.lv[(pk.lane + q) as usize];
                if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || v as usize >= ni {
                    continue;
                }
                if self.iown[v as usize] != p as u32 || self.iextr[v as usize] != VNONE {
                    continue;
                }
                let mut need_extr = is_froot || self.uses[v as usize] > self.inuse[v as usize];
                if !need_extr {
                    for j in ni..cur_n {
                        if !self.fixed[j - ni] && slp_inst_uses(b, b.insts[j], v) {
                            need_extr = true;
                            break;
                        }
                    }
                }
                if !need_extr {
                    continue;
                }
                if self.iblk[v as usize] != pb {
                    continue;
                }
                let mut dom_ok = true;
                if pat > v {
                    for u in v + 1..pat {
                        if slp_inst_uses(b, b.insts[u as usize], v) {
                            if self.iown[u as usize] == NONE || self.uses[u as usize] > self.inuse[u as usize] {
                                dom_ok = false;
                                break;
                            }
                        }
                    }
                }
                if dom_ok {
                    for j in ni..cur_n {
                        if !self.fixed[j - ni] && self.blk[j - ni] == pb && self.vec_at[j - ni] != NONE && self.vec_at[j - ni] <= pat && slp_inst_uses(
                            b,
                            b.insts[j],
                            v,
                        ) {
                            dom_ok = false;
                            break;
                        }
                    }
                }
                if !dom_ok {
                    continue;
                }
                let ex = self.make(
                    b,
                    Inst { op: O_VEXTRACT, ty: pk.ty, aux: q as u16, a: pk.vec, b: VNONE, c: VNONE },
                    pb,
                    pat,
                    true,
                );
                self.iextr[v as usize] = ex;
            }
        }
    }

    const fn lane_count(self: &Self, ty: u8) u32 {
        return scalar_lane_count(ty, self.vb);
    }

    // Discover horizontal reduction trees (`add`/`sub`/`mul`/`and`/`or`/`xor`/`fadd`/`fsub`
    // when associative, or `select`-based min/max) within block `k` (skipped for `b.ct`).
    // Flattens associative subtrees into leaves with sign masks (`tsign`), builds vector packs
    // across `n`-lane chunks, and commits only when weighted reduction savings beat tree cost.
    fn red_seeds(self: &mut Self, b: &Body, k: u32) {
        let bk = b.blocks[k as usize];
        if bk.len < 4 {
            return;
        }
        let mut any_cand = false;
        for i in bk.start..bk.start + bk.len - 1 {
            let t = b.insts[i as usize];
            if red_op_ok(t.op, t.ty, self.assoc, b.ct) {
                let n = self.lane_count(t.ty);
                if n == 0 {
                    continue;
                }
                let eb = type_bytes(t.ty, 8);
                if bk.len < VBYTES / eb {
                    continue;
                }
                if self.inner(b, t.a, k, t) || self.inner(b, t.b, k, t) || eb == 8 && (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 && t.a != VNONE && t.b != VNONE && b.insts[t.a as usize].op == b.insts[t.b as usize].op {
                    any_cand = true;
                    break;
                }
            } else if t.op == O_SELECT && red_minmax_ok(t.ty, self.vb, b.ct) {
                let eb = type_bytes(t.ty, 8);
                if bk.len < 2 * (VBYTES / eb) - 1 {
                    continue;
                }
                let (rk, ma, mb) = minmax_of(b, i);
                if rk != RK_OP && (self.inner_mm(b, ma, k, i, rk, t.ty) || self.inner_mm(b, mb, k, i, rk, t.ty)) {
                    any_cand = true;
                    break;
                }
            }
        }
        if !any_cand {
            return;
        }
        // Mark interior reduction nodes so flattening starts strictly at maximal tree roots.
        fill(&mut self.opened, bk.len as usize, false);
        for i in bk.start..bk.start + bk.len - 1 {
            let t = b.insts[i as usize];
            if red_op_ok(t.op, t.ty, self.assoc, b.ct) {
                if self.lane_count(t.ty) == 0 || bk.len < VBYTES / type_bytes(t.ty, 8) {
                    continue;
                }
                for o in [t.a, t.b] {
                    if self.inner(b, o, k, t) {
                        self.opened[(o - bk.start) as usize] = true;
                    }
                }
            } else if t.op == O_SELECT && red_minmax_ok(t.ty, self.vb, b.ct) {
                if bk.len < 2 * (VBYTES / type_bytes(t.ty, 8)) - 1 {
                    continue;
                }
                let (rk, ma, mb) = minmax_of(b, i);
                if rk != RK_OP {
                    for o in [ma, mb] {
                        if self.inner_mm(b, o, k, i, rk, t.ty) {
                            self.opened[(o - bk.start) as usize] = true;
                        }
                    }
                }
            }
        }
        for i in bk.start..bk.start + bk.len - 1 {
            let t = b.insts[i as usize];
            let mut rk = RK_OP;
            if red_op_ok(t.op, t.ty, self.assoc, b.ct) {} else if t.op == O_SELECT && red_minmax_ok(t.ty, self.vb, b.ct) {
                if bk.len < 2 * (VBYTES / type_bytes(t.ty, 8)) - 1 {
                    continue;
                }
                let (mk, _, _) = minmax_of(b, i);
                if mk == RK_OP {
                    continue;
                }
                rk = mk;
            } else {
                continue;
            }
            if self.iown[i as usize] != NONE || self.opened[(i - bk.start) as usize] {
                continue;
            }
            let n = self.lane_count(t.ty);
            if n == 0 {
                continue;
            }
            let eb = type_bytes(t.ty, 8);
            if bk.len < VBYTES / eb {
                continue;
            }
            if rk == RK_OP {
                if !self.inner(b, t.a, k, t) && !self.inner(b, t.b, k, t) {
                    if eb != 8 || (t.a & (VPARAM | VFLAG)) != 0 || (t.b & (VPARAM | VFLAG)) != 0 || t.a == VNONE || t.b == VNONE || b.insts[t.a as usize].op != b.insts[t.b as usize].op {
                        continue;
                    }
                }
            } else {
                let (_, ma, mb) = minmax_of(b, i);
                if !self.inner_mm(b, ma, k, i, rk, t.ty) && !self.inner_mm(b, mb, k, i, rk, t.ty) {
                    continue;
                }
            }
            // Flatten one reduction tree into leaf terms (`tmp`/`tsign`) and score vectorizing `got` leaves.
            let at = self.tmp.len();
            self.tsign.truncate(at);
            self.tuse.truncate(at);
            self.open.truncate(0);
            self.osign.truncate(0);
            self.open.push(i);
            self.osign.push(false);
            let mut steps: u32 = 0;
            while self.open.len() != 0 && steps <= 2 * bk.len + 1 {
                steps += 1;
                let v = self.open.pop().unwrap();
                let neg = self.osign.pop().unwrap();
                if rk == RK_OP {
                    if v == i || self.inner(b, v, k, t) {
                        let x = b.insts[v as usize];
                        let flip = x.op == O_SUB || x.op == O_FSUB;
                        self.open.push(x.b);
                        self.osign.push(neg != flip);
                        self.open.push(x.a);
                        self.osign.push(neg);
                    } else {
                        self.tmp.push(v);
                        self.tsign.push(neg);
                        self.tuse.push(1);
                    }
                } else {
                    let (_, ma, mb) = minmax_of(b, v);
                    let ucnt = ast::pick(self.uses[b.insts[v as usize].a as usize] == 1, 2u8, 1u8);
                    if self.inner_mm(b, mb, k, v, rk, t.ty) {
                        self.open.push(mb);
                        self.osign.push(false);
                    } else {
                        self.tmp.push(mb);
                        self.tsign.push(false);
                        self.tuse.push(ucnt);
                    }
                    if self.inner_mm(b, ma, k, v, rk, t.ty) {
                        self.open.push(ma);
                        self.osign.push(false);
                    } else {
                        self.tmp.push(ma);
                        self.tsign.push(false);
                        self.tuse.push(ucnt);
                    }
                }
            }
            let got = (self.tmp.len() - at) as u32;
            let size = type_bytes(t.ty, self.ptr);
            let one = got <= n && fit(got, n, size) == got;
            let np = if one {
                1u32
            } else {
                got / n
            };
            let rest = if one {
                0u32
            } else {
                got % n
            };
            if self.open.len() == 0 && got >= 2 && np != 0 {
                let np0 = self.packs.len();
                let nl0 = self.lv.len();
                let ne0 = self.eargs.len();
                let r0 = self.rpk.len() as u32;
                let mut keep = true;
                let per = (got - rest) / np;
                let mut neg_cost: i64 = 0;
                for q in 0..np {
                    let vp = self.build(b, at as u32 + q * per, per, t.ty, k, i, 0);
                    keep = keep && self.packs[vp as usize].kind != PK_SPLAT && self.packs[vp as usize].kind != PK_GATHER;
                    if !keep {
                        break;
                    }
                    let mut nmask: u64 = 0;
                    for j in 0..per {
                        if self.tsign[at + (q * per + j) as usize] {
                            nmask |= 1u64 << j as u64;
                        }
                    }
                    let all = if per >= 64 {
                        ~0u64
                    } else {
                        (1u64 << per as u64) - 1
                    };
                    if nmask == all {
                        neg_cost += 1;
                    } else if nmask != 0 {
                        neg_cost += ast::pick(is_int(t.ty), 2i64, 1i64);
                    }
                    self.rpk.push(vp);
                    self.rpneg.push(nmask);
                }
                for p in np0..self.packs.len() {
                    keep = keep && (self.packs[p].kind != PK_GATHER || self.consts(b, self.packs[p]));
                }
                let w = self.wgt[k as usize] as i64;
                let per_op = ast::pick(rk != RK_OP, 2i64, 1i64);
                let saved = (got - np - rest) as i64 * per_op * w - self.red_cost(t.ty, per) as i64 * w - neg_cost * w;
                for x in at..at + (got - rest) as usize {
                    self.use_lane(self.tmp[x], self.tuse[x]);
                }
                keep = keep && self.pays(b, np0, saved);
                if keep {
                    self.reds.push((i, r0, np));
                    self.rkind.push(rk);
                    self.rrest.push((self.rterm.len() as u32, rest));
                    for x in at + (got - rest) as usize..at + got as usize {
                        self.rterm.push(self.tmp[x]);
                        self.rtneg.push(self.tsign[x]);
                    }
                } else {
                    for x in at..at + (got - rest) as usize {
                        self.use_lane(self.tmp[x], -(self.tuse[x] as i32));
                    }
                    self.rpk.truncate(r0 as usize);
                    self.rpneg.truncate(r0 as usize);
                    self.drop_packs(b, np0, nl0, ne0);
                }
            }
            self.tmp.truncate(at);
            self.tsign.truncate(at);
            self.tuse.truncate(at);
        }
    }

    fn drop_packs(self: &mut Self, b: &Body, np0: usize, nl0: usize, ne0: usize) {
        for x in ne0..self.eargs.len() {
            self.use_edge(b, x, -1);
        }
        for p in np0..self.packs.len() {
            let pk = self.packs[p];
            if pk.kind == PK_OP || pk.kind == PK_ALTOP {
                self.use_operands(b, p as u32, -1);
            }
            if pk.kind != PK_OP && pk.kind != PK_ALTOP && pk.kind != PK_LOAD && pk.kind != PK_LOAD2 && pk.kind != PK_PARAM {
                continue;
            }
            for q in 0..pk.n {
                let v = self.lv[(pk.lane + q) as usize];
                if (v & VPARAM) != 0 {
                    if self.pown[(v & ~VPARAM) as usize] == p as u32 {
                        self.pown[(v & ~VPARAM) as usize] = NONE;
                    }
                } else if self.iown[v as usize] == p as u32 {
                    self.iown[v as usize] = NONE;
                }
            }
        }
        self.packs.truncate(np0);
        self.lv.truncate(nl0);
        self.eargs.truncate(ne0);
        self.esrc.truncate(ne0);
    }

    const fn inner(self: &Self, b: &Body, v: Value, k: u32, r: Inst) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || self.iblk[v as usize] != k || self.iown[v as usize] != NONE {
            return false;
        }
        let x = b.insts[v as usize];
        return red_base_op(x.op) == red_base_op(r.op) && x.ty == r.ty && self.uses[v as usize] == 1;
    }

    const fn inner_mm(self: &Self, b: &Body, v: Value, k: u32, parent: u32, rk: u8, ty: u8) bool {
        if (v & (VPARAM | VFLAG)) != 0 || v == VNONE || self.iblk[v as usize] != k || self.iown[v as usize] != NONE {
            return false;
        }
        let (vk, _, _) = minmax_of(b, v);
        if vk != rk || b.insts[v as usize].ty != ty {
            return false;
        }
        let ps = b.insts[parent as usize];
        let pc = b.insts[ps.a as usize];
        let pu = (pc.a == v) as u32 + (pc.b == v) as u32 + (ps.b == v) as u32 + (ps.c == v) as u32;
        return self.uses[v as usize] == pu;
    }

    fn edge_seeds(self: &mut Self, b: &Body, k: u32) {
        let bk = b.blocks[k as usize];
        let na = bk.param_len as u32;
        if na < 2 || na > ARGS_MAX {
            return;
        }
        for j in self.in_at[k as usize]..self.in_at[k as usize + 1] {
            let e = self.ins[j as usize];
            for q in 0..na {
                let p = bk.param_start + q;
                let ty = b.params[p as usize];
                let n = self.lane_count(ty);
                let x = b.edge_arg(e, q);
                if self.pown[p as usize] != NONE || n == 0 || na < VBYTES / type_bytes(ty, self.ptr) || !plain_load(
                    b,
                    x,
                    ty,
                ) {
                    continue;
                }
                let (root, off) = address(b, b.insts[x as usize]);
                let size = type_bytes(ty, self.ptr) as i64;
                let at = self.tmp.len();
                self.tmp.push(VPARAM | p);
                let mut got: u32 = 1;
                while got < n {
                    let mut found = NONE;
                    for q2 in 0..na {
                        let p2 = bk.param_start + q2;
                        let y = b.edge_arg(e, q2);
                        if q2 == q || self.pown[p2 as usize] != NONE || b.params[p2 as usize] != ty || !plain_load(
                            b,
                            y,
                            ty,
                        ) {
                            continue;
                        }
                        let (r2, o2) = address(b, b.insts[y as usize]);
                        if r2 == root && o2 == off + got as i64 * size {
                            found = p2;
                            break;
                        }
                    }
                    if found == NONE {
                        break;
                    }
                    self.tmp.push(VPARAM | found);
                    got += 1;
                }
                let m = fit(got, n, size as u32);
                if m != 0 && self.packs.len() < PACKS_MAX {
                    let _ = self.build(b, at as u32, m, ty, NONE, NONE, 0);
                }
                self.tmp.truncate(at);
            }
        }
    }

    fn store_seeds(self: &mut Self, b: &Body, k: u32) {
        let rejected = self.store_seeds_pass(b, k, false);
        if rejected >= 2 {
            let _ = self.store_seeds_pass(b, k, true);
        }
    }

    fn store_seeds_pass(self: &mut Self, b: &Body, k: u32, batch: bool) u32 {
        let bk = b.blocks[k as usize];
        let end = bk.start + bk.len - 1;
        let mut sc1: u32 = 0;
        let mut sc2: u32 = 0;
        let mut sc4: u32 = 0;
        let mut sc8: u32 = 0;
        for i in bk.start..end {
            let t = b.insts[i as usize];
            if t.op != O_STORE || (t.aux & MEM_VOLATILE) != 0 || self.sclaim[i as usize] {
                continue;
            }
            let ty = b.type_of(t.b);
            if ty == T_I8 {
                sc1 += 1;
            } else if ty == T_I16 {
                sc2 += 1;
            } else if ty == T_I32 || ty == T_F32 {
                sc4 += 1;
            } else if ty == T_I64 || ty == T_F64 {
                sc8 += 1;
            }
        }
        if sc1 < VBYTES && sc2 < VBYTES / 2 && sc4 < VBYTES / 4 && sc8 < VBYTES / 8 {
            return 0;
        }
        let np_b = self.packs.len();
        let nl_b = self.lv.len();
        let ne_b = self.eargs.len();
        let ns_b = self.stores.len();
        let ng_b = self.groups.len();
        let mut saved_b: i64 = 0;
        let mut rejected: u32 = 0;
        for i in bk.start..end {
            let t = b.insts[i as usize];
            if t.op != O_STORE || (t.aux & MEM_VOLATILE) != 0 || self.sclaim[i as usize] {
                continue;
            }
            let ty = b.type_of(t.b);
            let n = self.lane_count(ty);
            if n == 0 {
                continue;
            }
            let enough = if ty == T_I8 {
                sc1 >= VBYTES
            } else if ty == T_I16 {
                sc2 >= VBYTES / 2
            } else if ty == T_I32 || ty == T_F32 {
                sc4 >= VBYTES / 4
            } else {
                sc8 >= VBYTES / 8
            };
            if !enough {
                continue;
            }
            let (root, off) = address(b, t);
            if self.gp_in_regs(b, root) {
                continue;
            }
            let reg_store = self.in_regs(b, root);
            if reg_store && batch {
                continue;
            }
            let size = type_bytes(ty, self.ptr) as i64;
            let at = self.tmp.len();
            let sat = self.stores.len();
            self.tmp.push(t.b);
            self.stores.push(i);
            let lo = bk.start.max(i.max(SPAN_MAX) - SPAN_MAX);
            let hi = end.min(i + SPAN_MAX + 1);
            let mut got: u32 = 1;
            while got < n {
                let mut found = NONE;
                for j in lo..hi {
                    let u = b.insts[j as usize];
                    if j != i && u.op == O_STORE && (u.aux & MEM_VOLATILE) == 0 && !self.sclaim[j as usize] && b.type_of(
                        u.b,
                    ) == ty {
                        let (r2, o2) = address(b, u);
                        if r2 == root && o2 == off + got as i64 * size {
                            found = j;
                            break;
                        }
                    }
                }
                if found == NONE {
                    break;
                }
                self.tmp.push(b.insts[found as usize].b);
                self.stores.push(found);
                got += 1;
            }
            let mut m = fit(got, n, size as u32);
            if !reg_store && m != 0 && self.crosses_reg_part(b, root, off, m as i64 * size) {
                while m != 0 && self.crosses_reg_part(b, root, off, m as i64 * size) {
                    m = fit(m - 1, n, size as u32);
                }
            }
            let mut last = NONE;
            if reg_store {
                let mut max_v: u32 = 0;
                let mut min_s = NONE;
                let mut ok_v = m != 0;
                for q in 0..m {
                    let v = self.tmp[at + q as usize];
                    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || self.iblk[v as usize] != k {
                        ok_v = false;
                        break;
                    }
                    max_v = max_v.max(v);
                    min_s = min_s.min(self.stores[sat + q as usize]);
                }
                if ok_v && min_s > max_v {
                    last = max_v;
                } else {
                    m = 0;
                }
            } else {
                while m != 0 {
                    last = self.group_last(b, sat, m);
                    if last != NONE {
                        break;
                    }
                    m = fit(m - 1, n, size as u32);
                }
            }
            let np0 = self.packs.len();
            let nl0 = self.lv.len();
            let ne0 = self.eargs.len();
            let vp = if m != 0 {
                self.build(b, at as u32, m, ty, k, last, 0)
            } else {
                NONE
            };
            if vp != NONE {
                self.cand = true;
            }
            let mut keep = vp != NONE && if reg_store {
                self.packs[vp as usize].kind == PK_OP || self.packs[vp as usize].kind == PK_ALTOP
            } else {
                self.packs[vp as usize].kind != PK_SPLAT && self.packs[vp as usize].kind != PK_GATHER
            };
            if keep {
                if reg_store {
                    for q in 0..m {
                        let cq = self.tmp[at + q as usize];
                        self.use_lane(cq, self.uses[cq as usize] as i32);
                    }
                    keep = self.pays(b, np0, -(m as i64) * self.wgt[k as usize] as i64);
                    if !keep {
                        for q in 0..m {
                            let cq = self.tmp[at + q as usize];
                            self.use_lane(cq, -(self.uses[cq as usize] as i32));
                        }
                    }
                } else {
                    let saved = (m - 1) as i64 * self.wgt[k as usize] as i64 / ast::pick(self.pairs, 2i64, 1);
                    for q in 0..m {
                        self.use_lane(self.tmp[at + q as usize], 1);
                    }
                    if batch {
                        saved_b += saved;
                    } else {
                        keep = self.pays(b, np0, saved);
                        if !keep {
                            rejected += 1;
                            for q in 0..m {
                                self.use_lane(self.tmp[at + q as usize], -1);
                            }
                        }
                    }
                }
            }
            self.tmp.truncate(at);
            if !keep {
                self.drop_packs(b, np0, nl0, ne0);
                self.stores.truncate(sat);
                continue;
            }
            self.stores.truncate(sat + m as usize);
            for q in sat..self.stores.len() {
                self.sclaim[self.stores[q] as usize] = true;
            }
            if reg_store {
                self.froots.push(vp);
                self.stores.truncate(sat);
            } else {
                self.groups.push((sat as u32, vp));
            }
        }
        if batch && self.groups.len() > ng_b && !self.pays(b, np_b, saved_b) {
            for q in ns_b..self.stores.len() {
                let s = self.stores[q];
                self.use_lane(b.insts[s as usize].b, -1);
                self.sclaim[s as usize] = false;
            }
            self.groups.truncate(ng_b);
            self.stores.truncate(ns_b);
            self.drop_packs(b, np_b, nl_b, ne_b);
        }
        return rejected;
    }

    fn insert_seeds(self: &mut Self, b: &Body, k: u32) {
        let bk = b.blocks[k as usize];
        for i in bk.start..bk.start + bk.len - 1 {
            let t = b.insts[i as usize];
            if t.op != O_VINSERT || self.uses[i as usize] <= self.ins_a[i as usize] {
                continue;
            }
            let ty = lane_type(t.ty);
            let n = lanes(t.ty);
            if n < 2 || n != self.lane_count(ty) || type_bytes(t.ty, self.ptr) != n * type_bytes(ty, self.ptr) {
                continue;
            }
            let at = self.tmp.len();
            for _ in 0..n {
                self.tmp.push(VNONE);
            }
            let all = if n >= 64 {
                ~0u64
            } else {
                (1u64 << n as u64) - 1
            };
            let mut set: u64 = 0;
            let mut v = i;
            for _ in 0..2 * n {
                if set == all || v == VNONE || (v & (VPARAM | VFLAG)) != 0 || b.insts[v as usize].op != O_VINSERT {
                    break;
                }
                let s = b.insts[v as usize];
                let bit = 1u64 << s.aux as u64;
                if (set & bit) == 0 {
                    set |= bit;
                    self.tmp[at + s.aux as usize] = s.b;
                }
                v = s.a;
            }
            if set != all {
                self.tmp.truncate(at);
                continue;
            }
            let np0 = self.packs.len();
            let nl0 = self.lv.len();
            let ne0 = self.eargs.len();
            let vp = self.build(b, at as u32, n, ty, k, i, 0);
            let kind = self.packs[vp as usize].kind;
            let mut keep = kind != PK_SPLAT && kind != PK_GATHER;
            if keep {
                for q in 0..n {
                    self.use_lane(self.tmp[at + q as usize], 1);
                }
                keep = self.pays(b, np0, n as i64 * self.wgt[k as usize] as i64);
                if !keep {
                    for q in 0..n {
                        self.use_lane(self.tmp[at + q as usize], -1);
                    }
                }
            }
            self.tmp.truncate(at);
            if !keep {
                self.drop_packs(b, np0, nl0, ne0);
                continue;
            }
            self.bvs.push((i, vp));
        }
    }

    fn fdiv_seeds(self: &mut Self, b: &Body, k: u32) {
        let bk = b.blocks[k as usize];
        if bk.len < 4 {
            return;
        }
        let end = bk.start + bk.len - 1;
        for pass in 0..2u32 {
            let want_op = ast::pick(pass == 0, O_FDIV, O_FSQRT);
            for i in bk.start..end {
                let t = b.insts[i as usize];
                if t.op != want_op || t.ty != T_F64 && t.ty != T_F32 || self.iown[i as usize] != NONE || self.uses[i as usize] == 0 {
                    continue;
                }
                let n = self.lane_count(t.ty);
                if n < 2 {
                    continue;
                }
                let size = type_bytes(t.ty, self.ptr);
                let at = self.tmp.len();
                self.tmp.push(i);
                let hi = end.min(i + 256);
                let mut scan_u = i + 1;
                for j in i + 1..hi {
                    if self.tmp.len() - at >= n as usize {
                        break;
                    }
                    let mut blocked = false;
                    while scan_u <= j {
                        let ut = b.insts[scan_u as usize];
                        for q in at..self.tmp.len() {
                            if slp_inst_uses(b, ut, self.tmp[q]) {
                                blocked = true;
                                break;
                            }
                        }
                        if blocked {
                            break;
                        }
                        scan_u += 1;
                    }
                    if blocked {
                        break;
                    }
                    let u = b.insts[j as usize];
                    if u.op == want_op && u.ty == t.ty && self.iown[j as usize] == NONE && self.uses[j as usize] > 0 {
                        self.tmp.push(j);
                    }
                }
                let got = (self.tmp.len() - at) as u32;
                let m = fit(got, n, size);
                if m == 0 {
                    self.tmp.truncate(at);
                    continue;
                }
                let last = self.tmp[at + m as usize - 1];
                let np0 = self.packs.len();
                let nl0 = self.lv.len();
                let ne0 = self.eargs.len();
                let vp = self.build(b, at as u32, m, t.ty, k, last, 0);
                let mut keep = self.packs[vp as usize].kind == PK_OP;
                if keep {
                    for q in 0..m {
                        let cq = self.tmp[at + q as usize];
                        self.use_lane(cq, self.uses[cq as usize] as i32);
                    }
                    keep = self.pays(b, np0, -(m as i64) * self.wgt[k as usize] as i64);
                    if !keep {
                        for q in 0..m {
                            let cq = self.tmp[at + q as usize];
                            self.use_lane(cq, -(self.uses[cq as usize] as i32));
                        }
                    }
                }
                self.tmp.truncate(at);
                if !keep {
                    self.drop_packs(b, np0, nl0, ne0);
                    continue;
                }
                self.froots.push(vp);
            }
        }
    }

    const fn group_last(self: &mut Self, b: &Body, sat: usize, m: u32) u32 {
        let mut last: u32 = 0;
        for q in 0..m {
            last = last.max(self.stores[sat + q as usize]);
        }
        for q in 0..m {
            let s = self.stores[sat + q as usize];
            for u in s + 1..last {
                if !touches(b.insts[u as usize]) || self.apart(b, s, u) {
                    continue;
                }
                let mut lane = false;
                for r in 0..m {
                    lane = lane || self.stores[sat + r as usize] == u;
                }
                if !lane {
                    return NONE;
                }
            }
        }
        return last;
    }

    // Recursively build an SLP pack tree for `n` lanes `self.tmp[at..at + n]` of type `ty`,
    // bounded by `DEPTH_MAX` and `PACKS_MAX`. Recognizes splats, existing-pack reuse/permutations,
    // same-block parameters, vector extracts, contiguous/permuted/stride-2 loads, alternating
    // add/sub (`PK_ALTOP`), identity-padded ops, and commutative operand alignment; falls back to `PK_GATHER`.
    fn build(self: &mut Self, b: &Body, at: u32, n: u32, ty: u8, ublk: u32, uat: u32, depth: u32) u32 {
        let l0 = self.tmp[at as usize];
        let mut same = true;
        for q in 1..n {
            same = same && self.tmp[(at + q) as usize] == l0;
        }
        if same {
            return self.add(PK_SPLAT, ty, at, n, ublk, uat);
        }
        if depth >= DEPTH_MAX || self.packs.len() >= PACKS_MAX {
            return self.add(PK_GATHER, ty, at, n, ublk, uat);
        }
        let o = self.owner(l0);
        if o != NONE {
            if self.same_lanes(o, at, n) {
                return o;
            }
            let s = self.perm_of(o, at, n, ty);
            return if s != 0 {
                self.add_perm(o, s, ty, at, n, ublk, uat)
            } else {
                self.add(PK_GATHER, ty, at, n, ublk, uat)
            };
        }
        let top = self.tmp.len();
        if self.params_of_one_block(b, at, n, ty) {
            let p = self.add(PK_PARAM, ty, at, n, NONE, NONE);
            for q in 0..n {
                self.pown[(self.tmp[(at + q) as usize] & ~VPARAM) as usize] = p;
            }
            let k = self.pblk[(l0 & ~VPARAM) as usize];
            let ps = b.blocks[k as usize].param_start;
            for j in self.in_at[k as usize]..self.in_at[k as usize + 1] {
                let e = self.ins[j as usize];
                for q in 0..n {
                    self.tmp.push(b.edge_arg(e, (self.tmp[(at + q) as usize] & ~VPARAM) - ps));
                }
                let ap = self.build(b, top as u32, n, ty, self.insrc[j as usize], NONE, depth + 1);
                self.tmp.truncate(top);
                self.eargs.push((p, e, ap));
                self.esrc.push(self.insrc[j as usize]);
                self.use_edge(b, self.eargs.len() - 1, 1);
            }
            return p;
        }
        let e = self.extr_pack(b, at, n, ty, ublk, uat);
        if e != NONE {
            return e;
        }
        // Check isomorphic op/load packs, permuted or stride-2 (`PK_LOAD2`) loads, and identity padding.
        let mut kind = self.isomorphic(b, at, n, ty);
        if kind == 0 && plain_load(b, l0, ty) {
            for s in 1..2 * n {
                if !perm_ok(n, type_bytes(ty, self.ptr), s) {
                    continue;
                }
                for q in 0..n {
                    self.tmp.push(self.tmp[(at + perm_back(n, s, q)) as usize]);
                }
                let ok = self.isomorphic(b, top as u32, n, ty) == PK_LOAD;
                let lp = if ok {
                    self.build(b, top as u32, n, ty, ublk, uat, depth + 1)
                } else {
                    NONE
                };
                self.tmp.truncate(top);
                if lp != NONE {
                    return self.add_perm(lp, s, ty, at, n, ublk, uat);
                }
            }
            let s2 = self.stride2_load(b, at, n, ty);
            if s2 != 0 {
                let p = self.add(PK_LOAD2, ty, at, n, NONE, NONE);
                let mut tpl = VNONE;
                for q in 0..n {
                    let v = self.tmp[(at + q) as usize];
                    self.iown[v as usize] = p;
                    tpl = tpl.min(v);
                }
                self.packs.index_mut(p as usize).a = s2 - 1;
                self.packs.index_mut(p as usize).tpl = tpl;
                self.packs.index_mut(p as usize).real = n;
                return p;
            }
        }
        let mut ids: u64 = 0;
        if kind == 0 {
            ids = self.identity(b, at, n, ty);
            if ids == 0 {
                return self.add(PK_GATHER, ty, at, n, ublk, uat);
            }
            kind = PK_OP;
        }
        let p = self.add(kind, ty, at, n, NONE, NONE);
        let mut last: u32 = 0;
        let mut tpl = VNONE;
        for q in 0..n {
            let v = self.tmp[(at + q) as usize];
            if (ids >> q as u64 & 1) == 0 {
                self.iown[v as usize] = p;
                last = last.max(v);
                tpl = tpl.min(v);
            }
        }
        self.packs.index_mut(p as usize).tpl = tpl;
        self.packs.index_mut(p as usize).real = n - ids.count_ones() as u32;
        if kind == PK_LOAD {
            return p;
        }
        self.use_operands(b, p, 1);
        let top_op = b.insts[tpl as usize].op;
        if kind == PK_ALTOP {
            for q in 0..n {
                self.tmp.push(b.insts[self.tmp[(at + q) as usize] as usize].a);
            }
            let pa = self.build(b, top as u32, n, ty, self.iblk[last as usize], last, depth + 1);
            self.tmp.truncate(top);
            self.packs.index_mut(p as usize).a = pa;
            for q in 0..n {
                self.tmp.push(b.insts[self.tmp[(at + q) as usize] as usize].b);
            }
            let pb = self.build(b, top as u32, n, ty, self.iblk[last as usize], last, depth + 1);
            self.tmp.truncate(top);
            self.packs.index_mut(p as usize).b = pb;
            return p;
        }
        if top_op == O_SELECT {
            for q in 0..n {
                self.tmp.push(b.insts[self.tmp[(at + q) as usize] as usize].b);
            }
            let pa = self.build(b, top as u32, n, ty, self.iblk[last as usize], last, depth + 1);
            self.tmp.truncate(top);
            self.packs.index_mut(p as usize).a = pa;
            for q in 0..n {
                self.tmp.push(b.insts[self.tmp[(at + q) as usize] as usize].c);
            }
            let pb = self.build(b, top as u32, n, ty, self.iblk[last as usize], last, depth + 1);
            self.tmp.truncate(top);
            self.packs.index_mut(p as usize).b = pb;
            return p;
        }
        if top_op == O_FMA {
            for q in 0..n {
                self.tmp.push(b.insts[self.tmp[(at + q) as usize] as usize].a);
            }
            let pa = self.build(b, top as u32, n, ty, self.iblk[last as usize], last, depth + 1);
            self.tmp.truncate(top);
            self.packs.index_mut(p as usize).a = pa;
            for q in 0..n {
                self.tmp.push(b.insts[self.tmp[(at + q) as usize] as usize].b);
            }
            let pb = self.build(b, top as u32, n, ty, self.iblk[last as usize], last, depth + 1);
            self.tmp.truncate(top);
            self.packs.index_mut(p as usize).b = pb;
            for q in 0..n {
                self.tmp.push(b.insts[self.tmp[(at + q) as usize] as usize].c);
            }
            let pc = self.build(b, top as u32, n, ty, self.iblk[last as usize], last, depth + 1);
            self.tmp.truncate(top);
            self.packs.index_mut(p as usize).c = pc;
            return p;
        }
        if top_op == O_BITCAST || top_op >= O_SEXT && top_op <= O_UITOFP {
            let src_ty = b.type_of(b.insts[tpl as usize].a);
            for q in 0..n {
                self.tmp.push(b.insts[self.tmp[(at + q) as usize] as usize].a);
            }
            let pa = self.build(b, top as u32, n, src_ty, self.iblk[last as usize], last, depth + 1);
            self.tmp.truncate(top);
            self.packs.index_mut(p as usize).a = pa;
            return p;
        }
        // Align commutative binary operands across lanes by adjacency/constant score before recursing.
        let mut swaps: u64 = 0;
        if !unary(top_op) && slp_comm_op(top_op, self.assoc) && n <= 64 {
            let size = type_bytes(ty, self.ptr) as i64;
            let mut q0 = n;
            let mut a0 = VNONE;
            let mut b0 = VNONE;
            for q in 0..n {
                if (ids >> q as u64 & 1) == 0 {
                    let t = b.insts[self.tmp[(at + q) as usize] as usize];
                    q0 = q;
                    a0 = t.a;
                    b0 = t.b;
                    if ids != 0 && lane_bits(b, a0).is_some() && lane_bits(b, b0).is_none() {
                        swaps |= 1u64 << q as u64;
                        a0 = t.b;
                        b0 = t.a;
                    }
                    break;
                }
            }
            for q in q0 + 1..n {
                if (ids >> q as u64 & 1) != 0 {
                    continue;
                }
                let t = b.insts[self.tmp[(at + q) as usize] as usize];
                let dq = (q - q0) as i64;
                let keep_sc = self.lane_match(b, a0, t.a, dq, size, ty) + self.lane_match(b, b0, t.b, dq, size, ty) + ast::pick(
                    ids != 0 && lane_bits(b, t.b).is_some(),
                    4u32,
                    0,
                );
                let swap_sc = self.lane_match(b, a0, t.b, dq, size, ty) + self.lane_match(b, b0, t.a, dq, size, ty) + ast::pick(
                    ids != 0 && lane_bits(b, t.a).is_some(),
                    4u32,
                    0,
                );
                if swap_sc > keep_sc {
                    swaps |= 1u64 << q as u64;
                }
            }
        }
        for q in 0..n {
            let v = self.tmp[(at + q) as usize];
            self.tmp.push(
                if (ids >> q as u64 & 1) != 0 {
                    v
                } else if (swaps >> q as u64 & 1) != 0 {
                    b.insts[v as usize].b
                } else {
                    b.insts[v as usize].a
                },
            );
        }
        let pa = self.build(b, top as u32, n, ty, self.iblk[last as usize], last, depth + 1);
        self.tmp.truncate(top);
        self.packs.index_mut(p as usize).a = pa;
        if !unary(top_op) {
            for q in 0..n {
                let v = self.tmp[(at + q) as usize];
                self.tmp.push(
                    if (ids >> q as u64 & 1) != 0 {
                        VNONE
                    } else if (swaps >> q as u64 & 1) != 0 {
                        b.insts[v as usize].a
                    } else {
                        b.insts[v as usize].b
                    },
                );
            }
            let pb = self.build(b, top as u32, n, ty, self.iblk[last as usize], last, depth + 1);
            self.tmp.truncate(top);
            self.packs.index_mut(p as usize).b = pb;
        }
        return p;
    }

    fn extr_pack(self: &mut Self, b: &Body, at: u32, n: u32, ty: u8, ublk: u32, uat: u32) u32 {
        let vt = vec_type(ty, n);
        let mut x0 = VNONE;
        let mut x1 = VNONE;
        for q in 0..n {
            let (x, _, _) = extract_src(b, self.tmp[(at + q) as usize]);
            if x == VNONE || b.type_of(x) != vt {
                return NONE;
            }
            if x0 == VNONE || x0 == x {
                x0 = x;
            } else if x1 == VNONE || x1 == x {
                x1 = x;
            } else {
                return NONE;
            }
        }
        let p = self.add(PK_EXTR, ty, at, n, ublk, uat);
        self.packs.index_mut(p as usize).a = x0;
        self.packs.index_mut(p as usize).b = x1;
        return p;
    }

    const fn extr_cost(self: &Self, b: &Body, pk: Pack) u64 {
        let mut order = pk.b == VNONE;
        let mut mark = false;
        for q in 0..pk.n {
            let (x, j, m) = extract_src(b, self.lv[(pk.lane + q) as usize]);
            order = order && x == pk.a && j == q;
            mark = mark || m;
        }
        return (!order) as u64 + mark as u64;
    }

    fn add(self: &mut Self, kind: u8, ty: u8, at: u32, n: u32, blk: u32, uat: u32) u32 {
        let lane = self.lv.len() as u32;
        for q in 0..n {
            self.lv.push(self.tmp[(at + q) as usize]);
        }
        self.packs.push(
            Pack {
                kind: kind,
                ty: ty,
                n: n,
                lane: lane,
                a: NONE,
                b: NONE,
                c: NONE,
                blk: blk,
                at: uat,
                vec: VNONE,
                tpl: self.tmp[at as usize],
                real: n,
            },
        );
        return self.packs.len() as u32 - 1;
    }

    const fn owner(self: &Self, v: Value) u32 {
        if v == VNONE || (v & VFLAG) != 0 {
            return NONE;
        }
        if (v & VPARAM) != 0 {
            return self.pown[(v & ~VPARAM) as usize];
        }
        return self.iown[v as usize];
    }

    const fn same_lanes(self: &Self, p: u32, at: u32, n: u32) bool {
        let pk = self.packs[p as usize];
        if pk.n != n {
            return false;
        }
        for q in 0..n {
            if self.lv[(pk.lane + q) as usize] != self.tmp[(at + q) as usize] {
                return false;
            }
        }
        return true;
    }

    const fn perm_of(self: &Self, p: u32, at: u32, n: u32, ty: u8) u32 {
        let pk = self.packs[p as usize];
        if pk.n != n {
            return 0;
        }
        for s in 1..2 * n + 2 {
            let mut all = perm_ok(n, type_bytes(ty, self.ptr), s);
            for q in 0..n {
                all = all && self.lv[(pk.lane + perm_lane(n, s, q)) as usize] == self.tmp[(at + q) as usize];
            }
            if all {
                return s;
            }
        }
        return 0;
    }

    fn add_perm(self: &mut Self, src: u32, s: u32, ty: u8, at: u32, n: u32, ublk: u32, uat: u32) u32 {
        let p = self.add(PK_PERM, ty, at, n, ublk, uat);
        self.packs.index_mut(p as usize).a = src;
        self.packs.index_mut(p as usize).b = s;
        return p;
    }

    const fn params_of_one_block(self: &Self, b: &Body, at: u32, n: u32, ty: u8) bool {
        let l0 = self.tmp[at as usize];
        for q in 0..n {
            let v = self.tmp[(at + q) as usize];
            if v == VNONE || (v & VPARAM) == 0 || (v & VFLAG) != 0 {
                return false;
            }
            let p = v & ~VPARAM;
            if self.pown[p as usize] != NONE || b.params[p as usize] != ty || self.pblk[p as usize] == 0 || self.pblk[p as usize] != self.pblk[(l0 & ~VPARAM) as usize] {
                return false;
            }
            for r in 0..q {
                if self.tmp[(at + r) as usize] == v {
                    return false;
                }
            }
        }
        return true;
    }

    const fn stride2_load(self: &mut Self, b: &Body, at: u32, n: u32, ty: u8) u32 {
        let size = type_bytes(ty, self.ptr) as i64;
        if n < 2 || (n & n - 1) != 0 || size == 0 || ty == T_I128 || !(is_int(ty) || is_float(ty)) || n as i64 * size > self.vb as i64 {
            return 0;
        }
        let l0 = self.tmp[at as usize];
        let mut lo = NONE;
        let mut hi: u32 = 0;
        for q in 0..n {
            let v = self.tmp[(at + q) as usize];
            if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || self.iown[v as usize] != NONE {
                return 0;
            }
            for r in 0..q {
                if self.tmp[(at + r) as usize] == v {
                    return 0;
                }
            }
            lo = lo.min(v);
            hi = hi.max(v);
        }
        let t0 = b.insts[l0 as usize];
        if t0.op != O_LOAD || (t0.aux & MEM_VOLATILE) != 0 || hi - lo > SPAN_MAX {
            return 0;
        }
        let k = self.iblk[l0 as usize];
        for q in 0..n {
            let v = self.tmp[(at + q) as usize];
            let t = b.insts[v as usize];
            if t.op != O_LOAD || t.ty != ty || (t.aux & 0xFFF0u16) != (t0.aux & 0xFFF0u16) || self.iblk[v as usize] != k {
                return 0;
            }
        }
        let (root, off) = address(b, t0);
        if self.in_regs(b, root) || self.crosses_reg_part(b, root, off, 2 * n as i64 * size) {
            return 0;
        }
        for q in 1..n {
            let (r2, o2) = address(b, b.insts[self.tmp[(at + q) as usize] as usize]);
            if r2 != root || o2 != off + q as i64 * 2 * size {
                return 0;
            }
        }
        for q in 0..n {
            let v = self.tmp[(at + q) as usize];
            for i in lo + 1..v {
                if writes_memory(b.insts[i as usize]) && !self.apart(b, i, v) {
                    return 0;
                }
            }
        }
        let span = 2 * n as i64 * size;
        let bk = b.blocks[k as usize];
        let win_lo = bk.start.max(lo.saturating_sub(SPAN_MAX));
        let win_hi = (bk.start + bk.len).min(hi + SPAN_MAX + 1);
        for par in 0u32..2u32 {
            let base = off - par as i64 * size;
            if base < i32::MIN as i64 || base + n as i64 * size > i32::MAX as i64 {
                continue;
            }
            // Local stack slot proves dereferenceability directly when the full 2*n-lane window fits.
            if (root & (VPARAM | VFLAG)) == 0 && root != VNONE && b.insts[root as usize].op == O_SLOTADDR {
                let ssz = b.slots[b.insts[root as usize].a as usize].size as i64;
                if base >= 0 && base + span <= ssz {
                    return par + 1;
                }
            }
            let need_off = ast::pick(par == 0, off + (2 * n as i64 - 1) * size, off - size);
            for w in win_lo..win_hi {
                let tw = b.insts[w as usize];
                if tw.op != O_LOAD || (tw.aux & MEM_VOLATILE) != 0 || tw.ty != ty {
                    continue;
                }
                let (rw, ow) = address(b, tw);
                if rw != root || ow != need_off {
                    continue;
                }
                let a_i = lo.min(w);
                let b_i = hi.max(w);
                let mut safe = true;
                for j in a_i..b_i {
                    let tj = b.insts[j as usize];
                    if tj.op == O_PANIC || tj.op == O_UDIV || tj.op == O_SDIV || tj.op == O_UREM || tj.op == O_SREM || writes_memory(
                        tj,
                    ) {
                        safe = false;
                        break;
                    }
                }
                if safe {
                    return par + 1;
                }
            }
        }
        return 0;
    }

    const fn isomorphic(self: &mut Self, b: &Body, at: u32, n: u32, ty: u8) u8 {
        let l0 = self.tmp[at as usize];
        let mut lo = NONE;
        let mut hi: u32 = 0;
        for q in 0..n {
            let v = self.tmp[(at + q) as usize];
            if v == VNONE || (v & (VPARAM | VFLAG)) != 0 || self.iown[v as usize] != NONE {
                return 0;
            }
            for r in 0..q {
                if self.tmp[(at + r) as usize] == v {
                    return 0;
                }
            }
            lo = lo.min(v);
            hi = hi.max(v);
        }
        let t0 = b.insts[l0 as usize];
        let mut same_op = true;
        let mut alt_int = is_int(ty) && (t0.op == O_ADD || t0.op == O_SUB);
        let mut alt_flt = is_float(ty) && (t0.op == O_FADD || t0.op == O_FSUB);
        for q in 0..n {
            let v = self.tmp[(at + q) as usize];
            let t = b.insts[v as usize];
            let flags = ast::pick(t0.op == O_LOAD, 0xFFF0u16, 0xFFFFu16);
            if t.ty != ty || (t.aux & flags) != (t0.aux & flags) || self.iblk[v as usize] != self.iblk[l0 as usize] {
                return 0;
            }
            if t.op != t0.op {
                same_op = false;
            }
            alt_int = alt_int && (t.op == O_ADD || t.op == O_SUB);
            alt_flt = alt_flt && (t.op == O_FADD || t.op == O_FSUB);
        }
        if !same_op {
            if alt_int || alt_flt {
                return PK_ALTOP;
            }
            return 0;
        }
        if t0.op == O_LOAD {
            if (t0.aux & MEM_VOLATILE) != 0 || hi - lo > SPAN_MAX {
                return 0;
            }
            let (root, off) = address(b, t0);
            let size = type_bytes(ty, self.ptr) as i64;
            if self.in_regs(b, root) || self.crosses_reg_part(b, root, off, n as i64 * size) {
                return 0;
            }
            for q in 1..n {
                let (r2, o2) = address(b, b.insts[self.tmp[(at + q) as usize] as usize]);
                if r2 != root || o2 != off + q as i64 * size {
                    return 0;
                }
            }
            for q in 0..n {
                let v = self.tmp[(at + q) as usize];
                for i in lo + 1..v {
                    if writes_memory(b.insts[i as usize]) && !self.apart(b, i, v) {
                        return 0;
                    }
                }
            }
            return PK_LOAD;
        }
        let op = t0.op;
        if op == O_SELECT {
            if b.ct || !(is_int(ty) || is_float(ty)) || self.owner(t0.a) != NONE {
                return 0;
            }
            for q in 1..n {
                if b.insts[self.tmp[(at + q) as usize] as usize].a != t0.a {
                    return 0;
                }
            }
            return PK_OP;
        }
        if is_int(ty) && ty != T_I8 && (op == O_SHL || op == O_LSHR || op == O_ASHR && (ty == T_I16 || ty == T_I32)) {
            let k0 = const_bits(b, t0.b);
            if k0.is_none() || k0.unwrap() >= type_bits(ty, self.ptr) as u64 {
                return 0;
            }
            for q in 1..n {
                let kq = const_bits(b, b.insts[self.tmp[(at + q) as usize] as usize].b);
                if kq.is_none() || kq.unwrap() != k0.unwrap() {
                    return 0;
                }
            }
            return PK_OP;
        }
        if op == O_BITCAST {
            let st = b.type_of(t0.a);
            if !(st == T_I32 || st == T_F32 || st == T_I64 || st == T_F64) || type_bytes(st, self.ptr) != type_bytes(
                ty,
                self.ptr,
            ) {
                return 0;
            }
            for q in 1..n {
                if b.type_of(b.insts[self.tmp[(at + q) as usize] as usize].a) != st {
                    return 0;
                }
            }
            return PK_OP;
        }
        if op >= O_SEXT && op <= O_UITOFP {
            let st = b.type_of(t0.a);
            if !self.conv_ok(op, st, ty, n) {
                return 0;
            }
            for q in 1..n {
                if b.type_of(b.insts[self.tmp[(at + q) as usize] as usize].a) != st {
                    return 0;
                }
            }
            return PK_OP;
        }
        let int_op = op == O_ADD || op == O_SUB || op == O_AND || op == O_OR || op == O_XOR || op == O_NEG || op == O_NOT || op == O_MUL && (ty == T_I16 || ty == T_I32);
        let float_op = op >= O_FADD && op <= O_FNEG || op == O_FSQRT || op == O_FMA;
        return ast::pick(is_int(ty) && int_op || is_float(ty) && float_op || op == O_SECRET, PK_OP, 0u8);
    }

    const fn conv_ok(self: &Self, op: u8, st: u8, ty: u8, n: u32) bool {
        if !(st == T_I8 || st == T_I16 || st == T_I32 || st == T_I64 || st == T_F32 || st == T_F64) {
            return false;
        }
        let sb = type_bytes(st, self.ptr);
        let tb = type_bytes(ty, self.ptr);
        if n * sb < 8 || n * sb > self.vb || n * tb < 8 || n * tb > self.vb {
            return false;
        }
        if op == O_SEXT || op == O_ZEXT {
            return is_int(st) && is_int(ty) && tb == 2 * sb;
        }
        if op == O_TRUNC {
            return is_int(st) && is_int(ty) && sb == 2 * tb;
        }
        if op == O_FPEXT {
            return st == T_F32 && ty == T_F64;
        }
        if op == O_FPTRUNC {
            return st == T_F64 && ty == T_F32;
        }
        if op == O_SITOFP || op == O_UITOFP {
            return st == T_I32 && (ty == T_F32 || ty == T_F64) || st == T_I64 && (ty == T_F64 || ty == T_F32 && self.vb == 64);
        }
        if op == O_FPTOSI || op == O_FPTOUI {
            return (st == T_F32 || st == T_F64) && ty == T_I32 || st == T_F64 && ty == T_I64 && self.vb == 64;
        }
        return false;
    }

    const fn lane_match(self: &Self, b: &Body, a: Value, x: Value, dq: i64, size: i64, ty: u8) u32 {
        if x == a {
            return 8;
        }
        if plain_load(b, a, ty) && plain_load(b, x, ty) {
            let (r0, o0) = address(b, b.insts[a as usize]);
            let (rx, ox) = address(b, b.insts[x as usize]);
            if rx == r0 && ox == o0 + dq * size {
                return 10;
            }
            if rx == r0 {
                return 3;
            }
        }
        let oa = self.owner(a);
        if oa != NONE && self.owner(x) == oa {
            return 6;
        }
        if lane_bits(b, a).is_some() && lane_bits(b, x).is_some() {
            return 4;
        }
        let ia = a != VNONE && (a & (VPARAM | VFLAG)) == 0;
        let ix = x != VNONE && (x & (VPARAM | VFLAG)) == 0;
        if ia && ix && self.iblk[a as usize] == self.iblk[x as usize] && b.insts[a as usize].op == b.insts[x as usize].op && b.insts[a as usize].op != O_LOAD {
            return 2;
        }
        if a != VNONE && x != VNONE && (a & VPARAM) != 0 && (x & VPARAM) != 0 && (a & VFLAG) == 0 && (x & VFLAG) == 0 {
            let pa = a & ~VPARAM;
            let px = x & ~VPARAM;
            if self.pblk[pa as usize] != 0 && self.pblk[pa as usize] == self.pblk[px as usize] {
                return 2;
            }
        }
        return 0;
    }

    const fn identity(self: &Self, b: &Body, at: u32, n: u32, ty: u8) u64 {
        if !is_int(ty) || n > 64 {
            return 0;
        }
        let mut op0: u8 = 0;
        let mut aux0: u16 = 0;
        let mut k = NONE;
        let mut last: u32 = 0;
        let mut ids: u64 = 0;
        for q in 0..n {
            let v = self.tmp[(at + q) as usize];
            let inst = v != VNONE && (v & (VPARAM | VFLAG)) == 0;
            let t = if inst {
                b.insts[v as usize]
            } else {
                Inst { op: O_ICONST, ty: T_NONE, aux: 0, a: 0, b: 0, c: VNONE }
            };
            let op = t.op == O_ADD || t.op == O_SUB || t.op == O_OR || t.op == O_XOR;
            if op && t.ty == ty && self.iown[v as usize] == NONE && (op0 == 0 || t.op == op0 && t.aux == aux0 && self.iblk[v as usize] == k) {
                for r in 0..q {
                    if self.tmp[(at + r) as usize] == v {
                        return 0;
                    }
                }
                op0 = t.op;
                aux0 = t.aux;
                k = self.iblk[v as usize];
                last = last.max(v);
            } else {
                ids |= 1u64 << q as u64;
            }
        }
        if op0 == 0 || ids.count_ones() as u32 > n / 2 {
            return 0;
        }
        for q in 0..n {
            let v = self.tmp[(at + q) as usize];
            if (ids >> q as u64 & 1) == 0 {
                continue;
            }
            if v == VNONE || (v & VFLAG) != 0 || b.type_of(v) != ty {
                return 0;
            }
            let entry = (v & VPARAM) != 0 && self.pblk[(v & ~VPARAM) as usize] == 0;
            let before = (v & VPARAM) == 0 && self.iblk[v as usize] == k && v < last && self.iown[v as usize] == NONE;
            if !entry && !before {
                return 0;
            }
            for r in 0..n {
                if r != q && (ids >> r as u64 & 1) == 0 && self.tmp[(at + r) as usize] == v {
                    return 0;
                }
            }
        }
        return ids;
    }

    const fn use_lane(self: &mut Self, v: Value, d: i32) {
        if v != VNONE && (v & (VPARAM | VFLAG)) == 0 {
            self.inuse[v as usize] = (self.inuse[v as usize] as i32 + d) as u32;
        }
    }

    const fn use_edge(self: &mut Self, b: &Body, x: usize, d: i32) {
        let (pp, e, _) = self.eargs[x];
        let pk = self.packs[pp as usize];
        for q in 0..pk.n {
            let p = self.lv[(pk.lane + q) as usize] & ~VPARAM;
            self.use_lane(b.edge_arg(e, p - b.blocks[self.pblk[p as usize] as usize].param_start), d);
        }
    }

    const fn use_operands(self: &mut Self, b: &Body, p: u32, d: i32) {
        let pk = self.packs[p as usize];
        for q in 0..pk.n {
            let v = self.lv[(pk.lane + q) as usize];
            if (v & VPARAM) != 0 || self.iown[v as usize] != p {
                self.use_lane(v, d);
            } else {
                let t = b.insts[v as usize];
                if t.op == O_SELECT {
                    self.use_lane(t.b, d);
                    self.use_lane(t.c, d);
                } else if t.op == O_FMA {
                    self.use_lane(t.a, d);
                    self.use_lane(t.b, d);
                    self.use_lane(t.c, d);
                } else {
                    self.use_lane(t.a, d);
                    if !unary(t.op) {
                        self.use_lane(t.b, d);
                    }
                }
            }
        }
    }

    const fn splat_xfer_cost(self: &Self, b: &Body, pk: Pack) u64 {
        if self.consts(b, pk) || is_float(pk.ty) {
            return 0u64;
        }
        // Runtime integer splat crosses GPR -> SIMD (`dup v, x` / `movq + pshufd`).
        return ast::pick(self.pairs, 3u64, 2u64);
    }

    const fn const_gather_cost(self: &Self) u64 {
        // Non-splat constant vector: `adrp + ldr q` on AArch64; folds into memory operand on x86-64.
        return ast::pick(self.pairs, 1u64, 0u64);
    }

    const fn red_cost(self: &Self, ty: u8, per: u32) u64 {
        let steps = per.trailing_zeros() as u64;
        let base = self.red_step * steps;
        if !is_int(ty) {
            return base;
        }
        // Integer horizontal reductions cross SIMD -> GPR (`fmov`/`umov`/`movq`/`movd`);
        // 2-lane i64 also lacks a single-instruction horizontal op (`ext`/`pshufd` + vec op + `fmov`/`movq`).
        if type_bytes(ty, self.ptr) == 8 && per <= 2 {
            return base + 5;
        }
        return base + 1;
    }

    const fn pays(self: &mut Self, b: &Body, np0: usize, saved: i64) bool {
        return self.pays_of(b, np0, self.packs.len(), saved);
    }

    const fn pays_of(self: &mut Self, b: &Body, np0: usize, np1: usize, saved: i64) bool {
        let mut gain = saved;
        for p in np0..np1 {
            let pk = self.packs[p];
            if pk.kind == PK_OP || pk.kind == PK_ALTOP || pk.kind == PK_LOAD || pk.kind == PK_LOAD2 {
                let mut real: i64 = 0;
                for q in 0..pk.n {
                    let v = self.lv[(pk.lane + q) as usize];
                    if (v & VPARAM) != 0 || self.iown[v as usize] != p as u32 {
                        continue;
                    }
                    if self.uses[v as usize] > self.inuse[v as usize] {
                        self.kept[v as usize] = true;
                    }
                    if !self.kept[v as usize] {
                        real += 1;
                    } else if pk.kind == PK_OP || pk.kind == PK_ALTOP {
                        let t = b.insts[v as usize];
                        if t.op == O_SELECT {
                            self.keep(t.b);
                            self.keep(t.c);
                        } else if t.op == O_FMA {
                            self.keep(t.a);
                            self.keep(t.b);
                            self.keep(t.c);
                        } else {
                            self.keep(t.a);
                            self.keep(t.b);
                        }
                    }
                }
                let op_w = if pk.kind == PK_OP && (b.insts[pk.tpl as usize].op == O_FDIV || b.insts[pk.tpl as usize].op == O_FSQRT) {
                    6i64
                } else {
                    1i64
                };
                let extra = if pk.kind == PK_ALTOP {
                    ast::pick(is_int(pk.ty), 2i64, 1i64)
                } else if pk.kind == PK_LOAD2 {
                    2i64
                } else {
                    0i64
                };
                gain += ((real - 1) * op_w - extra) * self.wgt[self.iblk[pk.tpl as usize] as usize] as i64;
            } else if pk.kind == PK_SPLAT {
                let xc = self.splat_xfer_cost(b, pk);
                if xc != 0 {
                    let l0 = self.lv[pk.lane as usize];
                    let mut again = false;
                    for x in 0..p {
                        let o = self.packs[x];
                        again = again || o.kind == PK_SPLAT && o.n == pk.n && o.ty == pk.ty && self.lv[o.lane as usize] == l0;
                    }
                    if !again {
                        gain -= xc as i64 * self.wgt[self.def_block(l0) as usize] as i64;
                    }
                }
            } else if pk.kind == PK_GATHER {
                if self.consts(b, pk) {
                    let cc = self.const_gather_cost();
                    if cc != 0 {
                        gain -= cc as i64 * self.wgt[pk.blk as usize] as i64;
                    }
                } else {
                    let gc = if is_float(pk.ty) && pk.n <= 8 {
                        pk.n as i64
                    } else {
                        pk.n as i64 + 1 + GATHER_COST as i64
                    };
                    gain -= gc * self.wgt[pk.blk as usize] as i64;
                }
            } else if pk.kind == PK_PERM {
                gain -= perm_cost(pk) as i64 * self.wgt[pk.blk as usize] as i64;
            } else if pk.kind == PK_EXTR {
                gain -= self.extr_cost(b, pk) as i64 * self.wgt[pk.blk as usize] as i64;
            }
        }
        for p in np0..np1 {
            let pk = self.packs[p];
            if pk.kind != PK_OP && pk.kind != PK_ALTOP && pk.kind != PK_LOAD && pk.kind != PK_LOAD2 {
                continue;
            }
            for q in 0..pk.n {
                let v = self.lv[(pk.lane + q) as usize];
                if (v & VPARAM) != 0 || self.iown[v as usize] != p as u32 {
                    continue;
                }
                self.kept[v as usize] = false;
                if pk.kind == PK_OP || pk.kind == PK_ALTOP {
                    let t = b.insts[v as usize];
                    if t.op == O_SELECT {
                        self.unkeep(t.b);
                        self.unkeep(t.c);
                    } else if t.op == O_FMA {
                        self.unkeep(t.a);
                        self.unkeep(t.b);
                        self.unkeep(t.c);
                    } else {
                        self.unkeep(t.a);
                        self.unkeep(t.b);
                    }
                }
            }
        }
        if gain > 0 {
            self.paid += gain;
        }
        return gain > 0;
    }

    const fn keep(self: &mut Self, v: Value) {
        if v != VNONE && (v & (VPARAM | VFLAG)) == 0 {
            self.kept[v as usize] = true;
        }
    }

    const fn unkeep(self: &mut Self, v: Value) {
        if v != VNONE && (v & (VPARAM | VFLAG)) == 0 {
            self.kept[v as usize] = false;
        }
    }

    const fn apart(self: &mut Self, b: &Body, x: u32, y: u32) bool {
        let tx = b.insts[x as usize];
        let ty = b.insts[y as usize];
        if tx.op != O_LOAD && tx.op != O_STORE || ty.op != O_LOAD && ty.op != O_STORE || ((tx.aux | ty.aux) & MEM_VOLATILE) != 0 {
            return false;
        }
        let (rx, ox) = address(b, tx);
        let (ry, oy) = address(b, ty);
        if rx == ry && (ox + access_bytes(b, tx, self.ptr) <= oy || oy + access_bytes(b, ty, self.ptr) <= ox) {
            return true;
        }
        if self.acls.len() == 0 {
            self.wants = self.wants || rx != ry;
            return false;
        }
        let jx = self.aobj[x as usize];
        let jy = self.aobj[y as usize];
        if jx != jy && (jx != NONE && jy != NONE || jx != NONE && (jx & lu::OBJ_PRIVATE) != 0 || jy != NONE && (jy & lu::OBJ_PRIVATE) != 0) {
            return true;
        }
        let cx = self.acls[x as usize];
        let cy = self.acls[y as usize];
        return cx == CL_FROZEN || cy == CL_FROZEN || cx != cy && self.settled(cx) && self.settled(cy);
    }

    const fn settled(self: &Self, c: u8) bool {
        return c < CL_MANY && (self.scoped >> c as u64 & 1) == 0;
    }

    const fn agg_param_layout(self: &Self, b: &Body, v: Value) u32 {
        if (v & VPARAM) == 0 || v == VNONE {
            return NONE;
        }
        let e = b.blocks[0];
        if (v & ~VPARAM) < e.param_start {
            return NONE;
        }
        let k = (v & ~VPARAM) - e.param_start;
        let np = b.pool[b.sig as usize];
        if k > np {
            return NONE;
        }
        let pt = b.pool[(b.sig + if k == np {
            2
        } else {
            3 + k
        }) as usize];
        if (pt & AGG) == 0 {
            return NONE;
        }
        return pt & ~AGG;
    }

    const fn gp_in_regs(self: &Self, b: &Body, v: Value) bool {
        let lay = self.agg_param_layout(b, v);
        if lay == NONE || is_float(homogeneous(b, lay, self.ptr)) {
            return false;
        }
        let sz = b.pool[lay as usize];
        return sz > 0 && sz <= 32;
    }

    const fn in_regs(self: &Self, b: &Body, v: Value) bool {
        let lay = self.agg_param_layout(b, v);
        if lay == NONE {
            return false;
        }
        if is_float(homogeneous(b, lay, self.ptr)) {
            return self.hfa;
        }
        let sz = b.pool[lay as usize];
        return sz > 0 && sz <= 32;
    }

    const fn crosses_reg_part(self: &Self, b: &Body, v: Value, off: i64, bytes: i64) bool {
        if off < 0 || bytes <= 0 {
            return false;
        }
        let lay = self.agg_param_layout(b, v);
        if lay == NONE {
            return false;
        }
        let sz = b.pool[lay as usize];
        return sz > 0 && sz <= 32 && off % 8 != 0 && off / 8 != (off + bytes - 1) / 8;
    }

    const fn consts(self: &Self, b: &Body, pk: Pack) bool {
        for q in 0..pk.n {
            if lane_bits(b, self.lv[(pk.lane + q) as usize]).is_none() {
                return false;
            }
        }
        return true;
    }

    const fn def_block(self: &Self, v: Value) u32 {
        return if (v & VPARAM) != 0 {
            self.pblk[(v & ~VPARAM) as usize]
        } else {
            self.iblk[v as usize]
        };
    }

    fn make(self: &mut Self, b: &mut Body, t: Inst, k: u32, at: u32, fixed: bool) Value {
        let src = if at == NONE {
            b.blocks[k as usize].start + b.blocks[k as usize].len - 1
        } else {
            at
        };
        let v = b.push_at(t, src);
        if at == NONE {
            self.tail.push(k as u64 << 32 | v as u64);
        } else {
            self.pre.push(at as u64 << 32 | v as u64);
        }
        self.blk.push(k);
        self.fixed.push(fixed);
        self.vec_at.push(at);
        return v;
    }

    // Duplicate shared edge records before attaching block-local vector arguments so
    // threaded edges from other predecessors do not receive values defined only in block `k`.
    fn own_edge(self: &mut Self, b: &mut Body, e: u32, k: u32) u32 {
        let mut held = false;
        for q in 0..self.eown.len() {
            let (oe, ok, own) = self.eown[q];
            if oe == e && ok == k {
                return own;
            }
            held = held || oe == e;
        }
        if !held {
            self.eown.push((e, k, e));
            return e;
        }
        let own = b.pool.len() as u32;
        for q in 0..b.edge_nargs(e) + 2 {
            b.pool.push(b.pool[(e + q) as usize]);
        }
        let bk = b.blocks[k as usize];
        let ti = (bk.start + bk.len - 1) as usize;
        let mut t = b.insts[ti];
        if t.op == O_JMP {
            t.a = own;
        } else if t.op == O_BR {
            if t.b == e {
                t.b = own;
            }
            if t.c == e {
                t.c = own;
            }
        } else {
            for q in 0..edge_count(t) {
                if b.pool[(t.c + q) as usize] == e {
                    b.pool[(t.c + q) as usize] = own;
                }
            }
        }
        b.insts[ti] = t;
        self.eown.push((e, k, own));
        return own;
    }

    const fn after(self: &Self, b: &Body, v: Value) (u32, u32) {
        let k = self.def_block(v);
        let bk = b.blocks[k as usize];
        let next = if (v & VPARAM) != 0 {
            bk.start
        } else {
            v + 1
        };
        if next == bk.start + bk.len - 1 {
            return (k, NONE);
        }
        return (k, next);
    }

    fn param(self: &mut Self, b: &mut Body, p: u32) {
        let pk = self.packs[p as usize];
        let v = self.lv[pk.lane as usize];
        b.params[(v & ~VPARAM) as usize] = vec_type(pk.ty, pk.n);
        self.packs.index_mut(p as usize).vec = v;
        let (k, at) = self.after(b, v);
        let size = type_bytes(pk.ty, self.ptr);
        let sa = self.slot(b, k, at, pk.n * size);
        let _ = self.make(b, Inst { op: O_STORE, ty: T_NONE, aux: 4, a: sa, b: v, c: 0 }, k, at, true);
        for q in 0..pk.n {
            let x = self.lv[(pk.lane + q) as usize];
            self.extr[(x & ~VPARAM) as usize] = self.make(
                b,
                Inst { op: O_LOAD, ty: pk.ty, aux: size.trailing_zeros() as u16, a: sa, b: VNONE, c: q * size },
                k,
                at,
                false,
            );
        }
    }

    fn slot(self: &mut Self, b: &mut Body, k: u32, at: u32, n: u32) Value {
        let s = b.slot(n, 4);
        return self.make(b, Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: s, b: 0, c: 0 }, k, at, false);
    }

    fn term(self: &mut Self, b: &mut Body, p: u32, k: u32, r: u32) Value {
        let pk = self.packs[p as usize];
        if pk.vec != VNONE || pk.kind != PK_LOAD {
            return self.vector(b, p);
        }
        let l0 = self.lv[pk.lane as usize];
        let mut first = l0;
        let mut ok = true;
        for q in 0..pk.n {
            let l = self.lv[(pk.lane + q) as usize];
            first = first.min(l);
            ok = ok && self.iblk[l as usize] == k && self.uses[l as usize] == 1;
        }
        for i in first..r {
            ok = ok && !writes_memory(b.insts[i as usize]);
        }
        if !ok {
            return self.vector(b, p);
        }
        let mut t = b.insts[l0 as usize];
        let (root, off) = address(b, t);
        t.ty = vec_type(pk.ty, pk.n);
        t.a = root;
        t.c = off as u32;
        let v = self.make(b, t, k, r, false);
        self.packs.index_mut(p as usize).vec = v;
        return v;
    }

    // Lazily emit and memoize the vector SSA `Value` for pack `p` in `b`.
    // Handles isomorphic/alternating ops (`PK_OP`/`PK_ALTOP`), shuffles/swizzles (`PK_PERM`),
    // extract re-packs (`PK_EXTR`, preserving `O_SECRET`), contiguous and stride-2 unzip loads
    // (`PK_LOAD`/`PK_LOAD2`), wide constants, splats, and insert-chain or stack-slot gathers.
    fn vector(self: &mut Self, b: &mut Body, p: u32) Value {
        let pk = self.packs[p as usize];
        if pk.vec != VNONE {
            return pk.vec;
        }
        let vt = vec_type(pk.ty, pk.n);
        let l0 = self.lv[pk.lane as usize];
        let mut v = VNONE;
        if pk.kind == PK_OP || pk.kind == PK_ALTOP {
            let va = self.vector(b, pk.a);
            let vb = if pk.b == NONE {
                VNONE
            } else {
                self.vector(b, pk.b)
            };
            let vc = if pk.c == NONE {
                VNONE
            } else {
                self.vector(b, pk.c)
            };
            let mut last = pk.tpl;
            for q in 0..pk.n {
                let l = self.lv[(pk.lane + q) as usize];
                if (l & VPARAM) == 0 && self.iown[l as usize] == p {
                    last = last.max(l);
                }
            }
            let blk = self.iblk[last as usize];
            if pk.kind == PK_ALTOP {
                let mut smask: u64 = 0;
                for q in 0..pk.n {
                    let lop = b.insts[self.lv[(pk.lane + q) as usize] as usize].op;
                    if lop == O_SUB || lop == O_FSUB {
                        smask |= 1u64 << q as u64;
                    }
                }
                let vb_s = self.neg_lanes(b, vb, pk.ty, pk.n, smask, blk, last);
                let aop = ast::pick(is_float(pk.ty), O_FADD, O_ADD);
                v = self.make(b, Inst { op: aop, ty: vt, aux: 0, a: va, b: vb_s, c: VNONE }, blk, last, true);
            } else {
                let mut t = b.insts[pk.tpl as usize];
                t.ty = vt;
                if t.op == O_SELECT {
                    t.b = va;
                    t.c = vb;
                    v = self.make(b, t, blk, last, true);
                } else if t.op == O_FMA {
                    let ops = [va, vb, vc];
                    let at3 = b.pool_list(ops[0..3]);
                    let code = (core::OP_SIMD + core::SIMD_FMA as u32) as u16;
                    v = self.make(b, Inst { op: O_VOP, ty: vt, aux: code, a: at3, b: 3, c: VNONE }, blk, last, true);
                } else {
                    t.a = va;
                    if pk.b != NONE {
                        t.b = vb;
                    }
                    v = self.make(b, t, blk, last, true);
                }
            }
            // Materialize shuffles (`PK_PERM`), extract re-packs (`PK_EXTR`), and contiguous/stride-2 loads.
        } else if pk.kind == PK_PERM {
            let va = self.vector(b, pk.a);
            if pk.b >= 2 * pk.n {
                let op = ast::pick(pk.b == 2 * pk.n, O_VZIPLO, O_VZIPHI);
                v = self.make(b, Inst { op: op, ty: vt, aux: 0, a: va, b: va, c: 0 }, pk.blk, pk.at, true);
                self.packs.index_mut(p as usize).vec = v;
                return v;
            }
            let ix = b.pool.len() as u32;
            b.pool.push(pk.n);
            let rot = pk.b >= pk.n;
            for q in 0..pk.n {
                b.pool.push(
                    if rot {
                        pk.b - pk.n + q
                    } else {
                        q ^ pk.b
                    },
                );
            }
            let two = [va, va];
            let ap = b.pool_list(two[0..1 + rot as usize]);
            let code = (core::OP_SIMD + ast::pick(rot, core::SIMD_SHUFFLE, core::SIMD_SWIZZLE) as u32) as u16;
            v = self.make(
                b,
                Inst { op: O_VOP, ty: vt, aux: code, a: ap, b: 1 + rot as u32, c: ix },
                pk.blk,
                pk.at,
                true,
            );
        } else if pk.kind == PK_EXTR {
            let mut order = pk.b == VNONE;
            let mut mark = false;
            let ix = b.pool.len() as u32;
            b.pool.push(pk.n);
            for q in 0..pk.n {
                let (x, j, m) = extract_src(b, self.lv[(pk.lane + q) as usize]);
                order = order && x == pk.a && j == q;
                mark = mark || m;
                b.pool.push(ast::pick(x == pk.a, j, j + pk.n));
            }
            v = pk.a;
            if !order {
                let two = [pk.a, ast::pick(pk.b == VNONE, pk.a, pk.b)];
                let ap = b.pool_list(two[0..2]);
                let code = (core::OP_SIMD + core::SIMD_SHUFFLE as u32) as u16;
                v = self.make(b, Inst { op: O_VOP, ty: vt, aux: code, a: ap, b: 2, c: ix }, pk.blk, pk.at, true);
            }
            if mark {
                v = self.make(b, Inst { op: O_SECRET, ty: vt, aux: 0, a: v, b: VNONE, c: VNONE }, pk.blk, pk.at, true);
            }
        } else if pk.kind == PK_LOAD {
            let mut first = l0;
            for q in 1..pk.n {
                first = first.min(self.lv[(pk.lane + q) as usize]);
            }
            let mut t = b.insts[l0 as usize];
            let (root, off) = address(b, t);
            t.ty = vt;
            t.aux &= ~(MEM_BOOL | MEM_RANGE);
            t.a = root;
            t.b = VNONE;
            t.c = off as u32;
            v = self.make(b, t, self.iblk[first as usize], first, false);
        } else if pk.kind == PK_LOAD2 {
            let mut first = l0;
            for q in 1..pk.n {
                first = first.min(self.lv[(pk.lane + q) as usize]);
            }
            let size = type_bytes(pk.ty, self.ptr) as i64;
            let mut t = b.insts[l0 as usize];
            let (root, off) = address(b, t);
            let base = off - pk.a as i64 * size;
            t.ty = vt;
            t.aux &= ~(MEM_BOOL | MEM_RANGE);
            if pk.a != 0 {
                let al = (t.aux & 0xFu16).min(size.trailing_zeros() as u16);
                t.aux = t.aux & ~0xFu16 | al;
            }
            t.a = root;
            t.b = VNONE;
            t.c = (base as i32) as u32;
            let fk = self.iblk[first as usize];
            let v0 = self.make(b, t, fk, first, false);
            t.c = ((base + pk.n as i64 * size) as i32) as u32;
            let v1 = self.make(b, t, fk, first, false);
            v = self.make(b, Inst { op: O_VUNZIP, ty: vt, aux: pk.a as u16, a: v0, b: v1, c: VNONE }, fk, first, false);
            // Materialize constant vectors (`O_WCONST`), `O_SPLAT`, or `O_VINSERT`/stack-slot gathers.
        } else {
            let mut k = pk.blk;
            let mut at = pk.at;
            if pk.kind == PK_SPLAT {
                let (sk, sat) = self.after(b, l0);
                k = sk;
                at = sat;
            }
            if self.consts(b, pk) {
                v = self.wide(b, pk, vt, k, at);
            } else if pk.kind == PK_SPLAT {
                v = self.make(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: l0, b: VNONE, c: VNONE }, k, at, false);
            } else {
                let size = type_bytes(pk.ty, self.ptr);
                let zop = ast::pick(is_float(pk.ty), O_FCONST, O_ICONST);
                if pk.n <= 8 {
                    let mut x0 = self.lv[pk.lane as usize];
                    if x0 == VNONE {
                        x0 = self.make(b, Inst { op: zop, ty: pk.ty, aux: 0, a: 0, b: 0, c: VNONE }, k, at, false);
                    }
                    v = self.make(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: x0, b: VNONE, c: VNONE }, k, at, false);
                    for q in 1..pk.n {
                        let mut x = self.lv[(pk.lane + q) as usize];
                        if x == VNONE {
                            x = self.make(b, Inst { op: zop, ty: pk.ty, aux: 0, a: 0, b: 0, c: VNONE }, k, at, false);
                        }
                        if x != x0 {
                            v = self.make(
                                b,
                                Inst { op: O_VINSERT, ty: vt, aux: q as u16, a: v, b: x, c: VNONE },
                                k,
                                at,
                                false,
                            );
                        }
                    }
                } else {
                    let sa = self.slot(b, k, at, pk.n * size);
                    for q in 0..pk.n {
                        let mut x = self.lv[(pk.lane + q) as usize];
                        if x == VNONE {
                            x = self.make(b, Inst { op: zop, ty: pk.ty, aux: 0, a: 0, b: 0, c: VNONE }, k, at, false);
                        }
                        let _ = self.make(
                            b,
                            Inst {
                                op: O_STORE,
                                ty: T_NONE,
                                aux: size.trailing_zeros() as u16,
                                a: sa,
                                b: x,
                                c: q * size,
                            },
                            k,
                            at,
                            false,
                        );
                    }
                    v = self.make(b, Inst { op: O_LOAD, ty: vt, aux: 4, a: sa, b: VNONE, c: 0 }, k, at, false);
                }
            }
        }
        self.packs.index_mut(p as usize).vec = v;
        return v;
    }

    fn wide(self: &mut Self, b: &mut Body, pk: Pack, vt: u8, k: u32, at: u32) Value {
        let lb = type_bits(pk.ty, self.ptr);
        let nw = (pk.n * lb + 63) / 64;
        let w = b.words.len() as u32;
        b.words.resize_default(b.words.len() + nw as usize);
        for q in 0..pk.n {
            let mut x = lane_bits(b, self.lv[(pk.lane + q) as usize]).unwrap();
            if lb < 64 {
                x &= (1u64 << lb as u64) - 1;
            }
            let bit = (q * lb) as u64;
            let i = (w as u64 + bit / 64) as usize;
            b.words[i] = b.words[i] | x << bit % 64;
        }
        return self.make(b, Inst { op: O_WCONST, ty: vt, aux: 0, a: w, b: nw, c: VNONE }, k, at, false);
    }

    fn neg_lanes(self: &mut Self, b: &mut Body, v: Value, ty: u8, n: u32, nmask: u64, k: u32, at: u32) Value {
        if nmask == 0 {
            return v;
        }
        let vt = b.type_of(v);
        let all = if n >= 64 {
            ~0u64
        } else {
            (1u64 << n as u64) - 1
        };
        if nmask == all {
            let nop = ast::pick(is_float(ty), O_FNEG, O_NEG);
            return self.make(b, Inst { op: nop, ty: vt, aux: 0, a: v, b: VNONE, c: VNONE }, k, at, true);
        }
        let lb = type_bits(ty, self.ptr);
        let nw = (n * lb + 63) / 64;
        let w = b.words.len() as u32;
        b.words.resize_default(b.words.len() + nw as usize);
        let fl = is_float(ty);
        for q in 0..n {
            let neg = (nmask >> q as u64 & 1) != 0;
            let mut bits = if fl && lb == 32 {
                ast::pick(neg, 0x80000000u64, 0u64)
            } else if fl {
                ast::pick(neg, 0x8000000000000000u64, 0u64)
            } else if neg && lb == 32 {
                0xFFFFFFFFu64
            } else if neg {
                u64::MAX
            } else {
                0u64
            };
            if lb < 64 {
                bits &= (1u64 << lb as u64) - 1;
            }
            let bit = (q * lb) as u64;
            let idx = (w as u64 + bit / 64) as usize;
            b.words[idx] = b.words[idx] | bits << bit % 64;
        }
        if fl {
            let it = vec_type(ast::pick(lb == 32, T_I32, T_I64), n);
            let c = self.make(b, Inst { op: O_WCONST, ty: it, aux: 0, a: w, b: nw, c: VNONE }, k, at, false);
            let bi = self.make(b, Inst { op: O_BITCAST, ty: it, aux: 0, a: v, b: VNONE, c: VNONE }, k, at, true);
            let x = self.make(b, Inst { op: O_XOR, ty: it, aux: 0, a: bi, b: c, c: VNONE }, k, at, true);
            return self.make(b, Inst { op: O_BITCAST, ty: vt, aux: 0, a: x, b: VNONE, c: VNONE }, k, at, true);
        }
        let c = self.make(b, Inst { op: O_WCONST, ty: vt, aux: 0, a: w, b: nw, c: VNONE }, k, at, false);
        let x = self.make(b, Inst { op: O_XOR, ty: vt, aux: 0, a: v, b: c, c: VNONE }, k, at, true);
        return self.make(b, Inst { op: O_SUB, ty: vt, aux: 0, a: x, b: c, c: VNONE }, k, at, true);
    }

    fn remap(self: &mut Self, b: &mut Body, ni: usize) {
        let n = b.insts.len();
        for i in 0..n {
            if i >= ni && self.fixed[i - ni] {
                continue;
            }
            let mut t = b.insts[i];
            let f = op_form(t.op);
            if lv::operand_a(f) {
                t.a = self.lane_of_at(t.a, i, ni);
            }
            if lv::operand_b(f) {
                t.b = self.lane_of_at(t.b, i, ni);
            }
            if lv::operand_c(f) {
                t.c = self.lane_of_at(t.c, i, ni);
            }
            b.insts[i] = t;
            if f == F_CALL || f == F_CALLIND {
                for q in 0..t.aux as u32 {
                    b.pool[(t.c + q) as usize] = self.lane_of_at(b.pool[(t.c + q) as usize], i, ni);
                }
            } else if f == F_VOP || f == F_ASM {
                for q in 0..t.b {
                    b.pool[(t.a + q) as usize] = self.lane_of_at(b.pool[(t.a + q) as usize], i, ni);
                }
            } else if f == F_JMP || f == F_BR || f == F_SWITCH {
                b.succ_edges(t, &mut self.edges);
                for x in 0..self.edges.len() {
                    let e = self.edges[x];
                    let tb = b.blocks[b.edge_target(e) as usize];
                    for q in 0..b.edge_nargs(e) {
                        let p = tb.param_start + q;
                        let o = self.pown[p as usize];
                        if o == NONE || self.lv[self.packs[o as usize].lane as usize] != (VPARAM | p) {
                            b.pool[(e + 2 + q) as usize] = self.lane_of_at(b.edge_arg(e, q), i, ni);
                        }
                    }
                }
            }
        }
    }

    const fn lane_of_at(self: &Self, v: Value, use_i: usize, ni: usize) Value {
        if v == VNONE || (v & VFLAG) != 0 {
            return v;
        }
        if (v & VPARAM) != 0 {
            let e = self.extr[(v & ~VPARAM) as usize];
            return ast::pick(e != VNONE, e, v);
        }
        if v as usize < self.iextr.len() && self.iextr[v as usize] != VNONE {
            let ex = self.iextr[v as usize];
            if use_i < ni {
                let pat = self.vec_at[ex as usize - ni];
                if self.iblk[use_i] == self.iblk[v as usize] && use_i as u32 < pat {
                    return v;
                }
            }
            return ex;
        }
        return v;
    }
}

const fn slp_inst_uses(b: &Body, t: Inst, v: Value) bool {
    let f = op_form(t.op);
    if lv::operand_a(f) && t.a == v || lv::operand_b(f) && t.b == v || lv::operand_c(f) && t.c == v {
        return true;
    }
    if f == F_CALL || f == F_CALLIND {
        for q in 0..t.aux as u32 {
            if b.pool[(t.c + q) as usize] == v {
                return true;
            }
        }
    } else if f == F_VOP || f == F_ASM {
        for q in 0..t.b {
            if b.pool[(t.a + q) as usize] == v {
                return true;
            }
        }
    }
    return false;
}

const fn fit(got: u32, n: u32, size: u32) u32 {
    let mut m = n;
    for _ in 0..3 {
        if m <= got || m * size <= VBYTES {
            break;
        }
        m = m / 2;
    }
    return ast::pick(m <= got && m * size >= VBYTES, m, 0u32);
}

const fn perm_lane(n: u32, s: u32, k: u32) u32 {
    return if s < n {
        k ^ s
    } else if s < 2 * n {
        (k + s - n) % n
    } else {
        (s - 2 * n) * n / 2 + k / 2
    };
}

const fn perm_back(n: u32, s: u32, j: u32) u32 {
    return if s < n {
        j ^ s
    } else {
        (j + 2 * n - s) % n
    };
}

const fn perm_ok(n: u32, eb: u32, s: u32) bool {
    let nb = n * eb;
    if s >= n && s < 2 * n {
        return s != n && (nb == 8 || nb == 16 || nb == 32 || nb == 64);
    }
    if s == 2 * n || s == 2 * n + 1 {
        return nb == 16 || nb == 32 || nb == 64;
    }
    if nb != 16 && nb != 32 && nb != 64 || s == 0 || s >= n {
        return false;
    }
    if nb != 16 {
        return s == 1 || s == n - 1 || (s & s - 1) == 0 && s * eb >= 8;
    }
    let m = 8 / eb;
    let rev = m > 1 && (s & m - 1) == m - 1;
    let swap = (s & ~(m - 1)) == n - m;
    return (rev || swap) && s == (rev as u32 * (m - 1) | swap as u32 * (n - m));
}

const fn perm_cost(pk: Pack) u64 {
    if pk.b >= pk.n {
        return 1;
    }
    let eb = type_bytes(pk.ty, 8);
    if pk.n * eb != 16 {
        return 1;
    }
    let m = 8 / eb;
    return ((pk.b & m - 1) != 0) as u64 + ((pk.b & ~(m - 1)) != 0) as u64;
}

const fn unary(op: u8) bool {
    return op == O_NEG || op == O_NOT || op == O_FNEG || op == O_FSQRT || op == O_SECRET || op == O_BITCAST || op >= O_SEXT && op <= O_UITOFP;
}

const fn slp_comm_op(op: u8, assoc: bool) bool {
    return op == O_ADD || op == O_MUL || op == O_AND || op == O_OR || op == O_XOR || (op == O_FADD || op == O_FMUL) && assoc;
}

const fn scalar_lane_count(ty: u8, vb: u32) u32 {
    return if ty == T_I8 || ty == T_I16 || ty == T_I32 || ty == T_F32 || ty == T_I64 || ty == T_F64 {
        vb / type_bytes(ty, 8)
    } else {
        0u32
    };
}

const fn has_edge_seed(b: &Body, bk: Block) bool {
    let na = bk.param_len as u32;
    if na < 2 || na > ARGS_MAX {
        return false;
    }
    let mut pc1: u32 = 0;
    let mut pc2: u32 = 0;
    let mut pc4_i: u32 = 0;
    let mut pc4_f: u32 = 0;
    let mut pc8_i: u32 = 0;
    let mut pc8_f: u32 = 0;
    for q in 0..na {
        let ty = b.params[(bk.param_start + q) as usize];
        if ty == T_I8 {
            pc1 += 1;
        } else if ty == T_I16 {
            pc2 += 1;
        } else if ty == T_I32 {
            pc4_i += 1;
        } else if ty == T_F32 {
            pc4_f += 1;
        } else if ty == T_I64 {
            pc8_i += 1;
        } else if ty == T_F64 {
            pc8_f += 1;
        }
    }
    return pc1 >= VBYTES || pc2 >= VBYTES / 2 || pc4_i >= VBYTES / 4 || pc4_f >= VBYTES / 4 || pc8_i >= VBYTES / 8 || pc8_f >= VBYTES / 8;
}

const fn has_red_seed_at(b: &Body, bk: Block, i: u32, t: Inst, vb: u32) bool {
    let end = bk.start + bk.len - 1;
    if red_op_ok(t.op, t.ty, true, b.ct) && scalar_lane_count(t.ty, vb) != 0 {
        let eb = type_bytes(t.ty, 8);
        if bk.len < VBYTES / eb {
            return false;
        }
        let base = red_base_op(t.op);
        for v in [t.a, t.b] {
            if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && v >= bk.start && v < end {
                let x = b.insts[v as usize];
                if red_base_op(x.op) == base && x.ty == t.ty {
                    return true;
                }
            }
        }
        return eb == 8 && (t.a & (VPARAM | VFLAG)) == 0 && (t.b & (VPARAM | VFLAG)) == 0 && t.a != VNONE && t.b != VNONE && b.insts[t.a as usize].op == b.insts[t.b as usize].op;
    }
    if t.op == O_SELECT && red_minmax_ok(t.ty, vb, b.ct) {
        let eb = type_bytes(t.ty, 8);
        if bk.len < 2 * (VBYTES / eb) - 1 {
            return false;
        }
        let (rk, ma, mb) = minmax_of(b, i);
        if rk == RK_OP {
            return false;
        }
        for v in [ma, mb] {
            if v != VNONE && (v & (VPARAM | VFLAG)) == 0 && v >= bk.start && v < end {
                if minmax_of(b, v).0 == rk && b.insts[v as usize].ty == t.ty {
                    return true;
                }
            }
        }
    }
    return false;
}

/// Fast O(N), zero-allocation pre-gate: returns true iff any block could yield an SLP seed.
pub(package) const fn has_any_seed(b: &Body, ptr: u32, vb: u32) bool {
    if vb < VBYTES {
        return false;
    }
    let nb = b.blocks.len();
    for k in 0..nb {
        let bk = b.blocks[k];
        if k > 0 && has_edge_seed(b, bk) {
            return true;
        }
        if bk.len <= 1 {
            continue;
        }
        let end = bk.start + bk.len - 1;
        let can_red_fdiv = bk.len >= 4;
        let mut sc1: u32 = 0;
        let mut sc2: u32 = 0;
        let mut sc4_i: u32 = 0;
        let mut sc4_f: u32 = 0;
        let mut sc8_i: u32 = 0;
        let mut sc8_f: u32 = 0;
        let mut fdiv64: u32 = 0;
        let mut fdiv32: u32 = 0;
        let mut fsqrt64: u32 = 0;
        let mut fsqrt32: u32 = 0;
        for i in bk.start..end {
            let t = b.insts[i as usize];
            if t.op == O_VINSERT {
                let ty = lane_type(t.ty);
                let n = lanes(t.ty);
                if n >= 2 && n == scalar_lane_count(ty, vb) && type_bytes(t.ty, ptr) == n * type_bytes(ty, ptr) {
                    return true;
                }
            } else if t.op == O_STORE && (t.aux & MEM_VOLATILE) == 0 {
                let ty = b.type_of(t.b);
                if ty == T_I8 {
                    sc1 += 1;
                    if sc1 >= VBYTES {
                        return true;
                    }
                } else if ty == T_I16 {
                    sc2 += 1;
                    if sc2 >= VBYTES / 2 {
                        return true;
                    }
                } else if ty == T_I32 {
                    sc4_i += 1;
                    if sc4_i >= VBYTES / 4 {
                        return true;
                    }
                } else if ty == T_F32 {
                    sc4_f += 1;
                    if sc4_f >= VBYTES / 4 {
                        return true;
                    }
                } else if ty == T_I64 {
                    sc8_i += 1;
                    if sc8_i >= VBYTES / 8 {
                        return true;
                    }
                } else if ty == T_F64 {
                    sc8_f += 1;
                    if sc8_f >= VBYTES / 8 {
                        return true;
                    }
                }
            } else if can_red_fdiv {
                if has_red_seed_at(b, bk, i, t, vb) {
                    return true;
                }
                if t.op == O_FDIV {
                    if t.ty == T_F64 {
                        fdiv64 += 1;
                        if fdiv64 >= 2 {
                            return true;
                        }
                    } else if t.ty == T_F32 {
                        fdiv32 += 1;
                        if fdiv32 >= 4 {
                            return true;
                        }
                    }
                } else if t.op == O_FSQRT {
                    if t.ty == T_F64 {
                        fsqrt64 += 1;
                        if fsqrt64 >= 2 {
                            return true;
                        }
                    } else if t.ty == T_F32 {
                        fsqrt32 += 1;
                        if fsqrt32 >= 4 {
                            return true;
                        }
                    }
                }
            }
        }
    }
    return false;
}

const fn red_base_op(op: u8) u8 {
    if op == O_SUB {
        return O_ADD;
    }
    if op == O_FSUB {
        return O_FADD;
    }
    return op;
}

@always_inline
const fn red_op_ok(op: u8, ty: u8, assoc: bool, ct: bool) bool {
    if is_int(ty) {
        return op == O_ADD || op == O_SUB || !ct && (op == O_AND || op == O_OR || op == O_XOR || op == O_MUL && (ty == T_I16 || ty == T_I32));
    }
    return is_float(ty) && assoc && (op == O_FADD || op == O_FSUB || !ct && op == O_FMUL);
}

const fn red_minmax_ok(ty: u8, vb: u32, ct: bool) bool {
    return !ct && (ty == T_I8 || ty == T_I16 || ty == T_I32 || ty == T_I64 && vb == 64);
}

const fn minmax_of(b: &Body, i: u32) (u8, Value, Value) {
    let t = b.insts[i as usize];
    if t.op != O_SELECT || !is_int(t.ty) || t.ty == T_I128 || t.a == VNONE || (t.a & (VPARAM | VFLAG)) != 0 || t.b == t.c {
        return (RK_OP, VNONE, VNONE);
    }
    let c = b.insts[t.a as usize];
    if c.op != O_ICMP {
        return (RK_OP, VNONE, VNONE);
    }
    let (same, swapped) = if c.aux == C_SLT || c.aux == C_SLE {
        (RK_SMIN, RK_SMAX)
    } else if c.aux == C_SGT || c.aux == C_SGE {
        (RK_SMAX, RK_SMIN)
    } else if c.aux == C_ULT || c.aux == C_ULE {
        (RK_UMIN, RK_UMAX)
    } else if c.aux == C_UGT || c.aux == C_UGE {
        (RK_UMAX, RK_UMIN)
    } else {
        return (RK_OP, VNONE, VNONE);
    };
    if c.a == t.b && c.b == t.c {
        return (same, t.b, t.c);
    }
    if c.a == t.c && c.b == t.b {
        return (swapped, t.c, t.b);
    }
    return (RK_OP, VNONE, VNONE);
}

const fn red_simd_code(op: u8) u16 {
    let c = if op == O_AND {
        core::SIMD_REDUCE_AND
    } else if op == O_OR {
        core::SIMD_REDUCE_OR
    } else if op == O_XOR {
        core::SIMD_REDUCE_XOR
    } else if op == O_MUL || op == O_FMUL {
        core::SIMD_REDUCE_MUL
    } else {
        core::SIMD_REDUCE_ADD
    };
    return (core::OP_SIMD + c as u32) as u16;
}

const fn plain_load(b: &Body, v: Value, ty: u8) bool {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return false;
    }
    let t = b.insts[v as usize];
    return t.op == O_LOAD && t.ty == ty && (t.aux & MEM_VOLATILE) == 0;
}

const fn lane_bits(b: &Body, v: Value) Option<u64> {
    return if v == VNONE {
        Some(0u64)
    } else {
        const_bits(b, v)
    };
}

const fn access_bytes(b: &Body, t: Inst, ptr: u32) i64 {
    return type_bytes(
        if t.op == O_LOAD {
            t.ty
        } else {
            b.type_of(t.b)
        },
        ptr,
    );
}

const fn touches(t: Inst) bool {
    return t.op == O_LOAD || writes_memory(t);
}

const fn extract_src(b: &Body, v: Value) (Value, u32, bool) {
    if v == VNONE || (v & (VPARAM | VFLAG)) != 0 {
        return VNONE, 0, false;
    }
    let mut x = v;
    let mut mark = false;
    if b.insts[x as usize].op == O_SECRET {
        mark = true;
        x = b.insts[x as usize].a;
        if x == VNONE || (x & (VPARAM | VFLAG)) != 0 {
            return VNONE, 0, false;
        }
    }
    let t = b.insts[x as usize];
    if t.op != O_VEXTRACT {
        return VNONE, 0, false;
    }
    return t.a, t.aux as u32, mark;
}

spec fn fit_valid(got: u32, n: u32, size: u32, m: u32) bool {
    return (m == 0 || m <= got && m <= n && m as u64 * size as u64 >= VBYTES as u64 && (m & m - 1) == 0) && (got as u64 * size as u64 >= VBYTES as u64 ==> m != 0);
}

lemma slp_fit_valid_4(got: u32, n: u32)
    requires n == 4 || n == 8 || n == 16
    ensures fit_valid(got, n, 4, fit(got, n, 4))
{
    let m = fit(got, n, 4);
    if n == 4 {
        assert(
            m == if got >= 4 {
                4u32
            } else {
                0u32
            },
        );
    } else if n == 8 {
        assert(
            m == if got >= 8 {
                8u32
            } else if got >= 4 {
                4u32
            } else {
                0u32
            },
        );
    } else {
        assert(
            m == if got >= 16 {
                16u32
            } else if got >= 8 {
                8u32
            } else if got >= 4 {
                4u32
            } else {
                0u32
            },
        );
    }
}

lemma slp_fit_valid_8(got: u32, n: u32)
    requires n == 2 || n == 4 || n == 8 || n == 16
    ensures fit_valid(got, n, 8, fit(got, n, 8))
{
    let m = fit(got, n, 8);
    if n == 2 {
        assert(
            m == if got >= 2 {
                2u32
            } else {
                0u32
            },
        );
    } else if n == 4 {
        assert(
            m == if got >= 4 {
                4u32
            } else if got >= 2 {
                2u32
            } else {
                0u32
            },
        );
    } else if n == 8 {
        assert(
            m == if got >= 8 {
                8u32
            } else if got >= 4 {
                4u32
            } else if got >= 2 {
                2u32
            } else {
                0u32
            },
        );
    } else {
        assert(
            m == if got >= 16 {
                16u32
            } else if got >= 8 {
                8u32
            } else if got >= 4 {
                4u32
            } else if got >= 2 {
                2u32
            } else {
                0u32
            },
        );
    }
}

lemma slp_perm_bijection(n: u32, s: u32, k: u32)
    requires n == 2 || n == 4 || n == 8 || n == 16
    requires s < 2 * n
    requires k < n
    ensures perm_lane(n, s, k) < n
    ensures perm_back(n, s, k) < n
    ensures perm_lane(n, s, perm_back(n, s, k)) == k
    ensures perm_back(n, s, perm_lane(n, s, k)) == k
{
    if s < n {
        if n == 2 {
            assert((k ^ s) < 2);
        } else if n == 4 {
            assert((k ^ s) < 4);
        } else if n == 8 {
            assert((k ^ s) < 8);
        } else {
            assert((k ^ s) < 16);
        }
    } else {
        let j = (k + s - n) % n;
        assert(j < n);
        assert((j + 2 * n - s) % n == k);
        let p = (k + 2 * n - s) % n;
        assert(p < n);
        assert((p + s - n) % n == k);
    }
}

lemma slp_perm_zip_bounds(n: u32, s: u32, k: u32)
    requires n == 2 || n == 4 || n == 8 || n == 16
    requires s == 2 * n || s == 2 * n + 1
    requires k < n
    ensures perm_lane(n, s, k) < n
{
    if s == 2 * n {
        assert(perm_lane(n, s, k) == k / 2);
    } else {
        assert(perm_lane(n, s, k) == n / 2 + k / 2);
    }
}

lemma slp_contig_offsets(base: int, off: int, size: int, n: int, q1: int, q2: int, b1: int, b2: int)
    requires size > 0 && n > 0
    requires 0 <= q1 && q1 < n && 0 <= q2 && q2 < n
    requires 0 <= b1 && b1 < size && 0 <= b2 && b2 < size
    ensures base + off <= base + off + q1 * size + b1
    ensures base + off + q1 * size + b1 < base + off + n * size
    ensures q1 < q2 ==> base + off + q1 * size + size <= base + off + q2 * size
    ensures q1 != q2 ==> base + off + q1 * size + b1 != base + off + q2 * size + b2
{
    if q1 < q2 {
        assert((q2 - q1 - 1) * size >= 0);
    } else if q2 < q1 {
        assert((q1 - q2 - 1) * size >= 0);
    }
}

lemma slp_apart_disjoint(base: int, ox: int, sx: int, oy: int, sy: int, bx: int, by: int)
    requires sx > 0 && sy > 0
    requires 0 <= bx && bx < sx && 0 <= by && by < sy
    requires ox + sx <= oy || oy + sy <= ox
    ensures base + ox + bx != base + oy + by
{}

lemma slp_comm_swap_int(a32: u32, b32: u32, a64: u64, b64: u64)
    ensures a32.wrapping_add(b32) == b32.wrapping_add(a32)
    ensures a32.wrapping_mul(b32) == b32.wrapping_mul(a32)
    ensures (a32 & b32) == (b32 & a32)
    ensures (a32 | b32) == (b32 | a32)
    ensures (a32 ^ b32) == (b32 ^ a32)
    ensures a64.wrapping_add(b64) == b64.wrapping_add(a64)
    ensures a64.wrapping_mul(b64) == b64.wrapping_mul(a64)
    ensures (a64 & b64) == (b64 & a64)
    ensures (a64 | b64) == (b64 | a64)
    ensures (a64 ^ b64) == (b64 ^ a64)
{}

lemma slp_identity_lanes(x32: u32, x64: u64)
    ensures x32.wrapping_add(0) == x32
    ensures x32.wrapping_sub(0) == x32
    ensures (x32 | 0) == x32
    ensures (x32 ^ 0) == x32
    ensures x64.wrapping_add(0) == x64
    ensures x64.wrapping_sub(0) == x64
    ensures (x64 | 0) == x64
    ensures (x64 ^ 0) == x64
{}

lemma slp_select_shared_cond(c: bool, a0: u64, a1: u64, b0: u64, b1: u64)
    ensures c ==> if c {
        a0
    } else {
        b0
    } == a0 && if c {
        a1
    } else {
        b1
    } == a1
    ensures !c ==> if c {
        a0
    } else {
        b0
    } == b0 && if c {
        a1
    } else {
        b1
    } == b1
{}

lemma slp_mul32_ac(a: u32, b: u32, c: u32)
    ensures a.wrapping_mul(b) == b.wrapping_mul(a)
    ensures a.wrapping_mul(b).wrapping_mul(c) == a.wrapping_mul(b.wrapping_mul(c))
{
    let m: int = 0x100000000;
    let ai = a as int;
    let bi = b as int;
    let ci = c as int;
    arith::mul_nonneg(ai, bi);
    arith::mul_nonneg(bi, ci);
    arith::mod_mul(ai * bi, ci, m);
    arith::mod_mul(ai, bi * ci, m);
}

lemma slp_red_chunk_add_u32(a0: u32, a1: u32, a2: u32, a3: u32, b0: u32, b1: u32, b2: u32, b3: u32, tail: u32)
    ensures a0.wrapping_add(b0).wrapping_add(a1.wrapping_add(b1)).wrapping_add(
        a2.wrapping_add(b2).wrapping_add(a3.wrapping_add(b3)),
    ).wrapping_add(tail) == a0.wrapping_add(a1).wrapping_add(a2).wrapping_add(a3).wrapping_add(b0).wrapping_add(b1).wrapping_add(
        b2,
    ).wrapping_add(b3).wrapping_add(tail)
{}

lemma slp_red_chunk_mul_u32(a0: u32, a1: u32, a2: u32, a3: u32, b0: u32, b1: u32, b2: u32, b3: u32, tail: u32)
    ensures a0.wrapping_mul(b0).wrapping_mul(a1.wrapping_mul(b1)).wrapping_mul(
        a2.wrapping_mul(b2).wrapping_mul(a3.wrapping_mul(b3)),
    ).wrapping_mul(tail) == a0.wrapping_mul(a1).wrapping_mul(a2).wrapping_mul(a3).wrapping_mul(b0).wrapping_mul(b1).wrapping_mul(
        b2,
    ).wrapping_mul(b3).wrapping_mul(tail)
{
    let p01 = a0.wrapping_mul(a1);
    let q01 = b0.wrapping_mul(b1);
    slp_mul32_ac(a0, b0, a1.wrapping_mul(b1));
    slp_mul32_ac(b0, a1, b1);
    slp_mul32_ac(a1, b0, b1);
    slp_mul32_ac(a0, a1, b0.wrapping_mul(b1));
    assert(a0.wrapping_mul(b0).wrapping_mul(a1.wrapping_mul(b1)) == p01.wrapping_mul(q01));

    let p23 = a2.wrapping_mul(a3);
    let q23 = b2.wrapping_mul(b3);
    slp_mul32_ac(a2, b2, a3.wrapping_mul(b3));
    slp_mul32_ac(b2, a3, b3);
    slp_mul32_ac(a3, b2, b3);
    slp_mul32_ac(a2, a3, b2.wrapping_mul(b3));
    assert(a2.wrapping_mul(b2).wrapping_mul(a3.wrapping_mul(b3)) == p23.wrapping_mul(q23));

    let pa = p01.wrapping_mul(p23);
    let pb = q01.wrapping_mul(q23);
    slp_mul32_ac(p01, q01, p23.wrapping_mul(q23));
    slp_mul32_ac(q01, p23, q23);
    slp_mul32_ac(p23, q01, q23);
    slp_mul32_ac(p01, p23, q01.wrapping_mul(q23));
    assert(p01.wrapping_mul(q01).wrapping_mul(p23.wrapping_mul(q23)) == pa.wrapping_mul(pb));

    slp_mul32_ac(p01, a2, a3);
    assert(pa == a0.wrapping_mul(a1).wrapping_mul(a2).wrapping_mul(a3));
    slp_mul32_ac(pa, q01, q23);
    slp_mul32_ac(pa, b0, b1);
    slp_mul32_ac(pa.wrapping_mul(q01), b2, b3);
    assert(pa.wrapping_mul(pb) == pa.wrapping_mul(b0).wrapping_mul(b1).wrapping_mul(b2).wrapping_mul(b3));
}

lemma slp_red_chunk_and_u32(a0: u32, a1: u32, a2: u32, a3: u32, b0: u32, b1: u32, b2: u32, b3: u32, tail: u32)
    ensures (a0 & b0 & (a1 & b1) & (a2 & b2 & (a3 & b3)) & tail) == (a0 & a1 & a2 & a3 & b0 & b1 & b2 & b3 & tail)
{}

lemma slp_red_chunk_or_u32(a0: u32, a1: u32, a2: u32, a3: u32, b0: u32, b1: u32, b2: u32, b3: u32, tail: u32)
    ensures (a0 | b0 | (a1 | b1) | (a2 | b2 | (a3 | b3)) | tail) == (a0 | a1 | a2 | a3 | b0 | b1 | b2 | b3 | tail)
{}

lemma slp_red_chunk_xor_u32(a0: u32, a1: u32, a2: u32, a3: u32, b0: u32, b1: u32, b2: u32, b3: u32, tail: u32)
    ensures (a0 ^ b0 ^ (a1 ^ b1) ^ (a2 ^ b2 ^ (a3 ^ b3)) ^ tail) == (a0 ^ a1 ^ a2 ^ a3 ^ b0 ^ b1 ^ b2 ^ b3 ^ tail)
{}

lemma slp_red_chunk_equiv_u64(a0: u64, a1: u64, b0: u64, b1: u64, tail: u64)
    ensures a0.wrapping_add(b0).wrapping_add(a1.wrapping_add(b1)).wrapping_add(tail) == a0.wrapping_add(a1).wrapping_add(
        b0,
    ).wrapping_add(b1).wrapping_add(tail)
    ensures (a0 & b0 & (a1 & b1) & tail) == (a0 & a1 & b0 & b1 & tail)
    ensures (a0 | b0 | (a1 | b1) | tail) == (a0 | a1 | b0 | b1 | tail)
    ensures (a0 ^ b0 ^ (a1 ^ b1) ^ tail) == (a0 ^ a1 ^ b0 ^ b1 ^ tail)
{}

lemma slp_ieee_float_non_assoc()
    ensures 1.0e20f32 + -1.0e20f32 + 1.0f32 != 1.0e20f32 + (-1.0e20f32 + 1.0f32)
    ensures 1.0e20f64 + -1.0e20f64 + 1.0f64 != 1.0e20f64 + (-1.0e20f64 + 1.0f64)
    ensures 1.0e30f32 * 1.0e30f32 * 1.0e-30f32 != 1.0e30f32 * (1.0e30f32 * 1.0e-30f32)
    ensures 1.0e200f64 * 1.0e200f64 * 1.0e-200f64 != 1.0e200f64 * (1.0e200f64 * 1.0e-200f64)
{}

lemma slp_wide_bit_layout(q1: u32, q2: u32, lb: u32, n: u32)
    requires lb == 8 || lb == 16 || lb == 32 || lb == 64
    requires n <= 64
    requires q1 < n && q2 < n && q1 < q2
    ensures q1 * lb % 64 + lb <= 64
    ensures q1 * lb / 64 < q2 * lb / 64 || q1 * lb / 64 == q2 * lb / 64 && q1 * lb % 64 + lb <= q2 * lb % 64
{
    if lb == 8 {
        assert(q1 * 8 % 64 + 8 <= 64);
    } else if lb == 16 {
        assert(q1 * 16 % 64 + 16 <= 64);
    } else if lb == 32 {
        assert(q1 * 32 % 64 + 32 <= 64);
    } else {
        assert(q1 * 64 % 64 == 0);
        assert(q1 * 64 / 64 == q1);
        assert(q2 * 64 / 64 == q2);
    }
}

lemma slp_cond_neg_i32(v: u32)
    ensures (v ^ 0u32).wrapping_sub(0u32) == v
    ensures (v ^ 0xFFFFFFFFu32).wrapping_sub(0xFFFFFFFFu32) == 0u32.wrapping_sub(v)
{}

lemma slp_cond_neg_i64(v: u64)
    ensures (v ^ 0u64).wrapping_sub(0u64) == v
    ensures (v ^ 0xFFFFFFFFFFFFFFFFu64).wrapping_sub(0xFFFFFFFFFFFFFFFFu64) == 0u64.wrapping_sub(v)
{}

lemma slp_fsub_eq_fadd_neg_f32(a: f32, b: f32, bits: u32)
    ensures a.is_finite() && b.is_finite() ==> a - b == a + -b
    ensures (a - b).is_nan() == (a + -b).is_nan()
    ensures (bits ^ 0u32) == bits
    ensures (bits ^ 0x80000000u32 ^ 0x80000000u32) == bits
    ensures ((bits ^ 0x80000000u32) & 0x7FFFFFFFu32) == (bits & 0x7FFFFFFFu32)
{}

lemma slp_fsub_eq_fadd_neg_f64(a: f64, b: f64, bits: u64)
    ensures a.is_finite() && b.is_finite() ==> a - b == a + -b
    ensures (a - b).is_nan() == (a + -b).is_nan()
    ensures (bits ^ 0u64) == bits
    ensures (bits ^ 0x8000000000000000u64 ^ 0x8000000000000000u64) == bits
    ensures ((bits ^ 0x8000000000000000u64) & 0x7FFFFFFFFFFFFFFFu64) == (bits & 0x7FFFFFFFFFFFFFFFu64)
{}

lemma slp_mixed_sign_red_equiv_u32(a: u32, b: u32, c: u32, d: u32)
    ensures a.wrapping_add(b).wrapping_sub(c.wrapping_add(d)) == a.wrapping_add(b).wrapping_add(0u32.wrapping_sub(c)).wrapping_add(
        0u32.wrapping_sub(d),
    )
    ensures a.wrapping_sub(b).wrapping_add(c).wrapping_sub(d) == a.wrapping_add(0u32.wrapping_sub(b)).wrapping_add(c).wrapping_add(
        0u32.wrapping_sub(d),
    )
{}

spec fn slp_alt_lane(a: u32, b: u32, sub: bool) u32 {
    return a.wrapping_add(
        (b ^ if sub {
            0xFFFFFFFFu32
        } else {
            0u32
        }).wrapping_sub(
            if sub {
                0xFFFFFFFFu32
            } else {
                0u32
            },
        ),
    );
}

lemma slp_alt_addsub_equiv(a0: u32, b0: u32, a1: u32, b1: u32, sub0: bool, sub1: bool)
    ensures slp_alt_lane(a0, b0, sub0) == if sub0 {
        a0.wrapping_sub(b0)
    } else {
        a0.wrapping_add(b0)
    }
    ensures slp_alt_lane(a1, b1, sub1) == if sub1 {
        a1.wrapping_sub(b1)
    } else {
        a1.wrapping_add(b1)
    }
{}
