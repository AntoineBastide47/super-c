// LIR loop vector body emission, masked tails, unrolling, and unroll-and-jam.
import lir::loops::core as *;
import lir::loops::driver as *;
import lir::loops::final_values as *;
import lir::loops::vec_plan as *;
import lir::loops::linearize as *;
import lir::loops::vec_ops as *;
import lir::loops::transform as *;
import lir::loops::iv_rewrites as *;
import lir::ir as *;
import lir::verify as lv;
import ir::core as core;
import ast::ast as ast;

const SR_DEP: u32 = 1;
const SR_COND: u32 = 2;
const SR_OVF: u32 = 4;
const SR_OVF_COND: u32 = 8;
const SR_NON_ASSOC_SEL: u32 = 16;

extend LoopOpt {
    // Materializes the vectorized (or `nv`-way interleaved) loop nest planned by `vplan_with`:
    // builds the trip-count guard and optional runtime alias/overflow check blocks, vector preheader,
    // main vector loop (via `vbody`), optional fused 1-copy vector epilogue, reduction horizontal-combine
    // exit block, and masked or scalar tail epilogue. Preserves SSA form and branch weights.
    pub(module) fn vectorize(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32, nv: u32) {
        self.wide = self.wide || !self.vone && self.vlanes * self.vsz > self.vmax;
        self.vdummy = NONE;
        let hb = b.blocks[h as usize];
        if self.report && !self.vone {
            let vl = b.lines[b.locs[hb.start as usize] as usize];
            self.unreject(vl);
            if (hb.flags & BLOCK_EPI) == 0 {
                self.vectorized.push(VecEvent { loc: vl, lanes: self.vlanes, copies: nv, kind: "loop" });
            }
        }
        let hf = hb.flags & ~BLOCK_EPI;
        let ub = b.blocks[u as usize];
        let l0 = b.locs[hb.start as usize];
        let qt = b.params[(self.viv & ~VPARAM) as usize];
        let step = self.vlanes * nv;
        let nred = self.vred.len() as u32;
        let nfo = self.vfop.len() as u32;
        let ks = self.vqk.trailing_zeros();
        let mut cap: u64 = 0;
        let mut nhalf: u32 = 0;
        self.vhalf_idx.truncate(0);
        for r in 0..nred {
            if self.half16_red(r) {
                self.vhalf_idx.push(nhalf);
                nhalf += 1;
                if cap == 0 || 65535u64 < cap {
                    cap = 65535u64;
                }
            } else {
                self.vhalf_idx.push(NONE);
                if self.count_red(r) {
                    cap = lane_cap(cap, self.acc_ty(b, r), b.params[(self.vred[r as usize] & ~VPARAM) as usize]);
                }
            }
        }
        let mut most = cap * step as u64;
        let from = b.edge_arg(term(b, p).a, (self.viv & ~VPARAM) - hb.param_start);
        let far = top_of(b, ast::pick(self.vrev, from, self.vn), type_bits(qt, 8), 4);
        if most > mask_of(type_bits(qt, 8)) / self.vqk as u64 || far <= most || self.epi_rem_max <= most {
            most = 0;
        }
        self.vmt = self.masked_tail(b, u, nv);
        let (mut min_trip, _) = if !self.vrev && self.vqk == 1 && !self.vstrided {
            assumed_trip_bounds(b, p, from, self.vn, self.vsigned, type_bits(qt, 8))
        } else {
            (0u64, u64::MAX)
        };
        if min_trip == 0 && !self.vrev && self.vqk == 1 && !self.vstrided && self.prove_min_trip_ge_one(
            b,
            h,
            p,
            from,
            self.vn,
            self.vsigned,
        ) {
            min_trip = 1;
        }
        let exact_div = !self.vrev && !self.vexit && self.vqk == 1 && !self.vstrided && most == 0 && !is_const(
            b,
            self.vn,
        ) && is_const(b, from) && (raw_const(b, from) & mask_of(type_bits(qt, 8))) == 0 && assumed_divisible(
            b,
            p,
            self.vn,
            step,
        );
        if exact_div {
            self.vtail = false;
            self.vmt = false;
        }
        if self.vtail || self.vmt {
            let init = b.edge_arg(term(b, p).a, (self.viv & ~VPARAM) - hb.param_start);
            let top = 1u64 << (type_bits(qt, 8) - 1) as u64;
            if is_const(b, init) && is_const(b, self.vn) {
                let (i, n) = (
                    raw_const(b, init) & mask_of(type_bits(qt, 8)),
                    raw_const(b, self.vn) & mask_of(type_bits(qt, 8))
                );
                if i <= n && n < top && (n - i) % step as u64 == 0 {
                    self.vtail = false;
                    self.vmt = false;
                }
            }
        }
        let mut once = false;
        {
            let init = b.edge_arg(term(b, p).a, (self.viv & ~VPARAM) - hb.param_start);
            if !self.vrev && !self.vexit && self.vqk == 1 && !self.vstrided {
                if self.epi_rem_max < 2 * step as u64 {
                    once = true;
                } else if is_const(b, init) && is_const(b, self.vn) {
                    let m = mask_of(type_bits(qt, 8));
                    let (i, n) = (raw_const(b, init) & m, raw_const(b, self.vn) & m);
                    once = i <= n && n - i >= step as u64 && n - i < 2 * step as u64;
                }
            }
        }
        let mut checks = self.vca.len() != 0 || self.vblk.len() != 0 || self.vmdp.len() != 0;
        for k in 0..self.lcl.len() {
            let s = self.lcl[k];
            if s >= ub.start && s < ub.start + ub.len && !self.lcl_masked(type_bytes(b.insts[s as usize].ty, 8)) {
                checks = true;
            }
        }
        let mut fuse_epi = !exact_div && !checks && nv > 1 && self.vlanes > 1 && nv * self.vlanes >= EPI_LANES && (hb.flags & BLOCK_EPI) == 0 && !self.vone && !self.vtail && !self.vexit && !self.vrev && !self.vmt && most == 0 && self.vmodk == 0 && nred > 0 && nfo == 0 && self.vlmp.len() == 0 && self.vpsp.len() == 0 && self.vmdp.len() == 0 && !self.masked_tail(
            b,
            u,
            1,
        );
        if fuse_epi {
            for r in 0..nred {
                let pv = self.vred[r as usize];
                if self.vord[r as usize] || self.count_red(r) || self.half16_red(r) || self.vzr[r as usize] || self.vfr[r as usize] != 0 || self.vam.contains(
                    &pv,
                ) || self.vak.contains(&pv) {
                    fuse_epi = false;
                }
            }
        }
        // Emit trip-count guard block `g` and runtime alias/overflow dispatch into vector preheader `vp`.
        let g = b.blocks.len() as u32;
        let vp = g + 1 + checks as u32;
        let vl = vp + 1;
        let lb = vp + 2;
        let vx = vp + 2 + self.vexit as u32;
        let evl = vx + 1;
        let er = vx + 2;
        let sp = vx + 1 + ast::pick(fuse_epi, 2u32, 0u32);
        let gps = self.vblock_params(b, h);
        let gstart = b.insts.len() as u32;
        let i0 = VPARAM | gps + (self.viv & ~VPARAM) - hb.param_start;
        let skip_clamp = self.vrev && !self.vsigned || !self.vrev && self.vqk == 1 && !self.vstrided && min_trip >= 1;
        let mut d = if self.vrev {
            i0
        } else {
            self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: self.vn, b: i0, c: 0 }, l0)
        };
        if self.vqk > 1 {
            let one = self.vconst(b, qt, 1, l0);
            let d1 = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: d, b: one, c: 0 }, l0);
            if self.vqk.is_power_of_two() {
                let sh = self.vconst(b, qt, ks as u64, l0);
                let d2 = self.vi(b, Inst { op: O_LSHR, ty: qt, aux: 0, a: d1, b: sh, c: 0 }, l0);
                d = self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: d2, b: one, c: 0 }, l0);
            } else {
                let kv = self.vconst(b, qt, self.vqk, l0);
                d = self.vi(b, Inst { op: O_UDIV, ty: qt, aux: 0, a: d1, b: kv, c: 0 }, l0);
            }
        }
        if self.vstrided && !self.vrev && (self.vqk == 1 || self.vqk.is_power_of_two()) {
            let one = self.vconst(b, qt, 1, l0);
            d = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: d, b: one, c: 0 }, l0);
        }
        let z = self.vconst(b, qt, 0, l0);
        let mut trips = if skip_clamp {
            d
        } else {
            let lt = if self.vrev && self.vsigned {
                self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_SLT, a: self.vn, b: i0, c: 0 }, l0)
            } else {
                self.vi(
                    b,
                    Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(self.vsigned, C_SLT, C_ULT), a: i0, b: self.vn, c: 0 },
                    l0,
                )
            };
            self.vi(b, Inst { op: O_SELECT, ty: qt, aux: 0, a: lt, b: d, c: z }, l0)
        };
        if most != 0 {
            trips = self.at_most(b, trips, most, l0);
        }
        let cnt = if exact_div {
            trips
        } else if step.is_power_of_two() {
            let mk = self.vconst(b, qt, ~((step - 1) as u64) & mask_of(type_bits(qt, 8)), l0);
            self.vi(b, Inst { op: O_AND, ty: qt, aux: 0, a: trips, b: mk, c: 0 }, l0)
        } else {
            let sv = self.vconst(b, qt, step, l0);
            let rem = self.vi(b, Inst { op: O_UREM, ty: qt, aux: 0, a: trips, b: sv, c: 0 }, l0);
            self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: trips, b: rem, c: 0 }, l0)
        };
        let cnt1 = if !fuse_epi {
            VNONE
        } else if self.vlanes.is_power_of_two() {
            let mk1 = self.vconst(b, qt, ~((self.vlanes - 1) as u64) & mask_of(type_bits(qt, 8)), l0);
            self.vi(b, Inst { op: O_AND, ty: qt, aux: 0, a: trips, b: mk1, c: 0 }, l0)
        } else {
            let sv1 = self.vconst(b, qt, self.vlanes, l0);
            let rem1 = self.vi(b, Inst { op: O_UREM, ty: qt, aux: 0, a: trips, b: sv1, c: 0 }, l0);
            self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: trips, b: rem1, c: 0 }, l0)
        };
        let direct_exit = if exact_div && !checks {
            self.clean_exit_edge(b, h)
        } else {
            NONE
        };
        let always_vec = !checks && !self.vmt && most == 0 && min_trip >= step as u64;
        let always_v1 = fuse_epi && min_trip >= self.vlanes as u64;
        let mut ok = self.vi(
            b,
            Inst {
                op: O_ICMP,
                ty: T_I8,
                aux: C_NE,
                a: if self.vmt {
                    trips
                } else if fuse_epi {
                    cnt1
                } else {
                    cnt
                },
                b: z,
                c: 0,
            },
            l0,
        );
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            self.args.push(VPARAM | gps + q);
        }
        let none: []Value = [];
        if checks {
            let to_sp = b.edge(sp, &self.args);
            let to_checks = b.edge(g + 1, none);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: ok, b: to_checks, c: to_sp }, l0);
            self.vblock(b, g, gstart, gps, hb.param_len, hf, p);
            ok = VNONE;
        }
        self.vinvp.truncate(0);
        let cstart = b.insts.len() as u32;
        if checks {
            for i in ub.start..ub.start + ub.len - 1 {
                if self.vk[(i - ub.start) as usize] == VK_INVP {
                    let s = self.vi(b, b.insts[i as usize], b.locs[i as usize]);
                    self.vinvp.push((i, s));
                }
            }
        }
        for k in 0..self.vca.len() {
            let (alo, ahi) = self.vrange(b, self.vca[k], i0, l0);
            let (blo, bhi) = self.vrange(b, self.vcb[k], i0, l0);
            let c1 = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: ahi, b: blo, c: 0 }, l0);
            let c2 = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: bhi, b: alo, c: 0 }, l0);
            let apart = self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: c1, b: c2, c: 0 }, l0);
            ok = self.both(b, ok, apart, l0);
        }
        for k in 0..self.lcl.len() {
            if self.lcl[k] < ub.start || self.lcl[k] >= ub.start + ub.len || self.lcl_masked(
                type_bytes(b.insts[self.lcl[k] as usize].ty, 8),
            ) {
                continue;
            }
            let it = self.vblkt;
            let (lo, _) = self.vrange(b, self.lcl[k], i0, l0);
            let ai = self.vi(b, Inst { op: O_PTRTOINT, ty: it, aux: 0, a: lo, b: VNONE, c: VNONE }, l0);
            let km = self.vconst(b, it, self.vlanes * type_bytes(b.insts[self.lcl[k] as usize].ty, 8) - 1, l0);
            let mis = self.vi(b, Inst { op: O_AND, ty: it, aux: 0, a: ai, b: km, c: 0 }, l0);
            let z0 = self.vconst(b, it, 0, l0);
            let al = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: mis, b: z0, c: 0 }, l0);
            ok = self.both(b, ok, al, l0);
        }
        for k in 0..self.vblk.len() {
            let it = self.vblkt;
            let (lo, hi) = self.vrange(b, self.vblk[k], i0, l0);
            let is_rev = self.kind(b, self.latch, b.insts[self.vblk[k] as usize].a) == VK_RADDR;
            let edge = ast::pick(is_rev, hi, lo);
            let ai = self.vi(b, Inst { op: O_PTRTOINT, ty: it, aux: 0, a: edge, b: VNONE, c: VNONE }, l0);
            let gb = step * type_bytes(b.insts[self.vblk[k] as usize].ty, 8);
            let km = self.vconst(b, it, gb - 1, l0);
            let mis = self.vi(b, Inst { op: O_AND, ty: it, aux: 0, a: ai, b: km, c: 0 }, l0);
            let z0 = self.vconst(b, it, 0, l0);
            let al = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: mis, b: z0, c: 0 }, l0);
            ok = self.both(b, ok, al, l0);
        }
        for m in 0..self.vmdp.len() {
            let pv = self.vmdp[m];
            let rt = b.params[(pv & ~VPARAM) as usize];
            let u_val = self.vmdu[m];
            let r0 = VPARAM | gps + (pv & ~VPARAM) - hb.param_start;
            let max_v = mask_of(type_bits(rt, 8));
            let sv = self.vconst(b, rt, step, l0);
            let du = self.vi(b, Inst { op: O_SUB, ty: rt, aux: 0, a: u_val, b: sv, c: 0 }, l0);
            let lim_u = self.vconst(b, rt, max_v - 2 * step as u64, l0);
            let ok_u = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULE, a: du, b: lim_u, c: 0 }, l0);
            let ok_r0 = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: r0, b: u_val, c: 0 }, l0);
            ok = self.both(b, ok, ok_u, l0);
            ok = self.both(b, ok, ok_r0, l0);
        }
        let to_sp = if direct_exit != NONE {
            self.mapped_exit_edge(b, h, direct_exit, gps, true)
        } else {
            b.edge(sp, &self.args)
        };
        let to_vp = b.edge(vp, none);
        if always_vec || always_v1 {
            let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_vp, b: 0, c: 0 }, l0);
        } else {
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: ok, b: to_vp, c: to_sp }, l0);
        }
        if checks {
            self.vblock(b, g + 1, cstart, b.params.len() as u32, 0, hf, g);
        } else {
            self.vblock(b, g, gstart, gps, hb.param_len, hf, p);
        }
        let pstart = b.insts.len() as u32;
        let cu = if self.vqk > 1 && self.vqk.is_power_of_two() {
            let sh = self.vconst(b, qt, ks as u64, l0);
            self.vi(b, Inst { op: O_SHL, ty: qt, aux: 0, a: cnt, b: sh, c: 0 }, l0)
        } else if self.vqk > 1 {
            let kv = self.vconst(b, qt, self.vqk, l0);
            self.vi(b, Inst { op: O_MUL, ty: qt, aux: 0, a: cnt, b: kv, c: 0 }, l0)
        } else {
            cnt
        };
        let iend = if exact_div && self.vqk == 1 {
            self.vn
        } else {
            self.vi(b, Inst { op: ast::pick(self.vrev, O_SUB, O_ADD), ty: qt, aux: 0, a: i0, b: cu, c: 0 }, l0)
        };
        let iend1 = if !fuse_epi {
            VNONE
        } else {
            let cu1 = if self.vqk > 1 && self.vqk.is_power_of_two() {
                let sh = self.vconst(b, qt, ks as u64, l0);
                self.vi(b, Inst { op: O_SHL, ty: qt, aux: 0, a: cnt1, b: sh, c: 0 }, l0)
            } else if self.vqk > 1 {
                let kv = self.vconst(b, qt, self.vqk, l0);
                self.vi(b, Inst { op: O_MUL, ty: qt, aux: 0, a: cnt1, b: kv, c: 0 }, l0)
            } else {
                cnt1
            };
            self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: i0, b: cu1, c: 0 }, l0)
        };
        let lim = if most != 0 {
            let mv = self.vconst(b, qt, most * self.vqk as u64, l0);
            self.vi(b, Inst { op: ast::pick(self.vrev, O_SUB, O_ADD), ty: qt, aux: 0, a: i0, b: mv, c: 0 }, l0)
        } else {
            VNONE
        };
        self.vpowers(b, u, nv, l0);
        self.vinv.truncate(0);
        self.vspl.truncate(0);
        fill(&mut self.vmap, (nv * ub.len) as usize, VNONE);
        if !checks {
            for i in ub.start..ub.start + ub.len - 1 {
                if self.vk[(i - ub.start) as usize] == VK_INVP {
                    let s = self.vi(b, b.insts[i as usize], b.locs[i as usize]);
                    self.vinvp.push((i, s));
                }
            }
        }
        for i in ub.start..ub.start + ub.len - 1 {
            let x = (i - ub.start) as usize;
            if self.vk[x] == VK_INV {
                let s = self.vi(b, b.insts[i as usize], b.locs[i as usize]);
                self.vsplat(b, u, s, l0);
                let sv = self.vval(b, u, 0, s);
                for c in 0..nv {
                    self.vmap[(c * ub.len) as usize + x] = sv;
                }
            }
        }
        for i in ub.start..ub.start + ub.len - 1 {
            let x = (i - ub.start) as usize;
            let t = b.insts[i as usize];
            if self.vid[x] != 0 {
                self.vsplat(b, u, self.vida[x], l0);
                self.vsplat(b, u, self.vidb[x], l0);
                continue;
            }
            if self.vk[x] == VK_LM {
                let mut m: usize = 0;
                while self.vlma[m] != i {
                    m += 1;
                }
                let xv = ast::pick(self.vlminv[m], t.c, t.b);
                if xv != self.viv {
                    self.vsplat(b, u, xv, l0);
                }
                continue;
            }
            if self.vk[x] == VK_PSCAN {
                let ps = self.pscan_of(i) as usize;
                let ls = self.vps_lstart[ps] as usize;
                let ll = self.vps_llen[ps] as usize;
                for j in ls..ls + ll {
                    let uo = self.vps_leaves[j];
                    if uo != self.viv {
                        self.vsplat(b, u, uo, l0);
                    }
                }
                continue;
            }
            if self.vk[x] == VK_RED && self.vwa[self.red_of(i) as usize] != 0 {
                self.vsplat(b, u, self.vrn[self.red_of(i) as usize], l0);
                continue;
            }
            if self.vk[x] == VK_RED && self.vcw[self.red_of(i) as usize] != VNONE {
                self.vsplat(b, u, self.cond_other(b, i), l0);
                continue;
            }
            if self.vk[x] == VK_LANE || self.vk[x] == VK_STORE || self.vk[x] == VK_MASK || self.vk[x] == VK_GADDR {
                let f = op_form(t.op);
                if t.op == O_STORE {
                    self.vsplat(b, u, t.b, l0);
                } else if t.op == O_SELECT {
                    self.vsplat(b, u, t.b, l0);
                    self.vsplat(b, u, t.c, l0);
                } else if t.op == O_FMA {
                    self.vsplat(b, u, t.a, l0);
                    self.vsplat(b, u, t.b, l0);
                    self.vsplat(b, u, t.c, l0);
                } else if t.op == O_CALL {
                    for q in 0..t.aux as u32 {
                        self.vsplat(b, u, b.pool[(t.c + q) as usize], l0);
                    }
                } else if self.vk[x] == VK_MASK && t.op == O_XOR && (self.kind(b, u, t.a) != VK_MASK || self.kind(
                    b,
                    u,
                    t.b,
                ) != VK_MASK) {} else if t.op != O_LOAD {
                    if lv::operand_a(f) {
                        self.vsplat(b, u, t.a, l0);
                    }
                    if lv::operand_b(f) {
                        self.vsplat(b, u, t.b, l0);
                    }
                }
            }
        }
        let down = !self.vtail && !self.vmt && !self.vexit && !self.vctr && self.vivp.len() == 0 && !is_const(b, cnt) && self.counter_free(
            b,
            u,
        );
        self.carry(b, u, nv);
        let ncar = self.vcar.len() as u32;
        self.args.truncate(0);
        self.args.push(ast::pick(down, cu, i0));
        let mut red_init = Vector::<Value>::new();
        for r in 0..nred {
            let rt = b.params[(self.vred[r as usize] & ~VPARAM) as usize];
            let vt = self.acc_ty(b, r);
            let id = if self.vord[r as usize] {
                VPARAM | gps + (self.vred[r as usize] & ~VPARAM) - hb.param_start
            } else if self.vrel[r as usize] != 0 || self.vfr[r as usize] != 0 || self.vak.contains(
                &self.vred[r as usize],
            ) {
                let r0 = VPARAM | gps + (self.vred[r as usize] & ~VPARAM) - hb.param_start;
                self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: r0, b: VNONE, c: VNONE }, l0)
            } else {
                let idv = self.identity(b, self.red_op(b, r), rt);
                self.vsplat_const(b, vt, idv, l0)
            };
            if fuse_epi {
                red_init.push(id);
            }
            for _ in 0..nv {
                self.args.push(id);
            }
        }
        for r in 0..nfo {
            let pv = self.vfop[r as usize];
            let rt = b.params[(pv & ~VPARAM) as usize];
            let r0 = VPARAM | gps + (pv & ~VPARAM) - hb.param_start;
            self.args.push(
                self.vi(b, Inst { op: O_SPLAT, ty: self.lane_ty(rt), aux: 0, a: r0, b: VNONE, c: VNONE }, l0),
            );
        }
        for g in 0..ncar {
            let (ma, off, aux) = self.vcar[g as usize];
            let (base, ty) = self.car_at(b, u, ma);
            for c in 0..nv {
                let o = off + c * self.vlanes * type_bytes(ty, 8);
                self.args.push(
                    self.vi(
                        b,
                        Inst {
                            op: O_LOAD,
                            ty: self.lane_ty(ty),
                            aux: aux & ~(MEM_BOOL | MEM_RANGE),
                            a: base,
                            b: VNONE,
                            c: o,
                        },
                        l0,
                    ),
                );
            }
        }
        let nlm = self.vlmp.len() as u32;
        for m in 0..nlm {
            let pv = self.vlmp[m as usize];
            let rt = b.params[(pv & ~VPARAM) as usize];
            let r0 = VPARAM | gps + (pv & ~VPARAM) - hb.param_start;
            let v0 = self.vi(b, Inst { op: O_SPLAT, ty: self.lane_ty(rt), aux: 0, a: r0, b: VNONE, c: VNONE }, l0);
            let p0 = self.vsplat_const(b, self.lane_ty(qt), 0u64, l0);
            for _ in 0..nv {
                self.args.push(v0);
                self.args.push(p0);
            }
        }
        let nps = self.vpsp.len() as u32;
        for ps in 0..nps {
            let pv = self.vpsp[ps as usize];
            let rt = b.params[(pv & ~VPARAM) as usize];
            let r0 = VPARAM | gps + (pv & ~VPARAM) - hb.param_start;
            self.args.push(
                self.vi(b, Inst { op: O_SPLAT, ty: self.lane_ty(rt), aux: 0, a: r0, b: VNONE, c: VNONE }, l0),
            );
        }
        let nmd = self.vmdp.len() as u32;
        self.vmd_uv.truncate(0);
        self.vmd_sv.truncate(0);
        for m in 0..nmd {
            let pv = self.vmdp[m as usize];
            let rt = b.params[(pv & ~VPARAM) as usize];
            let vt = self.lane_ty(rt);
            let bits = type_bits(rt, 8);
            let nw = (self.vlanes * bits + 63) / 64;
            let r0 = VPARAM | gps + (pv & ~VPARAM) - hb.param_start;
            let u_val = self.vmdu[m as usize];
            let uv = self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: u_val, b: VNONE, c: VNONE }, l0);
            let r0v = self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: r0, b: VNONE, c: VNONE }, l0);
            let sv = self.vsplat_const(b, vt, step, l0);
            self.vmd_uv.push(uv);
            self.vmd_sv.push(sv);
            for c in 0..nv {
                let wk = b.words.len() as u32;
                b.words.resize_default(b.words.len() + nw as usize);
                for j in 0..self.vlanes {
                    pack_lane(b, wk, j, bits, c * self.vlanes + j);
                }
                let ramp = self.vi(b, Inst { op: O_WCONST, ty: vt, aux: 0, a: wk, b: nw, c: VNONE }, l0);
                let t0 = self.vi(b, Inst { op: O_ADD, ty: vt, aux: 0, a: r0v, b: ramp, c: 0 }, l0);
                let s0 = self.vi(b, Inst { op: O_SUB, ty: vt, aux: 0, a: t0, b: uv, c: 0 }, l0);
                let init_c = self.vbeat(b, C_ULT, t0, s0, l0);
                self.args.push(init_c);
            }
        }
        for r in 0..nred {
            if self.half16_red(r) {
                let vt = self.acc_ty(b, r);
                let z0 = self.vsplat_const(b, vt, 0u64, l0);
                for _ in 0..nv {
                    self.args.push(z0);
                }
            }
        }
        let to_vl = b.edge(vl, &self.args);
        if self.vmt {
            let to_mt = b.edge(sp + ast::pick(self.vpred, 2u32, 1u32), &self.args);
            let any = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: cnt, b: z, c: 0 }, l0);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: any, b: to_vl, c: to_mt }, l0);
        } else if fuse_epi && !always_vec {
            self.args.truncate(0);
            self.args.push(i0);
            for r in 0..nred as usize {
                self.args.push(red_init[r]);
            }
            let to_evl = b.edge(evl, &self.args);
            let has_main = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: cnt, b: z, c: 0 }, l0);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: has_main, b: to_vl, c: to_evl }, l0);
        } else {
            let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_vl, b: 0, c: 0 }, l0);
        }
        // Wire vector loop header `vl` parameters (counter, accumulators, first-order recurrences, carried loads/scans).
        self.vblock(b, vp, pstart, b.params.len() as u32, 0, hf, g);
        let vps = b.params.len() as u32;
        b.params.push(qt);
        for r in 0..nred {
            let pt = self.acc_ty(b, r);
            for _ in 0..nv {
                b.params.push(pt);
            }
        }
        for r in 0..nfo {
            b.params.push(self.lane_ty(b.params[(self.vfop[r as usize] & ~VPARAM) as usize]));
        }
        self.vcur.truncate(0);
        for g in 0..ncar {
            let (_, ty) = self.car_at(b, u, self.vcar[g as usize].0);
            for _ in 0..nv {
                self.vcur.push(VPARAM | b.params.len() as u32);
                b.params.push(self.lane_ty(ty));
            }
        }
        self.vlm_cur.truncate(0);
        for m in 0..nlm {
            let rt = b.params[(self.vlmp[m as usize] & ~VPARAM) as usize];
            for _ in 0..nv {
                self.vlm_cur.push(VPARAM | b.params.len() as u32);
                b.params.push(self.lane_ty(rt));
                self.vlm_cur.push(VPARAM | b.params.len() as u32);
                b.params.push(self.lane_ty(qt));
            }
        }
        self.vps_cur.truncate(0);
        for ps in 0..nps {
            let rt = b.params[(self.vpsp[ps as usize] & ~VPARAM) as usize];
            self.vps_cur.push(VPARAM | b.params.len() as u32);
            b.params.push(self.lane_ty(rt));
        }
        self.vmd_cur.truncate(0);
        for m in 0..nmd {
            let rt = b.params[(self.vmdp[m as usize] & ~VPARAM) as usize];
            for _ in 0..nv {
                self.vmd_cur.push(VPARAM | b.params.len() as u32);
                b.params.push(self.lane_ty(rt));
            }
        }
        self.vhalf_cur.truncate(0);
        for r in 0..nred {
            if self.half16_red(r) {
                let pt = self.acc_ty(b, r);
                for _ in 0..nv {
                    self.vhalf_cur.push(VPARAM | b.params.len() as u32);
                    b.params.push(pt);
                }
            }
        }
        let lstart = b.insts.len() as u32;
        let vi = VPARAM | vps;
        self.vqc.truncate(0);
        for c in 0..ast::pick(self.vone, nv, 0u32) {
            self.vqc.push(
                if c == 0 {
                    vi
                } else {
                    let kc = self.vconst(b, qt, c * self.vqk, l0);
                    self.vi(b, Inst { op: ast::pick(self.vrev, O_SUB, O_ADD), ty: qt, aux: 0, a: vi, b: kc, c: 0 }, l0)
                },
            );
        }
        let end = ub.start + ub.len - 1;
        let split = if self.vexit && self.lsplit != NONE {
            ub.start + self.lsplit
        } else {
            NONE
        };
        self.vlord.truncate(0);
        for x in ub.start..end {
            self.vlord.push(x);
        }
        for y in 0..self.vacc.len() {
            let o = self.vacc[y];
            let first = if b.insts[o as usize].op == O_LOAD && !self.vexit {
                self.ahead_load(b, o)
            } else {
                NONE
            };
            if first == NONE || first == o {
                continue;
            }
            let mut zo: usize = 0;
            while self.vlord[zo] != o {
                zo += 1;
            }
            let mut zf: usize = 0;
            while self.vlord[zf] != first {
                zf += 1;
            }
            while zo > zf {
                self.vlord[zo] = self.vlord[zo - 1];
                zo -= 1;
            }
            self.vlord[zf] = o;
        }
        self.vic.truncate(0);
        let nb = self.vlord.len();
        let mut ri: usize = 0;
        while ri < nb {
            let mut j = ri + 1;
            if !self.apairs || !mem_op(b.insts[self.vlord[ri] as usize].op) {
                while j < nb && self.vlord[j] != split && (!self.apairs || !mem_op(b.insts[self.vlord[j] as usize].op)) {
                    j += 1;
                }
            }
            for c in 0..nv {
                for x in ri..j {
                    self.vic.push(c as u64 << 32 | self.vlord[x] as u64);
                }
            }
            ri = j;
        }
        let mut ls = self.vbody(b, hb, ub, u, nv, vps, vi, i0, gps, qt, split, vx, lb, lstart, hf, vp, l0);
        if self.vexit && (self.lsplit == NONE || self.lsplit == ub.len - 1) {
            ls = self.vexit_test(b, ub, nv, vps, vi, vx, lb, lstart, hf, vp, l0);
        }
        let sk = self.vconst(b, qt, step * self.vqk, l0);
        let vnext = self.vi(
            b,
            Inst { op: ast::pick(self.vrev || down, O_SUB, O_ADD), ty: qt, aux: 0, a: vi, b: sk, c: 0 },
            l0,
        );
        let last = if self.vtail {
            self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: self.vn, b: sk, c: 0 }, l0)
        } else {
            VNONE
        };
        let more = if once && !self.vtail {
            self.vconst(b, T_I8, 0, l0)
        } else if self.vtail {
            self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: vnext, b: last, c: 0 }, l0)
        } else if down {
            let z = self.vconst(b, qt, 0, l0);
            self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: vnext, b: z, c: 0 }, l0)
        } else {
            self.vi(
                b,
                Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(self.vrev, C_UGT, C_ULT), a: vnext, b: iend, c: 0 },
                l0,
            )
        };
        self.args.truncate(0);
        self.args.push(vnext);
        for r in 0..nred {
            for c in 0..nv {
                let x = self.vrup[r as usize] - ub.start;
                let cc = ast::pick(self.vord[r as usize], nv - 1, c);
                self.args.push(self.vmap[(cc * ub.len + x) as usize]);
            }
        }
        for r in 0..nfo {
            self.args.push(self.vmap[((nv - 1) * ub.len + self.vfox[r as usize] - ub.start) as usize]);
        }
        for q in 0..self.vcur.len() {
            self.args.push(self.vcur[q]);
        }
        for q in 0..self.vlm_cur.len() {
            self.args.push(self.vlm_cur[q]);
        }
        for q in 0..self.vps_cur.len() {
            self.args.push(self.vps_cur[q]);
        }
        for q in 0..self.vmd_next.len() {
            self.args.push(self.vmd_next[q]);
        }
        for q in 0..self.vhalf_next.len() {
            self.args.push(self.vhalf_next[q]);
        }
        let back = b.edge(vl, &self.args);
        self.args[0] = ast::pick(self.vtail, vnext, iend);
        let out = b.edge(ast::pick(self.vtail || self.vmt, sp + 1, vx), &self.args);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: more, b: back, c: out }, l0);
        if self.vexit {
            self.vblock(b, lb, ls, b.params.len() as u32, 0, hf, vl);
        } else {
            self.vblock(
                b,
                vl,
                lstart,
                vps,
                (1 + nred * nv + nfo + ncar * nv + 2 * nlm * nv + nps + nmd * nv + nhalf * nv) as u16,
                hf | BLOCK_NOVEC,
                vp,
            );
        }
        let xq = b.params.len() as u32;
        b.params.push(qt);
        let xps = b.params.len() as u32;
        for r in 0..nred {
            let pt = self.acc_ty(b, r);
            for _ in 0..nv {
                b.params.push(pt);
            }
        }
        for r in 0..nfo {
            b.params.push(self.lane_ty(b.params[(self.vfop[r as usize] & ~VPARAM) as usize]));
        }
        let xcar = b.params.len() as u32;
        for g in 0..ncar {
            let (_, ty) = self.car_at(b, u, self.vcar[g as usize].0);
            for _ in 0..nv {
                b.params.push(self.lane_ty(ty));
            }
        }
        let xlm = b.params.len() as u32;
        for m in 0..nlm {
            let rt = b.params[(self.vlmp[m as usize] & ~VPARAM) as usize];
            for _ in 0..nv {
                b.params.push(self.lane_ty(rt));
                b.params.push(self.lane_ty(qt));
            }
        }
        let xps_scan = b.params.len() as u32;
        for ps in 0..nps {
            let rt = b.params[(self.vpsp[ps as usize] & ~VPARAM) as usize];
            b.params.push(self.lane_ty(rt));
        }
        let xmd = b.params.len() as u32;
        for m in 0..nmd {
            let rt = b.params[(self.vmdp[m as usize] & ~VPARAM) as usize];
            for _ in 0..nv {
                b.params.push(self.lane_ty(rt));
            }
        }
        let xhalf = b.params.len() as u32;
        for r in 0..nred {
            if self.half16_red(r) {
                let pt = self.acc_ty(b, r);
                for _ in 0..nv {
                    b.params.push(pt);
                }
            }
        }
        let xstart = b.insts.len() as u32;
        if fuse_epi {
            self.args.truncate(0);
            self.args.push(VPARAM | xq);
            for r in 0..nred {
                self.args.push(self.vred_combine(b, r, xps, nv, l0));
            }
            let to_evl = b.edge(evl, &self.args);
            let to_er = b.edge(er, &self.args);
            let has_tail = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: cnt, b: cnt1, c: 0 }, l0);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: has_tail, b: to_evl, c: to_er }, l0);
            self.vblock(b, vx, xstart, xq, (1 + nred * nv) as u16, hf, vl);
            let evps = b.params.len() as u32;
            b.params.push(qt);
            for r in 0..nred {
                b.params.push(self.acc_ty(b, r));
            }
            let elstart = b.insts.len() as u32;
            let evi = VPARAM | evps;
            self.vic.truncate(0);
            for x in 0..self.vlord.len() {
                self.vic.push(self.vlord[x]);
            }
            let _ = self.vbody(b, hb, ub, u, 1, evps, evi, i0, gps, qt, NONE, er, 0, elstart, hf, vp, l0);
            let esk = self.vconst(b, qt, self.vlanes * self.vqk, l0);
            let evnext = self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: evi, b: esk, c: 0 }, l0);
            let emore = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: evnext, b: iend1, c: 0 }, l0);
            self.args.truncate(0);
            self.args.push(evnext);
            for r in 0..nred {
                self.args.push(self.vmap[(self.vrup[r as usize] - ub.start) as usize]);
            }
            let eback = b.edge(evl, &self.args);
            self.args[0] = iend1;
            let eout = b.edge(er, &self.args);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: emore, b: eback, c: eout }, l0);
            self.vblock(b, evl, elstart, evps, (1 + nred) as u16, hf | BLOCK_NOVEC, vp);
            let erq = b.params.len() as u32;
            b.params.push(qt);
            let erps = b.params.len() as u32;
            for r in 0..nred {
                b.params.push(self.acc_ty(b, r));
            }
            let erstart = b.insts.len() as u32;
            self.args.truncate(0);
            for q in 0..hb.param_len as u32 {
                let pv = VPARAM | hb.param_start + q;
                if pv == self.viv {
                    self.args.push(VPARAM | erq);
                    continue;
                }
                if self.vivp.contains(&pv) {
                    let mut iv: usize = 0;
                    while self.vivp[iv] != pv {
                        iv += 1;
                    }
                    let ty = b.params[(pv & ~VPARAM) as usize];
                    let p0 = VPARAM | gps + (pv & ~VPARAM) - hb.param_start;
                    self.args.push(self.ind_at(b, qt, ty, p0, iv, VPARAM | erq, i0, l0));
                    continue;
                }
                let r = self.red_param(pv);
                self.args.push(self.vred_reduce(b, r, pv, gps, hb.param_start, VPARAM | erps + r, l0));
            }
            let to_sp_er = b.edge(sp, &self.args);
            let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_sp_er, b: 0, c: 0 }, l0);
            self.vblock(b, er, erstart, erq, (1 + nred) as u16, hf, vp);
            // Horizontally reduce vector accumulators, scans, and argmin/argmax state into scalar epilogue inputs.
        } else {
            for g in 0..ncar {
                let (ma, off, aux) = self.vcar[g as usize];
                let (base, ty) = self.car_at(b, u, ma);
                for c in 0..nv {
                    let o = off + c * self.vlanes * type_bytes(ty, 8);
                    let v = VPARAM | xcar + g * nv + c;
                    let _ = self.vi(b, Inst { op: O_STORE, ty: T_NONE, aux: aux, a: base, b: v, c: o }, l0);
                }
            }
            self.args.truncate(0);
            for q in 0..hb.param_len as u32 {
                let pv = VPARAM | hb.param_start + q;
                if pv == self.viv {
                    self.args.push(VPARAM | xq);
                    continue;
                }
                if self.vivp.contains(&pv) {
                    let mut iv: usize = 0;
                    while self.vivp[iv] != pv {
                        iv += 1;
                    }
                    let ty = b.params[(pv & ~VPARAM) as usize];
                    let p0 = VPARAM | gps + (pv & ~VPARAM) - hb.param_start;
                    let v = self.ind_at(b, qt, ty, p0, iv, VPARAM | xq, i0, l0);
                    self.args.push(v);
                    continue;
                }
                if self.vfop.contains(&pv) {
                    let mut r: u32 = 0;
                    while self.vfop[r as usize] != pv {
                        r += 1;
                    }
                    let rt = b.params[(pv & ~VPARAM) as usize];
                    let e = Inst {
                        op: O_VEXTRACT,
                        ty: rt,
                        aux: (self.vlanes - 1) as u16,
                        a: VPARAM | xps + nred * nv + r,
                        b: VNONE,
                        c: VNONE,
                    };
                    self.args.push(self.vi(b, e, l0));
                    continue;
                }
                if self.vlmp.contains(&pv) {
                    let mut m: u32 = 0;
                    while self.vlmp[m as usize] != pv {
                        m += 1;
                    }
                    let rt = b.params[(pv & ~VPARAM) as usize];
                    let mut bv = VPARAM | gps + (pv & ~VPARAM) - hb.param_start;
                    let mut bp = self.vconst(b, qt, 0u64, l0);
                    for c in 0..nv {
                        let vp_val = VPARAM | xlm + 2 * (m * nv + c);
                        let vp_pos = VPARAM | xlm + 2 * (m * nv + c) + 1;
                        for j in 0..self.vlanes {
                            let xv = self.vi(
                                b,
                                Inst { op: O_VEXTRACT, ty: rt, aux: j as u16, a: vp_val, b: VNONE, c: VNONE },
                                l0,
                            );
                            let xp = self.vi(
                                b,
                                Inst { op: O_VEXTRACT, ty: qt, aux: j as u16, a: vp_pos, b: VNONE, c: VNONE },
                                l0,
                            );
                            let take = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_UGT, a: xp, b: bp, c: 0 }, l0);
                            bv = self.vi(b, Inst { op: O_SELECT, ty: rt, aux: 0, a: take, b: xv, c: bv }, l0);
                            bp = self.vi(b, Inst { op: O_SELECT, ty: qt, aux: 0, a: take, b: xp, c: bp }, l0);
                        }
                    }
                    self.args.push(bv);
                    continue;
                }
                if self.vpsp.contains(&pv) {
                    let ps = self.pscan_param(pv);
                    let rt = b.params[(pv & ~VPARAM) as usize];
                    let e = Inst { op: O_VEXTRACT, ty: rt, aux: 0, a: VPARAM | xps_scan + ps, b: VNONE, c: VNONE };
                    self.args.push(self.vi(b, e, l0));
                    continue;
                }
                if self.vmdp.contains(&pv) {
                    let m = self.mod_param(pv);
                    let rt = b.params[(pv & ~VPARAM) as usize];
                    let e = Inst { op: O_VEXTRACT, ty: rt, aux: 0, a: VPARAM | xmd + m * nv, b: VNONE, c: VNONE };
                    self.args.push(self.vi(b, e, l0));
                    continue;
                }
                let r = self.red_param(pv);
                if self.vam.contains(&pv) || self.vak.contains(&pv) {
                    self.args.push(self.arg_exit(b, pv, xps, nv, l0));
                    continue;
                }
                if self.vord[r as usize] {
                    self.args.push(VPARAM | xps + r * nv);
                    continue;
                }
                if self.half16_red(r) {
                    let r0 = VPARAM | gps + (pv & ~VPARAM) - hb.param_start;
                    let hi_idx = self.vhalf_idx[r as usize];
                    self.args.push(
                        self.lanes_sum_half16(b, r0, VPARAM | xps + r * nv, VPARAM | xhalf + hi_idx * nv, nv, l0),
                    );
                    continue;
                }
                if self.count_red(r) {
                    let r0 = VPARAM | gps + (pv & ~VPARAM) - hb.param_start;
                    let minus = self.count_how(b, r).1;
                    self.args.push(self.lanes_sum(b, r0, VPARAM | xps + r * nv, nv, minus, l0));
                    continue;
                }
                let acc = self.vred_combine(b, r, xps, nv, l0);
                self.args.push(self.vred_reduce(b, r, pv, gps, hb.param_start, acc, l0));
            }
            let to_sp2 = b.edge(sp, &self.args);
            let mut again = VNONE;
            for q in 0..hb.param_len as u32 {
                let pv = VPARAM | hb.param_start + q;
                if pv == self.viv || self.vivp.contains(&pv) || self.vfop.contains(&pv) || self.vlmp.contains(&pv) || self.vpsp.contains(
                    &pv,
                ) || self.vmdp.contains(&pv) || !self.vzr[self.red_param(pv) as usize] {
                    continue;
                }
                let rt = b.params[(pv & ~VPARAM) as usize];
                let z = self.vi(b, Inst { op: O_FCONST, ty: rt, aux: 0, a: 0, b: 0, c: VNONE }, l0);
                let e = self.vi(b, Inst { op: O_FCMP, ty: T_I8, aux: C_OEQ, a: self.args[q as usize], b: z, c: 0 }, l0);
                again = if again == VNONE {
                    e
                } else {
                    self.vi(b, Inst { op: O_OR, ty: T_I8, aux: 0, a: again, b: e, c: 0 }, l0)
                };
            }
            if again == VNONE && lim == VNONE {
                let to_done = if direct_exit != NONE {
                    self.mapped_exit_edge(b, h, direct_exit, 0, false)
                } else {
                    to_sp2
                };
                let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_done, b: 0, c: 0 }, l0);
            } else if lim == VNONE {
                self.args.truncate(0);
                for q in 0..hb.param_len as u32 {
                    self.args.push(VPARAM | gps + q);
                }
                let from0 = b.edge(sp, &self.args);
                let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: again, b: from0, c: to_sp2 }, l0);
            } else {
                let mut full = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_EQ, a: VPARAM | xq, b: lim, c: 0 }, l0);
                if again != VNONE {
                    let z8 = self.vconst(b, T_I8, 0, l0);
                    full = self.vi(b, Inst { op: O_SELECT, ty: T_I8, aux: 0, a: again, b: z8, c: full }, l0);
                    for q in 0..hb.param_len as usize {
                        let ty = b.params[hb.param_start as usize + q];
                        self.args[q] = self.vi(
                            b,
                            Inst { op: O_SELECT, ty: ty, aux: 0, a: again, b: VPARAM | gps + q as u32, c: self.args[q] },
                            l0,
                        );
                    }
                }
                let to_g = b.edge(g, &self.args);
                let to_sp3 = b.edge(sp, &self.args);
                let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: full, b: to_g, c: to_sp3 }, l0);
            }
            self.vblock(
                b,
                vx,
                xstart,
                xq,
                (1 + nred * nv + nfo + ncar * nv + 2 * nlm * nv + nps + nmd * nv + nhalf * nv) as u16,
                hf,
                vl,
            );
        }
        let sps = self.vblock_params(b, h);
        let sstart = b.insts.len() as u32;
        self.args.truncate(0);
        for q in 0..hb.param_len as u32 {
            let pv = VPARAM | hb.param_start + q;
            let spv = VPARAM | sps + q;
            if pv != self.viv && !self.vivp.contains(&pv) && !self.vfop.contains(&pv) && !self.vlmp.contains(&pv) && !self.vpsp.contains(
                &pv,
            ) && !self.vmdp.contains(&pv) && is_float(b.params[(pv & ~VPARAM) as usize]) {
                let r = self.red_param(pv) as usize;
                if r < self.vzr.len() && !self.vzr[r] && self.vrel[r] != 0 && self.vcw[r] == VNONE && self.vfr[r] == 0 {
                    let _ = self.vi(
                        b,
                        Inst { op: O_ASSUME, ty: T_NONE, aux: AK_FLOAT | AF_NO_NEG0, a: spv, b: VNONE, c: VNONE },
                        l0,
                    );
                }
            }
            self.args.push(spv);
        }
        let to_h = b.edge(h, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_h, b: 0, c: 0 }, l0);
        self.vblock(b, sp, sstart, sps, hb.param_len, hf, g);
        if self.vtail {
            let tq = b.params.len() as u32;
            b.params.push(qt);
            let tstart = b.insts.len() as u32;
            let rem = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: VPARAM | tq, b: self.vn, c: 0 }, l0);
            let again = [last];
            let to_vl = b.edge(vl, again[0..1]);
            let done = [self.vn];
            let to_vx = b.edge(vx, done[0..1]);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: rem, b: to_vl, c: to_vx }, l0);
            self.vblock(b, sp + 1, tstart, tq, 1, hf, vl);
        }
        if self.vmt {
            self.masked_last(b, hb, ub, u, vl, vps, vx, i0, gps, qt, lim, l0, hf, vp);
        }
        if self.vxbr != NONE {
            self.first_lane(b, ub, nv, vi, vx, vl, hf, l0);
        }
        let pe = term(b, p).a;
        b.pool[pe as usize] = g;
        let epi = !fuse_epi && (!exact_div || self.vmdp.len() != 0) && nv > 1 && self.vlanes > 1 && (nv * self.vlanes >= EPI_LANES || self.vpsp.len() != 0 || self.vmdp.len() != 0 || self.masked_tail(
            b,
            u,
            1,
        )) && (hb.flags & BLOCK_EPI) == 0 && !self.vone && !self.vtail && !self.vexit && !self.vrev;
        b.blocks.index_mut(h as usize).flags = hf | ast::pick(epi, BLOCK_EPI, BLOCK_NOVEC);
    }

    fn vred_combine(self: &mut Self, b: &mut Body, r: u32, xps: u32, nv: u32, l0: u32) Value {
        let op = self.red_op(b, r);
        let vt = self.acc_ty(b, r);
        let rel = self.vrel[r as usize];
        let fr = self.vfr[r as usize];
        let mut cur = Vector::<Value>::with_capacity(nv as usize);
        for c in 0..nv {
            cur.push(VPARAM | xps + r * nv + c);
        }
        let mut next = Vector::<Value>::with_capacity(nv as usize);
        while cur.len() > 1 {
            next.truncate(0);
            let mut k: usize = 0;
            while k + 1 < cur.len() {
                let a = cur[k];
                let bv = cur[k + 1];
                let comb = if fr != 0 {
                    let ops = [a, bv];
                    let at2 = b.pool_list(ops[0..2]);
                    self.vi(b, Inst { op: O_VOP, ty: vt, aux: self.red_code(b, r), a: at2, b: 2, c: VNONE }, l0)
                } else if rel != 0 {
                    self.vbeat(b, rel, bv, a, l0)
                } else {
                    self.vi(b, Inst { op: op, ty: vt, aux: 0, a: a, b: bv, c: 0 }, l0)
                };
                next.push(comb);
                k += 2;
            }
            if k < cur.len() {
                next.push(cur[k]);
            }
            let prev = replace(&mut cur, next);
            next = prev;
        }
        return cur[0];
    }

    fn vred_reduce(self: &mut Self, b: &mut Body, r: u32, pv: Value, gps: u32, h_pstart: u32, mut acc: Value, l0: u32) Value {
        let rt = b.params[(pv & ~VPARAM) as usize];
        let op = self.red_op(b, r);
        let vt = self.acc_ty(b, r);
        let rel = self.vrel[r as usize];
        let fr = self.vfr[r as usize];
        if rel != 0 {
            let lo = rel == C_SLT || rel == C_ULT || rel == C_OLT;
            let code = (core::OP_SIMD + if is_float(rt) && lo {
                core::SIMD_REDUCE_MIN_NUM
            } else if is_float(rt) {
                core::SIMD_REDUCE_MAX_NUM
            } else if lo {
                core::SIMD_REDUCE_MIN
            } else {
                core::SIMD_REDUCE_MAX
            } as u32) as u16 | ast::pick(rel == C_SLT || rel == C_SGT, VOP_SIGNED, 0);
            let one = [acc];
            let at = b.pool_list(one[0..1]);
            return self.vi(b, Inst { op: O_VOP, ty: rt, aux: code, a: at, b: 1, c: VNONE }, l0);
        }
        let r0 = VPARAM | gps + (pv & ~VPARAM) - h_pstart;
        if fr != 0 {
            let t = b.insts[self.vrup[r as usize] as usize];
            let mut s = self.vlanes / 2;
            while s > 0 {
                let w = self.vswap(b, acc, vt, s, l0);
                let ops = [acc, w];
                let at2 = b.pool_list(ops[0..2]);
                acc = self.vi(b, Inst { op: O_VOP, ty: vt, aux: self.red_code(b, r), a: at2, b: 2, c: VNONE }, l0);
                s /= 2;
            }
            let e = self.vi(b, Inst { op: O_VEXTRACT, ty: rt, aux: 0, a: acc, b: VNONE, c: VNONE }, l0);
            if t.op == O_SELECT {
                return e;
            }
            let ops = [r0, e];
            let at2 = b.pool_list(ops[0..2]);
            return self.vi(b, Inst { op: O_CALL, ty: rt, aux: 2, a: t.a, b: t.b, c: at2 }, l0);
        }
        if self.vone {
            return self.vi(b, Inst { op: op, ty: rt, aux: 0, a: r0, b: acc, c: 0 }, l0);
        }
        let code = (core::OP_SIMD + if op == O_AND {
            core::SIMD_REDUCE_AND
        } else if op == O_OR {
            core::SIMD_REDUCE_OR
        } else if op == O_XOR {
            core::SIMD_REDUCE_XOR
        } else if op == O_MUL || op == O_FMUL {
            core::SIMD_REDUCE_MUL
        } else {
            core::SIMD_REDUCE_ADD
        } as u32) as u16;
        let one = [acc];
        let at = b.pool_list(one[0..1]);
        let lt = lane_type(vt);
        let mut red = self.vi(b, Inst { op: O_VOP, ty: lt, aux: code, a: at, b: 1, c: VNONE }, l0);
        if lt != rt {
            red = self.vi(b, Inst { op: O_TRUNC, ty: rt, aux: 0, a: red, b: VNONE, c: VNONE }, l0);
        }
        if self.vbo[r as usize] != 0 {
            let one = self.vconst(b, rt, 1, l0);
            red = self.vi(b, Inst { op: O_AND, ty: rt, aux: 0, a: red, b: one, c: 0 }, l0);
        }
        return self.vi(b, Inst { op: op, ty: rt, aux: 0, a: r0, b: red, c: 0 }, l0);
    }

    // Emits the widened instructions for `nv` interleaved vector copies inside the main vector loop
    // body, translating each scheduled instruction `(i, c)` in `self.vic` according to its `self.vk`
    // classification (addresses, gathers, masked loads/stores, reductions, prefix scans, idioms, and ops).
    fn vbody(
        self: &mut Self,
        b: &mut Body,
        hb: Block,
        ub: Block,
        u: u32,
        nv: u32,
        vps: u32,
        vi: Value,
        i0: Value,
        gps: u32,
        qt: u8,
        split: u32,
        vx: u32,
        lb: u32,
        lstart: u32,
        hf: u16,
        vp: u32,
        l0: u32,
    ) u32 {
        let nred = self.vred.len() as u32;
        let nfo = self.vfop.len() as u32;
        let step = self.vlanes * nv;
        self.vctrv.truncate(0);
        for c in 0..nv * self.vctr as u32 {
            let v = self.vector_ctr(b, qt, vi, c, l0);
            self.vctrv.push(v);
        }
        self.vstepv.truncate(0);
        if self.vstep != VNONE && self.vctr {
            let st = b.insts[self.vstep as usize];
            for c in 0..nv {
                let k = self.vsplat_const(b, self.lane_ty(qt), raw_const(b, st.b), l0);
                let v = self.vi(
                    b,
                    Inst { op: st.op, ty: self.lane_ty(qt), aux: 0, a: self.vctrv[c as usize], b: k, c: 0 },
                    l0,
                );
                self.vstepv.push(v);
            }
        }
        self.vivv.truncate(0);
        self.vnc = nv;
        fill(&mut self.vfov, (nfo * nv) as usize, VNONE);
        fill(&mut self.vps_base, self.vpsp.len(), VNONE);
        fill(&mut self.vps_agg, self.vpsp.len(), VNONE);
        fill(&mut self.vpxv, (self.vpsp.len() as u32 * nv) as usize, VNONE);
        fill(&mut self.vmd_next, (self.vmdp.len() as u32 * nv) as usize, VNONE);
        fill(&mut self.vhalf_next, self.vhalf_cur.len(), VNONE);
        for r in 0..self.vivp.len() {
            let pv = self.vivp[r];
            let ty = b.params[(pv & ~VPARAM) as usize];
            let p0 = VPARAM | gps + (pv & ~VPARAM) - hb.param_start;
            let at = self.ind_at(b, qt, ty, p0, r, vi, i0, l0);
            for c in 0..nv {
                let v = if self.vivs[r] == VNONE {
                    self.vector_ramp(b, ty, at, c, self.vivk[r], l0)
                } else {
                    self.vector_ramp_by(b, ty, at, c, r, l0)
                };
                self.vivv.push(v);
            }
        }
        // Walk scheduled `(inst, copy)` pairs in `self.vic` and emit widened address, memory, and lane ops.
        let mut ls: u32 = 0;
        for q in 0..self.vic.len() {
            let i = self.vic[q] as u32;
            let c = (self.vic[q] >> 32) as u32;
            if i == split && c == 0 {
                ls = self.vexit_test(b, ub, nv, vps, vi, vx, lb, lstart, hf, vp, l0);
            }
            if nfo != 0 {
                self.vslides(b, ub, nv, c, VPARAM | vps + 1 + nred * nv, b.locs[i as usize]);
            }
            {
                let x = i - ub.start;
                let t = b.insts[i as usize];
                let k = self.vk[x as usize];
                let at = (c * ub.len + x) as usize;
                if k == VK_RADDR {
                    self.vmap[at] = if c == 0 {
                        let up = self.vconst(b, qt, self.vlanes - 1, l0);
                        let top = self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: vi, b: up, c: 0 }, l0);
                        let ix = self.vi(
                            b,
                            Inst { op: O_SUB, ty: qt, aux: 0, a: b.insts[t.b as usize].a, b: top, c: 0 },
                            l0,
                        );
                        self.vi(
                            b,
                            Inst {
                                op: O_PTRADD,
                                ty: T_PTR,
                                aux: t.aux & PTR_SCALE,
                                a: self.invp_base(t.a),
                                b: ix,
                                c: t.c,
                            },
                            b.locs[i as usize],
                        )
                    } else {
                        self.vmap[x as usize]
                    };
                } else if k == VK_MADDR {
                    let m = b.insts[t.b as usize];
                    let whole = mod_k(b, m) == self.vlanes * nv && self.vmodk == self.vlanes * nv;
                    self.vmap[at] = if c == 0 && whole {
                        let z = self.vconst(b, m.ty, 0, l0);
                        self.vi(
                            b,
                            Inst { op: O_PTRADD, ty: T_PTR, aux: t.aux & PTR_SCALE, a: t.a, b: z, c: t.c },
                            b.locs[i as usize],
                        )
                    } else if c == 0 {
                        let mut ix = vi;
                        if m.a != self.viv {
                            let e = b.insts[m.a as usize];
                            ix = self.vi(b, Inst { op: e.op, ty: e.ty, aux: 0, a: ix, b: VNONE, c: VNONE }, l0);
                        }
                        let kv = self.vconst(b, m.ty, raw_const(b, m.b), l0);
                        ix = self.vi(b, Inst { op: m.op, ty: m.ty, aux: 0, a: ix, b: kv, c: VNONE }, l0);
                        self.vi(
                            b,
                            Inst {
                                op: O_PTRADD,
                                ty: T_PTR,
                                aux: t.aux & PTR_SCALE,
                                a: self.invp_base(t.a),
                                b: ix,
                                c: t.c,
                            },
                            b.locs[i as usize],
                        )
                    } else {
                        self.vmap[x as usize]
                    };
                } else if k == VK_ADDR {
                    self.vmap[at] = if c == 0 {
                        let down_step = self.vrev && t.b == self.vstep && self.vstep != VNONE;
                        let mut ix = if self.vrev {
                            let sk1 = self.vconst(b, qt, ast::pick(down_step, step, step - 1), l0);
                            self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: vi, b: sk1, c: 0 }, l0)
                        } else {
                            vi
                        };
                        if t.b != self.viv && !down_step {
                            let e = b.insts[t.b as usize];
                            ix = self.vi(b, Inst { op: e.op, ty: e.ty, aux: 0, a: ix, b: VNONE, c: VNONE }, l0);
                        }
                        self.vi(
                            b,
                            Inst {
                                op: O_PTRADD,
                                ty: T_PTR,
                                aux: t.aux & PTR_SCALE,
                                a: self.invp_base(t.a),
                                b: ix,
                                c: t.c,
                            },
                            b.locs[i as usize],
                        )
                    } else {
                        self.vmap[x as usize]
                    };
                } else if !self.vone && k == VK_GADDR {
                    self.vmap[at] = VNONE;
                } else if !self.vone && (t.op == O_LOAD || t.op == O_STORE) && self.kind(b, u, t.a) == VK_GADDR {
                    self.vmap[at] = self.vgather(b, u, c, t, b.locs[i as usize]);
                } else if k == VK_LANE && self.vid[x as usize] != 0 {
                    self.vmap[at] = self.vidiom(b, u, c, x, b.locs[i as usize]);
                } else if k == VK_TLANE {
                    self.vmap[at] = self.vval(b, u, c, t.a);
                } else if k == VK_RED && self.half16_red(self.red_of(i)) {
                    let r = self.red_of(i);
                    let l = b.locs[i as usize];
                    let vt = self.acc_ty(b, r);
                    let lo_acc = VPARAM | vps + 1 + r * nv + c;
                    let hi_slot = (self.vhalf_idx[r as usize] * nv + c) as usize;
                    let hi_acc = self.vhalf_cur[hi_slot];
                    let mut xv = self.vval(b, u, c, self.vrn[r as usize]);
                    let cw = self.vcw[r as usize];
                    if cw != VNONE {
                        let mv = self.vval(b, u, c, t.a);
                        let m = self.vmask(b, mv, mask_type(vt), l);
                        let z = self.vsplat_const(b, vt, 0u64, l);
                        let on = t.b == cw;
                        xv = self.vi(
                            b,
                            Inst { op: O_VSEL, ty: vt, aux: 0, a: m, b: ast::pick(on, xv, z), c: ast::pick(on, z, xv) },
                            l,
                        );
                    }
                    let mask16 = self.vsplat_const(b, vt, 0xFFFFu64, l);
                    let sh16 = self.vsplat_const(b, vt, 16u64, l);
                    let lo_part = self.vi(b, Inst { op: O_AND, ty: vt, aux: 0, a: xv, b: mask16, c: 0 }, l);
                    let hi_part = self.vi(b, Inst { op: O_LSHR, ty: vt, aux: 0, a: xv, b: sh16, c: 0 }, l);
                    self.vmap[at] = self.vi(b, Inst { op: O_ADD, ty: vt, aux: 0, a: lo_acc, b: lo_part, c: 0 }, l);
                    self.vhalf_next[hi_slot] = self.vi(
                        b,
                        Inst { op: O_ADD, ty: vt, aux: 0, a: hi_acc, b: hi_part, c: 0 },
                        l,
                    );
                } else if k == VK_RED && self.vdr[self.red_of(i) as usize] != 0 {
                    let r = self.red_of(i);
                    let acc = VPARAM | vps + 1 + r * nv + c;
                    let d = self.vdr[r as usize];
                    let (xv, yv, aux) = if d >= VDR_SUM_U {
                        let rn = self.vrn[r as usize];
                        let mut xv0 = self.vval(b, u, c, rn);
                        let nt = b.type_of(xv0);
                        let cw = self.vcw[r as usize];
                        if cw != VNONE {
                            let l = b.locs[i as usize];
                            let mv = self.vval(b, u, c, t.a);
                            let m = self.vmask(b, mv, mask_type(nt), l);
                            let z = self.vsplat_const(b, nt, 0u64, l);
                            let on = t.b == cw;
                            xv0 = self.vi(
                                b,
                                Inst {
                                    op: O_VSEL,
                                    ty: nt,
                                    aux: 0,
                                    a: m,
                                    b: ast::pick(on, xv0, z),
                                    c: ast::pick(on, z, xv0),
                                },
                                l,
                            );
                        }
                        (
                            xv0,
                            self.vsplat_const(b, nt, 1, b.locs[i as usize]),
                            ast::pick(d == VDR_SUM_S, DOT_SIGNED, 0u16)
                        )
                    } else {
                        let dx = d - 1;
                        let nt = vec_type(b.type_of(self.vida[dx as usize]), self.vlanes);
                        let yv = if self.vidb[dx as usize] == VNONE {
                            self.vsplat_const(b, nt, self.vidk[dx as usize], b.locs[i as usize])
                        } else {
                            self.vval(b, u, c, self.vidb[dx as usize])
                        };
                        (
                            self.vval(b, u, c, self.vida[dx as usize]),
                            yv,
                            ast::pick(self.vid[dx as usize] == ID_MULWS, DOT_SIGNED, 0u16)
                        )
                    };
                    self.vmap[at] = self.vi(
                        b,
                        Inst { op: O_VDOT, ty: self.acc_ty(b, r), aux: aux, a: acc, b: xv, c: yv },
                        b.locs[i as usize],
                    );
                } else if k == VK_RED && self.vwa[self.red_of(i) as usize] != 0 {
                    let r = self.red_of(i);
                    let acc = VPARAM | vps + 1 + r * nv + c;
                    let l = b.locs[i as usize];
                    let vt = self.acc_ty(b, r);
                    self.vmap[at] = if self.count_red(r) {
                        let mut m = self.count_mask(b, u, c, self.vrn[r as usize], vt, l);
                        if self.count_how(b, r).0 {
                            m = self.vi(b, Inst { op: O_NOT, ty: vt, aux: 0, a: m, b: VNONE, c: VNONE }, l);
                        }
                        self.vi(b, Inst { op: O_ADD, ty: vt, aux: 0, a: acc, b: m, c: 0 }, l)
                    } else {
                        let mut xv = self.vval(b, u, c, self.vrn[r as usize]);
                        let cw = self.vcw[r as usize];
                        if cw != VNONE {
                            let nt = b.type_of(xv);
                            let mv = self.vval(b, u, c, t.a);
                            let m = self.vmask(b, mv, mask_type(nt), l);
                            let z = self.vsplat_const(b, nt, 0u64, l);
                            let on = t.b == cw;
                            xv = self.vi(
                                b,
                                Inst {
                                    op: O_VSEL,
                                    ty: nt,
                                    aux: 0,
                                    a: m,
                                    b: ast::pick(on, xv, z),
                                    c: ast::pick(on, z, xv),
                                },
                                l,
                            );
                        }
                        self.vi(b, Inst { op: O_VSUMW, ty: vt, aux: 0, a: acc, b: xv, c: VNONE }, l)
                    };
                } else if k == VK_LANE && self.vind.contains(&i) {
                    self.vmap[at] = self.vector_ind(b, t, vi, c, b.locs[i as usize]);
                } else if k == VK_LANE || k == VK_STORE || k == VK_MASK || k == VK_GADDR {
                    let mut nt = t;
                    let f = op_form(t.op);
                    if t.op != O_STORE {
                        nt.ty = self.lane_ty(t.ty);
                    }
                    if t.op == O_LOAD {
                        nt.aux &= ~(MEM_BOOL | MEM_RANGE);
                        nt.b = VNONE;
                    }
                    if (t.op == O_LOAD || t.op == O_STORE) && self.kind(b, u, t.a) == VK_RADDR {
                        let l = b.locs[i as usize];
                        let ty = if t.op == O_LOAD {
                            nt.ty
                        } else {
                            self.lane_ty(b.type_of(t.b))
                        };
                        nt.a = self.vval(b, u, c, t.a);
                        nt.c = (((t.c as i32) as i64 - (c * self.vlanes * scale_of(b.insts[t.a as usize])) as i64) as i32) as u32;
                        if t.op == O_LOAD {
                            if self.vblk.contains(&i) {
                                let eb = type_bytes(t.ty, 8);
                                nt.aux = nt.aux & ~15u16 | (self.vlanes * eb).trailing_zeros() as u16 | MEM_BLOCK;
                            }
                            let ld = self.vi(b, nt, l);
                            self.vmap[at] = self.vreverse(b, ld, ty, l);
                        } else {
                            let v = self.vval(b, u, c, t.b);
                            nt.b = self.vreverse(b, v, ty, l);
                            self.vmap[at] = self.vi(b, nt, l);
                        }
                        continue;
                    }
                    let strided = (t.op == O_LOAD || t.op == O_STORE) && (self.kind(b, u, t.a) == VK_ADDR || self.kind(
                        b,
                        u,
                        t.a,
                    ) == VK_MADDR);
                    let g = if strided {
                        self.car_of(t.a, t.c)
                    } else {
                        NONE
                    };
                    let sl = if strided && t.op == O_LOAD {
                        self.side_load(i)
                    } else {
                        NONE
                    };
                    if sl != NONE {
                        let l = b.locs[i as usize];
                        let eb2 = type_bytes(t.ty, 8);
                        let vb = self.vlanes * eb2;
                        let mut m = self.int_mask(b, u, c, self.lclc[sl as usize], self.lclw[sl as usize], l);
                        let off = (((t.c as i32) as i64 + (c * vb) as i64) as i32) as u32;
                        let pa = self.vi(
                            b,
                            Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: self.vval(b, u, c, t.a), b: VNONE, c: off },
                            l,
                        );
                        if self.lcl_masked(eb2) {
                            if self.vtr != VNONE {
                                let mt = mask_int(self.vlanes);
                                let tm = self.tail_lanes(b, 1, true, l);
                                m = self.vi(b, Inst { op: O_AND, ty: mt, aux: 0, a: m, b: tm, c: 0 }, l);
                            }
                            let fb = self.vsplat_const(b, nt.ty, 0, l);
                            let sv = [pa, m, fb];
                            let at3 = b.pool_list(sv[0..3]);
                            let code = (core::OP_SIMD + core::SIMD_LOAD_MASKED_PTR as u32) as u16;
                            self.vmap[at] = self.vi(
                                b,
                                Inst { op: O_VOP, ty: nt.ty, aux: code, a: at3, b: 3, c: VNONE },
                                l,
                            );
                            continue;
                        }
                        if self.vdummy == NONE {
                            self.vdummy = b.slots.len() as u32;
                            b.slots.push(Slot { size: 64, align_log2: 6, owned_mask: 0 });
                        }
                        let mt = mask_int(self.vlanes);
                        let z = self.vconst(b, mt, 0, l);
                        let any = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: m, b: z, c: 0 }, l);
                        let da = self.vi(
                            b,
                            Inst { op: O_SLOTADDR, ty: T_PTR, aux: 0, a: self.vdummy, b: VNONE, c: VNONE },
                            l,
                        );
                        let sa = self.vi(b, Inst { op: O_SELECT, ty: T_PTR, aux: 0, a: any, b: pa, c: da }, l);
                        let aux = t.aux & MEM_TBAA | vb.trailing_zeros() as u16 | MEM_BLOCK;
                        self.vmap[at] = self.vi(b, Inst { op: O_LOAD, ty: nt.ty, aux: aux, a: sa, b: VNONE, c: 0 }, l);
                        continue;
                    }
                    if g != NONE {
                        if t.op == O_LOAD {
                            self.vmap[at] = self.vcur[(g * nv + c) as usize];
                        } else {
                            self.vcur[(g * nv + c) as usize] = self.vval(b, u, c, t.b);
                        }
                        continue;
                    }
                    if strided && self.strided_store(b, t) {
                        self.store_group(b, u, c, i);
                        continue;
                    }
                    if strided {
                        let step = self.stride(b, t.a);
                        let cc = ast::pick(self.vrev, nv - 1 - c, c);
                        nt.c = (((t.c as i32) as i64 + (cc * self.vlanes * step) as i64) as i32) as u32;
                        let eb = type_bytes(t.ty, 8);
                        if t.op == O_LOAD {
                            nt.aux = t.aux & ~(MEM_BOOL | MEM_RANGE);
                            if (t.aux & MEM_RANGE) != 0 {
                                nt.b = VNONE;
                            }
                        }
                        if self.vblk.contains(&i) {
                            nt.aux = nt.aux & ~15u16 | (self.vlanes * eb).trailing_zeros() as u16 | MEM_BLOCK;
                        }
                        if t.op == O_LOAD && step != eb && !self.vone {
                            let mut lo = (t.c as i32) as i64;
                            for y in 0..self.vacc.len() {
                                let o = b.insts[self.vacc[y] as usize];
                                let d = (t.c as i32) as i64 - (o.c as i32) as i64;
                                if o.op == O_LOAD && o.a == t.a && o.ty == t.ty && d > 0 && d < step as i64 && d % eb as i64 == 0 {
                                    lo = lo.min(o.c as i32);
                                }
                            }
                            let mut e = (((t.c as i32) as i64 - lo) / eb as i64) as u32;
                            nt.a = self.vval(b, u, c, t.a);
                            nt.c = (((nt.c as i32) as i64 - (e * eb) as i64) as i32) as u32;
                            let mut parts = Vector::<Value>::new();
                            for j in 0..step / eb {
                                let mut lt = nt;
                                lt.c = (((nt.c as i32) as i64 + (j * self.vlanes * eb) as i64) as i32) as u32;
                                parts.push(self.vi(b, lt, b.locs[i as usize]));
                            }
                            if parts.len() == 3 {
                                self.vmap[at] = self.vperm(b, nt.ty, &parts, e, false, b.locs[i as usize]);
                                continue;
                            }
                            while parts.len() > 1 {
                                let odd = (e & 1) as u16;
                                e >>= 1;
                                let mut next = Vector::<Value>::new();
                                for q in 0..parts.len() / 2 {
                                    next.push(
                                        self.vi(
                                            b,
                                            Inst {
                                                op: O_VUNZIP,
                                                ty: nt.ty,
                                                aux: odd,
                                                a: parts[2 * q],
                                                b: parts[2 * q + 1],
                                                c: VNONE,
                                            },
                                            b.locs[i as usize],
                                        ),
                                    );
                                }
                                parts = next;
                            }
                            self.vmap[at] = parts[0];
                            continue;
                        }
                    }
                    // Lower masked stores, emulated bitops (popcnt/clz/bswap), 64-bit vector mul, FMA, and math calls.
                    let cs = if t.op == O_STORE {
                        self.cond_store(i)
                    } else {
                        NONE
                    };
                    if cs != NONE {
                        let l = b.locs[i as usize];
                        let mut val = self.vval(b, u, c, t.b);
                        if self.kind(b, u, t.b) == VK_MASK {
                            let vt = self.lane_ty(T_I8);
                            let vm = self.vmask(b, val, mask_type(vt), l);
                            val = self.vi(b, Inst { op: O_NEG, ty: vt, aux: 0, a: vm, b: VNONE, c: VNONE }, l);
                        }
                        if self.vtr == VNONE && cs as usize < self.lcb.len() && self.lcb[cs as usize] != NONE {
                            let vt = b.type_of(val);
                            let mty = mask_type(vt);
                            let mut vm = self.vmask(b, self.vval(b, u, c, self.lcc[cs as usize]), mty, l);
                            if !self.lcw[cs as usize] {
                                vm = self.vi(b, Inst { op: O_NOT, ty: mty, aux: 0, a: vm, b: VNONE, c: VNONE }, l);
                            }
                            if self.lcc2[cs as usize] != VNONE {
                                let mut vm2 = self.vmask(b, self.vval(b, u, c, self.lcc2[cs as usize]), mty, l);
                                if !self.lcw2[cs as usize] {
                                    vm2 = self.vi(b, Inst { op: O_NOT, ty: mty, aux: 0, a: vm2, b: VNONE, c: VNONE }, l);
                                }
                                vm = self.vi(b, Inst { op: O_AND, ty: mty, aux: 0, a: vm, b: vm2, c: 0 }, l);
                            }
                            let old_v = self.vval(b, u, c, self.lcb[cs as usize]);
                            let blended = self.vi(b, Inst { op: O_VSEL, ty: vt, aux: 0, a: vm, b: val, c: old_v }, l);
                            self.vmap[at] = self.vi(
                                b,
                                Inst {
                                    op: O_STORE,
                                    ty: T_NONE,
                                    aux: t.aux,
                                    a: self.vval(b, u, c, t.a),
                                    b: blended,
                                    c: nt.c,
                                },
                                l,
                            );
                            continue;
                        }
                        let mt = mask_int(self.vlanes);
                        let mut m = self.int_mask(b, u, c, self.lcc[cs as usize], self.lcw[cs as usize], l);
                        if self.lcc2[cs as usize] != VNONE {
                            let m2 = self.int_mask(b, u, c, self.lcc2[cs as usize], self.lcw2[cs as usize], l);
                            m = self.vi(b, Inst { op: O_AND, ty: mt, aux: 0, a: m, b: m2, c: 0 }, l);
                        }
                        if self.vtr != VNONE {
                            let tm = self.tail_lanes(b, 1, true, l);
                            m = self.vi(b, Inst { op: O_AND, ty: mt, aux: 0, a: m, b: tm, c: 0 }, l);
                        }
                        let pa = self.vi(
                            b,
                            Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: self.vval(b, u, c, t.a), b: VNONE, c: nt.c },
                            l,
                        );
                        let sv = [pa, m, val];
                        let at3 = b.pool_list(sv[0..3]);
                        let code = (core::OP_SIMD + core::SIMD_STORE_MASKED_PTR as u32) as u16;
                        self.vmap[at] = self.vi(b, Inst { op: O_VOP, ty: T_NONE, aux: code, a: at3, b: 3, c: VNONE }, l);
                        continue;
                    }
                    if t.op == O_POPCNT && !self.vone && (self.vbits >> 8 & type_bytes(t.ty, 8)) == 0 {
                        let x = self.vval(b, u, c, t.a);
                        self.vmap[at] = if self.by_table(type_bytes(nt.ty, 8)) {
                            self.nibble_count(b, nt.ty, x, b.locs[i as usize])
                        } else {
                            self.swar_count(b, nt.ty, x, b.locs[i as usize])
                        };
                        continue;
                    }
                    if t.op == O_CLZ && !self.vone && (self.vbits & type_bytes(t.ty, 8)) == 0 {
                        let x = self.vval(b, u, c, t.a);
                        self.vmap[at] = self.smear_clz(b, nt.ty, x, b.locs[i as usize]);
                        continue;
                    }
                    if (t.op == O_CLZ || t.op == O_POPCNT || t.op == O_BSWAP) && !self.vone {
                        let one = [self.vval(b, u, c, t.a)];
                        let at1 = b.pool_list(one[0..1]);
                        let code = (core::OP_SIMD + bit_code(t.op) as u32) as u16;
                        self.vmap[at] = self.vi(
                            b,
                            Inst { op: O_VOP, ty: nt.ty, aux: code, a: at1, b: 1, c: VNONE },
                            b.locs[i as usize],
                        );
                        continue;
                    }
                    if t.op == O_MUL && !self.vone && type_bytes(t.ty, 8) == 8 {
                        let l = b.locs[i as usize];
                        let x = self.vval(b, u, c, t.a);
                        if !is_const(b, t.b) {
                            let y = self.vval(b, u, c, t.b);
                            if self.vpred && type_bytes(nt.ty, 8) == 64 {
                                self.vmap[at] = self.vi(b, Inst { op: O_MUL, ty: nt.ty, aux: 0, a: x, b: y, c: 0 }, l);
                            } else {
                                self.vmap[at] = self.mul_var_by_halves(b, nt.ty, x, y, l);
                            }
                            continue;
                        }
                        let (sp, sq, how) = mul_split(raw_const(b, t.b));
                        if how == 0 {
                            self.vmap[at] = self.mul_by_halves(b, nt.ty, x, raw_const(b, t.b), l);
                            continue;
                        }
                        let kp = self.vsplat_const(b, nt.ty, sp, l);
                        let hi = self.vi(b, Inst { op: O_SHL, ty: nt.ty, aux: 0, a: x, b: kp, c: 0 }, l);
                        self.vmap[at] = if how == 1 {
                            hi
                        } else {
                            let lo = if sq == 0 {
                                x
                            } else {
                                let kq = self.vsplat_const(b, nt.ty, sq, l);
                                self.vi(b, Inst { op: O_SHL, ty: nt.ty, aux: 0, a: x, b: kq, c: 0 }, l)
                            };
                            self.vi(
                                b,
                                Inst { op: ast::pick(how == 2, O_ADD, O_SUB), ty: nt.ty, aux: 0, a: hi, b: lo, c: 0 },
                                l,
                            )
                        };
                        continue;
                    }
                    if t.op == O_FMA && !self.vone {
                        let ops = [self.vval(b, u, c, t.a), self.vval(b, u, c, t.b), self.vval(b, u, c, t.c)];
                        let at3 = b.pool_list(ops[0..3]);
                        let code = (core::OP_SIMD + core::SIMD_FMA as u32) as u16;
                        self.vmap[at] = self.vi(
                            b,
                            Inst { op: O_VOP, ty: nt.ty, aux: code, a: at3, b: 3, c: VNONE },
                            b.locs[i as usize],
                        );
                        continue;
                    }
                    if t.op == O_CALL {
                        let mut args = Vector::<Value>::with_capacity(t.aux as usize);
                        for q in 0..t.aux as u32 {
                            args.push(self.vval(b, u, c, b.pool[(t.c + q) as usize]));
                        }
                        if self.vfn[t.a as usize] == ROUND_AWAY {
                            self.vmap[at] = self.vround_away(b, nt.ty, args[0], b.locs[i as usize]);
                            continue;
                        }
                        let at2 = b.pool_list(args[0..args.len()]);
                        let code = lane_code(self.vfn[t.a as usize]);
                        self.vmap[at] = self.vi(
                            b,
                            Inst { op: O_VOP, ty: nt.ty, aux: code, a: at2, b: t.aux, c: VNONE },
                            b.locs[i as usize],
                        );
                        continue;
                    }
                    if !self.vone && k == VK_MASK && t.op == O_XOR && (self.kind(b, u, t.a) != VK_MASK || self.kind(
                        b,
                        u,
                        t.b,
                    ) != VK_MASK) {
                        let mv = self.vval(b, u, c, ast::pick(self.kind(b, u, t.a) == VK_MASK, t.a, t.b));
                        self.vmap[at] = self.vi(
                            b,
                            Inst { op: O_NOT, ty: b.type_of(mv), aux: 0, a: mv, b: VNONE, c: VNONE },
                            b.locs[i as usize],
                        );
                        continue;
                    }
                    if lv::operand_a(f) && !(t.op == O_SELECT && !self.defined_in(t.a)) {
                        nt.a = self.vval(b, u, c, t.a);
                    }
                    if lv::operand_b(f) && t.b != VNONE {
                        nt.b = self.vval(b, u, c, t.b);
                    }
                    if lv::operand_c(f) {
                        nt.c = self.vval(b, u, c, t.c);
                    }
                    if !self.vone {
                        let l = b.locs[i as usize];
                        if t.op == O_ICMP || t.op == O_FCMP {
                            nt.op = O_VCMP;
                            if t.op == O_FCMP && t.aux == C_UNO && t.a == t.b {
                                nt.aux = C_UNE;
                            }
                            nt.ty = mask_type(self.lane_ty(b.type_of(t.a)));
                        } else if t.op == O_ADDO || t.op == O_SUBO {
                            nt.op = ast::pick(t.op == O_ADDO, O_ADD, O_SUB);
                            nt.aux = 0;
                        } else if k == VK_MASK {
                            nt.ty = b.type_of(nt.a);
                            nt.b = self.vmask(b, nt.b, nt.ty, l);
                        } else if t.op == O_SELECT && self.defined_in(t.a) {
                            nt.op = O_VSEL;
                            nt.a = self.vmask(b, nt.a, mask_type(nt.ty), l);
                        } else if (t.op == O_ZEXT || t.op == O_SEXT) && self.kind(b, u, t.a) == VK_MASK {
                            let m = self.vmask(b, nt.a, mask_type(nt.ty), l);
                            self.vmap[at] = self.vi(
                                b,
                                Inst { op: O_NEG, ty: nt.ty, aux: 0, a: m, b: VNONE, c: VNONE },
                                l,
                            );
                            continue;
                        } else if t.op >= O_SEXT && t.op <= O_UITOFP {
                            self.vmap[at] = self.vconv(b, nt, l);
                            continue;
                        } else if t.op == O_STORE && self.kind(b, u, t.b) == VK_MASK {
                            let vt = self.lane_ty(T_I8);
                            let m = self.vmask(b, nt.b, mask_type(vt), l);
                            nt.b = self.vi(b, Inst { op: O_NEG, ty: vt, aux: 0, a: m, b: VNONE, c: VNONE }, l);
                        }
                    }
                    if self.vtr != VNONE && (t.op == O_LOAD || t.op == O_STORE) {
                        self.vmap[at] = self.masked_access(b, nt, b.locs[i as usize]);
                        continue;
                    }
                    self.vmap[at] = self.vi(b, nt, b.locs[i as usize]);
                } else if k == VK_RED && self.vord[self.red_of(i) as usize] {
                    let r = self.red_of(i);
                    let mut acc = if c == 0 {
                        VPARAM | vps + 1 + r * nv
                    } else {
                        self.vmap[((c - 1) * ub.len + x) as usize]
                    };
                    let pv = self.vred[r as usize];
                    let lx = if t.op == O_SELECT {
                        ast::pick(t.b == pv, t.c, t.b)
                    } else {
                        ast::pick(t.a == pv, t.b, t.a)
                    };
                    let xv = self.vval(b, u, c, lx);
                    let l = b.locs[i as usize];
                    let nl = ast::pick(self.vone, 1u32, self.vlanes);
                    for j0 in 0..nl {
                        let j = ast::pick(self.vrev, nl - 1 - j0, j0);
                        let e = if self.vone {
                            xv
                        } else {
                            self.vi(b, Inst { op: O_VEXTRACT, ty: t.ty, aux: j as u16, a: xv, b: VNONE, c: VNONE }, l)
                        };
                        let mut nt = t;
                        if t.op == O_SELECT {
                            let mut ct = b.insts[t.a as usize];
                            ct.a = ast::pick(ct.a == pv, acc, e);
                            ct.b = ast::pick(ct.b == pv, acc, e);
                            nt.a = self.vi(b, ct, l);
                            nt.b = ast::pick(t.b == pv, acc, e);
                            nt.c = ast::pick(t.c == pv, acc, e);
                        } else {
                            nt.a = ast::pick(t.a == pv, acc, e);
                            nt.b = ast::pick(t.b == pv, acc, e);
                        }
                        acc = self.vi(b, nt, l);
                    }
                    self.vmap[at] = acc;
                } else if k == VK_LM {
                    let mut m: usize = 0;
                    while self.vlma[m] != i {
                        m += 1;
                    }
                    let l = b.locs[i as usize];
                    let slot = 2 * (m * nv as usize + c as usize);
                    let old_v = self.vlm_cur[slot];
                    let old_p = self.vlm_cur[slot + 1];
                    let vt = b.type_of(old_v);
                    let pt = b.type_of(old_p);
                    let mut mk = self.vval(b, u, c, t.a);
                    if self.vlminv[m] {
                        mk = self.vi(b, Inst { op: O_NOT, ty: b.type_of(mk), aux: 0, a: mk, b: VNONE, c: VNONE }, l);
                    }
                    let x_op = ast::pick(self.vlminv[m], t.c, t.b);
                    let xv = if x_op == self.viv {
                        self.vctrv[c as usize]
                    } else {
                        self.vval(b, u, c, x_op)
                    };
                    let one = self.vsplat_const(b, pt, 1u64, l);
                    let pos_c = self.vi(
                        b,
                        Inst { op: O_ADD, ty: pt, aux: 0, a: self.vctrv[c as usize], b: one, c: 0 },
                        l,
                    );
                    let mv = self.vmask(b, mk, mask_type(vt), l);
                    let mp = self.vmask(b, mk, mask_type(pt), l);
                    let nv_v = self.vi(b, Inst { op: O_VSEL, ty: vt, aux: 0, a: mv, b: xv, c: old_v }, l);
                    let nv_p = self.vi(b, Inst { op: O_VSEL, ty: pt, aux: 0, a: mp, b: pos_c, c: old_p }, l);
                    self.vlm_cur[slot] = nv_v;
                    self.vlm_cur[slot + 1] = nv_p;
                    self.vmap[at] = nv_v;
                } else if k == VK_PSCAN {
                    let ps = self.pscan_of(i) as usize;
                    let l = b.locs[i as usize];
                    let ls = self.vps_lstart[ps] as usize;
                    let ll = self.vps_llen[ps] as usize;
                    let u0 = self.vps_leaves[ls];
                    let mut uv = if u0 == self.viv {
                        self.vctrv[c as usize]
                    } else {
                        self.vval(b, u, c, u0)
                    };
                    let vt = b.type_of(uv);
                    for j in ls + 1..ls + ll {
                        let uj = self.vps_leaves[j];
                        let vj = if uj == self.viv {
                            self.vctrv[c as usize]
                        } else {
                            self.vval(b, u, c, uj)
                        };
                        uv = self.vpscan_combine(b, ps, vt, uv, vj, l);
                    }
                    let (res, excl, next_carry) = self.vpscan_step(b, ps, c, uv, self.vps_cur[ps], l);
                    self.vps_cur[ps] = next_carry;
                    if excl != VNONE {
                        self.vpxv[ps * nv as usize + c as usize] = excl;
                    }
                    self.vmap[at] = res;
                } else if k == VK_MOD {
                    let m = self.mod_of(i) as usize;
                    let l = b.locs[i as usize];
                    let slot = m * nv as usize + c as usize;
                    let cur = self.vmd_cur[slot];
                    let vt = b.type_of(cur);
                    let t0 = self.vi(b, Inst { op: O_ADD, ty: vt, aux: 0, a: cur, b: self.vmd_sv[m], c: 0 }, l);
                    let s0 = self.vi(b, Inst { op: O_SUB, ty: vt, aux: 0, a: t0, b: self.vmd_uv[m], c: 0 }, l);
                    let nx = self.vbeat(b, C_ULT, t0, s0, l);
                    self.vmd_next[slot] = nx;
                    self.vmap[at] = nx;
                } else if k == VK_RED && self.vak.contains(&self.vred[self.red_of(i) as usize]) {
                    let r = self.red_of(i);
                    let mut y: usize = 0;
                    while self.vak[y] != self.vred[r as usize] {
                        y += 1;
                    }
                    let rm = self.red_param(self.vam[y]);
                    let sm = b.insts[self.vrup[rm as usize] as usize];
                    let xv = self.vval(b, u, c, ast::pick(sm.b == self.vam[y], sm.c, sm.b));
                    let accm = VPARAM | vps + 1 + rm * nv + c;
                    let acc = VPARAM | vps + 1 + r * nv + c;
                    let l = b.locs[i as usize];
                    let mk = self.vi(
                        b,
                        Inst { op: O_VCMP, ty: mask_type(b.type_of(xv)), aux: self.vapr[y], a: xv, b: accm, c: 0 },
                        l,
                    );
                    let at_ = b.type_of(acc);
                    let mw = self.vmask(b, mk, mask_type(at_), l);
                    self.vmap[at] = self.vi(
                        b,
                        Inst { op: O_VSEL, ty: at_, aux: 0, a: mw, b: self.vctrv[c as usize], c: acc },
                        l,
                    );
                } else if k == VK_RED && self.vrel[self.red_of(i) as usize] != 0 {
                    let r = self.red_of(i);
                    let acc = VPARAM | vps + 1 + r * nv + c;
                    let x = ast::pick(t.b == self.vred[r as usize], t.c, t.b);
                    let xv = self.vval(b, u, c, x);
                    self.vmap[at] = self.vbeat(b, self.vrel[r as usize], xv, acc, b.locs[i as usize]);
                } else if k == VK_RED && self.vfr[self.red_of(i) as usize] != 0 {
                    let r = self.red_of(i);
                    let mut xv = self.vval(b, u, c, self.call_other(b, i));
                    let code = self.red_code(b, r);
                    if t.op == O_SELECT && self.vminnum == VMIN_QUIET {
                        let q2 = [xv, xv];
                        let atq = b.pool_list(q2[0..2]);
                        let mx = (core::OP_SIMD + core::SIMD_MAX as u32) as u16 | VOP_NUM;
                        xv = self.vi(
                            b,
                            Inst { op: O_VOP, ty: self.lane_ty(t.ty), aux: mx, a: atq, b: 2, c: VNONE },
                            b.locs[i as usize],
                        );
                    }
                    let ops = [VPARAM | vps + 1 + r * nv + c, xv];
                    let at2 = b.pool_list(ops[0..2]);
                    self.vmap[at] = self.vi(
                        b,
                        Inst { op: O_VOP, ty: self.lane_ty(t.ty), aux: code, a: at2, b: 2, c: VNONE },
                        b.locs[i as usize],
                    );
                } else if k == VK_RED && self.vbo[self.red_of(i) as usize] != 0 {
                    let r = self.red_of(i);
                    let l = b.locs[i as usize];
                    let vt = self.lane_ty(t.ty);
                    let mv = self.vval(b, u, c, self.bool_other(b, i));
                    let m = self.vmask(b, mv, mask_type(vt), l);
                    self.vmap[at] = self.vi(
                        b,
                        Inst { op: self.vbo[r as usize], ty: vt, aux: 0, a: VPARAM | vps + 1 + r * nv + c, b: m, c: 0 },
                        l,
                    );
                } else if k == VK_RED && self.vcw[self.red_of(i) as usize] != VNONE {
                    let r = self.red_of(i);
                    let w = self.vcw[r as usize];
                    let l = b.locs[i as usize];
                    let vt = self.lane_ty(t.ty);
                    let xv = self.vval(b, u, c, self.cond_other(b, i));
                    let id = self.vsplat_const(b, vt, self.identity(b, b.insts[w as usize].op, t.ty), l);
                    let mv = self.vval(b, u, c, t.a);
                    let m = self.vmask(b, mv, mask_type(vt), l);
                    let on = t.b == w;
                    let sel = self.vi(
                        b,
                        Inst { op: O_VSEL, ty: vt, aux: 0, a: m, b: ast::pick(on, xv, id), c: ast::pick(on, id, xv) },
                        l,
                    );
                    let mut nt = b.insts[w as usize];
                    nt.ty = vt;
                    nt.a = VPARAM | vps + 1 + r * nv + c;
                    nt.b = sel;
                    self.vmap[at] = self.vi(b, nt, l);
                } else if k == VK_RED && self.vpow[self.red_of(i) as usize] != VNONE {
                    let r = self.red_of(i);
                    let acc = VPARAM | vps + 1 + r * nv + c;
                    self.vmap[at] = if c == 0 {
                        self.vi(
                            b,
                            Inst { op: O_MUL, ty: t.ty, aux: 0, a: acc, b: self.vpow[r as usize], c: VNONE },
                            b.locs[i as usize],
                        )
                    } else {
                        acc
                    };
                } else if k == VK_RED {
                    let r = self.red_of(i);
                    let acc = VPARAM | vps + 1 + r * nv + c;
                    let o = ast::pick(t.a == self.vred[r as usize], t.b, t.a);
                    let mut nt = t;
                    nt.ty = self.lane_ty(t.ty);
                    nt.a = acc;
                    nt.b = self.vval(b, u, c, o);
                    self.vmap[at] = self.vi(b, nt, b.locs[i as usize]);
                }
            }
        }
        return ls;
    }

    pub(module) const fn masked_tail(self: &Self, b: &Body, u: u32, nv: u32) bool {
        if !(self.vpred || self.vsve) || nv != 1 || self.vone || self.vlanes < TAIL_LANES || self.vtail || self.vexit || self.vrev || self.vqk != 1 || self.vstrided || self.vgroups || self.vgat.len() != 0 || self.vblk.len() != 0 || self.vfop.len() != 0 || self.vak.len() != 0 || self.vam.len() != 0 || self.vlmp.len() != 0 || self.vpsp.len() != 0 || self.vmdp.len() != 0 {
            return false;
        }
        for x in 0..self.lcb.len() {
            if self.lcb[x] != NONE {
                return false;
            }
        }
        let ub = b.blocks[u as usize];
        for x in 0..ub.len - 1 {
            let k = self.vk[x as usize];
            if k == VK_GADDR || k == VK_RADDR || k == VK_RIDX || k == VK_MADDR || k == VK_MIDX {
                return false;
            }
        }
        for x in 0..self.vacc.len() {
            let t = b.insts[self.vacc[x] as usize];
            let ty = if t.op == O_STORE {
                b.type_of(t.b)
            } else {
                t.ty
            };
            if self.kind(b, u, t.a) == VK_ADDR && self.stride(b, t.a) != type_bytes(ty, 8) {
                return false;
            }
        }
        for r in 0..self.vred.len() {
            if self.vwa[r] != self.vwn[r] || self.half16_red(r as u32) || self.vord[r] {
                return false;
            }
        }
        return true;
    }

    fn masked_last(
        self: &mut Self,
        b: &mut Body,
        hb: Block,
        ub: Block,
        u: u32,
        vl: u32,
        vps: u32,
        vx: u32,
        i0: Value,
        gps: u32,
        qt: u8,
        lim: Value,
        l0: u32,
        hf: u16,
        vp: u32,
    ) {
        let np = b.blocks[vl as usize].param_len;
        let tb = b.blocks.len() as u32;
        let tps = b.params.len() as u32;
        for q in 0..np as u32 {
            b.params.push(b.params[(vps + q) as usize]);
        }
        let tstart = b.insts.len() as u32;
        let mut left = self.vi(
            b,
            Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(self.vsigned, C_SLT, C_ULT), a: VPARAM | tps, b: self.vn, c: 0 },
            l0,
        );
        if lim != VNONE {
            let room = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: VPARAM | tps, b: lim, c: 0 }, l0);
            left = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: left, b: room, c: 0 }, l0);
        }
        if !self.vpred {
            let sv = self.vi(b, Inst { op: O_SYS, ty: T_I8, aux: SYS_SVE, a: VNONE, b: VNONE, c: VNONE }, l0);
            let z8 = self.vconst(b, T_I8, 0, l0);
            let has = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: sv, b: z8, c: 0 }, l0);
            left = self.vi(b, Inst { op: O_AND, ty: T_I8, aux: 0, a: left, b: has, c: 0 }, l0);
        }
        self.args.truncate(0);
        for q in 0..np as u32 {
            self.args.push(VPARAM | tps + q);
        }
        let to_mt = b.edge(tb + 1, &self.args);
        let to_vx = b.edge(vx, &self.args);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: left, b: to_mt, c: to_vx }, l0);
        self.vblock(b, tb, tstart, tps, np, hf, vp);
        let mps = b.params.len() as u32;
        for q in 0..np as u32 {
            b.params.push(b.params[(vps + q) as usize]);
        }
        let mstart = b.insts.len() as u32;
        let vi = VPARAM | mps;
        self.vtr = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: self.vn, b: vi, c: 0 }, l0);
        self.vtl = [VNONE; 8];
        let _ = self.vbody(b, hb, ub, u, 1, mps, vi, i0, gps, qt, NONE, vx, 0, mstart, hf, vp, l0);
        self.args.truncate(0);
        self.args.push(self.vn);
        for r in 0..self.vred.len() {
            let nw = self.vmap[(self.vrup[r] - ub.start) as usize];
            let acc = VPARAM | mps + 1 + r as u32;
            let t = b.insts[nw as usize];
            let id0 = is_int(lane_type(b.type_of(acc))) && (t.op == O_ADD || t.op == O_OR || t.op == O_XOR) && t.a == acc;
            if id0 && zero_lanes(b, t.b, ZERO_DEPTH) {
                self.args.push(nw);
                continue;
            }
            let at = b.type_of(acc);
            let m = self.tail_lanes(b, type_bytes(lane_type(at), 8), false, l0);
            self.args.push(self.vi(b, Inst { op: O_VSEL, ty: at, aux: 0, a: m, b: nw, c: acc }, l0));
        }
        let to_vx2 = b.edge(vx, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_vx2, b: 0, c: 0 }, l0);
        self.vblock(b, tb + 1, mstart, mps, np, hf, vp);
        self.vtr = VNONE;
    }

    pub(module) fn tail_lanes(self: &mut Self, b: &mut Body, eb: u32, bits: bool, l: u32) Value {
        let k = ast::pick(bits, 0usize, 4usize) + eb.trailing_zeros();
        if self.vtl[k] == VNONE {
            self.vtl[k] = self.tail_mask(b, eb, bits, l);
        }
        return self.vtl[k];
    }

    fn tail_mask(self: &mut Self, b: &mut Body, eb: u32, bits: bool, l: u32) Value {
        let it = int_type(eb);
        let vt = vec_type(it, self.vlanes);
        let qb = type_bits(b.type_of(self.vtr), 8);
        let r = if qb > 8 * eb {
            self.vi(b, Inst { op: O_TRUNC, ty: it, aux: 0, a: self.vtr, b: VNONE, c: VNONE }, l)
        } else if qb < 8 * eb {
            self.vi(b, Inst { op: O_ZEXT, ty: it, aux: 0, a: self.vtr, b: VNONE, c: VNONE }, l)
        } else {
            self.vtr
        };
        let sv = self.vi(b, Inst { op: O_SPLAT, ty: vt, aux: 0, a: r, b: VNONE, c: VNONE }, l);
        let io = self.ramp_const(b, it, 0, 1, l);
        if !bits {
            return self.vi(b, Inst { op: O_VCMP, ty: mask_type(vt), aux: C_ULT, a: io, b: sv, c: 0 }, l);
        }
        let ops = [io, sv];
        let at2 = b.pool_list(ops[0..2]);
        let code = (core::OP_SIMD + core::SIMD_CMP_LT as u32) as u16;
        return self.vi(b, Inst { op: O_VOP, ty: mask_int(self.vlanes), aux: code, a: at2, b: 2, c: VNONE }, l);
    }

    fn masked_access(self: &mut Self, b: &mut Body, nt: Inst, l: u32) Value {
        let pa = if nt.c == 0 {
            nt.a
        } else {
            self.vi(b, Inst { op: O_PTRADD, ty: T_PTR, aux: 0, a: nt.a, b: VNONE, c: nt.c }, l)
        };
        let ld = nt.op == O_LOAD;
        let vt = if ld {
            nt.ty
        } else {
            b.type_of(nt.b)
        };
        let m = self.tail_lanes(b, type_bytes(lane_type(vt), 8), true, l);
        let v = if ld {
            self.vsplat_const(b, vt, 0, l)
        } else {
            nt.b
        };
        let ops = [pa, m, v];
        let at3 = b.pool_list(ops[0..3]);
        let c = ast::pick(ld, core::SIMD_LOAD_MASKED_PTR, core::SIMD_STORE_MASKED_PTR);
        let code = (core::OP_SIMD + c as u32) as u16 | VOP_PRED;
        return self.vi(b, Inst { op: O_VOP, ty: ast::pick(ld, vt, T_NONE), aux: code, a: at3, b: 3, c: VNONE }, l);
    }

    pub(module) fn cold_trap_ok(self: &mut Self, b: &Body, blk: u32) bool {
        let bk = b.blocks[blk as usize];
        if self.inl[blk as usize] || (bk.flags & BLOCK_COLD) == 0 {
            return false;
        }
        let op = term(b, blk).op;
        if op != O_PANIC && op != O_UNREACHABLE {
            return false;
        }
        for i in bk.start..bk.start + bk.len {
            self.outside_uses(b, b.insts[i as usize]);
            for q in 0..self.uses.len() {
                if self.defined_in(self.uses[q]) {
                    return false;
                }
            }
        }
        return true;
    }

    pub(module) fn trap_chain(self: &mut Self, b: &Body, h: u32, u: u32) bool {
        if u == h || self.lblocks.len() < 2 || self.lblocks.len() > 16 || !self.header_counts(b, h) {
            return false;
        }
        let hb = b.blocks[h as usize];
        let th = term(b, h);
        let b0 = b.edge_target(th.b);
        let c0 = b.edge_target(th.c);
        let in_b = self.inl[b0 as usize] && b0 != h;
        let in_c = self.inl[c0 as usize] && c0 != h;
        if in_b == in_c {
            return false;
        }
        let in_taken = in_b;
        let e = ast::pick(in_taken, b0, c0);
        if b.edge_nargs(ast::pick(in_taken, th.b, th.c)) != 0 {
            return false;
        }
        let ci = b.insts[th.a as usize];
        let pa = (ci.a & VPARAM) != 0 && (ci.a & ~VPARAM) >= hb.param_start && (ci.a & ~VPARAM) < hb.param_start + hb.param_len as u32;
        let ne = in_taken && ci.aux == C_NE || !in_taken && ci.aux == C_EQ;
        let (q, n, cond) = loop_lt_cmp(ci, in_taken, ne, pa);
        if q == VNONE || (q & VPARAM) == 0 || (q & ~VPARAM) < hb.param_start || (q & ~VPARAM) >= hb.param_start + hb.param_len as u32 || n == VNONE || self.defined_in(
            n,
        ) {
            return false;
        }
        let qt = b.params[(q & ~VPARAM) as usize];
        if !is_int(qt) || qt == T_I128 {
            return false;
        }
        self.uchain.truncate(0);
        let mut cur = e;
        let mut has_trap = false;
        for _ in 0..self.lblocks.len() {
            if !self.inl[cur as usize] || cur == h || b.blocks[cur as usize].param_len != 0 || self.uchain.contains(
                &cur,
            ) {
                return false;
            }
            self.uchain.push(cur);
            let tc = term(b, cur);
            if cur == u {
                if tc.op == O_JMP && b.edge_target(tc.a) == h {
                    break;
                }
                if tc.op == O_BR && tc.a != VNONE {
                    let tb = b.edge_target(tc.b);
                    let tc2 = b.edge_target(tc.c);
                    if tb == h && self.cold_trap_ok(b, tc2) {
                        has_trap = true;
                        break;
                    }
                    if tc2 == h && self.cold_trap_ok(b, tb) {
                        has_trap = true;
                        break;
                    }
                }
                return false;
            }
            if tc.op == O_JMP {
                let nxt = b.edge_target(tc.a);
                if b.edge_nargs(tc.a) != 0 || !self.inl[nxt as usize] || nxt == h {
                    return false;
                }
                cur = nxt;
            } else if tc.op == O_BR && tc.a != VNONE {
                let tb = b.edge_target(tc.b);
                let tc2 = b.edge_target(tc.c);
                if self.inl[tb as usize] && tb != h && b.edge_nargs(tc.b) == 0 && self.cold_trap_ok(b, tc2) {
                    has_trap = true;
                    cur = tb;
                } else if self.inl[tc2 as usize] && tc2 != h && b.edge_nargs(tc.c) == 0 && self.cold_trap_ok(b, tb) {
                    has_trap = true;
                    cur = tc2;
                } else {
                    return false;
                }
            } else {
                return false;
            }
        }
        if !has_trap || self.uchain.len() + 1 != self.lblocks.len() || self.uchain[self.uchain.len() - 1] != u {
            return false;
        }
        self.viv = q;
        self.vn = n;
        self.vsigned = cond == C_SLT;
        self.vne = ne;
        self.vrev = false;
        self.vexit = false;
        return true;
    }

    pub(module) fn unroll_chain_factor(self: &mut Self, b: &Body, h: u32, u: u32, budget: u32) u32 {
        if (b.blocks[h as usize].flags & BLOCK_EPI) != 0 {
            return 0;
        }
        let mut n: u32 = 0;
        let hc = term(b, h).a;
        for r in 0..self.uchain.len() {
            let bk = self.uchain[r];
            let bb = b.blocks[bk as usize];
            n += bb.len - 1;
            for i in bb.start..bb.start + bb.len - 1 {
                if blocks_unroll(b.insts[i as usize]) {
                    return 0;
                }
            }
            if self.reads(b, bk, hc) != 0 {
                return 0;
            }
        }
        let mut k: u32 = 4;
        while k > 1 && k * n > budget {
            k /= 2;
        }
        if k == 1 || self.up_step(b, h, u) == 0 {
            return 0;
        }
        if self.serial_recurrence_only(b, h, u, true, false) {
            return 0;
        }
        fill(&mut self.ured, b.blocks[h as usize].param_len as usize, RED_NONE);
        return k;
    }

    pub(module) fn unroll_chain(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32, k: u32) {
        let hb = b.blocks[h as usize];
        let l0 = b.locs[hb.start as usize];
        let qx = (self.viv & ~VPARAM) - hb.param_start;
        let np = hb.param_len as u32;
        let m = self.uchain.len() as u32;
        let latch_trap = term(b, u).op == O_BR;
        let back_e = back_edge(b, h, u);
        let g = b.blocks.len() as u32;
        let ul = g + 1;
        let sp = ul + k * m + latch_trap as u32;
        let iend = self.unroll_guard(b, h, p, u, k, false, ul, sp);
        let lps = self.vblock_params(b, h);
        self.ucur.truncate(0);
        for q in 0..np {
            self.ucur.push(VPARAM | lps + q);
        }
        fill(&mut self.vmap, np as usize, VNONE);
        fill(&mut self.imap, b.insts.len(), NONE);
        self.pmap.truncate(0);
        let none: []Value = [];
        for j in 0..k {
            for q in 0..np {
                self.vmap[q as usize] = self.ucur[q as usize];
            }
            for r in 0..m {
                let orig_bk = self.uchain[r as usize];
                let ob = b.blocks[orig_bk as usize];
                let bk_id = ul + j * m + r;
                let bstart = b.insts.len() as u32;
                for i in ob.start..ob.start + ob.len - 1 {
                    self.imap[i as usize] = self.copy_unrolled(b, i, h);
                }
                let orig_t = term(b, orig_bk);
                let orig_loc = b.locs[(ob.start + ob.len - 1) as usize];
                if r + 1 < m {
                    let next_orig = self.uchain[(r + 1) as usize];
                    if orig_t.op == O_JMP {
                        let e_next = b.edge(bk_id + 1, none);
                        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_next, b: 0, c: 0 }, orig_loc);
                    } else {
                        self.emit_unroll_trap_br(
                            b,
                            h,
                            orig_t,
                            orig_loc,
                            bk_id + 1,
                            b.edge_target(orig_t.b) == next_orig,
                        );
                    }
                } else {
                    self.args.truncate(0);
                    for q in 0..np {
                        self.args.push(self.um(b, h, b.edge_arg(back_e, q)));
                    }
                    for q in 0..np {
                        self.ucur[q as usize] = self.args[q as usize];
                    }
                    if latch_trap {
                        self.emit_unroll_trap_br(b, h, orig_t, orig_loc, bk_id + 1, b.edge_target(orig_t.b) == h);
                    } else if j + 1 < k {
                        let e_next = b.edge(bk_id + 1, none);
                        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: e_next, b: 0, c: 0 }, orig_loc);
                    } else {
                        let more = self.vi(
                            b,
                            Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: self.ucur[qx as usize], b: iend, c: 0 },
                            l0,
                        );
                        let back = b.edge(ul, &self.ucur);
                        let out = b.edge(sp, &self.ucur);
                        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: more, b: back, c: out }, l0);
                    }
                }
                let (bps, bnp) = if bk_id == ul {
                    (lps, np as u16)
                } else {
                    (b.params.len() as u32, 0u16)
                };
                self.vblock(b, bk_id, bstart, bps, bnp, ob.flags, g);
            }
        }
        if latch_trap {
            let lstart = b.insts.len() as u32;
            let more = self.vi(
                b,
                Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: self.ucur[qx as usize], b: iend, c: 0 },
                l0,
            );
            let back = b.edge(ul, &self.ucur);
            let out = b.edge(sp, &self.ucur);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: more, b: back, c: out }, l0);
            self.vblock(b, ul + k * m, lstart, b.params.len() as u32, 0, hb.flags, g);
        }
        self.unroll_exit(b, h, p, sp, g);
    }

    pub(module) fn unroll_factor(self: &mut Self, b: &Body, ptr: u32, fmath: u8, h: u32, u: u32, budget: u32) u32 {
        if self.vexit || (b.blocks[h as usize].flags & BLOCK_EPI) != 0 {
            return 0;
        }
        let ub = b.blocks[u as usize];
        let n = ub.len - 1;
        let mut k: u32 = 4;
        while k > 1 && k * n > budget {
            k /= 2;
        }
        if k == 1 || self.up_step(b, h, u) == 0 {
            return 0;
        }
        for i in ub.start..ub.start + n {
            if blocks_unroll(b.insts[i as usize]) {
                return 0;
            }
        }
        if self.reads(b, u, term(b, h).a) != 0 {
            return 0;
        }
        let out = self.split_plan(b, ptr, fmath, h, u, k);
        if out != 0 && self.serial_recurrence_only(b, h, u, false, true) {
            return 0;
        }
        return out;
    }

    const fn sr_val_info(
        self: &Self,
        b: &Body,
        v: Value,
        hb: Block,
        np: u32,
        noniv_mask: u32,
        blk_ids: []u32,
        blk_offs: []u32,
    ) (u32, u32, u32) {
        if v == VNONE {
            return (0u32, 0u32, 0u32);
        }
        if (v & VPARAM) != 0 {
            let pid = v & ~VPARAM;
            if pid >= hb.param_start && pid < hb.param_start + np {
                let q = pid - hb.param_start;
                if (noniv_mask & 1u32 << q) != 0 {
                    return (1u32 << q, SR_DEP, 0u32);
                }
            }
            return (0u32, 0u32, 0u32);
        }
        let id = v & ~VFLAG;
        for bi in 0..blk_ids.len() {
            let bb = b.blocks[blk_ids[bi] as usize];
            if bb.len > 1 && id >= bb.start && id < bb.start + bb.len - 1 {
                let idx = (blk_offs[bi] + id - bb.start) as usize;
                let pk = self.edges[idx];
                return (self.ucur[idx], pk & 0xFFFF, pk >> 16);
            }
        }
        return (0u32, 0u32, 0u32);
    }

    const fn is_pure_minmax_select(
        self: &Self,
        b: &Body,
        t: Inst,
        hb: Block,
        np: u32,
        noniv_mask: u32,
        blk_ids: []u32,
        blk_offs: []u32,
    ) bool {
        if (t.a & (VPARAM | VFLAG)) != 0 || t.a == VNONE {
            return false;
        }
        let mut is_ci = false;
        for bi in 0..blk_ids.len() {
            let bb = b.blocks[blk_ids[bi] as usize];
            if bb.len > 1 && t.a >= bb.start && t.a < bb.start + bb.len - 1 {
                is_ci = true;
                break;
            }
        }
        if !is_ci {
            return false;
        }
        let ci = b.insts[t.a as usize];
        let ok_cmp = ci.op == O_ICMP && (ci.aux == C_SLT || ci.aux == C_SLE || ci.aux == C_SGT || ci.aux == C_SGE || ci.aux == C_ULT || ci.aux == C_ULE || ci.aux == C_UGT || ci.aux == C_UGE) || ci.op == O_FCMP && ci.aux >= C_OLT && ci.aux <= C_OGE;
        if !ok_cmp {
            return false;
        }
        let (bm, _, _) = self.sr_val_info(b, t.b, hb, np, noniv_mask, blk_ids, blk_offs);
        let (cm, _, _) = self.sr_val_info(b, t.c, hb, np, noniv_mask, blk_ids, blk_offs);
        let b_phi = (t.b & VPARAM) != 0 && (t.b & ~VPARAM) >= hb.param_start && (t.b & ~VPARAM) < hb.param_start + np && (noniv_mask & 1u32 << (t.b & ~VPARAM) - hb.param_start) != 0;
        let c_phi = (t.c & VPARAM) != 0 && (t.c & ~VPARAM) >= hb.param_start && (t.c & ~VPARAM) < hb.param_start + np && (noniv_mask & 1u32 << (t.c & ~VPARAM) - hb.param_start) != 0;
        let (pv, other) = if b_phi && cm == 0 {
            (t.b, t.c)
        } else if c_phi && bm == 0 {
            (t.c, t.b)
        } else {
            (VNONE, VNONE)
        };
        if pv == VNONE {
            return false;
        }
        return ci.a == pv && ci.b == other || ci.a == other && ci.b == pv;
    }

    // Returns true when the loop has no memory writes, at least one non-splittable serial
    // recurrence phi, and every non-IV header phi participates in such a serial recurrence.
    fn serial_recurrence_only(self: &mut Self, b: &Body, h: u32, u: u32, chain: bool, check_ured: bool) bool {
        let hb = b.blocks[h as usize];
        let np = hb.param_len as u32;
        if np <= 1 || np > 32 {
            return false;
        }
        let back_e = back_edge(b, h, u);
        if back_e == NONE {
            return false;
        }
        let nb = ast::pick(chain, self.uchain.len(), 1usize);
        if nb == 0 || nb > 16 {
            return false;
        }
        let mut blk_ids = [0u32; 16];
        let mut blk_offs = [0u32; 16];
        let mut n_insts: u32 = 0;
        for bi in 0..nb {
            let bk = if chain {
                self.uchain[bi]
            } else {
                u
            };
            let bb = b.blocks[bk as usize];
            blk_ids[bi] = bk;
            blk_offs[bi] = n_insts;
            let blen = if bb.len > 0 {
                bb.len - 1
            } else {
                0
            };
            n_insts += blen;
            for i in bb.start..bb.start + blen {
                let t = b.insts[i as usize];
                let op = t.op;
                if op == O_STORE || op == O_MEMCPY || op == O_MEMSET || op >= O_ALOAD && op <= O_FENCE || op == O_SYS && !sys_is_prefetch(
                    t.aux,
                ) || op == O_VOP && t.ty == T_NONE {
                    return false;
                }
            }
        }
        if n_insts == 0 {
            return false;
        }
        let mut noniv_mask: u32 = 0;
        for q in 0..np {
            let pv = VPARAM | hb.param_start + q;
            if pv == self.viv {
                continue;
            }
            let arg = b.edge_arg(back_e, q);
            if arg == pv || !self.defined_in(arg) || self.step_of(b, h, u, pv, q) != 0 {
                continue;
            }
            if (arg & (VPARAM | VFLAG)) == 0 {
                let si = b.insts[arg as usize];
                if si.op == O_SUB && si.a == pv && is_const(b, si.b) || b.type_of(pv) == T_PTR && si.op == O_PTRADD && si.a == pv && si.b == VNONE {
                    continue;
                }
            }
            noniv_mask |= 1u32 << q;
        }
        if noniv_mask == 0 {
            return false;
        }
        fill(&mut self.ucur, n_insts as usize, 0);
        fill(&mut self.edges, n_insts as usize, 0);
        for bi in 0..nb {
            let bb = b.blocks[blk_ids[bi] as usize];
            let blen = if bb.len > 0 {
                bb.len - 1
            } else {
                0
            };
            for i in bb.start..bb.start + blen {
                let idx = (blk_offs[bi] + i - bb.start) as usize;
                let t = b.insts[i as usize];
                self.outside_uses(b, t);
                let mut op_mask: u32 = 0;
                let mut op_meta: u32 = 0;
                let mut max_len: u32 = 0;
                for ui in 0..self.uses.len() {
                    let (um, umeta, ulen) = self.sr_val_info(
                        b,
                        self.uses[ui],
                        hb,
                        np,
                        noniv_mask,
                        blk_ids[0..nb],
                        blk_offs[0..nb],
                    );
                    op_mask |= um;
                    op_meta |= umeta;
                    max_len = max_len.max(ulen);
                }
                if op_mask != 0 {
                    let new_len = (max_len + 1).min(255u32);
                    let mut new_meta = op_meta | SR_DEP;
                    if t.op == O_ADDO || t.op == O_SUBO {
                        new_meta |= SR_OVF;
                    } else if t.op == O_ICMP || t.op == O_FCMP {
                        new_meta |= SR_COND;
                        if (op_meta & SR_OVF) != 0 {
                            new_meta |= SR_OVF_COND;
                        }
                    } else if t.op == O_SELECT {
                        new_meta |= SR_COND;
                        if (op_meta & SR_OVF) != 0 {
                            new_meta |= SR_OVF_COND;
                        }
                        if !self.is_pure_minmax_select(b, t, hb, np, noniv_mask, blk_ids[0..nb], blk_offs[0..nb]) {
                            new_meta |= SR_NON_ASSOC_SEL;
                        }
                    } else if t.op == O_VOP && lane_extreme(t) {
                        let v0 = b.pool[t.a as usize];
                        let v1 = b.pool[t.a as usize + 1];
                        let (m0, _, _) = self.sr_val_info(b, v0, hb, np, noniv_mask, blk_ids[0..nb], blk_offs[0..nb]);
                        let (m1, _, _) = self.sr_val_info(b, v1, hb, np, noniv_mask, blk_ids[0..nb], blk_offs[0..nb]);
                        let p0 = (v0 & VPARAM) != 0 && (v0 & ~VPARAM) >= hb.param_start && (v0 & ~VPARAM) < hb.param_start + np && (noniv_mask & 1u32 << (v0 & ~VPARAM) - hb.param_start) != 0;
                        let p1 = (v1 & VPARAM) != 0 && (v1 & ~VPARAM) >= hb.param_start && (v1 & ~VPARAM) < hb.param_start + np && (noniv_mask & 1u32 << (v1 & ~VPARAM) - hb.param_start) != 0;
                        if !(p0 && m1 == 0 || p1 && m0 == 0) {
                            new_meta |= SR_NON_ASSOC_SEL;
                        }
                    }
                    self.ucur[idx] = op_mask;
                    self.edges[idx] = new_meta | new_len << 16;
                }
            }
        }
        let mut serial_mask: u32 = 0;
        for q in 0..np {
            if (noniv_mask & 1u32 << q) == 0 || check_ured && self.ured[q as usize] != RED_NONE {
                continue;
            }
            let arg = b.edge_arg(back_e, q);
            let (amask, ameta, alen) = self.sr_val_info(b, arg, hb, np, noniv_mask, blk_ids[0..nb], blk_offs[0..nb]);
            if (amask & 1u32 << q) != 0 && ((ameta & (SR_NON_ASSOC_SEL | SR_OVF_COND)) != 0 || alen >= 3) {
                serial_mask |= 1u32 << q;
            }
        }
        if serial_mask == 0 {
            return false;
        }
        for _ in 0..np {
            let mut changed = false;
            for q in 0..np {
                if (noniv_mask & 1u32 << q) == 0 || (serial_mask & 1u32 << q) != 0 {
                    continue;
                }
                let arg = b.edge_arg(back_e, q);
                let (amask, _, _) = self.sr_val_info(b, arg, hb, np, noniv_mask, blk_ids[0..nb], blk_offs[0..nb]);
                if (amask & serial_mask) != 0 {
                    serial_mask |= 1u32 << q;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        return serial_mask == noniv_mask;
    }

    const fn up_step(self: &mut Self, b: &Body, h: u32, u: u32) u64 {
        let c = self.step_of(b, h, u, self.viv, (self.viv & ~VPARAM) - b.blocks[h as usize].param_start);
        return ast::pick(c >> (type_bits(b.type_of(self.viv), 8) - 1) as u64 == 0, c, 0u64);
    }

    fn reduction(self: &mut Self, b: &Body, ptr: u32, fmath: u8, u: u32, pv: Value, a: Value) u8 {
        if !self.in_body(b, u, a) {
            return RED_NONE;
        }
        let t = b.insts[a as usize];
        let ty = b.type_of(pv);
        if t.ty != ty || ty == T_I128 || is_vec(ty) && type_bytes(ty, ptr) > self.vmax {
            return RED_NONE;
        }
        if t.op == O_SELECT {
            self.vsz = 0;
            return ast::pick(self.minmax(b, ptr, fmath, u, pv, a) != NONE16, RED_SAME, RED_NONE);
        }
        let ext = lane_extreme(t);
        let (x, y) = if ext {
            (b.pool[t.a as usize], b.pool[t.a as usize + 1])
        } else {
            (t.a, t.b)
        };
        if x == pv == (y == pv) || self.reads(b, u, pv) != 1 || self.reads(b, u, a) != 1 {
            return RED_NONE;
        }
        let lt = ast::pick(is_vec(ty), lane_type(ty), ty);
        if is_int(lt) {
            return if t.op == O_ADD || t.op == O_XOR || t.op == O_MUL {
                RED_ID
            } else if t.op == O_AND || t.op == O_OR || ext {
                RED_SAME
            } else {
                RED_NONE
            };
        }
        if !is_float(lt) {
            return RED_NONE;
        }
        if t.op == O_FADD || t.op == O_FMUL {
            return ast::pick((fmath & FM_ASSOC) != 0, RED_ID, RED_NONE);
        }
        if !ext || x != pv || (t.aux & VOP_NUMBER) == 0 {
            return RED_NONE;
        }
        let quiet = (y & (VPARAM | VFLAG)) == 0 && lane_extreme(b.insts[y as usize]) && (b.insts[y as usize].aux & VOP_NUM) != 0;
        let closed = (t.aux & VOP_NUM) == 0 || self.vminnum == VMIN_NUM || self.vminnum == VMIN_EXACT || self.vminnum == VMIN_QUIET && quiet;
        return ast::pick(closed, RED_SAME, RED_NONE);
    }

    fn split_plan(self: &mut Self, b: &Body, ptr: u32, fmath: u8, h: u32, u: u32, k: u32) u32 {
        let hb = b.blocks[h as usize];
        let te = term(b, u).a;
        fill(&mut self.ured, hb.param_len as usize, RED_NONE);
        let mut ired: u32 = 0;
        let mut fred: u32 = 0;
        let mut chained: u32 = 0;
        for q in 0..hb.param_len as u32 {
            let pv = VPARAM | hb.param_start + q;
            if pv == self.viv {
                continue;
            }
            let r = self.reduction(b, ptr, fmath, u, pv, b.edge_arg(te, q));
            let w = self.vregs(b.type_of(pv), ptr);
            self.ured[q as usize] = r;
            ired += (r != RED_NONE && w == 0) as u32;
            fred += ast::pick(r != RED_NONE, w, 0u32);
            chained += ast::pick(r != RED_NONE, 0u32, w);
        }
        let bound = self.vhomes != 0 && fred + chained != 0;
        let (read, made) = if bound {
            self.body_regs(b, ptr, u)
        } else {
            (0u32, 0u32)
        };
        let mut ka = k;
        if ired + fred == 0 {
            ka = 1;
        }
        let over = (made + chained).saturating_sub(self.vtemps);
        while ka > 1 && (bound && ka * fred + chained + read + over > self.vhomes || self.vaccs != 0 && ka * ired > self.vaccs) {
            ka /= 2;
        }
        if ka > 1 {
            return ka;
        }
        fill(&mut self.ured, hb.param_len as usize, RED_NONE);
        let all = chained + fred;
        return ast::pick(!bound || all + read + (made + all).saturating_sub(self.vtemps) <= self.vhomes, k, 0u32);
    }

    const fn vregs(self: &Self, ty: u8, ptr: u32) u32 {
        if !is_vec(ty) {
            return is_float(ty) as u32;
        }
        return (type_bytes(ty, ptr) + self.vmax.max(1) - 1) / self.vmax.max(1);
    }

    fn body_regs(self: &mut Self, b: &Body, ptr: u32, u: u32) (u32, u32) {
        let ub = b.blocks[u as usize];
        let n = ub.len as usize;
        fill(&mut self.edges, n, 0);
        self.ucur.truncate(0);
        let mut read: u32 = 0;
        for x in 0..n {
            self.edges[x] = x as u32;
            self.outside_uses(b, b.insts[ub.start as usize + x]);
            for q in 0..self.uses.len() {
                let v = self.uses[q];
                if v == VNONE || (v & VFLAG) != 0 {
                    continue;
                }
                if self.in_body(b, u, v) {
                    self.edges[(v - ub.start) as usize] = ast::pick(x + 1 == n, NONE, x as u32);
                } else if !self.defined_in(v) && self.vregs(b.type_of(v), ptr) != 0 && !self.ucur.contains(&v) {
                    self.ucur.push(v);
                    read += self.vregs(b.type_of(v), ptr);
                }
            }
        }
        let mut made: u32 = 0;
        for x in 0..n {
            let mut live: u32 = 0;
            for d in 0..x + 1 {
                if self.edges[d] != NONE && self.edges[d] as usize >= x {
                    live += self.vregs(b.insts[ub.start as usize + d].ty, ptr);
                }
            }
            made = made.max(live);
        }
        return (read, made);
    }

    fn combine(self: &mut Self, b: &mut Body, a: u32, pv: Value, x: Value, y: Value) Value {
        let mut t = b.insts[a as usize];
        if t.op == O_SELECT {
            let mut c = b.insts[t.a as usize];
            c.a = ast::pick(c.a == pv, x, y);
            c.b = ast::pick(c.b == pv, x, y);
            let cv = b.push_at(c, t.a);
            t.b = ast::pick(t.b == pv, x, y);
            t.c = ast::pick(t.c == pv, x, y);
            t.a = cv;
        } else if t.op == O_VOP {
            t.a = b.pool_list([x, y]);
        } else {
            t.a = x;
            t.b = y;
        }
        return b.push_at(t, a);
    }

    pub(module) fn unroll(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32, k: u32) {
        let hb = b.blocks[h as usize];
        let ub = b.blocks[u as usize];
        let l0 = b.locs[hb.start as usize];
        let qx = (self.viv & ~VPARAM) - hb.param_start;
        let np = hb.param_len as u32;
        let split = self.ured.contains(&RED_ID) || self.ured.contains(&RED_SAME);
        let g = b.blocks.len() as u32;
        let ul = g + 1;
        let xc = g + 2;
        let sp = g + 2 + split as u32;
        let iend = self.unroll_guard(b, h, p, u, k, split, ul, sp);
        let lps = self.vblock_params(b, h);
        self.ucur.truncate(0);
        for q in 0..np {
            self.ucur.push(VPARAM | lps + q);
        }
        for q in 0..np {
            for _ in 1..ast::pick(self.ured[q as usize] != RED_NONE, k, 1u32) {
                self.ucur.push(VPARAM | b.params.len() as u32);
                b.params.push(b.params[(hb.param_start + q) as usize]);
            }
        }
        let lstart = b.insts.len() as u32;
        fill(&mut self.vmap, np as usize, VNONE);
        fill(&mut self.imap, b.insts.len(), NONE);
        self.pmap.truncate(0);
        let te = term(b, u).a;
        for j in 0..k {
            let mut xs = np;
            for q in 0..np {
                let red = self.ured[q as usize] != RED_NONE;
                self.vmap[q as usize] = self.ucur[ast::pick(red && j != 0, xs + j - 1, q) as usize];
                xs += ast::pick(red, k - 1, 0u32);
            }
            for i in ub.start..ub.start + ub.len - 1 {
                self.imap[i as usize] = self.copy_unrolled(b, i, h);
            }
            self.args.truncate(0);
            for q in 0..np {
                self.args.push(self.um(b, h, b.edge_arg(te, q)));
            }
            xs = np;
            for q in 0..np {
                let red = self.ured[q as usize] != RED_NONE;
                self.ucur[ast::pick(red && j != 0, xs + j - 1, q) as usize] = self.args[q as usize];
                xs += ast::pick(red, k - 1, 0u32);
            }
        }
        let more = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: self.ucur[qx as usize], b: iend, c: 0 }, l0);
        let back = b.edge(ul, &self.ucur);
        let none: []Value = [];
        let out = if split {
            b.edge(xc, none)
        } else {
            b.edge(sp, &self.ucur)
        };
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: more, b: back, c: out }, l0);
        self.vblock(b, ul, lstart, lps, self.ucur.len() as u16, hb.flags, g);
        if split {
            let cstart = b.insts.len() as u32;
            self.args.truncate(0);
            let mut xs = np;
            for q in 0..np {
                let mut v = self.ucur[q as usize];
                if self.ured[q as usize] != RED_NONE {
                    for j in 1..k {
                        let acc = self.ucur[(xs + j - 1) as usize];
                        v = self.combine(b, b.edge_arg(te, q), VPARAM | hb.param_start + q, v, acc);
                    }
                    xs += k - 1;
                }
                self.args.push(v);
            }
            let to_sp = b.edge(sp, &self.args);
            let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_sp, b: 0, c: 0 }, l0);
            self.vblock(b, xc, cstart, b.params.len() as u32, 0, hb.flags, g);
        }
        self.unroll_exit(b, h, p, sp, g);
    }

    fn block_dominates(self: &mut Self, b: &Body, a: u32, target: u32) bool {
        if a == target || a == 0 {
            return true;
        }
        if target == 0 {
            return false;
        }
        let nb = b.blocks.len();
        fill(&mut self.ot_reach, nb, false);
        self.ot_reach[0] = true;
        self.ot_reach[a as usize] = true;
        self.ot_q.truncate(0);
        self.ot_q.push(0);
        let mut qi: usize = 0;
        while qi < self.ot_q.len() {
            let cur = self.ot_q[qi];
            qi += 1;
            b.succ_edges(term(b, cur), &mut self.edges);
            for ei in 0..self.edges.len() {
                let nxt = b.edge_target(self.edges[ei]);
                if nxt == target {
                    return false;
                }
                if !self.ot_reach[nxt as usize] {
                    self.ot_reach[nxt as usize] = true;
                    self.ot_q.push(nxt);
                }
            }
        }
        return true;
    }

    const fn val_block(self: &Self, b: &Body, v: Value) u32 {
        if v == VNONE || is_const(b, v) {
            return NONE;
        }
        if (v & VPARAM) != 0 {
            let pid = v & ~VPARAM;
            if pid as usize < self.powner.len() {
                let blk = self.powner[pid as usize];
                if blk as usize < b.blocks.len() {
                    let bk = b.blocks[blk as usize];
                    if pid >= bk.param_start && pid < bk.param_start + bk.param_len as u32 {
                        return blk;
                    }
                }
            }
            for k in 0..b.blocks.len() {
                let bk = b.blocks[k];
                if pid >= bk.param_start && pid < bk.param_start + bk.param_len as u32 {
                    return k as u32;
                }
            }
            return NONE;
        }
        let id = v & ~VFLAG;
        if id as usize < self.owner.len() {
            let blk = self.owner[id as usize];
            if blk as usize < b.blocks.len() {
                let bk = b.blocks[blk as usize];
                if id >= bk.start && id < bk.start + bk.len {
                    return blk;
                }
            }
        }
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            if id >= bk.start && id < bk.start + bk.len {
                return k as u32;
            }
        }
        return NONE;
    }

    fn unique_dom_pred(self: &mut Self, b: &Body, cur: u32) u32 {
        if cur == 0 {
            return NONE;
        }
        let mut n_preds: u32 = 0;
        let mut sole = NONE;
        let mut n_entry: u32 = 0;
        let mut entry = NONE;
        for k in 0..b.blocks.len() as u32 {
            let tk = term(b, k);
            let nec = edge_count(tk);
            let mut hits = false;
            for ei in 0..nec {
                if b.edge_target(edge_of(b, tk, ei)) == cur {
                    hits = true;
                    break;
                }
            }
            if !hits {
                continue;
            }
            n_preds += 1;
            sole = k;
            if k != cur && !self.block_dominates(b, cur, k) {
                n_entry += 1;
                entry = k;
            }
        }
        if n_preds == 1 {
            return sole;
        }
        if n_entry == 1 {
            return entry;
        }
        return NONE;
    }

    const fn cond_proves_lt(
        b: &Body,
        ctx_blk: u32,
        cond: Value,
        truth: bool,
        v1: Value,
        v2: Value,
        signed: bool,
        upper_only: bool,
        depth: u32,
    ) bool {
        if depth == 0 || cond == VNONE || (cond & (VPARAM | VFLAG)) != 0 {
            return false;
        }
        let ci = b.insts[cond as usize];
        if ci.op == O_AND && truth {
            return Self::cond_proves_lt(b, ctx_blk, ci.a, true, v1, v2, signed, upper_only, depth - 1) || Self::cond_proves_lt(
                b,
                ctx_blk,
                ci.b,
                true,
                v1,
                v2,
                signed,
                upper_only,
                depth - 1,
            );
        }
        if ci.op == O_OR && !truth {
            return Self::cond_proves_lt(b, ctx_blk, ci.a, false, v1, v2, signed, upper_only, depth - 1) || Self::cond_proves_lt(
                b,
                ctx_blk,
                ci.b,
                false,
                v1,
                v2,
                signed,
                upper_only,
                depth - 1,
            );
        }
        if ci.op == O_XOR {
            if is_const(b, ci.b) && (raw_const(b, ci.b) & 1) == 1 {
                return Self::cond_proves_lt(b, ctx_blk, ci.a, !truth, v1, v2, signed, upper_only, depth - 1);
            }
            if is_const(b, ci.a) && (raw_const(b, ci.a) & 1) == 1 {
                return Self::cond_proves_lt(b, ctx_blk, ci.b, !truth, v1, v2, signed, upper_only, depth - 1);
            }
            return false;
        }
        if ci.op != O_ICMP {
            return false;
        }
        let rel = if truth {
            ci.aux
        } else {
            opposite(ci.aux)
        };
        if upper_only {
            let ok_u = ci.a == v1 && rel == C_ULT || ci.b == v1 && rel == C_UGT;
            let ok_s = ci.a == v1 && rel == C_SLT || ci.b == v1 && rel == C_SGT;
            return !signed && ok_u || signed && ok_s;
        }
        let fwd = ci.a == v1 && ci.b == v2;
        let rev = ci.a == v2 && ci.b == v1;
        if !fwd && !rev {
            return false;
        }
        let mrel = ast::pick(fwd, rel, mirror(rel));
        if signed {
            return mrel == C_SLT;
        }
        return mrel == C_ULT || mrel == C_SLT && assumed_ge_zero(b, ctx_blk, v1);
    }

    fn dom_branch_lt(self: &mut Self, b: &Body, target: u32, v1: Value, v2: Value, signed: bool, upper_only: bool) bool {
        let mut cur = target;
        let steps = b.blocks.len().min(64);
        for _ in 0..steps {
            let cb = b.blocks[cur as usize];
            if cb.len > 1 {
                for i in cb.start..cb.start + cb.len - 1 {
                    let t = b.insts[i as usize];
                    if t.op == O_ASSUME && (t.aux & AK_MASK) == AK_COND && Self::cond_proves_lt(
                        b,
                        target,
                        t.a,
                        true,
                        v1,
                        v2,
                        signed,
                        upper_only,
                        4,
                    ) {
                        return true;
                    }
                }
            }
            let pr = self.unique_dom_pred(b, cur);
            if pr == NONE || pr == cur {
                break;
            }
            let tp = term(b, pr);
            if tp.op == O_BR && tp.a != VNONE {
                let tb = b.edge_target(tp.b);
                let tc = b.edge_target(tp.c);
                if tb == cur && tc != cur && Self::cond_proves_lt(b, target, tp.a, true, v1, v2, signed, upper_only, 4) {
                    return true;
                }
                if tc == cur && tb != cur && Self::cond_proves_lt(b, target, tp.a, false, v1, v2, signed, upper_only, 4) {
                    return true;
                }
            }
            cur = pr;
        }
        return false;
    }

    fn vflag_traps_before(self: &mut Self, b: &Body, inst_val: Value, reach_blk: u32, edge_tgt: u32) bool {
        let def_blk = self.val_block(b, inst_val);
        if def_blk == NONE {
            return false;
        }
        let tp = term(b, def_blk);
        if tp.op != O_BR || tp.a != (inst_val | VFLAG) {
            return false;
        }
        let tb = b.edge_target(tp.b);
        let tc = b.edge_target(tp.c);
        if tb == tc {
            return false;
        }
        let top = term(b, tb).op;
        if top != O_PANIC && top != O_UNREACHABLE {
            return false;
        }
        if def_blk == reach_blk {
            return tc == edge_tgt;
        }
        return tc == reach_blk || self.block_dominates(b, tc, reach_blk);
    }

    // Proves `start < end` at preheader `p` via dominating branch conditions or an enclosing
    // loop induction variable `end` initialized to `start + c` (`c >= 1`) with non-wrapping upward step.
    fn prove_min_trip_ge_one(self: &mut Self, b: &Body, h: u32, p: u32, start: Value, end: Value, signed: bool) bool {
        if start == VNONE || end == VNONE || start == end || p == NONE || p as usize >= b.blocks.len() {
            return false;
        }
        let ty = b.type_of(end);
        if !is_int(ty) || ty == T_I128 || b.type_of(start) != ty {
            return false;
        }
        if self.dom_branch_lt(b, p, start, end, signed, false) {
            return true;
        }
        if (end & VPARAM) == 0 || (end & VFLAG) != 0 {
            return false;
        }
        let eh = self.val_block(b, end);
        if eh == NONE || eh == h || self.inl[eh as usize] || !self.block_dominates(b, eh, p) {
            return false;
        }
        let bs = self.val_block(b, start);
        if bs == eh || bs != NONE && self.block_dominates(b, eh, bs) {
            return false;
        }
        let bits = type_bits(ty, 8);
        let m = mask_of(bits);
        let ehb = b.blocks[eh as usize];
        let qi = (end & ~VPARAM) - ehb.param_start;
        let mut header_ok_blk = NONE;
        let th = term(b, eh);
        if th.op == O_BR && th.a != VNONE {
            let tb = b.edge_target(th.b);
            let tc = b.edge_target(th.c);
            if tb != tc {
                if self.block_dominates(b, tb, p) && Self::cond_proves_lt(b, p, th.a, true, end, VNONE, signed, true, 4) {
                    header_ok_blk = tb;
                } else if self.block_dominates(b, tc, p) && Self::cond_proves_lt(
                    b,
                    p,
                    th.a,
                    false,
                    end,
                    VNONE,
                    signed,
                    true,
                    4,
                ) {
                    header_ok_blk = tc;
                }
            }
        }
        let mut n_entry: u32 = 0;
        let mut n_back: u32 = 0;
        let mut all_entry_bounded = true;
        let mut need_entry_bound = false;
        for blk in 0..b.blocks.len() as u32 {
            let tm = term(b, blk);
            let nec = edge_count(tm);
            for ei in 0..nec {
                let ed = edge_of(b, tm, ei);
                if b.edge_target(ed) != eh {
                    continue;
                }
                let is_back = blk == eh || self.block_dominates(b, eh, blk);
                if is_back {
                    n_back += 1;
                    let next = b.edge_arg(ed, qi);
                    if next == VNONE || (next & (VPARAM | VFLAG)) != 0 {
                        return false;
                    }
                    let ni = b.insts[next as usize];
                    if ni.op != O_ADD && ni.op != O_ADDO {
                        return false;
                    }
                    let step_v = if ni.a == end {
                        ni.b
                    } else if ni.b == end {
                        ni.a
                    } else {
                        VNONE
                    };
                    if !is_const(b, step_v) {
                        return false;
                    }
                    let step = raw_const(b, step_v) & m;
                    if step == 0 || step >> (bits - 1) as u64 != 0 {
                        return false;
                    }
                    let nowrap = ni.op == O_ADD && (signed && (ni.aux & ARITH_NSW) != 0 || !signed && (ni.aux & ARITH_NUW) != 0) || ni.op == O_ADDO && (signed && (ni.aux & OV_SIGNED) != 0 || !signed && (ni.aux & OV_SIGNED) == 0) && self.vflag_traps_before(
                        b,
                        next,
                        blk,
                        eh,
                    );
                    if !nowrap {
                        if step != 1 {
                            return false;
                        }
                        let hdr_guarded = header_ok_blk != NONE && self.block_dominates(b, header_ok_blk, blk);
                        let mut latch_guarded = false;
                        if !hdr_guarded && tm.op == O_BR && tm.a != VNONE {
                            let tb = b.edge_target(tm.b);
                            let tc = b.edge_target(tm.c);
                            if tb != tc {
                                if tb == eh && Self::cond_proves_lt(b, blk, tm.a, true, next, VNONE, signed, true, 4) {
                                    latch_guarded = true;
                                } else if tc == eh && Self::cond_proves_lt(
                                    b,
                                    blk,
                                    tm.a,
                                    false,
                                    next,
                                    VNONE,
                                    signed,
                                    true,
                                    4,
                                ) {
                                    latch_guarded = true;
                                }
                            }
                        }
                        if !hdr_guarded && !latch_guarded {
                            return false;
                        }
                        if latch_guarded {
                            need_entry_bound = true;
                        }
                    }
                } else {
                    n_entry += 1;
                    let init = b.edge_arg(ed, qi);
                    if init == VNONE {
                        return false;
                    }
                    let mut init_gt = false;
                    if is_const(b, start) && is_const(b, init) {
                        let rs = raw_const(b, start) & m;
                        let ri = raw_const(b, init) & m;
                        init_gt = if signed {
                            sign_extend(rs, bits) < sign_extend(ri, bits)
                        } else {
                            rs < ri
                        };
                    } else if assumed_rel_holds(b, blk, start, init, signed, true) || self.dom_branch_lt(
                        b,
                        blk,
                        start,
                        init,
                        signed,
                        false,
                    ) {
                        init_gt = true;
                    } else if (init & (VPARAM | VFLAG)) == 0 {
                        let ii = b.insts[init as usize];
                        if ii.op == O_ADD || ii.op == O_ADDO {
                            let cv = if ii.a == start {
                                ii.b
                            } else if ii.b == start {
                                ii.a
                            } else {
                                VNONE
                            };
                            if is_const(b, cv) {
                                let c = raw_const(b, cv) & m;
                                if c >= 1 && c >> (bits - 1) as u64 == 0 {
                                    init_gt = ii.op == O_ADD && (signed && (ii.aux & ARITH_NSW) != 0 || !signed && (ii.aux & ARITH_NUW) != 0) || ii.op == O_ADDO && (signed && (ii.aux & OV_SIGNED) != 0 || !signed && (ii.aux & OV_SIGNED) == 0) && self.vflag_traps_before(
                                        b,
                                        init,
                                        blk,
                                        eh,
                                    ) || c == 1 && self.dom_branch_lt(b, blk, start, VNONE, signed, true);
                                }
                            }
                        }
                    }
                    if !init_gt {
                        return false;
                    }
                    if all_entry_bounded && !self.dom_branch_lt(b, blk, init, VNONE, signed, true) {
                        all_entry_bounded = false;
                    }
                }
            }
        }
        return n_entry >= 1 && n_back >= 1 && (!need_entry_bound || all_entry_bounded);
    }

    fn unroll_guard(self: &mut Self, b: &mut Body, h: u32, p: u32, u: u32, k: u32, split: bool, ul: u32, sp: u32) Value {
        let hb = b.blocks[h as usize];
        let l0 = b.locs[hb.start as usize];
        let qx = (self.viv & ~VPARAM) - hb.param_start;
        let qt = b.params[(self.viv & ~VPARAM) as usize];
        let np = hb.param_len as u32;
        let g = b.blocks.len() as u32;
        let c = self.up_step(b, h, u);
        let from = b.edge_arg(term(b, p).a, qx);
        let skip_clamp = assumed_trip_bounds(b, p, from, self.vn, self.vsigned, type_bits(qt, 8)).0 >= 1 || self.prove_min_trip_ge_one(
            b,
            h,
            p,
            from,
            self.vn,
            self.vsigned,
        );
        let gps = self.vblock_params(b, h);
        let gstart = b.insts.len() as u32;
        let i0 = VPARAM | gps + qx;
        let mut its = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: self.vn, b: i0, c: 0 }, l0);
        let pow2 = c.is_power_of_two();
        let mut cv = VNONE;
        if c > 1 {
            cv = self.vconst(b, qt, ast::pick(pow2, c.trailing_zeros() as u64, c), l0);
            let one = self.vconst(b, qt, 1, l0);
            let d1 = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: its, b: one, c: 0 }, l0);
            let d2 = self.vi(b, Inst { op: ast::pick(pow2, O_LSHR, O_UDIV), ty: qt, aux: 0, a: d1, b: cv, c: 0 }, l0);
            its = self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: d2, b: one, c: 0 }, l0);
        }
        let z = self.vconst(b, qt, 0, l0);
        let trips = if skip_clamp {
            its
        } else {
            let lt = self.vi(
                b,
                Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(self.vsigned, C_SLT, C_ULT), a: i0, b: self.vn, c: 0 },
                l0,
            );
            self.vi(b, Inst { op: O_SELECT, ty: qt, aux: 0, a: lt, b: its, c: z }, l0)
        };
        let mk = self.vconst(b, qt, ~((k - 1) as u64) & ~0u64 >> (64 - type_bits(qt, 8)) as u64, l0);
        let cnt = self.vi(b, Inst { op: O_AND, ty: qt, aux: 0, a: trips, b: mk, c: 0 }, l0);
        let ok = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: cnt, b: z, c: 0 }, l0);
        let span = if c > 1 {
            self.vi(b, Inst { op: ast::pick(pow2, O_SHL, O_MUL), ty: qt, aux: 0, a: cnt, b: cv, c: 0 }, l0)
        } else {
            cnt
        };
        let iend = self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: i0, b: span, c: 0 }, l0);
        self.args.truncate(0);
        for q in 0..np {
            self.args.push(VPARAM | gps + q);
        }
        let to_sp = b.edge(sp, &self.args);
        let te = term(b, u).a;
        for q in 0..ast::pick(split, np, 0u32) {
            let r = self.ured[q as usize];
            if r == RED_NONE {
                continue;
            }
            let v = if r == RED_SAME {
                VPARAM | gps + q
            } else {
                let ty = b.params[(hb.param_start + q) as usize];
                let op = b.insts[b.edge_arg(te, q) as usize].op;
                let id = self.identity(b, op, ast::pick(is_vec(ty), lane_type(ty), ty));
                self.vsplat_const(b, ty, id, l0)
            };
            for _ in 1..k {
                self.args.push(v);
            }
        }
        let to_ul = b.edge(ul, &self.args);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: ok, b: to_ul, c: to_sp }, l0);
        self.vblock(b, g, gstart, gps, hb.param_len, hb.flags, p);
        return iend;
    }

    fn unroll_exit(self: &mut Self, b: &mut Body, h: u32, p: u32, sp: u32, g: u32) {
        let hb = b.blocks[h as usize];
        let l0 = b.locs[hb.start as usize];
        let np = hb.param_len as u32;
        let sps = self.vblock_params(b, h);
        let sstart = b.insts.len() as u32;
        self.args.truncate(0);
        for q in 0..np {
            self.args.push(VPARAM | sps + q);
        }
        let to_h = b.edge(h, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_h, b: 0, c: 0 }, l0);
        self.vblock(b, sp, sstart, sps, hb.param_len, hb.flags, g);
        let pe = term(b, p).a;
        b.pool[pe as usize] = g;
        b.blocks.index_mut(h as usize).flags |= BLOCK_NOVEC | BLOCK_EPI;
    }

    fn copy_unrolled(self: &mut Self, b: &mut Body, i: u32, h: u32) Value {
        let t = self.unrolled(b, b.insts[i as usize], h);
        let v = b.push_at(t, i);
        return v;
    }

    /// Partially unroll qualifying non-vectorized loops to expose straight-line SLP packs.
    pub(package) fn unroll_slp(
        self: &mut Self,
        b: &mut Body,
        ptr: u32,
        budget: u32,
        inner: []u32,
        lparent: []u32,
        preh: []u32,
        lb_at: []u64,
        lbs: []u32,
        iblk: []u32,
        pblk: []u32,
        dpre: []u32,
        dpost: []u32,
        pack_splat_loads: bool,
    ) bool {
        self.candidates(b, inner, lparent, preh, iblk, pblk, dpre, dpost, false);
        let mut nt: u32 = 0;
        let mut seen: u32 = 0;
        for ci_idx in 0..self.cand_buf.len() {
            if ci_idx != 0 {
                let prev = self.cand_buf[ci_idx - 1];
                self.close_step(prev, nt != seen, b.blocks.len() as u32, lb_at, lbs, preh, true);
                seen = nt;
                self.xcur = b.blocks.len() as u32;
            }
            let h = self.cand_buf[ci_idx];
            let p = preh[h as usize];
            if self.shape(b, lb_at, lbs, h) == 0 || self.lblocks.len() != 1 || self.latch != h {
                continue;
            }
            if term(b, p).op != O_JMP || b.edge_target(term(b, p).a) != h {
                continue;
            }
            let hb = b.blocks[h as usize];
            if hb.len < 4 || hb.len > 20 || (hb.flags & (BLOCK_COLD | BLOCK_EPI)) != 0 {
                continue;
            }
            let th = term(b, h);
            if th.op != O_BR || (th.a & (VPARAM | VFLAG)) != 0 || th.a == VNONE || th.a < hb.start || th.a >= hb.start + hb.len - 1 {
                continue;
            }
            let tb = b.edge_target(th.b);
            let tc = b.edge_target(th.c);
            if tb == h == (tc == h) {
                continue;
            }
            let in_taken = tb == h;
            let (back, exit) = if in_taken {
                (th.b, th.c)
            } else {
                (th.c, th.b)
            };
            let ci = b.insts[th.a as usize];
            if ci.op != O_ICMP {
                continue;
            }
            let ne = in_taken && ci.aux == C_NE || !in_taken && ci.aux == C_EQ;
            let lt_a = in_taken && (ci.aux == C_ULT || ci.aux == C_SLT) || !in_taken && (ci.aux == C_UGE || ci.aux == C_SGE);
            let lt_b = in_taken && (ci.aux == C_UGT || ci.aux == C_SGT) || !in_taken && (ci.aux == C_ULE || ci.aux == C_SLE);
            let (nv, vn, signed) = if ne {
                if (ci.a & (VPARAM | VFLAG)) == 0 && ci.a >= hb.start && ci.a < hb.start + hb.len - 1 && !self.defined_in(
                    ci.b,
                ) {
                    (ci.a, ci.b, false)
                } else if (ci.b & (VPARAM | VFLAG)) == 0 && ci.b >= hb.start && ci.b < hb.start + hb.len - 1 && !self.defined_in(
                    ci.a,
                ) {
                    (ci.b, ci.a, false)
                } else {
                    (VNONE, VNONE, false)
                }
            } else if lt_a {
                (ci.a, ci.b, ci.aux == C_SLT || ci.aux == C_SGE)
            } else if lt_b {
                (ci.b, ci.a, ci.aux == C_SGT || ci.aux == C_SLE)
            } else {
                (VNONE, VNONE, false)
            };
            if nv == VNONE || vn == VNONE || (nv & (VPARAM | VFLAG)) != 0 || nv < hb.start || nv >= hb.start + hb.len - 1 || self.defined_in(
                vn,
            ) {
                continue;
            }
            let si = b.insts[nv as usize];
            if si.op != O_ADD && !(si.op == O_ADDO && (si.aux & OV_SIGNED) == 0) {
                continue;
            }
            let (iv, step_v) = if (si.a & VPARAM) != 0 && (si.a & ~VPARAM) >= hb.param_start && (si.a & ~VPARAM) < hb.param_start + hb.param_len as u32 {
                (si.a, si.b)
            } else if (si.b & VPARAM) != 0 && (si.b & ~VPARAM) >= hb.param_start && (si.b & ~VPARAM) < hb.param_start + hb.param_len as u32 {
                (si.b, si.a)
            } else {
                (VNONE, VNONE)
            };
            if iv == VNONE || !is_const(b, step_v) || raw_const(b, step_v) != 1 {
                continue;
            }
            let qx = (iv & ~VPARAM) - hb.param_start;
            let qt = b.params[(hb.param_start + qx) as usize];
            if !is_int(qt) || qt == T_I128 || b.edge_arg(back, qx) != nv {
                continue;
            }
            // Verify the loop body contains vector operations, no calls/volatiles, and no outside uses of the branch cond.
            let mut has_vec = false;
            let mut has_store = false;
            let mut bad = false;
            for i in hb.start..hb.start + hb.len - 1 {
                let t = b.insts[i as usize];
                if t.op == O_CALL || t.op == O_CALLIND || t.op == O_ASM || (t.op == O_LOAD || t.op == O_STORE) && (t.aux & MEM_VOLATILE) != 0 {
                    bad = true;
                    break;
                }
                if t.op == O_STORE {
                    has_store = true;
                    if is_vec(b.type_of(t.b)) {
                        has_vec = true;
                    }
                } else if is_vec(t.ty) {
                    has_vec = true;
                }
                if i != th.a {
                    self.outside_uses(b, t);
                    if self.uses.contains(&th.a) {
                        bad = true;
                        break;
                    }
                }
            }
            if bad || !has_vec {
                continue;
            }
            for blk in 0..b.blocks.len() as u32 {
                if blk == h {
                    continue;
                }
                let bk = b.blocks[blk as usize];
                for i in bk.start..bk.start + bk.len {
                    self.outside_uses(b, b.insts[i as usize]);
                    for q in 0..self.uses.len() {
                        let v = self.uses[q];
                        if v != VNONE && self.defined_in(v) {
                            bad = true;
                            break;
                        }
                    }
                    if bad {
                        break;
                    }
                }
                if bad {
                    break;
                }
            }
            if bad {
                continue;
            }
            let n = hb.len - 2;
            let mut k: u32 = 4;
            while k > 1 && k * n > budget {
                k /= 2;
            }
            if k == 1 {
                continue;
            }
            let mut pack_ld = NONE;
            let mut pack_vty: u8 = T_NONE;
            let mut pack_lanes: u32 = 0;
            if pack_splat_loads && !has_store {
                for i in hb.start..hb.start + hb.len - 1 {
                    let t = b.insts[i as usize];
                    if t.op != O_LOAD || t.ty != T_F32 && t.ty != T_F64 {
                        continue;
                    }
                    let lanes = if t.ty == T_F32 {
                        4u32
                    } else {
                        2u32
                    };
                    if k < lanes || k % lanes != 0 {
                        continue;
                    }
                    let vty = vec_type(t.ty, lanes);
                    if (t.a & (VPARAM | VFLAG)) != 0 || t.a < hb.start || t.a >= hb.start + hb.len - 1 {
                        continue;
                    }
                    let ad = b.insts[t.a as usize];
                    let sz = type_bytes(t.ty, ptr);
                    if ad.op != O_PTRADD || self.defined_in(ad.a) || ad.b != iv || scale_of(ad) != sz {
                        continue;
                    }
                    let mut splat_only = false;
                    let mut bad_use = false;
                    for j in hb.start..hb.start + hb.len {
                        let u = b.insts[j as usize];
                        self.outside_uses(b, u);
                        if self.uses.contains(&i) {
                            if j < hb.start + hb.len - 1 && u.op == O_SPLAT && u.ty == vty && u.a == i {
                                splat_only = true;
                            } else {
                                bad_use = true;
                                break;
                            }
                        }
                    }
                    if splat_only && !bad_use {
                        pack_ld = i;
                        pack_vty = vty;
                        pack_lanes = lanes;
                        break;
                    }
                }
            }
            let l0 = b.locs[hb.start as usize];
            let np = hb.param_len as u32;
            let ex_blk = b.edge_target(exit);
            let ex_na = b.edge_nargs(exit);
            let g = b.blocks.len() as u32;
            let ul = g + 1;
            let ep = g + 2;
            let sp = g + 3;
            let gps = self.vblock_params(b, h);
            let gstart = b.insts.len() as u32;
            let i0 = VPARAM | gps + qx;
            let lt = self.vi(
                b,
                Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(signed, C_SLT, C_ULT), a: i0, b: vn, c: 0 },
                l0,
            );
            let its = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: vn, b: i0, c: 0 }, l0);
            let z = self.vconst(b, qt, 0, l0);
            let trips = self.vi(b, Inst { op: O_SELECT, ty: qt, aux: 0, a: lt, b: its, c: z }, l0);
            let mk = self.vconst(b, qt, ~((k - 1) as u64) & mask_of(type_bits(qt, ptr)), l0);
            let cnt = self.vi(b, Inst { op: O_AND, ty: qt, aux: 0, a: trips, b: mk, c: 0 }, l0);
            let ok = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: cnt, b: z, c: 0 }, l0);
            let iend = self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: i0, b: cnt, c: 0 }, l0);
            self.args.truncate(0);
            for q in 0..np {
                self.args.push(VPARAM | gps + q);
            }
            let to_ul = b.edge(ul, &self.args);
            let to_sp = b.edge(sp, &self.args);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: ok, b: to_ul, c: to_sp }, l0);
            self.vblock(b, g, gstart, gps, hb.param_len, hb.flags, p);
            let lps = self.vblock_params(b, h);
            self.ucur.truncate(0);
            for q in 0..np {
                self.ucur.push(VPARAM | lps + q);
            }
            let lstart = b.insts.len() as u32;
            fill(&mut self.vmap, np as usize, VNONE);
            fill(&mut self.imap, b.insts.len(), NONE);
            self.pmap.truncate(0);
            self.jargs.truncate(0);
            let mut pack_vec = VNONE;
            for j in 0..k {
                for q in 0..np {
                    self.vmap[q as usize] = self.ucur[q as usize];
                }
                for i in hb.start..hb.start + hb.len - 1 {
                    if i == th.a {
                        continue;
                    }
                    if i == pack_ld {
                        let ld = b.insts[i as usize];
                        let lane = j % pack_lanes;
                        if lane == 0 {
                            let vld = Inst {
                                op: O_LOAD,
                                ty: pack_vty,
                                aux: ld.aux,
                                a: self.um(b, h, ld.a),
                                b: VNONE,
                                c: ld.c,
                            };
                            pack_vec = b.push_at(vld, i);
                        }
                        self.imap[i as usize] = b.push_at(
                            Inst { op: O_VEXTRACT, ty: ld.ty, aux: lane as u16, a: pack_vec, b: VNONE, c: VNONE },
                            i,
                        );
                        continue;
                    }
                    self.imap[i as usize] = self.copy_unrolled(b, i, h);
                }
                if j + 1 == k {
                    for q in 0..ex_na {
                        self.jargs.push(self.um(b, h, b.edge_arg(exit, q)));
                    }
                }
                self.args.truncate(0);
                for q in 0..np {
                    self.args.push(self.um(b, h, b.edge_arg(back, q)));
                }
                for q in 0..np {
                    self.ucur[q as usize] = self.args[q as usize];
                }
            }
            let more = self.vi(
                b,
                Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: self.ucur[qx as usize], b: iend, c: 0 },
                l0,
            );
            let ul_back = b.edge(ul, &self.ucur);
            let none: []Value = [];
            let to_ep = b.edge(ep, none);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: more, b: ul_back, c: to_ep }, l0);
            self.vblock(b, ul, lstart, lps, hb.param_len, hb.flags | BLOCK_NOVEC, g);
            let estart = b.insts.len() as u32;
            let rem = self.vi(
                b,
                Inst {
                    op: O_ICMP,
                    ty: T_I8,
                    aux: ast::pick(signed, C_SLT, C_ULT),
                    a: self.ucur[qx as usize],
                    b: vn,
                    c: 0,
                },
                l0,
            );
            let ep_to_sp = b.edge(sp, &self.ucur);
            let ep_to_ex = b.edge(ex_blk, &self.jargs);
            let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: rem, b: ep_to_sp, c: ep_to_ex }, l0);
            self.vblock(b, ep, estart, b.params.len() as u32, 0, hb.flags, ul);
            self.unroll_exit(b, h, p, sp, g);
            nt += 1;
        }
        return nt != 0;
    }

    // Computes a safe unroll-and-jam factor (0 if illegal/unprofitable) for an outer/inner counted
    // 2-loop nest `(ho, h)`. Verifies single-entry/exit structure, pure pre/post chains around `h`,
    // no cross-iteration alias hazard on jammed stores, and total instruction size within `budget`.
    pub(module) fn jam_factor(
        self: &mut Self,
        b: &Body,
        inner: []u32,
        lparent: []u32,
        preh: []u32,
        h: u32,
        u: u32,
        cl: Classes,
        budget: u32,
    ) u32 {
        if !self.counted(b, h, u) || self.vne || self.vrev || self.vexit {
            return 0;
        }
        let iv = self.viv;
        let n2 = self.vn;
        let ib = b.blocks[h as usize];
        let ivx = (iv & ~VPARAM) - ib.param_start;
        if !self.steps_by_one(b, h, u, iv, ivx) {
            return 0;
        }
        let ho = lparent[h as usize];
        if ho == NONE || preh[ho as usize] == NONE || term(b, ho).op != O_BR {
            return 0;
        }
        let to = term(b, ho);
        let th = term(b, h);
        let ex = ast::pick(b.edge_target(th.b) == u, th.c, th.b);
        let a = if b.edge_target(to.b) as usize < inner.len() && inner[b.edge_target(to.b) as usize] == ho {
            b.edge_target(to.b)
        } else {
            b.edge_target(to.c)
        };
        self.jblk.truncate(0);
        if !self.jam_chain(b, a, h) {
            return 0;
        }
        self.jna = self.jblk.len() as u32;
        if !self.jam_chain(b, b.edge_target(ex), ho) {
            return 0;
        }
        let nb = b.blocks.len();
        let mut others: u32 = 0;
        for k in 0..inner.len().min(nb) {
            others += (inner[k] == ho) as u32;
        }
        let mut listed: u32 = 1;
        for x in 0..self.jblk.len() {
            let k = self.jblk[x] as usize;
            if k < inner.len() {
                if inner[k] != ho {
                    return 0;
                }
                listed += 1;
            }
        }
        if others != listed || self.preds(b, h) != 2 {
            return 0;
        }
        for k in 0..nb {
            self.inl[k] = false;
        }
        self.lblocks.truncate(0);
        self.lblocks.push(ho);
        self.lblocks.push(h);
        self.lblocks.push(u);
        for x in 0..self.jblk.len() {
            self.lblocks.push(self.jblk[x]);
        }
        for x in 0..self.lblocks.len() {
            self.inl[self.lblocks[x] as usize] = true;
        }
        let hb = b.blocks[ho as usize];
        let nj = self.jblk.len();
        let na = self.jna as usize;
        let lc = self.jblk[nj - 1];
        if !self.counted_by(b, ho, a, lc) || self.vne || self.vrev || self.vexit || !self.steps_by_one(
            b,
            ho,
            lc,
            self.viv,
            (self.viv & ~VPARAM) - hb.param_start,
        ) || self.defined_in(n2) || self.defined_in(b.edge_arg(term(b, self.jblk[na - 1]).a, ivx)) {
            return 0;
        }
        let mut size: u32 = 0;
        for x in 0..nj + 1 {
            let k = if x == nj {
                u
            } else {
                self.jblk[x]
            };
            let late = x >= na && x < nj;
            let bk = b.blocks[k as usize];
            size += bk.len - 1;
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                let mem = (t.op == O_LOAD || t.op == O_STORE && late) && (t.aux & MEM_VOLATILE) == 0;
                if i + 1 < bk.start + bk.len && !mem && !cf_pure(b, t) {
                    return 0;
                }
                if late {
                    continue;
                }
                self.outside_uses(b, t);
                for q in 0..self.uses.len() {
                    let v = self.uses[q];
                    if v != VNONE && (v & VPARAM) != 0 && v != self.viv && self.powner[(v & ~VPARAM) as usize] == ho {
                        return 0;
                    }
                }
            }
        }
        let mut sz: u32 = 0;
        for x in na..nj {
            let cb = b.blocks[self.jblk[x] as usize];
            for i in cb.start..cb.start + cb.len - 1 {
                let s = b.insts[i as usize];
                if s.op != O_STORE {
                    continue;
                }
                for y in 0..na + 1 {
                    let k = if y == na {
                        u
                    } else {
                        self.jblk[y]
                    };
                    let bk = b.blocks[k as usize];
                    for j in bk.start..bk.start + bk.len - 1 {
                        if b.insts[j as usize].op == O_LOAD && !self.apart(cl, i, j) {
                            return 0;
                        }
                    }
                }
                if (s.a & (VPARAM | VFLAG)) != 0 || !self.defined_in(s.b) {
                    continue;
                }
                let st = b.type_of(s.b);
                let ad = b.insts[s.a as usize];
                let n = type_bytes(st, 8);
                if !is_vec(st) && st != T_I128 && (n == 4 || n == 8) && ad.op == O_PTRADD && ad.b == self.viv && scale_of(
                    ad,
                ) == n && !self.defined_in(ad.a) {
                    sz = n;
                }
            }
        }
        if sz == 0 {
            return 0;
        }
        let vw = self.vmax.max(VBYTES).min(64);
        let base = vw / sz;
        let mut fp_red = false;
        if ib.param_len == 2 && (self.vhomes == 0 || self.vhomes >= 8) {
            let q_acc = 1 - ivx;
            let acc_ty = b.params[(ib.param_start + q_acc) as usize];
            let te = term(b, u).a;
            let nx = b.edge_arg(te, q_acc);
            if is_float(acc_ty) && type_bytes(acc_ty, 8) == sz && (nx & (VPARAM | VFLAG)) == 0 && nx != VNONE {
                let op = b.insts[nx as usize].op;
                fp_red = op == O_FADD || op == O_FSUB || op == O_FMA;
            }
        }
        let lim = budget + ast::pick(fp_red && budget >= 128, budget / 2, 0u32);
        let k = if fp_red && 2 * base <= 16 && 2 * base * size <= lim {
            2 * base
        } else if base * size <= lim {
            base
        } else if VBYTES / sz * size <= budget {
            VBYTES / sz
        } else {
            0u32
        };
        if k == 0 {
            return 0;
        }
        self.jb = [ho, preh[ho as usize], h, u];
        self.jiv = iv;
        return k;
    }

    pub(module) fn jam_chain(self: &mut Self, b: &Body, k0: u32, end: u32) bool {
        let mut k = k0;
        for _ in 0..JAM_CHAIN {
            let t = term(b, k);
            if k == end || t.op != O_JMP || self.preds(b, k) != 1 {
                return false;
            }
            self.jblk.push(k);
            if b.edge_target(t.a) == end {
                return true;
            }
            k = b.edge_target(t.a);
        }
        return false;
    }

    pub(module) fn preds(self: &mut Self, b: &Body, k: u32) u32 {
        let mut n: u32 = 0;
        for j in 0..b.blocks.len() {
            b.succ_edges(term(b, j as u32), &mut self.edges);
            for e in 0..self.edges.len() {
                n += (b.edge_target(self.edges[e]) == k) as u32;
            }
        }
        return n;
    }

    pub(module) fn jam(self: &mut Self, b: &mut Body, k: u32) {
        let ho = self.jb[0];
        let p = self.jb[1];
        let h = self.jb[2];
        let u = self.jb[3];
        let na = self.jna as usize;
        let nj = self.jblk.len();
        let hb = b.blocks[ho as usize];
        let ib = b.blocks[h as usize];
        let ub = b.blocks[u as usize];
        let l0 = b.locs[hb.start as usize];
        let qx = (self.viv & ~VPARAM) - hb.param_start;
        let qt = b.params[(self.viv & ~VPARAM) as usize];
        let np = hb.param_len as u32;
        let ni = ib.param_len as u32;
        let ivx = (self.jiv & ~VPARAM) - ib.param_start;
        let th = term(b, h);
        let ex = ast::pick(b.edge_target(th.b) == u, th.c, th.b);
        let g = b.blocks.len() as u32;
        let ua = g + 1;
        let fh = g + 2;
        let fb = g + 3;
        let fc = g + 4;
        let sp = g + 5;
        fill(&mut self.imap, b.insts.len(), NONE);
        fill(&mut self.pmap, b.params.len(), NONE);
        let iend = self.unroll_guard(b, ho, p, self.jblk[nj - 1], k, false, ua, sp);
        let lps = self.vblock_params(b, ho);
        let ustart = b.insts.len() as u32;
        self.vmap.truncate(0);
        for q in 0..np {
            self.vmap.push(VPARAM | lps + q);
        }
        self.jq.truncate(0);
        self.jcopy.truncate(0);
        self.args.truncate(0);
        let q0 = VPARAM | lps + qx;
        for j in 0..k {
            let qj = if j == 0 {
                q0
            } else {
                let cj = self.vconst(b, qt, j, l0);
                self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: q0, b: cj, c: 0 }, l0)
            };
            self.jq.push(qj);
            self.vmap[qx as usize] = qj;
            self.jam_blocks(b, ho, 0, na, NONE, true);
            let te = term(b, self.jblk[na - 1]).a;
            for x in 0..ni {
                self.args.push(self.um(b, ho, b.edge_arg(te, x)));
            }
        }
        let to_fh = b.edge(fh, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_fh, b: 0, c: 0 }, l0);
        self.vblock(b, ua, ustart, lps, hb.param_len, hb.flags, g);
        let fps = b.params.len() as u32;
        for _ in 0..k {
            for x in 0..ni {
                let pt = b.params[(ib.param_start + x) as usize];
                b.params.push(pt);
            }
        }
        self.jam_params(b, h, fps, ni, ivx, 0);
        let fstart = b.insts.len() as u32;
        let cv = self.copy_unrolled(b, ib.start, ho);
        self.imap[ib.start as usize] = cv;
        self.args.truncate(0);
        let to_fb = b.edge(fb, &self.args);
        let to_fc = b.edge(fc, &self.args);
        let (eb, ec) = if b.edge_target(th.b) == u {
            (to_fb, to_fc)
        } else {
            (to_fc, to_fb)
        };
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: cv, b: eb, c: ec }, l0);
        self.vblock(b, fh, fstart, fps, (k * ni) as u16, ib.flags & ~BLOCK_EPI | BLOCK_NOVEC, g);
        let bstart = b.insts.len() as u32;
        self.jargs.truncate(0);
        for j in 0..k {
            self.jam_copy(b, j, k, h, fps, ni, ivx);
            self.vmap[qx as usize] = self.jq[j as usize];
            for i in ub.start..ub.start + ub.len - 1 {
                self.imap[i as usize] = self.copy_unrolled(b, i, ho);
            }
            let te = term(b, u).a;
            for x in 0..ni {
                self.jargs.push(self.um(b, ho, b.edge_arg(te, x)));
            }
        }
        for j in 1..k {
            self.jargs[(j * ni + ivx) as usize] = self.jargs[ivx as usize];
        }
        let back = b.edge(fh, &self.jargs);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: back, b: 0, c: 0 }, l0);
        self.vblock(b, fb, bstart, b.params.len() as u32, 0, ub.flags, g);
        let cstart = b.insts.len() as u32;
        for q in 0..np {
            self.vmap[q as usize] = VPARAM | lps + q;
        }
        for j in 0..k {
            self.jam_copy(b, j, k, h, fps, ni, ivx);
            self.jam_blocks(b, ho, na, nj, ex, false);
            let te = term(b, self.jblk[nj - 1]).a;
            self.args.truncate(0);
            for q in 0..np {
                self.args.push(self.um(b, ho, b.edge_arg(te, q)));
            }
            for q in 0..np {
                self.vmap[q as usize] = self.args[q as usize];
            }
        }
        let more = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_NE, a: self.vmap[qx as usize], b: iend, c: 0 }, l0);
        let again = b.edge(ua, &self.args);
        let out = b.edge(sp, &self.args);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: more, b: again, c: out }, l0);
        self.vblock(b, fc, cstart, b.params.len() as u32, 0, b.blocks[self.jblk[nj - 1] as usize].flags, g);
        self.unroll_exit(b, ho, p, sp, g);
    }

    fn jam_blocks(self: &mut Self, b: &mut Body, ho: u32, from: usize, to: usize, e: u32, keep: bool) {
        let mut pe = e;
        for x in from..to {
            let k = self.jblk[x];
            let bk = b.blocks[k as usize];
            for q in 0..bk.param_len as u32 {
                let v = self.um(b, ho, b.edge_arg(pe, q));
                self.pmap[(bk.param_start + q) as usize] = v;
                if keep {
                    self.jcopy.push(v);
                }
            }
            for i in bk.start..bk.start + bk.len - 1 {
                let v = self.copy_unrolled(b, i, ho);
                self.imap[i as usize] = v;
                if keep {
                    self.jcopy.push(v);
                }
            }
            pe = term(b, k).a;
        }
    }

    const fn jam_copy(self: &mut Self, b: &Body, j: u32, k: u32, h: u32, fps: u32, ni: u32, ivx: u32) {
        self.jam_params(b, h, fps, ni, ivx, j);
        let mut s = j as usize * self.jcopy.len() / k as usize;
        for x in 0..self.jna as usize {
            let bk = b.blocks[self.jblk[x] as usize];
            for q in 0..bk.param_len as u32 {
                self.pmap[(bk.param_start + q) as usize] = self.jcopy[s];
                s += 1;
            }
            for i in bk.start..bk.start + bk.len - 1 {
                self.imap[i as usize] = self.jcopy[s];
                s += 1;
            }
        }
    }

    const fn jam_params(self: &mut Self, b: &Body, h: u32, fps: u32, ni: u32, ivx: u32, j: u32) {
        let ps = b.blocks[h as usize].param_start;
        for x in 0..ni {
            self.pmap[(ps + x) as usize] = VPARAM | fps + if x == ivx {
                0u32
            } else {
                j * ni
            } + x;
        }
    }

    pub(module) const fn um(self: &Self, b: &Body, h: u32, v: Value) Value {
        let hb = b.blocks[h as usize];
        if v != VNONE && (v & VPARAM) != 0 {
            let x = v & ~VPARAM;
            if x >= hb.param_start && x < hb.param_start + hb.param_len as u32 {
                return self.vmap[(x - hb.param_start) as usize];
            }
        }
        return self.lin_map(v);
    }

    pub(module) fn unrolled(self: &Self, b: &mut Body, t0: Inst, h: u32) Inst {
        let mut t = t0;
        let f = op_form(t.op);
        if lv::operand_a(f) {
            t.a = self.um(b, h, t.a);
        }
        if lv::operand_b(f) {
            t.b = self.um(b, h, t.b);
        }
        if lv::operand_c(f) {
            t.c = self.um(b, h, t.c);
        }
        if f == F_VOP {
            let at = b.pool.len() as u32;
            for q in 0..t.b {
                let v = self.um(b, h, b.pool[(t.a + q) as usize]);
                b.pool.push(v);
            }
            t.a = at;
        }
        return t;
    }

    fn lane_count(self: &mut Self, b: &Body, u: u32, pv: Value, nx: Value, ms: &mut Vector<Value>) (u8, bool) {
        let ct = b.params[(pv & ~VPARAM) as usize];
        if !is_int(ct) || ct == T_I128 || !self.in_body(b, u, nx) {
            return (0u8, false);
        }
        let t = b.insts[nx as usize];
        if (t.op != O_ADD || t.a != pv && t.b != pv) && (t.op != O_SUB || t.a != pv) {
            return (0u8, false);
        }
        let mut chain: [Value; 7] = [VNONE; 7];
        let mut n: usize = 0;
        let mut v = ast::pick(t.a == pv, t.b, t.a);
        let mut negs: u32 = (t.op == O_SUB) as u32;
        let mut zext: [bool; 2] = [false, false];
        for _ in 0..6 {
            if !self.in_body(b, u, v) {
                break;
            }
            let x = b.insts[v as usize];
            if is_vec(x.ty) || x.op != O_NEG && x.op != O_SEXT && x.op != O_ZEXT && x.op != O_TRUNC {
                break;
            }
            chain[n] = v;
            n += 1;
            negs += (x.op == O_NEG) as u32;
            if x.op == O_ZEXT {
                zext[(negs & 1) as usize] = true;
            }
            v = x.a;
        }
        if !self.in_body(b, u, v) {
            return (0u8, false);
        }
        let r = b.insts[v as usize];
        if r.op != O_VOP || r.b != 1 || (r.aux & VOP_CODE) as u32 != core::OP_SIMD + core::SIMD_REDUCE_ADD as u32 || zext[(negs & 1) as usize] {
            return (0u8, false);
        }
        chain[n] = v;
        n += 1;
        let top = b.pool[r.a as usize];
        let vt = b.type_of(top);
        let nb = type_bytes(vt, 8);
        if !is_int(lane_type(vt)) || nb < VBYTES || nb > self.vmax || self.reads(b, u, pv) != 1 || self.reads(b, u, nx) != 1 {
            return (0u8, false);
        }
        for j in 0..n {
            if self.reads(b, u, chain[j]) != 1 {
                return (0u8, false);
            }
        }
        let at = ms.len();
        ms.push(top);
        let mut j = at;
        while j < ms.len() {
            let m = ms[j];
            if (ms.len() - at) as u32 * lanes(vt) > 127 {
                return (0u8, false);
            }
            if self.in_body(b, u, m) && b.insts[m as usize].op == O_ADD && self.reads(b, u, m) == 1 {
                ms[j] = b.insts[m as usize].a;
                ms.push(b.insts[m as usize].b);
            } else if lane_mask(b, m, 4) {
                j += 1;
            } else {
                return (0u8, false);
            }
        }
        return (vt, (negs & 1) == 0);
    }

    fn lanes_wide(self: &mut Self, b: &mut Body, s: Value, v: Value, l: u32) Value {
        let st = b.type_of(s);
        let mut t = b.type_of(v);
        if (self.vsumw & sumw_bit(type_bytes(lane_type(t), 8), 8)) != 0 {
            return self.vi(b, Inst { op: O_VSUMW, ty: st, aux: 0, a: s, b: v, c: VNONE }, l);
        }
        let mut x = v;
        while t != st {
            let z = self.vsplat_const(b, t, 0, l);
            let lo = self.vi(b, Inst { op: O_VZIPLO, ty: t, aux: 0, a: x, b: z, c: VNONE }, l);
            let hi = self.vi(b, Inst { op: O_VZIPHI, ty: t, aux: 0, a: x, b: z, c: VNONE }, l);
            t = vec_type(int_type(2 * type_bytes(lane_type(t), 8)), lanes(t) / 2);
            let wl = self.vi(b, Inst { op: O_BITCAST, ty: t, aux: 0, a: lo, b: VNONE, c: VNONE }, l);
            let wh = self.vi(b, Inst { op: O_BITCAST, ty: t, aux: 0, a: hi, b: VNONE, c: VNONE }, l);
            x = self.vi(b, Inst { op: O_ADD, ty: t, aux: 0, a: wl, b: wh, c: 0 }, l);
        }
        return self.vi(b, Inst { op: O_ADD, ty: st, aux: 0, a: s, b: x, c: 0 }, l);
    }

    fn lanes_sum(self: &mut Self, b: &mut Body, c: Value, acc: Value, n: u32, minus: bool, l: u32) Value {
        let ct = b.type_of(c);
        let vt = b.type_of(acc);
        let vb = type_bytes(vt, 8);
        let wrap = type_bits(lane_type(vt), 8) >= type_bits(ct, 8);
        let by8 = !wrap && vb >= VBYTES && vb <= self.vmax;
        let pack8 = !wrap && !by8 && vb == 8 && lane_type(vt) == T_I8 && (self.vsumw & sumw_bit(1, 8)) != 0;
        let st = if wrap {
            vt
        } else if by8 {
            vec_type(T_I64, vb / 8)
        } else if pack8 {
            vec_type(T_I64, 2)
        } else {
            vec_type(ct, lanes(vt))
        };
        self.wide = self.wide || type_bytes(st, 8) > self.vmax;
        let mut s = VNONE;
        if by8 || pack8 {
            s = self.vsplat_const(b, st, 0, l);
        }
        if pack8 {
            let z8 = self.vsplat_const(b, vt, 0, l);
            let bt16 = vec_type(T_I8, 16);
            let cc = (core::OP_SIMD + core::SIMD_CONCAT as u32) as u16;
            let mut j: u32 = 0;
            while j < n {
                let x0 = self.vi(b, Inst { op: O_NEG, ty: vt, aux: 0, a: acc + j, b: VNONE, c: VNONE }, l);
                let x1 = if j + 1 < n {
                    self.vi(b, Inst { op: O_NEG, ty: vt, aux: 0, a: acc + j + 1, b: VNONE, c: VNONE }, l)
                } else {
                    z8
                };
                let ops = [x0, x1];
                let at2 = b.pool_list(ops[0..2]);
                let p16 = self.vi(b, Inst { op: O_VOP, ty: bt16, aux: cc, a: at2, b: 2, c: VNONE }, l);
                s = self.vi(b, Inst { op: O_VSUMW, ty: st, aux: 0, a: s, b: p16, c: VNONE }, l);
                j += 2;
            }
        } else {
            for j in 0..n {
                let mut x = acc + j;
                if !wrap {
                    x = self.vi(b, Inst { op: O_NEG, ty: vt, aux: 0, a: x, b: VNONE, c: VNONE }, l);
                }
                if by8 {
                    s = self.lanes_wide(b, s, x, l);
                    continue;
                }
                if !wrap {
                    x = self.vconv(b, Inst { op: O_ZEXT, ty: st, aux: 0, a: x, b: VNONE, c: VNONE }, l);
                }
                s = if s == VNONE {
                    x
                } else {
                    self.vi(b, Inst { op: O_ADD, ty: st, aux: 0, a: s, b: x, c: 0 }, l)
                };
            }
        }
        let one = [s];
        let pl = b.pool_list(one[0..1]);
        let code = (core::OP_SIMD + core::SIMD_REDUCE_ADD as u32) as u16;
        let mut x = self.vi(b, Inst { op: O_VOP, ty: lane_type(st), aux: code, a: pl, b: 1, c: VNONE }, l);
        if lane_type(st) != ct {
            x = self.vi(b, Inst { op: O_TRUNC, ty: ct, aux: 0, a: x, b: VNONE, c: VNONE }, l);
        }
        return self.vi(b, Inst { op: ast::pick(wrap == minus, O_ADD, O_SUB), ty: ct, aux: 0, a: c, b: x, c: 0 }, l);
    }

    fn lanes_sum_half16(self: &mut Self, b: &mut Body, c: Value, lo_acc: Value, hi_acc: Value, n: u32, l: u32) Value {
        let vt = b.type_of(lo_acc);
        let vb = type_bytes(vt, 8);
        let st = vec_type(T_I64, vb / 8);
        let mut s_lo = self.vsplat_const(b, st, 0u64, l);
        let mut s_hi = self.vsplat_const(b, st, 0u64, l);
        for j in 0..n {
            s_lo = self.lanes_wide(b, s_lo, lo_acc + j, l);
            s_hi = self.lanes_wide(b, s_hi, hi_acc + j, l);
        }
        let code = (core::OP_SIMD + core::SIMD_REDUCE_ADD as u32) as u16;
        let one_lo = [s_lo];
        let pl_lo = b.pool_list(one_lo[0..1]);
        let red_lo = self.vi(b, Inst { op: O_VOP, ty: T_I64, aux: code, a: pl_lo, b: 1, c: VNONE }, l);
        let one_hi = [s_hi];
        let pl_hi = b.pool_list(one_hi[0..1]);
        let red_hi = self.vi(b, Inst { op: O_VOP, ty: T_I64, aux: code, a: pl_hi, b: 1, c: VNONE }, l);
        let sh = self.vconst(b, T_I64, 16u64, l);
        let hi_shifted = self.vi(b, Inst { op: O_SHL, ty: T_I64, aux: 0, a: red_hi, b: sh, c: 0 }, l);
        let tot = self.vi(b, Inst { op: O_ADD, ty: T_I64, aux: 0, a: red_lo, b: hi_shifted, c: 0 }, l);
        return self.vi(b, Inst { op: O_ADD, ty: T_I64, aux: 0, a: c, b: tot, c: 0 }, l);
    }

    fn at_most(self: &mut Self, b: &mut Body, v: Value, k: u64, l: u32) Value {
        let ty = b.type_of(v);
        let kv = self.vconst(b, ty, k, l);
        let less = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: C_ULT, a: v, b: kv, c: 0 }, l);
        return self.vi(b, Inst { op: O_SELECT, ty: ty, aux: 0, a: less, b: v, c: kv }, l);
    }

    // Vectorizes loops that accumulate lane-mask population counts (e.g., summing boolean comparisons)
    // using narrow vector lane accumulators flushed into the wide scalar accumulator every `cap` steps
    // to prevent lane overflow. Preserves exact trip-count remainder handling in the scalar epilogue.
    pub(module) fn count_lanes(self: &mut Self, b: &mut Body, ptr: u32, h: u32, p: u32, u: u32) bool {
        if !self.counted(b, h, u) || self.vexit || self.vrev {
            return false;
        }
        let hb = b.blocks[h as usize];
        let ub = b.blocks[u as usize];
        let np = hb.param_len as u32;
        let te = term(b, u).a;
        let mut ms = Vector::<Value>::new();
        let mut sums = Vector::<(u32, u32, u8, bool)>::new();
        for q in 0..np {
            let pv = VPARAM | hb.param_start + q;
            let at = ms.len();
            let (vt, minus) = if pv == self.viv {
                (0u8, false)
            } else {
                self.lane_count(b, u, pv, b.edge_arg(te, q), &mut ms)
            };
            if vt == 0 {
                ms.truncate(at);
            } else {
                sums.push((q, at as u32, vt, minus));
            }
        }
        if sums.len() == 0 {
            return false;
        }
        let qx = (self.viv & ~VPARAM) - hb.param_start;
        let qt = b.params[(self.viv & ~VPARAM) as usize];
        let step = self.step_of(b, h, u, self.viv, qx);
        if !step.is_power_of_two() || self.vaccs != 0 && ms.len() as u32 > self.vaccs || self.reads(b, u, term(b, h).a) != 0 {
            return false;
        }
        let mut cap: u64 = 0;
        for r in 0..sums.len() {
            let (q, _, vt, _) = sums[r];
            cap = lane_cap(cap, vt, b.params[(hb.param_start + q) as usize]);
        }
        let top = mask_of(type_bits(qt, ptr));
        if cap >= top / step || !self.vsigned && top_of(b, self.vn, type_bits(qt, ptr), 4) <= cap * step {
            cap = 0;
        }
        let init = b.edge_arg(term(b, p).a, qx);
        let whole = step == 1 || mult_of(b, init, step, MULT_DEPTH) && mult_of(b, self.vn, step, MULT_DEPTH);
        let l0 = b.locs[hb.start as usize];
        let cond = ast::pick(self.vsigned, C_SLT, C_ULT);
        let g = b.blocks.len() as u32;
        let ip = g + 1;
        let ih = g + 2;
        let ib = g + 3;
        let fl = g + 4;
        let sp = g + 5;
        let gps = self.vblock_params(b, h);
        let gstart = b.insts.len() as u32;
        let i0 = VPARAM | gps + qx;
        let lt = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: cond, a: i0, b: self.vn, c: 0 }, l0);
        let d = self.vi(b, Inst { op: O_SUB, ty: qt, aux: 0, a: self.vn, b: i0, c: 0 }, l0);
        let z = self.vconst(b, qt, 0, l0);
        let mut trips = self.vi(b, Inst { op: O_SELECT, ty: qt, aux: 0, a: lt, b: d, c: z }, l0);
        if cap != 0 {
            trips = self.at_most(b, trips, cap * step, l0);
        }
        let mk = self.vconst(b, qt, ~(step - 1) & top, l0);
        let cnt = self.vi(b, Inst { op: O_AND, ty: qt, aux: 0, a: trips, b: mk, c: 0 }, l0);
        let iend = self.vi(b, Inst { op: O_ADD, ty: qt, aux: 0, a: i0, b: cnt, c: 0 }, l0);
        let ok = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: cond, a: i0, b: iend, c: 0 }, l0);
        self.args.truncate(0);
        for q in 0..np {
            self.args.push(VPARAM | gps + q);
        }
        let none: []Value = [];
        let to_ip = b.edge(ip, none);
        let to_sp = b.edge(sp, &self.args);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: ok, b: to_ip, c: to_sp }, l0);
        self.vblock(b, g, gstart, gps, hb.param_len, hb.flags, p);
        let pstart = b.insts.len() as u32;
        let ips = b.params.len() as u32;
        let mut nk: u32 = 0;
        let mut si: usize = 0;
        self.vmap.truncate(0);
        self.args.truncate(0);
        for q in 0..np {
            if si < sums.len() && sums[si].0 == q {
                self.vmap.push(VPARAM | gps + q);
                si += 1;
            } else {
                self.vmap.push(VPARAM | ips + nk);
                self.args.push(VPARAM | gps + q);
                nk += 1;
            }
        }
        for j in 0..ms.len() {
            let vt = b.type_of(ms[j]);
            self.args.push(self.vsplat_const(b, vt, 0, l0));
        }
        let to_ih = b.edge(ih, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: to_ih, b: 0, c: 0 }, l0);
        self.vblock(b, ip, pstart, ips, 0, hb.flags, g);
        for q in 0..np {
            if (self.vmap[q as usize] & ~VPARAM) >= ips {
                let pt = b.params[(hb.param_start + q) as usize];
                b.params.push(pt);
            }
        }
        for j in 0..ms.len() {
            let vt = b.type_of(ms[j]);
            b.params.push(vt);
        }
        let istart = b.insts.len() as u32;
        let more = self.vi(b, Inst { op: O_ICMP, ty: T_I8, aux: cond, a: self.vmap[qx as usize], b: iend, c: 0 }, l0);
        let to_ib = b.edge(ib, none);
        let to_fl = b.edge(fl, none);
        let _ = self.vi(b, Inst { op: O_BR, ty: T_NONE, aux: 0, a: more, b: to_ib, c: to_fl }, l0);
        self.vblock(b, ih, istart, ips, (nk + ms.len() as u32) as u16, hb.flags, ip);
        let bstart = b.insts.len() as u32;
        fill(&mut self.imap, b.insts.len(), NONE);
        self.pmap.truncate(0);
        for i in ub.start..ub.start + ub.len - 1 {
            self.imap[i as usize] = self.copy_unrolled(b, i, h);
        }
        self.args.truncate(0);
        for q in 0..np {
            if (self.vmap[q as usize] & ~VPARAM) >= ips {
                self.args.push(self.um(b, h, b.edge_arg(te, q)));
            }
        }
        for j in 0..ms.len() {
            let m = self.um(b, h, ms[j]);
            let vt = b.type_of(m);
            let acc = VPARAM | ips + nk + j as u32;
            self.args.push(self.vi(b, Inst { op: O_ADD, ty: vt, aux: 0, a: acc, b: m, c: 0 }, l0));
        }
        let back = b.edge(ih, &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: back, b: 0, c: 0 }, l0);
        self.vblock(b, ib, bstart, b.params.len() as u32, 0, ub.flags, ih);
        let fstart = b.insts.len() as u32;
        self.args.truncate(0);
        si = 0;
        for q in 0..np {
            if si == sums.len() || sums[si].0 != q {
                self.args.push(self.vmap[q as usize]);
                continue;
            }
            let (_, at, _, minus) = sums[si];
            let end = if si + 1 < sums.len() {
                sums[si + 1].1
            } else {
                ms.len() as u32
            };
            si += 1;
            self.args.push(self.lanes_sum(b, VPARAM | gps + q, VPARAM | ips + nk + at, end - at, minus, l0));
        }
        let on = b.edge(ast::pick(cap != 0, g, sp), &self.args);
        let _ = self.vi(b, Inst { op: O_JMP, ty: T_NONE, aux: 0, a: on, b: 0, c: 0 }, l0);
        self.vblock(b, fl, fstart, b.params.len() as u32, 0, hb.flags, ih);
        self.unroll_exit(b, h, p, sp, g);
        if whole && !self.vne {
            let th = term(b, h);
            let out = ast::pick(b.edge_target(th.b) == u, th.c, th.b);
            b.insts[(hb.start + hb.len - 1) as usize] = Inst { op: O_JMP, ty: T_NONE, aux: 0, a: out, b: 0, c: 0 };
        }
        return true;
    }
}

pub(module) const fn is_volatile_mem(t: Inst) bool {
    return (t.op == O_LOAD || t.op == O_STORE) && (t.aux & MEM_VOLATILE) != 0;
}

pub(module) const fn is_atomic_sync(op: u8) bool {
    return op == O_ACAS || op == O_ARMW || op == O_FENCE;
}

pub(module) const fn blocks_unroll(t: Inst) bool {
    return t.op == O_CALL || t.op == O_CALLIND || t.op == O_ASM || is_atomic_sync(t.op) || is_volatile_mem(t);
}
