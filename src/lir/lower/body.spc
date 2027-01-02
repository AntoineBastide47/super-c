// Core-to-LIR function body setup, CFG/dominators, place/view resolution, and constants.
import lir::lower::types as *;
import lir::lower::expr as *;
import lir::lower::stmt as *;
import lir::lower::unit as *;
import lir::lower::wrappers as *;
import lir::ir as *;
import ast::ast as *;
import emit::cemit as cbe;
import ir::core as irc;
import ir::cpu_features as cf;
import ir::interp as iri;
import lexer::token_type as tt;
import module::loader as loader;
import utils::names as nm;
import std::float as fl;
import ir::print as irp;

pub(module) const AM_VAL: u8 = 0;
pub(module) const AM_DEREF: u8 = 1;
pub(module) const AM_REF: u8 = 2;
pub(module) const AM_BOX: u8 = 3;
pub(module) const AM_BOXREF: u8 = 4;
pub(module) const AM_F64: u8 = 5;
pub(module) const AM_WIDE: u8 = 6;
pub(module) const AM_ZST_REF: u8 = 7;
pub(module) const AM_VARARG: u8 = 8;

extend Lower {
    /// Lower Core IR body `b` under symbol `name` (`cnode != NODE_NONE` selects a closure body in `cm`).
    ///
    /// Returns false and records an entry in `fails` if the body cannot be lowered; must be called while
    /// `c` holds the body's generic substitutions.
    pub(package) fn body(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        name: str,
        cm: ModuleId,
        cnode: NodeId,
        noret: bool,
    ) bool {
        self.nbodies += 1;
        let s0 = self.pkg.find_symbol(name);
        if s0 != NONE && self.pkg.syms[s0 as usize].def != NONE {
            return true;
        }
        let cd = c.collect_demand;
        let ro = c.mg.rec_on;
        c.collect_demand = cd && Lower::p(c).native;
        c.mg.rec_on = ro && !c.renders(b.module);
        self.err = "";
        self.dbg = self.dump.len() != 0 && self.dump.as_str() == name;
        let rep = Lower::p(c).opt_rep;
        // Safety: non-null `opt_rep` points to the package's synchronized optimization-report sink.
        if rep != null && unsafe (*rep).on {
            self.rep_fn.clear();
            self.rep_fn.push_str(name);
            self.rep_batch.truncate(0);
        }
        if self.branch_hints {
            self.bh_fn.clear();
            self.bh_fn.push_str(name);
            self.bh_seq = 0;
            self.bh_skip = b.module as i32 == self.rt_branch_hints_mod || b.module as i32 == self.rt_sampler_mod || name.starts_with(
                "__sc_bh_",
            ) || name.starts_with("__sc_sp_");
        } else {
            self.bh_skip = true;
        }
        let ok = self.body_i(c, b, name, cm, cnode, noret);
        // Safety: non-null `opt_rep` remains live across emission; `push_batch` synchronizes concurrent shards.
        if rep != null && unsafe (*rep).on {
            if ok {
                unsafe (*rep).push_batch(&mut self.rep_batch);
            } else {
                self.rep_batch.truncate(0);
            }
        }
        c.collect_demand = cd;
        c.mg.rec_on = ro;
        if !ok {
            self.fails.push(LFail { sym: String::from_str(name), why: self.err });
            if self.dbg || self.dump.len() != 0 && self.dump.as_str() == self.err {
                eprint("lir: refused {}: {}\n{}", name, self.err, irp::print_body(b).as_str());
            }
            return false;
        }
        self.tidy();
        self.b.compact_lines(&mut self.ls.lmap);
        let s = if s0 != NONE {
            s0
        } else {
            self.pkg.symbol(name, SK_FUNC)
        };
        let _ = self.pkg.define(s, &self.b);
        self.pend.push(s);
        if self.ctr != NONE && self.pkg.syms[self.ctr as usize].def == NONE {
            let nb: []u8 = [];
            let nr: []Reloc = [];
            let _ = self.pkg.add_data(self.ctr, 8 * (self.lblk.len() as u32).max(1), 3, false, nb, nr);
            self.pend.push(self.ctr);
        }
        if cnode == NODE_NONE {
            self.item_attrs(c, s, b.owner.module, b.owner.node);
        } else {
            let y = self.pkg.syms.index_mut(s as usize);
            if !y.used && y.sect == NONE {
                y.internal = true;
                y.synth = true;
            }
        }
        let oa = Lower::ast(c, b.owner.module);
        if cnode == NODE_NONE && b.owner.node != NODE_NONE && b.args == 0 && oa.attr_of(
            b.owner.node,
            AttrKind::ATTR_TEST,
        ) != null {
            self.tests.push(LTest { sym: String::from_str(name), m: b.owner.module, node: b.owner.node });
        }
        return true;
    }

    pub(module) fn reset(self: &mut Self, m: ModuleId) {
        self.m = m;
        self.ctr = NONE;
        self.b.clear();
        self.li.truncate(0);
        self.var_ty.truncate(0);
        self.spc = NONE;
        self.tick_val = VNONE;
        self.defs.clear_keeping(KEEP_SLOTS);
        self.phis.truncate(0);
        self.phi_ops.truncate(0);
        self.lblk.truncate(0);
        self.npred.truncate(0);
        self.preds.truncate(0);
        self.hints.truncate(0);
        self.edges.truncate(0);
        self.panics.clear_keeping(KEEP_SLOTS);
        self.pan_list.truncate(0);
        self.pan_loc.truncate(0);
        self.sym_map.clear_keeping(KEEP_SLOTS);
        self.zeros.clear_keeping(KEEP_SLOTS);
        self.lays.clear_keeping(KEEP_SLOTS);
        self.loc = 0;
        self.ret_ptr = VNONE;
        self.env = VNONE;
        self.opt = false;
        self.upack.clear_keeping(KEEP_SLOTS);
        self.uoffs.truncate(0);
        self.ti_pure.truncate(0);
        self.ti_ref.truncate(0);
        self.ti_sums.truncate(0);
    }

    fn body_i(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        name: str,
        cm: ModuleId,
        cnode: NodeId,
        noret: bool,
    ) bool {
        self.reset(b.module);
        self.opt = Lower::p(c).lir_opt;
        self.bm = b.module;
        self.noret = noret;
        self.file = self.file_of(c, b.module);
        let oa = Lower::ast(c, b.owner.module);
        self.b.naked = cnode == NODE_NONE && b.owner.node != NODE_NONE && (oa.unsafe_claims(b.owner.node) & UNSAFE_NAKED) != 0;
        self.b.tail_call = cnode == NODE_NONE && b.owner.node != NODE_NONE && oa.attr_of(
            b.owner.node,
            AttrKind::ATTR_TAIL_CALL,
        ) != null;
        self.b.fmath = ast::pick(
            b.owner.node != NODE_NONE && oa.attr_of(b.owner.node, AttrKind::ATTR_ASSOCIATIVE_MATH) != null,
            FM_ASSOC,
            0u8,
        );
        self.b.ct = b.owner.node != NODE_NONE && oa.attr_of(b.owner.node, AttrKind::ATTR_CONSTANT_TIME) != null;
        self.b.cpu = c.body_cpu();
        self.b.pflags = ast::pick((b.body_flags & irc::BF_TOTAL) != 0, PF_TOTAL, 0u8);
        self.b.seed_ret_flags = b.ret_flags;
        self.b.seed_ret_rel = b.ret_rel;
        self.b.seed_ret_lo = b.ret_lo;
        self.b.seed_ret_hi = b.ret_hi;
        let mut ncaps: u32 = 0;
        let mut nparams = b.args;
        let mut byref_caps: u64 = 0;
        if cnode != NODE_NONE {
            let cf = switch Lower::ast(c, cm).closure_fact_ref(cnode) {
                Some(cf) => *cf,
                None => {
                    return self.fail("closure-fact");
                },
            };
            ncaps = cf.ncaps;
            nparams = cf.nparams;
            byref_caps = cf.mut_caps | cf.ref_caps;
            if b.args != nparams + ncaps {
                return self.fail("closure-args");
            }
        }
        let cap_base = b.returns + nparams;
        let n = b.locals_len();
        let mut mem = replace(&mut self.ls.bi_mem, Vector::<bool>::new());
        fill(&mut mem, n, false);
        self.escaped.truncate(0);
        self.escaped.resize_default(n);
        if !self.scan(c, b, &mut mem) || !self.untyped(c, b) {
            self.ls.bi_mem = mem;
            return false;
        }
        self.scan_pure_ti(c, b);
        for l in 0..n {
            let d = b.local(l as u32);
            let mut info = LInfo { kind: LK_MEM, byref: false, ti: TyI { cls: VC_ZST }, var: NONE, addr: VNONE };
            if l < self.ti_pure.len() && (self.ti_pure[l] != NONE || self.ti_ref[l] != NONE) {
                info.kind = LK_ZST;
            } else if d.storage == irc::LS_STATIC_REF {
                info.kind = LK_STATIC;
                if !self.ty(c, b.module, d.ty, &mut info.ti) {
                    self.ls.bi_mem = mem;
                    return false;
                }
            } else if ncaps != 0 && l as u32 >= cap_base && l as u32 < cap_base + ncaps {
                info.kind = LK_CAP;
                info.byref = (byref_caps >> (l as u32 - cap_base) as u64 & 1) != 0;
                if !self.ty(c, b.module, d.ty, &mut info.ti) {
                    self.ls.bi_mem = mem;
                    return false;
                }
            } else if d.ty == TYPE_NONE && self.upack.contains_key(&(l as u32)) {
                let lt = (*self.upack.get(&(l as u32)).unwrap() >> 32) as u32;
                if lt == NONE {
                    info.kind = LK_ZST;
                    info.ti = TyI { cls: VC_ZST, mty: T_NONE, size: 0, align: 1 };
                } else {
                    info.ti = TyI {
                        cls: VC_MEM,
                        mty: T_NONE,
                        size: self.b.pool[lt as usize],
                        align: 1u32 << self.b.pool[lt as usize + 1],
                    };
                }
            } else {
                if !self.ty(c, b.module, d.ty, &mut info.ti) {
                    if self.dbg {
                        eprint("lir-debug local {} of {}\n", l, b.locals_len());
                    }
                    self.ls.bi_mem = mem;
                    return false;
                }
                if info.ti.cls == VC_ZST {
                    info.kind = LK_ZST;
                } else if info.ti.cls == VC_SCALAR && !mem[l] && !(b.returns > 1 && l as u32 < b.returns) {
                    info.kind = LK_VAR;
                    info.var = self.var_ty.len() as u32;
                    self.var_ty.push(info.ti.mty);
                }
            }
            self.li.push(info);
        }
        self.ls.bi_mem = mem;
        if !self.cfg(b) {
            return false;
        }
        if !self.entry(c, b, ncaps, nparams, cap_base, cnode == NODE_NONE && self.variadic(c, b)) {
            return false;
        }
        let skip_ctr = self.m as i32 == self.rt_counts_mod || self.m as i32 == self.rt_sampler_mod || name.starts_with(
            "__sc_bc_",
        ) || name.starts_with("__sc_sp_") || name.starts_with("__sc_rt_bc_") || name == "sc_runtime__posix_thread_tramp" || name == "sc_runtime__thread_tramp";
        self.ctr = if self.counts && !skip_ctr {
            self.pkg.symbol(format("{}{}", COUNTER_PREFIX, name).as_str(), SK_DATA)
        } else {
            NONE
        };
        let mut e0: usize = 0;
        for k in 0..self.order.len() {
            let blk = self.order[k];
            let p0 = self.npred[blk as usize];
            let next = self.npred[blk as usize + 1] - p0 == 1 && self.preds[p0 as usize] == self.cur;
            if !next {
                self.new_view();
            }
            let joined = next && self.join_last(blk, e0);
            e0 = self.edges.len();
            self.cur = blk;
            if !joined {
                self.b.begin(self.lblk[blk as usize]);
            }
            if self.ctr != NONE {
                self.count_block(blk);
            }
            if !self.lower_block(c, b, blk) {
                return false;
            }
        }
        if self.prof.len() != 0 {
            self.profile_blocks(name);
        }
        return self.finish();
    }

    fn profile_blocks(self: &mut Self, name: str) {
        let nb = self.lblk.len();
        let v = switch self.prof.get(&fnv(name)) {
            Some(v) => v.clone(),
            None => Vector::<u64>::new(),
        };
        if v.len() != nb || nb == 0 {
            return;
        }
        let mut ran = false;
        for k in 0..nb {
            ran = ran || v[k] != 0;
        }
        if !ran {
            return;
        }
        let nlb = self.b.blocks.len();
        self.b.counts.truncate(0);
        self.b.counts.resize_default(nlb);
        let mut mapped = Vector::<bool>::new();
        mapped.resize_default(nlb);
        for k in 0..nb {
            let lb = self.lblk[k];
            if lb != NONE && lb as usize < nlb {
                self.b.counts[lb as usize] = v[k];
                mapped[lb as usize] = true;
                if v[k] * PROF_COLD <= v[0] {
                    self.b.blocks.index_mut(lb as usize).flags |= BLOCK_UNLIKELY;
                }
            }
        }
        let mut cur_c = v[0];
        for lb in 0..nlb {
            if mapped[lb] {
                cur_c = self.b.counts[lb];
            } else if (self.b.blocks[lb].flags & BLOCK_RARE) == 0 {
                self.b.counts[lb] = cur_c;
            }
        }
        self.profile_odds(&v);
    }

    fn profile_odds(self: &mut Self, v: &Vector<u64>) {
        let mut core = Vector::<u32>::new();
        for _ in 0..self.b.blocks.len() {
            core.push(NONE);
        }
        for k in 0..self.lblk.len() {
            if self.lblk[k] != NONE {
                core[self.lblk[k] as usize] = k as u32;
            }
        }
        for lb in 0..self.b.blocks.len() {
            let bk = self.b.blocks[lb];
            if bk.len == 0 || self.b.insts[(bk.start + bk.len - 1) as usize].op != O_BR {
                continue;
            }
            let at = (bk.start + bk.len - 1) as usize;
            let t = self.b.insts[at];
            let (kt, kf) = (core[self.edges[t.b as usize].to as usize], core[self.edges[t.c as usize].to as usize]);
            let (ot, of) = (self.one_pred(kt), self.one_pred(kf));
            let src = if core[lb] != NONE {
                v[core[lb] as usize]
            } else {
                0
            };
            let (wt, wf) = if ot && of {
                (v[kt as usize], v[kf as usize])
            } else if ot && core[lb] != NONE && src >= v[kt as usize] {
                (v[kt as usize], src - v[kt as usize])
            } else if of && core[lb] != NONE && src >= v[kf as usize] {
                (src - v[kf as usize], v[kf as usize])
            } else {
                (0u64, 0u64)
            };
            if wt + wf != 0 {
                self.b.insts[at].aux = (wt * BR_ODDS as u64 / (wt + wf) + 1) as u16;
            }
        }
    }

    const fn one_pred(self: &Self, k: u32) bool {
        return k != NONE && self.npred[k as usize + 1] - self.npred[k as usize] == 1;
    }

    fn count_block(self: &mut Self, blk: u32) {
        let td = self.symaddr("__sc_bc_delta", SK_TLS);
        let delta = self.load_tagged(self.ptr_int(), td, 0, false, TBAA_COUNT_DELTA << MEM_TBAA_SHIFT);
        let k = self.sym_of(self.ctr);
        let base = self.inst(O_SYMADDR, T_PTR, 0, k, 0, VNONE);
        let p = self.inst(O_PTRADD, T_PTR, 1, base, delta, 0);
        let tag = TBAA_COUNT << MEM_TBAA_SHIFT;
        let off = blk * 8;
        let v = self.load_tagged(T_I64, p, off, false, tag);
        let w = self.arith(O_ADD, v, self.iconst(T_I64, 1));
        self.store_tagged(w, p, off, false, tag);
    }

    fn join_last(self: &mut Self, blk: u32, e0: usize) bool {
        let lb = self.b.current();
        let to = self.lblk[blk as usize];
        if self.b.blocks[lb as usize].len == 0 || self.b.blocks[lb as usize].flags != self.b.blocks[to as usize].flags {
            return false;
        }
        let t = self.b.insts[self.b.insts.len() - 1];
        if t.op != O_JMP || self.edges[t.a as usize].to != to {
            return false;
        }
        for e in e0..self.edges.len() {
            if self.edges[e].to == to && e != t.a as usize {
                return false;
            }
        }
        self.b.pop();
        return true;
    }

    pub(module) fn variadic(self: &Self, c: &cbe::CEmit, b: &irc::CoreBody) bool {
        if b.owner.node == NODE_NONE {
            return false;
        }
        let on = Lower::ast(c, b.owner.module).at_const(b.owner.node);
        return on.kind == NodeKind::NODE_FUNCTION && Lower::ast(c, b.owner.module).ext(b.owner.node).function.is_variadic();
    }

    fn scan(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, mem: &mut Vector<bool>) bool {
        for p in 0..b.places_len() {
            let pl = b.place(p as u32);
            if pl.proj_len == 0 || mem[pl.base as usize] {
                continue;
            }
            let first = b.proj(pl.proj_start);
            if first.kind == irc::PJ_DEREF {
                continue;
            }
            let mut ti = TyI { cls: 0 };
            if !self.ty(c, b.module, b.local(pl.base).ty, &mut ti) {
                return false;
            }
            if !(ti.cls == VC_SCALAR && ti.mty == T_PTR) {
                mem[pl.base as usize] = true;
            }
        }
        for si in 0..b.stmts_len() {
            let s = b.stmt_ref(si as u32);
            if s.kind != irc::ST_ASSIGN {
                continue;
            }
            let rv = b.rvalue_ref(s.rvalue);
            if rv.kind == irc::RV_REF || rv.kind == irc::RV_ADDR || rv.kind == irc::RV_SLICE {
                self.take_addr(b, rv.a, mem);
            } else if rv.kind == irc::RV_CLOSURE && rv.b != 0 {
                let cf = switch Lower::ast(c, rv.item.module).closure_fact_ref(rv.item.node) {
                    Some(cf) => *cf,
                    None => {
                        return self.fail("closure-fact");
                    },
                };
                let by = cf.mut_caps | cf.ref_caps;
                for i in 0..rv.b {
                    let op = b.operand(b.oper_arg((rv.a + i) as usize));
                    if (by >> i as u64 & 1) != 0 && op.kind != irc::OP_CONST {
                        self.take_addr(b, op.data, mem);
                    }
                }
            } else if rv.kind == irc::RV_INTRINSIC && (rv.c == irc::IN_VA_START || rv.c == irc::IN_VA_END) {
                self.take_addr(b, s.place, mem);
            }
        }
        for bi in 0..b.blocks_len() {
            let t = &b.block_ref(bi as u32).term;
            if t.kind != irc::TM_CALL || t.callee.node == NODE_NONE {
                continue;
            }
            for i in 0..t.args_len {
                let opid = b.oper_arg((t.args_start + i) as usize);
                let op = b.operand(opid);
                if op.kind == irc::OP_CONST {
                    continue;
                }
                let am = self.arg_mode(c, b, t.callee, i, opid);
                if am == AM_REF {
                    self.take_addr(b, op.data, mem);
                }
            }
        }
        return true;
    }

    const fn take_addr(self: &mut Self, b: &irc::CoreBody, pid: u32, mem: &mut Vector<bool>) {
        let pl = b.place(pid);
        if pl.proj_len == 0 || b.proj(pl.proj_start).kind != irc::PJ_DEREF {
            mem[pl.base as usize] = true;
            self.escaped[pl.base as usize] = true;
        }
    }

    fn cfg(self: &mut Self, b: &irc::CoreBody) bool {
        let nb = b.blocks_len();
        self.virt = nb as u32;
        self.lblk.resize_default(nb);
        for k in 0..nb {
            self.lblk[k] = NONE;
        }
        self.order.truncate(0);
        self.sat.truncate(0);
        self.sl.truncate(0);
        for k in 0..nb {
            self.sat.push(self.sl.len() as u32);
            Lower::succs(b, k as u32, &mut self.sl);
        }
        self.sat.push(self.sl.len() as u32);
        self.ls.cf_post.truncate(0);
        self.ls.cf_stack.truncate(0);
        fill(&mut self.ls.cf_seen, nb, false);
        self.ls.cf_seen[b.entry as usize] = true;
        self.ls.cf_stack.push(b.entry as u64 << 32);
        while self.ls.cf_stack.len() != 0 {
            let top = self.ls.cf_stack.len() - 1;
            let blk = (self.ls.cf_stack[top] >> 32) as u32;
            let next = self.ls.cf_stack[top] as u32;
            let e = self.sat[blk as usize] + next;
            if e < self.sat[blk as usize + 1] {
                self.ls.cf_stack[top] = blk as u64 << 32 | (next + 1) as u64;
                let s = self.sl[e as usize];
                if s as usize >= nb {
                    return self.fail("successor");
                }
                if !self.ls.cf_seen[s as usize] {
                    self.ls.cf_seen[s as usize] = true;
                    self.ls.cf_stack.push(s as u64 << 32);
                }
                continue;
            }
            self.ls.cf_post.push(blk);
            self.ls.cf_stack.truncate(top);
        }
        for k in 0..self.ls.cf_post.len() {
            self.order.push(self.ls.cf_post[self.ls.cf_post.len() - 1 - k]);
        }
        self.ls.cf_pairs.truncate(0);
        self.ls.cf_pairs.push(b.entry as u64 << 32 | self.virt as u64);
        for k in 0..self.order.len() {
            let blk = self.order[k];
            for e in self.sat[blk as usize]..self.sat[blk as usize + 1] {
                self.ls.cf_pairs.push(self.sl[e as usize] as u64 << 32 | blk as u64);
            }
        }
        self.ls.cf_pairs.sort();
        self.npred.resize_default(nb + 2);
        let mut j: usize = 0;
        for k in 0..nb + 2 {
            self.npred[k] = self.preds.len() as u32;
            while j < self.ls.cf_pairs.len() && (self.ls.cf_pairs[j] >> 32) as usize == k {
                let pr = self.ls.cf_pairs[j] as u32;
                if self.preds.len() as u32 == self.npred[k] || self.preds[self.preds.len() - 1] != pr {
                    self.preds.push(pr);
                }
                j += 1;
            }
        }
        self.dominators();
        return true;
    }

    fn dominators(self: &mut Self) {
        let nb = self.lblk.len();
        let n = self.order.len();
        fill(&mut self.rpo, nb + 1, NONE);
        self.rpo[nb] = 0;
        for k in 0..n {
            self.rpo[self.order[k] as usize] = k as u32 + 1;
        }
        fill(&mut self.idom, nb + 1, NONE);
        self.idom[nb] = nb as u32;
        let mut changed = true;
        for _ in 0..n + 1 {
            if !changed {
                break;
            }
            changed = false;
            for k in 0..n {
                let blk = self.order[k] as usize;
                let mut d = NONE;
                for q in self.npred[blk]..self.npred[blk + 1] {
                    let p = self.preds[q as usize];
                    if self.idom[p as usize] != NONE {
                        d = if d == NONE {
                            p
                        } else {
                            self.common_dom(p, d)
                        };
                    }
                }
                if d != self.idom[blk] {
                    self.idom[blk] = d;
                    changed = true;
                }
            }
        }
        fill(&mut self.hdr_before, n + 2, 0);
        for k in 0..n {
            let blk = self.order[k] as usize;
            let mut h: u32 = 0;
            for q in self.npred[blk]..self.npred[blk + 1] {
                if self.rpo[self.preds[q as usize] as usize] > k as u32 {
                    h = 1;
                }
            }
            self.hdr_before[k + 2] = self.hdr_before[k + 1] + h;
        }
    }

    const fn common_dom(self: &Self, a: u32, b: u32) u32 {
        let mut x = a;
        let mut y = b;
        for _ in 0..2 * self.rpo.len() + 2 {
            if x == y {
                break;
            }
            if self.rpo[x as usize] > self.rpo[y as usize] {
                x = self.idom[x as usize];
            } else {
                y = self.idom[y as usize];
            }
        }
        return x;
    }

    fn succs(b: &irc::CoreBody, blk: u32, out: &mut Vector<u32>) {
        let t = b.block(blk).term;
        if t.kind == irc::TM_SWITCH {
            for k in 0..t.sw_len {
                out.push(b.switch_pair((t.sw_start + k) as usize) as u32);
            }
        }
        if t.kind != irc::TM_RETURN && t.kind != irc::TM_UNREACHABLE && t.t0 != irc::IR_NONE {
            out.push(t.t0);
        }
    }
}

extend Lower {
    // Computes `Body.refs` aliasing flags: `REF_NOALIAS` for non-rebound `&mut`, `REF_READONLY` for non-rebound `&T` with no `UnsafeCell`.
    fn ref_of(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, l: u32) u32 {
        let mut rm = b.module;
        let mut rt = b.local(l).ty;
        let y = Lower::resolved(c, b.module, rt, &mut rm, &mut rt);
        if y.kind != TypeKind::TYPE_REFERENCE {
            return 0;
        }
        let e = self.err;
        let mut ei = TyI { cls: 0 };
        if !self.ty(c, rm, y.as_data.elem, &mut ei) {
            self.err = e;
            return 0;
        }
        if ei.cls == VC_ZST || ei.size == 0 || ei.size > REF_BYTES {
            return 0;
        }
        let mt = y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8;
        let fixed = !b.local(l).is_mutable;
        return ei.size | if mt && fixed {
            REF_NOALIAS
        } else if !mt && fixed && self.frozen_top(c, rm, y.as_data.elem) {
            REF_READONLY
        } else {
            0u32
        };
    }

    fn owned_of_type(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, k: u64, shared: bool) {
        let (gm, gt) = self.grounded(c, m, t);
        let key = Lower::tkey(c, gm, gt) ^ shared as u64 << 62;
        if let Some(v) = self.cc.ocache.get(&key) {
            let at = (*v >> 32) as usize;
            for x in at..at + (*v & 0xFFFFFFFF) as usize {
                self.b.owned.push(k << 32 | self.cc.opool[x] as u64);
            }
            return;
        }
        let mut offs = Vector::<u32>::new();
        self.owned_fields(c, m, t, 0, shared, FROZEN_DEPTH, &mut offs);
        for x in 0..offs.len() {
            self.b.owned.push(k << 32 | offs[x] as u64);
        }
        if Lower::same_in_every_body(c, gm, gt) {
            self.cc.ocache.insert(key, self.cc.opool.len() as u64 << 32 | offs.len() as u64);
            self.cc.opool.extend_copy(&offs);
        }
    }

    fn owned_slot_mask(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId) u16 {
        let pb = self.pkg.ptr_bytes;
        let (gm, gt) = self.grounded(c, m, t);
        let key = Lower::tkey(c, gm, gt);
        let mut mask: u16 = 0;
        if let Some(v) = self.cc.ocache.get(&key) {
            let at = (*v >> 32) as usize;
            for x in at..at + (*v & 0xFFFFFFFF) as usize {
                let off = self.cc.opool[x];
                if off % pb == 0 && off / pb < 16 {
                    mask |= 1u16 << (off / pb) as u16;
                }
            }
            return mask;
        }
        let mut offs = Vector::<u32>::new();
        self.owned_fields(c, m, t, 0, false, FROZEN_DEPTH, &mut offs);
        for x in 0..offs.len() {
            let off = offs[x];
            if off % pb == 0 && off / pb < 16 {
                mask |= 1u16 << (off / pb) as u16;
            }
        }
        if Lower::same_in_every_body(c, gm, gt) {
            self.cc.ocache.insert(key, self.cc.opool.len() as u64 << 32 | offs.len() as u64);
            self.cc.opool.extend_copy(&offs);
        }
        return mask;
    }

    fn owned_of(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, l: u32, k: u64, shared: bool) {
        let mut rm = b.module;
        let mut rt = b.local(l).ty;
        let y = Lower::resolved(c, b.module, rt, &mut rm, &mut rt);
        self.owned_of_type(c, rm, y.as_data.elem, k, shared);
    }

    const fn is_self_field_null(c: &cbe::CEmit, dm: ModuleId, e: NodeId, fname: str, depth: u32) bool {
        if e == NODE_NONE || (e & ast::NODE_BODY) != 0 || depth == 0 {
            return false;
        }
        let a = Lower::ast(c, dm);
        let n = a.at_const(e);
        if n.kind == NodeKind::NODE_BINARY {
            let b = n.as_binary();
            if b.op == tt::TokenType::AmpersandAmpersand {
                return Lower::is_self_field_null(c, dm, b.left, fname, depth - 1) || Lower::is_self_field_null(
                    c,
                    dm,
                    b.right,
                    fname,
                    depth - 1,
                );
            }
            if b.op == tt::TokenType::EqualEqual {
                let src = Lower::p(c).modules.at(dm as usize).source.as_str();
                let ln = a.at_const(b.left);
                let rn = a.at_const(b.right);
                let l_null = ln.kind == NodeKind::NODE_LITERAL && ln.as_literal().token_type == tt::TokenType::Null;
                let r_null = rn.kind == NodeKind::NODE_LITERAL && rn.as_literal().token_type == tt::TokenType::Null;
                let fld = if r_null {
                    b.left
                } else if l_null {
                    b.right
                } else {
                    NODE_NONE
                };
                if fld != NODE_NONE && (fld & ast::NODE_BODY) == 0 && a.at_const(fld).kind == NodeKind::NODE_MEMBER {
                    let md = a.at_const(fld).as_member();
                    if !md.path && md.object != NODE_NONE && md.member != NODE_NONE && a.at_const(md.object).kind == NodeKind::NODE_IDENTIFIER && a.at_const(
                        md.member,
                    ).kind == NodeKind::NODE_IDENTIFIER {
                        let osp = a.at_const(md.object).as_data.name.text;
                        let msp = a.at_const(md.member).as_data.name.text;
                        return src.slice(osp.start as usize, osp.end as usize) == "self" && src.slice(
                            msp.start as usize,
                            msp.end as usize,
                        ) == fname;
                    }
                }
            }
        }
        return false;
    }

    // Prover-verified `owns`/`owns_array` invariants grant the same separating exclusivity as `@owned`.
    const fn inv_owns_field(c: &cbe::CEmit, dm: ModuleId, e: NodeId, fname: str, depth: u32) bool {
        if e == NODE_NONE || (e & ast::NODE_BODY) != 0 || depth == 0 {
            return false;
        }
        let a = Lower::ast(c, dm);
        let n = a.at_const(e);
        if n.kind == NodeKind::NODE_BINARY {
            let b = n.as_binary();
            if b.op == tt::TokenType::AmpersandAmpersand {
                return Lower::inv_owns_field(c, dm, b.left, fname, depth - 1) || Lower::inv_owns_field(
                    c,
                    dm,
                    b.right,
                    fname,
                    depth - 1,
                );
            }
            if b.op == tt::TokenType::PipePipe {
                if Lower::is_self_field_null(c, dm, b.left, fname, 4) && Lower::inv_owns_field(
                    c,
                    dm,
                    b.right,
                    fname,
                    depth - 1,
                ) {
                    return true;
                }
                if Lower::is_self_field_null(c, dm, b.right, fname, 4) && Lower::inv_owns_field(
                    c,
                    dm,
                    b.left,
                    fname,
                    depth - 1,
                ) {
                    return true;
                }
                return false;
            }
            return false;
        }
        if n.kind != NodeKind::NODE_CALL {
            return false;
        }
        let cd = n.as_data.call;
        if cd.args.len < 1 || (cd.args.start & ast::NODE_BODY) != 0 {
            return false;
        }
        let mut cal = cd.callee;
        if cal != NODE_NONE && (cal & ast::NODE_BODY) == 0 && a.at_const(cal).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
            cal = a.at_const(cal).as_data.specialization.expression;
        }
        if cal == NODE_NONE || (cal & ast::NODE_BODY) != 0 {
            return false;
        }
        let src = Lower::p(c).modules.at(dm as usize).source.as_str();
        let def = a.resolution_def(cal);
        let mut ok_fn = if def.node != NODE_NONE {
            let h = Lower::p(c).prelude_lookup("owns_array", false);
            h.node != NODE_NONE && def.node == h.node && def.module == h.mid
        } else {
            Lower::p(c).modules.at(dm as usize).pkg == loader::PKG_STD && a.at_const(cal).kind == NodeKind::NODE_IDENTIFIER && {
                let csp = a.at_const(cal).as_data.name.text;
                src.slice(csp.start as usize, csp.end as usize) == "owns_array"
            }
        };
        if !ok_fn && a.at_const(cal).kind == NodeKind::NODE_MEMBER {
            let cmd = a.at_const(cal).as_member();
            if cmd.path && cmd.member != NODE_NONE && a.at_const(cmd.member).kind == NodeKind::NODE_IDENTIFIER {
                let csp = a.at_const(cmd.member).as_data.name.text;
                if src.slice(csp.start as usize, csp.end as usize) == "owns" {
                    ok_fn = def.node == NODE_NONE || Lower::ast(c, def.module).at_const(def.node).kind == NodeKind::NODE_FUNCTION && Lower::ast(
                        c,
                        def.module,
                    ).ext(def.node).function.is_spec();
                }
            }
        }
        if !ok_fn {
            return false;
        }
        let mut arg0 = a.list(cd.args)[0];
        if arg0 != NODE_NONE && (arg0 & ast::NODE_BODY) == 0 && a.at_const(arg0).kind == NodeKind::NODE_CAST {
            arg0 = a.at_const(arg0).as_data.cast.expression;
        }
        if arg0 == NODE_NONE || (arg0 & ast::NODE_BODY) != 0 || a.at_const(arg0).kind != NodeKind::NODE_MEMBER {
            return false;
        }
        let md = a.at_const(arg0).as_member();
        if md.path || md.object == NODE_NONE || (md.object & ast::NODE_BODY) != 0 || md.member == NODE_NONE || (md.member & ast::NODE_BODY) != 0 {
            return false;
        }
        if a.at_const(md.object).kind != NodeKind::NODE_IDENTIFIER || a.at_const(md.member).kind != NodeKind::NODE_IDENTIFIER {
            return false;
        }
        let osp = a.at_const(md.object).as_data.name.text;
        let msp = a.at_const(md.member).as_data.name.text;
        return src.slice(osp.start as usize, osp.end as usize) == "self" && src.slice(
            msp.start as usize,
            msp.end as usize,
        ) == fname;
    }

    const fn is_owned_field(c: &cbe::CEmit, dm: ModuleId, dn: NodeId, fnode: NodeId) bool {
        if fnode == NODE_NONE {
            return false;
        }
        let a = Lower::ast(c, dm);
        if a.attr_of(fnode, AttrKind::ATTR_OWNED) != null {
            return true;
        }
        if a.at_const(fnode).kind != NodeKind::NODE_FIELD {
            return false;
        }
        let (cs, ce) = a.contracts_of(dn);
        if cs == ce {
            return false;
        }
        let fsp = a.at_const(a.at_const(fnode).as_data.field.name).as_data.name.text;
        let fname = Lower::p(c).modules.at(dm as usize).source.as_str().slice(fsp.start as usize, fsp.end as usize);
        for ci in cs..ce {
            let rec = *a.contracts.at(ci as usize);
            if rec.kind == ast::CT_TYPE_INVARIANT && Lower::inv_owns_field(c, dm, rec.expr, fname, 16) {
                return true;
            }
        }
        return false;
    }

    fn owned_fields(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        t: TypeId,
        base: u32,
        frozen: bool,
        depth: u32,
        out: &mut Vector<u32>,
    ) {
        let mut rm = m;
        let mut rt = t;
        let y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        let (dm, dn) = if y.kind == TypeKind::TYPE_STRUCT {
            (y.module, y.as_data.decl)
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *Lower::ast(c, rm).instance(y.as_data.inst);
            (it.module, it.decl)
        } else {
            return;
        };
        if Lower::ast(c, dm).at_const(dn).kind != NodeKind::NODE_STRUCT || Lower::ast(c, dm).ext_agg(dn).is_union {
            return;
        }
        let mut fl = self.take_fields();
        if !self.fields_of(c, rm, rt, &mut fl) {
            return;
        }
        for k in 0..fl.len() {
            let f = fl[k];
            if f.t == TYPE_NONE {
                continue;
            }
            if Lower::is_owned_field(c, dm, dn, f.node) {
                let mut pm = f.m;
                let mut pt = f.t;
                let py = Lower::resolved(c, f.m, f.t, &mut pm, &mut pt);
                if py.kind == TypeKind::TYPE_POINTER && (!frozen || self.frozen_top(c, pm, py.as_data.elem)) {
                    out.push(base + f.off);
                }
            } else if depth != 0 {
                self.owned_fields(c, f.m, f.t, base + f.off, frozen, depth - 1, out);
            }
        }
        self.give_fields(fl);
    }

    fn frozen_top(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId) bool {
        let (gm, gt) = self.grounded(c, m, t);
        let key = Lower::tkey(c, gm, gt);
        if let Some(z) = self.cc.zcache.get(&key) {
            return *z;
        }
        let z = self.frozen(c, m, t, FROZEN_DEPTH);
        if Lower::same_in_every_body(c, gm, gt) {
            self.cc.zcache.insert(key, z);
        }
        return z;
    }

    fn frozen(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, depth: u32) bool {
        let mut rm = m;
        let mut rt = t;
        let mut y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        for _ in 0..8 {
            if y.kind != TypeKind::TYPE_ARRAY {
                break;
            }
            let em = rm;
            y = Lower::resolved(c, em, y.as_data.arr.elem, &mut rm, &mut rt);
        }
        if y.kind == TypeKind::TYPE_BUILTIN {
            return y.builtin() != BuiltinType::BT_VOID && y.builtin() != BuiltinType::BT_VALIST;
        }
        if y.kind == TypeKind::TYPE_ENUM && !Lower::ast(c, y.module).enum_has_payload(y.as_data.decl) {
            return true;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
            return true;
        }
        if depth == 0 || y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_ENUM && y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let d = if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *Lower::ast(c, rm).instance(y.as_data.inst);
            DefId { module: it.module, node: it.decl }
        } else {
            DefId { module: y.module, node: y.as_data.decl }
        };
        if Lower::p(c).is_prelude_item(d, "UnsafeCell") {
            return false;
        }
        let mut fl = self.take_fields();
        if !self.fields_of(c, rm, rt, &mut fl) {
            return false;
        }
        let mut all = true;
        for k in 0..fl.len() {
            if fl[k].t != TYPE_NONE && !self.frozen(c, fl[k].m, fl[k].t, depth - 1) {
                all = false;
                break;
            }
        }
        self.give_fields(fl);
        return all;
    }

    fn ensure_pre_defs(self: &mut Self, c: &cbe::CEmit) {
        if self.pre_defs_init {
            return;
        }
        self.pre_defs_init = true;
        let p = Lower::p(c);
        let hs = p.prelude_lookup("str", true);
        self.str_def_mod = hs.mid;
        self.str_def_node = hs.node;
        let hsl = p.prelude_lookup("Slice", true);
        self.slice_def_mod = hsl.mid;
        self.slice_def_node = hsl.node;
        let hsm = p.prelude_lookup("SliceMut", true);
        self.slicemut_def_mod = hsm.mid;
        self.slicemut_def_node = hsm.node;
        let hv = p.prelude_lookup("Vector", true);
        self.vec_def_mod = hv.mid;
        self.vec_def_node = hv.node;
    }

    // Non-rebound by-value `[]mut T` (`REF_INNER | REF_NOALIAS`) and frozen `[]T`/`str` (`REF_INNER | REF_READONLY`) with `ptr` at offset 0.
    fn view_ref(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, l: u32) u32 {
        if b.local(l).is_mutable && header_written(b, l) {
            return 0;
        }
        let mut rm = b.module;
        let mut rt = b.local(l).ty;
        let y = Lower::resolved(c, b.module, rt, &mut rm, &mut rt);
        if y.kind != TypeKind::TYPE_INSTANCE && y.kind != TypeKind::TYPE_STRUCT {
            return 0;
        }
        self.ensure_pre_defs(c);
        let text = y.kind == TypeKind::TYPE_STRUCT && self.str_def_node != NODE_NONE && y.as_data.decl == self.str_def_node && y.module == self.str_def_mod;
        if y.kind != TypeKind::TYPE_INSTANCE && !text {
            return 0;
        }
        let mut excl = false;
        if !text {
            let it = *Lower::ast(c, rm).instance(y.as_data.inst);
            excl = self.slicemut_def_node != NODE_NONE && it.decl == self.slicemut_def_node && it.module == self.slicemut_def_mod;
            if !excl && !(self.slice_def_node != NODE_NONE && it.decl == self.slice_def_node && it.module == self.slice_def_mod) {
                return 0;
            }
        }
        let mut f = FIELD_NONE;
        if !self.named_field(c, rm, rt, "ptr", &mut f) || f.off != 0 {
            return 0;
        }
        let mut pm = f.m;
        let mut pt = f.t;
        let py = Lower::resolved(c, f.m, f.t, &mut pm, &mut pt);
        let mut ei = TyI { cls: 0, mty: T_NONE, size: 0, align: 1 };
        let size = ast::pick(
            py.kind == TypeKind::TYPE_POINTER && self.ty(c, pm, py.as_data.elem, &mut ei) && ei.cls != VC_ZST && ei.size <= REF_BYTES,
            ei.size,
            0u32,
        );
        if excl {
            return REF_INNER | REF_NOALIAS | size;
        }
        return if py.kind == TypeKind::TYPE_POINTER && self.frozen_top(c, pm, py.as_data.elem) {
            REF_INNER | REF_READONLY | size
        } else {
            0u32
        };
    }

    fn add_u_field_range(self: &mut Self, pk_idx: u64, off: u32, mty: u8, lo: u64, hi: u64) {
        let nhead = pk_idx << 40 | off as u64 << 8 | mty as u64 << 1;
        if self.b.field_ranges.len() != 0 {
            for x in 0..self.b.field_ranges.len() / 3 {
                if self.b.field_ranges[3 * x] == nhead {
                    let nlo = self.b.field_ranges[3 * x + 1].max(lo);
                    let nhi = self.b.field_ranges[3 * x + 2].min(hi);
                    if nlo <= nhi {
                        self.b.field_ranges[3 * x + 1] = nlo;
                        self.b.field_ranges[3 * x + 2] = nhi;
                    }
                    return;
                }
            }
        }
        self.b.field_ranges.push(nhead);
        self.b.field_ranges.push(lo);
        self.b.field_ranges.push(hi);
    }

    // Unconditionally seeds `[0, isize::MAX / sizeof(T)]` for slice/Vector length fields (plus `len <= cap` for `Vector`).
    fn seed_len_range(self: &mut Self, c: &mut cbe::CEmit, pk_idx: u64, m: ModuleId, t: TypeId) {
        if pk_idx >= FREL_K_MASK {
            return;
        }
        let mut rm = m;
        let mut rt = t;
        let mut y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        if y.kind == TypeKind::TYPE_REFERENCE {
            y = Lower::resolved(c, rm, y.as_data.elem, &mut rm, &mut rt);
        }
        if y.kind != TypeKind::TYPE_INSTANCE && y.kind != TypeKind::TYPE_SLICE && y.kind != TypeKind::TYPE_STRUCT {
            return;
        }
        let mut is_vec = false;
        let mut elem_size: u64 = 0;
        if y.kind == TypeKind::TYPE_SLICE {
            let err0 = self.err;
            let mut ei = TyI { cls: 0, mty: T_NONE, size: 0, align: 1 };
            let ok = self.ty(c, rm, y.as_data.elem, &mut ei);
            self.err = err0;
            if ok && ei.cls != VC_ZST && ei.size != 0 {
                elem_size = ei.size;
            }
        } else {
            self.ensure_pre_defs(c);
            if y.kind == TypeKind::TYPE_STRUCT {
                if self.str_def_node != NODE_NONE && y.as_data.decl == self.str_def_node && y.module == self.str_def_mod {
                    elem_size = 1;
                }
            } else {
                let it = *Lower::ast(c, rm).instance(y.as_data.inst);
                let is_sl = self.slice_def_node != NODE_NONE && it.decl == self.slice_def_node && it.module == self.slice_def_mod || self.slicemut_def_node != NODE_NONE && it.decl == self.slicemut_def_node && it.module == self.slicemut_def_mod;
                is_vec = !is_sl && self.vec_def_node != NODE_NONE && it.decl == self.vec_def_node && it.module == self.vec_def_mod;
                if (is_sl || is_vec) && it.n >= 1 {
                    let err0 = self.err;
                    let mut ei = TyI { cls: 0, mty: T_NONE, size: 0, align: 1 };
                    let ok = self.ty(c, rm, it.args[0], &mut ei);
                    self.err = err0;
                    if ok && ei.cls != VC_ZST && ei.size != 0 {
                        elem_size = ei.size;
                    }
                }
            }
        }
        if elem_size == 0 {
            return;
        }
        let ptr_b = self.pkg.ptr_bytes;
        let len_mty = self.ptr_int();
        let isize_max = mask_of(type_bits(len_mty, ptr_b)) >> 1;
        let hi = isize_max / elem_size;
        let len_off = ptr_b;
        self.add_u_field_range(pk_idx, len_off, len_mty, 0, hi);
        if is_vec {
            let cap_off = ptr_b * 2;
            self.add_u_field_range(pk_idx, cap_off, len_mty, 0, hi);
            if len_off as u64 <= FREL_OFF_MASK && cap_off as u64 <= FREL_OFF_MASK {
                let w0 = FREL_IS_FIELD | pk_idx << FREL_K_SHIFT | len_off as u64 << FREL_OFF_SHIFT | len_mty as u64 << 9 | REL_LE;
                let w1 = FREL_IS_FIELD | pk_idx << FREL_K_SHIFT | cap_off as u64 << FREL_OFF_SHIFT;
                let mut dup = false;
                if self.b.field_rels.len() != 0 {
                    for x in 0..self.b.field_rels.len() / 2 {
                        if self.b.field_rels[2 * x] == w0 && self.b.field_rels[2 * x + 1] == w1 {
                            dup = true;
                            break;
                        }
                    }
                }
                if !dup {
                    self.b.field_rels.push(w0);
                    self.b.field_rels.push(w1);
                }
            }
        }
    }

    fn param_range(self: &mut Self, c: &cbe::CEmit, b: &irc::CoreBody, l: u32, k: u64) {
        let mut rm = b.module;
        let mut rt = TYPE_NONE;
        let y = Lower::resolved(c, b.module, b.local(l).ty, &mut rm, &mut rt);
        if y.kind != TypeKind::TYPE_BUILTIN {
            let ck = c.mg.c128_kind(rm, rt);
            if ck != 0 {
                let sg = ck == 1;
                for e in 0..b.entry_ranges.len() / 3 {
                    if b.entry_ranges[3 * e] >> 1 == l as u64 && (b.entry_ranges[3 * e] & 1) == sg as u64 {
                        self.b.ranges.push(k << 1 | sg as u64);
                        self.b.ranges.push(b.entry_ranges[3 * e + 1]);
                        self.b.ranges.push(b.entry_ranges[3 * e + 2]);
                        return;
                    }
                }
                return;
            }
            let ub = self.enum_bound(c, rm, rt);
            if ub != VNONE {
                self.b.ranges.push(k << 1);
                self.b.ranges.push(0);
                self.b.ranges.push(ub);
            }
            return;
        }
        let bt = y.builtin();
        let is_bool = bt == BuiltinType::BT_BOOL;
        if is_bool && b.entry_ranges.len() == 0 {
            return;
        }
        let w = if is_bool {
            1u32
        } else {
            bt_int_width(bt, self.pkg.ptr_bytes == 4)
        };
        if w == 0 || w > 64 {
            return;
        }
        let sg = !is_bool && !bt_is_unsigned(bt);
        let (mut lo, mut hi) = (i128::zero(), i128::zero());
        if sg {
            lo = i128::from_i64((~0u64 << (w - 1) as u64) as i64);
            hi = i128::from_i64(((1u64 << (w - 1) as u64) - 1) as i64);
        } else {
            hi.set_limb(0, ~0u64 >> (64 - w) as u64);
        }
        let mut known = false;
        let (mut plo, mut phi, mut hl, mut hh) = (i128::zero(), i128::zero(), false, false);
        if !is_bool && y.has_pat() && c.mg.pat_bounds(rm, y.pat(), &mut plo, &mut phi, &mut hl, &mut hh) {
            if hl && lo < plo {
                lo = plo;
            }
            if hh && phi < hi {
                hi = phi;
            }
            known = hl || hh;
        }
        for e in 0..b.entry_ranges.len() / 3 {
            if b.entry_ranges[3 * e] >> 1 != l as u64 {
                continue;
            }
            let mut rl = i128::zero();
            let mut rh = i128::zero();
            if sg {
                rl = i128::from_i64(b.entry_ranges[3 * e + 1] as i64);
                rh = i128::from_i64(b.entry_ranges[3 * e + 2] as i64);
            } else {
                rl.set_limb(0, b.entry_ranges[3 * e + 1]);
                rh.set_limb(0, b.entry_ranges[3 * e + 2]);
            }
            if lo < rl {
                lo = rl;
            }
            if rh < hi {
                hi = rh;
            }
            known = true;
        }
        if !known || hi < lo {
            return;
        }
        self.b.ranges.push(k << 1 | sg as u64);
        self.b.ranges.push(lo.limb(0));
        self.b.ranges.push(hi.limb(0));
    }

    fn param_field_at(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        pl: &Vector<u32>,
        etys: &Vector<u8>,
        pid: irc::PlaceId,
    ) (u32, u32, u8) {
        if pid == irc::IR_NONE || pid as usize >= b.places_len() {
            return (NONE, 0, T_NONE);
        }
        let p = b.place(pid);
        let mut pk = NONE;
        for k in 0..pl.len() {
            if pl[k] == p.base {
                pk = k as u32;
                break;
            }
        }
        if pk == NONE || pk as u64 >= FREL_K_MASK || etys[pk as usize] != T_PTR || p.proj_len == 0 {
            return (NONE, 0, T_NONE);
        }
        let err0 = self.err;
        let mut rm = b.module;
        let mut rt = b.local(p.base).ty;
        let mut idx: u32 = 0;
        let _ = Lower::resolved(c, rm, rt, &mut rm, &mut rt);
        if b.proj(p.proj_start).kind == irc::PJ_DEREF {
            let y = *Lower::ast(c, rm).type_at(rt);
            if y.kind != TypeKind::TYPE_REFERENCE {
                self.err = err0;
                return (NONE, 0, T_NONE);
            }
            rt = y.as_data.elem;
            idx = 1;
        }
        if idx > p.proj_len {
            self.err = err0;
            return (NONE, 0, T_NONE);
        }
        let mut off: u32 = 0;
        for j in idx..p.proj_len {
            let pj = b.proj(p.proj_start + j);
            if pj.kind != irc::PJ_FIELD {
                self.err = err0;
                return (NONE, 0, T_NONE);
            }
            let _ = Lower::resolved(c, rm, rt, &mut rm, &mut rt);
            let mut fa = FieldAt { m: rm, t: TYPE_NONE, off: 0, mty: T_NONE, variant: NODE_NONE, node: NODE_NONE };
            if !self.member(c, rm, rt, pj, NODE_NONE, &mut fa) || fa.t == TYPE_NONE {
                self.err = err0;
                return (NONE, 0, T_NONE);
            }
            off += fa.off;
            rm = fa.m;
            rt = fa.t;
        }
        let mut ti = TyI { cls: 0 };
        let ok = self.ty(c, rm, rt, &mut ti);
        self.err = err0;
        if !ok || ti.cls != VC_SCALAR || !(is_int(ti.mty) && ti.mty != T_I128 || ti.mty == T_PTR) {
            return (NONE, 0, T_NONE);
        }
        return (pk, off, ti.mty);
    }

    // Builds the LIR signature, entry block, parameter facts/relations, SIMD dispatch prologue,
    // and stack-slot allocations (with liveness-based slot sharing for non-escaping locals).
    // Preserves ABI return-pointer conventions, `O_SECRET` parameter masks, and proof facts.
    fn entry(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        ncaps: u32,
        nparams: u32,
        cap_base: u32,
        variadic: bool,
    ) bool {
        let mut ptys = replace(&mut self.ls.en_ptys, Vector::<u32>::new());
        let mut etys = replace(&mut self.ls.en_etys, Vector::<u8>::new());
        let mut pl = replace(&mut self.ls.en_pl, Vector::<u32>::new());
        ptys.truncate(0);
        etys.truncate(0);
        pl.truncate(0);
        self.b.refs.truncate(0);
        self.b.owned.truncate(0);
        self.b.bools = 0;
        self.b.sec_params = 0;
        self.b.ranges.truncate(0);
        self.b.rels.truncate(0);
        self.b.field_ranges.truncate(0);
        self.b.field_rels.truncate(0);
        let mut any_ref = false;
        if ncaps != 0 {
            ptys.push(T_PTR);
            etys.push(T_PTR);
            pl.push(NONE);
            self.b.refs.push(0);
        }
        for i in 0..nparams {
            let l = b.returns + i;
            let info = self.li[l as usize];
            if info.ti.cls == VC_ZST {
                continue;
            }
            let mut r: u32 = 0;
            if info.ti.cls == VC_SCALAR && info.ti.mty == T_I8 && ptys.len() < 64 && Lower::builtin(
                c,
                b.module,
                b.local(l).ty,
            ) == BuiltinType::BT_BOOL {
                self.b.bools |= 1u64 << ptys.len() as u64;
            }
            if info.ti.cls == VC_SCALAR && is_int(info.ti.mty) {
                self.param_range(c, b, l, ptys.len() as u64);
            }
            if self.b.ct && ptys.len() < 64 && self.is_secret_param(c, b.module, b.local(l).ty) {
                self.b.sec_params |= 1u64 << ptys.len() as u64;
            }
            let pk_idx = ptys.len() as u64;
            ptys.push(self.param_code(c, b.module, b.local(l).ty, info.ti));
            if info.ti.cls == VC_SCALAR {
                etys.push(info.ti.mty);
                r = self.ref_of(c, b, l);
                if r == 0 && info.ti.mty == T_PTR && i < 64 && (b.noalias_params >> i as u64 & 1) != 0 {
                    r = REF_NOALIAS | 1;
                }
                if (r & (REF_NOALIAS | REF_READONLY)) != 0 {
                    self.owned_of(c, b, l, self.b.refs.len() as u64, (r & REF_READONLY) != 0);
                }
                if info.ti.mty == T_PTR && i < 63 && (b.entry_nonnull >> (1 + i) as u64 & 1) != 0 {
                    r |= REF_NONNULL;
                }
            } else {
                etys.push(T_PTR);
                r = self.view_ref(c, b, l);
                if r == 0 && (ptys[ptys.len() - 1] & AGG) != 0 && !Lower::is_array(c, b.module, b.local(l).ty) && info.ti.size > 0 && info.ti.size <= REF_BYTES {
                    r = REF_NOALIAS | info.ti.size;
                    self.owned_of_type(c, b.module, b.local(l).ty, self.b.refs.len() as u64, false);
                }
            }
            if b.entry_ranges.len() != 0 && (info.ti.cls == VC_MEM || info.ti.cls == VC_SCALAR && info.ti.mty == T_PTR) {
                let mut wm = b.module;
                let mut wt = b.local(l).ty;
                let wy = Lower::resolved(c, wm, wt, &mut wm, &mut wt);
                if wy.kind == TypeKind::TYPE_REFERENCE {
                    let _ = Lower::resolved(c, wm, wy.as_data.elem, &mut wm, &mut wt);
                }
                let (wk, wbits) = c.mg.wide_int_info(wm, wt);
                if wk != 0 && wbits >= 128 && wbits <= 1024 {
                    let sg = wk == 1;
                    let nlimbs = (wbits + 63) / 64;
                    for e in 0..b.entry_ranges.len() / 3 {
                        if b.entry_ranges[3 * e] >> 1 == l as u64 && (b.entry_ranges[3 * e] & 1) == sg as u64 {
                            let lo = b.entry_ranges[3 * e + 1];
                            let hi = b.entry_ranges[3 * e + 2];
                            let h0 = pk_idx << 40 | T_I64 as u64 << 1 | sg as u64;
                            self.b.field_ranges.push(h0);
                            self.b.field_ranges.push(lo);
                            self.b.field_ranges.push(hi);
                            let upper_const = if !sg || lo as i64 >= 0 {
                                Some(0u64)
                            } else if hi as i64 < 0 {
                                Some(~0u64)
                            } else {
                                Option::<u64>::None
                            };
                            if let Some(uc) = upper_const {
                                for j in 1..nlimbs {
                                    let hj = pk_idx << 40 | (j * 8) as u64 << 8 | T_I64 as u64 << 1;
                                    self.b.field_ranges.push(hj);
                                    self.b.field_ranges.push(uc);
                                    self.b.field_ranges.push(uc);
                                }
                            }
                            break;
                        }
                    }
                }
            }
            self.b.refs.push(r);
            any_ref = any_ref || r != 0;
            pl.push(l);
        }
        if !any_ref {
            self.b.refs.truncate(0);
        }
        if b.returns == 1 && b.entry_ranges.len() != 0 {
            let rinfo = self.li[0];
            if rinfo.ti.cls == VC_SCALAR && is_int(rinfo.ti.mty) {
                for e in 0..b.entry_ranges.len() / 3 {
                    if b.entry_ranges[3 * e] >> 1 == irc::RET_RANGE_LOCAL as u64 {
                        self.b.ranges.push(RET_RANGE_PARAM << 1 | b.entry_ranges[3 * e] & 1);
                        self.b.ranges.push(b.entry_ranges[3 * e + 1]);
                        self.b.ranges.push(b.entry_ranges[3 * e + 2]);
                        break;
                    }
                }
            }
        }
        let ret_mty = if b.returns == 1 && self.li[0].ti.cls == VC_SCALAR && is_int(self.li[0].ti.mty) && self.li[0].ti.mty != T_I128 {
            self.li[0].ti.mty
        } else {
            T_NONE
        };
        for e in 0..b.entry_rels.len() {
            let rec = b.entry_rels[e];
            let p1 = (rec >> 36 & 0xFFFFFF) as u32;
            let p2 = (rec >> 12 & 0xFFFFFF) as u32;
            let mut k1 = NONE;
            let mut k2 = NONE;
            let mut t1 = T_NONE;
            let mut t2 = T_NONE;
            if p1 == irc::REL_RET_LOCAL {
                k1 = REL_RET_PARAM as u32;
                t1 = ret_mty;
            } else {
                for k in 0..pl.len() {
                    if pl[k] == p1 {
                        k1 = k as u32;
                        t1 = etys[k];
                        break;
                    }
                }
            }
            if p2 == irc::REL_RET_LOCAL {
                k2 = REL_RET_PARAM as u32;
                t2 = ret_mty;
            } else {
                for k in 0..pl.len() {
                    if pl[k] == p2 {
                        k2 = k as u32;
                        t2 = etys[k];
                        break;
                    }
                }
            }
            if k1 != NONE && k2 != NONE && k1 != k2 && is_int(t1) && t1 == t2 && t1 != T_I128 {
                let nrec = k1 as u64 << 36 | k2 as u64 << 12 | rec & 0xFFF;
                let mut dup = false;
                for x in 0..self.b.rels.len() {
                    if self.b.rels[x] == nrec {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    self.b.rels.push(nrec);
                }
            }
        }
        // Translate Core IR entry field-range and relational facts into LIR parameter-offset encodings.
        for e in 0..b.entry_field_ranges.len() / 3 {
            let head = b.entry_field_ranges[3 * e];
            let pid = (head >> 1) as irc::PlaceId;
            let sg = head & 1;
            let (pk, off, mty) = self.param_field_at(c, b, &pl, &etys, pid);
            if pk != NONE && mty != T_NONE {
                let nhead = pk as u64 << 40 | off as u64 << 8 | mty as u64 << 1 | sg;
                let lo = b.entry_field_ranges[3 * e + 1];
                let hi = b.entry_field_ranges[3 * e + 2];
                let mut dup = false;
                for x in 0..self.b.field_ranges.len() / 3 {
                    if self.b.field_ranges[3 * x] == nhead && self.b.field_ranges[3 * x + 1] == lo && self.b.field_ranges[3 * x + 2] == hi {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    self.b.field_ranges.push(nhead);
                    self.b.field_ranges.push(lo);
                    self.b.field_ranges.push(hi);
                }
            }
        }
        for k in 0..pl.len() {
            let l = pl[k];
            if l == NONE {
                continue;
            }
            if k < self.b.refs.len() && (self.b.refs[k] & REF_INNER) != 0 && (self.b.refs[k] & REF_BYTES) != 0 {
                continue;
            }
            let info = self.li[l as usize];
            if info.ti.cls == VC_MEM || info.ti.cls == VC_SCALAR && info.ti.mty == T_PTR {
                self.seed_len_range(c, k as u64, b.module, b.local(l).ty);
            }
        }
        for e in 0..b.entry_field_rels.len() {
            let rec = b.entry_field_rels[e];
            let lf = (rec & irc::FREL_L_FIELD) != 0;
            let rf = (rec & irc::FREL_R_FIELD) != 0;
            let id1 = (rec >> irc::FREL_L_SHIFT & irc::FREL_ID_MASK) as u32;
            let id2 = (rec >> irc::FREL_R_SHIFT & irc::FREL_ID_MASK) as u32;
            let (mut k1, mut off1, mut t1) = (NONE, 0u32, T_NONE);
            if lf {
                let (fk, fo, ft) = self.param_field_at(c, b, &pl, &etys, id1);
                k1 = fk;
                off1 = fo;
                t1 = ft;
            } else if id1 == irc::REL_RET_LOCAL {
                k1 = FREL_RET;
                t1 = ret_mty;
            } else {
                for k in 0..pl.len() {
                    if pl[k] == id1 {
                        k1 = k as u32;
                        t1 = etys[k];
                        break;
                    }
                }
            }
            let (mut k2, mut off2, mut t2) = (NONE, 0u32, T_NONE);
            if rf {
                let (fk, fo, ft) = self.param_field_at(c, b, &pl, &etys, id2);
                k2 = fk;
                off2 = fo;
                t2 = ft;
            } else if id2 == irc::REL_RET_LOCAL {
                k2 = FREL_RET;
                t2 = ret_mty;
            } else {
                for k in 0..pl.len() {
                    if pl[k] == id2 {
                        k2 = k as u32;
                        t2 = etys[k];
                        break;
                    }
                }
            }
            if k1 != NONE && k2 != NONE && (lf || rf) && is_int(t1) && t1 == t2 && t1 != T_I128 && off1 as u64 <= FREL_OFF_MASK && off2 as u64 <= FREL_OFF_MASK && (k1 == FREL_RET || k1 as u64 < FREL_K_MASK) && (k2 == FREL_RET || k2 as u64 < FREL_K_MASK) {
                let w0 = ast::pick(lf, FREL_IS_FIELD, 0u64) | k1 as u64 << FREL_K_SHIFT | off1 as u64 << FREL_OFF_SHIFT | t1 as u64 << 9 | rec & 0x1FF;
                let w1 = ast::pick(rf, FREL_IS_FIELD, 0u64) | k2 as u64 << FREL_K_SHIFT | off2 as u64 << FREL_OFF_SHIFT;
                let mut dup = false;
                for x in 0..self.b.field_rels.len() / 2 {
                    if self.b.field_rels[2 * x] == w0 && self.b.field_rels[2 * x + 1] == w1 {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    self.b.field_rels.push(w0);
                    self.b.field_rels.push(w1);
                }
            }
        }
        let mut tys = replace(&mut self.ls.en_tys, Vector::<TypeId>::new());
        tys.truncate(0);
        for r in 0..b.returns {
            tys.push(b.local(r).ty);
        }
        let mut ret = self.rets_code(c, b.module, &tys);
        self.ls.en_tys = tys;
        if ret == NONE {
            self.ls.en_ptys = ptys;
            self.ls.en_etys = etys;
            self.ls.en_pl = pl;
            return false;
        }
        if (b.entry_nonnull & 1) != 0 && (ret & AGG) == 0 && (ret & 0xFF) == T_PTR as u32 {
            ret |= SIG_NONNULL;
        }
        if (ret & AGG) != 0 {
            etys.push(T_PTR);
        }
        // Finalize signature, emit optional runtime SIMD multi-version dispatch, and seed entry zeros.
        self.b.sig = self.b.signature(ptys[0..ptys.len()], ptys.len() as u32, variadic, ret);
        let b0 = self.b.add_block(etys[0..etys.len()]);
        for k in 0..self.order.len() {
            self.lblk[self.order[k] as usize] = self.block();
        }
        self.b.begin(b0);
        let copies = replace(&mut c.disp, Vector::<String>::new());
        let mut takes = Vector::<u32>::new();
        if copies.len() != 0 && Lower::p(c).native {
            let la = self.symaddr(SIMD_LV, SK_DATA);
            let lvl = self.inst(O_ALOAD, T_I8, MO_RELAXED, la, VNONE, 0);
            for i in 0..copies.len() {
                let t = self.block();
                let raw = c.disp_k[i];
                let cmp = ast::pick((raw & 0x100) != 0, C_EQ, C_UGE);
                let at = self.icmp(cmp, lvl, self.iconst(T_I8, raw & 0xFF));
                self.split(at, t, true);
                takes.push(t);
            }
        }
        self.cur = self.virt;
        if self.cv.len() <= self.var_ty.len() {
            self.cv.resize_default(self.var_ty.len() + 1);
            self.wpos.resize_default(self.var_ty.len() + 1);
        }
        for v in 0..self.var_ty.len() + 1 {
            self.wpos.index_mut(v).truncate(0);
        }
        self.new_view();
        for v in 0..self.var_ty.len() + 2 {
            let t = if v < self.var_ty.len() {
                self.var_ty[v]
            } else if v == self.var_ty.len() {
                T_I32
            } else {
                self.ptr_int()
            };
            if self.zeros.contains_key(&(t as u32)) {
                continue;
            }
            let z = if is_vec(t) {
                let w = self.b.words.len() as u32;
                let nw = (type_bytes(t, self.pkg.ptr_bytes) + 7) / 8;
                self.b.words.resize_default(self.b.words.len() + nw as usize);
                self.inst(O_WCONST, t, 0, w, nw, VNONE)
            } else if is_float(t) {
                self.fconst(t, 0)
            } else {
                self.iconst(t, 0)
            };
            self.zeros.insert(t, z);
        }
        // Bind incoming parameters to SSA vars or stack slots and plan non-overlapping local slot sharing.
        for k in 0..pl.len() {
            let v = self.b.param(b0, k as u32);
            let l = pl[k];
            if l == NONE {
                self.env = v;
                continue;
            }
            let info = self.li[l as usize];
            if info.kind == LK_VAR {
                self.write_var(info.var, v);
            } else if info.ti.cls == VC_SCALAR {
                let a = self.new_slot(info.ti);
                self.li.index_mut(l as usize).addr = a;
                self.store(v, a, 0, false);
            } else if b.local(l).is_mutable && Lower::is_array(c, b.module, b.local(l).ty) {
                let a = self.new_slot(info.ti);
                self.memcpy(a, v, info.ti.size);
                self.li.index_mut(l as usize).addr = a;
            } else {
                self.li.index_mut(l as usize).addr = v;
            }
        }
        if (ret & AGG) != 0 {
            self.ret_ptr = self.b.param(b0, pl.len() as u32);
            self.b.seed_ret_flags &= ~(RET_FLOAT_NONNAN | RET_FLOAT_FINITE | RET_FLOAT_NONNEG | RET_FLOAT_NONEG0);
        } else if !float_like((ret & 0xFF) as u8) {
            self.b.seed_ret_flags &= ~(RET_FLOAT_NONNAN | RET_FLOAT_FINITE | RET_FLOAT_NONNEG | RET_FLOAT_NONEG0);
        }
        for fp in 0..b.float_params.len() {
            let entry = b.float_params[fp];
            let loc = entry & 0x00FFFFFF;
            let ff = (entry >> 24) as u16 & 0xF;
            if ff == 0 {
                continue;
            }
            for k in 0..pl.len() {
                if pl[k] == loc {
                    let pv = self.b.param(b0, k as u32);
                    if float_like(self.vty(pv)) {
                        let _ = self.inst(O_ASSUME, T_NONE, AK_FLOAT | ff, pv, VNONE, VNONE);
                    }
                    break;
                }
            }
        }
        if b.field_facts.len() != 0 {
            self.emit_field_facts(c, b, b0, &pl);
        }
        let mut share = replace(&mut self.ls.sh_out, Vector::<u32>::new());
        let mut ss = replace(&mut self.ls.sh_scratch, ShareScratch::new());
        self.share_plan(b, &mut share, &mut ss);
        self.ls.sh_scratch = ss;
        for l in 0..self.li.len() {
            let info = self.li[l];
            if info.kind != LK_MEM || info.addr != VNONE {
                continue;
            }
            let a = if l as u32 < b.returns && b.returns == 1 && self.ret_ptr != VNONE {
                self.ret_ptr
            } else if l as u32 < b.returns && self.ret_ptr != VNONE {
                self.ptradd(self.ret_ptr, VNONE, 0, self.ret_off[l])
            } else if share[l] != NONE && share[l] != l as u32 {
                self.li[share[l] as usize].addr
            } else {
                let sl_a = self.new_slot(info.ti);
                if share[l] == NONE {
                    let om = self.owned_slot_mask(c, b.module, b.local(l as u32).ty);
                    if om != 0 {
                        let sid = self.b.insts[sl_a as usize].a as usize;
                        self.b.slots.index_mut(sid).owned_mask = om;
                    }
                }
                sl_a
            };
            self.li.index_mut(l).addr = a;
        }
        self.ls.sh_out = share;
        if c.ticks_on(b) {
            self.spc = self.var_ty.len() as u32;
            self.var_ty.push(T_I32);
            let n = self.iconst(T_I32, 0);
            self.write_var(self.spc, n);
        }
        let e = self.edge(self.lblk[b.entry as usize], self.virt, b.entry);
        let _ = self.inst(O_JMP, T_NONE, 0, e, VNONE, VNONE);
        let mut ps = Vector::<Value>::new();
        for k in 0..ast::pick(takes.len() != 0, etys.len(), 0) {
            ps.push(self.b.param(b0, k as u32));
        }
        for i in 0..takes.len() {
            self.b.begin(takes[i]);
            let k = self.sym(&copies[i], SK_FUNC);
            let at = self.b.pool_list(ps[0..ps.len()]);
            let rty = ast::pick((ret & AGG) != 0, T_NONE, ret as u8);
            let r = self.inst(O_CALL, rty, ps.len() as u16, k, self.b.sig, at);
            if self.noret {
                let _ = self.inst(O_UNREACHABLE, T_NONE, 0, VNONE, VNONE, VNONE);
            } else {
                let _ = self.inst(O_RET, T_NONE, 0, ast::pick(rty != T_NONE, r, VNONE), VNONE, VNONE);
            }
        }
        let _ = cap_base;
        self.ls.en_ptys = ptys;
        self.ls.en_etys = etys;
        self.ls.en_pl = pl;
        return true;
    }

    // Shares stack slots across non-overlapping `ST_STORAGE_LIVE`/`ST_STORAGE_DEAD` locals; locals with `TM_DROP` are excluded because drops run past `ST_STORAGE_DEAD`.
    fn share_plan(self: &mut Self, b: &irc::CoreBody, out: &mut Vector<u32>, ss: &mut ShareScratch) {
        let nl = self.li.len();
        fill(out, nl, NONE);
        fill(&mut self.dropped, nl, false);
        for bi in 0..b.blocks_len() {
            let bb = b.block_ref(bi as u32);
            if bb.term.kind == irc::TM_DROP && b.place(bb.term.a).base as usize < nl {
                self.dropped[b.place(bb.term.a).base as usize] = true;
            }
        }
        fill(&mut ss.ci, nl, NONE);
        fill(&mut ss.seen, nl, 0);
        for si in 0..b.stmts_len() {
            let s = b.stmt_ref(si as u32);
            if (s.kind == irc::ST_STORAGE_LIVE || s.kind == irc::ST_STORAGE_DEAD) && s.a as usize < nl {
                ss.seen[s.a as usize] |= ast::pick(s.kind == irc::ST_STORAGE_LIVE, 1u8, 2u8);
            }
        }
        ss.cands.truncate(0);
        for l in 0..nl {
            let info = self.li[l];
            if ss.seen[l] == 3 && !self.dropped[l] && info.kind == LK_MEM && info.addr == VNONE && l as u32 >= b.returns && ss.cands.len() < SHARE_MAX {
                ss.ci[l] = ss.cands.len() as u32;
                ss.cands.push(l as u32);
            }
        }
        if ss.cands.len() < 2 {
            return;
        }
        let nb = b.blocks_len();
        fill(&mut ss.live_in, nb, 0);
        fill(&mut ss.keep, nb, ~0u64);
        fill(&mut ss.born, nb, 0);
        for k in 0..nb {
            let bb = b.block_ref(k as u32);
            for q in 0..bb.stmt_len {
                let s = b.stmt_ref(bb.stmt_start + q);
                if s.a as usize >= nl || ss.ci[s.a as usize] == NONE {
                    continue;
                }
                let bit = 1u64 << ss.ci[s.a as usize] as u64;
                if s.kind == irc::ST_STORAGE_LIVE {
                    ss.born[k] |= bit;
                } else if s.kind == irc::ST_STORAGE_DEAD {
                    ss.keep[k] &= ~bit;
                    ss.born[k] &= ~bit;
                }
            }
        }
        fill(&mut ss.conf, ss.cands.len(), 0);
        for _ in 0..SHARE_MAX * nb + 1 {
            let mut changed = false;
            for k in 0..nb {
                let cur = ss.live_in[k] & ss.keep[k] | ss.born[k];
                for e in self.sat[k]..self.sat[k + 1] {
                    let t = self.sl[e as usize] as usize;
                    if (ss.live_in[t] | cur) != ss.live_in[t] {
                        ss.live_in[t] |= cur;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        for k in 0..nb {
            Lower::share_walk(b, k, ss.live_in[k], &ss.ci, &mut ss.conf);
        }
        ss.heads.truncate(0);
        ss.members.truncate(0);
        for j in 0..ss.cands.len() {
            let l = ss.cands[j];
            let ti = self.li[l as usize].ti;
            let mut g = NONE;
            for h in 0..ss.heads.len() {
                let hi = self.li[ss.heads[h] as usize].ti;
                if hi.size == ti.size && hi.align == ti.align && (ss.conf[j] & ss.members[h]) == 0 {
                    g = h as u32;
                    break;
                }
            }
            if g == NONE {
                ss.heads.push(l);
                ss.members.push(1u64 << j as u64);
                out[l as usize] = l;
            } else {
                ss.members[g as usize] |= 1u64 << j as u64;
                out[l as usize] = ss.heads[g as usize];
            }
        }
    }

    const fn share_walk(b: &irc::CoreBody, k: usize, live: u64, ci: &Vector<u32>, conf: &mut Vector<u64>) {
        let bb = b.block_ref(k as u32);
        let mut cur = live;
        Lower::share_meet(cur, conf);
        for q in 0..bb.stmt_len {
            let s = b.stmt_ref(bb.stmt_start + q);
            if s.a as usize >= ci.len() || ci[s.a as usize] == NONE {
                continue;
            }
            let bit = 1u64 << ci[s.a as usize] as u64;
            if s.kind == irc::ST_STORAGE_LIVE {
                cur |= bit;
                Lower::share_meet(cur, conf);
            } else if s.kind == irc::ST_STORAGE_DEAD {
                cur &= ~bit;
            }
        }
    }

    const fn share_meet(cur: u64, conf: &mut Vector<u64>) {
        for j in 0..conf.len() {
            if (cur >> j as u64 & 1) != 0 {
                conf[j] |= cur;
            }
        }
    }

    pub(module) const fn dead_stores(self: &mut Self, a: Value, escaped: bool) {
        if a == VNONE || (a & (VPARAM | VFLAG)) != 0 || self.b.insts[a as usize].op != O_SLOTADDR {
            return;
        }
        let s = self.b.insts[a as usize].a;
        let bk = self.b.blocks[self.b.current() as usize];
        let mut i = bk.start + bk.len;
        while i > bk.start {
            i -= 1;
            let t = self.b.insts[i as usize];
            if t.op == O_STORE {
                if slot_of(&self.b, t.a) == s && (t.aux & MEM_VOLATILE) == 0 {
                    self.b.insts[i as usize] = Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: VNONE };
                }
                continue;
            }
            if t.op == O_MEMSET && slot_of(&self.b, t.a) == s {
                self.b.insts[i as usize] = Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: VNONE };
                continue;
            }
            if t.op == O_MEMCPY {
                if slot_of(&self.b, t.a) == s {
                    self.b.insts[i as usize] = Inst { op: O_ICONST, ty: T_I8, aux: 0, a: 0, b: 0, c: VNONE };
                    continue;
                }
                let ss = slot_of(&self.b, t.b);
                if ss == s || escaped && ss == NONE {
                    return;
                }
                continue;
            }
            if t.op == O_LOAD {
                let ls = slot_of(&self.b, t.a);
                if ls == s || escaped && ls == NONE {
                    return;
                }
                continue;
            }
            if writes_memory(t) || is_terminator(t.op) || t.op == O_PANIC {
                return;
            }
        }
    }

    pub(module) fn new_slot(self: &mut Self, ti: TyI) Value {
        let s = self.b.slot(ast::pick(ti.size == 0, 1u32, ti.size), log2(ti.align) as u8);
        return self.inst(O_SLOTADDR, T_PTR, 0, s, VNONE, VNONE);
    }

    // Lowers interleaved SIMD loads (`load == true`) and stores for `[simd<T, N>; K]` (`K` in 2..=4).
    // Uses AArch64 NEON `vldK`/`vstK` intrinsics when 16-byte aligned in width; otherwise falls back
    // to target-independent lane extraction/insertion into temporary stack buffers.
    pub(module) fn simd_interleaved(
        self: &mut Self,
        c: &mut cbe::CEmit,
        b: &irc::CoreBody,
        rv: irc::Rvalue,
        dst: Value,
        load: bool,
    ) bool {
        let p = self.operand(c, b, b.oper_arg(rv.a as usize));
        if p == VNONE {
            return false;
        }
        let aty = if load {
            rv.target
        } else {
            Lower::op_ty(b, b.oper_arg((rv.a + 1) as usize))
        };
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        let ay = Lower::resolved(c, b.module, aty, &mut rm, &mut rt);
        if ay.kind != TypeKind::TYPE_ARRAY {
            return self.fail("simd-interleaved");
        }
        let k = c.mg.arr_len(rm, &ay) as u32;
        let mut vm: ModuleId = 0;
        let mut vty = TYPE_NONE;
        let vy = Lower::resolved(c, rm, ay.as_data.arr.elem, &mut vm, &mut vty);
        if vy.kind != TypeKind::TYPE_SIMD || k < 2 || k > 4 {
            return self.fail("simd-interleaved");
        }
        let n = c.mg.arr_len(vm, &vy) as u32;
        let mut vti = TyI { cls: 0, mty: 0, size: 0, align: 0 };
        if !self.ty(c, vm, vty, &mut vti) {
            return false;
        }
        let mut ati = TyI { cls: 0, mty: 0, size: 0, align: 0 };
        if !self.ty(c, b.module, aty, &mut ati) {
            return false;
        }
        let src_arr = if load {
            VNONE
        } else {
            self.operand_addr(c, b, b.oper_arg((rv.a + 1) as usize), ati)
        };
        if !load && src_arr == VNONE {
            return false;
        }
        let vb = vti.size;
        let eb = vb / n;
        let is_a64_neon = cf::has(c.fs, cf::F_NEON);
        if is_a64_neon && vb >= 16 && (vb & 15) == 0 {
            let chunks = vb / 16;
            let v16 = vec_type(T_I8, 16);
            let sym = if load {
                if k == 2 {
                    switch eb {
                        1 => "vld2q_u8",
                        2 => "vld2q_u16",
                        4 => "vld2q_u32",
                        _ => "vld2q_u64",
                    }
                } else if k == 3 {
                    switch eb {
                        1 => "vld3q_u8",
                        2 => "vld3q_u16",
                        4 => "vld3q_u32",
                        _ => "vld3q_u64",
                    }
                } else {
                    switch eb {
                        1 => "vld4q_u8",
                        2 => "vld4q_u16",
                        4 => "vld4q_u32",
                        _ => "vld4q_u64",
                    }
                }
            } else {
                if k == 2 {
                    switch eb {
                        1 => "vst2q_u8",
                        2 => "vst2q_u16",
                        4 => "vst2q_u32",
                        _ => "vst2q_u64",
                    }
                } else if k == 3 {
                    switch eb {
                        1 => "vst3q_u8",
                        2 => "vst3q_u16",
                        4 => "vst3q_u32",
                        _ => "vst3q_u64",
                    }
                } else {
                    switch eb {
                        1 => "vst4q_u8",
                        2 => "vst4q_u16",
                        4 => "vst4q_u32",
                        _ => "vst4q_u64",
                    }
                }
            };
            if load {
                let mut lvs = Vector::<(u32, u8)>::with_capacity(k as usize);
                for ch in 0..k {
                    lvs.push((ch * 16, v16));
                }
                let lt = self.layout(k * 16, 4, &lvs);
                let atys: []u32 = [T_PTR as u32];
                let sg = self.b.signature(atys, 1, false, AGG | lt);
                let fk = self.sym(sym, SK_FUNC);
                let tmp = if chunks > 1 {
                    self.new_slot(TyI { cls: VC_MEM, mty: T_NONE, size: k * 16, align: 16 })
                } else {
                    dst
                };
                for ci in 0..chunks {
                    let sp = if ci == 0 {
                        p
                    } else {
                        self.inst(O_PTRADD, T_PTR, 0, p, VNONE, ci * k * 16)
                    };
                    let all: []Value = [sp, tmp];
                    let ap = self.b.pool_list(all);
                    let _ = self.inst(O_CALL, T_NONE, 2, fk, sg, ap);
                    if chunks > 1 {
                        for ch in 0..k {
                            let part = self.inst(O_LOAD, v16, 4, tmp, VNONE, ch * 16);
                            let _ = self.inst(O_STORE, T_NONE, 4, dst, part, ch * vb + ci * 16);
                        }
                    }
                }
                return true;
            } else {
                let mut atys = Vector::<u32>::with_capacity((k + 1) as usize);
                atys.push(T_PTR);
                for _ch in 0..k {
                    atys.push(v16);
                }
                let sg = self.b.signature(atys[0..atys.len()], k + 1, false, T_NONE);
                let fk = self.sym(sym, SK_FUNC);
                for ci in 0..chunks {
                    let dp = if ci == 0 {
                        p
                    } else {
                        self.inst(O_PTRADD, T_PTR, 0, p, VNONE, ci * k * 16)
                    };
                    let mut all = Vector::<Value>::with_capacity((k + 1) as usize);
                    all.push(dp);
                    for ch in 0..k {
                        all.push(self.inst(O_LOAD, v16, 0, src_arr, VNONE, ch * vb + ci * 16));
                    }
                    let ap = self.b.pool_list(all[0..all.len()]);
                    let _ = self.inst(O_CALL, T_NONE, (k + 1) as u16, fk, sg, ap);
                }
                return true;
            }
        }
        let vt = vti.mty;
        if vti.cls != VC_SCALAR || !is_vec(vt) {
            return self.fail("simd-interleaved-vty");
        }
        let shuf_op = irc::simd_op_code(irc::SIMD_SHUFFLE) as u16;
        if load {
            let mut raw: [Value; 4] = [VNONE; 4];
            for ch in 0..k {
                raw[ch as usize] = self.inst(O_LOAD, vt, 0, p, VNONE, ch * vb);
            }
            let mut out: [Value; 4] = [VNONE; 4];
            if k == 2 {
                out[0] = self.vshuf_stride2(shuf_op, vt, raw[0], raw[1], n, 0);
                out[1] = self.vshuf_stride2(shuf_op, vt, raw[0], raw[1], n, 1);
            } else if k == 4 {
                let e01 = self.vshuf_stride2(shuf_op, vt, raw[0], raw[1], n, 0);
                let o01 = self.vshuf_stride2(shuf_op, vt, raw[0], raw[1], n, 1);
                let e23 = self.vshuf_stride2(shuf_op, vt, raw[2], raw[3], n, 0);
                let o23 = self.vshuf_stride2(shuf_op, vt, raw[2], raw[3], n, 1);
                out[0] = self.vshuf_stride2(shuf_op, vt, e01, e23, n, 0);
                out[2] = self.vshuf_stride2(shuf_op, vt, e01, e23, n, 1);
                out[1] = self.vshuf_stride2(shuf_op, vt, o01, o23, n, 0);
                out[3] = self.vshuf_stride2(shuf_op, vt, o01, o23, n, 1);
            } else {
                for ch in 0..3u32 {
                    let l1 = self.b.pool.len() as u32;
                    self.b.pool.push(n);
                    for i in 0..n {
                        let pos = 3 * i + ch;
                        self.b.pool.push(ast::pick(pos < 2 * n, pos, 0u32));
                    }
                    let a1: []Value = [raw[0], raw[1]];
                    let ab = self.vop(shuf_op, vt, a1, l1);
                    let l2 = self.b.pool.len() as u32;
                    self.b.pool.push(n);
                    for i in 0..n {
                        let pos = 3 * i + ch;
                        self.b.pool.push(
                            if pos < 2 * n {
                                i
                            } else {
                                n + (pos - 2 * n)
                            },
                        );
                    }
                    let a2: []Value = [ab, raw[2]];
                    out[ch as usize] = self.vop(shuf_op, vt, a2, l2);
                }
            }
            for ch in 0..k {
                let _ = self.inst(O_STORE, T_NONE, 0, dst, out[ch as usize], ch * vb);
            }
            return true;
        } else {
            let mut inp: [Value; 4] = [VNONE; 4];
            for ch in 0..k {
                inp[ch as usize] = self.inst(O_LOAD, vt, 0, src_arr, VNONE, ch * vb);
            }
            let mut out: [Value; 4] = [VNONE; 4];
            if k == 2 {
                out[0] = self.inst(O_VZIPLO, vt, 0, inp[0], inp[1], VNONE);
                out[1] = self.inst(O_VZIPHI, vt, 0, inp[0], inp[1], VNONE);
            } else if k == 4 {
                let a0 = self.inst(O_VZIPLO, vt, 0, inp[0], inp[2], VNONE);
                let a1 = self.inst(O_VZIPHI, vt, 0, inp[0], inp[2], VNONE);
                let b0 = self.inst(O_VZIPLO, vt, 0, inp[1], inp[3], VNONE);
                let b1 = self.inst(O_VZIPHI, vt, 0, inp[1], inp[3], VNONE);
                out[0] = self.inst(O_VZIPLO, vt, 0, a0, b0, VNONE);
                out[1] = self.inst(O_VZIPHI, vt, 0, a0, b0, VNONE);
                out[2] = self.inst(O_VZIPLO, vt, 0, a1, b1, VNONE);
                out[3] = self.inst(O_VZIPHI, vt, 0, a1, b1, VNONE);
            } else {
                for ch in 0..3u32 {
                    let l1 = self.b.pool.len() as u32;
                    self.b.pool.push(n);
                    for j in 0..n {
                        let pos = ch * n + j;
                        let cidx = pos % 3;
                        let lane = pos / 3;
                        self.b.pool.push(ast::pick(cidx < 2, cidx * n + lane, 0u32));
                    }
                    let a1: []Value = [inp[0], inp[1]];
                    let ab = self.vop(shuf_op, vt, a1, l1);
                    let l2 = self.b.pool.len() as u32;
                    self.b.pool.push(n);
                    for j in 0..n {
                        let pos = ch * n + j;
                        let cidx = pos % 3;
                        let lane = pos / 3;
                        self.b.pool.push(ast::pick(cidx < 2, j, n + lane));
                    }
                    let a2: []Value = [ab, inp[2]];
                    out[ch as usize] = self.vop(shuf_op, vt, a2, l2);
                }
            }
            for ch in 0..k {
                let _ = self.inst(O_STORE, T_NONE, 0, p, out[ch as usize], ch * vb);
            }
            return true;
        }
    }

    fn vshuf_stride2(self: &mut Self, shuf_op: u16, vt: u8, a: Value, b: Value, n: u32, off: u32) Value {
        let lanes = self.b.pool.len() as u32;
        self.b.pool.push(n);
        for i in 0..n {
            self.b.pool.push(2 * i + off);
        }
        let args: []Value = [a, b];
        return self.vop(shuf_op, vt, args, lanes);
    }

    pub(module) fn pack(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, tys: &Vector<TypeId>) u32 {
        self.ret_off.truncate(0);
        let mut off: u32 = 0;
        let mut al: u32 = 1;
        let mut any = false;
        let mut known = true;
        let mut leaves = Vector::<(u32, u8)>::new();
        for r in 0..tys.len() {
            let mut ti = TyI { cls: 0 };
            if !self.ty(c, m, tys[r], &mut ti) {
                return NONE;
            }
            if ti.cls == VC_ZST {
                self.ret_off.push(0);
                continue;
            }
            any = true;
            off = round_up(off, ti.align);
            self.ret_off.push(off);
            known = known && (off + ti.size > 64 || self.leaves(c, m, tys[r], off, &mut leaves, 1));
            off += ti.size;
            al = ast::pick(ti.align > al, ti.align, al);
        }
        if !any {
            return NONE;
        }
        let size = round_up(off, al);
        if size > 64 || !known {
            leaves.truncate(0);
        }
        return self.layout(size, log2(al), &leaves);
    }

    pub(module) fn loc_at(self: &mut Self, c: &cbe::CEmit, pos: u32) u32 {
        let p = Lower::p(c);
        let m = self.m as usize;
        if m >= p.lines.len() || pos as usize >= p.modules.at(m).source.len() {
            return 0;
        }
        let ls = &p.lines[m];
        let mut lo: usize = 0;
        let mut hi = ls.len();
        let last = self.loc_line as usize;
        if self.loc_m == self.m && last < hi && ls[last] <= pos {
            lo = last;
            let mut step: usize = 1;
            while lo + step < hi && ls[lo + step] <= pos {
                lo += step;
                step *= 2;
            }
            if lo + step < hi {
                hi = lo + step;
            }
        }
        while hi - lo > 1 {
            let mid = (lo + hi) / 2;
            if ls[mid] <= pos {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        let col = pos - ls[lo] + 1;
        self.loc_m = self.m;
        self.loc_line = lo as u32;
        return self.b.loc(Loc { file: self.file, line: lo as u32 + 1, col: col });
    }

    // Resolves a Core IR place and its projection chain (deref, field, downcast, index) into a `PlaceRef`.
    // Preserves `packed`, `in_union` (disables TBAA), and `secret` propagation across projections,
    // and replaces zero-sized projected places with canonical aligned sentinels unless dereferenced.
    pub(module) fn place(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, pid: u32, out: &mut PlaceRef) bool {
        let pl = b.place(pid);
        let l = pl.base;
        let info = self.li[l as usize];
        let mut cur = PlaceRef {
            kind: PR_MEM,
            var: NONE,
            addr: VNONE,
            m: b.module,
            t: b.local(l).ty,
            ti: info.ti,
            packed: false,
        };
        let mut ptr_val = VNONE;
        if info.kind == LK_VAR {
            if pl.proj_len == 0 {
                cur.kind = PR_VAR;
                cur.var = info.var;
                *out = cur;
                return true;
            }
            ptr_val = self.read_var(info.var, self.cur);
        } else if info.kind == LK_MEM {
            cur.addr = info.addr;
        } else if info.kind == LK_ZST {
            cur.kind = PR_ZST;
            cur.addr = self.sentinel(c, b.module, b.local(l).ty);
        } else if info.kind == LK_STATIC {
            let mut v = VNONE;
            if !self.static_ref(c, b, l, &mut v, &mut cur.addr) {
                return false;
            }
            if v != VNONE {
                if pl.proj_len == 0 {
                    cur.kind = PR_VAL;
                    cur.addr = v;
                    *out = cur;
                    return true;
                }
                ptr_val = v;
            }
            if info.ti.cls == VC_ZST {
                cur.kind = PR_ZST;
                cur.addr = self.sentinel(c, b.module, b.local(l).ty);
            }
        } else {
            let k = l - (b.returns + b.args - self.ncaps(b));
            let fa = self.cap_off(c, b, k);
            if fa == NONE {
                return self.fail("capture");
            }
            cur.addr = self.ptradd(self.env, VNONE, 0, fa);
            if info.byref {
                cur.addr = self.load(T_PTR, cur.addr, 0, false);
            }
            if info.ti.cls == VC_ZST {
                cur.kind = PR_ZST;
                cur.addr = self.sentinel(c, b.module, b.local(l).ty);
            }
        }
        // Walk projections left-to-right, materializing pointer hops and accumulating memory flags.
        let mut variant = NODE_NONE;
        let mut pat_m: ModuleId = 0;
        let mut pat_t = TYPE_NONE;
        let mut vbase: u32 = 0;
        for i in 0..pl.proj_len {
            let pj = b.proj(pl.proj_start + i);
            if i == 0 && cur.t == TYPE_NONE && self.upack.contains_key(&l) {
                let o0 = (*self.upack.get(&l).unwrap() & 0xFFFFFFFF) as u32;
                if pj.kind != irc::PJ_FIELD {
                    return self.fail("untyped-projection");
                }
                cur.addr = self.ptradd(cur.addr, VNONE, 0, self.uoffs[(o0 + pj.data) as usize]);
                cur.t = pj.ty;
                if !self.ty(c, b.module, pj.ty, &mut cur.ti) {
                    return false;
                }
                continue;
            }
            if pj.kind == irc::PJ_DEREF {
                cur.addr = if ptr_val != VNONE {
                    ptr_val
                } else {
                    self.load_tagged(T_PTR, cur.addr, 0, cur.packed, self.tag_of(T_PTR, cur.in_union))
                };
                ptr_val = VNONE;
                cur.packed = false;
                cur.in_union = false;
                variant = NODE_NONE;
            } else if pj.kind == irc::PJ_FIELD || pj.kind == irc::PJ_DOWNCAST {
                let mut rm = cur.m;
                let mut rt = cur.t;
                for _ in 0..4 {
                    let y = Lower::resolved(c, cur.m, cur.t, &mut rm, &mut rt);
                    if y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE {
                        break;
                    }
                    cur.addr = if ptr_val != VNONE {
                        ptr_val
                    } else {
                        self.load_tagged(T_PTR, cur.addr, 0, cur.packed, self.tag_of(T_PTR, cur.in_union))
                    };
                    ptr_val = VNONE;
                    cur.packed = false;
                    cur.in_union = false;
                    cur.m = rm;
                    cur.t = y.as_data.elem;
                }
                if ptr_val != VNONE {
                    return self.fail("place-pointer");
                }
                let _ = Lower::resolved(c, cur.m, cur.t, &mut rm, &mut rt);
                if pj.kind == irc::PJ_DOWNCAST {
                    let mut el = EnumL { ok: false };
                    if !self.enum_of(c, rm, rt, &mut el) {
                        return self.fail("downcast");
                    }
                    variant = pj.sub;
                    vbase = el.payload_off;
                    cur.addr = self.ptradd(cur.addr, VNONE, 0, el.payload_off);
                } else {
                    let mut f = FIELD_NONE;
                    if !self.member(c, rm, rt, pj, variant, &mut f) {
                        return false;
                    }
                    if f.t != TYPE_NONE && Lower::ast(c, f.m).type_at(f.t).has_pat() {
                        pat_m = f.m;
                        pat_t = f.t;
                    }
                    let mut off = f.off;
                    if variant != NODE_NONE {
                        off -= vbase;
                    }
                    cur.secret = cur.secret || Lower::is_secret(c, rm, rt);
                    cur.addr = self.ptradd(cur.addr, VNONE, 0, off);
                    cur.packed = cur.packed || f.packed;
                    cur.in_union = cur.in_union || pj.data == irc::PJ_UNION_FIELD;
                    if pj.data == irc::PJ_UNION_FIELD && c.mg.reaches_dyn(rm, rt) {
                        self.dyn_use(DYN_OUT);
                    }
                    variant = NODE_NONE;
                }
            } else {
                let mut rm = cur.m;
                let mut rt = cur.t;
                let mut y = Lower::resolved(c, cur.m, cur.t, &mut rm, &mut rt);
                for _ in 0..4 {
                    if y.kind != TypeKind::TYPE_REFERENCE {
                        break;
                    }
                    let mut em = rm;
                    let mut et = y.as_data.elem;
                    let ey = Lower::resolved(c, rm, y.as_data.elem, &mut em, &mut et);
                    let mut hop = ey.kind == TypeKind::TYPE_ARRAY || ey.kind == TypeKind::TYPE_SIMD;
                    if ey.kind == TypeKind::TYPE_INSTANCE {
                        let nm = Lower::agg_name(c, em, et);
                        hop = nm == "Array" || nm == "Vector" || nm == "Slice" || nm == "SliceMut";
                    }
                    if !hop {
                        break;
                    }
                    cur.addr = if ptr_val != VNONE {
                        ptr_val
                    } else {
                        self.load_tagged(T_PTR, cur.addr, 0, cur.packed, self.tag_of(T_PTR, cur.in_union))
                    };
                    ptr_val = VNONE;
                    cur.packed = false;
                    cur.in_union = false;
                    rm = em;
                    rt = et;
                    y = ey;
                }
                let mut base = VNONE;
                if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
                    base = if ptr_val != VNONE {
                        ptr_val
                    } else {
                        self.load_tagged(T_PTR, cur.addr, 0, cur.packed, self.tag_of(T_PTR, cur.in_union))
                    };
                    cur.in_union = false;
                } else if ptr_val != VNONE {
                    return self.fail("index-pointer");
                } else if y.kind == TypeKind::TYPE_ARRAY || y.kind == TypeKind::TYPE_SIMD {
                    base = cur.addr;
                } else {
                    let nm = Lower::agg_name(c, rm, rt);
                    let fname = ast::pick(nm == "Array", "data", "ptr");
                    let mut f = FIELD_NONE;
                    if !self.named_field(c, rm, rt, fname, &mut f) {
                        return self.fail("index-storage");
                    }
                    if nm == "Array" {
                        base = self.ptradd(cur.addr, VNONE, 0, f.off);
                    } else {
                        base = self.load_tagged(T_PTR, cur.addr, f.off, cur.packed, self.tag_of(T_PTR, cur.in_union));
                        cur.in_union = false;
                    }
                }
                ptr_val = VNONE;
                let mut eti = TyI { cls: 0 };
                if !self.ty(c, b.module, pj.ty, &mut eti) {
                    return false;
                }
                let ix = if pj.kind == irc::PJ_INDEX_CONST {
                    self.iconst(self.ptr_int(), pj.data)
                } else {
                    let v = self.operand(c, b, pj.data);
                    self.int_to(v, self.ptr_int(), Lower::signed(c, b.module, Lower::op_ty(b, pj.data)))
                };
                cur.addr = self.ptradd(base, ix, eti.size, 0);
                cur.packed = false;
                variant = NODE_NONE;
            }
            cur.m = b.module;
            cur.t = pj.ty;
            if pj.kind != irc::PJ_DOWNCAST {
                if !self.ty(c, b.module, pj.ty, &mut cur.ti) {
                    return false;
                }
            }
            if pat_t != TYPE_NONE {
                cur.m = pat_m;
                cur.t = pat_t;
                pat_t = TYPE_NONE;
            }
        }
        if ptr_val != VNONE {
            return self.fail("place-value");
        }
        cur.kind = ast::pick(cur.ti.cls == VC_ZST, PR_ZST, PR_MEM);
        if cur.kind == PR_ZST && pl.proj_len != 0 && !self.zst_place_kept(c, b, pl) {
            cur.addr = self.sentinel(c, b.module, pl.ty);
        }
        *out = cur;
        return true;
    }

    fn zst_place_kept(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, pl: irc::Place) bool {
        let last = b.proj(pl.proj_start + pl.proj_len - 1);
        if last.kind == irc::PJ_DEREF {
            return true;
        }
        if last.kind != irc::PJ_FIELD {
            return false;
        }
        let mut fm = b.module;
        let mut ft = last.ty;
        let fy = Lower::resolved(c, b.module, last.ty, &mut fm, &mut ft);
        if fy.kind == TypeKind::TYPE_BUILTIN && fy.builtin() == BuiltinType::BT_VOID {
            return false;
        }
        let ownt = if pl.proj_len > 1 {
            b.proj(pl.proj_start + pl.proj_len - 2).ty
        } else {
            b.local(pl.base).ty
        };
        let mut om = b.module;
        let mut ot = ownt;
        let oy = Lower::resolved(c, b.module, ownt, &mut om, &mut ot);
        let mut ostruct = oy.kind == TypeKind::TYPE_STRUCT;
        if oy.kind == TypeKind::TYPE_INSTANCE {
            let oi = *Lower::ast(c, om).instance(oy.as_data.inst);
            ostruct = Lower::ast(c, oi.module).at_const(oi.decl).kind == NodeKind::NODE_STRUCT;
        }
        let mut oti = TyI { cls: 0 };
        return ostruct && self.ty(c, b.module, ownt, &mut oti) && oti.cls != VC_ZST;
    }

    pub(module) const fn ncaps(self: &Self, b: &irc::CoreBody) u32 {
        let mut n: u32 = 0;
        for l in 0..self.li.len() {
            if self.li[l].kind == LK_CAP {
                n += 1;
            }
        }
        let _ = b;
        return n;
    }

    const fn cap_off(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, k: u32) u32 {
        let mut off: u32 = 0;
        let base = b.returns + b.args - self.ncaps(b);
        for i in 0..k + 1 {
            let info = self.li[(base + i) as usize];
            if info.ti.cls == VC_ZST {
                if i == k {
                    return NONE;
                }
                continue;
            }
            let sz = ast::pick(info.byref, self.pkg.ptr_bytes, info.ti.size);
            let al = ast::pick(info.byref, self.pkg.ptr_bytes, info.ti.align);
            off = round_up(off, al);
            if i == k {
                return off;
            }
            off += sz;
        }
        let _ = c;
        return NONE;
    }

    pub(module) fn enum_of(self: &mut Self, c: &mut cbe::CEmit, rm0: ModuleId, rt0: TypeId, out: &mut EnumL) bool {
        let (rm, rt) = self.grounded(c, rm0, rt0);
        let key = Lower::tkey(c, rm, rt);
        if let Some(v) = self.cc.ecache.get(&key) {
            *out = *v;
            return true;
        }
        if !self.enum_of_i(c, rm, rt, out) {
            return false;
        }
        if Lower::same_in_every_body(c, rm, rt) {
            self.cc.ecache.insert(key, *out);
        }
        return true;
    }

    fn enum_of_i(self: &mut Self, c: &mut cbe::CEmit, rm: ModuleId, rt: TypeId, out: &mut EnumL) bool {
        let y = *Lower::ast(c, rm).type_at(rt);
        if y.kind == TypeKind::TYPE_ENUM {
            return self.enum_shape(c, y.module, y.as_data.decl, out);
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *Lower::ast(c, rm).instance(y.as_data.inst);
        let nb = c.mg.push_generics(it.module, Lower::ast(c, it.module).ext(it.decl).aggregate.generics, rm, &it);
        let ok = Lower::ast(c, it.module).at_const(it.decl).kind == NodeKind::NODE_ENUM && self.enum_shape(
            c,
            it.module,
            it.decl,
            out,
        );
        c.mg.pop_subs(nb);
        return ok;
    }

    pub(module) fn enum_bound(self: &mut Self, c: &cbe::CEmit, m: ModuleId, t: TypeId) u32 {
        let mut rm = m;
        let mut rt = t;
        let y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        if y.kind == TypeKind::TYPE_ENUM {
            return self.tag_bound(c, y.module, y.as_data.decl);
        }
        if y.kind != TypeKind::TYPE_INSTANCE {
            return VNONE;
        }
        let it = *Lower::ast(c, rm).instance(y.as_data.inst);
        if Lower::ast(c, it.module).at_const(it.decl).kind != NodeKind::NODE_ENUM {
            return VNONE;
        }
        return self.tag_bound(c, it.module, it.decl);
    }

    fn pat_bound(self: &Self, c: &cbe::CEmit, m: ModuleId, t: TypeId) u32 {
        let mut rm = m;
        let mut rt = t;
        let y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        let (mut lo, mut hi, mut hl, mut hh) = (i128::zero(), i128::zero(), false, false);
        if y.kind != TypeKind::TYPE_BUILTIN || !y.has_pat() || !c.mg.pat_bounds(
            rm,
            y.pat(),
            &mut lo,
            &mut hi,
            &mut hl,
            &mut hh,
        ) || !hh {
            return VNONE;
        }
        let unsigned = bt_is_unsigned(y.builtin());
        if !unsigned && (!hl || lo.is_negative()) || hi.is_negative() || hi.limb(1) != 0 || hi.limb(0) >= VNONE as u64 {
            return VNONE;
        }
        return hi.limb(0) as u32;
    }

    fn tag_bound(self: &mut Self, c: &cbe::CEmit, dm: ModuleId, dn: NodeId) u32 {
        let key = dm as u64 << 32 | dn as u64;
        if let Some(v) = self.cc.bcache.get(&key) {
            return *v;
        }
        let a = Lower::ast(c, dm);
        let ms = a.ext(dn).aggregate.members;
        let pk = Lower::p(c);
        let mut hi: i64 = -1;
        if !a.ext_agg(dn).is_extern && pk.cir != null {
            let it = pk.cir as *mut iri::Interp;
            let mut cur: i64 = -1;
            for k in 0..ms.len {
                // Safety: `pk.cir` points to the package's CTFE interpreter, accessed sequentially within this shard.
                if !unsafe (*it).discr(dm, a.list(ms)[k as usize], cur, &mut cur) || cur < 0 {
                    hi = -1;
                    break;
                }
                hi = hi.max(cur);
            }
        }
        let r = ast::pick(hi < 0 || hi > 0x7FFFFFFF, VNONE, hi as u32);
        self.cc.bcache.insert(key, r);
        return r;
    }

    pub(module) fn sentinel(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId) Value {
        let mut rm = m;
        let mut rt = t;
        let _ = Lower::resolved(c, m, t, &mut rm, &mut rt);
        let lo = c.mg.layout_sub(rm, rt);
        let al: u64 = ast::pick(lo.ok && lo.align > 1, lo.align, 1u64);
        let s = self.sentinel_sym(c, al);
        let k = self.sym_of(s);
        return self.inst(O_SYMADDR, T_PTR, 0, k, 0, VNONE);
    }

    pub(module) fn sentinel_sym(self: &mut Self, c: &mut cbe::CEmit, al: u64) u32 {
        let mut cn = String::new();
        c.sentinel(al, &mut cn);
        self.sbuf.clear();
        self.sbuf.push_str("__sc_zst_");
        self.sbuf.push_u64(al);
        let s = self.pkg.symbol(&self.sbuf, SK_DATA);
        if self.pkg.syms[s as usize].def == NONE {
            let none: []u8 = [];
            let nr: []Reloc = [];
            let _ = self.pkg.add_data(s, 1, log2(al as u32) as u8, false, none, nr);
        }
        return s;
    }

    fn static_ref(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, l: u32, val: &mut Value, addr: &mut Value) bool {
        let d = b.local(l);
        let item = d.item;
        let mut cv: i64 = 0;
        let mut bt = BuiltinType::BT_COUNT;
        if c.mg.fold_param(item.module, item.node, &mut cv, &mut bt) {
            let mt = self.builtin_mty(bt);
            *val = self.iconst(mt, cv as u64);
            return true;
        }
        let mut sym = String::new();
        if item.node == NODE_NONE || !c.mg.const_sym(item.module, item.node, &mut sym) {
            return self.fail("static-sym");
        }
        let ia = Lower::ast(c, item.module).at_const(item.node);
        if ia.kind == NodeKind::NODE_CONST && ia.as_const_def().is_extern && !ia.as_const_def().is_static_mut {
            let key = item.module as u64 << 32 | item.node as u64;
            if let Some(o) = Lower::p(c).extern_objs.get(&key) {
                *addr = self.symaddr(o.as_str(), SK_DATA);
                self.mark_ext(o.as_str());
                return true;
            }
            if let Some(x) = Lower::p(c).extern_ints.get(&key) {
                let mut ti = TyI { cls: 0 };
                if !self.ty(c, b.module, d.ty, &mut ti) {
                    return false;
                }
                if ti.cls == VC_SCALAR && (is_int(ti.mty) && ti.mty != T_I128 || ti.mty == T_PTR) {
                    *val = self.iconst(ti.mty, (*x) as u64);
                    return true;
                }
            }
            self.pend_c = "reads a C header's constant";
            self.pend_name = sym.clone();
        }
        if c.mg.reaches_dyn(b.module, d.ty) {
            self.dyn_use(DYN_OUT);
        }
        if !c.lir_stat_need(b.module, item, d.ty, &sym) {
            return self.fail("static-type");
        }
        if c.is_tls(item) {
            let k = self.sym(&sym, SK_TLS);
            *addr = self.inst(O_SYMADDR, T_PTR, 0, k, 0, VNONE);
        } else {
            *addr = self.symaddr(&sym, SK_DATA);
        }
        if ia.kind == NodeKind::NODE_CONST && ia.as_const_def().is_extern {
            self.mark_ext(&sym);
        }
        return true;
    }

    pub(module) fn read(self: &mut Self, c: &cbe::CEmit, p: PlaceRef) Value {
        if p.kind == PR_VAR {
            return self.read_var(p.var, self.cur);
        }
        if p.kind == PR_VAL {
            return p.addr;
        }
        if p.kind == PR_ZST || p.ti.cls != VC_SCALAR {
            return self.fail_v("read");
        }
        let zo = ast::pick(p.ti.mty == T_I8 && Lower::builtin(c, p.m, p.t) == BuiltinType::BT_BOOL, MEM_BOOL, 0u16);
        let mut ub = ast::pick(zo == 0 && is_int(p.ti.mty), self.enum_bound(c, p.m, p.t), VNONE);
        if zo == 0 && ub == VNONE && is_int(p.ti.mty) && p.ti.mty != T_I128 {
            ub = self.pat_bound(c, p.m, p.t);
        }
        let v = self.load_bounded(
            p.ti.mty,
            p.addr,
            0,
            p.packed,
            self.tag_of_type(c, p.ti.mty, p.m, p.t, p.in_union) | zo,
            ub,
        );
        return if p.secret {
            self.inst(O_SECRET, p.ti.mty, 0, v, VNONE, VNONE)
        } else {
            v
        };
    }

    const fn is_secret(c: &cbe::CEmit, rm: ModuleId, rt: TypeId) bool {
        if c.mg.secret.node == NODE_NONE {
            return false;
        }
        let y = Lower::ast(c, rm).type_at(rt);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = Lower::ast(c, rm).instance(y.as_data.inst);
        return it.module == c.mg.secret.mid && it.decl == c.mg.secret.node;
    }

    fn is_secret_value(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId, depth: u32) bool {
        if c.mg.secret.node == NODE_NONE || t == TYPE_NONE || depth > 32 {
            return false;
        }
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        let y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        if Lower::is_secret(c, rm, rt) {
            return true;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.is_secret_value(c, rm, y.as_data.arr.elem, depth + 1);
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = Lower::ast(c, rm).instance(y.as_data.inst);
            if Lower::ast(c, it.module).at_const(it.decl).kind != NodeKind::NODE_STRUCT {
                return false;
            }
        } else if y.kind != TypeKind::TYPE_STRUCT {
            return false;
        }
        let mut fl = self.take_fields();
        if !self.fields_of(c, rm, rt, &mut fl) {
            self.give_fields(fl);
            return false;
        }
        let mut any = false;
        let mut all = true;
        for k in 0..fl.len() {
            let f = fl[k];
            if f.t == TYPE_NONE {
                all = false;
                break;
            }
            let mut fti = TyI { cls: 0 };
            if self.ty(c, f.m, f.t, &mut fti) && fti.cls == VC_ZST {
                continue;
            }
            any = true;
            if !self.is_secret_value(c, f.m, f.t, depth + 1) {
                all = false;
                break;
            }
        }
        self.give_fields(fl);
        return any && all;
    }

    fn is_secret_param(self: &mut Self, c: &mut cbe::CEmit, m: ModuleId, t: TypeId) bool {
        if c.mg.secret.node == NODE_NONE || t == TYPE_NONE {
            return false;
        }
        let mut rm: ModuleId = 0;
        let mut rt = TYPE_NONE;
        let y = Lower::resolved(c, m, t, &mut rm, &mut rt);
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
            return self.is_secret_value(c, rm, y.as_data.elem, 0);
        }
        return self.is_secret_value(c, rm, rt, 0);
    }

    pub(module) fn write(self: &mut Self, c: &cbe::CEmit, p: PlaceRef, v: Value) bool {
        if p.kind == PR_VAR {
            self.write_var(p.var, v);
            return true;
        }
        if p.kind == PR_ZST {
            return true;
        }
        if p.kind != PR_MEM {
            return self.fail("write");
        }
        self.store_tagged(v, p.addr, 0, p.packed, self.tag_of_type(c, self.vty(v), p.m, p.t, p.in_union));
        return true;
    }

    pub(module) fn place_addr(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, pid: u32) Value {
        let mut p = PlaceRef { kind: 0 };
        if !self.place(c, b, pid, &mut p) {
            return VNONE;
        }
        if p.kind == PR_MEM || p.kind == PR_ZST {
            return p.addr;
        }
        return self.fail_v("address-of-value");
    }
}

extend Lower {
    pub(module) const fn op_ty(b: &irc::CoreBody, opid: u32) TypeId {
        let op = b.operand(opid);
        if op.ty == TYPE_NONE && op.kind != irc::OP_CONST {
            return b.place(op.data).ty;
        }
        return op.ty;
    }

    pub(module) fn operand(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, opid: u32) Value {
        let op = b.operand(opid);
        if op.kind == irc::OP_CONST {
            let mut ti = self.hint;
            let ct = b.constant(op.data).ty;
            let t0 = ast::pick(ct != TYPE_NONE, ct, op.ty);
            if t0 != TYPE_NONE && !self.ty(c, b.module, t0, &mut ti) {
                return VNONE;
            }
            return self.constant(c, b, op.data, ti);
        }
        let mut tv: u64 = 0;
        if self.ti_read_scalar(b, op.data, &mut tv) {
            let mut ti = self.hint;
            let pt = b.place(op.data).ty;
            let t0 = ast::pick(pt != TYPE_NONE, pt, op.ty);
            if t0 != TYPE_NONE && !self.ty(c, b.module, t0, &mut ti) {
                return VNONE;
            }
            return self.iconst(ti.mty, tv);
        }
        let mut p = PlaceRef { kind: 0 };
        if !self.place(c, b, op.data, &mut p) {
            return VNONE;
        }
        if p.kind == PR_ZST {
            return VNONE;
        }
        return self.read(c, p);
    }

    pub(module) fn operand_addr(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, opid: u32, ti: TyI) Value {
        let op = b.operand(opid);
        if op.kind != irc::OP_CONST {
            let mut si: u32 = NONE;
            let mut is_q = false;
            if self.ti_read_str(b, op.data, &mut si, &mut is_q) {
                let t = self.new_slot(ti);
                self.ti_store_str(si, is_q, t);
                return t;
            }
            let mut p = PlaceRef { kind: 0 };
            if !self.place(c, b, op.data, &mut p) {
                return VNONE;
            }
            if p.kind == PR_MEM || p.kind == PR_ZST {
                return p.addr;
            }
            let v = self.read(c, p);
            let t = self.new_slot(ti);
            self.store(v, t, 0, false);
            return t;
        }
        let t = self.new_slot(ti);
        return ast::pick(!self.const_into(c, b, op.data, t, ti), VNONE, t);
    }

    pub(module) fn operand_into(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, opid: u32, dst: Value, ti: TyI) bool {
        if ti.cls == VC_ZST {
            return true;
        }
        let op = b.operand(opid);
        if op.kind == irc::OP_CONST && b.constant(op.data).kind == irc::CK_UNDEF {
            return true;
        }
        if op.kind != irc::OP_CONST {
            let mut si: u32 = NONE;
            let mut is_q = false;
            if self.ti_read_str(b, op.data, &mut si, &mut is_q) {
                self.ti_store_str(si, is_q, dst);
                return true;
            }
        }
        self.hint = ti;
        if ti.cls == VC_SCALAR {
            let v = self.operand(c, b, opid);
            if v == VNONE {
                return self.fail("operand");
            }
            let ot = Lower::op_ty(b, opid);
            let fv = self.fit(v, ti.mty, ot != TYPE_NONE && Lower::signed(c, b.module, ot));
            self.store(fv, dst, 0, false);
            return true;
        }
        if op.kind == irc::OP_CONST {
            return self.const_into(c, b, op.data, dst, ti);
        }
        let a = self.operand_addr(c, b, opid, ti);
        if a == VNONE {
            return false;
        }
        let ot = Lower::op_ty(b, opid);
        if self.opt && ti.size > 0 && ti.size <= 32 {
            if (a & VPARAM) != 0 {
                if self.copy_small_agg(c, b.module, ot, dst, a, ti, false, dst != self.ret_ptr, dst == self.ret_ptr) {
                    return true;
                }
            } else if dst == self.ret_ptr && self.word_result(c, b.module, ot, ti, false) {
                if self.copy_small_agg(c, b.module, ot, dst, a, ti, true, false, true) {
                    return true;
                }
            }
        }
        self.memcpy(dst, a, ti.size);
        return true;
    }

    pub(module) const fn addr_unaligned(self: &Self, addr: Value, off: u32, need: u32) bool {
        if need <= 1 {
            return false;
        }
        let mut a = addr;
        let mut tot = off;
        for _ in 0..4 {
            if a == VNONE || (a & (VPARAM | VFLAG)) != 0 {
                return tot % need != 0;
            }
            let t = self.b.insts[a as usize];
            if t.op == O_SLOTADDR {
                let sal = 1u32 << self.b.slots[t.a as usize].align_log2;
                return sal < need || tot % need != 0;
            }
            if t.op == O_PTRADD && t.b == VNONE {
                tot = tot.wrapping_add(t.c);
                a = t.a;
                continue;
            }
            return tot % need != 0;
        }
        return true;
    }

    // All loads precede all stores so overlapping `src` and `dst` stay sound; returns false when the caller must emit `memcpy`.
    pub(module) fn copy_small_agg(
        self: &mut Self,
        c: &mut cbe::CEmit,
        m: ModuleId,
        ty: TypeId,
        dst: Value,
        src: Value,
        ti: TyI,
        src_packed: bool,
        dst_packed: bool,
        prefer_chunks: bool,
    ) bool {
        if !self.opt || ti.size == 0 || ti.size > 32 {
            return false;
        }
        if ty != TYPE_NONE {
            let l = self.layout_of(c, m, ty, ti) as usize;
            let nl = self.b.pool[l + 2] as usize;
            if nl > 0 && nl <= 4 {
                let f32_hfa = self.pkg.hfa_regs && ti.size == (4 * nl) as u32 && self.is_hfa_layout(l, T_F32);
                let mut pos: u32 = 0;
                let mut exact = true;
                for q in 0..nl {
                    let lo = self.b.pool[l + 3 + 2 * q];
                    let lt = self.b.pool[l + 4 + 2 * q] as u8;
                    let lb = type_bytes(lt, self.pkg.ptr_bytes);
                    let scalar = is_int(lt) && lt != T_I128 || lt == T_PTR || is_float(lt);
                    let chunk_ok = !prefer_chunks || f32_hfa || lo % 8 == 0 && lb == (ti.size - lo).min(8);
                    if !scalar || !chunk_ok || lo != pos {
                        exact = false;
                        break;
                    }
                    pos += lb;
                }
                if exact && pos == ti.size {
                    let mut vs: [Value; 4] = [VNONE, VNONE, VNONE, VNONE];
                    let mut offs: [u32; 4] = [0, 0, 0, 0];
                    let mut als: [u32; 4] = [1, 1, 1, 1];
                    for q in 0..nl {
                        let lo = self.b.pool[l + 3 + 2 * q];
                        let lt = self.b.pool[l + 4 + 2 * q] as u8;
                        let al = type_align(lt, self.pkg.ptr_bytes);
                        offs[q] = lo;
                        als[q] = al;
                        let sp = src_packed || ti.align < al || lo % al != 0 || self.addr_unaligned(src, lo, al);
                        vs[q] = self.load(lt, src, lo, sp);
                    }
                    for q in 0..nl {
                        let lo = offs[q];
                        let al = als[q];
                        let dp = dst_packed || ti.align < al || lo % al != 0 || self.addr_unaligned(dst, lo, al);
                        self.store(vs[q], dst, lo, dp);
                    }
                    return true;
                }
            }
        }
        if !prefer_chunks {
            return false;
        }
        let cw: u32 = if !prefer_chunks && ti.align == 4 && ti.size <= 16 && ti.size % 4 == 0 {
            4
        } else {
            8
        };
        let nc = (ti.size + cw - 1) / cw;
        for w in 0..nc {
            let n = (ti.size - cw * w).min(cw);
            if (n & n - 1) != 0 {
                return false;
            }
        }
        let mut vs: [Value; 4] = [VNONE, VNONE, VNONE, VNONE];
        for w in 0..nc {
            let n = (ti.size - cw * w).min(cw);
            let sp = src_packed || ti.align < n || self.addr_unaligned(src, cw * w, n);
            vs[w as usize] = self.load(int_type(n), src, cw * w, sp);
        }
        for w in 0..nc {
            let n = (ti.size - cw * w).min(cw);
            let dp = dst_packed || ti.align < n || self.addr_unaligned(dst, cw * w, n);
            self.store(vs[w as usize], dst, cw * w, dp);
        }
        return true;
    }

    pub(module) const fn const_src(c: &cbe::CEmit, b: &irc::CoreBody, k: &irc::Constant) str<'static> {
        let m = ast::pick(k.item.node != NODE_NONE, k.item.module, b.module);
        return Lower::p(c).modules.at(m as usize).source.as_str();
    }

    pub(module) fn constant(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, cid: u32, ti: TyI) Value {
        let k = b.constant(cid);
        if k.kind == irc::CK_UNIT || ti.cls == VC_ZST {
            return VNONE;
        }
        if ti.cls != VC_SCALAR {
            return self.fail_v("constant-memory");
        }
        let mt = ti.mty;
        if k.kind == irc::CK_INT || k.kind == irc::CK_BOOL {
            let mut v: i64 = k.val;
            if k.kind == irc::CK_INT && !k.int_value(Lower::const_src(c, b, &k), &mut v) {
                return self.fail_v("int-constant");
            }
            if is_float(mt) {
                let f = v as f64;
                return self.fconst(mt, ast::pick(mt == T_F32, fl::f32_bits(f as f32), fl::f64_bits(f)));
            }
            if is_vec(mt) {
                return self.fail_v("vector-int-constant");
            }
            return self.iconst(mt, v as u64);
        }
        if k.kind == irc::CK_FLOAT {
            let src = Lower::const_src(c, b, &k);
            if k.raw.end <= k.raw.start || k.raw.end as usize > src.len() {
                return self.fail_v("float-constant");
            }
            let r = float_literal_value(src, k.raw, mt == T_F32);
            if r.is_none() || !is_float(mt) {
                return self.fail_v("float-constant");
            }
            let f = r.unwrap();
            return self.fconst(mt, ast::pick(mt == T_F32, fl::f32_bits(f as f32), fl::f64_bits(f)));
        }
        if k.kind == irc::CK_FBITS {
            if !is_float(mt) {
                return self.fail_v("float-constant");
            }
            return self.fconst(mt, k.val as u64);
        }
        if k.kind == irc::CK_STR || k.kind == irc::CK_BYTES {
            return self.str_data(c, b, &k);
        }
        if k.kind == irc::CK_UNDEF {
            if is_float(mt) {
                return self.fconst(mt, 0);
            }
            return self.iconst(mt, 0);
        }
        if k.kind == irc::CK_ITEM {
            let ia = Lower::ast(c, k.item.module);
            if k.targ_len() != 0 && ia.at_const(k.item.node).kind == NodeKind::NODE_CONST {
                let a = self.assoc_addr(c, b, &k);
                if a == VNONE {
                    return VNONE;
                }
                return self.load(mt, a, 0, false);
            }
            self.sbuf.clear();
            let mut s = String::new();
            if !c.callee_sym(
                b,
                k.item,
                k.targ_start(),
                k.targ_len(),
                TYPE_NONE,
                TYPE_NONE,
                TYPE_NONE,
                TYPE_NONE,
                &mut s,
            ) {
                return self.fail_v("item-sym");
            }
            let v = self.symaddr(&s, SK_FUNC);
            let fnn = ia.at_const(k.item.node);
            if fnn.kind == NodeKind::NODE_FUNCTION && ia.ext(k.item.node).function.is_extern() {
                self.mark_ext(&s);
                if c.mg.takes_secret(k.item.module, k.item.node) {
                    self.mark_sec(&s);
                }
                if c.mg.sig_reaches_dyn(k.item.module, k.item.node) {
                    self.dyn_use(DYN_OUT);
                }
            }
            if fnn.kind == NodeKind::NODE_FUNCTION && k.targ_len() == 0 && !self.ref_sig(
                c,
                self.pkg.find_symbol(&s),
                k.item.module,
                k.item.node,
            ) {
                return VNONE;
            }
            return v;
        }
        return self.fail_v("constant");
    }

    fn assoc_addr(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, k: &irc::Constant) Value {
        let mut s = String::new();
        if !c.assoc_const_ref(b, k, &mut s) {
            return self.fail_v("assoc-const");
        }
        return self.symaddr(&s, SK_DATA);
    }

    fn str_data(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, k: &irc::Constant) Value {
        let mut bytes = String::new();
        if k.kind == irc::CK_BYTES {
            for q in 0..k.val & 0xFFFFFFFF {
                bytes.push_byte(b.bytes[((k.val >> 32) + q) as usize]);
            }
        } else {
            let src = Lower::const_src(c, b, k);
            if k.raw.end as usize > src.len() || k.raw.end < k.raw.start {
                return self.fail_v("string-constant");
            }
            let mut tmp = String::new();
            cbe::str_const_bytes(src.slice(k.raw.start as usize, k.raw.end as usize), k.val, &mut tmp, &mut bytes);
        }
        self.str_len = bytes.len() as u64;
        let s = self.rodata(&mut bytes);
        let kk = self.sym_of(s);
        return self.inst(O_SYMADDR, T_PTR, 0, kk, 0, VNONE);
    }

    pub(module) fn rodata(self: &mut Self, bytes: &mut String) u32 {
        bytes.push_byte(0);
        self.sbuf.clear();
        self.sbuf.push_str(".str.");
        self.sbuf.push_hex(nm::hash_bytes(bytes.as_ptr(), bytes.len()), false);
        self.sbuf.push_byte(b'.');
        self.sbuf.push_u64(bytes.len() as u64);
        let s = self.pkg.symbol(&self.sbuf, SK_DATA);
        if self.pkg.syms[s as usize].def == NONE {
            let nr: []Reloc = [];
            let _ = self.pkg.add_data(s, bytes.len() as u32, 0, true, ast::str_bytes(bytes.as_str()), nr);
        }
        return s;
    }

    const fn ti_slot_of(self: &Self, fi: u32) u32 {
        for k in 0..12 {
            if self.ti_fidx[k] == fi {
                return k as u32;
            }
        }
        return NONE;
    }

    fn ti_is_len_callee(c: &cbe::CEmit, callee: DefId) bool {
        if callee.node == NODE_NONE {
            return false;
        }
        let a = Lower::ast(c, callee.module);
        let n = a.at_const(callee.node);
        if n.kind != NodeKind::NODE_FUNCTION {
            return false;
        }
        let sp = a.at_const(a.ext(callee.node).function.name).as_data.name.text;
        let src = Lower::p(c).modules.at(callee.module as usize).source.as_str();
        if src.slice(sp.start as usize, sp.end as usize) != "len" {
            return false;
        }
        let par = a.container_of(callee.node);
        if par == NODE_NONE || a.at_const(par).kind != NodeKind::NODE_EXTEND {
            return false;
        }
        let td = a.type_of(a.ext(par).extend_def.target_type);
        if td == TYPE_NONE {
            return false;
        }
        let ty = *a.type_at(td);
        if ty.kind == TypeKind::TYPE_STRUCT {
            return Lower::p(c).is_prelude_item(DefId { module: ty.module, node: ty.as_data.decl }, "str");
        }
        if ty.kind == TypeKind::TYPE_INSTANCE {
            let it = *a.instance(ty.as_data.inst);
            return Lower::p(c).is_prelude_item(DefId { module: it.module, node: it.decl }, "Slice");
        }
        return false;
    }

    // Classify a Core IR place read on a pure-`TypeInfo` local/alias/ref.
    // Returns `(summary_idx, kind)` where `kind`: 0..11 = direct field, 12..18 = `.len` of str/slice field (`0,1,7..11`), or `NONE` if invalid.
    const fn ti_classify_place(self: &Self, b: &irc::CoreBody, pid: u32, map_val: &Vector<u32>, map_ref: &Vector<u32>) (
        u32,
        u32
    ) {
        let pl = b.place(pid);
        let base = pl.base as usize;
        if base >= map_val.len() {
            return NONE, NONE;
        }
        let mut si = map_val[base];
        let mut start: u32 = 0;
        let mut fixed_f: u32 = NONE;
        if si == NONE {
            let rf = map_ref[base];
            if rf == NONE || pl.proj_len == 0 || b.proj(pl.proj_start).kind != irc::PJ_DEREF {
                return NONE, NONE;
            }
            si = rf >> 8;
            let tag = rf & 0xFF;
            start = 1;
            if tag != 0xFF {
                fixed_f = tag;
            }
        }
        let rem = pl.proj_len - start;
        if fixed_f != NONE {
            if rem == 1 {
                let p0 = b.proj(pl.proj_start + start);
                if p0.kind == irc::PJ_FIELD && p0.data == 1 {
                    return si, 12 + fixed_f;
                }
            }
            return NONE, NONE;
        }
        if rem == 1 {
            let p0 = b.proj(pl.proj_start + start);
            if p0.kind == irc::PJ_FIELD {
                let slot = self.ti_slot_of(p0.data);
                if slot <= 6 {
                    return si, slot;
                }
            }
            return NONE, NONE;
        }
        if rem == 2 {
            let p0 = b.proj(pl.proj_start + start);
            let p1 = b.proj(pl.proj_start + start + 1);
            if p0.kind == irc::PJ_FIELD && p1.kind == irc::PJ_FIELD && p1.data == 1 {
                let slot = self.ti_slot_of(p0.data);
                if slot == 0 || slot == 1 || slot >= 7 && slot <= 11 {
                    return si, 12 + slot;
                }
            }
        }
        return NONE, NONE;
    }

    const fn ti_classify_len_target(
        self: &Self,
        b: &irc::CoreBody,
        pid: u32,
        map_val: &Vector<u32>,
        map_ref: &Vector<u32>,
    ) (u32, u32) {
        let pl = b.place(pid);
        let base = pl.base as usize;
        if base >= map_val.len() {
            return NONE, NONE;
        }
        let mut si = map_val[base];
        let mut start: u32 = 0;
        let mut fixed_f: u32 = NONE;
        if si == NONE {
            let rf = map_ref[base];
            if rf == NONE || pl.proj_len == 0 || b.proj(pl.proj_start).kind != irc::PJ_DEREF {
                return NONE, NONE;
            }
            si = rf >> 8;
            let tag = rf & 0xFF;
            start = 1;
            if tag != 0xFF {
                fixed_f = tag;
            }
        }
        let rem = pl.proj_len - start;
        if fixed_f != NONE {
            return if rem == 0 {
                (si, fixed_f)
            } else {
                (NONE, NONE)
            };
        }
        if rem == 1 {
            let p0 = b.proj(pl.proj_start + start);
            if p0.kind == irc::PJ_FIELD {
                let slot = self.ti_slot_of(p0.data);
                if slot == 0 || slot == 1 || slot >= 7 && slot <= 11 {
                    return si, slot;
                }
            }
        }
        return NONE, NONE;
    }

    const fn ti_field_value(self: &Self, si: u32, kind: u32) u64 {
        let s = &self.ti_sums[si as usize];
        return switch kind {
            2 => s.kind,
            3 => s.elem,
            4 => s.size,
            5 => s.align,
            6 => s.len,
            12 => s.name.len() as u64,
            13 => s.qname.len() as u64,
            19 => s.nfields,
            20 => s.nvariants,
            21 => s.nmeta,
            22 => s.nmethods,
            23 => s.nattrs,
            _ => 0,
        };
    }

    pub(module) const fn ti_read_scalar(self: &Self, b: &irc::CoreBody, pid: u32, out: &mut u64) bool {
        if self.ti_sums.len() == 0 {
            return false;
        }
        let (si, kind) = self.ti_classify_place(b, pid, &self.ti_pure, &self.ti_ref);
        if si == NONE || kind <= 1 {
            return false;
        }
        *out = self.ti_field_value(si, kind);
        return true;
    }

    pub(module) const fn ti_read_str(self: &Self, b: &irc::CoreBody, pid: u32, si_out: &mut u32, is_q: &mut bool) bool {
        if self.ti_sums.len() == 0 {
            return false;
        }
        let (si, kind) = self.ti_classify_place(b, pid, &self.ti_pure, &self.ti_ref);
        if si == NONE || kind > 1 {
            return false;
        }
        *si_out = si;
        *is_q = kind == 1;
        return true;
    }

    pub(module) fn ti_store_str(self: &mut Self, si: u32, is_q: bool, dst: Value) {
        let s = if is_q {
            self.ti_sums[si as usize].qname.clone()
        } else {
            self.ti_sums[si as usize].name.clone()
        };
        let p = self.cstr(&s);
        let n = self.iconst(self.ptr_int(), s.len() as u64);
        self.store(p, dst, 0, false);
        self.store(n, dst, self.pkg.ptr_bytes, false);
    }

    pub(module) const fn ti_len_place(self: &Self, b: &irc::CoreBody, pid: u32, out: &mut u64) bool {
        if self.ti_sums.len() == 0 {
            return false;
        }
        let (si, slot) = self.ti_classify_len_target(b, pid, &self.ti_pure, &self.ti_ref);
        if si == NONE {
            return false;
        }
        *out = self.ti_field_value(si, 12 + slot);
        return true;
    }

    pub(module) fn ti_call_len(self: &Self, c: &cbe::CEmit, b: &irc::CoreBody, t: irc::Terminator, out: &mut u64) bool {
        if self.ti_sums.len() == 0 || t.callee.node == NODE_NONE || t.args_len != 1 || t.dests_len != 1 {
            return false;
        }
        if !Lower::ti_is_len_callee(c, t.callee) {
            return false;
        }
        let op = b.operand(b.oper_arg(t.args_start as usize));
        if op.kind == irc::OP_CONST {
            return false;
        }
        let pl = b.place(op.data);
        if pl.proj_len != 0 || pl.base as usize >= self.ti_ref.len() {
            return false;
        }
        let rf = self.ti_ref[pl.base as usize];
        if rf == NONE || (rf & 0xFF) == 0xFF {
            return false;
        }
        *out = self.ti_field_value(rf >> 8, 12 + (rf & 0xFF));
        return true;
    }

    // Detect `Reflect::type_info::<T>()` locals whose every use in `b` is a pure constant field or
    // slice-length projection, so lowering folds them directly without calling `ti_need` or emitting `.rodata`.
    fn scan_pure_ti(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody) {
        let mut has_ti = false;
        for ri in 0..b.rvalues_len() {
            let rv = b.rvalue(ri as u32);
            if rv.kind == irc::RV_INTRINSIC && rv.c == irc::IN_TYPE_INFO && rv.b != TYPE_NONE {
                has_ti = true;
                break;
            }
        }
        if !has_ti {
            return;
        }
        let pk = Lower::p(c);
        if pk.cir == null {
            return;
        }
        let tih = pk.prelude_lookup("TypeInfo", true);
        if tih.node == NODE_NONE {
            return;
        }
        for k in 0..12 {
            self.ti_fidx[k] = NONE;
        }
        let tia = Lower::ast(c, tih.mid);
        let tsrc = pk.modules.at(tih.mid as usize).source.as_str();
        let ms = tia.ext(tih.node).aggregate.members;
        let mut fpos: u32 = 0;
        for i in 0..ms.len {
            let fid = tia.list(ms)[i as usize];
            if tia.at_const(fid).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let sp = tia.at_const(tia.at_const(fid).as_data.field.name).as_data.name.text;
            let fnm = tsrc.slice(sp.start as usize, sp.end as usize);
            if fnm == "name" {
                self.ti_fidx[0] = fpos;
            } else if fnm == "qualified_name" {
                self.ti_fidx[1] = fpos;
            } else if fnm == "kind" {
                self.ti_fidx[2] = fpos;
            } else if fnm == "elem" {
                self.ti_fidx[3] = fpos;
            } else if fnm == "size" {
                self.ti_fidx[4] = fpos;
            } else if fnm == "align" {
                self.ti_fidx[5] = fpos;
            } else if fnm == "len" {
                self.ti_fidx[6] = fpos;
            } else if fnm == "fields" {
                self.ti_fidx[7] = fpos;
            } else if fnm == "variants" {
                self.ti_fidx[8] = fpos;
            } else if fnm == "meta" {
                self.ti_fidx[9] = fpos;
            } else if fnm == "methods" {
                self.ti_fidx[10] = fpos;
            } else if fnm == "attrs" {
                self.ti_fidx[11] = fpos;
            }
            fpos += 1;
        }
        let nl = b.locals_len();
        let mut writes = Vector::<u32>::new();
        writes.resize_default(nl);
        let mut cand_ty = Vector::<TypeId>::new();
        fill(&mut cand_ty, nl, TYPE_NONE);
        let mut map_val = Vector::<u32>::new();
        fill(&mut map_val, nl, NONE);
        let mut map_ref = Vector::<u32>::new();
        fill(&mut map_ref, nl, NONE);
        let min_local = b.returns + b.args;
        for bk in 0..b.blocks_len() {
            let bl = b.block(bk as u32);
            for si in bl.stmt_start..bl.stmt_start + bl.stmt_len {
                let st = b.stmt(si);
                if st.kind == irc::ST_ASSIGN {
                    let dp = b.place(st.place);
                    if dp.base as usize < nl {
                        writes[dp.base as usize] += 1;
                    }
                    let rv = b.rvalue(st.rvalue);
                    if dp.proj_len == 0 && dp.base >= min_local && rv.kind == irc::RV_INTRINSIC && rv.c == irc::IN_TYPE_INFO && rv.b != TYPE_NONE {
                        cand_ty[dp.base as usize] = rv.b;
                    }
                }
            }
            let tm = bl.term;
            if tm.kind == irc::TM_CALL {
                for di in 0..tm.dests_len {
                    let dp = b.place(b.dest_arg((tm.dests_start + di) as usize));
                    if dp.base as usize < nl {
                        writes[dp.base as usize] += 1;
                    }
                }
            }
        }
        let mut ncand: u32 = 0;
        for l in 0..nl {
            if cand_ty[l] != TYPE_NONE {
                if writes[l] == 1 {
                    map_val[l] = l as u32;
                    ncand += 1;
                } else {
                    cand_ty[l] = TYPE_NONE;
                }
            }
        }
        if ncand == 0 {
            return;
        }
        // Propagate single-assigned value copies and immutable borrows of candidate locals.
        for _ in 0..2 {
            for bk in 0..b.blocks_len() {
                let bl = b.block(bk as u32);
                for si in bl.stmt_start..bl.stmt_start + bl.stmt_len {
                    let st = b.stmt(si);
                    if st.kind != irc::ST_ASSIGN {
                        continue;
                    }
                    let dp = b.place(st.place);
                    if dp.proj_len != 0 || dp.base < min_local || writes[dp.base as usize] != 1 {
                        continue;
                    }
                    if map_val[dp.base as usize] != NONE || map_ref[dp.base as usize] != NONE {
                        continue;
                    }
                    let rv = b.rvalue(st.rvalue);
                    if rv.kind == irc::RV_USE {
                        let op = b.operand(rv.a);
                        if op.kind != irc::OP_CONST {
                            let sp = b.place(op.data);
                            if sp.proj_len == 0 && sp.base as usize < nl && map_val[sp.base as usize] != NONE {
                                map_val[dp.base as usize] = map_val[sp.base as usize];
                            }
                        }
                    } else if rv.kind == irc::RV_REF && rv.b == 0 {
                        let sp = b.place(rv.a);
                        if sp.base as usize < nl && map_val[sp.base as usize] != NONE {
                            let root = map_val[sp.base as usize];
                            if sp.proj_len == 0 {
                                map_ref[dp.base as usize] = root << 8 | 0xFF;
                            } else if sp.proj_len == 1 {
                                let p0 = b.proj(sp.proj_start);
                                if p0.kind == irc::PJ_FIELD {
                                    let slot = self.ti_slot_of(p0.data);
                                    if slot == 0 || slot == 1 || slot >= 7 && slot <= 11 {
                                        map_ref[dp.base as usize] = root << 8 | slot;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let mut ok = Vector::<bool>::new();
        fill(&mut ok, nl, true);
        let root_of = |l: u32, mv: &Vector<u32>, mr: &Vector<u32>| {
            if l as usize >= mv.len() {
                return NONE;
            }
            if mv[l as usize] != NONE {
                return mv[l as usize];
            }
            if mr[l as usize] != NONE {
                return mr[l as usize] >> 8;
            }
            return NONE;
        };
        let check_op = |lo: &Self, opid: u32, mv: &Vector<u32>, mr: &Vector<u32>, okv: &mut Vector<bool>| {
            if opid == irc::IR_NONE {
                return;
            }
            let op = b.operand(opid);
            if op.kind == irc::OP_CONST {
                return;
            }
            let pl = b.place(op.data);
            for pi in 0..pl.proj_len {
                let pj = b.proj(pl.proj_start + pi);
                if pj.kind == irc::PJ_INDEX_OP && pj.data != irc::IR_NONE {
                    let io = b.operand(pj.data);
                    if io.kind != irc::OP_CONST {
                        let ir = root_of(b.place(io.data).base, mv, mr);
                        if ir != NONE {
                            let (si, _) = lo.ti_classify_place(b, io.data, mv, mr);
                            if si == NONE {
                                okv[ir as usize] = false;
                            }
                        }
                    }
                }
            }
            let r = root_of(pl.base, mv, mr);
            if r != NONE {
                let (si, _) = lo.ti_classify_place(b, op.data, mv, mr);
                if si == NONE {
                    okv[r as usize] = false;
                }
            }
        };
        for bk in 0..b.blocks_len() {
            let bl = b.block(bk as u32);
            for si in bl.stmt_start..bl.stmt_start + bl.stmt_len {
                let st = b.stmt(si);
                if st.kind != irc::ST_ASSIGN {
                    continue;
                }
                let dp = b.place(st.place);
                let dr = root_of(dp.base, &map_val, &map_ref);
                if dr != NONE {
                    if dp.proj_len == 0 {
                        // Own single-assignment definition of root, alias, or ref.
                        continue;
                    }
                    ok[dr as usize] = false;
                }
                for pi in 0..dp.proj_len {
                    let pj = b.proj(dp.proj_start + pi);
                    if pj.kind == irc::PJ_INDEX_OP {
                        check_op(self, pj.data, &map_val, &map_ref, &mut ok);
                    }
                }
                let rv = b.rvalue(st.rvalue);
                if rv.kind == irc::RV_LEN {
                    let lp = b.place(rv.a);
                    let lr = root_of(lp.base, &map_val, &map_ref);
                    if lr != NONE {
                        let (ti_r, _) = self.ti_classify_len_target(b, rv.a, &map_val, &map_ref);
                        if ti_r == NONE {
                            ok[lr as usize] = false;
                        }
                    }
                } else if rv.kind == irc::RV_REF || rv.kind == irc::RV_ADDR || rv.kind == irc::RV_DISCRIMINANT || rv.kind == irc::RV_SLICE {
                    let rp = b.place(rv.a);
                    let rr = root_of(rp.base, &map_val, &map_ref);
                    if rr != NONE {
                        ok[rr as usize] = false;
                    }
                    if rv.kind == irc::RV_SLICE {
                        check_op(self, rv.b, &map_val, &map_ref, &mut ok);
                        check_op(self, rv.item.node, &map_val, &map_ref, &mut ok);
                    }
                } else if irc::has_op_range(&rv) {
                    for oi in 0..rv.b {
                        check_op(self, b.oper_arg((rv.a + oi) as usize), &map_val, &map_ref, &mut ok);
                    }
                } else if rv.kind == irc::RV_USE || rv.kind == irc::RV_UNARY || rv.kind == irc::RV_CAST || rv.kind == irc::RV_REPEAT {
                    check_op(self, rv.a, &map_val, &map_ref, &mut ok);
                } else if rv.kind == irc::RV_BINARY {
                    check_op(self, rv.a, &map_val, &map_ref, &mut ok);
                    check_op(self, rv.b, &map_val, &map_ref, &mut ok);
                }
            }
            let tm = bl.term;
            if tm.kind == irc::TM_DROP {
                let rr = root_of(b.place(tm.a).base, &map_val, &map_ref);
                if rr != NONE {
                    ok[rr as usize] = false;
                }
            } else if tm.kind == irc::TM_SWITCH || tm.kind == irc::TM_ASSERT {
                check_op(self, tm.a, &map_val, &map_ref, &mut ok);
            } else if tm.kind == irc::TM_CALL {
                let mut is_ti_len = false;
                if tm.callee.node != NODE_NONE && tm.args_len == 1 && tm.dests_len == 1 && Lower::ti_is_len_callee(
                    c,
                    tm.callee,
                ) {
                    let op0 = b.operand(b.oper_arg(tm.args_start as usize));
                    if op0.kind != irc::OP_CONST {
                        let p0 = b.place(op0.data);
                        if p0.proj_len == 0 && p0.base as usize < nl && map_ref[p0.base as usize] != NONE && (map_ref[p0.base as usize] & 0xFF) != 0xFF {
                            is_ti_len = true;
                        }
                    }
                }
                if !is_ti_len {
                    if tm.callee.node == NODE_NONE {
                        check_op(self, tm.a, &map_val, &map_ref, &mut ok);
                    }
                    for ai in 0..tm.args_len {
                        check_op(self, b.oper_arg((tm.args_start + ai) as usize), &map_val, &map_ref, &mut ok);
                    }
                }
                for di in 0..tm.dests_len {
                    let dp = b.place(b.dest_arg((tm.dests_start + di) as usize));
                    let dr = root_of(dp.base, &map_val, &map_ref);
                    if dr != NONE {
                        ok[dr as usize] = false;
                    }
                }
            }
        }
        let mut root_sum = Vector::<u32>::new();
        fill(&mut root_sum, nl, NONE);
        let it = pk.cir as *mut iri::Interp;
        for l in 0..nl {
            if cand_ty[l] == TYPE_NONE || !ok[l] {
                continue;
            }
            let mut rm = b.module;
            let mut rt = TYPE_NONE;
            let _ = Lower::resolved(c, b.module, cand_ty[l], &mut rm, &mut rt);
            let mut sum = iri::TiSummary {
                name: String::new(),
                qname: String::new(),
                kind: 0,
                elem: 0,
                size: 0,
                align: 0,
                len: 0,
                nfields: 0,
                nvariants: 0,
                nmeta: 0,
                nmethods: 0,
                nattrs: 0,
            };
            // Safety: `pk.cir` is non-null (checked above) and accessed sequentially within this lowering pass.
            if unsafe (*it).eval_type_info_summary(b.module, rm, rt, &mut sum) {
                let idx = self.ti_sums.len() as u32;
                self.ti_sums.push(sum);
                root_sum[l] = idx;
            }
        }
        if self.ti_sums.len() == 0 {
            return;
        }
        fill(&mut self.ti_pure, nl, NONE);
        fill(&mut self.ti_ref, nl, NONE);
        for l in 0..nl {
            if map_val[l] != NONE {
                let si = root_sum[map_val[l] as usize];
                if si != NONE {
                    self.ti_pure[l] = si;
                }
            } else if map_ref[l] != NONE {
                let r = map_ref[l] >> 8;
                let si = root_sum[r as usize];
                if si != NONE {
                    self.ti_ref[l] = si << 8 | map_ref[l] & 0xFF;
                }
            }
        }
    }

    fn const_into(self: &mut Self, c: &mut cbe::CEmit, b: &irc::CoreBody, cid: u32, dst: Value, ti: TyI) bool {
        let k = b.constant(cid);
        if ti.cls == VC_ZST || k.kind == irc::CK_UNIT || k.kind == irc::CK_UNDEF {
            return true;
        }
        if ti.cls == VC_SCALAR {
            let v = self.constant(c, b, cid, ti);
            if v == VNONE {
                return false;
            }
            self.store(v, dst, 0, false);
            return true;
        }
        if k.kind == irc::CK_INT || k.kind == irc::CK_FLOAT {
            self.memset0(dst, ti.size);
            let kb = Lower::builtin(c, b.module, k.ty);
            let cplx = kb == BuiltinType::BT_C32 || kb == BuiltinType::BT_C64 || k.ty == TYPE_NONE && k.kind == irc::CK_FLOAT;
            if cplx && (ti.size == 8 && ti.align == 4 || ti.size == 16 && ti.align == 8) {
                let ft = ast::pick(ti.size == 8, T_F32, T_F64);
                let fv = self.constant(c, b, cid, TyI { cls: VC_SCALAR, mty: ft, size: ti.size / 2, align: ti.align });
                if fv == VNONE {
                    return false;
                }
                self.store(fv, dst, 0, false);
            }
            return true;
        }
        if k.kind == irc::CK_STR || k.kind == irc::CK_BYTES {
            let p = self.str_data(c, b, &k);
            if p == VNONE {
                return false;
            }
            let n = self.iconst(self.ptr_int(), self.str_len);
            self.store(p, dst, 0, false);
            self.store(n, dst, self.pkg.ptr_bytes, false);
            return true;
        }
        if k.kind == irc::CK_WIDE {
            let w = *Lower::ast(c, b.module).wide_lits.at(k.val as usize);
            for i in 0..ti.size / 8 {
                let lw = if i < 16 {
                    w.limbs[i as usize]
                } else {
                    0u64
                };
                let v = self.iconst(T_I64, lw);
                self.store(v, dst, i * 8, false);
            }
            return true;
        }
        if k.kind == irc::CK_ITEM {
            let a = self.assoc_addr(c, b, &k);
            if a == VNONE {
                return false;
            }
            self.memcpy(dst, a, ti.size);
            return true;
        }
        return self.fail("constant-into");
    }
}
