// Prover package/module entrypoints (`check_kept`, `check_module`, `any_contracts`),
// parallel scheduling, purity/termination/panic-freedom scans, shells, and `@prove_exhaustive`.
import prove::prove::core as *;
import prove::terms as *;
import prove::path_facts as *;
import prove::solver as *;
import ast::ast as *;
import lexer::token as tok;
import lexer::token_type as tt;
import ir::core as ir;
import ir::lower as irl;
import ir::interp as iri;
import atomic;
import std::parallel::atomics as atm;
import std::parallel::data as dpar;
import std::mem::ptr;
import ir::facts as fx;
import ir::capture as cap;
import ir::inline as inl;
import ir::tailcall as tcl;
import module::loader as loader;
import utils::errors as diag;
import utils::diag_codes as dc;
import typechecker::render as rnd;
import prove::prove::types as *;
import prove::prove::invariants as *;
import prove::prove::vc as *;
import prove::prove::quant as *;
import prove::prove::unfold as *;
import prove::prove::places as *;
import prove::prove::footprint as *;
import prove::prove::claims as *;
import prove::prove::raw_mem as *;
import prove::prove::rvalues as *;
import prove::prove::seq_dict as *;
import prove::prove::calls as *;
import prove::prove::walk as *;

// Fixed per-function `@prove_exhaustive` budgets: each input gets an equal share so parallel
// range splitting cannot change which input fails or hits the step cap.
const PE_INPUTS_MAX: u64 = 65536;
const PE_STEPS: u64 = 67108864;
const NO_INPUT: u64 = 0xFFFFFFFFFFFFFFFFu64;
const PE_PARTS: u64 = 4;

const PD_INT: u8 = 0;
const PD_BOOL: u8 = 1;
const PD_ENUM: u8 = 2;

// One enumerable parameter axis (`PD_INT`/`PD_BOOL`/`PD_ENUM`) for exhaustive finite-domain
// `@exhaustive` verification (`PJob`), describing its value range and concrete enum tags/variants.
struct PDim {
    l: u32, // parameter local index in `CoreBody`
    kind: u8, // `PD_INT`, `PD_BOOL`, or `PD_ENUM`
    by_ref: bool,
    lo: BigInt,
    n: u64, // domain cardinality along this dimension
    count: BigInt,
    w: u16,
    sg: bool,
    tm: ModuleId,
    ty: TypeId,
    em: ModuleId,
    decl: NodeId,
    tags: Vector<i64>,
    vars: Vector<NodeId>,
}

// Shared work descriptor for parallel exhaustive `@exhaustive` checking across worker threads;
// `first` holds the minimum failing input index (atomic CAS) for deterministic counterexample reporting.
struct PJob {
    k: usize, // kept-body index in `irl::Keep`
    dims: Vector<PDim>,
    inputs: u64, // total Cartesian product size
    first: atm::Atomic<u64>, // earliest failing linear input index (`u64::MAX` while none)
}

// Per-slice result returned by an exhaustive-checking worker covering linear input range `[from, to)`.
struct PRes {
    job: u32,
    from: u64,
    to: u64,
    at: u64, // first failing input index in `[from, to)`, or `u64::MAX`
    cut: bool, // true if budget/timeout truncated this slice
    sp: tok::Span,
    msg: String,
    note: String,
    note2: String,
    reads: Vector<u64>,
}

const fn share(job: &PJob) u64 {
    return PE_STEPS / job.inputs;
}

// Mark kept `const fn` and spec bodies that transitively read `static mut`: such calls are not
pub(package) fn impure_const_set(p: &loader::Package, keep: &irl::Keep) Map<u64, bool> {
    let mut deps = Map::<u64, Vector<u64>>::new();
    return impure_consts(p, keep, &mut deps);
}

// pure functions of their arguments (raw-pointer reads stay pure per memory epoch via `reads_raw`).
fn impure_consts(p: &loader::Package, keep: &irl::Keep, deps: &mut Map<u64, Vector<u64>>) Map<u64, bool> {
    let mut out = Map::<u64, bool>::new();
    let n = keep.kept.len();
    let mut fns = Vector::<usize>::new();
    let mut fn_keys = Vector::<u64>::new();
    let mut impure_q = Vector::<usize>::new();
    // Phase 1: collect candidate `const fn` / spec kept bodies and index their DefId keys.
    let mut scratch_raw = Vector::<u8>::new();
    let mut scratch_body = ir::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
    for k in 0..n {
        let d = keep.kept.at(k).owner;
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !p.modules.at(d.module as usize).has_ast {
            continue;
        }
        let a = p.module_ast_const(d.module);
        if a.at_const(d.node).kind != NodeKind::NODE_FUNCTION || !a.ext(d.node).function.is_const() && !a.ext(d.node).function.is_spec() {
            continue;
        }
        let key = d.module as u64 << 32 | d.node as u64;
        let idx = fns.len();
        fns.push(k);
        fn_keys.push(key);
        let b = keep.body_or_unpack(k, &mut scratch_raw, &mut scratch_body);
        if reads_static_mut(p, b) {
            out.insert(key, true);
            impure_q.push(idx);
        }
    }
    let nf = fns.len();
    let mut ix = Map::<u64, usize>::new();
    ix.reserve(nf);
    for j in 0..nf {
        ix.insert(fn_keys[j], j);
    }
    let mut direct = Vector::<Vector<usize>>::with_capacity(nf);
    for _j in 0..nf {
        direct.push(Vector::<usize>::new());
    }
    // Phase 2: scan each body (parallelized when `nf >= 256`) for direct `static mut` reads and call edges.
    if p.jobs > 1 && nf >= 256 {
        let nw = (p.jobs as usize).min(nf / 32).max(1);
        let ka = (keep as *const irl::Keep) as usize;
        let fa = fns.as_ptr() as usize;
        let ixa = ((&ix) as *const Map<u64, usize>) as usize;
        let da = direct.as_mut_ptr() as usize;
        dpar::range_with(
            0..nw,
            dpar::Options { schedule: dpar::Schedule::Static, grain_size: 1 },
            |w: usize| {
                let lo = w * nf / nw;
                let hi = (w + 1) * nf / nw;
                // Safety: workers partition `0..nf` into disjoint `[lo, hi)` slices; only `dp[lo..hi]` is mutated.
                let kp = unsafe &*ptr::from_addr_mut::<irl::Keep>(ka);
                let fp = ptr::from_addr_mut::<usize>(fa);
                let ixm = unsafe &*ptr::from_addr_mut::<Map<u64, usize>>(ixa);
                let dp = ptr::from_addr_mut::<Vector<usize>>(da);
                let mut seen = Vector::<u32>::new();
                seen.resize_default(nf);
                let mut w_raw = Vector::<u8>::new();
                let mut w_body = ir::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
                for j in lo..hi {
                    let b = kp.body_or_unpack(unsafe fp[j], &mut w_raw, &mut w_body);
                    let v = unsafe &mut *(dp + j);
                    let mark = (j - lo + 1) as u32;
                    for bi in 0..b.blocks_len() {
                        let t = b.block(bi as u32).term;
                        if t.kind == ir::TM_CALL && t.callee.node != NODE_NONE {
                            if let Some(c) = ixm.get(&(t.callee.module as u64 << 32 | t.callee.node as u64)) {
                                let ci = *c;
                                if ci != j && seen[ci] != mark {
                                    seen.set(ci, mark);
                                    v.push(ci);
                                }
                            }
                        }
                    }
                }
            },
        );
        let mut reached_all = Vector::<Vector<u64>>::with_capacity(nf);
        for _j in 0..nf {
            reached_all.push(Vector::<u64>::new());
        }
        let fka = fn_keys.as_ptr() as usize;
        let ra = reached_all.as_mut_ptr() as usize;
        dpar::range_with(
            0..nw,
            dpar::Options { schedule: dpar::Schedule::Static, grain_size: 1 },
            |w: usize| {
                let lo = w * nf / nw;
                let hi = (w + 1) * nf / nw;
                // Safety: `dp` and `fkp` are read-only here; each worker mutates only its disjoint `rp[lo..hi]` range.
                let dp = ptr::from_addr_mut::<Vector<usize>>(da);
                let fkp = ptr::from_addr_mut::<u64>(fka);
                let rp = ptr::from_addr_mut::<Vector<u64>>(ra);
                let mut seen = Vector::<u32>::new();
                seen.resize_default(nf);
                let mut stack = Vector::<usize>::new();
                for j in lo..hi {
                    let dj = unsafe &*(dp + j);
                    if dj.len() == 0 {
                        continue;
                    }
                    let mark = (j - lo + 1) as u32;
                    seen.set(j, mark);
                    stack.clear_copy();
                    for k in 0..dj.len() {
                        let c = (*dj)[k];
                        if seen[c] != mark {
                            seen.set(c, mark);
                            stack.push(c);
                        }
                    }
                    let reached = unsafe &mut *(rp + j);
                    reached.reserve(dj.len());
                    for _s in 0..nf {
                        if stack.len() == 0 {
                            break;
                        }
                        let c = stack[stack.len() - 1];
                        stack.truncate_copy(stack.len() - 1);
                        reached.push(unsafe fkp[c]);
                        let dc = unsafe &*(dp + c);
                        for k in 0..dc.len() {
                            let nc = dc[k];
                            if seen[nc] != mark {
                                seen.set(nc, mark);
                                stack.push(nc);
                            }
                        }
                    }
                }
            },
        );
        deps.reserve(nf);
        for j in 0..nf {
            if reached_all[j].len() != 0 {
                deps.insert(fn_keys[j], replace(reached_all.index_mut(j), Vector::<u64>::new()));
            }
        }
    } else {
        let mut seen = Vector::<u32>::new();
        seen.resize_default(nf);
        for j in 0..nf {
            let b = keep.body_or_unpack(fns[j], &mut scratch_raw, &mut scratch_body);
            let v = direct.index_mut(j);
            let mark = (j + 1) as u32;
            for bi in 0..b.blocks_len() {
                let t = b.block(bi as u32).term;
                if t.kind == ir::TM_CALL && t.callee.node != NODE_NONE {
                    if let Some(c) = ix.get(&(t.callee.module as u64 << 32 | t.callee.node as u64)) {
                        let ci = *c;
                        if ci != j && seen[ci] != mark {
                            seen.set(ci, mark);
                            v.push(ci);
                        }
                    }
                }
            }
        }
        deps.reserve(nf);
        let mut stack = Vector::<usize>::new();
        let stamp_base = (nf + 1) as u32;
        for j in 0..nf {
            if direct[j].len() == 0 {
                continue;
            }
            let mark = stamp_base + j as u32;
            seen.set(j, mark);
            stack.clear_copy();
            for k in 0..direct[j].len() {
                let c = direct[j][k];
                if seen[c] != mark {
                    seen.set(c, mark);
                    stack.push(c);
                }
            }
            let mut reached = Vector::<u64>::with_capacity(direct[j].len());
            for _s in 0..nf {
                if stack.len() == 0 {
                    break;
                }
                let c = stack[stack.len() - 1];
                stack.truncate_copy(stack.len() - 1);
                reached.push(fn_keys[c]);
                let dc = &direct[c];
                for k in 0..dc.len() {
                    let nc = dc[k];
                    if seen[nc] != mark {
                        seen.set(nc, mark);
                        stack.push(nc);
                    }
                }
            }
            if reached.len() != 0 {
                deps.insert(fn_keys[j], reached);
            }
        }
    }
    // Phase 3: reverse-BFS transitive closure marking every caller of an impure function impure.
    if impure_q.len() != 0 {
        let mut rev = Vector::<Vector<usize>>::with_capacity(nf);
        for _j in 0..nf {
            rev.push(Vector::<usize>::new());
        }
        for j in 0..nf {
            let dj = &direct[j];
            for k in 0..dj.len() {
                rev.index_mut(dj[k]).push(j);
            }
        }
        let mut is_imp = Vector::<bool>::new();
        is_imp.resize_default(nf);
        for i in 0..impure_q.len() {
            is_imp.set(impure_q[i], true);
        }
        let mut qi: usize = 0;
        while qi < impure_q.len() {
            let cur = impure_q[qi];
            qi += 1;
            let callers = &rev[cur];
            for k in 0..callers.len() {
                let caller = callers[k];
                if !is_imp[caller] {
                    is_imp.set(caller, true);
                    out.insert(fn_keys[caller], true);
                    impure_q.push(caller);
                }
            }
        }
    }
    return out;
}

fn reads_static_mut(p: &loader::Package, b: &ir::CoreBody) bool {
    for l in 0..b.locals_len() {
        let d = b.local(l as u32).item;
        if b.local(l as u32).storage != ir::LS_STATIC_REF || d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !p.modules.at(
            d.module as usize,
        ).has_ast {
            continue;
        }
        let n = p.module_ast_const(d.module).at_const(d.node);
        if n.kind == NodeKind::NODE_CONST && n.as_const_def().is_static_mut {
            return true;
        }
    }
    return false;
}

extend Prover {
    pub(module) fn needs_proof(self: &mut Self, b: &ir::CoreBody) bool {
        let mut need = has_sites(b) || self.inv_body(b);
        for pi in 0..b.places_len() {
            if need {
                break;
            }
            let pl = b.place(pi as u32);
            let mut c = false;
            for d in 1..3u32 {
                if pl.proj_len >= d {
                    let pj = b.proj(pl.proj_start + pl.proj_len - d);
                    c = c || pj.kind == ir::PJ_DEREF && self.counted(b.module, pj.ty);
                }
            }
            need = c && (self.counter_place(b, b.module, &pl, false).0 != TYPE_NONE || self.counter_place(
                b,
                b.module,
                &pl,
                true,
            ).0 != TYPE_NONE || self.guard_place(b, b.module, &pl));
        }
        if !need {
            for l in 0..b.locals_len() {
                if self.static_inv_fn(b, l as u32) != NODE_NONE || self.static_tinv(b, l as u32) {
                    need = true;
                    break;
                }
            }
        }
        if !need {
            for bi in 0..b.blocks_len() {
                let t = b.block(bi as u32).term;
                if t.kind == ir::TM_CALL && self.has_clause(self.contract_of(t.callee), CT_REQUIRES) {
                    need = true;
                    break;
                }
            }
        }
        need = need || b.has_unchecked;
        for oi in 0..b.operands_len() {
            let op = b.operand(oi as u32);
            if op.kind == ir::OP_CONST {
                let c = b.constant(op.data);
                if c.kind == ir::CK_ITEM && self.has_clause(self.contract_of(c.item), CT_REQUIRES) && !self.handoff_arg(
                    b,
                    oi as u32,
                ) {
                    let sp = c.raw;
                    self.m = b.module;
                    self.report(
                        oi as u64 | 0xFF00000000000000u64,
                        dc::CANNOT_PROVE_CONTRACT,
                        sp,
                        format("a function with a 'requires' clause cannot be used as a value"),
                        String::from_str(
                            "a call through the value proves no 'requires': call the function directly, or from a closure that proves it",
                        ),
                    );
                }
            }
        }
        return need;
    }

    pub(module) fn facts_wanted(self: &mut Self, b: &ir::CoreBody, needs: bool) bool {
        self.bin_facts = false;
        let mut has_chk = false;
        let mut has_bin = false;
        let mut has_ovf = false;
        for r in 0..b.rvalues_len() {
            let rv = b.rvalue(r as u32);
            has_chk = has_chk || rv.kind == ir::RV_INTRINSIC && (rv.c == ir::IN_BOUNDS || rv.c == ir::IN_RANGE_BOUNDS || rv.c == ir::IN_BOUNDS_GROUP);
            has_bin = has_bin || rv.kind == ir::RV_BINARY && (rv.c == tt::TokenType::Slash as u8 || rv.c == tt::TokenType::Percent as u8 || rv.c == tt::TokenType::LeftShift as u8 || rv.c == tt::TokenType::RightShift as u8) && b.operand(
                rv.b,
            ).kind != ir::OP_CONST;
            has_ovf = has_ovf || rv.kind == ir::RV_BINARY && (rv.c == tt::TokenType::Plus as u8 || rv.c == tt::TokenType::Minus as u8 || rv.c == tt::TokenType::Star as u8);
        }
        let mut has_term = false;
        let mut has_call_chk = false;
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if needs && (t.kind == ir::TM_SWITCH || t.kind == ir::TM_ASSERT) {
                has_term = true;
            }
            if !has_call_chk && t.kind == ir::TM_CALL && t.callee.node != NODE_NONE && inl::std_bounds_kind(
                self.pkg(),
                t.callee,
                t.args_len,
            ) != ir::SBK_NONE {
                has_call_chk = true;
            }
        }
        if !has_chk && !has_bin && !has_ovf && !has_term && !has_call_chk || b.owner.node == NODE_NONE || (b.owner.node & NODE_BODY) != 0 {
            return false;
        }
        let a = self.ast_of(b.owner.module);
        if a.at_const(b.owner.node).kind == NodeKind::NODE_FUNCTION && (a.attr_of(b.owner.node, AttrKind::ATTR_EXPORT) != null || self.pkg().is_entry(
            b.owner.module,
            b.owner.node,
        )) {
            return false;
        }
        if needs || has_sites(b) {
            self.bin_facts = has_bin;
            return true;
        }
        if !has_chk && !has_bin && !has_call_chk {
            return false;
        }
        for l in 0..b.locals_len() {
            let t = b.local(l as u32).ty;
            if t != TYPE_NONE && self.ast_of(b.module).type_at(t).has_pat() {
                self.bin_facts = has_bin;
                return true;
            }
        }
        if !has_chk || b.blocks_len() > 64 {
            return false;
        }
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if t.kind != ir::TM_CALL || t.callee.node == NODE_NONE || self.pkg().in_std(t.callee.module as usize) {
                continue;
            }
            let c = self.contract_of(t.callee);
            if self.has_clause(c, CT_ENSURES) {
                self.bin_facts = has_bin;
                return true;
            }
        }
        return false;
    }

    fn scan_lazy(self: &mut Self, b: &ir::CoreBody) {
        let nl = b.locals_len();
        let mut inloop = Vector::<bool>::new();
        inloop.resize_default(b.blocks_len());
        if self.fx.rpo_of.len() == b.blocks_len() {
            for h in 0..b.blocks_len() {
                if self.fx.is_header(h as u32) {
                    self.fx.loop_scan(h as u32);
                    for j in 0..self.fx.lblocks.len() {
                        inloop.set(self.fx.lblocks[j] as usize, true);
                    }
                }
            }
        }
        let mut defs = Vector::<u32>::new();
        defs.resize_default(nl);
        for bi in 0..b.blocks_len() {
            let bb = b.block(bi as u32);
            for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                let st = b.stmt(sid);
                if st.kind != ir::ST_ASSIGN || b.place(st.place).proj_len != 0 {
                    continue;
                }
                let d = b.place(st.place).base as usize;
                let rv = b.rvalue(st.rvalue);
                let one = rv.kind == ir::RV_REF && !inloop[bi] && b.place(rv.a).proj_len != 0;
                defs.set(d, defs[d] + pick(one, 1u32, 2u32));
            }
            let t = bb.term;
            if t.kind == ir::TM_CALL {
                for j in t.dests_start..t.dests_start + t.dests_len {
                    let d = b.place(b.dest_arg(j as usize)).base as usize;
                    defs.set(d, defs[d] + 2);
                }
                for j in 0..t.args_len {
                    let op = b.operand(b.oper_arg((t.args_start + j) as usize));
                    if op.kind != ir::OP_CONST && self.autoref(b, b.module, &t, j) {
                        let d = b.place(op.data).base as usize;
                        defs.set(d, defs[d] + 2);
                    }
                }
            }
        }
        self.lazy.clear_copy();
        for l in 0..nl {
            self.lazy.push(defs[l] == 1);
        }
        for j in 0..b.operands_len() {
            let o = b.operand(j as u32);
            if o.kind == ir::OP_COPY || o.kind == ir::OP_MOVE {
                let p = b.place(o.data);
                if p.proj_len == 0 || b.proj(p.proj_start).kind != ir::PJ_DEREF {
                    self.lazy.set(p.base as usize, false);
                }
            }
        }
        for r in 0..b.rvalues_len() {
            let rv = b.rvalue(r as u32);
            if rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR || rv.kind == ir::RV_SLICE {
                let src = b.place(rv.a).base as usize;
                self.lazy.set(src, false);
            }
        }
    }

    // Pre-pass over `CoreBody` `b` run before symbolic execution (`walk_body`): classifies every local's
    // tracking/memory status (`tracked`, `is_mem`, `pref_*`), identifies ghost-only temporaries (`ghost_tmp`),
    // static-invariant references, closure captures, and `Vector::as_slice` borrow pairs (`vborrow`).
    pub(module) fn scan_tracked(self: &mut Self, b: &ir::CoreBody) {
        let nl = b.locals_len();
        self.pref_tg.clear_copy();
        self.pref_tgty.clear();
        self.pref_m.clear();
        self.pref_at.clear_copy();
        self.pref_n.clear_copy();
        self.pref_key.clear_copy();
        self.pref_ty.clear();
        self.pref_km.clear();
        self.pref_by.clear();
        self.tracked.clear_copy();
        self.is_mem.clear_copy();
        self.mem_list.clear_copy();
        self.has_st_inv = false;
        // Phase 1: initialize per-local `tracked`/`is_mem` flags (marking `LS_STATIC_REF` and static invariants).
        let mut all_scalar = true;
        for l in 0..nl {
            let loc = b.local(l as u32);
            self.tracked.push(loc.storage != ir::LS_STATIC_REF);
            self.is_mem.push(false);
            if loc.storage == ir::LS_STATIC_REF {
                all_scalar = false;
                if self.static_inv_fn(b, l as u32) != NODE_NONE {
                    self.has_st_inv = true;
                }
            } else if all_scalar {
                let lk = self.ast_of(b.module).type_at(loc.ty).kind;
                if lk != TypeKind::TYPE_BUILTIN && lk != TypeKind::TYPE_NEVER {
                    all_scalar = false;
                }
            }
        }
        if all_scalar {
            let mut simple = true;
            for si in 0..b.stmts_len() {
                let st = b.stmt(si as u32);
                if st.kind == ir::ST_ASSIGN {
                    let rk = b.rvalue(st.rvalue).kind;
                    if rk == ir::RV_REF || rk == ir::RV_ADDR || rk == ir::RV_SLICE || rk == ir::RV_CLOSURE || rk == ir::RV_CAST || rk == ir::RV_AGGREGATE {
                        simple = false;
                        break;
                    }
                }
            }
            if simple {
                for bi in 0..b.blocks_len() {
                    let t = b.block(bi as u32).term;
                    if t.kind == ir::TM_CALL && !self.is_ghost(t.callee) {
                        simple = false;
                        break;
                    }
                }
            }
            if simple {
                self.ptr_cast = false;
                self.scoped.clear_copy();
                self.scoped.resize_default(nl);
                if self.scoped_in.len() != 0 {
                    self.scoped_in.clear();
                }
                if self.st_lit.len() != 0 {
                    self.st_lit.clear();
                }
                if self.st_whole.len() != 0 {
                    self.st_whole.clear();
                }
                self.cell_tmp.clear_copy();
                self.cell_tmp.resize_default(nl);
                self.ghost_tmp.clear_copy();
                self.ghost_tmp.resize_default(nl);
                if self.chain_end.len() != 0 {
                    self.chain_end.clear();
                }
                if self.vec_elem_ref.len() != 0 {
                    self.vec_elem_ref.clear();
                }
                if self.slice_elem_ref.len() != 0 {
                    self.slice_elem_ref.clear();
                }
                if self.view_ub.len() != 0 {
                    self.view_ub.clear();
                }
                if self.ep_ubs.len() != 0 {
                    self.ep_ubs.clear();
                }
                if self.ep_ub_meta.len() != 0 {
                    self.ep_ub_meta.clear();
                }
                self.chain_only.assign_fill(nl, true);
                if self.st_arg_of.len() != 0 {
                    self.st_arg_of.clear();
                }
                if self.st_varg0.len() != 0 {
                    self.st_varg0.clear();
                }
                self.st_bad_el.assign_fill(nl, false);
                self.st_bad.assign_fill(nl, false);
                if self.vborrow.len() != 0 {
                    self.vborrow.clear();
                }
                self.cblocks.clear_copy();
                self.cblocks.resize_default((b.blocks_len() + 63) / 64);
                for j in 0..b.contracts.len() {
                    ir::site_mark(b, b.contracts[j], &mut self.cblocks);
                }
                return;
            }
        }
        self.ptr_cast = self.has_ptr_cast(b.module, b);
        self.scan_lazy(b);
        let mut uses = self.take_u32();
        uses.assign_fill(nl, 0);
        for j in 0..b.operands_len() {
            let o = b.operand(j as u32);
            if o.kind == ir::OP_COPY || o.kind == ir::OP_MOVE {
                let l = b.place(o.data).base as usize;
                uses.set(l, uses[l] + 1);
            }
        }
        self.scoped.clear_copy();
        self.scoped.resize_default(nl);
        self.scoped_in.clear();
        self.st_lit.clear();
        // Phase 2: scan assignments and calls for address-taken locals, `pref` targets, and `ghost_tmp` markers.
        self.st_whole.clear();
        for si in 0..b.stmts_len() {
            let st = b.stmt(si as u32);
            if st.kind != ir::ST_ASSIGN || b.place(st.place).proj_len != 0 {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            let d = b.place(st.place).base;
            if rv.kind == ir::RV_AGGREGATE && rv.c == ir::AGG_STRUCT {
                self.st_lit.insert(d, st.rvalue);
            } else if rv.kind == ir::RV_REF && rv.b != 0 && b.place(rv.a).proj_len == 0 {
                self.st_whole.insert(d, b.place(rv.a).base);
            }
        }
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if t.kind != ir::TM_CALL || self.is_ghost(t.callee) {
                continue;
            }
            let mut ok = true;
            for j in t.dests_start..t.dests_start + t.dests_len {
                ok = ok && self.frozen(b.module, b.place(b.dest_arg(j as usize)).ty);
            }
            for j in 0..t.args_len {
                let op = b.operand(b.oper_arg((t.args_start + j) as usize));
                let shared = self.ast_of(b.module).type_at(op.ty).kind == TypeKind::TYPE_REFERENCE && self.ast_of(
                    b.module,
                ).type_at(op.ty).qualifier != TypeQualifier::TYPE_QUAL_MUT as u8;
                let tmp = op.kind != ir::OP_CONST && b.place(op.data).proj_len == 0 && b.local(b.place(op.data).base).storage == ir::LS_TEMP;
                ok = ok && (op.kind == ir::OP_CONST || self.frozen(b.module, op.ty) || shared || tmp && !self.autoref(
                    b,
                    b.module,
                    &t,
                    j,
                ));
            }
            if !ok {
                continue;
            }
            let mut n: u32 = 0;
            let mut last = NONE;
            let mut holder = NONE;
            for j in 0..t.args_len {
                let op = b.operand(b.oper_arg((t.args_start + j) as usize));
                if op.kind == ir::OP_CONST || self.frozen(b.module, op.ty) {
                    continue;
                }
                let base = b.place(op.data).base;
                let y = self.ast_of(b.module).type_at(op.ty);
                if y.kind == TypeKind::TYPE_REFERENCE && y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 && b.place(
                    op.data,
                ).proj_len == 0 {
                    if self.callee_may_keep(&t, j) {
                        n = 2;
                        break;
                    }
                    n += 1;
                    last = base;
                    holder = NONE;
                } else if b.place(op.data).proj_len == 0 && uses[base as usize] == 1 && self.st_lit.contains_key(&base) {
                    let rv = b.rvalue(*self.st_lit.get(&base).unwrap());
                    for q in rv.a..rv.a + rv.b {
                        let o = b.oper_arg(q as usize);
                        if o == ir::IR_NONE || b.operand(o).kind == ir::OP_CONST || b.place(b.operand(o).data).proj_len != 0 {
                            continue;
                        }
                        let fy = self.ast_of(b.module).type_at(b.operand(o).ty);
                        if fy.kind == TypeKind::TYPE_REFERENCE && fy.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                            if self.callee_may_keep(&t, j) {
                                n = 2;
                                break;
                            }
                            n += 1;
                            last = b.place(b.operand(o).data).base;
                            holder = base;
                        }
                    }
                }
            }
            if n == 1 && uses[last as usize] == 1 && b.local(last).storage == ir::LS_TEMP && (holder == NONE || self.st_whole.contains_key(
                &last,
            )) {
                self.scoped.set(last as usize, true);
                if holder != NONE {
                    self.scoped_in.insert(holder, *self.st_whole.get(&last).unwrap());
                }
            }
        }
        self.cell_tmp.clear_copy();
        self.cell_tmp.resize_default(nl);
        self.ghost_tmp.clear_copy();
        self.ghost_tmp.resize_default(nl);
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if t.kind == ir::TM_CALL && self.is_ghost(t.callee) && !(self.is_lemma(t.callee) && self.mentions_owns(
                t.callee,
            )) {
                for j in 0..t.args_len {
                    let op = b.operand(b.oper_arg((t.args_start + j) as usize));
                    if op.kind == ir::OP_CONST || b.place(op.data).proj_len != 0 {
                        continue;
                    }
                    let l = b.place(op.data).base as usize;
                    if uses[l] == 1 && b.local(l as u32).storage == ir::LS_TEMP && self.shared_param(&t, j) {
                        self.ghost_tmp.set(l, true);
                    }
                }
            }
            if t.kind != ir::TM_CALL || self.is_ghost(t.callee) || !self.ref_free_results(b, &t) {
                continue;
            }
            for j in 0..t.args_len {
                let op = b.operand(b.oper_arg((t.args_start + j) as usize));
                if op.kind == ir::OP_CONST || b.place(op.data).proj_len != 0 {
                    continue;
                }
                let l = b.place(op.data).base as usize;
                if uses[l] == 1 && b.local(l as u32).storage == ir::LS_TEMP && self.shared_param(&t, j) && self.plain_struct_ref(
                    b.module,
                    op.ty,
                ) {
                    self.cell_tmp.set(l, true);
                }
            }
        }
        self.chain_end.clear();
        self.vec_elem_ref.clear();
        self.slice_elem_ref.clear();
        self.view_ub.clear();
        self.ep_ubs.clear();
        self.ep_ub_meta.clear();
        self.chain_only.clear_copy();
        self.chain_only.resize_default(nl);
        self.st_arg_of.clear();
        self.st_varg0.clear();
        self.st_bad_el.assign_fill(nl, false);
        self.st_bad.assign_fill(nl, false);
        let mut ops = self.take_u32();
        for si in 0..b.stmts_len() {
            let st = b.stmt(si as u32);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            if tcl::rv_place(&rv) {
                let p = b.place(rv.a);
                if p.proj_len == 0 {
                    self.st_bad_el.set(p.base as usize, true);
                }
            }
            ops.clear_copy();
            tcl::rv_operands(b, &rv, &mut ops);
            for k in 0..ops.len() {
                let op = b.operand(ops[k]);
                if op.kind != ir::OP_CONST && b.place(op.data).proj_len == 0 {
                    self.st_bad_el.set(b.place(op.data).base as usize, true);
                }
            }
        }
        self.put_u32(ops);
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if t.kind == ir::TM_CALL {
                for j in 0..t.args_len {
                    let op = b.operand(b.oper_arg((t.args_start + j) as usize));
                    if op.kind != ir::OP_CONST && b.place(op.data).proj_len == 0 {
                        self.st_bad_el.set(b.place(op.data).base as usize, true);
                    }
                }
            }
            if t.kind != ir::TM_CALL {
                continue;
            }
            let vk = self.sq_kind(b, b.module, &t);
            let sbk = if t.callee.node != NODE_NONE {
                inl::std_bounds_kind(self.pkg(), t.callee, t.args_len)
            } else {
                ir::SBK_NONE
            };
            if (vk == VK_INDEX_MUT || vk == VK_SINDEX_MUT || sbk == ir::SBK_ELEM_SET) && t.args_len >= 2 {
                let op0 = b.operand(b.oper_arg(t.args_start as usize));
                if op0.kind != ir::OP_CONST && !self.autoref(b, b.module, &t, 0) {
                    let pl0 = b.place(op0.data);
                    if pl0.proj_len == 0 {
                        let safe_el = if sbk == ir::SBK_ELEM_SET {
                            true
                        } else if t.dests_len == 1 {
                            let dp = b.place(b.dest_arg(t.dests_start as usize));
                            dp.proj_len == 0 && b.local(dp.base).storage == ir::LS_TEMP && !self.st_bad_el[dp.base as usize]
                        } else {
                            false
                        };
                        if safe_el {
                            self.st_varg0.insert(pl0.base, bi as u32);
                        }
                    }
                }
            }
            let plain = !self.is_ghost(t.callee) && vk == 0;
            for j in 0..t.args_len {
                let op = b.operand(b.oper_arg((t.args_start + j) as usize));
                if op.kind == ir::OP_CONST {
                    continue;
                }
                let pl = b.place(op.data);
                if self.autoref(b, b.module, &t, j) {
                    let frees = self.ref_free_results(b, &t) || self.result_frees(&t);
                    if !self.shared_read(b, &t, j) && !self.cell_read(b, &t, j) && !(plain && frees && self.elided_ref_param(
                        &t,
                        j,
                    )) {
                        self.st_bad.set(pl.base as usize, true);
                    }
                } else if plain && pl.proj_len == 0 && self.elided_ref_param(&t, j) {
                    self.st_arg_of.insert(pl.base, bi as u32);
                }
            }
        }
        // Phase 3: detect closure captures, contract-only blocks, and `Vector::as_slice` borrow links (`vborrow`).
        for si in 0..b.stmts_len() {
            let st = b.stmt(si as u32);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind == ir::RV_CLOSURE {
                for j in rv.a..rv.a + rv.b {
                    let op = b.operand(b.oper_arg(j as usize));
                    if op.kind != ir::OP_CONST {
                        self.st_bad.set(b.place(op.data).base as usize, true);
                    }
                }
                continue;
            }
            if rv.kind != ir::RV_REF && rv.kind != ir::RV_ADDR && rv.kind != ir::RV_SLICE {
                continue;
            }
            let p = b.place(rv.a);
            let dp = b.place(st.place);
            let mut end = NONE;
            if rv.kind == ir::RV_REF && !self.ptr_cast && !self.has_deref(b, &p, 0) && dp.proj_len == 0 && b.local(
                dp.base,
            ).storage == ir::LS_TEMP && uses[dp.base as usize] == 1 {
                let mut cur = dp.base;
                for _k in 0..CHAIN_CALLS {
                    let bi = switch self.st_arg_of.get(&cur) {
                        Some(x) => *x,
                        None => {
                            break;
                        },
                    };
                    let t = b.block(bi).term;
                    if self.ref_free_results(b, &t) || self.result_frees(&t) {
                        end = bi;
                        break;
                    }
                    if t.dests_len != 1 {
                        break;
                    }
                    let np = b.place(b.dest_arg(t.dests_start as usize));
                    if np.proj_len != 0 || b.local(np.base).storage != ir::LS_TEMP || uses[np.base as usize] != 1 {
                        break;
                    }
                    cur = np.base;
                }
            }
            if rv.kind == ir::RV_REF && rv.b != 0 && dp.proj_len == 0 && b.local(dp.base).storage == ir::LS_TEMP && uses[dp.base as usize] == 1 && self.st_varg0.contains_key(
                &dp.base,
            ) {
                let pty = self.proj_base_ty(b, &p, p.proj_len);
                let (dm, dd) = self.decl_of(b.module, pty);
                if dm == self.vecl.mid && dd == self.vecl.node {
                    self.vec_elem_ref.insert(si as u32, true);
                } else if dm == self.smut.mid && dd == self.smut.node {
                    self.slice_elem_ref.insert(si as u32, true);
                }
            }
            if end != NONE {
                self.chain_end.insert(si as u32, end);
            } else {
                self.st_bad.set(p.base as usize, true);
            }
        }
        self.put_u32(uses);
        for l in 0..nl {
            self.chain_only.set(l, !self.st_bad[l]);
        }
        self.cblocks.clear_copy();
        self.cblocks.resize_default((b.blocks_len() + 63) / 64);
        for j in 0..b.contracts.len() {
            ir::site_mark(b, b.contracts[j], &mut self.cblocks);
        }
        for bi in 0..b.blocks_len() {
            let bk = b.block(bi as u32);
            let ghost = ir::in_blocks(&self.cblocks, bi as u32);
            for sid in bk.stmt_start..bk.stmt_start + bk.stmt_len {
                let s = b.stmt(sid);
                if s.kind != ir::ST_ASSIGN {
                    continue;
                }
                let rv = b.rvalue(s.rvalue);
                if rv.kind == ir::RV_ADDR || rv.kind == ir::RV_REF || rv.kind == ir::RV_SLICE {
                    let p = b.place(rv.a);
                    let dp = b.place(s.place);
                    let ghost_borrow = rv.kind == ir::RV_REF && rv.b == 0 && dp.proj_len == 0 && self.ghost_tmp[dp.base as usize];
                    let lent = ghost_borrow || rv.kind == ir::RV_REF && (rv.b != 0 && member_place(b, &p) && dp.proj_len == 0 && self.scoped[dp.base as usize] || rv.b == 0 && dp.proj_len == 0 && self.cell_tmp[dp.base as usize]) && !self.ptr_cast;
                    let lty = b.local(p.base).ty;
                    let named = ghost && b.local(p.base).storage != ir::LS_TEMP;
                    if !lent && !named && !self.owned_elem(b, &p) && !self.slice_elem_ref.contains_key(&sid) && (rv.kind != ir::RV_REF || rv.b != 0 || self.ptr_cast || !self.frozen(
                        b.module,
                        lty,
                    ) && !self.container(b.module, lty) && !self.cell_free_of(b.module, lty, NODE_NONE)) {
                        self.is_mem.set(p.base as usize, true);
                    }
                } else if rv.kind == ir::RV_CLOSURE {
                    for j in rv.a..rv.a + rv.b {
                        let op = b.operand(b.oper_arg(j as usize));
                        if op.kind != ir::OP_CONST {
                            self.is_mem.set(b.place(op.data).base as usize, true);
                        }
                    }
                }
            }
        }
        self.vborrow.clear();
        for bi in 0..b.blocks_len() {
            let bk = b.block(bi as u32);
            if bk.term.kind != ir::TM_CALL || bk.term.args_len != 1 || bk.stmt_len == 0 || self.sq_kind(
                b,
                b.module,
                &bk.term,
            ) != VK_AS_SLICE {
                continue;
            }
            let sid = bk.stmt_start + bk.stmt_len - 1;
            let st = b.stmt(sid);
            let op = b.operand(b.oper_arg(bk.term.args_start as usize));
            if st.kind == ir::ST_ASSIGN && op.kind != ir::OP_CONST && b.place(op.data).proj_len == 0 && st.place == op.data && b.rvalue(
                st.rvalue,
            ).kind == ir::RV_REF {
                self.vborrow.insert(sid, true);
            }
        }
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if t.kind != ir::TM_CALL {
                continue;
            }
            let sk = self.sq_kind(b, b.module, &t);
            let mut mut_view = false;
            if (sk == VK_RANGE_MUT || sk == VK_AS_SLICE) && t.dests_len == 1 && t.args_len != 0 {
                let (dm, dd) = self.decl_of(b.module, b.place(b.dest_arg(t.dests_start as usize)).ty);
                let mut rty = b.operand(b.oper_arg(t.args_start as usize)).ty;
                if self.ast_of(b.module).type_at(rty).kind == TypeKind::TYPE_REFERENCE {
                    rty = self.ast_of(b.module).type_at(rty).as_data.elem;
                }
                let (rm, rd) = self.decl_of(b.module, rty);
                mut_view = dd != NODE_NONE && dm == self.smut.mid && dd == self.smut.node && !(rd != NODE_NONE && rm == self.smut.mid && rd == self.smut.node);
            }
            if sk != 0 && !mut_view || !mut_view && self.borrow_ends(b, &t) {
                continue;
            }
            for j in 0..t.args_len {
                if self.autoref(b, b.module, &t, j) && !self.shared_read(b, &t, j) && !self.cell_read(b, &t, j) {
                    let op = b.operand(b.oper_arg((t.args_start + j) as usize));
                    self.is_mem.set(b.place(op.data).base as usize, true);
                }
            }
        }
        for l in 0..nl {
            if self.is_mem[l] && self.tracked[l] {
                self.mem_list.push(l as u32);
            }
        }
    }

    pub(module) fn reveal_scan(self: &mut Self, b: &ir::CoreBody) {
        self.reveal.clear_copy();
        if !self.is_lemma(b.owner) {
            return;
        }
        let mut bits = Vector::<u64>::new();
        bits.resize_default((b.blocks_len() + 63) / 64);
        for j in 0..b.contracts.len() {
            if b.contracts[j].kind == CT_REQUIRES || b.contracts[j].kind == CT_ENSURES {
                ir::site_mark(b, b.contracts[j], &mut bits);
            }
        }
        for bi in 0..b.blocks_len() {
            let t = b.block(bi as u32).term;
            if !ir::in_blocks(&bits, bi as u32) || t.kind != ir::TM_CALL || t.callee.node == NODE_NONE || (t.callee.node & NODE_BODY) != 0 {
                continue;
            }
            if self.pkg().modules.at(t.callee.module as usize).has_ast && self.ast_of(t.callee.module).attr_of(
                t.callee.node,
                AttrKind::ATTR_OPAQUE,
            ) != null {
                let k = t.callee.module as u64 << 32 | t.callee.node as u64;
                if !self.reveal.contains(&k) {
                    self.reveal.push(k);
                }
            }
        }
    }

    pub(module) fn ends(self: &mut Self, d: DefId, depth: u32) bool {
        return self.ends_k(d, depth, false);
    }

    pub(module) fn ends_k(self: &mut Self, d: DefId, depth: u32, dispatch: bool) bool {
        if self.total(d) || self.panics(d) || self.wide_kind(d) != 0 || self.soft_kind(d) != 0 || self.unal_kind(d) != 0 || self.float_op(
            d,
        ) {
            return true;
        }
        if dispatch && d.node != NODE_NONE && self.iface_fn(d) && self.ast_of(d.module).ext(d.node).function.body == NODE_NONE {
            return true;
        }
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 {
            return false;
        }
        if depth > 8 {
            self.ends_open = true;
            return false;
        }
        let key = d.module as u64 << 32 | d.node as u64 | pick(dispatch, 1u64 << 31, 0u64);
        if let Some(v) = self.ends_memo.get(&key) {
            return *v;
        }
        if self.ends_busy.contains(&key) {
            self.ends_open = true;
            return false;
        }
        let open0 = replace(&mut self.ends_open, false);
        self.ends_busy.push(key);
        let r = self.ends_body(d, depth, dispatch);
        let _ = self.ends_busy.pop();
        if r || !self.ends_open || depth == 0 {
            self.ends_memo.insert(key, r);
        }
        self.ends_open = self.ends_open || open0;
        return r;
    }

    pub(module) fn reads_only(self: &mut Self, d: DefId, depth: u32) bool {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.is_const_fn(d) {
            return false;
        }
        if self.total(d) || self.wide_kind(d) != 0 || self.soft_kind(d) != 0 || self.float_op(d) {
            return true;
        }
        if depth > 8 {
            self.ro_open = true;
            return false;
        }
        let key = d.module as u64 << 32 | d.node as u64;
        if let Some(v) = self.ro_memo.get(&key) {
            return *v;
        }
        if self.ro_busy.contains(&key) {
            self.ro_open = true;
            return false;
        }
        let open0 = replace(&mut self.ro_open, false);
        self.ro_busy.push(key);
        let r = self.ends(d, 0) && self.reads_only_body(d, depth);
        let _ = self.ro_busy.pop();
        if r || !self.ro_open || depth == 0 {
            self.ro_memo.insert(key, r);
        }
        self.ro_open = self.ro_open || open0;
        return r;
    }

    pub(module) fn index_call(self: &mut Self, b: &ir::CoreBody, t: &ir::Terminator) bool {
        let k = self.sq_kind(b, b.module, t);
        if k == VK_INDEX || k == VK_SINDEX || k == VK_INDEX_MUT || k == VK_SINDEX_MUT || k == VK_RANGE || k == VK_RANGE_MUT {
            return true;
        }
        return inl::std_bounds_kind(self.pkg(), t.callee, t.args_len) != ir::SBK_NONE;
    }

    pub(module) fn may_panic_fn(self: &mut Self, d: DefId, depth: u32) u32 {
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || !self.pkg().modules.at(d.module as usize).has_ast {
            return 0;
        }
        let a = self.ast_of(d.module);
        let sp = a.at_const(a.ext_name(d.node)).span;
        if self.panics(d) {
            return pick(self.exits(d), 0u32, self.mp_site(d.module, sp));
        }
        if a.at_const(d.node).kind == NodeKind::NODE_FUNCTION && a.ext(d.node).function.is_extern() {
            return 0;
        }
        if self.iface_fn(d) || self.total(d) || self.unal_kind(d) != 0 {
            return 0;
        }
        let c = self.contract_of(d);
        if self.proves_no_panic(d, c) {
            return pick(self.may_panic_clause(c), self.mp_site(d.module, sp), 0u32);
        }
        if self.is_ghost(d) || self.wide_kind(d) != 0 || self.soft_kind(d) != 0 {
            return 0;
        }
        if depth > 8 {
            self.mp_open = true;
            return self.mp_site(d.module, sp);
        }
        let key = d.module as u64 << 32 | d.node as u64;
        if let Some(v) = self.mp_memo.get(&key) {
            return *v;
        }
        let dkey = key ^ (depth as u64).wrapping_mul(0x9E3779B97F4A7C15u64);
        if depth != 0 {
            if let Some(v) = self.mp_tmp.get(&dkey) {
                self.mp_open = true;
                return *v;
            }
        }
        if self.mp_busy.contains(&key) {
            self.mp_open = true;
            return 0;
        }
        let open0 = replace(&mut self.mp_open, false);
        self.mp_busy.push(key);
        let r = self.may_panic_body(d, depth);
        let _ = self.mp_busy.pop();
        if depth == 0 {
            if self.mp_tmp.len() != 0 {
                self.mp_tmp.clear();
            }
            self.mp_memo.insert(key, r);
            self.mp_open = open0;
            return r;
        }
        if !self.mp_open {
            self.mp_memo.insert(key, r);
        } else if r != 0 {
            self.mp_tmp.insert(dkey, r);
        }
        self.mp_open = self.mp_open || open0;
        return r;
    }

    pub(module) fn may_panic_calls(self: &mut Self, d: DefId) u32 {
        let cb = switch self.kept(d) {
            Some(b) => b,
            None => {
                return 1;
            },
        };
        for blk in 0..cb.blocks_len() {
            if self.site_block(cb, blk) {
                continue;
            }
            let t = cb.block(blk as u32).term;
            if t.kind == ir::TM_ASSERT {
                return 1;
            }
            if t.kind == ir::TM_CALL && t.intr == ir::CI_NONE {
                let w = self.may_panic_fn(t.callee, 1);
                if w != 0 {
                    return w;
                }
            }
        }
        return 0;
    }

    pub(module) fn proves_no_panic(self: &Self, d: DefId, c: DefId) bool {
        if self.contracted(c) || self.has_clause(c, CT_DECREASES) || self.is_spec_body(self.refines_target(d)) {
            return true;
        }
        let cb = switch self.kept(d) {
            Some(b) => b,
            None => {
                return false;
            },
        };
        for j in 0..cb.contracts.len() {
            let k = cb.contracts[j].kind;
            if k != CT_PATTERN && k != CT_GHOST && k != CT_STATIC {
                return true;
            }
        }
        return false;
    }

    pub(module) fn may_panic_clause(self: &Self, d: DefId) bool {
        if !self.has_clause(d, CT_PANICS) {
            return false;
        }
        let a = self.ast_of(d.module);
        let (cs, ce) = a.contracts_of(d.node);
        for j in cs..ce {
            let k = a.contracts.at(j as usize);
            if k.kind == CT_PANICS {
                let sp = a.span_of_node(k.expr);
                let is_false = if a.valid(k.expr) {
                    a.at_const(k.expr).kind == NodeKind::NODE_LITERAL && self.text(d.module, sp) == "false"
                } else {
                    sp.end > sp.start && self.text(d.module, sp) == "false"
                };
                if !is_false {
                    return true;
                }
            }
        }
        return false;
    }

    fn mp_site(self: &mut Self, m: ModuleId, sp: tok::Span) u32 {
        self.mp_why.push((m, sp));
        return self.mp_why.len() as u32;
    }

    fn may_panic_body(self: &mut Self, d: DefId, depth: u32) u32 {
        let cb = switch self.kept(d) {
            Some(b) => b,
            None => {
                let a = self.ast_of(d.module);
                return self.mp_site(d.module, a.at_const(a.ext_name(d.node)).span);
            },
        };
        for blk in 0..cb.blocks_len() {
            if self.site_block(cb, blk) {
                continue;
            }
            let bb = cb.block(blk as u32);
            for sid in bb.stmt_start..bb.stmt_start + bb.stmt_len {
                let st = cb.stmt(sid);
                if st.kind == ir::ST_ASSIGN && self.op_may_panic(d.module, cb, &st) && !self.loop_safe(cb, &st) {
                    return self.mp_site(d.module, st.span);
                }
            }
            let t = bb.term;
            if t.kind == ir::TM_ASSERT {
                return self.mp_site(d.module, t.span);
            }
            if t.kind == ir::TM_CALL && t.intr == ir::CI_NONE {
                let w = self.may_panic_fn(t.callee, depth + 1);
                if w != 0 {
                    return w;
                }
            }
        }
        return 0;
    }

    fn op_may_panic(self: &Self, m: ModuleId, cb: &ir::CoreBody, st: &ir::Statement) bool {
        let rv = cb.rvalue(st.rvalue);
        if !Self::may_panic(&rv) {
            return false;
        }
        if rv.kind == ir::RV_INTRINSIC {
            return rv.c != ir::IN_BOUNDS_PROVEN && rv.c != ir::IN_RANGE_BOUNDS_PROVEN && rv.c != ir::IN_BOUNDS_GROUP_PROVEN;
        }
        let ty = cb.place(st.place).ty;
        let (pm, pt) = self.resolve(m, ty);
        if self.float_w(m, ty) != 0 || ty != TYPE_NONE && self.ast_of(pm).type_at(pt).kind == TypeKind::TYPE_POINTER {
            return false;
        }
        if rv.kind != ir::RV_BINARY {
            return true;
        }
        let y = cb.operand(rv.b);
        let op = rv.c;
        let shift = op == tt::TokenType::LeftShift as u8 || op == tt::TokenType::RightShift as u8;
        if y.kind != ir::OP_CONST || cb.constant(y.data).kind != ir::CK_INT {
            return !shift || !self.tag_count(m, cb, &y, ty);
        }
        let c = cb.constant(y.data);
        let sm = pick(c.item.node != NODE_NONE, c.item.module, cb.module);
        let mut k: i64 = 0;
        if !c.int_value(&self.pkg().modules.at(sm as usize).source, &mut k) {
            return true;
        }
        let (w, sg) = self.ty_of(m, ty);
        if shift {
            return w == W_OTHER || k < 0 || k >= w as i64;
        }
        if op == tt::TokenType::Slash as u8 || op == tt::TokenType::Percent as u8 {
            return k == 0 || sg && k == -1;
        }
        return true;
    }

    fn tag_count(self: &Self, m: ModuleId, cb: &ir::CoreBody, y: &ir::Operand, ty: TypeId) bool {
        let src = set_once(cb, op_local(cb, y));
        if src == NONE || cb.rvalue(src).kind != ir::RV_CAST {
            return false;
        }
        let x = cb.operand(cb.rvalue(src).a);
        let (w, _) = self.ty_of(m, ty);
        if x.ty == TYPE_NONE || w == W_OTHER {
            return false;
        }
        let ps = unsafe &mut *self.ps.get();
        let mut es = replace(&mut ps.s_u64_a, Vector::<u64>::new());
        es.clear_copy();
        self.enum_invs(m, x.ty, &mut es);
        let mut ok = es.len() != 0;
        let mut q: usize = 0;
        while ok && q < es.len() {
            if es[q + 1] >= w as u64 {
                ok = false;
            }
            q += 3;
        }
        ps.s_u64_a = es;
        return ok;
    }

    const fn loop_safe(self: &Self, cb: &ir::CoreBody, st: &ir::Statement) bool {
        let rv = cb.rvalue(st.rvalue);
        let step = rv.kind == ir::RV_BINARY && rv.c == tt::TokenType::Plus as u8;
        let check = rv.kind == ir::RV_INTRINSIC && rv.c == ir::IN_BOUNDS && rv.b == 2;
        if !step && !check {
            return false;
        }
        for q in 0..cb.ranges.len() {
            let r = cb.ranges[q];
            let hb = cb.block(r.head);
            let mut guard = false;
            let mut end = NONE;
            for sid in hb.stmt_start..hb.stmt_start + hb.stmt_len {
                let g = cb.stmt(sid);
                let gr = cb.rvalue(g.rvalue);
                let lt = g.kind == ir::ST_ASSIGN && gr.kind == ir::RV_BINARY && gr.c == tt::TokenType::LessThan as u8;
                if lt {
                    let ga = cb.operand(gr.a);
                    if op_local(cb, &ga) == r.ind {
                        let eo = cb.operand(gr.b);
                        end = op_local(cb, &eo);
                        guard = eo.kind == ir::OP_CONST || end != NONE && set_once(cb, end) != NONE;
                    }
                }
            }
            if !guard {
                continue;
            }
            if step {
                let one = cb.operand(rv.b);
                let mut by_one = false;
                if one.kind == ir::OP_CONST {
                    let k = cb.constant(one.data);
                    by_one = k.kind == ir::CK_INT && k.val == 1;
                }
                let pl = cb.place(st.place);
                let ra = cb.operand(rv.a);
                if pl.base == r.ind && pl.proj_len == 0 && op_local(cb, &ra) == r.ind && by_one {
                    return true;
                }
            } else {
                let io = cb.operand(cb.oper_arg(rv.a as usize));
                let lo = cb.operand(cb.oper_arg(rv.a as usize + 1));
                if end != NONE && op_local(cb, &io) == r.ind && op_local(cb, &lo) == end {
                    return true;
                }
            }
        }
        return false;
    }

    fn reads_only_body(self: &mut Self, d: DefId, depth: u32) bool {
        let cb = switch self.kept(d) {
            Some(b) => b,
            None => {
                return false;
            },
        };
        let mut cblocks = self.take_u64();
        self.mark_cblocks(cb, true, &mut cblocks);
        let mut ok = true;
        for blk in 0..cb.blocks_len() {
            if ir::in_blocks(&cblocks, blk as u32) {
                continue;
            }
            let bk = cb.block(blk as u32);
            for sid in bk.stmt_start..bk.stmt_start + bk.stmt_len {
                let st = cb.stmt(sid);
                if st.kind != ir::ST_ASSIGN {
                    continue;
                }
                if self.through_ptr(d.module, cb, st.place) {
                    ok = false;
                    break;
                }
                let rv = cb.rvalue(st.rvalue);
                if (rv.kind == ir::RV_REF || rv.kind == ir::RV_ADDR) && rv.b != 0 && self.through_ptr(
                    d.module,
                    cb,
                    rv.a,
                ) {
                    ok = false;
                    break;
                }
            }
            if !ok {
                break;
            }
            let t = bk.term;
            if t.kind == ir::TM_DROP || t.kind == ir::TM_CALL && !self.is_ghost(t.callee) && (t.intr != ir::CI_NONE || !self.panics(
                t.callee,
            ) && !self.reads_only(t.callee, depth + 1)) {
                ok = false;
                break;
            }
        }
        self.put_u64(cblocks);
        return ok;
    }

    fn ends_body(self: &mut Self, d: DefId, depth: u32, dispatch: bool) bool {
        let cb = switch self.kept(d) {
            Some(b) => b,
            None => {
                return false;
            },
        };
        let dec = self.has_clause(d, CT_DECREASES);
        if !dispatch && !dec && has_cycle(cb) {
            return false;
        }
        let ghost = self.is_ghost(d);
        let mut cblocks = self.take_u64();
        if !ghost {
            self.mark_cblocks(cb, false, &mut cblocks);
        }
        let mut ok = true;
        for blk in 0..cb.blocks_len() {
            if !ghost && ir::in_blocks(&cblocks, blk as u32) {
                continue;
            }
            let t = cb.block(blk as u32).term;
            if t.kind == ir::TM_CALL && (ghost || !self.is_ghost(t.callee)) && !(dec && t.callee.node == d.node && t.callee.module == d.module) && !self.ends_k(
                t.callee,
                depth + 1,
                dispatch,
            ) {
                ok = false;
                break;
            }
        }
        self.put_u64(cblocks);
        return ok;
    }

    pub(module) const fn has_fn_dec(self: &Self, b: &ir::CoreBody) bool {
        for x in 0..b.contracts.len() {
            if b.contracts[x].kind == CT_DECREASES && !self.loop_site(b, x as u32) {
                return true;
            }
        }
        return false;
    }

    pub(module) fn body_ends_total(self: &mut Self, b: &ir::CoreBody) bool {
        if self.ends(b.owner, 0) {
            return true;
        }
        for j in 0..self.fx.rpo.len() {
            let h = self.fx.rpo[j];
            if !self.fx.is_header(h) {
                continue;
            }
            let mut ok = false;
            for q in 0..b.quants.len() {
                ok = ok || b.block(b.quants[q].entry).term.t0 == h;
            }
            for q in 0..b.ranges.len() {
                let r = b.ranges[q];
                ok = ok || r.head == h && (r.end_pl != ir::IR_NONE || r.end_k != ir::IR_NONE);
            }
            let mut x = self.site_of_pred[h as usize];
            for _k in 0..b.contracts.len() {
                if ok || x == NONE || !self.loop_site(b, x) {
                    break;
                }
                ok = b.contracts[x as usize].kind == CT_DECREASES;
                x = self.site_of_pred[b.contracts[x as usize].cont as usize];
            }
            if !ok {
                return false;
            }
        }
        let dec = self.has_clause(b.owner, CT_DECREASES);
        for blk in 0..b.blocks_len() {
            if self.gblk[blk] {
                continue;
            }
            let t = b.block(blk as u32).term;
            if t.kind == ir::TM_CALL && !(dec && t.callee.node == b.owner.node && t.callee.module == b.owner.module) && !self.ends(
                t.callee,
                0,
            ) {
                return false;
            }
        }
        return true;
    }

    pub(module) fn loops_end(self: &mut Self, b: &ir::CoreBody) {
        let spec = self.ghost_fn && self.ast_of(b.module).ext(b.owner.node).function.is_spec();
        for j in 0..self.fx.rpo.len() {
            let h = self.fx.rpo[j];
            if !self.fx.is_header(h) || !self.fn_dec && !self.gblk[h as usize] {
                continue;
            }
            let mut quant = false;
            for q in 0..b.quants.len() {
                quant = quant || b.block(b.quants[q].entry).term.t0 == h;
            }
            if quant {
                continue;
            }
            if spec {
                self.report(
                    0xFD00000000000000u64 | h as u64,
                    dc::CANNOT_PROVE_CONTRACT,
                    b.block(h).term.span,
                    format("a spec function cannot loop: state it by recursion"),
                    String::new(),
                );
                continue;
            }
            let mut ok = false;
            for q in 0..b.ranges.len() {
                let r = b.ranges[q];
                ok = ok || r.head == h && (r.end_pl != ir::IR_NONE || r.end_k != ir::IR_NONE);
            }

            let mut x = self.site_of_pred[h as usize];
            for _k in 0..b.contracts.len() {
                if ok || x == NONE || !self.loop_site(b, x) {
                    break;
                }
                ok = b.contracts[x as usize].kind == CT_DECREASES;
                x = self.site_of_pred[b.contracts[x as usize].cont as usize];
            }
            if !ok {
                self.report(
                    0xFD00000000000000u64 | h as u64,
                    dc::CANNOT_PROVE_CONTRACT,
                    b.block(h).term.span,
                    format(
                        "this loop needs a 'decreases' measure: {}",
                        if self.ghost_fn || self.gblk[h as usize] {
                            "ghost code must end"
                        } else {
                            "its function has one"
                        },
                    ),
                    String::from_str("a loop over a range with an end or over a collection needs none"),
                );
            }
        }
    }

    fn lower_shells(self: &mut Self, sh: &mut Shared, mods: &Vector<bool>) {
        let p = self.pkg();
        for m in 0..p.modules.len() {
            if !p.modules.at(m).has_ast || !mods[m] {
                continue;
            }
            let a = p.module_ast_const(m as ModuleId);
            for j in 0..a.contracts.len() {
                let o = a.contracts.at(j).owner;
                if (o & NODE_BODY) != 0 || a.at_const(o).kind != NodeKind::NODE_FUNCTION || a.ext(o).function.body != NODE_NONE {
                    continue;
                }
                let key = skey_mix(0, m as u64 << 32 | o as u64);
                if sh.shell_ix.contains_key(&key) {
                    continue;
                }
                let mut lw = irl::Lowerer::new(self.p, m as ModuleId, o);
                if !lw.lower_fn(o) {
                    continue;
                }
                let b = replace(
                    &mut lw.body,
                    ir::CoreBody::new(DefId { module: m as ModuleId, node: o }, m as ModuleId),
                );
                self.m = m as ModuleId;
                for x in 0..b.contracts.len() {
                    let sp = self.site_span(b.module, b.contracts[x]);
                    if !self.pure_chain(&b, b.contracts[x], sp) {
                        self.report(
                            0xFE00000000000000u64 | m as u64 << 32 | o as u64 << 8 | x as u64,
                            dc::CONTRACT_NOT_PURE,
                            sp,
                            format("a contract must only compute its condition"),
                            String::from_str(
                                "it calls a function that is not a 'const fn', a spec function or a lemma, drops a value or writes a variable",
                            ),
                        );
                    }
                }
                sh.shell_ix.insert(key, sh.shells.len() as u32);
                sh.shells.push(b);
            }
        }
        self.failed.clear();
    }

    fn sched_cost(self: &Self, kb: &ir::CoreBody, inv_types: &mut Map<u64, u64>) u64 {
        let blks = kb.blocks_len() as u64;
        let cs = kb.contract_stmts as u64;
        let mut inv_w: u64 = 0;
        if inv_types.len() != 0 {
            let ncheck = (kb.returns + kb.args).min(6);
            let a = self.ast_of(kb.module);
            for li in 0..ncheck {
                let lt = kb.local(li).ty;
                if lt == TYPE_NONE {
                    continue;
                }
                let y0 = *a.type_at(lt);
                let ty = pick(y0.kind == TypeKind::TYPE_REFERENCE, y0.as_data.elem, lt);
                if ty == TYPE_NONE {
                    continue;
                }
                let y = *a.type_at(ty);
                if y.kind != TypeKind::TYPE_STRUCT {
                    continue;
                }
                let sk = y.module as u64 << 32 | y.as_data.decl as u64;
                if let Some(w) = inv_types.get(&sk) {
                    inv_w = inv_w.max(*w);
                    continue;
                }
                let mut fw_max: u64 = 0;
                let sa = self.ast_of(y.module);
                let sd = sa.at_const(y.as_data.decl);
                if sd.kind == NodeKind::NODE_STRUCT {
                    let ms = sa.ext(y.as_data.decl).aggregate.members;
                    let nf = ms.len as usize;
                    for fi in 0..nf {
                        let fid = sa.list(ms)[fi];
                        let mn = sa.at_const(fid);
                        if mn.kind == NodeKind::NODE_FIELD {
                            let fty = sa.member_ty(fid);
                            if fty != TYPE_NONE {
                                let fy = *sa.type_at(fty);
                                if fy.kind == TypeKind::TYPE_STRUCT {
                                    let fsk = fy.module as u64 << 32 | fy.as_data.decl as u64;
                                    if let Some(fw) = inv_types.get(&fsk) {
                                        fw_max = fw_max.max(*fw);
                                    }
                                }
                            }
                        }
                    }
                }
                inv_types.insert(sk, fw_max);
                inv_w = inv_w.max(fw_max);
            }
        }
        let is_inv = inv_w != 0;
        let is_g = self.is_ghost(kb.owner);
        let is_soft = self.soft_kind(kb.owner) != 0;
        let has_q = kb.quants.len() != 0;
        let mut cost: u64 = if cs != 0 || is_inv || is_soft || has_q {
            65536 + blks * 32 + cs * 256
        } else if blks >= 80 {
            4096 + (blks * 8).min(60000)
        } else if blks >= 48 {
            257 + blks * 8
        } else {
            blks.min(256)
        };
        if is_g && cs != 0 {
            cost += 16384;
        }
        if is_inv {
            cost += inv_w * 8192;
        }
        if is_soft {
            cost += 16384;
        }
        if has_q {
            cost += 16384;
        }
        return cost.min(0xFFFFFFFEu64);
    }

    // Verifies one kept `CoreBody` at index `k`: runs normal contract/safety proving (`walk_body`),
    // interface or `@refines` behavioral refinement checks when applicable, and records `cost_warnings`
    // before resetting solver/term arenas.
    fn prove_kept(self: &mut Self, k: usize) {
        // Phase 1: resolve interface/refines target and run primary body verification (unless modeled/exhaustive).
        let ow = self.keep_ref().kept.at(k).owner;
        if ow.module == self.wreq.mid && ow.node == self.wreq.node || ow.module == self.wrcmp.mid && ow.node == self.wrcmp.node || ow.module == self.wrhash.mid && ow.node == self.wrhash.node || ow.module == self.wrclone.mid && ow.node == self.wrclone.node {
            return;
        }
        if (unsafe &*self.kept_cache.get()).len() > 512 {
            (unsafe &mut *self.kept_cache.get()).clear();
        }
        let b = self.kept_idx(k);
        self.me = k as u32;
        self.costs.clear_copy();
        let mut im = self.iface_member(ow);
        let mut from_attr = false;
        let mut ref_spec = DefId { module: 0, node: NODE_NONE };
        if im.node == NODE_NONE {
            let rt = self.refines_target(ow);
            if rt.node != NODE_NONE {
                self.note_read(rt);
                im = rt;
                from_attr = true;
                if self.is_spec_body(rt) {
                    ref_spec = rt;
                }
            }
        }
        let inherits = im.node != NODE_NONE && !self.contracted(ow) && (self.contracted(im) || ref_spec.node != NODE_NONE);
        let oa = self.ast_of(ow.module);
        let oc = oa.container_of(ow.node);
        self.own_iface = if (ow.node & NODE_BODY) == 0 && oc != NODE_NONE && oa.at_const(oc).kind == NodeKind::NODE_INTERFACE {
            ow.module as u64 << 32 | oc as u64
        } else {
            u64::MAX
        };
        if !self.exhaustive(ow) && !inherits && !self.wide_law(ow) {
            self.prove_body_cf(b, false);
        }
        self.cmp_foot(ow, im);
        let sk = self.soft_kind(ow);
        if sk != 0 {
            self.prove_soft_equiv(b, sk);
        }
        // Phase 2: check interface/`@refines` behavioral refinement (`refining = true`) and emit cost warnings.
        let modeled = self.wide_kind(ow) != 0 || sk != 0 || self.wide_law(ow);
        if im.node != NODE_NONE && !modeled && (ref_spec.node != NODE_NONE || self.has_clause(im, CT_REQUIRES) || self.has_clause(
            im,
            CT_ENSURES,
        ) || self.has_clause(ow, CT_REQUIRES) || self.has_clause(ow, CT_PANICS)) {
            self.refine_from_attr = from_attr;
            self.refine_spec = ref_spec;
            self.refine = (switch self.contract_body(im) {
                Some(b0) => b0,
                None => null,
            });
            self.refine_subst.clear_copy();
            if self.refine != null {
                let ib = self.refine_ref();
                for k in 0..ib.args {
                    if k < b.args {
                        self.unify(
                            ib.module,
                            ib.local(ib.returns + k).ty,
                            b.module,
                            b.local(b.returns + k).ty,
                            &mut self.refine_subst,
                            0,
                        );
                    }
                }
                if ib.returns == 1 && b.returns == 1 {
                    self.unify(ib.module, ib.local(0).ty, b.module, b.local(0).ty, &mut self.refine_subst, 0);
                }
                let mut extra = self.take_u64();
                let ea = self.ast_of(ow.module);
                let ec = ea.container_of(ow.node);
                if ec != NODE_NONE && ea.at_const(ec).kind == NodeKind::NODE_EXTEND {
                    let itn = ea.ext(ec).extend_def.interface_type;
                    let ttn = ea.ext(ec).extend_def.target_type;
                    if itn != NODE_NONE && ttn != NODE_NONE {
                        let idef = ea.resolution_def(itn);
                        let ttt = ea.type_of(ttn);
                        if idef.node != NODE_NONE && ttt != TYPE_NONE {
                            extra.push(idef.module as u64 << 32 | idef.node as u64);
                            extra.push(ow.module as u64 << 32 | ttt as u64);
                            let ity = ea.type_of(itn);
                            if ity != TYPE_NONE {
                                let iy = *ea.type_at(ity);
                                if iy.kind == TypeKind::TYPE_INSTANCE && self.pkg().modules.at(idef.module as usize).has_ast {
                                    let ia = self.ast_of(idef.module);
                                    if ia.at_const(idef.node).kind == NodeKind::NODE_INTERFACE {
                                        let igs = ia.ext(idef.node).interface_def.generics;
                                        let inst = *ea.instance(iy.as_data.inst);
                                        for g in 0..igs.len {
                                            if g < inst.n {
                                                let gn = ia.list(igs)[g as usize];
                                                let (rm, rt) = self.resolve(ow.module, inst.args[g as usize]);
                                                extra.push(idef.module as u64 << 32 | gn as u64);
                                                extra.push(rm as u64 << 32 | rt as u64);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                let mut ej: usize = 0;
                while ej < extra.len() {
                    let ek = extra[ej];
                    let ev = extra[ej + 1];
                    let mut has_e = false;
                    let mut sj: usize = 0;
                    while sj < self.refine_subst.len() {
                        if self.refine_subst[sj] == ek {
                            has_e = true;
                            break;
                        }
                        sj += 2;
                    }
                    if !has_e {
                        self.refine_subst.push(ek);
                        self.refine_subst.push(ev);
                    }
                    ej += 2;
                }
                self.put_u64(extra);
            }
            self.refine_all = inherits && !self.exhaustive(ow);
            let ct = self.clone_target(ow);
            if ct != TYPE_NONE {
                self.clone_self = self.type_key(ow.module, ct, 0);
            }
            self.prove_body_cf(b, true);
            self.refine_all = false;
            let ps = self.clone_eq_params(ow);
            if ps.len() != 0 && self.refine != null {
                self.cf_assumed = self.clone_params(ow);
                self.eq_assumed = ps;
                self.prove_body(b, true);
                self.eq_assumed.clear_copy();
                self.cf_assumed.clear_copy();
            }
            self.clone_self = 0;
            self.refine = null;
            self.refine_from_attr = false;
            self.refine_spec = DefId { module: 0, node: NODE_NONE };
        }
        if self.cost_on {
            self.cost_warnings(b);
            let mut j: usize = 2;
            while j < self.costs.len() {
                self.spent += self.costs[j];
                j += 3;
            }
        }
        if self.tm.ts.capacity() > 32768 {
            self.clear_terms();
        }
    }

    fn prove_soft_inst(self: &mut Self, b: &ir::CoreBody, k: u8, e: i64, f: i64, fam: i64, ex: []i64, tag: u64) {
        let d = b.owner;
        let a = self.ast_of(d.module);
        let c = a.container_of(d.node);
        if c == NODE_NONE || a.at_const(c).kind != NodeKind::NODE_EXTEND {
            return;
        }
        let eg = a.ext(c).extend_def.generics;
        let fg = a.ext(d.node).function.generics;
        if eg.len != 3 || fg.len as usize != ex.len {
            return;
        }
        let mut cs = Vector::<u64>::with_capacity((3 + ex.len) * 2);
        cs.push(d.module as u64 << 32 | a.list(eg)[0] as u64);
        cs.push(e as u64);
        cs.push(d.module as u64 << 32 | a.list(eg)[1] as u64);
        cs.push(f as u64);
        cs.push(d.module as u64 << 32 | a.list(eg)[2] as u64);
        cs.push(fam as u64);
        for j in 0..ex.len {
            cs.push(d.module as u64 << 32 | a.list(fg)[j] as u64);
            cs.push(ex[j] as u64);
        }
        let ocs = replace(&mut self.const_subst, cs);
        let ork = replace(&mut self.soft_rank_cap, soft_rank(k));
        let ock = replace(&mut self.soft_check_k, k);
        let oex = replace(&mut self.soft_exact, soft_is_exact(k));
        let otg = replace(&mut self.soft_inst_tag, tag);
        self.prove_body(b, false);
        self.soft_inst_tag = otg;
        self.soft_exact = oex;
        self.soft_check_k = ock;
        self.soft_rank_cap = ork;
        self.const_subst = ocs;
        self.soft_model = NONE;
        self.soft_model_w = 0;
        self.soft_model_fd = 0;
        self.soft_splits.clear_copy();
    }

    fn prove_soft_equiv(self: &mut Self, bp: &ir::CoreBody, k: u8) {
        if self.fmath() != 0 {
            return;
        }
        let none: []i64 = [];
        if k == SK_CONVERT {
            let c1: [i64; 3] = [5, 10, 0];
            self.prove_soft_inst(bp, k, 4, 3, 1, c1[0..3], 1);
            let c2: [i64; 3] = [4, 3, 1];
            self.prove_soft_inst(bp, k, 5, 10, 0, c2[0..3], 2);
            let c3: [i64; 3] = [8, 7, 0];
            self.prove_soft_inst(bp, k, 5, 2, 0, c3[0..3], 3);
            let c4: [i64; 3] = [5, 2, 0];
            self.prove_soft_inst(bp, k, 8, 7, 0, c4[0..3], 4);
            return;
        }
        if k == SK_FROM_UINT || k == SK_FROM_INT {
            let m8: [i64; 1] = [8];
            let m16: [i64; 1] = [16];
            self.prove_soft_inst(bp, k, 5, 10, 0, m8[0..1], 1);
            self.prove_soft_inst(bp, k, 4, 3, 1, m16[0..1], 2);
            self.prove_soft_inst(bp, k, 5, 2, 0, m16[0..1], 3);
            return;
        }
        if k == SK_INF {
            self.prove_soft_inst(bp, k, 5, 2, 0, none, 1);
            self.prove_soft_inst(bp, k, 5, 10, 0, none, 2);
            self.prove_soft_inst(bp, k, 11, 52, 0, none, 3);
            return;
        }
        let rk = soft_rank(k);
        if rk <= 2 || k == SK_ILE {
            self.prove_soft_inst(bp, k, 4, 3, 1, none, 1);
            self.prove_soft_inst(bp, k, 4, 2, 1, none, 2);
            self.prove_soft_inst(bp, k, 5, 2, 0, none, 3);
            self.prove_soft_inst(bp, k, 5, 10, 0, none, 4);
            if k != SK_TRUNC {
                self.prove_soft_inst(bp, k, 11, 52, 0, none, 5);
            } else {
                self.prove_soft_inst(bp, k, 8, 23, 0, none, 5);
            }
            return;
        }
        if k == SK_TO_F32 || k == SK_TO_F64 {
            self.prove_soft_inst(bp, k, 4, 3, 1, none, 1);
            self.prove_soft_inst(bp, k, 5, 10, 0, none, 2);
            if k == SK_TO_F32 {
                self.prove_soft_inst(bp, k, 8, 23, 0, none, 3);
            } else {
                self.prove_soft_inst(bp, k, 8, 7, 0, none, 3);
            }
            return;
        }
        if k == SK_FROM_F32 || k == SK_FROM_F64 {
            self.prove_soft_inst(bp, k, 2, 2, 0, none, 1);
            self.prove_soft_inst(bp, k, 2, 3, 1, none, 2);
            return;
        }
        if k == SK_FLOOR || k == SK_CEIL || k == SK_ROUND || k == SK_EVEN || k == SK_SUB {
            self.prove_soft_inst(bp, k, 4, 3, 1, none, 1);
            self.prove_soft_inst(bp, k, 5, 2, 0, none, 2);
            self.prove_soft_inst(bp, k, 5, 10, 0, none, 3);
            return;
        }
        if k == SK_ADD || k == SK_MUL {
            self.prove_soft_inst(bp, k, 2, 2, 1, none, 1);
            self.prove_soft_inst(bp, k, 2, 3, 1, none, 2);
            self.prove_soft_inst(bp, k, 2, 2, 0, none, 3);
            return;
        }
        if k == SK_DIV {
            self.prove_soft_inst(bp, k, 2, 2, 1, none, 1);
            self.prove_soft_inst(bp, k, 2, 2, 0, none, 2);
            return;
        }
        if k == SK_FMA {
            self.prove_soft_inst(bp, k, 2, 1, 1, none, 1);
            return;
        }
        if k == SK_SQRT {
            self.prove_soft_inst(bp, k, 2, 2, 1, none, 1);
            self.prove_soft_inst(bp, k, 2, 3, 1, none, 2);
            self.prove_soft_inst(bp, k, 2, 2, 0, none, 3);
            return;
        }
        if k == SK_REM {
            return;
        }
    }

    fn cf_split_params(self: &mut Self, cb: &ir::CoreBody, refining: bool) Vector<u64> {
        let mut out = Vector::<u64>::new();
        if self.wcfree.node == NODE_NONE || self.cf_assumed.len() != 0 {
            return out;
        }
        self.cf_scan_body(cb, &mut out);
        if refining && self.refine != null {
            let saved = self.subst.clone();
            self.subst = self.refine_subst.clone();
            self.cf_scan_body(self.refine_ref(), &mut out);
            self.subst = saved;
        }
        return out;
    }

    fn cf_scan_body(self: &mut Self, cb: &ir::CoreBody, out: &mut Vector<u64>) {
        for i in 0..cb.blocks_len() {
            let t = cb.block(i as u32).term;
            if t.kind != ir::TM_CALL || t.targs_len != 1 || t.callee.module != self.wcfree.mid || t.callee.node != self.wcfree.node {
                continue;
            }
            let (m2, t2) = self.resolve(cb.module, cb.targ_pool[t.targs_start as usize]);
            let y = *self.ast_of(m2).type_at(t2);
            if y.kind != TypeKind::TYPE_GENERIC || self.cell_free_of(m2, t2, NODE_NONE) {
                continue;
            }
            let k = y.module as u64 << 32 | y.as_data.decl as u64;
            if !out.contains(&k) && out.len() < 2 {
                out.push(k);
            }
        }
    }

    fn prove_body_cf(self: &mut Self, b: &ir::CoreBody, refining: bool) {
        let ps = self.cf_split_params(b, refining);
        if ps.len() == 0 {
            self.prove_body(b, refining);
            return;
        }
        let cases = 1u32 << ps.len() as u32;
        for mask in 0..cases {
            for j in 0..ps.len() {
                if (mask >> j as u32 & 1) == 0 {
                    self.cf_denied.push(ps[j]);
                } else {
                    self.cf_assumed.push(ps[j]);
                }
            }
            self.prove_body(b, refining);
            self.cf_denied.clear_copy();
            self.cf_assumed.clear_copy();
        }
    }

    fn lemma_text(self: &Self, b: &ir::CoreBody, cond: str, at: u32, body: str) (String, String) {
        let m = b.module;
        let a = self.ast_of(m);
        let fname = self.text(m, a.at_const(a.ext_name(b.owner.node)).span);
        let src = self.pkg().source_of(m as usize);
        let mut line: u32 = 1;
        for i in 0..(at as usize).min(src.len()) {
            line += (src.byte_at(i) == b'\n') as u32;
        }
        let name = format("{}_{}", fname, line);
        let mut names = Vector::<str>::new();
        let mut params = String::new();
        for l in 0..b.locals_len() {
            let nm = self.text(m, b.local(l as u32).name());
            if nm.len() == 0 || names.contains(&nm) || !names_word(cond, nm) {
                continue;
            }
            if names.len() != 0 {
                params.push_str(", ");
            }
            names.push(nm);
            params.push_str(nm);
            params.push_str(": ");
            let ty = rnd::type_str_of(self.pkg(), a, src, b.local(l as u32).ty);
            params.push_string(&ty);
        }
        let mut lemma = format("lemma {}({})\n", name.as_str(), params.as_str());
        let mut reqs = String::new();
        for j in 0..b.contracts.len() {
            let s = b.contracts[j];
            if s.kind != CT_REQUIRES {
                continue;
            }
            let parts = top_conjuncts(self.text(m, self.site_span(m, s)));
            for q in 0..parts.len() {
                let rt = parts[q];
                let mut other = false;
                for l in 0..b.locals_len() {
                    let nm = self.text(m, b.local(l as u32).name());
                    other = other || nm.len() != 0 && names_word(rt, nm) && !names.contains(&nm);
                }
                if !other {
                    if reqs.len() != 0 {
                        reqs.push_str(" && ");
                    }
                    reqs.push_str(rt);
                }
            }
        }
        if reqs.len() != 0 {
            lemma.push_str("    requires ");
            lemma.push_string(&reqs);
            lemma.push_byte(b'\n');
        }
        lemma.push_str("    ensures ");
        lemma.push_str(cond);
        lemma.push_byte(b'\n');
        let mut ls = at as usize;
        while ls > 0 && src.byte_at(ls - 1) != b'\n' {
            ls -= 1;
        }
        let indent = at as usize - ls;
        let blk = pick(body.len() == 0, "{}", body);
        let mut first = true;
        for ln in blk.split("\n") {
            if !first {
                lemma.push_byte(b'\n');
                let mut k: usize = 0;
                while k < indent && k < ln.len() && ln.byte_at(k) == b' ' {
                    k += 1;
                }
                lemma.push_str(ln.slice(k, ln.len()));
            } else {
                lemma.push_str(ln);
            }
            first = false;
        }
        let mut call = format("{}(", name.as_str());
        for j in 0..names.len() {
            if j != 0 {
                call.push_str(", ");
            }
            call.push_str(names[j]);
        }
        call.push_str(");");
        return (lemma, call);
    }

    fn cost_warnings(self: &mut Self, b: &ir::CoreBody) {
        let m = b.module;
        let mut splits = Vector::<tok::Span>::new();
        let mut ens = Vector::<u32>::new();
        for j in 0..b.contracts.len() {
            let s = b.contracts[j];
            if s.kind == CT_ENSURES {
                ens.push(self.site_span(m, s).start);
            }
            if s.kind != CT_ASSERT {
                continue;
            }
            let ext = self.site_extent(b, s);
            let t = self.text(m, ext);
            if t.contains("||") || t.contains("==>") || t.contains(" if ") || t.contains("{if ") {
                splits.push(ext);
            }
        }
        let mut keys = Vector::<u64>::new();
        let mut by = Map::<u64, u64>::new();
        let mut most = Map::<u64, u32>::new();
        let mut j: usize = 0;
        while j < self.costs.len() {
            let key = self.costs[j] as u64 << 32 | self.costs[j + 1] as u64;
            let st = self.costs[j + 2];
            if !by.contains_key(&key) {
                keys.push(key);
                by.insert(key, 0);
                most.insert(key, 0);
            }
            let v = *by.get(&key).unwrap();
            by.insert(key, v + (1u64 << 40) + st as u64);
            if st > *most.get(&key).unwrap() {
                most.insert(key, st);
            }
            j += 3;
        }
        keys.sort();
        let mut sites = Vector::<u32>::new();
        let mut widest = Vector::<u32>::new();
        let mut steps = Vector::<u64>::new();
        sites.resize_default(splits.len());
        widest.resize_default(splits.len());
        steps.resize_default(splits.len());
        for q in 0..keys.len() {
            let v = *by.get(&keys[q]).unwrap();
            let n = (v >> 40) as u32;
            let total = v & 0xFFFFFFFFFFu64;
            let start = (keys[q] >> 32) as u32;
            let mut split = false;
            if n >= PATHS_MIN && total >= PATHS_STEPS as u64 {
                for k in 0..splits.len() {
                    if splits[k].end <= start || ens.contains(&start) {
                        split = true;
                        sites.set(k, sites[k] + 1);
                        widest.set(k, widest[k].max(n));
                        steps.set(k, steps[k] + total);
                    }
                }
            }
            if !split && *most.get(&keys[q]).unwrap() >= COST_STEPS {
                for j in 0..b.contracts.len() {
                    let s = b.contracts[j];
                    let ext = self.site_extent(b, s);
                    if s.kind == CT_ASSERT && ext.start == start {
                        let msg = format("proving this 'assert' takes {} solver steps", *most.get(&keys[q]).unwrap());
                        self.hint(b, dc::PROOF_COST, ext, msg);
                        break;
                    }
                }
            }
        }
        for k in 0..splits.len() {
            if sites[k] != 0 {
                let msg = format(
                    "this 'assert' splits the paths after it: {} obligations after it are proved on up to {} paths each, {} solver steps in all",
                    sites[k],
                    widest[k],
                    steps[k],
                );
                self.hint(b, dc::PROOF_PATHS, splits[k], msg);
            }
        }
    }

    fn hint(self: &mut Self, b: &ir::CoreBody, code: u16, sp: tok::Span, msg: String) {
        if (b.owner.node & NODE_BODY) != 0 {
            return;
        }
        let m = b.module;
        let t = self.text(m, sp);
        let by = t.find(" by ");
        let cond = if by > 7 {
            t.slice(7, by as usize)
        } else {
            t.slice(7, t.len())
        };
        let body = if by > 0 {
            t.slice(by as usize + 4, t.len())
        } else {
            "{}"
        };
        let (lemma, call) = self.lemma_text(b, cond, sp.start, body);
        let item = self.ast_of(m).at_const(b.owner.node).span.start;
        let mut steps: u64 = 0;
        let mut j: usize = 2;
        while j < self.costs.len() {
            steps += self.costs[j];
            j += 3;
        }
        self.hints.push(
            loader::ProofHint {
                module: m,
                steps: steps,
                code: code,
                start: sp.start,
                end: sp.end,
                item: item,
                msg: msg,
                lemma: lemma,
                call: call,
            },
        );
    }

    fn exhaustive_job(self: &mut Self, k: usize) Option<PJob> {
        if (unsafe &*self.kept_cache.get()).len() > 512 {
            (unsafe &mut *self.kept_cache.get()).clear();
        }
        let b = self.kept_idx(k);
        self.m = b.module;
        self.b = b;
        self.me = k as u32;
        self.refining = false;
        self.bin_facts = false;
        self.clear_terms();
        self.sv.steps = 0;
        self.fact_steps = 0;
        self.steps = 0;
        self.set_budget(b.module);
        self.over = false;
        self.failed.clear();
        let _ = self.needs_proof(b);
        self.begin_sites(b, false);
        let a = self.ast_of(b.module);
        let f = b.owner.node;
        let name_sp = a.at_const(a.ext_name(f)).span;
        let mut ok = true;
        if a.ext(f).function.generics.len != 0 || a.extend_arity(f) > 0 {
            self.report(
                OB_EVAL << 56 | k as u64 << 8,
                dc::PROVE_EXHAUSTIVE_DOMAIN,
                name_sp,
                format("'@prove_exhaustive' cannot evaluate a generic function"),
                String::from_str("its values depend on the types it is instantiated with"),
            );
            return None;
        }
        for j in 0..b.contracts.len() {
            if b.contracts[j].kind == CT_DECREASES {
                ok = false;
                self.report(
                    OB_EVAL << 56 | k as u64 << 8 | 1 | j as u64 << 40,
                    dc::PROVE_EXHAUSTIVE_DECREASES,
                    self.site_span(b.module, b.contracts[j]),
                    format("a '@prove_exhaustive' function takes no 'decreases' measure"),
                    String::from_str("each evaluation of the function ends, which proves that it ends"),
                );
            }
        }
        let mut st = Vector::<u32>::new();
        fill(&mut st, b.locals_len() + 1);
        st.set(b.locals_len(), self.tm.var(W_OTHER, false));
        for l in b.returns..b.returns + b.args {
            self.forget(b, b.module, &mut st, l);
        }
        let mut pc = Vector::<u32>::new();
        let none = tok::Span { start: 0, end: 0 };
        for j in 0..b.contracts.len() {
            if b.contracts[j].kind == CT_REQUIRES {
                let (c, _v) = self.chain(b, b.module, b.contracts[j], &st, &pc, false, none);
                pc.push(c);
            }
        }
        let mut dims = Vector::<PDim>::with_capacity(b.args as usize);
        for l in b.returns..b.returns + b.args {
            switch self.pdim(b, l, &st, &pc) {
                Some(d) => dims.push(d),
                None => {
                    ok = false;
                    self.report(
                        OB_EVAL << 56 | k as u64 << 8 | 2 | l as u64 << 40,
                        dc::PROVE_EXHAUSTIVE_DOMAIN,
                        b.local(l).name(),
                        format(
                            "'@prove_exhaustive' cannot enumerate the values of parameter '{}'",
                            self.text(b.module, b.local(l).name()),
                        ),
                        String::from_str(
                            "a parameter must be a 'bool', an integer, an enum without payloads, or a shared reference to one of them",
                        ),
                    );
                },
            }
        }
        if !ok {
            return None;
        }
        let mut inputs: u64 = 1;
        let mut sizes = String::new();
        for j in 0..dims.len() {
            inputs = inputs.saturating_mul(dims[j].n);
            if j != 0 {
                sizes.push_str(", ");
            }
            sizes.format_into(
                "'{}' takes {} values",
                self.text(b.module, b.local(dims[j].l).name()),
                dims[j].count.to_string().as_str(),
            );
        }
        if inputs > PE_INPUTS_MAX {
            self.report2(
                OB_EVAL << 56 | k as u64 << 8 | 3,
                dc::PROVE_EXHAUSTIVE_DOMAIN,
                name_sp,
                format("'@prove_exhaustive': the parameters take more than {} combinations of values", PE_INPUTS_MAX),
                sizes,
                String::from_str("narrow an integer parameter with 'requires', as 'requires x < 256'"),
            );
            return None;
        }
        return Some(PJob { k: k, dims: dims, inputs: inputs, first: atm::Atomic::<u64>::new(NO_INPUT) });
    }

    fn pdim(self: &mut Self, b: &ir::CoreBody, l: u32, st: &Vector<u32>, pc: &Vector<u32>) Option<PDim> {
        let a = self.ast_of(b.module);
        let mut ty = b.local(l).ty;
        if ty == TYPE_NONE {
            return None;
        }
        let mut by_ref = false;
        let y0 = *a.type_at(ty);
        if y0.kind == TypeKind::TYPE_REFERENCE && y0.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8 {
            by_ref = true;
            ty = y0.as_data.elem;
        }
        let mut d = PDim {
            l: l,
            kind: PD_INT,
            by_ref: by_ref,
            lo: BigInt::zero(),
            count: BigInt::zero(),
            tm: b.module,
            ty: ty,
            decl: NODE_NONE,
        };
        let y = *a.type_at(ty);
        if y.kind == TypeKind::TYPE_ENUM {
            let ea = self.ast_of(y.module);
            let decl = y.as_data.decl;
            if ea.enum_has_payload(decl) {
                return None;
            }
            d.kind = PD_ENUM;
            d.em = y.module;
            d.decl = decl;
            let mut e = iri::interp_new(self.p);
            e.keep_view = ptr::cast_mut(self.keep);
            let ms = ea.ext(decl).aggregate.members;
            let mut cur: i64 = 0 - 1;
            for j in 0..ms.len {
                let vid = ea.list(ms)[j as usize];
                if !e.discr(y.module, vid, cur, &mut cur) {
                    return None;
                }
                d.tags.push(cur);
                d.vars.push(vid);
            }
            d.n = d.tags.len() as u64;
            d.count = u64_val_w::<NUM_BITS>(d.n);
            return Some(d);
        }
        let (w, sg) = self.ty_of(b.module, ty);
        if w == W_BOOL {
            d.kind = PD_BOOL;
            d.n = 2;
            d.count = u64_val_w::<NUM_BITS>(2);
            return Some(d);
        }
        if y.kind != TypeKind::TYPE_BUILTIN {
            return None;
        }
        if w < 8 || exact_w(w) {
            return None;
        }
        d.w = w;
        d.sg = sg;
        let (lo0, hi0) = Terms::range(w, sg);
        let mut lo = lo0;
        let mut hi = hi0;
        let x = st[l as usize];
        if !by_ref && x != NONE && pc.len() != 0 {
            let mut a = lo0;
            for _q in 0..130 {
                if a >= hi {
                    break;
                }
                let mid = a + (hi - a).shr(1);
                let c = self.tm.int(mid, w, sg);
                let goal = self.tm.cmp(T_LE, x, c);
                self.sv.steps = 0;
                if self.holds(pc, goal) {
                    hi = mid;
                } else {
                    a = mid + Num::one();
                }
            }
            let mut z = hi;
            for _q in 0..130 {
                if lo >= z {
                    break;
                }
                let mid = z - (z - lo).shr(1);
                let c = self.tm.int(mid, w, sg);
                let goal = self.tm.cmp(T_LE, c, x);
                self.sv.steps = 0;
                if self.holds(pc, goal) {
                    lo = mid;
                } else {
                    z = mid - Num::one();
                }
            }
        }
        d.lo = lo.to_big();
        d.count = if hi.lt(lo) {
            BigInt::zero()
        } else {
            (hi - lo + Num::one()).to_big()
        };
        d.n = if wide_w::<NUM_BITS>(iri::I64_MAX) < d.count {
            NO_INPUT
        } else {
            d.count.to_i64() as u64
        };
        return Some(d);
    }

    fn report_part(self: &mut Self, job: &PJob, r: &PRes) {
        self.m = self.keep_ref().kept.at(job.k).module;
        let key = OB_EVAL << 56 | job.k as u64 << 8 | 4;
        if !r.cut {
            self.report2(key, dc::CANNOT_PROVE_CONTRACT, r.sp, r.msg.clone(), r.note.clone(), r.note2.clone());
            return;
        }
        self.report2(
            key,
            dc::CANNOT_PROVE_CONTRACT,
            r.sp,
            format("cannot prove that this function ends: its evaluation takes more than {} steps", share(job)),
            r.note.clone(),
            format(
                "each of its {} inputs may take an equal share of {} steps: narrow them with 'requires', or split the function",
                job.inputs,
                PE_STEPS,
            ),
        );
    }

    pub(module) fn local_mut_call(self: &Self, b: &ir::CoreBody, t: &ir::Terminator) u32 {
        if !self.mut_self_const_iface(t.callee) || t.args_len < 1 || !self.autoref(b, b.module, t, 0) {
            return NONE;
        }
        let op0 = b.operand(b.oper_arg(t.args_start as usize));
        if op0.kind == ir::OP_CONST {
            return NONE;
        }
        let pl0 = b.place(op0.data);
        if pl0.proj_len == 0 && pl0.base as usize < self.tracked.len() && self.tracked[pl0.base as usize] {
            return pl0.base;
        }
        return NONE;
    }

    fn prove_body(self: &mut Self, b: &ir::CoreBody, refining: bool) {
        let m = b.module as usize;
        let held = replace(self.errs.index_mut(m), diag::Errors::new());
        let nf = self.facts.len();
        let tid_n0 = self.subst.len();
        if !refining && tid_n0 == 0 {
            let binds = self.infer_type_id_subst(b);
            for j in 0..binds.len() {
                self.subst.push(binds[j]);
            }
        }
        self.over = false;
        self.walk_body(b, refining, 0);
        // Fall back to a path-merged walk only when the exact walk hits walk/path caps (never
        // solver budget), then retry exact with full budget if merging forgot a needed fact.
        if self.over && !self.facts_only && (self.steps > self.walk_cap || self.walk_steps > self.walk_cap || self.work_n as usize >= PATHS_MAX) {
            self.errs.set(m, diag::Errors::new());
            let mcap = MERGED_PER_BLOCK * b.blocks_len() as u32;
            self.merging = true;
            self.walk_body(b, refining, mcap);
            self.merging = false;
            if self.over || self.errs.at(m).errors.len() != 0 {
                self.facts.truncate_copy(nf);
                self.errs.set(m, diag::Errors::new());
                self.walk_body(b, refining, u32::MAX);
            }
        }
        self.subst.truncate_copy(tid_n0);
        let mut e = replace(self.errs.index_mut(m), held);
        self.errs.index_mut(m).append(&mut e);
    }
}

/// Return `true` when any module in `p` has contract clauses, `@prove_exhaustive`, `@refines`,
/// or pattern-type coercions/uses that require proving or can yield IR facts.
pub(package) fn any_contracts(p: &loader::Package) bool {
    for m in 0..p.modules.len() {
        if p.modules.at(m).has_ast && (p.module_ast_const(m as ModuleId).contracts.len() != 0 || any_exhaustive_in(p, m) || any_pattern_in(
            p,
            m,
        )) {
            return true;
        }
    }
    return false;
}

fn any_pattern_in(p: &loader::Package, m: usize) bool {
    let a = p.module_ast_const(m as ModuleId);
    for j in 0..a.coerces.len() {
        let c = a.coerces.at(j);
        if c.method.node == NODE_NONE && a.type_at(c.target).has_pat() {
            return true;
        }
    }
    for j in 0..a.used.len() {
        if a.type_at(a.used[j]).has_pat() {
            return true;
        }
    }
    return false;
}

fn any_exhaustive_in(p: &loader::Package, m: usize) bool {
    let a = p.module_ast_const(m as ModuleId);
    for j in 0..a.attrs.len() {
        let kd = a.attrs.at(j).kind;
        if kd == AttrKind::ATTR_PROVE_EXHAUSTIVE as u8 || kd == AttrKind::ATTR_REFINES as u8 {
            return true;
        }
    }
    return false;
}

const fn input_index(job: &PJob, x: u64, j: usize) u64 {
    let mut q = x;
    let mut i = job.dims.len();
    for _k in 0..job.dims.len() {
        i -= 1;
        if i == j {
            break;
        }
        q /= job.dims[i].n;
    }
    return q % job.dims[j].n;
}

fn input_args(job: &PJob, x: u64, out: &mut Vector<iri::IVal>) {
    out.clear();
    for j in 0..job.dims.len() {
        let d = &job.dims[j];
        let i = input_index(job, x, j);
        let v = if d.kind == PD_BOOL {
            iri::IVal { kind: iri::IV_BOOL, tm: d.tm, ty: d.ty, i: i as i64, f: 0.0 }
        } else if d.kind == PD_ENUM {
            iri::IVal { kind: iri::IV_INT, tm: d.tm, ty: d.ty, i: d.tags[i as usize], f: 0.0 }
        } else {
            let bits = bits_of_w::<NUM_BITS>(d.lo + u64_val_w::<NUM_BITS>(i), d.w);
            let sh = 64 - d.w as u64;
            let iv = if d.sg {
                (bits << sh) as i64 >> sh as i64
            } else {
                bits as i64
            };
            iri::IVal { kind: iri::IV_INT, tm: d.tm, ty: d.ty, i: iv, f: 0.0 }
        };
        out.push(v);
    }
}

fn describe_input(p: &loader::Package, b: &ir::CoreBody, job: &PJob, x: u64, out: &mut String) {
    let src = p.source_of(b.module as usize);
    out.push_str("for example: ");
    for j in 0..job.dims.len() {
        let d = &job.dims[j];
        let i = input_index(job, x, j);
        if j != 0 {
            out.push_str(", ");
        }
        let nm = b.local(d.l).name();
        out.push_str(src.slice(nm.start as usize, nm.end as usize));
        out.push_str(" = ");
        if d.kind == PD_BOOL {
            out.push_str(pick(i == 0, "false", "true"));
        } else if d.kind == PD_ENUM {
            let ea = p.module_ast_const(d.em);
            let es = p.source_of(d.em as usize);
            let en = ea.at_const(ea.ext_name(d.decl)).span;
            out.push_str(es.slice(en.start as usize, en.end as usize));
            out.push_str("::");
            let vn = ea.at_const(ea.at_const(d.vars[i as usize]).as_data.variant.name).span;
            out.push_str(es.slice(vn.start as usize, vn.end as usize));
        } else {
            out.push_str((d.lo + u64_val_w::<NUM_BITS>(i)).to_string().as_str());
        }
    }
}

// Fixed-budget interpreter for `@prove_exhaustive` so `--const-eval-*` flags cannot alter proofs.
fn engine(p: &loader::Package) iri::Interp {
    let mut e = iri::interp_new(p);
    e.all_typed = true;
    return e;
}

pub(module) fn fn_name(p: &loader::Package, d: DefId) str {
    let a = p.module_ast_const(d.module);
    if (d.node & NODE_BODY) != 0 || a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
        return "<closure>";
    }
    let sp = a.at_const(a.ext_name(d.node)).span;
    return p.source_of(d.module as usize).slice(sp.start as usize, sp.end as usize);
}

fn run_inputs(
    p: &loader::Package,
    keep: &irl::Keep,
    job: &PJob,
    r: &mut PRes,
    e: &mut iri::Interp,
    args: &mut Vector<iri::IVal>,
) {
    let mut raw_buf = Vector::<u8>::new();
    let mut b_buf = ir::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
    let b = keep.body_or_unpack(job.k, &mut raw_buf, &mut b_buf);
    e.keep_view = ptr::cast_mut(keep);
    e.reads = &mut r.reads;
    args.clear();
    let mut refs: u64 = 0;
    for j in 0..job.dims.len() {
        if job.dims[j].by_ref && j < 64 {
            refs |= 1u64 << j as u64;
        }
    }
    for x in r.from..r.to {
        if job.first.load(atm::MemoryOrder::Relaxed) < x {
            return;
        }
        input_args(job, x, args);
        let k = e.prove_run(b, args, refs, share(job) as u32);
        if k == iri::PR_OK || k == iri::PR_ASSERT && e.pa_depth == 1 && e.pa_kind == CT_REQUIRES {
            continue;
        }
        r.at = x;
        r.cut = k == iri::PR_TRAP && e.trap_kind_get() == iri::IT_TRAP_BUDGET_STEPS;
        if job.dims.len() != 0 {
            describe_input(p, b, job, x, &mut r.note);
        }
        if !r.cut {
            fail_report(p, b, e, k, r);
        } else {
            let a = p.module_ast_const(b.module);
            r.sp = a.at_const(a.ext_name(b.owner.node)).span;
        }
        for _q in 0..64 {
            let f = job.first.load(atm::MemoryOrder::Relaxed);
            if f <= x || job.first.compare_exchange(f, x, atm::MemoryOrder::Relaxed, atm::MemoryOrder::Relaxed) {
                break;
            }
        }
        return;
    }
}

fn fail_report(p: &loader::Package, b: &ir::CoreBody, e: &mut iri::Interp, k: u8, r: &mut PRes) {
    let a = p.module_ast_const(b.module);
    r.sp = a.at_const(a.ext_name(b.owner.node)).span;
    if k == iri::PR_ASSERT {
        let owner = String::from_str(fn_name(p, e.pa_owner));
        let ca = p.module_ast_const(e.pa_owner.module);
        let clause = if e.pa_kind != iri::PA_PLAIN {
            let sp = ca.span_of_node(ca.contracts.at(e.pa_clause as usize).expr);
            String::from_str(p.source_of(e.pa_owner.module as usize).slice(sp.start as usize, sp.end as usize))
        } else {
            String::new()
        };
        if e.pa_depth == 1 {
            r.sp = if e.pa_kind != iri::PA_PLAIN {
                ca.span_of_node(ca.contracts.at(e.pa_clause as usize).expr)
            } else {
                e.pa_span
            };
            r.msg = if e.pa_kind == CT_ENSURES {
                String::from_str("this 'ensures' clause does not hold")
            } else if e.pa_kind == CT_INVARIANT {
                String::from_str("this 'invariant' does not hold")
            } else {
                String::from_str("this assertion fails")
            };
        } else {
            r.sp = e.pa_top;
            r.msg = if e.pa_kind == CT_REQUIRES && e.pa_depth == 2 {
                format("the 'requires' of '{}' does not hold at this call", owner.as_str())
            } else if e.pa_kind == CT_REQUIRES {
                format("the 'requires' of '{}' does not hold in this call", owner.as_str())
            } else if e.pa_kind == CT_ENSURES {
                format("the 'ensures' of '{}' does not hold in this call", owner.as_str())
            } else if e.pa_kind == CT_INVARIANT {
                format("an 'invariant' of '{}' does not hold in this call", owner.as_str())
            } else {
                format("an assertion of '{}' fails in this call", owner.as_str())
            };
            if clause.len() != 0 {
                r.note2 = format("the clause: {}", clause.as_str());
            }
        }
    } else if k == iri::PR_TRAP {
        let tk = e.trap_kind_get();
        let mut detail = String::from_str(e.trap);
        let mut calls = String::new();
        e.trap_frames(pick(tk == iri::IT_TRAP_PANIC, 1, 0), &mut calls);
        if calls.len() != 0 {
            detail.format_into(" (in {})", calls.as_str());
        }
        let top = e.trap_span.end > e.trap_span.start;
        if top {
            r.sp = e.trap_span;
        }
        r.msg = if iri::it_trap_is_ub(tk) && top {
            format("this statement is undefined behavior for some arguments: {}", detail.as_str())
        } else if tk == iri::IT_TRAP_PANIC && top {
            format("this statement panics for some arguments: {}", detail.as_str())
        } else {
            format("the evaluation of this function fails for some arguments: {}", detail.as_str())
        };
    } else {
        if e.top_span.end > e.top_span.start {
            r.sp = e.top_span;
        }
        r.msg = String::from_str("'@prove_exhaustive' cannot evaluate this at compile time");
        let mut why = String::new();
        e.refused_text(&mut why);
        if why.len() != 0 {
            r.note2 = format("it reaches {}", why.as_str());
        } else if e.ffi {
            r.note2 = String::from_str("it reaches a call of an external function");
        }
    }
}

fn prove_exhaustive(
    pv: &mut Prover,
    p: &loader::Package,
    keep: &irl::Keep,
    out: &Vector<bool>,
    reads: &mut Vector<Vector<u64>>,
    track_bodies: bool,
    body_reads: &mut Vector<Vector<u64>>,
    body_held: &mut Vector<bool>,
) {
    let mut jobs = Vector::<PJob>::new();
    for k in 0..keep.kept.len() {
        let kb = keep.kept.at(k);
        if !out[k] && pv.exhaustive(kb.owner) {
            let job = pv.exhaustive_job(k);
            let rd = pv.take_reads();
            if reads.len() != 0 {
                reads.index_mut(kb.module as usize).extend_copy(&rd);
            }
            if track_bodies {
                let br = body_reads.index_mut(k);
                br.extend_copy(&rd);
                if br.len() > 1 {
                    br.sort();
                    br.dedup();
                }
            }
            switch job {
                Some(j) => {
                    if j.inputs != 0 {
                        jobs.push(j);
                    }
                },
                None => {},
            }
        }
    }
    let mut parts = Vector::<PRes>::new();
    let workers: u64 = pick(p.jobs == 0, 1, p.jobs);
    for j in 0..jobs.len() {
        let n = jobs[j].inputs;
        let np = if workers == 1 || n < 2 {
            1
        } else {
            n.min(workers * PE_PARTS)
        };
        for c in 0..np {
            parts.push(
                PRes {
                    job: j as u32,
                    from: c * n / np,
                    to: (c + 1) * n / np,
                    at: NO_INPUT,
                    sp: tok::Span { start: 0, end: 0 },
                },
            );
        }
    }
    if parts.len() == 0 {
        return;
    }
    if workers == 1 || parts.len() < 2 {
        let mut e = engine(p);
        let mut args = Vector::<iri::IVal>::new();
        for c in 0..parts.len() {
            run_inputs(p, keep, &jobs[parts[c].job as usize], parts.index_mut(c), &mut e, &mut args);
        }
    } else {
        let pa = (p as *const loader::Package) as usize;
        let ka = (keep as *const irl::Keep) as usize;
        let ja = jobs.as_ptr() as usize;
        let ra = parts.as_mut_ptr() as usize;
        let nparts = parts.len();
        let nworkers = (workers as usize).min(nparts);
        let mut next_part: u64 = 0;
        let npa = ((&mut next_part) as *mut u64) as usize;
        dpar::range_with(
            0..nworkers,
            dpar::Options { schedule: dpar::Schedule::Dynamic, grain_size: 1 },
            |_w: usize| {
                // Safety: `p`, `keep`, and `jobs` are read-only for the parallel scope; atomic `c < nparts`
                // grants each worker exclusive access to `parts[c]`.
                let pk = unsafe &*ptr::from_addr_mut::<loader::Package>(pa);
                let kp = unsafe &*ptr::from_addr_mut::<irl::Keep>(ka);
                let mut e = engine(pk);
                let mut args = Vector::<iri::IVal>::new();
                for _i in 0..nparts {
                    let c = (unsafe atomic::add_u64(ptr::from_addr_mut::<u64>(npa), 1, 0)) as usize;
                    if c >= nparts {
                        break;
                    }
                    let r = unsafe &mut *(ptr::from_addr_mut::<PRes>(ra) + c);
                    let job = unsafe &*(ptr::from_addr_mut::<PJob>(ja) + r.job as usize);
                    run_inputs(pk, kp, job, r, &mut e, &mut args);
                }
            },
        );
    }
    // Parts are ordered by input range, so the first failing part holds the least failing input.
    let mut c: usize = 0;
    for j in 0..jobs.len() {
        let mut done = false;
        while c < parts.len() && parts[c].job as usize == j {
            let jk = jobs[j].k;
            if reads.len() != 0 {
                let rm = reads.index_mut(keep.kept.at(jk).module as usize);
                for i in 0..parts[c].reads.len() {
                    rm.push(parts[c].reads[i] & 0xFFFFFFFFFFFF);
                }
            }
            if track_bodies {
                let br = body_reads.index_mut(jk);
                for i in 0..parts[c].reads.len() {
                    br.push(parts[c].reads[i] & 0xFFFFFFFFFFFF);
                }
                if br.len() > 1 {
                    br.sort();
                    br.dedup();
                }
            }
            if !done && parts[c].at != NO_INPUT {
                done = true;
                if track_bodies {
                    body_held.set(jk, false);
                }
                pv.report_part(&jobs[j], &parts[c]);
            }
            c += 1;
        }
    }
}

/// Prove kept bodies of module `m` serially starting at kept slot `*next` for incremental LSP
/// checks, appending diagnostics to `errs`.
///
/// Returns `true` when all bodies finish, or `false` when `stop(sctx, true)` requests preemption.
/// Note: an interrupted body discards its partial diagnostics and leaves `*next` at its slot so
/// resuming produces the same diagnostics as an uninterrupted run.
pub(package) fn check_module(
    p: &loader::Package,
    keep: &irl::Keep,
    comp: &Vector<u32>,
    m: usize,
    mods: &Vector<bool>,
    next: &mut usize,
    errs: &mut diag::Errors,
    stop: fn(*mut void, bool) bool,
    sctx: *mut void,
) bool {
    let mut deps = Map::<u64, Vector<u64>>::new();
    let impure = impure_consts(p, keep, &mut deps);
    let mut caps_local = cap::CaptureStore::new();
    let caps_ptr: *const cap::CaptureStore = if p.cap_store != null {
        p.cap_store as *const cap::CaptureStore
    } else {
        caps_local.build(p, keep);
        &caps_local
    };
    let mut sh = Shared {
        shells: Vector::<ir::CoreBody>::new(),
        shell_ix: Map::<u64, u32>::new(),
        scc: comp.clone(),
        impure: impure,
        deps: deps,
        omi: null,
        caps: caps_ptr,
        iface_extends: null,
        bits_pool: BitsPool::new((p.jobs as usize / 4).min(3).max(2), (p.jobs as usize * 3 / 8).min(6).max(2)),
    };
    let mut pv = Prover::new(p, keep, p.prelude_lookup("Slice", true));
    pv.lower_shells(&mut sh, mods);
    if *next != 0 {
        let _ = replace(pv.errs.index_mut(m), diag::Errors::new());
    }
    pv.sh = &sh;
    pv.sv.set_poll(stop, sctx);
    while *next < keep.kept.len() {
        let k = *next;
        let kb = keep.kept.at(k);
        if kb.nblocks != 0 && kb.module as usize == m {
            if stop(sctx, true) {
                errs.append(pv.errs.index_mut(m));
                return false;
            }
            let held = replace(pv.errs.index_mut(m), diag::Errors::new());
            pv.prove_kept(k);
            let mut e = replace(pv.errs.index_mut(m), held);
            if pv.sv.halted {
                errs.append(pv.errs.index_mut(m));
                return false;
            }
            pv.errs.index_mut(m).append(&mut e);
        }
        *next = k + 1;
    }
    let mut out = Vector::<bool>::with_capacity(keep.kept.len());
    for k in 0..keep.kept.len() {
        let kb = keep.kept.at(k);
        out.push(kb.nblocks == 0 || kb.module as usize != m);
    }
    let mut none = Vector::<Vector<u64>>::new();
    let mut no_br = Vector::<Vector<u64>>::new();
    let mut no_bh = Vector::<bool>::new();
    prove_exhaustive(&mut pv, p, keep, &out, &mut none, false, &mut no_br, &mut no_bh);
    errs.append(pv.errs.index_mut(m));
    return true;
}

const fn cmp_diag_start(x: &diag::Diagnostic, y: &diag::Diagnostic) i32 {
    return if x.start < y.start {
        -1
    } else if x.start > y.start {
        1
    } else {
        0
    };
}

fn move_hints(dst: &mut Vector<loader::ProofHint>, src: &mut Vector<loader::ProofHint>) {
    while let Some(h) = src.pop() {
        dst.push(h);
    }
}

fn any_inv_kept(p: &loader::Package, keep: &irl::Keep) bool {
    for j in 0..keep.kept.len() {
        let d = keep.kept.at(j).owner;
        if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || d.module as usize >= p.modules.len() || !p.modules.at(
            d.module as usize,
        ).has_ast {
            continue;
        }
        let sp = p.module_ast_const(d.module).at_const(d.node).span;
        let src = p.source_of(d.module as usize);
        if sp.end >= sp.start + 9 && sp.start as usize + 9 <= src.len() && src.slice(
            sp.start as usize,
            sp.start as usize + 9,
        ) == "invariant" {
            return true;
        }
    }
    return false;
}

/// Return the set of struct invariants and reachable spec functions (`module << 32 | node`) that
/// read memory through raw pointers.
///
/// Note: shared between incremental proof cache keys (`prove_keys`) and `check_kept`.
pub(package) fn omi_set_of(p: &loader::Package, keep: &irl::Keep) Map<u64, bool> {
    if !any_inv_kept(p, keep) {
        return Map::<u64, bool>::new();
    }
    let mut pv = Prover::new(p, keep, p.prelude_lookup("Slice", true));
    pv.omi_set();
    return replace(&mut pv.omi, Map::<u64, bool>::new());
}

fn reset_empty_prove_out(
    p: &loader::Package,
    n: usize,
    reads: &mut Vector<Vector<u64>>,
    held: &mut Vector<bool>,
    facts: &mut Vector<u64>,
    track_bodies: bool,
    body_reads: &mut Vector<Vector<u64>>,
    body_held: &mut Vector<bool>,
) {
    reads.clear();
    for m in 0..p.modules.len() {
        reads.push(Vector::<u64>::new());
        held.set(m, true);
    }
    facts.clear();
    if track_bodies {
        body_reads.clear();
        body_held.clear();
        for _k in 0..n {
            body_reads.push(Vector::<u64>::new());
            body_held.push(true);
        }
    }
}

/// Prove all kept bodies in `keep` outside `skip` and `skip_body`, printing failures and
/// recording verified IR facts into `facts` and body/module read sets into `reads`/`body_reads`.
///
/// `comp` carries direct-call SCC IDs from `ir::recursion::check_kept`. Sets `held[m]` when no
/// obligation in module `m` fails, accumulates warning counts into `warned`, and populates `lint`
/// under `lint --proofs`. Returns `true` when every obligation holds.
/// Note: parallel workers merge diagnostics in ascending kept-body index and facts stably by
/// `fact >> 32` to preserve deterministic output across thread schedules.
pub(package) fn check_kept(
    p: &loader::Package,
    keep: &irl::Keep,
    comp: &Vector<u32>,
    skip: &Vector<bool>,
    skip_body: []bool,
    omi_in: Option<&Map<u64, bool>>,
    held: &mut Vector<bool>,
    facts: &mut Vector<u64>,
    reads: &mut Vector<Vector<u64>>,
    track_bodies: bool,
    body_reads: &mut Vector<Vector<u64>>,
    body_held: &mut Vector<bool>,
    warned: &mut u32,
    lint: &mut loader::ProofLint,
) bool {
    let n = keep.kept.len();
    let mut any_mod = false;
    for m in 0..p.modules.len() {
        if !skip[m] {
            any_mod = true;
            break;
        }
    }
    if !any_mod {
        reset_empty_prove_out(p, n, reads, held, facts, track_bodies, body_reads, body_held);
        return true;
    }
    let mut out = Vector::<bool>::with_capacity(n);
    // Phase 1: filter eligible kept bodies (respecting `skip`, `skip_body`, `proof_only`) and check contract shells.
    let mut nq_total: usize = 0;
    for k in 0..n {
        let kb = keep.kept.at(k);
        let mut o = kb.nblocks == 0 || skip[kb.module as usize] || skip_body.len() != 0 && skip_body[k];
        if !o && p.proof_only.len() != 0 {
            let d = kb.owner;
            o = true;
            if (d.node & NODE_BODY) == 0 {
                let sp = p.module_ast_const(d.module).at_const(d.node).span;
                let call = p.proof_only[0];
                o = !(sp.start <= call && call < sp.end);
                for j in 1..p.proof_only.len() {
                    o = o && sp.start != p.proof_only[j];
                }
            }
        }
        if !o {
            nq_total += 1;
        }
        out.push(o);
    }
    if nq_total == 0 {
        let mut any_shell = false;
        for m in 0..p.modules.len() {
            if !skip[m] && p.modules.at(m).has_ast {
                let a = p.module_ast_const(m as ModuleId);
                for j in 0..a.contracts.len() {
                    let o = a.contracts.at(j).owner;
                    if (o & NODE_BODY) == 0 && a.at_const(o).kind == NodeKind::NODE_FUNCTION && a.ext(o).function.body == NODE_NONE {
                        any_shell = true;
                        break;
                    }
                }
                if any_shell {
                    break;
                }
            }
        }
        if !any_shell {
            reset_empty_prove_out(p, n, reads, held, facts, track_bodies, body_reads, body_held);
            return true;
        }
    }
    let mut deps = Map::<u64, Vector<u64>>::new();
    let impure = impure_consts(p, keep, &mut deps);
    let mut pv = Prover::new(p, keep, p.prelude_lookup("Slice", true));
    pv.rd_on = true;
    let omi_ptr: *const Map<u64, bool> = switch omi_in {
        Some(om) => om,
        None => {
            if any_inv_kept(p, keep) {
                pv.omi_set();
            }
            &pv.omi
        },
    };
    let mut caps_local = cap::CaptureStore::new();
    let caps_ptr: *const cap::CaptureStore = if p.cap_store != null {
        p.cap_store as *const cap::CaptureStore
    } else {
        caps_local.build(p, keep);
        &caps_local
    };
    let mut sh = Shared {
        shells: Vector::<ir::CoreBody>::new(),
        shell_ix: Map::<u64, u32>::new(),
        scc: comp.clone(),
        impure: impure,
        deps: deps,
        omi: omi_ptr,
        caps: caps_ptr,
        iface_extends: null,
        bits_pool: BitsPool::new((p.jobs as usize / 4).min(3).max(2), (p.jobs as usize * 3 / 8).min(6).max(2)),
    };
    let mut need_shells = false;
    for m in 0..p.modules.len() {
        if !skip[m] && p.modules.at(m).has_ast {
            let a = p.module_ast_const(m as ModuleId);
            for j in 0..a.contracts.len() {
                let o = a.contracts.at(j).owner;
                if (o & NODE_BODY) == 0 {
                    let ok = a.at_const(o).kind;
                    if ok == NodeKind::NODE_STRUCT || ok == NodeKind::NODE_ENUM || ok == NodeKind::NODE_FUNCTION && a.ext(
                        o,
                    ).function.body == NODE_NONE {
                        need_shells = true;
                        break;
                    }
                }
            }
            if need_shells {
                break;
            }
        }
    }
    if !need_shells {
        let mut s_raw = Vector::<u8>::new();
        let mut s_body = ir::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
        for k in 0..n {
            if out[k] {
                continue;
            }
            let kb = keep.kept.at(k);
            if kb.is_generic() {
                need_shells = true;
                break;
            }
            let d = kb.owner;
            if (d.node & NODE_BODY) == 0 && d.module as usize < p.modules.len() && p.modules.at(d.module as usize).has_ast {
                let a = p.module_ast_const(d.module);
                if a.valid(d.node) {
                    if a.attr_of(d.node, AttrKind::ATTR_REFINES) != null {
                        need_shells = true;
                        break;
                    }
                    let ct = a.container_of(d.node);
                    if ct != NODE_NONE && (a.at_const(ct).kind == NodeKind::NODE_INTERFACE || a.at_const(ct).kind == NodeKind::NODE_EXTEND && a.ext(
                        ct,
                    ).extend_def.interface_type != NODE_NONE) {
                        need_shells = true;
                        break;
                    }
                }
            }
            let b = keep.body_or_unpack(k, &mut s_raw, &mut s_body);
            for bi in 0..b.blocks_len() {
                let t = b.block_ref(bi as u32).term;
                if t.kind == ir::TM_DROP {
                    need_shells = true;
                    break;
                }
                if t.kind == ir::TM_CALL {
                    if t.iface != TYPE_NONE || t.callee.node == NODE_NONE {
                        need_shells = true;
                        break;
                    }
                    let cm = t.callee.module as usize;
                    if cm < skip.len() && skip[cm] {
                        need_shells = true;
                        break;
                    }
                    if (t.callee.node & NODE_BODY) == 0 {
                        if !keep.ix.contains_key(&skey_mix(0, t.callee.module as u64 << 32 | t.callee.node as u64)) {
                            need_shells = true;
                            break;
                        }
                        if cm < p.modules.len() && p.modules.at(cm).has_ast {
                            let ca = p.module_ast_const(t.callee.module);
                            if ca.valid(t.callee.node) {
                                if ca.attr_of(t.callee.node, AttrKind::ATTR_REFINES) != null {
                                    need_shells = true;
                                    break;
                                }
                                let cct = ca.container_of(t.callee.node);
                                if cct != NODE_NONE && (ca.at_const(cct).kind == NodeKind::NODE_INTERFACE || ca.at_const(
                                    cct,
                                ).kind == NodeKind::NODE_EXTEND && ca.ext(cct).extend_def.interface_type != NODE_NONE) {
                                    need_shells = true;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            if need_shells {
                break;
            }
        }
    }
    if need_shells {
        let mut all = Vector::<bool>::with_capacity(p.modules.len());
        for _m in 0..p.modules.len() {
            all.push(true);
        }
        pv.lower_shells(&mut sh, &all);
    }
    pv.sh = &sh;
    let _ = pv.take_reads();
    reads.clear();
    for _m in 0..p.modules.len() {
        reads.push(Vector::<u64>::new());
    }
    if track_bodies {
        body_reads.clear();
        body_held.clear();
        for _k in 0..n {
            body_reads.push(Vector::<u64>::new());
            body_held.push(true);
        }
    }
    // Phase 2: prove every queued body (single-threaded or parallel worker pool) and merge diagnostics/facts deterministically.
    if p.jobs == 1 || nq_total < 2 {
        let mut last_m: usize = usize::MAX;
        for k in 0..n {
            if !out[k] {
                let m = keep.kept.at(k).module as usize;
                if track_bodies {
                    let e0 = pv.errs.at(m).errors.len();
                    pv.prove_kept(k);
                    body_held.set(k, pv.errs.at(m).errors.len() == e0);
                    let br = body_reads.index_mut(k);
                    pv.take_reads_into(br);
                    if br.len() != 0 {
                        reads.index_mut(m).extend_copy(br);
                    }
                } else {
                    if last_m != usize::MAX && last_m != m {
                        pv.take_reads_into(reads.index_mut(last_m));
                    }
                    last_m = m;
                    pv.prove_kept(k);
                }
            }
        }
        if last_m != usize::MAX {
            pv.take_reads_into(reads.index_mut(last_m));
        }
        pv.clear_terms();
    } else {
        if need_shells {
            sh.iface_extends = pv.ensure_iface_extends();
        }
        let mut inv_types = Map::<u64, u64>::new();
        let mut sc_raw = Vector::<u8>::new();
        let mut sc_body = ir::CoreBody::new(DefId { module: 0, node: NODE_NONE }, 0);
        for k in 0..n {
            if pv.is_inv_method(keep.kept.at(k).owner) {
                let kb = keep.body_or_unpack(k, &mut sc_raw, &mut sc_body);
                if kb.args == 1 && kb.returns == 1 {
                    let lt = kb.local(kb.returns).ty;
                    if lt != TYPE_NONE {
                        let a = pv.ast_of(kb.module);
                        let y0 = *a.type_at(lt);
                        let ty = pick(y0.kind == TypeKind::TYPE_REFERENCE, y0.as_data.elem, lt);
                        if ty != TYPE_NONE {
                            let y = *a.type_at(ty);
                            if y.kind == TypeKind::TYPE_STRUCT {
                                let sk = y.module as u64 << 32 | y.as_data.decl as u64;
                                let w = 2u64 + kb.quants.len() as u64 * 4;
                                let cur = switch inv_types.get(&sk) {
                                    Some(v) => *v,
                                    None => 0u64,
                                };
                                if w > cur {
                                    inv_types.insert(sk, w);
                                }
                            }
                        }
                    }
                }
            }
        }
        let mut order = Vector::<u64>::with_capacity(nq_total);
        for k in 0..n {
            if !out[k] {
                let kb = keep.body_or_unpack(k, &mut sc_raw, &mut sc_body);
                let cost = pv.sched_cost(kb, &mut inv_types);
                let bucket = if cost > 256 {
                    0xFFFE0000u64 - cost.min(0xFFFE0000u64)
                } else {
                    0xFFFE0000u64 | kb.module as u64 & 0xFFFFu64
                };
                let key = bucket << 32 | k as u64;
                order.push(key);
            }
        }
        order.sort();
        let nq = order.len();
        let nworkers = (p.jobs as usize).min(nq).max(1);
        let nmods = p.modules.len();
        let mut werrs = Vector::<Vector<(u32, diag::Errors)>>::with_capacity(nworkers);
        let mut wfacts = Vector::<Vector<u64>>::with_capacity(nworkers);
        let mut wspent = Vector::<u64>::new();
        let mut whints = Vector::<Vector<loader::ProofHint>>::with_capacity(nworkers);
        let mut wreads = Vector::<Vector<Vector<u64>>>::with_capacity(nworkers);
        for _c in 0..nworkers {
            werrs.push(Vector::<(u32, diag::Errors)>::new());
            wfacts.push(Vector::<u64>::new());
            whints.push(Vector::<loader::ProofHint>::new());
            let mut wr = Vector::<Vector<u64>>::with_capacity(pick(track_bodies, 0usize, nmods));
            if !track_bodies {
                for _m in 0..nmods {
                    wr.push(Vector::<u64>::new());
                }
            }
            wreads.push(wr);
        }
        wspent.resize_default(nworkers);
        let pa = (p as *const loader::Package) as usize;
        let ka = (keep as *const irl::Keep) as usize;
        let ha = ((&sh) as *const Shared) as usize;
        let wea = werrs.as_mut_ptr() as usize;
        let wfa = wfacts.as_mut_ptr() as usize;
        let wsa = wspent.as_mut_ptr() as usize;
        let wha = whints.as_mut_ptr() as usize;
        let slice = pv.slice;
        pv.clear_terms();
        let wra = wreads.as_mut_ptr() as usize;
        let bra = if track_bodies {
            body_reads.as_mut_ptr() as usize
        } else {
            0usize
        };
        if nq != 0 {
            let mut next_q: u64 = 0;
            let qna = ((&mut next_q) as *mut u64) as usize;
            let doa = ((&order) as *const Vector<u64>) as usize;
            let single_cut = (nworkers * 64).max(2048);
            dpar::range_with(
                0..nworkers,
                dpar::Options { schedule: dpar::Schedule::Dynamic, grain_size: 1 },
                |c: usize| {
                    // Safety: `p`, `keep`, `sh`, and `order` are read-only for the parallel scope; worker `c`
                    // exclusively owns `werrs[c]`, `wfacts[c]`, `wspent[c]`, `whints[c]`, and `wreads[c]`;
                    // atomic `q` assigns each kept body `k` (and `body_reads[k]`) to at most one worker.
                    let pk = unsafe &*ptr::from_addr_mut::<loader::Package>(pa);
                    let kp = unsafe &*ptr::from_addr_mut::<irl::Keep>(ka);
                    let od = unsafe &*ptr::from_addr_mut::<Vector<u64>>(doa);
                    let wr_c = unsafe &mut *(ptr::from_addr_mut::<Vector<Vector<u64>>>(wra) + c);
                    let we_c = unsafe &mut *(ptr::from_addr_mut::<Vector<(u32, diag::Errors)>>(wea) + c);
                    let mut w = Prover::new(pk, kp, slice);
                    w.rd_on = true;
                    w.sh = ptr::from_addr_mut::<Shared>(ha);
                    w.sv.bits_pool = unsafe &(*w.sh).bits_pool;
                    let _ = w.take_reads();
                    let mut last_m: usize = usize::MAX;
                    let mut q_cur: usize = 0;
                    let mut q_end: usize = 0;
                    for _i in 0..nq {
                        if q_cur >= q_end {
                            let step: u64 = if q_cur < single_cut || nq < single_cut * 2 || od[q_cur.min(nq - 1)] >> 32 < 0xFFFE0000u64 {
                                1
                            } else {
                                8
                            };
                            let q0 = (unsafe atomic::add_u64(ptr::from_addr_mut::<u64>(qna), step, 0)) as usize;
                            if q0 >= nq {
                                break;
                            }
                            q_cur = q0;
                            q_end = (q0 + step as usize).min(nq);
                        }
                        let q = q_cur;
                        q_cur += 1;
                        let k = (od[q] & 0xFFFFFFFFu64) as usize;
                        let m = kp.kept.at(k).module as usize;
                        if bra == 0 && last_m != usize::MAX && last_m != m {
                            w.take_reads_into(wr_c.index_mut(last_m));
                        }
                        last_m = m;
                        w.prove_kept(k);
                        if bra != 0 {
                            let br_k = unsafe &mut *(ptr::from_addr_mut::<Vector<u64>>(bra) + k);
                            w.take_reads_into(br_k);
                            if br_k.len() > 1 {
                                br_k.sort();
                                br_k.dedup();
                            }
                        }
                        if w.errs.at(m).errors.len() != 0 || w.errs.at(m).warns.len() != 0 {
                            we_c.push((k as u32, replace(w.errs.index_mut(m), diag::Errors::new())));
                        }
                    }
                    if bra == 0 && last_m != usize::MAX {
                        w.take_reads_into(wr_c.index_mut(last_m));
                    }
                    if w.facts.len() != 0 {
                        unsafe *(ptr::from_addr_mut::<Vector<u64>>(wfa) + c) = replace(
                            &mut w.facts,
                            Vector::<u64>::new(),
                        );
                    }
                    unsafe *(ptr::from_addr_mut::<u64>(wsa) + c) = w.spent;
                    if w.hints.len() != 0 {
                        unsafe *(ptr::from_addr_mut::<Vector<loader::ProofHint>>(wha) + c) = replace(
                            &mut w.hints,
                            Vector::<loader::ProofHint>::new(),
                        );
                    }
                },
            );
        }
        // Sort worker errors by ascending kept index `k` and facts stably by `fact >> 32` for determinism.
        let mut err_ix = Vector::<u64>::new();
        for c in 0..nworkers {
            let we = werrs.at(c);
            for j in 0..we.len() {
                err_ix.push(we.at(j).0 as u64 << 32 | c as u64 << 16 | j as u64);
            }
        }
        if err_ix.len() > 1 {
            err_ix.sort();
        }
        for i in 0..err_ix.len() {
            let e = err_ix[i];
            let k = (e >> 32) as usize;
            let c = (e >> 16 & 0xFFFFu64) as usize;
            let j = (e & 0xFFFFu64) as usize;
            let m = keep.kept.at(k).module as usize;
            let er = &mut werrs.index_mut(c).index_mut(j).1;
            if track_bodies && er.errors.len() != 0 {
                body_held.set(k, false);
            }
            pv.errs.index_mut(m).append(er);
        }
        for c in 0..nworkers {
            if wfacts.at(c).len() != 0 {
                pv.facts.extend_copy(wfacts.at(c));
            }
            lint.spent += wspent[c];
            if whints.at(c).len() != 0 {
                move_hints(&mut lint.hints, whints.index_mut(c));
            }
        }
        if pv.facts.len() > 1 {
            pv.facts.sort_stable_in_place_by(
                |a: &u64, b: &u64| {
                    let ka = *a >> 32;
                    let kb = *b >> 32;
                    return if ka < kb {
                        -1
                    } else if ka > kb {
                        1
                    } else {
                        0
                    };
                },
            );
        }
        if track_bodies {
            for k in 0..n {
                let br = body_reads.at(k);
                if br.len() != 0 {
                    let m = keep.kept.at(k).module as usize;
                    reads.index_mut(m).extend_copy(br);
                }
            }
        } else {
            for c in 0..nworkers {
                for m in 0..nmods {
                    if wreads.at(c).at(m).len() != 0 {
                        reads.index_mut(m).extend_copy(wreads.at(c).at(m));
                    }
                }
            }
        }
    }
    // Phase 3: stably sort merged diagnostics by span start, finalize source rendering, and emit reports.
    for m in 0..p.modules.len() {
        if pv.errs.at(m).errors.len() > 1 {
            pv.errs.index_mut(m).errors.sort_stable_in_place_by(cmp_diag_start);
        }
        if pv.errs.at(m).warns.len() > 1 {
            pv.errs.index_mut(m).warns.sort_stable_in_place_by(cmp_diag_start);
        }
    }
    prove_exhaustive(&mut pv, p, keep, &out, reads, track_bodies, body_reads, body_held);
    let nmods_r = p.modules.len();
    if p.jobs > 1 && nmods_r >= 8 {
        let ra = reads.as_mut_ptr() as usize;
        dpar::range_with(
            0..nmods_r,
            dpar::Options { schedule: dpar::Schedule::Dynamic, grain_size: 4 },
            |m: usize| {
                let rm = unsafe &mut *(ptr::from_addr_mut::<Vector<u64>>(ra) + m);
                if rm.len() > 1 {
                    rm.sort();
                    rm.dedup();
                }
            },
        );
    } else {
        for m in 0..nmods_r {
            if reads.at(m).len() > 1 {
                reads.index_mut(m).sort();
                reads.index_mut(m).dedup();
            }
        }
    }
    if track_bodies && (p.jobs == 1 || nq_total < 2) {
        for k in 0..n {
            let br = body_reads.index_mut(k);
            if br.len() > 1 {
                br.sort();
                br.dedup();
            }
        }
    }
    lint.spent += pv.spent;
    move_hints(&mut lint.hints, &mut pv.hints);
    lint.hints.sort_stable_in_place_by(
        |x: &loader::ProofHint, y: &loader::ProofHint| {
            let a = x.module as u64 << 48 | x.start as u64 << 16 | x.code as u64;
            let c = y.module as u64 << 48 | y.start as u64 << 16 | y.code as u64;
            return if a < c {
                -1
            } else if a > c {
                1
            } else {
                0
            };
        },
    );
    *facts = replace(&mut pv.facts, Vector::<u64>::new());
    let mut ok = true;
    for m in 0..p.modules.len() {
        held.set(m, pv.errs.at(m).errors.len() == 0);
        ok = ok && pv.errs.at(m).errors.len() == 0;
        *warned += pv.errs.at(m).warns.len() as u32;
        if pv.errs.at(m).errors.len() != 0 || pv.errs.at(m).warns.len() != 0 {
            pv.errs.index_mut(m).finalize(&p.modules.at(m).source, &p.modules.at(m).file);
            pv.errs.at(m).log();
        }
    }
    return ok;
}

fn top_conjuncts(text: str) Vector<str> {
    let mut out = Vector::<str>::new();
    let mut depth: i32 = 0;
    let mut from: usize = 0;
    let mut i: usize = 0;
    while i < text.len() {
        let c = text.byte_at(i);
        if c == b'(' || c == b'[' || c == b'{' {
            depth += 1;
        } else if c == b')' || c == b']' || c == b'}' {
            depth -= 1;
        } else if depth == 0 && c == b'&' && i + 1 < text.len() && text.byte_at(i + 1) == b'&' {
            out.push(text.slice(from, i).trim());
            from = i + 2;
            i += 1;
        }
        i += 1;
    }
    out.push(text.slice(from, text.len()).trim());
    return out;
}

const fn names_word(text: str, w: str) bool {
    let n = w.len();
    let mut i: usize = 0;
    while i + n <= text.len() {
        if text.slice(i, i + n) == w {
            let before = if i == 0 {
                b' '
            } else {
                text.byte_at(i - 1)
            };
            let after = if i + n == text.len() {
                b' '
            } else {
                text.byte_at(i + n)
            };
            let word = |c: u8| c == b'_' || c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9';
            if !word(before) && before != b'.' && before != b':' && !word(after) && after != b':' {
                return true;
            }
        }
        i += 1;
    }
    return false;
}
