// Shared pipeline buffers (`TuBufs`, `SeedAcc`, `CemitOut`, `XHdr`, `EmitSink`), frontend stages
// (liveness, resolve, typecheck, feature/layout/facts checks), and cross-stage helpers.
import borrowck::borrowck as bck;
import link::util as lku;
import atomic;
import stdlib;
import std::platform::fs;
import std::platform::process;
import graph::items as gitems;
import lexer::token as tok;
import ast::ast as *;
import ast::facts as facts;
import module::loader as loader;
import resolver::resolver as resolver;
import hir::lower as hirl;
import target::table as tgt;
import typechecker::typechecker as tc;
import std::parallel::runtime as prt;
import std::parallel::sync as psync;
import ir::lower as irl;
import lir::ct as lct;
import ir::inline as inl;
import ir::interp as iri;
import ir::layout as lay;
import ir::cpu_features as cf;
import emit::cemit as cbe;
import lir::lower as lw;
import lir::chash as ch;
import lir::hold as lhold;
import emit::probe as prb;
import emit::mangle as mbe;
import emit::simd_plan as sp;
import graph::instances as ig;
import utils::errors as diag;
import driver::tuc as tuc;
import driver::taskctl as tctl;
import driver::sched as sch;
import driver::util as *;
import driver::extc as *;
import driver::test as *;
import utils::diag_codes as dc;
import utils::par as par;
import build_system::ext as ext;

pub(module) const DEMAND_CAP: usize = 200000;

const fn mark_live(row: []mut u64, n: usize, m: ModuleId) {
    if m as usize < n {
        row[m as usize / 64] |= 1u64 << (m as u64 & 63);
    }
}

fn ast_type_mentions_builtin(p: &loader::Package, am: ModuleId, t: TypeId) bool {
    if t == TYPE_NONE {
        return false;
    }
    let y = *p.module_ast_const(am).type_at(t);
    if y.kind == TypeKind::TYPE_BUILTIN {
        return true;
    }
    if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE || y.kind == TypeKind::TYPE_ARRAY {
        return ast_type_mentions_builtin(p, am, y.as_data.elem);
    }
    if y.kind == TypeKind::TYPE_INSTANCE {
        let it = *p.module_ast_const(am).instance(y.as_data.inst);
        for i in 0..it.n {
            if ast_type_mentions_builtin(p, am, it.args[i as usize]) {
                return true;
            }
        }
        return false;
    }
    return false;
}

fn mark_type_modules(p: &loader::Package, am: ModuleId, t: TypeId, row: []mut u64) {
    if t == TYPE_NONE {
        return;
    }
    let y = *p.module_ast_const(am).type_at(t);
    if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE || y.kind == TypeKind::TYPE_ARRAY {
        mark_type_modules(p, am, y.as_data.elem, row);
    } else if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM || y.kind == TypeKind::TYPE_FUNCTION && !y.fn_sig() {
        if p.builtin_of_decl(y.module, y.as_data.decl) < 0 {
            mark_live(row, p.modules.len(), y.module);
        }
    } else if y.kind == TypeKind::TYPE_INSTANCE {
        let it = *p.module_ast_const(am).instance(y.as_data.inst);
        let np = p.modules.len();
        mark_live(row, np, it.module);
        mark_live(row, np, p.instance_home_in(am, &it));
        for i in 0..it.n {
            mark_type_modules(p, am, it.args[i as usize], row);
            if p.core_seeded && ast_type_mentions_builtin(p, am, it.args[i as usize]) {
                mark_live(row, np, p.core_module);
            }
        }
    }
}

// Dense per-module reachability bitmatrix (`w` u64 words per row) tracking live type definitions.
// `state` marks visitation progress (`0` unvisited, `1` active, `2` finished).
struct TypeMarks {
    pub(package) w: usize,
    pub(package) rows: Vector<u64>,
    pub(package) state: Vector<u8>,
}

const TM_UNSET: u8 = 0;
const TM_SET: u8 = 1;
const TM_CORE: u8 = 2;

extend TypeMarks {
    pub(module) fn fill(self: &mut Self, p: &loader::Package, am: ModuleId, t: TypeId) {
        if t == TYPE_NONE || (t & TYPE_PROV) != 0 || self.state[t as usize] != TM_UNSET {
            return;
        }
        let r0 = t as usize * self.w;
        mark_type_modules(p, am, t, self.rows.as_mut_slice()[r0..r0 + self.w]);
        self.state.set(t as usize, pick(ast_type_mentions_builtin(p, am, t), TM_CORE, TM_SET));
    }

    pub(module) fn mark(self: &Self, p: &loader::Package, am: ModuleId, t: TypeId, core: bool, row: []mut u64) {
        if t == TYPE_NONE {
            return;
        }
        if (t & TYPE_PROV) != 0 {
            if core {
                mono_live_arg(p, am as usize, t, row);
            } else {
                mark_type_modules(p, am, t, row);
            }
            return;
        }
        let r0 = t as usize * self.w;
        for k in 0..self.w {
            row[k] |= self.rows[r0 + k];
        }
        if core && p.core_seeded && self.state[t as usize] == TM_CORE {
            mark_live(row, p.modules.len(), p.core_module);
        }
    }
}

fn type_marks_fill(p: &loader::Package, m: usize, tm: &mut TypeMarks) {
    let a = p.module_ast_const(m as ModuleId);
    for ti in 0..a.ntypes() {
        tm.fill(p, m as ModuleId, a.used_type(ti));
    }
    for ii in 0..a.ninstances() {
        let it = *a.used_instance(ii);
        for k in 0..it.n {
            tm.fill(p, m as ModuleId, it.args[k as usize]);
        }
    }
    for moi in 0..a.mono.len() {
        let mu = a.mono[moi];
        for k in 0..mu.n {
            tm.fill(p, m as ModuleId, mu.args[k as usize]);
        }
    }
    for k in 0..a.mono_live.len() {
        tm.fill(p, m as ModuleId, a.mono_live[k]);
    }
}

fn emit_live_row(p: &loader::Package, tm: &TypeMarks, m: usize, row: []mut u64) {
    let n = p.modules.len();
    let a = p.module_ast_const(m as ModuleId);
    let nr = a.nodes.len();
    for r in 0..nr {
        let d = a.resolution_def(r as NodeId);
        if d.node != NODE_NONE && d.module as usize < n && d.module as usize != m && p.builtin_of_decl(d.module, d.node) < 0 {
            mark_live(row, n, d.module);
        }
    }
    assert(p.sched.final_edges, "the post-typecheck item edges precede emission liveness");
    let i0 = p.idx().mod_items[m] as usize;
    let i1 = p.idx().mod_items[m + 1] as usize;
    for it in i0..i1 {
        for e in p.sched.fin_off[it] as usize..p.sched.fin_off[it + 1] as usize {
            let tm9 = p.idx().items.at(p.sched.fin_edges[e] as usize);
            if tm9.module as usize != m && p.builtin_of_decl(tm9.module, tm9.node) < 0 {
                mark_live(row, n, tm9.module);
            }
        }
    }
    let nt = pick(m as i32 == p.rt_module, 0, a.ntypes());
    for ti in 0..nt {
        tm.mark(p, m as ModuleId, a.used_type(ti), false, row);
    }
    let ni = a.ninstances();
    for ii in 0..ni {
        let it = *a.used_instance(ii);
        mark_live(row, n, it.module);
        mark_live(row, n, p.instance_home_in(m as ModuleId, &it));
        for k in 0..it.n {
            tm.mark(p, m as ModuleId, it.args[k as usize], true, row);
        }
    }
    let nmo = a.mono.len();
    for moi in 0..nmo {
        let mu = a.mono[moi];
        for k in 0..mu.n {
            tm.mark(p, m as ModuleId, mu.args[k as usize], true, row);
        }
    }
    for k in 0..a.mono_live.len() {
        tm.mark(p, m as ModuleId, a.mono_live[k], true, row);
    }
}

fn mono_live_arg(p: &loader::Package, m: usize, t: TypeId, row: []mut u64) {
    mark_type_modules(p, m as ModuleId, t, row);
    if p.core_seeded && ast_type_mentions_builtin(p, m as ModuleId, t) {
        mark_live(row, p.modules.len(), p.core_module);
    }
}

// Worker context for parallel type-liveness scanning; each worker writes its module's row slice in `rows`.
struct LivePoolCtx {
    pub(package) p: *const void,
    pub(package) tm: *const void,
    pub(package) rows: *mut u64,
    pub(package) mods: *const usize,
    pub(package) w: usize,
}

fn live_job(raw: *mut void, j: u32) {
    let c = unsafe &*(raw as *const LivePoolCtx);
    let m = unsafe c.mods[j as usize];
    emit_live_row(
        unsafe &*(c.p as *const loader::Package),
        unsafe &*(c.tm as *const TypeMarks),
        m,
        unsafe SliceMut::<u64> { ptr: c.rows + m * c.w, len: c.w },
    );
}

pub(module) fn module_has_asm(p: &loader::Package, m: usize) bool {
    if !p.modules[m].has_ast || p.modules[m].backend {
        return false;
    }
    let a = p.module_ast_const(m as ModuleId);
    let its = a.at_const(a.root).as_data.program.items;
    for i in 0..its.len {
        if a.at_const(a.list(its)[i as usize]).kind == NodeKind::NODE_ASM {
            return true;
        }
    }
    return false;
}

pub(module) fn module_is_open(p: &loader::Package, m: usize, has_asm: bool) bool {
    if has_asm || !p.modules[m].has_ast || p.modules[m].backend {
        return true;
    }
    let a = p.module_ast_const(m as ModuleId);
    let its = a.at_const(a.root).as_data.program.items;
    for i in 0..its.len {
        let nid = a.list(its)[i as usize];
        let n = a.at_const(nid);
        if n.kind == NodeKind::NODE_FUNCTION {
            if a.ext(nid).function.generics.len != 0 {
                return true;
            }
        } else if n.kind == NodeKind::NODE_STRUCT || n.kind == NodeKind::NODE_ENUM {
            if a.ext(nid).aggregate.generics.len != 0 {
                return true;
            }
        } else if n.kind == NodeKind::NODE_INTERFACE {
            return true;
        } else if n.kind == NodeKind::NODE_EXTEND {
            if a.ext(nid).extend_def.generics.len != 0 || p.is_gen_tmpl_ext(m as ModuleId, nid) {
                return true;
            }
            let ex_items = a.ext(nid).extend_def.items;
            for j in 0..ex_items.len {
                let mid = a.list(ex_items)[j as usize];
                if a.at_const(mid).kind == NodeKind::NODE_FUNCTION && a.ext(mid).function.generics.len != 0 {
                    return true;
                }
            }
        }
    }
    return false;
}

pub(module) fn module_asm(p: &loader::Package, m: usize) String {
    let mut out = String::new();
    if !p.modules[m].has_ast || p.modules[m].backend {
        return out;
    }
    let a = p.module_ast_const(m as ModuleId);
    let its = a.at_const(a.root).as_data.program.items;
    for i in 0..its.len {
        let it = a.list(its)[i as usize];
        if a.at_const(it).kind != NodeKind::NODE_ASM {
            continue;
        }
        let sp = a.at_const(a.ext(it).asm_stmt.template).as_data.literal.raw;
        cbe::asm_bytes(p.modules[m].source.as_str().slice(sp.start as usize, sp.end as usize), &mut out);
        out.push_byte(b'\n');
    }
    return out;
}

pub(module) fn compute_emit_live(p: &loader::Package) Vector<bool> {
    let n = p.modules.len();
    let sz = if n != 0 {
        n
    } else {
        1 as usize
    };
    let mut live = Vector::<bool>::new();
    live.resize_default(sz);
    let mut by = Vector::<u8>::new();
    by.resize_default(sz);
    for x in 0..n {
        for e in p.idx().mod_imports[x]..p.idx().mod_imports[x + 1] {
            let d = p.idx().imports[e as usize] as usize;
            by[d] |= pick(p.modules[x].backend, 1u8, 2u8);
        }
    }
    for i in 0..n {
        if !p.modules[i].prelude && !p.prelude_dep(i) && !p.modules[i].backend && by[i] != 1 {
            live[i] = true;
        }
    }
    let w = (n + 63) / 64;
    let ntt = p.tt.deref().get_ref().len();
    let mut tm = TypeMarks { w: w, rows: Vector::<u64>::new(), state: Vector::<u8>::new() };
    tm.rows.resize_default(ntt * w);
    tm.state.resize_default(ntt);
    for m in 0..n {
        if p.modules[m].has_ast {
            type_marks_fill(p, m, &mut tm);
        }
    }
    let mut rows = Vector::<u64>::new();
    rows.resize_default(sz * w);
    if p.jobs != 1 && n > 1 {
        let mut mods = Vector::<usize>::with_capacity(n);
        for m in 0..n {
            if p.modules[m].has_ast {
                mods.push(m);
            }
        }
        if mods.len() != 0 {
            let mut g = sch::Jobs::independent(mods.len());
            g.sort_cost = true;
            for j in 0..mods.len() {
                g.cost.set(j, p.modules[mods[j]].source.len() as u64);
            }
            let mut ctx = LivePoolCtx {
                p: p as *const loader::Package,
                tm: &tm,
                rows: rows.as_mut_ptr(),
                mods: mods.as_ptr(),
                w: w,
            };
            sch::run_jobs(&mut g, p.jobs, live_job, &mut ctx, null);
        }
    } else {
        for m in 0..n {
            if p.modules[m].has_ast {
                emit_live_row(p, &tm, m, rows.as_mut_slice()[m * w..(m + 1) * w]);
            }
        }
    }
    let mut stack = Vector::<usize>::with_capacity(n);
    for m in 0..n {
        if live[m] {
            stack.push(m);
        }
    }
    while let Some(m) = stack.pop() {
        if !p.modules[m].has_ast {
            continue;
        }
        for k in 0..w {
            let mut b = rows[m * w + k];
            while b != 0 {
                let d = k * 64 + b.trailing_zeros();
                b &= b - 1;
                if !live[d] {
                    live[d] = true;
                    stack.push(d);
                }
            }
        }
    }
    return live;
}

pub(module) const fn emit_owner(p: &loader::Package, m: ModuleId) ModuleId {
    return pick(p.modules[m as usize].backend, p.core_module, m);
}

pub(module) const fn module_emits(p: &loader::Package, live: *const bool, m: usize) bool {
    return p.modules[m].has_ast && !(live != null && (p.modules[m].prelude || p.prelude_dep(m)) && !unsafe live[m]) && !p.modules[m].backend;
}

pub(module) fn resolve_module(p: &mut loader::Package, i: usize, lint: bool, fixes: *mut Vector<diag::LintFix>) bool {
    let pkg = p as *const loader::Package;
    let m = &mut p.modules[i];
    let mut r = resolver::Resolver::new(m.ast.get_mut(), &m.source, pkg);
    r.lint = lint;
    r.resolve();
    let had = r.has_errors();
    if had || fixes == null && r.errors.has_warnings() {
        r.log_errors();
    }
    p.lint_warnings = p.lint_warnings + r.errors.warns.len() as u32;
    if fixes != null {
        for k in 0..r.errors.fixes.len() {
            let mut f = r.errors.fixes[k];
            f.module = i as u32;
            unsafe (*fixes).push(f);
        }
    }
    hirl::lower_module(p, i);
    return !had;
}

fn discharge_obligations(p: &mut loader::Package, n: usize, dup_done: bool, dup_idx: &Map<tc::ConfKey, u64>) {
    let dup_n = pick(dup_done, 0usize, n);
    for i in 0..dup_n {
        let pkg = p as *mut loader::Package;
        let m = &mut p.modules[i];
        let mut t = tc::TypeChecker::new(m.ast.get_mut(), &m.source, pkg);
        t.check_cross_module_dup_conformances(dup_idx);
        t.check_cross_module_dup_items();
        if t.has_errors() {
            t.errors.finalize(&m.source, &m.file);
            t.log_errors();
            p.ok = false;
        }
    }
    let mut starts = Vector::<u32>::new();
    starts.resize_default(n);
    loop {
        let mut ends = Vector::<u32>::new();
        let mut any_obs = false;
        for i in 0..n {
            let e = p.modules[i].ast.get_ref().proj_obs.len() as u32;
            if e > starts[i] {
                any_obs = true;
            }
            ends.push(e);
        }
        let mut grew = false;
        for i in 0..n {
            if !any_obs && p.modules[i].ast.get_ref().frame_uses.len() == 0 {
                continue;
            }
            let pkg = p as *mut loader::Package;
            let m = &mut p.modules[i];
            let mut t = tc::TypeChecker::new(m.ast.get_mut(), &m.source, pkg);
            if t.discharge_foreign_obligations(&starts) {
                grew = true;
            }
            if any_obs {
                t.discharge_conformance_obligations(&starts, &ends);
            }
            if t.has_errors() {
                t.errors.finalize(&m.source, &m.file);
                t.log_errors();
                p.ok = false;
            }
        }

        starts = ends;
        if !grew || !p.ok {
            break;
        }
    }
    for i in 0..pick(p.ok, n, 0) {
        let pkg = p as *mut loader::Package;
        let m = &mut p.modules[i];
        if m.ast.get_ref().dmd_uses.len() == 0 {
            continue;
        }
        let mut t = tc::TypeChecker::new(m.ast.get_mut(), &m.source, pkg);
        t.run_dmd_uses();
        if t.has_errors() {
            t.errors.finalize(&m.source, &m.file);
            t.log_errors();
            p.ok = false;
        }
    }
}

// Per-module name-resolution result holding diagnostics, warning count, and discovered dependency edges.
struct RsOut {
    pub(package) ok: bool,
    pub(package) warns: u32,
    pub(package) errors: diag::Errors,
    pub(package) edges: Vector<u64>,
}

// Worker context for parallel name resolution across modules `from..n` with disjoint `outs` slots.
struct RsCtx {
    pub(package) p: *mut loader::Package,
    pub(package) outs: *mut RsOut,
    pub(package) from: usize,
    pub(package) lint: bool,
    pub(package) lint_mask: *const bool,
    pub(package) spans: *const Vector<gitems::Spans>,
}

fn rs_job(raw: *mut void, j: u32) {
    let t = unsafe &*(raw as *const RsCtx);
    let pkg = t.p as *const loader::Package;
    let p = unsafe &mut *t.p;
    let i = t.from + j as usize;
    let out = unsafe &mut *(t.outs + i);
    if !p.modules[i].has_ast {
        out.ok = false;
        return;
    }
    let do_lint = if t.lint_mask != null {
        unsafe t.lint_mask[i]
    } else {
        t.lint && lint_reported(p, i, -1)
    };
    {
        let m = &mut p.modules[i];
        let mut r = resolver::Resolver::new(m.ast.get_mut(), &m.source, pkg);
        r.lint = do_lint;
        r.resolve();
        out.ok = !r.has_errors();
        out.warns = r.errors.warns.len() as u32;
        out.errors = replace(&mut r.errors, diag::Errors::new());
    }
    hirl::lower_module(p, i);
    gitems::module_edges(unsafe &*t.p, i, unsafe &*t.spans, &mut (&mut *out).edges, 0);
    gitems::builtin_edges(unsafe &*t.p, i, unsafe &*t.spans, &mut (&mut *out).edges);
}

fn run_resolve_stage(p: &mut loader::Package, lint: bool, lint_mask: *const bool, allow_serial: bool) Vector<RsOut> {
    let n = p.modules.len();
    let from = p.root_module as usize;
    p.ensure_index();
    for i in 0..n {
        let _ = p.module_closure(i as ModuleId);
    }
    let mut outs = Vector::<RsOut>::with_capacity(n);
    for _ in 0..n {
        outs.push(RsOut { ok: true, warns: 0, errors: diag::Errors::new(), edges: Vector::<u64>::new() });
    }
    gitems::open(p);
    let spans = gitems::spans_all(p);
    if from < n {
        let par = !allow_serial || p.jobs != 1 && n - from > 1;
        if par {
            for i in 0..n {
                p.modules[i].ast.get_mut().freeze_nodes();
            }
            prt::set_stack_size(8usize << 20);
        }
        let mut ctx = RsCtx {
            p: p,
            outs: outs.index_mut(0),
            from: from,
            lint: lint,
            lint_mask: lint_mask,
            spans: &spans,
        };
        if par {
            let mut g = sch::Jobs::independent(n - from);
            for j in 0..n - from {
                g.cost.set(j, p.modules[from + j].source.len() as u64);
            }
            g.sort_cost = true;
            sch::run_jobs(&mut g, p.jobs, rs_job, &mut ctx, null);
            for i in 0..n {
                p.modules[i].ast.get_mut().thaw_nodes();
            }
        } else {
            let ctxp = (&mut ctx) as *mut RsCtx;
            for j in 0..n - from {
                rs_job(ctxp, j as u32);
            }
        }
    }
    return outs;
}

fn finish_resolve_cli(p: &mut loader::Package, outs: &mut Vector<RsOut>, build_always: bool, keep_carry: bool) {
    let n = p.modules.len();
    let from = p.root_module as usize;
    let mut edges = replace(&mut p.carry.rs_edges, Vector::<u64>::new());
    for i in from..n {
        let o = outs.index_mut(i);
        if !o.ok || o.errors.has_warnings() {
            o.errors.log();
        }
        p.lint_warnings = p.lint_warnings + o.warns;
        p.ok = o.ok && p.ok;
        for k in 0..o.edges.len() {
            edges.push(o.edges[k]);
        }
    }
    if build_always || p.ok {
        gitems::build(p, &edges);
    }
    if keep_carry && p.carry.keep {
        p.carry.rs_edges = edges;
    }
}

fn resolve_all_par(p: &mut loader::Package, lint: bool) {
    let mut outs = run_resolve_stage(p, lint, null, false);
    finish_resolve_cli(p, &mut outs, true, true);
}

pub(module) fn resolve_lint_par(p: &mut loader::Package, want: &Vector<bool>) {
    let mut outs = run_resolve_stage(p, false, want.as_ptr(), false);
    finish_resolve_cli(p, &mut outs, false, false);
}

/// Run LSP resolution, HIR lowering, and item-schedule construction across `p.root_module..n`,
/// storing per-module diagnostics in `out_errs` instead of logging to stderr.
pub(package) fn lsp_resolve_stage(
    p: &mut loader::Package,
    lint: &Vector<bool>,
    out_errs: &mut Vector<diag::Errors>,
    res_ok: &mut Vector<bool>,
) {
    let n = p.modules.len();
    let from = p.root_module as usize;
    let mut outs = run_resolve_stage(p, false, lint.as_ptr(), true);
    out_errs.clear();
    res_ok.clear();
    for i in 0..n {
        out_errs.push(diag::Errors::new());
        res_ok.push(i < from);
    }
    let mut edges = replace(&mut p.carry.rs_edges, Vector::<u64>::new());
    for i in from..n {
        let o = outs.index_mut(i);
        res_ok.set(i, o.ok);
        out_errs.set(i, replace(&mut o.errors, diag::Errors::new()));
        for k in 0..o.edges.len() {
            edges.push(o.edges[k]);
        }
    }
    gitems::build(p, &edges);
    mark_c_shaped(p, from);
}

// Per-item typecheck output pairing optional diagnostics with the `TcMarkLog` slice `[log_lo, log_hi)`.
struct TcOut {
    pub(package) errors: Option<Box<diag::Errors>>,
    pub(package) log_lo: u32,
    pub(package) log_hi: u32,
}

pub(module) fn take_errs(e: &mut diag::Errors) Option<Box<diag::Errors>> {
    if e.errors.len() == 0 && e.warns.len() == 0 && e.fixes.len() == 0 {
        return None;
    }
    return Some(Box::new(replace(e, diag::Errors::new())));
}

pub(module) fn append_errs(dst: &mut diag::Errors, slot: &mut Option<Box<diag::Errors>>) {
    switch slot.take() {
        Some(b) => {
            let mut e = b;
            dst.append(e.deref_mut());
        },
        None => {},
    }
}

// Shared state for Mode C grouped-DAG parallel typechecking; workers lease a reusable `TypeChecker`
// slot under `lease` and publish per-item diagnostics and mark logs into disjoint arrays.
struct TcStage {
    pub(package) p: *mut loader::Package,
    pub(package) outs: *mut TcOut,
    pub(package) logs: *mut tc::TcMarkLog,
    pub(package) tail: *mut diag::Errors,
    pub(package) orphans: *mut Vector<diag::Errors>,
    pub(package) chk: *mut Vector<Box<tc::TypeChecker>>,
    pub(package) lease: *mut psync::Mutex<u8>,
    pub(package) has_multi: *const bool,
    pub(package) par: bool,
    pub(package) left: *mut u32,
    pub(package) edges: *mut Vector<u64>,
    pub(package) spans: *const Vector<gitems::Spans>,
    pub(package) lint: *const bool,
}

fn tc_job(ctx: *mut void, j: u32, wid: usize) {
    let st = unsafe &*(ctx as *const TcStage);
    let p = unsafe &mut *st.p;
    // Prelude gate job: runs alone after every prelude component closes and before any non-prelude
    // item starts, publishing prelude types to final package IDs with no concurrent readers/writers.
    if j as usize >= p.sched.ncomp as usize {
        let tg0 = ticks_ms();
        publish_checkpoint(p, null);
        presize_used_bits(p);
        if stdlib::getenv("SC_CEMIT_STATS") != null {
            eprint("typecheck-stage gate publication: {} ms\n", ticks_ms() - tg0);
        }
        return;
    }
    let lo = p.sched.citem_off[j as usize] as usize;
    let hi = p.sched.citem_off[j as usize + 1] as usize;
    if !st.par {
        for k in lo..hi {
            let it = p.sched.citem[k];
            let meta = *p.idx().items.at(it as usize);
            if meta.owner != loader::ITEM_NONE || meta.module as u32 < p.root_module {
                continue;
            }
            tc_item(st, it, meta);
        }
        return;
    }
    let mut k = lo;
    while k < hi {
        let it0 = p.sched.citem[k];
        let meta0 = *p.idx().items.at(it0 as usize);
        if meta0.owner != loader::ITEM_NONE || meta0.module as u32 < p.root_module {
            k += 1;
            continue;
        }
        let m = meta0.module as usize;
        let mut end = k + 1;
        while end < hi {
            let itn = p.sched.citem[end];
            let metan = *p.idx().items.at(itn as usize);
            if metan.owner == loader::ITEM_NONE && metan.module as u32 >= p.root_module && metan.module as usize != m {
                break;
            }
            end += 1;
        }
        let a = p.modules[m].ast.get_mut() as *mut Ast;
        if unsafe st.has_multi[m] {
            let _g = (unsafe &*(st.lease + m)).lock();
            unsafe (*a).wl_enter();
            p.wl_set_slot(wid, m as i64);
            for r in k..end {
                let it = p.sched.citem[r];
                let meta = *p.idx().items.at(it as usize);
                if meta.owner != loader::ITEM_NONE || meta.module as u32 < p.root_module {
                    continue;
                }
                tc_item(st, it, meta);
            }
            p.wl_set_slot(wid, -1);
            unsafe (*a).wl_leave();
        } else {
            unsafe (*a).wl_enter();
            p.wl_set_slot(wid, m as i64);
            for r in k..end {
                let it = p.sched.citem[r];
                let meta = *p.idx().items.at(it as usize);
                if meta.owner != loader::ITEM_NONE || meta.module as u32 < p.root_module {
                    continue;
                }
                tc_item(st, it, meta);
            }
            p.wl_set_slot(wid, -1);
            unsafe (*a).wl_leave();
        }
        k = end;
    }
}

fn tc_item(st: &TcStage, it: loader::ItemId, meta: loader::ItemMeta) {
    let p = unsafe &mut *st.p;
    let m = meta.module as usize;
    let chk = unsafe &mut *(st.chk + m);
    if chk.len() == 0 {
        let pkg = st.p;
        let mm = &mut p.modules[m];
        let src = mm.source.as_str().ptr() as *const char;
        let len = mm.source.len();
        let mut t = tc::TypeChecker::new(mm.ast.get_mut(), unsafe str::from_raw(src as *const u8, len), pkg);
        t.lint = unsafe st.lint[m];
        t.check_open();
        chk.push(Box::new(t));
    }
    let tck = chk.index_mut(0).deref_mut();
    let out = unsafe &mut *(st.outs + it as usize);
    let lg = unsafe (st.logs + m);
    tck.mark_log = lg;
    out.log_lo = (unsafe (&*lg).kinds.len()) as u32;
    tck.check_one(meta.node, p.sched.top_lo[it as usize]);
    out.log_hi = (unsafe (&*lg).kinds.len()) as u32;
    out.errors = take_errs(&mut tck.errors);
    tck.mark_log = null;
    if unsafe atomic::sub_u32(st.left + m, 1, 3) != 1 {
        return;
    }
    tck.check_orphans();
    tck.check_close();
    tck.share_last_use();
    *unsafe &mut *(st.tail + m) = replace(&mut tck.errors, diag::Errors::new());
    *unsafe &mut *(st.orphans + m) = replace(&mut tck.orphan_errs, Vector::<diag::Errors>::new());
    tck.bc_record_ret_attr();
    gitems::module_edges(p, m, unsafe &*st.spans, unsafe &mut *(st.edges + m), gitems::BODY_EDGE);
    chk.clear();
}

fn tc_order(p: &loader::Package, pre_mod: &Vector<bool>, order: &mut Vector<u32>) {
    let s = &p.sched;
    let nc = s.ncomp as usize;
    let nm = p.modules.len();
    let mut lvl = Vector::<u32>::new();
    gitems::import_levels(p, false, &mut lvl);
    let mut mods = Vector::<u64>::with_capacity(nm);
    for m in 0..nm {
        mods.push(lvl[p.idx().scc_of[m] as usize] as u64 << 32 | m as u64);
    }
    mods.sort();
    let mut done = Vector::<bool>::new();
    done.resize_default(nc);
    let mut stack = Vector::<u32>::new();
    for pass in 0..2 {
        for mi in 0..nm {
            let m = (mods[mi] & 0xFFFFFFFFu64) as usize;
            if pre_mod[m] != (pass == 0) {
                continue;
            }
            for it in p.idx().mod_items[m] as usize..p.idx().mod_items[m + 1] as usize {
                let root = s.comp[it] as usize;
                if done[root] {
                    continue;
                }
                done.set(root, true);
                stack.push(root as u32);
                stack.push(s.cdep_off[root]);
                for _ in 0..2 * s.cdep.len() + 2 * nc + 2 {
                    if stack.len() == 0 {
                        break;
                    }
                    let v = stack[stack.len() - 2] as usize;
                    let e = stack[stack.len() - 1];
                    if e < s.cdep_off[v + 1] {
                        stack.set(stack.len() - 1, e + 1);
                        let d = s.cdep[e as usize] as usize;
                        if !done[d] {
                            done.set(d, true);
                            stack.push(d as u32);
                            stack.push(s.cdep_off[d]);
                        }
                        continue;
                    }
                    order.push(v as u32);
                    stack.truncate(stack.len() - 2);
                }
            }
        }
        if pass == 0 {
            order.push(nc as u32);
        }
    }
}

fn tc_push_module(p: &loader::Package, m: usize, pre: &mut Vector<bool>, stack: &mut Vector<u32>) {
    for it in p.idx().mod_items[m] as usize..p.idx().mod_items[m + 1] as usize {
        let c = p.sched.comp[it] as usize;
        if !pre[c] {
            pre.set(c, true);
            stack.push(c as u32);
        }
    }
}

fn tc_jobs(p: &loader::Package, has_multi: &mut Vector<bool>) sch::Jobs {
    let s = &p.sched;
    let nc = s.ncomp as usize;
    let gate = nc as u64;
    let nm = p.modules.len();
    let mut pre = Vector::<bool>::new();
    pre.resize_default(nc);
    let mut pre_mod = Vector::<bool>::new();
    pre_mod.resize_default(nm);
    let mut stack = Vector::<u32>::new();
    for m in 0..nm {
        if p.modules.at(m).prelude {
            pre_mod.set(m, true);
            tc_push_module(p, m, &mut pre, &mut stack);
        }
    }
    for _ in 0..nc {
        if stack.len() == 0 {
            break;
        }
        let c = stack.pop().unwrap() as usize;
        for e in s.cdep_off[c] as usize..s.cdep_off[c + 1] as usize {
            let d = s.cdep[e] as usize;
            if !pre[d] {
                pre.set(d, true);
                stack.push(d as u32);
            }
        }
        for i in s.citem_off[c] as usize..s.citem_off[c + 1] as usize {
            let m = p.idx().items.at(s.citem[i] as usize).module as usize;
            if !pre_mod[m] {
                pre_mod.set(m, true);
                tc_push_module(p, m, &mut pre, &mut stack);
            }
        }
    }
    let mut edges = Vector::<u64>::new();
    for c in 0..nc {
        for e in s.cdep_off[c] as usize..s.cdep_off[c + 1] as usize {
            edges.push(s.cdep[e] as u64 << 32 | c as u64);
        }
        if pre[c] {
            edges.push(c as u64 << 32 | gate);
        } else {
            edges.push(gate << 32 | c as u64);
        }
    }
    let mut order = Vector::<u32>::with_capacity(nc + 1);
    tc_order(p, &pre_mod, &mut order);
    if p.icost_on {
        let mut first = Vector::<u32>::new();
        first.resize_default(nm);
        let mut last = Vector::<u32>::new();
        last.resize_default(nm);
        for k in 0..order.len() {
            let c = order[k] as usize;
            if c >= nc {
                continue;
            }
            for i in s.citem_off[c] as usize..s.citem_off[c + 1] as usize {
                let m = p.idx().items.at(s.citem[i] as usize).module as usize;
                if first[m] == 0 {
                    first.set(m, k as u32 + 1);
                }
                last.set(m, k as u32 + 1);
            }
        }
        let mut live: u32 = 0;
        let mut peak: u32 = 0;
        for k in 1..order.len() + 1 {
            for m in 0..nm {
                if first[m] == k as u32 {
                    live += 1;
                }
            }
            if live > peak {
                peak = live;
            }
            for m in 0..nm {
                if last[m] == k as u32 {
                    live -= 1;
                }
            }
        }
        eprint("item-stats typecheck serial order: {} module checkers open at once at the peak\n", peak);
    }
    let mut g = sch::Jobs::from_edges(nc + 1, &edges, order);
    let mut mod_ord = Vector::<u64>::with_capacity(nm);
    for m in 0..nm {
        mod_ord.push(0xFFFFFFFFu64 - (p.modules.at(m).source.len() as u64).min(0xFFFFFFFFu64) << 32 | m as u64);
    }
    mod_ord.sort();
    let mut mod_grp = Vector::<u32>::new();
    mod_grp.resize_default(nm);
    for r in 0..nm {
        mod_grp.set((mod_ord[r] & 0xFFFFFFFFu64) as usize, r as u32);
    }
    g.group.reserve(nc + 1);
    has_multi.assign_fill(nm, false);
    for c in 0..nc {
        let mut nodes: u64 = 0;
        let mut cm: u32 = sch::NO_GROUP;
        let mut multi = false;
        for k in s.citem_off[c] as usize..s.citem_off[c + 1] as usize {
            let it = s.citem[k] as usize;
            let im = p.idx().items.at(it).module as u32;
            if cm == sch::NO_GROUP {
                cm = im;
            } else if cm != im {
                multi = true;
            }
            if p.idx().items.at(it).owner == loader::ITEM_NONE {
                nodes += p.idx().items.at(it).node - s.top_lo[it];
            }
            nodes += s.pin_n[it];
        }
        if multi {
            for k in s.citem_off[c] as usize..s.citem_off[c + 1] as usize {
                let it = s.citem[k] as usize;
                let im = p.idx().items.at(it).module as usize;
                has_multi.set(im, true);
            }
        }
        g.est.set(c, nodes * 96);
        g.cost.set(c, nodes);
        g.group.push(
            if multi || cm == sch::NO_GROUP {
                sch::NO_GROUP
            } else {
                mod_grp[cm as usize]
            },
        );
    }
    g.group.push(sch::NO_GROUP);
    g.sort_cost = true;
    return g;
}

pub(module) fn typecheck_stage(
    p: &mut loader::Package,
    lint: &Vector<bool>,
    fixes: *mut Vector<diag::LintFix>,
    ftexts: *mut Vector<String>,
) bool {
    return typecheck_stage_into(p, lint, fixes, ftexts, null);
}

/// Run item-parallel typechecking for LSP across `p.root_module..n`, collecting finalized
/// per-module diagnostics in `out_errs`. Returns `false` if any module reported an error.
pub(package) fn lsp_typecheck_stage(p: &mut loader::Package, lint: &Vector<bool>, out_errs: &mut Vector<diag::Errors>) bool {
    out_errs.clear();
    for _ in 0..p.modules.len() {
        out_errs.push(diag::Errors::new());
    }
    return typecheck_stage_into(p, lint, null, null, out_errs);
}

// Run package-wide typechecking (serial or Mode C grouped-DAG parallel): freeze module ASTs and
// resolutions under parallel mode, check every scheduled item, replay type-mark logs in deterministic
// order, and flush diagnostics (plus optional lint fixes). Returns true when error-free.
fn typecheck_stage_into(
    p: &mut loader::Package,
    lint: &Vector<bool>,
    fixes: *mut Vector<diag::LintFix>,
    ftexts: *mut Vector<String>,
    out_errs: *mut Vector<diag::Errors>,
) bool {
    let n = p.modules.len();
    let ni = p.idx().items.len();
    let par = p.jobs != 1 && n > 1;
    if par {
        set_stage_locks(p, true);
        p.wl_init(p.jobs as usize);
        for i in 0..n {
            p.modules[i].ast.get_mut().freeze_nodes();
            p.modules[i].ast.get_mut().freeze_resolutions();
        }
    }
    let mut outs = Vector::<TcOut>::with_capacity(ni);
    for _ in 0..ni {
        outs.push(TcOut { errors: None, log_lo: 0, log_hi: 0 });
    }
    let mut logs = Vector::<tc::TcMarkLog>::with_capacity(n);
    let mut tail = Vector::<diag::Errors>::with_capacity(n);
    let mut orphans = Vector::<Vector<diag::Errors>>::with_capacity(n);
    let mut chk = Vector::<Vector<Box<tc::TypeChecker>>>::with_capacity(n);
    let mut lease = Vector::<psync::Mutex<u8>>::with_capacity(n);
    let mut left = Vector::<u32>::with_capacity(n);
    let mut edges = Vector::<Vector<u64>>::with_capacity(n);
    for m in 0..n {
        logs.push(tc::TcMarkLog::new());
        tail.push(diag::Errors::new());
        orphans.push(Vector::<diag::Errors>::new());
        chk.push(Vector::<Box<tc::TypeChecker>>::new());
        lease.push(psync::Mutex::<u8>::new(0));
        edges.push(Vector::<u64>::new());
        let mut tops: u32 = 0;
        for it in p.idx().mod_items[m] as usize..p.idx().mod_items[m + 1] as usize {
            if p.idx().items.at(it).owner == loader::ITEM_NONE {
                tops += 1;
            }
        }
        left.push(tops);
    }
    let spans = gitems::spans_all(p);
    let tstat = stdlib::getenv("SC_CEMIT_STATS") != null;
    let tg9 = ticks_ms();
    let mut has_multi = Vector::<bool>::new();
    let mut g = tc_jobs(p, &mut has_multi);
    if g.succ.len() == 0 {
        has_multi.assign_fill(n, true);
    }
    if tstat {
        eprint("typecheck-stage graph: {} ms\n", ticks_ms() - tg9);
    }
    let mut st = TcStage {
        p: p,
        outs: outs.index_mut(0),
        logs: logs.index_mut(0),
        tail: tail.index_mut(0),
        orphans: orphans.index_mut(0),
        chk: chk.index_mut(0),
        lease: lease.index_mut(0),
        has_multi: has_multi.as_ptr(),
        par: par,
        left: left.index_mut(0),
        edges: edges.index_mut(0),
        spans: &spans,
        lint: lint.as_ptr(),
    };
    let ctl = tctl::Ctl::new(tctl::budget_from_env());
    let tj0 = ticks_ms();
    sch::run_jobs_workers(&mut g, p.jobs, tc_job, &mut st, &ctl);
    if tstat {
        eprint("typecheck-stage jobs: {} ms over {} components\n", ticks_ms() - tj0, g.n - 1);
    }
    if par {
        for i in 0..n {
            p.modules[i].ast.get_mut().thaw_nodes();
            p.modules[i].ast.get_mut().thaw_resolutions();
        }
        p.wl_on = false;
        set_stage_locks(p, false);
    }
    let from = p.root_module as usize;
    for m in from..n {
        if p.modules[m].has_ast && p.idx().mod_items[m] == p.idx().mod_items[m + 1] {
            let pkg = p as *mut loader::Package;
            let mm = &mut p.modules[m];
            let mut t = tc::TypeChecker::new(mm.ast.get_mut(), &mm.source, pkg);
            t.lint = lint[m];
            t.check_open();
            t.check_orphans();
            t.check_close();
            tail.set(m, replace(&mut t.errors, diag::Errors::new()));
            orphans.set(m, replace(&mut t.orphan_errs, Vector::<diag::Errors>::new()));
        }
    }
    let mut ok = true;
    let mut tedges = replace(&mut p.carry.tc_edges, Vector::<u64>::new());
    for m in 0..n {
        let mut errs = diag::Errors::new();
        if p.modules[m].has_ast {
            let a = p.module_ast_const(m as ModuleId);
            let items = a.at_const(a.root).as_data.program.items;
            let mut oi: usize = 0;
            for i in 0..items.len {
                let nd = a.list(items)[i as usize];
                let it = p.item_of(m as ModuleId, nd);
                if it != loader::ITEM_NONE {
                    append_errs(&mut errs, &mut outs.index_mut(it as usize).errors);
                } else if oi < orphans.at(m).len() {
                    errs.append(orphans.index_mut(m).index_mut(oi));
                    oi += 1;
                }
            }
        }
        errs.append(tail.index_mut(m));
        errs.finalize(&p.modules[m].source, &p.modules[m].file);
        let had = errs.has_errors();
        if had {
            ok = false;
        }
        p.lint_warnings = p.lint_warnings + errs.warns.len() as u32;
        if out_errs != null {
            if m >= from {
                unsafe (*out_errs).set(m, errs);
            }
        } else {
            if had || fixes == null && errs.has_warnings() {
                errs.log();
            }
            if fixes != null && lint[m] {
                let base = if ftexts != null {
                    (unsafe (*ftexts).len()) as u32
                } else {
                    0u32
                };
                for k in 0..errs.fixes.len() {
                    let mut f = errs.fixes[k];
                    if f.text != 0xFFFFFFFF {
                        f.text = f.text + base;
                    }
                    f.module = m as u32;
                    unsafe (*fixes).push(f);
                }
                if ftexts != null {
                    for k in 0..errs.fix_texts.len() {
                        unsafe (*ftexts).push(errs.fix_texts.at(k).clone());
                    }
                }
            }
        }
        for it in p.idx().mod_items[m] as usize..p.idx().mod_items[m + 1] as usize {
            let lg = logs.at(m);
            for k in outs.at(it).log_lo as usize..outs.at(it).log_hi as usize {
                let dv = lg.a[k];
                let d = DefId { module: (dv >> 32) as ModuleId, node: (dv & 0xFFFFFFFFu64) as NodeId };
                let kd = lg.kinds[k];
                if kd == 1 {
                    p.always_methods.insert(dv);
                } else if kd == 3 {
                    p.c_reads.push(dv);
                } else {
                    p.mark_method_used(d);
                }
            }
        }
        let oe = edges.at(m);
        for k in 0..oe.len() {
            tedges.push(oe[k]);
        }
    }
    gitems::build_final(p, &tedges);
    if p.carry.keep {
        p.carry.tc_edges = tedges;
    }
    if tstat {
        eprint("typecheck-stage publish: {} ms\n", ticks_ms() - tj0);
    }
    if ok {
        if !unsafe tc::SIMPLIFY {
            assert_no_error_type(p);
        }
        if out_errs == null {
            ok = mark_c_reads(p);
        }
    }
    return ok;
}

fn assert_no_error_type(p: &loader::Package) {
    for i in p.root_module as usize..p.modules.len() {
        let a = p.modules[i].ast.get_ref();
        if !p.modules[i].has_ast {
            continue;
        }
        for k in 0..a.types.len() {
            if *a.types.at(k) == TYPE_ERROR {
                error_type_abort(p, i, k as NodeId);
            }
        }
        for k in 0..a.b.types.len() {
            if *a.b.types.at(k) == TYPE_ERROR {
                error_type_abort(p, i, k as NodeId | NODE_BODY);
            }
        }
        for k in 0..a.mono.len() {
            let u = a.mono.at(k);
            for j in 0..u.n {
                if u.args[j] == TYPE_ERROR {
                    error_type_abort(p, i, u.node);
                }
            }
        }
    }
}

@cold
fn error_type_abort(p: &loader::Package, m: usize, n: NodeId) {
    let sp = p.modules[m].ast.get_ref().at_const(n).span;
    eprint("internal error: {}: offset {}: TYPE_ERROR without a diagnostic\n", p.modules[m].file.as_str(), sp.start);
    panic("a checked module holds TYPE_ERROR without a diagnostic");
}

// Parallel worker context for checking duplicate interface conformances against the package-wide `idx`.
struct DupPoolCtx {
    pub(package) p: *mut loader::Package,
    pub(package) outs: *mut diag::Errors,
    pub(package) idx: *const Map<tc::ConfKey, u64>,
}

fn dup_job(raw: *mut void, j: u32) {
    let c = unsafe &*(raw as *const DupPoolCtx);
    let i = j as usize;
    let pkg = c.p;
    let p = unsafe &mut *c.p;
    let m = &mut p.modules[i];
    let mut tck = tc::TypeChecker::new(m.ast.get_mut(), &m.source, pkg);
    tck.check_cross_module_dup_conformances(unsafe &*c.idx);
    tck.check_cross_module_dup_items();
    if tck.has_errors() {
        tck.errors.finalize(&m.source, &m.file);
        let o = unsafe &mut *(c.outs + i);
        *o = replace(&mut tck.errors, diag::Errors::new());
    }
}

pub(module) fn check_package_wide(p: &mut loader::Package, n: usize) {
    let dup_par = p.jobs != 1 && n > 1;
    let dup_idx = tc::dup_conformance_index(p);
    if dup_par {
        p.ok = dup_conformances_par(p, &dup_idx) && p.ok;
    }
    discharge_obligations(p, n, dup_par, &dup_idx);
    check_feature_calls(p, n);
    let _ = build_simd_table(p, n);
    if !tc::check_annotated_fns(p, null) {
        p.ok = false;
    }
}

/// Populate `p.simd_table` from checked `@simd_impl` entries ordered by key then descending
/// feature count. Returns the first rendered duplicate-entry error, or `""` when valid.
pub(package) fn build_simd_table(p: &mut loader::Package, n: usize) String {
    let mut first = String::new();
    p.simd_table.clear();
    for i in 0..n {
        let a = p.modules[i].ast.get_ref();
        for k in 0..a.attrs.len() {
            let at = *a.attrs.at(k);
            if at.kind != AttrKind::ATTR_SIMD_IMPL as u8 || !at.expr {
                continue;
            }
            let v = a.attr_value_of(k as u32);
            if v.ok && v.v != 0 {
                p.simd_table.push(
                    cf::SimdEntry {
                        key: v.v,
                        fs: cf::close(cf::CpuFeatureSet { w: v.w }),
                        module: i as u16,
                        node: at.owner,
                    },
                );
            }
        }
    }
    p.simd_table.sort_by(sp::entry_cmp);
    for k in 1..p.simd_table.len() {
        let x = *p.simd_table.at(k - 1);
        let y = *p.simd_table.at(k);
        if x.key != y.key || x.fs.w[0] != y.fs.w[0] || x.fs.w[1] != y.fs.w[1] {
            continue;
        }
        let ya = p.modules[y.module as usize].ast.get_ref();
        let xa = p.modules[x.module as usize].ast.get_ref();
        let xn = xa.at_const(xa.ext_name(x.node)).as_data.name.text;
        let mut errs = diag::Errors::new();
        errs.emit_span(
            dc::TWO_SIMD_IMPL_ENTRIES_ONE_OPERATION_LANE,
            ya.at_const(y.node).span,
            format(
                "two '@simd_impl' entries for one operation, lane type, lane count and feature set: this one and '{}' ({})",
                p.modules[x.module as usize].source.as_str().slice(xn.start as usize, xn.end as usize),
                p.modules[x.module as usize].file.as_str(),
            ),
        );
        errs.finalize(&p.modules[y.module as usize].source, &p.modules[y.module as usize].file);
        errs.log();
        if first.len() == 0 {
            first = errs.rendered_errors.at(0).clone();
        }
        p.ok = false;
    }
    return first;
}

pub(package) fn check_feature_calls(p: &mut loader::Package, n: usize) {
    p.fn_union = p.features;
    for k in 0..p.simd_levels.len() {
        p.fn_union = cf::join(p.fn_union, p.simd_levels[k]);
    }
    for i in 0..n {
        let a = p.modules[i].ast.get_ref();
        for k in 0..a.attrs.len() {
            let at = *a.attrs.at(k);
            if at.kind == AttrKind::ATTR_TARGET_FEATURE as u8 && !a.ext(at.owner).function.is_extern() {
                p.fn_union = cf::join(p.fn_union, p.fn_set(i as ModuleId, at.owner));
            }
        }
        let mut errs = diag::Errors::new();
        feature_errors(p, i, &mut errs);
        if errs.has_errors() {
            errs.finalize(&p.modules[i].source, &p.modules[i].file);
            errs.log();
            p.ok = false;
        }
    }
}

pub(package) fn feature_errors(p: &loader::Package, i: usize, errs: &mut diag::Errors) {
    let a = p.modules[i].ast.get_ref();
    for k in 0..a.attrs.len() {
        let at = *a.attrs.at(k);
        if at.kind != AttrKind::ATTR_TARGET_FEATURE as u8 {
            continue;
        }
        let f = at.owner;
        let need = p.fn_features(i as ModuleId, f);
        let ks: [AttrKind; 4] = [
            AttrKind::ATTR_TEST,
            AttrKind::ATTR_TEST_INIT,
            AttrKind::ATTR_TEST_FREE,
            AttrKind::ATTR_BENCH,
        ];
        let nsp = a.at_const(a.ext_name(f)).as_data.name.text;
        let mut outer = p.is_entry(i as ModuleId, f);
        for kd in ks {
            outer = outer || a.attr_of(f, kd) != null;
        }
        if a.attr_of(f, AttrKind::ATTR_EXPORT) != null {
            errs.emit_span(
                dc::EXPORT_FUNCTION_CANNOT_NEED_CPU_FEATURES,
                nsp,
                format("a '@export' function cannot need CPU features: C code calls it without a check"),
            );
        } else if outer && !cf::contains(p.features, need) {
            feature_err(p, errs, nsp, i as ModuleId, f, need, p.features, 2, "; it is called from outside the program");
        }
    }
    for k in 0..a.feature_calls.len() {
        let fc = *a.feature_calls.at(k);
        let u = feature_use(p, i, &fc);
        if u == 0 || u == 1 && fc.in_unsafe {
            continue;
        }
        let need = p.fn_features(fc.callee.module, fc.callee.node);
        feature_err(p, errs, fc.span, fc.callee.module, fc.callee.node, need, p.fn_set(i as ModuleId, fc.caller), u, "");
    }
}

fn needed_elsewhere(p: &loader::Package, m: usize, fc: &FeatureCall) bool {
    let base = tgt::baseline(p.build_target, p.arch);
    let mut own = p.features;
    own.w[0] &= ~base.w[0];
    own.w[1] &= ~base.w[1];
    let have = cf::close(cf::join(own, p.fn_features(m as ModuleId, fc.caller)));
    let need = p.fn_features(fc.callee.module, fc.callee.node);
    for b in 0..cf::FEATURE_COUNT {
        if cf::has(need, b) && !cf::has(have, b) && !tgt::baseline_everywhere(b, p.arch) {
            return true;
        }
    }
    return false;
}

fn feature_use(p: &loader::Package, m: usize, fc: &FeatureCall) u8 {
    let have = cf::close(cf::join(p.features, p.fn_features(m as ModuleId, fc.caller)));
    if cf::contains(have, p.fn_features(fc.callee.module, fc.callee.node)) {
        return 0;
    }
    let ca = p.modules[fc.callee.module as usize].ast.get_ref();
    let inl = ca.ext(fc.callee.node).function.is_extern() || ca.attr_of(fc.callee.node, AttrKind::ATTR_ALWAYS_INLINE) != null;
    return pick(!tgt::isa(p.arch).fn_features || inl, 2u8, 1u8);
}

pub(package) fn feature_lints(p: &loader::Package, m: usize, errs: &mut diag::Errors) {
    let a = p.modules[m].ast.get_ref();
    for k in 0..a.feature_rows.len() {
        let fr = *a.feature_rows.at(k);
        let need = p.fn_features(fr.callee.module, fr.callee.node);
        let have = cf::close(cf::with(p.features, fr.feature as usize));
        if tgt::isa(p.arch).fn_features && !cf::contains(have, need) {
            let mut miss = String::new();
            for b in 0..cf::FEATURE_COUNT {
                if cf::has(need, b) && !cf::has(have, b) {
                    miss.format_into("{}+{}", mbe::if_s(miss.len() == 0, "", ","), cf::row(b).name);
                }
            }
            errs.warn_span(
                dc::ROW_S_FEATURE_DOES_NOT_IMPLY,
                fr.span,
                format(
                    "the row's feature `{}` does not imply `{}`, which this function needs: a machine without them would run it; key the row by a feature that implies them, or check them first (`detect::has_level`)",
                    cf::row(fr.feature as usize).name,
                    miss.as_str(),
                ),
            );
        }
    }
    if a.unsafe_lints.len() == 0 {
        return;
    }
    let mut need = Set::<u32>::new();
    for k in 0..a.feature_calls.len() {
        let fc = *a.feature_calls.at(k);
        if fc.marker != 0 && (feature_use(p, m, &fc) != 0 || needed_elsewhere(p, m, &fc)) {
            need.insert(fc.marker - 1);
        }
    }
    for k in 0..a.unsafe_e0507_used.len() {
        need.insert(a.unsafe_e0507_used[k]);
    }
    let mut seen = Set::<u32>::new();
    for k in 0..a.unsafe_lints.len() {
        let ul = *a.unsafe_lints.at(k);
        if !need.contains(&ul.start) && !seen.contains(&ul.start) {
            seen.insert(ul.start);
            if ul.nested {
                errs.warn(
                    dc::REDUNDANT_NESTED_UNSAFE,
                    ul.start,
                    6,
                    format("unnecessary 'unsafe': already inside an unsafe context"),
                );
            } else {
                errs.warn(
                    dc::UNNECESSARY_UNSAFE_NOTHING_INSIDE_REQUIRES,
                    ul.start,
                    6,
                    format("unnecessary 'unsafe': nothing inside requires it"),
                );
            }
            if ul.fix_end != 0 {
                errs.fix(ul.start, ul.fix_end, 0);
            }
        }
    }
}

fn feature_err(
    p: &loader::Package,
    errs: &mut diag::Errors,
    sp: tok::Span,
    m: ModuleId,
    f: NodeId,
    need: cf::CpuFeatureSet,
    have: cf::CpuFeatureSet,
    u: u8,
    why: str,
) {
    let mut miss = String::new();
    for k in 0..cf::FEATURE_COUNT {
        if cf::has(need, k) && !cf::has(have, k) {
            miss.push_str(
                if miss.len() == 0 {
                    "+"
                } else {
                    ",+"
                },
            );
            miss.push_str(cf::row(k).name);
        }
    }
    let ca = p.modules[m as usize].ast.get_ref();
    let nm = ca.at_const(ca.ext_name(f)).as_data.name.text;
    let fname = p.modules[m as usize].source.as_str().slice(nm.start as usize, nm.end as usize);
    if !tgt::isa(p.arch).fn_features || why.len() != 0 {
        errs.emit_span(
            dc::NEEDS_TARGET_FEATURE,
            sp,
            format("`{}` needs `{}` (`--target-feature={}`){}", fname, miss.as_str(), miss.as_str(), why),
        );
    } else if u == 2 {
        errs.emit_span(
            dc::NEEDS_INLINES_INTO_CALLER_CALL_FUNCTION,
            sp,
            format(
                "`{}` needs `{}` and inlines into its caller: call it from a function whose `@target_feature` enables it",
                fname,
                miss.as_str(),
            ),
        );
    } else {
        errs.emit_span(
            dc::NEEDS_USE_FUNCTION_WHOSE_TARGET_FEATURE_ENABLES,
            sp,
            format(
                "`{}` needs `{}`: use it in a function whose `@target_feature` enables it, or inside `unsafe` after a run-time check (`std::cpu::detect::has`)",
                fname,
                miss.as_str(),
            ),
        );
    }
}

fn presize_used_bits(p: &mut loader::Package) {
    let nw_bits = (p.tt.deref().get_ref().len() + 63) / 64;
    for i in 0..p.modules.len() {
        let a = p.modules[i].ast.get_mut();
        if a.used_bits.len() < nw_bits {
            a.used_bits.resize_default(nw_bits);
        }
    }
}

pub(module) fn set_stage_locks(p: &mut loader::Package, on: bool) {
    let cirp = p.cir as *mut iri::Interp;
    if cirp != null {
        unsafe (*cirp).elock_on = on;
    }
    if on {
        presize_used_bits(p);
    }
    for i in 0..p.modules.len() {
        p.modules[i].ast.get_mut().ilock_on = on;
    }
}

fn dup_conformances_par(p: &mut loader::Package, idx: &Map<tc::ConfKey, u64>) bool {
    let n = p.modules.len();
    set_stage_locks(p, true);
    for i in 0..n {
        p.modules[i].ast.get_mut().freeze_nodes();
        p.modules[i].ast.get_mut().freeze_resolutions();
    }
    let mut douts = Vector::<diag::Errors>::new();
    for _ in 0..n {
        douts.push(diag::Errors::new());
    }
    if n != 0 {
        let mut g = sch::Jobs::independent(n);
        g.sort_cost = true;
        for i in 0..n {
            g.cost.set(i, p.modules[i].source.len() as u64);
        }
        let mut ctx = DupPoolCtx { p: p, outs: douts.index_mut(0), idx: idx };
        sch::run_jobs(&mut g, p.jobs, dup_job, &mut ctx, null);
    }
    for i in 0..n {
        p.modules[i].ast.get_mut().thaw_nodes();
        p.modules[i].ast.get_mut().thaw_resolutions();
    }
    set_stage_locks(p, false);
    let mut ok = true;
    for i in 0..n {
        let de = douts.index_mut(i);
        if de.errors.len() != 0 {
            de.log();
            ok = false;
        }
    }
    return ok;
}

// Dev gate (`SC_FACTS_CHECK=1`): snapshot semantic-table watermarks after typecheck so later
// stages assert no table mutated (intern-pool growth excepted; see `ast::facts`).
pub(module) fn facts_snapshot(p: &loader::Package, out: &mut Vector<facts::FactsWatermark>) {
    if stdlib::getenv("SC_FACTS_CHECK") == null {
        return;
    }
    for i in 0..p.modules.len() {
        out.push(facts::watermark(p.modules[i].ast.get_ref()));
    }
}

pub(module) fn facts_verify(p: &loader::Package, wms: &Vector<facts::FactsWatermark>, stage: str) u32 {
    if wms.len() == 0 || p.syntax_released {
        return 0;
    }
    let mut d: u32 = 0;
    for i in 0..p.modules.len() {
        if i < wms.len() {
            d += facts::watermark_check(p.modules[i].ast.get_ref(), wms.at(i), i as u32, stage == "codegen");
        }
    }
    if d != 0 {
        eprint("facts-check: stage '{}' changed semantic type-check tables\n", stage);
    } else if stage == "codegen" {
        eprint("facts-check: {} modules, no table changed\n", wms.len());
    }
    return d;
}

pub(module) static mut CORE_IR_BODIES: u64 = 0;

pub(module) fn core_ir_report() {
    if stdlib::getenv("SC_CORE_IR") != null {
        eprint("core-ir check: {} bodies re-verified\n", unsafe atomic::load_u64(&CORE_IR_BODIES, 0));
    }
}

pub(module) fn layout_pass(p: &mut loader::Package) {
    if stdlib::getenv("SC_LAYOUT") == null {
        return;
    }
    let t0 = ticks_ms();
    let mut svc = lay::Svc::new(p);
    let mut typed: u64 = 0;
    let mut laid: u64 = 0;
    let mut fields: u64 = 0;
    let mut bad: u64 = 0;
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        for t in 0..a.ntypes() {
            let ty = a.used_type(t);
            if !a.type_concrete(ty) {
                continue;
            }
            typed += 1;
            let l = svc.layout(m as ModuleId, ty);
            if !l.ok {
                continue;
            }
            laid += 1;
            let mut ok = l.align != 0 && (l.align & l.align - 1) == 0 && l.size % l.align == 0;
            let y = *a.type_at(ty);
            let mut dm: ModuleId = 0;
            let mut dn = NODE_NONE;
            if y.kind == TypeKind::TYPE_STRUCT {
                dm = y.module;
                dn = y.as_data.decl;
            } else if y.kind == TypeKind::TYPE_INSTANCE {
                let it = *a.instance(y.as_data.inst);
                dm = it.module;
                dn = it.decl;
            }
            if dn != NODE_NONE {
                let da = p.module_ast_const(dm);
                if da.at_const(dn).kind == NodeKind::NODE_STRUCT && !da.ext_agg(dn).is_union {
                    let mut ms = Vector::<lay::MemberAt>::new();
                    if svc.struct_members(m as ModuleId, ty, &mut ms) {
                        let mut end: u64 = 0;
                        for k in 0..ms.len() {
                            fields += 1;
                            if ms[k].off % ms[k].align != 0 || ms[k].off < end || ms[k].off + ms[k].size > l.size {
                                ok = false;
                            }
                            end = ms[k].off + ms[k].size;
                        }
                    }
                } else if da.at_const(dn).kind == NodeKind::NODE_ENUM {
                    let el = svc.enum_layout(m as ModuleId, ty);
                    if el.ok && (el.size != l.size || el.align != l.align) {
                        ok = false;
                    }
                }
            }
            if !ok {
                bad += 1;
                if bad <= 8 {
                    eprint("layout: invariant violation module {} type {}\n", m, t);
                }
            }
        }
    }
    let dt = ticks_ms() - t0;
    eprint(
        "layout: {} concrete types, {} laid out, {} field offsets, {} violations, {} ms\n",
        typed,
        laid,
        fields,
        bad,
        dt,
    );
}

/// Per-TU rendered body buffers (slot `n` = shared instance TU; `chunk_mod == 65534` targets
/// the instance TU). A seed shard holds only module `lo` via `TuBufs::one`.
pub(package) struct TuBufs {
    pub(package) bufs: Vector<String>,
    pub(package) chunk_mod: Vector<u64>,
    pub(package) chunk_own: Vector<ModuleId>,
    pub(package) chunk_off: Vector<u64>,
    pub(package) chunk_end: Vector<u64>,
    pub(package) n: usize,
    pub(package) lo: usize,
}

extend TuBufs {
    pub(package) fn new(n: usize) TuBufs {
        let mut t = TuBufs { n: n };
        t.bufs.resize_default(n + 1);
        return t;
    }

    pub(package) fn one(m: usize, buf: String) TuBufs {
        let mut t = TuBufs::new(0);
        t.lo = m;
        t.bufs.set(0, buf);
        return t;
    }

    pub(package) const fn slot(self: &Self, m: u64) usize {
        if m == 65534 {
            return self.n;
        }
        return m as usize - self.lo;
    }

    pub(package) fn add(self: &mut Self, m: u64, own: ModuleId, text: &String) {
        let sl = self.slot(m);
        let off = self.bufs.at(sl).len() as u64;
        self.bufs.index_mut(sl).push_string(text);
        self.chunk_mod.push(m);
        self.chunk_own.push(own);
        self.chunk_off.push(off);
        self.chunk_end.push(self.bufs.at(sl).len() as u64);
    }

    pub(package) const fn last_off(self: &Self) u64 {
        return self.chunk_off[self.chunk_off.len() - 1];
    }

    pub(package) const fn last_end(self: &Self) u64 {
        return self.chunk_end[self.chunk_end.len() - 1];
    }
}

// Per-shard C emission accumulator collecting generated TU chunks, prototypes, closure environment
// wrappers, `main` discovery metadata, and emission/skip counters for deterministic merge.
pub(module) struct SeedAcc {
    pub(package) ch: TuBufs,
    pub(package) protos: String,
    pub(package) env_names: Vector<u64>,
    pub(package) env_bodies: Vector<String>,
    pub(package) env_own: Vector<ModuleId>,
    pub(package) have_main: bool,
    pub(package) main_mod: u64,
    pub(package) main_argv: bool,
    pub(package) seeds: u64,
    pub(package) seed_skip: u64,
    pub(package) clos_ok: u64,
    pub(package) clos_skip: u64,
    pub(package) inst_ok: u64,
    pub(package) inst_skip: u64,
    pub(package) glue_ok: u64,
    pub(package) glue_skip: u64,
}

extend SeedAcc {
    pub(module) const fn new(ch: TuBufs) SeedAcc {
        return SeedAcc { ch: ch };
    }

    pub(module) fn take_envs(self: &mut Self, o: &mut SeedAcc, a: usize, b: usize) {
        for k in a..b {
            self.env_names.push(o.env_names[k]);
            self.env_bodies.push(replace(o.env_bodies.index_mut(k), String::new()));
            self.env_own.push(o.env_own[k]);
        }
    }

    pub(module) fn chunk(
        self: &mut Self,
        key: u64,
        own: ModuleId,
        text: &String,
        rec: bool,
        evs: &mut Vector<mbe::RecEv>,
    ) {
        cbe::proto_of(text.as_str(), &mut self.protos);
        self.ch.add(key, own, text);
        if rec {
            let mut ev = mbe::RecEv::blank(mbe::RK_CHUNK);
            ev.a = self.ch.last_off() as u32;
            ev.b = self.ch.last_end() as u32;
            evs.push(ev);
        }
    }

    pub(module) fn absorb_seed(self: &mut Self, o: &mut SeedAcc, m: usize) {
        assert(self.ch.bufs.at(m).len() == 0);
        for k in 0..o.ch.chunk_mod.len() {
            self.ch.chunk_mod.push(o.ch.chunk_mod[k]);
            self.ch.chunk_own.push(o.ch.chunk_own[k]);
            self.ch.chunk_off.push(o.ch.chunk_off[k]);
            self.ch.chunk_end.push(o.ch.chunk_end[k]);
        }
        self.ch.bufs.set(m, replace(o.ch.bufs.index_mut(0), String::new()));
        self.protos.push_string(&o.protos);
        self.take_envs(o, 0, o.env_names.len());
        if o.have_main {
            self.have_main = true;
            self.main_mod = o.main_mod;
            self.main_argv = o.main_argv;
        }
        self.seeds += o.seeds;
        self.seed_skip += o.seed_skip;
        self.clos_ok += o.clos_ok;
        self.clos_skip += o.clos_skip;
    }
}

/// Assembled emission output for C and native builds; `skips` must be zero for a complete build.
pub(package) struct CemitOut {
    pub(package) fwd_h: String,
    pub(package) defs_h: Vector<String>,
    pub(package) defs_stem: Vector<String>,
    pub(package) defs_own: Vector<ModuleId>,
    pub(package) protos_h: Vector<String>,
    pub(package) tu_incs: Vector<String>,
    pub(package) tus: Vector<String>,
    pub(package) tu_chunks: Vector<Vector<u32>>,
    pub(package) tu_heads: Vector<Vector<String>>,
    pub(package) tu_tail: Vector<String>,
    pub(package) unit: Vector<u8>,
    pub(package) ck_off: Vector<u32>,
    pub(package) ck_end: Vector<u32>,
    pub(package) ck_shard: Vector<u8>,
    pub(package) inst_c: String,
    pub(package) inst_incs: Vector<String>,
    pub(package) tu_x: Vector<bool>,
    pub(package) inst_x: Vector<bool>,
    pub(package) reg_x: bool,
    pub(package) inst_chunks: Vector<Vector<u32>>,
    pub(package) inst_heads: Vector<Vector<String>>,
    pub(package) registry_c: String,
    pub(package) reg_inputs: String,
    pub(package) zst: Vector<u64>,
    pub(package) have_main: bool,
    pub(package) main_mod: u64,
    pub(package) main_argv: bool,
    pub(package) skips: u64,
    pub(package) len_faults: bool,
    pub(package) refused: Vector<cbe::Refusal>,
    pub(package) edges: Vector<u64>,
    pub(package) tuc_ok: bool,
    pub(package) tuc_path: String,
    pub(package) tuc_keys: Vector<u64>,
    pub(package) tuc_hit: Vector<bool>,
    pub(package) tuc_force_miss: Vector<bool>,
    pub(package) tuc_bg: tuc::BgFlush,
    pub(package) oc_bg: tuc::BgFlush,
    pub(package) nat_rec: Map<String, u64>,
    pub(package) pr: prb::Probe,
    pub(package) lir: Option<Box<lw::Lower>>,
    pub(package) tuc: Option<tuc::Tuc>,
    pub(package) held: Vector<Option<lhold::Rec>>,
    pub(package) asm_has: Vector<bool>,
    pub(package) unit_open: Vector<bool>,
    pub(package) asm_text: Vector<String>,
    pub(package) ct_obj: Vector<u8>,
    pub(package) has_ct: bool,
    pub(package) ws_saved: bool,
}

extend CemitOut {
    pub(package) fn new(n: usize) CemitOut {
        let mut o = CemitOut {
            pr: prb::Probe::new(false, false),
            lir: None,
            tuc: None,
            tuc_bg: tuc::BgFlush::none(),
            oc_bg: tuc::BgFlush::none(),
        };
        o.protos_h.resize_default(n);
        o.tu_incs.resize_default(n);
        o.tus.resize_default(n);
        o.tu_chunks.resize_default(n);
        o.tu_heads.resize_default(n);
        o.tu_tail.resize_default(n);
        o.unit.resize_default(n);
        o.inst_incs.resize_default(n);
        o.tu_x.resize_default(n);
        o.inst_x.resize_default(n);
        o.inst_chunks.resize_default(n);
        o.inst_heads.resize_default(n);
        return o;
    }
}

pub(module) fn reach_root(p: &loader::Package, a: &Ast, m: ModuleId, nid: NodeId, testing: bool, api: bool) bool {
    if a.at_const(nid).kind == NodeKind::NODE_FUNCTION && a.ext(nid).function.is_ghost() {
        return false;
    }
    if p.lib_exports_c && p.is_rt(m) && a.at_const(nid).kind == NodeKind::NODE_CONST && (a.unsafe_claims(nid) & UNSAFE_LINK_SECTION) != 0 {
        return false;
    }
    if api || p.is_rt(m) || a.at_const(nid).kind == NodeKind::NODE_FUNCTION && p.is_entry(m, nid) || testing && is_test_item(
        a,
        nid,
    ) {
        return true;
    }
    if a.at_const(nid).kind == NodeKind::NODE_FUNCTION && a.ext(nid).function.generics.len == 0 && a.attr_of(
        nid,
        AttrKind::ATTR_CONSTANT_TIME,
    ) != null {
        return true;
    }
    return a.attr_of(nid, AttrKind::ATTR_EXPORT) != null || a.attr_of(nid, AttrKind::ATTR_USED) != null || (a.unsafe_claims(
        nid,
    ) & UNSAFE_LINK_SECTION) != 0;
}

pub(module) const fn cap_pe(rows: &Vector<u32>, a: u32) u32 {
    if a == 0 {
        return 0;
    }
    return rows[a as usize - 1];
}

// Constant-time object written alongside `--emit-c` trees so no C compiler alters `@constant_time` code.
pub(module) const CT_OBJ: str<'static> = "__sc_ct.o";

/// Publish all provisional types to final package IDs and remap module tables, `p.cir`, and `keep`.
pub(package) fn publish_checkpoint(p: &mut loader::Package, keep: *mut irl::Keep) {
    if p.tt.deref().get_ref().len() == 0 {
        return;
    }
    p.publish_types();
    if p.cir != null {
        let ci = unsafe &mut *(p.cir as *mut iri::Interp);
        ci.remap_types(p);
    }
    if keep != null {
        let t0 = std::parallel::platform::now_ns();
        let kp = unsafe &mut *keep;
        let n9 = kp.remap_types(p);
        if stdlib::getenv("SC_TYPE_STATS") != null {
            eprintln(
                "type-stats: publication {} remapped {} of {} kept bodies in {} us",
                p.publications,
                n9,
                kp.kept.len(),
                (std::parallel::platform::now_ns() - t0) / 1000,
            );
        }
    }
    if stdlib::getenv("SC_TYPE_VALIDATE") != null && !p.check_published() {
        unsafe stdlib::exit(1);
    }
}

pub(module) fn syntax_stats_report(p: &loader::Package, label: str) {
    if stdlib::getenv("SC_SYNTAX_STATS") == null {
        return;
    }
    let mut st = SyntaxStats {};
    let mut src: usize = 0;
    let mut modules: usize = 0;
    let mut big: usize = 0;
    let mut big_m: usize = 0;
    for i in 0..p.modules.len() {
        let m = p.modules.at(i);
        if !m.has_ast {
            continue;
        }
        modules += 1;
        src += m.source.capacity();
        m.ast.get_ref().syntax_stats(&mut st);
        let r = m.ast.get_ref().retained_bytes() + m.source.capacity();
        if r > big {
            big = r;
            big_m = i;
        }
    }
    eprintln(
        "syntax-stats[{}]: peak rss {} MiB | modules {} node {} B | nodes {} ({} KiB) bodies {} body-nodes {} | children {} body-children {} ({} KiB) | resolutions {} KiB types {} KiB pool {} KiB tables {} KiB source {} KiB | largest {} {} KiB (module {}/{} body {}/{} nodes/capacity)",
        label,
        process::peak_rss().unwrap_or(0) / 1048576,
        modules,
        sizeof(Node),
        st.nodes,
        st.nodes_cap / 1024,
        st.bodies,
        st.body_nodes,
        st.children,
        st.body_children,
        st.children_cap / 1024,
        st.resolutions / 1024,
        st.types / 1024,
        st.pool / 1024,
        st.tables / 1024,
        src / 1024,
        p.modules.at(big_m).path.as_str(),
        big / 1024,
        p.modules.at(big_m).ast.get_ref().nodes.len(),
        p.modules.at(big_m).ast.get_ref().nodes.retained() / sizeof(Node),
        p.modules.at(big_m).ast.get_ref().b.nodes.len(),
        p.modules.at(big_m).ast.get_ref().b.nodes.retained() / sizeof(Node),
    );
}

pub(module) fn ty_stats_report(p: &loader::Package) {
    let mut types: u64 = 0;
    let mut insts: u64 = 0;
    let mut pool_bytes: u64 = 0;
    let mut index_bytes: u64 = 0;
    let mut nominal: u64 = 0;
    let g = p.tt.deref().get_ref();
    for t in 1..g.len() {
        let k = g.at(t).kind;
        if k == TypeKind::TYPE_STRUCT || k == TypeKind::TYPE_ENUM || k == TypeKind::TYPE_OPAQUE || k == TypeKind::TYPE_FUNCTION || k == TypeKind::TYPE_GENERIC {
            nominal += 1;
        }
    }
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        types += a.ntypes() as u64;
        insts += a.ninstances() as u64;
        pool_bytes += a.pool.retained() as u64;
        index_bytes += ((a.used.len() + a.used_inst.len()) * 4 + a.used_bits.len() * 8) as u64;
    }
    eprintln(
        "type-stats: sizeof Ty {} TyInstance {} InstRec {} ArgKey {}",
        sizeof(Ty),
        sizeof(TyInstance),
        sizeof(ig::InstRec),
        sizeof(ig::ArgKey),
    );
    eprintln(
        "type-stats: intern calls {} hits {} probe-steps {} rebuilds {} | instance calls {} hits {} probe-steps {}",
        ts_get(TS_INTERN),
        ts_get(TS_INTERN_HIT),
        ts_get(TS_INTERN_PROBE),
        ts_get(TS_INTERN_REBUILD),
        ts_get(TS_INST),
        ts_get(TS_INST_HIT),
        ts_get(TS_INST_PROBE),
    );
    eprintln(
        "type-stats: reintern calls {} ({} us) | xty calls {} map-hits {} ({} us) | foreign lower calls {} memo-hits {} ({} us) memo entries {}",
        ts_get(TS_REINTERN),
        ts_get(TS_REINTERN_NS) / 1000,
        ts_get(TS_XTY),
        ts_get(TS_XTY_HIT),
        ts_get(TS_XTY_NS) / 1000,
        ts_get(TS_LOWER),
        ts_get(TS_LOWER_HIT),
        ts_get(TS_LOWER_NS) / 1000,
        ts_get(TS_LOWER_MEMO_N),
    );
    eprintln(
        "type-stats: instance-graph adds {} hits {} ({} us) retained {} B | layout services {} queries {} hits {} computed {} ({} us) | fn_sig calls {}",
        ts_get(TS_IGADD),
        ts_get(TS_IGADD_HIT),
        ts_get(TS_IGADD_NS) / 1000,
        ts_get(TS_IG_BYTES),
        ts_get(TS_LAY_SVC),
        ts_get(TS_LAY),
        ts_get(TS_LAY_HIT),
        ts_get(TS_LAY_RAW),
        ts_get(TS_LAY_NS) / 1000,
        ts_get(TS_FNSIG),
    );
    eprintln(
        "type-stats: layout cache entries {} (~{} B) | foreign lowerings in signatures {} of {}",
        ts_get(TS_LAY_INS),
        ts_get(TS_LAY_INS) * 34,
        ts_get(TS_LOWER_SIG),
        ts_get(TS_LOWER),
    );
    eprintln(
        "type-stats: package table: {} types ({} nominal), {} instance records, {} const forms, {} B retained; module use lists: {} type uses, {} instance uses, {} B, provisional pools {} B; translation maps: lower-memo {} entries (~{} B), inliner {} B",
        g.len(),
        nominal,
        g.ninst(),
        g.nclin(),
        g.retained(),
        types,
        insts,
        index_bytes,
        pool_bytes,
        ts_get(TS_LOWER_MEMO_N),
        ts_get(TS_LOWER_MEMO_N) * 24,
        ts_get(TS_XM_BYTES),
    );
}

// Aggregated C `#include` directive, extern declarations, and `_Static_assert` layout checks for one header.
pub(module) struct XHdr {
    pub(package) line: String,
    pub(package) defs: String,
    pub(package) names: Vector<String>,
    pub(package) checks: String,
    pub(package) pre: Vector<u32>, // prerequisite header indices ordered before this `#include`
}

pub(module) fn extern_c_name(p: &loader::Package, m: ModuleId, decl: NodeId, out: &mut String) {
    let st = out.len();
    extern_c_raw(p, m, decl, out);
    mbe::x_alias(p, DefId { module: m, node: decl }, out, st);
}

pub(module) fn extern_c_raw(p: &loader::Package, m: ModuleId, decl: NodeId, out: &mut String) {
    let a = p.modules[m as usize].ast.get_ref();
    let src = p.modules[m as usize].source.as_str();
    switch a.attr_ref(decl, AttrKind::ATTR_IMPORT) {
        Some(at) => {
            out.push_str(src.slice(at.str_span.start as usize, at.str_span.end as usize));
            return;
        },
        None => {},
    }
    let dn = a.at_const(decl);
    let nm = if dn.kind == NodeKind::NODE_TYPE_ALIAS {
        dn.as_data.type_alias.name
    } else {
        a.ext_name(decl)
    };
    if dn.kind == NodeKind::NODE_STRUCT {
        out.push_str(mbe::if_s(a.ext_agg(decl).is_union, "union ", "struct "));
    } else if dn.kind == NodeKind::NODE_ENUM {
        out.push_str("enum ");
    }
    let ns = a.at_const(nm).as_data.name.text;
    let txt = src.slice(ns.start as usize, ns.end as usize);
    out.push_str(txt);
    if mbe::c_keyword(txt) {
        out.push_str("_");
    }
}

pub(module) const UNITY_MAX: usize = 2 << 20;

pub(module) const U_TU: u8 = 1;
pub(module) const U_INST: u8 = 2;

pub(module) fn ti_owner(cem: &mut cbe::CEmit, core: ModuleId, em: ModuleId, t: TypeId) ModuleId {
    let od = cem.mg.owner_dep(em, t);
    if od >= 0 {
        return od as ModuleId;
    }
    return core;
}

pub(module) const fn word_in(list: str, w: str) bool {
    let mut rest = list;
    for _ in 0..list.len() + 1 {
        let sp = rest.find_byte(b' ');
        let item = if sp < 0 {
            rest
        } else {
            rest.slice(0, sp as usize)
        };
        if item == w {
            return true;
        }
        if sp < 0 {
            return false;
        }
        rest = rest.slice(sp as usize + 1, rest.len());
    }
    return false;
}

pub(package) fn flush_assert_text(msg: *const char) String {
    if msg != null {
        return format("static assertion cannot be evaluated: {}", unsafe str::from_cstr(msg));
    }
    return format("static assertion failed");
}

pub(package) fn flush_const_text(msg: *const char) String {
    return format("constant cannot be evaluated at compile time: {}", unsafe str::from_cstr(msg));
}

pub(module) fn flush_assert_err(ctx: *mut void, m: ModuleId, cond: NodeId, msg: *const char) {
    flush_err(ctx, dc::STATIC_ASSERTION_FAILED, m, cond, flush_assert_text(msg));
}

pub(module) fn flush_const_err(ctx: *mut void, m: ModuleId, decl: NodeId, msg: *const char) {
    flush_err(ctx, dc::CONST_EVAL_FAILED, m, decl, flush_const_text(msg));
}

fn flush_err(ctx: *mut void, code: u16, m: ModuleId, id: NodeId, msg: String) {
    let p = ctx as *mut loader::Package;
    let mut errs = diag::Errors::new();
    errs.emit_span(code, unsafe (*p).modules[m as usize].ast.get_ref().at_const(id).span, msg);
    errs.finalize(unsafe (*p).modules[m as usize].source.as_str(), unsafe (*p).modules[m as usize].file.as_str());
    errs.log();
    unsafe (*p).ok = false;
}

pub(module) fn report_len_faults(p: &mut loader::Package, fs: &Vector<ig::LenFault>) {
    let mut user = Set::<u64>::new();
    for i in 0..fs.len() {
        if !p.modules[fs.at(i).module as usize].prelude {
            user.insert(fnv(&fs.at(i).msg));
        }
    }
    for i in 0..fs.len() {
        let f = fs.at(i);
        if p.modules[f.module as usize].prelude && user.contains(&fnv(&f.msg)) {
            continue;
        }
        let mut errs = diag::Errors::new();
        errs.emit_span_note(dc::INVALID_INSTANCE_TYPE, f.span, format("{}", f.msg.as_str()));
        if f.inst.node != NODE_NONE {
            let da = p.module_ast_const(f.inst.module);
            let dn = da.at_const(f.inst.node);
            let nm = if dn.kind == NodeKind::NODE_FUNCTION {
                da.ext_name(f.inst.node)
            } else {
                da.ext_name(f.inst.node)
            };
            let ns = da.at_const(nm).as_data.name.text;
            let name = p.modules[f.inst.module as usize].source.as_str().slice(ns.start as usize, ns.end as usize);
            if f.site.end != 0 {
                let sm = &p.modules[f.site_module as usize];
                let site = diag::render_site(&sm.source, &sm.file, f.site.start, f.site.end - f.site.start);
                errs.note(format("in the instantiation of '{}' demanded here\n{}", name, site.as_str()));
            } else {
                errs.note(format("in an instantiation of '{}'", name));
            }
        }
        errs.finalize(&p.modules[f.module as usize].source, &p.modules[f.module as usize].file);
        errs.log();
        p.ok = false;
    }
}

pub(module) const fn attr_bit(k: AttrKind) u64 {
    return 1u64 << k as u64;
}

pub(module) const fn attr_any(a: &Ast, owner: NodeId, mask: u64) bool {
    for i in 0..a.attrs.len() {
        let at = a.attrs.at(i);
        if at.owner == owner && (1u64 << at.kind as u64 & mask) != 0 {
            return true;
        }
    }
    return false;
}

pub(module) const fn lint_reported(p: &loader::Package, m: usize, only_mod: i32) bool {
    if p.lint_set.len() != 0 {
        return p.lint_set[m];
    }
    if only_mod >= 0 {
        return m == only_mod as usize;
    }
    return !p.modules[m].prelude && !in_std_tree(p, m);
}

pub(module) const fn in_std_tree(p: &loader::Package, m: usize) bool {
    let f = p.modules[m].file.as_str();
    if f.starts_with("std/") || f.starts_with("ffi/") || f.starts_with("./std/") || f.starts_with("./ffi/") {
        return true;
    }
    let sr = p.std_root.as_str();
    if sr.len() != 0 && f.len() > sr.len() + 5 && f.starts_with(sr) {
        let rest = f.slice(sr.len() + 1, f.len());
        return rest.starts_with("std/") || rest.starts_with("ffi/");
    }
    return false;
}

pub(module) const fn is_test_item(a: &Ast, fnode: NodeId) bool {
    return attr_any(
        a,
        fnode,
        attr_bit(AttrKind::ATTR_TEST) | attr_bit(AttrKind::ATTR_TEST_INIT) | attr_bit(AttrKind::ATTR_TEST_FREE),
    );
}

pub(module) const fn parse_hex64(s: str) Option<u64> {
    if s.len() == 0 || s.len() > 16 {
        return None;
    }
    let mut v: u64 = 0;
    for j in 0..s.len() {
        let c = s.byte_at(j);
        let d = if c >= b'0' && c <= b'9' {
            c - b'0'
        } else if c >= b'a' && c <= b'f' {
            c - b'a' + 10
        } else {
            return None;
        };
        v = v << 4 | d as u64;
    }
    return Some(v);
}

pub(module) fn refines_target_of(p: &loader::Package, d: DefId) DefId {
    if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || d.module as usize >= p.modules.len() || !p.modules.at(
        d.module as usize,
    ).has_ast {
        return DefId { module: 0, node: NODE_NONE };
    }
    let a = p.module_ast_const(d.module);
    if a.attr_of(d.node, AttrKind::ATTR_REFINES) == null {
        return DefId { module: 0, node: NODE_NONE };
    }
    let av = a.attr_value(d.node, AttrKind::ATTR_REFINES);
    if !av.ok {
        return DefId { module: 0, node: NODE_NONE };
    }
    return DefId { module: (av.v >> 32) as ModuleId, node: (av.v & 0xFFFFFFFFu64) as NodeId };
}

/// Streaming emission callback invoked from a single thread as each output file completes.
/// `kind`: 0 = header or pack member, 1 = C unit, 2 = shared `__sc_fwd.h` for PCH, 3 = native object.
pub(package) struct EmitSink {
    pub(package) ctx: *mut void,
    pub(package) notify: fn(*mut void, str, str, i32, bool) void,
    pub(package) objs: *mut lku::Mem,
}

pub(module) fn stage_ms(on: bool, t0: &mut i64, label: str) {
    if on {
        let t = ticks_ms();
        eprint("{}: {} ms\n", label, t - *t0);
        *t0 = t;
    }
}

pub(package) fn default_gen_root(p: &mut loader::Package) {
    if p.gen_root.len() == 0 {
        let mut g = String::from_str(&p.root_dir);
        g.push_str("/build/");
        g.push_str(p.profile_name());
        g.push_str("/raw");
        p.gen_root = g;
    }
}

pub(module) fn resolve_stage(p: &mut loader::Package, lint: bool) {
    let n = p.modules.len();
    if p.jobs != 1 && n > 1 {
        resolve_all_par(p, lint);
    } else {
        for i in p.root_module as usize..n {
            let ok = resolve_module(p, i, lint && lint_reported(p, i, -1), null);
            p.ok = ok && p.ok;
        }
        gitems::build_serial(p);
    }
    mark_c_shaped(p, p.root_module as usize);
}

fn mark_c_shaped(p: &mut loader::Package, from: usize) {
    let n = p.modules.len();
    let mut work = Vector::<DefId>::new();
    for m in from..n {
        if !p.modules[m].has_ast {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let its = a.at_const(a.root).as_data.program.items;
        for i in 0..its.len {
            let it = a.list(its)[i as usize];
            let k = a.at_const(it).kind;
            if k == NodeKind::NODE_EXTERN_BLOCK {
                let fs = a.at_const(it).as_data.extern_block.items;
                for j in 0..fs.len {
                    c_sig(a, m as ModuleId, a.list(fs)[j as usize], true, &mut work);
                }
            } else if k == NodeKind::NODE_FUNCTION {
                c_sig(a, m as ModuleId, it, false, &mut work);
            }
        }
    }
    c_walk(p, from, &mut work, null);
}

fn c_walk(p: &mut loader::Package, from: usize, work: &mut Vector<DefId>, added: *mut Vector<u64>) {
    let n = p.modules.len();
    while let Some(d) = work.pop() {
        let a = p.module_ast_const(d.module);
        let t = a.at_const(d.node);
        let k = t.kind;
        if k == NodeKind::NODE_POINTER_TYPE || k == NodeKind::NODE_REFERENCE_TYPE || k == NodeKind::NODE_SLICE_TYPE {
            work.push(DefId { module: d.module, node: t.as_data.indirect_type.ty });
        } else if k == NodeKind::NODE_ARRAY_TYPE {
            work.push(DefId { module: d.module, node: t.as_data.array_type.element });
        } else if k == NodeKind::NODE_FUNCTION_TYPE {
            c_types(d.module, a, t.as_data.function_type.params, work);
            c_types(d.module, a, t.as_data.function_type.returns, work);
        } else if k == NodeKind::NODE_TUPLE_TYPE {
            c_types(d.module, a, t.as_data.array_literal.elements, work);
        } else if k == NodeKind::NODE_TYPE_PATH {
            c_types(d.module, a, t.as_data.type_path.args, work);
            let mut r = a.resolution_def(d.node);
            if r.node == NODE_NONE {
                continue;
            }
            if r.module as usize >= n || !p.modules[r.module as usize].has_ast {
                r.module = d.module;
            }
            let ra = p.module_ast_const(r.module);
            if ra.at_const(r.node).kind == NodeKind::NODE_TYPE_ALIAS {
                work.push(DefId { module: r.module, node: ra.at_const(r.node).as_data.type_alias.ty });
                continue;
            }
            c_decl(p, from, r, work, added);
        }
    }
}

fn mark_c_reads(p: &mut loader::Package) bool {
    let mut keys = replace(&mut p.c_reads, Vector::<u64>::new());
    keys.sort_stable_in_place();
    let from = p.root_module as usize;
    let mut work = Vector::<DefId>::new();
    let mut added = Vector::<u64>::new();
    for k in 0..keys.len() {
        c_decl(
            p,
            from,
            DefId { module: (keys[k] >> 32) as ModuleId, node: (keys[k] & 0xFFFFFFFFu64) as NodeId },
            &mut work,
            &mut added,
        );
        c_walk(p, from, &mut work, &mut added);
    }
    let e = p.cir as *const iri::Interp;
    if e == null {
        return true;
    }
    let mut ok = true;
    for k in 0..added.len() {
        let m = (added[k] >> 32) as usize;
        let a = p.modules[m].ast.get_ref();
        let d = a.at_const((added[k] & 0xFFFFFFFFu64) as NodeId);
        let sv = unsafe &(*e).lsvc;
        let used = sv.resized.contains(&added[k]) || sv.moved.contains(&added[k]) && (sv.offsets.contains(&added[k]) || d.kind == NodeKind::NODE_ENUM);
        if !used {
            continue;
        }
        let nm = a.at_const(a.ext((added[k] & 0xFFFFFFFFu64) as NodeId).aggregate.name);
        let name = p.modules[m].source.as_str().slice(
            nm.as_data.name.text.start as usize,
            nm.as_data.name.text.end as usize,
        );
        let msg = if d.kind == NodeKind::NODE_ENUM {
            format(
                "'{}' reaches C through a pointer argument, so its payloads keep their declared order, but a compile-time evaluation already used their reordered layout",
                name,
            )
        } else {
            format(
                "'{}' reaches C through a pointer argument, so its fields keep their declared order, but a compile-time evaluation already used its reordered layout: tag it '@ordered'",
                name,
            )
        };
        let mut errs = diag::Errors::new();
        errs.emit_span(dc::REACHES_C_UNTYPED_POINTER_TAG_ORDERED, nm.span, msg);
        errs.finalize(&p.modules[m].source, &p.modules[m].file);
        errs.log();
        ok = false;
    }
    return ok;
}

fn c_decl(p: &mut loader::Package, from: usize, r: DefId, work: &mut Vector<DefId>, added: *mut Vector<u64>) {
    let key = r.module as u64 << 32 | r.node as u64;
    let skip = {
        let ra0 = p.module_ast_const(r.module);
        let rk = ra0.at_const(r.node).kind;
        rk != NodeKind::NODE_STRUCT && rk != NodeKind::NODE_ENUM || r.module as usize < from || p.c_shaped.contains(
            &key,
        ) || added != null && rk == NodeKind::NODE_ENUM && !ra0.enum_has_payload(r.node)
    };
    if skip {
        return;
    }
    p.c_shaped.insert(key);
    if added != null {
        unsafe (*added).push(key);
    }
    let ra = p.module_ast_const(r.module);
    let agg = ra.ext_agg(r.node);
    for i in 0..agg.members.len {
        let mid = ra.list(agg.members)[i as usize];
        let mk = ra.at_const(mid).kind;
        if mk == NodeKind::NODE_FIELD {
            work.push(DefId { module: r.module, node: ra.at_const(mid).as_data.field.ty });
        } else if mk == NodeKind::NODE_VARIANT {
            let pl = ra.at_const(mid).as_data.variant.payload;
            for j in 0..pl.len {
                let pid = ra.list(pl)[j as usize];
                work.push(
                    DefId {
                        module: r.module,
                        node: if ra.at_const(pid).kind == NodeKind::NODE_FIELD {
                            ra.at_const(pid).as_data.field.ty
                        } else {
                            pid
                        },
                    },
                );
            }
        } else if agg.is_tuple {
            work.push(DefId { module: r.module, node: mid });
        }
    }
}

fn c_sig(a: &Ast, m: ModuleId, f: NodeId, ext: bool, work: &mut Vector<DefId>) {
    if a.at_const(f).kind != NodeKind::NODE_FUNCTION || !ext && a.attr_of(f, AttrKind::ATTR_EXPORT) == null {
        return;
    }
    let fd = a.ext(f).function;
    for i in 0..fd.params.len {
        let pid = a.list(fd.params)[i as usize];
        if a.at_const(pid).kind == NodeKind::NODE_PARAMETER {
            work.push(DefId { module: m, node: a.at_const(pid).as_data.parameter.ty });
        }
    }
    c_types(m, a, fd.returns, work);
}

fn c_types(m: ModuleId, a: &Ast, list: NodeList, work: &mut Vector<DefId>) {
    for i in 0..list.len {
        work.push(DefId { module: m, node: a.list(list)[i as usize] });
    }
}

// Modules whose source changes can alter proof obligations or proof-key hashing for identical Core IR.
pub(module) const fn is_prover_module(path: str) bool {
    return path.starts_with("prove::") || path == "ir::core" || path == "ir::chash" || path == "ir::contracts" || path == "ir::facts" || path == "ir::capture" || path == "ir::layout" || path == "ir::recursion" || path == "ir::interp" || path.starts_with(
        "ir::interp::",
    ) || path == "ir::inline" || path == "ir::tailcall" || path == "target::table";
}

pub(module) fn has_ct_attr(p: &loader::Package) bool {
    for m in 0..p.modules.len() {
        if !p.modules.at(m).has_ast {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        for i in 0..a.attrs.len() {
            if a.attrs.at(i).kind == AttrKind::ATTR_CONSTANT_TIME as u8 {
                return true;
            }
        }
    }
    return false;
}

pub(module) fn dit_byte(p: &loader::Package, has_ct: bool) bool {
    let d = switch tgt::target_of(p.build_target, p.arch) {
        Some(r) => r.dit,
        None => tgt::DIT_NONE,
    };
    return d == tgt::DIT_HWCAP && (lct::loaded(p) || has_ct);
}
