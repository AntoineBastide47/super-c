// Whole-package compiler pipeline driver (`run_package`, `lint_package`, `check_package`,
// `analyze_package_hotspot`, `prelude_stage`). Orchestrates platform filtering, policy audits,
// parallel resolve/typecheck/borrowck, contract proving, always-panics checks, demand-driven
// C/LIR emission, per-TU and proof caching, native codegen, and output publication with
// deterministic `--jobs=1` == `--jobs=N` output.
import link::util as lku;
import atomic;
import stdio;
import stdlib;
import std::platform::clock;
import std::platform::fs;
import std::platform::batch_fs as bfs;
import std::platform::process;
import graph::items as gitems;
import driver::stats as bst;
import driver::audit as audit;
import driver::hotspot as hotspot;
import driver::inspect as inspect;
import driver::lint_conc as lconc;
import driver::lint_doc as ldoc;
import driver::lint_unsafe as lunsafe;
import lexer::lexer as lex;
import lexer::token as tok;
import ast::ast as *;
import ast::parser as par_ast;
import ast::facts as facts;
import module::loader as loader;
import resolver::resolver as resolver;
import hir::lower as hirl;
import target::table as tgt;
import typechecker::typechecker as tc;
import typechecker::gen_struct as gs;
import typechecker::render as rnd;
import borrowck::borrowck as bck;
import borrowck::flow_ir as bfi;
import sc_runtime;
import std::parallel::runtime as prt;
import std::parallel::sync as psync;
import std::parallel::atomics as atm;
import ir::core as irc;
import ir::chash as irch;
import ir::contracts as ir_ct;
import ir::lower as irl;
import ir::print as irp;
import ir::verify as irv;
import ir::drops as ird;
import ir::tailcall as irt;
import prove::prove as prv;
import lir::ct as lct;
import ir::bce as bce;
import ir::capture as cap;
import ir::h2s as ir_h2s;
import ir::inline as inl;
import ir::interp as iri;
import ir::recursion as recur;
import ir::layout as lay;
import ir::cpu_features as cf;
import emit::cemit as cbe;
import lir::lower as lw;
import lir::ir as lir_ir;
import lir::config as lcfg;
import lir::chash as ch;
import lir::print as lprint;
import lir::parse as lparse;
import lir::opt as lopt;
import lir::run as lrun;
import lir::inline as il;
import lir::loops as lu;
import lir::hold as lhold;
import lir::ocache as oc;
import codegen::reggraph as rgraph;
import utils::opt_report as optr;
import utils::layout_report as layrep;
import utils::wasm_dts as wdts;
import target::native as nat;
import codegen::place as cpl;
import bindgen::bindgen as bg;
import bindgen::ctarget as ct;
import build_system::manifest as bman;
import build_system::objcache as ocache;
import emit::cflow as cfl;
import emit::probe as prb;
import emit::mangle as mbe;
import emit::simd_plan as sp;
import emit::tu as tbe;
import graph::instances as ig;
import borrowck::move_paths as bmp;
import borrowck::facts as bfx;
import borrowck::dataflow as bdf;
import utils::errors as diag;
import driver::tuc as tuc;
import driver::taskctl as tctl;
import driver::sched as sch;
import driver::prelude_image as pimg;
import driver::ws_image as wsim;
import driver::util as *;

import driver::extc as *;
import driver::test as *;
import utils::diag_codes as dc;
import utils::par as par;
import build_system::ext as ext;

extern "C" {
    fn memchr(s: *const void, c: i32, n: usize) *mut void;
}

const DEMAND_CAP: usize = 200000;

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
    fn fill(self: &mut Self, p: &loader::Package, am: ModuleId, t: TypeId) {
        if t == TYPE_NONE || (t & TYPE_PROV) != 0 || self.state[t as usize] != TM_UNSET {
            return;
        }
        let r0 = t as usize * self.w;
        mark_type_modules(p, am, t, self.rows.as_mut_slice()[r0..r0 + self.w]);
        self.state.set(t as usize, pick(ast_type_mentions_builtin(p, am, t), TM_CORE, TM_SET));
    }

    fn mark(self: &Self, p: &loader::Package, am: ModuleId, t: TypeId, core: bool, row: []mut u64) {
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

fn module_has_asm(p: &loader::Package, m: usize) bool {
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

fn module_is_open(p: &loader::Package, m: usize, has_asm: bool) bool {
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

fn module_asm(p: &loader::Package, m: usize) String {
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

fn compute_emit_live(p: &loader::Package) Vector<bool> {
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

const fn emit_owner(p: &loader::Package, m: ModuleId) ModuleId {
    return pick(p.modules[m as usize].backend, p.core_module, m);
}

const fn module_emits(p: &loader::Package, live: *const bool, m: usize) bool {
    return p.modules[m].has_ast && !(live != null && (p.modules[m].prelude || p.prelude_dep(m)) && !unsafe live[m]) && !p.modules[m].backend;
}

fn resolve_module(p: &mut loader::Package, i: usize, lint: bool, fixes: *mut Vector<diag::LintFix>) bool {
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

fn resolve_lint_par(p: &mut loader::Package, want: &Vector<bool>) {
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

fn take_errs(e: &mut diag::Errors) Option<Box<diag::Errors>> {
    if e.errors.len() == 0 && e.warns.len() == 0 && e.fixes.len() == 0 {
        return None;
    }
    return Some(Box::new(replace(e, diag::Errors::new())));
}

fn append_errs(dst: &mut diag::Errors, slot: &mut Option<Box<diag::Errors>>) {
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

fn typecheck_stage(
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

fn check_package_wide(p: &mut loader::Package, n: usize) {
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

fn lint_feature_unsafe(p: &mut loader::Package, only_mod: i32, fixes: *mut Vector<diag::LintFix>) {
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast || !lint_reported(p, m, only_mod) {
            continue;
        }
        let mut errs = diag::Errors::new();
        feature_lints(p, m, &mut errs);
        lint_flush(p, m, &mut errs, fixes);
    }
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

fn set_stage_locks(p: &mut loader::Package, on: bool) {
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
fn facts_snapshot(p: &loader::Package, out: &mut Vector<facts::FactsWatermark>) {
    if stdlib::getenv("SC_FACTS_CHECK") == null {
        return;
    }
    for i in 0..p.modules.len() {
        out.push(facts::watermark(p.modules[i].ast.get_ref()));
    }
}

fn facts_verify(p: &loader::Package, wms: &Vector<facts::FactsWatermark>, stage: str) u32 {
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

static mut CORE_IR_BODIES: u64 = 0;

fn core_ir_report() {
    if stdlib::getenv("SC_CORE_IR") != null {
        eprint("core-ir check: {} bodies re-verified\n", unsafe atomic::load_u64(&CORE_IR_BODIES, 0));
    }
}

fn layout_pass(p: &mut loader::Package) {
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
struct SeedAcc {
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
    const fn new(ch: TuBufs) SeedAcc {
        return SeedAcc { ch: ch };
    }

    fn take_envs(self: &mut Self, o: &mut SeedAcc, a: usize, b: usize) {
        for k in a..b {
            self.env_names.push(o.env_names[k]);
            self.env_bodies.push(replace(o.env_bodies.index_mut(k), String::new()));
            self.env_own.push(o.env_own[k]);
        }
    }

    fn chunk(self: &mut Self, key: u64, own: ModuleId, text: &String, rec: bool, evs: &mut Vector<mbe::RecEv>) {
        cbe::proto_of(text.as_str(), &mut self.protos);
        self.ch.add(key, own, text);
        if rec {
            let mut ev = mbe::RecEv::blank(mbe::RK_CHUNK);
            ev.a = self.ch.last_off() as u32;
            ev.b = self.ch.last_end() as u32;
            evs.push(ev);
        }
    }

    fn absorb_seed(self: &mut Self, o: &mut SeedAcc, m: usize) {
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
        let mut o = CemitOut { pr: prb::Probe::new(false, false), lir: None, tuc: None };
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

fn body_uses_static_c(p: &loader::Package, b: &irc::CoreBody) bool {
    let ma = p.module_ast_const(b.module);
    for i in 0..b.locals_len() {
        let l = b.local(i as u32);
        if l.storage == irc::LS_STATIC_REF && l.item.node != NODE_NONE && p.module_ast_const(l.item.module).attr_of(
            l.item.node,
            AttrKind::ATTR_THREAD_LOCAL,
        ) != null {
            return true;
        }
        if l.ty != TYPE_NONE {
            let y = *ma.type_at(l.ty);
            if y.is_vec() || y.dyn_owns() {
                return true;
            }
        }
    }
    for i in 0..b.stmts_len() {
        let s = b.stmt(i as u32);
        if s.kind == irc::ST_ASSIGN {
            let rv = b.rvalue(s.rvalue);
            if rv.kind == irc::RV_SIMD || rv.kind == irc::RV_INTRINSIC && (rv.c == irc::IN_BOUNDS && rv.item.node == irc::CHECK_LANES || rv.c == irc::IN_BOUNDS_GROUP && rv.item.node == irc::CHECK_VEC) {
                return true;
            }
            if rv.kind == irc::RV_BINARY && (rv.c == TokenType::EqualEqual as u8 || rv.c == TokenType::BangEqual as u8) && rv.a < b.operands_len() as u32 {
                let ot = b.operand(rv.a).ty;
                if ot != TYPE_NONE {
                    let oy = *ma.type_at(ot);
                    if oy.kind == TypeKind::TYPE_STRUCT && p.is_prelude_item(
                        DefId { module: oy.module, node: oy.as_data.decl },
                        "str",
                    ) {
                        return true;
                    }
                }
            }
        }
    }
    for i in 0..b.blocks_len() {
        let t = b.block(i as u32).term;
        if t.kind == irc::TM_ASSERT && t.args_len == 4 {
            return true;
        }
        if t.kind == irc::TM_CALL && t.callee.node != NODE_NONE && p.module_ast_const(t.callee.module).attr_of(
            t.callee.node,
            AttrKind::ATTR_BLOCKING,
        ) != null {
            return true;
        }
    }
    return false;
}

fn cemit_fn_attrs(
    p: &loader::Package,
    m: ModuleId,
    nid: NodeId,
    b: &irc::CoreBody,
    fs: cf::CpuFeatureSet,
    out: &mut String,
) {
    let a = p.module_ast_const(m);
    let naked = (a.unsafe_claims(nid) & UNSAFE_NAKED) != 0;
    let mut always = false;
    let mut inl = false;
    let mut noinl = naked;
    let mut cold = false;
    let mut used = false;
    let mut unused = false;
    let mut sec = tok::Span { start: 0, end: 0 };
    for k in 0..a.attrs.len() {
        if a.attrs.at(k).owner != nid {
            continue;
        }
        let kd = a.attrs.at(k).kind;
        if kd == AttrKind::ATTR_ALWAYS_INLINE as u8 {
            always = true;
        } else if kd == AttrKind::ATTR_INLINE as u8 {
            inl = true;
        } else if kd == AttrKind::ATTR_NOINLINE as u8 {
            noinl = true;
        } else if kd == AttrKind::ATTR_COLD as u8 {
            cold = true;
        } else if kd == AttrKind::ATTR_USED as u8 {
            used = true;
        } else if kd == AttrKind::ATTR_UNUSED as u8 {
            unused = true;
        } else if kd == AttrKind::ATTR_UNSAFE as u8 && (a.attrs.at(k).arg & UNSAFE_LINK_SECTION) != 0 {
            sec = a.attrs.at(k).str_span;
            used = true;
        }
    }
    if (inl || always) && body_uses_static_c(p, b) {
        inl = false;
        always = false;
    }
    if inl || always {
        out.push_str("inline ");
    }
    let mut g = String::new();
    if naked {
        g.push_str("naked");
    }
    if always {
        g.push_str("always_inline");
    }
    if noinl {
        if g.len() != 0 {
            g.push_str(", ");
        }
        g.push_str("noinline");
    }
    if cold {
        if g.len() != 0 {
            g.push_str(", ");
        }
        if noinl || always {
            g.push_str("cold");
        } else {
            g.push_str("cold, noinline");
        }
    }
    if used {
        if g.len() != 0 {
            g.push_str(", ");
        }
        g.push_str("used");
    }
    if unused {
        if g.len() != 0 {
            g.push_str(", ");
        }
        g.push_str("unused");
    }
    if sec.end > sec.start {
        if g.len() != 0 {
            g.push_str(", ");
        }
        g.push_str("section(\"");
        g.push_str(p.modules.at(m as usize).source.as_str().slice(sec.start as usize, sec.end as usize));
        g.push_str("\")");
    }
    let mut ta = String::new();
    cf::push_target_attr(fs, p.features, p.build_target, &mut ta);
    if ta.len() != 0 {
        if g.len() != 0 {
            g.push_str(", ");
        }
        g.push_string(&ta);
    }
    if g.len() != 0 {
        out.push_str("__attribute__((");
        out.push_string(&g);
        out.push_str(")) ");
    }
}

fn cemit_ty_disp(p: &loader::Package, m: ModuleId, t: TypeId, out: &mut String) {
    let a = p.module_ast_const(m);
    let y = *a.type_at(t);
    let mut dm = y.module;
    let mut dn = NODE_NONE;
    let mut it = TyInstance {};
    if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
        dn = y.as_data.decl;
    } else if a.targs_of(t, &mut it) {
        dm = it.module;
        dn = it.decl;
    } else if y.kind == TypeKind::TYPE_BUILTIN {
        out.push_str(bt_name(y.builtin()));
        return;
    } else if y.kind == TypeKind::TYPE_CONST {
        out.format_into("{}", y.cval());
        return;
    }
    if dn == NODE_NONE {
        out.push_str("?");
        return;
    }
    let da = p.module_ast_const(dm);
    let nm = if da.at_const(dn).kind == NodeKind::NODE_TYPE_ALIAS {
        da.at_const(dn).as_data.type_alias.name
    } else {
        da.ext_name(dn)
    };
    let ns = da.at_const(nm).as_data.name.text;
    out.push_str(p.modules[dm as usize].source.as_str().slice(ns.start as usize, ns.end as usize));
    for i in 0..it.n {
        out.push_str(pick(i == 0, "<", ", "));
        cemit_ty_disp(p, m, it.args[i as usize], out);
    }
    if it.n != 0 {
        out.push_str(">");
    }
}

fn inst_where(
    p: &loader::Package,
    pmod: ModuleId,
    prm: &Array<NodeId, 8>,
    ams: &Array<ModuleId, 8>,
    ats: &Array<TypeId, 8>,
    np: u8,
) String {
    let mut tn = String::from_str("in the instantiation where ");
    let pa = p.module_ast_const(pmod);
    let psrc = p.modules[pmod as usize].source.as_str();
    let mut names = Array::<u64, 8> {};
    let mut nn: usize = 0;
    for k in 0..np {
        let pn = pa.at_const(prm[k as usize]);
        let gn = if pn.kind == NodeKind::NODE_GENERIC_PARAM {
            let gs = pa.at_const(pa.ext_name(prm[k as usize])).as_data.name.text;
            psrc.slice(gs.start as usize, gs.end as usize)
        } else {
            "Self"
        };
        let mut seen = false;
        for j in 0..nn {
            seen = seen || names[j] == fnv(gn);
        }
        if seen {
            continue;
        }
        names[nn] = fnv(gn);
        nn += 1;
        if nn != 1 {
            tn.push_str(", ");
        }
        tn.push_str(gn);
        tn.push_str(" = ");
        cemit_ty_disp(p, ams[k as usize], ats[k as usize], &mut tn);
    }
    return tn;
}

fn cemit_inst_error(p: &mut loader::Package, d: DefId, subs: &Vector<mbe::MSub>, lw: &irl::Lowerer) {
    if lw.user_err == NODE_NONE {
        return;
    }
    let a = p.module_ast_const(d.module);
    let mut prm = Array::<NodeId, 8> {};
    let mut ams = Array::<ModuleId, 8> {};
    let mut ats = Array::<TypeId, 8> {};
    let mut np: u8 = 0;
    for k in 0..subs.len() {
        let sb = *subs.at(k);
        if sb.pm == d.module && np < 8 {
            prm[np as usize] = sb.pnode;
            ams[np as usize] = sb.am;
            ats[np as usize] = sb.at;
            np += 1;
        }
    }
    let mut errs = diag::Errors::new();
    errs.emit_span(dc::STATIC_ASSERTION_FAILED, a.at_const(lw.user_err).span, format("{}", lw.user_msg));
    errs.note(inst_where(p, d.module, &prm, &ams, &ats, np));
    errs.finalize(&p.modules[d.module as usize].source, &p.modules[d.module as usize].file);
    errs.log();
    p.ok = false;
}

fn cemit_inst_asserts(
    p: &mut loader::Package,
    mg: *mut mbe::Mangler,
    d_def: DefId,
    subs: &Vector<mbe::MSub>,
    dk: u64,
    seen: &mut Map<u64, u64>,
) {
    let hit = seen.contains_key(&dk);
    if hit || p.cir == null || subs.len() == 0 || unsafe (*(p.cir as *mut iri::Interp)).inst_asserts_failed {
        return;
    }
    let a = p.module_ast_const(d_def.module);
    if a.at_const(d_def.node).kind != NodeKind::NODE_FUNCTION {
        return;
    }
    let cev = unsafe &mut *(p.cir as *mut iri::Interp);
    let ia = &mut cev.sa_list;
    let ia_built = &mut cev.sa_built;
    if ia_built.len() == 0 {
        ia.resize_default(p.modules.len());
        ia_built.resize_default(p.modules.len());
    }
    let dm = d_def.module as usize;
    if !*ia_built.at(dm) {
        ia_built.set(dm, true);
        let lst = ia.index_mut(dm);
        for k0 in 0..a.nnodes() {
            let nid0 = a.nth_id(k0);
            if a.at_const(nid0).kind == NodeKind::NODE_STATIC_ASSERT {
                lst.push(nid0);
            }
        }
    }
    if ia.at(dm).len() == 0 {
        seen.insert(dk, 1);
        return;
    }
    let fsp = a.at_const(d_def.node).span;
    let mut held = false;
    for ni in 0..ia.at(dm).len() {
        let sp = a.at_const(*ia.at(dm).at(ni)).span;
        held = held || sp.start >= fsp.start && sp.end <= fsp.end;
    }
    if !held {
        seen.insert(dk, 1);
        return;
    }
    let pmod = d_def.module;
    let mut prm = Array::<NodeId, 8> {};
    let mut ams = Array::<ModuleId, 8> {};
    let mut ats = Array::<TypeId, 8> {};
    let mut np: u8 = 0;
    let mut saved = Vector::<mbe::MSub>::new();
    if mg != null {
        let mgr = unsafe &mut *mg;
        saved = mbe::subs_copy(&mgr.subs);
        mgr.clear_subs();
        for k in 0..subs.len() {
            mgr.push_msub(*subs.at(k));
        }
    }
    for k in 0..subs.len() {
        let sb = *subs.at(k);
        let mut inner = true;
        for j in k + 1..subs.len() {
            inner = inner && (subs.at(j).pm != sb.pm || subs.at(j).pnode != sb.pnode);
        }
        if sb.pm != pmod || !inner || np >= 8 {
            continue;
        }
        let mut at = sb.at;
        if mg != null && !unsafe (*mg).ground_l(sb.am, sb.at, sb.am, sb.lim as usize, &mut at, 0) {
            continue;
        }
        prm[np as usize] = sb.pnode;
        ams[np as usize] = sb.am;
        ats[np as usize] = at;
        np += 1;
    }
    if mg != null {
        let mgr = unsafe &mut *mg;
        mgr.clear_subs();
        for k in 0..saved.len() {
            mgr.push_msub(*saved.at(k));
        }
    }
    let mut ek = skey_mix(0, d_def.module as u64 << 32 | d_def.node as u64);
    for k in 0..np as usize {
        ek = skey_mix(skey_mix(ek, prm[k]), ams[k] as u64 << 32 | ats[k] as u64);
    }
    if cev.sa_done.contains(&ek) {
        seen.insert(dk, 1);
        return;
    }
    let src = p.modules[d_def.module as usize].source.as_str();
    let mut decided = true;
    let mut failed = false;
    let n_sa = cev.sa_list.at(dm).len();
    for ni in 0..n_sa {
        let nid = *cev.sa_list.at(dm).at(ni);
        let n = a.at_const(nid);
        if n.span.start < fsp.start || n.span.end > fsp.end {
            continue;
        }
        let bd = n.as_binary();
        let cv = cev.eval_typed(d_def.module, bd.left, pmod, &prm[0], &ams[0], &ats[0], np);
        if cv.kind != iri::IV_INT && cv.kind != iri::IV_BOOL {
            decided = false;
            continue;
        }
        if cv.i != 0 {
            continue;
        }
        let mut msg = "static assertion failed";
        if bd.right != NODE_NONE {
            let rsp = a.at_const(bd.right).as_data.literal.raw;
            if rsp.end > rsp.start + 2 {
                msg = diag::span_str(src, rsp.start + 1, rsp.end - 1);
            }
        }
        let mut errs = diag::Errors::new();
        errs.emit_span(dc::STATIC_ASSERTION_FAILED, n.span, format("static assertion failed: {}", msg));
        if np > 0 {
            errs.note(inst_where(p, pmod, &prm, &ams, &ats, np));
        }
        errs.finalize(src, &p.modules[d_def.module as usize].file);
        errs.log();
        failed = true;
    }
    if failed {
        p.ok = false;
    }
    if decided {
        seen.insert(dk, 1);
        cev.sa_done.insert(ek);
    }
}

fn flush_inst_asserts(p: &mut loader::Package) {
    if p.cir == null {
        return;
    }
    let cev = unsafe &mut *(p.cir as *mut iri::Interp);
    if cev.inst_asserts.len() == 0 {
        return;
    }
    let recs = replace(&mut cev.inst_asserts, Vector::<iri::InstAssert>::new());
    let mut seen = Map::<u64, u64>::new();
    let mut subs = Vector::<mbe::MSub>::new();
    for i in 0..recs.len() {
        let r = recs.at(i);
        subs.clear();
        let mut dk = skey_mix(0, r.f.module as u64 << 32 | r.f.node as u64);
        for k in 0..r.np {
            let at = r.ats[k as usize];
            subs.push(mbe::MSub { pnode: r.prm[k as usize], at: at, lim: 0, pm: r.f.module, am: r.ams[k as usize] });
            dk = skey_mix(dk, r.ams[k as usize] as u64 << 32 | at as u64);
        }
        cemit_inst_asserts(p, null, r.f, &subs, dk, &mut seen);
    }
}

fn graph_inst_asserts(p: &mut loader::Package, g: &mut ig::InstGraph) u64 {
    let cev = p.cir as *mut iri::Interp;
    if cev == null {
        return 0;
    }
    let mut n: u64 = 0;
    let ok0 = p.ok;
    p.ok = true;
    let mut seen = Map::<u64, u64>::new();
    let mut subs = Vector::<mbe::MSub>::new();
    let mut prm = Vector::<NodeId>::new();
    let mut tys = Vector::<TypeId>::new();
    for id in 0..g.recs.len() {
        prm.clear();
        tys.clear();
        if !g.assert_binds(id as u32, &mut prm, &mut tys) {
            continue;
        }
        let f = g.recs.at(id).def;
        subs.clear();
        let mut dk = skey_mix(0, f.module as u64 << 32 | f.node as u64);
        for k in 0..prm.len() {
            subs.push(mbe::MSub { pnode: prm[k], at: tys[k], lim: 0, pm: f.module, am: f.module });
            dk = skey_mix(dk, tys[k]);
        }
        cemit_inst_asserts(p, null, f, &subs, dk, &mut seen);
        n += 1;
    }
    unsafe (*cev).inst_asserts_failed = !p.ok;
    p.ok = ok0 && p.ok;
    return n;
}

fn struct_def_names(text: str, out: &mut Set<u64>) {
    let n = text.len();
    let mut i: usize = 0;
    while i + 7 <= n {
        if text.byte_at(i) == b's' && text.slice(i, i + 7) == "struct " {
            let mut j = i + 7;
            let s0 = j;
            while j < n {
                let c = text.byte_at(j);
                let idc = c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' || c == b'_';
                if !idc {
                    break;
                }
                j += 1;
            }
            if j > s0 && j + 2 <= n && text.byte_at(j) == b' ' && text.byte_at(j + 1) == b'{' {
                out.insert(fnv(text.slice(s0, j)));
            }
            i = j;
        } else {
            i += 1;
        }
    }
}

const fn struct_def_hit(defined: &Set<u64>, nm: str) bool {
    return defined.contains(&fnv(nm));
}

// CSR index mapping each module to its packed generic instantiation record keys in `rec`.
struct InstRecs {
    pub(package) off: Vector<u32>,
    pub(package) rec: Vector<u64>,
}

fn inst_recs(p: &loader::Package) InstRecs {
    let n = p.modules.len();
    let mut r = InstRecs { off: Vector::<u32>::new(), rec: Vector::<u64>::new() };
    r.off.resize_default(n + 1);
    for pass in 0..2 {
        for om in 0..n {
            if !p.modules[om].has_ast {
                continue;
            }
            let a = p.modules[om].ast.get_ref();
            for ii in 0..a.ninstances() {
                let d = a.used_instance(ii).module as usize;
                if d != om && (a.gt.p == null || (a.used_inst[ii] & TYPE_PROV) != 0) {
                    continue;
                }
                if pass == 0 {
                    r.off.set(d, r.off[d] + 1);
                } else {
                    r.off.set(d, r.off[d] - 1);
                    r.rec.set(r.off[d] as usize, om as u64 << 32 | ii as u64);
                }
            }
        }
        if pass == 0 {
            for d in 1..n + 1 {
                r.off.set(d, r.off[d] + r.off[d - 1]);
            }
            r.rec.resize_default(r.off[n] as usize);
        }
    }
    return r;
}

fn cemit_layout_asserts(
    p: &mut loader::Package,
    cem: &mut cbe::CEmit,
    m: ModuleId,
    recs: &InstRecs,
    defined: &Set<u64>,
    ds: &DefSet,
    lay: &mut Vector<String>,
    out: &mut String,
) {
    let mut svc = lay::Svc::new(p);
    let mut decls = Vector::<NodeId>::new();
    let mut exts = Vector::<NodeId>::new();
    {
        let a = p.module_ast_const(m);
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let nid = a.list(items)[i as usize];
            let nk = a.at_const(nid).kind;
            if nk == NodeKind::NODE_EXTERN_BLOCK {
                let inner = a.at_const(nid).as_data.extern_block.items;
                for j in 0..inner.len {
                    let iid = a.list(inner)[j as usize];
                    if a.at_const(iid).kind == NodeKind::NODE_ENUM {
                        decls.push(iid);
                        exts.push(iid);
                    }
                }
                continue;
            }
            if nk != NodeKind::NODE_STRUCT && nk != NodeKind::NODE_ENUM {
                continue;
            }
            if a.ext(nid).aggregate.generics.len != 0 {
                continue;
            }
            if nk == NodeKind::NODE_ENUM && !a.enum_has_payload(nid) {
                continue;
            }
            decls.push(nid);
        }
    }
    let mut any = false;
    for i in 0..decls.len() {
        let nid = decls[i];
        let nk = p.module_ast_const(m).at_const(nid).kind;
        let tkind = pick(nk == NodeKind::NODE_ENUM, TypeKind::TYPE_ENUM, TypeKind::TYPE_STRUCT);
        let t = p.modules[m as usize].ast.get_mut().intern_type(
            Ty { kind: tkind, module: m, as_data: TyAs { decl: nid } },
        );
        let lo = svc.layout(m, t);
        if !lo.ok {
            continue;
        }
        let mut nm = String::new();
        if !cem.mg.ctype(m, t, "", &mut nm) {
            continue;
        }
        let mut is_ext = false;
        for j in 0..exts.len() {
            if exts[j] == nid {
                is_ext = true;
                break;
            }
        }
        if !is_ext {
            if !struct_def_hit(defined, &nm) {
                continue;
            }
        }
        if is_ext {
            push_layout_assert(out, &nm, lo.size, lo.align);
            any = true;
        } else {
            push_layout_assert(lay.index_mut((*ds.idx.get(&nkey(fnv(&nm))).unwrap()) as usize), &nm, lo.size, lo.align);
        }
    }
    {
        let r0 = recs.off[m as usize] as usize;
        let r1 = recs.off[m as usize + 1] as usize;
        let mut tids = Vector::<TypeId>::with_capacity(r1 - r0);
        for k in r0..r1 {
            let it = *p.modules[(recs.rec[k] >> 32) as usize].ast.get_ref().used_instance(
                (recs.rec[k] & 0xFFFFFFFF) as usize,
            );
            tids.push(
                p.modules[m as usize].ast.get_mut().intern_instance(it.module, it.decl, it.args[0..it.n as usize]),
            );
        }
        tids.sort();
        tids.dedup();
        for ii in 0..tids.len() {
            let t = tids[ii];
            let lo = svc.layout(m, t);
            if !lo.ok {
                continue;
            }
            let mut nm = String::new();
            if !cem.mg.ctype(m, t, "", &mut nm) {
                continue;
            }
            if !struct_def_hit(defined, &nm) {
                continue;
            }
            push_layout_assert(lay.index_mut((*ds.idx.get(&nkey(fnv(&nm))).unwrap()) as usize), &nm, lo.size, lo.align);
        }
    }
    if any {
        out.push_str("\n");
    }
    svc.free();
}

fn push_layout_assert(out: &mut String, nm: str, size: u64, align: u64) {
    out.push_str("_Static_assert(sizeof(");
    out.push_str(nm);
    out.push_str(") == ");
    out.push_u64(size);
    out.push_str(" && _Alignof(");
    out.push_str(nm);
    out.push_str(") == ");
    out.push_u64(align);
    out.push_str(", \"super-c layout model mismatch: ");
    out.push_str(nm);
    out.push_str("\");\n");
}

const fn relowered(b: &irc::CoreBody) bool {
    return b.has_reflect || b.has_lists || b.has_zst_cond;
}

fn count_template(b: &irc::CoreBody, pr: &mut prb::Probe) {
    if b.has_reflect || b.has_lists {
        pr.count(prb::C_TPL_REFLECT, 1);
    } else if b.has_zst_cond {
        pr.count(prb::C_TPL_ZST, 1);
    }
}

fn cemit_relower_census(
    p: &loader::Package,
    cem: &cbe::CEmit,
    lws: &Vector<irl::Lowerer>,
    lw_cache: &Map<u64, u64>,
    done: &Map<u64, u64>,
    pr: &mut prb::Probe,
) {
    let n = lws.len();
    let mut base = Vector::<u64>::new();
    let mut hashes = Vector::<u64>::new();
    let mut nrel = Vector::<u64>::new();
    let mut nsame = Vector::<u64>::new();
    let mut nbytes = Vector::<u64>::new();
    let mut ninst = Vector::<u64>::new();
    for i in 0..n {
        let d = lws.at(i).body.owner;
        let b = switch lw_cache.get(&skey_mix(0, d.module as u64 << 32 | d.node as u64)) {
            Some(v) => *v,
            None => i as u64,
        };
        base.push(b);
        hashes.push(0);
        nrel.push(0);
        nsame.push(0);
        nbytes.push(0);
        ninst.push(0);
    }
    for i in 0..n {
        let b = base[i];
        if b == i as u64 || b >= n as u64 {
            continue;
        }
        let txt = irp::print_body(&lws.at(i).body);
        let ts = txt.as_str();
        let h = fnv(ts);
        hashes.set(i, h);
        let mut same = false;
        for j in 0..i {
            if base[j] == b && base[j] != j as u64 && hashes[j] == h {
                same = true;
                break;
            }
        }
        nrel.set(b as usize, nrel[b as usize] + 1);
        if same {
            nsame.set(b as usize, nsame[b as usize] + 1);
        }
        nbytes.set(b as usize, nbytes[b as usize] + lws.at(i).retained_bytes());
    }
    let mut seen = Set::<u64>::new();
    for di in 0..cem.demand.len() {
        let ds = cem.demand.at(di).sym.as_str();
        let dk = fnv(ds);
        if !done.contains_key(&dk) || seen.contains(&dk) {
            continue;
        }
        seen.insert(dk);
        let d = cem.demand.at(di).def;
        let b = switch lw_cache.get(&skey_mix(0, d.module as u64 << 32 | d.node as u64)) {
            Some(v) => *v,
            None => n as u64,
        };
        if b < n as u64 {
            ninst.set(b as usize, ninst[b as usize] + 1);
        }
    }
    for b in 0..n {
        if base[b] != b as u64 {
            continue;
        }
        let body = &lws.at(b).body;
        let reflect = body.has_reflect || body.has_lists;
        if !reflect && !body.has_zst_cond {
            continue;
        }
        pr.count(
            if reflect {
                prb::C_INST_REFLECT
            } else {
                prb::C_INST_ZST
            },
            ninst[b],
        );
        pr.count(
            if reflect {
                prb::C_SAME_REFLECT
            } else {
                prb::C_SAME_ZST
            },
            nsame[b],
        );
        pr.count(
            if reflect {
                prb::C_KEEP_REFLECT
            } else {
                prb::C_KEEP_ZST
            },
            nbytes[b],
        );
        let d = body.owner;
        let a = p.module_ast_const(d.module);
        let src = p.modules.at(d.module as usize).source.as_str();
        let nsp = a.at_const(a.ext_name(d.node)).as_data.name.text;
        eprint(
            "cemit-relower {}::{} ({}): {} instances, {} re-lowerings, {} identical, {} KiB retained\n",
            p.modules.at(d.module as usize).path.as_str(),
            src.slice(nsp.start as usize, nsp.end as usize),
            if reflect {
                "reflection"
            } else {
                "zero-size"
            },
            ninst[b],
            nrel[b],
            nsame[b],
            nbytes[b] >> 10,
        );
    }
}

fn simd_level_fn(p: &loader::Package, out: &mut String) {
    if p.simd_levels.len() == 0 || !p.names_vectors() || !p.levels_plan_vectors() {
        return;
    }
    out.push_str("void sc_cpu_words(uint64_t __out[2]);\n");
    out.format_into(
        "static __attribute__((noinline, cold, unused)) unsigned __sc_simd_lvl_init(void) {{\n  const char *__e = getenv(\"SC_SIMD_LEVEL\");\n  if (__e != 0 && *__e >= '0' && *__e <= '9') {{\n    unsigned __k = (unsigned)(*__e - '0');\n    return __k < {} ? __k : {};\n  }}\n  uint64_t __w[2];\n  sc_cpu_words(__w);\n",
        p.simd_levels.len(),
        p.simd_levels.len(),
    );
    let mut k = p.simd_levels.len();
    while k > 0 {
        let w = p.simd_levels[k - 1].w;
        out.format_into(
            "  if ((__w[0] & {}ULL) == {}ULL && (__w[1] & {}ULL) == {}ULL) return {};\n",
            w[0],
            w[0],
            w[1],
            w[1],
            k,
        );
        k -= 1;
    }
    out.push_str("  return 0;\n}\n");
    out.push_str(
        "static inline __attribute__((unused)) unsigned __sc_simd_lvl(void) {\n  static unsigned char __lv = 0xFF;\n  unsigned __v = __atomic_load_n(&__lv, __ATOMIC_RELAXED);\n  if (__builtin_expect(__v == 0xFF, 0)) {\n    __v = __sc_simd_lvl_init();\n    __atomic_store_n(&__lv, (unsigned char)__v, __ATOMIC_RELAXED);\n  }\n  return __v;\n}\n",
    );
}

fn demand_set(p: &loader::Package, d: &cbe::Demand) cf::CpuFeatureSet {
    if !cf::is_empty(d.fs) {
        return d.fs;
    }
    return p.fn_set(d.def.module, d.def.node);
}

fn cemit_take_body(
    g: &mut ig::InstGraph,
    p: *const loader::Package,
    m: ModuleId,
    nid: NodeId,
    closure: bool,
    lw_out: &mut irl::Lowerer,
    pr: &mut prb::Probe,
) bool {
    let am = pr.start();
    let key = skey_mix(0, m as u64 << 32 | nid as u64);
    let ki = switch g.kept_ix.get(&key) {
        Some(v) => (*v) as i64,
        None => (-2) as i64,
    };
    if ki >= 0 && g.try_claim_kept(ki as usize) {
        lw_out.take_kept_into(g.kept_mut(ki as usize));
        pr.count(prb::C_TAKEN, 1);
        pr.stop(prb::P_ACQUIRE, am);
        return true;
    }
    if !closure {
        let pk = unsafe &*p;
        if pk.inl_store != null {
            if let Some(vb) = (unsafe &*(pk.inl_store as *const inl::InlineStore)).vec_body_ref(
                DefId { module: m, node: nid },
            ) {
                lw_out.body = irc::CoreBody::compact_from(vb);
                pr.count(prb::C_TAKEN, 1);
                pr.stop(prb::P_ACQUIRE, am);
                return true;
            }
        }
    }
    let ok = if closure {
        lw_out.lower_closure_body(nid)
    } else {
        lw_out.lower_fn(nid)
    };
    pr.count(prb::C_LOWERED, 1);
    pr.stop(prb::P_ACQUIRE, am);
    return ok;
}

fn reach_roots(p: &loader::Package, g: &ig::InstGraph, live: *const bool, testing: bool, fns: &mut Vector<DefId>) {
    let mut entry = testing || p.lib_build;
    for m in 0..p.modules.len() {
        if !entry && p.is_root_module(m as ModuleId) && p.modules[m].has_ast {
            let a = p.module_ast_const(m as ModuleId);
            let its = a.at_const(a.root).as_data.program.items;
            for i in 0..its.len {
                let nid = a.list(its)[i as usize];
                entry = entry || a.at_const(nid).kind == NodeKind::NODE_FUNCTION && p.is_entry(m as ModuleId, nid);
            }
        }
    }
    for m in 0..p.modules.len() {
        if !module_emits(p, live, m) {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let proj = p.modules[m].pkg == loader::PKG_PROJECT;
        let lib = p.lib_build && !p.lib_exports_c && proj;
        let all = !entry && proj;
        let its = a.at_const(a.root).as_data.program.items;
        for i in 0..its.len {
            let nid = a.list(its)[i as usize];
            let n = a.at_const(nid);
            if n.kind == NodeKind::NODE_FUNCTION {
                if reach_root(p, a, m as ModuleId, nid, testing, all || lib && vis_exported(a.ext(nid).function.vis)) {
                    fns.push(DefId { module: m as ModuleId, node: nid });
                }
            } else if n.kind == NodeKind::NODE_CONST {
                if !n.as_const_def().is_extern && reach_root(p, a, m as ModuleId, nid, false, false) {
                    fns.push(DefId { module: m as ModuleId, node: nid });
                }
            } else if n.kind == NodeKind::NODE_EXTEND && a.ext(nid).extend_def.generics.len == 0 && !p.is_gen_tmpl_ext(
                m as ModuleId,
                nid,
            ) {
                let ms = a.ext(nid).extend_def.items;
                for j in 0..ms.len {
                    let mid = a.list(ms)[j as usize];
                    let mn = a.at_const(mid);
                    if mn.kind == NodeKind::NODE_FUNCTION && reach_root(
                        p,
                        a,
                        m as ModuleId,
                        mid,
                        testing,
                        all || lib && vis_exported(a.ext(mid).function.vis),
                    ) {
                        fns.push(DefId { module: m as ModuleId, node: mid });
                    }
                }
            }
        }
    }
    let fixed: [(str, str); 3] = [("Global", "alloc"), ("Global", "dealloc"), ("str", "from_cstr")];
    for (ty, name) in fixed {
        let h = p.prelude_lookup(ty, true);
        if h.node != NODE_NONE {
            let md = g.method_named(DefId { module: h.mid, node: h.node }, name);
            if md.node != NODE_NONE {
                fns.push(md);
            }
        }
    }
}

fn reach_root(p: &loader::Package, a: &Ast, m: ModuleId, nid: NodeId, testing: bool, api: bool) bool {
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

fn cemit_tuc_replay(p: &mut loader::Package, cem: &mut cbe::CEmit, m: usize, t: &tuc::Tuc, acc: &mut SeedAcc) i32 {
    let mut rd = t.open(m);
    let mut tab = Vector::<tuc::TtEnt>::new();
    let mut dn = Vector::<NodeId>::new();
    if !rd.read_table(p, t, &mut tab, &mut dn) {
        return 1;
    }
    let mut idc = Map::<u64, u64>::new();
    let nev = rd.r32() as usize;
    let mut ev = mbe::RecEv::blank(0);
    for _i in 0..nev {
        if !rd.read_ev(&mut ev) || !tuc::ev_patch(p, &tab, &dn, &mut idc, &mut ev) {
            return 2;
        }
        if ev.kind == mbe::RK_CHUNK {
            acc.chunk(m as u64, m as ModuleId, &ev.s1, false, &mut cem.mg.rec);
        } else if ev.kind == mbe::RK_ENV {
            acc.env_names.push(ev.h);
            acc.env_bodies.push(ev.s1.clone());
            acc.env_own.push(m as ModuleId);
        } else if ev.kind == mbe::RK_AUX {
            cem.aux_replay(ev.h, ev.a as ModuleId, &ev.s1);
        } else if ev.kind == mbe::RK_EFWD {
            cem.env_fwd.push_str(&ev.s1);
        } else if ev.kind == mbe::RK_EDGE {
            for k in 0..ev.xs.len() {
                cem.mg.mark_used(ev.xs[k] as ModuleId);
            }
        } else if ev.kind == mbe::RK_TNEED {
            let mut k: usize = 0;
            while k + 1 < ev.xs.len() {
                let key = ev.xs[k] as u64 | ev.xs[k + 1] as u64 << 32;
                cem.mg.need_name(key, (key & 1) != 0);
                k += 2;
            }
        } else if ev.kind == mbe::RK_HEDGE {
            cem.hdr_k.push(ev.a as ModuleId);
            cem.hdr_h.push(ev.h);
        } else if ev.kind == mbe::RK_MAIN {
            acc.have_main = true;
            acc.main_mod = m as u64;
            acc.main_argv = ev.a != 0;
        } else if ev.kind == mbe::RK_FNREF {
            cem.mg.fn_ref(ev.a as ModuleId, ev.b);
        } else {
            cem.tuc_replay(&ev);
        }
    }
    if !rd.ok || rd.at != rd.end {
        return 2;
    }
    return 0;
}

fn cemit_seed_module(
    p: &mut loader::Package,
    cem: &mut cbe::CEmit,
    g: &mut ig::InstGraph,
    dow: &mut DropCtx,
    cl_cache: &mut Map<u64, u64>,
    clws: &mut Vector<irl::Lowerer>,
    m: usize,
    testing: bool,
    verbose: bool,
    acc: &mut SeedAcc,
) {
    let a = p.module_ast_const(m as ModuleId);
    let its = a.at_const(a.root).as_data.program.items;
    let mut cands = Vector::<NodeId>::new();
    for i in 0..its.len {
        let nid = a.list(its)[i as usize];
        let n = a.at_const(nid);
        if n.kind == NodeKind::NODE_FUNCTION {
            cands.push(nid);
        } else if n.kind == NodeKind::NODE_EXTEND {
            let ms = a.ext(nid).extend_def.items;
            for j in 0..ms.len {
                let mid2 = a.list(ms)[j as usize];
                if a.at_const(mid2).kind == NodeKind::NODE_FUNCTION {
                    cands.push(mid2);
                }
            }
        }
    }
    for i in 0..cands.len() {
        let nid = cands[i];
        if cem.mg.fn_pred != null && !unsafe (*cem.mg.fn_pred).contains(&(m as u64 << 32 | nid as u64)) {
            continue;
        }
        cemit_seed_fn(p, cem, g, dow, cl_cache, clws, m, nid, testing, verbose, acc);
    }
}

fn seed_emits(p: &loader::Package, cem: &mut cbe::CEmit, m: ModuleId, nid: NodeId, testing: bool) bool {
    let a = p.module_ast_const(m);
    let n = a.at_const(nid);
    if n.kind != NodeKind::NODE_FUNCTION || a.ext(nid).function.is_extern() || a.ext(nid).function.body == NODE_NONE || a.ext(
        nid,
    ).function.is_ghost() {
        return false;
    }
    if a.ext(nid).function.needs_features() && (a.attr_of(nid, AttrKind::ATTR_SIMD_IMPL) != null || !tgt::isa(p.arch).fn_features && !cf::contains(
        p.features,
        p.fn_features(m, nid),
    )) {
        return false;
    }
    return (testing || !is_test_item(a, nid)) && !cem.mg.in_generic_extend(m, nid);
}

// Lower (or reuse borrowck-kept Core IR), elaborate drops, and emit C for one non-generic seed
// function `nid` in module `m`, recording its prototype, body chunk, and nested closure bodies in `acc`.
fn cemit_seed_fn(
    p: &mut loader::Package,
    cem: &mut cbe::CEmit,
    g: &mut ig::InstGraph,
    dow: &mut DropCtx,
    cl_cache: &mut Map<u64, u64>,
    clws: &mut Vector<irl::Lowerer>,
    m: usize,
    nid: NodeId,
    testing: bool,
    verbose: bool,
    acc: &mut SeedAcc,
) {
    let a = p.module_ast_const(m as ModuleId);
    if !seed_emits(p, cem, m as ModuleId, nid, testing) {
        return;
    }
    let mut lw = irl::Lowerer::new(p, m as ModuleId, nid);
    if !cemit_take_body(g, p, m as ModuleId, nid, false, &mut lw, &mut dow.pr) {
        return;
    }
    let own = cem.mg.fn_pred == null || unsafe (*cem.mg.fn_pred).contains(&(m as u64 << 32 | nid as u64));
    if lw.body.is_generic {
        return;
    }
    dow.apply_drops(&mut lw);
    if !dow.inl.off && inl::holds_vector(&lw.body, p) {
        let mut sites = Vector::<BoundSite>::new();
        bind_calls(cem, dow, &mut lw, &mut sites, false);
    }
    let mut sym = String::new();
    let sm9 = cem.pr.start();
    let tgt = cem.mg.method_target(m as ModuleId, nid);
    let sym_ok9 = cem.mg.fn_sym(m as ModuleId, nid, tgt, &mut sym);
    cem.pr.stop(prb::P_SYM, sm9);
    if !sym_ok9 {
        return;
    }
    if sym.as_str() == "assert" || sym.as_str() == "assert_eq" || sym.as_str() == "assert_ne" || sym.as_str() == "assert_no_alloc" || sym.as_str() == "assert_allocs" {
        return;
    }
    cem.out.clear();
    let is_main = sym.as_str() == "main";
    if is_main {
        sym.truncate(0);
        sym.push_str("__sc_user_main");
    }
    let mut gfs = Vector::<String>::new();
    let mut gts = Vector::<TypeId>::new();
    let mut gns = Vector::<NodeId>::new();
    let is_glue = cemit_free_glue_fields(p, cem, m as ModuleId, nid, tgt, &mut gfs, &mut gts, &mut gns);
    if is_glue {
        sym.push_str("__fb");
    }
    cem.noret = a.attr_of(nid, AttrKind::ATTR_NORETURN) != null;
    cem.fn_attrs.truncate(0);
    cem.fs = p.fn_set(m as ModuleId, nid);
    if cem.spells(m as ModuleId) {
        cemit_fn_attrs(p, m as ModuleId, nid, &lw.body, cem.fs, &mut cem.fn_attrs);
    }
    if cem.emit_fn(&lw.body, &sym) {
        acc.seeds += 1;
        if is_main {
            acc.have_main = true;
            acc.main_mod = m as u64;
            acc.main_argv = a.ext(nid).function.params.len != 0;
            if cem.mg.rec_on {
                let mut ev9 = mbe::RecEv::blank(mbe::RK_MAIN);
                ev9.a = acc.main_argv as u32;
                cem.mg.rec.push(ev9);
            }
        }
        acc.chunk(m as u64, m as ModuleId, &cem.out, cem.mg.rec_on, &mut cem.mg.rec);
        cem.lir_claim(m as u32, "a function", own);
        if is_glue {
            let mut wok = true;
            if cem.spells(m as ModuleId) {
                let mut wr = String::new();
                let bs9 = cem.out.as_str();
                let mut le = 0 as usize;
                while le < bs9.len() && bs9.byte_at(le) != 10 {
                    le += 1;
                }
                let sig = bs9.slice(0, le);
                let mut cut = 0 as usize;
                while cut + 4 < sig.len() && sig.slice(cut, cut + 5) != "__fb(" {
                    cut += 1;
                }
                wr.push_str(sig.slice(0, cut));
                wr.push_str(sig.slice(cut + 4, sig.len()));
                let mut selfp = String::new();
                cem.lspell(lw.body.returns, &mut selfp);
                wr.push_str("\n  ");
                wr.push_str(&sym);
                wr.push_str("(");
                wr.push_string(&selfp);
                wr.push_str(");\n");
                for gi in 0..gfs.len() {
                    if !wok {
                        break;
                    }
                    let mut fe9 = String::new();
                    let mut frm9 = m as ModuleId;
                    let mut frt9 = gts[gi];
                    let _ = cem.mg.resolve(m as ModuleId, gts[gi], &mut frm9, &mut frt9);
                    wok = cem.free_expr(frm9, frt9, &mut fe9);
                    if wok {
                        wr.push_str("  ");
                        wr.push_string(&fe9);
                        if cem.mg.is_zst(frm9, frt9) {
                            wr.push_str("(");
                            let mut zr9 = String::new();
                            let _ = cem.zst_sentinel_ref(frm9, frt9, &mut zr9);
                            wr.push_string(&zr9);
                            wr.push_str(");\n");
                        } else {
                            wr.push_str("(&");
                            wr.push_string(&selfp);
                            wr.push_str("->");
                            wr.push_string(&gfs[gi]);
                            wr.push_str(");\n");
                        }
                    }
                }
                wr.push_str("}\n");
                if wok {
                    acc.chunk(m as u64, m as ModuleId, &wr, cem.mg.rec_on, &mut cem.mg.rec);
                }
            }
            if wok {
                let a9 = unsafe &mut *p.module_ast_ptr(m as ModuleId);
                let st9 = a9.intern_type(
                    Ty { kind: TYPE_STRUCT, module: m as ModuleId, as_data: TyAs { decl: tgt.node } },
                );
                let wsym = sym.as_str().slice(0, sym.len() - 4);
                cem.lir_free_wrapper(m as ModuleId, st9, wsym, &sym, gns[0..gns.len()]);
                cem.lir_claim(m as u32, "a `free` wrapper", own);
            }
        }
        cemit_closure_queue(
            p,
            cem,
            g,
            dow,
            cl_cache,
            clws,
            m as ModuleId,
            m as u64,
            &lw.closures,
            cem.mg.rec_on,
            own,
            acc,
        );
    } else {
        acc.seed_skip += 1;
        if verbose {
            eprint("seed-emit-fail: `{}` {}\n", sym.as_str(), cem.err);
        }
    }
}

fn cemit_closure_queue(
    p: &mut loader::Package,
    cem: &mut cbe::CEmit,
    g: &mut ig::InstGraph,
    dow: &mut DropCtx,
    cl_cache: &mut Map<u64, u64>,
    clws: &mut Vector<irl::Lowerer>,
    m: ModuleId,
    key: u64,
    roots: &Vector<NodeId>,
    rec: bool,
    own: bool,
    acc: &mut SeedAcc,
) {
    let mut clsq = roots.clone();
    let mut cqi: usize = 0;
    while cqi < clsq.len() {
        let cn = clsq[cqi];
        cqi += 1;
        let ckey = skey_mix(0, m as u64 << 32 | cn as u64);
        let ci = switch cl_cache.get(&ckey) {
            Some(v) => *v,
            None => {
                let mut cl = irl::Lowerer::new(p, m, cn);
                let mut slot = 0xFFFFFFFFFFFFFFFFu64;
                if cemit_take_body(g, p, m, cn, true, &mut cl, &mut dow.pr) {
                    dow.apply_drops(&mut cl);
                    slot = clws.len() as u64;
                    clws.push(cl);
                }
                cl_cache.insert(ckey, slot);
                slot
            },
        };
        let clp: *const irl::Lowerer = if ci != 0xFFFFFFFFFFFFFFFFu64 {
            clws.at(ci as usize)
        } else {
            null
        };
        let mut csym = String::new();
        let mut envs = String::new();
        if !cemit_queued_closure(cem, m, cn, clp, &mut clsq, &mut csym, &mut envs) {
            acc.clos_skip += 1;
            continue;
        }
        acc.clos_ok += 1;
        if envs.len() != 0 {
            let eh9 = fnv_cont(fnv(&csym), "_env");
            if rec {
                let mut ev9 = mbe::RecEv::blank(mbe::RK_ENV);
                ev9.h = eh9;
                ev9.s1 = envs.clone();
                cem.mg.rec.push(ev9);
            }
            acc.env_names.push(eh9);
            acc.env_bodies.push(envs);
            acc.env_own.push(m);
        }
        acc.chunk(key, m, &cem.out, rec, &mut cem.mg.rec);
        cem.lir_claim(m, "a closure", own);
    }
}

fn cemit_queued_closure(
    cem: &mut cbe::CEmit,
    m: ModuleId,
    cn: NodeId,
    clp: *const irl::Lowerer,
    clsq: &mut Vector<NodeId>,
    csym: &mut String,
    envs: &mut String,
) bool {
    cem.mg.closure_sym(m, cn, csym);
    cem.out.clear();
    if clp == null {
        return false;
    }
    let cl = unsafe &*clp;
    for x in 0..cl.closures.len() {
        clsq.push(cl.closures[x]);
    }
    return cem.emit_closure(&cl.body, m, cn, csym.as_str(), envs);
}

// Per-worker C-emission shard owning an isolated `CEmit` and `SeedAcc` plus capture marks (`dmarks`)
// that slice emitted outputs per unit so parallel results merge in exact canonical module order.
struct SeedShard {
    pub(package) cem: cbe::CEmit,
    pub(package) acc: SeedAcc,
    pub(package) used: bool,
    pub(package) dmarks: Vector<CapMark>,
    pub(package) douts: Vector<u8>,
    pub(package) derrs: Vector<str<'static>>,
    pub(package) dvix: Vector<u64>,
    pub(package) dvkeys: Vector<u64>,
    pub(package) dvars: Vector<irl::Lowerer>,
    pub(package) dclo_keys: Vector<u64>,
    pub(package) dclo: Vector<irl::Lowerer>,
    pub(package) deps: Vector<u64>,
}

// High-water cursor snapshot across every append-only buffer in a `SeedShard` used to replay one
// seed or demand unit's exact slice into the master `CEmit` during deterministic merge.
struct CapMark {
    pub(package) env: u32,
    pub(package) stat: u32,
    pub(package) glue: u32,
    pub(package) ext: u32,
    pub(package) dyd: u32,
    pub(package) dyt: u32,
    pub(package) blk: u32,
    pub(package) sent: u32,
    pub(package) ti: u32,
    pub(package) ca: u32,
    pub(package) aux: u32,
    pub(package) dem: u32,
    pub(package) agg: u32,
    pub(package) dynr: u32,
    pub(package) wrap: u32,
    pub(package) pack: u32,
    pub(package) chunks: u32,
    pub(package) bodies: u64,
    pub(package) protos: u64,
    pub(package) envn: u32,
    pub(package) dclo: u32,
    pub(package) hedge: u32,
    pub(package) fndem: u32,
}

const fn cap_zero() CapMark {
    return CapMark {};
}

extend SeedShard {
    fn new(
        proto: &cbe::CEmit,
        ch: TuBufs,
        used: bool,
        env_defined: &Vector<u64>,
        ext_keys: &Vector<u64>,
        ctx: i64,
        pred: *const Set<u64>,
    ) SeedShard {
        let cem = if used {
            cbe::CEmit::new_like(proto)
        } else {
            cbe::CEmit::new_empty(proto)
        };
        let mut sh = SeedShard { cem: cem, acc: SeedAcc::new(ch), used: used };
        sh.cem.mg.fn_pred = pred;
        if used {
            sh.cem.collect_demand = true;
            sh.cem.mg.agg_on = true;
            if !sh.cem.shares() {
                sh.cem.env_skip.reserve(env_defined.len());
                for ei in 0..env_defined.len() {
                    sh.cem.env_skip.insert(env_defined[ei], 1);
                }
                for k in 0..ext_keys.len() {
                    sh.cem.ext_backed.insert(ext_keys[k]);
                }
            }
            sh.cem.sh_on = true;
            sh.cem.mg.sh_on = true;
            sh.cem.mg.mark_ctx = ctx;
        }
        return sh;
    }

    const fn cap_of(self: &Self) CapMark {
        let sc = &self.cem;
        return CapMark {
            env: sc.sh_env_k.len() as u32,
            stat: sc.sh_stat_k.len() as u32,
            glue: sc.sh_glue_k.len() as u32,
            ext: sc.sh_ext_k.len() as u32,
            dyd: sc.sh_dyd_k.len() as u32,
            dyt: sc.sh_dyt_k.len() as u32,
            blk: sc.sh_blk_k.len() as u32,
            sent: sc.sh_sent_k.len() as u32,
            ti: sc.sh_ti_k.len() as u32,
            ca: sc.sh_ca_k.len() as u32,
            aux: sc.sh_aux_k.len() as u32,
            dem: sc.demand.len() as u32,
            agg: sc.mg.sh_agg_k.len() as u32,
            dynr: sc.mg.dyn_reqs.len() as u32,
            wrap: sc.mg.wrap_reqs.len() as u32,
            pack: sc.mg.pack_reqs.len() as u32,
            chunks: self.acc.ch.chunk_mod.len() as u32,
            bodies: self.acc.ch.bufs.at(0).len() as u64,
            protos: self.acc.protos.len() as u64,
            envn: self.acc.env_names.len() as u32,
            dclo: self.dclo_keys.len() as u32,
            hedge: sc.hdr_k.len() as u32,
            fndem: sc.mg.fn_dem.len() as u32,
        };
    }
}

// Worker context for parallel seed-module C emission; each module owns a disjoint `SeedShard` slot.
struct SeedPoolCtx {
    pub(package) p: *mut loader::Package,
    pub(package) g: *mut ig::InstGraph,
    pub(package) shards: *mut SeedShard,
    pub(package) mods: *const usize,
    pub(package) dslots: *mut Vector<Option<DropCtx>>,
    pub(package) testing: bool,
    pub(package) verbose: bool,
}

fn cemit_seed_job_w(raw: *mut void, j: u32, wid: usize) {
    let c = unsafe &*(raw as *const SeedPoolCtx);
    prt::preempt_mask_enter();
    let dow = unsafe &mut *dctx_worker(c.dslots, c.p, wid);
    let p = unsafe &mut *c.p;
    let m = unsafe c.mods[j as usize];
    let o = unsafe &mut *(c.shards + m);
    let mut cl_cache = replace(&mut dow.cl_cache, Map::<u64, u64>::new());
    let mut clws = replace(&mut dow.clws, Vector::<irl::Lowerer>::new());
    cl_cache.clear();
    clws.clear();
    o.cem.swap_caches(&mut dow.lc);
    o.cem.mg.swap_escapes(&mut dow.esc);
    o.cem.mg.swap_layout(&mut dow.lay);
    dow.deps_on(o.cem.mg.rec_on);
    cemit_seed_module(
        p,
        &mut o.cem,
        unsafe &mut *c.g,
        dow,
        &mut cl_cache,
        &mut clws,
        m,
        c.testing,
        c.verbose,
        &mut o.acc,
    );
    o.deps = dow.deps_off();
    o.cem.swap_caches(&mut dow.lc);
    o.cem.mg.swap_escapes(&mut dow.esc);
    o.cem.mg.swap_layout(&mut dow.lay);
    cl_cache.clear();
    clws.clear();
    dow.cl_cache = cl_cache;
    dow.clws = clws;
    prt::preempt_mask_exit();
}

fn relower(lw: &mut irl::Lowerer, node: NodeId, subs: &Vector<mbe::MSub>, dow: &mut DropCtx, ph: usize, ct: usize) bool {
    for i in 0..subs.len() {
        let sb = *subs.at(i);
        lw.env.push(irl::LSub { pm: sb.pm, pnode: sb.pnode, am: sb.am, at: sb.at });
    }
    let t0 = dow.pr.start();
    let ok = lw.lower_fn(node);
    dow.pr.stop(ph, t0);
    dow.pr.count(ct, 1);
    if ok {
        dow.apply_drops(lw);
    }
    return ok;
}

fn bound_variant(cem: &mut cbe::CEmit, dow: &mut DropCtx, base: &irl::Lowerer, subs: &Vector<mbe::MSub>) Option<
    irl::Lowerer
> {
    if dow.inl.off {
        return None;
    }
    cem.mg.clear_subs();
    for i in 0..subs.len() {
        cem.mg.push_msub(*subs.at(i));
    }
    let r = bound_variant_in(cem, dow, base, subs);
    cem.mg.clear_subs();
    return r;
}

fn bound_variant_in(cem: &mut cbe::CEmit, dow: &mut DropCtx, base: &irl::Lowerer, subs: &Vector<mbe::MSub>) Option<
    irl::Lowerer
> {
    let mut sites = Vector::<BoundSite>::new();
    dow.inl.only_fixed = !inl::holds_vector(&base.body, base.p());
    bound_calls(cem, dow, base.p(), &base.body, &mut sites);
    dow.inl.only_fixed = false;
    if sites.len() == 0 {
        return None;
    }
    let m = base.body.module;
    let mut binds = Vector::<inl::GBind>::new();
    let mut i = subs.len();
    while i > 0 {
        i -= 1;
        let sb = *subs.at(i);
        let mut g = TYPE_NONE;
        if cem.mg.ground(sb.am, sb.at, m, &mut g) {
            binds.push(inl::GBind { pm: sb.pm, pnode: sb.pnode, at: g });
        }
    }
    let mut out = irl::Lowerer::new(base.pkg, m, base.body.owner.node);
    out.body = irc::CoreBody::compact_from(&base.body);
    out.closures = base.closures.clone();
    if !inl::ground_body(&mut out, &binds) {
        return None;
    }
    let fixed = !inl::holds_vector(&out.body, out.p());
    bind_calls(cem, dow, &mut out, &mut sites, fixed);
    return Some(out);
}

fn bind_calls(
    cem: &mut cbe::CEmit,
    dow: &mut DropCtx,
    lw: &mut irl::Lowerer,
    sites: &mut Vector<BoundSite>,
    fixed: bool,
) {
    dow.inl.only_fixed = fixed;
    bind_rounds(cem, dow, lw, sites);
    dow.inl.only_fixed = false;
}

fn bind_rounds(cem: &mut cbe::CEmit, dow: &mut DropCtx, lw: &mut irl::Lowerer, sites: &mut Vector<BoundSite>) {
    for r in 0..inl::MAX_DEPTH {
        bound_calls(cem, dow, lw.p(), &lw.body, sites);
        if r == 0 && sites.len() == 0 {
            return;
        }
        for k in 0..sites.len() {
            let st = *sites.at(k);
            let mut tm = lw.body.block(st.blk).term;
            tm.callee = st.md;
            tm.iface = TYPE_NONE;
            tm.recv = st.recv;
            tm.targs_start += tm.targs_len - st.own;
            tm.targs_len = st.own;
            lw.body.set_term(st.blk, tm);
        }
        if dow.apply_drops(lw) == 0 {
            return;
        }
    }
}

fn demand_key(cem: &cbe::CEmit, dsk: &mut Vector<u64>, di: usize) u64 {
    if dsk.len() <= di {
        dsk.resize_default(cem.demand.len());
    }
    if dsk[di] == 0 {
        dsk[di] = fnv(&cem.demand.at(di).sym);
    }
    return dsk[di];
}

// Deferred generic-bound method call site recorded during demand draining for downstream emission.
struct BoundSite {
    pub(package) blk: u32,
    pub(package) md: DefId,
    pub(package) recv: TypeId,
    pub(package) own: u32,
}

fn bound_calls(
    cem: &mut cbe::CEmit,
    dow: &DropCtx,
    pkg: &loader::Package,
    b: &irc::CoreBody,
    sites: &mut Vector<BoundSite>,
) {
    sites.clear();
    for i in 0..b.blocks_len() {
        let t = b.block(i as u32).term;
        let mut rv = TYPE_NONE;
        let md = cem.bound_target(b, &t, &mut rv);
        if md.node == NODE_NONE || !dow.inl.kept(md) || dow.inl.only_fixed && !dow.inl.fixed_result(pkg, md) && !inl::always_native(
            pkg,
            md,
        ) {
            continue;
        }
        let own = pkg.module_ast_const(md.module).ext(md.node).function.generics.len;
        if t.targs_len >= own {
            sites.push(BoundSite { blk: i as u32, md: md, recv: rv, own: own });
        }
    }
}

fn zst_key(mg: &mut mbe::Mangler, d: DefId, subs: &Vector<mbe::MSub>) u64 {
    return skey_mix(skey_mix(0, d.module as u64 << 32 | d.node as u64), mg.chain_zst_bits(subs));
}

// Emit one demanded monomorphized function `cem.dem[di]` serially: lower or fetch its cached Core IR
// body, run drop elaboration and inline/BCE transforms, and emit C plus any newly demanded closures.
fn cemit_drain_demand(
    p: &mut loader::Package,
    cem: &mut cbe::CEmit,
    g: &mut ig::InstGraph,
    dow: &mut DropCtx,
    lw_cache: &mut Map<u64, u64>,
    lws: &mut Vector<irl::Lowerer>,
    cl_cache: &mut Map<u64, u64>,
    clws: &mut Vector<irl::Lowerer>,
    cfs: &mut Vector<cfl::CFlow>,
    cf_ok: &mut Vector<bool>,
    done: &mut Map<u64, u64>,
    dsk: &mut Vector<u64>,
    sa_seen: &mut Map<u64, u64>,
    di: usize,
    verbose: bool,
    acc: &mut SeedAcc,
    reasons: &mut Vector<str<'static>>,
    rcounts: &mut Vector<u64>,
) {
    let d_def = cem.demand.at(di).def;
    let dk = demand_key(cem, dsk, di);
    let seen = done.contains_key(&dk);
    if seen {
        return;
    }
    let d_sym = cem.demand.at(di).sym.clone();
    let d_subs = mbe::subs_copy(&cem.demand.at(di).subs);
    let key = skey_mix(0, d_def.module as u64 << 32 | d_def.node as u64);
    let li = switch lw_cache.get(&key) {
        Some(v) => *v,
        None => {
            let mut lw = irl::Lowerer::new(p, d_def.module, d_def.node);
            let okl = cemit_take_body(&mut *g, p, d_def.module, d_def.node, false, &mut lw, &mut dow.pr);
            let mut slot = 0xFFFFFFFFFFFFFFFFu64;
            if okl {
                count_template(&lw.body, &mut dow.pr);
                if !relowered(&lw.body) {
                    dow.apply_drops(&mut lw);
                }
                slot = lws.len() as u64;
                lws.push(lw);
            } else {
                eprint("inst-lower-fail: `{}` {}\n", d_sym.as_str(), lw.err);
            }
            lw_cache.insert(key, slot);
            slot
        },
    };
    if li == 0xFFFFFFFFFFFFFFFFu64 {
        acc.inst_skip += 1;
        return;
    }
    let d_sfx = cem.demand.at(di).sfx.clone();
    cemit_inst_asserts(p, &mut cem.mg, d_def, &d_subs, dk, sa_seen);
    let mut li2 = li;
    let mut own_slot = false;
    let mut own_at: u64 = 0;
    if lws.at(li as usize).body.has_reflect || lws.at(li as usize).body.has_lists {
        let mut lw2 = irl::Lowerer::new(p, d_def.module, d_def.node);
        let okr9 = relower(&mut lw2, d_def.node, &d_subs, dow, prb::P_RELOWER_REFLECT, prb::C_RELOWER_REFLECT);
        if okr9 {
            cemit_inst_error(p, d_def, &d_subs, &lw2);
            lws.push(lw2);
            li2 = lws.len() as u64 - 1;
            own_slot = true;
            own_at = li2;
        } else {
            if verbose {
                eprint("inst-lower-fail: `{}` {}\n", d_sym.as_str(), lw2.err);
            }
            acc.inst_skip += 1;
            return;
        }
    } else if lws.at(li as usize).body.has_zst_cond {
        let zkey = zst_key(&mut cem.mg, d_def, &d_subs);
        let zi = switch lw_cache.get(&zkey) {
            Some(v) => *v,
            None => {
                let mut lw2 = irl::Lowerer::new(p, d_def.module, d_def.node);
                let mut slot2 = 0xFFFFFFFFFFFFFFFFu64;
                let okr9 = relower(&mut lw2, d_def.node, &d_subs, dow, prb::P_RELOWER_ZST, prb::C_RELOWER_ZST);
                if okr9 {
                    slot2 = lws.len() as u64;
                    lws.push(lw2);
                } else {
                    if verbose {
                        eprint("inst-lower-fail: `{}` {}\n", d_sym.as_str(), lw2.err);
                    }
                }
                lw_cache.insert(zkey, slot2);
                slot2
            },
        };
        if zi == 0xFFFFFFFFFFFFFFFFu64 {
            acc.inst_skip += 1;
            return;
        }
        li2 = zi;
    }
    switch bound_variant(cem, dow, lws.at(li2 as usize), &d_subs) {
        Some(bv) => {
            if !own_slot {
                own_slot = true;
                own_at = lws.len() as u64;
            }
            lws.push(bv);
            li2 = lws.len() as u64 - 1;
        },
        None => {},
    }
    cem.mg.clear_subs();
    for i2 in 0..d_subs.len() {
        cem.mg.push_msub(*d_subs.at(i2));
    }
    cem.mg.clos_sfx.truncate(0);
    cem.mg.clos_sfx.push_string(&d_sfx);
    cem.mg.clos_ids.truncate(0);
    for c2 in 0..lws.at(li2 as usize).closures.len() {
        cem.mg.clos_ids.push(lws.at(li2 as usize).closures[c2]);
    }
    {
        while cfs.len() <= li2 as usize {
            cfs.push(cfl::CFlow::new_empty());
            cf_ok.push(false);
        }
        if !cf_ok[li2 as usize] && !p.native {
            let cfp = &mut cfs[li2 as usize];
            cfp.build_into(&lws.at(li2 as usize).body);
            cf_ok.set(li2 as usize, true);
        }
        cem.cf_ext = cfs.at(li2 as usize);
    }
    cem.out.clear();
    cem.fn_attrs.truncate(0);
    cem.fs = demand_set(p, cem.demand.at(di));
    if cem.spells(d_def.module) {
        cemit_fn_attrs(p, d_def.module, d_def.node, &lws.at(li2 as usize).body, cem.fs, &mut cem.fn_attrs);
    }
    cem.mg.mark_ctx = mbe::CTX_INST | d_def.module as i64;
    let em_ok9 = cem.emit_fn(&lws.at(li2 as usize).body, &d_sym);
    cem.cf_ext = null;
    if em_ok9 {
        done.insert(dk, 1);
        acc.inst_ok += 1;
        cem.pr.count(prb::C_INSTANCES, 1);
        acc.chunk(65534, d_def.module, &cem.out, false, &mut cem.mg.rec);
        cem.lir_claim(d_def.module, "an instance", false);
        cemit_closure_queue(
            p,
            cem,
            g,
            dow,
            cl_cache,
            clws,
            d_def.module,
            65534,
            &lws.at(li2 as usize).closures,
            false,
            false,
            acc,
        );
    } else {
        if verbose {
            eprint("inst-emit-fail: `{}` {}\n", d_sym.as_str(), cem.err);
        }
        let mut found = false;
        for r2 in 0..reasons.len() {
            if reasons[r2] == cem.err {
                rcounts.set(r2, rcounts[r2] + 1);
                found = true;
                break;
            }
        }
        if !found {
            reasons.push(cem.err);
            rcounts.push(1);
        }
    }
    cem.mg.clear_subs();
    cem.mg.clos_sfx.truncate(0);
    cem.mg.clos_ids.truncate(0);
    if own_slot {
        lws.truncate(own_at as usize);
        cfs.truncate(own_at as usize);
        cf_ok.truncate(own_at as usize);
    }
}

// Parallel worker context for draining a wave of demanded monomorphizations into per-worker `SeedShard`s.
struct DrainPoolCtx {
    pub(package) p: *mut loader::Package,
    pub(package) g: *mut ig::InstGraph,
    pub(package) dsh: *mut SeedShard,
    pub(package) sbounds: *const u64,
    pub(package) dslots: *mut Vector<Option<DropCtx>>,
    pub(package) dem: *const Vector<cbe::Demand>,
    pub(package) lws: *const Vector<irl::Lowerer>,
    pub(package) cfs: *const Vector<cfl::CFlow>,
    pub(package) lwc: *const Map<u64, u64>,
    pub(package) clc: *const Map<u64, u64>,
    pub(package) clw: *const Vector<irl::Lowerer>,
    pub(package) widx: *const u64,
    pub(package) wli: *const u64,
    pub(package) verbose: bool,
}

fn cemit_drain_job_w(raw: *mut void, j: u32, wid: usize) {
    let t = unsafe &*(raw as *const DrainPoolCtx);
    let lo = if j == 0 {
        0u64
    } else {
        unsafe t.sbounds[(j - 1) as usize]
    };
    let hi = unsafe t.sbounds[j as usize];
    if lo == hi {
        return;
    }
    prt::preempt_mask_enter();
    let dow = unsafe &mut *dctx_worker(t.dslots, t.p, wid);
    let p = unsafe &mut *t.p;
    let o = unsafe &mut *(t.dsh + j as usize);
    let dem = unsafe &*t.dem;
    let lws = unsafe &*t.lws;
    let cfs = unsafe &*t.cfs;
    let lwc = unsafe &*t.lwc;
    let clc = unsafe &*t.clc;
    let clws0 = unsafe &*t.clw;
    o.cem.swap_caches(&mut dow.lc);
    o.cem.mg.swap_escapes(&mut dow.esc);
    o.cem.mg.swap_layout(&mut dow.lay);
    for w in lo..hi {
        let di = (unsafe t.widx[w as usize]) as usize;
        let li = unsafe t.wli[w as usize];
        cemit_drain_slice_one(p, t.g, o, dem, lws, cfs, lwc, clc, clws0, di, li, t.verbose, dow);
        o.dmarks.push(o.cap_of());
    }
    o.cem.swap_caches(&mut dow.lc);
    o.cem.mg.swap_escapes(&mut dow.esc);
    o.cem.mg.swap_layout(&mut dow.lay);
    prt::preempt_mask_exit();
}

// Worker body for one parallel demand item `dem[di]`: emit its C instantiation and nested closures
// into shard `o`, bracketed by `CapMark` snapshots for deterministic wave merge.
fn cemit_drain_slice_one(
    p: &mut loader::Package,
    gv: *mut ig::InstGraph,
    o: &mut SeedShard,
    dem: &Vector<cbe::Demand>,
    lws: &Vector<irl::Lowerer>,
    cfs: &Vector<cfl::CFlow>,
    lwc: &Map<u64, u64>,
    clc: &Map<u64, u64>,
    clws0: &Vector<irl::Lowerer>,
    di: usize,
    li: u64,
    verbose: bool,
    dow2: &mut DropCtx,
) {
    let d_def = dem.at(di).def;
    let d_sym = dem.at(di).sym.as_str();
    let d_subs = &dem.at(di).subs;
    let d_sfx = dem.at(di).sfx.as_str();
    let mut var_on = false;
    let mut user_err = false;
    let mut var_zkey: u64 = 0;
    let mut var_lw = irl::Lowerer::new(p, 0, NODE_NONE);
    let mut li2 = li;
    let mut cfp: *const cfl::CFlow = null;
    let mut cf_own = cfl::CFlow::new_empty();
    if lws.at(li as usize).body.has_reflect || lws.at(li as usize).body.has_lists {
        let mut lw2 = irl::Lowerer::new(p, d_def.module, d_def.node);
        let okr9 = relower(&mut lw2, d_def.node, d_subs, dow2, prb::P_RELOWER_REFLECT, prb::C_RELOWER_REFLECT);
        if okr9 {
            user_err = lw2.user_err != NODE_NONE;
            var_on = true;
            var_lw = lw2;
        } else {
            if verbose {
                eprint("inst-lower-fail: `{}` {}\n", d_sym, lw2.err);
            }
            o.douts.push(1);
            o.derrs.push("");
            o.dvix.push(0xFFFFFFFFFFFFFFFFu64);
            return;
        }
    } else if lws.at(li as usize).body.has_zst_cond {
        let sh0 = &mut o.cem;
        let zkey = zst_key(&mut sh0.mg, d_def, d_subs);
        let zi = switch lwc.get(&zkey) {
            Some(v) => *v,
            None => 0xFFFFFFFFFFFFFFFEu64,
        };
        if zi == 0xFFFFFFFFFFFFFFFFu64 {
            o.douts.push(1);
            o.derrs.push("");
            o.dvix.push(0xFFFFFFFFFFFFFFFFu64);
            return;
        }
        if zi != 0xFFFFFFFFFFFFFFFEu64 {
            li2 = zi;
        } else {
            let mut own9 = 0xFFFFFFFFFFFFFFFFu64;
            for k2 in 0..o.dvkeys.len() {
                if o.dvkeys[k2] == zkey {
                    own9 = k2 as u64;
                    break;
                }
            }
            if own9 != 0xFFFFFFFFFFFFFFFFu64 {
                var_on = true;
                var_zkey = zkey;
                li2 = 0xFFFFFFFFFFFFFFFFu64;
                o.dvix.push(own9);
            } else {
                let mut lw2 = irl::Lowerer::new(p, d_def.module, d_def.node);
                let okr9 = relower(&mut lw2, d_def.node, d_subs, dow2, prb::P_RELOWER_ZST, prb::C_RELOWER_ZST);
                if okr9 {
                    var_on = true;
                    var_zkey = zkey;
                    var_lw = lw2;
                } else {
                    if verbose {
                        eprint("inst-lower-fail: `{}` {}\n", d_sym, lw2.err);
                    }
                    o.douts.push(1);
                    o.derrs.push("");
                    o.dvix.push(0xFFFFFFFFFFFFFFFFu64);
                    return;
                }
            }
        }
    }
    let mut vix = 0xFFFFFFFFFFFFFFFFu64;
    if var_on {
        if li2 == 0xFFFFFFFFFFFFFFFFu64 {
            for k2 in 0..o.dvkeys.len() {
                if o.dvkeys[k2] == var_zkey {
                    vix = k2 as u64;
                    break;
                }
            }
        } else {
            vix = o.dvars.len() as u64;
            o.dvkeys.push(var_zkey);
            o.dvars.push(var_lw);
        }
    }
    let base = if var_on {
        o.dvars.at(vix as usize)
    } else {
        lws.at(li2 as usize)
    };
    let bv = bound_variant(&mut o.cem, dow2, base, d_subs);
    let bv_on = bv.is_some();
    let sh = &mut o.cem;
    sh.mg.mark_ctx = mbe::CTX_INST | d_def.module as i64;
    sh.mg.clear_subs();
    for i2 in 0..d_subs.len() {
        sh.mg.push_msub(*d_subs.at(i2));
    }
    sh.mg.clos_sfx.truncate(0);
    sh.mg.clos_sfx.push_str(d_sfx);
    sh.mg.clos_ids.truncate(0);
    let blw = if let Some(x) = &bv {
        x
    } else if var_on {
        o.dvars.at(vix as usize)
    } else {
        lws.at(li2 as usize)
    };
    for c2 in 0..blw.closures.len() {
        sh.mg.clos_ids.push(blw.closures[c2]);
    }
    if bv_on || var_on {
        if !p.native {
            cf_own.build_into(&blw.body);
        }
        cfp = &cf_own;
    } else {
        cfp = cfs.at(li2 as usize);
    }
    sh.cf_ext = cfp;
    sh.out.clear();
    sh.fn_attrs.truncate(0);
    sh.fs = demand_set(p, dem.at(di));
    if sh.spells(d_def.module) {
        cemit_fn_attrs(p, d_def.module, d_def.node, &blw.body, sh.fs, &mut sh.fn_attrs);
    }
    let em_ok9 = sh.emit_fn(&blw.body, d_sym);
    sh.cf_ext = null;
    if !em_ok9 {
        o.douts.push(2);
        o.derrs.push(sh.err);
        if li2 != 0xFFFFFFFFFFFFFFFFu64 || !var_on {
            o.dvix.push(vix);
        }
        return;
    }
    o.douts.push(pick(user_err, 3u8, 0u8));
    o.derrs.push("");
    if li2 != 0xFFFFFFFFFFFFFFFFu64 || !var_on {
        o.dvix.push(vix);
    }
    cbe::proto_of(&sh.out, &mut o.acc.protos);
    o.acc.ch.add(65534, d_def.module, &sh.out);
    sh.lir_claim(d_def.module, "an instance", false);
    let mut clsq = Vector::<NodeId>::new();
    for c2 in 0..blw.closures.len() {
        clsq.push(blw.closures[c2]);
    }
    let mut cqi: usize = 0;
    while cqi < clsq.len() {
        let cn = clsq[cqi];
        cqi += 1;
        let ckey = skey_mix(0, d_def.module as u64 << 32 | cn as u64);
        let mut shared_ci = switch clc.get(&ckey) {
            Some(v) => *v,
            None => 0xFFFFFFFFFFFFFFFEu64,
        };
        let mut own_ci = 0xFFFFFFFFFFFFFFFFu64;
        if shared_ci == 0xFFFFFFFFFFFFFFFEu64 {
            let mut known = false;
            for k2 in 0..o.dclo_keys.len() {
                if o.dclo_keys[k2] == ckey {
                    known = true;
                    if o.dclo.at(k2).body.blocks_len() != 0 {
                        own_ci = k2 as u64;
                    }
                    break;
                }
            }
            if !known {
                let mut cl = irl::Lowerer::new(p, d_def.module, cn);
                if cemit_take_body(unsafe &mut *gv, p, d_def.module, cn, true, &mut cl, &mut dow2.pr) {
                    dow2.apply_drops(&mut cl);
                    own_ci = o.dclo.len() as u64;
                    o.dclo_keys.push(ckey);
                    o.dclo.push(cl);
                } else {
                    o.dclo_keys.push(ckey);
                    o.dclo.push(irl::Lowerer::new(p, d_def.module, cn));
                }
            }
            shared_ci = 0xFFFFFFFFFFFFFFFFu64;
        }
        let clp: *const irl::Lowerer = if shared_ci < 0xFFFFFFFFFFFFFFFEu64 {
            clws0.at(shared_ci as usize)
        } else if own_ci != 0xFFFFFFFFFFFFFFFFu64 {
            o.dclo.at(own_ci as usize)
        } else {
            null
        };
        let mut csym = String::new();
        let mut envs = String::new();
        if cemit_queued_closure(sh, d_def.module, cn, clp, &mut clsq, &mut csym, &mut envs) {
            o.acc.clos_ok += 1;
            if envs.len() != 0 {
                o.acc.env_names.push(fnv_cont(fnv(&csym), "_env"));
                o.acc.env_bodies.push(envs);
                o.acc.env_own.push(d_def.module);
            }
            cbe::proto_of(&sh.out, &mut o.acc.protos);
            o.acc.ch.add(65534, d_def.module, &sh.out);
            sh.lir_claim(d_def.module, "a closure", false);
        } else {
            o.acc.clos_skip += 1;
        }
    }
    sh.mg.clear_subs();
    sh.mg.clos_sfx.truncate(0);
    sh.mg.clos_ids.truncate(0);
}

// Worker context for pre-lowering generic function templates in parallel before demand draining.
struct LowPoolCtx {
    pub(package) p: *mut loader::Package,
    pub(package) g: *mut ig::InstGraph,
    pub(package) defs: *const u64,
    pub(package) res: *mut irl::Lowerer,
    pub(package) cfr: *mut cfl::CFlow,
    pub(package) oks: *mut bool,
    pub(package) dslots: *mut Vector<Option<DropCtx>>,
}

fn cemit_low_job_w(raw: *mut void, j: u32, wid: usize) {
    let t = unsafe &*(raw as *const LowPoolCtx);
    prt::preempt_mask_enter();
    let dow2 = unsafe &mut *dctx_worker(t.dslots, t.p, wid);
    let p = unsafe &mut *t.p;
    let i = j as usize;
    let dv = unsafe t.defs[i];
    let m = (dv >> 32) as ModuleId;
    let n = (dv & 0xFFFFFFFFu64) as NodeId;
    let mut lw = irl::Lowerer::new(p, m, n);
    let ok = cemit_take_body(unsafe &mut *t.g, p, m, n, false, &mut lw, &mut dow2.pr);
    if ok {
        if !relowered(&lw.body) {
            dow2.apply_drops(&mut lw);
        }
        let mut cf = cfl::CFlow::new_empty();
        if !p.native {
            cf.build_into(&lw.body);
        }
        let rp = unsafe &mut *(t.res + i);
        *rp = lw;
        let cp = unsafe &mut *(t.cfr + i);
        *cp = cf;
    }
    unsafe t.oks[i] = ok;
    prt::preempt_mask_exit();
}

fn cemit_low_launch(
    p: &mut loader::Package,
    g: &mut ig::InstGraph,
    dslots: *mut Vector<Option<DropCtx>>,
    defs: &Vector<u64>,
    res: &mut Vector<irl::Lowerer>,
    cfr: &mut Vector<cfl::CFlow>,
    oks: &mut Vector<bool>,
    jobs: u32,
) {
    let nd = defs.len();
    if nd == 0 {
        return;
    }
    let mut ctx = LowPoolCtx {
        p: p,
        g: g,
        defs: defs.as_ptr(),
        res: res.index_mut(0),
        cfr: cfr.index_mut(0),
        oks: oks.index_mut(0),
        dslots: dslots,
    };
    let mut gl = sch::Jobs::independent(nd);
    sch::run_jobs_workers(&mut gl, jobs, cemit_low_job_w, &mut ctx, null);
}

fn cemit_drain_launch(
    p: &mut loader::Package,
    g: &mut ig::InstGraph,
    dslots: *mut Vector<Option<DropCtx>>,
    cem: &mut cbe::CEmit,
    lws: &Vector<irl::Lowerer>,
    cfs: &Vector<cfl::CFlow>,
    lw_cache: &Map<u64, u64>,
    cl_cache: &Map<u64, u64>,
    clws: &Vector<irl::Lowerer>,
    dsh: &mut Vector<SeedShard>,
    sbounds: &Vector<u64>,
    widx: &Vector<u64>,
    wli: &Vector<u64>,
    verbose: bool,
) {
    let nsl = dsh.len();
    if nsl == 0 {
        return;
    }
    let mut ctx = DrainPoolCtx {
        p: p,
        g: g,
        dsh: dsh.index_mut(0),
        sbounds: sbounds.as_ptr(),
        dslots: dslots,
        dem: &cem.demand,
        lws: lws,
        cfs: cfs,
        lwc: lw_cache,
        clc: cl_cache,
        clw: clws,
        widx: widx.as_ptr(),
        wli: wli.as_ptr(),
        verbose: verbose,
    };
    let mut gd = sch::Jobs::independent(nsl);
    sch::run_jobs_workers(&mut gd, p.jobs, cemit_drain_job_w, &mut ctx, null);
}

fn cemit_seed_merge_um(cem: &mut cbe::CEmit, o: &mut SeedShard) {
    cem.mg.sh_merge_inst(&o.cem.mg);
    cemit_take_refused(cem, o);
}

fn cemit_take_refused(cem: &mut cbe::CEmit, o: &mut SeedShard) {
    cem.lir_absorb(&mut o.cem);
    for i in 0..o.cem.refused.len() {
        cem.refused.push(o.cem.refused[i]);
    }
    o.cem.refused.clear();
}

fn cemit_seed_merge(cem: &mut cbe::CEmit, o: &mut SeedShard, m: u64) {
    cemit_take_refused(cem, o);
    let a = cap_zero();
    let b = o.cap_of();
    cemit_seed_merge_range(cem, o, &a, &b);
    cem.mg.sh_merge_um(&mut o.cem.mg, m);
    cem.mg.sh_merge_inst(&o.cem.mg);
}

fn cemit_seed_master(
    p: &mut loader::Package,
    cem: &mut cbe::CEmit,
    g: &mut ig::InstGraph,
    dow: &mut DropCtx,
    cl_cache: &mut Map<u64, u64>,
    clws: &mut Vector<irl::Lowerer>,
    m: usize,
    testing: bool,
    verbose: bool,
    tuc: &mut tuc::Tuc,
    acc: &mut SeedAcc,
) {
    cem.mg.mark_ctx = m as i64;
    let mut rec = tuc.on;
    if tuc.on && tuc.hit[m] {
        let rr = cemit_tuc_replay(p, cem, m, &*tuc, acc);
        if rr == 0 {
            tuc.sec_keep(m);
            return;
        }
        if rr == 2 {
            eprint("tu-cache: dirty replay reject for `{}`; emitting live\n", p.modules[m].path.as_str());
            tuc.sec_void(m);
        }
        rec = rr == 1;
    }
    let mk = RecMark {
        seg: cem.mg.rec.len(),
        aux: cem.sh_aux_k.len(),
        efwd: cem.env_fwd.len(),
        eh: cem.env_hashes.len(),
        hedge: cem.hdr_k.len(),
        tn: cem.mg.tn_key.len(),
        mn: cem.mg.mlog.len(),
    };
    cem.mg.rec_on = rec;
    let ts0 = if p.icost_on {
        std::parallel::platform::now_ns()
    } else {
        0u64
    };
    dow.deps_on(rec);
    cemit_seed_module(p, cem, g, dow, cl_cache, clws, m, testing, verbose, acc);
    let mut deps = dow.deps_off();
    if p.icost_on {
        gitems::mod_cost(p, m, 0, std::parallel::platform::now_ns() - ts0);
    }
    if rec {
        cem.mg.rec_on = false;
        rec_close(p, cem, &mk, m, acc.ch.bufs.at(m).as_str(), &mut deps, tuc);
        cem.mg.rec.truncate(mk.seg);
        cem.mg.mlog.truncate(mk.mn);
    }
}

// Cursor snapshot over `CEmit`'s shared declaration/header vectors used to record one `.tu_cache` unit.
struct RecMark {
    pub(package) seg: usize,
    pub(package) aux: usize,
    pub(package) efwd: usize,
    pub(package) eh: usize,
    pub(package) hedge: usize,
    pub(package) tn: usize,
    pub(package) mn: usize,
}

fn rec_close(
    p: &loader::Package,
    cem: &mut cbe::CEmit,
    mk: &RecMark,
    m: usize,
    text: str,
    deps: &mut Vector<u64>,
    tuc: &mut tuc::Tuc,
) {
    rec_aux(cem, mk.aux, mk.hedge);
    if cem.env_fwd.len() > mk.efwd {
        let mut ev9 = mbe::RecEv::blank(mbe::RK_EFWD);
        ev9.s1.push_str(cem.env_fwd.as_str().slice(mk.efwd, cem.env_fwd.len()));
        cem.mg.rec.push(ev9);
    }
    for k9 in mk.eh..cem.env_hashes.len() {
        let mut ev9 = mbe::RecEv::blank(mbe::RK_EDEF);
        ev9.h = *cem.env_hashes.at(k9);
        cem.mg.rec.push(ev9);
    }
    rec_edges(cem, m, p.modules.len(), mk.tn);
    deps.sort();
    deps.dedup();
    tuc.sec_rec(p, m, &cem.mg.rec, mk.seg, text, deps, &cem.mg.mlog, mk.mn);
}

fn rec_aux(cem: &mut cbe::CEmit, a0: usize, h0: usize) {
    let mut pe = cap_pe(&cem.sh_aux_e, a0 as u32);
    for i in a0..cem.sh_aux_k.len() {
        let e = cem.sh_aux_e[i];
        let mut ev9 = mbe::RecEv::blank(mbe::RK_AUX);
        ev9.a = cem.aux_own[i];
        ev9.h = cem.sh_aux_k[i];
        ev9.s1.push_str(cem.aux.as_str().slice(pe as usize, e as usize));
        cem.mg.rec.push(ev9);
        pe = e;
    }
    for i in h0..cem.hdr_k.len() {
        let mut ev9 = mbe::RecEv::blank(mbe::RK_HEDGE);
        ev9.a = cem.hdr_k[i];
        ev9.h = cem.hdr_h[i];
        cem.mg.rec.push(ev9);
    }
}

fn rec_edges(cem: &mut cbe::CEmit, m: usize, nmods: usize, tn0: usize) {
    let mut ev9 = mbe::RecEv::blank(mbe::RK_EDGE);
    for k in 0..cem.mg.um_w() {
        let ty = cem.mg.um_word(m as u64, k, true);
        let sy = cem.mg.um_word(m as u64, k, false);
        let mut b = ty | sy;
        while b != 0 {
            let d = b.trailing_zeros();
            b &= b - 1;
            if k * 64 + d >= nmods {
                break;
            }
            let dst = (k * 64 + d) as u32;
            if (ty >> d as u64 & 1) != 0 {
                ev9.xs.push(dst | 0x8000);
            }
            if (sy >> d as u64 & 1) != 0 {
                ev9.xs.push(dst);
            }
        }
    }
    cem.mg.rec.push(ev9);
    let mut ks = Vector::<u64>::new();
    for i in tn0..cem.mg.tn_key.len() {
        if cem.mg.tn_row[i] as usize == m {
            ks.push(cem.mg.tn_key[i]);
        }
    }
    if ks.len() != 0 {
        ks.sort();
        let mut ev8 = mbe::RecEv::blank(mbe::RK_TNEED);
        for k in 0..ks.len() {
            if k == 0 || ks[k] != ks[k - 1] {
                ev8.xs.push((ks[k] & 0xFFFFFFFF) as u32);
                ev8.xs.push((ks[k] >> 32) as u32);
            }
        }
        cem.mg.rec.push(ev8);
    }
}

fn cemit_drain_glue(cem: &mut cbe::CEmit, gi: &mut usize, acc: &mut SeedAcc, verbose: bool) {
    while *gi < cem.glue.len() {
        let go = glue_owner(cem, *gi);
        cem.mg.mark_ctx = mbe::CTX_INST | go as i64;
        cem.out.clear();
        if cem.emit_glue(*gi) {
            acc.glue_ok += 1;
            acc.chunk(65534, go, &cem.out, false, &mut cem.mg.rec);
            cem.lir_claim(go, "a destructor", false);
        } else {
            if verbose {
                eprint("glue-emit-fail: `{}` {}\n", cem.glue.at(*gi).sym.as_str(), cem.err);
            }
            acc.glue_skip += 1;
        }
        *gi += 1;
    }
}

fn glue_owner(cem: &mut cbe::CEmit, gi: usize) ModuleId {
    let em = cem.glue.at(gi).em;
    let od = cem.mg.owner_dep(em, cem.glue.at(gi).ty);
    if od >= 0 {
        return od as ModuleId;
    }
    return em;
}

const fn cap_pe(rows: &Vector<u32>, a: u32) u32 {
    if a == 0 {
        return 0;
    }
    return rows[a as usize - 1];
}

const fn empty_stat_ref() cbe::StatRef {
    return cbe::StatRef { def: DefId { module: 0, node: NODE_NONE }, ty: TYPE_NONE };
}

const fn empty_ca_req() cbe::CustomAttrReq {
    return cbe::CustomAttrReq { def: DefId { module: 0, node: NODE_NONE }, attr_ty: TYPE_NONE, res_ty: TYPE_NONE };
}

fn merge_str_seg(
    seen: &mut Set<u64>,
    dst: &mut String,
    src: &String,
    ks: &Vector<u64>,
    es: &Vector<u32>,
    a: u32,
    b: u32,
) {
    let mut pe = cap_pe(es, a);
    for i in a as usize..b as usize {
        let k = ks[i];
        let e = es[i];
        if !seen.contains(&k) {
            seen.insert(k);
            dst.push_str(src.as_str().slice(pe as usize, e as usize));
        }
        pe = e;
    }
}

// Replay shard `o`'s emitted declarations, demands, type requests, and static references in the
// half-open cursor interval `[a, b)` into the master `cem`, deduplicating by hash keys.
fn cemit_seed_merge_range(cem: &mut cbe::CEmit, o: &mut SeedShard, a: &CapMark, b: &CapMark) {
    let sc = &mut o.cem;
    for i in a.fndem as usize..b.fndem as usize {
        cem.mg.fn_take(*sc.mg.fn_dem.at(i));
    }
    let mut pe = cap_pe(&sc.sh_env_e, a.env);
    for i in a.env as usize..b.env as usize {
        let k = sc.sh_env_k[i];
        let e = sc.sh_env_e[i];
        if !cem.env_skip.contains_key(&k) {
            cem.env_skip.insert(k, 1);
            cem.env_hashes.push(k);
            cem.env_fwd.push_str(sc.env_fwd.as_str().slice(pe as usize, e as usize));
        }
        pe = e;
    }
    let mut pv = cap_pe(&sc.sh_stat_v, a.stat);
    for i in a.stat as usize..b.stat as usize {
        let k = sc.sh_stat_k[i];
        let v = sc.sh_stat_v[i];
        if !cem.stat_seen.contains(&k) {
            cem.stat_seen.insert(k);
            for j in pv..v {
                let sr = replace(sc.stat_items.index_mut(j as usize), empty_stat_ref());
                cem.stat_items.push(sr);
                cem.stat_decls.push_str(
                    sc.stat_decls.as_str().slice(cap_pe(&sc.stat_end, j) as usize, sc.stat_end[j as usize] as usize),
                );
                cem.stat_end.push(cem.stat_decls.len() as u32);
            }
        }
        pv = v;
    }
    pv = cap_pe(&sc.sh_glue_v, a.glue);
    for i in a.glue as usize..b.glue as usize {
        let k = sc.sh_glue_k[i];
        let v = sc.sh_glue_v[i];
        if !cem.glue_seen.contains(&k) {
            cem.glue_seen.insert(k);
            for j in pv..v {
                let sr = replace(sc.glue.index_mut(j as usize), empty_stat_ref());
                cem.glue.push(sr);
                let ge = replace(sc.glue_envs.index_mut(j as usize), cbe::GlueEnv { subs: Vector::<mbe::MSub>::new() });
                cem.glue_envs.push(ge);
            }
        }
        pv = v;
    }
    merge_str_seg(
        &mut cem.extern_seen,
        &mut cem.extern_protos,
        &sc.extern_protos,
        &sc.sh_ext_k,
        &sc.sh_ext_e,
        a.ext,
        b.ext,
    );
    pe = cap_pe(&sc.sh_dyd_e, a.dyd);
    let mut pe2 = cap_pe(&sc.sh_dyd_e2, a.dyd);
    for i in a.dyd as usize..b.dyd as usize {
        let k = sc.sh_dyd_k[i];
        let e = sc.sh_dyd_e[i];
        let e2 = sc.sh_dyd_e2[i];
        if !cem.dyn_def_seen.contains(&k) {
            cem.dyn_def_seen.insert(k);
            cem.dyn_defs.push_str(sc.dyn_defs.as_str().slice(pe as usize, e as usize));
            cem.dyn_pairs.push_str(sc.dyn_pairs.as_str().slice(pe2 as usize, e2 as usize));
            cem.sh_dyd_k.push(k);
            cem.sh_dyd_e.push(cem.dyn_defs.len() as u32);
            cem.sh_dyd_e2.push(cem.dyn_pairs.len() as u32);
        }
        pe = e;
        pe2 = e2;
    }
    pe = cap_pe(&sc.sh_dyt_e, a.dyt);
    pe2 = cap_pe(&sc.sh_dyt_e2, a.dyt);
    for i in a.dyt as usize..b.dyt as usize {
        let k = sc.sh_dyt_k[i];
        let e = sc.sh_dyt_e[i];
        let e2 = sc.sh_dyt_e2[i];
        if !cem.dyn_tab_seen.contains(&k) {
            cem.dyn_tab_seen.insert(k);
            cem.dyn_tabs.push_str(sc.dyn_tabs.as_str().slice(pe as usize, e as usize));
            cem.dyn_decls.push_str(sc.dyn_decls.as_str().slice(pe2 as usize, e2 as usize));
            cem.sh_dyt_k.push(k);
            cem.sh_dyt_e.push(cem.dyn_tabs.len() as u32);
            cem.sh_dyt_e2.push(cem.dyn_decls.len() as u32);
            cem.dyt_own.push(sc.dyt_own[i]);
            cem.dyt_sym.push(sc.dyt_sym.at(i).clone());
        }
        pe = e;
        pe2 = e2;
    }
    pe = cap_pe(&sc.sh_blk_e, a.blk);
    pe2 = cap_pe(&sc.sh_blk_e2, a.blk);
    for i in a.blk as usize..b.blk as usize {
        let k = sc.sh_blk_k[i];
        let e = sc.sh_blk_e[i];
        let e2 = sc.sh_blk_e2[i];
        if !cem.blk_seen.contains(&k) {
            cem.blk_seen.insert(k);
            cem.blk_defs.push_str(sc.blk_defs.as_str().slice(pe as usize, e as usize));
            cem.blk_protos.push_str(sc.blk_protos.as_str().slice(pe2 as usize, e2 as usize));
            cem.sh_blk_k.push(k);
            cem.sh_blk_e.push(cem.blk_defs.len() as u32);
            cem.sh_blk_e2.push(cem.blk_protos.len() as u32);
        }
        pe = e;
        pe2 = e2;
    }
    pe = cap_pe(&sc.sh_sent_e, a.sent);
    pe2 = cap_pe(&sc.sh_sent_e2, a.sent);
    for i in a.sent as usize..b.sent as usize {
        let k = sc.sh_sent_k[i];
        let e = sc.sh_sent_e[i];
        let e2 = sc.sh_sent_e2[i];
        if !cem.sent_seen.contains(&k) {
            cem.sent_seen.insert(k);
            cem.sent_decls.push_str(sc.sent_decls.as_str().slice(pe as usize, e as usize));
            cem.sent_defs.push_str(sc.sent_defs.as_str().slice(pe2 as usize, e2 as usize));
        }
        pe = e;
        pe2 = e2;
    }
    pv = cap_pe(&sc.sh_ti_v, a.ti);
    for i in a.ti as usize..b.ti as usize {
        let k = sc.sh_ti_k[i];
        let v = sc.sh_ti_v[i];
        if !cem.ti_seen.contains(&k) {
            cem.ti_seen.insert(k);
            for j in pv..v {
                let sr = replace(sc.ti_reqs.index_mut(j as usize), empty_stat_ref());
                cem.ti_reqs.push(sr);
            }
        }
        pv = v;
    }
    pv = cap_pe(&sc.sh_ca_v, a.ca);
    for i in a.ca as usize..b.ca as usize {
        let k = sc.sh_ca_k[i];
        let v = sc.sh_ca_v[i];
        if !cem.ca_seen.contains(&k) {
            cem.ca_seen.insert(k);
            for j in pv..v {
                let cr = replace(sc.ca_reqs.index_mut(j as usize), empty_ca_req());
                cem.ca_reqs.push(cr);
            }
        }
        pv = v;
    }
    pe = cap_pe(&sc.sh_aux_e, a.aux);
    for i in a.aux as usize..b.aux as usize {
        let e = sc.sh_aux_e[i];
        cem.aux_replay(sc.sh_aux_k[i], sc.aux_own[i], sc.aux.as_str().slice(pe as usize, e as usize));
        pe = e;
    }
    for i in a.hedge as usize..b.hedge as usize {
        cem.hdr_k.push(sc.hdr_k[i]);
        cem.hdr_h.push(sc.hdr_h[i]);
    }
    for i in a.dem as usize..b.dem as usize {
        let dk = sc.demand.at(i).dk;
        if dk != 0 {
            if cem.demand_seen.contains(&dk) {
                continue;
            }
            cem.demand_seen.insert(dk);
        }
        let d = replace(sc.demand.index_mut(i), cbe::Demand { def: DefId { module: 0, node: NODE_NONE } });
        cem.demand.push(d);
    }
    cem.mg.sh_merge_range(&mut sc.mg, a.agg as usize, b.agg as usize, a.dynr as usize, b.dynr as usize);
    for i in a.wrap as usize..b.wrap as usize {
        let rq = replace(sc.mg.wrap_reqs.index_mut(i), mbe::WrapReq { h: 0, elem: String::new(), body: String::new() });
        cem.mg.wrap_take(rq);
    }
    for i in a.pack as usize..b.pack as usize {
        let rq = replace(sc.mg.pack_reqs.index_mut(i), mbe::WrapReq { h: 0, elem: String::new(), body: String::new() });
        cem.mg.pack_take(rq);
    }
}

/// Emit the whole package into `o`: builds the instance graph, lowers/replays module seeds and
/// demanded generic instances, generates test wrappers when `testing`, and records `.tu_cache`
/// sections. `irkeep` (nullable) supplies borrowck's kept Core IR bodies.
pub(package) fn finalize_dyn_gen(p: &mut loader::Package, g: &ig::InstGraph) {
    p.dyn_gslots.clear();
    p.dyn_gdigest = 0;
    if g.dyn_gcalls.len() == 0 {
        return;
    }
    let mut slots = Vector::<loader::DynGenSlot>::with_capacity(g.dyn_gcalls.len());
    {
        let mut mg = mbe::Mangler::new(p);
        for i in 0..g.dyn_gcalls.len() {
            let gc = *g.dyn_gcalls.at(i);
            let mut stem = String::new();
            let dy = *p.module_ast_const(gc.method.module).type_at(gc.iface_ty);
            if !mg.dyn_stem(gc.method.module, &dy, &mut stem) {
                continue;
            }
            let mut sfx = String::new();
            let mut ok = true;
            let mut ts: [TypeId; 8] = [[0] = TYPE_NONE];
            for k in 0..gc.ntargs {
                if k > 0 {
                    sfx.push_str("__");
                }
                let mut t9 = gc.targs[k as usize].ty;
                if gc.targs[k as usize].has_val && t9 == TYPE_NONE {
                    // Safety: `module_ast_ptr` is valid for serial const-argument materialization.
                    t9 = unsafe (*p.module_ast_ptr(gc.method.module)).const_value(
                        gc.targs[k as usize].val,
                        gc.targs[k as usize].bt,
                    );
                }
                ts[k as usize] = t9;
                if t9 == TYPE_NONE || !mg.type_m(gc.method.module, t9, &mut sfx) {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            slots.push(
                loader::DynGenSlot {
                    iface_ty: gc.iface_ty,
                    iface_stem: stem,
                    method: gc.method,
                    targs: ts,
                    ntargs: gc.ntargs,
                    suffix: sfx,
                },
            );
        }
    }
    // Canonical deterministic sort: (iface_stem, method.module, method.node, suffix).
    let n = slots.len();
    for i in 1..n {
        let mut j = i;
        while j > 0 {
            let a = slots.at(j - 1);
            let b = slots.at(j);
            let gt = if a.iface_stem.as_str() != b.iface_stem.as_str() {
                a.iface_stem.as_str() > b.iface_stem.as_str()
            } else if a.method.module != b.method.module {
                a.method.module > b.method.module
            } else if a.method.node != b.method.node {
                a.method.node > b.method.node
            } else {
                a.suffix.as_str() > b.suffix.as_str()
            };
            if !gt {
                break;
            }
            slots.swap(j - 1, j);
            j -= 1;
        }
    }
    let mut h: u64 = FNV_BASIS;
    for i in 0..n {
        if i > 0 {
            let prev = slots.at(i - 1);
            let cur = slots.at(i);
            if prev.iface_stem.as_str() == cur.iface_stem.as_str() && prev.method.module == cur.method.module && prev.method.node == cur.method.node && prev.suffix.as_str() == cur.suffix.as_str() {
                continue;
            }
        }
        let s = slots.at(i);
        h = fnv_cont(h, &s.iface_stem);
        h = (h ^ (s.method.module as u64 << 32 | s.method.node as u64)).wrapping_mul(0x100000001B3u64);
        h = fnv_cont(h, &s.suffix);
        p.dyn_gslots.push(
            loader::DynGenSlot {
                iface_ty: s.iface_ty,
                iface_stem: s.iface_stem.clone(),
                method: s.method,
                targs: s.targs,
                ntargs: s.ntargs,
                suffix: s.suffix.clone(),
            },
        );
    }
    if p.dyn_gslots.len() != 0 {
        p.dyn_gdigest = h;
    }
}

/// Build-driver metadata passed into `run_package_ws` so clean full builds save `.ws_image`.
pub(package) struct WsSaveCfg {
    pub(package) key: u64,
    pub(package) nonce: u64,
    pub(package) taken: i64,
    pub(package) std_dir: String,
    pub(package) std_id: u64,
    pub(package) bt_mt: i64,
    pub(package) bt_id: u64,
    pub(package) mod_co: Vector<wsim::WsCoInfo>,
    pub(package) mod_unique_lint: Vector<Vector<u64>>,
    pub(package) prove_blob: String,
    pub(package) prove_xmod: Set<u64>,
    pub(package) prove_base_k: Vector<u64>,
    pub(package) prove_std_ch: Map<u64, u64>,
    pub(package) prove_read_h: Map<u64, u64>,
}

fn collect_mod_lint_refs(p: &loader::Package, m: usize, out: &mut Set<u64>) {
    if !p.modules[m].has_ast {
        return;
    }
    let nm = p.modules.len();
    let a = p.module_ast_const(m as ModuleId);
    let mrefs = a.method_refs_live();
    for i in 0..mrefs.len() {
        let r = *mrefs.at(i);
        let dm = r.callee.module as usize;
        if r.callee.node != NODE_NONE && !Ast::in_body(r.callee.node) && dm < nm && !p.modules[dm].prelude && !p.in_std(
            dm,
        ) {
            out.insert(r.callee.module as u64 << 32 | r.callee.node as u64);
        }
    }
    let an = a.nnodes();
    for k in 0..an {
        let d = a.resolution_def(a.nth_id(k));
        let dm = d.module as usize;
        if d.node != NODE_NONE && !Ast::in_body(d.node) && dm < nm && !p.modules[dm].prelude && !p.in_std(dm) {
            out.insert(d.module as u64 << 32 | d.node as u64);
        }
    }
}

fn compute_unique_lint_refs(p: &loader::Package, out: &mut Vector<Vector<u64>>) {
    let n = p.modules.len();
    let mut per = Vector::<Vector<u64>>::with_capacity(n);
    let mut cnt = Map::<u64, u32>::new();
    for m in 0..n {
        let mut s = Set::<u64>::new();
        collect_mod_lint_refs(p, m, &mut s);
        let mut v = Vector::<u64>::with_capacity(s.len());
        for k in s.iter() {
            v.push(*k);
            let c = cnt.get(k).map(|x: &u32| *x).unwrap_or(0);
            cnt.insert(*k, c + 1);
        }
        v.sort();
        per.push(v);
    }
    out.truncate(0);
    out.reserve(n);
    for m in 0..n {
        let v = per.at(m);
        let mut u = Vector::<u64>::new();
        for j in 0..v.len() {
            let k = v[j];
            if cnt.get(&k).map(|x: &u32| *x).unwrap_or(0) == 1 {
                u.push(k);
            }
        }
        out.push(u);
    }
}

fn collect_cem_ext(
    cem: &cbe::CEmit,
    d0: usize,
    f0: usize,
    s0: usize,
    g0: usize,
    y0: usize,
    t0: usize,
    c0: usize,
    out: &mut Vector<u64>,
) {
    for i in d0..cem.demand.len() {
        out.push(wsim::ext_key(wsim::EXT_DEMAND, fnv(&cem.demand.at(i).sym)));
    }
    for i in f0..cem.mg.fn_dem.len() {
        let d = *cem.mg.fn_dem.at(i);
        out.push(wsim::ext_key(wsim::EXT_FNDEM, d.module as u64 << 32 | d.node as u64));
    }
    for i in s0..cem.stat_items.len() {
        out.push(wsim::ext_key(wsim::EXT_STAT, fnv(&cem.stat_items.at(i).sym)));
    }
    for i in g0..cem.glue.len() {
        out.push(wsim::ext_key(wsim::EXT_GLUE, fnv(&cem.glue.at(i).sym)));
    }
    for i in y0..cem.mg.dyn_reqs.len() {
        let rq = *cem.mg.dyn_reqs.at(i);
        out.push(wsim::ext_key(wsim::EXT_DYN, skey_mix(rq.pm, rq.t)));
    }
    for i in t0..cem.ti_reqs.len() {
        out.push(wsim::ext_key(wsim::EXT_TI, fnv(&cem.ti_reqs.at(i).sym)));
    }
    for i in c0..cem.ca_reqs.len() {
        out.push(wsim::ext_key(wsim::EXT_CA, fnv(&cem.ca_reqs.at(i).sym)));
    }
}

pub(package) fn cemit_package(
    p: &mut loader::Package,
    testing: bool,
    tplan: &TestPlan,
    live: *const bool,
    target: i32,
    o: &mut CemitOut,
    irkeep: *mut irl::Keep,
) {
    cemit_package_ws(p, testing, tplan, live, target, o, irkeep, null);
}

fn cemit_package_ws(
    p: &mut loader::Package,
    testing: bool,
    tplan: &TestPlan,
    live: *const bool,
    target: i32,
    o: &mut CemitOut,
    irkeep: *mut irl::Keep,
    ws_cfg: *const WsSaveCfg,
) {
    let verbose = stdlib::getenv("SC_CEMIT_STATS") != null;
    let mut tt0 = ticks_ms();
    let mut prd = prb::Probe::new(verbose, stdlib::getenv("SC_BUILD_MEM") != null);
    publish_checkpoint(p, irkeep);
    if p.cir != null {
        unsafe (*(p.cir as *mut iri::Interp)).keep_view_clear();
    }
    let ts9 = ticks_ms();
    p.ensure_sigs();
    let gm9 = prd.start();
    p.scope_extern_items();
    let mut inls = inl::InlineStore::new();
    let ti9 = ticks_ms();
    let mut caps = cap::CaptureStore::new();
    let own_caps = p.cap_store == null;
    if irkeep != null {
        inls.build(p, unsafe &*irkeep);
        if own_caps {
            caps.build(p, unsafe &*irkeep);
        }
    }
    p.inl_store = &inls;
    if own_caps {
        p.cap_store = &caps;
    }
    if verbose {
        eprint(
            "cemit-stage publish: {} ms, sigs: {} ms, inline-store build: {} ms\n",
            ts9 - tt0,
            ti9 - ts9,
            ticks_ms() - ti9,
        );
        let t9 = ticks_ms();
        eprint(
            "cemit-stage inline-store: {} ms, {} callees kept of {} vetted\n",
            t9 - tt0,
            inls.kept.len(),
            inls.keep_ix.len(),
        );
        tt0 = t9;
    }
    // Phase 1: build inline/capture stores and collect the generic instantiation graph from kept bodies.
    let mut g = ig::InstGraph::new(p, irkeep, live);
    g.collect();
    if irkeep != null {
        *unsafe &mut *irkeep = irl::Keep::new();
    }
    finalize_dyn_gen(p, &g);
    if g.faults.len() != 0 {
        report_len_faults(p, &g.faults);
        o.len_faults = true;
    }
    prd.stop(prb::P_GRAPH, gm9);
    if unsafe TS_ON {
        ts_add(TS_IG_BYTES, g.retained_bytes());
    }
    if verbose {
        let t9 = ticks_ms();
        let mut nagg: u64 = 0;
        let mut nfn: u64 = 0;
        for r in 0..g.recs.len() {
            if g.recs.at(r).kind == ig::IG_AGG {
                nagg += 1;
            } else if g.recs.at(r).kind == ig::IG_FN {
                nfn += 1;
            }
        }
        eprint(
            "cemit-stage collect: {} ms, {} records ({} aggregates, {} functions, {} methods), {} bodies walked in {} rounds{}\n",
            t9 - tt0,
            g.recs.len(),
            nagg,
            nfn,
            g.recs.len() as u64 - nagg - nfn,
            g.bodies,
            g.rounds,
            if g.overflow {
                ", budget exhausted"
            } else {
                ""
            },
        );
        tt0 = t9;
    }
    let ian = graph_inst_asserts(p, &mut g);
    if verbose {
        let t9 = ticks_ms();
        eprint("cemit-stage inst-asserts: {} ms, {} instances\n", t9 - tt0, ian);
        tt0 = t9;
    }
    let mut ctfe = Vector::<lw::CtfeRes>::new();
    if testing && stdlib::getenv("SC_LIR") != null && stdlib::getenv("SC_LIR_EVAL") != null {
        let mut ts = Vector::<u64>::new();
        let mut sp = Vector::<bool>::new();
        for i in 0..tplan.cases.len() {
            let tc = tplan.cases[i];
            if tc.wants == 0 {
                ts.push(tc.mod as u64 << 32 | tc.func as u64);
                sp.push(tc.should_panic);
            }
        }
        ctfe = lw::probe_tests(p, &ts, &sp);
    }
    let mut pred = Set::<u64>::new();
    let mut rf = Vector::<DefId>::new();
    {
        reach_roots(p, &g, live, testing, &mut rf);
        let st = if stdlib::env_is("SC_INLINE", "0") || p.native && p.lir_opt && inls.vec_bodies.len() == 0 {
            null
        } else {
            (&inls) as *const inl::InlineStore
        };
        g.reach(&rf, st);
        pred = replace(&mut g.reached, Set::<u64>::new());
    }
    let predp = (&pred) as *const Set<u64>;
    let tuc_root = if testing || p.opt_rep != null {
        String::new()
    } else {
        p.gen_root.clone()
    };
    let shp = tuc::shapes(p, &tuc_root);
    p.release_bodies();
    Global::trim();
    syntax_stats_report(p, "release");
    let mut em = tbe::TuEmit::new(p);
    em.mg.agg_on = true;
    em.mg.fn_pred = predp;
    let mut items = Vector::<tbe::AggItem>::new();
    for m in 0..p.modules.len() {
        if !module_emits(p, live, m) {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let its = a.at_const(a.root).as_data.program.items;
        for i in 0..its.len {
            let nid = a.list(its)[i as usize];
            let n = a.at_const(nid);
            if (n.kind == NodeKind::NODE_STRUCT || n.kind == NodeKind::NODE_ENUM) && a.ext(nid).aggregate.generics.len == 0 {
                items.push(tbe::AggItem { m: m as ModuleId, decl: nid, amod: m as ModuleId, aty: TYPE_NONE });
            }
        }
    }
    for r in 0..g.recs.len() {
        let rec = g.recs.at(r);
        if rec.kind == ig::IG_AGG && rec.aty != TYPE_NONE {
            items.push(tbe::AggItem { m: rec.def.module, decl: rec.def.node, amod: rec.amod, aty: rec.aty });
        }
    }
    for i in 0..items.len() {
        em.emit_fwd(items.at(i));
    }
    for i in 0..items.len() {
        let it = *items.at(i);
        let _ = em.emit_agg(&it);
    }
    bst::mark(bst::B_PLAN);
    ts_phase("graph");
    stage_ms(verbose, &mut tt0, "cemit-stage collect+aggs");
    let mut cem = cbe::CEmit::new(p);
    if let Some(l) = &mut cem.lir {
        l.deref_mut().ctfe = ctfe;
    }
    cem.mg.fn_pred = predp;
    cem.collect_demand = true;
    cem.mg.agg_on = true;
    cem.mg.share_short(&mut em.mg);
    {
        let ne0 = em.env_defined.len();
        for ei in 0..ne0 {
            let h0 = *em.env_defined.at(ei);
            cem.env_skip.insert(h0, 1);
        }
    }
    let mut ext_incs = String::new();
    let mut gated_incs = String::new();
    let mut xhdrs = Vector::<XHdr>::new();
    cemit_extern_includes(p, &mut ext_incs, &mut gated_incs, &mut cem.ext_backed, &mut xhdrs);
    let mut ext_keys = Vector::<u64>::new();
    for k in cem.ext_backed.iter() {
        ext_keys.push(*k);
    }
    let mut dow = DropCtx::new(p);
    let mut lw_cache = Map::<u64, u64>::new();
    let mut lws = Vector::<irl::Lowerer>::new();
    let mut cl_cache = Map::<u64, u64>::new();
    let mut clws = Vector::<irl::Lowerer>::new();
    let mut acc = SeedAcc::new(TuBufs::new(p.modules.len()));
    let mut src_total: usize = 0;
    {
        let mut est_nodes: usize = 0;
        for m in 0..p.modules.len() {
            if p.modules[m].has_ast {
                est_nodes += p.modules[m].ast.get_ref().nnodes();
            }
            if module_emits(p, live, m) {
                if !p.native {
                    acc.ch.bufs.index_mut(m).reserve(2 * p.modules[m].source.len());
                }
                src_total += p.modules[m].source.len();
            }
        }
        if !p.native {
            acc.ch.bufs.index_mut(p.modules.len()).reserve(src_total / 4);
        }
        acc.protos.reserve(est_nodes);
    }
    let mut salt = Vector::<u64>::new();
    salt.resize_default(p.modules.len());
    for k in pred.iter() {
        let m = (*k >> 32) as usize;
        if m < salt.len() {
            salt.set(m, salt[m].wrapping_add(skey_mix(0x9E3779B97F4A7C15u64, *k)));
        }
    }
    let mut tuc = tuc::tuc_setup(
        p,
        shp,
        live,
        &salt,
        target,
        &tuc_root,
        if p.native {
            src_total / 4
        } else {
            2 * src_total
        },
        &g,
        &rf,
    );
    let mut held = Vector::<Option<lhold::Rec>>::new();
    nat_trust(p, &mut tuc, &mut held, &mut o.nat_rec);
    for m in 0..o.tuc_force_miss.len() {
        if o.tuc_force_miss[m] && m < tuc.hit.len() && tuc.hit[m] {
            tuc.hit.set(m, false);
            held.set(m, Option::<lhold::Rec>::None);
        }
    }
    let par9 = p.jobs != 1 && p.modules.len() > 1;
    let nworkers9 = if par9 {
        p.jobs.max(1) as usize
    } else {
        1
    };
    let dslots = UnsafeCell::<Vector<Option<DropCtx>>>::new(Vector::<Option<DropCtx>>::with_capacity(nworkers9));
    for _ in 0..nworkers9 {
        unsafe (*dslots.get()).push(Option::<DropCtx>::None);
    }
    let ws_track = ws_cfg != null && !testing && p.native && !p.lir_opt && p.lint_warnings == 0 && p.gen_root.len() != 0;
    let mut ws_mod_refs = Vector::<Vector<u64>>::new();
    if ws_track {
        ws_mod_refs.resize_default(p.modules.len());
    }
    if par9 {
        set_stage_locks(p, true);
        cem.prepare_shared();
        let mut shards = Vector::<SeedShard>::with_capacity(p.modules.len());
        let mut active_mods = Vector::<usize>::new();
        for m in 0..p.modules.len() {
            let used = module_emits(p, live, m) && !(tuc.on && tuc.hit[m]);
            let buf = if used {
                replace(acc.ch.bufs.index_mut(m), String::new())
            } else {
                String::new()
            };
            let mut sh = SeedShard::new(&cem, TuBufs::one(m, buf), used, &em.env_defined, &ext_keys, m as i64, predp);
            sh.cem.mg.share_short(&mut em.mg);
            sh.cem.mg.rec_on = used && tuc.on;
            shards.push(sh);
            if used {
                active_mods.push(m);
            }
        }
        let launched9 = active_mods.len() as i64;
        if active_mods.len() != 0 {
            let mctl = tctl::Ctl::new(tctl::budget_from_env());
            let mut gs = sch::Jobs::independent(active_mods.len());
            gs.sort_cost = true;
            for j in 0..active_mods.len() {
                let m = active_mods[j];
                let est9 = p.modules[m].source.len() as u64 * 12 + (1u64 << 20);
                gs.cost[j] = est9;
                gs.est[j] = est9;
            }
            let mut sctx = SeedPoolCtx {
                p: p,
                g: &mut g,
                shards: shards.index_mut(0),
                mods: active_mods.as_ptr(),
                dslots: dslots.get(),
                testing: testing,
                verbose: verbose,
            };
            sch::run_jobs_workers(&mut gs, p.jobs, cemit_seed_job_w, &mut sctx, &mctl);
        }
        if verbose {
            eprint("cemit-frontier seed: {} tasks\n", launched9);
        }
        let mut nb9: usize = 0;
        for m in 0..shards.len() {
            nb9 += shards.at(m).cem.lir_bodies();
        }
        cem.lir_reserve(nb9);
        for m in 0..p.modules.len() {
            let eligible9 = module_emits(p, live, m);
            if !eligible9 {
                if tuc.on {
                    tuc.sec_void(m);
                }
                continue;
            }
            let (wd0, wf0, ws0, wg0, wy0, wt0, wc0) = (
                cem.demand.len(),
                cem.mg.fn_dem.len(),
                cem.stat_items.len(),
                cem.glue.len(),
                cem.mg.dyn_reqs.len(),
                cem.ti_reqs.len(),
                cem.ca_reqs.len()
            );
            if tuc.on && tuc.hit[m] {
                cemit_seed_master(
                    p,
                    &mut cem,
                    &mut g,
                    &mut dow,
                    &mut cl_cache,
                    &mut clws,
                    m,
                    testing,
                    verbose,
                    &mut tuc,
                    &mut acc,
                );
                if ws_track {
                    collect_cem_ext(&cem, wd0, wf0, ws0, wg0, wy0, wt0, wc0, ws_mod_refs.index_mut(m));
                }
                continue;
            }
            let o = shards.index_mut(m);
            if !o.used {
                continue;
            }
            if tuc.on {
                let zero = RecMark { seg: 0, aux: 0, efwd: 0, eh: 0, hedge: 0, tn: 0 };
                rec_close(p, &mut o.cem, &zero, m, o.acc.ch.bufs.at(0).as_str(), &mut o.deps, &mut tuc);
            }
            acc.absorb_seed(&mut o.acc, m);
            cem.pr.merge(&o.cem.pr);
            cemit_seed_merge(&mut cem, o, m as u64);
            if ws_track {
                collect_cem_ext(&cem, wd0, wf0, ws0, wg0, wy0, wt0, wc0, ws_mod_refs.index_mut(m));
            }
        }
        set_stage_locks(p, false);
    } else {
        for m in 0..p.modules.len() {
            if !module_emits(p, live, m) {
                if tuc.on {
                    tuc.sec_void(m);
                }
                continue;
            }
            let (wd0, wf0, ws0, wg0, wy0, wt0, wc0) = (
                cem.demand.len(),
                cem.mg.fn_dem.len(),
                cem.stat_items.len(),
                cem.glue.len(),
                cem.mg.dyn_reqs.len(),
                cem.ti_reqs.len(),
                cem.ca_reqs.len()
            );
            cemit_seed_master(
                p,
                &mut cem,
                &mut g,
                &mut dow,
                &mut cl_cache,
                &mut clws,
                m,
                testing,
                verbose,
                &mut tuc,
                &mut acc,
            );
            if ws_track {
                collect_cem_ext(&cem, wd0, wf0, ws0, wg0, wy0, wt0, wc0, ws_mod_refs.index_mut(m));
            }
        }
    }
    let (ws_dd0, ws_df0, ws_ds0, ws_dg0, ws_dy0, ws_dt0, ws_dc0) = (
        cem.demand.len(),
        cem.mg.fn_dem.len(),
        cem.stat_items.len(),
        cem.glue.len(),
        cem.mg.dyn_reqs.len(),
        cem.ti_reqs.len(),
        cem.ca_reqs.len()
    );
    tuc.raw = String::new();
    stage_ms(verbose, &mut tt0, "cemit-stage seed");
    for i in 0..em.mg.fn_dem.len() {
        cem.mg.fn_take(*em.mg.fn_dem.at(i));
    }
    em.mg.fn_dem.truncate(0);
    let mut tw_ok: u64 = 0;
    let mut tw_skip: u64 = 0;
    if testing && tplan.ok && tplan.cases.len() != 0 {
        for ci in 0..tplan.cases.len() {
            let tc = tplan.cases[ci];
            let suite = tc.suite.node != NODE_NONE;
            let fxi = if suite {
                tc.suite_init
            } else {
                tplan.fx_init[tc.mod as usize]
            };
            let fxf = if suite {
                tc.suite_free
            } else {
                tplan.fx_free[tc.mod as usize]
            };
            cem.out.clear();
            if cem.emit_test_wrapper(tc.mod, tc.func, tc.wants, fxi, fxf, tplan.genv_mod, tplan.genv_init) {
                tw_ok += 1;
                acc.chunk(tc.mod, tc.mod, &cem.out, false, &mut cem.mg.rec);
                cem.lir_test_wrapper(tc.mod, tc.func, tc.wants, fxi, fxf);
                cem.lir_claim(tc.mod, "a test wrapper", false);
            } else {
                tw_skip += 1;
                eprint("cemit-test-miss: {}\n", cem.err);
            }
        }
        if tplan.genv_init != NODE_NONE {
            cem.out.clear();
            if cem.emit_test_genv(tplan.genv_mod, tplan.genv_init, tplan.genv_free) {
                tw_ok += 1;
                acc.chunk(tplan.genv_mod, tplan.genv_mod, &cem.out, false, &mut cem.mg.rec);
                cem.lir_test_genv(tplan.genv_mod, tplan.genv_init, tplan.genv_free);
                cem.lir_claim(tplan.genv_mod, "the test environment", false);
            } else {
                tw_skip += 1;
                eprint("cemit-test-miss: {}\n", cem.err);
            }
        }
        if verbose {
            eprint("cemit-tests: {} wrappers, {} skipped\n", tw_ok, tw_skip);
        }
    }
    let mut done = Map::<u64, u64>::new();
    let mut cfs = Vector::<cfl::CFlow>::new();
    let mut cf_ok = Vector::<bool>::new();
    let mut sa_seen = Map::<u64, u64>::new();
    let mut dsk = Vector::<u64>::new();
    let mut gi9: usize = 0;
    let mut reasons = Vector::<str<'static>>::new();
    let mut rcounts = Vector::<u64>::new();
    cem.mg.mark_ctx = -1;
    if par9 {
        set_stage_locks(p, true);
    }
    let mut qi: usize = 0;
    let mut dwaves: u64 = 0;
    let mut dtasks: u64 = 0;
    let mut dslices: u64 = 0;
    let mut fi: usize = 0;
    loop {
        while (qi < cem.demand.len() || gi9 < cem.glue.len()) && qi < DEMAND_CAP {
            cemit_drain_glue(&mut cem, &mut gi9, &mut acc, verbose);
            if qi >= cem.demand.len() {
                continue;
            }
            if !par9 {
                let di0 = qi;
                qi += 1;
                cemit_drain_demand(
                    p,
                    &mut cem,
                    &mut g,
                    &mut dow,
                    &mut lw_cache,
                    &mut lws,
                    &mut cl_cache,
                    &mut clws,
                    &mut cfs,
                    &mut cf_ok,
                    &mut done,
                    &mut dsk,
                    &mut sa_seen,
                    di0,
                    verbose,
                    &mut acc,
                    &mut reasons,
                    &mut rcounts,
                );
                continue;
            }
            dwaves += 1;
            let len0 = cem.demand.len();
            let mut widx = Vector::<u64>::new();
            let mut wli = Vector::<u64>::new();
            let mut wdef = Vector::<u64>::new();
            let mut wkey = Vector::<u64>::new();
            let mut wave_seen = Map::<u64, u64>::new();
            let mut newdefs = Vector::<u64>::new();
            let mut newsyms = Vector::<String>::new();
            let mut newdef_seen = Map::<u64, u64>::new();
            for j in qi..len0 {
                let dkj = demand_key(&cem, &mut dsk, j);
                let seenj = done.contains_key(&dkj);
                if seenj {
                    continue;
                }
                let wavedup = wave_seen.contains_key(&dkj);
                if wavedup {
                    continue;
                }
                wave_seen.insert(dkj, 1);
                let jd = cem.demand.at(j).def;
                let jkey = jd.module as u64 << 32 | jd.node as u64;
                let base = switch lw_cache.get(&skey_mix(0, jkey)) {
                    Some(v) => *v,
                    None => 0xFFFFFFFFFFFFFFFEu64,
                };
                if base == 0xFFFFFFFFFFFFFFFFu64 {
                    continue;
                }
                if base == 0xFFFFFFFFFFFFFFFEu64 {
                    let nds = newdef_seen.contains_key(&jkey);
                    if !nds {
                        newdef_seen.insert(jkey, 1);
                        newdefs.push(jkey);
                        newsyms.push(cem.demand.at(j).sym.clone());
                    }
                }
                widx.push(j as u64);
                wli.push(base);
                wdef.push(jkey);
                wkey.push(dkj);
            }
            if newdefs.len() != 0 {
                let nd = newdefs.len();
                let mut res9 = Vector::<irl::Lowerer>::new();
                let mut cfr9 = Vector::<cfl::CFlow>::new();
                let mut oks9 = Vector::<bool>::new();
                for _i in 0..nd {
                    res9.push(irl::Lowerer::new(p, 0, NODE_NONE));
                    cfr9.push(cfl::CFlow::new_empty());
                    oks9.push(false);
                }
                cemit_low_launch(p, &mut g, dslots.get(), &newdefs, &mut res9, &mut cfr9, &mut oks9, p.jobs);
                for i in 0..nd {
                    let jkey = newdefs[i];
                    if oks9[i] {
                        while cfs.len() < lws.len() {
                            cfs.push(cfl::CFlow::new_empty());
                            cf_ok.push(false);
                        }
                        let slot = lws.len() as u64;
                        count_template(&res9.at(i).body, &mut prd);
                        lws.push(replace(res9.index_mut(i), irl::Lowerer::new(p, 0, NODE_NONE)));
                        cfs.push(replace(cfr9.index_mut(i), cfl::CFlow::new_empty()));
                        cf_ok.push(true);
                        lw_cache.insert(skey_mix(0, jkey), slot);
                    } else {
                        eprint("inst-lower-fail: `{}` {}\n", newsyms.at(i).as_str(), "");
                        lw_cache.insert(skey_mix(0, jkey), 0xFFFFFFFFFFFFFFFFu64);
                    }
                }
            }
            {
                let mut w2 = Vector::<u64>::new();
                let mut l2 = Vector::<u64>::new();
                let mut k2 = Vector::<u64>::new();
                for i in 0..widx.len() {
                    let mut li9 = wli[i];
                    if li9 == 0xFFFFFFFFFFFFFFFEu64 {
                        li9 = (switch lw_cache.get(&skey_mix(0, wdef[i])) {
                            Some(v) => *v,
                            None => 0xFFFFFFFFFFFFFFFFu64,
                        });
                    }
                    if li9 == 0xFFFFFFFFFFFFFFFFu64 {
                        continue;
                    }
                    w2.push(widx[i]);
                    l2.push(li9);
                    k2.push(wkey[i]);
                }
                widx = w2;
                wli = l2;
                wkey = k2;
            }
            let mut nsl9: usize = 1;
            if p.jobs >= 2 && widx.len() > 1 {
                nsl9 = p.jobs as usize * 4;
                if nsl9 > widx.len() {
                    nsl9 = widx.len();
                }
            }
            let mut sbounds = Vector::<u64>::new();
            for i in 0..nsl9 {
                sbounds.push((widx.len() * (i + 1) / nsl9) as u64);
            }
            cem.prepare_shared();
            let mut dsh = Vector::<SeedShard>::with_capacity(nsl9);
            for _i in 0..nsl9 {
                let mut sh = SeedShard::new(&cem, TuBufs::new(0), true, &em.env_defined, &ext_keys, -1, predp);
                sh.cem.mg.share_short(&mut em.mg);
                dsh.push(sh);
            }
            dtasks += widx.len() as u64;
            dslices += nsl9 as u64;
            cemit_drain_launch(
                p,
                &mut g,
                dslots.get(),
                &mut cem,
                &lws,
                &cfs,
                &lw_cache,
                &cl_cache,
                &clws,
                &mut dsh,
                &sbounds,
                &widx,
                &wli,
                verbose,
            );
            let mut wcur: usize = 0;
            let mut nb9: usize = 0;
            for k9 in 0..dsh.len() {
                nb9 += dsh.at(k9).cem.lir_bodies();
            }
            cem.lir_reserve(nb9);
            let mut scur: usize = 0;
            let mut slo: usize = 0;
            for j in qi..len0 {
                cemit_drain_glue(&mut cem, &mut gi9, &mut acc, verbose);
                let tasked = wcur < widx.len() && widx[wcur] == j as u64;
                if !tasked {
                    cemit_drain_demand(
                        p,
                        &mut cem,
                        &mut g,
                        &mut dow,
                        &mut lw_cache,
                        &mut lws,
                        &mut cl_cache,
                        &mut clws,
                        &mut cfs,
                        &mut cf_ok,
                        &mut done,
                        &mut dsk,
                        &mut sa_seen,
                        j,
                        verbose,
                        &mut acc,
                        &mut reasons,
                        &mut rcounts,
                    );
                    continue;
                }
                let d_ord = wcur - slo;
                let dkj = wkey[wcur];
                wcur += 1;
                {
                    let jd = cem.demand.at(j).def;
                    let af = &p.module_ast_const(jd.module).assert_fns;
                    if af.len() != 0 && af.contains(&jd.node) {
                        let jsubs = mbe::subs_copy(&cem.demand.at(j).subs);
                        cemit_inst_asserts(p, &mut cem.mg, jd, &jsubs, dkj, &mut sa_seen);
                    }
                }
                {
                    let o = dsh.index_mut(scur);
                    let ma = if d_ord == 0 {
                        cap_zero()
                    } else {
                        *o.dmarks.at(d_ord - 1)
                    };
                    let mb = *o.dmarks.at(d_ord);
                    let out9 = o.douts[d_ord];
                    if out9 == 3 {
                        let mut lw9 = irl::Lowerer::new(p, cem.demand.at(j).def.module, cem.demand.at(j).def.node);
                        let js9 = mbe::subs_copy(&cem.demand.at(j).subs);
                        for k9 in 0..js9.len() {
                            let sb9 = *js9.at(k9);
                            lw9.env.push(irl::LSub { pm: sb9.pm, pnode: sb9.pnode, am: sb9.am, at: sb9.at });
                        }
                        let _ = lw9.lower_fn(cem.demand.at(j).def.node);
                        cemit_inst_error(p, cem.demand.at(j).def, &js9, &lw9);
                    }
                    if out9 == 0 || out9 == 3 {
                        done.insert(dkj, 1);
                        acc.inst_ok += 1;
                        let vix = o.dvix[d_ord];
                        if vix != 0xFFFFFFFFFFFFFFFFu64 && o.dvkeys[vix as usize] != 0 {
                            let zk = o.dvkeys[vix as usize];
                            let zseen = lw_cache.contains_key(&zk);
                            if !zseen && o.dvars.at(vix as usize).body.blocks_len() != 0 {
                                while cfs.len() < lws.len() {
                                    cfs.push(cfl::CFlow::new_empty());
                                    cf_ok.push(false);
                                }
                                let slot = lws.len() as u64;
                                let mv9 = replace(o.dvars.index_mut(vix as usize), irl::Lowerer::new(p, 0, NODE_NONE));
                                let mut cf9 = cfl::CFlow::new_empty();
                                if !p.native {
                                    cf9.build_into(&mv9.body);
                                }
                                lws.push(mv9);
                                cfs.push(cf9);
                                cf_ok.push(true);
                                lw_cache.insert(zk, slot);
                            }
                        }
                        for k2 in ma.dclo as usize..mb.dclo as usize {
                            let ckey = o.dclo_keys[k2];
                            let cseen = cl_cache.contains_key(&ckey);
                            if !cseen {
                                let lw9 = replace(o.dclo.index_mut(k2), irl::Lowerer::new(p, 0, NODE_NONE));
                                if lw9.body.blocks_len() != 0 {
                                    let slot = clws.len() as u64;
                                    clws.push(lw9);
                                    cl_cache.insert(ckey, slot);
                                } else {
                                    cl_cache.insert(ckey, 0xFFFFFFFFFFFFFFFFu64);
                                }
                            }
                        }
                        let oc = &o.acc.ch;
                        let base9 = acc.ch.bufs.at(acc.ch.n).len() as u64;
                        for k2 in ma.chunks as usize..mb.chunks as usize {
                            acc.ch.chunk_mod.push(oc.chunk_mod[k2]);
                            acc.ch.chunk_own.push(oc.chunk_own[k2]);
                            acc.ch.chunk_off.push(oc.chunk_off[k2] - ma.bodies + base9);
                            acc.ch.chunk_end.push(oc.chunk_end[k2] - ma.bodies + base9);
                        }
                        acc.ch.bufs.index_mut(acc.ch.n).push_str(
                            oc.bufs.at(0).as_str().slice(ma.bodies as usize, mb.bodies as usize),
                        );
                        acc.protos.push_str(o.acc.protos.as_str().slice(ma.protos as usize, mb.protos as usize));
                        acc.take_envs(&mut o.acc, ma.envn as usize, mb.envn as usize);
                        cemit_seed_merge_range(&mut cem, o, &ma, &mb);
                    } else if out9 == 1 {
                        acc.inst_skip += 1;
                    } else {
                        if verbose {
                            eprint("inst-emit-fail: `{}` {}\n", cem.demand.at(j).sym.as_str(), o.derrs[d_ord]);
                        }
                        let mut found = false;
                        for r2 in 0..reasons.len() {
                            if reasons[r2] == o.derrs[d_ord] {
                                rcounts.set(r2, rcounts[r2] + 1);
                                found = true;
                                break;
                            }
                        }
                        if !found {
                            reasons.push(o.derrs[d_ord]);
                            rcounts.push(1);
                        }
                    }
                }
                if scur < sbounds.len() && wcur == sbounds[scur] as usize {
                    let o = dsh.index_mut(scur);
                    acc.clos_ok += o.acc.clos_ok;
                    acc.clos_skip += o.acc.clos_skip;
                    cem.pr.merge(&o.cem.pr);
                    cemit_seed_merge_um(&mut cem, o);
                    slo = wcur;
                    scur += 1;
                }
            }
            qi = len0;
        }
        if qi >= DEMAND_CAP || fi >= cem.mg.fn_dem.len() {
            break;
        }
        while fi < cem.mg.fn_dem.len() {
            let d = *cem.mg.fn_dem.at(fi);
            fi += 1;
            if !module_emits(p, live, d.module as usize) {
                continue;
            }
            cem.mg.mark_ctx = d.module;
            cemit_seed_fn(
                p,
                &mut cem,
                &mut g,
                &mut dow,
                &mut cl_cache,
                &mut clws,
                d.module as usize,
                d.node,
                testing,
                verbose,
                &mut acc,
            );
        }
        cem.mg.mark_ctx = -1;
    }
    if qi < cem.demand.len() || gi9 < cem.glue.len() {
        eprint("error: more than {} generic instance demands; the rest are not emitted\n", DEMAND_CAP);
        acc.glue_skip += (cem.glue.len() - gi9) as u64;
    }
    if par9 {
        set_stage_locks(p, false);
    }
    {
        let mut fseen = Map::<u64, u64>::new();
        for di9 in 0..cem.demand.len() {
            let fk9 = demand_key(&cem, &mut dsk, di9);
            let emitted9 = done.contains_key(&fk9);
            let counted9 = fseen.contains_key(&fk9);
            if !emitted9 && !counted9 {
                fseen.insert(fk9, 1);
                acc.inst_skip += 1;
            }
        }
    }
    stage_ms(verbose, &mut tt0, "cemit-stage drain");
    {
        let dv = unsafe &mut *dslots.get();
        for i in 0..dv.len() {
            switch dv.index_mut(i) {
                Some(d9) => {
                    prd.merge(&d9.pr);
                    if unsafe TS_ON {
                        ts_add(TS_XM_BYTES, d9.inl.xm_bytes());
                    }
                },
                None => {},
            }
        }
        dv.clear();
    }
    let mut si_names = Vector::<String>::new();
    let mut si_defs = Vector::<String>::new();
    let mut si_packs = Vector::<mbe::WrapReq>::new();
    o.skips += cemit_simd_entries(p, &mut cem, &mut g, &mut dow, &ext_keys, &mut si_names, &mut si_defs, &mut si_packs);
    g = ig::InstGraph::new(p, null, live);
    if verbose {
        if dwaves != 0 {
            eprint("cemit-frontier inst: {} waves, {} tasks, {} slices\n", dwaves, dtasks, dslices);
        }
        cemit_relower_census(p, &cem, &lws, &lw_cache, &done, &mut prd);
    }
    if verbose {
        eprint(
            "cemit-tu-inst: {} seeds ({} predicted, {} late, {} skipped), {} instances, {} inst-skipped, {} demanded, {} closures ({} skipped), {} glue ({} skipped)\n",
            acc.seeds,
            pred.len(),
            fi,
            acc.seed_skip,
            acc.inst_ok,
            acc.inst_skip,
            cem.demand.len(),
            acc.clos_ok,
            acc.clos_skip,
            acc.glue_ok,
            acc.glue_skip,
        );
    }
    for r2 in 0..reasons.len() {
        if reasons[r2] != cbe::inst_depth_why() && !o.len_faults {
            eprint("cemit-tu-inst-miss: {} x{}\n", reasons[r2], rcounts[r2]);
        }
    }
    o.skips += acc.seed_skip + acc.inst_skip + acc.clos_skip + acc.glue_skip + tw_skip;
    if acc.have_main && acc.main_argv && !testing {
        let mut sn9 = String::new();
        cem.sentinel(1, &mut sn9);
    }
    let mut macros_out = String::new();
    if !p.native {
        let mut mac_ok: u64 = 0;
        let mut mac_skip: u64 = 0;
        for m9 in 0..p.modules.len() {
            if !p.modules[m9].has_ast {
                continue;
            }
            let a9 = p.module_ast_const(m9 as ModuleId);
            let its9 = a9.at_const(a9.root).as_data.program.items;
            for i9 in 0..its9.len {
                let nid9 = a9.list(its9)[i9 as usize];
                let n9 = a9.at_const(nid9);
                if n9.kind != NodeKind::NODE_STRUCT || a9.ext(nid9).aggregate.generics.len == 0 {
                    continue;
                }
                if a9.attr_of(nid9, AttrKind::ATTR_EMIT_MACRO) == null {
                    continue;
                }
                let mut mb_dec = String::new();
                let mut mb_def = String::new();
                cem.mg.macro_on = true;
                let mut okm = true;
                mb_dec.push_str("typedef struct NAME NAME;\nstruct NAME {\n");
                let fs9 = a9.ext(nid9).aggregate.members;
                for j9 in 0..fs9.len {
                    if !okm {
                        break;
                    }
                    let fid = a9.list(fs9)[j9 as usize];
                    if a9.at_const(fid).kind != NodeKind::NODE_FIELD {
                        continue;
                    }
                    let mut fnm = String::new();
                    cem.mg.ident(
                        m9 as ModuleId,
                        a9.at_const(a9.at_const(fid).as_data.field.name).as_data.name.text,
                        &mut fnm,
                    );
                    mb_dec.push_str("  ");
                    okm = cem.mg.ctype(m9 as ModuleId, a9.type_of(a9.at_const(fid).as_data.field.ty), &fnm, &mut mb_dec);
                    mb_dec.push_str(";\n");
                }
                mb_dec.push_str("};\n");
                for j9 in 0..its9.len {
                    if !okm {
                        break;
                    }
                    let eid = a9.list(its9)[j9 as usize];
                    let en = a9.at_const(eid);
                    if en.kind != NodeKind::NODE_EXTEND || a9.ext(eid).extend_def.generics.len == 0 {
                        continue;
                    }
                    if a9.ext(eid).extend_def.interface_type != NODE_NONE {
                        continue;
                    }
                    if a9.resolution(a9.ext(eid).extend_def.target_type) != nid9 {
                        continue;
                    }
                    let ms9 = a9.ext(eid).extend_def.items;
                    for k9 in 0..ms9.len {
                        if !okm {
                            break;
                        }
                        let mid9 = a9.list(ms9)[k9 as usize];
                        let mn9 = a9.at_const(mid9);
                        if mn9.kind != NodeKind::NODE_FUNCTION || a9.ext(mid9).function.generics.len != 0 || a9.ext(
                            mid9,
                        ).function.returns.len > 1 {
                            continue;
                        }
                        if a9.ext(mid9).function.body == NODE_NONE {
                            continue;
                        }
                        let mut mlw = irl::Lowerer::new(p, m9 as ModuleId, mid9);
                        if !mlw.lower_fn(mid9) {
                            okm = false;
                            break;
                        }
                        dow.apply_drops_of(&mut mlw, false);
                        let mut msym = String::from_str("NAME");
                        msym.push_byte(1);
                        msym.push_str("__");
                        cem.mg.ident(m9 as ModuleId, a9.at_const(a9.ext_name(mid9)).as_data.name.text, &mut msym);
                        cem.out.clear();
                        cem.fn_attrs.truncate(0);
                        cem.fs = p.fn_set(m9 as ModuleId, mid9);
                        cemit_fn_attrs(p, m9 as ModuleId, mid9, &mlw.body, cem.fs, &mut cem.fn_attrs);
                        if cem.emit_fn(&mlw.body, &msym) {
                            cbe::proto_of(&cem.out, &mut mb_dec);
                            mb_def.push_string(&cem.out);
                        } else {
                            okm = false;
                        }
                    }
                }
                cem.mg.macro_on = false;
                if okm {
                    let mut stem = String::new();
                    macro_stem(&mut cem.mg, m9 as ModuleId, a9.at_const(a9.ext_name(nid9)).as_data.name.text, &mut stem);
                    macros_out.push_str("#define ");
                    macros_out.push_string(&stem);
                    macros_out.push_str("_DECLARE(");
                    macro_params(p, &mut cem.mg, m9 as ModuleId, a9.ext(nid9).aggregate.generics, &mut macros_out);
                    macro_finish(&mb_dec, &mut macros_out);
                    macros_out.push_str("#define ");
                    macros_out.push_string(&stem);
                    macros_out.push_str("_DEFINE(");
                    macro_params(p, &mut cem.mg, m9 as ModuleId, a9.ext(nid9).aggregate.generics, &mut macros_out);
                    macro_finish(&mb_def, &mut macros_out);
                    mac_ok += 1;
                } else {
                    mac_skip += 1;
                }
            }
        }
        if verbose && (mac_ok != 0 || mac_skip != 0) {
            eprint("cemit-macros: {} templates, {} skipped\n", mac_ok, mac_skip);
        }
        o.skips += mac_skip;
    }
    stage_ms(verbose, &mut tt0, "cemit-stage macros");
    {
        for i in 0..em.mg.dyn_reqs.len() {
            let rq = *em.mg.dyn_reqs.at(i);
            cem.mg.dyn_reqs.push(rq);
        }
        let mut di: usize = 0;
        cem.mg.mark_ctx = -1;
        while di < cem.mg.dyn_reqs.len() {
            let rq = *cem.mg.dyn_reqs.at(di);
            let _ = cem.dyn_request(rq.pm, rq.t);
            di += 1;
        }
    }
    let mut cdit = iri::interp_new(p);
    cdit.parent = p.cir as *const iri::Interp;
    cdit.reads = p.ce_reads.get();
    cdit.vals = p.ce_vals.get();
    cdit.breads = p.ce_breads.get();
    if cdit.parent != null {
        let par = unsafe &*cdit.parent;
        cdit.build_steps = par.build_steps;
        cdit.build_mem = par.build_mem;
    }
    let mut cdefs = Segs::keeping(!p.native);
    let mut cd_own9: ModuleId = 0;
    {
        let mut cd_ok: u64 = 0;
        let mut cd_skip: u64 = 0;
        for m in 0..p.modules.len() {
            if !p.modules[m].has_ast {
                continue;
            }
            let a = p.module_ast_const(m as ModuleId);
            for k in 0..a.attrs.len() {
                let at = *a.attrs.at(k);
                let keep = at.kind == AttrKind::ATTR_USED as u8 || at.kind == AttrKind::ATTR_EXPORT as u8 || at.kind == AttrKind::ATTR_UNSAFE as u8 && (at.arg & UNSAFE_LINK_SECTION) != 0 && !(p.lib_exports_c && p.is_rt(
                    m as ModuleId,
                ));
                if keep && a.at_const(at.owner).kind == NodeKind::NODE_CONST && !a.at_const(at.owner).as_const_def().is_extern {
                    cem.mg.mark_ctx = mbe::CTX_INST | emit_owner(p, m as ModuleId) as i64;
                    let _ = cem.stat_item(DefId { module: m as ModuleId, node: at.owner });
                }
            }
        }
        let mut ci: usize = 0;
        while ci < cem.stat_items.len() {
            let si = ci;
            ci += 1;
            let em2 = cem.stat_items.at(si).em;
            let cdef = cem.stat_items.at(si).def;
            cdefs.close(cd_own9);
            cd_own9 = emit_owner(p, cdef.module);
            cem.mg.mark_ctx = mbe::CTX_INST | cd_own9 as i64;
            let csym = cem.stat_items.at(si).sym.clone();
            let cda = p.module_ast_const(cdef.module);
            let cdn = cda.at_const(cdef.node);
            let mut csec = String::new();
            let cua = cda.attr_ref(cdef.node, AttrKind::ATTR_UNSAFE);
            let sec = switch cua {
                Some(a) => (a.arg & UNSAFE_LINK_SECTION) != 0,
                None => false,
            };
            if sec || cda.attr_ref(cdef.node, AttrKind::ATTR_USED).is_some() {
                csec.push_str("__attribute__((used");
                if sec {
                    let ss = cua.unwrap().str_span;
                    csec.push_str(", section(\"");
                    csec.push_str(
                        p.modules[cdef.module as usize].source.as_str().slice(ss.start as usize, ss.end as usize),
                    );
                    csec.push_str("\")");
                }
                csec.push_str(")) ");
                if sec {
                    csec.push_str("SC_SECTION_DATA ");
                }
            }
            if cdn.kind == NodeKind::NODE_CONST && cdn.as_const_def().is_extern {
                continue;
            }
            let csp = if cdn.kind == NodeKind::NODE_CONST {
                cda.at_const(cdn.as_data.const_def.name).as_data.name.text
            } else {
                cdn.span
            };
            let crefuse = cbe::Refusal {
                m: cdef.module,
                start: csp.start,
                end: csp.end,
                why: "a constant value that cannot be materialized as static data",
            };
            if cdn.kind != NodeKind::NODE_CONST || cdn.as_data.const_def.value == NODE_NONE {
                cem.refused.push(crefuse);
                cd_skip += 1;
                continue;
            }
            let cty = cem.stat_items.at(si).ty;
            let mut al9 = String::new();
            cem.stat_specs(cdef, em2, cty, &mut al9);
            csec.push_string(&al9);
            let cargs = &cem.stat_items.at(si).args;
            let mut cpm: [ModuleId; 8] = [[0] = 0];
            let mut cpn: [NodeId; 8] = [[0] = NODE_NONE];
            let mut cam: [ModuleId; 8] = [[0] = 0];
            let mut cat: [TypeId; 8] = [[0] = TYPE_NONE];
            for k in 0..cargs.len() {
                cpm[k] = cargs.at(k).pm;
                cpn[k] = cargs.at(k).pnode;
                cam[k] = cargs.at(k).am;
                cat[k] = cargs.at(k).at;
            }
            let mut v = if cargs.len() == 0 {
                cdit.eval_const_in(cdef.module, cdef.node)
            } else {
                cdit.eval_const_inst(cdef.module, cdef.node, &cpm[0], &cpn[0], &cam[0], &cat[0], cargs.len())
            };
            if v.kind == iri::IV_NONE && cargs.len() != 0 {
                let why = if cdit.trap_get().len() != 0 {
                    cdit.trap_detail()
                } else {
                    "the initializer does not fold to a constant"
                };
                let csrc = p.modules[cdef.module as usize].source.as_str();
                let mut errs = diag::Errors::new();
                errs.emit(
                    dc::CONSTANT_CANNOT_EVALUATED_COMPILE_TIME_INSTANCE,
                    csp.start,
                    csp.end - csp.start,
                    format(
                        "constant '{}' cannot be evaluated at compile time for an instance: {}",
                        csrc.slice(csp.start as usize, csp.end as usize),
                        why,
                    ),
                );
                errs.finalize(csrc, &p.modules[cdef.module as usize].file);
                errs.log();
                p.ok = false;
                continue;
            }
            if v.kind == iri::IV_PTR && v.i != 0 || v.kind == iri::IV_FN || cdit.c_zero(v) {
                v = cdit.cell_of(v, em2, cty);
            }
            let mut lro = false;
            let mut ltls = false;
            let mut lal: u64 = 0;
            if cem.lir.is_some() {
                lro = cem.stat_ro(cdef, em2, cty);
                ltls = cda.attr_ref(cdef.node, AttrKind::ATTR_THREAD_LOCAL).is_some();
                if let Some(at) = cda.attr_ref(cdef.node, AttrKind::ATTR_ALIGN) {
                    lal = if at.expr {
                        cda.attr_value(cdef.node, AttrKind::ATTR_ALIGN).v
                    } else {
                        at.arg
                    };
                }
            }
            if v.kind == iri::IV_OBJ || v.kind == iri::IV_NONE {
                let vn0 = cda.at_const(cdn.as_data.const_def.value);
                if vn0.kind == NodeKind::NODE_STRUCT_INITIALIZER && vn0.as_data.struct_initializer.fields.len == 0 {
                    let mut line3 = csec.clone();
                    if cem.mg.ctype(em2, cty, &csym, &mut line3) {
                        line3.push_str(" = {0};\n");
                        cdefs.txt.push_string(&line3);
                        cd_ok += 1;
                        lir_zero(&mut cem, &csym, em2, cty, lro, ltls, lal);
                        lir_own_item(&mut cem, &csym, cd_own9, cdef);
                        continue;
                    }
                }
                if vn0.kind == NodeKind::NODE_ARRAY_LITERAL && !vn0.as_array_literal().repeat {
                    let mut line2 = String::new();
                    let mut is_slice2 = false;
                    let mut ety2 = TYPE_NONE;
                    let vec2 = p.module_ast_const(em2).type_at(cty).kind == TypeKind::TYPE_SIMD;
                    {
                        let ea2 = p.module_ast_const(em2);
                        let ty2 = *ea2.type_at(cty);
                        if ty2.kind == TypeKind::TYPE_INSTANCE {
                            let it2 = *ea2.instance(ty2.as_data.inst);
                            if it2.n > 0 {
                                is_slice2 = true;
                                ety2 = it2.args[0];
                            }
                        }
                    }
                    let mut ok2 = true;
                    let mut ecty = String::new();
                    if vn0.as_data.array_literal.elements.len == 0 {
                        line2.push_string(&csec);
                        ok2 = cem.mg.ctype(em2, cty, &csym, &mut line2);
                        if ok2 && is_slice2 {
                            line2.push_str(" = { ");
                            ok2 = cem.zst_sentinel_ref(em2, ety2, &mut line2);
                            line2.push_str(", 0 };\n");
                        } else {
                            line2.push_str(" = 0;\n");
                        }
                    } else if is_slice2 {
                        ok2 = cem.mg.ctype(em2, ety2, "", &mut ecty);
                        if ok2 {
                            line2.push_str("static const ");
                            line2.push_string(&ecty);
                            line2.push_str(" ");
                            line2.push_string(&csym);
                            line2.push_str("__data[] = { ");
                        }
                    } else {
                        line2.push_string(&csec);
                        ok2 = cem.mg.ctype(em2, cty, &csym, &mut line2);
                        if ok2 {
                            line2.push_str(mbe::if_s(vec2, " = { { ", " = { "));
                        }
                    }
                    if ok2 && vn0.as_data.array_literal.elements.len != 0 {
                        let els = vn0.as_data.array_literal.elements;
                        let csrc2 = p.modules[cdef.module as usize].source.as_str();
                        for e2 in 0..els.len {
                            let eid = cda.list(els)[e2 as usize];
                            if e2 != 0 {
                                line2.push_str(", ");
                            }
                            if !render_const_elem(p, &mut cem.mg, cda, csrc2, eid, &mut line2) {
                                ok2 = false;
                                break;
                            }
                        }
                        line2.push_str(mbe::if_s(vec2, " } };\n", " };\n"));
                        if is_slice2 {
                            let mut view2 = csec.clone();
                            if cem.mg.ctype(em2, cty, &csym, &mut view2) {
                                line2.push_string(&view2);
                                line2.push_str(" = { ");
                                line2.push_string(&csym);
                                line2.push_str("__data, sizeof(");
                                line2.push_string(&csym);
                                line2.push_str("__data) / sizeof(");
                                line2.push_string(&ecty);
                                line2.push_str(") };\n");
                            } else {
                                ok2 = false;
                            }
                        }
                    }
                    if ok2 {
                        cdefs.txt.push_string(&line2);
                        cd_ok += 1;
                        lir_elems(
                            &mut cem,
                            &mut cdit,
                            &csym,
                            em2,
                            cty,
                            cdef.module,
                            vn0.as_data.array_literal.elements,
                            lro,
                            ltls,
                            lal,
                        );
                        lir_own_item(&mut cem, &csym, cd_own9, cdef);
                        continue;
                    }
                }
                let mut root3: i64 = 0 - 1;
                if v.kind == iri::IV_OBJ {
                    let mut sri = cdit.capture(v, true);
                    let mut stored = true;
                    if sri.ok {
                        for gi in sri.root..sri.root + cdit.static_at(sri.root).groupn {
                            let g = cdit.static_at(gi);
                            stored = stored && (g.inode == NODE_NONE || cem.stat_item(
                                DefId { module: g.im, node: g.inode },
                            ));
                        }
                    }
                    if sri.ok && !stored {
                        sri = cdit.capture(v, false);
                    }
                    if sri.ok {
                        root3 = sri.root;
                    }
                }
                let mut rootd3 = String::new();
                if root3 >= 0 && st_define(p, &mut cem, &cdit, &csym, root3 as u32, &csec, &mut cdefs.txt, &mut rootd3) {
                    cd_ok += 1;
                    lir_group(&mut cem, &cdit, &csym, root3 as u32, lro, ltls, lal);
                    lir_own_item(&mut cem, &csym, cd_own9, cdef);
                    continue;
                }
            }
            let mut line = csec.clone();
            let mut okc = v.kind == iri::IV_INT || v.kind == iri::IV_BOOL || v.kind == iri::IV_FLOAT || v.kind == iri::IV_STR || v.kind == iri::IV_PTR && v.i == 0;
            if okc {
                okc = cem.mg.ctype(em2, cty, &csym, &mut line);
            }
            if okc {
                line.push_str(" = ");
                if v.kind == iri::IV_PTR {
                    line.push_str("0");
                } else if v.kind == iri::IV_INT {
                    let usig = line.len() > csec.len() && line.as_str().byte_at(csec.len()) == b'u';
                    push_c_i64(&mut line, v.i, usig);
                } else if v.kind == iri::IV_BOOL {
                    line.push_str(
                        if v.i != 0 {
                            "true"
                        } else {
                            "false"
                        },
                    );
                } else if v.kind == iri::IV_FLOAT {
                    push_c_float(&mut line, v.f);
                } else {
                    let csrc = p.modules[v.tm as usize].source.as_str();
                    let a0 = (v.i >> 32) as usize;
                    let b0 = (v.i & 0xFFFFFFFF) as usize;
                    if b0 > csrc.len() || a0 >= b0 {
                        cem.refused.push(crefuse);
                        cd_skip += 1;
                        continue;
                    }
                    let mut tmp = String::new();
                    let mut bytes = String::new();
                    cbe::str_const_bytes(csrc.slice(a0, b0), v.f as i64, &mut tmp, &mut bytes);
                    cbe::push_c_str_data(&bytes, &mut line);
                }
                line.push_str(";\n");
                cdefs.txt.push_string(&line);
                cd_ok += 1;
                lir_value(&mut cem, &mut cdit, &csym, em2, cty, v, lro, ltls, lal);
                lir_own_item(&mut cem, &csym, cd_own9, cdef);
            } else {
                if verbose {
                    eprint("const-skip: `{}` kind {}\n", csym.as_str(), v.kind);
                }
                cem.refused.push(crefuse);
                cd_skip += 1;
            }
        }
        cdefs.close(cd_own9);
        o.skips += cd_skip;
        if verbose {
            eprint("cemit-consts: {} defined, {} skipped\n", cd_ok, cd_skip);
        }
    }
    stage_ms(verbose, &mut tt0, "cemit-stage consts");
    let vis9 = if tgt::obj_of(target).hidden {
        "__attribute__((visibility(\"hidden\"))) "
    } else {
        ""
    };
    let mut sdefs = Segs::keeping(!p.native);
    let mut tdecl = Segs::new();
    let mut sd_own9: ModuleId = 0;
    let mut reg_names = Vector::<String>::new();
    let mut reg_decls = Vector::<String>::new();
    if p.cir != null {
        for ri in 0..cem.ca_reqs.len() {
            let em9 = cem.ca_reqs.at(ri).em;
            let def9 = cem.ca_reqs.at(ri).def;
            let at9 = cem.ca_reqs.at(ri).attr_ty;
            let rt9 = cem.ca_reqs.at(ri).res_ty;
            let mode9 = cem.ca_reqs.at(ri).mode;
            let sym9 = cem.ca_reqs.at(ri).sym.clone();
            sdefs.close(sd_own9);
            tdecl.close(sd_own9);
            sd_own9 = if def9.node != NODE_NONE {
                def9.module
            } else {
                em9
            };
            cem.mg.mark_ctx = mbe::CTX_INST | sd_own9 as i64;
            let sr = cdit.eval_custom_attr_export(em9, rt9, def9, em9, at9, mode9);
            if sr.ok {
                let root9 = sr.root;
                st_group_types(&mut em, &cdit, root9);
                let mut rootd = String::new();
                if st_define(p, &mut cem, &cdit, &sym9, root9, "const ", &mut sdefs.txt, &mut rootd) {
                    lir_group(&mut cem, &cdit, &sym9, root9, true, false, 0);
                    lir_own(&mut cem, &sym9, sd_own9);
                    tdecl.txt.push_str("extern const ");
                    tdecl.txt.push_string(&rootd);
                    tdecl.txt.push_str(";\n");
                }
            }
        }
        let tih = p.prelude_lookup("TypeInfo", true);
        let mut ti_ok: u64 = 0;
        let mut ti_skip: u64 = 0;
        if tih.node != NODE_NONE {
            for ri in 0..cem.ti_reqs.len() {
                let em9 = cem.ti_reqs.at(ri).em;
                let ty9 = cem.ti_reqs.at(ri).ty;
                let sym9 = cem.ti_reqs.at(ri).sym.clone();
                sdefs.close(sd_own9);
                tdecl.close(sd_own9);
                sd_own9 = ti_owner(&mut cem, p.core_module, em9, ty9);
                cem.mg.mark_ctx = mbe::CTX_INST | sd_own9 as i64;
                let a9 = unsafe &mut *p.module_ast_ptr(em9);
                let rty9 = a9.intern_type(Ty { kind: TYPE_STRUCT, module: tih.mid, as_data: TyAs { decl: tih.node } });
                let sr = cdit.eval_type_info_export(em9, rty9, em9, ty9);
                let mut ok9b = sr.ok;
                if ok9b {
                    let root9 = sr.root;
                    st_group_types(&mut em, &cdit, root9);
                    let mut rootd = String::new();
                    ok9b = st_define(p, &mut cem, &cdit, &sym9, root9, "const ", &mut sdefs.txt, &mut rootd);
                    if ok9b {
                        lir_group(&mut cem, &cdit, &sym9, root9, true, false, 0);
                        lir_own(&mut cem, &sym9, sd_own9);
                        tdecl.txt.push_str("extern const ");
                        tdecl.txt.push_string(&rootd);
                        tdecl.txt.push_str(";\n");
                    }
                }
                if ok9b {
                    ti_ok += 1;
                } else {
                    ti_skip += 1;
                }
            }
            for m9 in 0..p.modules.len() {
                if !p.modules[m9].has_ast {
                    continue;
                }
                let a9 = unsafe &mut *p.module_ast_ptr(m9 as ModuleId);
                if a9.metas.len() == 0 {
                    continue;
                }
                let mut tags9 = Set::<NodeId>::new();
                for k9 in 0..a9.metas.len() {
                    tags9.insert(a9.metas.at(k9).owner);
                }
                let mut rty9 = TYPE_NONE;
                let its9 = a9.at_const(a9.root).as_data.program.items;
                for i9 in 0..its9.len {
                    let nid9 = a9.list(its9)[i9 as usize];
                    let nk9 = a9.at_const(nid9).kind;
                    if nk9 != NodeKind::NODE_STRUCT && nk9 != NodeKind::NODE_ENUM {
                        continue;
                    }
                    if a9.ext(nid9).aggregate.generics.len != 0 || !tags9.contains(&nid9) {
                        continue;
                    }
                    let tk9 = pick(nk9 == NodeKind::NODE_ENUM, TypeKind::TYPE_ENUM, TypeKind::TYPE_STRUCT);
                    let tt9 = a9.intern_type(Ty { kind: tk9, module: m9 as ModuleId, as_data: TyAs { decl: nid9 } });
                    if rty9 == TYPE_NONE {
                        rty9 = a9.intern_type(
                            Ty { kind: TYPE_STRUCT, module: tih.mid, as_data: TyAs { decl: tih.node } },
                        );
                    }
                    let sr = cdit.eval_type_info_export(m9 as ModuleId, rty9, m9 as ModuleId, tt9);
                    if !sr.ok {
                        ti_skip += 1;
                        continue;
                    }
                    let root9 = sr.root;
                    st_group_types(&mut em, &cdit, root9);
                    sdefs.close(sd_own9);
                    tdecl.close(sd_own9);
                    sd_own9 = m9 as ModuleId;
                    cem.mg.mark_ctx = mbe::CTX_INST | sd_own9 as i64;
                    let mut qn = String::new();
                    cem.mg.modpfx(m9 as ModuleId, &mut qn);
                    cem.mg.ident(m9 as ModuleId, a9.at_const(a9.ext_name(nid9)).as_data.name.text, &mut qn);
                    let mut nm9 = String::from_str("sc_typeinfo_");
                    nm9.push_string(&qn);
                    let mut rootd = String::new();
                    let mut pfx = String::from_str(vis9);
                    pfx.push_str("const ");
                    sdefs.txt.push_str("/* @reflect export */\n");
                    let ok9b = st_define(p, &mut cem, &cdit, &nm9, root9, &pfx, &mut sdefs.txt, &mut rootd);
                    if ok9b {
                        reg_names.push(nm9.clone());
                        reg_decls.push(rootd.clone());
                        lir_group(&mut cem, &cdit, &nm9, root9, true, false, 0);
                        lir_own(&mut cem, &nm9, sd_own9);
                    }
                    if ok9b {
                        ti_ok += 1;
                    } else {
                        ti_skip += 1;
                    }
                }
            }
        }
        sdefs.close(sd_own9);
        tdecl.close(sd_own9);
        if verbose && (ti_ok != 0 || ti_skip != 0) {
            eprint("cemit-reflect: {} groups, {} skipped\n", ti_ok, ti_skip);
        }
        o.skips += ti_skip;
    }
    stage_ms(verbose, &mut tt0, "cemit-stage statics+ti");
    for i in 0..em.mg.fn_dem.len() {
        cem.mg.fn_take(*em.mg.fn_dem.at(i));
    }
    while fi < cem.mg.fn_dem.len() {
        let d = *cem.mg.fn_dem.at(fi);
        fi += 1;
        if module_emits(p, live, d.module as usize) && seed_emits(p, &mut cem, d.module, d.node, testing) && p.module_ast_const(
            d.module,
        ).ext(d.node).function.generics.len == 0 {
            let mut sym9 = String::new();
            let _ = cem.mg.fn_sym(d.module, d.node, cem.mg.method_target(d.module, d.node), &mut sym9);
            eprint("error: internal: the emitted C names '{}' after the functions were emitted\n", sym9.as_str());
            o.skips += 1;
        }
    }
    let asm9 = prd.start();
    let main_shut = parallel_shutdown_mask(p, live);
    if p.native {
        native_assemble(p, &mut cem, &acc, &cdefs, &sdefs, &reg_names, testing, main_shut, o);
    } else {
        cemit_assemble(
            p,
            &mut cem,
            &mut em,
            &mut acc,
            &ext_incs,
            &gated_incs,
            &xhdrs,
            &si_names,
            &si_defs,
            &mut si_packs,
            &macros_out,
            &cdefs,
            &sdefs,
            &tdecl,
            &reg_names,
            &reg_decls,
            vis9,
            testing,
            main_shut,
            o,
        );
    }
    prd.stop(prb::P_ASSEMBLE, asm9);
    stage_ms(verbose, &mut tt0, "cemit-stage assembly");
    {
        let nm9 = p.modules.len();
        let w9 = cem.mg.um_w();
        for src in 0..nm9 + 1 {
            let s9 = if src < nm9 {
                src as u64
            } else {
                65534u64
            };
            for k in 0..w9 {
                let mut b = cem.mg.um_word(s9, k, true) | cem.mg.um_word(s9, k, false);
                if src == nm9 {
                    for q in 0..nm9 {
                        let cq = (mbe::CTX_INST | q as i64) as u64;
                        b |= cem.mg.um_word(cq, k, true) | cem.mg.um_word(cq, k, false);
                    }
                }
                while b != 0 {
                    let dst = k * 64 + b.trailing_zeros();
                    b &= b - 1;
                    if dst >= nm9 {
                        break;
                    }
                    o.edges.push(s9 << 32 | dst as u64);
                }
            }
        }
    }
    o.have_main = acc.have_main;
    o.main_mod = acc.main_mod;
    o.main_argv = acc.main_argv;
    prd.merge(&dow.pr);
    prd.merge(&cem.pr);
    bst::mark_sub(bst::S_LOWERED);
    o.lir = cem.lir_done();
    o.refused = replace(&mut cem.refused, Vector::<cbe::Refusal>::new());
    if ws_track && p.ok && p.lint_warnings == 0 && o.skips == 0 && o.refused.len() == 0 && o.lir.is_some() && p.cir != null && p.cap_store != null {
        let cfg = unsafe &*ws_cfg;
        let nm9 = p.modules.len();
        let mut ref_cnt = Map::<u64, u32>::new();
        let mut ext_em = Set::<u64>::new();
        for m in 0..nm9 {
            let v = ws_mod_refs.index_mut(m);
            v.sort();
            v.dedup();
            for j in 0..v.len() {
                let k = v[j];
                ext_em.insert(k);
                let prev = ref_cnt.get(&k).map(|x: &u32| *x).unwrap_or(0);
                ref_cnt.insert(k, prev + 1);
            }
        }
        let mut drain_refs = Vector::<u64>::new();
        collect_cem_ext(&cem, ws_dd0, ws_df0, ws_ds0, ws_dg0, ws_dy0, ws_dt0, ws_dc0, &mut drain_refs);
        drain_refs.sort();
        drain_refs.dedup();
        for j in 0..drain_refs.len() {
            let k = drain_refs[j];
            ext_em.insert(k);
            let prev = ref_cnt.get(&k).map(|x: &u32| *x).unwrap_or(0);
            ref_cnt.insert(k, prev + 1);
        }
        for a in cem.sent_seen.iter() {
            ext_em.insert(wsim::ext_key(wsim::EXT_ZST, *a));
        }
        let mut mod_uext = Vector::<Vector<u64>>::with_capacity(nm9);
        let mut mod_hi = Vector::<bool>::with_capacity(nm9);
        let mut live_v = Vector::<bool>::with_capacity(nm9);
        let mut asm_has_ws = Vector::<bool>::with_capacity(nm9);
        for m in 0..nm9 {
            let mut u = Vector::<u64>::new();
            let v = ws_mod_refs.at(m);
            for j in 0..v.len() {
                let k = v[j];
                if ref_cnt.get(&k).map(|x: &u32| *x).unwrap_or(0) == 1 {
                    u.push(k);
                }
            }
            mod_uext.push(u);
            mod_hi.push((o.unit[m] & U_INST) != 0);
            live_v.push(live == null || unsafe live[m]);
            asm_has_ws.push(module_has_asm(p, m));
        }
        let mut held_imgs = Vector::<(u32, str)>::new();
        if tuc.on {
            let base = nat_base(p);
            for m in 0..nm9 {
                if tuc.hit[m] {
                    held_imgs.push((m as u32, tuc::held_of(&tuc, m, tuc.keys[m] ^ base)));
                }
            }
        }
        let lir_defs = wsim::pack_lir_defs(
            &o.lir.as_ref().unwrap().deref().pkg,
            &asm_has_ws,
            !p.lib_build || p.lib_exports_c,
            &held_imgs,
        );
        let mut late_s = Set::<u64>::new();
        for i in 0..fi {
            let d = *cem.mg.fn_dem.at(i);
            late_s.insert(d.module as u64 << 32 | d.node as u64);
        }
        let ws_data = wsim::WsSaveData {
            inls: &inls,
            caps: unsafe &*(p.cap_store as *const cap::CaptureStore),
            pred: &pred,
            late_seeds: &late_s,
            live: &live_v,
            ext_backed: &cem.ext_backed,
            env_defined: &em.env_defined,
            ext_emitted: &ext_em,
            main_shut: main_shut,
            have_main: acc.have_main,
            main_mod: acc.main_mod,
            main_argv: acc.main_argv,
            prove_blob: unsafe &(*ws_cfg).prove_blob,
            prove_xmod: unsafe &(*ws_cfg).prove_xmod,
            prove_base_k: unsafe &(*ws_cfg).prove_base_k,
            prove_std_ch: unsafe &(*ws_cfg).prove_std_ch,
            prove_read_h: unsafe &(*ws_cfg).prove_read_h,
            lir_defs: &lir_defs,
        };
        let cir_ref = unsafe &*(p.cir as *const iri::Interp);
        let ws_gr = p.gen_root.clone();
        o.ws_saved = wsim::write_tmp(
            &ws_gr,
            cfg.key,
            cfg.nonce,
            cfg.taken,
            p,
            cir_ref,
            &cfg.std_dir,
            cfg.std_id,
            cfg.bt_mt,
            cfg.bt_id,
            &ws_data,
            &cfg.mod_co,
            &mod_hi,
            &mod_uext,
            &cfg.mod_unique_lint,
        );
    }
    o.tuc = Some(tuc);
    o.held = held;
    p.inl_store = null;
    if own_caps {
        p.cap_store = null;
    }
    bst::relower(prd.c[prb::C_RELOWER_REFLECT], prd.c[prb::C_RELOWER_ZST]);
    o.pr = prd;
}

fn syntax_done(p: &mut loader::Package, testing: bool, wms: &Vector<facts::FactsWatermark>, o: &mut CemitOut) {
    let ct = lct::loaded(p);
    if !ct {
        p.lines = Vector::<Vector<u32>>::new();
    }
    for m in 0..p.modules.len() {
        let ha = module_has_asm(p, m);
        o.asm_has.push(ha);
        o.unit_open.push(module_is_open(p, m, ha));
        o.asm_text.push(module_asm(p, m));
    }
    o.has_ct = has_ct_attr(p);
    let cir = p.cir as *const iri::Interp;
    let folds = cir != null && unsafe (*cir).fold_errs.len() != 0;
    if testing || !p.ok || folds || o.skips != 0 || o.refused.len() != 0 || p.lib_build || ext::hooks() != null || ct {
        return;
    }
    let dumps = unsafe TS_ON || stdlib::getenv("SC_TYPE_TABLE") != null || stdlib::getenv("SC_ITEM_STATS") != null;
    if cbe::lir_requested(p) || dumps || p.carry.keep {
        return;
    }
    let _ = facts_verify(p, wms, "codegen");
    p.release_syntax();
    if p.cir != null {
        let _ = replace(unsafe &mut *(p.cir as *mut iri::Interp), iri::interp_new(p));
    }
    Global::trim();
}

// Constant-time object written alongside `--emit-c` trees so no C compiler alters `@constant_time` code.
const CT_OBJ: str<'static> = "__sc_ct.o";

fn ct_object(p: &loader::Package, pk: &mut lir_ir::Package, out: &mut Vector<u8>) bool {
    let mut funcs = Vector::<u32>::new();
    for s in 0..pk.syms.len() {
        let y = pk.syms[s];
        if y.kind != lir_ir::SK_FUNC {
            continue;
        }
        pk.syms.index_mut(s).used = true;
        if y.def != lir_ir::NONE && pk.bodies[y.def as usize].ct {
            funcs.push(s as u32);
        }
    }
    if funcs.len() == 0 {
        return true;
    }
    let mut why = String::new();
    if nat::prepare(pk, p.build_target, p.arch, &mut why) && nat::object(
        pk,
        p.build_target,
        p.arch,
        funcs[0..funcs.len()],
        [],
        "",
        out,
        &mut why,
    ) {
        return true;
    }
    eprint(
        "error: '--emit-c' cannot compile the '@constant_time' functions for this target ({}): their code comes from the native backend, never from a C compiler\n",
        why.as_str(),
    );
    return false;
}

// Lower emitted C/Core IR units through LIR, run LIR optimization passes, and either emit native
// object files via `native_plan` or feed back post-optimization summaries and WASM artifacts.
fn lir_stage(p: &mut loader::Package, o: &mut CemitOut) {
    let mut tuc = replace(&mut o.tuc, Option::<tuc::Tuc>::None).unwrap();
    let held = replace(&mut o.held, Vector::<Option<lhold::Rec>>::new());
    let mut nks = Vector::<u64>::new();
    let mut img_ok = false;
    let mut img_done = false;
    if tuc.on {
        let base = nat_base(p);
        for m in 0..p.modules.len() {
            nks.push(tuc.keys[m] ^ base);
        }
    }
    let is_wasm = switch tgt::target_of(p.build_target, p.arch) {
        Some(r) => r.obj == tgt::OBJ_WASM,
        None => false,
    };
    if (p.cg & bman::CG_BLOCK_COUNTS) != 0 && p.ok {
        if !p.native || is_wasm || p.rt_counts < 0 || o.lir.is_none() {
            eprintln("error: -fblock-counts needs a native build with std's `rt/counts.spc`");
            p.ok = false;
        } else {
            let mut l = replace(&mut o.lir, Option::<Box<lw::Lower>>::None).unwrap();
            let km = p.rt_counts as usize;
            l.deref_mut().count_registry(km as u32, &p.modules.at(km).file);
            o.lir = Some(l);
        }
    }
    if (p.cg & bman::CG_BRANCH_HINTS) != 0 && p.ok {
        if !p.native || is_wasm || p.rt_branch_hints < 0 || o.lir.is_none() {
            eprintln("error: -fbranch-hint-check needs a native build with std's `rt/branch_hints.spc`");
            p.ok = false;
        } else {
            let mut l = replace(&mut o.lir, Option::<Box<lw::Lower>>::None).unwrap();
            let bm = p.rt_branch_hints as usize;
            l.deref_mut().branch_hint_registry(bm as u32, &p.modules.at(bm).file);
            o.lir = Some(l);
        }
    }
    if (p.cg & bman::CG_SAMPLE_PROFILE) != 0 && p.ok {
        if !p.native || is_wasm || p.rt_sampler < 0 || o.lir.is_none() {
            eprintln("error: -fsample-profile needs a native build with std's `rt/sampler.spc`");
            p.ok = false;
        }
    }
    if p.lir_opt && p.ok && o.lir.is_some() {
        let mut l = replace(&mut o.lir, Option::<Box<lw::Lower>>::None).unwrap();
        if stdlib::env_is("SC_LIR_EVAL", "both") && o.refused.len() == 0 && cbe::lir_requested(p) {
            if !l.deref_mut().check_all(p) {
                p.ok = false;
            }
        }
        let mut sealed = Vector::<bool>::with_capacity(p.modules.len());
        let mut unit_open = Vector::<bool>::with_capacity(p.modules.len());
        for m in 0..p.modules.len() {
            sealed.push(o.asm_has[m]);
            unit_open.push(
                if m < o.unit_open.len() {
                    o.unit_open[m]
                } else {
                    true
                },
            );
        }
        for k in 0..l.conly.len() {
            let u = l.conly[k] as usize;
            if u < unit_open.len() {
                unit_open.set(u, true);
            }
        }
        if l.prof_bad {
            eprintln(
                "error: cannot read the profile '{}' (SC_PROFILE_USE)",
                stdlib::get_env("SC_PROFILE_USE").unwrap_or(String::new()).as_str(),
            );
            p.ok = false;
        }
        let prof = replace(&mut l.deref_mut().prof, Map::<u64, Vector<u64>>::new());
        let pkg = &mut l.deref_mut().pkg;
        pkg.unit_open = unit_open;
        for m in 0..held.len() {
            if let Some(h) = held.at(m) {
                lhold::add_free(pkg, h);
            }
        }
        for m in 0..held.len() {
            if let Some(h) = held.at(m) {
                lhold::add(pkg, m as u32, h);
            }
        }
        let whole = !p.lib_build || p.lib_exports_c;
        let whole_exe = whole && p.native && o.refused.len() == 0 && o.skips == 0;
        if whole_exe {
            lcfg::mark_pkg_internal(pkg, &sealed);
        }
        if prof.len() != 0 {
            let _ = lrun::profile_use(pkg, &prof);
        }
        let mut r = lrun::Run::new(
            pkg,
            &sealed,
            lopt::Config {
                inline: lcfg::inline_budget(p.arch, p.opt, p.cg),
                loops: lcfg::loop_budgets(p.build_target, p.arch, p.opt, p.cg),
                jobs: p.jobs,
            },
        );
        if p.opt_rep != null {
            r.set_opt_report(p.opt_rep);
        }
        if tuc.on {
            r.use_cache(&tuc.opt, ch::splitmix(nat_base(p) ^ tuc_id()));
        }
        let mut g = sch::Jobs::from_edges(r.order.len(), &r.edges, replace(&mut r.order, Vector::<u32>::new()));
        g.level.reserve(g.n);
        for j in 0..g.n {
            g.cost.set(j, r.cost(j as u32));
            g.level.push(r.level[j]);
        }
        g.sort_cost = true;
        sch::run_jobs_workers(&mut g, p.jobs, lrun::job_w, &mut r, null);
        r.finish(pkg);
        let dead_own = if whole_exe {
            lopt::find_dead_own_internal(pkg, r.finals_ref(), cbe::lir_requested(p))
        } else {
            Vector::<bool>::new()
        };
        if tuc.on && stdlib::getenv("SC_NATIVE_STATS") != null {
            let (nj, nr) = r.reuse();
            eprint("optimizer: {} bodies, {} of them reused\n", nj, nr);
        }
        if tuc.on {
            img_done = true;
            if let Some(mut w) = tuc::image_begin(&mut tuc) {
                let n = p.modules.len();
                let mut want = Vector::<bool>::with_capacity(n);
                for m in 0..n {
                    want.push(!tuc.hit[m]);
                }
                let us = lhold::units(pkg, &want);
                let win = if p.jobs == 1 {
                    1
                } else {
                    2 * prt::worker_count()
                };
                let mut batch = Vector::<u32>::with_capacity(win);
                let mut recs = Vector::<String>::new();
                let mut m0: usize = 0;
                while m0 < n {
                    batch.truncate(0);
                    let mut m1 = m0;
                    while m1 < n && batch.len() < win {
                        if !tuc.hit[m1] {
                            batch.push(m1 as u32);
                        }
                        m1 += 1;
                    }
                    lhold::records(pkg, &mut r, &us, &dead_own, &batch, &mut recs, p.jobs);
                    let mut b: usize = 0;
                    for m in m0..m1 {
                        if tuc.hit[m] {
                            tuc::held_old(&tuc, &mut w, m, nks[m]);
                            continue;
                        }
                        let rec = recs.at(b).as_str();
                        b += 1;
                        tuc::held_head(&tuc, &mut w, m, nks[m], rec.len());
                        w.bytes(rec.ptr(), rec.len());
                    }
                    m0 = m1;
                }
                img_ok = w.finish();
            }
        }
        lopt::detach_own_internal(pkg, &dead_own);
        let mut held_ref = Vector::<bool>::new();
        if whole_exe {
            held_ref.resize_default(pkg.syms.len());
            for q in 0..pkg.held.emit_refs.len() {
                held_ref[pkg.held.emit_refs[q] as usize] = true;
            }
            for q in 0..pkg.held.emit_data_refs.len() {
                held_ref[pkg.held.emit_data_refs[q] as usize] = true;
            }
            for q in 0..pkg.held.pm_calls.len() {
                held_ref[pkg.held.pm_calls[q] as usize] = true;
            }
            if pkg.held.data != lir_ir::NONE {
                for d in pkg.held.data as usize..pkg.held.data_end as usize {
                    let dd = pkg.data[d];
                    for q in dd.relocs..dd.relocs + dd.nrelocs {
                        held_ref[pkg.relocs[q as usize].sym as usize] = true;
                    }
                }
            }
        }
        pkg.drop_held();
        let mut has_asm = false;
        for m in 0..sealed.len() {
            has_asm = has_asm || sealed[m];
        }
        let cut = if whole && !has_asm {
            pkg.trim_tables()
        } else {
            0
        };
        if stdlib::getenv("SC_NATIVE_STATS") != null {
            eprint("dyn tables: {} method words cleared\n", cut);
        }
        if whole_exe {
            lopt::internalize_and_prune(pkg, &held_ref, cbe::lir_requested(p));
        }
        lopt::outline_cold_jobs(pkg, p.jobs);
        lopt::outline_cold_args(pkg);
        if whole_exe {
            lopt::merge_funcs_jobs(pkg, &held_ref, cbe::lir_requested(p), p.jobs);
        }
        o.lir = Some(l);
    } else if o.lir.is_some() {
        let mut l = replace(&mut o.lir, Option::<Box<lw::Lower>>::None).unwrap();
        let pkg = &mut l.deref_mut().pkg;
        for k in 0..pkg.bodies.len() {
            let _ = lopt::strip_assumes(&mut pkg.bodies[k]);
        }
        o.lir = Some(l);
    }
    if tuc.on && !img_done {
        let n = p.modules.len();
        let mut recs = Vector::<String>::new();
        if !p.lir_opt && o.lir.is_some() {
            let mut l = replace(&mut o.lir, Option::<Box<lw::Lower>>::None).unwrap();
            let pkg = &mut l.deref_mut().pkg;
            let mut want = Vector::<bool>::with_capacity(n);
            for m in 0..n {
                want.push(!tuc.hit[m]);
                if tuc.hit[m] {
                    lhold::add_defs(pkg, m as u32, tuc::held_of(&tuc, m, nks[m]));
                }
            }
            if (!p.lib_build || p.lib_exports_c) && p.native && o.refused.len() == 0 && o.skips == 0 {
                lcfg::mark_pkg_internal(pkg, &o.asm_has);
            }
            lhold::defs(pkg, &want, &mut recs);
            o.lir = Some(l);
        }
        if let Some(mut w) = tuc::image_begin(&mut tuc) {
            for m in 0..n {
                if tuc.hit[m] || recs.len() == 0 {
                    tuc::held_old(&tuc, &mut w, m, nks[m]);
                    continue;
                }
                tuc::held_head(&tuc, &mut w, m, nks[m], recs.at(m).len());
                w.bytes(recs.at(m).as_str().ptr(), recs.at(m).len());
            }
            img_ok = w.finish();
        }
    }
    if tuc.on {
        o.tuc_ok = img_ok;
        o.tuc_path = replace(&mut tuc.path, String::new());
        o.tuc_keys = replace(&mut tuc.keys, Vector::<u64>::new());
        o.tuc_hit = replace(&mut tuc.hit, Vector::<bool>::new());
    }
    if !p.lir_opt && !tuc.on && p.ok && o.lir.is_some() && (!p.lib_build || p.lib_exports_c) && p.native && o.refused.len() == 0 && o.skips == 0 {
        let mut l = replace(&mut o.lir, Option::<Box<lw::Lower>>::None).unwrap();
        lcfg::mark_pkg_internal(&mut l.deref_mut().pkg, &o.asm_has);
        o.lir = Some(l);
    }
    if o.lir.is_some() && p.ok {
        let mut l = replace(&mut o.lir, Option::<Box<lw::Lower>>::None).unwrap();
        if !l.deref_mut().ct_check(p) {
            p.ok = false;
        }
        o.lir = Some(l);
    }
    if o.lir.is_some() && p.ok && o.refused.len() == 0 && cbe::lir_requested(p) {
        let mut l = replace(&mut o.lir, Option::<Box<lw::Lower>>::None).unwrap();
        if !l.deref_mut().check_all(p) {
            p.ok = false;
        }
        let tp = stdlib::get_env("SC_LIR_TEXT");
        if tp.is_some() || p.lir_out != null {
            let mut text = String::new();
            lprint::print_package(&l.deref().pkg, &mut text);
            if let Some(path) = &tp {
                let _ = write_file(path.as_str(), &text);
            }
            if p.lir_out != null {
                unsafe *p.lir_out = text;
            }
        }
        if p.ok && ext::reads_ir() && !ext::run_stage(ext::STAGE_AFTER_IR, p, &mut l.deref_mut().pkg) {
            p.ok = false;
        }
        o.lir = Some(l);
    }
    if !p.native {
        if o.lir.is_some() && p.ok {
            let mut l = replace(&mut o.lir, Option::<Box<lw::Lower>>::None).unwrap();
            if !ct_object(p, &mut l.deref_mut().pkg, &mut o.ct_obj) {
                p.ok = false;
            }
        }
        o.lir = None;
    }
    if unsafe TS_ON {
        ty_stats_report(p);
    }
    let dumpp = stdlib::get_env("SC_TYPE_TABLE");
    if dumpp.is_some() {
        let mut txt = String::new();
        p.type_table_dump(&mut txt);
        let path = dumpp.unwrap();
        let f = stdio::fopen(&path, "wb");
        if f != null {
            unsafe stdio::fwrite(txt.as_ptr(), 1, txt.len(), f);
            unsafe stdio::fclose(f);
        }
    }
    bst::mark(bst::B_RENDER);
    ts_phase("render");
}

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

fn syntax_stats_report(p: &loader::Package, label: str) {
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

fn ty_stats_report(p: &loader::Package) {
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

fn render_const_elem(p: &loader::Package, mg: &mut mbe::Mangler, a: &Ast, src: str, eid: NodeId, out: &mut String) bool {
    let n = a.at_const(eid);
    if n.kind == NodeKind::NODE_LITERAL {
        let rsp = n.as_data.literal.raw;
        let txt = src.slice(rsp.start as usize, rsp.end as usize);
        let tk = n.as_literal().token_type;
        if tk == TokenType::StringLiteral || tk == TokenType::ByteStringLiteral || tk == TokenType::MatchertextLiteral {
            let mut tmp = String::new();
            let mut bytes = String::new();
            cbe::str_const_bytes(txt, tk as i64, &mut tmp, &mut bytes);
            cbe::push_c_str_data(&bytes, out);
            return true;
        }
        if tk == TokenType::FloatLiteral {
            let ty = a.type_of(eid);
            let y = *a.type_at(ty);
            cbe::push_c_float_lit(
                txt,
                ty != TYPE_NONE && y.kind == TypeKind::TYPE_BUILTIN && y.builtin() == BuiltinType::BT_F32,
                out,
            );
        } else if txt.len() != 0 && txt.byte_at(0) >= 48 && txt.byte_at(0) <= 57 {
            cbe::push_c_number(txt, out);
            let y = *a.type_at(a.type_of(eid));
            if y.kind == TypeKind::TYPE_BUILTIN && bt_is_unsigned(y.builtin()) {
                out.push_str("ULL");
            }
        } else if n.as_literal().token_type == TokenType::Null {
            out.push_str("0");
        } else if tk == TokenType::CharacterLiteral || tk == TokenType::ByteCharacterLiteral {
            let v = tok::char_literal_value(src, rsp).unwrap_or(0);
            if tk == TokenType::CharacterLiteral && v > 127 {
                out.push_str("(char)");
            }
            out.push_i64(v);
        } else {
            out.push_str(txt);
        }
        return true;
    }
    if n.kind == NodeKind::NODE_STRUCT_INITIALIZER {
        out.push_str("{ ");
        let fls = n.as_data.struct_initializer.fields;
        let mut first = true;
        for i in 0..fls.len {
            let fi = a.list(fls)[i as usize];
            let fd = a.resolution_def(a.at_const(fi).as_data.field_initializer.name);
            if fd.node == NODE_NONE {
                return false;
            }
            let fa = p.module_ast_const(fd.module);
            if fa.at_const(fd.node).kind != NodeKind::NODE_FIELD {
                return false;
            }
            if mg.is_zst(fd.module, fa.member_ty(fd.node)) {
                continue;
            }
            if !first {
                out.push_str(", ");
            }
            first = false;
            out.push_str(".");
            mg.field_ident(fd.module, fd.node, out);
            out.push_str(" = ");
            if !render_const_elem(p, mg, a, src, a.at_const(fi).as_data.field_initializer.value, out) {
                return false;
            }
        }
        out.push_str(" }");
        return true;
    }
    return false;
}

fn st_group_types(em: &mut tbe::TuEmit, cev: &iri::Interp, root: u32) {
    let groupn = cev.static_at(root).groupn;
    for gi in root..root + groupn {
        let g = cev.static_at(gi);
        let shape = g.shape;
        if shape == iri::SS_STRUCT || shape == iri::SS_ENUM {
            if g.nargs == 0 {
                let dm = g.dm;
                let _ = em.emit_agg(&tbe::AggItem { m: dm, decl: g.dn, amod: dm, aty: TYPE_NONE });
            }
        } else {
            let _ = em.field_dep(g.etm, g.ety);
        }
    }
}

fn st_ctype(p: &loader::Package, mg: &mut mbe::Mangler, cev: &iri::Interp, gi: u32, decl: str, out: &mut String) bool {
    let g = cev.static_at(gi);
    let shape = g.shape;
    if g.vt != TYPE_NONE {
        return mg.ctype(g.vm, g.vt, decl, out);
    }
    if shape == iri::SS_HEAP || shape == iri::SS_ARRAY {
        let mut n2 = g.n;
        if n2 == 0 {
            n2 = 1;
        }
        let mut d2 = String::from_str(decl);
        d2.push_str("[");
        d2.push_u64(n2);
        d2.push_str("]");
        let ok = mg.ctype(g.etm, g.ety, &d2, out);
        return ok;
    }
    if shape == iri::SS_CELL {
        return mg.ctype(g.etm, g.ety, decl, out);
    }
    let dm = g.dm;
    let dn = g.dn;
    let da = p.module_ast_const(dm);
    if da.ext_agg(dn).is_extern {
        extern_c_name(p, dm, dn, out);
        if decl.len() != 0 {
            out.push_str(" ");
            out.push_str(decl);
        }
        return true;
    }
    let st = out.len();
    mg.type_depth += 1;
    mg.qualified(dm, da.ext_name(dn), out);
    let mut ok = true;
    if g.nargs != 0 {
        let mut last = g.nargs;
        while last > 0 && mg.is_default_arg(dm, dn, last - 1, g.am[(last - 1) as usize], g.at[(last - 1) as usize]) {
            last -= 1;
        }
        for i in 0..last {
            if !ok {
                break;
            }
            out.push_str("__");
            ok = mg.type_m(g.am[i as usize], g.at[i as usize], out);
        }
    }
    mg.type_depth -= 1;
    if !ok {
        return false;
    }
    mg.need_name(fnv(out.as_str().slice(st, out.len())), true);
    if decl.len() != 0 {
        out.push_str(" ");
        out.push_str(decl);
    }
    return true;
}

fn st_field_zst(p: &loader::Package, mg: &mut mbe::Mangler, g: &iri::StaticObj, idx: u32) bool {
    let dm = g.dm;
    let dn = g.dn;
    let a = p.module_ast_const(dm);
    let ms = a.ext(dn).aggregate.members;
    let is_tuple = a.ext_agg(dn).is_tuple;
    let mut fty = TYPE_NONE;
    let mut fi: u32 = 0;
    for i in 0..ms.len {
        let fid = a.list(ms)[i as usize];
        if !is_tuple && a.at_const(fid).kind != NodeKind::NODE_FIELD {
            continue;
        }
        if fi == idx {
            fty = a.member_ty(fid);
            break;
        }
        fi += 1;
    }
    return st_zst(p, mg, g, fty);
}

fn st_zst(p: &loader::Package, mg: &mut mbe::Mangler, g: &iri::StaticObj, fty: TypeId) bool {
    if fty == TYPE_NONE {
        return false;
    }
    let nb = st_push_args(p, mg, g);
    let z = mg.is_zst(g.dm, fty);
    mg.pop_subs(nb);
    return z;
}

fn st_push_args(p: &loader::Package, mg: &mut mbe::Mangler, g: &iri::StaticObj) usize {
    let dm = g.dm;
    let a = p.module_ast_const(dm);
    let gens = a.ext(g.dn).aggregate.generics;
    let mut nb: usize = 0;
    for i in 0..gens.len {
        if i as u8 >= g.nargs {
            break;
        }
        mg.push_sub(dm, a.list(gens)[i as usize], g.am[i as usize], g.at[i as usize]);
        nb += 1;
    }
    return nb;
}

fn st_field(p: &loader::Package, mg: &mut mbe::Mangler, dm: ModuleId, dn: NodeId, idx: u32, out: &mut String) {
    let a = p.module_ast_const(dm);
    if a.ext_agg(dn).is_tuple {
        out.push_str("._");
        out.push_u64(idx);
        return;
    }
    let ms = a.ext(dn).aggregate.members;
    let mut fi: u32 = 0;
    for i in 0..ms.len {
        let fid = a.list(ms)[i as usize];
        if a.at_const(fid).kind != NodeKind::NODE_FIELD {
            continue;
        }
        if fi == idx {
            out.push_str(".");
            mg.field_ident(dm, fid, out);
            return;
        }
        fi += 1;
    }
    out.push_str("._");
    out.push_u64(idx);
}

fn st_path(p: &loader::Package, mg: &mut mbe::Mangler, cev: &iri::Interp, name: str, gi: u32, out: &mut String) {
    let g = cev.static_at(gi);
    if g.inode != NODE_NONE {
        let _ = mg.const_sym(g.im, g.inode, out);
        return;
    }
    if g.parent == iri::S_NO_PARENT {
        out.push_str(name);
        if g.ord != 0 {
            out.push_str("__ct");
            out.push_u64(g.ord - 1);
        }
        return;
    }
    let pi = g.parent;
    let s0 = out.len();
    st_path(p, mg, cev, name, pi, out);
    let pg = cev.static_at(pi);
    let pshape = pg.shape;
    let pslot = g.pslot;
    if (pshape == iri::SS_ARRAY || pshape == iri::SS_HEAP) && pg.vt != TYPE_NONE {
        let v = String::from_str(out.as_str().slice(s0, out.len()));
        out.truncate(s0);
        out.format_into("((__typeof__({}.l[0]) *)&{})[{}]", v.as_str(), v.as_str(), pslot);
    } else if pshape == iri::SS_ARRAY || pshape == iri::SS_HEAP {
        out.push_str("[");
        out.push_u64(pslot);
        out.push_str("]");
    } else if pshape == iri::SS_STRUCT {
        st_field(p, mg, pg.dm, pg.dn, pslot, out);
    } else if pshape == iri::SS_ENUM {
        let a = p.module_ast_const(pg.dm);
        let ms = a.ext(pg.dn).aggregate.members;
        let tag = pg.slots.at(0).i as u32;
        let vid = a.list(ms)[tag as usize];
        out.push_str(".payload.");
        mg.ident(pg.dm, a.at_const(a.at_const(vid).as_data.variant.name).as_data.name.text, out);
        let vdat = a.at_const(vid).as_variant();
        if vdat.struct_payload {
            let pfid = a.list(vdat.payload)[(pslot - 1) as usize];
            out.push_str(".");
            mg.ident(pg.dm, a.at_const(a.at_const(pfid).as_data.field.name).as_data.name.text, out);
        } else {
            out.push_str("._");
            out.push_u64(pslot - 1);
        }
    }
}

fn st_zobj(mg: &mut mbe::Mangler, cev: &iri::Interp, gi: u32) bool {
    let g = cev.static_at(gi);
    return g.ety != TYPE_NONE && mg.is_zst(g.etm, g.ety);
}

fn st_rel(p: &loader::Package, cem: &mut cbe::CEmit, cev: &iri::Interp, name: str, r: &iri::SRel, out: &mut String) bool {
    if r.kind == iri::SREL_FN {
        let tgt = cem.mg.method_target(r.fm, r.fnode);
        return cem.mg.fn_sym(r.fm, r.fnode, tgt, out);
    }
    if st_zobj(&mut cem.mg, cev, r.target) {
        let t = cev.static_at(r.target);
        let lo = cem.mg.layout_sub(t.etm, t.ety);
        out.push_str("(void *)&");
        cem.sentinel(pick(lo.ok && lo.align > 1, lo.align, 1u64), out);
        return true;
    }
    let tshape = cev.static_at(r.target).shape;
    if tshape == iri::SS_ARRAY || tshape == iri::SS_HEAP {
        let vec = cev.static_at(r.target).vt != TYPE_NONE;
        if r.toff == 0 && !vec {
            out.push_str("(void *)");
            st_path(p, &mut cem.mg, cev, name, r.target, out);
        } else if vec {
            let mut v = String::new();
            st_path(p, &mut cem.mg, cev, name, r.target, &mut v);
            out.format_into("(void *)((__typeof__({}.l[0]) *)&{} + {})", v.as_str(), v.as_str(), r.toff);
        } else {
            out.push_str("(void *)&");
            st_path(p, &mut cem.mg, cev, name, r.target, out);
            out.format_into("[{}]", r.toff);
        }
        return true;
    }
    out.push_str("(void *)&");
    st_path(p, &mut cem.mg, cev, name, r.target, out);
    if tshape == iri::SS_STRUCT && r.toff != 0 {
        st_field(p, &mut cem.mg, cev.static_at(r.target).dm, cev.static_at(r.target).dn, r.toff, out);
    }
    return true;
}

fn push_c_float(out: &mut String, v: f64) {
    if v.is_nan() {
        out.push_str("__builtin_nan(\"\")");
        return;
    }
    if v.is_infinite() {
        out.push_str(
            if v < 0.0 {
                "-__builtin_inf()"
            } else {
                "__builtin_inf()"
            },
        );
        return;
    }
    let mut buf = Buf64 {};
    let n = (unsafe stdio::snprintf(&mut buf[0], 64, "%.17g".ptr() as *const char, v)) as usize;
    out.push_str(str::from_cbuf(&buf));
    for i in 0..n {
        let c = buf[i] as u8;
        if c == b'.' || c == b'e' {
            return;
        }
    }
    out.push_str(".0");
}

fn st_slot(p: &loader::Package, cem: &mut cbe::CEmit, cev: &iri::Interp, name: str, gi: u32, k: u32, out: &mut String) bool {
    let g = cev.static_at(gi);
    let sl = *g.slots.at(k as usize);
    if sl.kind == iri::SK_ZERO {
        out.push_str("{0}");
        return true;
    }
    if sl.kind == iri::SK_NULL {
        out.push_str("NULL");
        return true;
    }
    if sl.kind == iri::SK_AGG {
        return st_init(p, cem, cev, name, sl.child(), out);
    }
    if sl.kind == iri::SK_REL {
        for ri in 0..g.rels.len() {
            if g.rels.at(ri).slot == k {
                return st_rel(p, cem, cev, name, g.rels.at(ri), out);
            }
        }
        out.push_str("NULL");
        return true;
    }
    if sl.kind == iri::SK_BOOL {
        out.push_str(
            if sl.i != 0 {
                "true"
            } else {
                "false"
            },
        );
        return true;
    }
    if sl.kind == iri::SK_FLOAT {
        push_c_float(out, sl.f());
        return true;
    }
    let mut usig = false;
    if sl.ty != TYPE_NONE {
        let y = *p.module_ast_const(sl.tm).type_at(sl.ty);
        if y.kind == TypeKind::TYPE_BUILTIN {
            let bt = y.builtin();
            usig = bt == BuiltinType::BT_U8 || bt == BuiltinType::BT_U16 || bt == BuiltinType::BT_U32 || bt == BuiltinType::BT_U64 || bt == BuiltinType::BT_USIZE;
        }
    }
    push_c_i64(out, sl.i, usig);
    return true;
}

fn push_c_i64(out: &mut String, v: i64, usig: bool) {
    if usig && v < 0 {
        out.push_u64(v as u64);
        out.push_str("ULL");
    } else if v as u64 == 0x8000000000000000u64 {
        out.push_str("(-9223372036854775807LL - 1)");
    } else {
        out.push_i64(v);
    }
}

fn st_all_zero(cev: &iri::Interp, gi: u32) bool {
    let g = cev.static_at(gi);
    if g.shape == iri::SS_ENUM {
        return false;
    }
    for k in 0..g.slots.len() {
        let sl = *g.slots.at(k);
        let zero = if sl.kind == iri::SK_INT || sl.kind == iri::SK_BOOL || sl.kind == iri::SK_FLOAT {
            sl.i == 0
        } else if sl.kind == iri::SK_AGG {
            st_all_zero(cev, sl.child())
        } else {
            sl.kind == iri::SK_ZERO || sl.kind == iri::SK_NULL
        };
        if !zero {
            return false;
        }
    }
    return true;
}

fn st_slot_zero(cev: &iri::Interp, gi: u32, k: u32) bool {
    let sl = *cev.static_at(gi).slots.at(k as usize);
    return sl.kind == iri::SK_ZERO || sl.kind == iri::SK_AGG && st_all_zero(cev, sl.child());
}

// Format the C static-initializer expression for const-evaluated static `gi` (cell, array, heap, or
// struct aggregate) into `out`. Returns false when a slot cannot be lowered as a C constant expression.
fn st_init(p: &loader::Package, cem: &mut cbe::CEmit, cev: &iri::Interp, name: str, gi: u32, out: &mut String) bool {
    let g = cev.static_at(gi);
    let shape = g.shape;
    let nslots = g.slots.len() as u32;
    if shape == iri::SS_CELL {
        return st_slot(p, cem, cev, name, gi, 0, out);
    }
    if shape == iri::SS_ARRAY || shape == iri::SS_HEAP {
        if st_all_zero(cev, gi) {
            out.push_str("{0}");
            return true;
        }
        let ek = p.module_ast_const(g.etm).type_at(g.ety).kind;
        let escalar = ek == TypeKind::TYPE_BUILTIN || ek == TypeKind::TYPE_POINTER || ek == TypeKind::TYPE_REFERENCE || ek == TypeKind::TYPE_FUNCTION;
        let vec = g.vt != TYPE_NONE;
        out.push_str(mbe::if_s(vec, "{ { ", "{ "));
        let mut ne: u32 = 0;
        let mut gap = false;
        for k in 0..nslots {
            if !escalar && st_slot_zero(cev, gi, k) {
                gap = true;
                continue;
            }
            if ne != 0 {
                out.push_str(", ");
            }
            ne += 1;
            if gap {
                out.format_into("[{}] = ", k);
                gap = false;
            }
            if g.slots.at(k as usize).kind == iri::SK_ZERO && escalar {
                out.push_str("0");
            } else if !st_slot(p, cem, cev, name, gi, k, out) {
                return false;
            }
        }
        out.push_str(mbe::if_s(vec, " } }", " }"));
        return true;
    }
    if shape == iri::SS_ENUM {
        let dm = g.dm;
        let dn = g.dn;
        let a = p.module_ast_const(dm);
        let ms = a.ext(dn).aggregate.members;
        let tag = g.slots.at(0).i as u32;
        if tag >= ms.len {
            out.push_str("{0}");
            return true;
        }
        let vid = a.list(ms)[tag as usize];
        let vdat = a.at_const(vid).as_variant();
        let nb = st_push_args(p, &mut cem.mg, g);
        let mut ns = NODE_NONE;
        let mut nn = NODE_NONE;
        let nk = cem.mg.niche(dm, dn, &mut ns, &mut nn);
        cem.mg.pop_subs(nb);
        let mut pay = Vector::<u32>::new();
        for k in 1..nslots {
            if !st_slot_zero(cev, gi, k) && !st_zst(
                p,
                &mut cem.mg,
                g,
                a.member_ty(a.list(vdat.payload)[(k - 1) as usize]),
            ) {
                pay.push(k);
            }
        }
        if nk.kind != lay::NK_NONE && pay.len() == 0 {
            if vid == ns || nk.none == 0 {
                out.push_str("{0}");
            } else {
                out.push_str("{ ");
                cem.mg.niche_path(dm, ns, nk, ".", out);
                out.push_str(" = ");
                mbe::niche_none(nk, out);
                out.push_str(" }");
            }
            return true;
        }
        out.push_str("{ ");
        if nk.kind == lay::NK_NONE {
            out.push_str(".tag = ");
            cem.mg.enum_tag(dm, dn, vid, out);
        }
        if pay.len() != 0 {
            out.push_str(mbe::if_s(nk.kind == lay::NK_NONE, ", .payload.", ".payload."));
            cem.mg.ident(dm, a.at_const(a.at_const(vid).as_data.variant.name).as_data.name.text, out);
            out.push_str(" = { ");
            for i in 0..pay.len() {
                let k = pay[i];
                if i != 0 {
                    out.push_str(", ");
                }
                if vdat.struct_payload {
                    let pfid = a.list(vdat.payload)[(k - 1) as usize];
                    out.push_str(".");
                    cem.mg.ident(dm, a.at_const(a.at_const(pfid).as_data.field.name).as_data.name.text, out);
                    out.push_str(" = ");
                } else {
                    out.push_str("._");
                    out.push_u64(k - 1);
                    out.push_str(" = ");
                }
                if !st_slot(p, cem, cev, name, gi, k, out) {
                    return false;
                }
            }
            out.push_str(" }");
        }
        out.push_str(" }");
        return true;
    }
    if nslots == 0 {
        out.push_str("{0}");
        return true;
    }
    let uact = g.uactive;
    if uact >= 0 && st_slot_zero(cev, gi, uact as u32) {
        out.push_str("{0}");
        return true;
    }
    if uact >= 0 {
        out.push_str("{ ");
        st_field(p, &mut cem.mg, g.dm, g.dn, uact as u32, out);
        out.push_str(" = ");
        if !st_slot(p, cem, cev, name, gi, uact as u32, out) {
            return false;
        }
        out.push_str(" }");
        return true;
    }
    out.push_str("{ ");
    let mut ne9: u32 = 0;
    for k in 0..nslots {
        if st_field_zst(p, &mut cem.mg, g, k) || st_slot_zero(cev, gi, k) {
            continue;
        }
        if ne9 != 0 {
            out.push_str(", ");
        }
        ne9 += 1;
        st_field(p, &mut cem.mg, g.dm, g.dn, k, out);
        out.push_str(" = ");
        if !st_slot(p, cem, cev, name, gi, k, out) {
            return false;
        }
    }
    if ne9 == 0 {
        out.push_str("0");
    }
    out.push_str(" }");
    return true;
}

fn st_group(p: &loader::Package, cem: &mut cbe::CEmit, cev: &iri::Interp, name: str, root: u32, out: &mut String) bool {
    let groupn = cev.static_at(root).groupn;
    let mut gis = Vector::<u32>::new();
    let mut decls = Vector::<String>::new();
    for gi in root + 1..root + groupn {
        if cev.static_at(gi).parent != iri::S_NO_PARENT || cev.static_at(gi).inode != NODE_NONE || st_zobj(
            &mut cem.mg,
            cev,
            gi,
        ) {
            continue;
        }
        let mut nm2 = String::from_str(name);
        nm2.push_str("__ct");
        nm2.push_u64(cev.static_at(gi).ord - 1);
        let mut dl = String::new();
        if !st_ctype(p, &mut cem.mg, cev, gi, &nm2, &mut dl) {
            return false;
        }
        if !dl.as_str().starts_with("const ") {
            dl.insert_str(0, "const ");
        }
        out.push_str("static ");
        out.push_string(&dl);
        out.push_str(";\n");
        gis.push(gi);
        decls.push(dl);
    }
    for k in 0..gis.len() {
        out.push_str("__attribute__((unused)) static ");
        out.push_string(decls.at(k));
        out.push_str(" = ");
        let ok = st_init(p, cem, cev, name, gis[k], out);
        out.push_str(";\n");
        if !ok {
            return false;
        }
    }
    return true;
}

fn st_define(
    p: &loader::Package,
    cem: &mut cbe::CEmit,
    cev: &iri::Interp,
    name: str,
    root: u32,
    prefix: str,
    out: &mut String,
    rootd: &mut String,
) bool {
    let mut grp = String::new();
    let okg = st_group(p, cem, cev, name, root, &mut grp);
    let okc = st_ctype(p, &mut cem.mg, cev, root, name, rootd);
    if !okg || !okc {
        return false;
    }
    out.push_string(&grp);
    out.push_str(prefix);
    out.push_string(rootd);
    out.push_str(" = ");
    if !st_init(p, cem, cev, name, root, out) {
        return false;
    }
    out.push_str(";\n");
    return true;
}

fn lir_own(cem: &mut cbe::CEmit, name: str, unit: u32) {
    if let Some(l) = &mut cem.lir {
        l.claim_data(name, unit);
    }
}

fn lir_own_item(cem: &mut cbe::CEmit, name: str, unit: u32, d: DefId) {
    lir_own(cem, name, unit);
    if cem.lir.is_some() {
        let mut l = replace(&mut cem.lir, Option::<Box<lw::Lower>>::None).unwrap();
        l.deref_mut().item_attrs_named(cem, name, d.module, d.node);
        cem.lir_put(l);
    }
}

fn lir_value(
    cem: &mut cbe::CEmit,
    cev: &mut iri::Interp,
    name: str,
    em: ModuleId,
    ty: TypeId,
    v: iri::IVal,
    ro: bool,
    tls: bool,
    al: u64,
) {
    if cem.lir.is_none() {
        return;
    }
    let mut l = replace(&mut cem.lir, Option::<Box<lw::Lower>>::None).unwrap();
    l.deref_mut().static_value(cem, cev, name, em, ty, v, ro, tls, al);
    cem.lir_put(l);
}

fn lir_elems(
    cem: &mut cbe::CEmit,
    cev: &mut iri::Interp,
    name: str,
    em: ModuleId,
    ty: TypeId,
    cm: ModuleId,
    els: NodeList,
    ro: bool,
    tls: bool,
    al: u64,
) {
    if cem.lir.is_none() {
        return;
    }
    let mut l = replace(&mut cem.lir, Option::<Box<lw::Lower>>::None).unwrap();
    l.deref_mut().static_elems(cem, cev, name, em, ty, cm, els, ro, tls, al);
    cem.lir_put(l);
}

fn lir_zero(cem: &mut cbe::CEmit, name: str, em: ModuleId, ty: TypeId, ro: bool, tls: bool, al: u64) {
    if cem.lir.is_none() {
        return;
    }
    let mut l = replace(&mut cem.lir, Option::<Box<lw::Lower>>::None).unwrap();
    l.deref_mut().static_zero(cem, name, em, ty, ro, tls, al);
    cem.lir_put(l);
}

fn lir_group(cem: &mut cbe::CEmit, cev: &iri::Interp, name: str, root: u32, ro: bool, tls: bool, al: u64) {
    if cem.lir.is_none() {
        return;
    }
    let mut l = replace(&mut cem.lir, Option::<Box<lw::Lower>>::None).unwrap();
    l.deref_mut().static_group(cem, cev, name, root, ro, tls, al);
    cem.lir_put(l);
}

fn macro_finish(body: str, out: &mut String) {
    let mut endp = body.len();
    while endp > 0 && body.byte_at(endp - 1) == 10 {
        endp -= 1;
    }
    for i in 0..endp {
        let ch = body.byte_at(i);
        if ch == 10 {
            out.push_str(" \\\n");
        } else if ch == 1 {
            out.push_str("##");
        } else {
            out.push_byte(ch);
        }
    }
    out.push_str("\n");
}

fn macro_stem(mg: &mut mbe::Mangler, m: ModuleId, name: tok::Span, out: &mut String) {
    let mut q = String::new();
    mg.modpfx(m, &mut q);
    mg.ident(m, name, &mut q);
    let qs = q.as_str();
    for i in 0..qs.len() {
        let ch = qs.byte_at(i);
        if ch >= b'a' && ch <= b'z' {
            out.push_byte(ch - 32);
        } else if ch >= b'A' && ch <= b'Z' || ch >= b'0' && ch <= b'9' {
            out.push_byte(ch);
        } else {
            out.push_byte(b'_');
        }
    }
}

fn macro_params(p: &loader::Package, mg: &mut mbe::Mangler, m: ModuleId, gens: NodeList, out: &mut String) {
    let a = p.module_ast_const(m);
    for i in 0..gens.len {
        let gid = a.list(gens)[i as usize];
        let mut nm = String::new();
        mg.ident(m, a.at_const(a.ext_name(gid)).as_data.name.text, &mut nm);
        out.push_string(&nm);
        out.push_str(", _SCM_");
        out.push_string(&nm);
        out.push_str(", ");
    }
    out.push_str("NAME) ");
}

fn cemit_simd_entries(
    p: &mut loader::Package,
    cem: &mut cbe::CEmit,
    g: &mut ig::InstGraph,
    dow: &mut DropCtx,
    ext_keys: &Vector<u64>,
    names: &mut Vector<String>,
    defs: &mut Vector<String>,
    packs: &mut Vector<mbe::WrapReq>,
) u64 {
    if !cem.simd_on {
        return 0;
    }
    let mut skips: u64 = 0;
    let mut sc = cbe::CEmit::new(p);
    sc.render_all = !p.native;
    sc.simd_on = false;
    sc.no_split = true;
    sc.collect_demand = true;
    sc.mg.agg_on = true;
    sc.mg.share_short(&mut cem.mg);
    for k in 0..ext_keys.len() {
        sc.ext_backed.insert(ext_keys[k]);
    }
    for e in 0..p.simd_table.len() {
        let en = *p.simd_table.at(e);
        if !cf::contains(cf::join(p.features, p.fn_union), en.fs) {
            continue;
        }
        let mut lw = irl::Lowerer::new(p, en.module, en.node);
        let mut nm = String::from_str("__sc_si_");
        let tg = sc.mg.method_target(en.module, en.node);
        sc.out.clear();
        sc.fn_attrs.clear();
        sc.fn_attrs.push_str("static inline __attribute__((always_inline");
        let mut ta = String::new();
        cf::push_target_attr(cf::close(cf::join(p.features, en.fs)), p.features, p.build_target, &mut ta);
        if ta.len() != 0 {
            sc.fn_attrs.format_into(", {}", ta.as_str());
        }
        sc.fn_attrs.push_str(")) ");
        let mut ok = cemit_take_body(g, p, en.module, en.node, false, &mut lw, &mut dow.pr) && sc.mg.fn_sym(
            en.module,
            en.node,
            tg,
            &mut nm,
        );
        if ok {
            let off = dow.inl.off;
            let li = dow.lir_inlines;
            dow.inl.off = false;
            dow.lir_inlines = false;
            dow.apply_drops(&mut lw);
            dow.inl.off = off;
            dow.lir_inlines = li;
            for k in 0..lw.body.blocks_len() {
                let t = lw.body.block(k as u32).term;
                ok = ok && !(t.kind == irc::TM_CALL && t.callee.module == en.module);
            }
        }
        let r0 = sc.refused.len();
        let mut why = "the vector entry does not lower, or calls a function of its file that does not inline";
        if ok && sc.emit_fn(&lw.body, &nm) {
            if !sc.lir_take_pend_c() {
                names.push(nm);
                defs.push(sc.out.clone());
                continue;
            }
            why = "the vector entry calls a function no object defines (an intrinsic the native backend lacks)";
        }
        skips += 1;
        if sc.refused.len() == r0 {
            let fsp = p.modules[en.module as usize].ast.get_ref().at_const(en.node).span;
            sc.refused.push(cbe::Refusal { m: en.module, start: fsp.start, end: fsp.end, why: why });
        }
    }
    cem.lir_absorb(&mut sc);
    for i in 0..sc.refused.len() {
        cem.refused.push(sc.refused[i]);
    }
    for j in 0..sc.stat_items.len() {
        let k = fnv(&sc.stat_items.at(j).sym);
        if cem.stat_seen.contains(&k) {
            continue;
        }
        cem.stat_seen.insert(k);
        let sr = replace(
            sc.stat_items.index_mut(j),
            cbe::StatRef { def: DefId { module: 0, node: NODE_NONE }, ty: TYPE_NONE },
        );
        cem.stat_items.push(sr);
        cem.stat_decls.push_str(
            sc.stat_decls.as_str().slice(cap_pe(&sc.stat_end, j as u32) as usize, sc.stat_end[j] as usize),
        );
        cem.stat_end.push(cem.stat_decls.len() as u32);
    }
    *packs = replace(&mut sc.mg.pack_reqs, Vector::<mbe::WrapReq>::new());
    return skips;
}

fn extern_block_gated(p: &loader::Package, m: ModuleId, items: NodeList, lacking: bool) bool {
    let a = p.modules[m as usize].ast.get_ref();
    let mut fns = false;
    for j in 0..items.len {
        let f = a.list(items)[j as usize];
        if a.at_const(f).kind == NodeKind::NODE_FUNCTION {
            let fs = p.fn_features(m, f);
            if cf::is_empty(fs) || lacking && cf::contains(p.features, fs) {
                return false;
            }
            fns = true;
        }
    }
    return fns;
}

const fn imported_beyond_backends(p: &loader::Package, m: ModuleId) bool {
    let ix = p.idx();
    for x in 0..p.modules.len() {
        let mut imp = false;
        for e in ix.mod_imports[x]..ix.mod_imports[x + 1] {
            imp = imp || ix.imports[e as usize] == m;
        }
        if !imp {
            continue;
        }
        if !p.modules[x].backend {
            return true;
        }
    }
    return false;
}

// Aggregated C `#include` directive, extern declarations, and `_Static_assert` layout checks for one header.
struct XHdr {
    pub(package) line: String,
    pub(package) defs: String,
    pub(package) names: Vector<String>,
    pub(package) checks: String,
    pub(package) pre: Vector<u32>, // prerequisite header indices ordered before this `#include`
}

// Collect all `extern "C"` header imports across live modules, order `#include`s respecting header
// dependencies, and emit matching C extern declarations and ABI `_Static_assert` checks.
fn cemit_extern_includes(
    p: &loader::Package,
    out: &mut String,
    gated: &mut String,
    backed: &mut Set<u64>,
    hdrs: &mut Vector<XHdr>,
) {
    let mut seen = Vector::<String>::new();
    let mut checks = String::new();
    let gen_real = loader::real_path_of(&p.gen_root);
    let mut t_real = gen_real.clone();
    t_real.push_str("/__sc_t");
    let mut toks = Set::<u64>::new();
    let mut mod_x = Vector::<u32>::new();
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let src = p.modules[m].source.as_str();
        let its = a.at_const(a.root).as_data.program.items;
        mod_x.clear();
        for i in 0..its.len {
            let nid = a.list(its)[i as usize];
            if a.at_const(nid).kind != NodeKind::NODE_EXTERN_BLOCK {
                continue;
            }
            let eb = a.at_const(nid).as_data.extern_block;
            if eb.header == NODE_NONE {
                continue;
            }
            for j in 0..eb.items.len {
                let sid = a.list(eb.items)[j as usize];
                if a.at_const(sid).kind == NodeKind::NODE_CONST && a.at_const(sid).as_const_def().is_extern {
                    backed.insert(skey_mix(0, m as u64 << 32 | sid as u64));
                }
            }
            if extern_block_gated(p, m as ModuleId, eb.items, true) {
                continue;
            }
            let gated_block = extern_block_gated(p, m as ModuleId, eb.items, false);
            let mut hchk = String::new();
            header_type_checks(p, m as ModuleId, eb.items, &mut hchk);
            let mut vchk = String::new();
            for j in 0..eb.items.len {
                let fnid = a.list(eb.items)[j as usize];
                if a.at_const(fnid).kind == NodeKind::NODE_FUNCTION {
                    backed.insert(skey_mix(0, m as u64 << 32 | fnid as u64));
                }
            }
            let hs = a.at_const(eb.header).span;
            let s0 = (hs.start + 1) as usize;
            let e0 = (hs.end - 1) as usize;
            if e0 <= s0 {
                continue;
            }
            let htxt = src.slice(s0, e0);
            let mut line = String::new();
            let mut gline = String::new();
            let mut done = false;
            if p.modules[m].file.len() != 0 {
                let fs2 = p.modules[m].file.as_str();
                let mut dend = fs2.len();
                while dend > 0 && fs2.byte_at(dend - 1) != b'/' {
                    dend -= 1;
                }
                let mut rel = String::new();
                if dend != 0 {
                    rel.push_str(fs2.slice(0, dend));
                } else {
                    rel.push_str("./");
                }
                rel.push_str(htxt);
                if let Ok(real) = fs::realpath(&rel) {
                    let abs = real.as_str();
                    line.format_into("#include \"{}\"\n", include_name(abs, &gen_real).as_str());
                    gline.format_into("#include \"{}\"\n", include_name(abs, &t_real).as_str());
                    done = true;
                }
            }
            if !done {
                let local = htxt.byte_at(0) == b'.' || htxt.byte_at(0) == b'/';
                line.push_str(mbe::if_s(local, "#include \"", "#include <"));
                line.push_str(htxt);
                line.push_str(mbe::if_s(local, "\"\n", ">\n"));
                gline.push_string(&line);
            }
            for j in 0..eb.items.len {
                let tid = a.list(eb.items)[j as usize];
                if a.attr_of(tid, AttrKind::ATTR_LAYOUT) != null {
                    let lv = a.attr_value(tid, AttrKind::ATTR_LAYOUT);
                    assert(lv.ok, "the checker folds every '@layout'");
                    let tn = a.at_const(a.at_const(tid).as_data.type_alias.name).as_data.name.text;
                    let mut nm = String::new();
                    extern_c_raw(p, m as ModuleId, tid, &mut nm);
                    let chk = format(
                        "_Static_assert(sizeof({}) == {}u && _Alignof({}) == {}u, \"super-c: '{}' must have {} bytes aligned to {} in C\");\n",
                        nm.as_str(),
                        lv.v,
                        nm.as_str(),
                        lv.w[0],
                        src.slice(tn.start as usize, tn.end as usize),
                        lv.v,
                        lv.w[0],
                    );
                    hchk.push_string(&chk);
                    continue;
                }
                if a.attr_of(tid, AttrKind::ATTR_C_VALUE) == null {
                    continue;
                }
                let av = a.attr_value(tid, AttrKind::ATTR_C_VALUE);
                if av.ok {
                    let tn = a.at_const(a.at_const(tid).as_data.type_alias.name).as_data.name.text;
                    let nm = src.slice(tn.start as usize, tn.end as usize);
                    let chk = format(
                        "_Static_assert(sizeof({}) == {} && _Alignof({}) >= {}, \"@value of {}\");\n",
                        nm,
                        av.v,
                        nm,
                        av.w[0],
                        nm,
                    );
                    vchk.push_string(&chk);
                }
            }
            if !gated_block && !p.extern_header_scoped(m as ModuleId, nid) {
                checks.push_string(&vchk);
                checks.push_string(&hchk);
                let mut dup = false;
                for k in 0..seen.len() {
                    dup = dup || seen.at(k).as_str() == line.as_str();
                }
                if !dup {
                    out.push_string(&line);
                    seen.push(line);
                }
                continue;
            }
            if !gated_block {
                let mut x = hdrs.len();
                for k in 0..hdrs.len() {
                    if hdrs[k].line.as_str() == gline.as_str() {
                        x = k;
                        break;
                    }
                }
                if x == hdrs.len() {
                    hdrs.push(XHdr { line: gline });
                }
                let h = hdrs.index_mut(x);
                for k in 0..mod_x.len() {
                    if mod_x[k] as usize != x && !h.pre.contains(&mod_x[k]) {
                        h.pre.push(mod_x[k]);
                    }
                }
                if !mod_x.contains(&(x as u32)) {
                    mod_x.push(x as u32);
                }
                h.checks.push_string(&vchk);
                h.checks.push_string(&hchk);
                extern_block_aliases(p, m as ModuleId, eb.items, &mut toks, &mut h.names, &mut h.defs);
                continue;
            }
            line.push_string(&vchk);
            gline.push_string(&vchk);
            line.push_string(&hchk);
            gline.push_string(&hchk);
            let mut dup = false;
            for k in 0..seen.len() {
                if seen.at(k).as_str() == line.as_str() {
                    dup = true;
                    break;
                }
            }
            if !dup {
                gated.push_string(&gline);
                if imported_beyond_backends(p, m as ModuleId) {
                    out.push_string(&line);
                }
                seen.push(line);
            }
        }
    }
    out.push_string(&checks);
    let nh = hdrs.len();
    let mut rank = Vector::<u32>::new();
    let mut at = Vector::<u32>::new();
    for _i in 0..nh {
        rank.push(nh as u32);
    }
    for _t in 0..nh {
        let mut c = nh;
        let mut f = nh;
        for i in 0..nh {
            if rank[i] as usize != nh {
                continue;
            }
            f = pick(f == nh, i, f);
            let mut ready = true;
            for k in 0..hdrs[i].pre.len() {
                ready = ready && rank[hdrs[i].pre[k] as usize] as usize != nh;
            }
            if ready {
                c = i;
                break;
            }
        }
        c = pick(c == nh, f, c);
        rank.set(c, at.len() as u32);
        at.push(c as u32);
    }
    let mut slot = Vector::<u32>::new();
    let mut cur = Vector::<u32>::new();
    for i in 0..nh {
        slot.push(i as u32);
        cur.push(i as u32);
    }
    for t in 0..nh {
        let o = at[t];
        let s = slot[o as usize];
        hdrs.swap(t, s as usize);
        let ot = cur[t];
        cur.set(s as usize, ot);
        slot.set(ot as usize, s);
        cur.set(t, o);
        slot.set(o as usize, t as u32);
    }
    for t in 0..nh {
        let h = hdrs.index_mut(t);
        let mut j: usize = 0;
        for k in 0..h.pre.len() {
            let r = rank[h.pre[k] as usize];
            if r as usize < t {
                h.pre.set(j, r);
                j += 1;
            }
        }
        h.pre.truncate(j);
    }
}

fn extern_block_aliases(
    p: &loader::Package,
    m: ModuleId,
    items: NodeList,
    toks: &mut Set<u64>,
    names: &mut Vector<String>,
    defs: &mut String,
) {
    let a = p.modules[m as usize].ast.get_ref();
    let src = p.modules[m as usize].source.as_str();
    let mut c = String::new();
    for j in 0..items.len {
        let id = a.list(items)[j as usize];
        let k = a.at_const(id).kind;
        c.clear();
        if k == NodeKind::NODE_FUNCTION || k == NodeKind::NODE_CONST && a.at_const(id).as_const_def().is_extern && !a.at_const(
            id,
        ).as_const_def().c_macro {
            let mut pin = a.attr_ref(id, AttrKind::ATTR_IMPORT);
            if pin.is_none() {
                pin = a.attr_ref(id, AttrKind::ATTR_EXPORT);
            }
            switch pin {
                Some(pa) => {
                    c.push_str(src.slice(pa.str_span.start as usize, pa.str_span.end as usize));
                },
                None => {
                    let nm = if k == NodeKind::NODE_FUNCTION {
                        a.ext_name(id)
                    } else {
                        a.at_const(id).as_data.const_def.name
                    };
                    let ns = a.at_const(nm).as_data.name.text;
                    let txt = src.slice(ns.start as usize, ns.end as usize);
                    c.push_str(txt);
                    if mbe::c_keyword(txt) {
                        c.push_str("_");
                    }
                },
            }
        } else if k == NodeKind::NODE_STRUCT || k == NodeKind::NODE_ENUM || k == NodeKind::NODE_TYPE_ALIAS {
            extern_c_raw(p, m, id, &mut c);
        } else {
            continue;
        }
        x_define(&c, toks, names, defs);
        if k == NodeKind::NODE_ENUM {
            let ms = a.ext(id).aggregate.members;
            for v in 0..ms.len {
                let vid = a.list(ms)[v as usize];
                let vs = a.at_const(a.at_const(vid).as_data.variant.name).as_data.name.text;
                x_define(src.slice(vs.start as usize, vs.end as usize), toks, names, defs);
            }
        }
    }
}

fn x_define(c: str, toks: &mut Set<u64>, names: &mut Vector<String>, defs: &mut String) {
    let mut t = String::new();
    mbe::x_token(c, &mut t);
    let h = fnv(&t);
    if !toks.contains(&h) {
        toks.insert(h);
        defs.format_into("#define {} {}\n", t.as_str(), c);
        names.push(t);
    }
}

fn extern_c_name(p: &loader::Package, m: ModuleId, decl: NodeId, out: &mut String) {
    let st = out.len();
    extern_c_raw(p, m, decl, out);
    mbe::x_alias(p, DefId { module: m, node: decl }, out, st);
}

fn extern_c_raw(p: &loader::Package, m: ModuleId, decl: NodeId, out: &mut String) {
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

fn header_field_check(p: &loader::Package, m: ModuleId, t0: TypeId, e0: str, cond: &mut String, desc: &mut String) {
    let a = p.modules[m as usize].ast.get_ref();
    let mut t = t0;
    let mut e = String::from_str(e0);
    for _ in 0..64 {
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() {
            let n = y.as_data.arr.len as u64;
            if n == 0 {
                desc.push_str("a flexible array, each element ");
            } else {
                cond.format_into("sizeof({}) == {} * sizeof(({})[0]) && ", e.as_str(), n, e.as_str());
                desc.format_into("an array of {} elements, each ", n);
            }
            e = format("({})[0]", e.as_str());
            t = y.as_data.arr.elem;
            continue;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_FUNCTION {
            cond.format_into(
                "sizeof({}) == sizeof(void *) && _Generic({}, _Bool: 0, char: 0, signed char: 0, unsigned char: 0, short: 0, unsigned short: 0, int: 0, unsigned int: 0, long: 0, unsigned long: 0, long long: 0, unsigned long long: 0, float: 0, double: 0, long double: 0, default: 1)",
                e.as_str(),
                e.as_str(),
            );
            desc.push_str("a pointer");
            return;
        }
        if y.kind == TypeKind::TYPE_OPAQUE || y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            let mut nm = String::new();
            extern_c_name(p, y.module, y.as_data.decl, &mut nm);
            cond.format_into("_Generic({}, {}: 1, default: 0)", e.as_str(), nm.as_str());
            desc.push_str("a '");
            extern_c_raw(p, y.module, y.as_data.decl, desc);
            desc.push_str("'");
            return;
        }
        assert(y.kind == TypeKind::TYPE_BUILTIN, "the checker admits only C field types in a header type");
        let b = y.builtin();
        let signed = b == BuiltinType::BT_I8 || b == BuiltinType::BT_I16 || b == BuiltinType::BT_I32 || b == BuiltinType::BT_I64 || b == BuiltinType::BT_ISIZE;
        let unsigned = b == BuiltinType::BT_U8 || b == BuiltinType::BT_U16 || b == BuiltinType::BT_U32 || b == BuiltinType::BT_U64 || b == BuiltinType::BT_USIZE;
        if signed || unsigned {
            let w = if b == BuiltinType::BT_I8 || b == BuiltinType::BT_U8 {
                "1"
            } else if b == BuiltinType::BT_I16 || b == BuiltinType::BT_U16 {
                "2"
            } else if b == BuiltinType::BT_I32 || b == BuiltinType::BT_U32 {
                "4"
            } else if b == BuiltinType::BT_I64 || b == BuiltinType::BT_U64 {
                "8"
            } else {
                "sizeof(void *)"
            };
            cond.format_into(
                "sizeof({}) == {} && _Generic({}, {}, default: 0)",
                e.as_str(),
                w,
                e.as_str(),
                mbe::if_s(
                    signed,
                    "signed char: 1, short: 1, int: 1, long: 1, long long: 1",
                    "char: 1, unsigned char: 1, unsigned short: 1, unsigned int: 1, unsigned long: 1, unsigned long long: 1",
                ),
            );
            desc.push_str(mbe::if_s(signed, "a signed integer of ", "an unsigned integer of "));
            desc.push_str(
                if w.len() != 1 {
                    "pointer size"
                } else if w == "1" {
                    "1 byte"
                } else {
                    w
                },
            );
            if w.len() == 1 && w != "1" {
                desc.push_str(" bytes");
            }
            return;
        }
        let c = if b == BuiltinType::BT_BOOL {
            "_Bool"
        } else if b == BuiltinType::BT_CHAR {
            "char: 1, signed char: 1, unsigned char"
        } else if b == BuiltinType::BT_F32 {
            "float"
        } else if b == BuiltinType::BT_F64 {
            "double"
        } else if b == BuiltinType::BT_C32 {
            "float _Complex"
        } else {
            assert(b == BuiltinType::BT_C64, "the checker admits only C field types in a header type");
            "double _Complex"
        };
        cond.format_into("_Generic({}, {}: 1, default: 0)", e.as_str(), c);
        desc.push_str(
            if b == BuiltinType::BT_CHAR {
                "a char"
            } else {
                c
            },
        );
        return;
    }
    assert(false, "a header type's field nests arrays at most 64 levels deep");
}

fn header_const_check(p: &loader::Package, m: ModuleId, cid: NodeId, out: &mut String) {
    let a = p.modules[m as usize].ast.get_ref();
    let src = p.modules[m as usize].source.as_str();
    let ns = a.at_const(a.at_const(cid).as_data.const_def.name).as_data.name.text;
    let name = src.slice(ns.start as usize, ns.end as usize);
    let cname = switch a.attr_ref(cid, AttrKind::ATTR_IMPORT) {
        Some(pin) => src.slice(pin.str_span.start as usize, pin.str_span.end as usize),
        None => name,
    };
    let v = unsafe (*(p.cir as *mut iri::Interp)).eval_const_in(m, cid);
    assert(v.kind == iri::IV_INT || v.kind == iri::IV_BOOL, "the checker folds every constant of an extern block");
    let mut lit = String::new();
    if v.kind == iri::IV_BOOL {
        lit.push_i64(v.i);
    } else if v.i < 0 && !bt_is_unsigned(p.module_ast_const(v.tm).type_at(v.ty).builtin()) {
        if v.i as u64 == 0x8000000000000000u64 {
            lit.push_str("(-9223372036854775807LL - 1)");
        } else {
            lit.format_into("({}LL)", v.i);
        }
    } else {
        lit.format_into("{}ULL", v.i as u64);
    }
    let mut shown = String::new();
    if v.kind != iri::IV_BOOL && lit.as_str().ends_with("ULL") {
        shown.push_u64(v.i as u64);
    } else {
        shown.push_i64(v.i);
    }
    out.format_into(
        "_Static_assert(({}) == {}, \"super-c: constant '{}' must be {} in C\");\n",
        cname,
        lit.as_str(),
        name,
        shown.as_str(),
    );
}

fn header_type_checks(p: &loader::Package, m: ModuleId, items: NodeList, out: &mut String) {
    let a = p.modules[m as usize].ast.get_ref();
    let src = p.modules[m as usize].source.as_str();
    let mut svc = lay::Svc::new(p);
    for j in 0..items.len {
        let sid = a.list(items)[j as usize];
        let sk = a.at_const(sid).kind;
        if sk == NodeKind::NODE_CONST && a.at_const(sid).as_const_def().c_macro {
            header_const_check(p, m, sid, out);
            continue;
        }
        if sk != NodeKind::NODE_STRUCT && sk != NodeKind::NODE_ENUM {
            continue;
        }
        let agg = a.ext_agg(sid);
        let ns = a.at_const(agg.name).as_data.name.text;
        let sname = src.slice(ns.start as usize, ns.end as usize);
        let mut ct = String::new();
        extern_c_raw(p, m, sid, &mut ct);
        out.format_into(
            "_Static_assert(sizeof({}) != 0, \"super-c: '{}' must be a complete C type\");\n",
            ct.as_str(),
            sname,
        );
        if sk == NodeKind::NODE_ENUM {
            let it = p.cir as *mut iri::Interp;
            let mut cur: i64 = -1;
            for k in 0..agg.members.len {
                let vid = a.list(agg.members)[k as usize];
                let ok = unsafe (*it).discr(m, vid, cur, &mut cur);
                assert(ok, "the checker folds every enumerator of an extern block");
                let mut cn = String::new();
                let vs = a.at_const(a.at_const(vid).as_data.variant.name).as_data.name.text;
                cn.push_str(src.slice(vs.start as usize, vs.end as usize));
                mbe::x_alias(p, DefId { module: m, node: sid }, &mut cn, 0);
                out.format_into(
                    "_Static_assert(({}) == {}, \"super-c: '{}::{}' must be {} in C: declare every enumerator of the header's type, in its order\");\n",
                    cn.as_str(),
                    cur,
                    sname,
                    src.slice(vs.start as usize, vs.end as usize),
                    cur,
                );
            }
            continue;
        }
        let l = svc.decl_layout(m, sid);
        assert(l.ok, "the checker lays out every header struct and union");
        out.format_into(
            "_Static_assert(sizeof({}) == {}u && _Alignof({}) == {}u, \"super-c: '{}' must have {} bytes aligned to {} in C: declare every member of the header's type, in its order\");\n",
            ct.as_str(),
            l.size,
            ct.as_str(),
            l.align,
            sname,
            l.size,
            l.align,
        );
        for k in 0..agg.members.len {
            let fid = a.list(agg.members)[k as usize];
            if a.at_const(fid).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let fs = a.at_const(a.at_const(fid).as_data.field.name).as_data.name.text;
            let fname = src.slice(fs.start as usize, fs.end as usize);
            let mut cf = String::new();
            switch a.attr_ref(fid, AttrKind::ATTR_IMPORT) {
                Some(pin) => {
                    cf.push_str(src.slice(pin.str_span.start as usize, pin.str_span.end as usize));
                },
                None => {
                    cf.push_str(fname);
                    if mbe::escaped_stem(fname, |w: str| mbe::c_keyword(w) || mbe::c_std_macro(w)) {
                        cf.push_str("_");
                    }
                },
            }
            let e = format("(({} *)0)->{}", ct.as_str(), cf.as_str());
            let mut cond = String::new();
            let mut desc = String::new();
            header_field_check(p, m, a.member_ty(fid), &e, &mut cond, &mut desc);
            out.format_into(
                "_Static_assert({}, \"super-c: field '{}.{}' must be {} in C\");\n",
                cond.as_str(),
                sname,
                fname,
                desc.as_str(),
            );
            let off = svc.decl_field_offset(m, sid, fid);
            assert(off >= 0, "a laid-out header struct has every field's offset");
            out.format_into(
                "_Static_assert(offsetof({}, {}) == {}u, \"super-c: field '{}.{}' must sit at byte {} in C: declare every member of the header's type, in its order\");\n",
                ct.as_str(),
                cf.as_str(),
                off,
                sname,
                fname,
                off,
            );
        }
    }
}

const UNITY_MAX: usize = 2 << 20;

const U_TU: u8 = 1;
const U_INST: u8 = 2;

fn dctx_worker(slots: *mut Vector<Option<DropCtx>>, p: *const loader::Package, wid: usize) *mut DropCtx {
    let slot = unsafe (*slots).index_mut(wid);
    if slot.is_none() {
        *slot = Some(DropCtx::new(p));
    }
    return switch slot {
        Some(d) => d,
        None => null,
    };
}

// Reusable per-worker workspace for Core IR lowering, move/drop elaboration, inlining, BCE, heap-to-stack
// promotion, and layout queries; reset between functions to amortize heap allocations.
struct DropCtx {
    pub(package) ow: bfx::Owner,
    pub(package) forest: bmp::MoveForest,
    pub(package) facts: bfx::BodyFacts,
    pub(package) cfg: bdf::Cfg,
    pub(package) mv: bdf::MoveFlow,
    pub(package) el: ird::ElabCtx,
    pub(package) inl: inl::InlineCtx,
    pub(package) lir_inlines: bool,
    pub(package) bce: bce::Bce,
    pub(package) h2s: ir_h2s::H2s,
    pub(package) core_ir: bool,
    pub(package) bce_stats: bool,
    pub(package) validate: bool,
    pub(package) proved: bool,
    pub(package) pr: prb::Probe,
    pub(package) lc: lw::LCaches,
    pub(package) esc: Vector<u64>,
    pub(package) lay: lay::Svc,
    pub(package) cl_cache: Map<u64, u64>,
    pub(package) clws: Vector<irl::Lowerer>,
    pub(package) deps: Vector<u64>,
}

extend DropCtx {
    fn new(p: *const loader::Package) DropCtx {
        let pk = unsafe &*p;
        let mut bce = bce::Bce::new();
        bce.rep = pk.opt_rep;
        return DropCtx {
            ow: bfx::Owner::new(p),
            forest: bmp::MoveForest::empty(),
            facts: bfx::BodyFacts::empty(),
            cfg: bdf::Cfg::empty(),
            mv: bdf::MoveFlow::empty(),
            el: ird::ElabCtx::empty(),
            inl: inl::InlineCtx::new(pk.inl_store as *const inl::InlineStore),
            lir_inlines: pk.native && pk.lir_opt,
            bce: bce,
            h2s: ir_h2s::H2s::new(p),
            core_ir: stdlib::getenv("SC_CORE_IR") != null,
            bce_stats: stdlib::getenv("SC_BCE_STATS") != null,
            validate: stdlib::getenv("SC_BC_VALIDATE") != null,
            proved: (pk.cg & bman::CG_NO_PROVE) == 0,
            pr: prb::Probe::new(stdlib::getenv("SC_CEMIT_STATS") != null, stdlib::getenv("SC_BUILD_MEM") != null),
            lay: lay::Svc::new(p),
            lc: lw::LCaches::new(),
            esc: Vector::<u64>::new(),
            deps: Vector::<u64>::new(),
        };
    }

    fn deps_on(self: &mut Self, on: bool) {
        self.deps.truncate(0);
        self.inl.deps.truncate(0);
        self.inl.deps_on = on;
    }

    fn deps_off(self: &mut Self) Vector<u64> {
        self.inl.deps_on = false;
        self.deps.extend_copy(&self.inl.deps);
        self.inl.deps.truncate(0);
        return replace(&mut self.deps, Vector::<u64>::new());
    }

    fn apply_drops(self: &mut Self, lw: &mut irl::Lowerer) u32 {
        return self.apply_drops_of(lw, true);
    }

    fn apply_drops_of(self: &mut Self, lw: &mut irl::Lowerer, allow_inline: bool) u32 {
        let dm = self.pr.start();
        let i0 = self.pr.ns[prb::P_INLINE];
        let ia0 = self.pr.an[prb::P_INLINE];
        let ib0 = self.pr.ab[prb::P_INLINE];
        let n = self.apply_drops_i(lw, allow_inline);
        self.pr.stop_less(prb::P_DROPS, dm, prb::P_INLINE, i0, ia0, ib0);
        return n;
    }

    fn apply_drops_i(self: &mut Self, lw: &mut irl::Lowerer, allow_inline: bool) u32 {
        // Elaborate drops before inlining so spliced callees never require re-analysis; BCE runs
        // afterward on the final elaborated body.
        if !lw.body.elaborated {
            lw.body.elaborated = true;
            if ird::may_schedule(&mut self.ow, &lw.body) {
                self.forest.build_into(&lw.body);
                self.ow.generate_into(&lw.body, &self.forest, &mut self.facts, false);
                self.cfg.build_into(&lw.body);
                self.mv.build_into(&lw.body, &self.forest, &self.facts, &self.cfg);
                ird::elaborate_into(&mut self.ow, &lw.body, &self.forest, &self.facts, &self.mv, &mut self.el);
                ird::insert_drops(&mut lw.body, &mut self.el, &self.forest);
            }
            let mut misses = Vector::<irt::TailMiss>::new();
            let _ = irt::convert(&mut lw.body, &mut self.ow, &mut misses);
            if self.validate {
                bfi::bc_validate_elaborated(&mut self.ow, &lw.body);
            }
        }
        if lw.body.contracts.len() != 0 {
            let pk = lw.p();
            let checks = pk.contract_checks_run(lw.body.module);
            if checks && self.proved {
                let mut conv = irc::CoreBody::compact_from(&lw.body);
                for i in 0..conv.contracts.len() {
                    if conv.contracts[i].kind == CT_ENSURES {
                        ir_ct::skip_site(&mut conv, i);
                    }
                }
                let mut cm = Vector::<irt::TailMiss>::new();
                if irt::convert(&mut conv, &mut self.ow, &mut cm) != 0 {
                    ir_ct::skip_tail_ensures(&mut lw.body, &conv);
                }
            }
            let ra = req_ast(pk, &lw.body);
            if ra != null && lw.body.contracts.len() != 0 {
                note_kept_owns_disjoint(pk, &mut lw.body);
                note_kept_wide_ranges(pk, &mut lw.body);
            }
            ir_ct::skip_contracts(&mut lw.body, checks, pk.pat_checks_run(), ra, lay::target_for(pk.arch).ptr == 4);
            let mut misses = Vector::<irt::TailMiss>::new();
            let _ = irt::convert(&mut lw.body, &mut self.ow, &mut misses);
        }
        let mut ist = inl::InlineStats::new();
        if allow_inline && !self.inl.off && !self.lir_inlines {
            let im = self.pr.start();
            inl::run(lw, &mut self.inl, &mut ist);
            if self.inl.stats_on && ist.considered != 0 {
                let mut iline = String::new();
                inl::stats_line(&ist, &mut iline);
                eprint("{} owner {}:{}\n", iline.as_str(), lw.body.module, lw.body.owner.node);
            }
            if ist.inlined != 0 && self.core_ir {
                let tp9 = lw.p().module_ast_const(lw.body.module).type_bound();
                let iv9 = irv::verify(&lw.body, tp9, lw.pkg);
                if iv9.len() != 0 {
                    eprintln("SC_CORE_IR: inline verify: {}", iv9);
                }
            }
            self.pr.stop(prb::P_INLINE, im);
        } else if allow_inline && !self.inl.off && self.lir_inlines {
            let mut has_np = false;
            for bi in 0..lw.body.blocks_len() {
                if lw.body.block(bi as u32).term.proved == irc::CP_NO_PANIC {
                    has_np = true;
                    break;
                }
            }
            if has_np {
                let im = self.pr.start();
                self.inl.only_nopanic = true;
                inl::run(lw, &mut self.inl, &mut ist);
                self.inl.only_nopanic = false;
                self.pr.stop(prb::P_INLINE, im);
            }
        }
        let mut bst = bce::BceStats::new();
        let _ = bce::run(&mut lw.body, lw.p(), &mut self.bce, &mut bst, false);
        if self.core_ir {
            let be = bce::run(&mut lw.body, lw.p(), &mut self.bce, &mut bst, true);
            if be.len() != 0 {
                eprintln("SC_CORE_IR: {}", be);
            }
            let _ = unsafe atomic::add_u64(&mut CORE_IR_BODIES, 1, 0);
        }
        if self.bce_stats && (bst.total != 0 || bst.ranges_total != 0 || bst.folded != 0) {
            let mut line = String::new();
            bce::stats_line(&bst, &mut line);
            eprint("{} owner {}:{}\n", line.as_str(), lw.body.module, lw.body.owner.node);
            line.free();
        }
        if allow_inline && !self.inl.off {
            let h2s_n = ir_h2s::run(lw, &mut self.ow, &mut self.h2s);
            if h2s_n != 0 && self.core_ir {
                let tp10 = lw.p().module_ast_const(lw.body.module).type_bound();
                let iv10 = irv::verify(&lw.body, tp10, lw.pkg);
                if iv10.len() != 0 {
                    eprintln("SC_CORE_IR: h2s verify: {}", iv10);
                }
            }
        }
        if self.inl.deps_on {
            self.deps.extend_copy(&self.inl.deps);
            self.inl.deps.truncate(0);
            for i in 0..lw.body.blocks_len() {
                let t = &lw.body.block(i as u32).term;
                if t.kind == irc::TM_CALL && t.callee.node != NODE_NONE {
                    self.deps.push(t.callee.module as u64 << 32 | t.callee.node as u64);
                }
            }
        }
        return ist.inlined;
    }
}

fn cemit_free_glue_fields(
    p: &loader::Package,
    cem: &mut cbe::CEmit,
    m: ModuleId,
    fnid: NodeId,
    tgt: DefId,
    out_f: &mut Vector<String>,
    out_t: &mut Vector<TypeId>,
    out_n: &mut Vector<NodeId>,
) bool {
    if tgt.node == NODE_NONE || tgt.module != m {
        return false;
    }
    let a = p.module_ast_const(m);
    let f = a.ext(fnid).function;
    if f.body == NODE_NONE || f.params.len == 0 {
        return false;
    }
    let src = p.modules[m as usize].source.as_str();
    let nsp = a.at_const(f.name).as_data.name.text;
    if src.slice(nsp.start as usize, nsp.end as usize) != "free" {
        return false;
    }
    let tn = a.at_const(tgt.node);
    if tn.kind != NodeKind::NODE_STRUCT || a.ext_agg(tgt.node).is_union || a.ext(tgt.node).aggregate.generics.len != 0 {
        return false;
    }
    let is_tuple = a.ext_agg(tgt.node).is_tuple;
    let ms = a.ext(tgt.node).aggregate.members;
    for i in 0..ms.len {
        let fid = a.list(ms)[i as usize];
        let fnode = a.at_const(fid);
        if !is_tuple && fnode.kind != NodeKind::NODE_FIELD {
            continue;
        }
        let ftn = if is_tuple {
            fid
        } else {
            fnode.as_data.field.ty
        };
        let ft = a.type_of(ftn);
        if ft == TYPE_NONE {
            continue;
        }
        let fk = a.type_at(ft).kind;
        if fk == TypeKind::TYPE_POINTER || fk == TypeKind::TYPE_REFERENCE {
            continue;
        }
        if !cem.is_destructible(m, ft) {
            continue;
        }
        if !a.free_touches(fnid, fid) {
            let mut fname = String::new();
            if is_tuple {
                fname.push_str("_");
                fname.push_u64(i);
            } else {
                cem.mg.ident(m, a.at_const(fnode.as_data.field.name).as_data.name.text, &mut fname);
            }
            out_f.push(fname);
            out_t.push(ft);
            out_n.push(fid);
        }
    }
    return out_f.len() != 0;
}

fn parallel_shutdown_mask(p: &loader::Package, live: *const bool) u32 {
    let mut mask: u32 = 0;
    let mi = p.find("std::parallel::io");
    if mi >= 0 && module_emits(p, live, mi as usize) {
        mask |= 1;
    }
    let mb = p.find("std::parallel::blocking");
    if mb >= 0 && module_emits(p, live, mb as usize) {
        mask |= 2;
    }
    let mr = p.find("std::parallel::runtime");
    if mr >= 0 && module_emits(p, live, mr as usize) {
        mask |= 4;
    }
    return mask;
}

fn native_assemble(
    p: &loader::Package,
    cem: &mut cbe::CEmit,
    acc: &SeedAcc,
    cdefs: &Segs,
    sdefs: &Segs,
    reg_names: &Vector<String>,
    testing: bool,
    main_shut: u32,
    o: &mut CemitOut,
) {
    let n = p.modules.len();
    for i in 0..acc.ch.chunk_mod.len() {
        if acc.ch.chunk_mod[i] == 65534 {
            o.unit[acc.ch.chunk_own[i] as usize] |= U_INST;
        } else {
            o.unit[acc.ch.chunk_mod[i] as usize] |= U_TU;
        }
    }
    let mut pe: u32 = 0;
    for i in 0..cem.sh_blk_k.len() {
        if cem.sh_blk_e[i] != pe {
            o.unit[(cem.sh_blk_k[i] >> 32) as usize] |= U_INST;
        }
        pe = cem.sh_blk_e[i];
    }
    for i in 0..cdefs.end.len() {
        o.unit[cdefs.own[i] as usize] |= U_INST;
    }
    for i in 0..sdefs.end.len() {
        o.unit[sdefs.own[i] as usize] |= U_INST;
    }
    pe = 0;
    for i in 0..cem.sh_dyt_k.len() {
        if cem.sh_dyt_e[i] != pe {
            o.unit[cem.dyt_own[i] as usize] |= U_INST;
        }
        pe = cem.sh_dyt_e[i];
        if let Some(l) = &mut cem.lir {
            l.claim_data(cem.dyt_sym.at(i).as_str(), cem.dyt_own[i]);
        }
    }
    for t in 0..n {
        if module_has_asm(p, t) {
            o.unit[t] |= U_TU;
        }
    }
    if acc.have_main && !testing {
        let mm = acc.main_mod as usize;
        if acc.main_argv {
            cem.mg.mark_ctx = mm as i64;
            let g9 = p.prelude_lookup("Global", true);
            let s9 = p.prelude_lookup("str", true);
            let v9 = p.prelude_lookup("Vector", true);
            cem.mg.mark_used(g9.mid);
            cem.mg.mark_used(g9.mid | 0x8000);
            cem.mg.mark_used(s9.mid);
            cem.mg.mark_used(s9.mid | 0x8000);
            cem.mg.mark_used(v9.mid | 0x8000);
        }
        o.unit[mm] |= U_TU;
        cem.lir_main_wrapper(mm as ModuleId, acc.main_argv, main_shut);
        cem.lir_claim(mm as u32, "the C `main`", false);
    }
    let mut zi = cem.sent_seen.iter();
    while let Some(a) = zi.next() {
        o.zst.push(*a);
    }
    o.zst.sort();
    let mut ord = Vector::<KeyIdx>::with_capacity(reg_names.len());
    for i in 0..reg_names.len() {
        ord.push(KeyIdx { key: reg_names[i].as_str(), idx: i as u32 });
    }
    ord.sort_by(key_idx_cmp);
    for k in 0..ord.len() {
        if k != 0 {
            o.reg_inputs.push_str(" ");
        }
        o.reg_inputs.push_str(ord[k].key);
    }
}

fn cemit_assemble(
    p: &mut loader::Package,
    cem: &mut cbe::CEmit,
    em: &mut tbe::TuEmit,
    acc: &mut SeedAcc,
    ext_incs: &String,
    gated_incs: &String,
    xhdrs: &Vector<XHdr>,
    si_names: &Vector<String>,
    si_defs: &Vector<String>,
    si_packs: &mut Vector<mbe::WrapReq>,
    macros_out: &String,
    cdefs: &Segs,
    sdefs: &Segs,
    tdecl: &Segs,
    reg_names: &Vector<String>,
    reg_decls: &Vector<String>,
    vis9: str,
    testing: bool,
    main_shut: u32,
    o: &mut CemitOut,
) {
    let n = p.modules.len();
    let mut prev_tus = Vector::<u32>::new();
    let mut prev_insts = Vector::<u32>::new();
    shard_meta_read(&p.gen_root, p, &mut prev_tus, &mut prev_insts);
    let ps = acc.protos.as_str();
    let mut poff = Vector::<u64>::new();
    {
        let mut c0: usize = 0;
        for _i in 0..acc.ch.chunk_mod.len() {
            poff.push(c0 as u64);
            while c0 < ps.len() && ps.byte_at(c0) != 10 {
                c0 += 1;
            }
            if c0 < ps.len() {
                c0 += 1;
            }
        }
        poff.push(c0 as u64);
    }
    for src_em in [false, true] {
        let mut ri: usize = 0;
        while ri < if src_em {
            em.mg.agg_reqs.len()
        } else {
            cem.mg.agg_reqs.len()
        } {
            let (pm, it, ns) = if src_em {
                let r = em.mg.agg_reqs.at(ri);
                (r.pm, r.it, r.subs.len())
            } else {
                let r = cem.mg.agg_reqs.at(ri);
                (r.pm, r.it, r.subs.len())
            };
            for si in 0..ns {
                let sb = if src_em {
                    *em.mg.agg_reqs.at(ri).subs.at(si)
                } else {
                    *cem.mg.agg_reqs.at(ri).subs.at(si)
                };
                em.mg.push_msub(sb);
            }
            let _ = em.emit_agg_inst(pm, it);
            em.mg.pop_subs(ns);
            ri += 1;
        }
    }
    o.skips += em.refused;
    let mut ds = DefSet::new();
    let mut fd = FwdDecls::new();
    let nx = xhdrs.len() as u32;
    for i in 0..xhdrs.len() {
        let mut nm = String::from_str("__scx");
        let mut w: usize = 1000;
        while w > 1 && i < w {
            nm.push_str("0");
            w /= 10;
        }
        nm.push_u64(i as u64);
        let mut body = xhdrs[i].defs.clone();
        body.push_string(&xhdrs[i].checks);
        let d = ds.add(&nm, &body, p.core_module);
        assert(d == i as u32, "the extern headers are the first definition headers");
        for k in 0..xhdrs[i].names.len() {
            fd.add_header(&xhdrs[i].names[k], d);
        }
    }
    let mut ws = Vector::<mbe::WrapReq>::new();
    {
        let mut seen = Set::<u64>::new();
        wrap_collect(&mut em.mg.wrap_reqs, &mut seen, &mut ws);
        wrap_collect(&mut cem.mg.wrap_reqs, &mut seen, &mut ws);
    }
    ws.sort_by(wrap_req_cmp);
    let mut wfirst = Map::<u64, u32>::new();
    for j in 0..ws.len() {
        let k = nkey(fnv(&ws[j].elem));
        if !wfirst.contains_key(&k) {
            wfirst.insert(k, j as u32);
        }
    }
    let mut wplaced = Vector::<bool>::new();
    wplaced.resize_default(ws.len());
    let nck = em.chunk_off.len();
    for i in 0..nck {
        let a = em.chunk_off[i] as usize;
        let b = if i + 1 < nck {
            em.chunk_off[i + 1] as usize
        } else {
            em.out.len()
        };
        let body = em.out.as_str().slice(a, b);
        let nm = em.chunk_name.as_str().slice(
            cap_pe(&em.chunk_name_end, i as u32) as usize,
            em.chunk_name_end[i] as usize,
        );
        let w0 = switch wfirst.get(&nkey(fnv(nm))) {
            Some(v) => (*v) as usize,
            None => ws.len(),
        };
        let mut w1 = w0;
        while w1 < ws.len() && ws[w1].elem.as_str() == nm {
            w1 += 1;
        }
        let d = if w0 == w1 {
            ds.add(nm, body, em.chunk_own[i])
        } else {
            let mut wt = String::new();
            for j in w0..w1 {
                wrap_typedef(struct_def_name(&ws[j].body), &mut wt);
            }
            wt.push_str(body);
            for j in w0..w1 {
                wt.push_string(&ws[j].body);
            }
            ds.add(nm, &wt, em.chunk_own[i])
        };
        for j in w0..w1 {
            let mut line = String::new();
            let wn = struct_def_name(&ws[j].body);
            wrap_typedef(wn, &mut line);
            fd.add(wn, &line, d);
            wplaced.set(j, true);
        }
        if em.chunk_enum[i] {
            fd.add(nm, body, d);
        }
        if nm == "str" {
            ds.body.txt.push_str(
                "static inline bool __sc_str_eq(str a, str b) { return a.len == b.len && (a.len == 0 || memcmp(a.ptr, b.ptr, a.len) == 0); }\n",
            );
            ds.body.end.set(d as usize, ds.body.txt.len() as u32);
        }
    }
    for bi in 0..acc.env_bodies.len() {
        if !em.env_done(*acc.env_names.at(bi)) {
            em.mark_env_done(*acc.env_names.at(bi));
            let body = acc.env_bodies.at(bi).as_str();
            let _ = ds.add(struct_def_name(body), body, acc.env_own[bi]);
        }
    }
    for j in 0..ws.len() {
        if !wplaced[j] {
            let mut line = String::new();
            let wn = struct_def_name(&ws[j].body);
            wrap_typedef(wn, &mut line);
            fd.add(wn, &line, ANY_HOME);
        }
    }
    let mut lp0 = 0xFFFFFFFFFFFFFFFFu64 as usize;
    {
        let mut pks = Vector::<mbe::WrapReq>::new();
        let mut seen = Set::<u64>::new();
        wrap_collect(&mut em.mg.pack_reqs, &mut seen, &mut pks);
        wrap_collect(&mut cem.mg.pack_reqs, &mut seen, &mut pks);
        pks.sort_by(wrap_req_cmp);
        let np = pks.len();
        let mut spk = Vector::<mbe::WrapReq>::new();
        wrap_collect(si_packs, &mut seen, &mut spk);
        spk.sort_by(wrap_req_cmp);
        for j in 0..spk.len() {
            pks.push(replace(spk.index_mut(j), mbe::WrapReq { h: 0, elem: String::new(), body: String::new() }));
        }
        for j in 0..pks.len() {
            let d = ds.add(&pks[j].elem, &pks[j].body, p.core_module);
            if j == np {
                lp0 = d as usize;
            }
            let mut line = String::new();
            wrap_typedef(&pks[j].elem, &mut line);
            fd.add(&pks[j].elem, &line, d);
        }
    }
    let si0 = ds.key.len();
    for i in 0..si_names.len() {
        let def = si_defs.at(i).as_str();
        let mut body = gated_incs.clone();
        body.push_str(def);
        let d = ds.add(si_names.at(i).as_str(), &body, p.core_module);
        let mut line = String::from_str(def.slice(0, def.find("{") as usize).trim_end());
        line.push_str(";\n");
        fd.add(si_names.at(i).as_str(), &line, d);
    }
    for j in 0..cem.stat_items.len() {
        if p.modules[cem.stat_items.at(j).def.module as usize].backend {
            let sl = cem.stat_decls.as_str().slice(cap_pe(&cem.stat_end, j as u32) as usize, cem.stat_end[j] as usize);
            fd.add(&cem.stat_items.at(j).sym, sl, ANY_HOME);
        }
    }
    let nd = ds.key.len();
    let mut def_used = Vector::<u8>::new();
    def_used.resize_default(nd);
    ds.stems();
    let mut tf = Vector::<u32>::with_capacity(nd);
    tf.resize_default(nd);
    for pass in 0..2 {
        let src = if pass == 0 {
            em.fwd2.as_str()
        } else {
            cem.env_fwd.as_str()
        };
        let mut a: usize = 0;
        while a < src.len() {
            let mut b = a;
            while src.byte_at(b) != 10 {
                b += 1;
            }
            let line = src.slice(a, b + 1);
            let name = typedef_name(line);
            let home = switch ds.idx.get(&nkey(fnv(name))) {
                Some(v) => *v,
                None => ANY_HOME,
            };
            if fd.add(name, line, home) && home != ANY_HOME {
                tf.set(home as usize, fd.seg.end.len() as u32);
            }
            a = b + 1;
        }
    }
    let mut incd = Vector::<u8>::new();
    incd.resize_default(nd);
    let mut needp = Vector::<Vector<u32>>::with_capacity(n);
    needp.resize_default(n);
    for i in 0..cem.hdr_k.len() {
        let own = cem.hdr_k[i] as usize;
        let k = nkey(cem.hdr_h[i]);
        switch ds.idx.get(&k) {
            Some(d) => needp.index_mut(own).push(*d),
            None => {},
        }
    }
    let mut ph = Vector::<String>::with_capacity(n);
    for _i in 0..n {
        ph.push(String::new());
    }
    let mut fwd_aux = String::new();
    {
        let mut pe: u32 = 0;
        for i in 0..cem.sh_aux_k.len() {
            let e = cem.sh_aux_e[i];
            let text = cem.aux.as_str().slice(pe as usize, e as usize);
            if cem.aux_own[i] == 0xFFFF as ModuleId {
                fwd_aux.push_str(text);
            } else {
                ph.index_mut(cem.aux_own[i] as usize).push_str(text);
            }
            pe = e;
        }
    }
    for i in 0..acc.ch.chunk_mod.len() {
        let pl = ps.slice(poff[i] as usize, poff[i + 1] as usize);
        if !(pl.len() >= 7 && pl.slice(0, 7) == "static ") {
            ph.index_mut(acc.ch.chunk_own[i] as usize).push_str(pl);
        }
    }
    for j in 0..cem.stat_items.len() {
        let sl = cem.stat_decls.as_str().slice(cap_pe(&cem.stat_end, j as u32) as usize, cem.stat_end[j] as usize);
        ph.index_mut(emit_owner(p, cem.stat_items.at(j).def.module) as usize).push_str(sl);
    }
    for i in 0..tdecl.end.len() {
        ph.index_mut(tdecl.own[i] as usize).push_str(tdecl.at(i));
    }
    let mut xd = XDecls::new();
    for i in 0..xhdrs.len() {
        for k in 0..xhdrs[i].names.len() {
            xd.add_header(&xhdrs[i].names[k], i as u32);
        }
    }
    for m in 0..n {
        xd.add_all(&ph[m], &fd);
    }
    {
        let mut protos = String::new();
        let mut xp = String::new();
        let mut deps = Vector::<u32>::new();
        split_protos(&cem.extern_protos, &mut fd, &mut incd, &mut deps, &mut protos, &mut xp);
        if cem.blk_protos.len() != 0 {
            protos.push_str("void __sc_blocking_run(void (*__r)(void *), void *__e);\n");
        }
        split_protos(&cem.blk_protos, &mut fd, &mut incd, &mut deps, &mut protos, &mut xp);
        xd.add_all(&xp, &fd);
        let mut rest = String::new();
        rest.reserve(
            cem.dyn_defs.len() + macros_out.len() + fwd_aux.len() + protos.len() + cem.dyn_decls.len() + cem.sent_decls.len(),
        );
        rest.push_string(&cem.dyn_defs);
        rest.push_string(macros_out);
        rest.push_string(&fwd_aux);
        rest.push_string(&protos);
        rest.push_string(&cem.dyn_decls);
        rest.push_string(&cem.sent_decls);
        let mut fh = String::from_str(
            "#ifndef SC_CEMIT_FWD_H\n#define SC_CEMIT_FWD_H\n#include \"super_rt.h\"\n#include <math.h>\n#include <pthread.h>\ntypedef struct { const uint8_t *ptr; size_t len; } SCslice;\ninline void *__sc_wrap(const void *p) { return (void *)p; }\n#pragma GCC diagnostic ignored \"-Wunused-but-set-variable\"\n#pragma GCC diagnostic ignored \"-Wunused-variable\"\n#pragma GCC diagnostic ignored \"-Wunused-function\"\n#pragma GCC diagnostic ignored \"-Wunused-parameter\"\n#pragma GCC diagnostic ignored \"-Wunused-label\"\n",
        );
        fh.push_string(ext_incs);
        fh.push_string(&cem.dyn_pairs);
        deps.clear();
        fd.scan_def(ext_incs.as_str(), NO_HOME, 0, &mut incd, &mut deps);
        fd.scan_def(&rest, NO_HOME, 0, &mut incd, &mut deps);
        ds.sort_by_stem(&mut deps);
        for k in 0..deps.len() {
            if deps[k] < nx {
                def_inc(0, &ds.stem[deps[k] as usize], &mut fh);
            }
            incd.set(deps[k] as usize, 0);
        }
        simd_level_fn(p, &mut fh);
        fd.copy(&rest, NO_HOME, &incd, &mut fh);
        fh.push_string(&rest);
        fh.push_str("#endif\n");
        o.fwd_h = fh;
    }
    for i in 0..acc.ch.chunk_mod.len() {
        o.ck_off.push(acc.ch.chunk_off[i] as u32);
        o.ck_end.push(acc.ch.chunk_end[i] as u32);
        o.ck_shard.push(0);
        if acc.ch.chunk_mod[i] == 65534 {
            o.inst_chunks.index_mut(acc.ch.chunk_own[i] as usize).push(i as u32);
        } else {
            o.tu_chunks.index_mut(acc.ch.chunk_mod[i] as usize).push(i as u32);
        }
    }
    for m in 0..n {
        let has_tu = o.tu_chunks[m].len() != 0 || acc.have_main && !testing && m as u64 == acc.main_mod;
        if ph[m].len() == 0 && !has_tu {
            continue;
        }
        let path = p.modules[m].path.as_str();
        let d = mod_depth(path);
        let mut t = String::new();
        t.reserve(ph[m].len() + 256);
        hdr_open("SC_P_", path, &mut t);
        inc_line(d, "__sc_fwd", ".h", &mut t);
        let np = needp.index_mut(m);
        np.sort();
        np.dedup();
        for k in 0..np.len() {
            incd.set(np[k] as usize, 1);
        }
        fd.scan_def(&ph[m], NO_HOME, 0, &mut incd, np);
        ds.sort_by_stem(np);
        for k in 0..np.len() {
            def_inc(d, &ds.stem[np[k] as usize], &mut t);
        }
        fd.flush_unseen(NO_HOME, &incd, &mut t);
        for k in 0..np.len() {
            incd.set(np[k] as usize, 0);
        }
        t.push_string(&ph[m]);
        t.push_str("#endif\n");
        o.protos_h.set(m, t);
    }
    let mut sdefs9 = Set::<u64>::new();
    struct_def_names(&ds.body.txt, &mut sdefs9);
    let recs9 = inst_recs(p);
    let mut ih = Vector::<String>::with_capacity(n);
    for _i in 0..n {
        ih.push(String::new());
    }
    {
        let mut pe: u32 = 0;
        for i in 0..cem.sh_blk_k.len() {
            let e = cem.sh_blk_e[i];
            ih.index_mut((cem.sh_blk_k[i] >> 32) as usize).push_str(
                cem.blk_defs.as_str().slice(pe as usize, e as usize),
            );
            pe = e;
        }
        for i in 0..cdefs.end.len() {
            ih.index_mut(cdefs.own[i] as usize).push_str(cdefs.at(i));
        }
        for i in 0..sdefs.end.len() {
            ih.index_mut(sdefs.own[i] as usize).push_str(sdefs.at(i));
        }
        pe = 0;
        for i in 0..cem.sh_dyt_k.len() {
            let e = cem.sh_dyt_e[i];
            ih.index_mut(cem.dyt_own[i] as usize).push_str(cem.dyn_tabs.as_str().slice(pe as usize, e as usize));
            pe = e;
            if let Some(l) = &mut cem.lir {
                l.claim_data(cem.dyt_sym.at(i).as_str(), cem.dyt_own[i]);
            }
        }
    }
    if acc.have_main && !testing && acc.main_argv {
        cem.mg.mark_ctx = acc.main_mod as i64;
        let g9 = p.prelude_lookup("Global", true);
        let s9 = p.prelude_lookup("str", true);
        let v9 = p.prelude_lookup("Vector", true);
        cem.mg.mark_used(g9.mid);
        cem.mg.mark_used(g9.mid | 0x8000);
        cem.mg.mark_used(s9.mid);
        cem.mg.mark_used(s9.mid | 0x8000);
        cem.mg.mark_used(v9.mid | 0x8000);
        cem.mg.need_name(fnv("Vector__str"), true);
        cem.mg.need_name(fnv("str"), true);
        cem.mg.need_name(fnv("Global"), false);
    }
    let tnr = TnRows::new(&cem.mg, 2 * n + 1);
    let mut pend = Vector::<u32>::new();
    let mut dv = Vector::<u32>::new();
    let mut tu_dv = Vector::<Vector<u32>>::new();
    tu_dv.resize_default(n);
    let mut inst_dv = Vector::<Vector<u32>>::new();
    inst_dv.resize_default(n);
    let mut tail9 = String::new();
    if acc.have_main && !testing {
        cemit_main_wrapper(&mut tail9, acc.main_argv, main_shut);
    }
    let mut rsel = Vector::<Vector<u32>>::new();
    xd_rows(
        &xd,
        &o.tu_chunks,
        &o.inst_chunks,
        &acc.ch.bufs,
        &o.ck_off,
        &o.ck_end,
        &ih,
        acc.main_mod as usize,
        &tail9,
        p.jobs,
        &mut rsel,
    );
    let mut lay = Vector::<String>::with_capacity(nd);
    lay.resize_default(nd);
    for pass in 0..2 {
        for t in 0..n {
            let is_inst = pass == 1;
            let has_wrap = !is_inst && acc.have_main && !testing && t as u64 == acc.main_mod;
            let cks = if is_inst {
                o.inst_chunks.at(t)
            } else {
                o.tu_chunks.at(t)
            };
            if cks.len() == 0 && !has_wrap && (!is_inst || ih[t].len() == 0) && (is_inst || !module_has_asm(p, t)) {
                continue;
            }
            let path = p.modules[t].path.as_str();
            let d = mod_depth(path);
            let src9 = if is_inst {
                (mbe::CTX_INST | t as i64) as u64
            } else {
                t as u64
            };
            let mut has_top_asm = false;
            if !is_inst && p.modules[t].has_ast {
                let a9 = p.module_ast_const(t as ModuleId);
                let its9 = a9.at_const(a9.root).as_data.program.items;
                for i9 in 0..its9.len {
                    if a9.at_const(a9.list(its9)[i9 as usize]).kind == NodeKind::NODE_ASM {
                        has_top_asm = true;
                        break;
                    }
                }
            }
            let mut nsh = if has_top_asm {
                1usize
            } else {
                shard_rule(p, t, is_inst) as usize
            };
            if nsh == 0 {
                let mut bytes: usize = 0;
                for k in 0..cks.len() {
                    let i = cks[k] as usize;
                    bytes += (o.ck_end[i] - o.ck_off[i]) as usize + (poff[i + 1] - poff[i]) as usize;
                }
                let prev = if is_inst {
                    prev_insts[t]
                } else {
                    prev_tus[t]
                };
                nsh = shard_policy(bytes, prev) as usize;
            }
            let mut heads = Vector::<String>::with_capacity(nsh);
            for _k in 0..nsh {
                heads.push(String::new());
            }
            let mut last: u8 = 0;
            for k in 0..cks.len() {
                let i = cks[k] as usize;
                let pl = ps.slice(poff[i] as usize, poff[i + 1] as usize);
                let is_static = pl.len() >= 7 && pl.slice(0, 7) == "static ";
                if !is_static {
                    last = if nsh == 1 {
                        0u8
                    } else {
                        (item_hash(pl) % nsh as u64) as u8
                    };
                } else {
                    heads.index_mut(last as usize).push_str(pl);
                }
                o.ck_shard.set(i, last);
            }
            if is_inst {
                heads.index_mut(0).push_string(&ih[t]);
                let inc = unit_incs(
                    cem,
                    &ds,
                    &mut fd,
                    &mut incd,
                    &xd,
                    rsel.at(n + t),
                    src9,
                    d,
                    &tnr,
                    &mut pend,
                    &mut dv,
                    &mut def_used,
                );
                o.inst_incs.set(t, inc);
                inst_dv.set(t, dv.clone());
                o.inst_heads.set(t, heads);
                o.unit[t] |= U_INST;
                continue;
            }
            if p.modules[t].has_ast {
                let head0 = heads.index_mut(0);
                let a9 = p.module_ast_const(t as ModuleId);
                let its9 = a9.at_const(a9.root).as_data.program.items;
                for i9 in 0..its9.len {
                    let nid9 = a9.list(its9)[i9 as usize];
                    if a9.at_const(nid9).kind == NodeKind::NODE_ASM {
                        let tsp9 = a9.at_const(a9.ext(nid9).asm_stmt.template).as_data.literal.raw;
                        head0.push_str("__asm__(");
                        cbe::push_c_asm_str(
                            p.modules[t].source.as_str().slice(tsp9.start as usize, tsp9.end as usize),
                            head0,
                        );
                        head0.push_str(");\n");
                        continue;
                    }
                    if a9.at_const(nid9).kind != NodeKind::NODE_STATIC_ASSERT {
                        continue;
                    }
                    let bd9 = a9.at_const(nid9).as_binary();
                    head0.push_str("_Static_assert(true, ");
                    if bd9.right != NODE_NONE {
                        let rsp9 = a9.at_const(bd9.right).as_data.literal.raw;
                        head0.push_str(p.modules[t].source.as_str().slice(rsp9.start as usize, rsp9.end as usize));
                    } else {
                        head0.push_str("\"static assertion failed\"");
                    }
                    head0.push_str(");\n");
                }
                cem.mg.mark_ctx = t as i64;
                cem.mg.no_edges = true;
                cemit_layout_asserts(p, cem, t as ModuleId, &recs9, &sdefs9, &ds, &mut lay, head0);
                cem.mg.no_edges = false;
            }
            let mut tail = String::new();
            if has_wrap {
                cemit_main_wrapper(&mut tail, acc.main_argv, main_shut);
                cem.lir_main_wrapper(t as ModuleId, acc.main_argv, main_shut);
                cem.lir_claim(t as u32, "the C `main`", false);
            }
            let inc = unit_incs(
                cem,
                &ds,
                &mut fd,
                &mut incd,
                &xd,
                rsel.at(t),
                src9,
                d,
                &tnr,
                &mut pend,
                &mut dv,
                &mut def_used,
            );
            o.tu_incs.set(t, inc);
            tu_dv.set(t, dv.clone());
            o.tu_heads.set(t, heads);
            o.tu_tail.set(t, tail);
            o.unit[t] |= U_TU;
        }
    }
    let mut deps = Vector::<u32>::new();
    let mut ddeps = Vector::<Vector<u32>>::new();
    ddeps.resize_default(nd);
    let ne = nd - si0;
    let lazy = if lp0 < si0 {
        si0 - lp0
    } else {
        0
    };
    for j in 0..ne + lazy {
        let x = if j < ne {
            si0 + j
        } else {
            lp0 + j - ne
        };
        if def_used[x] == 0 {
            continue;
        }
        deps.clear();
        fd.scan_def(ds.body.at(x), x as u32, pick(j < ne, 2u32, 1u32), &mut incd, &mut deps);
        for k in 0..deps.len() {
            def_used.set(deps[k] as usize, 1);
            incd.set(deps[k] as usize, 0);
        }
    }
    for d in 0..nd {
        if (d >= si0 || d >= lp0) && def_used[d] == 0 {
            o.defs_h.push(String::new());
            o.defs_own.push(ds.body.own[d]);
            continue;
        }
        let body = ds.body.at(d);
        deps.clear();
        fd.scan_def(body, d as u32, pick(d >= si0, 2u32, 1u32), &mut incd, &mut deps);
        ddeps.set(d, deps.clone());
        if d as u32 < nx {
            for k in 0..xhdrs[d].pre.len() {
                let x = xhdrs[d].pre[k];
                if incd[x as usize] == 0 {
                    incd.set(x as usize, 1);
                    deps.push(x);
                }
            }
        }
        ds.sort_by_stem(&mut deps);
        let mut t = String::new();
        t.reserve(body.len() + 64 * deps.len() + 128);
        def_guard(&ds.stem[d], &mut t);
        t.push_str("#include \"../__sc_fwd.h\"\n");
        for k in 0..deps.len() {
            let x = deps[k] as usize;
            t.push_str("#include \"");
            t.push_string(&ds.stem[x]);
            t.push_str(".h\"\n");
        }
        if d as u32 < nx {
            t.push_string(&xhdrs[d].line);
        }
        if tf[d] != 0 {
            t.push_str(fd.seg.at((tf[d] - 1) as usize));
        }
        fd.flush_unseen(d as u32, &incd, &mut t);
        t.push_str(body);
        t.push_string(&lay[d]);
        t.push_str("#endif\n");
        for k in 0..deps.len() {
            incd.set(deps[k] as usize, 0);
        }
        o.defs_h.push(t);
        o.defs_own.push(ds.body.own[d]);
    }
    let xr = x_reach(nx, &ddeps);
    for t in 0..n {
        let lc = p.is_libc(t as i32);
        o.tu_x.set(t, lc || x_any(&xr, &tu_dv[t]));
        o.inst_x.set(t, lc || x_any(&xr, &inst_dv[t]));
    }
    let used = unit_reach(ddeps.len(), &ddeps, &tu_dv, &inst_dv);
    let mut xall = String::new();
    for d in 0..nx {
        if xhdrs[d as usize].checks.len() != 0 && (!used[d as usize] || p.native) {
            def_inc(0, &ds.stem[d as usize], &mut xall);
        }
    }
    o.reg_x = xall.len() != 0;
    o.defs_stem = replace(&mut ds.stem, Vector::<String>::new());
    for t in 0..n {
        o.tus.set(t, replace(acc.ch.bufs.index_mut(t), String::new()));
    }
    o.inst_c = replace(acc.ch.bufs.index_mut(n), String::new());
    {
        let mut rg = String::new();
        rg.push_string(&cem.sent_defs);
        let mut zi = cem.sent_seen.iter();
        while let Some(a) = zi.next() {
            o.zst.push(*a);
        }
        o.zst.sort();
        if reg_names.len() != 0 {
            let mut ord = Vector::<u32>::with_capacity(reg_names.len());
            for i in 0..reg_names.len() {
                ord.push(i as u32);
            }
            {
                let mut kv = Vector::<KeyIdx>::with_capacity(ord.len());
                for i in 0..ord.len() {
                    kv.push(KeyIdx { key: reg_names[i].as_str(), idx: i as u32 });
                }
                kv.sort_by(key_idx_cmp);
                for i in 0..ord.len() {
                    ord.set(i, kv[i].idx);
                }
            }
            for k in 0..ord.len() {
                rg.push_str("extern ");
                rg.push_str(vis9);
                rg.push_str("const ");
                rg.push_string(&reg_decls[ord[k] as usize]);
                rg.push_str(";\n");
            }
            rg.push_str("static const void *const __sc_reflect_roots[] = {");
            for k in 0..ord.len() {
                rg.push_str(mbe::if_s(k == 0, " &", ", &"));
                rg.push_string(&reg_names[ord[k] as usize]);
                if k != 0 {
                    o.reg_inputs.push_str(" ");
                }
                o.reg_inputs.push_string(&reg_names[ord[k] as usize]);
            }
            rg.push_str(
                " };\n__attribute__((constructor)) static void __sc_reflect_init(void) { __sc_reflect_register(__sc_reflect_roots, sizeof(__sc_reflect_roots) / sizeof(__sc_reflect_roots[0])); }\n",
            );
        }
        if dit_byte(p, has_ct_attr(p)) {
            rg.push_str(
                "unsigned long getauxval(unsigned long);\nunsigned char __sc_dit;\n__attribute__((constructor)) static void __sc_dit_init(void) { __sc_dit = (getauxval(16) & ",
            );
            rg.format_into("{}UL) != 0; }}\n", tgt::DIT_HWCAP_BIT);
        }
        if cbe::sve_byte(p) {
            rg.push_str(
                "unsigned long getauxval(unsigned long);\nunsigned char __sc_sve;\n__attribute__((constructor)) static void __sc_sve_init(void) { __sc_sve = (getauxval(16) & ",
            );
            rg.format_into("{}UL) != 0; }}\n", tgt::SVE_HWCAP_BIT);
        }
        let mut rc = String::from_str("#include \"__sc_fwd.h\"\n");
        rc.push_string(&xall);
        rc.push_str("SC_RT_EXTERNS\nSC_RT_X(__sc_wrap)\n");
        fd.copy(&rg, NO_HOME, &incd, &mut rc);
        rc.push_string(&rg);
        o.registry_c = rc;
    }
}

const fn nkey(h: u64) u64 {
    return h & 0xFFFFFFFFFFFFFFFE;
}

const NO_HOME: u32 = 0xFFFFFFFF;
const ANY_HOME: u32 = 0xFFFFFFFE;

fn c_next_key(filt: &Vector<u64>, keys: &Map<u64, u32>, text: str, i: &mut usize, track_depth: bool, depth: &mut u32) u32 {
    let n = text.len();
    while *i < n {
        let c = text.byte_at(*i);
        let cls = C_CLASS[c as usize];
        if cls != C_IDENT {
            if track_depth {
                if c == b'(' {
                    *depth += 1;
                } else if c == b')' && *depth > 0 {
                    *depth -= 1;
                }
            }
            *i = if cls == C_OPEN {
                c_skip(text, *i)
            } else {
                *i + 1
            };
            continue;
        }
        let mut h: u64 = 0xcbf29ce484222325;
        while *i < n && c_ident_byte(text.byte_at(*i)) {
            h = (h ^ text.byte_at(*i) as u64).wrapping_mul(0x100000001b3);
            *i += 1;
        }
        h = nkey(h);
        if (filt[(h & 0xFFFF) as usize / 64] >> (h & 63) & 1) == 0 {
            continue;
        }
        switch keys.get(&h) {
            Some(v) => {
                return *v;
            },
            None => {},
        }
    }
    return 0xFFFFFFFFu32;
}

// Deduplicated table of emitted C forward declarations with per-TU bloom/stamp filtering so each
// shard header includes only forward declarations referenced by its bodies.
struct FwdDecls {
    pub(package) seg: Segs,
    pub(package) home: Vector<u32>, // owning module index per forward declaration
    pub(package) always: Vector<bool>,
    keys: Map<u64, u32>,
    filt: Vector<u64>,
    stamp: Vector<u32>, // per-entry generation tag matched against `serial`
    hits: Vector<u32>,
    serial: u32,
}

extend FwdDecls {
    fn new() FwdDecls {
        let mut filt = Vector::<u64>::new();
        filt.resize_default(1024);
        return FwdDecls { seg: Segs::new(), filt: filt };
    }

    fn add_in(self: &mut Self, name: str, text: str, home: u32, always: bool) bool {
        let h = nkey(fnv(name));
        if self.keys.contains_key(&h) {
            return false;
        }
        self.keys.insert(h, self.seg.end.len() as u32);
        let w = (h & 0xFFFF) as usize / 64;
        self.filt.set(w, self.filt[w] | 1u64 << (h & 63));
        if always {
            self.seg.push_empty(0);
        } else {
            self.seg.txt.push_str(text);
            self.seg.close(0);
        }
        self.home.push(home);
        self.always.push(always);
        self.stamp.push(0);
        return true;
    }

    fn add(self: &mut Self, name: str, text: str, home: u32) bool {
        return self.add_in(name, text, home, false);
    }

    fn add_header(self: &mut Self, name: str, home: u32) bool {
        return self.add_in(name, "", home, true);
    }

    const fn seen(self: &Self, k: u32, own: u32, inc: &Vector<u8>) bool {
        let home = self.home[k as usize];
        return home == own || home == NO_HOME || home != ANY_HOME && inc[home as usize] != 0;
    }

    fn copy(self: &mut Self, text: str, own: u32, inc: &Vector<u8>, out: &mut String) {
        self.serial += 1;
        self.hits.clear();
        let mut i: usize = 0;
        let mut dummy: u32 = 0;
        loop {
            let k = c_next_key(&self.filt, &self.keys, text, &mut i, false, &mut dummy);
            if k == 0xFFFFFFFF {
                break;
            }
            if self.stamp[k as usize] == self.serial {
                continue;
            }
            self.stamp.set(k as usize, self.serial);
            if !self.seen(k, own, inc) {
                self.hits.push(k);
            }
        }
        self.flush(out);
    }

    fn scan_def(self: &mut Self, text: str, own: u32, by_val: u32, inc: &mut Vector<u8>, deps: &mut Vector<u32>) {
        self.begin();
        self.scan(text, own, by_val, inc, deps);
    }

    fn scan(self: &mut Self, text: str, own: u32, by_val: u32, inc: &mut Vector<u8>, deps: &mut Vector<u32>) {
        let n = text.len();
        let mut i: usize = 0;
        let mut depth: u32 = 0;
        loop {
            let k = c_next_key(&self.filt, &self.keys, text, &mut i, true, &mut depth);
            if k == 0xFFFFFFFF {
                break;
            }
            let home = self.home[k as usize];
            if home < ANY_HOME && home != own && inc[home as usize] == 0 {
                let mut j = i;
                while j < n && text.byte_at(j) == b' ' {
                    j += 1;
                }
                if self.always[k as usize] || depth < by_val && j < n && c_ident_byte(text.byte_at(j)) || arr_declarator(
                    text,
                    j,
                ) {
                    inc.set(home as usize, 1);
                    deps.push(home);
                }
            }
            if self.stamp[k as usize] != self.serial {
                self.stamp.set(k as usize, self.serial);
                self.hits.push(k);
            }
        }
    }

    fn flush_unseen(self: &mut Self, own: u32, inc: &Vector<u8>, out: &mut String) {
        self.hits.sort();
        for j in 0..self.hits.len() {
            if !self.seen(self.hits[j], own, inc) {
                out.push_str(self.seg.at(self.hits[j] as usize));
            }
        }
    }

    fn find(self: &Self, h: u64) u32 {
        return switch self.keys.get(&h) {
            Some(v) => *v,
            None => 0xFFFFFFFFu32,
        };
    }

    fn want(self: &mut Self, k: u32, own: u32, inc: &Vector<u8>) {
        if self.stamp[k as usize] != self.serial && !self.seen(k, own, inc) {
            self.stamp.set(k as usize, self.serial);
            self.hits.push(k);
        }
    }

    fn begin(self: &mut Self) {
        self.serial += 1;
        self.hits.clear();
    }

    fn flush(self: &mut Self, out: &mut String) {
        self.hits.sort();
        for j in 0..self.hits.len() {
            out.push_str(self.seg.at(self.hits[j] as usize));
        }
    }
}

// Topologically ordered C type-definition table mapping definition hashes (`key`) to emitted name
// and body segments; `order` stores the final dependency-respecting emission sequence.
struct DefSet {
    pub(package) name: Segs,
    pub(package) body: Segs,
    pub(package) key: Vector<u64>,
    pub(package) idx: Map<u64, u32>,
    pub(package) stem: Vector<String>,
    rank: Vector<u32>,
    order: Vector<u32>,
}

extend DefSet {
    const fn new() DefSet {
        return DefSet { name: Segs::new(), body: Segs::new() };
    }

    fn add(self: &mut Self, nm: str, body: str, own: ModuleId) u32 {
        let d = self.key.len() as u32;
        let h = nkey(fnv(nm));
        assert(!self.idx.contains_key(&h));
        self.idx.insert(h, d);
        self.key.push(h);
        self.name.txt.push_str(nm);
        self.name.own.push(own);
        self.name.end.push(self.name.txt.len() as u32);
        self.body.txt.push_str(body);
        self.body.own.push(own);
        self.body.end.push(self.body.txt.len() as u32);
        return d;
    }

    fn stems(self: &mut Self) {
        let nd = self.key.len();
        let mut fv = Vector::<u64>::with_capacity(nd);
        for d in 0..nd {
            let mut st = String::new();
            stem_of(self.name.at(d), self.key[d], false, &mut st);
            fv.push(fold_hash(&st));
            self.stem.push(st);
        }
        let mut sorted = fv.clone();
        sorted.sort();
        let mut clash = false;
        for d in 1..nd {
            if sorted[d] == sorted[d - 1] {
                clash = true;
            }
        }
        if clash {
            let mut cnt = Map::<u64, u32>::new();
            for d in 0..nd {
                let c = switch cnt.get(&fv[d]) {
                    Some(v) => *v,
                    None => 0u32,
                };
                cnt.insert(fv[d], c + 1);
            }
            let mut again = Set::<u64>::new();
            for d in 0..nd {
                if *cnt.get(&fv[d]).unwrap() > 1 {
                    let mut st = String::new();
                    stem_of(self.name.at(d), self.key[d], true, &mut st);
                    self.stem.set(d, st);
                }
                let f = fold_hash(&self.stem[d]);
                assert(!again.contains(&f));
                again.insert(f);
            }
        }
        let mut pre = Vector::<u64>::with_capacity(nd);
        for d in 0..nd {
            let st = self.stem[d].as_str();
            let mut w: u64 = 0;
            for b in 0..pick(st.len() < 8, st.len(), 8) {
                w = w | st.byte_at(b) as u64 << 56 - 8 * b as u64;
            }
            pre.push(w);
        }
        let mut src = Vector::<u32>::with_capacity(nd);
        let mut dst = Vector::<u32>::with_capacity(nd);
        for d in 0..nd {
            src.push(d as u32);
            dst.push(0);
        }
        let mut width: usize = 1;
        while width < nd {
            let mut lo: usize = 0;
            while lo < nd {
                let mid = pick(lo + width < nd, lo + width, nd);
                let hi = pick(lo + 2 * width < nd, lo + 2 * width, nd);
                let mut i = lo;
                let mut j = mid;
                for k in lo..hi {
                    let take_left = j >= hi || i < mid && self.stem_le(&pre, src[i], src[j]);
                    if take_left {
                        dst.set(k, src[i]);
                        i += 1;
                    } else {
                        dst.set(k, src[j]);
                        j += 1;
                    }
                }
                lo = hi;
            }
            let t = src;
            src = dst;
            dst = t;
            width *= 2;
        }
        self.order = src;
        self.rank.resize_default(nd);
        for r in 0..nd {
            self.rank.set(self.order[r] as usize, r as u32);
        }
    }

    const fn stem_le(self: &Self, pre: &Vector<u64>, a: u32, b: u32) bool {
        let pa = pre[a as usize];
        let pb = pre[b as usize];
        if pa != pb {
            return pa < pb;
        }
        return str_cmp(&self.stem[a as usize], &self.stem[b as usize]) <= 0;
    }

    fn sort_by_stem(self: &Self, v: &mut Vector<u32>) {
        for i in 0..v.len() {
            v.set(i, self.rank[v[i] as usize]);
        }
        v.sort();
        for i in 0..v.len() {
            v.set(i, self.order[v[i] as usize]);
        }
    }
}

const STEM_MAX: usize = 40;
const STEM_KEEP: usize = 23;

fn stem_of(nm: str, h: u64, hashed: bool, out: &mut String) {
    if !hashed && nm.len() <= STEM_MAX {
        out.push_str(nm);
        return;
    }
    out.push_str(nm.slice(0, pick(nm.len() < STEM_KEEP, nm.len(), STEM_KEEP)));
    out.push_str("_");
    out.push_hex(h, false);
}

const fn fold_hash(s: str) u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for i in 0..s.len() {
        let c = s.byte_at(i);
        h = (h ^ pick(c >= b'A' && c <= b'Z', c + 32, c) as u64).wrapping_mul(0x100000001b3);
    }
    return h;
}

fn unit_incs(
    cem: &cbe::CEmit,
    ds: &DefSet,
    fd: &mut FwdDecls,
    incd: &mut Vector<u8>,
    xd: &XDecls,
    sel: &Vector<u32>,
    src: u64,
    d: u32,
    rows: &TnRows,
    pend: &mut Vector<u32>,
    dv: &mut Vector<u32>,
    used: &mut Vector<u8>,
) String {
    let mut inc = String::new();
    inc_line(d, "__sc_fwd", ".h", &mut inc);
    pend.clear();
    dv.clear();
    {
        let r = cem.mg.um_row(src);
        for k in rows.off[r] as usize..rows.off[r + 1] as usize {
            let key = rows.key[k];
            let dk = fd.find(nkey(key));
            if dk == 0xFFFFFFFF {
                continue;
            }
            let home = fd.home[dk as usize];
            if (key & 1) == 0 && !fd.always[dk as usize] || home >= ANY_HOME {
                pend.push(dk);
            } else if incd[home as usize] == 0 {
                incd.set(home as usize, 1);
                used.set(home as usize, 1);
                dv.push(home);
            }
        }
    }
    let mut tdefs = String::new();
    let mut decls = String::new();
    for k in 0..sel.len() {
        let xh = xd.hdr[sel[k] as usize];
        if xh != NO_HOME {
            if incd[xh as usize] == 0 {
                incd.set(xh as usize, 1);
                used.set(xh as usize, 1);
                dv.push(xh);
            }
            continue;
        }
        let dt = xd.seg.at(sel[k] as usize);
        if xd.tdef[sel[k] as usize] {
            tdefs.push_str(dt);
        } else {
            decls.push_str(dt);
        }
    }
    fd.begin();
    fd.scan(&tdefs, NO_HOME, 1, incd, dv);
    fd.scan(&decls, NO_HOME, 0, incd, dv);
    for k in 0..pend.len() {
        fd.want(pend[k], NO_HOME, incd);
    }
    for k in 0..dv.len() {
        used.set(dv[k] as usize, 1);
    }
    ds.sort_by_stem(dv);
    for k in 0..dv.len() {
        def_inc(d, &ds.stem[dv[k] as usize], &mut inc);
    }
    fd.flush_unseen(NO_HOME, incd, &mut inc);
    inc.push_string(&tdefs);
    inc.push_string(&decls);
    for k in 0..dv.len() {
        incd.set(dv[k] as usize, 0);
    }
    return inc;
}

// Deduplicated extern C declarations indexed by symbol hash and owning `#include` header `hdr`.
struct XDecls {
    pub(package) seg: Segs,
    pub(package) tdef: Vector<bool>,
    pub(package) hdr: Vector<u32>,
    keys: Map<u64, u32>,
    filt: Vector<u64>,
}

extend XDecls {
    fn new() XDecls {
        let mut filt = Vector::<u64>::new();
        filt.resize_default(1024);
        return XDecls { seg: Segs::new(), filt: filt };
    }

    fn add_header(self: &mut Self, name: str, d: u32) {
        let h = nkey(fnv(name));
        if self.keys.contains_key(&h) {
            return;
        }
        self.keys.insert(h, self.seg.end.len() as u32);
        let w = (h & 0xFFFF) as usize / 64;
        self.filt.set(w, self.filt[w] | 1u64 << (h & 63));
        self.seg.push_empty(0);
        self.tdef.push(false);
        self.hdr.push(d);
    }

    fn add_all(self: &mut Self, text: str, fd: &FwdDecls) {
        let mut a: usize = 0;
        let mut b: usize = 0;
        while b < text.len() {
            let blk = b == a && text.slice(a, text.len()).starts_with("#ifndef ");
            if blk {
                let k = text.slice(a, text.len()).find("\n#endif\n");
                assert(k >= 0, "a guarded declaration block ends with its '#endif' line");
                b = a + k as usize + 7;
            } else {
                while b < text.len() && text.byte_at(b) != 10 {
                    b += 1;
                }
            }
            let end = pick(b < text.len(), b + 1, b);
            if !blk && b > a && text.byte_at(b - 1) != b';' && end < text.len() {
                b = end;
                continue;
            }
            let dl = text.slice(a, end);
            let h = nkey(fnv(decl_name(dl)));
            if fd.find(h) == 0xFFFFFFFF && !self.keys.contains_key(&h) {
                self.keys.insert(h, self.seg.end.len() as u32);
                let w = (h & 0xFFFF) as usize / 64;
                self.filt.set(w, self.filt[w] | 1u64 << (h & 63));
                self.seg.txt.push_str(dl);
                self.seg.close(0);
                self.tdef.push(dl.starts_with("typedef "));
                self.hdr.push(NO_HOME);
            }
            a = end;
            b = end;
        }
    }

    fn spells(self: &Self, text: str, stamp: &mut Vector<u32>, serial: u32, out: &mut Vector<u32>) {
        let mut i: usize = 0;
        let mut dummy: u32 = 0;
        loop {
            let k = c_next_key(&self.filt, &self.keys, text, &mut i, false, &mut dummy);
            if k == 0xFFFFFFFF {
                break;
            }
            if stamp[k as usize] != serial {
                stamp.set(k as usize, serial);
                out.push(k);
            }
        }
    }
}

// Parallel slice task scanning C shard bodies `[lo, hi)` to determine which `XDecls` each TU references.
struct XdTask {
    pub(package) xd: *const XDecls,
    pub(package) tu: *const Vector<Vector<u32>>,
    pub(package) inst: *const Vector<Vector<u32>>,
    pub(package) bufs: *const Vector<String>,
    pub(package) off: *const Vector<u32>,
    pub(package) end: *const Vector<u32>,
    pub(package) ih: *const Vector<String>,
    pub(package) main_mod: usize,
    pub(package) tail: *const u8,
    pub(package) tail_len: usize,
    pub(package) out: *mut Vector<u32>,
    pub(package) rows: *const u32,
    pub(package) n: usize,
    pub(package) lo: usize,
    pub(package) hi: usize,
}

unsafe extend XdTask as Send {}

fn xd_range(t: XdTask) {
    let xd = unsafe &*t.xd;
    let n = t.n;
    let mut stamp = Vector::<u32>::new();
    stamp.resize_default(xd.tdef.len());
    for j in t.lo..t.hi {
        let r = (unsafe t.rows[j]) as usize;
        let inst = r >= n;
        let m = if inst {
            r - n
        } else {
            r
        };
        let cks = if inst {
            unsafe (*t.inst).at(m)
        } else {
            unsafe (*t.tu).at(m)
        };
        let buf = unsafe (*t.bufs).at(pick(inst, n, m)).as_str();
        let out = unsafe &mut t.out[r];
        let serial = (r + 1) as u32;
        for k in 0..cks.len() {
            let i = cks[k] as usize;
            xd.spells(buf.slice((unsafe (*t.off)[i]) as usize, (unsafe (*t.end)[i]) as usize), &mut stamp, serial, out);
        }
        if inst {
            xd.spells(unsafe (*t.ih).at(m).as_str(), &mut stamp, serial, out);
        } else if m == t.main_mod {
            xd.spells(unsafe str::from_raw(t.tail, t.tail_len), &mut stamp, serial, out);
        }
        let nsel = out.len();
        for k in 0..nsel {
            if !xd.tdef[out[k] as usize] {
                xd.spells(xd.seg.at(out[k] as usize), &mut stamp, serial, out);
            }
        }
        out.sort();
    }
}

fn xd_rows(
    xd: &XDecls,
    tu: &Vector<Vector<u32>>,
    inst: &Vector<Vector<u32>>,
    bufs: &Vector<String>,
    off: &Vector<u32>,
    end: &Vector<u32>,
    ih: &Vector<String>,
    main_mod: usize,
    tail: str,
    jobs: u32,
    out: &mut Vector<Vector<u32>>,
) {
    let n = tu.len();
    out.resize_default(2 * n);
    let nw = pick(jobs == 1, 1, jobs.max(1) as usize);
    let mut size = Vector::<u64>::with_capacity(2 * n);
    for r in 0..2 * n {
        let cks = if r < n {
            tu.at(r)
        } else {
            inst.at(r - n)
        };
        let mut b: u64 = pick(r < n, 0, ih.at(r % n).len() as u64);
        for k in 0..cks.len() {
            b += end[cks[k] as usize] - off[cks[k] as usize];
        }
        size.push(b);
    }
    let mut ord = Vector::<ModuleId>::with_capacity(2 * n);
    for r in 0..2 * n {
        ord.push(r as ModuleId);
    }
    sort_big_first(&mut ord, &size);
    let mut load = Vector::<u64>::new();
    load.resize_default(nw);
    let mut cnt = Vector::<usize>::new();
    cnt.resize_default(nw + 1);
    let mut wof = Vector::<u32>::with_capacity(2 * n);
    for k in 0..ord.len() {
        let mut w: usize = 0;
        for v in 1..nw {
            if load[v] < load[w] {
                w = v;
            }
        }
        load.set(w, load[w] + size[ord[k] as usize]);
        cnt.set(w + 1, cnt[w + 1] + 1);
        wof.push(w as u32);
    }
    for w in 0..nw {
        cnt.set(w + 1, cnt[w + 1] + cnt[w]);
    }
    let mut rows = Vector::<u32>::new();
    rows.resize_default(2 * n);
    let mut at = cnt.clone();
    for k in 0..ord.len() {
        let w = wof[k] as usize;
        rows.set(at[w], ord[k]);
        at.set(w, at[w] + 1);
    }
    let t0 = XdTask {
        xd: xd,
        tu: tu,
        inst: inst,
        bufs: bufs,
        off: off,
        end: end,
        ih: ih,
        main_mod: main_mod,
        tail: tail.ptr(),
        tail_len: tail.len(),
        out: out.index_mut(0),
        rows: rows.as_ptr(),
        n: n,
        lo: 0,
        hi: 2 * n,
    };
    if nw == 1 {
        xd_range(t0);
        return;
    }
    let wg = psync::WaitGroup::new();
    for w in 0..nw {
        let mut t = t0;
        t.lo = cnt[w];
        t.hi = cnt[w + 1];
        wg.add(1);
        let wgc = wg.clone();
        launch || {
            xd_range(t);
            wgc.done();
        };
    }
    wg.wait_masked();
}

const fn decl_name(dl: str) str {
    let n = dl.len();
    let mut i: usize = 0;
    if dl.starts_with("typedef ") {
        let mut e = n;
        while e > 0 && dl.byte_at(e - 1) != b';' {
            e -= 1;
        }
        let mut s = e - 1;
        while s > 0 && c_ident_byte(dl.byte_at(s - 1)) {
            s -= 1;
        }
        return dl.slice(s, e - 1);
    }
    let obj = dl.starts_with("extern ");
    let mut last = dl.slice(0, 0);
    while i < n {
        let c = dl.byte_at(i);
        if c == b'[' || c == b'=' || c == b';' {
            break;
        }
        if c == b'(' && i + 1 < n && dl.byte_at(i + 1) == b'*' {
            let mut j = i + 2;
            while j < n && (dl.byte_at(j) == b' ' || dl.byte_at(j) == b'*') {
                j += 1;
            }
            let s = j;
            while j < n && c_ident_byte(dl.byte_at(j)) {
                j += 1;
            }
            if j > s && j < n && dl.byte_at(j) == b')' {
                return dl.slice(s, j);
            }
        }
        if c == b'(' && !obj {
            let mut j = i + 1;
            while j < n && c_ident_byte(dl.byte_at(j)) {
                j += 1;
            }
            if j > i + 1 && j + 1 < n && dl.byte_at(j) == b')' && dl.byte_at(j + 1) == b'(' {
                return dl.slice(i + 1, j);
            }
        }
        if !c_ident_byte(c) {
            i += 1;
            continue;
        }
        let s = i;
        while i < n && c_ident_byte(dl.byte_at(i)) {
            i += 1;
        }
        let id = dl.slice(s, i);
        if i < n && dl.byte_at(i) == b'(' {
            if obj || id == "__attribute__" {
                let mut depth: i32 = 0;
                while i < n {
                    let c2 = dl.byte_at(i);
                    i += 1;
                    if c2 == b'(' {
                        depth += 1;
                    } else if c2 == b')' {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                }
                continue;
            }
            return id;
        }
        last = id;
    }
    return last;
}

// CSR table of referenced type-name hashes per C translation unit for minimal header inclusion.
struct TnRows {
    pub(package) off: Vector<u32>,
    pub(package) key: Vector<u64>,
}

extend TnRows {
    fn new(mg: &mbe::Mangler, nrows: usize) TnRows {
        let mut off = Vector::<u32>::new();
        off.resize_default(nrows + 1);
        for i in 0..mg.tn_row.len() {
            let r = mg.tn_row[i] as usize + 1;
            off.set(r, off[r] + 1);
        }
        for r in 0..nrows {
            off.set(r + 1, off[r + 1] + off[r]);
        }
        let mut at = off.clone();
        let mut key = Vector::<u64>::new();
        key.resize_default(mg.tn_key.len());
        for i in 0..mg.tn_key.len() {
            let r = mg.tn_row[i] as usize;
            key.set(at[r] as usize, mg.tn_key[i]);
            at.set(r, at[r] + 1);
        }
        return TnRows { off: off, key: key };
    }
}

fn split_protos(
    text: str,
    fd: &mut FwdDecls,
    incd: &mut Vector<u8>,
    deps: &mut Vector<u32>,
    fwd: &mut String,
    unit: &mut String,
) {
    let mut a: usize = 0;
    while a < text.len() {
        let mut b = a;
        while text.byte_at(b) != 10 {
            b += 1;
        }
        let line = text.slice(a, b + 1);
        deps.clear();
        fd.scan_def(line, NO_HOME, 0, incd, deps);
        for k in 0..deps.len() {
            incd.set(deps[k] as usize, 0);
        }
        if deps.len() == 0 {
            fwd.push_str(line);
        } else {
            unit.push_str(
                if line.starts_with("extern ") {
                    line.slice(7, line.len())
                } else {
                    line
                },
            );
        }
        a = b + 1;
    }
}

fn def_inc(depth: u32, stem: str, out: &mut String) {
    out.push_str("#include \"");
    for _d in 0..depth {
        out.push_str("../");
    }
    out.push_str("__sc_t/");
    out.push_str(stem);
    out.push_str(".h\"\n");
}

fn def_guard(stem: str, out: &mut String) {
    out.push_str("#ifndef SC_D_");
    out.push_str(stem);
    out.push_str("\n#define SC_D_");
    out.push_str(stem);
    out.push_str("\n");
}

fn wrap_collect(src: &mut Vector<mbe::WrapReq>, seen: &mut Set<u64>, out: &mut Vector<mbe::WrapReq>) {
    for i in 0..src.len() {
        if !seen.contains(&src[i].h) {
            seen.insert(src[i].h);
            out.push(replace(src.index_mut(i), mbe::WrapReq { h: 0, elem: String::new(), body: String::new() }));
        }
    }
}

const fn wrap_req_cmp(a: &mbe::WrapReq, b: &mbe::WrapReq) i32 {
    let c = str_cmp(&a.elem, &b.elem);
    if c != 0 {
        return c;
    }
    return str_cmp(&a.body, &b.body);
}

fn wrap_typedef(nm: str, out: &mut String) {
    out.push_str("typedef struct ");
    out.push_str(nm);
    out.push_str(" ");
    out.push_str(nm);
    out.push_str(";\n");
}

const fn struct_def_name(body: str) str {
    let mut e: usize = 7;
    while body.byte_at(e) != b' ' {
        e += 1;
    }
    return body.slice(7, e);
}

const C_IDENT: u8 = 1;
const C_OPEN: u8 = 2;
const C_CLASS: [u8; 256] = c_classes();

const fn c_classes() [u8; 256] {
    let mut t = [0u8; 256];
    for i in 0..256usize {
        let c = i as u8;
        if c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' || c == b'_' {
            t[i] = C_IDENT;
        } else if c == b'"' || c == b'\'' || c == b'/' {
            t[i] = C_OPEN;
        }
    }
    return t;
}

const fn c_ident_byte(c: u8) bool {
    return C_CLASS[c as usize] == C_IDENT;
}

const fn c_skip(text: str, i: usize) usize {
    let n = text.len();
    let c = text.byte_at(i);
    if c == b'"' || c == b'\'' {
        let mut j = i + 1;
        while j < n && text.byte_at(j) != c {
            j += pick(text.byte_at(j) == b'\\', 2, 1);
        }
        return pick(j < n, j + 1, n);
    }
    if c == b'/' && i + 1 < n && text.byte_at(i + 1) == b'*' {
        let mut j = i + 2;
        while j + 1 < n && !(text.byte_at(j) == b'*' && text.byte_at(j + 1) == b'/') {
            j += 1;
        }
        return pick(j + 1 < n, j + 2, n);
    }
    if c == b'/' && i + 1 < n && text.byte_at(i + 1) == b'/' {
        let mut j = i + 2;
        while j < n && text.byte_at(j) != b'\n' {
            j += 1;
        }
        return j;
    }
    return i + 1;
}

const fn arr_declarator(text: str, j0: usize) bool {
    let n = text.len();
    let mut j = j0;
    while j + 6 <= n && text.slice(j, j + 5) == "const" && text.byte_at(j + 5) == b' ' {
        j += 6;
        while j < n && text.byte_at(j) == b' ' {
            j += 1;
        }
    }
    if j < n && text.byte_at(j) == b'(' {
        let mut depth: u32 = 0;
        while j < n {
            let c = text.byte_at(j);
            j += 1;
            if c == b'(' {
                depth += 1;
            } else if c == b')' {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
        }
    } else {
        while j < n && c_ident_byte(text.byte_at(j)) {
            j += 1;
        }
    }
    while j < n && text.byte_at(j) == b' ' {
        j += 1;
    }
    return j < n && text.byte_at(j) == b'[';
}

const fn typedef_name(line: str) str {
    let e = line.len() - 2;
    let mut b = e;
    while b > 0 && line.byte_at(b - 1) != b' ' {
        b -= 1;
    }
    return line.slice(b, e);
}

// Concatenated text arena storing emitted C segments back-to-back with per-segment end offsets and owners.
struct Segs {
    pub(package) txt: String,
    pub(package) own: Vector<ModuleId>,
    pub(package) end: Vector<u32>, // exclusive byte end offset into `txt` per segment
    keep: bool,
    base: u32,
}

extend Segs {
    const fn new() Segs {
        return Segs::keeping(true);
    }

    const fn keeping(keep: bool) Segs {
        return Segs { keep: keep };
    }

    fn close(self: &mut Self, own: ModuleId) {
        if self.base + self.txt.len() as u32 != cap_pe(&self.end, self.end.len() as u32) {
            self.own.push(own);
            self.end.push(self.base + self.txt.len() as u32);
            self.drop_text();
        }
    }

    fn push_empty(self: &mut Self, own: ModuleId) {
        self.own.push(own);
        self.end.push(self.base + self.txt.len() as u32);
        self.drop_text();
    }

    const fn drop_text(self: &mut Self) {
        if !self.keep {
            self.base += self.txt.len() as u32;
            self.txt.truncate(0);
        }
    }

    const fn at(self: &Self, i: usize) str {
        return self.txt.as_str().slice(cap_pe(&self.end, i as u32) as usize, self.end[i] as usize);
    }
}

// Sort key ordering C emission shards by descending byte `size` (tie-broken by `pos`) for bin-packing.
struct SizePos {
    pub(package) size: u64,
    pub(package) pos: u32,
    pub(package) m: ModuleId,
}

const fn size_pos_cmp(a: &SizePos, b: &SizePos) i32 {
    if a.size != b.size {
        return pick(a.size > b.size, -1, 1);
    }
    return a.pos as i32 - b.pos as i32;
}

fn sort_big_first(idx: &mut Vector<ModuleId>, size: &Vector<u64>) {
    let mut kv = Vector::<SizePos>::with_capacity(idx.len());
    for i in 0..idx.len() {
        kv.push(SizePos { size: size[idx[i] as usize], pos: i as u32, m: idx[i] });
    }
    kv.sort_by(size_pos_cmp);
    for i in 0..idx.len() {
        idx.set(i, kv[i].m);
    }
}

// Borrowed string key and dense index pair used for lexicographical sorting before canonical emission.
struct KeyIdx<'a> {
    pub(package) key: str<'a>,
    pub(package) idx: u32,
}

const fn key_idx_cmp(a: &KeyIdx, b: &KeyIdx) i32 {
    return str_cmp(a.key, b.key);
}

const fn str_cmp(a: str, b: str) i32 {
    let n = if a.len() < b.len() {
        a.len()
    } else {
        b.len()
    };
    for i in 0..n {
        if a.byte_at(i) != b.byte_at(i) {
            return a.byte_at(i) as i32 - b.byte_at(i) as i32;
        }
    }
    return a.len() as i32 - b.len() as i32;
}

const fn mod_depth(mod_path: str) u32 {
    let mut depth: u32 = 0;
    let mut i: usize = 0;
    while i + 1 < mod_path.len() {
        if mod_path.byte_at(i) == b':' && mod_path.byte_at(i + 1) == b':' {
            depth += 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    return depth;
}

fn inc_line(depth: u32, mod_path: str, suffix: str, out: &mut String) {
    out.push_str("#include \"");
    for _d in 0..depth {
        out.push_str("../");
    }
    let n = mod_path.len();
    let mut i: usize = 0;
    while i < n {
        if mod_path.byte_at(i) == b':' && i + 1 < n && mod_path.byte_at(i + 1) == b':' {
            out.push_byte(b'/');
            i += 2;
        } else {
            out.push_byte(mod_path.byte_at(i));
            i += 1;
        }
    }
    out.push_str(suffix);
    out.push_str("\"\n");
}

fn hdr_open(pfx: str, mod_path: str, out: &mut String) {
    let mut g = String::from_str(pfx);
    for i in 0..mod_path.len() {
        let c = mod_path.byte_at(i);
        let idc = c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9';
        g.push_byte(pick(idc, c, b'_'));
    }
    out.push_str("#ifndef ");
    out.push_string(&g);
    out.push_str("\n#define ");
    out.push_string(&g);
    out.push_str("\n");
}

const fn item_hash(pl: str) u64 {
    let mut e: usize = 0;
    while e < pl.len() && pl.byte_at(e) != b'(' {
        e += 1;
    }
    let mut s = e;
    while s > 0 {
        let c = pl.byte_at(s - 1);
        let idc = c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' || c == b'_';
        if !idc {
            break;
        }
        s -= 1;
    }
    return fnv(pl.slice(s, e));
}

const fn shard_rule(p: &loader::Package, m: usize, inst: bool) u32 {
    for i in 0..p.shard_rules.len() {
        if p.shard_rules.at(i).module.as_str() == p.modules[m].path.as_str() {
            return if inst {
                p.shard_rules.at(i).insts
            } else {
                p.shard_rules.at(i).tus
            };
        }
    }
    return 0;
}

const SHARD_TARGET: usize = 262144;

const fn shard_policy(bytes: usize, prev: u32) u32 {
    if prev != 0 {
        let per = bytes / prev as usize;
        if per < SHARD_TARGET + SHARD_TARGET / 2 && (prev == 1 || per >= SHARD_TARGET / 2) {
            return prev;
        }
    }
    let want = ((bytes + SHARD_TARGET - 1) / SHARD_TARGET) as u32;
    if want < 1 {
        return 1;
    }
    if want > SHARD_MAX {
        return SHARD_MAX;
    }
    return want;
}

const PACK_UNIT: usize = SHARD_TARGET / 4;

const PCH_UNITS: usize = 4;

fn pack_plan(
    p: &loader::Package,
    co: &CemitOut,
    lm: &Vector<ModuleId>,
    iq: &Vector<ModuleId>,
    tsz: &Vector<u64>,
    isz: &Vector<u64>,
    unity: bool,
    alone: bool,
    prev: u32,
    tu_pk: &mut Vector<u32>,
    in_pk: &mut Vector<u32>,
    reg_pk: &mut u32,
) u32 {
    let n = p.modules.len();
    tu_pk.resize_default(n);
    in_pk.resize_default(n);
    if !unity && alone {
        return 0;
    }
    let small_reg = co.registry_c.len() != 0 && !co.reg_x && pack_small(unity, 1, co.registry_c.len() as u64);
    let mut bytes: u64 = pick(small_reg, co.registry_c.len() as u64, 0);
    let mut units: usize = small_reg as usize;
    for k in 0..lm.len() {
        let t = lm[k] as usize;
        let s9 = pack_small(unity, co.tu_heads.at(t).len(), tsz[t]) && !co.tu_x[t];
        bytes += pick(s9, tsz[t], 0);
        units += s9 as usize;
    }
    for k in 0..iq.len() {
        let q = iq[k] as usize;
        let s9 = pack_small(unity, co.inst_heads.at(q).len(), isz[q]) && !co.inst_x[q];
        bytes += pick(s9, isz[q], 0);
        units += s9 as usize;
    }
    if units < 2 {
        return 0;
    }
    let np = if unity {
        1u32
    } else {
        shard_policy(bytes as usize, prev)
    };
    for k in 0..lm.len() {
        let t = lm[k] as usize;
        if pack_small(unity, co.tu_heads.at(t).len(), tsz[t]) && !co.tu_x[t] {
            tu_pk.set(t, (fnv(&p.modules[t].path) % np as u64) as u32 + 1);
        }
    }
    for k in 0..iq.len() {
        let q = iq[k] as usize;
        if pack_small(unity, co.inst_heads.at(q).len(), isz[q]) && !co.inst_x[q] {
            in_pk.set(q, (fnv(format("{}__inst", p.modules[q].path.as_str()).as_str()) % np as u64) as u32 + 1);
        }
    }
    if small_reg {
        *reg_pk = (fnv("__sc_registry") % np as u64) as u32 + 1;
    }
    return np;
}

fn x_reach(nx: u32, ddeps: &Vector<Vector<u32>>) Vector<bool> {
    let nd = ddeps.len();
    let mut r = Vector::<bool>::new();
    r.resize_default(nd);
    for d in 0..nx as usize {
        r.set(d, true);
    }
    for _pass in 0..nd + 1 {
        let mut changed = false;
        for d in 0..nd {
            if !r[d] && x_any(&r, &ddeps[d]) {
                r.set(d, true);
                changed = true;
            }
        }
        if !changed {
            return r;
        }
    }
    panic("the definition headers include each other in a cycle");
}

fn unit_reach(nd: usize, ddeps: &Vector<Vector<u32>>, tu_dv: &Vector<Vector<u32>>, inst_dv: &Vector<Vector<u32>>) Vector<
    bool
> {
    let mut seen = Vector::<bool>::new();
    seen.resize_default(nd);
    let mut stack = Vector::<u32>::new();
    for dv in [tu_dv, inst_dv] {
        for t in 0..dv.len() {
            for k in 0..dv[t].len() {
                let d = dv[t][k];
                if !seen[d as usize] {
                    seen.set(d as usize, true);
                    stack.push(d);
                }
            }
        }
    }
    while let Some(d) = stack.pop() {
        for k in 0..ddeps[d as usize].len() {
            let x = ddeps[d as usize][k];
            if !seen[x as usize] {
                seen.set(x as usize, true);
                stack.push(x);
            }
        }
    }
    return seen;
}

const fn x_any(r: &Vector<bool>, ds: &Vector<u32>) bool {
    for k in 0..ds.len() {
        if r[ds[k] as usize] {
            return true;
        }
    }
    return false;
}

const fn pack_small(unity: bool, nsh: usize, bytes: u64) bool {
    return unity || nsh == 1 && bytes < PACK_UNIT as u64;
}

fn pack_join(packs: &mut Vector<String>, members: &mut Vector<String>, root: str, path: &String, pk: u32) {
    if pk != 0 {
        packs.index_mut(pk as usize - 1).format_into(
            "#include \"{}\"\n",
            path.as_str().slice(root.len() + 1, path.len()),
        );
        members.push(path.clone());
    }
}

fn packs_read(root: str) u32 {
    let textv = loader::read_file(build_out_path(root, "__sc_shards", "").as_str());
    if textv.is_none() {
        return 0;
    }
    let text = textv.unwrap();
    for line in text.as_str().lines() {
        if line.starts_with("packs\t") {
            return line.slice(6, line.len()).parse_u64_radix(10).unwrap_or(0) as u32;
        }
    }
    return 0;
}

fn shard_meta_read(root: str, p: &loader::Package, tus: &mut Vector<u32>, insts: &mut Vector<u32>) {
    tus.resize_default(p.modules.len());
    insts.resize_default(p.modules.len());
    if root.len() == 0 {
        return;
    }
    let mp = build_out_path(root, "__sc_shards", "");
    let textv = loader::read_file(&mp);
    if textv.is_none() {
        return;
    }
    let text = textv.unwrap();
    tus.as_mut_slice().fill(1);
    insts.as_mut_slice().fill(1);
    let s = text.as_str();
    let mut i: usize = 0;
    while i < s.len() {
        let mut e = i;
        while e < s.len() && s.byte_at(e) != 10 {
            e += 1;
        }
        let line = s.slice(i, e);
        i = e + 1;
        let t1 = line.find_byte(b'\t');
        if t1 <= 0 {
            continue;
        }
        let rest = line.slice((t1 + 1) as usize, line.len());
        let t2 = rest.find_byte(b'\t');
        if t2 <= 0 {
            continue;
        }
        let a = rest.slice(0, t2 as usize).parse_u64_radix(10);
        let b = rest.slice((t2 + 1) as usize, rest.len()).parse_u64_radix(10);
        if a.is_none() || b.is_none() {
            continue;
        }
        let name = line.slice(0, t1 as usize);
        for m in 0..p.modules.len() {
            if p.modules[m].path.as_str() == name {
                let av: u64 = a.unwrap();
                let bv: u64 = b.unwrap();
                tus.set(m, av as u32);
                insts.set(m, bv as u32);
            }
        }
    }
}

fn shard_meta_text(p: &loader::Package, co: &CemitOut) String {
    let mut out = String::from_str("super-c-shards\t1\n");
    for m in 0..p.modules.len() {
        let tus = if co.tu_heads.at(m).len() > 1 {
            co.tu_heads.at(m).len()
        } else {
            1usize
        };
        let insts = if co.inst_heads.at(m).len() > 1 {
            co.inst_heads.at(m).len()
        } else {
            1usize
        };
        if tus == 1 && insts == 1 {
            continue;
        }
        out.push_str(&p.modules[m].path);
        out.push_byte(b'\t');
        out.push_u64(tus as u64);
        out.push_byte(b'\t');
        out.push_u64(insts as u64);
        out.push_byte(b'\n');
    }
    return out;
}

fn ti_owner(cem: &mut cbe::CEmit, core: ModuleId, em: ModuleId, t: TypeId) ModuleId {
    let od = cem.mg.owner_dep(em, t);
    if od >= 0 {
        return od as ModuleId;
    }
    return core;
}

fn out_hash(text: str) u64 {
    return skey_mix(FNV_BASIS, str_id(text));
}

fn shard_text(co: &CemitOut, t: usize, x: u8, inst: bool, tail: str, sg: &ShardGroups, body: &mut String) bool {
    let head = if inst {
        co.inst_heads.at(t).at(x as usize).as_str()
    } else {
        co.tu_heads.at(t).at(x as usize).as_str()
    };
    let inc = if inst {
        co.inst_incs.at(t).as_str()
    } else {
        co.tu_incs.at(t).as_str()
    };
    let buf = if inst {
        co.inst_c.as_str()
    } else {
        co.tus.at(t).as_str()
    };
    let lo = sg.off[x as usize] as usize;
    let hi = sg.off[x as usize + 1] as usize;
    if x != 0 && head.len() + tail.len() == 0 && lo == hi {
        return false;
    }
    let mut n = inc.len() + head.len() + tail.len();
    for k in lo..hi {
        let i = sg.ord[k] as usize;
        n += (co.ck_end[i] - co.ck_off[i]) as usize;
    }
    body.clear();
    body.reserve(n);
    body.push_str(inc);
    body.push_str(head);
    for k in lo..hi {
        let i = sg.ord[k] as usize;
        body.push_str(buf.slice(co.ck_off[i] as usize, co.ck_end[i] as usize));
    }
    body.push_str(tail);
    return true;
}

// CSR grouping of C translation-unit items into balanced compilation shards (`off` slices `ord`).
struct ShardGroups {
    pub(package) off: Vector<u32>,
    pub(package) ord: Vector<u32>,
}

extend ShardGroups {
    fn new() ShardGroups {
        return ShardGroups { off: Vector::<u32>::new(), ord: Vector::<u32>::new() };
    }

    fn fill(self: &mut Self, ck_shard: &Vector<u8>, cks: &Vector<u32>, nsh: usize) {
        self.off.clear();
        self.off.resize_default(nsh + 2);
        for k in 0..cks.len() {
            let x = ck_shard[cks[k] as usize] as usize + 2;
            self.off.set(x, self.off[x] + 1);
        }
        for x in 2..nsh + 1 {
            self.off.set(x, self.off[x] + self.off[x - 1]);
        }
        self.ord.clear();
        self.ord.resize_default(cks.len());
        for k in 0..cks.len() {
            let x = ck_shard[cks[k] as usize] as usize + 1;
            self.ord.set(self.off[x] as usize, cks[k]);
            self.off.set(x, self.off[x] + 1);
        }
    }
}

fn man_line(man: &mut String, kind: str, root: str, path: str, h: u64, own: u32, shard: u32, text: str, extra: str) {
    man.push_str(kind);
    man.push_str("\t");
    man.push_str(path.slice(root.len() + 1, path.len()));
    man.push_str("\t");
    man.push_hex(h, false);
    man.push_str("\t");
    if own == 0xFFFF {
        man.push_str("-");
    } else {
        man.push_u64(own);
    }
    man.push_str("\t");
    man.push_u64(shard);
    man.push_str("\t");
    let n = text.len();
    let mut i: usize = 0;
    let mut first = true;
    while i + 10 < n {
        if (i == 0 || text.byte_at(i - 1) == 10) && text.slice(i, i + 10) == "#include \"" {
            let mut a = i + 10;
            while a + 3 <= n && text.slice(a, a + 3) == "../" {
                a += 3;
            }
            let mut e = a;
            while e < n && text.byte_at(e) != b'"' && text.byte_at(e) != 10 {
                e += 1;
            }
            if e > a && text.byte_at(a) != b'/' {
                if !first {
                    man.push_str(" ");
                }
                first = false;
                man.push_str(text.slice(a, e));
            }
            i = e;
        } else {
            i += 1;
        }
    }
    if extra.len() != 0 {
        man.push_str("\t");
        man.push_str(extra);
    }
    man.push_str("\n");
}

const LIBM_AS_WRITTEN: str<'static> = " -fno-builtin-sin -fno-builtin-cos -fno-builtin-tan -fno-builtin-asin -fno-builtin-acos -fno-builtin-atan -fno-builtin-atan2 -fno-builtin-sinh -fno-builtin-cosh -fno-builtin-tanh -fno-builtin-asinh -fno-builtin-acosh -fno-builtin-atanh -fno-builtin-exp -fno-builtin-exp2 -fno-builtin-expm1 -fno-builtin-log -fno-builtin-log2 -fno-builtin-log10 -fno-builtin-log1p -fno-builtin-pow -fno-builtin-cbrt -fno-builtin-hypot -fno-builtin-sinf -fno-builtin-cosf -fno-builtin-tanf -fno-builtin-asinf -fno-builtin-acosf -fno-builtin-atanf -fno-builtin-atan2f -fno-builtin-sinhf -fno-builtin-coshf -fno-builtin-tanhf -fno-builtin-asinhf -fno-builtin-acoshf -fno-builtin-atanhf -fno-builtin-expf -fno-builtin-exp2f -fno-builtin-expm1f -fno-builtin-logf -fno-builtin-log2f -fno-builtin-log10f -fno-builtin-log1pf -fno-builtin-powf -fno-builtin-cbrtf -fno-builtin-hypotf";

fn c_build_files(p: &loader::Package, root: str, members: &Vector<String>, keep: &mut Vector<String>, target: i32) bool {
    let mut ms = Set::<String>::new();
    for i in 0..members.len() {
        ms.insert(members.at(i).clone());
    }
    let mut stems = Vector::<String>::new();
    for m in [p.rt_libc, p.rt_libc_threads, p.rt_libm] {
        if m >= 0 {
            stems.push(build_out_path(root, &p.modules.at(m as usize).path, ""));
        }
    }
    let mut units = String::new();
    let mut lib = String::new();
    for i in 0..keep.len() {
        let f = keep.at(i).as_str();
        if f.ends_with(".c") && !ms.contains(keep.at(i)) || f.ends_with(CT_OBJ) {
            let mut own = false;
            for k in 0..stems.len() {
                let s = stems.at(k).as_str();
                own = own || f.starts_with(s) && (f.slice(s.len(), f.len()).starts_with(".c") || f.slice(
                    s.len(),
                    f.len(),
                ).starts_with("__"));
            }
            if own {
                lib.push_str(f.slice(root.len() + 1, f.len()));
                lib.push_byte(b'\n');
            } else {
                units.push_str(f.slice(root.len() + 1, f.len()));
                units.push_byte(b'\n');
            }
        }
    }
    let mut fl = String::new();
    push_c_env(&mut fl, target);
    fl.push_str(" -ffp-contract=off -Werror=incompatible-pointer-types");
    fl.push_str(LIBM_AS_WRITTEN);
    if p.pic {
        fl.push_str(" -fPIC");
    }
    push_sdk_flags(&mut fl, target, p.arch, p.features);
    if p.opt == bman::OPT_S {
        fl.push_str(" -Os");
    } else if p.opt == bman::OPT_Z {
        fl.push_str(" -Oz");
    } else if p.opt >= 0 {
        fl.format_into(" -O{}", p.opt);
    }
    if p.debug_info {
        fl.push_str(" -g");
    }
    if (p.build_cfg >> (BC_OVERFLOW_CHECKS - BC_LOCKDEP) as u32 & 1u32) != 0 {
        fl.push_str(" -DSC_ARITH_WRAP");
    }
    fl.push_byte(b'\n');
    let lp = build_out_path(root, "__ldflags", "");
    let mut ld = loader::read_file(&lp).unwrap_or(String::new());
    let mut lw = Vector::<String>::new();
    split_args(&mut lw, tgt::os(target).exe_link);
    for i in 0..lw.len() {
        ld.format_into("{}\n", lw.at(i).as_str());
    }
    if p.rt_libc >= 0 {
        ld.push_str("-nostdlib\n");
    }
    let up = build_out_path(root, "__units", "");
    let fp = build_out_path(root, "__cflags", "");
    let bp = build_out_path(root, "__units_nobuiltin", "");
    if !write_file_atomic(&up, &units) || !write_file_atomic(&fp, &fl) || ld.len() != 0 && !write_file_atomic(&lp, &ld) || lib.len() != 0 && !write_file_atomic(
        &bp,
        &lib,
    ) {
        eprintln("super-c: cannot write the C build files under '{}'", root);
        return false;
    }
    keep.push(up);
    keep.push(fp);
    if lib.len() != 0 {
        keep.push(bp);
    }
    return true;
}

fn manifest_publish(root: str, man: &String, keep: &mut Vector<String>) {
    let mp = build_out_path(root, "__sc_manifest", "");
    switch loader::read_file(&mp) {
        Some(old) => {
            let os = old.as_str();
            let ns = man.as_str();
            let mut i: usize = 0;
            while i < os.len() {
                let mut e = i;
                while e < os.len() && os.byte_at(e) != 10 {
                    e += 1;
                }
                let line = os.slice(i, e);
                if line.len() > 7 && line.slice(0, 7) == "shards\t" {
                    let mut t2 = line.len();
                    let mut tabs = 0;
                    for k in 0..line.len() {
                        if line.byte_at(k) == b'\t' {
                            tabs += 1;
                            if tabs == 2 {
                                t2 = k + 1;
                            }
                        }
                    }
                    let mut pat = String::from_str("\n");
                    pat.push_str(line.slice(0, t2));
                    let mut full = String::from_str("\n");
                    full.push_str(line);
                    full.push_str("\n");
                    if ns.contains(&pat) && !ns.contains(&full) {
                        eprint(
                            "super-c: shard policy migration for {}: every shard of the module is rewritten\n",
                            line.slice(7, t2 - 1),
                        );
                    }
                }
                i = e + 1;
            }
        },
        None => {},
    }
    if write_file_atomic(&mp, man.as_str()) {
        keep.push(mp);
    }
}

const fn word_in(list: str, w: str) bool {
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

fn lir_lines(p: &mut loader::Package) {
    p.lines.truncate(0);
    for m in 0..p.modules.len() {
        let src = p.modules[m].source.as_str();
        let mut ls = Vector::<u32>::with_capacity(src.len() / 32 + 1);
        ls.push(0);
        let mut at: usize = 0;
        for _ in 0..src.len() {
            let f = (unsafe memchr(src.ptr() + at, b'\n', src.len() - at)) as *const u8;
            if f == null {
                break;
            }
            at = f as usize - src.ptr() as usize + 1;
            ls.push(at as u32);
        }
        p.lines.push(ls);
    }
}

// Query the target C compiler/headers for concrete ABI facts (integer constants, function signatures,
// struct/enum layouts, and sizes) needed by native codegen when lowering `extern "C"` declarations.
fn native_header_facts(p: &mut loader::Package) {
    let intr = tgt::isa(p.arch).intrinsics;
    let mut heads = Map::<String, u32>::new();
    let mut hincs = Vector::<String>::new();
    let mut intr_keys = Vector::<u64>::new();
    let mut names = Vector::<Vector<String>>::new();
    let mut keys = Vector::<Vector<u64>>::new();
    let mut nsp = Vector::<Vector<String>>::new();
    let mut fnames = Vector::<Vector<String>>::new();
    let mut fkeys = Vector::<Vector<u64>>::new();
    let mut fsp = Vector::<Vector<String>>::new();
    let mut tnames = Vector::<Vector<String>>::new();
    let mut tkeys = Vector::<Vector<u64>>::new();
    let mut tsp = Vector::<Vector<String>>::new();
    let mut texp = Vector::<Vector<(bool, u64)>>::new();
    let mut anames = Vector::<Vector<String>>::new();
    let mut akeys = Vector::<Vector<u64>>::new();
    let mut asp = Vector::<Vector<String>>::new();
    let mut snames = Vector::<Vector<String>>::new();
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let src = p.modules[m].source.as_str();
        let its = a.at_const(a.root).as_data.program.items;
        let mut inc = String::new();
        for i in 0..its.len {
            let nid = a.list(its)[i as usize];
            let htxt = block_header(a, src, nid);
            if htxt.len() != 0 {
                let line = format("#include {}\n", include_operand(p, m, htxt).as_str());
                if !inc.as_str().contains(&line) {
                    inc.push_string(&line);
                }
            }
        }
        if inc.len() == 0 {
            continue;
        }
        let hi = (switch heads.get(&inc) {
            Some(k) => *k,
            None => {
                let k = hincs.len() as u32;
                heads.insert(inc.clone(), k);
                hincs.push(inc);
                names.push(Vector::<String>::new());
                keys.push(Vector::<u64>::new());
                nsp.push(Vector::<String>::new());
                fnames.push(Vector::<String>::new());
                fkeys.push(Vector::<u64>::new());
                fsp.push(Vector::<String>::new());
                tnames.push(Vector::<String>::new());
                tkeys.push(Vector::<u64>::new());
                tsp.push(Vector::<String>::new());
                texp.push(Vector::<(bool, u64)>::new());
                anames.push(Vector::<String>::new());
                akeys.push(Vector::<u64>::new());
                asp.push(Vector::<String>::new());
                snames.push(Vector::<String>::new());
                k
            },
        }) as usize;
        for i in 0..its.len {
            let nid = a.list(its)[i as usize];
            let htxt = block_header(a, src, nid);
            if htxt.len() == 0 {
                continue;
            }
            let spell = format("\"{}\"", htxt);
            let eb = a.at_const(nid).as_data.extern_block;
            let intrinsics = word_in(intr, htxt);
            for j in 0..eb.items.len {
                let sid = a.list(eb.items)[j as usize];
                let sn = a.at_const(sid);
                let key = m as u64 << 32 | sid as u64;
                if sn.kind == NodeKind::NODE_FUNCTION && intrinsics {
                    intr_keys.push(key);
                    continue;
                }
                if sn.kind == NodeKind::NODE_FUNCTION {
                    let fd = a.ext(sid).function;
                    fnames.index_mut(hi).push(c_item_name(a, src, sid, fd.name));
                    fkeys.index_mut(hi).push(key);
                    fsp.index_mut(hi).push(spell.clone());
                    for q in 0..fd.params.len {
                        let pid = a.list(fd.params)[q as usize];
                        let pt = a.type_of(a.at_const(pid).as_data.parameter.ty);
                        if pt != TYPE_NONE {
                            sc_shape_names(p, m as ModuleId, pt, snames.index_mut(hi));
                        }
                    }
                    for q in 0..fd.returns.len {
                        let rt = a.type_of(a.list(fd.returns)[q as usize]);
                        if rt != TYPE_NONE {
                            sc_shape_names(p, m as ModuleId, rt, snames.index_mut(hi));
                        }
                    }
                    continue;
                }
                if sn.kind == NodeKind::NODE_TYPE_ALIAS && sn.as_data.type_alias.ty == NODE_NONE && (a.attr_of(
                    sid,
                    AttrKind::ATTR_LAYOUT,
                ) != null || a.attr_of(sid, AttrKind::ATTR_C_VALUE) != null) {
                    let ts = a.at_const(sn.as_data.type_alias.name).as_data.name.text;
                    tnames.index_mut(hi).push(String::from_str(src.slice(ts.start as usize, ts.end as usize)));
                    tkeys.index_mut(hi).push(key);
                    tsp.index_mut(hi).push(spell.clone());
                    let exact = a.attr_of(sid, AttrKind::ATTR_LAYOUT) != null;
                    let av = a.attr_value(
                        sid,
                        if exact {
                            ATTR_LAYOUT
                        } else {
                            ATTR_C_VALUE
                        },
                    );
                    assert(av.ok, "the checker folds every '@layout' and '@value'");
                    texp.index_mut(hi).push((exact, av.v << 32 | av.w[0]));
                    continue;
                }
                if sn.kind == NodeKind::NODE_STRUCT || sn.kind == NodeKind::NODE_ENUM {
                    let mut q = String::new();
                    extern_c_raw(p, m as ModuleId, sid, &mut q);
                    let agg = a.ext_agg(sid);
                    for f in 0..agg.members.len {
                        let fid = a.list(agg.members)[f as usize];
                        if a.at_const(fid).kind == NodeKind::NODE_FIELD {
                            q.push_byte(b'|');
                            field_c_name(p, m as ModuleId, fid, &mut q);
                            sc_shape_names(p, m as ModuleId, a.member_ty(fid), snames.index_mut(hi));
                        }
                    }
                    anames.index_mut(hi).push(q);
                    akeys.index_mut(hi).push(key);
                    asp.index_mut(hi).push(spell.clone());
                    continue;
                }
                if sn.kind != NodeKind::NODE_CONST {
                    continue;
                }
                let cd = sn.as_const_def();
                if !(cd.is_extern || cd.c_macro) || cd.is_static_mut {
                    continue;
                }
                names.index_mut(hi).push(c_item_name(a, src, sid, cd.name));
                keys.index_mut(hi).push(key);
                nsp.index_mut(hi).push(spell.clone());
                if cd.ty != NODE_NONE {
                    sc_shape_names(p, m as ModuleId, a.type_of(cd.ty), snames.index_mut(hi));
                }
            }
        }
    }
    for ik in 0..intr_keys.len() {
        p.c_fns.insert(intr_keys[ik]);
    }
    let mut flags = String::new();
    push_c_env(&mut flags, p.build_target);
    let sysroot = p.sysroot.clone();
    let cpath = if p.gen_root.len() != 0 {
        build_out_path(&p.gen_root, HF_RECORD, "")
    } else {
        String::new()
    };
    let read = loader::read_file(&cpath).unwrap_or(String::new());
    let old = if read.as_str().starts_with(HF_FORMAT) {
        read.as_str().slice(HF_FORMAT.len(), read.len())
    } else {
        ""
    };
    let mut tasks = Vector::<HfTask>::new();
    for k in 0..hincs.len() {
        if names.at(k).len() + fnames.at(k).len() + tnames.at(k).len() + anames.at(k).len() == 0 {
            continue;
        }
        let mut t = HfTask {
            target: p.build_target,
            arch: p.arch,
            sysroot: &sysroot,
            flags: &flags,
            pre: hincs.at(k),
            names: names.at(k),
            fnames: fnames.at(k),
            tnames: tnames.at(k),
            anames: anames.at(k),
            snames: snames.at(k),
            k: k as u32,
        };
        t.key = hf_key(&t);
        t.hit = hf_find(old, &mut t);
        tasks.push(t);
    }
    let mut miss: usize = 0;
    for q in 0..tasks.len() {
        miss += (!tasks[q].hit) as usize;
    }
    let mut env = ct::CTarget::new();
    let mut libc = true;
    if miss != 0 && !bg::header_env(p.build_target, p.arch, &sysroot, &flags, &mut env) {
        libc = false;
        if !bg::builtin_env(p.build_target, p.arch, &flags, &mut env) {
            miss = 0;
        }
    }
    if miss != 0 {
        for q in 0..tasks.len() {
            tasks.index_mut(q).env = &env;
        }
    }
    if p.jobs != 1 && miss > 1 {
        let wg = psync::WaitGroup::new();
        for q in 0..tasks.len() {
            if tasks[q].hit {
                continue;
            }
            wg.add(1);
            let r = HfRef { t: tasks.index_mut(q) };
            let wgc = wg.clone();
            launch || {
                hf_run(unsafe &mut *r.t);
                wgc.done();
            };
        }
        wg.wait_masked();
    } else {
        for q in 0..tasks.len() {
            if !tasks[q].hit {
                hf_run(tasks.index_mut(q));
            }
        }
    }
    let mut rec = String::from_str(HF_FORMAT);
    let mut hseen = Set::<u64>::new();
    for j in 0..p.header_files.len() {
        hseen.insert(fnv(&p.header_files[j]));
    }
    for q in 0..tasks.len() {
        let t = tasks.index_mut(q);
        let k = t.k as usize;
        if !t.hit && (t.env == null || !libc && !t.ok) {
            continue;
        }
        if libc || t.hit {
            hf_write(&mut rec, t);
        }
        for j in 0..t.read.len() {
            let h = fnv(&t.read[j]);
            if hseen.contains(&h) && p.header_files.contains(&t.read[j]) {
                continue;
            }
            hseen.insert(h);
            p.header_files.push(t.read[j].clone());
        }
        if !t.ok {
            for j in 0..fkeys.at(k).len() {
                p.c_fns.insert(fkeys.at(k)[j]);
            }
            continue;
        }
        for j in 0..t.oks.len() {
            let key = keys.at(k)[j];
            let ca = p.module_ast_const((key >> 32) as ModuleId);
            if !ca.at_const((key & 0xFFFFFFFF) as NodeId).as_const_def().c_macro {
                if t.oks[j] {
                    p.extern_ints.insert(key, t.vals[j]);
                }
                continue;
            }
            check_const(p, key, t.oks[j], t.vals[j], nsp.at(k).at(j).as_str());
        }
        let mut smap = Map::<String, String>::new();
        for j in 0..t.shapes.len() {
            smap.insert(snames.at(k).at(j).clone(), t.shapes.at(j).clone());
        }
        for j in 0..t.afacts.len() {
            check_agg(p, akeys.at(k)[j], t.afacts.at(j).as_str(), &smap, asp.at(k).at(j).as_str());
        }
        for j in 0..t.objs.len() {
            if t.objs.at(j).len() != 0 {
                check_obj(p, keys.at(k)[j], t.objs.at(j).as_str(), &smap, nsp.at(k).at(j).as_str());
            }
        }
        for j in 0..t.sigs.len() {
            if !t.sts[j] {
                check_fn(p, fkeys.at(k)[j], t.sigs.at(j).as_str(), &smap, fsp.at(k).at(j).as_str());
            }
        }
        for j in 0..t.sts.len() {
            if t.sts[j] {
                p.c_fns.insert(fkeys.at(k)[j]);
            }
        }
        for j in 0..t.cls.len() {
            p.opaque_cls.insert(tkeys.at(k)[j], t.cls[j]);
            if t.cls[j] == bg::SC_REC {
                p.opaque_lay.insert(tkeys.at(k)[j], t.lays.at(j).clone());
            }
            let (exact, want) = texp.at(k)[j];
            check_type(p, tkeys.at(k)[j], exact, want, t.szs[j], tsp.at(k).at(j).as_str());
        }
    }
    if cpath.len() != 0 && rec.as_str() != read.as_str() {
        let _ = write_file_atomic(&cpath, &rec);
    }
}

fn check_type(p: &mut loader::Package, key: u64, exact: bool, want: u64, got: u64, header: str) {
    let ok = if exact {
        got == want
    } else {
        got >> 32 == want >> 32 && (got & 0xFFFFFFFF) >= (want & 0xFFFFFFFF)
    };
    if ok {
        return;
    }
    let m = (key >> 32) as usize;
    let a = p.module_ast_const(m as ModuleId);
    let sid = (key & 0xFFFFFFFF) as NodeId;
    let name = a.at_const(a.at_const(sid).as_data.type_alias.name).as_data.name.text;
    let src = p.modules[m].source.as_str();
    let tn = src.slice(name.start as usize, name.end as usize);
    let what = pick(exact, "@layout", "@value");
    let mut msg = format(
        "'{}' must have {} bytes aligned to {}{} in C ('{}'), ",
        tn,
        want >> 32,
        pick(exact, "", "at least "),
        want & 0xFFFFFFFF,
        what,
    );
    if got == 0 {
        msg.format_into("but its layout does not follow from {}", header);
    } else {
        msg.format_into("but {} gives {} bytes aligned to {}", header, got >> 32, got & 0xFFFFFFFF);
    }
    hf_err(p, m, sid, msg);
}

fn check_const(p: &mut loader::Package, key: u64, ok: bool, v: i64, header: str) {
    if !ok {
        return;
    }
    let m = (key >> 32) as usize;
    let cid = (key & 0xFFFFFFFF) as NodeId;
    let a = p.module_ast_const(m as ModuleId);
    let want = unsafe (*(p.cir as *mut iri::Interp)).eval_const_in(m as ModuleId, cid);
    assert(want.kind == iri::IV_INT || want.kind == iri::IV_BOOL, "the checker folds every constant of an extern block");
    if v == want.i {
        return;
    }
    let ns = a.at_const(a.at_const(cid).as_data.const_def.name).as_data.name.text;
    let src = p.modules[m].source.as_str();
    let mut shown = String::new();
    if want.kind != iri::IV_BOOL && want.i < 0 && bt_is_unsigned(p.module_ast_const(want.tm).type_at(want.ty).builtin()) {
        shown.push_u64(want.i as u64);
    } else {
        shown.push_i64(want.i);
    }
    let mut msg = format(
        "constant '{}' must be {} in C, ",
        src.slice(ns.start as usize, ns.end as usize),
        shown.as_str(),
    );
    if shown.as_str().starts_with("-") == v < 0 {
        msg.format_into("but {} gives {}", header, v);
    } else {
        msg.format_into("but {} gives {}", header, v as u64);
    }
    hf_err(p, m, cid, msg);
}

fn check_obj(p: &mut loader::Package, key: u64, obj: str, smap: &Map<String, String>, header: str) {
    let m = (key >> 32) as usize;
    let cid = (key & 0xFFFFFFFF) as NodeId;
    let a = p.module_ast_const(m as ModuleId);
    let cd = a.at_const(cid).as_const_def();
    if cd.c_macro {
        return;
    }
    let mut rest = obj;
    let sym = hf_word(&mut rest);
    let mut want = String::new();
    sc_shape(p, m as ModuleId, a.type_of(cd.ty), smap, &mut want);
    let ptr = format("{}", lay::target_for(p.arch).ptr);
    if abi_eq(&want, rest, &ptr) {
        p.extern_objs.insert(key, String::from_str(sym));
        return;
    }
    let ns = a.at_const(cd.name).as_data.name.text;
    let src = p.modules[m].source.as_str();
    let mut wd = String::new();
    let mut od = String::new();
    shape_desc(&want, &mut wd);
    shape_desc(rest, &mut od);
    let msg = format(
        "constant '{}' must be {} in C, but {} declares {}",
        src.slice(ns.start as usize, ns.end as usize),
        wd.as_str(),
        header,
        od.as_str(),
    );
    hf_err(p, m, cid, msg);
}

// Validate that an `extern "C"` struct, union, or enum declaration (`key` = `(mod << 32) | sid`)
// matches the target C header's reported size, alignment, and field offsets in `facts`.
fn check_agg(p: &mut loader::Package, key: u64, facts: str, smap: &Map<String, String>, header: str) {
    let m = (key >> 32) as usize;
    let sid = (key & 0xFFFFFFFF) as NodeId;
    let a = p.module_ast_const(m as ModuleId);
    let src = p.modules[m].source.as_str();
    let agg = a.ext_agg(sid);
    let ns = a.at_const(agg.name).as_data.name.text;
    let sname = src.slice(ns.start as usize, ns.end as usize);
    if facts.len() == 0 {
        hf_err(p, m, sid, format("'{}' must be a complete C type, but {} does not define it", sname, header));
        return;
    }
    if a.at_const(sid).kind == NodeKind::NODE_ENUM {
        if facts == "?" || !facts.starts_with("E") {
            hf_err(
                p,
                m,
                sid,
                format("'{}' must be an enum in C, but the values of {} for it do not follow from it", sname, header),
            );
            return;
        }
        let it = p.cir as *mut iri::Interp;
        let mut cur: i64 = -1;
        let mut failed = false;
        for k in 0..agg.members.len {
            let vid = a.list(agg.members)[k as usize];
            let ok = unsafe (*it).discr(m as ModuleId, vid, cur, &mut cur);
            assert(ok, "the checker folds every enumerator of an extern block");
            let vs = a.at_const(a.at_const(vid).as_data.variant.name).as_data.name.text;
            let vname = src.slice(vs.start as usize, vs.end as usize);
            let got = hf_entry(facts, vname);
            if got.len() == 0 {
                hf_log(
                    p,
                    m,
                    vid,
                    format("'{}::{}' must be {} in C, but {} does not define it", sname, vname, cur, header),
                );
                failed = true;
            } else if got.parse_i64().unwrap_or(cur ^ 1) != cur {
                hf_log(
                    p,
                    m,
                    vid,
                    format(
                        "'{}::{}' must be {} in C, but {} gives {}: declare every enumerator of the header's type, in its order",
                        sname,
                        vname,
                        cur,
                        header,
                        got,
                    ),
                );
                failed = true;
            }
        }
        if failed {
            p.ok = false;
        }
        return;
    }
    let mut svc = lay::Svc::new(p);
    let l = svc.decl_layout(m as ModuleId, sid);
    assert(l.ok, "the checker lays out every header struct and union");
    let mut fl = facts;
    let kind = hf_word(&mut fl);
    let cs = hf_word(&mut fl).parse_u64().unwrap_or(0);
    let ca = hf_word(&mut fl).parse_u64().unwrap_or(0);
    if kind != "R" {
        hf_err(
            p,
            m,
            sid,
            format(
                "'{}' must have {} bytes aligned to {} in C, but {}",
                sname,
                l.size,
                l.align,
                if kind == "E" {
                    format("{} defines it as an enum", header)
                } else {
                    format("its layout does not follow from {}", header)
                },
            ),
        );
        return;
    }
    let mut failed = false;
    if cs != l.size || ca != l.align {
        hf_log(
            p,
            m,
            sid,
            format(
                "'{}' must have {} bytes aligned to {} in C, but {} gives {} bytes aligned to {}: declare every member of the header's type, in its order",
                sname,
                l.size,
                l.align,
                header,
                cs,
                ca,
            ),
        );
        failed = true;
    }
    for k in 0..agg.members.len {
        let fid = a.list(agg.members)[k as usize];
        if a.at_const(fid).kind != NodeKind::NODE_FIELD {
            continue;
        }
        let fs = a.at_const(a.at_const(fid).as_data.field.name).as_data.name.text;
        let fname = src.slice(fs.start as usize, fs.end as usize);
        let mut cf = String::new();
        field_c_name(p, m as ModuleId, fid, &mut cf);
        let got = hf_entry(facts, &cf);
        if got.len() == 0 {
            hf_log(
                p,
                m,
                fid,
                format(
                    "field '{}.{}' must be a member in C, but {} declares no '{}'",
                    sname,
                    fname,
                    header,
                    cf.as_str(),
                ),
            );
            failed = true;
            continue;
        }
        let eq = got.find_byte(b'=');
        let coff = got.slice(0, eq as usize).parse_i64().unwrap_or(-1);
        let cshape = got.slice(eq as usize + 1, got.len());
        let off = svc.decl_field_offset(m as ModuleId, sid, fid);
        assert(off >= 0, "a laid-out header struct has every field's offset");
        if off != coff {
            hf_log(
                p,
                m,
                fid,
                format(
                    "field '{}.{}' must sit at byte {} in C, but {} puts it at byte {}: declare every member of the header's type, in its order",
                    sname,
                    fname,
                    off,
                    header,
                    coff,
                ),
            );
            failed = true;
            continue;
        }
        let mut want = String::new();
        sc_shape(p, m as ModuleId, a.member_ty(fid), smap, &mut want);
        if want.as_str().contains("?") || cshape.contains("?") || shape_eq(&want, cshape) {
            continue;
        }
        let mut wd = String::new();
        let mut cd = String::new();
        shape_desc(&want, &mut wd);
        shape_desc(cshape, &mut cd);
        hf_log(
            p,
            m,
            fid,
            format("field '{}.{}' must be {} in C, but {} declares {}", sname, fname, wd.as_str(), header, cd.as_str()),
        );
        failed = true;
    }
    if failed {
        p.ok = false;
    }
}

fn check_fn(p: &mut loader::Package, key: u64, sig: str, smap: &Map<String, String>, header: str) {
    if sig.len() == 0 {
        return;
    }
    let m = (key >> 32) as usize;
    let sid = (key & 0xFFFFFFFF) as NodeId;
    let a = p.module_ast_const(m as ModuleId);
    let src = p.modules[m].source.as_str();
    let fd = a.ext(sid).function;
    let fs = a.at_const(fd.name).as_data.name.text;
    let fname = src.slice(fs.start as usize, fs.end as usize);
    let mut rest = sig;
    let variadic = hf_word(&mut rest) == "v";
    let cret = hf_word(&mut rest);
    let sv = (fd.flags & FN_VARIADIC) != 0;
    if sv != variadic {
        hf_err(
            p,
            m,
            sid,
            format(
                "'{}' must {}be variadic in C, but {} declares it {}",
                fname,
                pick(sv, "", "not "),
                header,
                pick(variadic, "variadic", "with a fixed parameter list"),
            ),
        );
        return;
    }
    let ptr = format("{}", lay::target_for(p.arch).ptr);
    let mut cps = Vector::<str>::new();
    for _ in 0..sig.len() {
        if rest.len() == 0 {
            break;
        }
        cps.push(hf_word(&mut rest));
    }
    if cps.len() == 1 && cps[0] == "-" {
        cps.truncate(0);
    }
    if cps.len() != fd.params.len as usize {
        hf_err(
            p,
            m,
            sid,
            format(
                "'{}' must take {} {} in C, but {} declares {}",
                fname,
                fd.params.len,
                pick(fd.params.len == 1, "parameter", "parameters"),
                header,
                cps.len(),
            ),
        );
        return;
    }
    let mut failed = false;
    for q in 0..cps.len() {
        let pid = a.list(fd.params)[q];
        let mut want = String::new();
        sc_shape(p, m as ModuleId, a.type_of(a.at_const(pid).as_data.parameter.ty), smap, &mut want);
        if !abi_eq(&want, cps[q], &ptr) {
            let mut wd = String::new();
            let mut cd = String::new();
            shape_desc(&want, &mut wd);
            shape_desc(cps[q], &mut cd);
            hf_log(
                p,
                m,
                pid,
                format(
                    "parameter {} of '{}' must be {} in C, but {} declares {}",
                    q + 1,
                    fname,
                    wd.as_str(),
                    header,
                    cd.as_str(),
                ),
            );
            failed = true;
        }
    }
    let mut want = String::new();
    if fd.returns.len == 0 {
        want.push_str("-");
    } else if fd.returns.len == 1 {
        sc_shape(p, m as ModuleId, a.type_of(a.list(fd.returns)[0]), smap, &mut want);
    } else {
        want.push_str("?");
    }
    if !abi_eq(&want, cret, &ptr) {
        let mut wd = String::new();
        let mut cd = String::new();
        shape_desc(&want, &mut wd);
        shape_desc(cret, &mut cd);
        hf_log(
            p,
            m,
            sid,
            format("the result of '{}' must be {} in C, but {} declares {}", fname, wd.as_str(), header, cd.as_str()),
        );
        failed = true;
    }
    if failed {
        p.ok = false;
    }
}

const fn abi_eq(want: str, got: str, ptr: str) bool {
    if want.contains("?") || got.contains("?") || shape_eq(want, got) {
        return true;
    }
    let wi = want.starts_with("s") || want.starts_with("u");
    let gi = got.starts_with("s") || got.starts_with("u");
    let w = want.slice(1, want.len());
    let g = got.slice(1, got.len());
    return wi && gi && w == g && (w == "4" || w == "8") || want == "p" && gi && g == ptr || got == "p" && wi && w == ptr;
}

fn field_c_name(p: &loader::Package, m: ModuleId, fid: NodeId, out: &mut String) {
    let a = p.modules[m as usize].ast.get_ref();
    let src = p.modules[m as usize].source.as_str();
    switch a.attr_ref(fid, AttrKind::ATTR_IMPORT) {
        Some(pin) => {
            out.push_str(src.slice(pin.str_span.start as usize, pin.str_span.end as usize));
            return;
        },
        None => {},
    }
    let fs = a.at_const(a.at_const(fid).as_data.field.name).as_data.name.text;
    let fname = src.slice(fs.start as usize, fs.end as usize);
    out.push_str(fname);
    if mbe::escaped_stem(fname, |w: str| mbe::c_keyword(w) || mbe::c_std_macro(w)) {
        out.push_str("_");
    }
}

const fn hf_entry<'a>(facts: str<'a>, name: str) str<'a> {
    let mut rest = facts;
    let _ = hf_word(&mut rest);
    for _ in 0..facts.len() {
        if rest.len() == 0 {
            break;
        }
        let w = hf_word(&mut rest);
        let eq = w.find_byte(b'=');
        if eq >= 0 && w.slice(0, eq as usize) == name {
            return w.slice(eq as usize + 1, w.len());
        }
    }
    return facts.slice(0, 0);
}

fn sc_shape_names(p: &loader::Package, m: ModuleId, t0: TypeId, out: &mut Vector<String>) {
    let a = p.modules[m as usize].ast.get_ref();
    let mut t = t0;
    for _ in 0..64 {
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() {
            t = y.as_data.arr.elem;
            continue;
        }
        if y.kind == TypeKind::TYPE_OPAQUE || y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            let mut nm = String::new();
            extern_c_raw(p, y.module, y.as_data.decl, &mut nm);
            for i in 0..out.len() {
                if out[i] == nm {
                    return;
                }
            }
            out.push(nm);
        }
        return;
    }
}

fn sc_shape(p: &loader::Package, m: ModuleId, t0: TypeId, smap: &Map<String, String>, out: &mut String) {
    let a = p.modules[m as usize].ast.get_ref();
    let pb = lay::target_for(p.arch).ptr;
    let mut t = t0;
    for _ in 0..64 {
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_ARRAY && !y.arr_sym() {
            out.format_into("[{}]", y.as_data.arr.len);
            t = y.as_data.arr.elem;
            continue;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_FUNCTION {
            out.push_str("p");
            return;
        }
        if y.kind == TypeKind::TYPE_OPAQUE || y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            let mut nm = String::new();
            extern_c_raw(p, y.module, y.as_data.decl, &mut nm);
            out.push_str(
                switch smap.get(&nm) {
                    Some(sh) => sh.as_str(),
                    None => "?",
                },
            );
            return;
        }
        let b = y.builtin();
        out.push_str(
            if y.kind != TypeKind::TYPE_BUILTIN {
                "?"
            } else if b == BuiltinType::BT_I8 {
                "s1"
            } else if b == BuiltinType::BT_I16 {
                "s2"
            } else if b == BuiltinType::BT_I32 {
                "s4"
            } else if b == BuiltinType::BT_I64 {
                "s8"
            } else if b == BuiltinType::BT_ISIZE {
                pick(pb == 8, "s8", "s4")
            } else if b == BuiltinType::BT_U8 {
                "u1"
            } else if b == BuiltinType::BT_U16 {
                "u2"
            } else if b == BuiltinType::BT_U32 {
                "u4"
            } else if b == BuiltinType::BT_U64 {
                "u8"
            } else if b == BuiltinType::BT_USIZE {
                pick(pb == 8, "u8", "u4")
            } else if b == BuiltinType::BT_CHAR {
                "c"
            } else if b == BuiltinType::BT_BOOL {
                "b"
            } else if b == BuiltinType::BT_F32 {
                "f4"
            } else if b == BuiltinType::BT_F64 {
                "f8"
            } else {
                "?"
            },
        );
        return;
    }
    out.push_str("?");
}

const fn shape_eq(want: str, got: str) bool {
    if want == got {
        return true;
    }
    let wl = leaf_at(want);
    let gl = leaf_at(got);
    if want.slice(0, wl) != got.slice(0, gl) {
        return false;
    }
    let w = want.slice(wl, want.len());
    let g = got.slice(gl, got.len());
    return w == "c" && (g == "s1" || g == "u1") || w == "u1" && g == "c";
}

const fn leaf_at(s: str) usize {
    let mut at: usize = 0;
    for i in 0..s.len() {
        if s.byte_at(i) == b']' {
            at = i + 1;
        }
    }
    return at;
}

fn shape_desc(s: str, out: &mut String) {
    let mut r = s;
    for _ in 0..s.len() {
        if !r.starts_with("[") {
            break;
        }
        let e = r.find_byte(b']') as usize;
        out.format_into("an array of {} elements, each ", r.slice(1, e));
        r = r.slice(e + 1, r.len());
    }
    if r == "p" {
        out.push_str("a pointer");
    } else if r == "-" {
        out.push_str("void");
    } else if r == "c" {
        out.push_str("a char");
    } else if r == "b" {
        out.push_str("a _Bool");
    } else if r == "f4" {
        out.push_str("a float");
    } else if r == "f8" {
        out.push_str("a double");
    } else if r.starts_with("s") || r.starts_with("u") {
        let n = r.slice(1, r.len());
        out.format_into(
            "{} integer of {} {}",
            pick(r.starts_with("s"), "a signed", "an unsigned"),
            n,
            pick(n == "1", "byte", "bytes"),
        );
    } else if r.starts_with("v") {
        out.format_into("a vector of {} bytes", r.slice(1, r.len()));
    } else if r.starts_with("r:") {
        out.format_into("'{}'", r.slice(2, r.len()));
    } else {
        out.push_str("a type of its own");
    }
}

fn hf_log(p: &loader::Package, m: usize, n: NodeId, msg: String) {
    let a = p.module_ast_const(m as ModuleId);
    let src = p.modules[m].source.as_str();
    let mut errs = diag::Errors::new();
    errs.emit_span(dc::EXTERN_DECLARATION_DISAGREES_WITH_C_HEADER, a.at_const(n).span, msg);
    errs.finalize(src, &p.modules[m].file);
    errs.log();
}

fn hf_err(p: &mut loader::Package, m: usize, n: NodeId, msg: String) {
    hf_log(p, m, n, msg);
    p.ok = false;
}

fn block_header<'a>(a: &Ast, src: str<'a>, nid: NodeId) str<'a> {
    if a.at_const(nid).kind != NodeKind::NODE_EXTERN_BLOCK {
        return src.slice(0, 0);
    }
    let hn = a.at_const(nid).as_data.extern_block.header;
    if hn == NODE_NONE || a.at_const(hn).span.end <= a.at_const(hn).span.start + 2 {
        return src.slice(0, 0);
    }
    let hs = a.at_const(hn).span;
    return src.slice((hs.start + 1) as usize, (hs.end - 1) as usize);
}

fn include_operand(p: &loader::Package, m: usize, htxt: str) String {
    let mf = p.modules[m].file.as_str();
    if mf.len() != 0 {
        let mut dend = mf.len();
        while dend > 0 && mf.byte_at(dend - 1) != b'/' {
            dend -= 1;
        }
        let rel = format(
            "{}{}",
            if dend != 0 {
                mf.slice(0, dend)
            } else {
                "./"
            },
            htxt,
        );
        if let Ok(real) = fs::realpath(&rel) {
            return format("\"{}\"", real.as_str());
        }
    }
    return format("<{}>", htxt);
}

fn c_item_name(a: &Ast, src: str, sid: NodeId, name: NodeId) String {
    switch a.attr_ref(sid, AttrKind::ATTR_IMPORT) {
        Some(pin) => {
            return String::from_str(src.slice(pin.str_span.start as usize, pin.str_span.end as usize));
        },
        None => {},
    }
    let ns = a.at_const(name).as_data.name.text;
    return String::from_str(src.slice(ns.start as usize, ns.end as usize));
}

const HF_RECORD: str = "__sc_hfacts";
const HF_FORMAT: str = "hfacts 5\n";

// Single C-header probe job submitted in parallel to extract constant values, function ABIs, and
// aggregate layout facts for one target header group.
struct HfTask {
    pub(package) target: i32,
    pub(package) arch: i32,
    pub(package) sysroot: *const String,
    pub(package) flags: *const String,
    pub(package) env: *const ct::CTarget,
    pub(package) pre: *const String,
    pub(package) names: *const Vector<String>,
    pub(package) fnames: *const Vector<String>,
    pub(package) tnames: *const Vector<String>,
    pub(package) anames: *const Vector<String>,
    pub(package) snames: *const Vector<String>,
    pub(package) k: u32,
    pub(package) key: u64,
    pub(package) vals: Vector<i64>,
    pub(package) oks: Vector<bool>,
    pub(package) objs: Vector<String>,
    pub(package) sts: Vector<bool>,
    pub(package) cls: Vector<u8>,
    pub(package) lays: Vector<String>,
    pub(package) szs: Vector<u64>,
    pub(package) afacts: Vector<String>,
    pub(package) shapes: Vector<String>,
    pub(package) sigs: Vector<String>,
    pub(package) read: Vector<String>,
    pub(package) ok: bool,
    pub(package) hit: bool,
}

// Pointer wrapper placing a mutable `HfTask` handle into the worker queue without moving the task.
struct HfRef {
    pub(package) t: *mut HfTask,
}

unsafe extend HfRef as Send {}

fn hf_run(t: &mut HfTask) {
    let names = unsafe &*t.names;
    let fnames = unsafe &*t.fnames;
    let mut ns = Vector::<str>::with_capacity(names.len());
    for j in 0..names.len() {
        ns.push(names.at(j).as_str());
    }
    let mut fs9 = Vector::<str>::with_capacity(fnames.len());
    for j in 0..fnames.len() {
        fs9.push(fnames.at(j).as_str());
    }
    let tnames = unsafe &*t.tnames;
    let mut ts9 = Vector::<str>::with_capacity(tnames.len());
    for j in 0..tnames.len() {
        ts9.push(tnames.at(j).as_str());
    }
    let anames = unsafe &*t.anames;
    let mut as9 = Vector::<str>::with_capacity(anames.len());
    for j in 0..anames.len() {
        as9.push(anames.at(j).as_str());
    }
    let snames = unsafe &*t.snames;
    let mut ss9 = Vector::<str>::with_capacity(snames.len());
    for j in 0..snames.len() {
        ss9.push(snames.at(j).as_str());
    }
    if t.env == null {
        t.ok = false;
        return;
    }
    t.ok = bg::header_facts(
        unsafe &*t.env,
        unsafe (*t.pre).as_str(),
        ns[0..ns.len()],
        &mut t.vals,
        &mut t.oks,
        &mut t.objs,
        fs9[0..fs9.len()],
        &mut t.sts,
        &mut t.sigs,
        ts9[0..ts9.len()],
        &mut t.cls,
        &mut t.lays,
        &mut t.szs,
        as9[0..as9.len()],
        &mut t.afacts,
        ss9[0..ss9.len()],
        &mut t.shapes,
        &mut t.read,
    );
}

fn hf_key(t: &HfTask) u64 {
    let mut h = (t.target as u64 << 32 ^ t.arch as u64 ^ tuc_id()).wrapping_mul(0x100000001B3);
    h = (h ^ fnv(unsafe (*t.sysroot).as_str())).wrapping_mul(0x100000001B3);
    h = (h ^ fnv(unsafe (*t.flags).as_str())).wrapping_mul(0x100000001B3);
    h = (h ^ fnv(unsafe (*t.pre).as_str())).wrapping_mul(0x100000001B3);
    let names = unsafe &*t.names;
    for j in 0..names.len() {
        h = (h ^ fnv(names.at(j).as_str())).wrapping_mul(0x100000001B3);
    }
    h = (h ^ 0x2F).wrapping_mul(0x100000001B3);
    let fnames = unsafe &*t.fnames;
    for j in 0..fnames.len() {
        h = (h ^ fnv(fnames.at(j).as_str())).wrapping_mul(0x100000001B3);
    }
    h = (h ^ 0x2F).wrapping_mul(0x100000001B3);
    let tnames = unsafe &*t.tnames;
    for j in 0..tnames.len() {
        h = (h ^ fnv(tnames.at(j).as_str())).wrapping_mul(0x100000001B3);
    }
    h = (h ^ 0x2F).wrapping_mul(0x100000001B3);
    let anames = unsafe &*t.anames;
    for j in 0..anames.len() {
        h = (h ^ fnv(anames.at(j).as_str())).wrapping_mul(0x100000001B3);
    }
    h = (h ^ 0x2F).wrapping_mul(0x100000001B3);
    let snames = unsafe &*t.snames;
    for j in 0..snames.len() {
        h = (h ^ fnv(snames.at(j).as_str())).wrapping_mul(0x100000001B3);
    }
    return h;
}

fn hf_write(out: &mut String, t: &HfTask) {
    out.format_into(
        "{} {} {} {} {} {}\n",
        t.key,
        t.ok as u32,
        t.read.len(),
        t.vals.len(),
        t.afacts.len(),
        t.shapes.len(),
    );
    for j in 0..t.read.len() {
        let (sz, mt) = hf_stat(t.read.at(j).as_str());
        out.format_into("{} {} {}\n", sz, mt, t.read.at(j).as_str());
    }
    for j in 0..t.vals.len() {
        out.format_into("{} {} {}\n", t.oks[j] as u32, t.vals[j], t.objs.at(j).as_str());
    }
    for j in 0..t.sts.len() {
        out.push_byte(
            if t.sts[j] {
                b'1'
            } else {
                b'0'
            },
        );
    }
    out.push_byte(b'\n');
    for j in 0..t.cls.len() {
        out.push_byte(t.cls[j]);
    }
    out.push_byte(b'\n');
    for j in 0..t.szs.len() {
        out.format_into("{} ", t.szs[j]);
    }
    out.push_byte(b'\n');
    for j in 0..t.lays.len() {
        out.push_string(t.lays.at(j));
        out.push_byte(b'\n');
    }
    for j in 0..t.afacts.len() {
        out.push_string(t.afacts.at(j));
        out.push_byte(b'\n');
    }
    for j in 0..t.shapes.len() {
        out.push_string(t.shapes.at(j));
        out.push_byte(b'\n');
    }
    for j in 0..t.sigs.len() {
        out.push_string(t.sigs.at(j));
        out.push_byte(b'\n');
    }
}

fn hf_stat(path: str) (u64, i64) {
    if let Ok(m) = fs::stat(path) {
        return (m.size, m.modified_ns);
    }
    return (0, 0);
}

fn hf_find(rec: str, t: &mut HfTask) bool {
    let mut rest = rec;
    let nf = unsafe (*t.fnames).len();
    for _ in 0..rec.len() {
        let mut line = hf_line(&mut rest);
        if line.len() == 0 {
            return false;
        }
        let key = hf_word(&mut line).parse_u64().unwrap_or(0);
        let ok = hf_word(&mut line) == "1";
        let nr = hf_word(&mut line).parse_u64().unwrap_or(0) as usize;
        let nv = hf_word(&mut line).parse_u64().unwrap_or(0) as usize;
        let na = hf_word(&mut line).parse_u64().unwrap_or(0) as usize;
        let nsh = hf_word(&mut line).parse_u64().unwrap_or(0) as usize;
        if key != t.key {
            for _ in 0..nr + nv {
                let _ = hf_line(&mut rest);
            }
            let nfn = hf_line(&mut rest).len();
            let ncl = hf_line(&mut rest).len();
            let _ = hf_line(&mut rest);
            for _ in 0..ncl + na + nsh + nfn {
                let _ = hf_line(&mut rest);
            }
            continue;
        }
        let mut same = true;
        for _ in 0..nr {
            let mut fl = hf_line(&mut rest);
            let sz = hf_word(&mut fl).parse_u64().unwrap_or(U64_MAX9);
            let mt = hf_word(&mut fl).parse_i64().unwrap_or(-1);
            let (sz2, mt2) = hf_stat(fl);
            same = same && sz == sz2 && mt == mt2;
            t.read.push(String::from_str(fl));
        }
        for _ in 0..nv {
            let mut vl = hf_line(&mut rest);
            t.oks.push(hf_word(&mut vl) == "1");
            t.vals.push(hf_word(&mut vl).parse_i64().unwrap_or(0));
            t.objs.push(String::from_str(vl));
        }
        let sl = hf_line(&mut rest);
        let cl = hf_line(&mut rest);
        let mut zl = hf_line(&mut rest);
        same = same && nv == unsafe (*t.names).len() && (!ok || sl.len() == nf && cl.len() == unsafe (*t.tnames).len());
        for j in 0..sl.len() {
            t.sts.push(sl.byte_at(j) == b'1');
        }
        for j in 0..cl.len() {
            t.cls.push(cl.byte_at(j));
            t.szs.push(hf_word(&mut zl).parse_u64().unwrap_or(0));
            t.lays.push(String::from_str(hf_line(&mut rest)));
        }
        for _ in 0..na {
            t.afacts.push(String::from_str(hf_line(&mut rest)));
        }
        for _ in 0..nsh {
            t.shapes.push(String::from_str(hf_line(&mut rest)));
        }
        for _ in 0..sl.len() {
            t.sigs.push(String::from_str(hf_line(&mut rest)));
        }
        same = same && (!ok || na == unsafe (*t.anames).len() && nsh == unsafe (*t.snames).len());
        if !same {
            t.read.truncate(0);
            t.oks.truncate(0);
            t.vals.truncate(0);
            t.objs.truncate(0);
            t.sts.truncate(0);
            t.cls.truncate(0);
            t.szs.truncate(0);
            t.lays.truncate(0);
            t.afacts.truncate(0);
            t.shapes.truncate(0);
            t.sigs.truncate(0);
            return false;
        }
        t.ok = ok;
        return true;
    }
    return false;
}

const U64_MAX9: u64 = 0xFFFFFFFFFFFFFFFF;

const fn hf_line<'a>(rest: &mut str<'a>) str<'a> {
    let r = *rest;
    let nl = r.find_byte(b'\n');
    if nl < 0 {
        *rest = r.slice(r.len(), r.len());
        return r;
    }
    *rest = r.slice(nl as usize + 1, r.len());
    return r.slice(0, nl as usize);
}

const fn hf_word<'a>(line: &mut str<'a>) str<'a> {
    let r = *line;
    let sp = r.find_byte(b' ');
    if sp < 0 {
        *line = r.slice(r.len(), r.len());
        return r;
    }
    *line = r.slice(sp as usize + 1, r.len());
    return r.slice(0, sp as usize);
}

// Compiled native object-file piece emitted for module `m`, carrying its cache key and content hash.
struct NatObj {
    pub(package) m: ModuleId,
    pub(package) own: bool,
    pub(package) piece: u32,
    pub(package) bytes: Vector<u8>,
    pub(package) old: bool, // true when reused unchanged from on-disk object cache
    pub(package) key: u128,
    pub(package) chash: u64,
}

const NAT_PIECE: u64 = 60000;

const NAT_PIECES_MAX: u64 = 127;

fn nat_obj_path(root: str, mp: str, own: bool, k: u32) String {
    if k == 0 {
        return build_out_path(
            root,
            mp,
            if own {
                ".o"
            } else {
                "__inst.o"
            },
        );
    }
    let ext = if own {
        format(".{}.o", k)
    } else {
        format("__inst.{}.o", k)
    };
    return build_out_path(root, mp, &ext);
}

fn nat_piece_key(
    pk: &lir_ir::Package,
    os: i32,
    isa: i32,
    fs: &Vector<u32>,
    ds: &Vector<u32>,
    text: str,
    base: u64,
    my_scc: u32,
    my_part: u32,
) u128 {
    let wasm = nat::wasm32(os, isa);
    let mut h = ch::Hash128 { a: base ^ 0x2545F4914F6CDD1Du64, b: codegen_id() };
    h.w(os as u64 << 32 | isa as u64);
    h.s(text);
    if wasm && pk.debug {
        h.w(pk.files.len() as u64);
        for k in 0..pk.files.len() {
            h.s(pk.spell(pk.files[k]));
        }
    }
    h.w(fs.len() as u64);
    h.w(ds.len() as u64);
    let mut full = Vector::<u32>::with_capacity(fs.len() + ds.len());
    let mut seen = Set::<u32>::new();
    for k in 0..fs.len() + ds.len() {
        let s = if k < fs.len() {
            fs[k]
        } else {
            ds[k - fs.len()]
        };
        full.push(s);
        seen.insert(s);
    }
    let mut rel_file = false;
    let mut refs = Vector::<u32>::new();
    let mut k: usize = 0;
    for _ in 0..pk.syms.len() + 1 {
        if k >= full.len() {
            break;
        }
        let s = full[k];
        k += 1;
        ch::sym_hash(&mut h, pk, s);
        let y = pk.syms[s as usize];
        refs.truncate(0);
        if y.def != lir_ir::NONE {
            if y.kind == lir_ir::SK_FUNC {
                let fb = &pk.bodies[y.def as usize];
                ch::body_hash(&mut h, pk, fb, true, pk.debug, &mut refs);
                if pk.debug && !rel_file {
                    // Entry 0 is the "no location" sentinel whose `file` field is arbitrary.
                    for li in 1..fb.lines.len() {
                        let fi = fb.lines[li].file as usize;
                        if fi < pk.files.len() {
                            let fnm = pk.spell(pk.files[fi]);
                            if fnm.len() != 0 && !ocache::is_abs_path(fnm) {
                                rel_file = true;
                                break;
                            }
                        }
                    }
                }
                if s as usize < pk.ipra_avoid.len() && pk.ipra_avoid[s as usize] != 0 {
                    h.w(pk.ipra_avoid[s as usize]);
                }
                if wasm && s as usize < pk.wasm_mv.len() && pk.wasm_mv[s as usize] {
                    h.w(1);
                }
            } else {
                ch::data_hash(&mut h, pk, y.def, &mut refs);
            }
        }
        for j in 0..refs.len() {
            let r = refs[j];
            let ry = pk.syms[r as usize];
            if seen.contains(&r) {
                continue;
            }
            seen.insert(r);
            if ry.def != lir_ir::NONE && ry.unit == lir_ir::NONE {
                full.push(r);
            } else if ry.kind != lir_ir::SK_FUNC {
                h.w(pk.data_align(r));
            } else if wasm {
                if ry.def != lir_ir::NONE {
                    let cb = &pk.bodies[ry.def as usize];
                    nat_sig_hash(&mut h, cb, cb.sig);
                } else if ry.sig != lir_ir::NONE {
                    let d = &pk.decls[ry.sig as usize];
                    nat_sig_hash(&mut h, d, d.sig);
                } else {
                    return 0;
                }
                if r as usize < pk.wasm_mv.len() && pk.wasm_mv[r as usize] {
                    h.w(1);
                }
            } else if pk.ipra_clob.len() != 0 && pk.ipra_scc.len() != 0 {
                let nmods = pk.ipra_scc[pk.ipra_scc.len() - 1] as usize;
                let ow = pk.ipra_owner[r as usize];
                let rscc = if ow != lir_ir::NONE && nmods + ow as usize + 1 < pk.ipra_scc.len() {
                    pk.ipra_scc[nmods + ow as usize]
                } else if ry.unit != lir_ir::NONE && ry.unit as usize < nmods {
                    pk.ipra_scc[ry.unit as usize]
                } else {
                    ~0u32
                };
                let rmod = rscc >> 16;
                let mmod = my_scc >> 16;
                let same_part = ry.unit != lir_ir::NONE && 2 * ry.unit + (!ry.own) as u32 == my_part;
                if rmod < mmod || rmod == mmod && ow != lir_ir::NONE && same_part && rscc < my_scc {
                    h.w(pk.ipra_clob[r as usize]);
                }
            }
        }
    }
    if pk.debug && rel_file {
        h.s(&pk.comp_dir);
    }
    return h.key();
}

fn nat_func_tier(pk: &lir_ir::Package, s: u32, edges: &mut Vector<u32>) u8 {
    let y = pk.syms[s as usize];
    let nm = pk.spell(y.name);
    if y.cold || y.rare_callee || nm.ends_with("__grow_for") || nm.ends_with("__rehash_to") {
        return 4;
    }
    if y.hot {
        return 0;
    }
    if nm.ends_with("__free") || nm.ends_with("__free__d") || nm.ends_with("__drop") || nm.ends_with("__drop__d") || nm.starts_with(
        "drop_entries__",
    ) || nm.starts_with("__sc_drop") {
        return 3;
    }
    let b = &pk.bodies[y.def as usize];
    let nb = b.blocks.len();
    for k in 0..nb {
        let bk = b.blocks[k];
        if bk.len == 0 || (bk.flags & lir_ir::BLOCK_RARE) != 0 {
            continue;
        }
        let t = b.insts[(bk.start + bk.len - 1) as usize];
        b.succ_edges(t, edges);
        for e in 0..edges.len() {
            let dst = b.edge_target(edges[e]);
            if dst <= k as u32 && (b.blocks[dst as usize].flags & lir_ir::BLOCK_RARE) == 0 {
                return 1;
            }
        }
    }
    return 2;
}

fn nat_order_funcs(pk: &lir_ir::Package, v: &mut Vector<u32>, key: &mut Vector<u128>, edges: &mut Vector<u32>) {
    let nf = v.len();
    if nf < 2 {
        return;
    }
    key.truncate(0);
    for k in 0..nf {
        let s = v[k];
        let tier = nat_func_tier(pk, s, edges);
        let h = fnv(pk.spell(pk.syms[s as usize].name));
        key.push(tier as u128 << 96 | h as u128 << 32 | s);
    }
    key.sort();
    let mut n_warm: usize = 0;
    for k in 0..nf {
        let s = (key[k] & 0xFFFFFFFF) as u32;
        v.set(k, s);
        if key[k] >> 96 <= 2 {
            n_warm = k + 1;
        }
    }
    if n_warm < 3 {
        return;
    }
    let mut at = Map::<u32, u32>::new();
    for i in 0..n_warm {
        at.insert(v[i], i as u32);
    }
    let mut adj_at = Vector::<u32>::with_capacity(n_warm + 1);
    let mut adj = Vector::<u32>::new();
    for i in 0..n_warm {
        let lo = adj.len();
        adj_at.push(lo as u32);
        let b = &pk.bodies[pk.syms[v[i] as usize].def as usize];
        for bk_i in 0..b.blocks.len() {
            let bk = b.blocks[bk_i];
            if (bk.flags & lir_ir::BLOCK_RARE) != 0 {
                continue;
            }
            for ii in bk.start..bk.start + bk.len {
                let t = b.insts[ii as usize];
                if t.op != lir_ir::O_CALL {
                    continue;
                }
                let cs = b.syms[t.a as usize];
                if let Some(j) = at.get(&cs) {
                    if *j != i as u32 {
                        adj.push(*j);
                    }
                }
            }
        }
        if adj.len() > lo + 1 {
            edges.truncate(0);
            edges.extend_from_slice(adj[lo..adj.len()]);
            edges.sort();
            adj.truncate(lo);
            let mut prev = lir_ir::NONE;
            for q in 0..edges.len() {
                let x = edges[q];
                if x != prev {
                    adj.push(x);
                    prev = x;
                }
            }
        }
    }
    adj_at.push(adj.len() as u32);
    let mut seen = Vector::<bool>::with_capacity(n_warm);
    seen.resize_default(n_warm);
    let mut stk_n = Vector::<u32>::new();
    let mut stk_e = Vector::<u32>::new();
    let mut out = Vector::<u32>::with_capacity(nf);
    for root in 0..n_warm {
        if seen[root] {
            continue;
        }
        seen.set(root, true);
        out.push(v[root]);
        stk_n.push(root as u32);
        stk_e.push(adj_at[root]);
        for _ in 0..n_warm + adj.len() + 1 {
            let sl = stk_n.len();
            if sl == 0 {
                break;
            }
            let u = stk_n[sl - 1] as usize;
            let ei = stk_e[sl - 1];
            if ei < adj_at[u + 1] {
                stk_e.set(sl - 1, ei + 1);
                let w = adj[ei as usize] as usize;
                if !seen[w] {
                    seen.set(w, true);
                    out.push(v[w]);
                    stk_n.push(w as u32);
                    stk_e.push(adj_at[w]);
                }
            } else {
                let _ = stk_n.pop();
                let _ = stk_e.pop();
            }
        }
    }
    for i in n_warm..nf {
        out.push(v[i]);
    }
    for i in 0..nf {
        v.set(i, out[i]);
    }
}

fn nat_pieces(
    pk: &lir_ir::Package,
    fs: &Vector<u32>,
    ds: &Vector<u32>,
    pf: &mut Vector<Vector<u32>>,
    pd: &mut Vector<Vector<u32>>,
) {
    pf.truncate(0);
    pd.truncate(0);
    let mut tot: u64 = 0;
    for i in 0..fs.len() {
        tot += pk.bodies[pk.syms[fs[i] as usize].def as usize].insts.len() as u64;
    }
    let k = ((tot + NAT_PIECE - 1) / NAT_PIECE).min(NAT_PIECES_MAX).min(fs.len() as u64);
    if k < 2 {
        pf.push(fs.clone());
        pd.push(ds.clone());
        return;
    }
    let nf = fs.len();
    let n = nf + ds.len();
    let mut at = Map::<u32, u32>::new();
    for i in 0..n {
        let y = if i < nf {
            fs[i]
        } else {
            ds[i - nf]
        };
        at.insert(y, i as u32);
    }
    let mut up = Vector::<u32>::with_capacity(n);
    for i in 0..n {
        up.push(i as u32);
    }
    for i in 0..n {
        if i < nf {
            let b = &pk.bodies[pk.syms[fs[i] as usize].def as usize];
            for x in 0..b.syms.len() {
                nat_join(pk, &at, &mut up, i as u32, b.syms[x]);
            }
        } else {
            let d = pk.data[pk.syms[ds[i - nf] as usize].def as usize];
            for r in d.relocs..d.relocs + d.nrelocs {
                nat_join(pk, &at, &mut up, i as u32, pk.relocs[r as usize].sym);
            }
        }
    }
    let mut piece = Vector::<u32>::with_capacity(n);
    for _ in 0..n {
        piece.push(lir_ir::NONE);
    }
    pf.resize_default(k as usize);
    pd.resize_default(k as usize);
    let mut cur: u64 = 0;
    let mut acc: u64 = 0;
    for i in 0..nf {
        let g = nat_root(&mut up, i as u32) as usize;
        if piece[g] == lir_ir::NONE {
            piece.set(g, cur as u32);
        }
        pf.index_mut(piece[g] as usize).push(fs[i]);
        acc += pk.bodies[pk.syms[fs[i] as usize].def as usize].insts.len() as u64;
        if cur + 1 < k && acc * k >= tot * (cur + 1) {
            cur += 1;
        }
    }
    for i in nf..n {
        let g = nat_root(&mut up, i as u32) as usize;
        let at_k = if piece[g] == lir_ir::NONE {
            0usize
        } else {
            piece[g] as usize
        };
        pd.index_mut(at_k).push(ds[i - nf]);
    }
}

fn nat_join(pk: &lir_ir::Package, at: &Map<u32, u32>, up: &mut Vector<u32>, i: u32, t: u32) {
    if pk.syms[t as usize].linkage != lir_ir::SL_LOCAL {
        return;
    }
    switch at.get(&t) {
        Some(j) => {
            let a = nat_root(up, i);
            let b = nat_root(up, *j);
            if a != b {
                up.set(a.max(b) as usize, a.min(b));
            }
        },
        None => {},
    }
}

const fn nat_root(up: &mut Vector<u32>, i: u32) u32 {
    let mut x = i;
    for _ in 0..up.len() {
        if up[x as usize] == x {
            return x;
        }
        let g = up[up[x as usize] as usize];
        up.set(x as usize, g);
        x = g;
    }
    return x;
}

// Per-piece native codegen job descriptor specifying LIR function/data slices, cache expectations,
// IPRA register-mask storage, and SCC/partition IDs for parallel ISA lowering.
struct NatTask {
    pub(package) pk: *const lir_ir::Package,
    pub(package) os: i32,
    pub(package) isa: i32,
    pub(package) fs: *const Vector<u32>,
    pub(package) ds: *const Vector<u32>,
    pub(package) text: *const String,
    pub(package) bytes: *mut Vector<u8>,
    pub(package) why: *mut String,
    pub(package) ok: *mut bool,
    pub(package) base: u64,
    pub(package) key: *mut u128,
    pub(package) want: u128,
    pub(package) want_h: u64,
    pub(package) path: *const String,
    pub(package) chash: *mut u64,
    pub(package) reuse: *mut u8,
    pub(package) obj_dir: *const String,
    pub(package) share_obj: bool,
    pub(package) ipra_ptr: *mut u64,
    pub(package) ipra_len: usize,
    pub(package) piece: u32,
    pub(package) my_scc: u32,
    pub(package) my_part: u32,
}

const SHARED_OBJ_MAGIC: u32 = 0x53434F32u32;
const SHARED_OBJ_LZ4: u32 = 1u32;

fn nat_shared_obj_path(dir: str, cgid: u64, key: u128) String {
    let mut name = String::with_capacity(52);
    ocache::hex64(cgid, &mut name);
    name.push_byte(b'_');
    ocache::hex64((key >> 64) as u64, &mut name);
    ocache::hex64(key as u64, &mut name);
    name.push_str(".o");
    return loader::join2(dir, &name);
}

const fn rd_u32_le(b: &Vector<u8>, at: usize) u32 {
    return b[at] as u32 | b[at + 1] as u32 << 8 | b[at + 2] as u32 << 16 | b[at + 3] as u32 << 24;
}

const fn rd_u64_le(b: &Vector<u8>, at: usize) u64 {
    return rd_u32_le(b, at) as u64 | rd_u32_le(b, at + 4) as u64 << 32;
}

fn wr_u32_le(out: &mut Vector<u8>, v: u32) {
    out.push((v & 0xFF) as u8);
    out.push((v >> 8 & 0xFF) as u8);
    out.push((v >> 16 & 0xFF) as u8);
    out.push((v >> 24 & 0xFF) as u8);
}

fn wr_u64_le(out: &mut Vector<u8>, v: u64) {
    wr_u32_le(out, v as u32);
    wr_u32_le(out, (v >> 32) as u32);
}

fn nat_shared_obj_read(
    path: str,
    fs: &Vector<u32>,
    ipra_ptr: *mut u64,
    ipra_len: usize,
    out: &mut Vector<u8>,
    chash: &mut u64,
) bool {
    let raw = switch lku::read(path) {
        Some(v) => v,
        None => {
            return false;
        },
    };
    if raw.len() < 24 || rd_u32_le(&raw, 0) != SHARED_OBJ_MAGIC {
        return false;
    }
    let want_ipra: u32 = if ipra_ptr != null {
        fs.len() as u32
    } else {
        0u32
    };
    let n_ipra = rd_u32_le(&raw, 4);
    let obj_len = rd_u32_le(&raw, 8) as usize;
    let flags = rd_u32_le(&raw, 12);
    let obj_hash = rd_u64_le(&raw, 16);
    let hdr_end = 24usize + n_ipra as usize * 8usize;
    if n_ipra != want_ipra || hdr_end > raw.len() {
        return false;
    }
    let mut obj = Vector::<u8>::new();
    if (flags & SHARED_OBJ_LZ4) != 0 {
        if !ocache::lz4_decode(raw[hdr_end..raw.len()], obj_len, &mut obj) {
            return false;
        }
    } else {
        if hdr_end + obj_len != raw.len() {
            return false;
        }
        obj.reserve(obj_len);
        if obj_len != 0 {
            obj.extend_from_slice(raw[hdr_end..hdr_end + obj_len]);
        }
    }
    if nat_bytes_hash(&obj) != obj_hash {
        return false;
    }
    if ipra_ptr != null {
        for i in 0..fs.len() {
            let s = fs[i] as usize;
            if s < ipra_len {
                unsafe ipra_ptr[s] = rd_u64_le(&raw, 24 + i * 8);
            }
        }
    }
    *out = obj;
    *chash = obj_hash;
    return true;
}

fn nat_shared_obj_write(
    path: str,
    wid: usize,
    fs: &Vector<u32>,
    ipra_ptr: *mut u64,
    ipra_len: usize,
    obj: &Vector<u8>,
    obj_hash: u64,
) {
    let n_ipra: u32 = if ipra_ptr != null {
        fs.len() as u32
    } else {
        0u32
    };
    let mut comp = Vector::<u8>::new();
    let mut flags: u32 = 0u32;
    if obj.len() >= 64 {
        comp.reserve(obj.len() / 2 + 16);
        ocache::lz4_encode(obj[0..obj.len()], &mut comp);
        if comp.len() < obj.len() {
            flags = SHARED_OBJ_LZ4;
        }
    }
    let pay_len = if flags != 0 {
        comp.len()
    } else {
        obj.len()
    };
    let mut buf = Vector::<u8>::with_capacity(24 + n_ipra as usize * 8 + pay_len);
    wr_u32_le(&mut buf, SHARED_OBJ_MAGIC);
    wr_u32_le(&mut buf, n_ipra);
    wr_u32_le(&mut buf, obj.len() as u32);
    wr_u32_le(&mut buf, flags);
    wr_u64_le(&mut buf, obj_hash);
    if ipra_ptr != null {
        for i in 0..fs.len() {
            let s = fs[i] as usize;
            let mask = if s < ipra_len {
                unsafe ipra_ptr[s]
            } else {
                0u64
            };
            wr_u64_le(&mut buf, mask);
        }
    }
    if flags != 0 {
        buf.extend_from_slice(comp[0..comp.len()]);
    } else if obj.len() != 0 {
        buf.extend_from_slice(obj[0..obj.len()]);
    }
    let tmp = format("{}.{}.{}.tmp", path, process::pid().unwrap_or(0), wid);
    let _ = settle(&tmp, path, write_file_bytes(&tmp, &buf, str_bytes("")));
}

const fn nat_cg_base(p: &loader::Package, pk: &lir_ir::Package, use_ipra: bool) u64 {
    let mut h = p.build_cfg as u64 << 40 ^ p.features.w[0].wrapping_mul(0x9E3779B97F4A7C15) ^ p.features.w[1];
    h = h ^ p.build_target as u64 << 8 ^ p.arch as u64 ^ p.pic as u64 << 7 ^ p.lib_build as u64 << 6 ^ p.lib_exports_c as u64 << 57;
    h = h ^ (p.opt as u64 & 0xFF) << 48 ^ p.cg.wrapping_mul(0xFF51AFD7ED558CCD) ^ (p.simd_width as u64).wrapping_mul(
        0xBF58476D1CE4E5B9,
    );
    h = h ^ pk.debug as u64 << 16 ^ pk.omit_fp as u64 << 17 ^ pk.no_plt as u64 << 18 ^ use_ipra as u64 << 19;
    h = h ^ pk.protect as u64 << 20 ^ pk.split as u64 << 24 ^ pk.fmath as u64 << 32 ^ pk.ptr_bytes as u64 << 40;
    h = h ^ (pk.vec_regs as u64 | pk.vec_max as u64 << 16 | pk.dit as u64 << 32 | pk.vops as u64 << 40 | pk.vec_mulh as u64 << 48 | pk.vec_sat as u64 << 56).wrapping_mul(
        0x9E3779B97F4A7C15,
    );
    h = h ^ (pk.no_coro_migrate as u64 | pk.no_unwind as u64 << 1 | pk.tail as u64 << 2 | pk.sve_byte as u64 << 3 | pk.vfloat as u64 << 4 | pk.vround_away as u64 << 5 | pk.mul_high as u64 << 6 | pk.bswap as u64 << 7 | pk.bitrev as u64 << 8 | pk.vucmp as u64 << 9 | pk.ccmp as u64 << 10 | pk.postinc as u64 << 11 | pk.store_pairs as u64 << 12 | pk.fill_inline as u64 << 13 | pk.wide_ivs as u64 << 14 | pk.hfa_regs as u64 << 15 | pk.apairs as u64 << 16 | pk.sum_trees as u64 << 17 | pk.pairs as u64 << 18 | pk.align_loops as u64 << 19 | pk.fit_lines as u64 << 20 | pk.mask_bits as u64 << 21 | pk.cmp_bits as u64 << 22 | pk.lane_insert as u64 << 23 | pk.lane_mem as u64 << 24 | pk.sw_prefetch as u64 << 25 | pk.switch_tree as u64 << 26 | pk.switch_tables as u64 << 27 | pk.vec_absd as u64 << 32 | pk.vec_sumw as u64 << 40 | pk.vec_ld3 as u64 << 56).wrapping_mul(
        0xD1B54A32D192ED03,
    );
    h = h ^ (pk.vec_reduce as u64 | pk.vminnum as u64 << 8 | pk.arg_copy as u64 << 16 | pk.ret_regs as u64 << 24 | pk.c_ret_regs as u64 << 32).wrapping_mul(
        0x94D049BB133111EB,
    );
    for k in 0..p.simd_levels.len() {
        let l = p.simd_levels[k];
        h = h ^ (l.w[0] ^ l.w[1].rotate_left(29) ^ k as u64 + 1).wrapping_mul(0xD1B54A32D192ED03);
    }
    for k in 0..pk.copy_flags.len() {
        h = h ^ (pk.copy_flags[k] as u64 ^ k as u64 + 1).wrapping_mul(0x94D049BB133111EB);
    }
    return h;
}

unsafe extend NatTask as Send {}

// Per-worker `ObjScratch` pool allowing parallel native object emitters to reuse symbol/reloc buffers.
struct NatSyms {
    pub(package) slots: UnsafeCell<Vector<Option<nat::ObjScratch>>>,
}

fn nat_task(t: NatTask, syms: &NatSyms, wid: usize) {
    let pk = unsafe &*t.pk;
    let fs = unsafe &*t.fs;
    let ds = unsafe &*t.ds;
    let text = unsafe (*t.text).as_str();
    let bytes = unsafe &mut *t.bytes;
    let chash = unsafe &mut *t.chash;
    let ok = unsafe &mut *t.ok;
    prt::preempt_mask_enter();
    let key = nat_piece_key(pk, t.os, t.isa, fs, ds, text, t.base, t.my_scc, t.my_part);
    unsafe *t.key = key;
    if key != 0 && key == t.want {
        if let Some(b) = lku::read(unsafe (*t.path).as_str()) {
            if nat_bytes_hash(&b) == t.want_h {
                *bytes = b;
                *chash = t.want_h;
                unsafe *t.reuse = 1;
                *ok = true;
                prt::preempt_mask_exit();
                return;
            }
        }
    }
    let odir = if t.share_obj && t.obj_dir != null {
        unsafe (*t.obj_dir).as_str()
    } else {
        ""
    };
    let cgid = codegen_id();
    let spath = if key != 0 && cgid != 0 && odir.len() != 0 {
        nat_shared_obj_path(odir, cgid, key)
    } else {
        String::new()
    };
    if spath.len() != 0 && nat_shared_obj_read(&spath, fs, t.ipra_ptr, t.ipra_len, bytes, chash) {
        unsafe *t.reuse = 2;
        *ok = true;
        prt::preempt_mask_exit();
        return;
    }
    let slot = unsafe &mut *((*syms.slots.get()).as_mut_ptr() + wid);
    let mut sc = replace(slot, Option::<nat::ObjScratch>::None).unwrap_or(nat::ObjScratch::new());
    *ok = nat::object_with_scratch(
        pk,
        t.os,
        t.isa,
        fs[0..fs.len()],
        ds[0..ds.len()],
        text,
        bytes,
        unsafe &mut *t.why,
        &mut sc,
        t.ipra_ptr,
        t.ipra_len,
        t.piece,
        t.my_scc,
    );
    *slot = Some(sc);
    let ch = nat_bytes_hash(bytes);
    *chash = ch;
    if *ok && spath.len() != 0 && bytes.len() != 0 {
        nat_shared_obj_write(&spath, wid, fs, t.ipra_ptr, t.ipra_len, bytes, ch);
    }
    prt::preempt_mask_exit();
}

const fn nat_bytes_hash(b: &Vector<u8>) u64 {
    let mut h = ch::Hash128 { a: 0x2545F4914F6CDD1Du64, b: b.len() as u64 };
    h.bytes(b.as_ptr(), b.len());
    let k = h.key();
    return (k >> 64) as u64 ^ k as u64;
}

const NAT_RECORD: str = "__sc_native";

const NAT_KEYS: str = "__sc_native_keys";
const NAT_IPRA: str = "__sc_native_ipra";

fn nat_ipra_read(path: str) Map<String, (u64, String)> {
    let mut m = Map::<String, (u64, String)>::new();
    let rt = loader::read_file(path).unwrap_or(String::new());
    for line in rt.as_str().split("\n") {
        if line.len() < 18 || line.byte_at(16) != b' ' {
            continue;
        }
        if let Some(v) = parse_hex64(line.slice(0, 16)) {
            let rest = line.slice(17, line.len());
            let tab = rest.find("\t");
            if tab >= 0 {
                let mp = String::from_str(rest.slice(0, tab as usize));
                let nm = String::from_str(rest.slice(tab as usize + 1, rest.len()));
                m.insert(nm, (v, mp));
            } else {
                m.insert(String::from_str(rest), (v, String::new()));
            }
        }
    }
    return m;
}

fn nat_ipra_write(path: str, prev: &Map<String, (u64, String)>, pk: &lir_ir::Package, mods: &Vector<loader::Module>) {
    let mut merged = Map::<String, (u64, String)>::new();
    let mut it = prev.keys();
    loop {
        switch it.next() {
            Some(k) => {
                let ent = prev.get(k).unwrap();
                merged.insert(k.clone(), (ent.0, ent.1.clone()));
            },
            None => {
                break;
            },
        }
    }
    for s in 0..pk.syms.len() {
        let y = pk.syms[s];
        if y.kind != lir_ir::SK_FUNC || y.def == lir_ir::NONE || pk.ipra_owner[s] == lir_ir::NONE {
            continue;
        }
        let m = pk.ipra_clob[s];
        let nm = String::from_str(pk.spell(y.name));
        if m != ~0u64 || y.pkg_internal {
            let mp = if y.unit != lir_ir::NONE && y.unit as usize < mods.len() {
                mods[y.unit as usize].path.clone()
            } else {
                String::new()
            };
            merged.insert(nm, (m, mp));
        }
    }
    let mut ks = Vector::<String>::with_capacity(merged.len());
    let mut mk = merged.keys();
    loop {
        switch mk.next() {
            Some(k) => {
                ks.push(k.clone());
            },
            None => {
                break;
            },
        }
    }
    ks.sort();
    let mut text = String::new();
    for i in 0..ks.len() {
        let ent = merged.get(&ks[i]).unwrap();
        if ent.1.len() != 0 {
            text.format_into("{:016x} {}\t{}\n", ent.0, ent.1.as_str(), ks[i].as_str());
        } else {
            text.format_into("{:016x} {}\n", ent.0, ks[i].as_str());
        }
    }
    if text.len() != 0 {
        let _ = write_file_atomic(path, &text);
    }
}

// Shared worker context pairing the `NatTask` array with the per-worker `NatSyms` scratch pool.
struct NatJobCtx {
    pub(package) tasks: *const NatTask,
    pub(package) syms: *const NatSyms,
}

fn nat_job_w(ctx: *mut void, q: u32, wid: usize) {
    let c = unsafe &*(ctx as *const NatJobCtx);
    nat_task(unsafe c.tasks[q as usize], unsafe &*c.syms, wid);
}

const fn nat_sig_hash(h: &mut ch::Hash128, b: &lir_ir::Body, sig: u32) {
    let np = b.pool[sig as usize];
    h.w(np as u64 | b.pool[sig as usize + 1] as u64 << 32);
    for k in 0..np + 1 {
        let pt = if k == np {
            b.pool[sig as usize + 2]
        } else {
            b.pool[(sig + 3 + k) as usize]
        };
        if (pt & lir_ir::AGG) == 0 {
            h.w(pt);
            continue;
        }
        let l = (pt & ~lir_ir::AGG) as usize;
        let nleaf = b.pool[l + 2];
        h.w(0xFFFFFFFF00000000u64 | nleaf as u64);
        h.w(b.pool[l] as u64 | b.pool[l + 1] as u64 << 32);
        for j in 0..2 * nleaf as usize {
            h.w(b.pool[l + 3 + j]);
        }
    }
}

fn nat_key_line(key: u128, h: u64, rel: str) String {
    return format("{:016x}{:016x} {:016x} {}\n", (key >> 64) as u64, key as u64, h, rel);
}

fn write_nat_keys(path: str, root: str, prev: &Map<String, NatKey>, lines: &mut Map<String, String>) {
    let mut pk = prev.keys();
    loop {
        switch pk.next() {
            Some(op) => {
                if !lines.contains_key(op) && fs::stat(op.as_str()).is_ok() {
                    let e = prev.get(op).unwrap();
                    lines.insert(op.clone(), nat_key_line(e.key, e.hash, op.as_str().slice(root.len() + 1, op.len())));
                }
            },
            None => {
                break;
            },
        }
    }
    let mut paths = Vector::<String>::with_capacity(lines.len());
    let mut lk = lines.keys();
    loop {
        switch lk.next() {
            Some(op) => {
                paths.push(op.clone());
            },
            None => {
                break;
            },
        }
    }
    paths.sort();
    let mut text = String::new();
    for k in 0..paths.len() {
        text.push_string(lines.get(&paths[k]).unwrap());
    }
    if text.len() != 0 {
        let _ = write_file_atomic(path, &text);
    }
}

// Cached native object lookup entry pairing a 128-bit compilation key with its 64-bit content hash.
struct NatKey {
    pub(package) key: u128,
    pub(package) hash: u64,
}

fn nat_keys(path: str, root: str) Map<String, NatKey> {
    let mut keys = Map::<String, NatKey>::new();
    let rt = loader::read_file(path).unwrap_or(String::new());
    for line in rt.as_str().split("\n") {
        if line.len() < 51 || line.byte_at(32) != b' ' || line.byte_at(49) != b' ' {
            continue;
        }
        switch (parse_hex64(line.slice(0, 16)), parse_hex64(line.slice(16, 32)), parse_hex64(line.slice(33, 49))) {
            (Some(a), Some(b), Some(f)) => {
                keys.insert(
                    format("{}/{}", root, line.slice(50, line.len())),
                    NatKey { key: a as u128 << 64 | b, hash: f },
                );
            },
            _ => {},
        }
    }
    return keys;
}
const NAT_OBJ: u64 = 1;
const NAT_FLAGS: u64 = 0xFF;

fn nat_record(path: str) Map<String, u64> {
    let mut rec = Map::<String, u64>::new();
    let rt = loader::read_file(path).unwrap_or(String::new());
    let mut rest = rt.as_str();
    for _ in 0..rt.len() {
        let nl = rest.find_byte(b'\n');
        let sp = rest.find_byte(b' ');
        if nl < 0 || sp < 0 || sp > nl {
            break;
        }
        let k = rest.slice(0, sp as usize).parse_u64().unwrap_or(0);
        rec.insert(String::from_str(rest.slice(sp as usize + 1, nl as usize)), k);
        rest = rest.slice(nl as usize + 1, rest.len());
    }
    return rec;
}

fn nat_trust(p: &loader::Package, t: &mut tuc::Tuc, held: &mut Vector<Option<lhold::Rec>>, rec: &mut Map<String, u64>) {
    held.resize_default(p.modules.len());
    if !t.on || !p.native {
        return;
    }
    *rec = nat_record(build_out_path(&p.gen_root, NAT_RECORD, "").as_str());
    let base = nat_base(p);
    for m in 0..p.modules.len() {
        if !t.hit[m] {
            continue;
        }
        let r = switch rec.get(&p.modules[m].path) {
            Some(v) => *v,
            None => 0,
        };
        let nk = t.keys[m] ^ base;
        if r == 0 || (r & ~NAT_FLAGS) != (nk & ~NAT_FLAGS) {
            t.hit.set(m, false);
        }
    }
    let mut ok = Vector::<bool>::new();
    ok.resize_default(p.modules.len());
    let oc_view = if p.lir_opt {
        oc::View::open_read(&t.opt)
    } else {
        Option::<oc::View>::None
    };
    let oc_ptr: *const oc::View = switch &oc_view {
        Some(v) => v,
        None => null,
    };
    let mut x = TrustCtx {
        p: p,
        t: t,
        base: base,
        pb: lay::target_for(p.arch).ptr as u32,
        oc: oc_ptr,
        held: held.as_mut_ptr(),
        ok: ok.as_mut_ptr(),
    };
    par::chunks(p.modules.len(), p.jobs, trust_one, (&mut x) as *mut TrustCtx);
    for m in 0..p.modules.len() {
        t.hit.set(m, ok[m]);
    }
}

// Worker context for validating cached LIR/native object records against `.tu_cache` hashes in parallel.
struct TrustCtx {
    p: *const loader::Package,
    t: *const tuc::Tuc,
    base: u64,
    pb: u32,
    oc: *const oc::View,
    held: *mut Option<lhold::Rec>,
    ok: *mut bool,
}

fn trust_one(ctx: *mut void, m: usize) {
    let x = unsafe &*(ctx as *const TrustCtx);
    let p = unsafe &*x.p;
    let t = unsafe &*x.t;
    if !t.hit[m] {
        return;
    }
    let img = tuc::held_of(t, m, t.keys[m] ^ x.base);
    if p.lir_opt {
        unsafe x.held[m] = lhold::read(img, x.pb, x.oc);
        unsafe x.ok[m] = unsafe x.held[m].is_some();
    } else {
        unsafe x.ok[m] = lhold::defs_ok(img);
    }
}

fn nat_base(p: &loader::Package) u64 {
    let mut h = p.build_cfg as u64 << 40 ^ p.features.w[0].wrapping_mul(0x9E3779B97F4A7C15) ^ p.features.w[1];
    h = h ^ p.build_target as u64 << 8 ^ p.arch as u64 ^ p.pic as u64 << 7 ^ p.lib_build as u64 << 6 ^ p.lib_exports_c as u64 << 57;
    for k in 0..p.simd_levels.len() {
        let l = p.simd_levels[k];
        h = h ^ (l.w[0] ^ l.w[1].rotate_left(29) ^ k as u64 + 1).wrapping_mul(0xD1B54A32D192ED03);
    }
    if p.debug_info {
        h = h ^ (fnv(process::current_dir().unwrap_or(String::new()).as_str()) | 1).wrapping_mul(0xC4CEB9FE1A85EC53);
    }
    h = h ^ (p.opt as u64 & 0xFF) << 48 ^ p.cg.wrapping_mul(0xFF51AFD7ED558CCD);
    h = h ^ p.lir_opt as u64 << 47 ^ fnv(stdlib::get_env("SC_LIR_INLINE").unwrap_or(String::from_str("1")).as_str()).wrapping_mul(
        0x94D049BB133111EB,
    );
    h = h ^ fnv(stdlib::get_env("SC_LIR_PROMOTE").unwrap_or(String::from_str("1")).as_str()).wrapping_mul(
        0xD6E8FEB86659FD93,
    );
    let mut ci = p.c_fns.iter();
    loop {
        switch ci.next() {
            Some(k) => {
                h = h ^ k.wrapping_mul(0xC2B2AE3D27D4EB4F);
            },
            None => {
                break;
            },
        }
    }
    let mut ot = p.opaque_cls.keys();
    loop {
        switch ot.next() {
            Some(k) => {
                let lay = switch p.opaque_lay.get(k) {
                    Some(l) => fnv(l.as_str()),
                    None => 0,
                };
                h = h ^ (k.wrapping_mul(0xD6E8FEB86659FD93) ^ (*p.opaque_cls.get(k).unwrap()) as u64 ^ lay).wrapping_mul(
                    0x100000001B3,
                );
            },
            None => {
                break;
            },
        }
    }
    let mut it = p.extern_ints.keys();
    loop {
        switch it.next() {
            Some(k) => {
                let v = (*p.extern_ints.get(k).unwrap()) as u64;
                h = h ^ (k.wrapping_mul(0x9E3779B97F4A7C15) ^ v).wrapping_mul(0x100000001B3);
            },
            None => {
                break;
            },
        }
    }
    let mut xo = p.extern_objs.keys();
    loop {
        switch xo.next() {
            Some(k) => {
                let v = fnv(p.extern_objs.get(k).unwrap().as_str());
                h = h ^ (k.wrapping_mul(0xBF58476D1CE4E5B9) ^ v).wrapping_mul(0x100000001B3);
            },
            None => {
                break;
            },
        }
    }
    return h;
}

// Partition LIR modules into native compilation pieces, build bottom-up IPRA call-graph dependencies,
// schedule parallel ISA codegen with object-cache reuse, and populate `objs` (and optional `asm_text`).
// Returns true when all pieces succeed natively (false triggers C-backend fallback for unsupported pieces).
fn native_plan(
    p: &loader::Package,
    l: &mut lw::Lower,
    lm: &Vector<ModuleId>,
    iq: &Vector<ModuleId>,
    root: str,
    hit: &Vector<bool>,
    rec: &Map<String, u64>,
    keys: &Map<String, NatKey>,
    tuc_on: bool,
    asm_text: &mut Vector<String>,
    isnat: &mut Vector<bool>,
    objs: &mut Vector<NatObj>,
    ws_replayed_mods: u64,
    ws_reused_objs: u64,
) bool {
    let n = p.modules.len();
    let t0 = ticks_ms();
    isnat.truncate(0);
    isnat.resize_default(n);
    let mut unit = Vector::<bool>::new();
    unit.resize_default(n);
    for k in 0..lm.len() {
        unit.set(lm[k] as usize, true);
    }
    for k in 0..iq.len() {
        unit.set(iq[k] as usize, true);
    }
    let mut conly = Vector::<u32>::new();
    conly.resize_default(n);
    for k in 0..l.conly.len() {
        let u = l.conly[k] as usize;
        if u < n && conly[u] == 0 {
            conly.set(u, k as u32 + 1);
        }
    }
    let mut funcs = Vector::<Vector<u32>>::new();
    let mut datas = Vector::<Vector<u32>>::new();
    funcs.resize_default(2 * n);
    datas.resize_default(2 * n);
    for i in 0..l.pkg.syms.len() {
        let y = l.pkg.syms[i];
        if y.def == lir_ir::NONE || y.unit as usize >= n {
            continue;
        }
        let part = 2 * y.unit as usize + (!y.own) as usize;
        if y.kind == lir_ir::SK_FUNC {
            funcs.index_mut(part).push(i as u32);
        } else {
            datas.index_mut(part).push(i as u32);
        }
    }
    let mut key = Vector::<u128>::new();
    let mut ord_edges = Vector::<u32>::new();
    for q in 0..2 * n {
        nat_order_funcs(&l.pkg, funcs.index_mut(q), &mut key, &mut ord_edges);
        let v = datas.index_mut(q);
        if v.len() < 2 {
            continue;
        }
        key.truncate(0);
        for k in 0..v.len() {
            key.push(fnv(l.pkg.spell(l.pkg.syms[v[k] as usize].name)) as u128 << 32 | v[k]);
        }
        key.sort();
        for k in 0..v.len() {
            v.set(k, (key[k] & 0xFFFFFFFF) as u32);
        }
    }
    let stats = stdlib::getenv("SC_NATIVE_STATS") != null;
    let mut olds = Vector::<u32>::new();
    olds.resize_default(n);
    let mut whys = Vector::<String>::new();
    whys.resize_default(2 * n);
    let mut texts = Vector::<String>::new();
    texts.resize_default(2 * n);
    let mut done = Vector::<bool>::new();
    done.resize_default(2 * n);
    let mut ppart = Vector::<u32>::new();
    let mut pnum = Vector::<u32>::new();
    let mut pfs = Vector::<Vector<u32>>::new();
    let mut pds = Vector::<Vector<u32>>::new();
    let mut tf = Vector::<Vector<u32>>::new();
    let mut td = Vector::<Vector<u32>>::new();
    let mut chk_off = Vector::<usize>::new();
    let mut chk_ok = Vector::<bool>::new();
    if hit.len() >= 32 && bfs::active() {
        let mut chk_paths = Vector::<String>::new();
        chk_off.resize_default(n);
        for m in 0..n {
            if *unit.at(m) && conly[m] == 0 && hit[m] {
                let r = *rec.get(&p.modules[m].path).unwrap();
                if (r & NAT_OBJ) != 0 {
                    chk_off.set(m, chk_paths.len());
                    let no = (r >> 1 & NAT_PIECES_MAX) as u32 + 1;
                    for k in 0..no {
                        chk_paths.push(nat_obj_path(root, &p.modules[m].path, true, k));
                    }
                }
            }
        }
        if chk_paths.len() < 32 || !bfs::stat_exists(&chk_paths, &mut chk_ok) {
            chk_ok.clear();
        }
    }
    for m in 0..n {
        if !*unit.at(m) {
            continue;
        }
        let text = replace(asm_text.index_mut(m), String::new());
        if text.len() != 0 {
            texts.set(2 * m, text);
        }
        if conly[m] != 0 {
            whys.index_mut(2 * m).push_string(l.conly_why.at(conly[m] as usize - 1));
            continue;
        }
        for part in 2 * m..2 * m + 2 {
            if part == 2 * m && hit.len() != 0 && hit[m] {
                let r = *rec.get(&p.modules[m].path).unwrap();
                if (r & NAT_OBJ) != 0 {
                    let no = (r >> 1 & NAT_PIECES_MAX) as u32 + 1;
                    if chk_ok.len() != 0 {
                        let base_chk = chk_off[m];
                        for k in 0..no {
                            if !chk_ok[base_chk + k as usize] {
                                whys.index_mut(part).push_str("its cached emission has no native object");
                                break;
                            }
                        }
                    } else {
                        for k in 0..no {
                            if fs::stat(nat_obj_path(root, &p.modules[m].path, true, k).as_str()).is_err() {
                                whys.index_mut(part).push_str("its cached emission has no native object");
                                break;
                            }
                        }
                    }
                    olds.set(m, no);
                }
                done.set(part, true);
                continue;
            }
            if funcs.at(part).len() + datas.at(part).len() + texts.at(part).len() == 0 {
                done.set(part, true);
                continue;
            }
            nat_pieces(&l.pkg, funcs.at(part), datas.at(part), &mut tf, &mut td);
            for k in 0..tf.len() {
                ppart.push(part as u32);
                pnum.push(k as u32);
                pfs.push(replace(tf.index_mut(k), Vector::<u32>::new()));
                pds.push(replace(td.index_mut(k), Vector::<u32>::new()));
            }
        }
    }
    let np = ppart.len();
    let mut bytes = Vector::<Vector<u8>>::new();
    bytes.resize_default(np);
    let mut pwhys = Vector::<String>::new();
    pwhys.resize_default(np);
    let mut oks = Vector::<bool>::new();
    oks.resize_default(np);
    let mut pkeys = Vector::<u128>::new();
    pkeys.resize_default(np);
    let mut reuse = Vector::<u8>::new();
    reuse.resize_default(np);
    let mut want = Vector::<u128>::with_capacity(np);
    let mut want_h = Vector::<u64>::with_capacity(np);
    let mut paths = Vector::<String>::with_capacity(np);
    let mut chash = Vector::<u64>::new();
    chash.resize_default(np);
    for q in 0..np {
        let part = ppart[q] as usize;
        let op = nat_obj_path(root, &p.modules[part / 2].path, part % 2 == 0, pnum[q]);
        switch keys.get(&op) {
            Some(e) => {
                want.push(e.key);
                want_h.push(e.hash);
            },
            None => {
                want.push(0);
                want_h.push(0);
            },
        }
        paths.push(op);
    }
    let use_ipra = (!p.lib_build || p.lib_exports_c) && p.opt >= 2 && nat::supports_ipra(p.build_target, p.arch) && np != 0;
    let base = nat_cg_base(p, &l.pkg, use_ipra);
    let shared_odir = if p.obj_dir.len() != 0 && stdlib::getenv("SC_NO_CACHE") == null && stdlib::getenv(
        "SC_NO_EMIT_CACHE",
    ) == null {
        p.obj_dir.clone()
    } else {
        String::new()
    };
    if shared_odir.len() != 0 {
        mkdir_p(&shared_odir);
    }
    let none = String::new();
    let ipra_path = build_out_path(root, NAT_IPRA, "");
    let mut ipra_prev = Map::<String, (u64, String)>::new();
    if use_ipra {
        if tuc_on {
            ipra_prev = nat_ipra_read(&ipra_path);
        }
        let ns = l.pkg.syms.len();
        let scc_src = &p.idx().scc_of;
        let mut mod_scc = Vector::<u32>::with_capacity(n);
        for mi in 0..n {
            let ms = if mi < scc_src.len() {
                scc_src[mi]
            } else {
                0
            };
            mod_scc.push(ms);
        }
        l.pkg.ipra_owner.truncate(0);
        l.pkg.ipra_owner.reserve(ns);
        l.pkg.ipra_clob.truncate(0);
        l.pkg.ipra_clob.reserve(ns);
        for _ in 0..ns {
            l.pkg.ipra_owner.push(lir_ir::NONE);
            l.pkg.ipra_clob.push(~0u64);
        }
        let have_prev = ipra_prev.len() != 0;
        for q in 0..np {
            let fs = pfs.at(q);
            let mut all_saved = want[q] != 0 && have_prev;
            for i in 0..fs.len() {
                let s = fs[i] as usize;
                l.pkg.ipra_owner.set(s, q as u32);
                if all_saved && l.pkg.syms[s].pkg_internal {
                    let sname = String::from_str(l.pkg.spell(l.pkg.syms[s].name));
                    if let Some(m) = ipra_prev.get(&sname) {
                        l.pkg.ipra_clob.set(s, m.0);
                    } else {
                        all_saved = false;
                    }
                }
            }
            if !all_saved && want[q] != 0 {
                for i in 0..fs.len() {
                    l.pkg.ipra_clob.set(fs[i] as usize, ~0u64);
                }
                want.set(q, 0);
            }
        }
        let mut padj_at = Vector::<u32>::with_capacity(np + 1);
        let mut padj = Vector::<u32>::new();
        let mut pseen = Set::<u64>::new();
        for q in 0..np {
            padj_at.push(padj.len() as u32);
            let qpt = ppart[q];
            let fs = pfs.at(q);
            for i in 0..fs.len() {
                let d = l.pkg.syms[fs[i] as usize].def;
                if d == lir_ir::NONE {
                    continue;
                }
                let b = &l.pkg.bodies[d as usize];
                for j in 0..b.insts.len() {
                    let it = b.insts[j];
                    if it.op != lir_ir::O_CALL {
                        continue;
                    }
                    let ow = l.pkg.ipra_owner[b.syms[it.a as usize] as usize];
                    if ow == lir_ir::NONE || ow == q as u32 {
                        continue;
                    }
                    if ppart[ow as usize] == qpt {
                        let e = q as u64 << 32 | ow as u64;
                        if !pseen.contains(&e) {
                            pseen.insert(e);
                            padj.push(ow);
                        }
                    }
                }
            }
        }
        padj_at.push(padj.len() as u32);
        let mut tidx = Vector::<u32>::with_capacity(np);
        tidx.resize_default(np);
        let mut tlow = Vector::<u32>::with_capacity(np);
        tlow.resize_default(np);
        let mut on_stk = Vector::<bool>::with_capacity(np);
        on_stk.resize_default(np);
        let mut sub_scc = Vector::<u32>::with_capacity(np);
        sub_scc.resize_default(np);
        let mut scc_cnt = Vector::<u32>::with_capacity(2 * n + 1);
        scc_cnt.resize_default(2 * n + 1);
        let mut tar_stk = Vector::<u32>::new();
        let mut dfs_n = Vector::<u32>::new();
        let mut dfs_e = Vector::<u32>::new();
        let mut timer: u32 = 0;
        for root in 0..np {
            if tidx[root] != 0 {
                continue;
            }
            timer += 1;
            tidx.set(root, timer);
            tlow.set(root, timer);
            on_stk.set(root, true);
            tar_stk.push(root as u32);
            dfs_n.push(root as u32);
            dfs_e.push(padj_at[root]);
            for _ in 0..2 * np + padj.len() + 1 {
                let sl = dfs_n.len();
                if sl == 0 {
                    break;
                }
                let u = dfs_n[sl - 1] as usize;
                let ei = dfs_e[sl - 1];
                if ei < padj_at[u + 1] {
                    dfs_e.set(sl - 1, ei + 1);
                    let v = padj[ei as usize] as usize;
                    if tidx[v] == 0 {
                        timer += 1;
                        tidx.set(v, timer);
                        tlow.set(v, timer);
                        on_stk.set(v, true);
                        tar_stk.push(v as u32);
                        dfs_n.push(v as u32);
                        dfs_e.push(padj_at[v]);
                    } else if on_stk[v] && tidx[v] < tlow[u] {
                        tlow.set(u, tidx[v]);
                    }
                } else {
                    let _ = dfs_n.pop();
                    let _ = dfs_e.pop();
                    if dfs_n.len() != 0 {
                        let par = dfs_n[dfs_n.len() - 1] as usize;
                        if tlow[u] < tlow[par] {
                            tlow.set(par, tlow[u]);
                        }
                    }
                    if tlow[u] == tidx[u] {
                        let pt = ppart[u] as usize;
                        let sid = scc_cnt[pt];
                        if sid < 0xFFFD {
                            scc_cnt.set(pt, sid + 1);
                        }
                        for _ in 0..np + 1 {
                            let w = tar_stk.pop().unwrap() as usize;
                            on_stk.set(w, false);
                            sub_scc.set(w, sid);
                            if w == u {
                                break;
                            }
                        }
                    }
                }
            }
        }
        l.pkg.ipra_scc.truncate(0);
        l.pkg.ipra_scc.reserve(n + np + 1);
        for mi in 0..n {
            l.pkg.ipra_scc.push(mod_scc[mi] << 16 | 0xFFFFu32);
        }
        for q in 0..np {
            let ms = mod_scc[(ppart[q] / 2) as usize];
            l.pkg.ipra_scc.push(ms << 16 | sub_scc[q] + 1);
        }
        l.pkg.ipra_scc.push(n as u32);
        if have_prev {
            let mut mod_by_path = Map::<String, u32>::new();
            for mi in 0..n {
                mod_by_path.insert(p.modules[mi].path.clone(), mi as u32);
            }
            for s in 0..ns {
                if l.pkg.ipra_owner[s] != lir_ir::NONE || l.pkg.syms[s].kind != lir_ir::SK_FUNC {
                    continue;
                }
                let sname = String::from_str(l.pkg.spell(l.pkg.syms[s].name));
                if let Some(m) = ipra_prev.get(&sname) {
                    l.pkg.ipra_clob.set(s, m.0);
                    if l.pkg.syms[s].unit == lir_ir::NONE && m.1.len() != 0 {
                        if let Some(mi) = mod_by_path.get(&m.1) {
                            l.pkg.syms.index_mut(s).unit = *mi;
                        }
                    }
                }
            }
        }
        let mut std_piece = Vector::<bool>::with_capacity(np);
        for q in 0..np {
            let mi = (ppart[q] / 2) as usize;
            std_piece.push(p.in_std(mi) || in_std_tree(p, mi));
        }
        let (gp_pool, fp_pool, min_free_gp) = nat::ipra_avoid_pool(p.build_target, p.arch);
        rgraph::compute(&mut l.pkg, gp_pool, fp_pool, min_free_gp, &std_piece, p.jobs);
    }
    let pk = (&l.pkg) as *const lir_ir::Package;
    let ipra_ptr: *mut u64 = if use_ipra {
        l.pkg.ipra_clob.as_mut_ptr()
    } else {
        null
    };
    let ipra_len = l.pkg.ipra_clob.len();
    let nw_nat = p.jobs.max(1) as usize;
    let mut nat_slots = Vector::<Option<nat::ObjScratch>>::with_capacity(nw_nat);
    for _ in 0..nw_nat {
        nat_slots.push(Option::<nat::ObjScratch>::None);
    }
    let syms = NatSyms { slots: UnsafeCell::<Vector<Option<nat::ObjScratch>>>::new(nat_slots) };
    let mut pcost = Vector::<u64>::with_capacity(np);
    for q in 0..np {
        let fs = pfs.at(q);
        let mut ic: u64 = 0;
        for i in 0..fs.len() {
            let d = l.pkg.syms[fs[i] as usize].def;
            if d != lir_ir::NONE {
                ic += l.pkg.bodies[d as usize].insts.len() as u64;
            }
        }
        pcost.push(ic + fs.len() as u64 + pds.at(q).len() as u64 + 1);
    }
    if use_ipra {
        let mut tasks = Vector::<NatTask>::with_capacity(np);
        for q in 0..np {
            let text: *const String = if pnum[q] == 0 {
                texts.at(ppart[q] as usize)
            } else {
                &none
            };
            let my_scc = l.pkg.ipra_scc[n + q];
            tasks.push(
                NatTask {
                    pk: pk,
                    os: p.build_target,
                    isa: p.arch,
                    fs: pfs.at(q),
                    ds: pds.at(q),
                    text: text,
                    bytes: bytes.index_mut(q),
                    why: pwhys.index_mut(q),
                    ok: oks.index_mut(q),
                    base: base,
                    key: pkeys.index_mut(q),
                    want: want[q],
                    want_h: want_h[q],
                    path: paths.at(q),
                    chash: chash.index_mut(q),
                    reuse: reuse.index_mut(q),
                    obj_dir: &shared_odir,
                    share_obj: shared_odir.len() != 0,
                    ipra_ptr: ipra_ptr,
                    ipra_len: ipra_len,
                    piece: q as u32,
                    my_scc: my_scc,
                    my_part: ppart[q],
                },
            );
        }
        let mut sk = Vector::<u128>::with_capacity(np);
        for q in 0..np {
            let sc = l.pkg.ipra_scc[n + q] as u128;
            let sz = (0xFFFFFFFFu64 - pcost[q].min(0xFFFFFFFFu64)) as u128;
            sk.push(sc << 64 | sz << 32 | q as u64);
        }
        sk.sort();
        let mut order = Vector::<u32>::with_capacity(np);
        for i in 0..np {
            order.push((sk[i] & 0xFFFFFFFF) as u32);
        }
        let mut edges = Vector::<u64>::new();
        let mut seen_e = Set::<u64>::new();
        for q in 0..np {
            let qscc = l.pkg.ipra_scc[n + q];
            let fs = pfs.at(q);
            for i in 0..fs.len() {
                let d = l.pkg.syms[fs[i] as usize].def;
                if d == lir_ir::NONE {
                    continue;
                }
                let b = &l.pkg.bodies[d as usize];
                for j in 0..b.syms.len() {
                    let cs = b.syms[j] as usize;
                    let ow = l.pkg.ipra_owner[cs];
                    if ow == lir_ir::NONE || ow == q as u32 {
                        continue;
                    }
                    let oscc = l.pkg.ipra_scc[n + ow as usize];
                    let omod = oscc >> 16;
                    let qmod = qscc >> 16;
                    if omod < qmod || omod == qmod && ppart[ow as usize] == ppart[q] && oscc < qscc {
                        let e = ow as u64 << 32 | q as u64;
                        if !seen_e.contains(&e) {
                            seen_e.insert(e);
                            edges.push(e);
                        }
                    }
                }
            }
            let ds = pds.at(q);
            for i in 0..ds.len() {
                let d = l.pkg.syms[ds[i] as usize].def;
                if d == lir_ir::NONE {
                    continue;
                }
                let dd = l.pkg.data[d as usize];
                for r in dd.relocs..dd.relocs + dd.nrelocs {
                    let cs = l.pkg.relocs[r as usize].sym as usize;
                    let ow = l.pkg.ipra_owner[cs];
                    if ow == lir_ir::NONE || ow == q as u32 {
                        continue;
                    }
                    let oscc = l.pkg.ipra_scc[n + ow as usize];
                    let omod = oscc >> 16;
                    let qmod = qscc >> 16;
                    if omod < qmod || omod == qmod && ppart[ow as usize] == ppart[q] && oscc < qscc {
                        let e = ow as u64 << 32 | q as u64;
                        if !seen_e.contains(&e) {
                            seen_e.insert(e);
                            edges.push(e);
                        }
                    }
                }
            }
        }
        let mut g = sch::Jobs::from_edges(np, &edges, order);
        for q in 0..np {
            g.cost.set(q, pcost[q]);
        }
        g.sort_cost = true;
        let mut ctx = NatJobCtx { tasks: tasks.as_ptr(), syms: &syms };
        sch::run_jobs_workers(&mut g, p.jobs, nat_job_w, &mut ctx, null);
        if tuc_on {
            nat_ipra_write(&ipra_path, &ipra_prev, &l.pkg, &p.modules);
        }
    } else if np != 0 {
        let mut tasks = Vector::<NatTask>::with_capacity(np);
        for q in 0..np {
            let text: *const String = if pnum[q] == 0 {
                texts.at(ppart[q] as usize)
            } else {
                &none
            };
            tasks.push(
                NatTask {
                    pk: pk,
                    os: p.build_target,
                    isa: p.arch,
                    fs: pfs.at(q),
                    ds: pds.at(q),
                    text: text,
                    bytes: bytes.index_mut(q),
                    why: pwhys.index_mut(q),
                    ok: oks.index_mut(q),
                    base: base,
                    key: pkeys.index_mut(q),
                    want: want[q],
                    want_h: want_h[q],
                    path: paths.at(q),
                    chash: chash.index_mut(q),
                    reuse: reuse.index_mut(q),
                    obj_dir: &shared_odir,
                    share_obj: shared_odir.len() != 0,
                    ipra_ptr: null,
                    ipra_len: 0,
                    piece: lir_ir::NONE,
                    my_scc: 0,
                    my_part: lir_ir::NONE,
                },
            );
        }
        let mut g = sch::Jobs::independent(np);
        for q in 0..np {
            g.cost.set(q, pcost[q]);
        }
        g.sort_cost = true;
        let mut ctx = NatJobCtx { tasks: tasks.as_ptr(), syms: &syms };
        sch::run_jobs_workers(&mut g, p.jobs, nat_job_w, &mut ctx, null);
    }
    let mut first = Vector::<u32>::with_capacity(2 * n);
    for _ in 0..2 * n {
        first.push(lir_ir::NONE);
    }
    for q in 0..np {
        let part = ppart[q] as usize;
        if first[part] == lir_ir::NONE {
            first.set(part, q as u32);
        }
        if !oks[q] && whys.at(part).len() == 0 {
            whys.set(part, replace(pwhys.index_mut(q), String::new()));
        }
    }
    let mut nc: u64 = 0;
    let mut nn: u64 = 0;
    let mut nr: u64 = 0;
    let mut ok = true;
    for m in 0..n {
        if !*unit.at(m) {
            continue;
        }
        let mut good = whys.at(2 * m).len() == 0 && whys.at(2 * m + 1).len() == 0;
        for part in 2 * m..2 * m + 2 {
            if !done[part] && first[part] == lir_ir::NONE {
                good = false;
            }
        }
        if good {
            isnat.set(m, true);
            nn += 1;
            for k in 0..olds[m] {
                let op = nat_obj_path(root, &p.modules[m].path, true, k);
                let (key, ch) = switch keys.get(&op) {
                    Some(e) => (e.key, e.hash),
                    None => (0u128, 0u64),
                };
                objs.push(
                    NatObj {
                        m: m as ModuleId,
                        own: true,
                        piece: k,
                        bytes: Vector::<u8>::new(),
                        old: true,
                        key: key,
                        chash: ch,
                    },
                );
            }
            for part in 2 * m..2 * m + 2 {
                if first[part] == lir_ir::NONE {
                    continue;
                }
                let mut q = first[part] as usize;
                while q < np && ppart[q] as usize == part {
                    if reuse[q] != 0 {
                        nr += 1;
                        let b = replace(bytes.index_mut(q), Vector::<u8>::new());
                        objs.push(
                            NatObj {
                                m: m as ModuleId,
                                own: part == 2 * m,
                                piece: pnum[q],
                                bytes: b,
                                old: reuse[q] == 1,
                                key: pkeys[q],
                                chash: chash[q],
                            },
                        );
                    } else if bytes.at(q).len() != 0 {
                        let b = replace(bytes.index_mut(q), Vector::<u8>::new());
                        objs.push(
                            NatObj {
                                m: m as ModuleId,
                                own: part == 2 * m,
                                piece: pnum[q],
                                bytes: b,
                                old: false,
                                key: pkeys[q],
                                chash: chash[q],
                            },
                        );
                    }
                    q += 1;
                }
            }
            if stats {
                eprint(
                    "native: {} {}\n",
                    p.modules[m].path.as_str(),
                    if hit.len() != 0 && hit[m] {
                        "replayed"
                    } else {
                        "native"
                    },
                );
            }
            continue;
        }
        nc += 1;
        ok = false;
        let w = if whys.at(2 * m).len() != 0 {
            whys.at(2 * m).as_str()
        } else {
            whys.at(2 * m + 1).as_str()
        };
        eprint("error: module '{}' does not compile: {}\n", p.modules[m].path.as_str(), w);
    }
    if stats {
        eprint(
            "native: {} modules compiled, {} refused, {} objects, {} of them reused, {} ms\n",
            nn + ws_replayed_mods,
            nc,
            np as u64 + ws_reused_objs,
            nr + ws_reused_objs,
            ticks_ms() - t0,
        );
    }
    return ok;
}

fn cemit_main_wrapper(out: &mut String, argv: bool, shut: u32) {
    if (shut & 1) != 0 {
        out.push_str("void __sc_parallel_io_auto_shutdown(void);\n");
    }
    if (shut & 2) != 0 {
        out.push_str("void __sc_parallel_blocking_auto_shutdown(void);\n");
    }
    if (shut & 4) != 0 {
        out.push_str("void __sc_parallel_runtime_auto_shutdown(void);\n");
    }
    if !argv {
        if shut == 0 {
            out.push_str("int main(int argc, char **argv) { (void)argc; (void)argv; return __sc_user_main(); }\n");
            return;
        }
        out.push_str("int main(int argc, char **argv) { (void)argc; (void)argv; int __r = __sc_user_main(); ");
    } else {
        out.push_str(
            "static Vector__str __sc_argv_to_vector(int argc, char **argv) {\n  Vector__str out = (Vector__str){0};\n  if (argc > 0) {\n    out.ptr = (str *)Global__alloc((Global *)&__sc_zst_1, sizeof(str) * (size_t)argc, _Alignof(str));\n    out.len = (size_t)argc;\n    out.cap = (size_t)argc;\n    for (int i = 0; i < argc; i++) { out.ptr[i] = str__from_cstr(argv[i]); }\n  }\n  return out;\n}\n",
        );
        if shut == 0 {
            out.push_str(
                "int main(int argc, char **argv) { return __sc_user_main(__sc_argv_to_vector(argc, argv)); }\n",
            );
            return;
        }
        out.push_str("int main(int argc, char **argv) { int __r = __sc_user_main(__sc_argv_to_vector(argc, argv)); ");
    }
    if (shut & 1) != 0 {
        out.push_str("__sc_parallel_io_auto_shutdown(); ");
    }
    if (shut & 2) != 0 {
        out.push_str("__sc_parallel_blocking_auto_shutdown(); ");
    }
    if (shut & 4) != 0 {
        out.push_str("__sc_parallel_runtime_auto_shutdown(); ");
    }
    out.push_str("return __r; }\n");
}

// Contiguous slice `[lo, hi)` of declarations within module `m` scheduled as one borrowck/const-eval unit.
struct BcJob {
    pub(package) m: u32,
    pub(package) lo: u32,
    pub(package) hi: u32,
}

// Per-worker borrow-checker workspace caching ownership/drop/variance queries and lowering kept Core IR bodies.
struct BcSlot {
    pub(package) ow: bfx::Owner,
    pub(package) ctx: bfi::BorrowCtx,
    pub(package) type_free_memo: Vector<u64>,
    pub(package) carries_borrow_memo: Vector<u64>,
    pub(package) free_ext_memo: Map<u64, u64>,
    pub(package) free_derive_memo: Map<u64, u64>,
    pub(package) carries_memo: Map<u64, u8>,
    pub(package) variance_of: Map<u64, u64>,
    pub(package) bodies: Vector<irl::Lowerer>,
    pub(package) keep: irl::Keep,
    pub(package) e0507_used: Vector<u64>,
}

unsafe extend BcSlot as Send {}

// Shared driver state for parallel borrow checking and Core IR lowering across `BcJob` slices.
// `mod_left` tracks remaining jobs per module so bodies can be released as soon as a module finishes.
struct BcStage {
    pub(package) p: *mut loader::Package,
    pub(package) jobs: *const Vector<BcJob>,
    pub(package) outs: *mut Option<Box<diag::Errors>>,
    pub(package) slots: *const UnsafeCell<Vector<Option<BcSlot>>>,
    pub(package) mod_left: *mut u32,
    pub(package) master: *mut irl::Keep,
    pub(package) nbodies: *const usize,
    pub(package) validate: bool,
    pub(package) stream_release: bool,
    pub(package) memos: *const bfx::SharedMemos,
}

fn bc_slot_new(p: *const loader::Package) BcSlot {
    let mut s = BcSlot { ow: bfx::Owner::new(p), ctx: bfi::BorrowCtx::new(), keep: irl::Keep::new() };
    s.ctx.st = bc_stats_new();
    return s;
}

fn bc_job_w(ctx: *mut void, j: u32, wid: usize) {
    let st = unsafe &*(ctx as *const BcStage);
    let p = unsafe &mut *st.p;
    let job = *(unsafe &*st.jobs).at(j as usize);
    let m = job.m as usize;
    let pkg = st.p;
    prt::preempt_mask_enter();
    let slot_cell = unsafe &mut *((*(*st.slots).get()).as_mut_ptr() + wid);
    let mut slot = replace(slot_cell, Option::<BcSlot>::None).unwrap_or(bc_slot_new(st.p));
    let ts = slot.ctx.st.pr.start();
    let mut keep = replace(&mut slot.keep, irl::Keep::new());
    keep.clear();
    {
        let mm = &p.modules[m];
        let mut tck = tc::TypeChecker::new(unsafe &mut *mm.ast.get(), &mm.source, pkg);
        tck.type_free_memo = replace(&mut slot.type_free_memo, Vector::<u64>::new());
        tck.carries_borrow_memo = replace(&mut slot.carries_borrow_memo, Vector::<u64>::new());
        tck.free_ext_memo = replace(&mut slot.free_ext_memo, Map::<u64, u64>::new());
        tck.free_derive_memo = replace(&mut slot.free_derive_memo, Map::<u64, u64>::new());
        tck.carries_memo = replace(&mut slot.carries_memo, Map::<u64, u8>::new());
        tck.variance_of = replace(&mut slot.variance_of, Map::<u64, u64>::new());
        tck.bc_e0507_used = replace(&mut slot.e0507_used, Vector::<u64>::new());
        if st.master != null {
            slot.ctx.keep = if p.jobs == 1 {
                st.master
            } else {
                let chunk_n = (job.hi - job.lo) as usize;
                let res_n = (unsafe st.nbodies[m]).min(chunk_n * 2 + 8);
                keep.reserve(res_n);
                &mut keep
            };
        }
        slot.ctx.validate = st.validate;
        slot.ow.shared = st.memos;
        let mut bodies = replace(&mut slot.bodies, Vector::<irl::Lowerer>::new());
        bodies.truncate(0);
        slot.ctx.st.pr.stop(bfi::BP_SETUP, ts);
        for k in job.lo as usize..job.hi as usize {
            let it = p.sched.by_node[k] as usize;
            let meta = *p.idx().items.at(it);
            if meta.owner != loader::ITEM_NONE && p.idx().items.at(meta.owner as usize).kind != loader::ItemKind::IK_EXTEND as u8 {
                continue;
            }
            let kd = meta.kind;
            if kd == loader::ItemKind::IK_EXTEND as u8 {
                tck.bc_check_assoc_lifetimes(meta.node);
                *unsafe &mut *(st.outs + it) = take_errs(&mut tck.errors);
                continue;
            }
            if kd != loader::ItemKind::IK_FUNCTION as u8 && kd != loader::ItemKind::IK_METHOD as u8 && kd != loader::ItemKind::IK_STRUCT as u8 && kd != loader::ItemKind::IK_ENUM as u8 && !bc_iface_item(
                p,
                &meta,
            ) {
                continue;
            }
            tck.bc_item(meta.node, &mut slot.ow, &mut slot.ctx, &mut bodies);
            *unsafe &mut *(st.outs + it) = take_errs(&mut tck.errors);
        }
        slot.type_free_memo = replace(&mut tck.type_free_memo, Vector::<u64>::new());
        slot.carries_borrow_memo = replace(&mut tck.carries_borrow_memo, Vector::<u64>::new());
        slot.free_ext_memo = replace(&mut tck.free_ext_memo, Map::<u64, u64>::new());
        slot.free_derive_memo = replace(&mut tck.free_derive_memo, Map::<u64, u64>::new());
        slot.carries_memo = replace(&mut tck.carries_memo, Map::<u64, u8>::new());
        slot.variance_of = replace(&mut tck.variance_of, Map::<u64, u64>::new());
        slot.e0507_used = replace(&mut tck.bc_e0507_used, Vector::<u64>::new());
        slot.bodies = bodies;
    }
    slot.ctx.keep = null;
    let ce = p.cir as *mut iri::Interp;
    if st.master != null && p.jobs != 1 {
        let tk = slot.ctx.st.pr.start();
        if ce != null {
            unsafe (*ce).eng_lock();
        }
        unsafe (&mut *st.master).absorb(&mut keep);
        if ce != null {
            unsafe (*ce).eng_unlock();
        }
        slot.ctx.st.pr.stop(bfi::BP_KEEP, tk);
    }
    keep.clear();
    slot.keep = keep;
    *slot_cell = Some(slot);
    prt::preempt_mask_exit();
    if unsafe atomic::sub_u32(st.mod_left + m, 1, 3) != 1 {
        return;
    }
    p.set_module_states(m, loader::IS_IR_READY);
    let _ = replace(&mut p.modules[m].ast.get_mut().last_use, Vector::<NodeId>::new());
    if st.stream_release && !p.in_std(m) && p.module_can_release_early(m) {
        p.modules[m].ast.get_mut().release_bodies();
    }
}

const BC_CHUNK: u32 = 64;

fn bc_jobs(p: &loader::Package, out: &mut Vector<BcJob>) {
    let split = p.jobs != 1;
    for m in 0..p.modules.len() {
        if !p.modules.at(m).has_ast || p.bc_lazy(m) {
            continue;
        }
        let lo0 = p.idx().mod_items[m];
        let hi0 = p.idx().mod_items[m + 1];
        if !split || hi0 - lo0 <= BC_CHUNK + BC_CHUNK / 2 {
            out.push(BcJob { m: m as u32, lo: lo0, hi: hi0 });
            continue;
        }
        let mut lo = lo0;
        while lo < hi0 {
            let hi = (lo + BC_CHUNK).min(hi0);
            out.push(BcJob { m: m as u32, lo: lo, hi: hi });
            lo = hi;
        }
    }
}

// Compute the transitive closure of reachable `std` items referenced from project code (including
// `free` methods and interface conformances) so borrowck lowers only live `std` bodies.
fn bc_std_closure(p: &mut loader::Package, st: &BcStage, testing: bool) {
    let n = p.modules.len();
    let nitems = p.idx().items.len();
    let mut queued = Vector::<bool>::new();
    queued.resize_default(nitems);
    let mut round = Vector::<u32>::new();
    let mut conf_ix = Map::<u64, u64>::new();
    let mut confs = Vector::<Vector<u32>>::new();
    let prove_on = (p.cg & bman::CG_NO_PROVE) == 0;
    let free_key = fnv_cont(FNV_BASIS, "free");
    let mut mod_touched = Vector::<bool>::new();
    mod_touched.resize_default(n);
    let mut mod_frees = Vector::<Vector<u32>>::with_capacity(n);
    let mut mod_specs = Vector::<Vector<u32>>::with_capacity(n);
    for _m in 0..n {
        mod_frees.push(Vector::<u32>::new());
        mod_specs.push(Vector::<u32>::new());
    }
    let mut iface_ix = Map::<u64, u64>::new();
    let mut iface_specs = Vector::<Vector<u32>>::new();
    for m in 0..n {
        if !p.modules.at(m).has_ast || !p.bc_lazy(m) {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        for k in p.idx().mod_items[m]..p.idx().mod_items[m + 1] {
            let it = *p.idx().items.at(k as usize);
            if !bc_body_item(p, &it) {
                continue;
            }
            if reach_root(p, a, m as ModuleId, it.node, testing, false) {
                bc_queue(&mut queued, &mut round, k);
            }
            if it.owner != loader::ITEM_NONE && p.idx().items.at(it.owner as usize).kind == loader::ItemKind::IK_EXTEND as u8 && a.ext(
                p.idx().items.at(it.owner as usize).node,
            ).extend_def.interface_type != NODE_NONE {
                let key = fn_name_key(p, m as ModuleId, it.node);
                if !conf_ix.contains_key(&key) {
                    conf_ix.insert(key, confs.len() as u64);
                    confs.push(Vector::<u32>::new());
                }
                confs.index_mut((*conf_ix.get(&key).unwrap()) as usize).push(k);
                let ext_node = p.idx().items.at(it.owner as usize).node;
                if key == free_key {
                    mod_frees.index_mut(m).push(k);
                    let tdef = a.resolution_def(a.ext(ext_node).extend_def.target_type);
                    if tdef.node != NODE_NONE && tdef.module as usize < n && tdef.module as usize != m {
                        mod_frees.index_mut(tdef.module as usize).push(k);
                    }
                }
                if prove_on && a.at_const(it.node).kind == NodeKind::NODE_FUNCTION && a.ext(it.node).function.is_spec() {
                    mod_specs.index_mut(m).push(k);
                    let idef = a.resolution_def(a.ext(ext_node).extend_def.interface_type);
                    if idef.node != NODE_NONE {
                        let ik = idef.module as u64 << 32 | idef.node as u64;
                        if !iface_ix.contains_key(&ik) {
                            iface_ix.insert(ik, iface_specs.len() as u64);
                            iface_specs.push(Vector::<u32>::new());
                        }
                        iface_specs.index_mut((*iface_ix.get(&ik).unwrap()) as usize).push(k);
                    }
                }
            }
        }
        if prove_on {
            for c in 0..a.contracts.len() {
                let r = *a.contracts.at(c);
                if r.kind != CT_TYPE_INVARIANT || r.binder == NODE_NONE {
                    continue;
                }
                let it = p.item_of(m as ModuleId, r.binder);
                if it != loader::ITEM_NONE && bc_body_item(p, p.idx().items.at(it as usize)) {
                    mod_specs.index_mut(m).push(it);
                }
            }
        }
    }
    let kp = unsafe &mut *st.master;
    let slot_cell = unsafe &mut *(*(*st.slots).get()).as_mut_ptr();
    let mut slot = replace(slot_cell, Option::<BcSlot>::None).unwrap_or(bc_slot_new(st.p));
    slot.ctx.keep = st.master;
    slot.ctx.validate = st.validate;
    slot.ow.shared = st.memos;
    let mut bodies = replace(&mut slot.bodies, Vector::<irl::Lowerer>::new());
    bodies.truncate(0);
    let mut scanned: usize = 0;
    let mut bt = BcTouch {
        p: st.p,
        dropped: false,
        seen_ty: Set::<u64>::new(),
        seen_decl: Set::<u64>::new(),
        mod_touched: mod_touched,
        mod_frees: mod_frees,
        mod_specs: mod_specs,
        queued: queued,
        round: round,
    };
    loop {
        for i in scanned..kp.kept.len() {
            let b = &kp.kept.at(i).body;
            if b.module as usize < n && p.bc_lazy(b.module as usize) {
                bt.touch_mod(b.module as usize);
            }
            let rt = refines_target_of(p, b.owner);
            if rt.node != NODE_NONE && rt.module as usize < n && p.bc_lazy(rt.module as usize) {
                let rit = p.item_of(rt.module, rt.node);
                if rit != loader::ITEM_NONE && bc_body_item(p, p.idx().items.at(rit as usize)) {
                    bc_queue(&mut bt.queued, &mut bt.round, rit);
                }
            }
            for l in 0..b.locals_len() {
                bt.touch_ty(b.module, b.local(l as u32).ty, 0);
            }
            for k in 0..b.blocks_len() {
                let t = &b.block(k as u32).term;
                if t.kind == irc::TM_DROP && !bt.dropped {
                    bt.dropped = true;
                    for tm in 0..n {
                        if bt.mod_touched[tm] {
                            let v = bt.mod_frees.at(tm);
                            for j in 0..v.len() {
                                bc_queue(&mut bt.queued, &mut bt.round, v[j]);
                            }
                        }
                    }
                }
                if t.kind != irc::TM_CALL || t.callee.node == NODE_NONE || t.callee.module as usize >= n {
                    continue;
                }
                let it = p.item_of(t.callee.module, t.callee.node);
                if it != loader::ITEM_NONE {
                    if p.bc_lazy(t.callee.module as usize) && bc_body_item(p, p.idx().items.at(it as usize)) {
                        bc_queue(&mut bt.queued, &mut bt.round, it);
                    }
                } else if p.module_ast_const(t.callee.module).at_const(t.callee.node).kind == NodeKind::NODE_FUNCTION {
                    let ic = p.module_ast_const(t.callee.module).container_of(t.callee.node);
                    let ii = if ic == NODE_NONE {
                        loader::ITEM_NONE
                    } else {
                        p.item_of(t.callee.module, ic)
                    };
                    if ii != loader::ITEM_NONE && p.bc_lazy(t.callee.module as usize) && bc_iface_item(
                        p,
                        p.idx().items.at(ii as usize),
                    ) {
                        bc_queue(&mut bt.queued, &mut bt.round, ii);
                    }
                    if let Some(x) = conf_ix.get(&fn_name_key(p, t.callee.module, t.callee.node)) {
                        let v = confs.at((*x) as usize);
                        for j in 0..v.len() {
                            bc_queue(&mut bt.queued, &mut bt.round, v[j]);
                        }
                    }
                    if prove_on && ic != NODE_NONE {
                        let ik = t.callee.module as u64 << 32 | ic as u64;
                        if let Some(x) = iface_ix.get(&ik) {
                            let v = iface_specs.at((*x) as usize);
                            for j in 0..v.len() {
                                bc_queue(&mut bt.queued, &mut bt.round, v[j]);
                            }
                        }
                    }
                }
            }
            for k in 0..b.consts_len() {
                let c = b.constant(k as u32);
                if c.kind != irc::CK_ITEM || c.item.node == NODE_NONE || c.item.module as usize >= n || !p.bc_lazy(
                    c.item.module as usize,
                ) {
                    continue;
                }
                let it = p.item_of(c.item.module, c.item.node);
                if it != loader::ITEM_NONE && bc_body_item(p, p.idx().items.at(it as usize)) {
                    bc_queue(&mut bt.queued, &mut bt.round, it);
                }
            }
        }
        scanned = kp.kept.len();
        if bt.round.len() == 0 {
            break;
        }
        bt.round.sort();
        let mut i: usize = 0;
        while i < bt.round.len() {
            let m = p.idx().items.at(bt.round[i] as usize).module as usize;
            let mm = &p.modules[m];
            let mut tck = tc::TypeChecker::new(unsafe &mut *mm.ast.get(), &mm.source, st.p);
            tck.type_free_memo = replace(&mut slot.type_free_memo, Vector::<u64>::new());
            tck.carries_borrow_memo = replace(&mut slot.carries_borrow_memo, Vector::<u64>::new());
            tck.free_ext_memo = replace(&mut slot.free_ext_memo, Map::<u64, u64>::new());
            tck.free_derive_memo = replace(&mut slot.free_derive_memo, Map::<u64, u64>::new());
            tck.carries_memo = replace(&mut slot.carries_memo, Map::<u64, u8>::new());
            tck.variance_of = replace(&mut slot.variance_of, Map::<u64, u64>::new());
            tck.bc_e0507_used = replace(&mut slot.e0507_used, Vector::<u64>::new());
            tck.type_free_memo.clear_copy();
            tck.carries_borrow_memo.clear_copy();
            tck.free_ext_memo.clear();
            tck.free_derive_memo.clear();
            tck.carries_memo.clear();
            tck.variance_of.clear();
            while i < bt.round.len() && p.idx().items.at(bt.round[i] as usize).module as usize == m {
                let it = bt.round[i] as usize;
                tck.bc_item(p.idx().items.at(it).node, &mut slot.ow, &mut slot.ctx, &mut bodies);
                *unsafe &mut *(st.outs + it) = take_errs(&mut tck.errors);
                i += 1;
            }
            slot.type_free_memo = replace(&mut tck.type_free_memo, Vector::<u64>::new());
            slot.carries_borrow_memo = replace(&mut tck.carries_borrow_memo, Vector::<u64>::new());
            slot.free_ext_memo = replace(&mut tck.free_ext_memo, Map::<u64, u64>::new());
            slot.free_derive_memo = replace(&mut tck.free_derive_memo, Map::<u64, u64>::new());
            slot.carries_memo = replace(&mut tck.carries_memo, Map::<u64, u8>::new());
            slot.variance_of = replace(&mut tck.variance_of, Map::<u64, u64>::new());
            slot.e0507_used = replace(&mut tck.bc_e0507_used, Vector::<u64>::new());
        }
        bt.round.truncate(0);
    }
    slot.bodies = bodies;
    slot.ctx.keep = null;
    *slot_cell = Some(slot);
}

fn fn_name_key(p: &loader::Package, m: ModuleId, node: NodeId) u64 {
    let a = p.module_ast_const(m);
    let s = a.at_const(a.ext_name(node)).as_data.name.text;
    return fnv_cont(FNV_BASIS, p.modules.at(m as usize).source.as_str().slice(s.start as usize, s.end as usize));
}

fn bc_queue(queued: &mut Vector<bool>, round: &mut Vector<u32>, it: u32) {
    if !queued[it as usize] {
        queued.set(it as usize, true);
        round.push(it);
    }
}

// Transitive reachability cursor used by `bc_std_closure` to mark touched `std` types, `free` impls, and specs.
struct BcTouch {
    p: *const loader::Package,
    dropped: bool,
    seen_ty: Set<u64>,
    seen_decl: Set<u64>,
    mod_touched: Vector<bool>,
    mod_frees: Vector<Vector<u32>>,
    mod_specs: Vector<Vector<u32>>,
    queued: Vector<bool>,
    round: Vector<u32>,
}

extend BcTouch {
    fn touch_mod(self: &mut Self, m: usize) {
        if m < self.mod_touched.len() && !self.mod_touched[m] {
            self.mod_touched.set(m, true);
            let v = self.mod_specs.at(m);
            for j in 0..v.len() {
                bc_queue(&mut self.queued, &mut self.round, v[j]);
            }
            if self.dropped {
                let f = self.mod_frees.at(m);
                for j in 0..f.len() {
                    bc_queue(&mut self.queued, &mut self.round, f[j]);
                }
            }
        }
    }

    fn touch_ty(self: &mut Self, m: ModuleId, ty: TypeId, depth: u32) {
        let p = unsafe &*self.p;
        if depth >= 16 || ty == TYPE_NONE || m as usize >= p.modules.len() || !p.modules.at(m as usize).has_ast {
            return;
        }
        let tk = m as u64 << 32 | ty as u64;
        if self.seen_ty.contains(&tk) {
            return;
        }
        let a = p.module_ast_const(m);
        if !a.type_valid(ty) {
            return;
        }
        if depth + 1 < 16 {
            self.seen_ty.insert(tk);
        }
        let y = *a.type_at(ty);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            self.touch_decl(y.module, y.as_data.decl, depth);
            return;
        }
        if y.kind == TypeKind::TYPE_INSTANCE || y.kind == TypeKind::TYPE_FUNCTION || y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_ASSOC {
            let r = y.rec();
            if r != NO_REC {
                let ins = *a.instance(r);
                if y.kind == TypeKind::TYPE_INSTANCE {
                    self.touch_decl(ins.module, ins.decl, depth);
                } else if y.kind == TypeKind::TYPE_ASSOC && ins.module as usize < p.modules.len() && p.bc_lazy(
                    ins.module as usize,
                ) {
                    self.touch_mod(ins.module as usize);
                }
                for i in 0..ins.n as usize {
                    self.touch_ty(m, ins.args[i], depth + 1);
                }
            }
            return;
        }
        if y.kind == TypeKind::TYPE_FIELD_PROJECTION {
            self.touch_ty(m, y.as_data.proj.owner, depth + 1);
            return;
        }
        if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_SLICE {
            self.touch_ty(m, y.as_data.elem, depth + 1);
        } else if y.kind == TypeKind::TYPE_ARRAY {
            self.touch_ty(m, y.as_data.arr.elem, depth + 1);
        }
    }

    fn touch_decl(self: &mut Self, dm: ModuleId, dn: NodeId, depth: u32) {
        let p = unsafe &*self.p;
        if dm as usize >= p.modules.len() || !p.modules.at(dm as usize).has_ast {
            return;
        }
        if p.bc_lazy(dm as usize) {
            self.touch_mod(dm as usize);
        }
        if dn == NODE_NONE || depth + 1 >= 16 {
            return;
        }
        let dk = dm as u64 << 32 | dn as u64;
        if self.seen_decl.contains(&dk) {
            return;
        }
        self.seen_decl.insert(dk);
        let da = p.module_ast_const(dm);
        let nk = da.at_const(dn).kind;
        if nk != NodeKind::NODE_STRUCT && nk != NodeKind::NODE_ENUM {
            return;
        }
        let ag = da.ext_agg(dn);
        let ms = ag.members;
        for i in 0..ms.len {
            let mid = da.list(ms)[i as usize];
            let mk = da.at_const(mid).kind;
            if mk == NodeKind::NODE_FIELD || ag.is_tuple {
                self.touch_ty(dm, da.member_ty(mid), depth + 1);
            } else if mk == NodeKind::NODE_VARIANT {
                let pl = da.at_const(mid).as_data.variant.payload;
                for j in 0..pl.len {
                    self.touch_ty(dm, da.member_ty(da.list(pl)[j as usize]), depth + 1);
                }
            }
        }
        let gs = da.ghosts_of(dn);
        for i in 0..gs.len {
            self.touch_ty(dm, da.member_ty(da.list(gs)[i as usize]), depth + 1);
        }
    }
}

pub(package) const fn bc_body_item(p: &loader::Package, it: &loader::ItemMeta) bool {
    if it.kind != loader::ItemKind::IK_FUNCTION as u8 && it.kind != loader::ItemKind::IK_METHOD as u8 {
        return false;
    }
    return it.owner == loader::ITEM_NONE || p.idx().items.at(it.owner as usize).kind == loader::ItemKind::IK_EXTEND as u8;
}

const fn bc_iface_item(p: &loader::Package, it: &loader::ItemMeta) bool {
    if it.kind != loader::ItemKind::IK_INTERFACE as u8 {
        return false;
    }
    let a = p.module_ast_const(it.module);
    let ms = a.ext(it.node).interface_def.items;
    for j in 0..ms.len {
        let f = a.list(ms)[j as usize];
        if a.at_const(f).kind == NodeKind::NODE_FUNCTION && a.ext(f).function.body != NODE_NONE {
            return true;
        }
    }
    return false;
}

// Parallel pre-scan context computing per-module reference bitrows and body counts for borrowck scheduling.
struct BcPre {
    pub(package) p: *const loader::Package,
    pub(package) cx: *const loader::ReachCtx,
    pub(package) refs: *mut u64,
    pub(package) w: usize,
    pub(package) bodies: *mut usize,
    pub(package) scans: *mut loader::ReachScan,
}

fn bc_pre_job(ctx: *mut void, j: u32) {
    let st = unsafe &*(ctx as *const BcPre);
    let p = unsafe &*st.p;
    let m = j as usize;
    p.mod_refs_row(m, unsafe SliceMut::<u64> { ptr: st.refs + m * st.w, len: st.w });
    *unsafe &mut *(st.bodies + m) = irl::module_bodies(p, m);
    if st.scans != null {
        *unsafe &mut *(st.scans + m) = p.co_scan(m, unsafe &*st.cx);
    }
}

/// Borrow-check every module (in parallel chunks when `p.jobs != 1`), publishing diagnostics
/// and kept Core IR bodies in deterministic module/item order. Under `Package::lazy_std`, lazy
/// std modules lower only reachable items. Returns `false` if any module reported an error.
pub(package) fn borrowck_all(p: &mut loader::Package, keep: *mut irl::Keep, testing: bool, allow_early_release: bool) bool {
    return borrowck_all_co(p, keep, testing, allow_early_release, null);
}

fn borrowck_all_co(
    p: &mut loader::Package,
    keep: *mut irl::Keep,
    testing: bool,
    allow_early_release: bool,
    co_out: *mut Vector<wsim::WsCoInfo>,
) bool {
    let mut st0 = bc_stats_new();
    let tp = st0.pr.start();
    publish_checkpoint(p, keep);
    st0.pr.stop(bfi::BP_PUBLISH, tp);
    let n = p.modules.len();
    let tr = st0.pr.start();
    let reach = p.co_state == 0 || p.cancel_state == 0;
    let cx = p.reach_ctx();
    let w = (n + 63) / 64;
    let mut refs = Vector::<u64>::new();
    refs.resize_default(n * w);
    let mut bodies = Vector::<usize>::new();
    bodies.resize_default(n);
    let mut scans = Vector::<loader::ReachScan>::new();
    if reach {
        scans.reserve(n);
        for _ in 0..n {
            scans.push(loader::ReachScan::new());
        }
    }
    let mut pre = BcPre {
        p: p,
        cx: &cx,
        refs: refs.as_mut_ptr(),
        w: w,
        bodies: bodies.as_mut_ptr(),
        scans: if reach {
            scans.as_mut_ptr()
        } else {
            null
        },
    };
    let mut gp = sch::Jobs::independent(n);
    for m in 0..n {
        gp.cost.set(m, p.modules[m].source.len() as u64);
    }
    gp.sort_cost = true;
    sch::run_jobs(&mut gp, p.jobs, bc_pre_job, &mut pre, null);
    p.mod_refs = refs;
    p.mod_refs_w = w;
    p.mod_refs_ready = true;
    if reach {
        p.reach_solve(&scans);
        if co_out != null {
            let out_c = unsafe &mut *co_out;
            out_c.truncate(0);
            out_c.reserve(n);
            for m in 0..n {
                out_c.push(wsim::capture_co_info(p, m, scans.at(m)));
            }
        }
    }
    scans = Vector::<loader::ReachScan>::new();
    st0.pr.stop(bfi::BP_REACH, tr);
    let tk = st0.pr.start();
    if keep != null {
        let mut nb: usize = 0;
        for m in 0..n {
            nb += bodies[m];
        }
        unsafe (&mut *keep).reserve_bodies(nb);
        let cirk = p.cir as *mut iri::Interp;
        if cirk != null {
            unsafe (*cirk).keep_view_set(keep);
        }
    }
    st0.pr.stop(bfi::BP_KEEP, tk);
    let ts = st0.pr.start();
    let par = p.jobs != 1 && n > 1;
    if par {
        set_stage_locks(p, true);
    }
    let mut jobs = Vector::<BcJob>::new();
    bc_jobs(p, &mut jobs);
    let ni = p.idx().items.len();
    let mut outs = Vector::<Option<Box<diag::Errors>>>::with_capacity(ni);
    for _ in 0..ni {
        outs.push(Option::<Box<diag::Errors>>::None);
    }
    let nw_bc = p.jobs.max(1) as usize;
    let mut bc_slots_vec = Vector::<Option<BcSlot>>::with_capacity(nw_bc);
    for _ in 0..nw_bc {
        bc_slots_vec.push(Option::<BcSlot>::None);
    }
    let slots = UnsafeCell::<Vector<Option<BcSlot>>>::new(bc_slots_vec);
    let memos = if par {
        Some(bfx::SharedMemos::new(p))
    } else {
        Option::<bfx::SharedMemos>::None
    };
    let cir_p = p.cir as *const iri::Interp;
    let mut has_pending_eval = false;
    if cir_p != null {
        let c = unsafe &*cir_p;
        for k in 0..c.pending.len() {
            if !p.in_std(c.pending_module(k) as usize) {
                has_pending_eval = true;
                break;
            }
        }
        if !has_pending_eval {
            for k in 0..c.pending_consts.len() {
                if !p.in_std((c.pending_consts[k] >> 32) as usize) {
                    has_pending_eval = true;
                    break;
                }
            }
        }
    }
    let stream_release = allow_early_release && keep != null && !testing && !has_pending_eval && stdlib::getenv(
        "SC_LIR_EVAL",
    ) == null && stdlib::getenv("SC_FACTS_CHECK") == null && p.can_release_bodies_early();
    let mut mod_left = Vector::<u32>::new();
    mod_left.resize_default(n);
    for j in 0..jobs.len() {
        let mj = jobs[j].m as usize;
        mod_left.set(mj, mod_left[mj] + 1);
    }
    let mut st = BcStage {
        p: p,
        jobs: &jobs,
        outs: outs.index_mut(0),
        slots: &slots,
        mod_left: mod_left.as_mut_ptr(),
        master: keep,
        nbodies: bodies.as_ptr(),
        validate: stdlib::getenv("SC_BC_VALIDATE") != null,
        stream_release: stream_release,
        memos: switch &memos {
            Some(x) => x,
            None => null,
        },
    };
    let mut g = sch::Jobs::independent(jobs.len());
    for j in 0..jobs.len() {
        let mj = jobs[j].m as usize;
        let tot_it = (p.idx().mod_items[mj + 1] - p.idx().mod_items[mj]).max(1) as u64;
        let ch_it = (jobs[j].hi - jobs[j].lo).max(1) as u64;
        let share = (p.modules[mj].source.len() as u64 * ch_it + tot_it - 1) / tot_it;
        g.est.set(j, share * 8);
        g.cost.set(j, share);
    }
    g.sort_cost = true;
    let ctl = tctl::Ctl::new(tctl::budget_from_env());
    if p.icost_on {
        let mut s0 = bc_slot_new(p);
        s0.ctx.st.all = true;
        unsafe (*slots.get()).set(0, Some(s0));
    }
    st0.pr.stop(bfi::BP_SETUP, ts);
    sch::run_jobs_workers(&mut g, p.jobs, bc_job_w, &mut st, &ctl);
    let tf = st0.pr.start();
    if par {
        set_stage_locks(p, false);
    }
    if p.lazy_std && keep != null {
        bc_std_closure(p, &st, testing);
    }
    for m in 0..n {
        if !p.modules[m].has_ast {
            p.set_module_states(m, loader::IS_IR_READY);
        } else if p.bc_lazy(m) {
            p.set_module_states(m, loader::IS_IR_READY);
            let _ = replace(&mut p.modules[m].ast.get_mut().last_use, Vector::<NodeId>::new());
        }
    }
    let mut ok = true;
    for m in 0..n {
        let mut errs = diag::Errors::new();
        for it in p.idx().mod_items[m] as usize..p.idx().mod_items[m + 1] as usize {
            append_errs(&mut errs, outs.index_mut(it));
        }
        errs.finalize(&p.modules[m].source, &p.modules[m].file);
        if errs.has_errors() {
            ok = false;
            errs.log();
        }
    }
    st0.pr.stop(bfi::BP_SETUP, tf);
    {
        let all = unsafe &mut *slots.get();
        let mut st9 = st0;
        let mut first: usize = all.len();
        for i in 0..all.len() {
            if let Some(sl) = all.at(i) {
                st9.merge(&sl.ctx.st);
                for k in 0..sl.e0507_used.len() {
                    let ev = sl.e0507_used[k];
                    let em = (ev >> 32) as usize;
                    if em < p.modules.len() && p.modules[em].has_ast {
                        p.modules[em].ast.get_mut().unsafe_e0507_used.push((ev & 0xFFFFFFFFu64) as u32);
                    }
                }
                if first == all.len() {
                    first = i;
                }
            }
        }
        if first < all.len() {
            let c0 = all.index_mut(first).as_mut().unwrap();
            bc_stats_print(&st9, &c0.ctx);
            if p.icost_on {
                p.icost_bc = replace(&mut c0.ctx.st.body_ns, Vector::<u64>::new());
                p.icost_lw = replace(&mut c0.ctx.st.lower_ns, Vector::<u64>::new());
            }
        }
    }
    return ok;
}

fn bc_stats_new() bfi::BcStats {
    return bfi::BcStats::new(stdlib::getenv("SC_BORROW_STATS") != null, stdlib::getenv("SC_BUILD_MEM") != null);
}

fn bc_stats_print(st: &bfi::BcStats, ctx: &bfi::BorrowCtx) {
    if st.pr.on {
        let mut rep = String::new();
        st.report(ctx, &mut rep);
        rep.eprint();
    }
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

fn flush_assert_err(ctx: *mut void, m: ModuleId, cond: NodeId, msg: *const char) {
    flush_err(ctx, dc::STATIC_ASSERTION_FAILED, m, cond, flush_assert_text(msg));
}

fn flush_const_err(ctx: *mut void, m: ModuleId, decl: NodeId, msg: *const char) {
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

// Stable sort key ordering constant-fold results by declaration hash `key` and original index `i`.
struct FoldRef {
    pub(package) key: u64,
    pub(package) i: u32,
}

const fn fold_ref_cmp(a: &FoldRef, b: &FoldRef) i32 {
    if a.key != b.key {
        return if a.key < b.key {
            -1
        } else {
            1
        };
    }
    return a.i as i32 - b.i as i32;
}

fn report_fold_errs(p: &mut loader::Package) {
    let cirp = p.cir as *mut iri::Interp;
    if cirp == null {
        return;
    }
    let fe = unsafe &(*cirp).fold_errs;
    let mut seen = Set::<u64>::new();
    let mut refs = Vector::<FoldRef>::new();
    for i in 0..fe.len() {
        let e = fe.at(i);
        let nk = e.m as u64 << 32 | e.id as u64;
        if !seen.contains(&nk) {
            seen.insert(nk);
            refs.push(FoldRef { key: e.m as u64 << 32 | e.span.start as u64, i: i as u32 });
        }
    }
    refs.sort_by(fold_ref_cmp);
    let mut inner = Vector::<bool>::new();
    inner.resize_default(refs.len());
    let mut prev_end: i64 = -1;
    let mut g: usize = 0;
    while g < refs.len() {
        let key = refs[g].key;
        if g != 0 && refs[g - 1].key >> 32 != key >> 32 {
            prev_end = -1;
        }
        let mut h = g;
        let mut group_end: i64 = -1;
        while h < refs.len() && refs[h].key == key {
            let end = fe.at(refs[h].i as usize).span.end as i64;
            if end > group_end {
                group_end = end;
            }
            h += 1;
        }
        for k in g..h {
            let end = fe.at(refs[k].i as usize).span.end as i64;
            inner.set(k, prev_end >= end || group_end > end);
        }
        if group_end > prev_end {
            prev_end = group_end;
        }
        g = h;
    }
    for i in 0..refs.len() {
        let e = fe.at(refs[i].i as usize);
        let sp = e.span;
        if inner[i] {
            continue;
        }
        let mut errs = diag::Errors::new();
        if iri::it_trap_is_ub(e.kind) {
            errs.emit_span(
                dc::EXPRESSION_HAS_UNDEFINED_BEHAVIOR_WHEN_EVALUATED,
                sp,
                format("expression has undefined behavior when evaluated: {}", e.detail.as_str()),
            );
        } else {
            errs.emit_span(
                dc::CONST_FN_CALL_HAS_COMPILE_TIME,
                sp,
                format(
                    "this 'const fn' call has compile-time-known arguments but failed to evaluate: {}",
                    e.detail.as_str(),
                ),
            );
        }
        errs.finalize(&p.modules[e.m as usize].source, &p.modules[e.m as usize].file);
        errs.log();
        p.ok = false;
    }
}

fn report_len_faults(p: &mut loader::Package, fs: &Vector<ig::LenFault>) {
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

fn report_refusals(p: &loader::Package, rs: &mut Vector<cbe::Refusal>, depth: bool) bool {
    sort_refusals(rs);
    let mut any = false;
    for i in 0..rs.len() {
        let r = rs[i];
        if r.why == cbe::inst_depth_why() != depth || i > 0 && rs[i - 1].m == r.m && rs[i - 1].start == r.start && rs[i - 1].why == r.why {
            continue;
        }
        any = true;
        let msg = if depth {
            format("{}", r.why)
        } else {
            format("internal: the C backend cannot emit this body ({})", r.why)
        };
        let code = pick(depth, dc::INSTANCE_DEPTH_LIMIT, dc::BACKEND_REFUSAL);
        let mut errs = diag::Errors::new();
        errs.emit(code, r.start, r.end - r.start, msg);
        errs.finalize(&p.modules[r.m as usize].source, &p.modules[r.m as usize].file);
        errs.log();
    }
    return any;
}

fn sort_refusals(rs: &mut Vector<cbe::Refusal>) {
    let mut refs = Vector::<FoldRef>::new();
    refs.reserve(rs.len());
    for i in 0..rs.len() {
        refs.push(FoldRef { key: rs[i].m as u64 << 32 | rs[i].start as u64, i: i as u32 });
    }
    refs.sort_by(fold_ref_cmp);
    let mut out = Vector::<cbe::Refusal>::new();
    out.reserve(rs.len());
    for i in 0..refs.len() {
        out.push(rs[refs[i].i as usize]);
    }
    *rs = out;
}

// Source-span record of a top-level item inspected by the unused-item lint pass.
struct LintEnt {
    pub(package) start: u32,
    pub(package) end: u32,
    pub(package) node: NodeId,
    pub(package) root: bool,
}

const LINT_NONE: u32 = 0xFFFFFFFF;
const LINT_IFACE: u32 = 0x80000000;

const fn lint_ent_cmp(a: &LintEnt, b: &LintEnt) i32 {
    if a.start < b.start {
        return -1;
    }
    if a.start > b.start {
        return 1;
    }
    return 0;
}

fn lint_flush(p: &mut loader::Package, m: usize, errs: &mut diag::Errors, fixes: *mut Vector<diag::LintFix>) {
    if fixes != null {
        for k in 0..errs.fixes.len() {
            let mut f = errs.fixes[k];
            f.module = m as u32;
            unsafe (*fixes).push(f);
        }
    }
    if errs.has_warnings() {
        p.lint_warnings = p.lint_warnings + errs.warns.len() as u32;
        if fixes == null {
            errs.finalize(&p.modules[m].source, &p.modules[m].file);
            errs.log();
        }
    }
}

const fn attr_bit(k: AttrKind) u64 {
    return 1u64 << k as u64;
}

const fn attr_any(a: &Ast, owner: NodeId, mask: u64) bool {
    for i in 0..a.attrs.len() {
        let at = a.attrs.at(i);
        if at.owner == owner && (1u64 << at.kind as u64 & mask) != 0 {
            return true;
        }
    }
    return false;
}

const fn lint_owner(ents: &Vector<LintEnt>, pos: u32) i64 {
    let mut lo: usize = 0;
    let mut hi = ents.len();
    while lo < hi {
        let mid = (lo + hi) / 2;
        if ents[mid].start <= pos {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo == 0 {
        return -1;
    }
    let e = ents[lo - 1];
    if pos < e.end {
        return lo as i64 - 1;
    }
    return -1;
}

const fn lint_reported(p: &loader::Package, m: usize, only_mod: i32) bool {
    if p.lint_set.len() != 0 {
        return p.lint_set[m];
    }
    if only_mod >= 0 {
        return m == only_mod as usize;
    }
    return !p.modules[m].prelude && !in_std_tree(p, m);
}

const fn in_std_tree(p: &loader::Package, m: usize) bool {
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

fn lint_build_entries(p: &loader::Package, m: usize, only_mod: i32, ents: &mut Vector<LintEnt>) {
    let a = p.module_ast_const(m as ModuleId);
    let reported = lint_reported(p, m, only_mod);
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        let it = a.at_const(iid);
        if it.kind == NodeKind::NODE_IMPORT || p.is_gen_tmpl_ext(m as ModuleId, iid) || p.is_gen_synth(
            m as ModuleId,
            iid,
        ) {
            continue;
        }
        if it.kind == NodeKind::NODE_EXTEND {
            let in_iface = a.ext(iid).extend_def.interface_type != NODE_NONE;
            ents.push(LintEnt { start: it.span.start, end: it.span.start + 1, node: iid, root: in_iface });
            let ms = a.ext(iid).extend_def.items;
            for j in 0..ms.len {
                let mid = a.list(ms)[j as usize];
                let msp = a.at_const(mid).span;
                ents.push(
                    LintEnt {
                        start: msp.start,
                        end: msp.end,
                        node: mid,
                        root: !(reported && lint_item_candidate(a, mid, in_iface, lint_pub_applies(p, m))),
                    },
                );
            }
            continue;
        }
        let mut root = !(reported && lint_item_candidate(a, iid, false, lint_pub_applies(p, m)));
        if !root && it.kind == NodeKind::NODE_FUNCTION && (p.is_entry(m as ModuleId, iid) || a.ext(iid).function.is_lemma()) {
            root = true;
        }
        ents.push(LintEnt { start: it.span.start, end: it.span.end, node: iid, root: root });
    }
    ents.sort_by(lint_ent_cmp);
}

const fn lint_pub_applies(p: &loader::Package, m: usize) bool {
    return p.lint_pub && !p.modules[m].prelude && !in_std_tree(p, m);
}

fn lint_item_candidate(a: &Ast, iid: NodeId, in_iface_extend: bool, pub_too: bool) bool {
    let it = a.at_const(iid);
    if in_iface_extend {
        return false;
    }
    let keep = attr_bit(AttrKind::ATTR_EXPORT) | attr_bit(AttrKind::ATTR_USED);
    if it.kind == NodeKind::NODE_FUNCTION {
        let f = a.ext(iid).function;
        if vis_exported(f.vis) && !pub_too || f.is_extern() || f.body == NODE_NONE {
            return false;
        }
        return !attr_any(
            a,
            iid,
            keep | attr_bit(AttrKind::ATTR_TEST) | attr_bit(AttrKind::ATTR_TEST_INIT) | attr_bit(
                AttrKind::ATTR_TEST_FREE,
            ) | attr_bit(AttrKind::ATTR_BENCH) | attr_bit(AttrKind::ATTR_SIMD_IMPL) | attr_bit(
                AttrKind::ATTR_PROVE_EXHAUSTIVE,
            ),
        );
    }
    if it.kind == NodeKind::NODE_STRUCT || it.kind == NodeKind::NODE_ENUM {
        if a.ext_agg(iid).is_generative {
            return false;
        }
        return !vis_exported(a.ext_agg(iid).vis) && !attr_any(a, iid, keep | attr_bit(AttrKind::ATTR_EMIT_MACRO));
    }
    if it.kind == NodeKind::NODE_INTERFACE {
        return !vis_exported(a.ext(iid).interface_def.vis) && !attr_any(a, iid, keep);
    }
    if it.kind == NodeKind::NODE_TYPE_ALIAS {
        return !vis_exported(it.as_data.type_alias.vis) && !attr_any(a, iid, keep);
    }
    return false;
}

const fn lint_item_name(a: &Ast, iid: NodeId) NodeId {
    let it = a.at_const(iid);
    if it.kind == NodeKind::NODE_FUNCTION || it.kind == NodeKind::NODE_STRUCT || it.kind == NodeKind::NODE_ENUM || it.kind == NodeKind::NODE_INTERFACE {
        return a.ext_name(iid);
    }
    if it.kind == NodeKind::NODE_TYPE_ALIAS {
        return it.as_data.type_alias.name;
    }
    return NODE_NONE;
}

fn bc_removed_names(p: &loader::Package) Vector<u64> {
    let mut all = Vector::<u64>::new();
    for m in 0..p.modules.len() {
        let ns = &p.modules[m].ast.get_ref().bc_names;
        for k in 0..ns.len() {
            all.push(ns[k]);
        }
    }
    all.sort();
    all.dedup();
    return all;
}

const fn counter_guard(a: &Ast, src: str, nsp: tok::Span) bool {
    let nm = src.slice(nsp.start as usize, nsp.end as usize);
    let ats = &a.attrs;
    for k in 0..ats.len() {
        let at = ats.at(k);
        if at.kind == AttrKind::ATTR_COUNTER as u8 && src.slice(at.str_span.start as usize, at.str_span.end as usize) == nm {
            return true;
        }
    }
    return false;
}

fn lint_report_item(p: &loader::Package, errs: &mut diag::Errors, a: &Ast, m: ModuleId, iid: NodeId) {
    let it = a.at_const(iid);
    if it.kind == NodeKind::NODE_STRUCT || it.kind == NodeKind::NODE_ENUM {
        let nmet = a.metas.len();
        for k in 0..nmet {
            if a.metas.at(k).owner == iid {
                return;
            }
        }
    }
    let src = p.source_of(m as usize);
    let what = if it.kind == NodeKind::NODE_FUNCTION {
        "function"
    } else if it.kind == NodeKind::NODE_STRUCT && a.ext_agg(iid).is_union {
        "union"
    } else if it.kind == NodeKind::NODE_STRUCT {
        "struct"
    } else if it.kind == NodeKind::NODE_ENUM {
        "enum"
    } else if it.kind == NodeKind::NODE_INTERFACE {
        "interface"
    } else {
        "type alias"
    };
    let nid = lint_item_name(a, iid);
    let nsp = a.at_const(nid).as_data.name.text;
    if it.kind == NodeKind::NODE_FUNCTION && (p.is_entry(m, iid) || counter_guard(a, src, nsp)) {
        return;
    }
    if it.kind == NodeKind::NODE_FUNCTION && vis_exported(a.ext(iid).function.vis) {
        errs.warn_span(
            dc::UNUSED_PUBLIC_FUNCTION_NOTHING_BINARY_REACHES,
            nsp,
            format(
                "unused public function '{}': nothing in this binary reaches it",
                diag::span_str(src, nsp.start, nsp.end),
            ),
        );
        return;
    }
    errs.warn_span(dc::UNUSED, nsp, format("unused {} '{}'", what, diag::span_str(src, nsp.start, nsp.end)));
}

fn lint_entry(a: &Ast, ents: &Vector<LintEnt>, iid: NodeId) usize {
    let start = a.at_const(iid).span.start;
    let mut lo: usize = 0;
    let mut hi = ents.len();
    while lo < hi {
        let mid = (lo + hi) / 2;
        if ents[mid].start < start {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    while ents[lo].node != iid {
        lo += 1;
    }
    return lo;
}

/// Report unreachable non-exported items; writes warnings into `sink[m]` (unfinalized, for LSP)
/// when `sink != null`, else logs directly per module.
pub(package) fn lint_unused_items(p: &mut loader::Package, only_mod: i32, sink: *mut Vector<diag::Errors>) {
    let nm = p.modules.len();
    let mut inc_prelude = false;
    if p.lint_set.len() != 0 {
        for m in 0..nm {
            if p.lint_set[m] && p.modules[m].prelude {
                inc_prelude = true;
            }
        }
    } else {
        inc_prelude = only_mod >= 0 && p.modules[only_mod as usize].prelude;
    }
    let removed = bc_removed_names(p);
    let mut ann_qmods = Vector::<ModuleId>::new();
    let mut ann_qtys = Vector::<TypeId>::new();
    for qm in 0..nm {
        if !p.modules[qm].has_ast {
            continue;
        }
        let qa = p.module_ast_const(qm as ModuleId);
        for qi in 0..qa.annotated_queries.len() {
            let q = *qa.annotated_queries.at(qi);
            if q.attr_ty != TYPE_NONE && qa.type_concrete(q.attr_ty) {
                ann_qmods.push(qm as ModuleId);
                ann_qtys.push(q.attr_ty);
            }
        }
    }
    let mut ents = Vector::<Vector<LintEnt>>::new();
    for m in 0..nm {
        let mut e = Vector::<LintEnt>::new();
        if p.modules[m].has_ast && (!p.modules[m].prelude || inc_prelude) {
            lint_build_entries(p, m, only_mod, &mut e);
            if removed.len() != 0 {
                let a = p.module_ast_const(m as ModuleId);
                let src = p.source_of(m);
                for k in 0..e.len() {
                    let nid = lint_item_name(a, e[k].node);
                    if !e[k].root && nid != NODE_NONE {
                        let nsp = a.at_const(nid).as_data.name.text;
                        if removed.binary_search(&fnv(src.slice(nsp.start as usize, nsp.end as usize))).is_ok() {
                            e.index_mut(k).root = true;
                        }
                    }
                }
            }
            if ann_qtys.len() != 0 {
                let a = p.module_ast_const(m as ModuleId);
                if a.custom_attrs.len() != 0 {
                    for k in 0..e.len() {
                        if e[k].root {
                            continue;
                        }
                        for qi in 0..ann_qtys.len() {
                            if rnd::decl_has_custom_attr(p, m as ModuleId, e[k].node, ann_qmods[qi], ann_qtys[qi]) {
                                e.index_mut(k).root = true;
                                break;
                            }
                        }
                    }
                }
            }
        }
        ents.push(e);
    }
    let mut ebase = Vector::<u32>::with_capacity(nm);
    let mut ne: u32 = 0;
    for m in 0..nm {
        ebase.push(ne);
        ne += ents[m].len() as u32;
    }
    assert(ne < LINT_IFACE, "entry ids leave the interface bit free");
    let mut used = Vector::<bool>::new();
    used.resize_default(ne as usize);
    let mut queue = Vector::<u32>::with_capacity(ne as usize);
    for m in 0..nm {
        for k in 0..ents[m].len() {
            if ents[m][k].root {
                used.set(ebase[m] as usize + k, true);
                queue.push(ebase[m] + k as u32);
            }
        }
    }
    assert(p.sched.final_edges, "the post-typecheck item edges precede the unused-item lint");
    let ni = p.idx().items.len();
    let mut iown = Vector::<u32>::with_capacity(ni);
    for it in 0..ni {
        let tm = p.idx().items.at(it);
        let dm = tm.module as usize;
        let mut o = LINT_NONE;
        if dm < nm && ents[dm].len() != 0 {
            let nd = p.module_ast_const(tm.module).at_const(tm.node);
            let di = lint_owner(ents.at(dm), nd.span.start);
            if di >= 0 {
                o = ebase[dm] + di as u32 | pick(nd.kind == NodeKind::NODE_INTERFACE, LINT_IFACE, 0u32);
            }
        }
        iown.push(o);
    }
    let mut edges = Vector::<u64>::new();
    for m in 0..nm {
        if ents[m].len() == 0 {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let i0 = p.idx().mod_items[m] as usize;
        let i1 = p.idx().mod_items[m + 1] as usize;
        for it in i0..i1 {
            if iown[it] == LINT_NONE {
                continue;
            }
            let ss = iown[it] & ~LINT_IFACE;
            let header = a.at_const(ents[m][(ss - ebase[m]) as usize].node).kind == NodeKind::NODE_EXTEND;
            for e in p.sched.fin_off[it] as usize..p.sched.fin_off[it + 1] as usize {
                let d = iown[p.sched.fin_edges[e] as usize];
                if d == LINT_NONE || header && (d & LINT_IFACE) == 0 {
                    continue;
                }
                let ds = d & ~LINT_IFACE;
                if ss != ds {
                    edges.push(ss as u64 << 32 | ds as u64);
                }
            }
        }
        let mrefs = a.method_refs_live();
        for i in 0..mrefs.len() {
            let r = *mrefs.at(i);
            let dm = r.callee.module as usize;
            if r.callee.node == NODE_NONE || dm >= nm || ents[dm].len() == 0 {
                continue;
            }
            let ta = p.module_ast_const(r.callee.module);
            let di = lint_owner(ents.at(dm), ta.at_const(r.callee.node).span.start);
            if di < 0 {
                continue;
            }
            let ds = ebase[dm] + di as u32;
            if r.owner == NODE_NONE {
                if !used[ds as usize] {
                    used.set(ds as usize, true);
                    queue.push(ds);
                }
                continue;
            }
            let si2 = lint_owner(ents.at(m), a.at_const(r.owner).span.start);
            if si2 < 0 {
                continue;
            }
            let ss = ebase[m] + si2 as u32;
            if ss != ds {
                edges.push(ss as u64 << 32 | ds as u64);
            }
        }
    }
    let mut off = Vector::<u32>::new();
    off.resize_default(ne as usize + 1);
    for i in 0..edges.len() {
        let s = (edges[i] >> 32) as usize;
        off.set(s, off[s] + 1);
    }
    for s in 1..ne as usize + 1 {
        off.set(s, off[s] + off[s - 1]);
    }
    let mut adj = Vector::<u32>::new();
    adj.resize_default(edges.len());
    for i in 0..edges.len() {
        let s = (edges[i] >> 32) as usize;
        off.set(s, off[s] - 1);
        adj.set(off[s] as usize, edges[i] as u32);
    }
    let mut qi: usize = 0;
    while qi < queue.len() {
        let s = queue[qi] as usize;
        qi = qi + 1;
        for e in off[s] as usize..off[s + 1] as usize {
            let d = adj[e] as usize;
            if !used[d] {
                used.set(d, true);
                queue.push(d as u32);
            }
        }
    }
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast || !lint_reported(p, m, only_mod) {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let es = ents.at(m);
        let eb = ebase[m] as usize;
        let pa = lint_pub_applies(p, m);
        let mut errs = diag::Errors::new();
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let iid = a.list(items)[i as usize];
            if p.is_gen_tmpl_ext(m as ModuleId, iid) || p.is_gen_synth(m as ModuleId, iid) {
                continue;
            }
            let it = a.at_const(iid);
            if it.kind == NodeKind::NODE_EXTEND {
                let in_iface = a.ext(iid).extend_def.interface_type != NODE_NONE;
                let ms = a.ext(iid).extend_def.items;
                for j in 0..ms.len {
                    let mid = a.list(ms)[j as usize];
                    if lint_item_candidate(a, mid, in_iface, pa) && !used[eb + lint_entry(a, es, mid)] {
                        lint_report_item(p, &mut errs, a, m as ModuleId, mid);
                    }
                }
            } else if lint_item_candidate(a, iid, false, pa) && !used[eb + lint_entry(a, es, iid)] {
                lint_report_item(p, &mut errs, a, m as ModuleId, iid);
            }
        }
        if sink != null {
            unsafe (*sink).index_mut(m).append(&mut errs);
        } else {
            lint_flush(p, m, &mut errs, null);
        }
    }
}

const fn is_test_item(a: &Ast, fnode: NodeId) bool {
    return attr_any(
        a,
        fnode,
        attr_bit(AttrKind::ATTR_TEST) | attr_bit(AttrKind::ATTR_TEST_INIT) | attr_bit(AttrKind::ATTR_TEST_FREE),
    );
}

fn ap_check_fn(errs: &mut diag::Errors, a: &Ast, m: usize, fnode: NodeId, cev: &mut iri::Interp) {
    if a.at_const(fnode).kind != NodeKind::NODE_FUNCTION || is_test_item(a, fnode) {
        return;
    }
    let sp = cev.lint_body(m as ModuleId, fnode);
    if sp.end > sp.start {
        if iri::it_trap_is_ub(cev.trap_kind_get()) {
            errs.emit_span(
                dc::STATEMENT_UNDEFINED_BEHAVIOR_WHEN_EXECUTED,
                sp,
                format("this statement is undefined behavior when executed: {}", cev.trap_detail()),
            );
        } else {
            errs.emit_span(
                dc::STATEMENT_ALWAYS_PANICS_RUNTIME,
                sp,
                format("this statement always panics at runtime: {}", cev.trap_detail()),
            );
        }
    }
}

/// Check module `m` for statements provably panicking at runtime through `const fn` frames.
pub(package) fn check_always_panics_module(p: &mut loader::Package, m: usize, errs: &mut diag::Errors) {
    if p.cir == null {
        return;
    }
    ap_check_module_on(p, m, errs, unsafe &mut *(p.cir as *mut iri::Interp));
}

fn ap_check_module_on(p: &mut loader::Package, m: usize, errs: &mut diag::Errors, cev: &mut iri::Interp) {
    if !p.modules[m].has_ast {
        return;
    }
    let a = p.module_ast_const(m as ModuleId);
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        if p.is_gen_tmpl_ext(m as ModuleId, iid) {
            continue;
        }
        if a.at_const(iid).kind == NodeKind::NODE_EXTEND {
            let ms = a.ext(iid).extend_def.items;
            for j in 0..ms.len {
                ap_check_fn(errs, a, m, a.list(ms)[j as usize], cev);
            }
        } else {
            ap_check_fn(errs, a, m, iid, cev);
        }
    }
}

fn cs_check_fn(p: &loader::Package, errs: &mut diag::Errors, a: &Ast, m: usize, fnode: NodeId, in_iface: bool) {
    if a.at_const(fnode).kind != NodeKind::NODE_FUNCTION || in_iface || is_test_item(a, fnode) || attr_any(
        a,
        fnode,
        attr_bit(AttrKind::ATTR_NO_CONST),
    ) {
        return;
    }
    let f = a.ext(fnode).function;
    if f.is_const() || f.is_extern() || f.is_ghost() || f.body == NODE_NONE || a.build_gated(fnode) || a.bc_cut_at(
        fnode,
        a.at_const(fnode).span,
    ) {
        return;
    }
    let src = p.modules[m].source.as_str();
    let nsp = a.at_const(f.name).as_data.name.text;
    if p.is_entry(m as ModuleId, fnode) {
        return;
    }
    let cev = p.cir as *mut iri::Interp;
    if unsafe (*cev).fn_const_suggest(m as ModuleId, fnode) {
        errs.warn_span(
            dc::FUNCTION_CAN_DECLARED_CONST_FN,
            nsp,
            format("function '{}' can be declared 'const fn'", diag::span_str(src, nsp.start, nsp.end)),
        );
        let mut i = nsp.start as usize;
        while i > 0 && (src[i - 1] == b' ' || src[i - 1] == b'\t' || src[i - 1] == b'\n' || src[i - 1] == b'\r') {
            i = i - 1;
        }
        if i >= 2 && src[i - 2] == b'f' && src[i - 1] == b'n' {
            errs.fix((i - 2) as u32, (i - 2) as u32, 2);
        }
    }
}

fn lint_const_suggest(p: &mut loader::Package, only_mod: i32, fixes: *mut Vector<diag::LintFix>) {
    if p.cir == null {
        return;
    }
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast || !lint_reported(p, m, only_mod) {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let mut errs = diag::Errors::new();
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let iid = a.list(items)[i as usize];
            if p.is_gen_tmpl_ext(m as ModuleId, iid) || p.is_gen_synth(m as ModuleId, iid) {
                continue;
            }
            if a.at_const(iid).kind == NodeKind::NODE_EXTEND {
                let in_iface = a.ext(iid).extend_def.interface_type != NODE_NONE;
                let ms = a.ext(iid).extend_def.items;
                for j in 0..ms.len {
                    cs_check_fn(p, &mut errs, a, m, a.list(ms)[j as usize], in_iface);
                }
            } else {
                cs_check_fn(p, &mut errs, a, m, iid, false);
            }
        }
        lint_flush(p, m, &mut errs, fixes);
    }
}

const fn module_platform_gated(a: &Ast) bool {
    for i in 0..a.attrs.len() {
        let k = a.attrs.at(i).kind;
        if k == AttrKind::ATTR_PLATFORM as u8 || k == AttrKind::ATTR_ARCH as u8 || k == AttrKind::ATTR_WHEN as u8 {
            return true;
        }
    }
    return false;
}

fn import_side_effects(p: &loader::Package, mid: ModuleId) bool {
    if mid as usize >= p.modules.len() || !p.modules[mid as usize].has_ast {
        return true;
    }
    let a = p.module_ast_const(mid);
    for i in 0..a.attrs.len() {
        let k = a.attrs.at(i).kind;
        if k == AttrKind::ATTR_C_LINK as u8 {
            return true;
        }
    }
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        if p.is_gen_tmpl_ext(mid, iid) {
            continue;
        }
        if a.at_const(iid).kind == NodeKind::NODE_EXTEND {
            let d = a.resolution_def(a.ext(iid).extend_def.target_type);
            let tt = a.type_of(a.ext(iid).extend_def.target_type);
            if d.node == NODE_NONE || d.module != mid || ext_blanket(a, tt, a, mid, iid) >= 0 {
                return true;
            }
        }
    }
    return false;
}

fn import_removed_use(p: &loader::Package, a: &Ast, src: str, iid: NodeId, mid: ModuleId) bool {
    if a.bc_names.len() == 0 {
        return false;
    }
    let im = a.at_const(iid).as_import();
    if im.glob {
        return true;
    }
    if im.alias != NODE_NONE {
        let asp = a.at_const(im.alias).as_data.name.text;
        if a.bc_removed_name(src.slice(asp.start as usize, asp.end as usize)) {
            return true;
        }
    }
    let path = p.modules[mid as usize].path.as_str();
    let mut st = path.len();
    while st > 0 && path[st - 1] != b':' {
        st -= 1;
    }
    return a.bc_removed_name(path.slice(st, path.len()));
}

fn lint_unused_imports(p: &mut loader::Package, only_mod: i32, fixes: *mut Vector<diag::LintFix>) {
    let nm = p.modules.len();
    p.ensure_index();
    let mut imported = Vector::<bool>::new();
    imported.resize_default(nm);
    for k in 0..p.idx().imports.len() {
        imported.set(p.idx().imports[k] as usize, true);
    }
    for m in 0..nm {
        if !p.modules[m].has_ast || p.modules[m].prelude || !lint_reported(p, m, only_mod) {
            continue;
        }
        let mut errs = diag::Errors::new();
        lint_unused_imports_mod(p, m, &imported, &mut errs);
        lint_flush(p, m, &mut errs, fixes);
    }
}

fn lint_unused_imports_mod(p: &loader::Package, m: usize, imported: &Vector<bool>, errs: &mut diag::Errors) {
    let mut unused = Vector::<NodeId>::new();
    unused_imports_with(p, m, imported, &mut unused);
    let a = p.module_ast_const(m as ModuleId);
    let src = p.modules[m].source.as_str();
    for k in 0..unused.len() {
        let iid = unused[k];
        let path = loader::join_parts(a, src, a.at_const(iid).as_data.import_decl.path, "::");
        let sp = a.at_const(iid).span;
        errs.warn_span(dc::UNUSED_IMPORT, sp, format("unused import '{}'", path.as_str()));
        let mut fe = sp.end;
        if fe as usize < src.len() && src[fe as usize] == b'\n' {
            fe = fe + 1;
        }
        errs.fix(sp.start, fe, 0);
    }
}

/// Append unused import `NodeId`s of module `m` into `out`; skips platform-gated modules and
/// re-exporting glob imports.
pub(package) fn unused_imports(p: &mut loader::Package, m: usize, out: &mut Vector<NodeId>) {
    let nm = p.modules.len();
    p.ensure_index();
    let mut imported = Vector::<bool>::new();
    imported.resize_default(nm);
    for k in 0..p.idx().imports.len() {
        imported.set(p.idx().imports[k] as usize, true);
    }
    unused_imports_with(p, m, &imported, out);
}

fn unused_imports_with(p: &loader::Package, m: usize, imported: &Vector<bool>, out: &mut Vector<NodeId>) {
    let nm = p.modules.len();
    let a = p.module_ast_const(m as ModuleId);
    if module_platform_gated(a) {
        return;
    }
    let mut usedm = Vector::<bool>::new();
    usedm.resize_default(nm);
    for i in 0..a.nnodes() {
        let d = a.resolution_def(a.nth_id(i));
        if d.node != NODE_NONE && d.module as usize < nm && d.module as usize != m {
            usedm.set(d.module as usize, true);
        }
    }
    let src = p.modules[m].source.as_str();
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        if a.at_const(iid).kind != NodeKind::NODE_IMPORT {
            continue;
        }
        if a.at_const(iid).as_import().glob && imported[m] {
            continue;
        }
        let path = loader::join_parts(a, src, a.at_const(iid).as_data.import_decl.path, "::");
        let mid = p.find_in(m as ModuleId, &path);
        if mid < 0 || mid as usize == m {
            continue;
        }
        let mut used = usedm[mid as usize] || import_side_effects(p, mid as ModuleId) || import_removed_use(
            p,
            a,
            src,
            iid,
            mid as ModuleId,
        );
        if !used {
            let clo = p.import_closure(mid as ModuleId);
            for c in 0..clo.len() {
                let cm = clo[c];
                if cm as usize != m && (usedm[cm as usize] || import_side_effects(p, cm) || import_removed_use(
                    p,
                    a,
                    src,
                    iid,
                    cm,
                )) {
                    used = true;
                    break;
                }
            }
        }
        if !used {
            out.push(iid);
        }
    }
}

fn dp_check_stmt(p: &loader::Package, errs: &mut diag::Errors, a: &Ast, m: usize, sid: NodeId) {
    if a.at_const(sid).kind != NodeKind::NODE_EXPRESSION_STATEMENT {
        return;
    }
    let mut v = a.at_const(sid).as_data.single.value;
    while a.at_const(v).kind == NodeKind::NODE_UNARY && (a.at_const(v).as_unary().op == TokenType::Move || a.at_const(v).as_unary().op == TokenType::Unsafe) {
        v = a.at_const(v).as_unary().operand;
    }
    if a.at_const(v).kind != NodeKind::NODE_CALL {
        return;
    }
    let mut callee = a.at_const(v).as_data.call.callee;
    if a.at_const(callee).kind == NodeKind::NODE_GENERIC_SPECIALIZATION {
        callee = a.at_const(callee).as_data.specialization.expression;
    }
    let ck = a.at_const(callee).kind;
    if ck != NodeKind::NODE_IDENTIFIER && !(ck == NodeKind::NODE_MEMBER && a.at_const(callee).as_member().path) {
        return;
    }
    let mut fd = a.resolution_def(callee);
    if fd.node == NODE_NONE && ck == NodeKind::NODE_MEMBER {
        fd = a.resolution_def(a.at_const(callee).as_data.member.member);
    }
    if fd.node == NODE_NONE && ck == NodeKind::NODE_IDENTIFIER {
        fd = DefId { module: m as ModuleId, node: a.resolution(callee) };
    }
    if fd.node == NODE_NONE || fd.module as usize >= p.modules.len() || !p.modules[fd.module as usize].has_ast {
        return;
    }
    let fa = p.module_ast_const(fd.module);
    if fa.at_const(fd.node).kind != NodeKind::NODE_FUNCTION {
        return;
    }
    let f = fa.ext(fd.node).function;
    if f.is_extern() || f.body == NODE_NONE || f.returns.len == 0 || f.generics.len != 0 {
        return;
    }
    for i in 0..f.params.len {
        let pid = fa.list(f.params)[i as usize];
        if fa.at_const(pid).kind != NodeKind::NODE_PARAMETER {
            return;
        }
        let tk = fa.at_const(fa.at_const(pid).as_data.parameter.ty).kind;
        if tk == NodeKind::NODE_POINTER_TYPE || tk == NodeKind::NODE_REFERENCE_TYPE || tk == NodeKind::NODE_SLICE_TYPE || tk == NodeKind::NODE_DYN_TYPE || tk == NodeKind::NODE_FUNCTION_TYPE {
            return;
        }
    }
    let cev = p.cir as *mut iri::Interp;
    if !unsafe (*cev).fn_const_suggest(fd.module, fd.node) {
        return;
    }
    let csp = a.at_const(callee).span;
    let src = p.modules[m].source.as_str();
    let ssp = a.at_const(sid).span;
    errs.warn_span(
        dc::UNUSED_RESULT_PURE_FUNCTION_CALL_HAS,
        ssp,
        format("unused result of pure function '{}': the call has no effect", diag::span_str(src, csp.start, csp.end)),
    );
}

fn lint_concurrency(p: &mut loader::Package, only_mod: i32) {
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast || p.modules[m].prelude || !lint_reported(p, m, only_mod) {
            continue;
        }
        let mut errs = diag::Errors::new();
        lconc::check_module(p, m, &mut errs);
        lint_flush(p, m, &mut errs, null);
    }
}

fn lint_unsafe_patterns(p: &mut loader::Package, only_mod: i32) {
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast || p.modules[m].prelude || !lint_reported(p, m, only_mod) {
            continue;
        }
        let mut errs = diag::Errors::new();
        lunsafe::check_module(p, m, &mut errs);
        lint_flush(p, m, &mut errs, null);
    }
}

fn lint_docs_pass(p: &mut loader::Package, only_mod: i32) {
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast || p.lint_set.len() == 0 && p.modules[m].prelude || !lint_reported(p, m, only_mod) {
            continue;
        }
        let mut errs = diag::Errors::new();
        ldoc::check_module(p, m, &mut errs, true);
        lint_flush(p, m, &mut errs, null);
    }
}

fn lint_discarded_results(p: &mut loader::Package, only_mod: i32) {
    if p.cir == null {
        return;
    }
    for m in 0..p.modules.len() {
        if !p.modules[m].has_ast || p.modules[m].prelude || !lint_reported(p, m, only_mod) {
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let mut errs = diag::Errors::new();
        let n = a.nnodes();
        for k in 1..n {
            let i = a.nth_id(k);
            if a.at_const(i).kind == NodeKind::NODE_BLOCK {
                let stmts = a.at_const(i).as_data.block.statements;
                if stmts.len > 1 {
                    for j in 0..stmts.len - 1 {
                        dp_check_stmt(p, &mut errs, a, m, a.list(stmts)[j as usize]);
                    }
                }
            }
        }
        lint_flush(p, m, &mut errs, null);
    }
}

fn lint_unused_members_mod(
    p: &loader::Package,
    m: usize,
    starts: &Vector<usize>,
    used: &Vector<atm::Atomic<u64>>,
    read: &Vector<atm::Atomic<u64>>,
    removed: &Vector<u64>,
    errs: &mut diag::Errors,
) {
    let a = p.module_ast_const(m as ModuleId);
    if module_platform_gated(a) {
        return;
    }
    let src = p.modules[m].source.as_str();
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let iid = a.list(items)[i as usize];
        let it = a.at_const(iid);
        if it.kind != NodeKind::NODE_STRUCT && it.kind != NodeKind::NODE_ENUM {
            continue;
        }
        if vis_exported(a.ext(iid).aggregate.vis) || a.ext_agg(iid).is_union {
            continue;
        }
        let keep = attr_bit(AttrKind::ATTR_EXPORT) | attr_bit(AttrKind::ATTR_USED) | attr_bit(AttrKind::ATTR_EMIT_MACRO);
        if attr_any(a, iid, keep | attr_bit(AttrKind::ATTR_PACKED) | attr_bit(AttrKind::ATTR_ALIGN)) {
            continue;
        }
        if it.kind == NodeKind::NODE_ENUM && !a.enum_has_payload(iid) {
            continue;
        }
        let ms = a.ext(iid).aggregate.members;
        for j in 0..ms.len {
            let mid2 = a.list(ms)[j as usize];
            let mn = a.at_const(mid2);
            let mut nsp = tok::Span::empty();
            if it.kind == NodeKind::NODE_STRUCT {
                if mn.kind != NodeKind::NODE_FIELD || vis_exported(mn.as_data.field.vis) {
                    continue;
                }
                nsp = a.at_const(mn.as_data.field.name).as_data.name.text;
            } else {
                if mn.kind != NodeKind::NODE_VARIANT {
                    continue;
                }
                nsp = a.at_const(mn.as_data.variant.name).as_data.name.text;
            }
            let slot = starts[m] + mid2 as usize;
            let bit = 1u64 << (slot & 63) as u64;
            let hit = if it.kind == NodeKind::NODE_STRUCT {
                (read.at(slot >> 6).load(atm::MemoryOrder::Relaxed) & bit) != 0
            } else {
                (used.at(slot >> 6).load(atm::MemoryOrder::Relaxed) & bit) != 0
            };
            if nsp.end <= nsp.start || src[nsp.start as usize] == b'_' || hit || removed.binary_search(
                &fnv(src.slice(nsp.start as usize, nsp.end as usize)),
            ).is_ok() {
                continue;
            }
            if it.kind == NodeKind::NODE_STRUCT {
                errs.warn_span(
                    dc::FIELD_NEVER_READ,
                    nsp,
                    format("field '{}' is never read", diag::span_str(src, nsp.start, nsp.end)),
                );
            } else {
                errs.warn_span(
                    dc::UNUSED_VARIANT,
                    nsp,
                    format("unused variant '{}'", diag::span_str(src, nsp.start, nsp.end)),
                );
            }
        }
    }
}

fn lint_unused_members_scan_mod(
    p: &loader::Package,
    m: usize,
    starts: &Vector<usize>,
    used: &Vector<atm::Atomic<u64>>,
    read: &Vector<atm::Atomic<u64>>,
) {
    let nm = p.modules.len();
    let a = p.module_ast_const(m as ModuleId);
    let an = a.nnodes();
    let mut init_src = Vector::<bool>::new();
    init_src.resize_default(an);
    for k in 1..an {
        let kid = a.nth_id(k);
        if a.at_const(kid).kind == NodeKind::NODE_FIELD_INITIALIZER {
            let fnn = a.at_const(kid).as_data.field_initializer.name;
            if a.valid(fnn) {
                init_src.set(a.dense(fnn), true);
            }
        }
    }
    for k in 0..an {
        let d = a.resolution_def(a.nth_id(k));
        if d.node != NODE_NONE && d.module as usize < nm && p.modules[d.module as usize].has_ast && p.modules[d.module as usize].ast.get_ref().valid(
            d.node,
        ) {
            let slot = starts[d.module as usize] + p.modules[d.module as usize].ast.get_ref().dense(d.node);
            let w = slot >> 6;
            let bit = 1u64 << (slot & 63) as u64;
            if (used.at(w).load(atm::MemoryOrder::Relaxed) & bit) == 0 {
                let _ = used.at(w).fetch_or(bit, atm::MemoryOrder::Relaxed);
            }
            if !init_src[k] && (read.at(w).load(atm::MemoryOrder::Relaxed) & bit) == 0 {
                let _ = read.at(w).fetch_or(bit, atm::MemoryOrder::Relaxed);
            }
        }
    }
}

// Parallel worker context for unused-item/read-bit propagation across project modules (`rmods`).
struct LumCtx {
    p: *const loader::Package,
    rmods: *const Vector<usize>,
    starts: *const Vector<usize>,
    used: *const Vector<atm::Atomic<u64>>,
    read: *const Vector<atm::Atomic<u64>>,
    removed: *const Vector<u64>,
    outs: *mut Option<Box<diag::Errors>>,
    next: *const atm::Atomic<usize>,
    nrm: usize,
}

// Parallel worker context for concurrent concurrency-safety and unnecessary-unsafe lint passes.
struct LcuCtx {
    p: *const loader::Package,
    rmods: *const Vector<usize>,
    conc: *mut Option<Box<diag::Errors>>,
    unsf: *mut Option<Box<diag::Errors>>,
    next: *const atm::Atomic<usize>,
    nrm: usize,
}

// Parallel worker context for unused-import and feature-gate lint checks across project modules.
struct LifCtx {
    p: *const loader::Package,
    rmods: *const Vector<usize>,
    imported: *const Vector<bool>,
    imp_outs: *mut Option<Box<diag::Errors>>,
    feat_outs: *mut Option<Box<diag::Errors>>,
    next: *const atm::Atomic<usize>,
    nrm: usize,
}

fn lint_unused_members(p: &mut loader::Package, only_mod: i32) {
    let nm = p.modules.len();
    let removed = bc_removed_names(p);
    let mut starts = Vector::<usize>::new();
    let mut total: usize = 0;
    for m in 0..nm {
        starts.push(total);
        if p.modules[m].has_ast {
            total = total + p.modules[m].ast.get_ref().nnodes();
        }
    }
    let nw_bits = (total + 63) / 64;
    let mut used = Vector::<atm::Atomic<u64>>::with_capacity(nw_bits);
    let mut read = Vector::<atm::Atomic<u64>>::with_capacity(nw_bits);
    for _ in 0..nw_bits {
        used.push(atm::Atomic::<u64>::new(0));
        read.push(atm::Atomic::<u64>::new(0));
    }
    if p.jobs != 1 && nm > 1 {
        let nw = (p.jobs as usize).min(nm);
        let next = atm::Atomic::<usize>::new(0);
        let p_addr = (p as *const loader::Package) as usize;
        let st_addr = ((&starts) as *const Vector<usize>) as usize;
        let u_addr = ((&used) as *const Vector<atm::Atomic<u64>>) as usize;
        let r_addr = ((&read) as *const Vector<atm::Atomic<u64>>) as usize;
        let nx_addr = ((&next) as *const atm::Atomic<usize>) as usize;
        let wg = psync::WaitGroup::new();
        wg.add(nw as i32);
        for _ in 0..nw {
            let wgc = wg.clone();
            launch || {
                let pk = unsafe &*(p_addr as *const loader::Package);
                let sts = unsafe &*(st_addr as *const Vector<usize>);
                let us = unsafe &*(u_addr as *const Vector<atm::Atomic<u64>>);
                let rs = unsafe &*(r_addr as *const Vector<atm::Atomic<u64>>);
                let nx = unsafe &*(nx_addr as *const atm::Atomic<usize>);
                loop {
                    let m = nx.fetch_add(1, atm::MemoryOrder::Relaxed);
                    if m >= nm {
                        break;
                    }
                    if pk.modules[m].has_ast {
                        lint_unused_members_scan_mod(pk, m, sts, us, rs);
                    }
                }
                wgc.done();
            };
        }
        wg.wait_masked();
    } else {
        for m in 0..nm {
            if p.modules[m].has_ast {
                lint_unused_members_scan_mod(p, m, &starts, &used, &read);
            }
        }
    }
    let mut rmods = Vector::<usize>::new();
    for m in 0..nm {
        if p.modules[m].has_ast && !p.modules[m].prelude && lint_reported(p, m, only_mod) {
            rmods.push(m);
        }
    }
    let nrm = rmods.len();
    if p.jobs != 1 && nrm > 1 {
        let mut outs = Vector::<Option<Box<diag::Errors>>>::with_capacity(nrm);
        for _ in 0..nrm {
            outs.push(Option::<Box<diag::Errors>>::None);
        }
        let nw = (p.jobs as usize).min(nrm);
        let next = atm::Atomic::<usize>::new(0);
        let ctx = LumCtx {
            p: p,
            rmods: &rmods,
            starts: &starts,
            used: &used,
            read: &read,
            removed: &removed,
            outs: outs.as_mut_ptr(),
            next: &next,
            nrm: nrm,
        };
        let ctx_addr = ((&ctx) as *const LumCtx) as usize;
        let wg = psync::WaitGroup::new();
        wg.add(nw as i32);
        for _ in 0..nw {
            let wgc = wg.clone();
            launch || {
                let c = unsafe &*(ctx_addr as *const LumCtx);
                let pk = unsafe &*c.p;
                let rms = unsafe &*c.rmods;
                let sts = unsafe &*c.starts;
                let us = unsafe &*c.used;
                let rs = unsafe &*c.read;
                let rem = unsafe &*c.removed;
                let nx = unsafe &*c.next;
                loop {
                    let i = nx.fetch_add(1, atm::MemoryOrder::Relaxed);
                    if i >= c.nrm {
                        break;
                    }
                    let mut errs = diag::Errors::new();
                    lint_unused_members_mod(pk, rms[i], sts, us, rs, rem, &mut errs);
                    if errs.has_warnings() || errs.has_errors() {
                        *unsafe &mut *(c.outs + i) = Some(Box::new(errs));
                    }
                }
                wgc.done();
            };
        }
        wg.wait_masked();
        for i in 0..nrm {
            if let Some(mut e) = replace(outs.index_mut(i), Option::<Box<diag::Errors>>::None) {
                lint_flush(p, rmods[i], e.deref_mut(), null);
            }
        }
        return;
    }
    for i in 0..nrm {
        let m = rmods[i];
        let mut errs = diag::Errors::new();
        lint_unused_members_mod(p, m, &starts, &used, &read, &removed, &mut errs);
        lint_flush(p, m, &mut errs, null);
    }
}

fn lint_conc_and_unsafe_par(p: &mut loader::Package, only_mod: i32) {
    let mut rmods = Vector::<usize>::new();
    for m in 0..p.modules.len() {
        if p.modules[m].has_ast && !p.modules[m].prelude && lint_reported(p, m, only_mod) {
            rmods.push(m);
        }
    }
    let nrm = rmods.len();
    if p.jobs == 1 || nrm <= 1 {
        lint_concurrency(p, only_mod);
        lint_unsafe_patterns(p, only_mod);
        return;
    }
    let mut conc_outs = Vector::<Option<Box<diag::Errors>>>::with_capacity(nrm);
    let mut unsf_outs = Vector::<Option<Box<diag::Errors>>>::with_capacity(nrm);
    for _ in 0..nrm {
        conc_outs.push(Option::<Box<diag::Errors>>::None);
        unsf_outs.push(Option::<Box<diag::Errors>>::None);
    }
    let nw = (p.jobs as usize).min(nrm);
    let next = atm::Atomic::<usize>::new(0);
    let ctx = LcuCtx {
        p: p,
        rmods: &rmods,
        conc: conc_outs.as_mut_ptr(),
        unsf: unsf_outs.as_mut_ptr(),
        next: &next,
        nrm: nrm,
    };
    let ctx_addr = ((&ctx) as *const LcuCtx) as usize;
    let wg = psync::WaitGroup::new();
    wg.add(nw as i32);
    for _ in 0..nw {
        let wgc = wg.clone();
        launch || {
            let c = unsafe &*(ctx_addr as *const LcuCtx);
            let pk = unsafe &*c.p;
            let rms = unsafe &*c.rmods;
            let nx = unsafe &*c.next;
            loop {
                let i = nx.fetch_add(1, atm::MemoryOrder::Relaxed);
                if i >= c.nrm {
                    break;
                }
                let m = rms[i];
                let mut ec = diag::Errors::new();
                lconc::check_module(pk, m, &mut ec);
                if ec.has_warnings() || ec.has_errors() {
                    *unsafe &mut *(c.conc + i) = Some(Box::new(ec));
                }
                let mut eu = diag::Errors::new();
                lunsafe::check_module(pk, m, &mut eu);
                if eu.has_warnings() || eu.has_errors() {
                    *unsafe &mut *(c.unsf + i) = Some(Box::new(eu));
                }
            }
            wgc.done();
        };
    }
    wg.wait_masked();
    for i in 0..nrm {
        if let Some(mut e) = replace(conc_outs.index_mut(i), Option::<Box<diag::Errors>>::None) {
            lint_flush(p, rmods[i], e.deref_mut(), null);
        }
    }
    for i in 0..nrm {
        if let Some(mut e) = replace(unsf_outs.index_mut(i), Option::<Box<diag::Errors>>::None) {
            lint_flush(p, rmods[i], e.deref_mut(), null);
        }
    }
}

fn lint_imports_and_feature_par(p: &mut loader::Package, only_mod: i32, fixes: *mut Vector<diag::LintFix>) {
    let nm = p.modules.len();
    let mut rmods = Vector::<usize>::new();
    for m in 0..nm {
        if p.modules[m].has_ast && lint_reported(p, m, only_mod) {
            rmods.push(m);
        }
    }
    let nrm = rmods.len();
    if p.jobs == 1 || nrm <= 1 {
        lint_unused_imports(p, only_mod, fixes);
        lint_feature_unsafe(p, only_mod, fixes);
        return;
    }
    p.ensure_index();
    let mut imported = Vector::<bool>::new();
    imported.resize_default(nm);
    for k in 0..p.idx().imports.len() {
        imported.set(p.idx().imports[k] as usize, true);
    }
    let mut imp_outs = Vector::<Option<Box<diag::Errors>>>::with_capacity(nrm);
    let mut feat_outs = Vector::<Option<Box<diag::Errors>>>::with_capacity(nrm);
    for _ in 0..nrm {
        imp_outs.push(Option::<Box<diag::Errors>>::None);
        feat_outs.push(Option::<Box<diag::Errors>>::None);
    }
    let nw = (p.jobs as usize).min(nrm);
    let next = atm::Atomic::<usize>::new(0);
    let ctx = LifCtx {
        p: p,
        rmods: &rmods,
        imported: &imported,
        imp_outs: imp_outs.as_mut_ptr(),
        feat_outs: feat_outs.as_mut_ptr(),
        next: &next,
        nrm: nrm,
    };
    let ctx_addr = ((&ctx) as *const LifCtx) as usize;
    let wg = psync::WaitGroup::new();
    wg.add(nw as i32);
    for _ in 0..nw {
        let wgc = wg.clone();
        launch || {
            let c = unsafe &*(ctx_addr as *const LifCtx);
            let pk = unsafe &*c.p;
            let rms = unsafe &*c.rmods;
            let imps = unsafe &*c.imported;
            let nx = unsafe &*c.next;
            loop {
                let i = nx.fetch_add(1, atm::MemoryOrder::Relaxed);
                if i >= c.nrm {
                    break;
                }
                let m = rms[i];
                if !pk.modules[m].prelude {
                    let mut ei = diag::Errors::new();
                    lint_unused_imports_mod(pk, m, imps, &mut ei);
                    if ei.has_warnings() || ei.has_errors() {
                        *unsafe &mut *(c.imp_outs + i) = Some(Box::new(ei));
                    }
                }
                let mut ef = diag::Errors::new();
                feature_lints(pk, m, &mut ef);
                if ef.has_warnings() || ef.has_errors() {
                    *unsafe &mut *(c.feat_outs + i) = Some(Box::new(ef));
                }
            }
            wgc.done();
        };
    }
    wg.wait_masked();
    for i in 0..nrm {
        if let Some(mut e) = replace(imp_outs.index_mut(i), Option::<Box<diag::Errors>>::None) {
            lint_flush(p, rmods[i], e.deref_mut(), fixes);
        }
    }
    for i in 0..nrm {
        if let Some(mut e) = replace(feat_outs.index_mut(i), Option::<Box<diag::Errors>>::None) {
            lint_flush(p, rmods[i], e.deref_mut(), fixes);
        }
    }
}

// Shared worker state for parallel `@assert` / compile-time contract execution using per-worker `Interp` engines.
struct ApStage {
    pub(package) p: *mut loader::Package,
    pub(package) jobs: *const Vector<BcJob>,
    pub(package) outs: *mut Option<Box<diag::Errors>>,
    pub(package) engines: *const UnsafeCell<Vector<Option<Box<iri::Interp>>>>,
    pub(package) ran0: *const Set<u64>,
}

fn ap_engine_new(st: &ApStage) Box<iri::Interp> {
    let mut cev = iri::interp_new(st.p);
    let master = (unsafe (&*st.p).cir) as *mut iri::Interp;
    cev.all_typed = true;
    cev.build_steps = unsafe (&*master).build_steps;
    cev.build_mem = unsafe (&*master).build_mem;
    cev.keep_view = unsafe (&*master).keep_view;
    cev.record_folds = unsafe (&*master).record_folds;
    for k in unsafe (*st.ran0).iter() {
        cev.ran0.insert(*k);
    }
    return Box::new(cev);
}

fn ap_job_w(ctx: *mut void, j: u32, wid: usize) {
    let st = unsafe &*(ctx as *const ApStage);
    let p = unsafe &mut *st.p;
    let job = *(unsafe &*st.jobs).at(j as usize);
    let m = job.m as usize;
    let serial = p.jobs == 1;
    let cev: *mut iri::Interp = if serial {
        p.cir as *mut iri::Interp
    } else {
        let slot = unsafe (*(*st.engines).get()).index_mut(wid);
        if slot.is_none() {
            *slot = Some(ap_engine_new(st));
        }
        switch slot {
            Some(e) => e.deref_mut(),
            None => null,
        }
    };
    for k in job.lo as usize..job.hi as usize {
        let it = p.sched.by_node[k] as usize;
        let meta = *p.idx().items.at(it);
        if meta.kind != loader::ItemKind::IK_FUNCTION as u8 && meta.kind != loader::ItemKind::IK_METHOD as u8 {
            continue;
        }
        let tp9 = if p.icost_on {
            std::parallel::platform::now_ns()
        } else {
            0u64
        };
        let mut errs = diag::Errors::new();
        ap_check_fn(&mut errs, p.module_ast_const(m as ModuleId), m, meta.node, unsafe &mut *cev);
        if p.icost_on {
            gitems::mod_cost(p, m, 1, std::parallel::platform::now_ns() - tp9);
        }
        if errs.errors.len() != 0 {
            *unsafe &mut *(st.outs + it) = Some(Box::new(errs));
        }
    }
}

const PROVE_RECORD: str<'static> = "__sc_prove";
const PROVE_ITEMS_PREFIX: str<'static> = "__sc_prove_items_";

// Parallel worker context computing per-module borrowck-input digests for prover cache keys.
struct ProveBcHashCtx {
    p: *const loader::Package,
    out: *mut u64,
}

fn prove_bc_hash_w(arg: *mut void, idx: u32, _wid: usize) {
    let c = unsafe &*(arg as *const ProveBcHashCtx);
    let p = unsafe &*c.p;
    let m = idx as usize;
    unsafe {
        *(c.out + m) = bc_var_hash(p, m);
    }
}

// Shared worker context for serializing newly proved item summaries and dependency hashes to the prover cache.
struct ProveItemWriteCtx {
    p: *const loader::Package,
    keep: *const irl::Keep,
    beh: *const Map<u64, u64>,
    def_kept: *const DefKept,
    body_h: *const Vector<u64>,
    shell_h_map: *const Map<u64, u64>,
    mod_clo_body_h: *const Vector<u64>,
    sym_map: *const irch::SymTable,
    mnames: *const Vector<String>,
    mh_id: *const Vector<u64>,
    item_k1: *const Vector<u64>,
    item_k2: *const Vector<u64>,
    skip_body: *const Vector<bool>,
    item_reads: *const Vector<Vector<u64>>,
    body_reads: *const Vector<Vector<u64>>,
    kf_all: *const Vector<u64>,
    by_mod: *mut Vector<usize>,
    mods: *const Vector<usize>,
    memos: *mut Map<u64, u64>,
}

fn prove_item_write_one(c: &ProveItemWriteCtx, m: usize, cfh_memo: &mut Map<u64, u64>, rds_sym: &mut Vector<u64>) {
    let p = unsafe &*c.p;
    let keep = unsafe &*c.keep;
    let beh = unsafe &*c.beh;
    let def_kept = unsafe &*c.def_kept;
    let body_h = unsafe &*c.body_h;
    let shell_h_map = unsafe &*c.shell_h_map;
    let mod_clo_body_h = unsafe &*c.mod_clo_body_h;
    let sym_map = unsafe &*c.sym_map;
    let mnames = unsafe &*c.mnames;
    let mh_id = unsafe &*c.mh_id;
    let item_k1 = unsafe &*c.item_k1;
    let item_k2 = unsafe &*c.item_k2;
    let skip_body = unsafe &*c.skip_body;
    let item_reads = unsafe &*c.item_reads;
    let body_reads = unsafe &*c.body_reads;
    let kf_all = unsafe &*c.kf_all;
    let ord = unsafe &mut *(c.by_mod + m);
    let ik1_ptr = item_k1.as_ptr();
    ord.sort_by(
        |a: &usize, b: &usize| {
            let ka = unsafe *(ik1_ptr + *a);
            let kb = unsafe *(ik1_ptr + *b);
            return if ka < kb {
                -1
            } else if ka > kb {
                1
            } else {
                0
            };
        },
    );
    let mut iout = String::with_capacity(ord.len() * 80);
    let kfn = kf_all.len();
    for oi in 0..ord.len() {
        let k = (*ord)[oi];
        let k1 = item_k1[k];
        let k2 = item_k2[k];
        iout.push_str("i ");
        push_hex64(&mut iout, k1);
        iout.push_byte(b' ');
        push_hex64(&mut iout, k2);
        iout.push_byte(b'\n');
        let d = keep.kept.at(k).body.owner;
        let own_dk = d.module as u64 << 32 | d.node as u64;
        let rds = if skip_body[k] {
            item_reads.at(k)
        } else {
            body_reads.at(k)
        };
        if rds.len() != 0 {
            rds_sym.clear_copy();
            for j in 0..rds.len() {
                let r = rds[j];
                if r != own_dk {
                    rds_sym.push(r);
                }
            }
            if skip_body[k] && rds_sym.len() > 1 {
                rds_sym.sort();
                rds_sym.dedup();
            }
            for j in 0..rds_sym.len() {
                let r = (*rds_sym)[j];
                let rh = item_read_hash(p, beh, def_kept, body_h, shell_h_map, mod_clo_body_h, sym_map, cfh_memo, r);
                if rh == 0 {
                    continue;
                }
                let rnode = (r & 0xFFFFFFFF) as NodeId;
                if rnode != NODE_NONE {
                    let dsym = sym_map.get_dk(r);
                    if dsym != 0 {
                        iout.push_str("@id s ");
                        push_hex64(&mut iout, dsym);
                        iout.push_byte(b' ');
                        push_hex64(&mut iout, rh);
                        iout.push_byte(b'\n');
                        continue;
                    }
                }
                iout.push_str("@id n ");
                push_hex64(&mut iout, rnode);
                iout.push_byte(b' ');
                push_hex64(&mut iout, rh);
                iout.push_byte(b' ');
                iout.push_str(mnames.at((r >> 32) as usize).as_str());
                iout.push_byte(b'\n');
            }
        }
        if kfn != 0 {
            let key_lo = k as u64 << 32;
            let mut lo: usize = 0;
            let mut hi: usize = kfn;
            while lo < hi {
                let mid = lo + (hi - lo >> 1);
                if kf_all[mid] < key_lo {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            let key_hi = k as u64 + 1 << 32;
            let mut last_pay: u64 = u64::MAX;
            while lo < kfn && kf_all[lo] < key_hi {
                let pay = kf_all[lo] & 0xFFFFFFFFu64;
                if pay != last_pay {
                    last_pay = pay;
                    iout.push_str("ip ");
                    push_hex64(&mut iout, pay);
                    iout.push_byte(b'\n');
                }
                lo += 1;
            }
        }
    }
    seal_record(&mut iout);
    let mpath = prove_items_mod_path(&p.gen_root, mh_id[m]);
    let _ = write_file_atomic(&mpath, &iout);
}

fn prove_item_write_w(arg: *mut void, idx: u32, wid: usize) {
    let c = unsafe &*(arg as *const ProveItemWriteCtx);
    let m = unsafe (*c.mods)[idx as usize];
    let memo = unsafe &mut *(c.memos + wid);
    let mut rds_sym = Vector::<u64>::new();
    prove_item_write_one(c, m, memo, &mut rds_sym);
}

// Parallel worker context computing per-module identity (`own_id`) and non-function item hashes for prover keys.
struct ProveModHashCtx {
    p: *const loader::Package,
    mods: *const Vector<usize>,
    own_id: *mut u64,
    nonfn_h: *mut u64,
}

fn prove_mod_hash_w(arg: *mut void, idx: u32, _wid: usize) {
    let c = unsafe &*(arg as *const ProveModHashCtx);
    let p = unsafe &*c.p;
    let m = unsafe (*c.mods)[idx as usize];
    let nfh = tuc::canon_nonfn_module_hash(p, m as ModuleId);
    unsafe {
        *(c.own_id + m) = nfh;
        *(c.nonfn_h + m) = nfh;
    }
}

fn prove_items_mod_path(gen_root: str, mh: u64) String {
    let mut name = String::with_capacity(34);
    name.push_str(PROVE_ITEMS_PREFIX);
    push_hex64(&mut name, mh);
    return build_out_path(gen_root, &name, "");
}
// Bump when proof-record format or proof-key hashing in `driver::emit` changes (`driver::emit`
// is excluded from `is_prover_module` so unrelated driver edits do not invalidate proof caches).
const PROVE_CACHE_VERSION: u64 = 3;

// Parallel worker context computing per-kept-function canonical body and contract digests for the prover cache.
struct ProveHashCtx {
    p: *const loader::Package,
    keep: *const irl::Keep,
    mh_id: *const Vector<u64>,
    sym_map: *const irch::SymTable,
    buckets: *const Vector<Vector<usize>>,
    body_h: *mut u64,
    contract_h: *mut u64,
}

// Fast `(module, decl)` to kept-body index table with dense per-module slices (`slots`) and overflow `extra` map.
struct DefKept {
    mod_off: Vector<u32>,
    mod_len: Vector<u32>,
    slots: Vector<u32>,
    extra: Map<u64, u32>,
}

extend DefKept {
    fn from_sym(st: &irch::SymTable) DefKept {
        let mut slots = Vector::<u32>::new();
        let slen = st.sids.len();
        slots.reserve(slen);
        for _i in 0..slen {
            slots.push(u32::MAX);
        }
        return DefKept {
            mod_off: st.mod_off.clone(),
            mod_len: st.mod_len.clone(),
            slots: slots,
            extra: Map::<u64, u32>::new(),
        };
    }

    fn set(self: &mut DefKept, dk: u64, k: u32) {
        let m = (dk >> 32) as usize;
        let node = (dk & 0xFFFFFFFF) as u32;
        if m < self.mod_len.len() && node < self.mod_len[m] {
            self.slots.set((self.mod_off[m] + node) as usize, k);
        } else {
            self.extra.insert(dk, k);
        }
    }

    fn get(self: &DefKept, dk: u64) u32 {
        let m = (dk >> 32) as usize;
        let node = (dk & 0xFFFFFFFF) as u32;
        if m < self.mod_len.len() && node < self.mod_len[m] {
            return self.slots[(self.mod_off[m] + node) as usize];
        }
        if self.extra.len() != 0 {
            if let Some(k) = self.extra.get(&dk) {
                return *k;
            }
        }
        return u32::MAX;
    }

    fn body_h(self: &DefKept, bh: &Vector<u64>, dk: u64) u64 {
        let k = self.get(dk);
        if k != u32::MAX {
            return bh[k as usize];
        }
        return 0;
    }

    fn contract_h(self: &DefKept, chv: &Vector<u64>, dk: u64) u64 {
        let k = self.get(dk);
        if k != u32::MAX {
            return chv[k as usize];
        }
        return 0;
    }
}

// Parallel worker context assembling per-item two-level prover cache keys (`item_k1`, `item_k2`) and eligibility flags.
struct ProveItemKeyCtx {
    p: *const loader::Package,
    keep: *const irl::Keep,
    comp: *const Vector<u32>,
    skip: *const Vector<bool>,
    mh_id: *const Vector<u64>,
    sym_map: *const irch::SymTable,
    beh: *const Map<u64, u64>,
    dk_idx: *const DefKept,
    body_h: *const Vector<u64>,
    contract_h: *const Vector<u64>,
    shell_h_map: *const Map<u64, u64>,
    scc_members: *const Map<u32, u64>,
    item_base: *const Vector<u64>,
    buckets: *const Vector<Vector<usize>>,
    item_elig: *mut bool,
    item_k1: *mut u64,
    item_k2: *mut u64,
}

fn prove_item_key_one(
    p: &loader::Package,
    keep: &irl::Keep,
    comp: &Vector<u32>,
    skip: &Vector<bool>,
    mh_id: &Vector<u64>,
    sym_map: &irch::SymTable,
    beh: &Map<u64, u64>,
    dk_idx: &DefKept,
    body_h: &Vector<u64>,
    contract_h: &Vector<u64>,
    shell_h_map: &Map<u64, u64>,
    scc_members: &Map<u32, u64>,
    item_base: &Vector<u64>,
    spec_memo: &mut Map<u64, u64>,
    refs: &mut Vector<DefId>,
    ref_dks: &mut Vector<u64>,
    k: usize,
    out_k1: &mut u64,
    out_k2: &mut u64,
) bool {
    let b = &keep.kept.at(k).body;
    let bm = b.module as usize;
    if b.blocks_len() == 0 || skip[bm] {
        return false;
    }
    let d = b.owner;
    if (d.node & NODE_BODY) != 0 || d.module as usize != bm {
        return false;
    }
    if !p.modules.at(bm).has_ast {
        return false;
    }
    let a = p.module_ast_const(d.module);
    if !a.valid(d.node) || a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
        return false;
    }
    let sk = sym_map.get(d.module as usize, d.node);
    if sk == 0 {
        return false;
    }
    let dk = d.module as u64 << 32 | d.node as u64;
    let be = if beh.len() != 0 {
        beh.get(&dk).map(|x: &u64| *x).unwrap_or(0)
    } else {
        0
    };
    let mut dep_h: u64 = 0;
    collect_body_refs(b, refs);
    ref_dks.clear_copy();
    for j in 0..refs.len() {
        let rd = (*refs)[j];
        let rdk = rd.module as u64 << 32 | rd.node as u64;
        if rdk != dk {
            ref_dks.push(rdk);
        }
    }
    if ref_dks.len() > 1 {
        ref_dks.sort();
        ref_dks.dedup();
    }
    for j in 0..ref_dks.len() {
        let rdk = (*ref_dks)[j];
        let rd = DefId { module: (rdk >> 32) as ModuleId, node: (rdk & 0xFFFFFFFF) as NodeId };
        let rsk0 = sym_map.get(rd.module as usize, rd.node);
        let rsk = if rsk0 != 0 {
            rsk0
        } else {
            skey_mix(mh_id[rd.module as usize], rd.node)
        };
        let mut rch = dk_idx.contract_h(contract_h, rdk);
        if rch == 0 && shell_h_map.len() != 0 {
            rch = shell_h_map.get(&rdk).map(|x: &u64| *x).unwrap_or(0);
        }
        dep_h = dep_h.wrapping_add(ch::splitmix(rsk ^ rch ^ 0x43414C4C5F3031u64));
        if is_transparent_spec_def(p, rd) {
            let sth = transparent_spec_trans_hash(
                p,
                keep,
                sym_map,
                mh_id,
                beh,
                dk_idx,
                body_h,
                contract_h,
                shell_h_map,
                spec_memo,
                rdk,
            );
            dep_h = dep_h.wrapping_add(ch::splitmix(rsk ^ sth ^ 0x54535045435F31u64));
        }
    }
    let scc_h = if k < comp.len() && comp[k] != recur::NONE {
        scc_members.get(&comp[k]).map(|x: &u64| *x).unwrap_or(0)
    } else {
        0
    };
    let mix_own = ch::splitmix(sk ^ body_h[k] ^ be.rotate_left(13) ^ scc_h.rotate_left(29));
    *out_k1 = ch::splitmix(item_base[2 * bm] ^ mix_own ^ dep_h.rotate_left(17)) | 1;
    *out_k2 = ch::splitmix(item_base[2 * bm + 1].wrapping_add(mix_own) ^ dep_h.rotate_left(41) ^ 0xA0761D6478BD642Fu64) | 1;
    return true;
}

fn prove_item_key_w(arg: *mut void, idx: u32, _wid: usize) {
    let c = unsafe &*(arg as *const ProveItemKeyCtx);
    let p = unsafe &*c.p;
    let keep = unsafe &*c.keep;
    let comp = unsafe &*c.comp;
    let skip = unsafe &*c.skip;
    let mh_id = unsafe &*c.mh_id;
    let sym_map = unsafe &*c.sym_map;
    let beh = unsafe &*c.beh;
    let dk_idx = unsafe &*c.dk_idx;
    let body_h = unsafe &*c.body_h;
    let contract_h = unsafe &*c.contract_h;
    let shell_h_map = unsafe &*c.shell_h_map;
    let scc_members = unsafe &*c.scc_members;
    let item_base = unsafe &*c.item_base;
    let ks = unsafe (*c.buckets).at(idx as usize);
    let mut spec_memo = Map::<u64, u64>::new();
    let mut refs = Vector::<DefId>::new();
    let mut ref_dks = Vector::<u64>::new();
    for j in 0..ks.len() {
        let k = ks[j];
        let mut k1: u64 = 0;
        let mut k2: u64 = 0;
        if prove_item_key_one(
            p,
            keep,
            comp,
            skip,
            mh_id,
            sym_map,
            beh,
            dk_idx,
            body_h,
            contract_h,
            shell_h_map,
            scc_members,
            item_base,
            &mut spec_memo,
            &mut refs,
            &mut ref_dks,
            k,
            &mut k1,
            &mut k2,
        ) {
            unsafe {
                *(c.item_elig + k) = true;
                *(c.item_k1 + k) = k1;
                *(c.item_k2 + k) = k2;
            }
        }
    }
}

fn prove_hash_job_w(arg: *mut void, idx: u32, _wid: usize) {
    let c = unsafe &*(arg as *const ProveHashCtx);
    let p = unsafe &*c.p;
    let keep = unsafe &*c.keep;
    let mh_id = unsafe &*c.mh_id;
    let ks = unsafe (*c.buckets).at(idx as usize);
    let mut tcache = Map::<u32, u64>::new();
    let mut lmap = Map::<u32, u32>::new();
    let mut seen_cl = Set::<u64>::new();
    for j in 0..ks.len() {
        let k = ks[j];
        let b = &keep.kept.at(k).body;
        let bh = irch::body_hash(p, b, mh_id, c.sym_map, &mut tcache);
        let ch_v = irch::contract_hash_reuse(p, b, bh, mh_id, c.sym_map, &mut tcache, &mut lmap, &mut seen_cl);
        unsafe {
            *(c.body_h + k) = bh;
            *(c.contract_h + k) = ch_v;
        }
    }
}

fn prove_mod_name(p: &loader::Package, m: usize, cwd: str, rcwd: str) String {
    let md = p.modules.at(m);
    if md.file.len() == 0 {
        return md.path.clone();
    }
    let mut s = p.assert_file(m);
    let sr = p.std_root.as_str();
    if in_std_tree(p, m) && sr.len() != 0 && s.len() > sr.len() && s.starts_with(sr) {
        let sep = s.byte_at(sr.len());
        if sep == b'/' || sep == b'\\' {
            s = s.slice(sr.len() + 1, s.len());
        }
    }
    while s.starts_with("./") {
        s = s.slice(2, s.len());
    }
    if !p.in_std(m) && !in_std_tree(p, m) {
        if cwd.len() != 0 && s.starts_with(cwd) && s.len() > cwd.len() && (s.byte_at(cwd.len()) == b'/' || s.byte_at(
            cwd.len(),
        ) == b'\\') {
            s = s.slice(cwd.len() + 1, s.len());
        } else if rcwd.len() != 0 && s.starts_with(rcwd) && s.len() > rcwd.len() && (s.byte_at(rcwd.len()) == b'/' || s.byte_at(
            rcwd.len(),
        ) == b'\\') {
            s = s.slice(rcwd.len() + 1, s.len());
        } else {
            let rd = p.root_dir.as_str();
            let mut rcut = rd.len();
            while rcut > 0 && rd.byte_at(rcut - 1) != b'/' && rd.byte_at(rcut - 1) != b'\\' {
                rcut -= 1;
            }
            if rcut > 1 {
                let rpar = rd.slice(0, rcut - 1);
                if s.starts_with(rpar) && s.len() > rpar.len() && (s.byte_at(rpar.len()) == b'/' || s.byte_at(
                    rpar.len(),
                ) == b'\\') {
                    s = s.slice(rpar.len() + 1, s.len());
                }
            }
        }
        while s.starts_with("./") {
            s = s.slice(2, s.len());
        }
    }
    return String::from_str(s);
}

fn bc_var_mask(p: &loader::Package, m: usize) u8 {
    let mut mask: u8 = 0;
    let md = p.modules.at(m);
    if md.has_ast {
        let a = p.module_ast_const(m as ModuleId);
        for k in 0..a.attrs.len() {
            let at = a.attrs.at(k);
            if at.kind == AttrKind::ATTR_WHEN as u8 {
                let tt = at.arg;
                if (tt & 0x55u32) != (tt >> 1 & 0x55u32) {
                    mask |= 2u8;
                }
                if (tt & 0x33u32) != (tt >> 2 & 0x33u32) {
                    mask |= 4u8;
                }
                if (tt & 0x0Fu32) != (tt >> 4 & 0x0Fu32) {
                    mask |= 8u8;
                }
            }
        }
    }
    let src = md.source.as_str();
    let len = src.len();
    let sp = src.ptr();
    let mut i: usize = 0;
    while i < len {
        let c = unsafe *(sp + i);
        if c >= b'a' && c <= b'z' || c == b'_' {
            i += 1;
            while i < len {
                let ch = unsafe *(sp + i);
                if ch >= b'a' && ch <= b'z' || ch >= b'A' && ch <= b'Z' || ch >= b'0' && ch <= b'9' || ch == b'_' {
                    i += 1;
                } else {
                    break;
                }
            }
            continue;
        }
        if c >= b'A' && c <= b'Z' {
            if c == b'M' && i + 2 < len && unsafe *(sp + i + 1) == b'"' && unsafe *(sp + i + 2) == b'(' {
                i += 3;
                while i + 1 < len && !(unsafe *(sp + i) == b')' && unsafe *(sp + i + 1) == b'"') {
                    i += 1;
                }
                i = (i + 2).min(len);
                continue;
            }
            let st = i;
            i += 1;
            while i < len {
                let ch = unsafe *(sp + i);
                if ch >= b'A' && ch <= b'Z' || ch >= b'a' && ch <= b'z' || ch >= b'0' && ch <= b'9' || ch == b'_' {
                    i += 1;
                } else {
                    break;
                }
            }
            let n = i - st;
            if n == 4 && c == b'T' && src.slice(st, i) == "TEST" {
                mask |= 2u8;
            } else if n == 7 && (c == b'P' || c == b'L') {
                let w = src.slice(st, i);
                if w == "PROFILE" {
                    mask |= 1u8;
                } else if w == "LOCKDEP" {
                    mask |= 4u8;
                }
            } else if n == 15 && (c == b'O' || c == b'T') {
                let w = src.slice(st, i);
                if w == "OVERFLOW_CHECKS" {
                    mask |= 8u8;
                } else if w == "TARGET_FEATURES" {
                    mask |= 16u8;
                }
            }
            continue;
        }
        if c == b'/' && i + 1 < len {
            let c1 = unsafe *(sp + i + 1);
            if c1 == b'/' {
                i += 2;
                while i < len && unsafe *(sp + i) != b'\n' {
                    i += 1;
                }
                continue;
            }
            if c1 == b'*' {
                i += 2;
                while i + 1 < len && !(unsafe *(sp + i) == b'*' && unsafe *(sp + i + 1) == b'/') {
                    i += 1;
                }
                i = (i + 2).min(len);
                continue;
            }
        }
        if c == b'"' || c == b'\'' {
            let q = c;
            i += 1;
            while i < len {
                let ch = unsafe *(sp + i);
                if ch == b'\\' && i + 1 < len {
                    i += 2;
                    continue;
                }
                i += 1;
                if ch == q {
                    break;
                }
            }
            continue;
        }
        i += 1;
    }
    return mask;
}

fn bc_var_hash(p: &loader::Package, m: usize) u64 {
    let mask = bc_var_mask(p, m);
    if mask == 0 {
        return 0;
    }
    let mut h = FNV_BASIS;
    if (mask & 1u8) != 0 {
        h = skey_mix(skey_mix(h, 0x50524F46u64), str_id(p.profile_name()));
    }
    if (mask & 2u8) != 0 {
        h = skey_mix(skey_mix(h, 0x54455354u64), p.test_build as u64);
    }
    if (mask & 4u8) != 0 {
        h = skey_mix(skey_mix(h, 0x4C4F434Bu64), p.bc_value(BC_LOCKDEP) as u64);
    }
    if (mask & 8u8) != 0 {
        h = skey_mix(skey_mix(h, 0x4F56464Cu64), p.bc_value(BC_OVERFLOW_CHECKS) as u64);
    }
    if (mask & 16u8) != 0 {
        h = skey_mix(skey_mix(skey_mix(h, 0x46454154u64), p.features.w[0]), p.features.w[1]);
    }
    return h;
}

fn seal_record(out: &mut String) {
    let h = str_id(out.as_str());
    out.push_str("!end ");
    push_hex64(out, h);
    out.push_byte(b'\n');
}

fn verify_record<'a>(text: str<'a>) Option<str<'a>> {
    let len = text.len();
    if len < 7 || text.byte_at(len - 1) != b'\n' {
        return None;
    }
    let mut start = len - 1;
    while start > 0 && text.byte_at(start - 1) != b'\n' {
        start -= 1;
    }
    let tail = text.slice(start, len - 1);
    if !tail.starts_with("!end ") {
        return None;
    }
    let want = switch parse_hex64(tail.slice(5, tail.len())) {
        Some(v) => v,
        None => {
            return None;
        },
    };
    let prefix = text.slice(0, start);
    if str_id(prefix) != want {
        return None;
    }
    return Some(prefix);
}

fn type_uses_float(p: &loader::Package, m: ModuleId, ty: TypeId, wflt: loader::LookupHit, depth: u32) bool {
    if ty == TYPE_NONE || !p.modules.at(m as usize).has_ast {
        return false;
    }
    if depth >= 6 {
        return true;
    }
    let a = p.module_ast_const(m);
    let y = a.type_at(ty);
    switch y.kind {
        TypeKind::TYPE_BUILTIN => {
            let bt = y.builtin();
            return bt == BuiltinType::BT_F32 || bt == BuiltinType::BT_F64;
        },
        TypeKind::TYPE_POINTER | TypeKind::TYPE_REFERENCE | TypeKind::TYPE_SLICE => {
            return type_uses_float(p, m, y.as_data.elem, wflt, depth + 1);
        },
        TypeKind::TYPE_ARRAY | TypeKind::TYPE_SIMD => {
            return type_uses_float(p, m, y.as_data.arr.elem, wflt, depth + 1);
        },
        TypeKind::TYPE_INSTANCE => {
            let inst = a.instance(y.as_data.inst);
            if wflt.node != NODE_NONE && inst.module == wflt.mid && inst.decl == wflt.node {
                return true;
            }
            if inst.module as usize < p.modules.len() && p.modules.at(inst.module as usize).path.as_str().starts_with(
                "std::math",
            ) {
                return true;
            }
            for i in 0..inst.n {
                if type_uses_float(p, m, inst.args[i as usize], wflt, depth + 1) {
                    return true;
                }
            }
            return false;
        },
        TypeKind::TYPE_STRUCT | TypeKind::TYPE_ENUM => {
            return y.module as usize < p.modules.len() && p.modules.at(y.module as usize).path.as_str().starts_with(
                "std::math",
            );
        },
        TypeKind::TYPE_FUNCTION => {
            let r = y.rec();
            if r != NO_REC {
                let inst = a.instance(r);
                for i in 0..inst.n {
                    if type_uses_float(p, m, inst.args[i as usize], wflt, depth + 1) {
                        return true;
                    }
                }
            }
            return false;
        },
        _ => {
            return false;
        },
    }
}

fn body_uses_float(p: &loader::Package, b: &irc::CoreBody, wflt: loader::LookupHit) bool {
    for i in 0..b.locals_len() {
        if type_uses_float(p, b.module, b.local(i as irc::LocalId).ty, wflt, 0) {
            return true;
        }
    }
    for i in 0..b.places_len() {
        if type_uses_float(p, b.module, b.place(i as irc::PlaceId).ty, wflt, 0) {
            return true;
        }
    }
    for i in 0..b.consts_len() {
        let c = b.constant(i as irc::ConstId);
        if c.kind == irc::CK_FLOAT || c.kind == irc::CK_FBITS || type_uses_float(p, b.module, c.ty, wflt, 0) {
            return true;
        }
    }
    return false;
}

fn bundled_prove_dir(p: &loader::Package) String {
    let off = stdlib::getenv("SC_NO_CACHE");
    if off != null && unsafe *off != 0 as char {
        return String::new();
    }
    let ov = stdlib::get_env("SC_STD_PROVE_DIR").unwrap_or(String::new());
    if ov.len() != 0 {
        return ov;
    }
    if p.std_root.len() == 0 {
        return String::new();
    }
    let d = loader::join2(loader::dirname_of(&p.std_root), "prove");
    if file_mtime(&d) != 0 {
        return d;
    }
    return String::new();
}

fn std_full_keys(p: &loader::Package, target: i32, mh_id: &Vector<u64>, mod_shell_h: &Vector<u64>, bc_h: &Vector<u64>) (
    Vector<u64>,
    Vector<bool>
) {
    let n = p.modules.len();
    let fmath = p.cg & bman::CG_FAST_MATH;
    let mut cfg = prover_id() ^ 0x5354445F46554C4Cu64;
    let parts: [u64; 5] = [PROVE_CACHE_VERSION, p.arch as u64, target as u64, p.bootstrap as u64, fmath];
    for j in 0..5 {
        cfg = (cfg ^ parts[j]).wrapping_mul(0x100000001b3u64);
    }
    let mut s1 = Vector::<u64>::with_capacity(n);
    let mut s2 = Vector::<u64>::with_capacity(n);
    for m in 0..n {
        let md = p.modules.at(m);
        if p.in_std(m) || in_std_tree(p, m) {
            let bch = bc_h[m];
            let sid = pick(md.tok_id != 0, md.tok_id, md.src_id);
            let f_std = mh_id[m] ^ bch.rotate_left(13) ^ mod_shell_h[m].rotate_left(31);
            s1.push(ch::splitmix(f_std ^ sid ^ 0x5851F42D4C957F2Du64));
            s2.push(ch::splitmix(f_std.wrapping_add(sid).rotate_left(17) ^ 0x14057B7EF767814Fu64));
        } else {
            s1.push(0);
            s2.push(0);
        }
    }
    let bmod = p.build_module;
    let mut pre1 = cfg;
    let mut pre2 = ch::splitmix(cfg);
    for m in 0..n {
        if p.modules.at(m).prelude && m as i32 != bmod {
            pre1 = pre1.wrapping_add(s1[m]);
            pre2 = pre2.wrapping_add(s2[m]);
        }
    }
    let mut fkeys = Vector::<u64>::with_capacity(2 * n);
    let mut fok = Vector::<bool>::with_capacity(n);
    let mut clo = Vector::<Vector<ModuleId>>::with_capacity(n);
    for m in 0..n {
        if p.in_std(m) || in_std_tree(p, m) {
            clo.push(p.import_closure(m as ModuleId));
        } else {
            clo.push(Vector::<ModuleId>::new());
        }
    }
    let mut seen = Vector::<u32>::with_capacity(n);
    seen.resize_default(n);
    let mut work = Vector::<u32>::with_capacity(n);
    for m in 0..n {
        if !p.in_std(m) || !p.modules.at(m).has_ast || m as i32 == bmod {
            fkeys.push(0);
            fkeys.push(0);
            fok.push(false);
            continue;
        }
        let tag = m as u32 + 1;
        work.clear();
        seen.set(m, tag);
        work.push(m as u32);
        let mut all_std = true;
        for _s in 0..n {
            if work.len() == 0 {
                break;
            }
            let x = work.pop().unwrap() as usize;
            for j in 0..clo[x].len() {
                let y = clo[x][j] as usize;
                if y < n && seen[y] != tag {
                    if !p.in_std(y) && !in_std_tree(p, y) {
                        all_std = false;
                        break;
                    }
                    seen.set(y, tag);
                    work.push(y as u32);
                }
            }
            if !all_std {
                break;
            }
        }
        if !all_std {
            fkeys.push(0);
            fkeys.push(0);
            fok.push(false);
            continue;
        }
        let mut k1 = pre1 ^ ch::splitmix(s1[m]);
        let mut k2 = pre2 ^ ch::splitmix(s2[m] ^ 1);
        for y in 0..n {
            if seen[y] == tag && y != m && y as i32 != bmod && !p.modules.at(y).prelude {
                k1 = k1.wrapping_add(s1[y]);
                k2 = k2.wrapping_add(s2[y]);
            }
        }
        fkeys.push(k1);
        fkeys.push(k2);
        fok.push(true);
    }
    return (fkeys, fok);
}

// Compute per-module and per-item (`item_base`) prover cache keys incorporating target ABI, fast-math
// flags, module shape digests, contract/shell hashes, and transitive import closure digests.
fn prove_keys(
    p: &loader::Package,
    keep: &irl::Keep,
    target: i32,
    sh: &tuc::Shapes,
    mh_id: &Vector<u64>,
    sym_map: &irch::SymTable,
    omi: &Map<u64, bool>,
    mod_contract_h: &Vector<u64>,
    mod_shell_h: &Vector<u64>,
    bc_h: &Vector<u64>,
    pre_n: usize,
    item_base: &mut Vector<u64>,
) Vector<u64> {
    let n = p.modules.len();
    let fmath = p.cg & bman::CG_FAST_MATH;
    let mut cfg = prover_id() ^ 0x9E3779B97F4A7C15u64;
    let parts: [u64; 4] = [PROVE_CACHE_VERSION, p.arch as u64, target as u64, p.bootstrap as u64];
    for j in 0..4 {
        cfg = (cfg ^ parts[j]).wrapping_mul(0x100000001b3u64);
    }
    let mut mod_fmath = Vector::<bool>::new();
    if fmath != 0 {
        mod_fmath.reserve(n);
        let wflt = p.prelude_lookup("Float", true);
        for m in 0..n {
            let mp = p.modules.at(m).path.as_str();
            let fm = !p.in_std(m) || wflt.node != NODE_NONE && m == wflt.mid as usize || mp.starts_with("std::math");
            mod_fmath.push(fm);
        }
        for k in 0..keep.kept.len() {
            let b = &keep.kept.at(k).body;
            let bm = b.module as usize;
            if bm < n && !mod_fmath[bm] && body_uses_float(p, b, wflt) {
                mod_fmath.set(bm, true);
            }
        }
    }
    let ceh = tuc::ce_sites(p);
    let cmv = tuc::ce_mod_vals(p);
    cfg = ch::splitmix(cfg ^ ceh[n]);
    let mut omi_mod = Vector::<u64>::with_capacity(n);
    omi_mod.resize_default(n);
    if omi.len() != 0 {
        for k in 0..keep.kept.len() {
            let d = keep.kept.at(k).body.owner;
            let dk = d.module as u64 << 32 | d.node as u64;
            if omi.contains_key(&dk) {
                let ym = d.module as usize;
                let sk0 = sym_map.get(ym, d.node);
                let sk = if sk0 != 0 {
                    sk0
                } else {
                    skey_mix(mh_id[ym], d.node)
                };
                let oh = ch::splitmix(sk ^ 0x4F4D495F53455431u64);
                omi_mod.set(ym, omi_mod[ym].wrapping_add(oh));
            }
        }
    }
    let mut own_ids = Vector::<u64>::with_capacity(n);
    own_ids.resize_default(n);
    let mut nonfn_hs = Vector::<u64>::with_capacity(n);
    nonfn_hs.resize_default(n);
    let mut user_mods = Vector::<usize>::new();
    for m in 0..n {
        let md = p.modules.at(m);
        if md.has_ast && !p.in_std(m) && !in_std_tree(p, m) {
            user_mods.push(m);
        } else {
            own_ids.set(m, pick(md.tok_id != 0, md.tok_id, md.src_id));
            if m < pre_n && m < p.carry.prove_nonfn.len() {
                nonfn_hs.set(m, p.carry.prove_nonfn[m]);
            } else {
                nonfn_hs.set(m, irch::nonfn_mod_hash(p, m));
            }
        }
    }
    if user_mods.len() == 1 || p.jobs <= 1 {
        for j in 0..user_mods.len() {
            let m = user_mods[j];
            let nfh = tuc::canon_nonfn_module_hash(p, m as ModuleId);
            own_ids.set(m, nfh);
            nonfn_hs.set(m, nfh);
        }
    } else if user_mods.len() > 1 {
        let mut mctx = ProveModHashCtx {
            p: p,
            mods: &user_mods,
            own_id: own_ids.index_mut(0),
            nonfn_h: nonfn_hs.index_mut(0),
        };
        let mut mg = sch::Jobs::independent(user_mods.len());
        sch::run_jobs_workers(&mut mg, p.jobs, prove_mod_hash_w, &mut mctx, null);
    }
    let shaped = sh.mh.len() == n;
    let mut h1 = Vector::<u64>::with_capacity(n);
    let mut h2 = Vector::<u64>::with_capacity(n);
    let mut ib1 = Vector::<u64>::with_capacity(n);
    let mut ib2 = Vector::<u64>::with_capacity(n);
    let mut s1 = Vector::<u64>::with_capacity(n);
    let mut s2 = Vector::<u64>::with_capacity(n);
    for m in 0..n {
        let md = p.modules.at(m);
        let bch = bc_h[m];
        let om = omi_mod[m];
        let shh = mod_shell_h[m];
        let mch = mod_contract_h[m];
        let f_own = mh_id[m] ^ ceh[m].rotate_left(7) ^ bch.rotate_left(13) ^ om.rotate_left(23) ^ shh.rotate_left(31);
        let own_id = own_ids[m];
        h1.push(ch::splitmix(f_own ^ own_id));
        h2.push(ch::splitmix(f_own.wrapping_add(own_id).rotate_left(29) ^ 0xD6E8FEB86659FD93u64));
        let nfh = nonfn_hs[m];
        let f_ib = mh_id[m] ^ (ceh[n + 1 + m] ^ cmv[m]).rotate_left(7) ^ bch.rotate_left(13) ^ om.rotate_left(23) ^ shh.rotate_left(
            31,
        );
        ib1.push(ch::splitmix(f_ib ^ nfh ^ 0x4954454D5F3031u64));
        ib2.push(ch::splitmix(f_ib.wrapping_add(nfh).rotate_left(29) ^ 0x4954454D5F3032u64));
        if p.in_std(m) || in_std_tree(p, m) {
            let sid = pick(md.tok_id != 0, md.tok_id, md.src_id);
            let f_std = mh_id[m] ^ bch.rotate_left(13) ^ shh.rotate_left(31);
            s1.push(ch::splitmix(f_std ^ sid ^ 0x5851F42D4C957F2Du64));
            s2.push(ch::splitmix(f_std.wrapping_add(sid).rotate_left(17) ^ 0x14057B7EF767814Fu64));
        } else if shaped && md.has_ast {
            let f_imp = mh_id[m] ^ (ceh[n + 1 + m] ^ cmv[m]).rotate_left(7) ^ bch.rotate_left(13) ^ om.rotate_left(23) ^ (mch ^ shh).rotate_left(
                31,
            );
            s1.push(ch::splitmix(f_imp ^ sh.mh[m] ^ 0x5851F42D4C957F2Du64));
            s2.push(ch::splitmix(f_imp.wrapping_add(sh.mh[m]).rotate_left(17) ^ 0x14057B7EF767814Fu64));
        } else {
            s1.push(h1[m]);
            s2.push(h2[m]);
        }
    }
    let bmod = p.build_module;
    let mut pre1 = cfg;
    let mut pre2 = ch::splitmix(cfg);
    for m in 0..n {
        if p.modules.at(m).prelude && m as i32 != bmod {
            pre1 = pre1.wrapping_add(s1[m]);
            pre2 = pre2.wrapping_add(s2[m]);
        }
    }
    let mut clo = Vector::<Vector<ModuleId>>::with_capacity(n);
    for m in 0..n {
        clo.push(p.import_closure(m as ModuleId));
    }
    let ps = pick(p.prove_steps == prv::DEFAULT_STEP_BUDGET, 0u32, p.prove_steps);
    let cc_on = (p.cg & bman::CG_CONTRACT_CHECKS) != 0;
    let mut keys = Vector::<u64>::with_capacity(2 * n);
    item_base.clear();
    item_base.reserve(2 * n);
    let mut seen = Vector::<u32>::new();
    for _m in 0..n {
        seen.push(0);
    }
    let mut work = Vector::<u32>::with_capacity(n);
    for m in 0..n {
        let tag = m as u32 + 1;
        let mut k1 = pre1 ^ ch::splitmix(h1[m]);
        let mut k2 = pre2 ^ ch::splitmix(h2[m] ^ 1);
        let mut bk1 = pre1 ^ ch::splitmix(ib1[m]);
        let mut bk2 = pre2 ^ ch::splitmix(ib2[m] ^ 1);
        if fmath != 0 && mod_fmath[m] {
            k1 = ch::splitmix(k1 ^ fmath ^ 0x464D4154485F3031u64);
            k2 = ch::splitmix(k2.wrapping_add(fmath ^ 0x464D4154485F3032u64));
            bk1 = ch::splitmix(bk1 ^ fmath ^ 0x464D4154485F3031u64);
            bk2 = ch::splitmix(bk2.wrapping_add(fmath ^ 0x464D4154485F3032u64));
        }
        if !p.in_std(m) {
            if ps != 0 {
                k1 = ch::splitmix(k1 ^ ps as u64);
                k2 = ch::splitmix(k2.wrapping_add(ps));
                bk1 = ch::splitmix(bk1 ^ ps as u64);
                bk2 = ch::splitmix(bk2.wrapping_add(ps));
            }
            if cc_on {
                k1 = ch::splitmix(k1 ^ 0x43435F4F4E5F3031u64);
                k2 = ch::splitmix(k2.wrapping_add(0x43435F4F4E5F3032u64));
                bk1 = ch::splitmix(bk1 ^ 0x43435F4F4E5F3031u64);
                bk2 = ch::splitmix(bk2.wrapping_add(0x43435F4F4E5F3032u64));
            }
        }
        work.clear();
        seen.set(m, tag);
        work.push(m as u32);
        for _s in 0..n {
            if work.len() == 0 {
                break;
            }
            let x = work.pop().unwrap() as usize;
            for j in 0..clo[x].len() {
                let y = clo[x][j] as usize;
                if y < n && seen[y] != tag {
                    seen.set(y, tag);
                    work.push(y as u32);
                }
            }
            if p.mod_refs_ready {
                for y in 0..n {
                    let w = p.mod_refs[x * p.mod_refs_w + y / 64];
                    if (w >> (y % 64) as u64 & 1) != 0 && seen[y] != tag {
                        seen.set(y, tag);
                        work.push(y as u32);
                    }
                }
            }
        }
        for y in 0..n {
            if seen[y] == tag && y != m && y as i32 != bmod && !p.modules.at(y).prelude {
                k1 = k1.wrapping_add(s1[y]);
                k2 = k2.wrapping_add(s2[y]);
                bk1 = bk1.wrapping_add(s1[y]);
                bk2 = bk2.wrapping_add(s2[y]);
            }
        }
        keys.push(k1);
        keys.push(k2);
        item_base.push(bk1);
        item_base.push(bk2);
    }
    return keys;
}

fn read_hash(
    p: &loader::Package,
    beh: &Map<u64, u64>,
    dk_idx: &DefKept,
    body_h: &Vector<u64>,
    shh: &Map<u64, u64>,
    cloh: &Vector<u64>,
    key: u64,
) u64 {
    let bh = tuc::body_hash(p, key);
    if bh == 0 {
        return 0;
    }
    let be = if beh.len() != 0 {
        beh.get(&key).map(|x: &u64| *x).unwrap_or(0)
    } else {
        0
    };
    let mut h = if be == 0 {
        bh
    } else {
        skey_mix(bh, be) | 1
    };
    let node = (key & 0xFFFFFFFF) as NodeId;
    if node == NODE_NONE {
        let dm = (key >> 32) as usize;
        if dm < cloh.len() && cloh[dm] != 0 {
            h = skey_mix(h, cloh[dm]) | 1;
        }
    } else {
        let ih = dk_idx.body_h(body_h, key);
        if ih != 0 {
            h = skey_mix(h, ih) | 1;
        } else if let Some(sh) = shh.get(&key) {
            h = skey_mix(h, *sh) | 1;
        }
    }
    return h;
}

fn read_holds(
    p: &loader::Package,
    beh: &Map<u64, u64>,
    dk_idx: &DefKept,
    body_h: &Vector<u64>,
    shh: &Map<u64, u64>,
    cloh: &Vector<u64>,
    key: u64,
    h: u64,
) bool {
    return h != 0 && read_hash(p, beh, dk_idx, body_h, shh, cloh, key) == h;
}

fn push_hex64(out: &mut String, mut v: u64) {
    if v == 0 {
        out.push_byte(b'0');
        return;
    }
    let mut buf: [u8; 16] = [0; 16];
    let mut len: usize = 0;
    while v != 0 {
        let d = (v & 15) as u8;
        buf[len] = if d < 10 {
            b'0' + d
        } else {
            b'a' + (d - 10)
        };
        len += 1;
        v >>= 4;
    }
    while len > 0 {
        len -= 1;
        out.push_byte(buf[len]);
    }
}

fn item_read_hash(
    p: &loader::Package,
    beh: &Map<u64, u64>,
    dk_idx: &DefKept,
    body_h: &Vector<u64>,
    shh: &Map<u64, u64>,
    cloh: &Vector<u64>,
    sym_map: &irch::SymTable,
    cfh_memo: &mut Map<u64, u64>,
    key: u64,
) u64 {
    let node = (key & 0xFFFFFFFF) as NodeId;
    if node == NODE_NONE {
        return read_hash(p, beh, dk_idx, body_h, shh, cloh, key);
    }
    let sid = sym_map.get_dk(key);
    if sid == 0 {
        return read_hash(p, beh, dk_idx, body_h, shh, cloh, key);
    }
    let be = if beh.len() != 0 {
        beh.get(&key).map(|x: &u64| *x).unwrap_or(0)
    } else {
        0
    };
    let ih = dk_idx.body_h(body_h, key);
    if ih != 0 {
        let mut h = skey_mix(sid, ih) | 1;
        if be != 0 {
            h = skey_mix(h, be) | 1;
        }
        return h;
    }
    if let Some(sh) = shh.get(&key) {
        let mut h = skey_mix(sid, *sh) | 1;
        if be != 0 {
            h = skey_mix(h, be) | 1;
        }
        return h;
    }
    let dm = (key >> 32) as usize;
    if dm >= p.modules.len() || !p.modules.at(dm).has_ast {
        return 0;
    }
    let a = p.module_ast_const(dm as ModuleId);
    if Ast::in_body(node) || !a.valid(node) || a.at_const(node).kind != NodeKind::NODE_FUNCTION {
        return 0;
    }
    let cfh = if let Some(cached) = cfh_memo.get(&key) {
        *cached
    } else {
        let v = tuc::canon_fn_hash(p, dm as ModuleId, node, true);
        cfh_memo.insert(key, v);
        v
    };
    let mut h = skey_mix(sid, cfh) | 1;
    if be != 0 {
        h = skey_mix(h, be) | 1;
    }
    return h;
}

fn is_transparent_spec_def(p: &loader::Package, d: DefId) bool {
    if d.node == NODE_NONE || (d.node & NODE_BODY) != 0 || d.module as usize >= p.modules.len() {
        return false;
    }
    if !p.modules.at(d.module as usize).has_ast {
        return false;
    }
    let a = p.module_ast_const(d.module);
    if !a.valid(d.node) || a.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
        return false;
    }
    return a.ext(d.node).function.is_spec() && a.attr_of(d.node, AttrKind::ATTR_OPAQUE) == null;
}

fn collect_body_refs(b: &irc::CoreBody, out: &mut Vector<DefId>) {
    out.clear_copy();
    for bi in 0..b.blocks_len() {
        let t = b.block_ref(bi as u32).term;
        if (t.kind == irc::TM_CALL || t.kind == irc::TM_ASSERT) && t.callee.node != NODE_NONE && (t.callee.node & NODE_BODY) == 0 {
            out.push(t.callee);
        }
    }
    for ci in 0..b.consts_len() {
        let c = b.constant(ci as u32);
        if c.kind == irc::CK_ITEM && c.item.node != NODE_NONE && (c.item.node & NODE_BODY) == 0 {
            out.push(c.item);
        }
    }
    for li in 0..b.locals_len() {
        let l = b.local(li as u32);
        if l.item.node != NODE_NONE && (l.item.node & NODE_BODY) == 0 {
            out.push(l.item);
        }
    }
}

fn transparent_spec_trans_hash(
    p: &loader::Package,
    keep: &irl::Keep,
    sym_map: &irch::SymTable,
    mh_id: &Vector<u64>,
    beh: &Map<u64, u64>,
    dk_idx: &DefKept,
    body_h: &Vector<u64>,
    contract_h: &Vector<u64>,
    shell_h_map: &Map<u64, u64>,
    memo: &mut Map<u64, u64>,
    root_dk: u64,
) u64 {
    if let Some(v) = memo.get(&root_dk) {
        return *v;
    }
    let mut vis = Set::<u64>::new();
    let mut q = Vector::<u64>::new();
    let mut refs = Vector::<DefId>::new();
    vis.insert(root_dk);
    q.push(root_dk);
    let mut acc: u64 = 0;
    let mut qi: usize = 0;
    while qi < q.len() {
        let cur = q[qi];
        qi += 1;
        let cm = (cur >> 32) as usize;
        let cn = (cur & 0xFFFFFFFF) as NodeId;
        let sk0 = sym_map.get(cm, cn);
        let sk = if sk0 != 0 {
            sk0
        } else {
            skey_mix(mh_id[cm], cn)
        };
        let ki = dk_idx.get(cur);
        let bh = if ki != u32::MAX {
            body_h[ki as usize]
        } else {
            0
        };
        let ch_v = if ki != u32::MAX {
            contract_h[ki as usize]
        } else {
            0
        };
        let be = if beh.len() != 0 {
            beh.get(&cur).map(|x: &u64| *x).unwrap_or(0)
        } else {
            0
        };
        acc = acc.wrapping_add(ch::splitmix(sk ^ bh ^ ch_v.rotate_left(17) ^ be.rotate_left(31) ^ 0x535045435F3031u64));
        if ki != u32::MAX {
            collect_body_refs(&keep.kept.at(ki as usize).body, &mut refs);
            for j in 0..refs.len() {
                let d = refs[j];
                let dk = d.module as u64 << 32 | d.node as u64;
                let dsk0 = sym_map.get(d.module as usize, d.node);
                let dsk = if dsk0 != 0 {
                    dsk0
                } else {
                    skey_mix(mh_id[d.module as usize], d.node)
                };
                let mut dch = dk_idx.contract_h(contract_h, dk);
                if dch == 0 && shell_h_map.len() != 0 {
                    dch = shell_h_map.get(&dk).map(|x: &u64| *x).unwrap_or(0);
                }
                acc = acc.wrapping_add(ch::splitmix(dsk ^ dch ^ 0x535045435F4354u64));
                if is_transparent_spec_def(p, d) && !vis.contains(&dk) {
                    vis.insert(dk);
                    q.push(dk);
                }
            }
        }
    }
    let out = acc | 1;
    memo.insert(root_dk, out);
    return out;
}

fn lookup_mod_file(by_file: &Map<u64, usize>, mnames: &Vector<String>, file: str) usize {
    if let Some(m) = by_file.get(&fnv_cont(FNV_BASIS, file)) {
        if mnames.at(*m).as_str() == file {
            return *m;
        }
    }
    return usize::MAX;
}

// Run contract verification with two-level disk caching (module-level and per-item SCC caches):
// check bundled/user cache hits, invoke `prv::prove_package` only on cache-miss items, collect
// proved optimization `facts`, and persist fresh cache entries. Returns true when all obligations pass.
fn prove_cached(
    p: &mut loader::Package,
    keep: &irl::Keep,
    comp: &Vector<u32>,
    target: i32,
    tstat: bool,
    facts: &mut Vector<u64>,
    sh: &tuc::Shapes,
    ws_cfg: *mut WsSaveCfg,
) bool {
    if !prv::any_contracts(p) {
        return true;
    }
    let n = p.modules.len();
    let mut skip = Vector::<bool>::with_capacity(n);
    skip.resize_default(n);
    let bundled = bundled_prove_dir(p);
    let tree_cache = p.gen_root.len() != 0 && prover_id() != 0;
    let shared_wr = p.prove_dir.len() != 0 && prover_id() != 0;
    let cache = tree_cache || shared_wr || bundled.len() != 0 && prover_id() != 0;
    let full_std_only = loader::full_std_active();
    let omi = prv::omi_set_of(p, keep);
    let mut mnames = Vector::<String>::with_capacity(n);
    let mut mh_id = Vector::<u64>::with_capacity(n);
    let mut by_file = Map::<u64, usize>::new();
    let beh = if cache {
        tuc::body_evals(p)
    } else {
        Map::<u64, u64>::new()
    };
    if cache {
        let cwd = process::current_dir().unwrap_or(String::new());
        let rcwd = if cwd.len() != 0 {
            loader::real_path_of(&cwd)
        } else {
            String::new()
        };
        for m in 0..n {
            let nm = prove_mod_name(p, m, &cwd, &rcwd);
            let h = fnv_cont(FNV_BASIS, &nm);
            by_file.insert(h, m);
            mh_id.push(h);
            mnames.push(nm);
        }
    }
    let mut body_h = Vector::<u64>::new();
    let mut contract_h = Vector::<u64>::new();
    let mut mod_contract_h = Vector::<u64>::new();
    let mut mod_shell_h = Vector::<u64>::new();
    let mut mod_clo_body_h = Vector::<u64>::new();
    let mut shell_h_map = Map::<u64, u64>::new();
    let mut std_contract_h = Map::<u64, u64>::new();
    let mut pre_n: usize = 0;
    if cache && p.carry.prove_mh.len() > 0 && p.carry.prove_mh.len() <= n {
        let cand = p.carry.prove_mh.len();
        let mut ok_pre = true;
        for m in 0..cand {
            if mh_id[m] != p.carry.prove_mh[m] {
                ok_pre = false;
                break;
            }
        }
        if ok_pre {
            pre_n = cand;
        }
    }
    let sym_map = if cache {
        irch::build_sym_table(p, &mh_id, pre_n)
    } else {
        irch::SymTable::new()
    };
    let mut def_kept = if cache {
        DefKept::from_sym(&sym_map)
    } else {
        DefKept {
            mod_off: Vector::<u32>::new(),
            mod_len: Vector::<u32>::new(),
            slots: Vector::<u32>::new(),
            extra: Map::<u64, u32>::new(),
        }
    };
    if cache {
        let nk = keep.kept.len();
        body_h.resize_default(nk);
        contract_h.resize_default(nk);
        if nk != 0 {
            let mut mod_ix = Vector::<usize>::with_capacity(n);
            for _m in 0..n {
                mod_ix.push(usize::MAX);
            }
            let mut buckets = Vector::<Vector<usize>>::new();
            for k in 0..nk {
                let bm = keep.kept.at(k).body.module as usize;
                let mut bi = mod_ix[bm];
                if bi == usize::MAX || buckets.at(bi).len() >= 64 {
                    bi = buckets.len();
                    mod_ix.set(bm, bi);
                    buckets.push(Vector::<usize>::new());
                }
                buckets.index_mut(bi).push(k);
            }
            let mut hctx = ProveHashCtx {
                p: p,
                keep: keep,
                mh_id: &mh_id,
                sym_map: &sym_map,
                buckets: &buckets,
                body_h: body_h.index_mut(0),
                contract_h: contract_h.index_mut(0),
            };
            let mut hg = sch::Jobs::independent(buckets.len());
            for j in 0..buckets.len() {
                hg.cost.set(j, buckets.at(j).len() as u64);
            }
            hg.sort_cost = true;
            sch::run_jobs_workers(&mut hg, p.jobs, prove_hash_job_w, &mut hctx, null);
        }
        mod_contract_h.resize_default(n);
        mod_shell_h.resize_default(n);
        mod_clo_body_h.resize_default(n);
        for k in 0..nk {
            let b = &keep.kept.at(k).body;
            let om = b.owner.module as usize;
            let bh = body_h[k];
            let ch_v = contract_h[k];
            let dk = b.owner.module as u64 << 32 | b.owner.node as u64;
            if (b.owner.node & NODE_BODY) == 0 {
                def_kept.set(dk, k as u32);
                if om < n && p.modules.at(om).has_ast {
                    let a = p.module_ast_const(b.owner.module);
                    if a.past_decls(b.owner.node) && a.valid(b.owner.node) && a.at_const(b.owner.node).kind != NodeKind::NODE_FUNCTION {
                        mod_clo_body_h.set(om, mod_clo_body_h[om].wrapping_add(ch::splitmix(bh ^ 0x434C4F5F3031u64)));
                    }
                }
            } else if om < n {
                mod_clo_body_h.set(om, mod_clo_body_h[om].wrapping_add(ch::splitmix(bh ^ 0x434C4F5F3031u64)));
            }
            if ch_v != 0 && om < n {
                if p.in_std(om) || in_std_tree(p, om) {
                    std_contract_h.insert(dk, ch_v);
                } else {
                    let sk0 = sym_map.get(om, b.owner.node);
                    let sk = if sk0 != 0 {
                        sk0
                    } else {
                        skey_mix(mh_id[om], b.owner.node)
                    };
                    let mh = ch::splitmix(sk ^ ch_v ^ 0x434F4E545F3031u64);
                    mod_contract_h.set(om, mod_contract_h[om].wrapping_add(mh));
                }
            }
        }
        let mut shell_start: usize = 0;
        if pre_n > 0 && p.carry.prove_shell_h.len() == pre_n {
            for m in 0..pre_n {
                mod_shell_h.set(m, p.carry.prove_shell_h[m]);
            }
            let mut si: usize = 0;
            while si + 1 < p.carry.prove_shells.len() {
                shell_h_map.insert(p.carry.prove_shells[si], p.carry.prove_shells[si + 1]);
                si += 2;
            }
            shell_start = pre_n;
        }
        let mut seen_sh = Set::<NodeId>::new();
        for m in shell_start..n {
            if !p.modules.at(m).has_ast {
                continue;
            }
            let a = p.module_ast_const(m as ModuleId);
            if a.contracts.len() == 0 {
                continue;
            }
            seen_sh.clear();
            let mut tcache = Map::<u32, u64>::new();
            for j in 0..a.contracts.len() {
                let o = a.contracts.at(j).owner;
                if (o & NODE_BODY) != 0 || a.at_const(o).kind != NodeKind::NODE_FUNCTION || a.ext(o).function.body != NODE_NONE {
                    continue;
                }
                if seen_sh.contains(&o) {
                    continue;
                }
                seen_sh.insert(o);
                let mut lw = irl::Lowerer::new(p, m as ModuleId, o);
                if !lw.lower_fn(o) {
                    continue;
                }
                let sh_h = irch::body_hash(p, &lw.body, &mh_id, &sym_map, &mut tcache);
                let sk_dk = m as u64 << 32 | o as u64;
                shell_h_map.insert(sk_dk, sh_h);
                let sk0 = sym_map.get(m, o);
                let sk = if sk0 != 0 {
                    sk0
                } else {
                    skey_mix(mh_id[m], o)
                };
                let mh = ch::splitmix(sk ^ sh_h ^ 0x5348454C4C5F3031u64);
                mod_shell_h.set(m, mod_shell_h[m].wrapping_add(mh));
            }
        }
    }
    let mut bc_h = Vector::<u64>::new();
    if cache && n != 0 {
        bc_h.resize_default(n);
        if p.jobs > 1 && n > 1 {
            let mut bctx = ProveBcHashCtx { p: p, out: bc_h.index_mut(0) };
            let mut bg = sch::Jobs::independent(n);
            sch::run_jobs_workers(&mut bg, p.jobs, prove_bc_hash_w, &mut bctx, null);
        } else {
            for m in 0..n {
                bc_h.set(m, bc_var_hash(p, m));
            }
        }
    }
    let mut item_base = Vector::<u64>::new();
    let mut keys = if cache {
        prove_keys(
            p,
            keep,
            target,
            sh,
            &mh_id,
            &sym_map,
            &omi,
            &mod_contract_h,
            &mod_shell_h,
            &bc_h,
            pre_n,
            &mut item_base,
        )
    } else {
        Vector::<u64>::new()
    };
    let (fkeys, fok) = if cache {
        std_full_keys(p, target, &mh_id, &mod_shell_h, &bc_h)
    } else {
        (Vector::<u64>::new(), Vector::<bool>::new())
    };
    if cache {
        if ws_cfg != null && (p.cg & bman::CG_FAST_MATH) == 0 {
            unsafe {
                (*ws_cfg).prove_base_k = keys.clone();
                (*ws_cfg).prove_std_ch = std_contract_h.clone();
            }
        }
        let mut members = Map::<u32, u64>::new();
        for k in 0..keep.kept.len() {
            if k < comp.len() && comp[k] != recur::NONE {
                let o = keep.kept.at(k).body.owner;
                let h = ch::splitmix(skey_mix(mh_id[o.module as usize], o.node) ^ body_h[k] ^ 0x632BE59BD9B4E019u64);
                let c = members.get(&comp[k]).map(|x: &u64| *x).unwrap_or(0);
                members.insert(comp[k], c.wrapping_add(h));
            }
        }
        let mut seen_sc = Set::<u64>::new();
        for k in 0..keep.kept.len() {
            let b = &keep.kept.at(k).body;
            let m = b.module as usize;
            let mut h = ch::splitmix(skey_mix(mh_id[b.owner.module as usize], b.owner.node) ^ body_h[k]);
            if k < comp.len() && comp[k] != recur::NONE {
                h = h ^ ch::splitmix(members.get(&comp[k]).map(|x: &u64| *x).unwrap_or(0));
            }
            if std_contract_h.len() != 0 {
                let mut sc: u64 = 0;
                for bi in 0..b.blocks_len() {
                    let t = b.block_ref(bi as u32).term;
                    if t.kind == irc::TM_CALL && t.callee.node != NODE_NONE && (t.callee.node & NODE_BODY) == 0 {
                        let ck = t.callee.module as u64 << 32 | t.callee.node as u64;
                        if !seen_sc.contains(&ck) {
                            if let Some(sv) = std_contract_h.get(&ck) {
                                seen_sc.insert(ck);
                                sc = sc.wrapping_add(
                                    ch::splitmix(skey_mix(mh_id[t.callee.module as usize], t.callee.node) ^ *sv),
                                );
                            }
                        }
                    }
                }
                if sc != 0 {
                    seen_sc.clear();
                    h = h ^ ch::splitmix(sc ^ 0x5354445F43543031u64);
                }
            }
            keys.set(2 * m, keys[2 * m].wrapping_add(h));
            keys.set(2 * m + 1, keys[2 * m + 1].wrapping_add(ch::splitmix(h ^ 0xC2B2AE3D27D4EB4Fu64)));
        }
    }
    let mut reads = Vector::<Vector<u64>>::with_capacity(n);
    for _m in 0..n {
        reads.push(Vector::<u64>::new());
    }
    let path = if tree_cache {
        build_out_path(&p.gen_root, PROVE_RECORD, "")
    } else {
        String::new()
    };
    if tree_cache {
        let old_raw = loader::read_file(&path).unwrap_or(String::new());
        if let Some(old) = verify_record(&old_raw) {
            let mut have = Map::<u64, u64>::new();
            let mut bad = Set::<u64>::new();
            let mut kreads = Map::<u64, Vector<u64>>::new();
            for line in old.split("\n") {
                if line.len() == 0 || line.starts_with("p ") {
                    continue;
                }
                if line.starts_with("@d ") {
                    let r0 = line.slice(3, line.len());
                    let s0 = r0.find(" ");
                    if s0 < 0 {
                        continue;
                    }
                    let r1 = r0.slice(s0 as usize + 1, r0.len());
                    let s1 = r1.find(" ");
                    if s1 < 0 {
                        continue;
                    }
                    let r2 = r1.slice(s1 as usize + 1, r1.len());
                    let s2 = r2.find(" ");
                    if s2 < 0 {
                        continue;
                    }
                    let file = r2.slice(s2 as usize + 1, r2.len());
                    switch (
                        parse_hex64(r0.slice(0, s0 as usize)),
                        parse_hex64(r1.slice(0, s1 as usize)),
                        parse_hex64(r2.slice(0, s2 as usize))
                    ) {
                        (Some(k1), Some(node), Some(h)) => {
                            let dm = lookup_mod_file(&by_file, &mnames, file);
                            if dm == usize::MAX {
                                bad.insert(k1);
                                continue;
                            }
                            let key = dm as u64 << 32 | node;
                            if !read_holds(p, &beh, &def_kept, &body_h, &shell_h_map, &mod_clo_body_h, key, h) {
                                bad.insert(k1);
                            }
                            if let Some(v) = kreads.get_mut(&k1) {
                                v.push(key);
                            } else {
                                let mut v = Vector::<u64>::new();
                                v.push(key);
                                kreads.insert(k1, v);
                            }
                        },
                        _ => {},
                    }
                    continue;
                }
                let f = line.find(" ");
                if f < 0 {
                    continue;
                }
                let at = f as usize;
                switch (parse_hex64(line.slice(0, at)), parse_hex64(line.slice(at + 1, line.len()))) {
                    (Some(a), Some(b)) => {
                        have.insert(a, b);
                    },
                    _ => {},
                }
            }
            for m in 0..n {
                switch have.get(&keys[2 * m]) {
                    Some(b) => skip.set(m, *b == keys[2 * m + 1] && !bad.contains(&keys[2 * m])),
                    None => {},
                }
                if skip[m] {
                    if let Some(v) = kreads.get(&keys[2 * m]) {
                        reads.set(m, v.clone());
                    }
                }
            }
            let mut key_mod = Map::<u64, usize>::new();
            for m in 0..n {
                if skip[m] {
                    key_mod.insert(keys[2 * m], m);
                }
            }
            for line in old.split("\n") {
                if !line.starts_with("p ") {
                    continue;
                }
                let r0 = line.slice(2, line.len());
                let s0 = r0.find(" ");
                if s0 < 0 {
                    continue;
                }
                let r1 = r0.slice(s0 as usize + 1, r0.len());
                let s1 = r1.find(" ");
                if s1 < 0 {
                    continue;
                }
                let r2 = r1.slice(s1 as usize + 1, r1.len());
                let s2 = r2.find(" ");
                if s2 < 0 {
                    continue;
                }
                let file = r2.slice(s2 as usize + 1, r2.len());
                switch (
                    parse_hex64(r0.slice(0, s0 as usize)),
                    parse_hex64(r1.slice(0, s1 as usize)),
                    parse_hex64(r2.slice(0, s2 as usize))
                ) {
                    (Some(k1), Some(node), Some(pay)) => {
                        if !key_mod.contains_key(&k1) {
                            continue;
                        }
                        let om = lookup_mod_file(&by_file, &mnames, file);
                        if om == usize::MAX {
                            continue;
                        }
                        if let Some(k) = keep.ix.get(&skey_mix(0, om as u64 << 32 | node)) {
                            if (*k) as usize < keep.kept.len() && fact_valid(&keep.kept.at((*k) as usize).body, pay) {
                                facts.push(*k << 32 | pay);
                            }
                        }
                    },
                    _ => {},
                }
            }
        }
    }
    let shared = shared_wr;
    if shared {
        let mut rec_ms = Vector::<usize>::new();
        let mut rec_paths = Vector::<String>::new();
        for m in 0..n {
            if !skip[m] {
                rec_ms.push(m);
                rec_paths.push(shared_record(p, keys[2 * m], keys[2 * m + 1]));
            }
        }
        let mut r_ok = Vector::<bool>::new();
        let mut r_data = Vector::<Vector<u8>>::new();
        if rec_paths.len() >= 32 && bfs::read_files(&rec_paths, &mut r_ok, &mut r_data) {
            for q in 0..rec_ms.len() {
                if !r_ok[q] {
                    continue;
                }
                let m = rec_ms[q];
                let d = r_data.at(q);
                let raw_s = unsafe str::from_raw(d.as_ptr(), d.len());
                if let Some(text) = verify_record(raw_s) {
                    let mut rs = Vector::<u64>::new();
                    if shared_reads(
                        p,
                        &beh,
                        &def_kept,
                        &body_h,
                        &shell_h_map,
                        &mod_clo_body_h,
                        &by_file,
                        &mnames,
                        text,
                        &mut rs,
                    ) {
                        skip.set(m, true);
                        reads.set(m, rs);
                        shared_facts(keep, &by_file, &mnames, text, facts);
                    }
                }
            }
        } else {
            for q in 0..rec_ms.len() {
                let m = rec_ms[q];
                if let Some(raw_text) = loader::read_file(rec_paths.at(q).as_str()) {
                    if let Some(text) = verify_record(&raw_text) {
                        let mut rs = Vector::<u64>::new();
                        if shared_reads(
                            p,
                            &beh,
                            &def_kept,
                            &body_h,
                            &shell_h_map,
                            &mod_clo_body_h,
                            &by_file,
                            &mnames,
                            text,
                            &mut rs,
                        ) {
                            skip.set(m, true);
                            reads.set(m, rs);
                            shared_facts(keep, &by_file, &mnames, text, facts);
                        }
                    }
                }
            }
        }
    }
    if cache {
        for pass in 0..2 {
            let dir = if pass == 0 {
                p.prove_dir.as_str()
            } else {
                bundled.as_str()
            };
            if dir.len() == 0 {
                continue;
            }
            let mut f_ms = Vector::<usize>::new();
            let mut f_paths = Vector::<String>::new();
            for m in 0..n {
                if !skip[m] && fok[m] {
                    f_ms.push(m);
                    f_paths.push(record_in_dir(dir, fkeys[2 * m], fkeys[2 * m + 1]));
                }
            }
            if f_ms.len() == 0 {
                continue;
            }
            let mut r_ok = Vector::<bool>::new();
            let mut r_data = Vector::<Vector<u8>>::new();
            if f_paths.len() >= 32 && bfs::read_files(&f_paths, &mut r_ok, &mut r_data) {
                for q in 0..f_ms.len() {
                    if !r_ok[q] {
                        continue;
                    }
                    let m = f_ms[q];
                    let d = r_data.at(q);
                    let raw_s = unsafe str::from_raw(d.as_ptr(), d.len());
                    if let Some(text) = verify_record(raw_s) {
                        skip.set(m, true);
                        shared_facts(keep, &by_file, &mnames, text, facts);
                    }
                }
            } else {
                for q in 0..f_ms.len() {
                    let m = f_ms[q];
                    if let Some(raw_text) = loader::read_file(f_paths.at(q).as_str()) {
                        if let Some(text) = verify_record(&raw_text) {
                            skip.set(m, true);
                            shared_facts(keep, &by_file, &mnames, text, facts);
                        }
                    }
                }
            }
        }
    }
    let nk = keep.kept.len();
    let mut any_unskipped = false;
    for m in 0..n {
        if !skip[m] {
            any_unskipped = true;
            break;
        }
    }
    let use_item_cache = tree_cache && any_unskipped && p.proof_only.len() == 0 && !full_std_only && nk != 0;
    let mut skip_body = Vector::<bool>::new();
    let mut item_elig = Vector::<bool>::new();
    let mut item_k1 = Vector::<u64>::new();
    let mut item_k2 = Vector::<u64>::new();
    let mut item_reads = Vector::<Vector<u64>>::new();
    let mut item_facts = Vector::<u64>::new();
    let mut item_hits: usize = 0;
    let mut item_total: usize = 0;
    if use_item_cache {
        skip_body.resize_default(nk);
        item_elig.resize_default(nk);
        item_k1.resize_default(nk);
        item_k2.resize_default(nk);
        item_reads.reserve(nk);
        for _k in 0..nk {
            item_reads.push(Vector::<u64>::new());
        }
        let mut scc_members = Map::<u32, u64>::new();
        for k in 0..nk {
            if k < comp.len() && comp[k] != recur::NONE {
                let o = keep.kept.at(k).body.owner;
                let sk0 = sym_map.get(o.module as usize, o.node);
                let sk = if sk0 != 0 {
                    sk0
                } else {
                    skey_mix(mh_id[o.module as usize], o.node)
                };
                let h = ch::splitmix(sk ^ body_h[k] ^ contract_h[k].rotate_left(19) ^ 0x632BE59BD9B4E019u64);
                let c = scc_members.get(&comp[k]).map(|x: &u64| *x).unwrap_or(0);
                scc_members.insert(comp[k], c.wrapping_add(h));
            }
        }
        if p.jobs > 1 && nk >= 128 {
            let mut ik_buckets = Vector::<Vector<usize>>::new();
            let mut cur_b = Vector::<usize>::with_capacity(64);
            for k in 0..nk {
                let b = &keep.kept.at(k).body;
                if b.blocks_len() == 0 || skip[b.module as usize] {
                    continue;
                }
                cur_b.push(k);
                if cur_b.len() >= 64 {
                    ik_buckets.push(replace(&mut cur_b, Vector::<usize>::with_capacity(64)));
                }
            }
            if cur_b.len() != 0 {
                ik_buckets.push(cur_b);
            }
            if ik_buckets.len() != 0 {
                let mut ikctx = ProveItemKeyCtx {
                    p: p,
                    keep: keep,
                    comp: comp,
                    skip: &skip,
                    mh_id: &mh_id,
                    sym_map: &sym_map,
                    beh: &beh,
                    dk_idx: &def_kept,
                    body_h: &body_h,
                    contract_h: &contract_h,
                    shell_h_map: &shell_h_map,
                    scc_members: &scc_members,
                    item_base: &item_base,
                    buckets: &ik_buckets,
                    item_elig: item_elig.index_mut(0),
                    item_k1: item_k1.index_mut(0),
                    item_k2: item_k2.index_mut(0),
                };
                let mut ikg = sch::Jobs::independent(ik_buckets.len());
                sch::run_jobs_workers(&mut ikg, p.jobs, prove_item_key_w, &mut ikctx, null);
            }
            for k in 0..nk {
                if item_elig[k] {
                    item_total += 1;
                }
            }
        } else {
            let mut spec_memo = Map::<u64, u64>::new();
            let mut refs = Vector::<DefId>::new();
            let mut ref_dks = Vector::<u64>::new();
            for k in 0..nk {
                let mut k1: u64 = 0;
                let mut k2: u64 = 0;
                if prove_item_key_one(
                    p,
                    keep,
                    comp,
                    &skip,
                    &mh_id,
                    &sym_map,
                    &beh,
                    &def_kept,
                    &body_h,
                    &contract_h,
                    &shell_h_map,
                    &scc_members,
                    &item_base,
                    &mut spec_memo,
                    &mut refs,
                    &mut ref_dks,
                    k,
                    &mut k1,
                    &mut k2,
                ) {
                    item_total += 1;
                    item_elig.set(k, true);
                    item_k1.set(k, k1);
                    item_k2.set(k, k2);
                }
            }
        }
        let mut k1_to_k = Map::<u64, usize>::new();
        let mut k1_built = false;
        let mut sym_to_def = Map::<u64, u64>::new();
        let mut sym_rev_built = false;
        let mut cfh_memo = Map::<u64, u64>::new();
        for m in 0..n {
            if skip[m] {
                continue;
            }
            let mpath = prove_items_mod_path(&p.gen_root, mh_id[m]);
            let old_items_raw = loader::read_file(&mpath).unwrap_or(String::new());
            if let Some(old_items) = verify_record(&old_items_raw) {
                if !k1_built {
                    k1_built = true;
                    for k in 0..nk {
                        if item_elig[k] {
                            k1_to_k.insert(item_k1[k], k);
                        }
                    }
                }
                let mut active = false;
                let mut cur_k: usize = 0;
                let mut cur_bad = false;
                let mut cur_reads = Vector::<u64>::new();
                let mut cur_facts = Vector::<u64>::new();
                for line in old_items.split("\n") {
                    if line.len() == 0 {
                        continue;
                    }
                    if line.starts_with("i ") {
                        if active && !cur_bad {
                            commit_prove_item(
                                &keep.kept.at(cur_k).body,
                                cur_k,
                                &mut cur_reads,
                                &cur_facts,
                                &mut skip_body,
                                &mut item_hits,
                                &mut item_reads,
                                facts,
                                &mut item_facts,
                            );
                        }
                        active = false;
                        cur_bad = false;
                        cur_reads.clear_copy();
                        cur_facts.clear_copy();
                        let r0 = line.slice(2, line.len());
                        let s0 = r0.find(" ");
                        if s0 < 0 {
                            continue;
                        }
                        switch (parse_hex64(r0.slice(0, s0 as usize)), parse_hex64(r0.slice(s0 as usize + 1, r0.len()))) {
                            (Some(k1), Some(k2)) => {
                                if let Some(k) = k1_to_k.get(&k1) {
                                    if keep.kept.at(*k).body.module as usize == m && item_k2[*k] == k2 {
                                        active = true;
                                        cur_k = *k;
                                    }
                                }
                            },
                            _ => {},
                        }
                    } else if active && !cur_bad && line.starts_with("@id ") {
                        let r1 = line.slice(4, line.len());
                        if r1.starts_with("s ") {
                            let t0 = r1.slice(2, r1.len());
                            let sp = t0.find(" ");
                            if sp < 0 {
                                cur_bad = true;
                                continue;
                            }
                            if !sym_rev_built {
                                sym_to_def = sym_map.build_rev();
                                sym_rev_built = true;
                            }
                            switch (
                                parse_hex64(t0.slice(0, sp as usize)),
                                parse_hex64(t0.slice(sp as usize + 1, t0.len()))
                            ) {
                                (Some(dep_sym), Some(h)) => {
                                    if let Some(dk) = sym_to_def.get(&dep_sym) {
                                        let cur_h = item_read_hash(
                                            p,
                                            &beh,
                                            &def_kept,
                                            &body_h,
                                            &shell_h_map,
                                            &mod_clo_body_h,
                                            &sym_map,
                                            &mut cfh_memo,
                                            *dk,
                                        );
                                        if h == 0 || cur_h != h {
                                            cur_bad = true;
                                        } else {
                                            cur_reads.push(*dk);
                                        }
                                    } else {
                                        cur_bad = true;
                                    }
                                },
                                _ => {
                                    cur_bad = true;
                                },
                            }
                        } else if r1.starts_with("n ") {
                            let t0 = r1.slice(2, r1.len());
                            let sp0 = t0.find(" ");
                            if sp0 < 0 {
                                cur_bad = true;
                                continue;
                            }
                            let t1 = t0.slice(sp0 as usize + 1, t0.len());
                            let sp1 = t1.find(" ");
                            if sp1 < 0 {
                                cur_bad = true;
                                continue;
                            }
                            let file = t1.slice(sp1 as usize + 1, t1.len());
                            switch (parse_hex64(t0.slice(0, sp0 as usize)), parse_hex64(t1.slice(0, sp1 as usize))) {
                                (Some(node), Some(h)) => {
                                    let dm = lookup_mod_file(&by_file, &mnames, file);
                                    if dm == usize::MAX {
                                        cur_bad = true;
                                        continue;
                                    }
                                    let dk = dm as u64 << 32 | node;
                                    let cur_h = item_read_hash(
                                        p,
                                        &beh,
                                        &def_kept,
                                        &body_h,
                                        &shell_h_map,
                                        &mod_clo_body_h,
                                        &sym_map,
                                        &mut cfh_memo,
                                        dk,
                                    );
                                    if h == 0 || cur_h != h {
                                        cur_bad = true;
                                    } else {
                                        cur_reads.push(dk);
                                    }
                                },
                                _ => {
                                    cur_bad = true;
                                },
                            }
                        } else {
                            cur_bad = true;
                        }
                    } else if active && !cur_bad && line.starts_with("ip ") {
                        if let Some(pay) = parse_hex64(line.slice(3, line.len())) {
                            cur_facts.push(pay);
                        }
                    }
                }
                if active && !cur_bad {
                    commit_prove_item(
                        &keep.kept.at(cur_k).body,
                        cur_k,
                        &mut cur_reads,
                        &cur_facts,
                        &mut skip_body,
                        &mut item_hits,
                        &mut item_reads,
                        facts,
                        &mut item_facts,
                    );
                }
            }
        }
    }
    let mut held = Vector::<bool>::with_capacity(n);
    held.resize_default(n);
    let mut fresh = Vector::<u64>::new();
    let mut walked = Vector::<Vector<u64>>::new();
    let mut body_reads = Vector::<Vector<u64>>::new();
    let mut body_held = Vector::<bool>::new();
    let mut warned: u32 = 0;
    let mut pl = loader::ProofLint { spent: 0, hints: Vector::<loader::ProofHint>::new() };
    let sb_slice: []bool = if use_item_cache {
        skip_body.as_slice()
    } else {
        skip_body.as_slice()[0..0]
    };
    let ok = run_prove_kept(
        p,
        keep,
        comp,
        &skip,
        sb_slice,
        Some(&omi),
        &mut held,
        &mut fresh,
        &mut walked,
        use_item_cache,
        &mut body_reads,
        &mut body_held,
        &mut warned,
        &mut pl,
    );
    for m in 0..n {
        if !skip[m] && m < walked.len() {
            let mut own = Vector::<u64>::new();
            for j in 0..walked[m].len() {
                let r = walked[m][j];
                if (r >> 32) as usize != m || (r & 0xFFFFFFFF) as NodeId == NODE_NONE {
                    own.push(r);
                }
            }
            if use_item_cache && item_hits != 0 {
                for k in 0..nk {
                    if skip_body[k] && keep.kept.at(k).body.module as usize == m {
                        let ir = item_reads.at(k);
                        for j in 0..ir.len() {
                            let r = ir[j];
                            if (r >> 32) as usize != m || (r & 0xFFFFFFFF) as NodeId == NODE_NONE {
                                own.push(r);
                            }
                        }
                    }
                }
                if own.len() > 1 {
                    own.sort();
                    own.dedup();
                }
            }
            reads.set(m, own);
        }
    }
    if tstat {
        let mut nh: u32 = 0;
        for m in 0..n {
            nh += skip[m] as u32;
        }
        eprint("prove: {} to prove, {} from the proof record, {} workers\n", n - nh as usize, nh, p.jobs);
        if use_item_cache && item_total != 0 {
            eprint("prove items: {} to prove, {} from the item cache\n", item_total - item_hits, item_hits);
        }
    }
    if use_item_cache {
        let mut kf_all = Vector::<u64>::with_capacity(item_facts.len() + fresh.len());
        for j in 0..item_facts.len() + fresh.len() {
            let f = if j < item_facts.len() {
                item_facts[j]
            } else {
                fresh[j - item_facts.len()]
            };
            let k = (f >> 32) as usize;
            if k < nk && item_elig[k] && (skip_body[k] || k < body_held.len() && body_held[k]) {
                kf_all.push(f);
            }
        }
        if kf_all.len() > 1 {
            kf_all.sort();
        }
        let mut by_mod = Vector::<Vector<usize>>::with_capacity(n);
        for _m in 0..n {
            by_mod.push(Vector::<usize>::new());
        }
        for k in 0..nk {
            if item_elig[k] && (skip_body[k] || k < body_held.len() && body_held[k]) {
                by_mod.index_mut(keep.kept.at(k).body.module as usize).push(k);
            }
        }
        let mut write_mods = Vector::<usize>::new();
        for m in 0..n {
            if !skip[m] && by_mod.at(m).len() != 0 {
                write_mods.push(m);
            }
        }
        if write_mods.len() != 0 {
            mkdir_p(&p.gen_root);
            let nw = if p.jobs > 1 && write_mods.len() > 1 {
                (p.jobs as usize).min(write_mods.len())
            } else {
                1usize
            };
            let mut memos = Vector::<Map<u64, u64>>::with_capacity(nw);
            for _w in 0..nw {
                memos.push(Map::<u64, u64>::new());
            }
            let mut wctx = ProveItemWriteCtx {
                p: p,
                keep: keep,
                beh: &beh,
                def_kept: &def_kept,
                body_h: &body_h,
                shell_h_map: &shell_h_map,
                mod_clo_body_h: &mod_clo_body_h,
                sym_map: &sym_map,
                mnames: &mnames,
                mh_id: &mh_id,
                item_k1: &item_k1,
                item_k2: &item_k2,
                skip_body: &skip_body,
                item_reads: &item_reads,
                body_reads: &body_reads,
                kf_all: &kf_all,
                by_mod: by_mod.index_mut(0),
                mods: &write_mods,
                memos: memos.index_mut(0),
            };
            if nw > 1 {
                let mut wg = sch::Jobs::independent(write_mods.len());
                sch::run_jobs_workers(&mut wg, nw as u32, prove_item_write_w, &mut wctx, null);
            } else {
                let mut rds_sym = Vector::<u64>::new();
                for wi in 0..write_mods.len() {
                    prove_item_write_one(&wctx, write_mods[wi], memos.index_mut(0), &mut rds_sym);
                }
            }
        }
    }
    let mut rh_memo = Map::<u64, u64>::new();
    if tree_cache {
        let mut est_out: usize = n * 48 + (facts.len() + fresh.len()) * 96;
        for m in 0..n {
            if held[m] {
                est_out += reads[m].len() * 80;
            }
        }
        let mut out = String::with_capacity(est_out);
        let mut mord = Vector::<usize>::with_capacity(n);
        for m in 0..n {
            if held[m] {
                mord.push(m);
            }
        }
        mord.sort_by(
            |a: &usize, b: &usize| {
                let sa = mnames.at(*a).as_str();
                let sb = mnames.at(*b).as_str();
                return if sa < sb {
                    -1
                } else if sa > sb {
                    1
                } else {
                    0
                };
            },
        );
        let mut dlines = Vector::<String>::new();
        for mi in 0..mord.len() {
            let m = mord[mi];
            push_hex64(&mut out, keys[2 * m]);
            out.push_byte(b' ');
            push_hex64(&mut out, keys[2 * m + 1]);
            out.push_byte(b'\n');
            dlines.truncate(0);
            for j in 0..reads[m].len() {
                let r = reads[m][j];
                let rh = if let Some(v) = rh_memo.get(&r) {
                    *v
                } else {
                    let v = read_hash(p, &beh, &def_kept, &body_h, &shell_h_map, &mod_clo_body_h, r);
                    rh_memo.insert(r, v);
                    v
                };
                let mut dl = String::with_capacity(64);
                dl.push_str("@d ");
                push_hex64(&mut dl, keys[2 * m]);
                dl.push_byte(b' ');
                push_hex64(&mut dl, r & 0xFFFFFFFF);
                dl.push_byte(b' ');
                push_hex64(&mut dl, rh);
                dl.push_byte(b' ');
                dl.push_str(mnames.at((r >> 32) as usize).as_str());
                dlines.push(dl);
            }
            dlines.sort();
            for j in 0..dlines.len() {
                out.push_str(dlines.at(j).as_str());
                out.push_byte(b'\n');
            }
        }
        let mut plines = Vector::<String>::with_capacity(facts.len() + fresh.len());
        for j in 0..facts.len() + fresh.len() {
            let f = if j < facts.len() {
                facts[j]
            } else {
                fresh[j - facts.len()]
            };
            let b = &keep.kept.at((f >> 32) as usize).body;
            if held[b.module as usize] {
                plines.push(
                    format(
                        "p {:x} {:x} {:x} {}",
                        keys[2 * b.module as usize],
                        b.owner.node,
                        f & 0xFFFFFFFFu64,
                        mnames.at(b.owner.module as usize).as_str(),
                    ),
                );
            }
        }
        plines.sort();
        for q in 0..plines.len() {
            out.push_str(plines.at(q).as_str());
            out.push_byte(b'\n');
        }
        seal_record(&mut out);
        mkdir_p(&p.gen_root);
        let _ = write_file_atomic(&path, &out);
    }
    if shared {
        let mut lines = Vector::<Vector<String>>::with_capacity(n);
        for _m in 0..n {
            lines.push(Vector::<String>::new());
        }
        for j in 0..item_facts.len() + fresh.len() {
            let f = if j < item_facts.len() {
                item_facts[j]
            } else {
                fresh[j - item_facts.len()]
            };
            let b = &keep.kept.at((f >> 32) as usize).body;
            lines.index_mut(b.module as usize).push(
                format("{:x} {:x} {}", b.owner.node, f & 0xFFFFFFFFu64, mnames.at(b.owner.module as usize).as_str()),
            );
        }
        mkdir_p(&p.prove_dir);
        let mut dlines = Vector::<String>::new();
        let mut n_wr: usize = 0;
        for m in 0..n {
            if held[m] && !skip[m] {
                n_wr += 1;
            }
        }
        let use_bfs = n_wr >= 32 && bfs::active();
        let mut w_tmps = Vector::<String>::new();
        let mut w_dsts = Vector::<String>::new();
        let mut w_bodies = Vector::<String>::new();
        for m in 0..n {
            if held[m] && !skip[m] {
                lines.index_mut(m).sort();
                let write_full = fok[m] && !p.bc_lazy(m);
                if write_full {
                    let mut fbody = String::new();
                    for q in 0..lines[m].len() {
                        fbody.push_str(lines[m].at(q).as_str());
                        fbody.push_byte(b'\n');
                    }
                    seal_record(&mut fbody);
                    let frec = shared_record(p, fkeys[2 * m], fkeys[2 * m + 1]);
                    if use_bfs {
                        w_tmps.push(tmp_of(&frec));
                        w_dsts.push(frec);
                        w_bodies.push(fbody);
                    } else {
                        let _ = write_file_atomic(&frec, &fbody);
                    }
                }
                if full_std_only {
                    continue;
                }
                dlines.truncate(0);
                for j in 0..reads[m].len() {
                    let r = reads[m][j];
                    let rh = if let Some(v) = rh_memo.get(&r) {
                        *v
                    } else {
                        let v = read_hash(p, &beh, &def_kept, &body_h, &shell_h_map, &mod_clo_body_h, r);
                        rh_memo.insert(r, v);
                        v
                    };
                    let mut dl = String::with_capacity(56);
                    dl.push_str("@d ");
                    push_hex64(&mut dl, r & 0xFFFFFFFF);
                    dl.push_byte(b' ');
                    push_hex64(&mut dl, rh);
                    dl.push_byte(b' ');
                    dl.push_str(mnames.at((r >> 32) as usize).as_str());
                    dlines.push(dl);
                }
                dlines.sort();
                let mut body = String::new();
                for j in 0..dlines.len() {
                    body.push_str(dlines.at(j).as_str());
                    body.push_byte(b'\n');
                }
                for q in 0..lines[m].len() {
                    body.push_str(lines[m].at(q).as_str());
                    body.push_byte(b'\n');
                }
                seal_record(&mut body);
                let rec = shared_record(p, keys[2 * m], keys[2 * m + 1]);
                if use_bfs {
                    w_tmps.push(tmp_of(&rec));
                    w_dsts.push(rec);
                    w_bodies.push(body);
                } else {
                    let _ = write_file_atomic(&rec, &body);
                }
            }
        }
        if use_bfs && w_dsts.len() != 0 {
            if w_dsts.len() >= 32 {
                let mut w_ptrs = Vector::<usize>::with_capacity(w_dsts.len());
                let mut w_lens = Vector::<usize>::with_capacity(w_dsts.len());
                for q in 0..w_bodies.len() {
                    w_ptrs.push(w_bodies.at(q).as_str().ptr() as usize);
                    w_lens.push(w_bodies.at(q).len());
                }
                let mut w_ok = Vector::<bool>::new();
                let _ = bfs::write_files_atomic(&w_tmps, &w_dsts, &w_ptrs, &w_lens, &mut w_ok);
            } else {
                for q in 0..w_dsts.len() {
                    let _ = write_file_atomic(w_dsts.at(q).as_str(), w_bodies.at(q).as_str());
                }
            }
        }
    }
    if ok {
        facts.extend_copy(&fresh);
        if ws_cfg != null {
            for m in 0..n {
                for j in 0..reads[m].len() {
                    let r = reads[m][j];
                    if (r >> 32) as usize != m {
                        unsafe (*ws_cfg).prove_xmod.insert(r);
                        if cache {
                            let rh = if let Some(v) = rh_memo.get(&r) {
                                *v
                            } else {
                                let v = read_hash(p, &beh, &def_kept, &body_h, &shell_h_map, &mod_clo_body_h, r);
                                rh_memo.insert(r, v);
                                v
                            };
                            if rh != 0 {
                                unsafe (*ws_cfg).prove_read_h.insert(r, rh);
                            }
                        }
                    }
                }
            }
        }
    } else {
        facts.clear();
    }
    return ok;
}

fn shared_reads(
    p: &loader::Package,
    beh: &Map<u64, u64>,
    dk_idx: &DefKept,
    body_h: &Vector<u64>,
    shh: &Map<u64, u64>,
    cloh: &Vector<u64>,
    by_file: &Map<u64, usize>,
    mnames: &Vector<String>,
    text: str,
    out: &mut Vector<u64>,
) bool {
    for line in text.split("\n") {
        if !line.starts_with("@d ") {
            continue;
        }
        let rest = line.slice(3, line.len());
        let a = rest.find(" ");
        if a < 0 {
            return false;
        }
        let r2 = rest.slice(a as usize + 1, rest.len());
        let b = r2.find(" ");
        if b < 0 {
            return false;
        }
        let file = r2.slice(b as usize + 1, r2.len());
        let m = lookup_mod_file(by_file, mnames, file);
        if m == usize::MAX {
            return false;
        }
        switch (parse_hex64(rest.slice(0, a as usize)), parse_hex64(r2.slice(0, b as usize))) {
            (Some(node), Some(h)) => {
                let key = m as u64 << 32 | node;
                if !read_holds(p, beh, dk_idx, body_h, shh, cloh, key, h) {
                    return false;
                }
                out.push(key);
            },
            _ => {
                return false;
            },
        }
    }
    return true;
}

fn record_in_dir(dir: str, k1: u64, k2: u64) String {
    return loader::join2(dir, format("{:x}-{:x}", k1, k2).as_str());
}

fn shared_record(p: &loader::Package, k1: u64, k2: u64) String {
    return record_in_dir(&p.prove_dir, k1, k2);
}

const fn fact_valid(b: &irc::CoreBody, v: u64) bool {
    if v > 0xFFFFFFFFu64 {
        return false;
    }
    let p = v as u32;
    if (p & irc::FACT_CALL_BOUNDS) != 0 {
        let bi = (p & irc::FACT_CALL_MASK) as usize;
        return bi < b.blocks_len() && b.block(bi as u32).term.kind == irc::TM_CALL;
    }
    let tag = p & irc::FACT_TAG_MASK;
    if tag == 0 {
        return p as usize < b.rvalues_len();
    }
    let val = p & irc::FACT_VAL_MASK;
    if tag == irc::FACT_SW_DEAD {
        let bi = (val >> 8) as usize;
        let arm = val & 0xFF;
        if bi >= b.blocks_len() {
            return false;
        }
        let tk = b.block(bi as u32).term.kind;
        if arm == irc::FACT_ASSERT_ARM {
            return tk == irc::TM_ASSERT;
        }
        return tk == irc::TM_SWITCH && (arm == irc::FACT_DFLT_ARM || arm < b.block(bi as u32).term.sw_len);
    }
    if tag == irc::FACT_ARITH_NUW || tag == irc::FACT_ARITH_NSW || tag == irc::FACT_DIV_EXACT {
        return val as usize < b.rvalues_len();
    }
    if tag == irc::FACT_BODY_FLAGS {
        return val <= irc::BF_TOTAL as u32;
    }
    if tag == irc::FACT_FLOAT_LOCAL {
        let idx = (val & 0x00FFFFFF) as usize;
        return idx < b.locals_len();
    }
    if tag == irc::FACT_FLOAT_RV {
        let idx = (val & 0x00FFFFFF) as usize;
        return idx < b.rvalues_len();
    }
    return false;
}

fn shared_facts(
    keep: &irl::Keep,
    by_file: &Map<u64, usize>,
    mnames: &Vector<String>,
    text: str,
    facts: &mut Vector<u64>,
) {
    for line in text.split("\n") {
        if line.len() == 0 || line.starts_with("@") {
            continue;
        }
        let a = line.find(" ");
        if a < 0 {
            continue;
        }
        let rest = line.slice(a as usize + 1, line.len());
        let b = rest.find(" ");
        if b < 0 {
            continue;
        }
        let file = rest.slice(b as usize + 1, rest.len());
        let om = lookup_mod_file(by_file, mnames, file);
        if om == usize::MAX {
            continue;
        }
        switch (parse_hex64(line.slice(0, a as usize)), parse_hex64(rest.slice(0, b as usize))) {
            (Some(node), Some(pay)) => {
                if let Some(k) = keep.ix.get(&skey_mix(0, om as u64 << 32 | node)) {
                    if (*k) as usize < keep.kept.len() && fact_valid(&keep.kept.at((*k) as usize).body, pay) {
                        facts.push(*k << 32 | pay);
                    }
                }
            },
            _ => {},
        }
    }
}

const fn parse_hex64(s: str) Option<u64> {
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

pub(package) fn skip_kept_contracts(p: &loader::Package, keep: &mut irl::Keep, keep_pats: bool) {
    let ptr32 = lay::target_for(p.arch).ptr == 4;
    let mut inv_cache = Map::<usize, Vector<irc::FieldFact>>::new();
    for k in 0..keep.kept.len() {
        let req = req_ast(p, &keep.kept.at(k).body);
        if keep.kept.at(k).body.contracts.len() != 0 {
            if req != null {
                note_kept_owns_disjoint(p, &mut keep.kept.index_mut(k).body);
                note_kept_wide_ranges(p, &mut keep.kept.index_mut(k).body);
            }
            let keep_checks = p.contract_checks_run(keep.kept.at(k).body.module);
            ir_ct::skip_contracts(&mut keep.kept.index_mut(k).body, keep_checks, keep_pats, req, ptr32);
        }
        if req != null {
            extract_kept_struct_invs(p, keep, k, &mut inv_cache);
        }
    }
    for k in 0..keep.kept.len() {
        let req = req_ast(p, &keep.kept.at(k).body);
        if req == null {
            continue;
        }
        let ow = keep.kept.at(k).body.owner;
        let oa = p.module_ast_const(ow.module);
        let (cs, ce) = oa.contracts_of(ow.node);
        let mut has_own_req = false;
        for j in cs..ce {
            let ck = oa.contracts.at(j as usize).kind;
            if ck == ast::CT_REQUIRES || ck == ast::CT_ENSURES || ck == ast::CT_PANICS {
                has_own_req = true;
                break;
            }
        }
        if has_own_req {
            continue;
        }
        let rt = refines_target_of(p, ow);
        if rt.node == NODE_NONE {
            continue;
        }
        let tkey = skey_mix(0, rt.module as u64 << 32 | rt.node as u64);
        let tix = switch keep.ix.get(&tkey) {
            Some(v) => (*v) as usize,
            None => keep.kept.len(),
        };
        if tix >= keep.kept.len() || tix == k || keep.kept.at(tix).body.args != keep.kept.at(k).body.args {
            continue;
        }
        let mut er = Vector::<u64>::new();
        er.extend_copy(&keep.kept.at(tix).body.entry_ranges);
        let mut el = Vector::<u64>::new();
        el.extend_copy(&keep.kept.at(tix).body.entry_rels);
        let mut efr = Vector::<u64>::new();
        efr.extend_copy(&keep.kept.at(tix).body.entry_field_ranges);
        let mut efl = Vector::<u64>::new();
        efl.extend_copy(&keep.kept.at(tix).body.entry_field_rels);
        let mut ff = Vector::<irc::FieldFact>::new();
        ff.extend_copy(&keep.kept.at(tix).body.field_facts);
        let na = keep.kept.at(tix).body.noalias_params;
        let dst = &mut keep.kept.index_mut(k).body;
        dst.noalias_params |= na;
        for j in 0..er.len() {
            dst.entry_ranges.push(er[j]);
        }
        for j in 0..el.len() {
            dst.entry_rels.push(el[j]);
        }
        for j in 0..efr.len() {
            dst.entry_field_ranges.push(efr[j]);
        }
        for j in 0..efl.len() {
            dst.entry_field_rels.push(efl[j]);
        }
        for j in 0..ff.len() {
            let f = ff[j];
            let mut dup = false;
            for q in 0..dst.field_facts.len() {
                let d = dst.field_facts[q];
                if d.param == f.param && d.kind == f.kind && d.f1 == f.f1 && d.sub1 == f.sub1 && d.f2 == f.f2 && d.sub2 == f.sub2 && d.val == f.val {
                    dup = true;
                    break;
                }
            }
            if !dup {
                dst.field_facts.push(f);
            }
        }
    }
}

fn refines_target_of(p: &loader::Package, d: DefId) DefId {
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

const fn peel_owns_param(b: &irc::CoreBody, bi: irc::BlockId, op: irc::OperandId) u32 {
    let mut cur = op;
    let bk = b.block(bi);
    for _ in 0..4 {
        let o = b.operand(cur);
        if o.kind != irc::OP_COPY && o.kind != irc::OP_MOVE {
            return irc::IR_NONE;
        }
        let pl = b.place(o.data);
        if pl.proj_len != 0 {
            return irc::IR_NONE;
        }
        if pl.base >= b.returns && pl.base < b.returns + b.args {
            return pl.base - b.returns;
        }
        let mut next = irc::IR_NONE;
        for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
            let st = b.stmt(j);
            if st.kind != irc::ST_ASSIGN || b.place(st.place).base != pl.base || b.place(st.place).proj_len != 0 {
                continue;
            }
            if next != irc::IR_NONE {
                return irc::IR_NONE;
            }
            let rv = b.rvalue(st.rvalue);
            if rv.kind == irc::RV_USE || rv.kind == irc::RV_CAST {
                next = rv.a;
            } else {
                return irc::IR_NONE;
            }
        }
        if next == irc::IR_NONE {
            return irc::IR_NONE;
        }
        cur = next;
    }
    return irc::IR_NONE;
}

fn note_kept_owns_disjoint(p: &loader::Package, b: &mut irc::CoreBody) {
    let mut bits = Vector::<u64>::new();
    let mut owned_mask: u64 = 0;
    let mut count: u32 = 0;
    for i in 0..b.contracts.len() {
        let ck = b.contracts[i].kind;
        if ck != ast::CT_REQUIRES && ck != ast::CT_INVARIANT && ck != ast::CT_ASSERT {
            continue;
        }
        bits.truncate(0);
        bits.resize_default((b.blocks_len() + 63) / 64);
        irc::site_mark(b, b.contracts[i], &mut bits);
        for bi in 0..b.blocks_len() as u32 {
            if !irc::in_blocks(&bits, bi) {
                continue;
            }
            let tm = b.block(bi).term;
            if tm.kind != irc::TM_CALL || tm.callee.node == NODE_NONE || tm.args_len < 1 {
                continue;
            }
            let cm = tm.callee.module as usize;
            if cm >= p.modules.len() || !p.modules.at(cm).has_ast {
                continue;
            }
            let ca = p.module_ast_const(tm.callee.module);
            let nd = ca.at_const(tm.callee.node);
            if nd.kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let nm_sp = ca.at_const(ca.ext_name(tm.callee.node)).span;
            let src = p.modules.at(cm).source.as_str();
            if nm_sp.end as usize > src.len() {
                continue;
            }
            let nm = src.slice(nm_sp.start as usize, nm_sp.end as usize);
            if ck == ast::CT_REQUIRES && (nm == "owns" || nm == "owns_array") {
                let a0 = b.oper_arg(tm.args_start as usize);
                let pi = peel_owns_param(b, bi, a0);
                if pi != irc::IR_NONE && pi < 64 && (owned_mask >> pi as u64 & 1) == 0 {
                    owned_mask |= 1u64 << pi as u64;
                    count += 1;
                }
            } else if tm.proved == irc::CP_NONE && tm.args_len == 1 && tm.dests_len == 1 && (nm == "len" || nm == "cap" || nm == "is_empty") {
                let fd = ca.ext(tm.callee.node).function;
                if fd.is_const() && !fd.is_extern() && !fd.is_ghost() {
                    b.set_term_proved(bi, irc::CP_ASSUME);
                }
            }
        }
    }
    if count >= 2 {
        b.noalias_params |= owned_mask;
    }
}

fn wide_type_kind(p: &loader::Package, m: ModuleId, ty: TypeId) (u8, u32) {
    if ty == TYPE_NONE || !p.modules.at(m as usize).has_ast {
        return (0, 0);
    }
    let a = p.module_ast_const(m);
    let mut y = *a.type_at(ty);
    if y.kind == TypeKind::TYPE_REFERENCE {
        if y.as_data.elem == TYPE_NONE {
            return (0, 0);
        }
        y = *a.type_at(y.as_data.elem);
    }
    if y.kind != TypeKind::TYPE_INSTANCE {
        return (0, 0);
    }
    let it = *a.instance(y.as_data.inst);
    if it.n != 1 || it.module as usize >= p.modules.len() {
        return (0, 0);
    }
    let pth = p.modules.at(it.module as usize).path.as_str();
    if pth != "__std::int" && pth != "std::int" || !p.modules.at(it.module as usize).has_ast {
        return (0, 0);
    }
    let mut wbits: u32 = 0;
    let wy = *a.type_at(it.args[0]);
    if wy.kind == TypeKind::TYPE_CONST && wy.as_data.value > 0 && wy.as_data.value <= 1024 {
        wbits = wy.as_data.value as u32;
    }
    let da = p.module_ast_const(it.module);
    let sp = da.at_const(da.ext_name(it.decl)).as_data.name.text;
    let src = p.modules.at(it.module as usize).source.as_str();
    if sp.end as usize > src.len() {
        return (0, 0);
    }
    let nm = src.slice(sp.start as usize, sp.end as usize);
    if nm == "Int" {
        return (1, wbits);
    }
    if nm == "UInt" {
        return (2, wbits);
    }
    return (0, 0);
}

fn wide_const_val(p: &loader::Package, m: ModuleId, a: &Ast, c: &irc::Constant) (bool, u64, bool, u8) {
    let (wk, wbits) = wide_type_kind(p, m, c.ty);
    if wk == 0 {
        return (false, 0, false, 0);
    }
    if c.kind == irc::CK_INT {
        return (true, c.val as u64, wk == 1, wk);
    }
    if c.kind != irc::CK_WIDE || c.val < 0 || c.val as usize >= a.wide_lits.len() || wbits == 0 {
        return (false, 0, false, 0);
    }
    let w = *a.wide_lits.at(c.val as usize);
    let nlimbs = ((wbits + 63) / 64) as usize;
    if nlimbs == 0 || nlimbs > 16 {
        return (false, 0, false, 0);
    }
    let lo = w.limbs[0];
    if wk == 2 {
        for j in 1..nlimbs {
            if w.limbs[j] != 0 {
                return (false, 0, false, 0);
            }
        }
        return (true, lo, false, wk);
    }
    if lo as i64 >= 0 {
        for j in 1..nlimbs {
            if w.limbs[j] != 0 {
                return (false, 0, false, 0);
            }
        }
        return (true, lo, true, wk);
    }
    for j in 1..nlimbs {
        let expect = if j + 1 == nlimbs && wbits % 64 != 0 {
            (1u64 << (wbits % 64) as u64) - 1
        } else {
            ~0u64
        };
        if w.limbs[j] != expect {
            return (false, 0, false, 0);
        }
    }
    return (true, lo, true, wk);
}

fn wide_callee_name(p: &loader::Package, d: DefId) str {
    if d.node == NODE_NONE || d.module as usize >= p.modules.len() || !p.modules.at(d.module as usize).has_ast {
        return "";
    }
    let pth = p.modules.at(d.module as usize).path.as_str();
    if pth != "__std::int" && pth != "std::int" {
        return "";
    }
    let ca = p.module_ast_const(d.module);
    if ca.at_const(d.node).kind != NodeKind::NODE_FUNCTION {
        return "";
    }
    let sp = ca.at_const(ca.ext_name(d.node)).span;
    let src = p.modules.at(d.module as usize).source.as_str();
    if sp.end as usize > src.len() {
        return "";
    }
    return src.slice(sp.start as usize, sp.end as usize);
}

const fn site_prim_const(b: &irc::CoreBody, bits: &Vector<u64>, op: irc::OperandId, a: &Ast, depth: u32) (
    bool,
    u64,
    bool
) {
    if depth == 0 || op == irc::IR_NONE {
        return (false, 0, false);
    }
    let o = b.operand(op);
    if o.kind == irc::OP_CONST {
        let c = b.constant(o.data);
        if c.kind != irc::CK_INT {
            return (false, 0, false);
        }
        let mut sg = false;
        if c.ty != TYPE_NONE {
            let cy = *a.type_at(c.ty);
            if cy.kind == TypeKind::TYPE_BUILTIN {
                let bt = unsafe cy.as_data.builtin;
                sg = bt == BuiltinType::BT_I8 || bt == BuiltinType::BT_I16 || bt == BuiltinType::BT_I32 || bt == BuiltinType::BT_I64 || bt == BuiltinType::BT_ISIZE || bt == BuiltinType::BT_INT;
            }
        }
        return (true, c.val as u64, sg);
    }
    if o.kind != irc::OP_COPY && o.kind != irc::OP_MOVE {
        return (false, 0, false);
    }
    let pl = b.place(o.data);
    if pl.proj_len != 0 || pl.base < b.returns + b.args {
        return (false, 0, false);
    }
    let mut found = false;
    let mut rvid = irc::IR_NONE;
    for bi in 0..b.blocks_len() as u32 {
        if !irc::in_blocks(bits, bi) {
            continue;
        }
        let bk = b.block(bi);
        for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
            let st = b.stmt(j);
            if st.kind == irc::ST_ASSIGN && b.place(st.place).base == pl.base && b.place(st.place).proj_len == 0 {
                if found {
                    return (false, 0, false);
                }
                found = true;
                rvid = st.rvalue;
            }
        }
    }
    if !found {
        return (false, 0, false);
    }
    let rv = b.rvalue(rvid);
    if rv.kind == irc::RV_USE || rv.kind == irc::RV_CAST {
        return site_prim_const(b, bits, rv.a, a, depth - 1);
    }
    if rv.kind == irc::RV_UNARY && rv.c == TokenType::Minus as u8 {
        let (ok, v, sg) = site_prim_const(b, bits, rv.a, a, depth - 1);
        if ok && (!sg && v <= i64::MAX as u64 + 1 || sg && v as i64 > i64::MIN) {
            return (true, 0u64.wrapping_sub(v), true);
        }
    }
    return (false, 0, false);
}

// Extract a call-site constant or bounded local range for wide-integer argument `op` (following up to
// 8 copy/cast steps) to narrow interprocedural parameter bounds. Returns `(kind, val, is_signed, width_kind)`.
fn site_wide_arg(p: &loader::Package, b: &irc::CoreBody, bits: &Vector<u64>, op: irc::OperandId, a: &Ast, for_ret: bool) (
    u8,
    u64,
    bool,
    u8
) {
    if op == irc::IR_NONE {
        return (0, 0, false, 0);
    }
    let mut cur = op;
    let mut loc = irc::IR_NONE;
    for _ in 0..8 {
        let o = b.operand(cur);
        if o.kind == irc::OP_CONST {
            let kc = b.constant(o.data);
            let (ok, cv, csg, cwk) = wide_const_val(p, b.module, a, &kc);
            if ok {
                return (2, cv, csg, cwk);
            }
            return (0, 0, false, 0);
        }
        if o.kind != irc::OP_COPY && o.kind != irc::OP_MOVE {
            return (0, 0, false, 0);
        }
        let pl = b.place(o.data);
        if pl.proj_len != 0 {
            return (0, 0, false, 0);
        }
        loc = pl.base;
        let (wk, _wb) = wide_type_kind(p, b.module, b.local(loc).ty);
        if wk != 0 {
            if !for_ret && loc >= b.returns && loc < b.returns + b.args {
                return (1, loc as u64, false, wk);
            }
            if for_ret && loc == 0 && b.returns == 1 {
                return (1, irc::RET_RANGE_LOCAL as u64, false, wk);
            }
        }
        if loc < b.returns + b.args {
            return (0, 0, false, 0);
        }
        let mut n_def: u32 = 0;
        let mut def_rv = irc::IR_NONE;
        let mut def_call = irc::IR_NONE;
        for bi in 0..b.blocks_len() as u32 {
            if !irc::in_blocks(bits, bi) {
                continue;
            }
            let bk = b.block(bi);
            for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
                let st = b.stmt(j);
                if st.kind == irc::ST_ASSIGN && b.place(st.place).base == loc && b.place(st.place).proj_len == 0 {
                    n_def += 1;
                    def_rv = st.rvalue;
                }
            }
            let tm = bk.term;
            if tm.kind == irc::TM_CALL && tm.dests_len == 1 {
                let dp = b.place(b.dest_arg(tm.dests_start as usize));
                if dp.base == loc && dp.proj_len == 0 {
                    n_def += 1;
                    def_call = bi;
                }
            }
        }
        if n_def != 1 {
            return (0, 0, false, 0);
        }
        if def_call != irc::IR_NONE {
            let tm = b.block(def_call).term;
            let nm = wide_callee_name(p, tm.callee);
            if nm == "zero" && tm.args_len == 0 {
                return (2, 0u64, false, wk);
            }
            if nm == "one" && tm.args_len == 0 {
                return (2, 1u64, false, wk);
            }
            if (nm == "from_u64" || nm == "from_i64" || nm == "from") && tm.args_len == 1 {
                let a0 = b.oper_arg(tm.args_start as usize);
                let (ok, cv, csg) = site_prim_const(b, bits, a0, a, 4);
                if ok {
                    if nm == "from_u64" && csg && cv as i64 < 0 {
                        return (0, 0, false, 0);
                    }
                    let sg = if nm == "from_i64" {
                        true
                    } else if nm == "from_u64" {
                        false
                    } else {
                        csg
                    };
                    return (2, cv, sg, wk);
                }
            }
            if nm == "neg" && tm.args_len == 1 && wk == 1 {
                let a0 = b.oper_arg(tm.args_start as usize);
                let (k0, v0, s0, _w0) = site_wide_arg(p, b, bits, a0, a, for_ret);
                if k0 == 2 && (!s0 && v0 <= i64::MAX as u64 + 1 || s0 && v0 as i64 > i64::MIN) {
                    return (2, 0u64.wrapping_sub(v0), true, wk);
                }
            }
            return (0, 0, false, 0);
        }
        let rv = b.rvalue(def_rv);
        if rv.kind == irc::RV_REF {
            let rp = b.place(rv.a);
            if rp.proj_len != 0 {
                return (0, 0, false, 0);
            }
            let (rwk, _rwb) = wide_type_kind(p, b.module, b.local(rp.base).ty);
            if rwk != 0 {
                if !for_ret && rp.base >= b.returns && rp.base < b.returns + b.args {
                    return (1, rp.base as u64, false, rwk);
                }
                if for_ret && rp.base == 0 && b.returns == 1 {
                    return (1, irc::RET_RANGE_LOCAL as u64, false, rwk);
                }
            }
            loc = rp.base;
            let mut n_def2: u32 = 0;
            let mut def_rv2 = irc::IR_NONE;
            let mut def_call2 = irc::IR_NONE;
            for bi in 0..b.blocks_len() as u32 {
                if !irc::in_blocks(bits, bi) {
                    continue;
                }
                let bk = b.block(bi);
                for j in bk.stmt_start..bk.stmt_start + bk.stmt_len {
                    let st = b.stmt(j);
                    if st.kind == irc::ST_ASSIGN && b.place(st.place).base == loc && b.place(st.place).proj_len == 0 {
                        n_def2 += 1;
                        def_rv2 = st.rvalue;
                    }
                }
                let tm = bk.term;
                if tm.kind == irc::TM_CALL && tm.dests_len == 1 {
                    let dp = b.place(b.dest_arg(tm.dests_start as usize));
                    if dp.base == loc && dp.proj_len == 0 {
                        n_def2 += 1;
                        def_call2 = bi;
                    }
                }
            }
            if n_def2 != 1 {
                return (0, 0, false, 0);
            }
            if def_call2 != irc::IR_NONE {
                let tm = b.block(def_call2).term;
                let nm = wide_callee_name(p, tm.callee);
                if nm == "zero" && tm.args_len == 0 {
                    return (2, 0u64, false, rwk);
                }
                if nm == "one" && tm.args_len == 0 {
                    return (2, 1u64, false, rwk);
                }
                if (nm == "from_u64" || nm == "from_i64" || nm == "from") && tm.args_len == 1 {
                    let a0 = b.oper_arg(tm.args_start as usize);
                    let (ok, cv, csg) = site_prim_const(b, bits, a0, a, 4);
                    if ok {
                        if nm == "from_u64" && csg && cv as i64 < 0 {
                            return (0, 0, false, 0);
                        }
                        let sg = if nm == "from_i64" {
                            true
                        } else if nm == "from_u64" {
                            false
                        } else {
                            csg
                        };
                        return (2, cv, sg, rwk);
                    }
                }
                if nm == "neg" && tm.args_len == 1 && rwk == 1 {
                    let a0 = b.oper_arg(tm.args_start as usize);
                    let (k0, v0, s0, _w0) = site_wide_arg(p, b, bits, a0, a, for_ret);
                    if k0 == 2 && (!s0 && v0 <= i64::MAX as u64 + 1 || s0 && v0 as i64 > i64::MIN) {
                        return (2, 0u64.wrapping_sub(v0), true, rwk);
                    }
                }
                return (0, 0, false, 0);
            }
            let rv2 = b.rvalue(def_rv2);
            if rv2.kind == irc::RV_CAST && rv2.b == irc::CAST_COERCE_FROM as u32 {
                let (ok, cv, csg) = site_prim_const(b, bits, rv2.a, a, 4);
                if ok {
                    return (2, cv, csg, rwk);
                }
            }
            if rv2.kind == irc::RV_USE {
                cur = rv2.a;
                continue;
            }
            return (0, 0, false, 0);
        }
        if rv.kind == irc::RV_CAST && rv.b == irc::CAST_COERCE_FROM as u32 {
            let (ok, cv, csg) = site_prim_const(b, bits, rv.a, a, 4);
            if ok {
                return (2, cv, csg, wk);
            }
            return (0, 0, false, 0);
        }
        if rv.kind == irc::RV_USE {
            cur = rv.a;
            continue;
        }
        return (0, 0, false, 0);
    }
    return (0, 0, false, 0);
}

@derive(Copy)
// Aggregated lower/upper integer range bound across all call sites for a single parameter key (`key`).
struct WideBound {
    key: u64,
    sg: bool,
    has_lo: bool,
    has_hi: bool,
    lo: u64,
    hi: u64,
}

fn wide_bound_apply(bounds: &mut Vector<WideBound>, key: u64, sg: bool, op: u8, cv: u64, csg: bool) {
    if !sg {
        if csg && cv as i64 < 0 {
            return;
        }
    } else if !csg && cv > i64::MAX as u64 {
        return;
    }
    let mut idx = bounds.len();
    for q in 0..bounds.len() {
        if bounds[q].key == key && bounds[q].sg == sg {
            idx = q;
            break;
        }
    }
    if idx == bounds.len() {
        bounds.push(WideBound { key: key, sg: sg, has_lo: !sg, has_hi: false, lo: 0, hi: 0 });
    }
    let wb = bounds.index_mut(idx);
    if !sg {
        if op == TokenType::EqualEqual as u8 {
            wb.lo = wb.lo.max(cv);
            wb.hi = if wb.has_hi {
                wb.hi.min(cv)
            } else {
                cv
            };
            wb.has_lo = true;
            wb.has_hi = true;
        } else if op == TokenType::LessThanEqual as u8 {
            wb.hi = if wb.has_hi {
                wb.hi.min(cv)
            } else {
                cv
            };
            wb.has_hi = true;
        } else if op == TokenType::LessThan as u8 && cv > 0 {
            let h = cv - 1;
            wb.hi = if wb.has_hi {
                wb.hi.min(h)
            } else {
                h
            };
            wb.has_hi = true;
        } else if op == TokenType::GreaterThanEqual as u8 {
            wb.lo = wb.lo.max(cv);
            wb.has_lo = true;
        } else if op == TokenType::GreaterThan as u8 && cv < u64::MAX {
            wb.lo = wb.lo.max(cv + 1);
            wb.has_lo = true;
        }
    } else {
        let sc = cv as i64;
        if op == TokenType::EqualEqual as u8 {
            wb.lo = if wb.has_lo {
                (wb.lo as i64).max(sc) as u64
            } else {
                sc as u64
            };
            wb.hi = if wb.has_hi {
                (wb.hi as i64).min(sc) as u64
            } else {
                sc as u64
            };
            wb.has_lo = true;
            wb.has_hi = true;
        } else if op == TokenType::LessThanEqual as u8 {
            wb.hi = if wb.has_hi {
                (wb.hi as i64).min(sc) as u64
            } else {
                sc as u64
            };
            wb.has_hi = true;
        } else if op == TokenType::LessThan as u8 && sc > i64::MIN {
            let h = sc - 1;
            wb.hi = if wb.has_hi {
                (wb.hi as i64).min(h) as u64
            } else {
                h as u64
            };
            wb.has_hi = true;
        } else if op == TokenType::GreaterThanEqual as u8 {
            wb.lo = if wb.has_lo {
                (wb.lo as i64).max(sc) as u64
            } else {
                sc as u64
            };
            wb.has_lo = true;
        } else if op == TokenType::GreaterThan as u8 && sc < i64::MAX {
            let l = sc + 1;
            wb.lo = if wb.has_lo {
                (wb.lo as i64).max(l) as u64
            } else {
                l as u64
            };
            wb.has_lo = true;
        }
    }
}

const fn flip_wide_cmp(op: u8) u8 {
    if op == TokenType::LessThan as u8 {
        return TokenType::GreaterThan as u8;
    }
    if op == TokenType::LessThanEqual as u8 {
        return TokenType::GreaterThanEqual as u8;
    }
    if op == TokenType::GreaterThan as u8 {
        return TokenType::LessThan as u8;
    }
    if op == TokenType::GreaterThanEqual as u8 {
        return TokenType::LessThanEqual as u8;
    }
    return op;
}

// Annotate kept Core IR body `b` with statically known wide-integer parameter/return range facts
// derived from its AST signature and call-site bounds so downstream bounds/overflow checks can fold.
fn note_kept_wide_ranges(p: &loader::Package, b: &mut irc::CoreBody) {
    if !p.modules.at(b.module as usize).has_ast {
        return;
    }
    let a = p.module_ast_const(b.module);
    let mut has_wide = false;
    for l in 0..b.returns + b.args {
        let (wk, _wb) = wide_type_kind(p, b.module, b.local(l).ty);
        if wk != 0 {
            has_wide = true;
            break;
        }
    }
    if !has_wide {
        return;
    }
    let mut bits = Vector::<u64>::new();
    let mut bounds = Vector::<WideBound>::new();
    let mut must_blks = Vector::<irc::BlockId>::new();
    let mut must_sw = Vector::<irc::LocalId>::new();
    let mut must_true = Vector::<irc::LocalId>::new();
    for i in 0..b.contracts.len() {
        let ck = b.contracts[i].kind;
        if ck != ast::CT_REQUIRES && !(ck == ast::CT_ENSURES && b.returns == 1) {
            continue;
        }
        let for_ret = ck == ast::CT_ENSURES;
        let s = b.contracts[i];
        let ct = b.block(s.check).term;
        if ct.kind != irc::TM_ASSERT {
            continue;
        }
        let co = b.operand(ct.a);
        if co.kind != irc::OP_COPY && co.kind != irc::OP_MOVE {
            continue;
        }
        let cl = b.place(co.data).base;
        bits.truncate(0);
        bits.resize_default((b.blocks_len() + 63) / 64);
        irc::site_mark(b, s, &mut bits);
        must_blks.truncate(0);
        must_sw.truncate(0);
        must_true.truncate(0);
        let mut cur = s.chain;
        let mut ok_chain = true;
        for _step in 0..64 {
            if !irc::in_blocks(&bits, cur) {
                break;
            }
            must_blks.push(cur);
            if cur == s.check {
                must_sw.push(cl);
                break;
            }
            let tm = b.block(cur).term;
            if tm.kind == irc::TM_GOTO || tm.kind == irc::TM_CALL || tm.kind == irc::TM_DROP {
                must_sw.push(irc::IR_NONE);
                if tm.t0 == cur {
                    break;
                }
                cur = tm.t0;
            } else if tm.kind == irc::TM_SWITCH && tm.sw_len == 1 {
                let so = b.operand(tm.a);
                let sw_ok = (so.kind == irc::OP_COPY || so.kind == irc::OP_MOVE) && b.place(so.data).proj_len == 0;
                let entry = b.switch_pair(tm.sw_start as usize);
                if !sw_ok || (entry >> 32) as u32 != 1 {
                    ok_chain = false;
                    break;
                }
                let sw_loc = b.place(so.data).base;
                let mut fcur = tm.t0;
                let mut fvar = sw_loc;
                let mut false_to_check = false;
                for _fstep in 0..32 {
                    let fbk = b.block(fcur);
                    let mut overwrote = false;
                    for fj in fbk.stmt_start..fbk.stmt_start + fbk.stmt_len {
                        let fst = b.stmt(fj);
                        if fst.kind != irc::ST_ASSIGN {
                            continue;
                        }
                        let dst = b.place(fst.place).base;
                        let frv = b.rvalue(fst.rvalue);
                        if frv.kind == irc::RV_USE {
                            let fo = b.operand(frv.a);
                            if (fo.kind == irc::OP_COPY || fo.kind == irc::OP_MOVE) && b.place(fo.data).proj_len == 0 && b.place(
                                fo.data,
                            ).base == fvar {
                                fvar = dst;
                                continue;
                            }
                        }
                        if dst == fvar {
                            overwrote = true;
                            break;
                        }
                    }
                    if overwrote {
                        break;
                    }
                    if fcur == s.check {
                        false_to_check = fvar == cl;
                        break;
                    }
                    let ftm = fbk.term;
                    if ftm.kind == irc::TM_GOTO || ftm.kind == irc::TM_DROP {
                        fcur = ftm.t0;
                        continue;
                    }
                    if ftm.kind == irc::TM_SWITCH && ftm.sw_len == 1 {
                        let fso = b.operand(ftm.a);
                        let fon_fv = (fso.kind == irc::OP_COPY || fso.kind == irc::OP_MOVE) && b.place(fso.data).proj_len == 0 && b.place(
                            fso.data,
                        ).base == fvar;
                        if fon_fv && (b.switch_pair(ftm.sw_start as usize) >> 32) as u32 == 1 {
                            fcur = ftm.t0;
                            continue;
                        }
                    }
                    break;
                }
                if false_to_check {
                    must_sw.push(sw_loc);
                    cur = entry as u32;
                } else {
                    ok_chain = false;
                    break;
                }
            } else {
                ok_chain = false;
                break;
            }
        }
        if !ok_chain || must_sw.len() != must_blks.len() {
            continue;
        }
        let mut mi_rev = must_blks.len();
        while mi_rev > 0 {
            mi_rev -= 1;
            let bi = must_blks[mi_rev];
            let bk = b.block(bi);
            if must_sw[mi_rev] != irc::IR_NONE {
                must_true.push(must_sw[mi_rev]);
            }
            let tm = bk.term;
            if tm.kind == irc::TM_CALL && tm.args_len == 2 && tm.dests_len == 1 {
                let dp = b.place(b.dest_arg(tm.dests_start as usize));
                let mut is_mt = false;
                if dp.proj_len == 0 {
                    for q in 0..must_true.len() {
                        if must_true[q] == dp.base {
                            is_mt = true;
                            break;
                        }
                    }
                }
                if is_mt && wide_callee_name(p, tm.callee) == "eq" {
                    let a0 = b.oper_arg(tm.args_start as usize);
                    let a1 = b.oper_arg((tm.args_start + 1) as usize);
                    let (k0, v0, s0, w0) = site_wide_arg(p, b, &bits, a0, a, for_ret);
                    let (k1, v1, s1, w1) = site_wide_arg(p, b, &bits, a1, a, for_ret);
                    if k0 == 1 && k1 == 2 && w0 != 0 {
                        wide_bound_apply(&mut bounds, v0, w0 == 1, TokenType::EqualEqual as u8, v1, s1);
                    } else if k1 == 1 && k0 == 2 && w1 != 0 {
                        wide_bound_apply(&mut bounds, v1, w1 == 1, TokenType::EqualEqual as u8, v0, s0);
                    }
                }
            }
            let mut j_off = bk.stmt_len;
            while j_off > 0 {
                j_off -= 1;
                let st = b.stmt(bk.stmt_start + j_off);
                if st.kind != irc::ST_ASSIGN || b.place(st.place).proj_len != 0 {
                    continue;
                }
                let dst = b.place(st.place).base;
                let mut mt_idx = must_true.len();
                for q in 0..must_true.len() {
                    if must_true[q] == dst {
                        mt_idx = q;
                        break;
                    }
                }
                if mt_idx == must_true.len() {
                    continue;
                }
                let rv = b.rvalue(st.rvalue);
                if rv.kind == irc::RV_USE {
                    let uo = b.operand(rv.a);
                    if (uo.kind == irc::OP_COPY || uo.kind == irc::OP_MOVE) && b.place(uo.data).proj_len == 0 {
                        must_true[mt_idx] = b.place(uo.data).base;
                    } else {
                        must_true[mt_idx] = irc::IR_NONE;
                    }
                    continue;
                }
                must_true[mt_idx] = irc::IR_NONE;
                if rv.kind != irc::RV_BINARY {
                    continue;
                }
                let op = rv.c;
                let is_ord = op == TokenType::LessThan as u8 || op == TokenType::LessThanEqual as u8 || op == TokenType::GreaterThan as u8 || op == TokenType::GreaterThanEqual as u8;
                if !is_ord {
                    continue;
                }
                let (ok0, z0, _zs) = site_prim_const(b, &bits, rv.b, a, 2);
                if !ok0 || z0 != 0 {
                    continue;
                }
                let ro = b.operand(rv.a);
                if ro.kind != irc::OP_COPY && ro.kind != irc::OP_MOVE {
                    continue;
                }
                let rloc = b.place(ro.data).base;
                for mj in 0..mi_rev {
                    let ctm = b.block(must_blks[mj]).term;
                    if ctm.kind == irc::TM_CALL && ctm.args_len == 2 && ctm.dests_len == 1 {
                        let dp = b.place(b.dest_arg(ctm.dests_start as usize));
                        if dp.base == rloc && dp.proj_len == 0 && wide_callee_name(p, ctm.callee) == "cmp" {
                            let a0 = b.oper_arg(ctm.args_start as usize);
                            let a1 = b.oper_arg((ctm.args_start + 1) as usize);
                            let (k0, v0, s0, w0) = site_wide_arg(p, b, &bits, a0, a, for_ret);
                            let (k1, v1, s1, w1) = site_wide_arg(p, b, &bits, a1, a, for_ret);
                            if k0 == 1 && k1 == 2 && w0 != 0 {
                                wide_bound_apply(&mut bounds, v0, w0 == 1, op, v1, s1);
                            } else if k1 == 1 && k0 == 2 && w1 != 0 {
                                wide_bound_apply(&mut bounds, v1, w1 == 1, flip_wide_cmp(op), v0, s0);
                            }
                            break;
                        }
                    }
                }
            }
        }
    }
    for q in 0..bounds.len() {
        let wb = bounds[q];
        if !wb.has_lo || !wb.has_hi {
            continue;
        }
        let ordered = if wb.sg {
            wb.lo as i64 <= wb.hi as i64
        } else {
            wb.lo <= wb.hi
        };
        if !ordered {
            continue;
        }
        let mut merged = false;
        for e in 0..b.entry_ranges.len() / 3 {
            if b.entry_ranges[3 * e] >> 1 == wb.key && (b.entry_ranges[3 * e] & 1) == wb.sg as u64 {
                let (ol, oh) = (b.entry_ranges[3 * e + 1], b.entry_ranges[3 * e + 2]);
                if wb.sg {
                    b.entry_ranges[3 * e + 1] = (ol as i64).max(wb.lo as i64) as u64;
                    b.entry_ranges[3 * e + 2] = (oh as i64).min(wb.hi as i64) as u64;
                } else {
                    b.entry_ranges[3 * e + 1] = ol.max(wb.lo);
                    b.entry_ranges[3 * e + 2] = oh.min(wb.hi);
                }
                merged = true;
                break;
            }
        }
        if !merged {
            b.entry_ranges.push(wb.key << 1 | wb.sg as u64);
            b.entry_ranges.push(wb.lo);
            b.entry_ranges.push(wb.hi);
        }
    }
}

fn extract_kept_struct_invs(
    p: &loader::Package,
    keep: &mut irl::Keep,
    k: usize,
    inv_cache: &mut Map<usize, Vector<irc::FieldFact>>,
) {
    let mut pairs = Vector::<u64>::new();
    {
        let b = &keep.kept.at(k).body;
        if !p.modules.at(b.module as usize).has_ast {
            return;
        }
        let a = p.module_ast_const(b.module);
        for l in b.returns..b.returns + b.args {
            let mut ty = b.local(l).ty;
            if ty == TYPE_NONE {
                continue;
            }
            let mut y = *a.type_at(ty);
            if y.kind == TypeKind::TYPE_REFERENCE {
                ty = y.as_data.elem;
                y = *a.type_at(ty);
            }
            let (dm, dn) = if y.kind == TypeKind::TYPE_STRUCT {
                (y.module, y.as_data.decl)
            } else if y.kind == TypeKind::TYPE_INSTANCE {
                let it = *a.instance(y.as_data.inst);
                (it.module, it.decl)
            } else {
                continue;
            };
            if dn == NODE_NONE || dm as usize >= p.modules.len() || !p.modules.at(dm as usize).has_ast {
                continue;
            }
            let da = p.module_ast_const(dm);
            if da.at_const(dn).kind != NodeKind::NODE_STRUCT {
                continue;
            }
            let (cs, ce) = da.contracts_of(dn);
            if cs == ce {
                continue;
            }
            let binder = da.contracts.at(cs as usize).binder;
            if binder == NODE_NONE || dm == b.owner.module && binder == b.owner.node {
                continue;
            }
            if let Some(ik) = keep.ix.get(&skey_mix(0, dm as u64 << 32 | binder as u64)) {
                let iku = (*ik) as usize;
                if iku != k && iku < keep.kept.len() {
                    pairs.push(l as u64 << 32 | iku as u64);
                }
            }
        }
    }
    for j in 0..pairs.len() {
        let l = (pairs[j] >> 32) as u32;
        let iku = (pairs[j] & 0xFFFFFFFFu64) as usize;
        if inv_cache.get(&iku).is_none() {
            let mut facts = Vector::<irc::FieldFact>::new();
            let ib = &keep.kept.at(iku).body;
            if p.modules.at(ib.module as usize).has_ast {
                let ia = p.module_ast_const(ib.module);
                let mut div_fns = Vector::<(NodeId, u64, u32)>::new();
                for bi in 0..ib.blocks_len() {
                    let tm = ib.block(bi as u32).term;
                    if tm.kind != irc::TM_CALL || tm.args_len != 0 || tm.dests_len != 1 || tm.callee.module != ib.module || tm.callee.node == NODE_NONE {
                        continue;
                    }
                    let mut seen = false;
                    for di in 0..div_fns.len() {
                        if div_fns[di].0 == tm.callee.node {
                            seen = true;
                            break;
                        }
                    }
                    if seen {
                        continue;
                    }
                    if let Some(cik) = keep.ix.get(&skey_mix(0, tm.callee.module as u64 << 32 | tm.callee.node as u64)) {
                        let ciku = (*cik) as usize;
                        if ciku < keep.kept.len() {
                            let cb = &keep.kept.at(ciku).body;
                            let mut stat_consts = Vector::<(u32, u64)>::new();
                            if p.cir != null {
                                for li in 0..cb.locals_len() {
                                    let ld = cb.local(li as u32);
                                    if ld.storage == irc::LS_STATIC_REF && ld.item.node != NODE_NONE && ld.item.module as usize < p.modules.len() && p.modules.at(
                                        ld.item.module as usize,
                                    ).has_ast {
                                        let cn = p.module_ast_const(ld.item.module).at_const(ld.item.node);
                                        if cn.kind == NodeKind::NODE_CONST && !cn.as_const_def().is_static_mut && !cn.as_const_def().is_extern {
                                            let cv = unsafe (*(p.cir as *mut iri::Interp)).eval_const_in(
                                                ld.item.module,
                                                ld.item.node,
                                            );
                                            if cv.kind == iri::IV_INT && cv.i > 0 {
                                                stat_consts.push((li as u32, cv.i as u64));
                                            }
                                        }
                                    }
                                }
                            }
                            let (ok, num, gp) = ir_ct::spec_fn_const_div_sizeof(cb, ia, &stat_consts);
                            if ok {
                                let mut egps = [NODE_NONE; 8];
                                let neg = ia.fn_enclosing_generics(tm.callee.node, &mut egps);
                                for gi in 0..neg {
                                    if egps[gi as usize] == gp {
                                        div_fns.push((tm.callee.node, num, gi));
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
                ir_ct::extract_struct_inv(&mut facts, ib, ia, &div_fns);
            }
            inv_cache.insert(iku, facts);
        }
        if let Some(facts) = inv_cache.get(&iku) {
            let dst = &mut keep.kept.index_mut(k).body.field_facts;
            for fi in 0..facts.len() {
                if dst.len() >= 16 {
                    break;
                }
                let mut f = *facts.at(fi);
                f.param = l;
                dst.push(f);
            }
        }
    }
}

fn req_ast(p: &loader::Package, b: &irc::CoreBody) *const Ast {
    if (p.cg & bman::CG_NO_PROVE) != 0 || b.owner.node == NODE_NONE || (b.owner.node & NODE_BODY) != 0 || !p.modules.at(
        b.owner.module as usize,
    ).has_ast {
        return null;
    }
    let oa = p.module_ast_const(b.owner.module);
    if oa.at_const(b.owner.node).kind != NodeKind::NODE_FUNCTION || oa.attr_of(b.owner.node, AttrKind::ATTR_EXPORT) != null || p.is_entry(
        b.owner.module,
        b.owner.node,
    ) {
        return null;
    }
    return p.module_ast_const(b.module);
}

fn check_recursion(p: &loader::Package, keep: &irl::Keep, only_mod: i32, comp: &mut Vector<u32>) bool {
    let mut reported = Vector::<bool>::with_capacity(p.modules.len());
    let mut graph = Vector::<bool>::with_capacity(p.modules.len());
    for m in 0..p.modules.len() {
        reported.push(lint_reported(p, m, only_mod));
        graph.push(
            reported[m] || only_mod < 0 && p.modules.at(m).has_ast && p.module_ast_const(m as ModuleId).contracts.len() != 0,
        );
    }
    return recur::check_kept(p, keep, &reported, &graph, comp);
}

fn check_always_panics(p: &mut loader::Package, only_mod: i32) {
    if p.cir == null {
        return;
    }
    let n = p.modules.len();
    let mut jobs = Vector::<BcJob>::new();
    bc_jobs(p, &mut jobs);
    let mut w: usize = 0;
    for j in 0..jobs.len() {
        if lint_reported(p, jobs[j].m as usize, only_mod) {
            jobs.set(w, jobs[j]);
            w += 1;
        }
    }
    jobs.truncate(w);
    let ni = p.idx().items.len();
    let mut outs = Vector::<Option<Box<diag::Errors>>>::with_capacity(ni);
    for _ in 0..ni {
        outs.push(Option::<Box<diag::Errors>>::None);
    }
    let par = p.jobs != 1 && n > 1;
    let cirp = p.cir as *mut iri::Interp;
    if par {
        set_stage_locks(p, true);
    }
    let nw_ap = p.jobs.max(1) as usize;
    let mut eng_vec = Vector::<Option<Box<iri::Interp>>>::with_capacity(nw_ap);
    for _ in 0..nw_ap {
        eng_vec.push(Option::<Box<iri::Interp>>::None);
    }
    let engines = UnsafeCell::<Vector<Option<Box<iri::Interp>>>>::new(eng_vec);
    let mut ran0 = Set::<u64>::new();
    if par {
        for k in unsafe (*cirp).ran0.iter() {
            ran0.insert(*k);
        }
    }
    let mut st = ApStage { p: p, jobs: &jobs, outs: outs.index_mut(0), engines: &engines, ran0: &ran0 };
    let mut marks = Vector::<u64>::with_capacity(n);
    for m in 0..n {
        marks.push(p.modules[m].ast.get_ref().used_mark());
    }
    let mut g = sch::Jobs::independent(jobs.len());
    for j in 0..jobs.len() {
        let mj = jobs[j].m as usize;
        let tot_it = (p.idx().mod_items[mj + 1] - p.idx().mod_items[mj]).max(1) as u64;
        let ch_it = (jobs[j].hi - jobs[j].lo).max(1) as u64;
        g.cost.set(j, (p.modules[mj].source.len() as u64 * ch_it + tot_it - 1) / tot_it);
    }
    g.sort_cost = true;
    sch::run_jobs_workers(&mut g, p.jobs, ap_job_w, &mut st, null);
    if par {
        set_stage_locks(p, false);
    }
    for m in 0..n {
        p.modules[m].ast.get_mut().used_rollback(marks[m]);
    }
    let ev = engines.get_ref();
    for i in 0..ev.len() {
        if let Some(e) = ev.at(i) {
            unsafe (*cirp).st_absorb(e.get());
        }
    }
    for m in 0..n {
        let mut errs = diag::Errors::new();
        for it in p.idx().mod_items[m] as usize..p.idx().mod_items[m + 1] as usize {
            append_errs(&mut errs, outs.index_mut(it));
        }
        if errs.errors.len() != 0 {
            p.ok = false;
            errs.finalize(&p.modules[m].source, &p.modules[m].file);
            errs.log();
        }
    }
}

/// Run resolve, typecheck, and generative-struct desugaring without borrowck or emission.
/// Returns `true` when clean.
pub(package) fn check_package(p: &mut loader::Package, target: i32) bool {
    defer {
        if p.jobs != 1 {
            prt::shutdown();
        }
    }
    p.platform_filter(target);
    if !audit::check_no_trusted_code(p) || !audit::check_forbid_capabilities(p) {
        return false;
    }
    let n = p.modules.len();
    let mut want = Vector::<bool>::new();
    want.resize_default(n);
    if p.jobs != 1 && n > 1 {
        resolve_lint_par(p, &want);
        if !p.ok {
            return false;
        }
    } else {
        for i in 0..n {
            p.ok = resolve_module(p, i, false, null) && p.ok;
        }
        if !p.ok {
            return false;
        }
        gitems::build_serial(p);
    }
    p.ok = typecheck_stage(p, &want, null, null) && p.ok;
    if p.ok {
        gs::materialize_caller_locations(p);
    }
    if p.ok && p.has_generative_structs() {
        p.ok = gs::desugar_package(p, null) && p.ok;
    }
    if p.ok && !tc::check_annotated_fns(p, null) {
        p.ok = false;
    }
    return p.ok;
}

fn run_prove_kept(
    p: &mut loader::Package,
    keep: &irl::Keep,
    comp: &Vector<u32>,
    skip: &Vector<bool>,
    skip_body: []bool,
    omi_in: Option<&Map<u64, bool>>,
    held: &mut Vector<bool>,
    facts: &mut Vector<u64>,
    walked: &mut Vector<Vector<u64>>,
    track_bodies: bool,
    body_reads: &mut Vector<Vector<u64>>,
    body_held: &mut Vector<bool>,
    warned: &mut u32,
    pl: &mut loader::ProofLint,
) bool {
    let n = p.modules.len();
    let locks = p.jobs != 1;
    let mut marks = Vector::<u64>::with_capacity(n);
    for m in 0..n {
        marks.push(p.modules[m].ast.get_ref().used_mark());
    }
    if locks {
        set_stage_locks(p, true);
    }
    let ok = prv::check_kept(
        p,
        keep,
        comp,
        skip,
        skip_body,
        omi_in,
        held,
        facts,
        walked,
        track_bodies,
        body_reads,
        body_held,
        warned,
        pl,
    );
    if locks {
        set_stage_locks(p, false);
    }
    for m in 0..n {
        p.modules[m].ast.get_mut().used_rollback(marks[m]);
    }
    return ok;
}

fn lint_proofs(p: &mut loader::Package, keep: &irl::Keep, comp: &Vector<u32>, only_mod: i32) {
    if !prv::any_contracts(p) {
        return;
    }
    let n = p.modules.len();
    let mut skip = Vector::<bool>::with_capacity(n);
    for m in 0..n {
        skip.push(!p.modules[m].has_ast || !lint_reported(p, m, only_mod));
    }
    let mut held = Vector::<bool>::with_capacity(n);
    held.resize_default(n);
    let mut facts = Vector::<u64>::new();
    let mut walked = Vector::<Vector<u64>>::new();
    let mut no_br = Vector::<Vector<u64>>::new();
    let mut no_bh = Vector::<bool>::new();
    let mut warned: u32 = 0;
    let mut pl = loader::ProofLint { spent: 0, hints: Vector::<loader::ProofHint>::new() };
    let ok = run_prove_kept(
        p,
        keep,
        comp,
        &skip,
        skip.as_slice()[0..0],
        None,
        &mut held,
        &mut facts,
        &mut walked,
        false,
        &mut no_br,
        &mut no_bh,
        &mut warned,
        &mut pl,
    );
    p.ok = ok && p.ok;
    p.lint_warnings = p.lint_warnings + warned;
    p.proof_lint = pl;
}

// Run diagnostic-only lint passes (unused items/members, always-panics, recursion, discarded
// results, concurrency/unsafe, docs, proofs).
fn lint_diag_passes(p: &mut loader::Package, lkeep: &irl::Keep, lint_mod: usize) {
    lint_unused_items(p, lint_mod as i32, null);
    let cirp0 = p.cir as *mut iri::Interp;
    if cirp0 != null {
        unsafe (*cirp0).all_typed = true;
    }
    check_always_panics(p, lint_mod as i32);
    let mut comp = Vector::<u32>::new();
    p.ok = check_recursion(p, lkeep, lint_mod as i32, &mut comp) && p.ok;
    lint_discarded_results(p, lint_mod as i32);
    lint_conc_and_unsafe_par(p, lint_mod as i32);
    lint_unused_members(p, lint_mod as i32);
    if p.lint_docs {
        lint_docs_pass(p, lint_mod as i32);
    }
    if p.lint_proofs && p.ok {
        lint_proofs(p, lkeep, &comp, lint_mod as i32);
    }
}

/// Run semantic/doc/unsafe/unused/import/const lint passes on `p`.
/// Returns 0 when verified clean, 1 when errors or warnings were logged, or 2 when `fixes != null`
/// collected fixes or deferred suppressed warnings for a follow-up non-fix pass.
pub(package) fn lint_package(
    p: &mut loader::Package,
    target: i32,
    lint_mod: usize,
    fixes: *mut Vector<diag::LintFix>,
    ftexts: *mut Vector<String>,
    suggest_const: bool,
) i32 {
    defer {
        if p.jobs != 1 {
            prt::shutdown();
        }
    }
    p.platform_filter(target);
    if p.root_module != 0 {
        p.index_append();
    }
    if !audit::check_no_trusted_code(p) || !audit::check_forbid_capabilities(p) {
        return 1;
    }
    let n = p.modules.len();
    let from = p.root_module as usize;
    let mut want = Vector::<bool>::with_capacity(n);
    for i in 0..n {
        want.push(lint_reported(p, i, lint_mod as i32));
    }
    if fixes == null && p.jobs != 1 && n - from > 1 {
        resolve_lint_par(p, &want);
        if !p.ok {
            return 1;
        }
    } else {
        for i in from..n {
            let sel = want[i];
            let fx = pick(sel, fixes, null);
            let ok = resolve_module(p, i, sel, fx);
            p.ok = ok && p.ok;
        }
        if !p.ok {
            return 1;
        }
        gitems::build_serial(p);
    }
    p.ok = typecheck_stage(p, &want, fixes, ftexts) && p.ok;
    if p.ok {
        gs::materialize_caller_locations(p);
    }
    if p.ok && p.has_generative_structs() {
        p.ok = gs::desugar_package(p, null) && p.ok;
    }
    if p.ok {
        check_package_wide(p, n);
    }
    if !p.ok {
        return 1;
    }
    let mut wms = Vector::<facts::FactsWatermark>::new();
    facts_snapshot(p, &mut wms);
    let mut lkeep = irl::Keep::new();
    p.ok = borrowck_all(p, &mut lkeep, p.test_build, false) && p.ok;
    Global::trim();
    if !p.ok {
        return 1;
    }
    if facts_verify(p, &wms, "borrowck") != 0 {
        return 1;
    }
    layout_pass(p);
    let cirk = p.cir as *mut iri::Interp;
    if fixes == null {
        lint_diag_passes(p, &lkeep, lint_mod);
    }
    lint_imports_and_feature_par(p, lint_mod as i32, fixes);
    if suggest_const {
        lint_const_suggest(p, lint_mod as i32, fixes);
    }
    let mut need_recheck = false;
    if fixes != null {
        if unsafe (*fixes).len() == 0 && p.lint_warnings == 0 {
            lint_diag_passes(p, &lkeep, lint_mod);
        } else {
            need_recheck = true;
        }
    }
    if cirk != null {
        unsafe (*cirk).keep_view_clear();
    }
    if !p.ok {
        return 1;
    }
    if need_recheck {
        return 2;
    }
    if p.lint_warnings != 0 {
        return 1;
    }
    return 0;
}

// Apply prover-verified optimization `facts` (bounds-check elision, overflow-free arithmetic, tautological
// asserts, and unreachable switch arms) onto kept Core IR bodies. Returns `(checks, binops, asserts, switches)`.
fn apply_proved_facts(irkeep: &mut irl::Keep, facts: &Vector<u64>) (u32, u32, u32, u32) {
    let (mut n_chk, mut n_bin, mut n_asrt, mut n_sw) = (0u32, 0u32, 0u32, 0u32);
    let mut sw_dead = Map::<u64, Vector<u32>>::new();
    for j in 0..facts.len() {
        let f = facts[j];
        let ki = (f >> 32) as usize;
        let payload = (f & 0xFFFFFFFFu64) as u32;
        let body = &mut irkeep.kept.index_mut(ki).body;
        if (payload & irc::FACT_CALL_BOUNDS) != 0 {
            let bi = payload & irc::FACT_CALL_MASK;
            let tm = body.block(bi).term;
            if tm.kind == irc::TM_CALL {
                let kind = if (payload & irc::FACT_CALL_NOPANIC) == irc::FACT_CALL_NOPANIC {
                    irc::CP_NO_PANIC
                } else {
                    irc::CP_BOUNDS
                };
                if tm.proved != irc::CP_BOUNDS {
                    body.set_term_proved(bi, kind);
                }
            }
            continue;
        }
        let tag = payload & irc::FACT_TAG_MASK;
        let val = payload & irc::FACT_VAL_MASK;
        if tag == 0 {
            let rv = body.rvalue(payload);
            if rv.kind == irc::RV_INTRINSIC && irc::is_check(rv.c) {
                body.set_rv_check_proved(payload, irc::proven_twin(rv.c), irc::CHECK_PROVER);
                n_chk += 1;
            } else if rv.kind == irc::RV_BINARY {
                body.set_rv_check_proved(payload, rv.c, irc::CHECK_PROVER);
                n_bin += 1;
            } else if rv.kind == irc::RV_SIMD && rv.c == irc::SIMD_GATHER {
                body.set_rv_check_proved(payload, irc::SIMD_GATHER_UNCHECKED, irc::CHECK_PROVER);
                n_chk += 1;
            }
        } else if tag == irc::FACT_SW_DEAD {
            let bi = val >> 8;
            let arm = val & 0xFF;
            if arm == irc::FACT_ASSERT_ARM {
                let tm = body.block(bi).term;
                if tm.kind == irc::TM_ASSERT {
                    body.set_term_proved(bi, irc::CP_ASSUME);
                    n_asrt += 1;
                }
            } else {
                let skey = ki as u64 << 32 | bi as u64;
                if let Some(v) = sw_dead.get_mut(&skey) {
                    v.push(arm);
                } else {
                    let mut v = Vector::<u32>::new();
                    v.push(arm);
                    sw_dead.insert(skey, v);
                }
            }
        } else if tag == irc::FACT_ARITH_NUW {
            body.set_rv_pflag(val, irc::RVF_NUW);
        } else if tag == irc::FACT_ARITH_NSW {
            body.set_rv_pflag(val, irc::RVF_NSW);
        } else if tag == irc::FACT_DIV_EXACT {
            body.set_rv_pflag(val, irc::RVF_EXACT);
        } else if tag == irc::FACT_BODY_FLAGS {
            body.body_flags |= val as u8;
        } else if tag == irc::FACT_FLOAT_LOCAL {
            let ff = val >> 24 & 0xF;
            let loc = val & 0x00FFFFFF;
            if loc == 0 && body.returns == 1 {
                if (ff & irc::FF_NONNAN) != 0 {
                    body.ret_flags |= irc::CRET_F_NONNAN;
                }
                if (ff & irc::FF_FINITE) != 0 {
                    body.ret_flags |= irc::CRET_F_FINITE;
                }
                if (ff & irc::FF_NONNEG) != 0 {
                    body.ret_flags |= irc::CRET_F_NONNEG;
                }
                if (ff & irc::FF_NONEG0) != 0 {
                    body.ret_flags |= irc::CRET_F_NONEG0;
                }
            } else {
                let mut found = false;
                for q in 0..body.float_params.len() {
                    if (body.float_params[q] & 0x00FFFFFF) == loc {
                        body.float_params[q] |= ff << 24;
                        found = true;
                        break;
                    }
                }
                if !found {
                    body.float_params.push(ff << 24 | loc);
                }
            }
        } else if tag == irc::FACT_FLOAT_RV {
            let ff = val >> 24 & 0xF;
            let rid = (val & 0x00FFFFFF) as usize;
            let mut pf: u8 = 0;
            if (ff & irc::FF_NONNAN) != 0 {
                pf |= irc::RVF_F_NONNAN;
            }
            if (ff & irc::FF_FINITE) != 0 {
                pf |= irc::RVF_F_FINITE;
            }
            if (ff & irc::FF_NONNEG) != 0 {
                pf |= irc::RVF_F_NONNEG;
            }
            if (ff & irc::FF_NONEG0) != 0 {
                pf |= irc::RVF_F_NONEG0;
            }
            body.set_rv_pflag(rid as u32, pf);
        }
    }
    let mut sw_keys = Vector::<u64>::with_capacity(sw_dead.len());
    for (k, _v) in sw_dead.iter() {
        sw_keys.push(*k);
    }
    sw_keys.sort();
    for q in 0..sw_keys.len() {
        let skey = sw_keys[q];
        let ki = (skey >> 32) as usize;
        let bi = (skey & 0xFFFFFFFFu64) as usize;
        let arms = sw_dead.get(&skey).unwrap();
        let body = &mut irkeep.kept.index_mut(ki).body;
        let tm = body.block(bi as u32).term;
        if tm.kind != irc::TM_SWITCH {
            continue;
        }
        let mut dflt_dead = false;
        let mut live_tgt = irc::IR_NONE;
        let mut nlive: u32 = 0;
        for ai in 0..tm.sw_len {
            let mut dead = false;
            for aj in 0..arms.len() {
                if arms[aj] == ai {
                    dead = true;
                    break;
                }
            }
            if !dead {
                nlive += 1;
                live_tgt = (body.switch_pair((tm.sw_start + ai) as usize) & 0xFFFFFFFFu64) as u32;
            }
        }
        for aj in 0..arms.len() {
            if arms[aj] == irc::FACT_DFLT_ARM {
                dflt_dead = true;
                break;
            }
        }
        if !dflt_dead {
            nlive += 1;
            live_tgt = tm.t0;
        }
        if nlive == 1 && live_tgt != irc::IR_NONE {
            let mut nt = irc::term0(irc::TM_GOTO, tm.span);
            nt.t0 = live_tgt;
            body.set_term(bi as u32, nt);
            n_sw += 1;
        } else if nlive > 1 {
            let mut unreach = irc::IR_NONE;
            if dflt_dead || arms.len() != 0 {
                unreach = body.push_empty_block(irc::term0(irc::TM_UNREACHABLE, tm.span));
            }
            if unreach != irc::IR_NONE {
                for aj in 0..arms.len() {
                    let arm = arms[aj];
                    if arm == irc::FACT_DFLT_ARM {
                        let mut bt = body.block(bi as u32).term;
                        bt.t0 = unreach;
                        bt.proved = irc::CP_SW_COVERED;
                        body.set_term(bi as u32, bt);
                        n_sw += 1;
                    } else if arm < tm.sw_len {
                        body.set_switch_target((tm.sw_start + arm) as usize, unreach);
                        n_sw += 1;
                    }
                }
            }
        }
    }
    return (n_chk, n_bin, n_asrt, n_sw);
}

/// Run frontend, borrowck, prover, Core IR hotspot analysis, and in-memory LIR optimization
/// (when `p.opt > 0` and native backend is supported) with zero disk writes.
pub(package) fn analyze_package_hotspot(
    p: &mut loader::Package,
    target: i32,
    profile_text: str,
    has_runtime: bool,
    include_std: bool,
    bin_syms: &hotspot::BinSymTable,
    out_report: &mut hotspot::HotspotReport,
) bool {
    defer {
        if p.jobs != 1 {
            prt::shutdown();
        }
    }
    let nat_ok = nat::supported(target, p.arch);
    p.native = nat_ok;
    let so = stdlib::get_env("SC_LIR_OPT");
    p.lir_opt = if so.is_some() {
        so.unwrap().as_str() == "1"
    } else {
        p.opt > 0
    };
    p.cg = bman::cg_effective(p.opt, p.cg_on, p.cg_off);
    stamp_source_hashes(p);
    p.platform_filter(target);
    p.tok_scratch = Vector::<tok::Token>::new();
    p.index_append();
    let n = p.modules.len();
    resolve_stage(p, false);
    if !p.ok {
        return false;
    }
    {
        let mut want = Vector::<bool>::with_capacity(n);
        for _i in 0..n {
            want.push(false);
        }
        p.ok = typecheck_stage(p, &want, null, null) && p.ok;
    }
    if p.ok {
        gs::materialize_caller_locations(p);
    }
    if p.ok && p.has_generative_structs() {
        p.ok = gs::desugar_package(p, null) && p.ok;
    }
    if p.ok {
        check_package_wide(p, n);
    }
    if !p.ok {
        return false;
    }
    let cirf = p.cir as *mut iri::Interp;
    if cirf != null {
        let cirp1 = unsafe &mut *cirf;
        cirp1.all_typed = true;
        cirp1.record_folds = true;
    }
    let mut irkeep = irl::Keep::new();
    p.init_full_std();
    p.ok = borrowck_all(p, &mut irkeep, false, true) && p.ok;
    Global::trim();
    if !p.ok {
        return false;
    }
    layout_pass(p);
    let mut comp = Vector::<u32>::new();
    p.ok = check_recursion(p, &irkeep, -1, &mut comp) && p.ok;
    if !p.ok {
        return false;
    }
    let bm = if cirf != null {
        let c = unsafe &mut *cirf;
        let m = c.body_mark();
        let pv = p as *mut loader::Package;
        c.flush_asserts(flush_assert_err, pv);
        m
    } else {
        iri::BodyMark {}
    };
    if cirf != null {
        let pv = p as *mut loader::Package;
        flush_inst_asserts(p);
        unsafe (*cirf).flush_consts(flush_const_err, pv);
    }
    let mut shared_caps = cap::CaptureStore::new();
    if irkeep.kept.len() != 0 {
        shared_caps.build(p, &irkeep);
        p.cap_store = &shared_caps;
    }
    defer {
        p.cap_store = null;
    }
    if (p.cg & bman::CG_NO_PROVE) == 0 {
        let mut facts = Vector::<u64>::new();
        let empty_root = String::new();
        let shp = tuc::shapes_early(p, &empty_root);
        p.ok = prove_cached(p, &irkeep, &comp, target, false, &mut facts, &shp, null) && p.ok;
        let _ = apply_proved_facts(&mut irkeep, &facts);
        Global::trim();
    }
    skip_kept_contracts(p, &mut irkeep, p.pat_checks_run());
    if cirf != null {
        unsafe (*cirf).release_pass(bm);
    }
    for k in 0..irkeep.kept.len() {
        let o = irkeep.kept.at(k).body.owner;
        if p.ghost_fn(o) {
            *irkeep.kept.index_mut(k) = irl::KeptBody::empty(o.module, o.node);
        }
    }
    if !p.ok {
        return false;
    }

    let mut rep = hotspot::analyze(p, &irkeep, profile_text, has_runtime, include_std, bin_syms);

    if p.ok && p.native && p.lir_opt {
        p.gen_root = String::new();
        let live = compute_emit_live(p);
        if cirf != null {
            let cirp = unsafe &mut *cirf;
            cirp.call_memo.clear();
            cirp.item_memo.clear();
            cirp.ememo.clear();
            cirp.copy_kept = true;
            for m in 0..n {
                if !p.modules[m].has_ast {
                    continue;
                }
                let a = p.module_ast_const(m as ModuleId);
                for i in 0..a.nodes.len() {
                    let nd = a.at_const(i as NodeId);
                    if nd.kind != NodeKind::NODE_CONST || nd.as_const_def().is_extern {
                        continue;
                    }
                    let v = nd.as_data.const_def.value;
                    if v != NODE_NONE && !cirp.whole.contains(&(m as u64 << 32 | v as u64)) {
                        let _ = cirp.eval_const_in(m as ModuleId, i as NodeId);
                    }
                }
            }
            cirp.copy_kept = false;
            cirp.keep_view_clear();
        }
        native_header_facts(p);
        lir_lines(p);
        let plan = TestPlan::new(n);
        let mut co = CemitOut::new(n);
        let wms = Vector::<facts::FactsWatermark>::new();
        cemit_package(p, false, &plan, live.as_ptr(), target, &mut co, &mut irkeep);
        syntax_done(p, false, &wms, &mut co);
        lir_stage(p, &mut co);
        if p.ok && co.lir.is_some() {
            let post = hotspot::summarize_post_opt(&co.lir.as_ref().unwrap().deref().pkg, p.opt, p.jobs);
            hotspot::apply_post_opt(&mut rep, &post);
        }
    } else if cirf != null {
        unsafe (*cirf).keep_view_clear();
    }

    *out_report = rep;
    return p.ok;
}

/// Compile `p` in memory through LIR, optional `lir::opt`, and native/Wasm codegen, returning
/// textual LIR, optimized LIR, and disassembled machine code with source-line maps (`super-c inspect`).
pub(package) fn inspect_package(
    p: &mut loader::Package,
    target: i32,
    opts: &inspect::InspectOpts,
    out_res: &mut inspect::InspectResult,
) bool {
    defer {
        if p.jobs != 1 {
            prt::shutdown();
        }
    }
    let nat_ok = nat::supported(target, p.arch);
    if !nat_ok {
        eprintln("inspect: unsupported target/arch combination '{}/{}'", tgt::os(target).name, tgt::isa(p.arch).name);
        return false;
    }
    p.native = true;
    let so = stdlib::get_env("SC_LIR_OPT");
    p.lir_opt = if so.is_some() {
        so.unwrap().as_str() == "1"
    } else {
        p.opt > 0
    };
    p.cg = bman::cg_effective(p.opt, p.cg_on, p.cg_off);
    stamp_source_hashes(p);
    p.platform_filter(target);
    p.tok_scratch = Vector::<tok::Token>::new();
    p.index_append();
    let n = p.modules.len();
    resolve_stage(p, false);
    if !p.ok {
        return false;
    }
    {
        let mut want = Vector::<bool>::with_capacity(n);
        for _i in 0..n {
            want.push(false);
        }
        p.ok = typecheck_stage(p, &want, null, null) && p.ok;
    }
    if p.ok {
        gs::materialize_caller_locations(p);
    }
    if p.ok && p.has_generative_structs() {
        p.ok = gs::desugar_package(p, null) && p.ok;
    }
    if p.ok {
        check_package_wide(p, n);
    }
    if !p.ok {
        return false;
    }
    let cirf = p.cir as *mut iri::Interp;
    if cirf != null {
        let cirp1 = unsafe &mut *cirf;
        cirp1.all_typed = true;
        cirp1.record_folds = true;
    }
    let mut irkeep = irl::Keep::new();
    p.init_full_std();
    p.ok = borrowck_all(p, &mut irkeep, false, true) && p.ok;
    Global::trim();
    if !p.ok {
        return false;
    }
    layout_pass(p);
    let mut comp = Vector::<u32>::new();
    p.ok = check_recursion(p, &irkeep, -1, &mut comp) && p.ok;
    if !p.ok {
        return false;
    }
    let bm = if cirf != null {
        let c = unsafe &mut *cirf;
        let m = c.body_mark();
        let pv = p as *mut loader::Package;
        c.flush_asserts(flush_assert_err, pv);
        m
    } else {
        iri::BodyMark {}
    };
    if cirf != null {
        let pv = p as *mut loader::Package;
        flush_inst_asserts(p);
        unsafe (*cirf).flush_consts(flush_const_err, pv);
    }
    let mut shared_caps = cap::CaptureStore::new();
    if irkeep.kept.len() != 0 {
        shared_caps.build(p, &irkeep);
        p.cap_store = &shared_caps;
    }
    defer {
        p.cap_store = null;
    }
    let mut iroot = ocache::inspect_dir(target, p.arch);
    let mut inspect_lock = Option::<fs::File>::None;
    if iroot.len() != 0 {
        mkdir_p(&iroot);
        if PLATFORM != Platform::Wasm {
            let lp = loader::join2(&iroot, ".lock");
            let opened = fs::open(&lp, fs::OpenOptions { read: true, write: true, create: true, mode: 0o644 });
            if let Ok(mut f) = opened {
                if f.lock_exclusive(30u64 * 1000000000u64).is_ok() {
                    inspect_lock = Some(f);
                } else {
                    iroot = String::new();
                }
            } else {
                iroot = String::new();
            }
        }
    }
    p.gen_root = iroot.clone();
    if (p.cg & bman::CG_NO_PROVE) == 0 {
        let mut facts = Vector::<u64>::new();
        let shp = tuc::shapes_early(p, &iroot);
        p.ok = prove_cached(p, &irkeep, &comp, target, false, &mut facts, &shp, null) && p.ok;
        let _ = apply_proved_facts(&mut irkeep, &facts);
        Global::trim();
    }
    skip_kept_contracts(p, &mut irkeep, p.pat_checks_run());
    if cirf != null {
        unsafe (*cirf).release_pass(bm);
    }
    for k in 0..irkeep.kept.len() {
        let o = irkeep.kept.at(k).body.owner;
        if p.ghost_fn(o) {
            *irkeep.kept.index_mut(k) = irl::KeptBody::empty(o.module, o.node);
        }
    }
    if !p.ok {
        if cirf != null {
            unsafe (*cirf).keep_view_clear();
        }
        return false;
    }

    let live = compute_emit_live(p);
    if cirf != null {
        let cirp = unsafe &mut *cirf;
        cirp.call_memo.clear();
        cirp.item_memo.clear();
        cirp.ememo.clear();
        cirp.copy_kept = true;
        for m in 0..n {
            if !p.modules[m].has_ast {
                continue;
            }
            let a = p.module_ast_const(m as ModuleId);
            for i in 0..a.nodes.len() {
                let nd = a.at_const(i as NodeId);
                if nd.kind != NodeKind::NODE_CONST || nd.as_const_def().is_extern {
                    continue;
                }
                let v = nd.as_data.const_def.value;
                if v != NODE_NONE && !cirp.whole.contains(&(m as u64 << 32 | v as u64)) {
                    let _ = cirp.eval_const_in(m as ModuleId, i as NodeId);
                }
            }
        }
        cirp.copy_kept = false;
        cirp.keep_view_clear();
    }
    native_header_facts(p);
    p.debug_info = true;
    lir_lines(p);
    let plan = TestPlan::new(n);
    let mut co = CemitOut::new(n);
    co.tuc_force_miss.reserve(n);
    for m in 0..n {
        co.tuc_force_miss.push(opts.include_std || inspect::is_user_module(p, m));
    }
    let wms = Vector::<facts::FactsWatermark>::new();
    cemit_package(p, false, &plan, live.as_ptr(), target, &mut co, &mut irkeep);
    syntax_done(p, false, &wms, &mut co);
    if !p.ok || co.lir.is_none() {
        if p.ok {
            eprintln("inspect: LIR lowering produced no package");
        }
        return false;
    }

    let mut res = inspect::InspectResult::empty();
    res.target_name = String::from_str(tgt::os(target).name);
    res.arch_name = String::from_str(tgt::isa(p.arch).name);
    res.opt = p.opt;
    let src_file = if p.root_module >= 0 && p.root_module as usize < p.modules.len() {
        p.modules.at(p.root_module as usize).file.clone()
    } else {
        String::new()
    };
    res.source_file = src_file.clone();

    if opts.want_lir {
        let pkg0 = &co.lir.as_ref().unwrap().deref().pkg;
        let pf0 = inspect::primary_lir_file(pkg0, &src_file);
        let f0 = inspect::select_funcs(p, pkg0, pf0, opts.include_std, &opts.fn_filter);
        res.lir = inspect::render_lir_stage(pkg0, f0[0..f0.len()], pf0);
        res.has_lir = true;
    }

    lir_stage(p, &mut co);
    if co.tuc_path.len() != 0 {
        let tmp = tmp_of(&co.tuc_path);
        let ok_tuc = p.ok && co.skips == 0 && co.tuc_ok;
        let _ = settle(&tmp, &co.tuc_path, ok_tuc);
        if ok_tuc && co.tuc_keys.len() != 0 && p.gen_root.len() != 0 {
            let mut rec_txt = String::new();
            let base = nat_base(p);
            for m in 0..p.modules.len() {
                rec_txt.format_into("{} {}\n", (co.tuc_keys[m] ^ base) & ~NAT_FLAGS, p.modules[m].path.as_str());
            }
            let nat_rp = build_out_path(&p.gen_root, NAT_RECORD, "");
            let _ = write_file_atomic(&nat_rp, &rec_txt);
        }
    }
    inspect_lock = None;
    if !p.ok || co.lir.is_none() {
        return false;
    }
    let mut l = replace(&mut co.lir, Option::<Box<lw::Lower>>::None).unwrap();
    let pkg1 = &mut l.deref_mut().pkg;
    pkg1.debug = true;
    let pf1 = inspect::primary_lir_file(pkg1, &src_file);
    let f1 = inspect::select_funcs(p, pkg1, pf1, opts.include_std, &opts.fn_filter);

    if opts.want_opt_lir {
        res.opt_lir = inspect::render_lir_stage(pkg1, f1[0..f1.len()], pf1);
        res.has_opt_lir = true;
    }

    if opts.want_asm {
        let mut why = String::new();
        if !nat::prepare(pkg1, target, p.arch, &mut why) {
            eprintln("inspect: prepare failed: {}", why.as_str());
            return false;
        }
        let (ok_asm, asm_stage) = inspect::render_asm_stage(pkg1, target, p.arch, f1[0..f1.len()], pf1, &mut why);
        if !ok_asm {
            eprintln("inspect: codegen failed: {}", why.as_str());
            return false;
        }
        res.disasm = asm_stage;
        res.has_asm = true;
    }

    *out_res = res;
    return true;
}

/// Streaming emission callback invoked from a single thread as each output file completes.
/// `kind`: 0 = header or pack member, 1 = C unit, 2 = shared `__sc_fwd.h` for PCH, 3 = native object.
pub(package) struct EmitSink {
    pub(package) ctx: *mut void,
    pub(package) notify: fn(*mut void, str, str, i32, bool) void,
    pub(package) objs: *mut lku::Mem,
}

fn sink_notify(sink: *mut EmitSink, pr: &mut prb::Probe, path: str, body: str, kind: i32, changed: bool) {
    if sink != null {
        let m9 = pr.start();
        let s = unsafe &*sink;
        let f = s.notify;
        f(s.ctx, path, body, kind, changed);
        pr.stop(prb::P_SYNC, m9);
    }
}

fn publish_out(sink: *mut EmitSink, pr: &mut prb::Probe, path: &mut String, body: str, kind: i32) bool {
    let rc = publish_file(path.as_str(), body);
    if rc < 0 {
        unsafe stdio::perror(path.cstr());
        return false;
    }
    sink_notify(sink, pr, path.as_str(), body, kind, rc == 1);
    return true;
}

const PUB_PAR_MIN: usize = 64;
const PUB_WORKERS: usize = 4;

// Parallel atomic file-write task publishing a range `[lo, hi)` of generated C/header artifacts to disk.
struct PubTask {
    pub(package) path: *const String,
    pub(package) text: *const usize,
    pub(package) len: *const usize,
    pub(package) rc: *mut i32,
    pub(package) lo: u64,
    pub(package) hi: u64,
}

unsafe extend PubTask as Send {}

fn pub_range(t: PubTask) {
    for i in t.lo as usize..t.hi as usize {
        let body = unsafe str::from_raw(t.text[i] as *const u8, t.len[i]);
        unsafe t.rc[i] = publish_file(unsafe t.path[i].as_str(), body);
    }
}

fn publish_batch(
    paths: &Vector<String>,
    texts: &Vector<usize>,
    lens: &Vector<usize>,
    rc: &mut Vector<i32>,
    jobs: u32,
    release: bool,
) {
    let n = paths.len();
    rc.resize_default(n);
    if n == 0 {
        return;
    }
    if n >= 32 && bfs::publish_files(paths, texts, lens, rc) {
        return;
    }
    let nw = if jobs == 1 || n < PUB_PAR_MIN {
        1
    } else {
        PUB_WORKERS.min(jobs as usize)
    };
    let t0 = PubTask {
        path: paths.as_ptr(),
        text: texts.as_ptr(),
        len: lens.as_ptr(),
        rc: rc.index_mut(0),
        lo: 0,
        hi: n as u64,
    };
    if nw == 1 {
        pub_range(t0);
        return;
    }
    let wg = psync::WaitGroup::new();
    for w in 0..nw {
        let mut t = t0;
        t.lo = (n * w / nw) as u64;
        t.hi = (n * (w + 1) / nw) as u64;
        wg.add(1);
        let wgc = wg.clone();
        launch || {
            pub_range(t);
            wgc.done();
        };
    }
    wg.wait_masked();
    if release {
        prt::shutdown();
    }
}

fn stage_ms(on: bool, t0: &mut i64, label: str) {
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

fn resolve_stage(p: &mut loader::Package, lint: bool) {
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

fn try_load_prelude(p: &mut loader::Package, e: &mut iri::Interp, cache: str, key: u64, cid: u64) bool {
    let mut at: usize = 0;
    switch pimg::read(cache, key, cid, &mut at) {
        Some(b) => {
            let mut t = p.settings_copy();
            if pimg::load(&mut t, e, b.as_str().slice(at, b.len())) {
                *p = t;
                p.bind_types();
                return true;
            }
            e.pending.clear();
            e.pending_consts.clear();
            e.pending_strict.clear();
            e.inst_asserts.clear();
            return false;
        },
        None => {
            return false;
        },
    }
}

/// Load and check the std prelude up to the prelude gate (or restore it from the prelude cache
/// in `cache`), while speculatively parsing `root_file`'s closure in the background.
/// Runs prelude checks under default evaluator budgets; returns `false` on error.
pub(package) fn prelude_stage(
    p: &mut loader::Package,
    e: &mut iri::Interp,
    std_dir: str,
    root_file: str,
    target: i32,
    jobs: u32,
    cache: str,
) bool {
    let key = pimg::key(p, std_dir, target);
    let cid = pimg::cache_id(cache);
    if cid != 0 && try_load_prelude(p, e, cache, key, cid) {
        return true;
    }
    let _lk = pimg::lock_key(cache, key, cid);
    if cid != 0 && try_load_prelude(p, e, cache, key, cid) {
        return true;
    }
    let mut img = String::new();
    let mut spec = loader::UserSpec::new();
    {
        let mut q = p.settings_copy();
        q.root_dir = q.std_root.clone();
        q.alt_root = String::new();
        let std_id = if cid != 0 {
            pimg::dir_id(std_dir)
        } else {
            0 as u64
        };
        let taken = clock::wall_ns();
        q.load_prelude_stage(std_dir, q.bootstrap, target);
        if !q.ok {
            p.ok = false;
            return false;
        }
        spec = p.spec_user(&q, root_file, target);
        q.jobs = jobs;
        let mut qe = iri::interp_master((&mut q) as *mut loader::Package, 0, 0);
        q.cir = &mut qe;
        if !check_prelude(&mut q, target) {
            spec.join();
            p.ok = false;
            return false;
        }
        img = pimg::save(&q, &qe);
        if cid != 0 && q.lint_warnings == 0 {
            pimg::write(cache, key, cid, &q, std_dir, std_id, taken, &img);
        }
    }
    let mut t = p.settings_copy();
    let ok = pimg::load(&mut t, e, &img);
    if !ok {
        panic("the prelude image did not load back");
    }
    *p = t;
    p.bind_types();
    p.adopt_user(spec);
    return true;
}

fn check_prelude(q: &mut loader::Package, target: i32) bool {
    if q.modules.len() == 0 {
        return true;
    }
    q.carry.keep = true;
    q.platform_filter(target);
    resolve_stage(q, false);
    if !q.ok {
        return false;
    }
    let mut want = Vector::<bool>::new();
    want.resize_default(q.modules.len());
    q.ok = typecheck_stage(q, &want, null, null) && q.ok;
    if !q.ok {
        return false;
    }
    let n = q.idx().items.len();
    let c = &mut q.carry;
    c.keep = false;
    c.items = n as u32;
    for i in 0..n {
        c.state.push(q.sched.state[i]);
        c.ret_attr.push(q.sched.ret_attr[i]);
    }
    let mut it = q.sched.dyn_edges.get_ref().iter();
    loop {
        switch it.next() {
            Some(d) => {
                c.dyn_edges.insert(*d);
            },
            None => {
                break;
            },
        }
    }
    let nm = q.modules.len();
    let mut pmh = Vector::<u64>::with_capacity(nm);
    let mut pnonfn = Vector::<u64>::with_capacity(nm);
    for m in 0..nm {
        let pnm = prove_mod_name(q, m, "", "");
        pmh.push(fnv_cont(FNV_BASIS, &pnm));
        pnonfn.push(irch::nonfn_mod_hash(q, m));
    }
    let mut psym = irch::build_sym_table(q, &pmh, 0);
    let mut pshell_h = Vector::<u64>::new();
    pshell_h.resize_default(nm);
    let mut pshells = Vector::<u64>::new();
    let mut seen_sh = Set::<NodeId>::new();
    for m in 0..nm {
        if !q.modules.at(m).has_ast {
            continue;
        }
        let a = q.module_ast_const(m as ModuleId);
        if a.contracts.len() == 0 {
            continue;
        }
        seen_sh.clear();
        let mut tcache = Map::<u32, u64>::new();
        for j in 0..a.contracts.len() {
            let o = a.contracts.at(j).owner;
            if (o & NODE_BODY) != 0 || a.at_const(o).kind != NodeKind::NODE_FUNCTION || a.ext(o).function.body != NODE_NONE {
                continue;
            }
            if seen_sh.contains(&o) {
                continue;
            }
            seen_sh.insert(o);
            let mut lw = irl::Lowerer::new(q, m as ModuleId, o);
            if !lw.lower_fn(o) {
                continue;
            }
            let sh_h = irch::body_hash(q, &lw.body, &pmh, &psym, &mut tcache);
            let sk_dk = m as u64 << 32 | o as u64;
            pshells.push(sk_dk);
            pshells.push(sh_h);
            let sk0 = psym.get(m, o);
            let sk = if sk0 != 0 {
                sk0
            } else {
                skey_mix(pmh[m], o)
            };
            let mh = ch::splitmix(sk ^ sh_h ^ 0x5348454C4C5F3031u64);
            pshell_h.set(m, pshell_h[m].wrapping_add(mh));
        }
    }
    q.carry.prove_mh = pmh;
    q.carry.prove_nonfn = pnonfn;
    q.carry.prove_shell_h = pshell_h;
    q.carry.prove_shells = pshells;
    q.carry.prove_sym_off = replace(&mut psym.mod_off, Vector::<u32>::new());
    q.carry.prove_sym_len = replace(&mut psym.mod_len, Vector::<u32>::new());
    q.carry.prove_sids = replace(&mut psym.sids, Vector::<u64>::new());
    return true;
}

// All non-std/non-ffi compiler source modules, used to stamp `COMPILER_SOURCE_HASH`.
const fn is_compiler_module(path: str) bool {
    return !path.starts_with("__std::") && !path.starts_with("std::") && !path.starts_with("ffi::") && !path.starts_with(
        "tests::",
    ) && !path.starts_with("ci::") && !path.starts_with("__test");
}

// Modules whose source changes can alter proof obligations or proof-key hashing for identical Core IR.
const fn is_prover_module(path: str) bool {
    return path.starts_with("prove::") || path == "ir::core" || path == "ir::chash" || path == "ir::contracts" || path == "ir::facts" || path == "ir::capture" || path == "ir::layout" || path == "ir::recursion" || path == "ir::interp" || path == "ir::inline" || path == "ir::tailcall" || path == "target::table";
}

// Modules whose source changes can alter native codegen, object emission, or LIR piece keying for identical LIR.
const fn is_codegen_module(path: str) bool {
    return path.starts_with("codegen::") || path.starts_with("target::") || path == "lir::ir" || path == "lir::chash" || path == "lir::config" || path == "lir::inline" || path == "lir::opt" || path == "lir::rebuild" || path == "lir::switches" || path == "lir::verify" || path == "ir::core" || path == "ir::cpu_features" || path == "utils::bits" || path == "utils::names";
}

// Modules whose source changes can alter checked prelude semantics or `PlainPersist` struct layouts.
const fn is_prelude_module(path: str) bool {
    return path.starts_with("ast::") || path.starts_with("lexer::") || path.starts_with("resolver::") || path.starts_with(
        "typechecker::",
    ) || path.starts_with("pattern::") || path.starts_with("hir::") || path == "module::loader" || path == "graph::items" || path == "ir::core" || path == "ir::cpu_features" || path == "ir::interp" || path == "ir::ctfe_vm" || path == "ir::layout" || path == "ir::lower" || path == "ir::recursion" || path == "ir::contracts" || path == "ir::facts" || path == "ir::capture" || path == "ir::inline" || path == "ir::tailcall" || path == "driver::prelude_image" || path == "driver::util" || path == "target::table" || path == "build_system::manifest" || path == "build_system::objcache" || path == "utils::persist" || path == "utils::bits" || path == "utils::names" || path == "utils::diag_codes" || path == "utils::errors";
}

fn hash_matching_modules(p: &loader::Package, seed: u64, pred: fn(str) bool) u64 {
    let mut ms = Vector::<usize>::new();
    for m in 0..p.modules.len() {
        if pred(&p.modules.at(m).path) {
            ms.push(m);
        }
    }
    ms.sort_by(
        |a: &usize, b: &usize| {
            let sa = p.modules.at(*a).path.as_str();
            let sb = p.modules.at(*b).path.as_str();
            return if sa < sb {
                -1
            } else if sa > sb {
                1
            } else {
                0
            };
        },
    );
    let mut h = seed;
    for i in 0..ms.len() {
        let md = p.modules.at(ms[i]);
        let tid = pick(md.tok_id != 0, md.tok_id, md.src_id);
        h = skey_mix(fnv_cont(h, &md.path), tid);
    }
    h = ch::splitmix(h);
    return if h == 0 {
        1
    } else {
        h
    };
}

fn stamp_fn_u64(p: &mut loader::Package, u: usize, name: str, h: u64) {
    let a = p.module_ast_const(u as ModuleId);
    let items = a.at_const(a.root).as_data.program.items;
    let src = p.modules.at(u).source.as_str();
    let mut start: usize = usize::MAX;
    for i in 0..items.len {
        let id = a.list(items)[i as usize];
        let nd = a.at_const(id);
        if nd.kind != NodeKind::NODE_FUNCTION {
            continue;
        }
        let nsp = a.at_const(a.ext(id).function.name).as_data.name.text;
        if src.slice(nsp.start as usize, nsp.end as usize) != name {
            continue;
        }
        let b = a.ext(id).function.body;
        let mut bs_st: usize = 0;
        let mut bs_en: usize = 0;
        if b != NODE_NONE && a.valid(b) {
            let bs = a.at_const(b).span;
            bs_st = bs.start as usize;
            bs_en = bs.end as usize;
        } else if b != NODE_NONE && Ast::in_body(b) {
            if let Some(sp) = a.body_spans.get(&b) {
                bs_st = (*sp >> 32) as usize;
                bs_en = (*sp & 0xFFFFFFFF) as usize;
            }
        }
        if bs_st >= bs_en || bs_en > src.len() {
            return;
        }
        let pos = src.slice(bs_st, bs_en).find("0x0000000000000000u64");
        if pos < 0 {
            return;
        }
        start = bs_st + pos as usize + 2;
        break;
    }
    if start == usize::MAX {
        return;
    }
    let hex = "0123456789abcdef";
    let dst = &mut p.modules[u].source;
    for k in 0..16usize {
        let nib = (h >> ((15 - k) * 4) as u64 & 15u64) as usize;
        dst.set_byte(start + k, hex[nib]);
    }
}

// During self-compilation, patch `driver::util::{compiler,prover,codegen,prelude}_source_hash`'s
// 16-hex-digit zero literals inside their function bodies in memory without changing byte length
// (preserving spans), `Module.src_id` (matching disk), or `driver::util`'s declaration shape
// (preventing `.prove` invalidation cascades across all `driver::util` importers).
fn stamp_source_hashes(p: &mut loader::Package) {
    let um = p.find("driver::util");
    if um < 0 || p.find("prove::prove") < 0 || p.find("driver::emit") < 0 {
        return;
    }
    let u = um as usize;
    if !p.modules.at(u).has_ast {
        return;
    }
    let ha = hash_matching_modules(p, 0x434F4D50494C4552u64, is_compiler_module);
    let hp = hash_matching_modules(p, 0x50524F56455F4944u64, is_prover_module);
    let hc = hash_matching_modules(p, 0x434F444547454E5Fu64, is_codegen_module);
    let hl = hash_matching_modules(p, 0x5052454C5544455Fu64, is_prelude_module);
    stamp_fn_u64(p, u, "compiler_source_hash", ha);
    stamp_fn_u64(p, u, "prover_source_hash", hp);
    stamp_fn_u64(p, u, "codegen_source_hash", hc);
    stamp_fn_u64(p, u, "prelude_source_hash", hl);
    p.stamp_mod = u as i32;
    p.stamp_hash = ch::splitmix(skey_mix(skey_mix(skey_mix(ha, hp), hc), hl)) | 1;
}

/// Compile `p` through the full pipeline into `<gen_root>`, pruning orphaned outputs.
/// Links into `out_bin` when non-empty, or builds and runs `@test` cases when `topts.enabled`
/// and `sink == null`. Returns the process exit code (0 on success).
pub(package) fn run_package(
    p: &mut loader::Package,
    topts: *const TestOpts,
    out_bin: str,
    target: i32,
    lint: bool,
    sink: *mut EmitSink,
) i32 {
    return run_package_ws(p, topts, out_bin, target, lint, sink, null);
}

/// Variant of `run_package` that optionally persists `.ws_image` / `.ws_objs` when `ws_cfg != null`.
pub(package) fn run_package_ws(
    p: &mut loader::Package,
    topts: *const TestOpts,
    out_bin: str,
    target: i32,
    lint: bool,
    sink: *mut EmitSink,
    ws_cfg: *mut WsSaveCfg,
) i32 {
    defer {
        if p.jobs != 1 {
            prt::shutdown();
        }
    }
    let tstat = stdlib::getenv("SC_CEMIT_STATS") != null;
    let mut tp0 = ticks_ms();
    let links = sink != null || out_bin.len() != 0 || topts != null && unsafe (*topts).enabled;
    if links && !nat::supported(target, p.arch) {
        eprintln(
            "super-c: no native backend for {} on {}: `--emit-c` writes the program's C",
            tgt::os(target).name,
            tgt::isa(p.arch).name,
        );
        return 1;
    }
    p.native = links;
    let so = stdlib::get_env("SC_LIR_OPT");
    p.lir_opt = if so.is_some() {
        so.unwrap().as_str() == "1"
    } else {
        p.opt > 0
    };
    p.cg = bman::cg_effective(p.opt, p.cg_on, p.cg_off);
    stamp_source_hashes(p);
    syntax_stats_report(p, "parse");
    p.platform_filter(target);
    if !audit::check_no_trusted_code(p) || !audit::check_forbid_capabilities(p) {
        return 1;
    }
    p.tok_scratch = Vector::<tok::Token>::new();
    p.index_append();
    let n = p.modules.len();
    let istats = stdlib::getenv("SC_ITEM_STATS") != null;
    p.icost_on = istats && p.jobs == 1;
    resolve_stage(p, lint);
    if !p.ok {
        return 1;
    }
    bst::mark(bst::B_RESOLVE);
    syntax_stats_report(p, "resolve");
    stage_ms(tstat, &mut tp0, "phase resolve");
    {
        let mut want = Vector::<bool>::with_capacity(n);
        for i in 0..n {
            want.push(lint && lint_reported(p, i, -1));
        }
        p.ok = typecheck_stage(p, &want, null, null) && p.ok;
    }
    if p.ok {
        gs::materialize_caller_locations(p);
    }
    if p.ok && p.has_generative_structs() {
        p.ok = gs::desugar_package(p, null) && p.ok;
    }
    if p.ok {
        let td0 = ticks_ms();
        check_package_wide(p, n);
        if tstat {
            eprint("typecheck-stage conformances+obligations: {} ms\n", ticks_ms() - td0);
        }
    }
    if !p.ok {
        return 1;
    }
    bst::mark(bst::B_TYPECHECK);
    syntax_stats_report(p, "typecheck");
    ts_phase("typecheck");
    if p.icost_on && p.cir != null {
        let ce9 = unsafe &*(p.cir as *const iri::Interp);
        eprint(
            "item-stats evaluation: {} bodies lowered from syntax during typecheck, {} refusals\n",
            ce9.st_fresh,
            ce9.body_miss_n,
        );
    }
    stage_ms(tstat, &mut tp0, "phase typecheck");
    let mut co = CemitOut::new(n);
    let mut wms = Vector::<facts::FactsWatermark>::new();
    facts_snapshot(p, &mut wms);
    // Set `all_typed` before borrowck so constant folds during lowering match backend evaluation.
    if p.cir != null {
        let cirp1 = unsafe &mut *(p.cir as *mut iri::Interp);
        cirp1.all_typed = true;
        cirp1.record_folds = true;
    }
    let mut irkeep = irl::Keep::new();
    let testing = topts != null && unsafe (*topts).enabled;
    p.init_full_std();
    if ws_cfg != null && lint {
        compute_unique_lint_refs(p, unsafe &mut (*ws_cfg).mod_unique_lint);
    }
    let co_ptr = if ws_cfg != null {
        unsafe &mut (*ws_cfg).mod_co
    } else {
        null
    };
    p.ok = borrowck_all_co(p, &mut irkeep, testing, true, co_ptr) && p.ok;
    Global::trim();
    if !p.ok {
        return 1;
    }
    bst::mark(bst::B_BORROWCK);
    syntax_stats_report(p, "borrowck");
    ts_phase("borrowck");
    stage_ms(tstat, &mut tp0, "phase borrowck");
    if tstat && p.cir != null {
        let ce9 = unsafe &*(p.cir as *const iri::Interp);
        eprint(
            "interp bodies after borrowck: {} lookups, {} kept hits, {} fresh lowerings ({} generic instances, {} not kept)\n",
            ce9.st_lookups,
            ce9.st_kept_hits,
            ce9.st_fresh,
            ce9.st_fresh_generic,
            ce9.st_fresh_miss,
        );
    }
    if facts_verify(p, &wms, "borrowck") != 0 {
        return 1;
    }
    layout_pass(p);
    stage_ms(tstat, &mut tp0, "phase verify+layout");
    if lint {
        lint_unused_items(p, -1, null);
        lint_feature_unsafe(p, -1, null);
        stage_ms(tstat, &mut tp0, "phase lint");
    }
    for m in 0..n {
        if p.modules[m].has_ast {
            p.modules[m].ast.get_mut().release_checked_tables();
        }
    }
    let mut comp = Vector::<u32>::new();
    p.ok = check_recursion(p, &irkeep, -1, &mut comp) && p.ok;
    stage_ms(tstat, &mut tp0, "phase recursion");
    // Flush deferred asserts and constants before proving so `ce_sites` records are complete.
    let cirf = p.cir as *mut iri::Interp;
    let bm = if cirf != null {
        let c = unsafe &mut *cirf;
        let m = c.body_mark();
        let pv = p as *mut loader::Package;
        c.all_typed = true;
        c.flush_asserts(flush_assert_err, pv);
        m
    } else {
        iri::BodyMark {}
    };
    if cirf != null {
        let pv = p as *mut loader::Package;
        flush_inst_asserts(p);
        unsafe (*cirf).flush_consts(flush_const_err, pv);
    }
    if irkeep.kept.len() != 0 && stdlib::getenv("SC_LIR_EVAL") == null {
        p.release_bodies_early();
    }
    Global::trim();
    let mut shared_caps = cap::CaptureStore::new();
    if irkeep.kept.len() != 0 {
        shared_caps.build(p, &irkeep);
        p.cap_store = &shared_caps;
    }
    defer {
        p.cap_store = null;
    }
    if (p.cg & bman::CG_NO_PROVE) == 0 {
        let mut facts = Vector::<u64>::new();
        let groot = p.gen_root.clone();
        let shp = tuc::shapes_early(p, &groot);
        p.ok = prove_cached(p, &irkeep, &comp, target, tstat, &mut facts, &shp, ws_cfg) && p.ok;
        for j in 0..facts.len() {
            let o = irkeep.kept.at((facts[j] >> 32) as usize).body.owner;
            let key = o.module as u64 << 32 | o.node as u64;
            let h = ch::splitmix(key ^ (facts[j] & 0xFFFFFFFFu64) << 32 ^ 0x2545F4914F6CDD1Du64);
            let s = p.prove_fd.get(&key).map(|x: &u64| *x).unwrap_or(0);
            p.prove_fd.insert(key, s.wrapping_add(h));
        }
        let (n_chk, n_bin, n_asrt, n_sw) = apply_proved_facts(&mut irkeep, &facts);
        if tstat {
            eprint("prove facts: {} bounds, {} binop, {} assert, {} switch\n", n_chk, n_bin, n_asrt, n_sw);
        }
        Global::trim();
        stage_ms(tstat, &mut tp0, "phase prove");
    }
    if ws_cfg != null && p.ok && (p.cg & bman::CG_NO_PROVE) == 0 && prv::any_contracts(p) {
        let omi_ws = prv::omi_set_of(p, &irkeep);
        let imp_ws = prv::impure_const_set(p, &irkeep);
        unsafe (*ws_cfg).prove_blob = wsim::pack_prove_blob(p, &irkeep, &omi_ws, &imp_ws);
    }
    skip_kept_contracts(p, &mut irkeep, p.pat_checks_run());
    if tstat {
        let (mut nr, mut nrl, mut nnn, mut nfr, mut nfrl, mut nff) = (0u32, 0u32, 0u32, 0u32, 0u32, 0u32);
        for k in 0..irkeep.kept.len() {
            let b = &irkeep.kept.at(k).body;
            nr += (b.entry_ranges.len() / 3) as u32;
            nrl += b.entry_rels.len() as u32;
            nnn += b.entry_nonnull.count_ones() as u32;
            nfr += (b.entry_field_ranges.len() / 3) as u32;
            nfrl += b.entry_field_rels.len() as u32;
            nff += b.field_facts.len() as u32;
        }
        eprint(
            "contract bridge: {} ranges, {} rels, {} nonnull, {} field_ranges, {} field_rels, {} field_facts\n",
            nr,
            nrl,
            nnn,
            nfr,
            nfrl,
            nff,
        );
    }
    if cirf != null {
        let rd = replace(unsafe &mut (*cirf).reads, null);
        check_always_panics(p, -1);
        let cir_r = unsafe &mut *cirf;
        cir_r.reads = rd;
        stage_ms(tstat, &mut tp0, "phase panics");
        if tstat {
            eprint(
                "interp bodies: {} lookups, {} kept hits, {} fresh lowerings ({} generic instances, {} not kept), {} boxes retained by the master engine\n",
                cir_r.st_lookups,
                cir_r.st_kept_hits,
                cir_r.st_fresh,
                cir_r.st_fresh_generic,
                cir_r.st_fresh_miss,
                cir_r.bodies.len(),
            );
        }
        cir_r.release_pass(bm);
    }
    for k in 0..irkeep.kept.len() {
        let o = irkeep.kept.at(k).body.owner;
        if p.ghost_fn(o) {
            *irkeep.kept.index_mut(k) = irl::KeptBody::empty(o.module, o.node);
        } else {
            let kb = irkeep.kept.index_mut(k);
            if kb.body.user_moves.capacity() != 0 {
                kb.body.user_moves = Vector::<u64>::new();
            }
            if kb.body.tail_jumps.capacity() != 0 {
                kb.body.tail_jumps = Vector::<u32>::new();
            }
            if kb.body.quants.capacity() != 0 {
                kb.body.quants = Vector::<irc::QuantSite>::new();
            }
        }
    }
    Global::trim();
    if !p.ok {
        return 1;
    }
    bst::mark(bst::B_CHECKS);
    ts_phase("checks");
    stage_ms(tstat, &mut tp0, "phase lint+panics");
    let mut plan = TestPlan::new(n);
    if testing {
        test_plan_build(p, &mut plan);
        if !plan.ok {
            return 1;
        }
    }

    default_gen_root(p);
    let gr9 = String::from_str(&p.gen_root);
    let fresh_tree = !is_dir(&gr9);
    let root = gr9.as_str();
    let mut keep = Vector::<String>::new();
    let mut err = false;
    if p.native {
        mkdir_p(root);
    } else {
        let rt9 = write_super_rt(&gr9, (p.cg & bman::CG_RELAXED_ACQUIRE) != 0);
        err = rt9 < 0;
        keep.push(build_out_path(root, "super_rt", ".h"));
        if !err {
            sink_notify(sink, &mut co.pr, keep.at(0).as_str(), "", 0, rt9 != 0);
        }
    }
    ext_c_collect(p, &mut err, target);
    stage_ms(tstat, &mut tp0, "phase rt+ext");
    let live = compute_emit_live(p);
    stage_ms(tstat, &mut tp0, "phase live");
    let mut order = Vector::<ModuleId>::new();
    p.emit_order(&mut order);
    syntax_stats_report(p, "prepare");
    if p.cir != null {
        let cirp = unsafe &mut *(p.cir as *mut iri::Interp);
        cirp.call_memo.clear();
        cirp.item_memo.clear();
        cirp.ememo.clear();
        cirp.copy_kept = true;
        for m in 0..n {
            if !p.modules[m].has_ast {
                continue;
            }
            let a = p.module_ast_const(m as ModuleId);
            for i in 0..a.nodes.len() {
                let nd = a.at_const(i as NodeId);
                if nd.kind != NodeKind::NODE_CONST || nd.as_const_def().is_extern {
                    continue;
                }
                let v = nd.as_data.const_def.value;
                if v != NODE_NONE && !cirp.whole.contains(&(m as u64 << 32 | v as u64)) {
                    let _ = cirp.eval_const_in(m as ModuleId, i as NodeId);
                }
            }
        }
        cirp.copy_kept = false;
        cirp.keep_view_clear();
    }
    if istats {
        gitems::finalize(p);
    }
    bst::mark(bst::B_PREPARE);
    ts_phase("prepare");
    {
        let cirg = p.cir as *mut iri::Interp;
        if cirg != null {
            unsafe (*cirg).record_folds = true;
        }
    }
    stage_ms(tstat, &mut tp0, "phase mid");
    if p.native || lct::loaded(p) {
        native_header_facts(p);
        stage_ms(tstat, &mut tp0, "phase native facts");
    }
    lir_lines(p);
    if !ext::run_stage(ext::STAGE_BEFORE_EMISSION, p, null) {
        return 1;
    }
    let orep = if p.opt_report.len() != 0 {
        optr::Report::on()
    } else {
        optr::Report::off()
    };
    p.opt_rep = if orep.on {
        &orep
    } else {
        null
    };
    if p.ok && p.layout_report.len() != 0 && !layrep::write(p, &p.layout_report) {
        p.ok = false;
    }
    if p.ok && p.dts_out.len() != 0 && !wdts::write(p, &p.dts_out) {
        p.ok = false;
    }
    cemit_package_ws(p, testing, &plan, live.as_ptr(), target, &mut co, &mut irkeep, ws_cfg);
    syntax_done(p, testing, &wms, &mut co);
    lir_stage(p, &mut co);
    p.opt_rep = null;
    if p.ok && orep.on && !orep.write(&p.opt_report) {
        p.ok = false;
    }
    report_fold_errs(p);
    if !p.ok {
        err = true;
    }
    let deep = report_refusals(p, &mut co.refused, true);
    if deep {
        err = true;
    }
    if co.skips != 0 && !co.len_faults {
        let _ = report_refusals(p, &mut co.refused, false);
        if !deep {
            eprint("error: internal: the backend refused {} emissions\n", co.skips);
            if p.bootstrap {
                eprint(
                    "  = note: under --bootstrap-tags, a body that calls an intrinsic this compiler does not know cannot be emitted\n",
                );
            }
        }
        err = true;
    }
    if testing && stdlib::getenv("SC_LIR") != null && stdlib::getenv("SC_LIR_EVAL") != null {
        return pick(err, 1, 0);
    }
    let osink = pick(!err, sink, null);
    let wtree = !err || sink == null;
    let mut keep_mod = live;
    for m9 in 0..n {
        if co.asm_has[m9] {
            keep_mod.set(m9, true);
        }
    }
    let mut eoff = Vector::<u32>::new();
    eoff.resize_default(n + 2);
    for e9 in 0..co.edges.len() {
        let src9 = ((co.edges[e9] >> 32) as usize).min(n);
        assert(e9 == 0 || ((co.edges[e9 - 1] >> 32) as usize).min(n) <= src9, "cross-TU edges are grouped by source");
        eoff.set(src9 + 1, eoff[src9 + 1] + 1);
    }
    for s9 in 0..n + 1 {
        eoff.set(s9 + 1, eoff[s9 + 1] + eoff[s9]);
    }
    let mut stack9 = Vector::<usize>::with_capacity(n + 1);
    stack9.push(n);
    for m9 in 0..n {
        if *keep_mod.at(m9) {
            stack9.push(m9);
        }
    }
    while let Some(s9) = stack9.pop() {
        for e9 in eoff[s9] as usize..eoff[s9 + 1] as usize {
            let dst9 = (co.edges[e9] & 0xFFFFFFFFu64) as usize;
            if dst9 < n && !*keep_mod.at(dst9) && (co.unit[dst9] & U_TU) != 0 {
                keep_mod.set(dst9, true);
                stack9.push(dst9);
            }
        }
    }
    let mut lm = Vector::<ModuleId>::new();
    for oi in 0..n {
        let mi = order[oi];
        if (co.unit[mi as usize] & U_TU) == 0 {
            continue;
        }
        if !*keep_mod.at(mi as usize) {
            continue;
        }
        lm.push(mi);
    }
    let mut tsz = Vector::<u64>::with_capacity(n);
    let mut isz = Vector::<u64>::with_capacity(n);
    for q in 0..n {
        tsz.push(co.tus.at(q).len() as u64);
        let mut b9: u64 = 0;
        for k in 0..co.inst_chunks.at(q).len() {
            let i = co.inst_chunks.at(q)[k] as usize;
            b9 += co.ck_end[i] - co.ck_off[i];
        }
        isz.push(b9);
    }
    sort_big_first(&mut lm, &tsz);
    let mut iq = Vector::<ModuleId>::new();
    for q in 0..n {
        if (co.unit[q] & U_INST) != 0 {
            iq.push(q as ModuleId);
        }
    }
    sort_big_first(&mut iq, &isz);
    let mut nat_objs = Vector::<NatObj>::new();
    let mut nat_mod = Vector::<bool>::new();
    let mut nat_rec = Map::<String, u64>::new();
    let nat_rp = build_out_path(root, NAT_RECORD, "");
    let nat_kp = build_out_path(root, NAT_KEYS, "");
    let mut nat_prev = Map::<String, NatKey>::new();
    let mut nat_lines = Map::<String, String>::new();
    let mut nat_write = false;
    let mut nat_all = false;
    if co.lir.is_some() && !err {
        nat_rec = replace(&mut co.nat_rec, Map::<String, u64>::new());
        if let Some(l) = &mut co.lir {
            let mut why = String::new();
            if !nat::prepare(&mut l.pkg, p.build_target, p.arch, &mut why) {
                eprint("error: the native objects do not compile: {}\n", why.as_str());
                return 1;
            }
        }
        if let Some(l) = &mut co.lir {
            if co.tuc_path.len() != 0 {
                nat_prev = nat_keys(&nat_kp, root);
            }
            if !native_plan(
                p,
                l,
                &lm,
                &iq,
                root,
                &co.tuc_hit,
                &nat_rec,
                &nat_prev,
                co.tuc_path.len() != 0,
                &mut co.asm_text,
                &mut nat_mod,
                &mut nat_objs,
                0,
                0,
            ) {
                return 1;
            }
        }
        bst::mark_sub(bst::S_GENERATED);
        let isnat = &nat_mod;
        let mut lm2 = Vector::<ModuleId>::new();
        for k in 0..lm.len() {
            if !isnat[lm[k] as usize] {
                lm2.push(lm[k]);
            }
        }
        lm = lm2;
        let mut iq2 = Vector::<ModuleId>::new();
        for k in 0..iq.len() {
            if !isnat[iq[k] as usize] {
                iq2.push(iq[k]);
            }
        }
        iq = iq2;
        nat_all = lm.len() == 0 && iq.len() == 0;
        co.lir = None;
    }
    let tw0 = ticks_ms();
    let pub9 = co.pr.start();
    let mut csize = co.registry_c.len() + co.inst_c.len();
    for k in 0..lm.len() {
        csize += co.tus.at(lm[k] as usize).len();
    }
    let mut umax = UNITY_MAX as u64;
    let ue = stdlib::get_env("SC_UNITY_MAX");
    if ue.is_some() {
        umax = ue.unwrap().as_str().parse_u64().unwrap_or(umax);
    }
    let unity = csize as u64 <= umax && lm.len() + iq.len() + (co.registry_c.len() != 0) as usize > 1;
    let mut tu_pk = Vector::<u32>::new();
    let mut in_pk = Vector::<u32>::new();
    let mut reg_pk: u32 = 0;
    let npk = pack_plan(
        p,
        &co,
        &lm,
        &iq,
        &tsz,
        &isz,
        unity,
        umax == 0,
        if p.native {
            0
        } else {
            packs_read(root)
        },
        &mut tu_pk,
        &mut in_pk,
        &mut reg_pk,
    );
    let mut man = String::new();
    man.push_str("super-c-manifest\t1\nshard-policy\t1\n");
    let mut shard_meta = shard_meta_text(p, &co);
    {
        let sm = shard_meta.as_str();
        let mut i: usize = 0;
        while i < sm.len() {
            let mut e = i;
            while e < sm.len() && sm.byte_at(e) != 10 {
                e += 1;
            }
            if i != 0 {
                man.push_str("shards\t");
                man.push_str(sm.slice(i, e));
                man.push_str("\n");
            }
            i = e + 1;
        }
    }
    if !unity && npk != 0 {
        shard_meta.format_into("packs\t{}\n", npk);
    }
    let mut fwd_units = npk as usize + (co.registry_c.len() != 0 && reg_pk == 0) as usize;
    for k in 0..lm.len() {
        fwd_units += pick(tu_pk[lm[k] as usize] == 0, co.tu_heads.at(lm[k] as usize).len(), 0);
    }
    for k in 0..iq.len() {
        fwd_units += pick(in_pk[iq[k] as usize] == 0, co.inst_heads.at(iq[k] as usize).len(), 0);
    }
    let pch = !unity && fwd_units >= PCH_UNITS;
    if pch {
        shard_meta.push_str("pch\t1\n");
    }
    man.format_into("cfg\t{}\t{}\t{}\n", target, p.opt, p.debug_info as u32);
    let mut members = Vector::<String>::new();
    if wtree && !p.native {
        let mut hps = Vector::<String>::new();
        let mut hts = Vector::<usize>::new();
        let mut hls = Vector::<usize>::new();
        let mut hos = Vector::<u32>::new();
        hps.push(build_out_path(root, "__sc_fwd", ".h"));
        hts.push(co.fwd_h.as_str().ptr() as usize);
        hls.push(co.fwd_h.len());
        hos.push(0xFFFF);
        for d in 0..co.defs_h.len() {
            if co.defs_h.at(d).len() == 0 {
                continue;
            }
            let mut hp = String::from_str(root);
            hp.push_str("/__sc_t/");
            hp.push_string(co.defs_stem.at(d));
            hp.push_str(".h");
            hps.push(hp);
            hts.push(co.defs_h.at(d).as_str().ptr() as usize);
            hls.push(co.defs_h.at(d).len());
            hos.push(co.defs_own[d]);
        }
        for m in 0..n {
            if co.protos_h.at(m).len() == 0 {
                continue;
            }
            hps.push(build_out_path(root, &p.modules[m].path, ".h"));
            hts.push(co.protos_h.at(m).as_str().ptr() as usize);
            hls.push(co.protos_h.at(m).len());
            hos.push(m as u32);
        }
        let mut hrc = Vector::<i32>::new();
        publish_batch(&hps, &hts, &hls, &mut hrc, p.jobs, true);
        for i in 0..hps.len() {
            let ht = unsafe str::from_raw(hts[i] as *const u8, hls[i]);
            let mut hp = replace(hps.index_mut(i), String::new());
            let rc = if hrc[i] < 0 {
                publish_file(&hp, ht)
            } else {
                hrc[i]
            };
            if rc < 0 {
                unsafe stdio::perror(hp.cstr());
                err = true;
                continue;
            }
            man_line(&mut man, "h", root, &hp, out_hash(ht), hos[i], 0, ht, "");
            sink_notify(osink, &mut co.pr, &hp, ht, pick(pch && i == 0, 2, 0), rc == 1);
            keep.push(hp);
        }
        let mut sg = ShardGroups::new();
        let mut sbody = String::new();
        let mut packs = Vector::<String>::new();
        for _k in 0..npk {
            packs.push(String::new());
        }
        for is_inst in [false, true] {
            let list = if is_inst {
                &iq
            } else {
                &lm
            };
            let kind = pick(is_inst, "i", "c");
            for k in 0..list.len() {
                let t = list[k] as usize;
                let nsh = if is_inst {
                    co.inst_heads.at(t).len()
                } else {
                    co.tu_heads.at(t).len()
                };
                sg.fill(
                    &co.ck_shard,
                    if is_inst {
                        co.inst_chunks.at(t)
                    } else {
                        co.tu_chunks.at(t)
                    },
                    nsh,
                );
                let pk = if is_inst {
                    in_pk[t]
                } else {
                    tu_pk[t]
                };
                let incs = if is_inst {
                    co.inst_incs.at(t).as_str()
                } else {
                    co.tu_incs.at(t).as_str()
                };
                for x in 0..nsh {
                    let mut stem = String::from_str(&p.modules[t].path);
                    if is_inst {
                        stem.push_str("__inst");
                    }
                    if x != 0 {
                        stem.push_str("__p");
                        stem.push_u64(x as u64);
                    }
                    let tail = if !is_inst && x == 0 {
                        co.tu_tail.at(t).as_str()
                    } else {
                        ""
                    };
                    if !shard_text(&co, t, x as u8, is_inst, tail, &sg, &mut sbody) {
                        continue;
                    }
                    let mut cp = build_out_path(root, &stem, ".c");
                    if publish_out(osink, &mut co.pr, &mut cp, &sbody, pick(pk != 0, 0, 1)) {
                        man_line(&mut man, kind, root, &cp, out_hash(&sbody), t as u32, x as u32, incs, "");
                        pack_join(&mut packs, &mut members, root, &cp, pk);
                        keep.push(cp);
                    } else {
                        err = true;
                    }
                }
            }
        }
        if co.registry_c.len() != 0 {
            let mut rp = build_out_path(root, "__sc_registry", ".c");
            if publish_out(osink, &mut co.pr, &mut rp, &co.registry_c, pick(reg_pk != 0, 0, 1)) {
                man_line(&mut man, "r", root, &rp, out_hash(&co.registry_c), 0xFFFF, 0, &co.registry_c, &co.reg_inputs);
                pack_join(&mut packs, &mut members, root, &rp, reg_pk);
                keep.push(rp);
            } else {
                err = true;
            }
        }
        for k in 0..npk as usize {
            let mut up = if unity {
                build_out_path(root, "__sc_unity", ".c")
            } else {
                build_out_path(root, format("__sc_pack{}", k).as_str(), ".c")
            };
            let mut ut = String::from_str(
                if unity {
                    "/* every unit of this program in one compile -- generated, do not edit */\n"
                } else {
                    "/* units of this program compiled as one: generated, do not edit */\n"
                },
            );
            ut.push_string(packs.at(k));
            if publish_out(osink, &mut co.pr, &mut up, &ut, 1) {
                man_line(&mut man, "u", root, &up, out_hash(&ut), 0xFFFF, 0, &ut, "");
                keep.push(up);
            } else {
                err = true;
            }
        }
    }
    let mut nat_paths = Vector::<String>::new();
    let mut rec_txt = String::new();
    let mut mem = lku::Mem::new();
    let memp: *mut lku::Mem = if sink != null {
        let o = unsafe (*sink).objs;
        if o != null {
            o
        } else {
            &mut mem
        }
    } else {
        &mut mem
    };
    if wtree {
        let mut ops = Vector::<String>::with_capacity(nat_objs.len());
        let mut ots = Vector::<usize>::new();
        let mut ols = Vector::<usize>::new();
        for k in 0..nat_objs.len() {
            let ob = nat_objs.at(k);
            let op = nat_obj_path(root, &p.modules[ob.m as usize].path, ob.own, ob.piece);
            if !ob.old {
                ots.push(ob.bytes.as_ptr() as usize);
                ols.push(ob.bytes.len());
            }
            ops.push(op);
        }
        let mut wps = Vector::<String>::with_capacity(ots.len());
        for k in 0..nat_objs.len() {
            if !nat_objs.at(k).old {
                wps.push(ops.at(k).clone());
            }
        }
        let _ = fs::unlink(&nat_kp);
        let mut orc = Vector::<i32>::new();
        publish_batch(&wps, &ots, &ols, &mut orc, p.jobs, false);
        let mut w: usize = 0;
        for k in 0..nat_objs.len() {
            let ob = nat_objs.index_mut(k);
            let mut op = replace(ops.index_mut(k), String::new());
            if ob.old {
                sink_notify(osink, &mut co.pr, &op, "", 3, false);
                nat_paths.push(op.clone());
                if ob.bytes.len() != 0 {
                    unsafe (*memp).objs.insert(op.clone(), replace(&mut ob.bytes, Vector::<u8>::new()));
                }
                keep.push(op);
                continue;
            }
            let body = unsafe str::from_raw(ob.bytes.as_ptr(), ob.bytes.len());
            let rc = if orc[w] < 0 {
                publish_file(&op, body)
            } else {
                orc[w]
            };
            w += 1;
            if rc < 0 {
                unsafe stdio::perror(op.cstr());
                err = true;
                continue;
            }
            sink_notify(osink, &mut co.pr, &op, body, 3, rc == 1);
            nat_paths.push(op.clone());
            unsafe (*memp).objs.insert(op.clone(), replace(&mut ob.bytes, Vector::<u8>::new()));
            keep.push(op);
        }
        if nat_all && !err {
            let mut bytes = Vector::<u8>::new();
            let mut op = build_out_path(root, NAT_REGISTRY, ".o");
            if native_registry(p, &co.zst, &co.reg_inputs, co.has_ct, &mut bytes) && publish_out(
                osink,
                &mut co.pr,
                &mut op,
                unsafe str::from_raw(bytes.as_ptr(), bytes.len()),
                3,
            ) {
                nat_paths.push(op.clone());
                unsafe (*memp).objs.insert(op.clone(), bytes);
                keep.push(op);
            } else {
                err = true;
            }
        }
        if co.tuc_keys.len() != 0 && nat_mod.len() != 0 {
            let mut has = Vector::<u64>::new();
            has.resize_default(p.modules.len());
            for k in 0..nat_objs.len() {
                if nat_objs.at(k).own {
                    has.set(nat_objs.at(k).m as usize, has[nat_objs.at(k).m as usize] + 1);
                }
            }
            let base = nat_base(p);
            for m in 0..p.modules.len() {
                let fl = if has[m] != 0 {
                    has[m] - 1 << 1 | NAT_OBJ
                } else {
                    0
                };
                rec_txt.format_into("{} {}\n", (co.tuc_keys[m] ^ base) & ~NAT_FLAGS | fl, p.modules[m].path.as_str());
            }
        }
        if !err && rec_txt.len() != 0 {
            if write_file_atomic(&nat_rp, &rec_txt) {
                keep.push(nat_rp.clone());
            }
        } else {
            let _ = fs::unlink(&nat_rp);
        }
        if !err && co.tuc_path.len() != 0 {
            nat_write = true;
            for k in 0..nat_objs.len() {
                let ob = nat_objs.at(k);
                if ob.key != 0 {
                    let op = nat_obj_path(root, &p.modules[ob.m as usize].path, ob.own, ob.piece);
                    let ln = nat_key_line(ob.key, ob.chash, op.as_str().slice(root.len() + 1, op.len()));
                    nat_lines.insert(op, ln);
                }
            }
        }
    }
    if stdlib::getenv("SC_CEMIT_STATS") != null {
        eprint("cemit-stage write: {} ms\n", ticks_ms() - tw0);
        co.pr.stop(prb::P_PUBLISH, pub9);
        let mut rep9 = String::new();
        co.pr.report(&mut rep9);
        rep9.eprint();
    }
    // Publish `.tu_cache` atomically only after a clean emission so torn or failed builds never persist.
    if co.tuc_path.len() != 0 {
        let tmp = tmp_of(&co.tuc_path);
        if settle(&tmp, &co.tuc_path, !err && co.skips == 0 && co.tuc_ok) {
            keep.push(String::from_str(&co.tuc_path));
        }
    }
    if !err {
        manifest_publish(root, &man, &mut keep);
        let smp = build_out_path(root, "__sc_shards", "");
        if !p.native && write_file(&smp, &shard_meta) {
            keep.push(smp);
        }
    }
    if !err && !p.native && root.len() != 0 && co.ct_obj.len() != 0 {
        let op = build_out_path(root, CT_OBJ, "");
        if write_file_atomic_bytes(&op, &co.ct_obj) {
            keep.push(op);
        } else {
            eprintln("super-c: cannot write '{}'", op.as_str());
            err = true;
        }
    }
    if !err && !p.native && root.len() != 0 && !c_build_files(p, root, &members, &mut keep, target) {
        err = true;
    }
    if root.len() != 0 && !fresh_tree && wtree {
        prune_orphans(root, &keep);
    }
    if nat_write {
        write_nat_keys(&nat_kp, root, &nat_prev, &mut nat_lines);
    }
    let ws_saved = co.ws_saved;
    let mut ws_objs = Vector::<wsim::WsObjRec>::new();
    if ws_saved && nat_all && !err && root.len() != 0 {
        ws_objs.reserve(nat_objs.len() + 1);
        for k in 0..nat_objs.len() {
            let ob = nat_objs.at(k);
            let op = nat_obj_path(root, &p.modules[ob.m as usize].path, ob.own, ob.piece);
            let rel = if op.len() > root.len() + 1 {
                String::from_str(op.as_str().slice(root.len() + 1, op.len()))
            } else {
                op
            };
            ws_objs.push(wsim::make_obj_rec(root, rel, ob.m, ob.own, ob.piece, ob.chash));
        }
        let rop = build_out_path(root, NAT_REGISTRY, ".o");
        let rrel = if rop.len() > root.len() + 1 {
            String::from_str(rop.as_str().slice(root.len() + 1, rop.len()))
        } else {
            rop
        };
        ws_objs.push(wsim::make_obj_rec(root, rrel, 0xFFFFFFFFu32, false, 0, 0));
    }
    let ws_skips = co.skips;
    let mut opr = replace(&mut co.pr, prb::Probe::new(false, false));
    co = CemitOut::new(0);
    syntax_stats_report(p, "emit");
    let mut rc: i32 = err as i32;
    if testing && !err {
        if plan.cases.len() == 0 {
            unsafe stdio::fputs("super-c: no '@test' functions found\n".ptr() as *const char, stdio::stderr());
            rc = 1;
        } else {
            let mut op = build_out_path(root, "__test_main", ".o");
            let mut bytes = Vector::<u8>::new();
            if native_test_main(p, &plan, &mut bytes) && publish_out(
                sink,
                &mut opr,
                &mut op,
                unsafe str::from_raw(bytes.as_ptr(), bytes.len()),
                3,
            ) {
                nat_paths.push(op.clone());
                unsafe (*memp).objs.insert(op.clone(), bytes);
                keep.push(op);
                if sink == null {
                    rc = native_link_and_run(p, topts, &nat_paths, out_bin, target, memp);
                }
            } else {
                rc = 1;
            }
        }
    } else if out_bin.len() != 0 {
        if !err {
            rc = native_link_and_run(p, null, &nat_paths, out_bin, target, memp);
        }
    }
    p.unit_files = 0;
    for i in 0..keep.len() {
        p.unit_files += (keep.at(i).as_str().ends_with(".c") || keep.at(i).as_str().ends_with(".o")) as u64;
    }
    if ws_cfg != null {
        if ws_saved && nat_all && !err && ws_skips == 0 && wsim::publish_objs(
            root,
            unsafe (*ws_cfg).key,
            unsafe (*ws_cfg).nonce,
            p.unit_files,
            &ws_objs,
        ) {
            wsim::settle(root, true);
        } else {
            wsim::settle(root, false);
        }
    } else if root.len() != 0 && (stdlib::getenv("SC_NO_CACHE") != null || stdlib::getenv("SC_NO_TU_CACHE") != null || stdlib::getenv(
        "SC_NO_EMIT_CACHE",
    ) != null) {
        wsim::remove_all(root);
    }
    if istats {
        gitems::report(p, ITEM_TASK_NS);
    }
    let _ = facts_verify(p, &wms, "codegen");
    core_ir_report();
    return rc;
}

fn borrowck_mods(p: &mut loader::Package, mods: &Vector<usize>, keep: *mut irl::Keep) bool {
    let n = p.modules.len();
    publish_checkpoint(p, keep);
    let mut is_in = Vector::<bool>::new();
    is_in.resize_default(n);
    let mut nb: usize = 0;
    let mut bodies = Vector::<usize>::new();
    bodies.resize_default(n);
    for i in 0..mods.len() {
        let m = mods[i];
        is_in.set(m, true);
        let c = irl::module_bodies(p, m);
        bodies.set(m, c);
        nb += c;
    }
    if keep != null {
        unsafe (&mut *keep).reserve_bodies(nb);
        let cirk = p.cir as *mut iri::Interp;
        if cirk != null {
            unsafe (*cirk).keep_view_set(keep);
        }
    }
    let mut jobs = Vector::<BcJob>::new();
    bc_jobs(p, &mut jobs);
    let mut w: usize = 0;
    for j in 0..jobs.len() {
        if is_in[jobs[j].m as usize] {
            jobs.set(w, jobs[j]);
            w += 1;
        }
    }
    jobs.truncate(w);
    if jobs.len() == 0 {
        return true;
    }
    let par = p.jobs != 1 && jobs.len() > 1;
    if par {
        set_stage_locks(p, true);
    }
    let ni = p.idx().items.len();
    let mut outs = Vector::<Option<Box<diag::Errors>>>::with_capacity(ni);
    for _ in 0..ni {
        outs.push(Option::<Box<diag::Errors>>::None);
    }
    let nw_bc = p.jobs.max(1) as usize;
    let mut bc_slots_vec = Vector::<Option<BcSlot>>::with_capacity(nw_bc);
    for _ in 0..nw_bc {
        bc_slots_vec.push(Option::<BcSlot>::None);
    }
    let slots = UnsafeCell::<Vector<Option<BcSlot>>>::new(bc_slots_vec);
    let memos = if par {
        Some(bfx::SharedMemos::new(p))
    } else {
        Option::<bfx::SharedMemos>::None
    };
    let mut mod_left = Vector::<u32>::new();
    mod_left.resize_default(n);
    for j in 0..jobs.len() {
        let mj = jobs[j].m as usize;
        mod_left.set(mj, mod_left[mj] + 1);
    }
    let mut st = BcStage {
        p: p,
        jobs: &jobs,
        outs: outs.index_mut(0),
        slots: &slots,
        mod_left: mod_left.as_mut_ptr(),
        master: keep,
        nbodies: bodies.as_ptr(),
        validate: false,
        stream_release: false,
        memos: switch &memos {
            Some(m) => m,
            None => null,
        },
    };
    let mut gj = sch::Jobs::independent(jobs.len());
    for j in 0..jobs.len() {
        let mj = jobs[j].m as usize;
        let tot_it = (p.idx().mod_items[mj + 1] - p.idx().mod_items[mj]).max(1) as u64;
        let ch_it = (jobs[j].hi - jobs[j].lo).max(1) as u64;
        gj.cost.set(j, (p.modules[mj].source.len() as u64 * ch_it + tot_it - 1) / tot_it);
    }
    gj.sort_cost = true;
    sch::run_jobs_workers(
        &mut gj,
        if par {
            p.jobs
        } else {
            1
        },
        bc_job_w,
        &mut st,
        null,
    );
    if par {
        set_stage_locks(p, false);
    }
    let mut ok = true;
    for i in 0..ni {
        if let Some(e) = &outs[i] {
            if e.deref().has_errors() {
                ok = false;
                break;
            }
        }
    }
    return ok;
}

const fn vec_contains_usize(v: &Vector<usize>, x: usize) bool {
    for i in 0..v.len() {
        if v[i] == x {
            return true;
        }
    }
    return false;
}

const fn count_method_used(p: &loader::Package) u64 {
    let mut total: u64 = 0;
    for i in 0..p.method_used.len() {
        let row = p.method_used.at(i);
        for j in 0..row.len() {
            total += row[j] as u64;
        }
    }
    return total;
}

const fn vec_contains_u64_pair_at(v: &Vector<u64>, off: usize, key: u64) bool {
    let mut i: usize = off;
    while i < v.len() {
        if v[i] == key {
            return true;
        }
        i += 2;
    }
    return false;
}

fn ws_bail(tag: str) i32 {
    if stdlib::getenv("SC_WS_TRACE") != null {
        eprint("ws_fast bail: {}\n", tag);
    }
    return -1;
}

/// Attempt a surgical incremental rebuild from `<gen_root>/.ws_image` when only body-only edits
/// occurred in a small set of user modules. Returns `0` on success (leaving updated `p` ready for
/// `stamp_write`), or `-1` when the caller must fall back to the full compilation pipeline.
pub(package) fn try_fast_package(
    p_out: &mut loader::Package,
    std_dir: str,
    root_file: str,
    target: i32,
    lint: bool,
    ce_steps: u32,
    ce_mem: u64,
    sink: *mut EmitSink,
) i32 {
    if sink == null || p_out.gen_root.len() == 0 || !nat::supported(target, p_out.arch) {
        return -1;
    }
    let verbose = stdlib::getenv("SC_CEMIT_STATS") != null;
    let t0 = ticks_ms();
    let mut tp = t0;
    let mut p_cfg = p_out.settings_copy();
    p_cfg.native = true;
    p_cfg.lir_opt = false;
    p_cfg.cg = bman::cg_effective(p_cfg.opt, p_cfg.cg_on, p_cfg.cg_off);
    p_cfg.ce_steps = ce_steps;
    p_cfg.ce_mem = ce_mem;
    p_cfg.std_internals = p_out.std_internals;
    p_cfg.prove_steps = p_out.prove_steps;
    p_cfg.lib_build = p_out.lib_build;
    p_cfg.lib_exports_c = p_out.lib_exports_c;
    p_cfg.no_trusted_code = p_out.no_trusted_code.clone();
    p_cfg.forbid_capabilities = p_out.forbid_capabilities.clone();
    p_cfg.shard_rules.reserve(p_out.shard_rules.len());
    for i in 0..p_out.shard_rules.len() {
        let sr = p_out.shard_rules.at(i);
        p_cfg.shard_rules.push(loader::ShardRule { module: sr.module.clone(), tus: sr.tus, insts: sr.insts });
    }
    let key = wsim::ws_key(&p_cfg, std_dir, root_file, target, lint);
    let mut plan = switch wsim::probe_header(&p_out.gen_root, key, &mut p_cfg, target) {
        Some(pl) => pl,
        None => {
            return -1;
        },
    };
    let jobs = p_out.jobs;
    let mut p = p_out.settings_copy();
    p.native = true;
    p.lir_opt = false;
    p.cg = p_cfg.cg;
    p.std_internals = p_out.std_internals;
    p.prove_steps = p_out.prove_steps;
    p.lib_build = p_out.lib_build;
    p.lib_exports_c = p_out.lib_exports_c;
    p.no_trusted_code = p_out.no_trusted_code.clone();
    p.forbid_capabilities = p_out.forbid_capabilities.clone();
    p.shard_rules.reserve(p_out.shard_rules.len());
    for i in 0..p_out.shard_rules.len() {
        let sr = p_out.shard_rules.at(i);
        p.shard_rules.push(loader::ShardRule { module: sr.module.clone(), tus: sr.tus, insts: sr.insts });
    }
    p.gen_root = p_out.gen_root.clone();
    p.prove_dir = p_out.prove_dir.clone();
    p.obj_dir = p_out.obj_dir.clone();
    p.jobs = jobs;
    p.ce_steps = ce_steps;
    p.ce_mem = ce_mem;
    let mut cirv = iri::interp_master((&mut p) as *mut loader::Package, ce_steps, ce_mem);
    p.cir = &mut cirv;
    let mut extra = wsim::WsExtra::new();
    if !wsim::load_payload(&plan, &mut p, &mut cirv, &mut extra, jobs) {
        return ws_bail("load_payload");
    }
    defer {
        if jobs != 1 {
            prt::shutdown();
        }
    }
    let n = p.modules.len();
    // Gate 1: changed functions must not live in `__inst.o`, be kept inline callees, CTFE-read,
    // or have their body read by another module's proof.
    for c in 0..plan.parsed.len() {
        let pc = plan.parsed.at(c);
        let m = pc.m;
        if extra.prove_xmod.contains(&(m as u64 << 32 | NODE_NONE as u64)) {
            return ws_bail("gate1_prove_read");
        }
        for k in 0..pc.changed_fns.len() {
            let nid = pc.changed_fns[k];
            let fk = m as u64 << 32 | nid as u64;
            let d = DefId { module: m as ModuleId, node: nid };
            if extra.late_seeds.contains(&fk) || extra.inls.keeps(d) || extra.inls.vec_ix.contains_key(&fk) || p.gen_synth_items.contains(
                &fk,
            ) {
                return ws_bail("gate1_inline_or_late");
            }
            if extra.prove_xmod.contains(&fk) {
                return ws_bail("gate1_prove_read");
            }
            if vec_contains_u64_pair_at(p.ce_breads.get_ref(), 1, fk) || vec_contains_u64_pair_at(
                p.ce_vals.get_ref(),
                0,
                fk,
            ) {
                return ws_bail("gate1_ctfe");
            }
        }
    }
    bst::mark(bst::B_LOAD);
    stage_ms(verbose, &mut tp, "fast load");
    let old_stamp_hash = p.stamp_hash;
    let mut emit_mods = Vector::<usize>::with_capacity(plan.changed.len() + 1);
    for c in 0..plan.parsed.len() {
        let pc = plan.parsed.index_mut(c);
        let m = pc.m;
        emit_mods.push(m);
        let old_gt = p.modules[m].ast.get_ref().gt.p;
        let _ = replace(p.modules[m].ast.get_mut(), replace(&mut pc.ast, Ast::new(0)));
        p.modules[m].ast.get_mut().module = m as ModuleId;
        p.modules[m].ast.get_mut().gt.p = old_gt;
        p.modules[m].source = replace(&mut pc.source, String::new());
        p.modules[m].orig_src_len = 0xFFFFFFFF;
        p.modules[m].src_id = pc.src_id;
        p.modules[m].tok_id = pc.tok_id;
        p.modules[m].loc_tok_id = pc.loc_tok_id;
        p.modules[m].mtime = pc.mtime;
        gitems::refresh_body_hi(&mut p, m);
        p.reset_module_states(m);
    }
    p.lines = Vector::<Vector<u32>>::new();
    // Recompute stamped self-hashes when building the compiler itself; add `driver::util` if changed.
    stamp_source_hashes(&mut p);
    let mut stamp_added = false;
    if p.stamp_mod >= 0 && p.stamp_hash != old_stamp_hash {
        let u = p.stamp_mod as usize;
        if !vec_contains_usize(&emit_mods, u) {
            let mut src_u = p.modules[u].source.clone();
            let file_u = p.modules[u].file.clone();
            let mut lx = lex::Lexer::new(&mut src_u, &file_u);
            lx.scan_tokens();
            if lx.has_errors() {
                return -1;
            }
            let mut ps = par_ast::Parser::new(lx.take_tokens(), &src_u, &file_u);
            ps.build_ast();
            if ps.has_errors() {
                return -1;
            }
            let old_gt = p.modules[u].ast.get_ref().gt.p;
            let _ = replace(p.modules[u].ast.get_mut(), ps.take_ast());
            p.modules[u].ast.get_mut().module = u as ModuleId;
            p.modules[u].ast.get_mut().gt.p = old_gt;
            p.modules[u].source = src_u;
            p.platform_filter_module(u, target);
            gitems::refresh_body_hi(&mut p, u);
            p.reset_module_states(u);
            emit_mods.push(u);
            stamp_added = true;
        }
    }
    p.refresh_gen_syntax();
    if !audit::check_no_trusted_code(&mut p) || !audit::check_forbid_capabilities(&mut p) {
        return -1;
    }
    // Snapshot cross-module typecheck side effects before checking `emit_mods`.
    let mu0 = count_method_used(&p);
    let am0 = p.always_methods.len();
    let cs0 = p.c_shaped.len();
    let mut ra0 = Vector::<Vector<u8>>::with_capacity(emit_mods.len());
    for i in 0..emit_mods.len() {
        let m = emit_mods[i];
        let i0 = p.idx().mod_items[m] as usize;
        let i1 = p.idx().mod_items[m + 1] as usize;
        let mut rv = Vector::<u8>::with_capacity(i1 - i0);
        for it in i0..i1 {
            rv.push(
                if it < p.sched.ret_attr.len() {
                    p.sched.ret_attr[it]
                } else {
                    0
                },
            );
        }
        ra0.push(rv);
    }
    for i in 0..emit_mods.len() {
        let m = emit_mods[i];
        let want_lint = lint && lint_reported(&p, m, -1);
        if !resolve_module(&mut p, m, want_lint, null) {
            return -1;
        }
    }
    if p.lint_warnings != 0 {
        return -1;
    }
    bst::mark(bst::B_RESOLVE);
    stage_ms(verbose, &mut tp, "fast resolve");
    for i in 0..emit_mods.len() {
        let m = emit_mods[i];
        let pkg = (&mut p) as *mut loader::Package;
        let want_lint = lint && lint_reported(&p, m, -1);
        {
            let mm = &mut p.modules[m];
            let mut t = tc::TypeChecker::new(mm.ast.get_mut(), &mm.source, pkg);
            t.lint = want_lint;
            t.check();
            t.bc_record_ret_attr();
            if t.has_errors() || t.errors.has_warnings() {
                return -1;
            }
        }
        let a = p.modules[m].ast.get_ref();
        if a.has_gen_syntax {
            return ws_bail("has_gen_syntax");
        }
        let mut ferrs = diag::Errors::new();
        feature_errors(&p, m, &mut ferrs);
        if ferrs.has_errors() {
            return ws_bail("feature_errs");
        }
        p.set_module_states(m, loader::IS_CHECKED);
    }
    // Discharge foreign, conformance, and demand-use obligations for `emit_mods`.
    {
        let mut starts = Vector::<u32>::new();
        starts.resize_default(n);
        let mut ends = Vector::<u32>::with_capacity(n);
        let mut any_emit_obs = false;
        for m in 0..n {
            ends.push(p.modules[m].ast.get_ref().proj_obs.len() as u32);
        }
        for i in 0..emit_mods.len() {
            let m = emit_mods[i];
            if ends[m] != 0 {
                any_emit_obs = true;
            }
            let pkg = (&mut p) as *mut loader::Package;
            let mm = &mut p.modules[m];
            let mut t = tc::TypeChecker::new(mm.ast.get_mut(), &mm.source, pkg);
            let _ = t.discharge_foreign_obligations(&starts);
            if t.has_errors() {
                return ws_bail("foreign_obs");
            }
        }
        if any_emit_obs {
            let mut starts_em = Vector::<u32>::with_capacity(n);
            for m in 0..n {
                starts_em.push(ends[m]);
            }
            for i in 0..emit_mods.len() {
                starts_em.set(emit_mods[i], 0);
            }
            for m in 0..n {
                if !p.modules[m].has_ast {
                    continue;
                }
                let pkg = (&mut p) as *mut loader::Package;
                let mm = &mut p.modules[m];
                let mut t = tc::TypeChecker::new(mm.ast.get_mut(), &mm.source, pkg);
                t.discharge_conformance_obligations(&starts_em, &ends);
                if t.has_errors() {
                    return ws_bail("conformance_obs");
                }
            }
        }
        for i in 0..emit_mods.len() {
            let m = emit_mods[i];
            if p.modules[m].ast.get_ref().dmd_uses.len() == 0 {
                continue;
            }
            let pkg = (&mut p) as *mut loader::Package;
            let mm = &mut p.modules[m];
            let mut t = tc::TypeChecker::new(mm.ast.get_mut(), &mm.source, pkg);
            t.run_dmd_uses();
            if t.has_errors() {
                return ws_bail("dmd_uses");
            }
        }
    }
    gs::materialize_caller_locations(&mut p);
    if cirv.body_miss_n != 0 || count_method_used(&p) != mu0 || p.always_methods.len() != am0 || p.c_shaped.len() != cs0 {
        return ws_bail("tc_side_effects");
    }
    for i in 0..emit_mods.len() {
        let m = emit_mods[i];
        let i0 = p.idx().mod_items[m] as usize;
        let i1 = p.idx().mod_items[m + 1] as usize;
        for it in i0..i1 {
            let cur = if it < p.sched.ret_attr.len() {
                p.sched.ret_attr[it]
            } else {
                0
            };
            if cur != ra0.at(i)[it - i0] {
                return ws_bail("ret_attr");
            }
        }
    }
    bst::mark(bst::B_TYPECHECK);
    stage_ms(verbose, &mut tp, "fast typecheck");
    // Verify coroutine/cancellation scan summaries for `emit_mods` are unchanged and remap spans.
    {
        let cx = p.reach_ctx();
        for i in 0..emit_mods.len() {
            let m = emit_mods[i];
            let mh = plan.hdr.mods.at(m);
            let sc = p.co_scan(m, &cx);
            let new_h = wsim::co_scan_hash(&sc);
            if mh.co_scan_hash == 0 || new_h != mh.co_scan_hash {
                if stdlib::getenv("SC_WS_TRACE") != null {
                    eprint(
                        "ws_fast co_scan mismatch mod={} ({}): old={} new={} d_span={} c_row={}\n",
                        m,
                        p.modules[m].path.as_str(),
                        mh.co_scan_hash,
                        new_h,
                        sc.d_span.len(),
                        sc.c_row.len(),
                    );
                }
                return ws_bail("co_scan_hash");
            }
            let mut fi: usize = 0;
            for j in 0..p.co_fnv.len() {
                if (p.co_fnv[j] >> 32) as usize != m {
                    continue;
                }
                if fi >= mh.co_fnv_idx.len() {
                    return ws_bail("co_fnv_idx");
                }
                let di = mh.co_fnv_idx[fi] as usize;
                if di >= sc.d_node.len() {
                    return ws_bail("co_fnv_idx");
                }
                p.co_fnv.set(j, m as u64 << 32 | sc.d_node[di] as u64);
                fi += 1;
            }
            if fi != mh.co_fnv_idx.len() {
                return ws_bail("co_fnv_idx");
            }
            if m < p.co_spans.len() {
                let cs = p.co_spans.index_mut(m);
                cs.truncate(0);
                for j in 0..mh.co_mark_idx.len() {
                    let di = mh.co_mark_idx[j] as usize;
                    if di >= sc.d_span.len() {
                        return ws_bail("co_mark_idx");
                    }
                    cs.push(sc.d_span[di]);
                }
                cs.sort();
            }
            if m < p.cancel_marks.len() {
                let cm = p.cancel_marks.index_mut(m);
                cm.clear();
                for j in 0..mh.cancel_mark_idx.len() {
                    let di = mh.cancel_mark_idx[j] as usize;
                    if di >= sc.c_row.len() {
                        return ws_bail("cancel_mark_idx");
                    }
                    cm.insert(sc.c_row[di]);
                }
            }
        }
    }
    cirv.all_typed = true;
    cirv.record_folds = true;
    let mut irkeep = irl::Keep::new();
    if !borrowck_mods(&mut p, &emit_mods, &mut irkeep) {
        return -1;
    }
    bst::mark(bst::B_BORROWCK);
    stage_ms(verbose, &mut tp, "fast borrowck");
    // Flush any deferred asserts/consts triggered by `emit_mods`.
    let bm = cirv.body_mark();
    let pv = (&mut p) as *mut loader::Package;
    cirv.flush_asserts(flush_assert_err, pv);
    flush_inst_asserts(&mut p);
    cirv.flush_consts(flush_const_err, pv);
    if !p.ok || cirv.body_miss_n != 0 || cirv.fold_errs.len() != 0 {
        return -1;
    }
    // Check capture summaries and inline-store eligibility on kept bodies of `emit_mods`.
    for k in 0..irkeep.kept.len() {
        let kb = &irkeep.kept.at(k).body;
        if kb.owner.node == NODE_NONE || Ast::in_body(kb.owner.node) {
            continue;
        }
        if !extra.caps.body_matches(&p, kb) {
            return ws_bail("capture_mismatch");
        }
    }
    for c in 0..plan.parsed.len() {
        let pc = plan.parsed.at(c);
        let m = pc.m;
        let a = p.module_ast_const(m as ModuleId);
        for k in 0..pc.changed_fns.len() {
            let nid = pc.changed_fns[k];
            if a.attr_of(nid, AttrKind::ATTR_PROVE_EXHAUSTIVE) != null || a.attr_of(nid, AttrKind::ATTR_REFINES) != null {
                return ws_bail("prove_attr");
            }
            if let Some(ix) = irkeep.ix.get(&skey_mix(0, m as u64 << 32 | nid as u64)) {
                let lw = irkeep.kept.at((*ix) as usize);
                let kb = &lw.body;
                for ci in 0..kb.contracts.len() {
                    if kb.contracts[ci].kind == ast::CT_DECREASES {
                        return ws_bail("decreases");
                    }
                }
                if inl::would_keep(&p, lw) {
                    return ws_bail("inline_size_ok");
                }
            }
        }
    }
    // Recursion check on `emit_mods`.
    let mut comp = Vector::<u32>::new();
    {
        let mut rep = Vector::<bool>::new();
        rep.resize_default(n);
        for i in 0..emit_mods.len() {
            rep.set(emit_mods[i], true);
        }
        if !recur::check_kept(&p, &irkeep, &rep, &rep, &mut comp) {
            return -1;
        }
    }
    // Contract proving on `emit_mods`, checking and updating `__sc_prove` / `.prove/`.
    p.cap_store = &extra.caps;
    defer {
        p.cap_store = null;
    }
    if (p.cg & bman::CG_NO_PROVE) == 0 && prv::any_contracts(&p) {
        let mut skip = Vector::<bool>::with_capacity(n);
        let mut is_em = Vector::<bool>::with_capacity(n);
        for _ in 0..n {
            skip.push(true);
            is_em.push(false);
        }
        for i in 0..emit_mods.len() {
            skip.set(emit_mods[i], false);
            is_em.set(emit_mods[i], true);
        }
        let emit_kept_len = irkeep.kept.len();
        let mut facts = Vector::<u64>::new();
        let pid = prover_id();
        let p_cache = pid != 0 && extra.prove_base_k.len() == 2 * n && (p.gen_root.len() != 0 || p.prove_dir.len() != 0);
        let mut mnames = Vector::<String>::new();
        let mut by_file = Map::<u64, usize>::new();
        let mut em_k1 = Vector::<u64>::new();
        let mut em_k2 = Vector::<u64>::new();
        let mut p_path = String::new();
        let mut old_prove_txt = String::new();
        if p_cache {
            let cwd = process::current_dir().unwrap_or(String::new());
            let rcwd = if cwd.len() != 0 {
                loader::real_path_of(&cwd)
            } else {
                String::new()
            };
            let mut mh_id = Vector::<u64>::with_capacity(n);
            mnames.reserve(n);
            for m in 0..n {
                let nm = prove_mod_name(&p, m, &cwd, &rcwd);
                let h = fnv_cont(FNV_BASIS, &nm);
                by_file.insert(h, m);
                mh_id.push(h);
                mnames.push(nm);
            }
            let mut pre_n: usize = 0;
            if p.carry.prove_mh.len() > 0 && p.carry.prove_mh.len() <= n {
                let cand = p.carry.prove_mh.len();
                let mut ok_pre = true;
                for m in 0..cand {
                    if mh_id[m] != p.carry.prove_mh[m] {
                        ok_pre = false;
                        break;
                    }
                }
                if ok_pre {
                    pre_n = cand;
                }
            }
            let sym_map = irch::build_sym_table(&p, &mh_id, pre_n);
            let mut body_h = Vector::<u64>::with_capacity(emit_kept_len);
            let mut tcache = Map::<u32, u64>::new();
            for k in 0..emit_kept_len {
                body_h.push(irch::body_hash(&p, &irkeep.kept.at(k).body, &mh_id, &sym_map, &mut tcache));
            }
            let mut members = Map::<u32, u64>::new();
            for k in 0..emit_kept_len {
                if k < comp.len() && comp[k] != recur::NONE {
                    let o = irkeep.kept.at(k).body.owner;
                    let h = ch::splitmix(skey_mix(mh_id[o.module as usize], o.node) ^ body_h[k] ^ 0x632BE59BD9B4E019u64);
                    let c = members.get(&comp[k]).map(|x: &u64| *x).unwrap_or(0);
                    members.insert(comp[k], c.wrapping_add(h));
                }
            }
            em_k1.resize_default(emit_mods.len());
            em_k2.resize_default(emit_mods.len());
            for i in 0..emit_mods.len() {
                let m = emit_mods[i];
                em_k1.set(i, extra.prove_base_k[2 * m]);
                em_k2.set(i, extra.prove_base_k[2 * m + 1]);
            }
            let mut seen_sc = Set::<u64>::new();
            for k in 0..emit_kept_len {
                let b = &irkeep.kept.at(k).body;
                let bm = b.module as usize;
                let mut h = ch::splitmix(skey_mix(mh_id[b.owner.module as usize], b.owner.node) ^ body_h[k]);
                if k < comp.len() && comp[k] != recur::NONE {
                    h = h ^ ch::splitmix(members.get(&comp[k]).map(|x: &u64| *x).unwrap_or(0));
                }
                if extra.prove_std_ch.len() != 0 {
                    let mut sc: u64 = 0;
                    for bi in 0..b.blocks_len() {
                        let t = b.block_ref(bi as u32).term;
                        if t.kind == irc::TM_CALL && t.callee.node != NODE_NONE && (t.callee.node & NODE_BODY) == 0 {
                            let ck = t.callee.module as u64 << 32 | t.callee.node as u64;
                            if !seen_sc.contains(&ck) {
                                if let Some(sv) = extra.prove_std_ch.get(&ck) {
                                    seen_sc.insert(ck);
                                    sc = sc.wrapping_add(
                                        ch::splitmix(skey_mix(mh_id[t.callee.module as usize], t.callee.node) ^ *sv),
                                    );
                                }
                            }
                        }
                    }
                    if sc != 0 {
                        seen_sc.clear();
                        h = h ^ ch::splitmix(sc ^ 0x5354445F43543031u64);
                    }
                }
                for i in 0..emit_mods.len() {
                    if emit_mods[i] == bm {
                        em_k1.set(i, em_k1[i].wrapping_add(h));
                        em_k2.set(i, em_k2[i].wrapping_add(ch::splitmix(h ^ 0xC2B2AE3D27D4EB4Fu64)));
                        break;
                    }
                }
            }
            if p.gen_root.len() != 0 {
                p_path = build_out_path(&p.gen_root, PROVE_RECORD, "");
                let old_raw = loader::read_file(&p_path).unwrap_or(String::new());
                if let Some(old) = verify_record(&old_raw) {
                    old_prove_txt = String::from_str(old);
                    let mut have = Map::<u64, u64>::new();
                    let mut bad = Set::<u64>::new();
                    for line in old.split("\n") {
                        if line.len() == 0 || line.starts_with("p ") {
                            continue;
                        }
                        if line.starts_with("@d ") {
                            let r0 = line.slice(3, line.len());
                            let s0 = r0.find(" ");
                            if s0 < 0 {
                                continue;
                            }
                            let r1 = r0.slice(s0 as usize + 1, r0.len());
                            let s1 = r1.find(" ");
                            if s1 < 0 {
                                continue;
                            }
                            let r2 = r1.slice(s1 as usize + 1, r1.len());
                            let s2 = r2.find(" ");
                            if s2 < 0 {
                                continue;
                            }
                            let file = r2.slice(s2 as usize + 1, r2.len());
                            switch (
                                parse_hex64(r0.slice(0, s0 as usize)),
                                parse_hex64(r1.slice(0, s1 as usize)),
                                parse_hex64(r2.slice(0, s2 as usize))
                            ) {
                                (Some(k1), Some(node), Some(h)) => {
                                    let dm = lookup_mod_file(&by_file, &mnames, file);
                                    if dm == usize::MAX || is_em[dm] {
                                        bad.insert(k1);
                                        continue;
                                    }
                                    let dk = dm as u64 << 32 | node;
                                    let got = extra.prove_read_h.get(&dk).map(|x: &u64| *x).unwrap_or(0);
                                    if h == 0 || got != h {
                                        bad.insert(k1);
                                    }
                                },
                                _ => {},
                            }
                            continue;
                        }
                        let f = line.find(" ");
                        if f < 0 {
                            continue;
                        }
                        let at = f as usize;
                        switch (parse_hex64(line.slice(0, at)), parse_hex64(line.slice(at + 1, line.len()))) {
                            (Some(a), Some(b)) => {
                                have.insert(a, b);
                            },
                            _ => {},
                        }
                    }
                    let mut hit_keys = Set::<u64>::new();
                    for i in 0..emit_mods.len() {
                        if let Some(b) = have.get(&em_k1[i]) {
                            if *b == em_k2[i] && !bad.contains(&em_k1[i]) {
                                skip.set(emit_mods[i], true);
                                hit_keys.insert(em_k1[i]);
                            }
                        }
                    }
                    if hit_keys.len() != 0 {
                        for line in old.split("\n") {
                            if !line.starts_with("p ") {
                                continue;
                            }
                            let r0 = line.slice(2, line.len());
                            let s0 = r0.find(" ");
                            if s0 < 0 {
                                continue;
                            }
                            let r1 = r0.slice(s0 as usize + 1, r0.len());
                            let s1 = r1.find(" ");
                            if s1 < 0 {
                                continue;
                            }
                            let r2 = r1.slice(s1 as usize + 1, r1.len());
                            let s2 = r2.find(" ");
                            if s2 < 0 {
                                continue;
                            }
                            let file = r2.slice(s2 as usize + 1, r2.len());
                            switch (
                                parse_hex64(r0.slice(0, s0 as usize)),
                                parse_hex64(r1.slice(0, s1 as usize)),
                                parse_hex64(r2.slice(0, s2 as usize))
                            ) {
                                (Some(k1), Some(node), Some(pay)) => {
                                    if !hit_keys.contains(&k1) {
                                        continue;
                                    }
                                    let om = lookup_mod_file(&by_file, &mnames, file);
                                    if om == usize::MAX {
                                        continue;
                                    }
                                    if let Some(k) = irkeep.ix.get(&skey_mix(0, om as u64 << 32 | node)) {
                                        if (*k) as usize < emit_kept_len && fact_valid(
                                            &irkeep.kept.at((*k) as usize).body,
                                            pay,
                                        ) {
                                            facts.push(*k << 32 | pay);
                                        }
                                    }
                                },
                                _ => {},
                            }
                        }
                    }
                }
            }
            if p.prove_dir.len() != 0 {
                for i in 0..emit_mods.len() {
                    let m = emit_mods[i];
                    if skip[m] {
                        continue;
                    }
                    let rec_p = shared_record(&p, em_k1[i], em_k2[i]);
                    if let Some(raw_t) = loader::read_file(&rec_p) {
                        if let Some(text) = verify_record(&raw_t) {
                            let mut ok_d = true;
                            for line in text.split("\n") {
                                if !line.starts_with("@d ") {
                                    continue;
                                }
                                let r0 = line.slice(3, line.len());
                                let s0 = r0.find(" ");
                                if s0 < 0 {
                                    ok_d = false;
                                    break;
                                }
                                let r1 = r0.slice(s0 as usize + 1, r0.len());
                                let s1 = r1.find(" ");
                                if s1 < 0 {
                                    ok_d = false;
                                    break;
                                }
                                let file = r1.slice(s1 as usize + 1, r1.len());
                                switch (parse_hex64(r0.slice(0, s0 as usize)), parse_hex64(r1.slice(0, s1 as usize))) {
                                    (Some(node), Some(h)) => {
                                        let dm = lookup_mod_file(&by_file, &mnames, file);
                                        if dm == usize::MAX || is_em[dm] {
                                            ok_d = false;
                                            break;
                                        }
                                        let dk = dm as u64 << 32 | node;
                                        let got = extra.prove_read_h.get(&dk).map(|x: &u64| *x).unwrap_or(0);
                                        if h == 0 || got != h {
                                            ok_d = false;
                                            break;
                                        }
                                    },
                                    _ => {
                                        ok_d = false;
                                        break;
                                    },
                                }
                            }
                            if ok_d {
                                skip.set(m, true);
                                shared_facts(&irkeep, &by_file, &mnames, text, &mut facts);
                            }
                        }
                    }
                }
            }
        }
        let mut to_prove: usize = 0;
        for i in 0..emit_mods.len() {
            if !skip[emit_mods[i]] {
                to_prove += 1;
            }
        }
        if verbose {
            eprint("prove: {} to prove, {} from the proof record, {} workers\n", to_prove, n - to_prove, p.jobs);
        }
        if to_prove != 0 {
            let mut omi = Map::<u64, bool>::new();
            if !wsim::unpack_prove_blob(&extra.prove_blob, &is_em, &mut irkeep, &mut omi) {
                return -1;
            }
            if !wsim::fill_prove_callees(&p, &is_em, emit_kept_len, &extra.inls, &mut irkeep) {
                return ws_bail("prove_missing_callee");
            }
            while comp.len() < irkeep.kept.len() {
                comp.push(0xFFFFFFFFu32);
            }
            let skip_body = Vector::<bool>::new();
            let mut held = Vector::<bool>::with_capacity(n);
            held.resize_default(n);
            let mut fresh = Vector::<u64>::new();
            let mut walked = Vector::<Vector<u64>>::new();
            let mut bread = Vector::<Vector<u64>>::new();
            let mut bheld = Vector::<bool>::new();
            let mut warned: u32 = 0;
            let mut pl = loader::ProofLint { spent: 0, hints: Vector::<loader::ProofHint>::new() };
            if !run_prove_kept(
                &mut p,
                &irkeep,
                &comp,
                &skip,
                skip_body.as_slice()[0..0],
                Some(&omi),
                &mut held,
                &mut fresh,
                &mut walked,
                false,
                &mut bread,
                &mut bheld,
                &mut warned,
                &mut pl,
            ) {
                return 1;
            }
            facts.extend_copy(&fresh);
            // Persist newly proved module records to `.prove/` and `__sc_prove` when all
            // cross-module reads have known hashes.
            if p_cache {
                let mut add_k1 = Set::<u64>::new();
                let mut add_tree = String::new();
                for i in 0..emit_mods.len() {
                    let m = emit_mods[i];
                    if skip[m] || !held[m] {
                        continue;
                    }
                    let mut own_r = Vector::<u64>::new();
                    let mut reads_ok = true;
                    if m < walked.len() {
                        for j in 0..walked[m].len() {
                            let r = walked[m][j];
                            if (r >> 32) as usize == m && (r & 0xFFFFFFFF) as NodeId != NODE_NONE {
                                continue;
                            }
                            if (r >> 32) as usize == m {
                                reads_ok = false;
                                break;
                            }
                            let rh = extra.prove_read_h.get(&r).map(|x: &u64| *x).unwrap_or(0);
                            if rh == 0 {
                                reads_ok = false;
                                break;
                            }
                            own_r.push(r);
                        }
                    }
                    if !reads_ok {
                        continue;
                    }
                    if own_r.len() > 1 {
                        own_r.sort();
                        own_r.dedup();
                    }
                    let mut flines = Vector::<String>::new();
                    for j in 0..fresh.len() {
                        let f = fresh[j];
                        let ki = (f >> 32) as usize;
                        if ki >= emit_kept_len {
                            continue;
                        }
                        let b = &irkeep.kept.at(ki).body;
                        if b.module as usize == m {
                            flines.push(
                                format(
                                    "{:x} {:x} {}",
                                    b.owner.node,
                                    f & 0xFFFFFFFFu64,
                                    mnames.at(b.owner.module as usize).as_str(),
                                ),
                            );
                        }
                    }
                    flines.sort();
                    if p.prove_dir.len() != 0 {
                        mkdir_p(&p.prove_dir);
                        let mut dlines = Vector::<String>::new();
                        for j in 0..own_r.len() {
                            let r = own_r[j];
                            let rh = *extra.prove_read_h.get(&r).unwrap();
                            let mut dl = String::with_capacity(56);
                            dl.push_str("@d ");
                            push_hex64(&mut dl, r & 0xFFFFFFFF);
                            dl.push_byte(b' ');
                            push_hex64(&mut dl, rh);
                            dl.push_byte(b' ');
                            dl.push_str(mnames.at((r >> 32) as usize).as_str());
                            dlines.push(dl);
                        }
                        dlines.sort();
                        let mut body = String::new();
                        for j in 0..dlines.len() {
                            body.push_str(dlines.at(j).as_str());
                            body.push_byte(b'\n');
                        }
                        for j in 0..flines.len() {
                            body.push_str(flines.at(j).as_str());
                            body.push_byte(b'\n');
                        }
                        seal_record(&mut body);
                        let _ = write_file_atomic(shared_record(&p, em_k1[i], em_k2[i]).as_str(), &body);
                    }
                    if p_path.len() != 0 && old_prove_txt.len() != 0 {
                        add_k1.insert(em_k1[i]);
                        push_hex64(&mut add_tree, em_k1[i]);
                        add_tree.push_byte(b' ');
                        push_hex64(&mut add_tree, em_k2[i]);
                        add_tree.push_byte(b'\n');
                        for j in 0..own_r.len() {
                            let r = own_r[j];
                            let rh = *extra.prove_read_h.get(&r).unwrap();
                            add_tree.push_str("@d ");
                            push_hex64(&mut add_tree, em_k1[i]);
                            add_tree.push_byte(b' ');
                            push_hex64(&mut add_tree, r & 0xFFFFFFFF);
                            add_tree.push_byte(b' ');
                            push_hex64(&mut add_tree, rh);
                            add_tree.push_byte(b' ');
                            add_tree.push_str(mnames.at((r >> 32) as usize).as_str());
                            add_tree.push_byte(b'\n');
                        }
                        for j in 0..flines.len() {
                            add_tree.push_str("p ");
                            push_hex64(&mut add_tree, em_k1[i]);
                            add_tree.push_byte(b' ');
                            add_tree.push_str(flines.at(j).as_str());
                            add_tree.push_byte(b'\n');
                        }
                    }
                }
                if add_k1.len() != 0 && p_path.len() != 0 {
                    let mut out_p = String::with_capacity(old_prove_txt.len() + add_tree.len() + 64);
                    for line in old_prove_txt.as_str().split("\n") {
                        if line.len() == 0 {
                            continue;
                        }
                        let kstr = if line.starts_with("@d ") {
                            line.slice(3, line.len())
                        } else if line.starts_with("p ") {
                            line.slice(2, line.len())
                        } else {
                            line
                        };
                        let sp = kstr.find(" ");
                        let drop_line = if sp > 0 {
                            switch parse_hex64(kstr.slice(0, sp as usize)) {
                                Some(k1) => add_k1.contains(&k1),
                                None => false,
                            }
                        } else {
                            false
                        };
                        if !drop_line {
                            out_p.push_str(line);
                            out_p.push_byte(b'\n');
                        }
                    }
                    out_p.push_str(&add_tree);
                    seal_record(&mut out_p);
                    let _ = write_file_atomic(&p_path, &out_p);
                }
            }
            if irkeep.kept.len() != emit_kept_len {
                irkeep.kept.truncate(emit_kept_len);
                irkeep.ix.clear();
                for k in 0..emit_kept_len {
                    let d = irkeep.kept.at(k).body.owner;
                    irkeep.ix.insert(skey_mix(0, d.module as u64 << 32 | d.node as u64), k as u64);
                }
            }
        }
        let _ = apply_proved_facts(&mut irkeep, &facts);
    }
    skip_kept_contracts(&p, &mut irkeep, p.pat_checks_run());
    for i in 0..emit_mods.len() {
        let m = emit_mods[i];
        let rd = replace(&mut cirv.reads, null);
        check_always_panics(&mut p, m as i32);
        cirv.reads = rd;
        if !p.ok {
            return -1;
        }
    }
    cirv.release_pass(bm);
    if lint {
        let removed = bc_removed_names(&p);
        let mut starts = Vector::<usize>::new();
        let mut total: usize = 0;
        for q in 0..n {
            starts.push(total);
            if p.modules[q].has_ast {
                total = total + p.modules[q].ast.get_ref().nnodes();
            }
        }
        let nw_bits = (total + 63) / 64;
        let mut used = Vector::<atm::Atomic<u64>>::with_capacity(nw_bits);
        let mut read = Vector::<atm::Atomic<u64>>::with_capacity(nw_bits);
        for _ in 0..nw_bits {
            used.push(atm::Atomic::<u64>::new(0));
            read.push(atm::Atomic::<u64>::new(0));
        }
        for i in 0..emit_mods.len() {
            let m = emit_mods[i];
            let urefs = &plan.hdr.mods.at(m).unique_lint_refs;
            if urefs.len() != 0 {
                let mut cur = Set::<u64>::new();
                collect_mod_lint_refs(&p, m, &mut cur);
                for j in 0..urefs.len() {
                    if !cur.contains(&urefs[j]) {
                        return ws_bail("lint_dropped_ref");
                    }
                }
            }
            if lint_reported(&p, m, -1) {
                lint_unused_members_scan_mod(&p, m, &starts, &used, &read);
                let mut errs = diag::Errors::new();
                lint_unused_members_mod(&p, m, &starts, &used, &read, &removed, &mut errs);
                if errs.has_warnings() || errs.has_errors() {
                    return ws_bail("lint_unused_member");
                }
            }
            lint_feature_unsafe(&mut p, m as i32, null);
        }
        if p.lint_warnings != 0 {
            return ws_bail("lint_warnings");
        }
    }
    bst::mark(bst::B_CHECKS);
    stage_ms(verbose, &mut tp, "fast checks");
    // Refresh cached InlineStore bodies owned by `emit_mods` from freshly lowered `irkeep` so
    // same-module inlining uses updated source byte spans instead of pre-edit offsets.
    {
        let mut is_em_inl = Vector::<bool>::new();
        is_em_inl.resize_default(n);
        for i in 0..emit_mods.len() {
            is_em_inl.set(emit_mods[i], true);
        }
        for i in 0..extra.inls.kept.len() {
            let d = extra.inls.kept.at(i).body.owner;
            if d.module as usize < n && is_em_inl[d.module as usize] {
                let key = skey_mix(0, d.module as u64 << 32 | d.node as u64);
                switch irkeep.ix.get(&key) {
                    Some(ix) => {
                        extra.inls.kept.index_mut(i).body = irc::CoreBody::compact_from(
                            &irkeep.kept.at((*ix) as usize).body,
                        );
                    },
                    None => {
                        return ws_bail("inl_refresh_miss");
                    },
                }
            }
        }
        for i in 0..extra.inls.vec_bodies.len() {
            let d = extra.inls.vec_bodies.at(i).owner;
            if d.module as usize < n && is_em_inl[d.module as usize] {
                let key = skey_mix(0, d.module as u64 << 32 | d.node as u64);
                switch irkeep.ix.get(&key) {
                    Some(ix) => {
                        extra.inls.vec_bodies.set(i, irc::CoreBody::compact_from(&irkeep.kept.at((*ix) as usize).body));
                    },
                    None => {
                        return ws_bail("inl_vec_refresh_miss");
                    },
                }
            }
        }
    }
    // Emit LIR only for `emit_mods` using cached `InlineStore`, `CaptureStore`, and `pred`.
    lir_lines(&mut p);
    p.inl_store = &extra.inls;
    defer {
        p.inl_store = null;
    }
    let mut cem = cbe::CEmit::new(&mut p);
    cem.mg.fn_pred = &extra.pred;
    cem.collect_demand = true;
    cem.mg.agg_on = true;
    let _ = cem.mg.short_table();
    for i in 0..extra.env_defined.len() {
        cem.env_skip.insert(*extra.env_defined.at(i), 1);
    }
    for k in extra.ext_backed.iter() {
        cem.ext_backed.insert(*k);
    }
    let mut dow = DropCtx::new(&p);
    let mut g = ig::InstGraph::new(&mut p, null, extra.live.as_ptr());
    g.load_keep(&mut irkeep);
    let mut cl_cache = Map::<u64, u64>::new();
    let mut clws = Vector::<irl::Lowerer>::new();
    let mut acc = SeedAcc::new(TuBufs::new(n));
    let mut asm_text = Vector::<String>::new();
    asm_text.resize_default(n);
    bst::mark(bst::B_PLAN);
    for i in 0..emit_mods.len() {
        let m = emit_mods[i];
        if !module_emits(&p, extra.live.as_ptr(), m) {
            continue;
        }
        if module_has_asm(&p, m) {
            asm_text.set(m, module_asm(&p, m));
        }
        let (wd0, wf0, ws0, wg0, wy0, wt0, wc0) = (
            cem.demand.len(),
            cem.mg.fn_dem.len(),
            cem.stat_items.len(),
            cem.glue.len(),
            cem.mg.dyn_reqs.len(),
            cem.ti_reqs.len(),
            cem.ca_reqs.len()
        );
        cem.mg.mark_ctx = m as i64;
        cemit_seed_module(&mut p, &mut cem, &mut g, &mut dow, &mut cl_cache, &mut clws, m, false, verbose, &mut acc);
        let mut mrefs_v = Vector::<u64>::new();
        collect_cem_ext(&cem, wd0, wf0, ws0, wg0, wy0, wt0, wc0, &mut mrefs_v);
        let mut mrefs = Set::<u64>::new();
        for j in 0..mrefs_v.len() {
            let k = mrefs_v[j];
            if !extra.ext_emitted.contains(&k) {
                return ws_bail("ext_new_demand");
            }
            mrefs.insert(k);
        }
        let uext = &plan.hdr.mods.at(m).unique_ext;
        for j in 0..uext.len() {
            if !mrefs.contains(&uext[j]) {
                return ws_bail("ext_dropped_unique");
            }
        }
    }
    for a in cem.sent_seen.iter() {
        if !extra.ext_emitted.contains(&wsim::ext_key(wsim::EXT_ZST, *a)) {
            return ws_bail("ext_new_zst");
        }
    }
    if cem.refused.len() != 0 || acc.seed_skip != 0 || acc.clos_skip != 0 {
        return -1;
    }
    let mut lir_opt_v = cem.lir_done();
    if lir_opt_v.is_none() {
        return -1;
    }
    stage_ms(verbose, &mut tp, "fast emit");
    let root = p.gen_root.as_str();
    let mut lm = Vector::<ModuleId>::with_capacity(emit_mods.len());
    for i in 0..emit_mods.len() {
        lm.push(emit_mods[i] as ModuleId);
    }
    let iq = Vector::<ModuleId>::new();
    let hit = Vector::<bool>::new();
    let empty_rec = Map::<String, u64>::new();
    let nat_kp = build_out_path(root, NAT_KEYS, "");
    let nat_prev = nat_keys(&nat_kp, root);
    let mut nat_mod = Vector::<bool>::new();
    let mut nat_objs = Vector::<NatObj>::new();
    let mut is_emit = Vector::<bool>::new();
    is_emit.resize_default(n);
    for i in 0..emit_mods.len() {
        is_emit.set(emit_mods[i], true);
    }
    let mut ws_replayed_mods: u64 = 0;
    let mut ws_reused_objs: u64 = 0;
    if stdlib::getenv("SC_NATIVE_STATS") != null {
        let mut has_obj = Vector::<bool>::new();
        has_obj.resize_default(n);
        for k in 0..plan.objs.objs.len() {
            let rec = plan.objs.objs.at(k);
            let mid = rec.mod_id as usize;
            if mid < n {
                if !(rec.own && is_emit[mid]) {
                    ws_reused_objs += 1;
                }
                if !is_emit[mid] {
                    has_obj.set(mid, true);
                }
            }
        }
        for m in 0..n {
            if has_obj[m] {
                ws_replayed_mods += 1;
                eprint("native: {} replayed\n", p.modules[m].path.as_str());
            }
        }
    }
    if let Some(l) = &mut lir_opt_v {
        let mut asm_has = Vector::<bool>::with_capacity(n);
        for m in 0..n {
            asm_has.push(module_has_asm(&p, m));
        }
        if !p.lib_build || p.lib_exports_c {
            lcfg::mark_pkg_internal(&mut l.pkg, &asm_has);
        }
        wsim::apply_lir_defs(&mut l.pkg, &extra.lir_defs);
        let mut why = String::new();
        if !nat::prepare(&mut l.pkg, p.build_target, p.arch, &mut why) {
            return -1;
        }
        if !native_plan(
            &p,
            l,
            &lm,
            &iq,
            root,
            &hit,
            &empty_rec,
            &nat_prev,
            true,
            &mut asm_text,
            &mut nat_mod,
            &mut nat_objs,
            ws_replayed_mods,
            ws_reused_objs,
        ) {
            return -1;
        }
    }
    for i in 0..emit_mods.len() {
        if !nat_mod[emit_mods[i]] {
            return -1;
        }
    }
    stage_ms(verbose, &mut tp, "fast native");
    // Publish updated `.o` files for `emit_mods` and notify `sink` of the full object set.
    let mut pr = prb::Probe::new(false, false);
    let mut mem_local = lku::Mem::new();
    let memp: *mut lku::Mem = if unsafe (*sink).objs != null {
        unsafe (*sink).objs
    } else {
        &mut mem_local
    };
    let mut nat_lines = Map::<String, String>::new();
    let mut new_objs = Vector::<wsim::WsObjRec>::with_capacity(plan.objs.objs.len() + nat_objs.len());
    let mut old_emit_paths = Set::<String>::new();
    let mut new_emit_paths = Set::<String>::new();
    let mut mod_emitted = Vector::<bool>::new();
    mod_emitted.resize_default(n);
    // Publish updated `.o` files on disk first so in-place notification order matches cold builds.
    let mut nat_pub_rc = Vector::<i32>::with_capacity(nat_objs.len());
    let mut nat_ops = Vector::<String>::with_capacity(nat_objs.len());
    let mut nat_rels = Vector::<String>::with_capacity(nat_objs.len());
    for k in 0..nat_objs.len() {
        let ob = nat_objs.at(k);
        let op = nat_obj_path(root, &p.modules[ob.m as usize].path, ob.own, ob.piece);
        new_emit_paths.insert(op.clone());
        let rel = if op.len() > root.len() + 1 {
            String::from_str(op.as_str().slice(root.len() + 1, op.len()))
        } else {
            op.clone()
        };
        let rc = if ob.old {
            0i32
        } else {
            let body = unsafe str::from_raw(ob.bytes.as_ptr(), ob.bytes.len());
            let r = publish_file(&op, body);
            if r < 0 {
                return -1;
            }
            r
        };
        if ob.key != 0 {
            nat_lines.insert(op.clone(), nat_key_line(ob.key, ob.chash, &rel));
        }
        nat_pub_rc.push(rc);
        nat_ops.push(op);
        nat_rels.push(rel);
    }
    for k in 0..plan.objs.objs.len() {
        let rec = plan.objs.objs.at(k);
        if rec.own && rec.mod_id as usize < n && is_emit[rec.mod_id as usize] {
            old_emit_paths.insert(loader::join2(root, &rec.rel));
            let mid = rec.mod_id as usize;
            if !mod_emitted[mid] {
                mod_emitted.set(mid, true);
                for j in 0..nat_objs.len() {
                    if nat_objs.at(j).m as usize != mid || !nat_objs.at(j).own {
                        continue;
                    }
                    let ob = nat_objs.index_mut(j);
                    let op = nat_ops.at(j).clone();
                    let rel = nat_rels.at(j).clone();
                    let body = unsafe str::from_raw(ob.bytes.as_ptr(), ob.bytes.len());
                    sink_notify(
                        sink,
                        &mut pr,
                        &op,
                        if ob.old {
                            ""
                        } else {
                            body
                        },
                        3,
                        !ob.old && nat_pub_rc[j] == 1,
                    );
                    if ob.bytes.len() != 0 {
                        unsafe (*memp).objs.insert(op, replace(&mut ob.bytes, Vector::<u8>::new()));
                    }
                    new_objs.push(wsim::make_obj_rec(root, rel, ob.m, ob.own, ob.piece, ob.chash));
                }
            }
            continue;
        }
        let op = loader::join2(root, &rec.rel);
        sink_notify(sink, &mut pr, &op, "", 3, false);
        new_objs.push(rec.clone());
    }
    for j in 0..nat_objs.len() {
        let mid = nat_objs.at(j).m as usize;
        if nat_objs.at(j).own && mid < n && mod_emitted[mid] {
            continue;
        }
        let ob = nat_objs.index_mut(j);
        let op = nat_ops.at(j).clone();
        let rel = nat_rels.at(j).clone();
        let body = unsafe str::from_raw(ob.bytes.as_ptr(), ob.bytes.len());
        sink_notify(
            sink,
            &mut pr,
            &op,
            if ob.old {
                ""
            } else {
                body
            },
            3,
            !ob.old && nat_pub_rc[j] == 1,
        );
        if ob.bytes.len() != 0 {
            unsafe (*memp).objs.insert(op, replace(&mut ob.bytes, Vector::<u8>::new()));
        }
        new_objs.push(wsim::make_obj_rec(root, rel, ob.m, ob.own, ob.piece, ob.chash));
    }
    // Remove any excess `.o` pieces if an edited module shrank in piece count.
    for old_p in old_emit_paths.iter() {
        if !new_emit_paths.contains(old_p) {
            let _ = fs::unlink(old_p.as_str());
        }
    }
    write_nat_keys(&nat_kp, root, &nat_prev, &mut nat_lines);
    // Invalidate `emit_mods` in `__sc_native` so any later full build re-emits them cleanly.
    let nat_rp = build_out_path(root, NAT_RECORD, "");
    let old_nat_rec = nat_record(&nat_rp);
    if old_nat_rec.len() != 0 {
        let mut emit_names = Set::<String>::new();
        for i in 0..emit_mods.len() {
            emit_names.insert(p.modules[emit_mods[i]].path.clone());
        }
        let mut rec_txt = String::new();
        for m in 0..n {
            if emit_names.contains(&p.modules[m].path) {
                continue;
            }
            if let Some(v) = old_nat_rec.get(&p.modules[m].path) {
                rec_txt.format_into("{} {}\n", *v, p.modules[m].path.as_str());
            }
        }
        let _ = write_file_atomic(&nat_rp, &rec_txt);
    }
    // Record dirty modules whose on-disk `.o` differs from `.ws_image`.
    let mut dirty_next = Vector::<usize>::new();
    for c in 0..plan.changed.len() {
        if plan.disk_changed[c] {
            dirty_next.push(plan.changed[c]);
        }
    }
    if stamp_added && p.stamp_mod >= 0 {
        dirty_next.push(p.stamp_mod as usize);
    }
    wsim::write_dirty(root, &dirty_next);
    p.unit_files = new_objs.len() as u64;
    let _ = wsim::publish_objs(root, key, plan.hdr.nonce, p.unit_files, &new_objs);
    if verbose {
        eprint("fast-path total: {} ms ({} modules re-emitted)\n", ticks_ms() - t0, emit_mods.len());
    }
    p.cir = null;
    *p_out = p;
    return 0;
}

fn compile_lir_obj(p: &loader::Package, text: str, what: str, out: &mut Vector<u8>) bool {
    let mut err = String::new();
    let mut ok = false;
    switch lparse::parse(text, &mut err) {
        Some(pk0) => {
            let mut pk = pk0;
            let ready = nat::prepare(&mut pk, p.build_target, p.arch, &mut err);
            let mut fs = Vector::<u32>::new();
            let mut ds = Vector::<u32>::new();
            for i in 0..pk.syms.len() {
                if pk.syms[i].def != lir_ir::NONE {
                    if pk.syms[i].kind == lir_ir::SK_FUNC {
                        fs.push(i as u32);
                    } else {
                        ds.push(i as u32);
                    }
                }
            }
            ok = ready && nat::object(&pk, p.build_target, p.arch, fs[0..fs.len()], ds[0..ds.len()], "", out, &mut err);
        },
        None => {},
    }
    if !ok {
        eprintln("super-c: {} does not compile natively: {}", what, err.as_str());
    }
    return ok;
}

fn native_test_main(p: &loader::Package, plan: &TestPlan, out: &mut Vector<u8>) bool {
    let mut text = String::new();
    test_main_lir(p, plan, lay::target_for(p.arch).ptr as u32, &mut text);
    return compile_lir_obj(p, &text, "the test runner's entry", out);
}

/// Native registry object stem (`__sc_registry_n.o`); replaces the C registry in all-native builds.
pub(package) const NAT_REGISTRY: str = "__sc_registry_n";

const fn ctor_section(p: &loader::Package) str<'static> {
    let f = tgt::obj_of(p.build_target).name;
    return if f == "macho" {
        "__DATA,__mod_init_func,mod_init_funcs"
    } else if f == "coff" {
        ".CRT$XCU"
    } else {
        ".init_array"
    };
}

fn native_registry(p: &loader::Package, zst: &Vector<u64>, roots: str, has_ct: bool, out: &mut Vector<u8>) bool {
    let ptr = lay::target_for(p.arch).ptr as u32;
    let int = pick(ptr == 4, "i32", "i64");
    let al: u32 = if ptr == 4 {
        2
    } else {
        3
    };
    let mut t = String::new();
    t.format_into("lir ptr {}\n", ptr);
    for i in 0..zst.len() {
        t.format_into("sym @__sc_zst_{} data global\n", zst[i]);
    }
    let mut names = Vector::<str>::new();
    let mut a: usize = 0;
    for i in 0..roots.len() + 1 {
        if i == roots.len() || roots.byte_at(i) == b' ' {
            if i > a {
                names.push(roots.slice(a, i));
            }
            a = i + 1;
        }
    }
    if names.len() != 0 {
        let sec = ctor_section(p);
        for i in 0..names.len() {
            t.format_into("sym @{} data global ext\n", names[i]);
        }
        t.push_str("sym @__sc_reflect_register fn global ext\nsym @__sc_reflect_roots data local\n");
        t.format_into("sym @__sc_reflect_init fn local\nsym @__sc_reflect_ctor data local used section \"{}\"\n", sec);
        t.push_str("fn @__sc_reflect_init\n  sig () -> void\nb0:\n  v0 = symaddr @__sc_reflect_roots\n");
        t.format_into("  v1 = iconst.{} {}\n", int, names.len());
        t.format_into("  call @__sc_reflect_register(v0, v1) : (ptr, {}) -> void\n  ret\n", int);
        t.format_into("data @__sc_reflect_roots size {} align {} ro", names.len() as u32 * ptr, al);
        for i in 0..names.len() {
            t.format_into(" reloc {} @{}", i as u32 * ptr, names[i]);
        }
        t.format_into("\ndata @__sc_reflect_ctor size {} align {} reloc 0 @__sc_reflect_init\n", ptr, al);
    }
    if tgt::obj_of(p.build_target).name == "coff" && (p.cg & (bman::CG_PROTECT | bman::CG_PROTECT_STRONG | bman::CG_PROTECT_ALL)) != 0 {
        t.push_str("sym @__stack_chk_guard data global ext\nsym @rand_s fn global ext\nsym @abort fn global ext\n");
        t.push_str("sym @__sc_ssp_init fn local\nsym @__sc_ssp_ctor data local used section \".CRT$XCU\"\n");
        t.push_str(
            "fn @__sc_ssp_init\n  sig () -> void\nb0:\n  v0 = symaddr @__stack_chk_guard\n  v1 = call.i32 @rand_s(v0) : (ptr) -> i32\n",
        );
        t.push_str(
            "  v2 = symaddr @__stack_chk_guard+4\n  v3 = call.i32 @rand_s(v2) : (ptr) -> i32\n  v4 = or.i32 v1, v3\n",
        );
        t.push_str("  v5 = iconst.i32 0\n  v6 = icmp.ne v4, v5\n  br v6, b2, b1\nb1:\n  v7 = load.i64 v0 align 3\n");
        t.push_str("  v8 = iconst.i64 -256\n  v9 = and.i64 v7, v8\n  store v9, v0 align 3\n  ret\nb2:\n");
        t.push_str(
            "  call @abort() : () -> void\n  unreachable\ndata @__sc_ssp_ctor size 8 align 3 reloc 0 @__sc_ssp_init\n",
        );
    }
    for i in 0..zst.len() {
        let mut lg: u32 = 0;
        while 1u64 << lg as u64 < zst[i] {
            lg += 1;
        }
        t.format_into("data @__sc_zst_{} size 1 align {}\n", zst[i], lg);
    }
    let levels = p.simd_levels.len() != 0 && (p.names_vectors() || p.levels_add_scalar());
    if levels {
        simd_level_init(p, int, &mut t);
    }
    let mut auxv = levels && p.simd_hwcap.len() != 0 && p.find("sc_cpu") < 0;
    if dit_byte(p, has_ct) {
        emit_hwcap_byte(&mut t, ctor_section(p), &mut auxv, "__sc_dit", tgt::DIT_HWCAP_BIT as i64, ptr, al);
    }
    if cbe::sve_byte(p) {
        emit_hwcap_byte(&mut t, ctor_section(p), &mut auxv, "__sc_sve", tgt::SVE_HWCAP_BIT as i64, ptr, al);
    }
    return compile_lir_obj(p, &t, "the registry", out);
}

fn commit_prove_item(
    body: &irc::CoreBody,
    cur_k: usize,
    cur_reads: &mut Vector<u64>,
    cur_facts: &Vector<u64>,
    skip_body: &mut Vector<bool>,
    item_hits: &mut usize,
    item_reads: &mut Vector<Vector<u64>>,
    facts: &mut Vector<u64>,
    item_facts: &mut Vector<u64>,
) {
    skip_body.set(cur_k, true);
    *item_hits += 1;
    if cur_reads.len() != 0 {
        item_reads.set(cur_k, replace(cur_reads, Vector::<u64>::new()));
    }
    for fi in 0..cur_facts.len() {
        let pay = cur_facts[fi];
        if fact_valid(body, pay) {
            let f = cur_k as u64 << 32 | pay;
            facts.push(f);
            item_facts.push(f);
        }
    }
}

fn emit_hwcap_byte(t: &mut String, sec: str, auxv: &mut bool, sym: str, bit: i64, ptr: u32, al: u32) {
    if !*auxv {
        t.push_str("sym @getauxval fn global ext\n");
        *auxv = true;
    }
    t.format_into(
        "sym @{} data global\nsym @{}_init fn local\nsym @{}_ctor data local used section \"{}\"\n",
        sym,
        sym,
        sym,
        sec,
    );
    t.format_into(
        "fn @{}_init\n  sig () -> void\nb0:\n  v0 = iconst.i64 16\n  v1 = call.i64 @getauxval(v0) : (i64) -> i64\n",
        sym,
    );
    t.format_into(
        "  v2 = iconst.i64 {}\n  v3 = and.i64 v1, v2\n  v4 = iconst.i64 0\n  v5 = icmp.ne v3, v4\n  v6 = zext.i8 v5\n",
        bit,
    );
    t.format_into("  v7 = symaddr @{}\n  store v6, v7 align 0\n  ret\ndata @{} size 1 align 0\n", sym, sym);
    t.format_into("data @{}_ctor size {} align {} reloc 0 @{}_init\n", sym, ptr, al, sym);
}

fn has_ct_attr(p: &loader::Package) bool {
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

fn dit_byte(p: &loader::Package, has_ct: bool) bool {
    let d = switch tgt::target_of(p.build_target, p.arch) {
        Some(r) => r.dit,
        None => tgt::DIT_NONE,
    };
    return d == tgt::DIT_HWCAP && (lct::loaded(p) || has_ct);
}

fn simd_level_init(p: &loader::Package, int: str, t: &mut String) {
    let n = p.simd_levels.len();
    let sec = ctor_section(p);
    let ptr = lay::target_for(p.arch).ptr as u32;
    let det = p.find("sc_cpu") >= 0;
    let hwcap = !det && p.simd_hwcap.len() != 0;
    t.push_str("sym @__sc_simd_lv data global\nsym @getenv fn global ext\n");
    if det {
        t.push_str("sym @sc_cpu_words fn global\n");
    } else if hwcap {
        t.push_str("sym @getauxval fn global ext\n");
    }
    t.format_into(
        "sym @__sc_simd_env data local\nsym @__sc_simd_init fn local\nsym @__sc_simd_ctor data local used section \"{}\"\n",
        sec,
    );
    t.push_str("fn @__sc_simd_init\n  sig () -> void\n  slot s0 size 16 align 3\nb0:\n  v0 = symaddr @__sc_simd_lv\n");
    t.format_into(
        "  v1 = symaddr @__sc_simd_env\n  v2 = call.ptr @getenv(v1) : (ptr) -> ptr\n  v3 = ptrtoint.{} v2\n  v4 = iconst.{} 0\n",
        int,
        int,
    );
    t.push_str("  v5 = icmp.ne v3, v4\n  br v5, b1, b3\n");
    t.push_str("b1:\n  v6 = load.i8 v2 align 0\n  v7 = zext.i32 v6\n  v8 = iconst.i32 48\n  v9 = sub.i32 v7, v8\n");
    t.push_str("  v10 = iconst.i32 10\n  v11 = icmp.ult v9, v10\n  br v11, b2, b3\n");
    t.format_into("b2:\n  v12 = iconst.i32 {}\n  v13 = icmp.ult v9, v12\n  v14 = select.i32 v13, v9, v12\n", n);
    t.push_str("  v15 = trunc.i8 v14\n  astore v15, v0 relaxed\n  ret\n");
    let (wa, wb, mut v) = if det {
        t.push_str(
            "b3:\n  v16 = slotaddr s0\n  call @sc_cpu_words(v16) : (ptr) -> void\n  v17 = load.i64 v16 align 3\n",
        );
        t.push_str("  v18 = load.i64 v16+8 align 3\n  jmp b4\n");
        (17usize, 18usize, 19usize)
    } else if hwcap {
        t.push_str(
            "b3:\n  v16 = iconst.i64 16\n  v17 = call.i64 @getauxval(v16) : (i64) -> i64\n  v18 = iconst.i64 26\n",
        );
        t.push_str("  v19 = call.i64 @getauxval(v18) : (i64) -> i64\n  jmp b4\n");
        (17usize, 19usize, 20usize)
    } else {
        t.push_str(
            "b3:\n  v16 = slotaddr s0\n  v17 = iconst.i32 0\n  sys.cpuid v16, v17, v17\n  v18 = load.i32 v16 align 2\n",
        );
        t.push_str("  v19 = iconst.i32 1\n  sys.cpuid v16, v19, v17\n  v20 = load.i32 v16+8 align 2\n");
        t.push_str(
            "  v21 = iconst.i32 7\n  sys.cpuid v16, v21, v17\n  v22 = load.i32 v16+4 align 2\n  v23 = icmp.uge v18, v21\n",
        );
        t.push_str("  v24 = select.i32 v23, v22, v17\n  v25 = iconst.i32 -2147483648\n  sys.cpuid v16, v25, v17\n");
        t.push_str("  v26 = load.i32 v16 align 2\n  v27 = iconst.i32 -2147483647\n  sys.cpuid v16, v27, v17\n");
        t.push_str("  v28 = load.i32 v16+8 align 2\n  v29 = icmp.uge v26, v27\n  v30 = select.i32 v29, v28, v17\n");
        t.push_str(
            "  v31 = iconst.i32 134217728\n  v32 = and.i32 v20, v31\n  v33 = icmp.ne v32, v17\n  br v33, b4, b5(v17)\n",
        );
        t.push_str(
            "b4:\n  v34 = sys.xgetbv.i64 v17\n  v35 = trunc.i32 v34\n  v36 = iconst.i32 6\n  v37 = and.i32 v35, v36\n",
        );
        t.push_str("  v38 = icmp.eq v37, v36\n  v39 = zext.i32 v38\n  jmp b5(v39)\nb5(v40: i32):\n");
        let bits: [(usize, u32, u32); 6] = [(20, 23, 1), (20, 22, 2), (20, 12, 4), (30, 5, 8), (24, 3, 16), (24, 8, 32)];
        let mut w: usize = 41;
        t.push_str("  v41 = iconst.i32 0\n");
        for q in 0..6usize {
            let (src, bit, out) = bits[q];
            t.format_into("  v{} = iconst.i32 {}\n  v{} = lshr.i32 v{}, v{}\n", w + 1, bit, w + 2, src, w + 1);
            t.format_into("  v{} = iconst.i32 1\n  v{} = and.i32 v{}, v{}\n", w + 3, w + 4, w + 2, w + 3);
            if out == 4 {
                t.format_into("  v{} = and.i32 v{}, v40\n", w + 5, w + 4);
            } else {
                t.format_into("  v{} = or.i32 v{}, v{}\n", w + 5, w + 4, w + 4);
            }
            t.format_into("  v{} = iconst.i32 {}\n  v{} = mul.i32 v{}, v{}\n", w + 6, out, w + 7, w + 5, w + 6);
            t.format_into("  v{} = or.i32 v{}, v{}\n", w + 8, w, w + 7);
            w += 8;
        }
        t.format_into("  v{} = zext.i64 v{}\n  v{} = iconst.i64 0\n  jmp b6\n", w + 1, w, w + 2);
        (w + 1, w + 2, w + 3)
    };
    let first: usize = ast::pick(det || hwcap, 4usize, 6usize);
    for i in 0..n {
        let k = n - 1 - i;
        let m = if det {
            p.simd_levels[k].w
        } else if hwcap {
            [p.simd_hwcap[2 * k], p.simd_hwcap[2 * k + 1]]
        } else {
            [scalar_word(p, p.simd_levels[k]), 0u64]
        };
        let tb = first + 2 * i;
        let sb = first + 2 * i + 1;
        let nb = ast::pick(i + 1 == n, first + 2 * n, first + 2 * i + 2);
        t.format_into(
            "b{}:\n  v{} = iconst.i64 {}\n  v{} = and.i64 v{}, v{}\n  v{} = icmp.eq v{}, v{}\n",
            tb,
            v,
            m[0] as i64,
            v + 1,
            wa,
            v,
            v + 2,
            v + 1,
            v,
        );
        t.format_into(
            "  v{} = iconst.i64 {}\n  v{} = and.i64 v{}, v{}\n  v{} = icmp.eq v{}, v{}\n",
            v + 3,
            m[1] as i64,
            v + 4,
            wb,
            v + 3,
            v + 5,
            v + 4,
            v + 3,
        );
        t.format_into("  v{} = and.i8 v{}, v{}\n  br v{}, b{}, b{}\n", v + 6, v + 2, v + 5, v + 6, sb, nb);
        t.format_into("b{}:\n  v{} = iconst.i8 {}\n  astore v{}, v0 relaxed\n  ret\n", sb, v + 7, k + 1, v + 7);
        v += 8;
    }
    t.format_into("b{}:\n  ret\n", first + 2 * n);
    t.push_str("data @__sc_simd_lv size 1 align 0\n");
    t.push_str("data @__sc_simd_env size 14 align 0 ro bytes 53435f53494d445f4c4556454c00\n");
    t.format_into("data @__sc_simd_ctor size {} align {} reloc 0 @__sc_simd_init\n", ptr, pick(ptr == 4, 2u32, 3u32));
}

const fn scalar_word(p: &loader::Package, s: cf::CpuFeatureSet) u64 {
    let names: [str; 6] = ["popcnt", "movbe", "fma", "lzcnt", "bmi1", "bmi2"];
    let mut w: u64 = 0;
    for q in 0..6usize {
        let f = cf::find(names[q], p.arch);
        if f >= 0 && cf::has(s, f as usize) {
            w |= 1u64 << q as u64;
        }
    }
    return w;
}

const ITEM_TASK_NS: u64 = 1000;
