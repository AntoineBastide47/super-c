// Parallel bottom-up LIR optimization driver (`Run`): builds a level-ordered call-graph DAG over
// a `Package`'s bodies, optimizes callees before callers (with duplicate-body sharing and
// `.opt_cache` reuse), and preserves pre-loop/pre-split bodies for inlining while storing final
// forms separately. Output is schedule-independent; `finish` returns final bodies to `Package`.
import lir::ir as *;
import lir::opt as *;
import lir::inline as il;
import lir::loops as lu;
import lir::verify as lv;
import lir::switches as sws;
import lir::tv as tv;
import lir::wide as wd;
import lir::ocache as oc;
import lir::chash as ch;
import std::parallel::sync as psync;
import std::parallel::atomics as atm;
import std::parallel::runtime as prt;
import atomic;
import stdlib;
import ast::ast as ast;
import utils::par as par;
import utils::opt_report as optr;
import lir::print as lp;
import target::intrin as intrin;

/// Parallel job-graph optimizer state: [`Run::new`] takes bodies out of `Package`, workers run
/// [`Run::job_worker`] respecting `edges`, and [`Run::finish`] moves final bodies back.
pub(package) struct Run {
    pub(package) edges: Vector<u64>,
    pub(package) order: Vector<u32>,
    fin: UnsafeCell<Vector<u8>>,
    pub(package) fin_waiters: atm::Atomic<u32>,
    fin_mu: psync::Mutex<u32>,
    fin_cv: psync::Condvar,
    pk: *const Package,
    bodies: UnsafeCell<Vector<Body>>,
    held: u32,
    call_at: Vector<u32>,
    calls: Vector<u32>,
    wargs: Vector<u64>,
    shape: Vector<bool>,
    pre_insts: Vector<u32>,
    always: Vector<bool>,
    hint: Vector<bool>,
    sole: Vector<bool>,
    has_caller: Vector<bool>,
    unit: Vector<u32>,
    bunit: Vector<u32>,
    bsym: Vector<u32>,
    pub(package) level: Vector<u32>,
    skip_wait: Vector<bool>,
    dup: Vector<u32>,
    ok: UnsafeCell<Vector<u8>>,
    sums: UnsafeCell<Vector<BodySum>>,
    seed_sums: Vector<BodySum>,
    finals: UnsafeCell<Vector<Option<Box<Body>>>>,
    clones: UnsafeCell<Vector<Vector<TierClone>>>,
    inline: bool,
    cf: Config,
    print: String,
    report: bool,
    opt_rep: *const optr::Report,
    shape_why: Vector<str<'static>>,
    pools: Pools,
    worker_sc: UnsafeCell<Vector<Option<Box<Scratch>>>>,
    oc: oc::Cache,
    reused: atm::Atomic<u32>,
    unique_bodies: u32,
    verify: bool,
    tv: bool,
    tv_stats: bool,
    tv_proved: UnsafeCell<u32>,
    tv_skipped: UnsafeCell<u32>,
    tv_timeout: UnsafeCell<u32>,
    lines: bool,
    keep_meta: bool,
    pgo_hot: u64,
    sym_vec: Vector<u8>,
    sym_vfn: Vector<u8>,
    preempt_sym: u32,
    cancel_sym: u32,
}

// `Run::use_cache` hashes every optimizer-relevant setting on `Package`; update it if size changes.
static_assert(sizeof(usize) != 8 || sizeof(Package) == 1304, "use_cache hashes every setting of a package");

// Decoded `.opt_cache` entry for one body: post-opt `main` body, optional pre-vectorization
// `fin` body (when `main` was split for inlining), synthesized vector tier clones, inlinability
// facts, `BodySum`, and output hash.
struct Cached {
    main: Body,
    fin: Option<Box<Body>>,
    clones: Vector<TierClone>,
    ok: u8, // `IL_*` inlinability facts
    sum: BodySum,
    out: u128, // 128-bit content hash of cached output
    place: oc::Place,
}

extend Run {
    /// Build the optimization DAG and move `pk.bodies` into `Run` until [`finish`].
    /// Bodies of `sealed` units only inline within their own unit.
    pub(package) fn new(pk: &mut Package, sealed: &Vector<bool>, cf: Config) Run {
        direct_calls_jobs(pk, cf.jobs);
        specialize(pk);
        let mut bodies = replace(&mut pk.bodies, Vector::<Body>::new());
        if bodies.capacity() - bodies.len() > bodies.len() / 2 {
            let mut fit = Vector::<Body>::with_capacity(bodies.len());
            while let Some(b) = bodies.pop() {
                fit.push(b);
            }
            fit.reverse();
            bodies = fit;
        }
        let n = bodies.len();
        let held = ast::pick(pk.held.body == NONE, n as u32, pk.held.body);
        let mut cs = Calls {
            at: Vector::<u32>::with_capacity(n + 1),
            callee: Vector::<u32>::new(),
            live: Vector::<bool>::new(),
            arg_at: Vector::<u32>::new(),
            arg: Vector::<u32>::new(),
            bits: Vector::<u64>::new(),
        };
        // External read-only libc calls never write memory or capture non-returned pointers (C17 7.24.4/6);
        // keep `FX_STALL` so calls are never hoisted past pointer validity guards or DCE'd.
        // Phase 1: seed external libc/summary effects, build call graph, and compute interprocedural effects.
        for s in 0..pk.syms.len() {
            if pk.syms[s].kind == SK_FUNC && pk.syms[s].def == NONE {
                if let Some(es) = pk.ext_summary(s as u32) {
                    let y = pk.syms.index_mut(s);
                    y.fx = es.fx;
                    y.esc = es.esc;
                    y.wargs = es.wargs;
                    continue;
                }
                let raw = pk.spell(pk.syms[s].name);
                let nm = if raw.starts_with("__sc_x_") {
                    raw.slice(7, raw.len())
                } else {
                    raw
                };
                if nm == "memcmp" || nm == "strcmp" || nm == "strncmp" || nm == "strlen" {
                    let y = pk.syms.index_mut(s);
                    y.fx = FX_READ | FX_STALL;
                    y.esc = 0;
                    y.wargs = 0;
                } else if nm == "memchr" {
                    let y = pk.syms.index_mut(s);
                    y.fx = FX_READ | FX_STALL;
                    y.esc = 1;
                    y.wargs = 0;
                } else if nm == "fwrite" {
                    let y = pk.syms.index_mut(s);
                    y.fx = FX_READ | FX_WRITE | FX_STALL;
                    y.esc = 1u64 << 3;
                    y.wargs = 1u64 << 3;
                } else if nm == "puts" || nm == "putchar" {
                    let y = pk.syms.index_mut(s);
                    y.fx = FX_READ | FX_WRITE | FX_STALL;
                    y.esc = 0;
                    y.wargs = 0;
                } else if nm == "fputc" {
                    let y = pk.syms.index_mut(s);
                    y.fx = FX_READ | FX_WRITE | FX_STALL;
                    y.esc = 1u64 << 1;
                    y.wargs = 1u64 << 1;
                } else if nm == "snprintf" || nm == "vsnprintf" || nm == "sprintf" {
                    let y = pk.syms.index_mut(s);
                    y.fx = FX_READ | FX_WRITE | FX_STALL;
                    y.esc = 0;
                    y.wargs = ~0u64;
                } else if nm == "read" || nm == "pread" {
                    let y = pk.syms.index_mut(s);
                    y.fx = FX_READ | FX_WRITE | FX_STALL;
                    y.esc = 0;
                    y.wargs = 1u64 << 1;
                } else if nm == "write" || nm == "pwrite" {
                    let y = pk.syms.index_mut(s);
                    y.fx = FX_READ | FX_WRITE | FX_STALL;
                    y.esc = 0;
                    y.wargs = 0;
                }
            }
        }
        calls_of(pk, &bodies, held, &mut cs, cf.jobs);
        let mut wargs = Vector::<u64>::new();
        let mut esc = Vector::<u64>::new();
        let mut sp = Vector::<u64>::new();
        let mut sp_at = Vector::<u32>::new();
        let fx = effects(pk, &bodies, &cs, &mut wargs, &mut esc, &mut sp, &mut sp_at, cf.jobs);
        pk.spans.truncate(0);
        for s in 0..pk.syms.len() {
            let d = pk.syms[s].def;
            pk.syms.index_mut(s).span = NONE;
            if pk.syms[s].kind == SK_FUNC && d == NONE && pk.ext_summary(s as u32).is_none() && pk.isa.len() != 0 && intrin::pure(
                pk.isa,
                pk.spell(pk.syms[s].name),
            ) {
                let y = pk.syms.index_mut(s);
                y.fx = 0;
                y.esc = 0;
                y.wargs = 0;
            }
            if pk.syms[s].kind == SK_FUNC && d != NONE {
                pk.syms.index_mut(s).fx = fx[d as usize];
                pk.syms.index_mut(s).esc = esc[d as usize];
                pk.syms.index_mut(s).wargs = wargs[d as usize];
                pk.syms.index_mut(s).span = pk.spans.len() as u32;
                pk.spans.push(sp_at[d as usize + 1] - sp_at[d as usize]);
                pk.spans.extend_from_slice(sp[sp_at[d as usize] as usize..sp_at[d as usize + 1] as usize]);
            }
        }
        // Phase 2: compute sole-caller flags, parallel inlining shapes, call-graph levels, and DAG wait edges.
        let p: &Package = pk;
        let pkp = p as *const Package;
        let hd = &p.held;
        let call_at = replace(&mut cs.at, Vector::<u32>::new());
        let calls = replace(&mut cs.callee, Vector::<u32>::new());
        let mut refs = Vector::<u32>::new();
        fill(&mut refs, n, 0u32);
        for q in 0..calls.len() {
            refs[calls[q] as usize] += 1;
        }
        let mut sole = Vector::<bool>::new();
        fill(&mut sole, n, false);
        for k in 0..n {
            sole[k] = refs[k] == 1;
        }
        for s in 0..p.syms.len() {
            let sy = p.syms[s];
            if sy.kind == SK_FUNC && sy.def != NONE && (!sy.internal && !sy.pkg_internal && sy.linkage != SL_LOCAL || sy.used) {
                sole[sy.def as usize] = false;
            }
        }
        for d in 0..p.data.len() {
            let dd = p.data[d];
            for q in dd.relocs..dd.relocs + dd.nrelocs {
                let sy = p.syms[p.relocs[q as usize].sym as usize];
                if sy.kind == SK_FUNC && sy.def != NONE {
                    sole[sy.def as usize] = false;
                }
            }
        }
        let mut shape = Vector::<bool>::with_capacity(n);
        shape.resize_default(n);
        let mut always = Vector::<bool>::with_capacity(n);
        always.resize_default(n);
        let mut hint = Vector::<bool>::with_capacity(n);
        hint.resize_default(n);
        let mut ok = Vector::<u8>::with_capacity(n);
        ok.resize_default(n);
        let mut unit = Vector::<u32>::with_capacity(n);
        let mut bunit = Vector::<u32>::with_capacity(n);
        for _ in 0..n {
            unit.push(NONE);
            bunit.push(NONE);
        }
        let mut owner = Vector::<u32>::new();
        fill(&mut owner, held as usize, NONE);
        for s in 0..p.syms.len() {
            let sy = p.syms[s];
            if sy.kind == SK_FUNC && sy.def != NONE && sy.def < held {
                owner[sy.def as usize] = s as u32;
            }
        }
        let mut sx = ShapeCtx {
            p: p,
            bodies: &bodies,
            owner: owner.as_ptr(),
            held: held as usize,
            shape: shape.as_mut_ptr(),
        };
        par::chunks((held as usize + SHAPE_CHUNK - 1) / SHAPE_CHUNK, cf.jobs, shape_chunk, (&mut sx) as *mut ShapeCtx);
        for s in 0..p.syms.len() {
            let sy = p.syms[s];
            if sy.kind == SK_FUNC && sy.def != NONE {
                bunit[sy.def as usize] = sy.unit;
                always[sy.def as usize] = sy.always;
                hint[sy.def as usize] = sy.inline_hint;
                if sy.unit < sealed.len() as u32 && sealed[sy.unit as usize] {
                    unit[sy.def as usize] = sy.unit;
                }
            }
        }
        let mut has_caller = Vector::<bool>::new();
        fill(&mut has_caller, n, false);
        for d in 0..p.data.len() {
            let dd = p.data[d];
            for q in dd.relocs..dd.relocs + dd.nrelocs {
                let sy = p.syms[p.relocs[q as usize].sym as usize];
                if sy.kind == SK_FUNC && sy.def != NONE {
                    has_caller[sy.def as usize] = true;
                }
            }
        }
        for caller in 0..n {
            let cu = unit[caller];
            for q in call_at[caller]..call_at[caller + 1] {
                let callee = calls[q as usize] as usize;
                if callee != caller && (unit[callee] == NONE || unit[callee] == cu) {
                    has_caller[callee] = true;
                }
            }
        }
        let mut pre_insts = Vector::<u32>::with_capacity(n);
        for k in 0..held as usize {
            pre_insts.push(bodies[k].insts.len() as u32);
        }
        for k in held as usize..n {
            let f = hd.flags[k - held as usize];
            shape[k] = (f & HELD_SHAPE) != 0;
            pre_insts.push(hd.pre_insts[k - held as usize]);
            ok[k] = if (f & HELD_OK) != 0 && il::blocks_contiguous(&bodies[k]) {
                il::facts(&bodies[k], cf.inline) | sole[k] as u8 * il::IL_SOLE
            } else {
                0u8
            };
        }
        let mut level = Vector::<u32>::new();
        levels(p, &pre_insts, n, &call_at, &calls, &shape, &mut level);
        let mut top: u32 = 0;
        for i in 0..n {
            top = top.max(level[i]);
        }
        let mut at = Vector::<u32>::new();
        at.resize_default(top as usize + 2);
        for i in 0..n {
            at[level[i] as usize + 1] += 1;
        }
        for l in 0..top as usize + 1 {
            at[l + 1] += at[l];
        }
        let mut order = Vector::<u32>::new();
        order.resize_default(n);
        for i in 0..n {
            order[at[level[i] as usize] as usize] = i as u32;
            at[level[i] as usize] += 1;
        }
        let mut skip_wait = Vector::<bool>::new();
        compute_skip_waits(&bodies, held, &call_at, &calls, &cs.live, &shape, &fx, &wargs, &esc, &mut skip_wait);
        let mut seen = Vector::<u32>::new();
        let mut edges = Vector::<u64>::new();
        let ne = waits(p, &bodies, n, held as usize, &call_at, &calls, &level, &skip_wait, &mut seen, &mut edges, false);
        edges.reserve_exact(ne);
        let _ = waits(p, &bodies, n, held as usize, &call_at, &calls, &level, &skip_wait, &mut seen, &mut edges, true);
        let mut bsym = owner;
        for k in held as usize..n {
            bsym.push(hd.syms[k - held as usize]);
        }
        // Phase 3: run top-down interprocedural facts, duplicate-body dedup, and initialize worker scratch/summaries.
        prop_top_down(p, &mut bodies, held, &bsym);
        let dup = duplicates(
            p,
            &bodies,
            held,
            &bsym,
            &shape,
            &always,
            &sole,
            &has_caller,
            &bunit,
            &unit,
            &level,
            cf.jobs,
        );
        for k in 0..held as usize {
            if dup[k] != NONE {
                edges.push(dup[k] as u64 << 32 | k as u64);
            }
        }
        let mut fin = Vector::<u8>::with_capacity(n);
        for k in 0..n {
            fin.push((k as u32 >= held) as u8);
        }
        let nworkers = cf.jobs.max(1) as usize;
        let mut worker_sc = Vector::<Option<Box<Scratch>>>::with_capacity(nworkers);
        for _ in 0..nworkers {
            worker_sc.push(Option::<Box<Scratch>>::None);
        }
        let mut finals = Vector::<Option<Box<Body>>>::with_capacity(n);
        let mut clones = Vector::<Vector<TierClone>>::with_capacity(n);
        for _ in 0..n {
            finals.push(Option::<Box<Body>>::None);
            clones.push(Vector::<TierClone>::new());
        }
        let mut sums = Vector::<BodySum>::with_capacity(n);
        let mut seed_sums = Vector::<BodySum>::with_capacity(n);
        for k in 0..n {
            if k >= held as usize && k - held as usize < hd.sums.len() {
                let hs = hd.sums[k - held as usize];
                sums.push(hs);
                seed_sums.push(hs);
            } else {
                let bb = &bodies[k];
                let bs = BodySum {
                    fx: fx[k],
                    ret_flags: bb.seed_ret_flags,
                    ret_rel: bb.seed_ret_rel,
                    wargs: wargs[k],
                    esc: esc[k],
                    ret_lo: bb.seed_ret_lo,
                    ret_hi: bb.seed_ret_hi,
                    rel0: 0,
                    rel1: 0,
                };
                sums.push(bs);
                seed_sums.push(bs);
            }
        }
        let pgo_hot = pgo_hot_threshold(&bodies);
        let print = stdlib::get_env("SC_LIR_PRINT").unwrap_or(String::new());
        let report = stdlib::env_is("SC_VEC_REPORT", "1");
        let keep_meta = print.len() != 0 || report || stdlib::getenv("SC_LIR_TEXT") != null || stdlib::getenv(
            "SC_LIR_EVAL",
        ) != null;
        let mut keep_lines = p.debug || keep_meta;
        if !keep_lines {
            for k in 0..bodies.len() {
                if bodies[k].ct {
                    keep_lines = true;
                    break;
                }
            }
        }
        let nsyms = p.syms.len();
        let mut sym_vec = Vector::<u8>::with_capacity(nsyms);
        let mut sym_vfn = Vector::<u8>::with_capacity(nsyms);
        let mut preempt_sym = NONE;
        let mut cancel_sym = NONE;
        for s in 0..nsyms {
            let sy = p.syms[s];
            let mut vs: u8 = lu::VSYM_NONE;
            let mut f: u8 = 0;
            if sy.kind == SK_FUNC {
                let nm = p.spell(sy.name);
                if nm == "__sc_preempt_check" {
                    preempt_sym = s as u32;
                } else if nm == "__sc_cancel_tick" {
                    cancel_sym = s as u32;
                } else if nm.len() >= 15 && nm.contains("Vector__") {
                    if nm.ends_with("__grow_for") {
                        vs = lu::VSYM_GROW_FOR;
                    } else if nm.ends_with("__reserve") || nm.ends_with("__reserve_exact") {
                        vs = lu::VSYM_RESERVE;
                    } else if nm.ends_with("__with_capacity") || nm.ends_with("__with_capacity_in") {
                        vs = lu::VSYM_WITH_CAP;
                    }
                }
                if p.vfloat && sy.def == NONE {
                    f = lu::lane_fn(nm);
                }
            }
            sym_vec.push(vs);
            sym_vfn.push(f);
        }
        return Run {
            edges: edges,
            order: order,
            pk: pkp,
            bodies: UnsafeCell::<Vector<Body>>::new(bodies),
            finals: UnsafeCell::<Vector<Option<Box<Body>>>>::new(finals),
            clones: UnsafeCell::<Vector<Vector<TierClone>>>::new(clones),
            held: held,
            call_at: call_at,
            calls: calls,
            wargs: wargs,
            shape: shape,
            pre_insts: pre_insts,
            unit: unit,
            always: always,
            hint: hint,
            sole: sole,
            has_caller: has_caller,
            bunit: bunit,
            bsym: bsym,
            level: level,
            skip_wait: skip_wait,
            dup: dup,
            ok: UnsafeCell::<Vector<u8>>::new(ok),
            sums: UnsafeCell::<Vector<BodySum>>::new(sums),
            seed_sums: seed_sums,
            fin: UnsafeCell::<Vector<u8>>::new(fin),
            fin_waiters: atm::Atomic::<u32>::new(0u32),
            fin_mu: psync::Mutex::<u32>::new(0),
            fin_cv: psync::Condvar::new(),
            inline: !stdlib::env_is("SC_LIR_INLINE", "0"),
            cf: cf,
            print: print,
            report: report,
            opt_rep: null,
            pools: Pools::new(nworkers),
            worker_sc: UnsafeCell::<Vector<Option<Box<Scratch>>>>::new(worker_sc),
            oc: oc::Cache::off(),
            reused: atm::Atomic::<u32>::new(0),
            unique_bodies: 0,
            verify: stdlib::env_is("SC_OPT_CACHE_VERIFY", "1"),
            tv: tv::enabled(),
            tv_stats: stdlib::env_is("SC_LIR_TV_STATS", "1"),
            tv_proved: UnsafeCell::<u32>::new(0),
            tv_skipped: UnsafeCell::<u32>::new(0),
            tv_timeout: UnsafeCell::<u32>::new(0),
            lines: keep_lines,
            keep_meta: keep_meta,
            pgo_hot: pgo_hot,
            sym_vec: sym_vec,
            sym_vfn: sym_vfn,
            preempt_sym: preempt_sym,
            cancel_sym: cancel_sym,
        };
    }

    /// Free the raw DAG edge list once the scheduler has copied it.
    pub(package) fn drop_edges(self: &mut Self) {
        self.edges = Vector::<u64>::new();
    }

    /// Attach an `--opt-report` sink; disables duplicate-body sharing so each function reports its
    /// own locations without altering compiled bytes.
    pub(package) fn set_opt_report(self: &mut Self, rep: *const optr::Report) {
        self.opt_rep = rep;
        if rep != null {
            self.lines = true;
            self.keep_meta = true;
            for k in 0..self.dup.len() {
                self.dup[k] = NONE;
            }
            let p = unsafe &*self.pk;
            let bodies = self.bodies.get_ref();
            self.shape_why.truncate(0);
            self.shape_why.reserve(self.shape.len());
            for k in 0..self.shape.len() {
                let w: str<'static> = if !self.shape[k] && self.bsym[k] != NONE && k < bodies.len() {
                    il::not_ok_reason(p, self.bsym[k], &bodies[k])
                } else {
                    ""
                };
                self.shape_why.push(w);
            }
        }
    }

    /// Open `.opt_cache` in `dir` keyed by `salt` and all optimizer-relevant `Package` settings.
    pub(package) fn use_cache(self: &mut Self, dir: str, salt: u64) {
        if self.print.len() != 0 || self.report || self.opt_rep != null {
            return;
        }
        let p = unsafe &*self.pk;
        self.lines = p.debug;
        let bodies = self.bodies.get_ref();
        for k in 0..bodies.len() {
            self.lines = self.lines || bodies[k].ct;
        }
        let mut h = ch::Hash128 { a: salt, b: 0x2127599BF4325C37u64 };
        h.w(p.ptr_bytes as u64 | p.vec_regs as u64 << 32);
        h.w(
            p.pic as u64 | p.no_plt as u64 << 1 | p.debug as u64 << 2 | p.omit_fp as u64 << 3 | p.tail as u64 << 4 | p.vfloat as u64 << 5 | p.vround_away as u64 << 6 | p.mul_high as u64 << 7 | p.bswap as u64 << 8 | p.bitrev as u64 << 9 | p.vucmp as u64 << 10 | p.ccmp as u64 << 11 | p.postinc as u64 << 12 | p.hfa_regs as u64 << 13 | p.apairs as u64 << 14 | p.sum_trees as u64 << 15 | p.pairs as u64 << 16 | p.align_loops as u64 << 17 | p.fit_lines as u64 << 18 | p.mask_bits as u64 << 19 | p.lane_insert as u64 << 20 | p.switch_tree as u64 << 21 | p.switch_tables as u64 << 22 | p.cmp_bits as u64 << 23 | p.wide_ivs as u64 << 24 | p.store_pairs as u64 << 25 | p.fill_inline as u64 << 26 | p.sw_prefetch as u64 << 27,
        );
        h.w(
            p.protect as u64 | p.vops as u64 << 8 | p.vec_mulh as u64 << 16 | p.vec_sat as u64 << 24 | p.vec_absd as u64 << 32 | p.vec_reduce as u64 << 40 | p.vminnum as u64 << 48 | p.fmath as u64 << 56,
        );
        h.w(p.vec_accs as u64 | p.vec_sumw as u64 << 32 | p.split as u64 << 48);
        h.w(p.arg_copy as u64 | p.ret_regs as u64 << 32);
        h.w(p.vec_max | self.lines as u64 << 63);
        h.w(
            p.dit as u64 | p.sve_byte as u64 << 8 | p.vec_ld3 as u64 << 16 | p.lane_mem as u64 << 24 | p.vec_temps as u64 << 32,
        );
        h.w(p.vec_homes as u64 | p.vec_homes_call as u64 << 32);
        h.w(p.copy_flags.len() as u64);
        for k in 0..p.copy_flags.len() {
            h.w(p.copy_flags[k]);
        }
        h.w(p.simd_tiers.len() as u64);
        for k in 0..p.simd_tiers.len() {
            p.simd_tiers[k].cpu.hash_into(&mut h);
            h.w(p.simd_tiers[k].cmp_eq as u64);
        }
        h.w(p.ext_sums.len() as u64);
        if p.ext_sums.len() != 0 {
            for s in 0..p.syms.len() {
                if let Some(es) = p.ext_summary(s as u32) {
                    h.w(s as u64 | es.fx as u64 << 32 | es.ret_flags as u64 << 40);
                    h.w(es.esc);
                    h.w(es.wargs);
                    h.w(es.ret_rel);
                    h.w(es.ret_lo as u64);
                    h.w(es.ret_hi as u64);
                    h.w(es.rel0);
                    h.w(es.rel1);
                }
            }
        }
        h.s(p.isa);
        h.s(&p.comp_dir);
        p.cpu.hash_into(&mut h);
        let cf = self.cf;
        h.w(cf.inline.warm as u64 | cf.inline.all as u64 << 32);
        h.w(cf.loops.peel as u64 | cf.loops.partial as u64 << 32);
        h.w(cf.loops.version as u64 | cf.loops.version_checks as u64 << 32);
        h.w(cf.loops.unswitch as u64 | cf.loops.rotate as u64 << 32);
        h.w(cf.loops.vector as u64 | cf.loops.interleave as u64 << 32);
        h.w(cf.loops.fin as u64 | self.inline as u64 << 32);
        h.w(self.pgo_hot);
        // Safety: `self.pk` outlives `Run`; `bodies` is immutable before jobs begin.
        let n = unsafe (*self.bodies.get()).len();
        self.oc = oc::Cache::open(dir, h.key(), p, n);
        let ok = self.ok.get_ref();
        let sums = self.sums.get_ref();
        for k in self.held as usize..n {
            self.oc.set_out(k as u32, out_hash(p, unsafe &(*self.bodies.get())[k], ok[k], sums[k], self.lines));
        }
    }

    pub(package) fn reuse(self: &Self) (u32, u32) {
        return (self.unique_bodies, self.reused.load(atm::MemoryOrder::Relaxed));
    }

    pub(package) const fn cost(self: &Self, j: u32) u64 {
        if j >= self.held || self.dup[j as usize] != NONE {
            return 0;
        }
        return (unsafe (*self.bodies.get())[j as usize].insts.len()) as u64;
    }

    /// Optimize body `j` once all dependencies in `edges` have finished. Safe to invoke concurrently
    /// across disjoint body indices `j`.
    pub(package) fn job(self: &Self, j: u32) {
        self.job_worker(j, 0xFFFFFFFFusize);
    }

    /// Worker-pinned variant of [`job`] using worker `wid`'s dedicated lockless scratch slot.
    pub(package) fn job_worker(self: &Self, j: u32, wid: usize) {
        let r = self;
        if j >= r.held {
            return;
        }
        if r.dup[j as usize] != NONE {
            r.copy_of(j);
            return;
        }
        // Safety: `r.pk` is read-only during jobs; each job `j` has exclusive mutable access to
        // `bodies[j]`, `finals[j]`, `ok[j]`, `sums[j]`, and its pinned `worker_sc[wid]` slot, and
        // reads only finished lower-level callees synchronized via `done`/`await_done`.
        let p = unsafe &*r.pk;
        let base = unsafe (*r.bodies.get()).as_mut_ptr();
        prt::preempt_mask_enter();
        let pb = unsafe &mut *(base + j as usize);
        let mut ins = Vector::<u32>::new();
        let key = if r.oc.on {
            r.key_of(p, j, pb, &mut ins)
        } else {
            0u128
        };
        let mut expect = Option::<Cached>::None;
        if r.oc.on {
            if let Some(c) = r.cached(p, j, key) {
                if !r.verify && !r.tv {
                    r.install(j, c);
                    prt::preempt_mask_exit();
                    r.done(j);
                    return;
                }
                if r.verify {
                    expect = Some(c);
                }
            }
        }
        // Phase 1: cache lookup, scratch checkout, callee summary sync, and bottom-up inlining.
        let rd = oc::Reads::new(base, unsafe (*r.ok.get()).as_ptr(), unsafe (*r.sums.get()).as_ptr(), r.oc.on);
        let pinned = wid < unsafe (*r.worker_sc.get()).len();
        let mut sc = if pinned {
            let slot = unsafe &mut *((*r.worker_sc.get()).as_mut_ptr() + wid);
            switch replace(slot, Option::<Box<Scratch>>::None) {
                Some(s) => s,
                None => Box::new(Scratch { il: il::Inliner::new(), o: Opt::new(), rec: RecScratch::new() }),
            }
        } else {
            r.take()
        };
        let mut wb = replace(pb, Body::empty());
        let b = &mut wb;
        let rep_on = r.opt_rep != null;
        let mut rep_batch = Vector::<optr::Entry>::new();
        let fn_name = if rep_on && r.bsym[j as usize] != NONE {
            p.spell(p.syms[r.bsym[j as usize] as usize].name)
        } else {
            ""
        };
        r.ready(p, j, &mut sc);
        r.await_lower_syms(p, j, b);
        r.load_sums(p, j, b, &rd, &mut sc.o);
        sc.o.estimate(p, b);
        sc.il.trace = rep_on;
        sc.il.shape_why = if rep_on {
            &r.shape_why
        } else {
            null
        };
        sc.il.events.truncate(0);
        let inl_bu = r.cf.inline;
        let c_always = r.bsym[j as usize] != NONE && p.syms[r.bsym[j as usize] as usize].always;
        let acyc1 = sc.o.known_acyclic();
        let inlined = sc.il.run(p, &rd, &r.level, &r.unit, j, r.sole[j as usize], c_always, acyc1, inl_bu, b);
        if rep_on {
            drain_inline(p, fn_name, &mut sc.il.events, &mut rep_batch);
        }
        if inlined {
            r.await_lower_syms(p, j, b);
            r.load_sums(p, j, b, &rd, &mut sc.o);
        }
        let mut tv_before = Option::<Body>::None;
        if r.tv && tv::eligible(b) {
            let mut snap_b = Body::empty();
            b.copy_into(&mut snap_b);
            tv_before = Some(snap_b);
        }
        // Phase 2: main scalar/mem/switch/devirt-inline pipeline, tail-recursion & self-peeling, narrowing, and pair/wide legalization.
        let sw_nb1 = b.blocks.len();
        let lowered = p.switch_tree && sws::lower(b, p.ptr_bytes, p.switch_tables);
        if lowered {
            sync_switch_counts(b, sw_nb1);
        }
        let fwd0 = sc.o.forward_tail_enum(p, b);
        if inlined || lowered || fwd0 {
            sc.o.forget();
        }
        let _ = sc.o.run(p, b, inlined || lowered || fwd0);
        let warm = r.inline && sc.o.has_dcall() && warm_copies(b, &mut sc.il.only);
        if warm {
            r.await_marked(p, j, b, &sc.il.only);
            let acyc2 = sc.o.known_acyclic();
            let more = sc.il.run(p, &rd, &r.level, &r.unit, j, r.sole[j as usize], c_always, acyc2, inl_bu, b);
            if rep_on {
                drain_inline(p, fn_name, &mut sc.il.events, &mut rep_batch);
            }
            sc.il.only.truncate(0);
            if more {
                r.await_lower_syms(p, j, b);
                r.load_sums(p, j, b, &rd, &mut sc.o);
                sc.o.forget();
                let _ = sc.o.run(p, b, true);
                if sc.o.last_post_changed {
                    let _ = sc.o.run(p, b, false);
                }
            }
        }
        if r.inline && sc.o.has_callind() && r.direct_known(p, j, b, &mut sc.il.only, &rd) {
            let known_acyc = sc.o.known_acyclic();
            let more = sc.il.run(p, &rd, &r.level, &r.unit, j, r.sole[j as usize], c_always, known_acyc, inl_bu, b);
            if rep_on {
                drain_inline(p, fn_name, &mut sc.il.events, &mut rep_batch);
            }
            sc.il.only.truncate(0);
            r.await_lower_syms(p, j, b);
            r.load_sums(p, j, b, &rd, &mut sc.o);
            if more {
                sc.o.forget();
                let _ = sc.o.run(p, b, true);
            } else {
                sc.o.forget_insts();
            }
        }
        let mut p2_cfg_dirty = false;
        let sw_nb2 = b.blocks.len();
        if p.switch_tree && sc.o.has_switch_work(p.switch_tables) && sws::lower(b, p.ptr_bytes, p.switch_tables) {
            sync_switch_counts(b, sw_nb2);
            sc.o.forget();
            let _ = sc.o.run_light(p, b, true);
            p2_cfg_dirty = true;
        }
        if sc.o.dead_allocs(p, b) {
            let _ = sc.o.run_dirty(p, b, true, DIRTY_VAL | DIRTY_MEM | DIRTY_SLOT);
        }
        let returned = sc.o.return_slot(p, b);
        if returned {
            let _ = sc.o.run_dirty(p, b, true, DIRTY_VAL | DIRTY_MEM);
        }
        if sc.o.results_in_place(p, b) {
            let _ = sc.o.run_dirty(p, b, false, DIRTY_VAL | DIRTY_MEM | DIRTY_SLOT);
        }
        if sc.o.forward_tail_enum(p, b) {
            let _ = sc.o.run_light(p, b, true);
            p2_cfg_dirty = true;
        }
        if sc.o.tail_self(p, b, j) {
            let _ = sc.o.run_light(p, b, true);
            p2_cfg_dirty = true;
        }
        if r.inline && b.insts.len() as u32 <= il::SELF_PEEL_INIT && sc.o.may_self_call(p, b, j) && sc.il.peel_self(
            p,
            j,
            inl_bu,
            b,
        ) {
            sc.o.forget();
            let _ = sc.o.run_light(p, b, true);
            p2_cfg_dirty = true;
        }
        let bu = r.cf.loops;
        if sc.o.narrow_ints(p, b, bu.vector != 0) {
            let _ = sc.o.run_light(p, b, true);
        }
        if sc.o.split_pairs(p, b) {
            let _ = sc.o.run_light(p, b, true);
        }
        let can_snap = r.can_snap(p, j);
        let vec = p.cpu_of(b).vector;
        let mut wpre = Option::<Body>::None;
        let can_inline_size = il::bounded(b, r.cf.inline) || r.pgo_hot != 0 && il::bounded_pgo(b, r.cf.inline) || r.hint[j as usize] && il::bounded_hint(
            b,
            r.cf.inline,
        );
        if vec != 0 && r.inline && r.shape[j as usize] && can_snap && !b.naked && (can_inline_size || r.always[j as usize]) && sc.o.has_wide(
            b,
            vec,
        ) {
            let mut s = Body::empty();
            b.copy_into(&mut s);
            wpre = Some(s);
        }
        let sw_slots0 = b.slots.len();
        if sc.o.split_wide(p, b) {
            let wd_dirty = ast::pick(b.slots.len() != sw_slots0, DIRTY_VAL | DIRTY_SLOT, DIRTY_VAL);
            let _ = sc.o.run_dirty(p, b, true, wd_dirty);
        }
        if sc.o.promote_places(p, b, false) {
            let _ = sc.o.run_dirty(p, b, true, DIRTY_VAL | DIRTY_SLOT | DIRTY_CFG);
        }
        if bu.vector != 0 && sc.o.unnest(p, b) {
            let _ = sc.o.run_light(p, b, true);
            p2_cfg_dirty = true;
        }
        if bu.vector != 0 && sc.o.merge_heads(p, b) {
            let _ = sc.o.run_light(p, b, true);
            p2_cfg_dirty = true;
        }
        if bu.vector != 0 && sc.o.sink_heads(p, b) {
            let _ = sc.o.run_light(p, b, true);
        }
        if bu.vector != 0 && sc.o.pointer_counts(p, b) {
            let _ = sc.o.run_light(p, b, true);
        }
        if p2_cfg_dirty {
            let _ = sc.o.post_cfg_tail(p, b);
        }
        // Phase 3: loop normalization, iterative loop optimization/vectorization rounds, rotation, and SLP vectorization.
        let bsym = r.bsym[j as usize];
        let bsy_ok = if bsym != NONE {
            let sy = p.syms[bsym as usize];
            let nm = p.spell(sy.name);
            !sy.cold && !sy.rare_callee && !nm.ends_with("__grow_for") && !nm.ends_with("__rehash_to")
        } else {
            false
        };
        let want_tiers = p.simd_tiers.len() != 0 && bu.vector > 1 && !b.naked && !b.cpu.own && b.sig != NONE && (b.pool[b.sig as usize + 1] & SIG_VARIADIC) == 0 && bsy_ok && !has_simd_lv_sym(
            p,
            b,
        ) && !has_entry_pred_run(b) && has_vec_tier(p.cpu_of(b), &p.simd_tiers);
        let snap = r.inline && r.shape[j as usize] && can_snap && bu.vector != 0 && !packed(b);
        let want = snap && (il::bounded(b, r.cf.inline) || r.pgo_hot != 0 && il::bounded_pgo(b, r.cf.inline) || r.hint[j as usize] && il::bounded_hint(
            b,
            r.cf.inline,
        ) || r.always[j as usize]);
        let body_straight = (want || want_tiers) && sc.o.straight(p, b);
        let straight = want && body_straight;
        let mut pre = if want && !body_straight {
            let mut s = replace(&mut sc.o.snap, Body::empty());
            b.copy_into(&mut s);
            Option::<Body>::Some(s)
        } else {
            Option::<Body>::None
        };
        let mut tier_snap = if want_tiers && !body_straight && pre.is_none() {
            let mut ts = Body::empty();
            b.copy_into(&mut ts);
            Option::<Body>::Some(ts)
        } else {
            Option::<Body>::None
        };
        let own_loops = if sc.o.shares(b) {
            let x = r.pools.loops.take().unwrap_or(
                LoopParts {
                    unr: lu::LoopOpt::new(),
                    saved: Vector::<Vector<u32>>::new(),
                    saved_lb: Vector::<u64>::new(),
                },
            );
            Some(sc.o.swap_loops(x))
        } else {
            Option::<LoopParts>::None
        };
        sc.o.unr.wide = false;
        sc.o.unr.narrowed = false;
        sc.o.unr.vec_cand = false;
        sc.o.unr.vec_done = false;
        sc.o.unr.report = r.report || rep_on;
        sc.o.unr.reset_refusals();
        let mut round: u32 = 0;
        let mut no_dup_rounds: u32 = 0;
        let mut exposed_any = false;
        while round < LOOP_ROUNDS && (bu.peel != 0 || bu.partial != 0 || bu.version != 0 || bu.unswitch != 0 || bu.vector != 0 || bu.fin != 0) && sc.o.loop_opts(
            p,
            b,
            bu,
        ) {
            exposed_any = exposed_any || sc.o.unr.exposed;
            if sc.o.unr.no_dup && no_dup_rounds < 3 {
                no_dup_rounds += 1;
            } else {
                round += 1;
            }
        }
        sc.o.defer_div = false;
        if sc.o.deferred {
            sc.o.deferred = false;
            let _ = sc.o.run(p, b, true);
        } else if exposed_any {
            let _ = sc.o.post_loop_cleanup(p, b);
        }
        if exposed_any && r.inline && sc.o.has_dcall() && warm_copies(b, &mut sc.il.only) {
            r.await_marked(p, j, b, &sc.il.only);
            let acyc3 = sc.o.known_acyclic();
            let more = sc.il.run(p, &rd, &r.level, &r.unit, j, r.sole[j as usize], c_always, acyc3, inl_bu, b);
            if rep_on {
                drain_inline(p, fn_name, &mut sc.il.events, &mut rep_batch);
            }
            sc.il.only.truncate(0);
            if more {
                r.await_lower_syms(p, j, b);
                r.load_sums(p, j, b, &rd, &mut sc.o);
                sc.o.forget();
                let _ = sc.o.run(p, b, true);
                if sc.o.last_post_changed {
                    let _ = sc.o.run(p, b, false);
                }
            }
        }
        let rotated = bu.rotate != 0 && sc.o.rotate(p, b, bu.rotate);
        if rotated && bu.fin != 0 {
            let _ = sc.o.loop_opts(
                p,
                b,
                lu::Budgets {
                    peel: 0,
                    partial: 0,
                    version: 0,
                    version_checks: u32::MAX,
                    unswitch: 0,
                    rotate: 0,
                    vector: 0,
                    interleave: 0,
                    fin: bu.fin,
                },
            );
        }
        if sc.o.split_pairs(p, b) {
            let _ = sc.o.run_light(p, b, true);
        }
        let sw_slots1 = b.slots.len();
        if sc.o.unr.wide && sc.o.split_wide(p, b) {
            let wd_dirty = ast::pick(b.slots.len() != sw_slots1, DIRTY_VAL | DIRTY_SLOT, DIRTY_VAL);
            let _ = sc.o.run_dirty(p, b, true, wd_dirty);
        }
        if r.report && sc.o.unr.rejected.len() != 0 {
            r.vec_report(p, &sc.o.unr.rejected);
        }
        if rep_on {
            drain_loops(p, fn_name, &sc.o.unr, &mut rep_batch);
        }
        let base_vec_cand = sc.o.unr.vec_cand;
        if let Some(x) = own_loops {
            r.pools.loops.give(sc.o.swap_loops(x));
        }
        let has_fdiv = (bu.vector != 0 || bu.peel != 0 || bu.partial != 0) && sc.o.has_fdiv_sqrt(b);
        if has_fdiv && schedule_fp_chains(b, p.ptr_bytes) {
            sc.o.forget_insts();
        }
        let mut slp_cand = false;
        if bu.vector != 0 {
            let form = sc.o.slp(p, b);
            slp_cand = sc.o.slp_cand;
            let slped = form.is_some();
            if rep_on && slped {
                record_slp(p, fn_name, b, &mut rep_batch);
            }
            if body_straight {
                if want {
                    pre = form;
                } else if want_tiers && form.is_some() {
                    tier_snap = form;
                } else if let Some(s) = form {
                    recycle(&mut sc, s);
                }
            } else if let Some(s) = form {
                recycle(&mut sc, s);
            }
            if want_tiers && body_straight && !slped && slp_cand && pre.is_none() && tier_snap.is_none() {
                let mut ts = Body::empty();
                b.copy_into(&mut ts);
                tier_snap = Some(ts);
            }
            if slped && bu.partial != 0 && sc.o.unroll_slp_loops(p, b, bu.partial) {
                let _ = sc.o.run_dirty(p, b, true, DIRTY_VAL | DIRTY_CFG);
            }
        }
        if rep_on {
            record_kept_bounds(p, fn_name, b, &mut rep_batch);
            if rep_batch.len() != 0 {
                unsafe (*r.opt_rep).push_batch(&mut rep_batch);
            }
        }
        // Phase 4: post-vector cleanup, late switch/IV/reassoc/FP-chain passes, optional TV check, summary & cache publication.
        let stripped = sc.o.has_assume() && strip_assumes(b);
        if stripped {
            sc.o.forget_insts();
        }
        let placed = sc.o.promote_places(p, b, true);
        let vector = p.cpu_of(b).vector;
        let minmax = vector != 0 && p.vops != 0 && sc.o.has_vec_minmax() && vec_minmaxes(
            b,
            vector,
            p.vec_absd,
            ast::pick(p.vops != VOPS_ALL && vector >= 32, 8u32, 4u32),
        );
        if minmax {
            sc.o.forget_insts();
        }
        let cloned = sc.o.clone_checks(p, b);
        let da = sc.o.dead_allocs(p, b);
        let mut d4: u8 = 0;
        if da {
            d4 |= DIRTY_VAL | DIRTY_MEM | DIRTY_SLOT;
        }
        if placed {
            d4 |= DIRTY_VAL | DIRTY_SLOT | DIRTY_CFG;
        }
        if minmax {
            d4 |= DIRTY_VAL;
        }
        if cloned {
            d4 |= DIRTY_VAL | DIRTY_CFG;
        }
        if d4 != 0 {
            let _ = sc.o.run_dirty(p, b, true, d4);
        }
        if !returned && sc.o.return_slot(p, b) {
            let _ = sc.o.run_dirty(p, b, true, DIRTY_VAL | DIRTY_MEM);
        }
        let sw_nb3 = b.blocks.len();
        let sw_late = p.switch_tree && sc.o.has_switch_work(p.switch_tables) && sws::lower(
            b,
            p.ptr_bytes,
            p.switch_tables,
        );
        let sel_late = sw_late && p.switch_tables && sws::select_ptradd_chains(b, p.ptr_bytes, p.switch_tables);
        if sw_late || sel_late {
            sync_switch_counts(b, sw_nb3);
            sc.o.forget();
            let _ = sc.o.run_dirty(p, b, true, DIRTY_VAL | DIRTY_CFG);
        }
        if p.postinc {
            let _ = sc.o.pointer_ivs(p, b);
        }
        let _ = sc.o.down_counts(p, b);
        let _ = sc.o.wide_ivs(p, b);
        if p.sum_trees {
            sc.o.reassociate(p, b);
        }
        let _ = sc.o.split_exits(p, b);
        if p.postinc {
            let _ = sc.o.hoist_large_offsets(p, b);
        }
        let so = &mut sc.o;
        if b.blocks.len() >= 2 && so.has_br() && ret_edges(b, &mut so.mark, &mut so.edges) {
            so.forget();
        }
        let _ = param_twins(b, p.ptr_bytes);
        if has_fdiv && schedule_fp_chains(b, p.ptr_bytes) {
            sc.o.forget_insts();
        }
        sc.o.estimate(p, b);
        let _ = sc.o.fold_eq_edge_args(b);
        let split_or = sc.o.split_or_br(p, b);
        let sunk_pa = sc.o.sink_cold_ptradds(p, b);
        if split_or || sunk_pa {
            sc.o.estimate(p, b);
        }
        if let Some(tb) = &tv_before {
            let tv_res = tv::validate(tb, b);
            if tv_res.status == tv::TV_PROVED {
                let _ = unsafe atomic::add_u32(r.tv_proved.get(), 1, 0);
            } else if tv_res.status == tv::TV_SKIP {
                let _ = unsafe atomic::add_u32(r.tv_skipped.get(), 1, 0);
            } else if tv_res.status == tv::TV_TIMEOUT {
                let _ = unsafe atomic::add_u32(r.tv_timeout.get(), 1, 0);
            } else {
                let bname = if r.bsym[j as usize] != NONE {
                    p.spell(p.syms[r.bsym[j as usize] as usize].name)
                } else {
                    "<anon>"
                };
                eprint(
                    "lir-tv mismatch in {} (kind={} before={} after={}",
                    bname,
                    tv_res.kind,
                    tv_res.before_ret,
                    tv_res.after_ret,
                );
                for ai in 0..tv_res.arg_lo.len() {
                    eprint(" arg{}={}", ai, tv_res.arg_lo[ai]);
                }
                eprint(")\n");
                panic("lir translation validation failed");
            }
        }
        if r.print.len() != 0 {
            r.print_body(p, j, b);
        }
        if sc.o.has_csum.len() != b.syms.len() {
            r.await_lower_syms(p, j, b);
            r.load_sums(p, j, b, &rd, &mut sc.o);
        }
        let sum = sc.o.compute_summary(p, b, r.bsym[j as usize]);
        if (sum.ret_flags & (RET_NONNULL | RET_BOOL)) != 0 {
            stamp_ret_flags(b, sum.ret_flags);
            if let Some(s) = &mut pre {
                stamp_ret_flags(s, sum.ret_flags);
            }
            if let Some(w) = &mut wpre {
                stamp_ret_flags(w, sum.ret_flags);
            }
        }
        let own_cps = if sc.o.shares(b) {
            Some(replace(&mut sc.o.cps, r.pools.pools.take().unwrap_or(PoolScratch::new())))
        } else {
            Option::<PoolScratch>::None
        };
        b.compact_pool(&mut sc.o.cps);
        let mut tier_clones = Vector::<TierClone>::new();
        if want_tiers && (packed(b) || base_vec_cand || slp_cand) {
            let snap_ptr = switch &tier_snap {
                Some(ts) => ts as *const Body,
                None => switch &pre {
                    Some(ps) => ps as *const Body,
                    None => null,
                },
            };
            if snap_ptr != null {
                r.build_tier_clones(
                    p,
                    j,
                    b,
                    unsafe &*snap_ptr,
                    &mut sc,
                    &rd,
                    bu,
                    inl_bu,
                    c_always,
                    returned,
                    sum.ret_flags,
                    &tv_before,
                    &mut tier_clones,
                );
            }
        }
        if let Some(ts) = tier_snap {
            recycle(&mut sc, ts);
        }
        if wpre.is_some() && vec >= p.vec_max && il::small(b, r.cf.inline) {
            if let Some(w) = replace(&mut wpre, Option::<Body>::None) {
                recycle(&mut sc, w);
            }
        }
        let mut fits = r.inline && r.shape[j as usize] && can_snap;
        let keep = snap && (packed(b) || rotated);
        let mut form = Option::<Body>::None;
        switch pre {
            Some(s) => {
                if keep && wpre.is_none() && (packed(b) || b.insts.len() >= s.insts.len()) {
                    form = Some(s);
                } else {
                    recycle(&mut sc, s);
                }
            },
            None => {
                if keep && packed(b) && wpre.is_none() {
                    assert(!straight, "opt: only the packing makes vectors in a straight body");
                    fits = false;
                }
            },
        }
        if let Some(w) = wpre {
            form = Some(w);
        }
        let check_b = switch &form {
            Some(s) => s,
            None => &*b,
        };
        let pgo_fit = r.pgo_hot != 0 && il::bounded_pgo(check_b, r.cf.inline);
        let hint_fit = r.hint[j as usize] && il::bounded_hint(check_b, r.cf.inline);
        let facts = if fits && il::blocks_contiguous(check_b) && (il::bounded(check_b, r.cf.inline) || pgo_fit || hint_fit || r.always[j as usize] || r.sole[j as usize]) {
            il::facts(check_b, r.cf.inline) | r.sole[j as usize] as u8 * il::IL_SOLE
        } else {
            0u8
        };
        let inlinable = (facts & il::IL_OK) != 0;
        let fslot = unsafe &mut *((*r.finals.get()).as_mut_ptr() + j as usize);
        if let Some(s) = form {
            if inlinable {
                let mut fin = replace(b, s);
                b.compact_pool(&mut sc.o.cps);
                *fslot = Some(Box::new(fin.take_compact()));
                recycle(&mut sc, fin);
            } else {
                recycle(&mut sc, s);
            }
        }
        if r.oc.on && !r.keep_meta {
            strip_post_opt(b, r.lines, inlinable);
            if let Some(f) = fslot {
                strip_post_opt(f.deref_mut(), r.lines, false);
            }
            for q in 0..tier_clones.len() {
                strip_post_opt(&mut tier_clones.index_mut(q).body, r.lines, false);
            }
        }
        if let Some(x) = own_cps {
            r.pools.pools.give(replace(&mut sc.o.cps, x));
        }
        *pb = b.take_compact();
        recycle(&mut sc, wb);
        *unsafe &mut *((*r.clones.get()).as_mut_ptr() + j as usize) = tier_clones;
        unsafe *((*r.ok.get()).as_mut_ptr() + j as usize) = facts;
        unsafe *((*r.sums.get()).as_mut_ptr() + j as usize) = sum;
        if r.oc.on {
            r.record(p, j, key, &ins, &rd, facts, sum, &mut sc.rec);
        }
        sc.shrink_if_large();
        if pinned {
            unsafe *((*r.worker_sc.get()).as_mut_ptr() + wid) = Some(sc);
        } else {
            r.pools.free.give(sc);
        }
        if let Some(c) = expect {
            r.check(p, j, &c, facts, sum);
        }
        prt::preempt_mask_exit();
        r.done(j);
    }

    @always_inline
    fn is_done(self: &Self, c: u32) bool {
        // Safety: `c < bodies.len() == fin.len()`; acquire load pairs with release store in `done`.
        return unsafe atomic::load_u8((*self.fin.get()).as_ptr() + c as usize, 1) != 0;
    }

    fn done(self: &Self, j: u32) {
        // Safety: `j < fin.len()`; release/seq-cst store publishes `bodies[j]`, `finals[j]`, `ok[j]`, `sums[j]`.
        unsafe atomic::store_u8((*self.fin.get()).as_mut_ptr() + j as usize, 1u8, 4);
        if self.fin_waiters.load(atm::MemoryOrder::SeqCst) != 0 {
            let _g = self.fin_mu.lock();
            self.fin_cv.notify_all();
        }
    }

    fn await_done(self: &Self, c: u32) {
        if self.is_done(c) {
            return;
        }
        let fp = unsafe ((*self.fin.get()).as_ptr() + c as usize);
        let _ = self.fin_waiters.fetch_add(1, atm::MemoryOrder::SeqCst);
        let g = self.fin_mu.lock();
        while unsafe atomic::load_u8(fp, 4) == 0 {
            self.fin_cv.wait_masked(&g);
        }
        let _ = self.fin_waiters.fetch_sub(1, atm::MemoryOrder::SeqCst);
    }

    const fn can_snap(self: &Self, p: &Package, j: u32) bool {
        if self.has_caller[j as usize] {
            return true;
        }
        if self.unit[j as usize] != NONE {
            return false;
        }
        let s = self.bsym[j as usize];
        if s != NONE {
            let sy = p.syms[s as usize];
            if sy.internal || sy.linkage == SL_LOCAL {
                return false;
            }
        }
        return true;
    }

    fn key_of(self: &Self, p: &Package, j: u32, b: &Body, ins: &mut Vector<u32>) u128 {
        let mut h = ch::Hash128 { a: (self.oc.cfg >> 64) as u64, b: self.oc.cfg as u64 };
        h.w(
            self.shape[j as usize] as u64 | self.always[j as usize] as u64 << 1 | self.sole[j as usize] as u64 << 2 | self.can_snap(
                p,
                j,
            ) as u64 << 3 | self.hint[j as usize] as u64 << 4,
        );
        ch::body_hash(&mut h, p, b, false, self.lines, ins);
        return h.key();
    }

    fn read_hash(
        self: &Self,
        h: &mut ch::Hash128,
        p: &Package,
        j: u32,
        syms: &Vector<u32>,
        calls: &Vector<u32>,
        reads: &Vector<u32>,
        wait: bool,
    ) {
        h.w(syms.len() as u64);
        for q in 0..syms.len() {
            let x = self.oc.sym(syms[q]);
            h.w((x >> 64) as u64);
            h.w(x as u64);
            h.w((p.syms[syms[q] as usize].unit == self.bunit[j as usize]) as u64);
        }
        h.w(calls.len() as u64);
        for q in 0..calls.len() {
            self.call_read(h, p, j, calls[q]);
        }
        h.w(reads.len() as u64);
        for q in 0..reads.len() {
            self.result_read(h, p, j, reads[q], wait);
        }
    }

    const fn call_read(self: &Self, h: &mut ch::Hash128, p: &Package, j: u32, s: u32) {
        let x = self.oc.sym(s);
        h.w((x >> 64) as u64);
        h.w(x as u64);
        let y = p.syms[s as usize];
        if y.kind != SK_FUNC || y.def == NONE {
            h.w(0);
            return;
        }
        let c = y.def as usize;
        let lower = self.level[c] < self.level[j as usize];
        let skipped = lower && self.skip_wait[c];
        let sealed = self.unit[c] != NONE && self.unit[c] != self.unit[j as usize];
        h.w(1 | lower as u64 << 1 | sealed as u64 << 2 | skipped as u64 << 3);
        if (!lower || skipped) && c < self.seed_sums.len() {
            let ss = self.seed_sums[c];
            h.w(ss.ret_flags as u64 | ss.ret_rel as u64 << 16);
            h.w(ss.ret_lo as u64);
            h.w(ss.ret_hi as u64);
            h.w(ss.rel0);
            h.w(ss.rel1);
            if skipped {
                h.w(ss.fx);
                h.w(ss.wargs);
                h.w(ss.esc);
            }
        }
    }

    fn result_read(self: &Self, h: &mut ch::Hash128, p: &Package, j: u32, s: u32, wait: bool) {
        let y = p.syms[s as usize];
        if y.kind != SK_FUNC || y.def == NONE || self.level[y.def as usize] >= self.level[j as usize] || self.skip_wait[y.def as usize] {
            h.w(0);
            return;
        }
        if wait {
            self.await_done(y.def);
        }
        let o = self.oc.out_of(y.def);
        h.w(1);
        h.w((o >> 64) as u64);
        h.w(o as u64);
    }

    fn cached(self: &Self, p: &Package, j: u32, key: u128) Option<Cached> {
        let (e, place) = switch self.oc.lookup(key) {
            Some(x) => x,
            None => {
                return None;
            },
        };
        let mut syms = Vector::<u32>::with_capacity(e.syms.len());
        for q in 0..e.syms.len() {
            let s = self.oc.sym_of(e.syms[q]);
            if s == NONE {
                return None;
            }
            syms.push(s);
        }
        let mut calls = Vector::<u32>::with_capacity(e.calls.len());
        for q in 0..e.calls.len() {
            let s = self.oc.sym_of(e.calls[q]);
            if s == NONE {
                return None;
            }
            calls.push(s);
        }
        let mut reads = Vector::<u32>::with_capacity(e.reads.len());
        for q in 0..e.reads.len() {
            let s = self.oc.sym_of(e.reads[q]);
            if s == NONE {
                return None;
            }
            reads.push(s);
        }
        let mut h = ch::Hash128 { a: (key >> 64) as u64, b: key as u64 };
        self.read_hash(&mut h, p, j, &syms, &calls, &reads, true);
        if h.key() != (e.da as u128 << 64 | e.db) {
            return None;
        }
        let mut x = e;
        let mut main = replace(&mut x.main, Body::empty());
        if !self.oc.take(&mut main) {
            return None;
        }
        let mut fin = Option::<Box<Body>>::None;
        if let Some(mut f) = x.fin.pop() {
            if !self.oc.take(&mut f) {
                return None;
            }
            fin = Some(Box::new(f));
        }
        let mut clones = Vector::<TierClone>::with_capacity(x.clones.len());
        for q in 0..x.clones.len() {
            let cl = x.clones.index_mut(q);
            let mut cb = replace(&mut cl.body, Body::empty());
            if !self.oc.take(&mut cb) {
                return None;
            }
            clones.push(TierClone { tier: cl.tier, cmp_eq: cl.cmp_eq, body: cb });
        }
        let _ = self.reused.fetch_add(1, atm::MemoryOrder::AcqRel);
        return Some(
            Cached {
                main: main,
                fin: fin,
                clones: clones,
                ok: x.ok,
                sum: x.sum,
                out: x.oa as u128 << 64 | x.ob,
                place: place,
            },
        );
    }

    const fn install(self: &Self, j: u32, c: Cached) {
        let mut x = c;
        // Safety: job `j` exclusively owns index `j` in `bodies`, `finals`, `clones`, `ok`, and `sums` before `done(j)`.
        *unsafe &mut *((*self.bodies.get()).as_mut_ptr() + j as usize) = replace(&mut x.main, Body::empty());
        *unsafe &mut *((*self.finals.get()).as_mut_ptr() + j as usize) = replace(&mut x.fin, Option::<Box<Body>>::None);
        *unsafe &mut *((*self.clones.get()).as_mut_ptr() + j as usize) = replace(
            &mut x.clones,
            Vector::<TierClone>::new(),
        );
        unsafe *((*self.ok.get()).as_mut_ptr() + j as usize) = x.ok;
        unsafe *((*self.sums.get()).as_mut_ptr() + j as usize) = x.sum;
        self.oc.set_out(j, x.out);
        self.oc.keep(j, x.place);
    }

    fn check(self: &Self, p: &Package, j: u32, c: &Cached, ok: u8, sum: BodySum) {
        let mut refs = Vector::<u32>::new();
        let mut a = ch::Hash128 { a: 1, b: 2 };
        let mut b = ch::Hash128 { a: 1, b: 2 };
        ch::body_hash(&mut a, p, unsafe &*((*self.bodies.get()).as_ptr() + j as usize), false, self.lines, &mut refs);
        ch::body_hash(&mut b, p, &c.main, false, self.lines, &mut refs);
        let fa = unsafe &*((*self.finals.get()).as_ptr() + j as usize);
        a.w(fa.is_some() as u64);
        b.w(c.fin.is_some() as u64);
        if let Some(f) = fa {
            ch::body_hash(&mut a, p, f.deref(), false, self.lines, &mut refs);
        }
        if let Some(f) = &c.fin {
            ch::body_hash(&mut b, p, f.deref(), false, self.lines, &mut refs);
        }
        let ca = unsafe &*((*self.clones.get()).as_ptr() + j as usize);
        a.w(ca.len() as u64);
        b.w(c.clones.len() as u64);
        for q in 0..ca.len() {
            let cl = ca.at(q);
            a.w(cl.tier as u64 | cl.cmp_eq as u64 << 8);
            ch::body_hash(&mut a, p, &cl.body, false, self.lines, &mut refs);
        }
        for q in 0..c.clones.len() {
            let cl = c.clones.at(q);
            b.w(cl.tier as u64 | cl.cmp_eq as u64 << 8);
            ch::body_hash(&mut b, p, &cl.body, false, self.lines, &mut refs);
        }
        let same_sum = sum.fx == c.sum.fx && sum.ret_flags == c.sum.ret_flags && sum.ret_rel == c.sum.ret_rel && sum.wargs == c.sum.wargs && sum.esc == c.sum.esc && sum.ret_lo == c.sum.ret_lo && sum.ret_hi == c.sum.ret_hi && sum.rel0 == c.sum.rel0 && sum.rel1 == c.sum.rel1;
        if a.key() != b.key() || ok != c.ok || !same_sum {
            let s = self.bsym[j as usize];
            let name = if s == NONE {
                "?"
            } else {
                p.spell(p.syms[s as usize].name)
            };
            panic(
                format(
                    "optimizer cache: `{}` optimizes otherwise than its entry, whose reads hash the same: a read the entry does not hold (lir::ocache)",
                    name,
                ).as_str(),
            );
        }
    }

    @always_inline
    const fn stamp_first(st: &mut Vector<u32>, id: u32, gen: u32) bool {
        let idx = id as usize;
        if st[idx] == gen {
            return false;
        }
        st[idx] = gen;
        return true;
    }

    fn record(
        self: &Self,
        p: &Package,
        j: u32,
        key: u128,
        ins: &Vector<u32>,
        rd: &oc::Reads,
        ok: u8,
        sum: BodySum,
        rc: &mut RecScratch,
    ) {
        let base = unsafe (*self.bodies.get()).as_mut_ptr();
        let nsyms = p.syms.len();
        let nbodies = self.bsym.len();
        if rc.seen_st.len() < nsyms {
            rc.seen_st.resize_default(nsyms);
        }
        if rc.cseen_st.len() < nsyms {
            rc.cseen_st.resize_default(nsyms);
        }
        if rc.took_st.len() < nbodies {
            rc.took_st.resize_default(nbodies);
        }
        if rc.rseen_st.len() < nbodies {
            rc.rseen_st.resize_default(nbodies);
        }
        rc.stamp = rc.stamp.wrapping_add(1);
        if rc.stamp == 0 {
            rc.stamp = 1;
            rc.seen_st.assign_fill(rc.seen_st.len(), 0);
            rc.cseen_st.assign_fill(rc.cseen_st.len(), 0);
            rc.took_st.assign_fill(rc.took_st.len(), 0);
            rc.rseen_st.assign_fill(rc.rseen_st.len(), 0);
        }
        let gen = rc.stamp;
        rc.syms.truncate_copy(0);
        for q in 0..ins.len() {
            if Run::stamp_first(&mut rc.seen_st, ins[q], gen) {
                rc.syms.push(ins[q]);
            }
        }
        let copies = rd.took();
        for q in 0..copies.len() {
            if !Run::stamp_first(&mut rc.took_st, copies[q], gen) {
                continue;
            }
            let c = rd.body(copies[q]);
            for i in 0..c.syms.len() {
                if Run::stamp_first(&mut rc.seen_st, c.syms[i], gen) {
                    rc.syms.push(c.syms[i]);
                }
            }
        }
        let cls = unsafe &mut *((*self.clones.get()).as_mut_ptr() + j as usize);
        for q in 0..cls.len() {
            let cb = &cls.at(q).body;
            for i in 0..cb.syms.len() {
                if Run::stamp_first(&mut rc.seen_st, cb.syms[i], gen) {
                    rc.syms.push(cb.syms[i]);
                }
            }
        }
        let mut k: usize = 0;
        while k < rc.syms.len() {
            let y = p.syms[rc.syms[k] as usize];
            k += 1;
            if y.kind == SK_FUNC || y.def == NONE || !p.data[y.def as usize].readonly {
                continue;
            }
            let d = p.data[y.def as usize];
            for r in d.relocs..d.relocs + d.nrelocs {
                let t = p.relocs[r as usize].sym;
                if Run::stamp_first(&mut rc.seen_st, t, gen) {
                    rc.syms.push(t);
                }
            }
        }
        let cl = rd.calls();
        rc.calls.truncate_copy(0);
        for q in 0..cl.len() {
            if Run::stamp_first(&mut rc.cseen_st, cl[q], gen) {
                rc.calls.push(cl[q]);
            }
        }
        let rl = rd.read();
        rc.reads.truncate_copy(0);
        for q in 0..rl.len() {
            if !Run::stamp_first(&mut rc.rseen_st, rl[q], gen) {
                continue;
            }
            let s = self.bsym[rl[q] as usize];
            if s == NONE {
                return;
            }
            rc.reads.push(s);
        }
        let mut h = ch::Hash128 { a: (key >> 64) as u64, b: key as u64 };
        self.read_hash(&mut h, p, j, &rc.syms, &rc.calls, &rc.reads, false);
        let main = unsafe &mut *(base + j as usize);
        let out = out_hash_with(p, main, ok, sum, self.lines, &mut rc.hash_refs, &mut rc.sig_buf, &mut rc.sig_map);
        self.oc.set_out(j, out);
        let fin = switch unsafe &mut *((*self.finals.get()).as_mut_ptr() + j as usize) {
            Some(f) => Option::<&mut Body>::Some(f.deref_mut()),
            None => Option::<&mut Body>::None,
        };
        self.oc.put(p, j, key, h.key(), out, ok, sum, &rc.syms, &rc.calls, &rc.reads, main, fin, cls, &mut rc.put);
    }

    const fn ready(self: &Self, p: &Package, j: u32, sc: &mut Box<Scratch>) {
        sc.o.forget();
        sc.o.pkg_sym_vec = self.sym_vec.as_ptr();
        sc.o.pkg_sym_vfn = self.sym_vfn.as_ptr();
        sc.o.pkg_sym_n = self.sym_vec.len();
        sc.o.pkg_preempt_sym = self.preempt_sym;
        sc.o.pkg_cancel_sym = self.cancel_sym;
        sc.o.has_csum.truncate(0);
        sc.o.csums.truncate(0);
        sc.o.shared = &self.pools;
        sc.o.pslots = true;
        sc.o.unit = self.bunit[j as usize];
        sc.o.defer_div = self.cf.loops.vector != 0 && p.cpu.vector != 0;
        sc.o.deferred = false;
        sc.il.pgo_hot = self.pgo_hot;
        sc.il.skip_wait = &self.skip_wait;
    }

    fn await_lower_syms(self: &Self, p: &Package, j: u32, b: &Body) {
        let lj = self.level[j as usize];
        for ls in 0..b.syms.len() {
            let sy = p.syms[b.syms[ls] as usize];
            if sy.kind == SK_FUNC && sy.def != NONE && !self.skip_wait[sy.def as usize] && self.level[sy.def as usize] < lj {
                self.await_done(sy.def);
            }
        }
    }

    fn load_sums(self: &Self, p: &Package, j: u32, b: &mut Body, rd: &oc::Reads, o: &mut Opt) {
        let n = b.syms.len();
        o.has_csum.truncate(0);
        o.csums.truncate(0);
        o.has_csum.reserve(n);
        o.csums.reserve(n);
        let lj = self.level[j as usize];
        let zero = BodySum { fx: 0, ret_flags: 0, ret_rel: 0, wargs: 0, esc: 0, ret_lo: 0, ret_hi: 0, rel0: 0, rel1: 0 };
        for ls in 0..n {
            let s = b.syms[ls];
            let sy = p.syms[s as usize];
            if sy.kind == SK_FUNC && sy.def == NONE {
                if let Some(es) = p.ext_summary(s) {
                    o.has_csum.push(true);
                    o.csums.push(es);
                    continue;
                }
            }
            if sy.kind == SK_FUNC && sy.def != NONE {
                rd.call(s);
                if self.level[sy.def as usize] < lj {
                    o.has_csum.push(true);
                    if self.skip_wait[sy.def as usize] {
                        o.csums.push(self.seed_sums[sy.def as usize]);
                    } else {
                        o.csums.push(rd.summary(sy.def));
                    }
                    continue;
                }
                let ss = self.seed_sums[sy.def as usize];
                if ss.ret_flags != 0 || ss.ret_rel != 0 {
                    o.has_csum.push(true);
                    o.csums.push(ss);
                    continue;
                }
            }
            o.has_csum.push(false);
            o.csums.push(zero);
        }
        stamp_call_flags(b, &o.has_csum, &o.csums);
    }

    const fn marked_callee(self: &Self, p: &Package, j: u32, b: &Body, only: &Vector<bool>, i: usize) u32 {
        let c = if only[i] {
            call_target(p, b, b.insts[i])
        } else {
            NONE
        };
        return ast::pick(c == NONE || self.level[c as usize] >= self.level[j as usize], NONE, c);
    }

    fn await_marked(self: &Self, p: &Package, j: u32, b: &Body, only: &Vector<bool>) {
        for i in 0..only.len() {
            let c = self.marked_callee(p, j, b, only, i);
            if c != NONE && !self.skip_wait[c as usize] {
                self.await_done(c);
            }
        }
    }

    fn vec_report(self: &Self, p: &Package, rs: &Vector<(Loc, String)>) {
        for k in 0..rs.len() {
            let l = rs[k].0;
            let file = if l.file < p.files.len() as u32 {
                p.spell(p.files[l.file as usize])
            } else {
                "?"
            };
            eprint("{}:{}:{}: not vectorized: {}\n", file, l.line, l.col, rs[k].1.as_str());
        }
    }

    fn print_body(self: &Self, p: &Package, j: u32, b: &Body) {
        for s in 0..p.syms.len() {
            let name = p.spell(p.syms[s].name);
            if p.syms[s].kind == SK_FUNC && p.syms[s].def == j && name.contains(&self.print) {
                let mut out = String::new();
                lp::print_body(p, name, b, &mut out);
                eprint("; body {}\n{}", j, out.as_str());
            }
        }
    }

    fn take(self: &Self) Box<Scratch> {
        switch self.pools.free.take() {
            Some(sc) => {
                return sc;
            },
            None => {},
        }
        return Box::new(Scratch { il: il::Inliner::new(), o: Opt::new(), rec: RecScratch::new() });
    }

    fn copy_of(self: &Self, j: u32) {
        let d = self.dup[j as usize] as usize;
        // Safety: `edges` guarantees duplicate representative `d` finished before `j` starts; `j` exclusively owns slot `j`.
        let base = unsafe (*self.bodies.get()).as_mut_ptr();
        let bj = unsafe &mut *(base + j as usize);
        *bj = (unsafe &*(base + d)).compact();
        let ok = unsafe (*self.ok.get()).as_mut_ptr();
        unsafe *(ok + j as usize) = unsafe *(ok + d);
        let sums = unsafe (*self.sums.get()).as_mut_ptr();
        unsafe *(sums + j as usize) = unsafe *(sums + d);
        if self.oc.on {
            self.oc.set_out(j, self.oc.out_of(d as u32));
        }
        let fp = unsafe (*self.finals.get()).as_mut_ptr();
        if let Some(f) = unsafe &*(fp + d) {
            let fj = unsafe &mut *(fp + j as usize);
            *fj = Some(Box::new(f.compact()));
        }
        let cp = unsafe (*self.clones.get()).as_mut_ptr();
        let src_c = unsafe &*(cp + d);
        if src_c.len() != 0 {
            let mut dst_c = Vector::<TierClone>::with_capacity(src_c.len());
            for q in 0..src_c.len() {
                let cl = src_c.at(q);
                dst_c.push(TierClone { tier: cl.tier, cmp_eq: cl.cmp_eq, body: cl.body.compact() });
            }
            *unsafe &mut *(cp + j as usize) = dst_c;
        }
        self.done(j);
    }

    /// Move final optimized bodies back into `pk`, run post-inlining DAE/const-slot/zero-fill
    /// passes, mark `Sym.rare_callee`, and retain held `.opt_cache` entries (caller commits via [`take_oc`]).
    pub(package) fn finish(self: &mut Self, pk: &mut Package) {
        let mut sc = {
            let ws = self.worker_sc.get_mut();
            if ws.len() > 0 && ws[0].is_some() {
                replace(ws.index_mut(0), Option::<Box<Scratch>>::None).unwrap()
            } else {
                self.take()
            }
        };
        {
            let finals = self.finals.get_mut();
            let bodies = self.bodies.get_mut();
            for j in 0..finals.len() {
                let f = replace(finals.index_mut(j), Option::<Box<Body>>::None);
                if f.is_some() {
                    let mut bx = f.unwrap();
                    let pre = replace(bodies.index_mut(j), bx.replace(Body::empty()));
                    bx.set(pre);
                    finals.set(j, Some(bx));
                }
            }
            pk.bodies = replace(bodies, Vector::<Body>::new());
        }
        let sums = self.sums.get_ref();
        for s in 0..pk.syms.len() {
            let y = pk.syms[s];
            if y.kind == SK_FUNC && y.def != NONE && y.def < self.held {
                let sm = sums[y.def as usize];
                pk.syms.index_mut(s).fx = sm.fx;
                pk.syms.index_mut(s).wargs = sm.wargs;
                pk.syms.index_mut(s).esc = sm.esc;
            }
        }
        for k in 0..self.held as usize {
            self.wargs[k] = sums[k].wargs;
        }
        let mut uniq: u32 = 0;
        for j in 0..self.held as usize {
            uniq += (self.dup[j] == NONE) as u32;
        }
        self.unique_bodies = uniq;
        self.edges = Vector::<u64>::new();
        self.order = Vector::<u32>::new();
        self.fin = UnsafeCell::<Vector<u8>>::new(Vector::<u8>::new());
        self.shape_why = Vector::<str<'static>>::new();
        self.skip_wait = Vector::<bool>::new();
        self.dup = Vector::<u32>::new();
        self.unit = Vector::<u32>::new();
        self.bunit = Vector::<u32>::new();
        self.level = Vector::<u32>::new();
        self.always = Vector::<bool>::new();
        self.hint = Vector::<bool>::new();
        self.sole = Vector::<bool>::new();
        self.has_caller = Vector::<bool>::new();
        self.seed_sums = Vector::<BodySum>::new();
        self.sym_vec = Vector::<u8>::new();
        self.sym_vfn = Vector::<u8>::new();
        self.worker_sc = UnsafeCell::<Vector<Option<Box<Scratch>>>>::new(Vector::<Option<Box<Scratch>>>::new());
        self.pools = Pools::new(0);
        if self.tv && self.tv_stats {
            let pv = unsafe atomic::load_u32(self.tv_proved.get(), 0);
            let sk = unsafe atomic::load_u32(self.tv_skipped.get(), 0);
            let to = unsafe atomic::load_u32(self.tv_timeout.get(), 0);
            eprint("lir-tv: proved={} skipped={} timeout={}\n", pv, sk, to);
        }
        if self.oc.on {
            for k in self.held as usize..pk.bodies.len() {
                self.oc.keep_key(k as u32, pk.held.keys[k - self.held as usize]);
            }
        }
        sc.o.has_csum.truncate(0);
        sc.o.csums.truncate(0);
        let post_held = self.materialize_tiers(pk, &mut sc.o);
        let finals = self.finals.get_mut();
        let owner = pk.body_owners();
        eval_const_loops_jobs_with_owners(pk, finals, &mut sc.o, self.cf.jobs, &owner);
        const_slots_with_owners(pk, finals, self.cf.jobs, &owner);
        fold_string_builders_jobs_with_owners(pk, finals, &mut sc.o, self.cf.jobs, &owner);
        fold_print_bufs_jobs_with_owners(pk, finals, &mut sc.o, self.cf.jobs, &owner);
        symbol_tables_with_owners(pk, finals, &owner);
        zero_fill_bodies_with_owners(pk, finals, &mut sc.o, self.cf.jobs, &owner);
        direct_calls_jobs(pk, self.cf.jobs);
        dedup_dispatch(pk, finals, post_held, &mut sc.o);
        let mut dae_touched = Vector::<u32>::new();
        let mut dae_pass = Vector::<u32>::new();
        for _ in 0..4 {
            dae_pass.truncate(0);
            dead_args_jobs_with_owners(pk, finals, post_held as usize, &mut dae_pass, self.cf.jobs, &owner);
            if dae_pass.len() == 0 {
                break;
            }
            dae_touched.extend_copy(&dae_pass);
        }
        if dae_touched.len() != 0 {
            let mut seen_m = Vector::<bool>::new();
            let mut seen_f = Vector::<bool>::new();
            seen_m.resize_default(pk.bodies.len());
            seen_f.resize_default(finals.len());
            let mut todo = Vector::<u32>::with_capacity(dae_touched.len() * 2);
            for q in 0..dae_touched.len() {
                let tag = dae_touched[q];
                let k = (tag & 0x7FFFFFFFu32) as usize;
                if k < pk.bodies.len() && !seen_m[k] {
                    seen_m[k] = true;
                    todo.push(k as u32);
                }
                if (tag & 0x80000000u32) != 0 && k < finals.len() && !seen_f[k] && finals[k].is_some() {
                    seen_f[k] = true;
                    todo.push(k as u32 | 0x80000000u32);
                }
            }
            if todo.len() <= 16 || self.cf.jobs <= 1 {
                for qi in 0..todo.len() {
                    let item = todo[qi];
                    let k = (item & 0x7FFFFFFFu32) as usize;
                    if (item & 0x80000000u32) == 0 {
                        let mut body = replace(pk.bodies.index_mut(k), Body::empty());
                        sc.o.renumber(pk, &mut body);
                        *pk.bodies.index_mut(k) = body;
                    } else if let Some(fb) = finals.index_mut(k) {
                        sc.o.renumber(pk, fb.deref_mut());
                    }
                }
            } else {
                let nc = (todo.len() + DAE_RENUM_CHUNK - 1) / DAE_RENUM_CHUNK;
                let mut rcx = DaeRenumCtx {
                    pk: pk,
                    bodies: pk.bodies.as_mut_ptr(),
                    finals: finals.as_mut_ptr(),
                    todo: &todo,
                    ntodo: todo.len(),
                };
                par::chunks(nc, self.cf.jobs, dae_renum_chunk, &mut rcx);
            }
        }
        for s in 0..pk.syms.len() {
            let y = pk.syms[s];
            if y.kind == SK_FUNC && y.def != NONE && y.def < post_held {
                self.wargs[y.def as usize] = y.wargs;
            }
        }
        mark_rare_callees(pk, post_held, self.cf.jobs);
    }

    /// Move the active `.opt_cache` handle out of `Run` so `commit()` can run asynchronously
    /// after `lhold::records` finishes reading `entry_of` / `main_unchanged`.
    pub(package) fn take_oc(self: &mut Self) Option<Box<oc::Cache>> {
        if !self.oc.on {
            return None;
        }
        return Some(Box::new(replace(&mut self.oc, oc::Cache::off())));
    }

    fn build_tier_clones(
        self: &Self,
        p: &Package,
        j: u32,
        base_b: &Body,
        snap: &Body,
        sc: &mut Box<Scratch>,
        rd: &oc::Reads,
        bu: lu::Budgets,
        inl_bu: il::Budget,
        c_always: bool,
        returned: bool,
        ret_flags: u16,
        tv_before: &Option<Body>,
        out: &mut Vector<TierClone>,
    ) {
        let base_cpu = p.cpu_of(base_b);
        let sym = self.bsym[j as usize];
        let mut prev_cpu = base_cpu;
        let mut tried_cpu = base_cpu;
        let mut prev_idx: usize = NONE as usize;
        for k in 0..p.simd_tiers.len() {
            let tier = p.simd_tiers[k];
            if !tier.cmp_eq && tried_cpu.within(tier.cpu) && !tier_adds_vec(tried_cpu, tier.cpu) {
                continue;
            }
            if tier.cmp_eq && !tier_adds_vec(base_cpu, tier.cpu) {
                continue;
            }
            if !tier.cmp_eq {
                tried_cpu = tier.cpu;
            }
            let mut cb = Body::empty();
            snap.copy_into(&mut cb);
            cb.cpu = tier.cpu;
            cb.cpu.own = true;
            sc.o.forget();
            sc.o.defer_div = false;
            sc.o.has_csum.truncate(0);
            self.await_lower_syms(p, j, &cb);
            self.load_sums(p, j, &mut cb, rd, &mut sc.o);
            sc.o.estimate(p, &mut cb);
            if !base_cpu.fma && tier.cpu.fma && ((p.fmath | cb.fmath) & FM_CONTRACT) != 0 {
                let _ = sc.o.run(p, &mut cb, false);
            }
            let own_loops = if sc.o.shares(&cb) {
                let x = self.pools.loops.take().unwrap_or(
                    LoopParts {
                        unr: lu::LoopOpt::new(),
                        saved: Vector::<Vector<u32>>::new(),
                        saved_lb: Vector::<u64>::new(),
                    },
                );
                Some(sc.o.swap_loops(x))
            } else {
                Option::<LoopParts>::None
            };
            sc.o.unr.wide = false;
            sc.o.unr.narrowed = false;
            sc.o.unr.vec_cand = false;
            sc.o.unr.vec_done = false;
            sc.o.unr.report = false;
            sc.o.unr.reset_refusals();
            let mut round: u32 = 0;
            let mut no_dup_rounds: u32 = 0;
            let mut exposed_any = false;
            while round < LOOP_ROUNDS && (bu.peel != 0 || bu.partial != 0 || bu.version != 0 || bu.unswitch != 0 || bu.vector != 0 || bu.fin != 0) && sc.o.loop_opts(
                p,
                &mut cb,
                bu,
            ) {
                exposed_any = exposed_any || sc.o.unr.exposed;
                if sc.o.unr.no_dup && no_dup_rounds < 3 {
                    no_dup_rounds += 1;
                } else {
                    round += 1;
                }
            }
            if exposed_any {
                let _ = sc.o.post_loop_cleanup(p, &mut cb);
            }
            if exposed_any && self.inline && warm_copies(&cb, &mut sc.il.only) {
                self.await_marked(p, j, &cb, &sc.il.only);
                let acyc = sc.o.known_acyclic();
                let more = sc.il.run(
                    p,
                    rd,
                    &self.level,
                    &self.unit,
                    j,
                    self.sole[j as usize],
                    c_always,
                    acyc,
                    inl_bu,
                    &mut cb,
                );
                sc.il.only.truncate(0);
                if more {
                    self.await_lower_syms(p, j, &cb);
                    self.load_sums(p, j, &mut cb, rd, &mut sc.o);
                    sc.o.forget();
                    let _ = sc.o.run(p, &mut cb, true);
                    let _ = sc.o.run(p, &mut cb, false);
                }
            }
            let loop_vec = sc.o.unr.vec_done;
            let rotated = bu.rotate != 0 && sc.o.rotate(p, &mut cb, bu.rotate);
            if rotated && bu.fin != 0 {
                let _ = sc.o.loop_opts(
                    p,
                    &mut cb,
                    lu::Budgets {
                        peel: 0,
                        partial: 0,
                        version: 0,
                        version_checks: u32::MAX,
                        unswitch: 0,
                        rotate: 0,
                        vector: 0,
                        interleave: 0,
                        fin: bu.fin,
                    },
                );
            }
            if sc.o.split_pairs(p, &mut cb) {
                let _ = sc.o.run(p, &mut cb, true);
            }
            if sc.o.unr.wide && sc.o.split_wide(p, &mut cb) {
                let _ = sc.o.run(p, &mut cb, true);
            }
            if let Some(x) = own_loops {
                self.pools.loops.give(sc.o.swap_loops(x));
            }
            let has_fdiv = (bu.vector != 0 || bu.peel != 0 || bu.partial != 0) && sc.o.has_fdiv_sqrt(&cb);
            if has_fdiv && schedule_fp_chains(&mut cb, p.ptr_bytes) {
                sc.o.forget();
            }
            if bu.vector != 0 {
                let form = sc.o.slp(p, &mut cb);
                let slped = form.is_some();
                if let Some(s) = form {
                    recycle(sc, s);
                }
                if slped && bu.partial != 0 && sc.o.unroll_slp_loops(p, &mut cb, bu.partial) {
                    let _ = sc.o.run(p, &mut cb, true);
                }
            }
            if strip_assumes(&mut cb) {
                sc.o.forget();
            }
            let placed = sc.o.promote_places(p, &mut cb, true);
            let vector = p.cpu_of(&cb).vector;
            let minmax = vector != 0 && p.vops != 0 && vec_minmaxes(
                &mut cb,
                vector,
                p.vec_absd,
                ast::pick(p.vops != VOPS_ALL && vector >= 32, 8u32, 4u32),
            );
            if minmax {
                sc.o.forget();
            }
            let cloned = sc.o.clone_checks(p, &mut cb);
            if sc.o.dead_allocs(p, &mut cb) || placed || minmax || cloned {
                let _ = sc.o.run(p, &mut cb, true);
            }
            if !returned && sc.o.return_slot(p, &mut cb) {
                let _ = sc.o.run(p, &mut cb, true);
            }
            let sw_nb3 = cb.blocks.len();
            let sw_late = p.switch_tree && sws::lower(&mut cb, p.ptr_bytes, p.switch_tables);
            let sel_late = p.switch_tree && p.switch_tables && sws::select_ptradd_chains(
                &mut cb,
                p.ptr_bytes,
                p.switch_tables,
            );
            if sw_late || sel_late {
                sync_switch_counts(&mut cb, sw_nb3);
                sc.o.forget();
                let _ = sc.o.run(p, &mut cb, true);
            }
            if p.postinc {
                let _ = sc.o.pointer_ivs(p, &mut cb);
            }
            let _ = sc.o.down_counts(p, &mut cb);
            let _ = sc.o.wide_ivs(p, &mut cb);
            if p.sum_trees {
                sc.o.reassociate(p, &mut cb);
            }
            let _ = sc.o.split_exits(p, &mut cb);
            if p.postinc {
                let _ = sc.o.hoist_large_offsets(p, &mut cb);
            }
            let so = &mut sc.o;
            if ret_edges(&mut cb, &mut so.mark, &mut so.edges) {
                so.forget();
            }
            let _ = param_twins(&mut cb, p.ptr_bytes);
            if has_fdiv && schedule_fp_chains(&mut cb, p.ptr_bytes) {
                sc.o.forget();
            }
            sc.o.estimate(p, &mut cb);
            let _ = sc.o.fold_eq_edge_args(&mut cb);
            let split_or = sc.o.split_or_br(p, &mut cb);
            let sunk_pa = sc.o.sink_cold_ptradds(p, &mut cb);
            if split_or || sunk_pa {
                sc.o.estimate(p, &mut cb);
            }
            if let Some(tb) = tv_before {
                let tv_res = tv::validate(tb, &cb);
                if tv_res.status == tv::TV_PROVED {
                    let _ = unsafe atomic::add_u32(self.tv_proved.get(), 1, 0);
                } else if tv_res.status == tv::TV_SKIP {
                    let _ = unsafe atomic::add_u32(self.tv_skipped.get(), 1, 0);
                } else if tv_res.status == tv::TV_TIMEOUT {
                    let _ = unsafe atomic::add_u32(self.tv_timeout.get(), 1, 0);
                } else {
                    panic("lir translation validation failed on tier clone");
                }
            }
            if (ret_flags & (RET_NONNULL | RET_BOOL)) != 0 {
                stamp_ret_flags(&mut cb, ret_flags);
            }
            cb.compact_pool(&mut sc.o.cps);
            let cmp_ref = if tier.cmp_eq || prev_idx == NONE as usize {
                base_b
            } else {
                &out.at(prev_idx).body
            };
            let cmp_cpu = if tier.cmp_eq || prev_idx == NONE as usize {
                base_cpu
            } else {
                prev_cpu
            };
            let same_body = same_body_dispatch(&cb, cmp_ref, sym, sym);
            let vec_diff = vec_codegen_differs(&cb, cmp_cpu, tier.cpu);
            let useful = if same_body {
                vec_diff
            } else if loop_vec {
                packed(&cb) || vec_diff
            } else {
                slp_tier_worth(cmp_ref, &cb, cmp_cpu)
            };
            if useful {
                out.push(TierClone { tier: (k + 1) as u8, cmp_eq: tier.cmp_eq, body: cb.take_compact() });
                if !tier.cmp_eq {
                    prev_cpu = tier.cpu;
                    prev_idx = out.len() - 1;
                }
            } else {
                recycle(sc, cb);
            }
        }
    }

    fn materialize_tiers(self: &mut Self, pk: &mut Package, o: &mut Opt) u32 {
        let old_held = self.held;
        let mut any = false;
        let clones_all = self.clones.get_mut();
        for j in 0..old_held as usize {
            if clones_all.at(j).len() != 0 {
                any = true;
                break;
            }
        }
        if !any {
            return old_held;
        }
        let lv_sym = pk.symbol("__sc_simd_lv", SK_DATA);
        if pk.syms[lv_sym as usize].def == NONE {
            pk.syms.index_mut(lv_sym as usize).linkage = SL_GLOBAL;
            pk.syms.index_mut(lv_sym as usize).ext = true;
        }
        let mut made = Vector::<Body>::new();
        let mut made_sym = Vector::<u32>::new();
        let mut made_wargs = Vector::<u64>::new();
        let finals = self.finals.get_mut();
        let ok_arr = self.ok.get_ref();
        for j in 0..old_held as usize {
            let cls = replace(clones_all.index_mut(j), Vector::<TierClone>::new());
            if cls.len() == 0 {
                continue;
            }
            let orig_sym = self.bsym[j];
            if orig_sym == NONE || pk.syms[orig_sym as usize].def != j as u32 {
                continue;
            }
            let orig = pk.syms[orig_sym as usize];
            if pk.bodies[j].naked || pk.bodies[j].sig == NONE || pk.bodies[j].blocks.len() == 0 || (pk.bodies[j].pool[pk.bodies[j].sig as usize + 1] & SIG_VARIADIC) != 0 || has_simd_lv_sym(
                pk,
                &pk.bodies[j],
            ) || has_entry_pred_run(&pk.bodies[j]) {
                continue;
            }
            let sig = pk.bodies[j].sig as usize;
            let nops = pk.bodies[j].pool[sig] + ((pk.bodies[j].pool[sig + 2] & AGG) != 0) as u32;
            if pk.bodies[j].blocks[0].param_len as u32 != nops {
                continue;
            }
            if (ok_arr[j] & il::IL_OK) != 0 && finals[j].is_none() {
                let mut fb = Body::empty();
                pk.bodies[j].copy_into(&mut fb);
                finals.set(j, Some(Box::new(fb)));
            }
            let base_nm = String::from_str(pk.spell(orig.name));
            let mut tier_refs = Vector::<(u8, bool, u32)>::with_capacity(cls.len());
            let mut cls_mut = cls;
            for q in 0..cls_mut.len() {
                let cl = cls_mut.index_mut(q);
                let cname = format("{}.__vl{}", base_nm.as_str(), cl.tier);
                let csym = pk.symbol(&cname, SK_FUNC);
                if pk.syms[csym as usize].def != NONE {
                    continue;
                }
                let cy = pk.syms.index_mut(csym as usize);
                cy.linkage = SL_LOCAL;
                cy.own = orig.own;
                cy.internal = true;
                cy.synth = true;
                cy.unit = orig.unit;
                cy.pkg_internal = orig.pkg_internal;
                cy.used = orig.used;
                cy.no_retain = orig.no_retain || orig.used;
                cy.cold = orig.cold || orig.rare_callee || base_nm.as_str().ends_with("__grow_for") || base_nm.as_str().ends_with(
                    "__rehash_to",
                );
                cy.no_pm = orig.no_pm || base_nm.as_str() == "main";
                cy.sect = orig.sect;
                cy.fx = orig.fx;
                cy.wargs = orig.wargs;
                cy.esc = orig.esc;
                let mut cbody = replace(&mut cl.body, Body::empty());
                retarget_self_calls(&mut cbody, orig_sym, csym);
                made.push(cbody);
                made_sym.push(csym);
                made_wargs.push(orig.wargs);
                tier_refs.push((cl.tier, cl.cmp_eq, csym));
            }
            if tier_refs.len() != 0 {
                // Reverse to highest-tier-first order for `__sc_simd_lv` dispatch chain.
                let mut hi_first = Vector::<(u8, bool, u32)>::with_capacity(tier_refs.len());
                let mut qi = tier_refs.len();
                while qi > 0 {
                    qi -= 1;
                    hi_first.push(tier_refs[qi]);
                }
                let mut b_tmp = replace(pk.bodies.index_mut(j), Body::empty());
                wrap_dispatch(pk, &mut b_tmp, lv_sym, &hi_first, o);
                *pk.bodies.index_mut(j) = b_tmp;
            }
        }
        let k0 = made.len() as u32;
        if k0 == 0 {
            return old_held;
        }
        let n = pk.bodies.len();
        if pk.held.body != NONE {
            for s in 0..pk.syms.len() {
                let y = pk.syms.index_mut(s);
                if y.kind == SK_FUNC && y.def != NONE && y.def >= pk.held.body {
                    y.def += k0;
                }
            }
            pk.held.body += k0;
        }
        for i in 0..self.calls.len() {
            if self.calls[i] >= old_held {
                self.calls[i] += k0;
            }
        }
        let mut hb = Vector::<Body>::with_capacity(n - old_held as usize);
        while pk.bodies.len() > old_held as usize {
            hb.push(pk.bodies.pop().unwrap());
        }
        pk.bodies.reserve_exact(made.len());
        for q in 0..made.len() {
            pk.syms.index_mut(made_sym[q] as usize).def = pk.bodies.len() as u32;
            pk.bodies.push(made.index_mut(q).take_compact());
        }
        while let Some(b) = hb.pop() {
            pk.bodies.push(b);
        }
        let mut hf = Vector::<Option<Box<Body>>>::with_capacity(finals.len() - old_held as usize);
        while finals.len() > old_held as usize {
            hf.push(finals.pop().unwrap());
        }
        for _ in 0..k0 {
            finals.push(Option::<Box<Body>>::None);
        }
        while let Some(f) = hf.pop() {
            finals.push(f);
        }
        let mut hw = Vector::<u64>::with_capacity(self.wargs.len() - old_held as usize);
        while self.wargs.len() > old_held as usize {
            hw.push(self.wargs.pop().unwrap());
        }
        for q in 0..made_wargs.len() {
            self.wargs.push(made_wargs[q]);
        }
        while let Some(w) = hw.pop() {
            self.wargs.push(w);
        }
        return old_held + k0;
    }

    /// Read-only view of pre-final inlinable bodies (`finals`) still referenced by `lhold::record`
    /// after [`finish`] swaps final bodies into `Package.bodies`.
    pub(package) const fn finals_ref(self: &Self) &Vector<Option<Box<Body>>> {
        return self.finals.get_ref();
    }

    /// After [`finish`], move out body `k`'s caller-inlinable form (`(body, borrowed_from_pk)`).
    /// When `borrowed_from_pk` is true, caller must restore the body to `pk.bodies[k]`.
    pub(package) fn take_inlined(self: &mut Self, pk: &mut Package, k: u32) (Body, bool) {
        let f = replace(self.finals.get_mut().index_mut(k as usize), Option::<Box<Body>>::None);
        if f.is_some() {
            let mut bx = f.unwrap();
            return (bx.replace(Body::empty()), false);
        }
        let b = replace(pk.bodies.index_mut(k as usize), Body::empty());
        assert(b.lines.len() != 0, "hold: a body taken twice");
        return (b, true);
    }

    pub(package) const fn copies(self: &Self) usize {
        let mut n: usize = 0;
        for k in 0..self.dup.len() {
            n += (self.dup[k] != NONE) as usize;
        }
        return n;
    }

    pub(package) const fn shape_of(self: &Self, k: u32) bool {
        return self.shape[k as usize];
    }

    pub(package) const fn pre_insts_of(self: &Self, k: u32) u32 {
        return self.pre_insts[k as usize];
    }

    pub(package) const fn entry_of(self: &Self, k: u32) u128 {
        if !self.oc.on {
            return 0;
        }
        return self.oc.key_at(k);
    }

    pub(package) fn main_unchanged(self: &Self, pk: &Package, k: u32, b: &Body) bool {
        if !self.oc.on || self.entry_of(k) == 0 {
            return false;
        }
        let ok = self.ok.get_ref()[k as usize];
        let sum = self.sums.get_ref()[k as usize];
        return out_hash(pk, b, ok, sum, self.lines) == self.oc.out_of(k);
    }

    pub(package) const fn inlinable(self: &Self, k: u32) bool {
        return (self.ok.get_ref()[k as usize] & il::IL_OK) != 0;
    }

    pub(package) const fn wargs_of(self: &Self, k: u32) u64 {
        return self.wargs[k as usize];
    }

    pub(package) const fn summary_of(self: &Self, k: u32) BodySum {
        return self.sums.get_ref()[k as usize];
    }

    pub(package) const fn calls_of(self: &Self, k: u32) Slice<u32> {
        return self.calls[self.call_at[k as usize] as usize..self.call_at[k as usize + 1] as usize];
    }

    fn direct_known(self: &Self, p: &Package, j: u32, b: &mut Body, only: &mut Vector<bool>, rd: &oc::Reads) bool {
        let cs = self.calls_of(j);
        let mut any = false;
        fill(only, b.insts.len(), false);
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if t.op != O_CALLIND || (t.a & (VPARAM | VFLAG)) != 0 || b.insts[t.a as usize].op != O_SYMADDR || b.insts[t.a as usize].b != 0 {
                continue;
            }
            let s = b.insts[t.a as usize].a;
            let c = p.syms[b.syms[s as usize] as usize].def;
            if p.syms[b.syms[s as usize] as usize].kind != SK_FUNC || c == NONE || self.level[c as usize] >= self.level[j as usize] || !cs.contains(
                &c,
            ) {
                continue;
            }
            rd.call(b.syms[s as usize]);
            if !lv::call_fits(rd.body(c), b, t.b) {
                continue;
            }
            b.insts[i].op = O_CALL;
            b.insts[i].a = s;
            only[i] = true;
            any = true;
        }
        if !any {
            only.truncate(0);
        }
        return any;
    }
}

fn strip_post_opt(b: &mut Body, keep_lines: bool, inlinable: bool) {
    b.scopes.truncate(0);
    if !keep_lines {
        b.inl.truncate(0);
        if b.lines.len() > 1 {
            b.lines.truncate(1);
        }
        fill(&mut b.locs, b.insts.len(), 0);
    } else if !b.ct {
        b.inl.truncate(0);
    }
    if !inlinable {
        b.owned.truncate(0);
    } else if b.owned.len() != 0 {
        prune_owned(b);
    }
}

fn prune_owned(b: &mut Body) {
    if b.blocks.len() == 0 || b.refs.len() == 0 {
        b.owned.truncate(0);
        return;
    }
    let e0 = b.blocks[0];
    let ep0 = e0.param_start;
    let npar = e0.param_len as u32;
    let mut loaded = Vector::<u64>::new();
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if t.op != O_LOAD || t.ty != T_PTR || (t.a & VPARAM) == 0 || (t.a & VFLAG) != 0 || t.a == VNONE {
            continue;
        }
        let pv = t.a & ~VPARAM;
        if pv < ep0 {
            continue;
        }
        let k = pv - ep0;
        if k < npar && k < b.refs.len() as u32 && (b.refs[k as usize] & (REF_NOALIAS | REF_INNER)) == REF_NOALIAS {
            loaded.push(k as u64 << 32 | t.c as u64);
        }
    }
    if loaded.len() == 0 {
        b.owned.truncate(0);
        return;
    }
    loaded.sort();
    loaded.dedup();
    let mut keep: usize = 0;
    for x in 0..b.owned.len() {
        let e = b.owned[x];
        if loaded.binary_search(&e).is_ok() {
            b.owned[keep] = e;
            keep += 1;
        }
    }
    b.owned.truncate(keep);
}

fn out_hash(p: &Package, b: &Body, ok: u8, sum: BodySum, lines: bool) u128 {
    let mut refs = Vector::<u32>::new();
    let mut sig = Body::empty();
    let mut map = Vector::<u64>::new();
    return out_hash_with(p, b, ok, sum, lines, &mut refs, &mut sig, &mut map);
}

fn out_hash_with(
    p: &Package,
    b: &Body,
    ok: u8,
    sum: BodySum,
    lines: bool,
    refs: &mut Vector<u32>,
    sig: &mut Body,
    map: &mut Vector<u64>,
) u128 {
    let mut h = ch::Hash128 { a: 0x9FB21C651E98DF25u64, b: ok };
    h.w(sum.fx as u64 | sum.ret_flags as u64 << 8 | sum.ret_rel as u64 << 24);
    h.w(sum.wargs);
    h.w(sum.esc);
    h.w(sum.ret_lo as u64);
    h.w(sum.ret_hi as u64);
    h.w(sum.rel0);
    h.w(sum.rel1);
    refs.truncate(0);
    if (ok & il::IL_OK) == 0 {
        b.signature_only_into(sig, map);
        ch::body_hash(&mut h, p, sig, false, lines, refs);
    } else {
        ch::body_hash(&mut h, p, b, false, lines, refs);
    }
    return h.key();
}

const DAE_RENUM_CHUNK: usize = 8;

struct DaeRenumCtx {
    pk: *const Package,
    bodies: *mut Body,
    finals: *mut Option<Box<Body>>,
    todo: *const Vector<u32>,
    ntodo: usize,
}

fn dae_renum_chunk(raw: *mut void, c: usize) {
    // Safety: `raw` outlives `par::chunks`, `todo` holds unique `(is_final, k)` entries, and `pk` is read-only during `Opt::renumber`.
    let cx = unsafe &*(raw as *const DaeRenumCtx);
    let pk = unsafe &*cx.pk;
    let todo = unsafe &*cx.todo;
    let lo = c * DAE_RENUM_CHUNK;
    let hi = (lo + DAE_RENUM_CHUNK).min(cx.ntodo);
    let mut o = Opt::new();
    for qi in lo..hi {
        let item = todo[qi];
        let k = (item & 0x7FFFFFFFu32) as usize;
        if (item & 0x80000000u32) == 0 {
            o.renumber(pk, unsafe &mut *(cx.bodies + k));
        } else if let Some(fb) = unsafe &mut *(cx.finals + k) {
            o.renumber(pk, fb.deref_mut());
        }
    }
}

fn warm_copies(b: &Body, only: &mut Vector<bool>) bool {
    fill(only, b.insts.len(), false);
    let mut any = false;
    if b.inl.len() != 0 {
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            if (bk.flags & BLOCK_RARE) != 0 {
                continue;
            }
            for i in bk.start..bk.start + bk.len {
                if b.insts[i as usize].op == O_CALL && b.inl[i as usize] != 0 {
                    only[i as usize] = true;
                    any = true;
                }
            }
        }
    }
    if !any {
        only.truncate(0);
    }
    return any;
}

/// Scheduler callback forwarding `(ctx, j, wid)` to [`Run::job_worker`].
/// Safety: `ctx` must point to a live `Run` for the duration of the worker pool.
pub(package) fn job_w(ctx: *mut void, j: u32, wid: usize) {
    // Safety: caller guarantees `ctx` points to the live `Run` passed to `run_jobs_workers`.
    (unsafe &*(ctx as *const Run)).job_worker(j, wid);
}

/// Apply parsed profile counts (`SC_PROFILE_USE`) to `pk`: marks unexecuted functions `Sym.cold`,
/// places top 99.5% executed functions in hot text, and returns true if any function matched.
pub(package) fn profile_use(pk: &mut Package, prof: &Map<u64, Vector<u64>>) bool {
    let mut named = false;
    let mut max_peak: u64 = 0;
    let mut works = Vector::<u64>::new();
    let mut total_work: u128 = 0;
    for k in 0..pk.syms.len() {
        let y = pk.syms[k];
        if y.kind == SK_FUNC && y.def != NONE {
            if let Some(cs) = prof.get(&ast::fnv(pk.spell(y.name))) {
                named = true;
                if cs.len() != 0 {
                    let mut sum: u64 = 0;
                    let mut peak: u64 = 0;
                    for bi in 0..cs.len() {
                        let c = (*cs)[bi];
                        sum = sum.saturating_add(c);
                        if c > peak {
                            peak = c;
                        }
                    }
                    if peak > max_peak {
                        max_peak = peak;
                    }
                    if sum != 0 {
                        works.push(sum);
                        total_work += sum;
                    }
                }
            }
        }
    }
    if !named {
        return false;
    }
    let mut work_cut: u64 = 1;
    if max_peak >= 1024 && works.len() != 0 {
        works.sort();
        let mut acc: u128 = 0;
        let mut i = works.len();
        while i > 0 {
            i -= 1;
            let w = works[i];
            acc += w;
            work_cut = w;
            if acc * 100 >= total_work * 95 {
                break;
            }
        }
        if work_cut < 64 {
            work_cut = 64;
        }
    }
    let mut disp = Vector::<u64>::new();
    for k in 0..pk.syms.len() {
        let y = pk.syms[k];
        if y.kind != SK_FUNC || y.def == NONE || y.always || pk.bodies[y.def as usize].naked {
            continue;
        }
        let nm = pk.spell(y.name);
        let slow_abi = y.cold || nm.ends_with("__grow_for") || nm.ends_with("__rehash_to");
        switch prof.get(&ast::fnv(nm)) {
            None => {
                disp.truncate(0);
                let _ = il::dispatch_of(pk, &pk.bodies[y.def as usize], true, &mut disp);
                if disp.len() == 0 {
                    pk.syms.index_mut(k).cold = true;
                }
            },
            Some(cs) => {
                if cs.len() == 0 {
                    if !slow_abi && y.sect == NONE {
                        pk.syms.index_mut(k).hot = true;
                    }
                    continue;
                }
                let b = pk.bodies.index_mut(y.def as usize);
                let entry = (*cs)[0];
                let mut peak = entry;
                let mut work: u64 = entry;
                for bi in 1..cs.len() {
                    let c = (*cs)[bi];
                    work = work.saturating_add(c);
                    if c > peak {
                        peak = c;
                    }
                }
                if b.counts.len() != b.blocks.len() && cs.len() == b.blocks.len() {
                    b.counts.truncate(0);
                    b.counts.extend_copy(cs);
                    if entry != 0 {
                        for bi in 0..cs.len() {
                            if (*cs)[bi] == 0 {
                                b.blocks.index_mut(bi).flags |= BLOCK_UNLIKELY;
                            }
                        }
                    }
                }
                if entry == 0 && peak == 0 {
                    disp.truncate(0);
                    let _ = il::dispatch_of(pk, &pk.bodies[y.def as usize], true, &mut disp);
                    if disp.len() == 0 {
                        pk.syms.index_mut(k).cold = true;
                    }
                } else if !slow_abi && y.sect == NONE && (work >= work_cut || peak >= work_cut) {
                    pk.syms.index_mut(k).hot = true;
                }
            },
        }
    }
    return true;
}

fn pgo_hot_threshold(bodies: &Vector<Body>) u64 {
    let mut vals = Vector::<u64>::new();
    let mut total: u128 = 0;
    let mut max_c: u64 = 0;
    for j in 0..bodies.len() {
        let b = &bodies[j];
        if b.counts.len() == b.blocks.len() && b.counts.len() != 0 && b.counts[0] != 0 {
            for k in 0..b.counts.len() {
                let c = b.counts[k];
                if c != 0 {
                    vals.push(c);
                    total += c;
                    if c > max_c {
                        max_c = c;
                    }
                }
            }
        }
    }
    if vals.len() == 0 {
        return 0;
    }
    if max_c < 64 {
        return max_c;
    }
    vals.sort();
    let mut acc: u128 = 0;
    let mut thresh = max_c;
    let mut i = vals.len();
    while i > 0 {
        i -= 1;
        let c = vals[i];
        acc += c;
        thresh = c;
        if acc * 100 >= total * 90 {
            break;
        }
    }
    return thresh.max(64u64);
}

fn sync_switch_counts(b: &mut Body, nb0: usize) {
    let nb = b.blocks.len();
    if b.counts.len() != nb0 || nb <= nb0 {
        return;
    }
    b.counts.resize_default(nb);
    let mut queued = Vector::<bool>::new();
    queued.resize_default(nb);
    let mut q = Vector::<u32>::new();
    let mut edges = Vector::<u32>::new();
    let propagate = |k: usize, b: &mut Body, edges: &mut Vector<u32>, queued: &mut Vector<bool>, q: &mut Vector<u32>| {
        let bk = b.blocks[k];
        if bk.len == 0 {
            return;
        }
        let ck = b.counts[k];
        b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], edges);
        let mut nnew: u32 = 0;
        for e in 0..edges.len() {
            if b.edge_target(edges[e]) as usize >= nb0 {
                nnew += 1;
            }
        }
        if nnew == 0 {
            return;
        }
        let share = if ck == 0 {
            0u64
        } else if nnew > 1 {
            (ck / nnew as u64).max(1u64)
        } else {
            ck
        };
        for e in 0..edges.len() {
            let s = b.edge_target(edges[e]) as usize;
            if s >= nb0 {
                if (b.blocks[s].flags & (BLOCK_RARE | BLOCK_UNLIKELY)) == 0 {
                    b.counts[s] = b.counts[s].saturating_add(share);
                }
                if !queued[s] {
                    queued[s] = true;
                    q.push(s as u32);
                }
            }
        }
    };
    for k in 0..nb0 {
        propagate(k, b, &mut edges, &mut queued, &mut q);
    }
    let mut qi: usize = 0;
    while qi < q.len() {
        let k = q[qi] as usize;
        qi += 1;
        propagate(k, b, &mut edges, &mut queued, &mut q);
    }
}

const fn entry_has_pred(b: &Body) bool {
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        if bk.len == 0 {
            continue;
        }
        let tm = b.insts[(bk.start + bk.len - 1) as usize];
        let nec = edge_count(tm);
        for e in 0..nec {
            if b.edge_target(edge_of(b, tm, e)) == 0 {
                return true;
            }
        }
    }
    return false;
}

const fn arg_int_interval(b: &Body, v: Value, w: u32) (u64, u64, i64, i64) {
    let um = mask_of(w);
    let smin = if w >= 64 {
        i64::MIN
    } else {
        -(1i64 << w - 1)
    };
    let smax = if w >= 64 {
        i64::MAX
    } else {
        (1i64 << w - 1) - 1
    };
    if v == VNONE || (v & VFLAG) != 0 {
        return (0, um, smin, smax);
    }
    if (v & VPARAM) != 0 {
        let e0 = b.blocks[0];
        let p = v & ~VPARAM;
        if p >= e0.param_start && p < e0.param_start + e0.param_len as u32 {
            let cp = p - e0.param_start;
            let mut ulo: u64 = 0;
            let mut uhi: u64 = um;
            let mut slo: i64 = smin;
            let mut shi: i64 = smax;
            if cp < 64 && (b.bools >> cp as u64 & 1) != 0 {
                uhi = uhi.min(1);
                slo = slo.max(0);
                shi = shi.min(1);
            }
            for x in 0..b.ranges.len() / 3 {
                let head = b.ranges[3 * x];
                if head >> 1 == cp as u64 {
                    if (head & 1) != 0 {
                        slo = slo.max(b.ranges[3 * x + 1] as i64);
                        shi = shi.min(b.ranges[3 * x + 2] as i64);
                        if slo >= 0 {
                            ulo = ulo.max(slo as u64);
                            uhi = uhi.min(shi as u64);
                        }
                    } else {
                        ulo = ulo.max(b.ranges[3 * x + 1] & um);
                        uhi = uhi.min(b.ranges[3 * x + 2] & um);
                        if uhi <= smax as u64 {
                            slo = slo.max(ulo as i64);
                            shi = shi.min(uhi as i64);
                        }
                    }
                }
            }
            if ulo <= uhi && slo <= shi {
                return (ulo, uhi, slo, shi);
            }
        }
        return (0, um, smin, smax);
    }
    let t = b.insts[v as usize];
    if t.op == O_ICONST {
        let c = (t.a as u64 | t.b as u64 << 32) & um;
        let sc = sign_extend(c, w);
        return (c, c, sc, sc);
    }
    if t.op == O_ICMP || t.op == O_FCMP {
        return (0, 1, 0, 1);
    }
    if t.op == O_ZEXT {
        let sw = type_bits(b.type_of(t.a), 8);
        if sw != 0 && sw < w {
            let zm = mask_of(sw);
            let s_hi = if zm <= smax as u64 {
                zm as i64
            } else {
                smax
            };
            return (0, zm, 0, s_hi);
        }
    }
    if t.op == O_AND {
        let km = if let Some(kb) = int_bits(b, t.b) {
            Some(kb)
        } else {
            int_bits(b, t.a)
        };
        if let Some(kv) = km {
            let m = kv & um;
            let s_hi = if m <= smax as u64 {
                m as i64
            } else {
                smax
            };
            let s_lo = if m <= smax as u64 {
                0i64
            } else {
                smin
            };
            return (0, m, s_lo, s_hi);
        }
    }
    return (0, um, smin, smax);
}

const fn arg_ptr_nonnull(b: &Body, v: Value) bool {
    let mut x = v;
    for _ in 0..4u32 {
        if x == VNONE || (x & VFLAG) != 0 {
            return false;
        }
        if (x & VPARAM) != 0 {
            let e0 = b.blocks[0];
            let p = x & ~VPARAM;
            if p >= e0.param_start && p < e0.param_start + e0.param_len as u32 {
                let cp = (p - e0.param_start) as usize;
                return cp < b.refs.len() && b.refs[cp] != 0 && (b.refs[cp] & REF_INNER) == 0;
            }
            return false;
        }
        let t = b.insts[x as usize];
        if t.op == O_SLOTADDR || t.op == O_SYMADDR {
            return true;
        }
        if (t.op == O_CALL || t.op == O_CALLIND) && (b.pool[t.b as usize + 2] & (AGG | SIG_NONNULL)) == SIG_NONNULL {
            return true;
        }
        if t.op == O_PTRADD {
            if (t.aux & PTR_NONNULL) != 0 {
                return true;
            }
            if (t.aux & PTR_INBOUNDS) != 0 {
                x = t.a;
                continue;
            }
        }
        return false;
    }
    return false;
}

fn merge_body_range(b: &mut Body, q: u32, sg: bool, lo: u64, hi: u64) bool {
    let head = q as u64 << 1 | sg as u64;
    for x in 0..b.ranges.len() / 3 {
        if b.ranges[3 * x] == head {
            let ol = b.ranges[3 * x + 1];
            let oh = b.ranges[3 * x + 2];
            let nl = if sg {
                ast::pick(ol as i64 < lo as i64, lo, ol)
            } else {
                ast::pick(ol < lo, lo, ol)
            };
            let nh = if sg {
                ast::pick(hi as i64 < oh as i64, hi, oh)
            } else {
                ast::pick(hi < oh, hi, oh)
            };
            let ok = if sg {
                nl as i64 <= nh as i64
            } else {
                nl <= nh
            };
            if ok && (nl != ol || nh != oh) {
                b.ranges[3 * x + 1] = nl;
                b.ranges[3 * x + 2] = nh;
                return true;
            }
            return false;
        }
    }
    b.ranges.push(head);
    b.ranges.push(lo);
    b.ranges.push(hi);
    return true;
}

// Top-down interprocedural parameter fact propagation over non-escaping package-internal
// functions. Joins argument intervals and pointer non-nullness across all direct call sites
// in up to two sweeps, recording narrowed `bools`, `ranges`, and `REF_NONNULL` on callees.
// Skips address-taken, external, held-called, naked, constant-time (`ct`), and variadic bodies.
fn prop_top_down(pk: &Package, bodies: &mut Vector<Body>, held: u32, bsym: &Vector<u32>) {
    let n = bodies.len();
    let nb = (held as usize).min(n);
    let ns = pk.syms.len();
    if nb == 0 || ns == 0 {
        return;
    }
    // Phase 1: filter package-internal callees whose every call site is a direct matching `O_CALL`.
    let mut elig = Vector::<bool>::new();
    let mut sig_nps = Vector::<u32>::new();
    let mut agg_rets = Vector::<bool>::new();
    fill(&mut elig, ns, false);
    fill(&mut sig_nps, ns, 0u32);
    fill(&mut agg_rets, ns, false);
    for s in 0..ns {
        let y = pk.syms[s];
        if y.kind != SK_FUNC || y.def == NONE || y.def >= held || y.own || !(y.pkg_internal || y.internal || y.linkage == SL_LOCAL) || y.used || y.sect != NONE || y.ext || pk.spell(
            y.name,
        ) == "main" {
            continue;
        }
        let b = &bodies[y.def as usize];
        if b.naked || b.ct || b.sig == NONE || (b.pool[b.sig as usize + 1] & SIG_VARIADIC) != 0 {
            continue;
        }
        let np = b.pool[b.sig as usize];
        let agg_ret = (b.pool[b.sig as usize + 2] & AGG) != 0;
        if np == 0 || b.blocks[0].param_len as u32 != np + agg_ret as u32 || entry_has_pred(b) {
            continue;
        }
        elig[s] = true;
        sig_nps[s] = np;
        agg_rets[s] = agg_ret;
    }
    for d in 0..pk.data.len() {
        let dt = pk.data[d];
        for r in dt.relocs..dt.relocs + dt.nrelocs {
            elig[pk.relocs[r as usize].sym as usize] = false;
        }
    }
    for q in 0..pk.held.calls.len() {
        elig[pk.held.calls[q] as usize] = false;
    }
    for bi in 0..nb {
        let caller_own = bsym[bi] != NONE && pk.syms[bsym[bi] as usize].own;
        let b = &bodies[bi];
        for i in 0..b.insts.len() {
            let t = b.insts[i];
            if t.op == O_SYMADDR {
                elig[b.syms[t.a as usize] as usize] = false;
            } else if t.op == O_CALL {
                let cs = b.syms[t.a as usize] as usize;
                if elig[cs] {
                    let want_aux = sig_nps[cs] + agg_rets[cs] as u32;
                    if caller_own || (b.pool[t.b as usize + 1] & SIG_VARIADIC) != 0 || b.pool[t.b as usize] != sig_nps[cs] || t.aux as u32 != want_aux {
                        elig[cs] = false;
                    }
                }
            }
        }
    }
    let mut p_off = Vector::<u32>::new();
    fill(&mut p_off, ns, NONE);
    let mut total_p: usize = 0;
    for s in 0..ns {
        if elig[s] {
            p_off[s] = total_p as u32;
            total_p += sig_nps[s].min(16) as usize;
        }
    }
    if total_p == 0 {
        return;
    }
    let mut ncalls = Vector::<u32>::new();
    let mut ulo = Vector::<u64>::new();
    let mut uhi = Vector::<u64>::new();
    let mut slo = Vector::<i64>::new();
    let mut shi = Vector::<i64>::new();
    let mut nn = Vector::<bool>::new();
    fill(&mut ncalls, ns, 0u32);
    fill(&mut ulo, total_p, 0u64);
    fill(&mut uhi, total_p, 0u64);
    fill(&mut slo, total_p, 0i64);
    fill(&mut shi, total_p, 0i64);
    fill(&mut nn, total_p, false);
    // Phase 2: join argument intervals/non-nullness across call sites and merge into callee headers (max 2 passes).
    for _ in 0..2u32 {
        for s in 0..ns {
            ncalls[s] = 0;
        }
        for bi in 0..nb {
            if bsym[bi] != NONE && pk.syms[bsym[bi] as usize].own {
                continue;
            }
            let b = &bodies[bi];
            for i in 0..b.insts.len() {
                let t = b.insts[i];
                if t.op != O_CALL {
                    continue;
                }
                let cs = b.syms[t.a as usize] as usize;
                if !elig[cs] {
                    continue;
                }
                let off = p_off[cs] as usize;
                let np = sig_nps[cs].min(16);
                let first = ncalls[cs] == 0;
                ncalls[cs] += 1;
                let callee = &bodies[pk.syms[cs].def as usize];
                let ce0 = callee.blocks[0];
                let off_p = agg_rets[cs] as u32;
                for q in 0..np {
                    let pt = callee.pool[(callee.sig + 3 + q) as usize];
                    if (pt & AGG) != 0 {
                        continue;
                    }
                    let pq = q + off_p;
                    let ty = callee.params[(ce0.param_start + pq) as usize];
                    let av = b.pool[(t.c + pq) as usize];
                    let slot = off + q as usize;
                    if ty == T_I8 || ty == T_I16 || ty == T_I32 || ty == T_I64 {
                        let w = type_bits(ty, pk.ptr_bytes);
                        let (a_ulo, a_uhi, a_slo, a_shi) = arg_int_interval(b, av, w);
                        if first {
                            ulo[slot] = a_ulo;
                            uhi[slot] = a_uhi;
                            slo[slot] = a_slo;
                            shi[slot] = a_shi;
                        } else {
                            if a_ulo < ulo[slot] {
                                ulo[slot] = a_ulo;
                            }
                            if a_uhi > uhi[slot] {
                                uhi[slot] = a_uhi;
                            }
                            if a_slo < slo[slot] {
                                slo[slot] = a_slo;
                            }
                            if a_shi > shi[slot] {
                                shi[slot] = a_shi;
                            }
                        }
                    } else if ty == T_PTR {
                        let is_nn = arg_ptr_nonnull(b, av);
                        if first {
                            nn[slot] = is_nn;
                        } else {
                            nn[slot] = nn[slot] && is_nn;
                        }
                    }
                }
            }
        }
        let mut changed = false;
        for s in 0..ns {
            if !elig[s] || ncalls[s] == 0 {
                continue;
            }
            let d = pk.syms[s].def as usize;
            let off = p_off[s] as usize;
            let np = sig_nps[s].min(16);
            let b = bodies.index_mut(d);
            let e0 = b.blocks[0];
            let off_p = agg_rets[s] as u32;
            for q in 0..np {
                let pt = b.pool[(b.sig + 3 + q) as usize];
                if (pt & AGG) != 0 {
                    continue;
                }
                let pq = q + off_p;
                let ty = b.params[(e0.param_start + pq) as usize];
                let slot = off + q as usize;
                if ty == T_I8 || ty == T_I16 || ty == T_I32 || ty == T_I64 {
                    let w = type_bits(ty, pk.ptr_bytes);
                    let um = mask_of(w);
                    let smin = if w >= 64 {
                        i64::MIN
                    } else {
                        -(1i64 << w - 1)
                    };
                    let smax = if w >= 64 {
                        i64::MAX
                    } else {
                        (1i64 << w - 1) - 1
                    };
                    if ty == T_I8 && pq < 64 && uhi[slot] <= 1 && (b.bools >> pq as u64 & 1) == 0 {
                        b.bools |= 1u64 << pq as u64;
                        changed = true;
                    }
                    if ulo[slot] > 0 || uhi[slot] < um {
                        if merge_body_range(b, pq, false, ulo[slot], uhi[slot]) {
                            changed = true;
                        }
                    }
                    if slo[slot] > smin || shi[slot] < smax {
                        if merge_body_range(b, pq, true, slo[slot] as u64, shi[slot] as u64) {
                            changed = true;
                        }
                    }
                } else if ty == T_PTR && nn[slot] {
                    if pq as usize >= b.refs.len() {
                        b.refs.resize_default(pq as usize + 1);
                    }
                    if b.refs[pq as usize] == 0 {
                        b.refs[pq as usize] = REF_NONNULL;
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
}

struct RareScanOut {
    seen: Vector<u32>,
    bad: Vector<u32>,
}

struct RareScanCtx {
    bodies: *const Body,
    nb: usize,
    out: *mut RareScanOut,
}

const RARE_CHUNK: usize = 256;

fn rare_scan_chunk(raw: *mut void, c: usize) {
    // Safety: `raw` outlives `par::chunks`, `bodies` is read-only, chunk `c` owns `out[c]`.
    let cx = unsafe &*(raw as *const RareScanCtx);
    let lo = c * RARE_CHUNK;
    let hi = (lo + RARE_CHUNK).min(cx.nb);
    let out = unsafe &mut *(cx.out + c);
    for bi in lo..hi {
        let b = unsafe &*(cx.bodies + bi);
        for k in 0..b.blocks.len() {
            let bk = b.blocks[k];
            let is_rare = (bk.flags & BLOCK_RARE) != 0;
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_SYMADDR {
                    out.bad.push(b.syms[t.a as usize]);
                } else if t.op == O_CALL {
                    let cs = b.syms[t.a as usize];
                    out.seen.push(cs);
                    if !is_rare || (b.pool[t.b as usize + 1] & SIG_VARIADIC) != 0 {
                        out.bad.push(cs);
                    }
                }
            }
        }
    }
}

const fn body_is_noreturn(b: &Body) bool {
    if b.blocks.len() == 0 || b.tail_call {
        return false;
    }
    for i in 0..b.insts.len() {
        if b.insts[i].op == O_RET {
            return false;
        }
    }
    return true;
}

fn mark_rare_callees(pk: &mut Package, held: u32, jobs: u32) {
    let ns = pk.syms.len();
    for s in 0..ns {
        let y = pk.syms[s];
        if y.kind == SK_FUNC && y.def != NONE && y.def < held && !y.no_pm && body_is_noreturn(
            &pk.bodies[y.def as usize],
        ) {
            pk.syms.index_mut(s).no_pm = true;
        }
    }
    let mut seen_call = Vector::<bool>::new();
    let mut bad = Vector::<bool>::new();
    let mut pinned = Vector::<bool>::new();
    seen_call.resize_default(ns);
    bad.resize_default(ns);
    pinned.resize_default(ns);
    for d in 0..pk.data.len() {
        let dt = pk.data[d];
        for r in dt.relocs..dt.relocs + dt.nrelocs {
            bad[pk.relocs[r as usize].sym as usize] = true;
        }
    }
    let nb = (held as usize).min(pk.bodies.len());
    if jobs <= 1 || nb < RARE_CHUNK * 2 {
        for bi in 0..nb {
            let b = &pk.bodies[bi];
            for k in 0..b.blocks.len() {
                let bk = b.blocks[k];
                let is_rare = (bk.flags & BLOCK_RARE) != 0;
                for i in bk.start..bk.start + bk.len {
                    let t = b.insts[i as usize];
                    if t.op == O_SYMADDR {
                        bad[b.syms[t.a as usize] as usize] = true;
                    } else if t.op == O_CALL {
                        let cs = b.syms[t.a as usize] as usize;
                        seen_call[cs] = true;
                        if !is_rare || (b.pool[t.b as usize + 1] & SIG_VARIADIC) != 0 {
                            bad[cs] = true;
                        }
                    }
                }
            }
        }
    } else {
        let nc = (nb + RARE_CHUNK - 1) / RARE_CHUNK;
        let mut outs = Vector::<RareScanOut>::with_capacity(nc);
        for _ in 0..nc {
            outs.push(RareScanOut { seen: Vector::<u32>::new(), bad: Vector::<u32>::new() });
        }
        let mut rcx = RareScanCtx { bodies: pk.bodies.as_ptr(), nb: nb, out: outs.as_mut_ptr() };
        par::chunks(nc, jobs, rare_scan_chunk, &mut rcx);
        for c in 0..nc {
            let o = outs.at(c);
            for q in 0..o.seen.len() {
                seen_call[o.seen[q] as usize] = true;
            }
            for q in 0..o.bad.len() {
                bad[o.bad[q] as usize] = true;
            }
        }
    }
    for c in 0..pk.held.emit_refs.len() {
        bad[pk.held.emit_refs[c] as usize] = true;
    }
    for c in 0..pk.held.pm_calls.len() {
        pinned[pk.held.pm_calls[c] as usize] = true;
    }
    let mut disp = Vector::<u64>::new();
    for s in 0..ns {
        let y = pk.syms[s];
        if y.kind != SK_FUNC || y.def == NONE || y.def >= held {
            continue;
        }
        if !(y.internal || y.pkg_internal || y.linkage == SL_LOCAL) || y.ext || y.used || y.sect != NONE {
            continue;
        }
        if pk.spell(y.name) == "main" {
            continue;
        }
        let b = &pk.bodies[y.def as usize];
        if b.naked || b.tail_call || b.sig == NONE || (b.pool[b.sig as usize + 1] & SIG_VARIADIC) != 0 {
            continue;
        }
        disp.truncate(0);
        let _ = il::dispatch_of(pk, b, true, &mut disp);
        if disp.len() != 0 {
            for q in 0..disp.len() {
                let cs = b.syms[(disp[q] as u32) as usize] as usize;
                if cs < ns {
                    bad[cs] = true;
                    pk.syms.index_mut(cs).rare_callee = false;
                }
            }
            continue;
        }
        if pinned[s] || seen_call[s] && !bad[s] {
            pk.syms.index_mut(s).rare_callee = true;
        }
    }
}

/// Run [`Run::new`], all jobs serially in `order`, and [`Run::finish`] on the current thread.
pub(package) fn optimize(pk: &mut Package, sealed: &Vector<bool>, cf: Config) {
    let mut one = cf;
    one.jobs = 1;
    let mut r = Run::new(pk, sealed, one);
    for k in 0..r.order.len() {
        r.job(r.order[k]);
    }
    r.finish(pk);
}

const COMPACT_CHUNK: usize = 64;

struct CompactCtx {
    bodies: *mut Body,
    nb: usize,
}

fn compact_chunk(raw: *mut void, c: usize) {
    let cx = unsafe &*(raw as *const CompactCtx);
    let lo = c * COMPACT_CHUNK;
    let hi = (lo + COMPACT_CHUNK).min(cx.nb);
    let mut ps = PoolScratch::new();
    for bi in lo..hi {
        unsafe (*(cx.bodies + bi)).compact_excess(&mut ps);
    }
}

/// Compact bloated `pool` tables and dead vector spare capacity across all bodies in `pk`.
pub(package) fn compact_bodies(pk: &mut Package, jobs: u32) {
    let nb = pk.bodies.len();
    if nb == 0 {
        return;
    }
    if jobs <= 1 || nb < COMPACT_CHUNK * 2 {
        let mut ps = PoolScratch::new();
        for bi in 0..nb {
            pk.bodies.index_mut(bi).compact_excess(&mut ps);
        }
        return;
    }
    let nc = (nb + COMPACT_CHUNK - 1) / COMPACT_CHUNK;
    let mut cx = CompactCtx { bodies: pk.bodies.as_mut_ptr(), nb: nb };
    par::chunks(nc, jobs, compact_chunk, &mut cx);
}

const fn loc_file<'a>(p: &'a Package, l: Loc) str<'a> {
    if l.file < p.files.len() as u32 {
        return p.spell(p.files[l.file as usize]);
    }
    return "?";
}

fn drain_inline(p: &Package, fn_name: str, evs: &mut Vector<il::InlEvent>, out: &mut Vector<optr::Entry>) {
    for k in 0..evs.len() {
        let e = evs[k];
        let callee = if e.callee as usize < p.syms.len() {
            p.spell(p.syms[e.callee as usize].name)
        } else {
            ""
        };
        out.push(
            optr::Entry {
                pass: optr::PASS_INLINE,
                status: if e.inlined {
                    optr::ST_APPLIED
                } else {
                    optr::ST_MISSED
                },
                line: e.loc.line,
                col: e.loc.col,
                lanes: 0,
                copies: 0,
                file: String::from_str(loc_file(p, e.loc)),
                function: String::from_str(fn_name),
                callee: String::from_str(callee),
                kind: String::new(),
                reason: String::from_str(e.reason),
            },
        );
    }
    evs.truncate(0);
}

fn drain_loops(p: &Package, fn_name: str, unr: &lu::LoopOpt, out: &mut Vector<optr::Entry>) {
    for k in 0..unr.vectorized.len() {
        let v = unr.vectorized[k];
        out.push(
            optr::Entry {
                pass: optr::PASS_VECTORIZE,
                status: optr::ST_APPLIED,
                line: v.loc.line,
                col: v.loc.col,
                lanes: v.lanes,
                copies: v.copies,
                file: String::from_str(loc_file(p, v.loc)),
                function: String::from_str(fn_name),
                callee: String::new(),
                kind: String::from_str(v.kind),
                reason: String::new(),
            },
        );
    }
    for k in 0..unr.rejected.len() {
        let l = unr.rejected[k].0;
        out.push(
            optr::Entry {
                pass: optr::PASS_VECTORIZE,
                status: optr::ST_MISSED,
                line: l.line,
                col: l.col,
                lanes: 0,
                copies: 0,
                file: String::from_str(loc_file(p, l)),
                function: String::from_str(fn_name),
                callee: String::new(),
                kind: String::from_str("loop"),
                reason: unr.rejected[k].1.clone(),
            },
        );
    }
    for k in 0..unr.bce_versioned.len() {
        let l = unr.bce_versioned[k];
        out.push(
            optr::Entry {
                pass: optr::PASS_BOUNDS_CHECK,
                status: optr::ST_VERSIONED,
                line: l.line,
                col: l.col,
                lanes: 0,
                copies: 0,
                file: String::from_str(loc_file(p, l)),
                function: String::from_str(fn_name),
                callee: String::new(),
                kind: String::from_str("loop"),
                reason: String::new(),
            },
        );
    }
}

fn record_slp(p: &Package, fn_name: str, b: &Body, out: &mut Vector<optr::Entry>) {
    let mut loc = if b.locs.len() != 0 && b.locs[0] as usize < b.lines.len() {
        b.lines[b.locs[0] as usize]
    } else {
        Loc {}
    };
    let mut ln: u32 = 0;
    for i in 0..b.insts.len() {
        let ty = b.insts[i].ty;
        if is_vec(ty) {
            ln = lanes(ty);
            if i < b.locs.len() && b.locs[i] as usize < b.lines.len() {
                loc = b.lines[b.locs[i] as usize];
            }
            break;
        }
    }
    out.push(
        optr::Entry {
            pass: optr::PASS_VECTORIZE,
            status: optr::ST_APPLIED,
            line: loc.line,
            col: loc.col,
            lanes: ln,
            copies: 1,
            file: String::from_str(loc_file(p, loc)),
            function: String::from_str(fn_name),
            callee: String::new(),
            kind: String::from_str("slp"),
            reason: String::new(),
        },
    );
}

const fn bytes_contains(hay: Slice<u8>, needle: str) bool {
    let n = needle.len();
    if n == 0 || hay.len() < n {
        return false;
    }
    for i in 0..hay.len() - n + 1 {
        let mut ok = true;
        for j in 0..n {
            if hay[i + j] != needle[j] {
                ok = false;
                break;
            }
        }
        if ok {
            return true;
        }
    }
    return false;
}

const fn bounds_panic_kind(p: &Package, b: &Body, blk: u32) u8 {
    if blk as usize >= b.blocks.len() {
        return 0;
    }
    let bk = b.blocks[blk as usize];
    if bk.len == 0 {
        return 0;
    }
    let end = b.insts[(bk.start + bk.len - 1) as usize];
    if end.op != O_UNREACHABLE {
        return 0;
    }
    for i in bk.start..bk.start + bk.len {
        let t = b.insts[i as usize];
        if t.op != O_CALL {
            continue;
        }
        let csym = b.syms[t.a as usize];
        if csym as usize >= p.syms.len() {
            continue;
        }
        let nm = p.spell(p.syms[csym as usize].name);
        if !nm.contains("panic") {
            continue;
        }
        let np = b.pool[t.b as usize];
        for a in 0..np {
            let v = b.pool[(t.c + a) as usize];
            if (v & (VPARAM | VFLAG)) != 0 || v as usize >= b.insts.len() {
                continue;
            }
            let dv = b.insts[v as usize];
            if dv.op != O_SYMADDR {
                continue;
            }
            let dsym = b.syms[dv.a as usize];
            if dsym as usize >= p.syms.len() {
                continue;
            }
            let sy = p.syms[dsym as usize];
            if sy.kind != SK_DATA || sy.def == NONE || sy.def as usize >= p.data.len() {
                continue;
            }
            let dd = p.data[sy.def as usize];
            if (dd.bytes + dd.nbytes) as usize <= p.bytes.len() {
                let bs = p.bytes[dd.bytes as usize..(dd.bytes + dd.nbytes) as usize];
                if bytes_contains(bs, "out of bounds") {
                    if bytes_contains(bs, "range") {
                        return 2;
                    }
                    return 1;
                }
            }
        }
    }
    return 0;
}

const fn is_const_val(b: &Body, v: Value) bool {
    return (v & (VPARAM | VFLAG)) == 0 && v as usize < b.insts.len() && b.insts[v as usize].op == O_ICONST;
}

const fn lir_bounds_reason(b: &Body, cond: Value, is_range: bool) str<'static> {
    if (cond & (VPARAM | VFLAG)) != 0 || cond as usize >= b.insts.len() {
        return if is_range {
            "range_not_proven"
        } else {
            "not_proven"
        };
    }
    let ci = b.insts[cond as usize];
    if ci.op == O_ICMP {
        if is_const_val(b, ci.a) || is_const_val(b, ci.b) {
            return "unknown_length";
        }
        if (ci.a & VPARAM) != 0 || (ci.b & VPARAM) != 0 {
            return "unknown_index";
        }
        return if is_range {
            "range_not_proven"
        } else {
            "unknown_index"
        };
    }
    if ci.op == O_OR || ci.op == O_AND {
        return "range_not_proven";
    }
    return if is_range {
        "range_not_proven"
    } else {
        "not_proven"
    };
}

fn record_kept_bounds(p: &Package, fn_name: str, b: &Body, out: &mut Vector<optr::Entry>) {
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        if bk.len == 0 {
            continue;
        }
        let bi = bk.start + bk.len - 1;
        let br = b.insts[bi as usize];
        if br.op != O_BR {
            continue;
        }
        let tb = b.pool[br.b as usize];
        let fb = b.pool[br.c as usize];
        let mut kind = bounds_panic_kind(p, b, tb);
        if kind == 0 {
            kind = bounds_panic_kind(p, b, fb);
        }
        if kind == 0 {
            continue;
        }
        let loc_idx = if bi as usize < b.inl.len() && b.inl[bi as usize] != 0 {
            b.inl[bi as usize]
        } else if bi as usize < b.locs.len() {
            b.locs[bi as usize]
        } else {
            0u32
        };
        let loc = if loc_idx as usize < b.lines.len() {
            b.lines[loc_idx as usize]
        } else {
            Loc {}
        };
        let is_range = kind == 2;
        out.push(
            optr::Entry {
                pass: optr::PASS_BOUNDS_CHECK,
                status: optr::ST_KEPT,
                line: loc.line,
                col: loc.col,
                lanes: 0,
                copies: 0,
                file: String::from_str(loc_file(p, loc)),
                function: String::from_str(fn_name),
                callee: String::new(),
                kind: String::from_str(
                    if is_range {
                        "range"
                    } else {
                        "element"
                    },
                ),
                reason: String::from_str(lir_bounds_reason(b, br.a, is_range)),
            },
        );
    }
}

const fn fsched_pure_notrap(op: u8) bool {
    if op >= O_ICONST && op <= O_INTTOPTR || op == O_PTRADD || op == O_SELECT || op == O_FMA || op == O_MULHU || op == O_MULHS || op == O_BSWAP || op == O_BITREV || op >= O_CLZ && op <= O_POPCNT || op == O_SPLAT || op == O_VCMP || op == O_VSEL || op == O_VUNZIP || op == O_HTOF || op == O_FTOH || op == O_FSQRT || op == O_VZIPLO || op == O_VZIPHI || op == O_VEXTRACT || op == O_VINSERT || op == O_VSUMW || op == O_VMULW || op == O_VDOT || op == O_SECRET || op == O_PUBLIC {
        return op != O_SYMADDR && !(op >= O_SDIV && op <= O_UREM);
    }
    return false;
}

const fn fsched_remap_val(v: Value, base: u32, end: u32, inv: []u32) Value {
    if v == VNONE || (v & VPARAM) != 0 {
        return v;
    }
    let fl = v & VFLAG;
    let raw = v & ~VFLAG;
    if raw >= base && raw < end {
        return fl | base + inv[(raw - base) as usize];
    }
    return v;
}

// Intra-block list scheduler that overlaps long-latency `O_FDIV`/`O_FSQRT` chains up to
// `FSCHED_EXP_CAP` live ops while capping general register pressure at `FSCHED_CAP`.
// Preserves exact SSA def-use, same-base memory alias, and volatile/call/barrier ordering;
// remaps in-block value IDs, pool lists, edges, and `Body.scopes` when instruction order changes.
fn schedule_fp_chains(b: &mut Body, ptr: u32) bool {
    const FSCHED_CAP: usize = 6;
    const FSCHED_EXP_CAP: usize = 10;
    const FSCHED_MAX: usize = 1024;
    let mut any_changed = false;
    let mut edges = Vector::<u32>::new();
    for bi in 0..b.blocks.len() {
        let bk = b.blocks[bi];
        if bk.len <= 6 {
            continue;
        }
        let n = bk.len as usize - 1;
        if n > FSCHED_MAX {
            continue;
        }
        let base = bk.start;
        let end = base + n as u32;
        let mut exp_cnt: u32 = 0;
        for k in 0..n {
            let op = b.insts[base as usize + k].op;
            if op == O_FDIV || op == O_FSQRT {
                exp_cnt += 1;
            }
        }
        if exp_cnt < 2 {
            continue;
        }
        // Phase 1: build intra-block SSA def-use and conservative memory/barrier dependency DAG.
        let mut p_head = Vector::<u32>::new();
        let mut p_to = Vector::<u32>::new();
        let mut p_next = Vector::<u32>::new();
        let mut s_head = Vector::<u32>::new();
        let mut s_to = Vector::<u32>::new();
        let mut s_next = Vector::<u32>::new();
        let mut u_head = Vector::<u32>::new();
        let mut u_to = Vector::<u32>::new();
        let mut u_next = Vector::<u32>::new();
        let mut npred = Vector::<u32>::new();
        let mut used_in = Vector::<u32>::new();
        let mut seen = Vector::<u32>::new();
        fill(&mut p_head, n, NONE);
        fill(&mut s_head, n, NONE);
        fill(&mut u_head, n, NONE);
        fill(&mut npred, n, 0u32);
        fill(&mut used_in, n, 0u32);
        fill(&mut seen, n, NONE);
        let mut mem_base = Vector::<Value>::new();
        let mut mem_off = Vector::<i64>::new();
        let mut mem_sz = Vector::<i64>::new();
        let mut loads = Vector::<usize>::new();
        let mut stores = Vector::<usize>::new();
        let mut last_bar: usize = NONE as usize;
        fill(&mut mem_base, n, VNONE);
        fill(&mut mem_off, n, 0i64);
        fill(&mut mem_sz, n, 0i64);
        let mut ops = Vector::<Value>::new();
        for k in 0..n {
            let t = b.insts[base as usize + k];
            ops.truncate(0);
            let f = op_form(t.op);
            if lv::operand_a(f) {
                ops.push(t.a);
            }
            if lv::operand_b(f) {
                ops.push(t.b);
            }
            if lv::operand_c(f) {
                ops.push(t.c);
            }
            if f == F_CALL || f == F_CALLIND {
                for q in 0..t.aux as u32 {
                    ops.push(b.pool[(t.c + q) as usize]);
                }
            } else if f == F_VOP || f == F_ASM {
                for q in 0..t.b {
                    ops.push(b.pool[(t.a + q) as usize]);
                }
            }
            for oi in 0..ops.len() {
                let raw = ops[oi] & ~VFLAG;
                if ops[oi] == VNONE || (ops[oi] & VPARAM) != 0 || raw < base || raw >= end {
                    continue;
                }
                let p = (raw - base) as usize;
                if seen[p] != k as u32 {
                    seen[p] = k as u32;
                    let pe = p_to.len() as u32;
                    p_to.push(p as u32);
                    p_next.push(p_head[k]);
                    p_head[k] = pe;
                    let se = s_to.len() as u32;
                    s_to.push(k as u32);
                    s_next.push(s_head[p]);
                    s_head[p] = se;
                    let ue = u_to.len() as u32;
                    u_to.push(k as u32);
                    u_next.push(u_head[p]);
                    u_head[p] = ue;
                    npred[k] += 1;
                    used_in[p] += 1;
                }
            }
            if fsched_pure_notrap(t.op) {
                continue;
            }
            let add_dep = |src: usize, dst: usize, seen: &mut Vector<u32>, p_to: &mut Vector<u32>, p_next: &mut Vector<
                u32
            >, p_head: &mut Vector<u32>, s_to: &mut Vector<u32>, s_next: &mut Vector<u32>, s_head: &mut Vector<u32>, npred: &mut Vector<
                u32
            >| {
                if seen[src] != dst as u32 {
                    seen[src] = dst as u32;
                    let pe = p_to.len() as u32;
                    p_to.push(src as u32);
                    p_next.push(p_head[dst]);
                    p_head[dst] = pe;
                    let se = s_to.len() as u32;
                    s_to.push(dst as u32);
                    s_next.push(s_head[src]);
                    s_head[src] = se;
                    npred[dst] += 1;
                }
            };
            if (t.op == O_LOAD || t.op == O_STORE) && (t.aux & MEM_VOLATILE) == 0 {
                let (mb, mo) = address(b, t);
                let ms = if t.op == O_LOAD {
                    type_bytes(t.ty, ptr) as i64
                } else {
                    type_bytes(b.type_of(t.b), ptr) as i64
                };
                mem_base[k] = mb;
                mem_off[k] = mo;
                mem_sz[k] = ms;
                if last_bar != NONE as usize {
                    add_dep(
                        last_bar,
                        k,
                        &mut seen,
                        &mut p_to,
                        &mut p_next,
                        &mut p_head,
                        &mut s_to,
                        &mut s_next,
                        &mut s_head,
                        &mut npred,
                    );
                }
                for si in 0..stores.len() {
                    let s = stores[si];
                    let alias = mb == VNONE || mem_base[s] == VNONE || mb != mem_base[s] || mo < mem_off[s] + mem_sz[s] && mem_off[s] < mo + ms;
                    if alias {
                        add_dep(
                            s,
                            k,
                            &mut seen,
                            &mut p_to,
                            &mut p_next,
                            &mut p_head,
                            &mut s_to,
                            &mut s_next,
                            &mut s_head,
                            &mut npred,
                        );
                    }
                }
                if t.op == O_STORE {
                    for li in 0..loads.len() {
                        let l = loads[li];
                        let alias = mb == VNONE || mem_base[l] == VNONE || mb != mem_base[l] || mo < mem_off[l] + mem_sz[l] && mem_off[l] < mo + ms;
                        if alias {
                            add_dep(
                                l,
                                k,
                                &mut seen,
                                &mut p_to,
                                &mut p_next,
                                &mut p_head,
                                &mut s_to,
                                &mut s_next,
                                &mut s_head,
                                &mut npred,
                            );
                        }
                    }
                    stores.push(k);
                } else {
                    loads.push(k);
                }
            } else {
                if last_bar != NONE as usize {
                    add_dep(
                        last_bar,
                        k,
                        &mut seen,
                        &mut p_to,
                        &mut p_next,
                        &mut p_head,
                        &mut s_to,
                        &mut s_next,
                        &mut s_head,
                        &mut npred,
                    );
                }
                for si in 0..stores.len() {
                    add_dep(
                        stores[si],
                        k,
                        &mut seen,
                        &mut p_to,
                        &mut p_next,
                        &mut p_head,
                        &mut s_to,
                        &mut s_next,
                        &mut s_head,
                        &mut npred,
                    );
                }
                for li in 0..loads.len() {
                    add_dep(
                        loads[li],
                        k,
                        &mut seen,
                        &mut p_to,
                        &mut p_next,
                        &mut p_head,
                        &mut s_to,
                        &mut s_next,
                        &mut s_head,
                        &mut npred,
                    );
                }
                last_bar = k;
                loads.truncate(0);
                stores.truncate(0);
            }
        }
        // Phase 2: mark backward slices feeding `O_FDIV`/`O_FSQRT` and run register-aware list scheduling.
        let mut head = Vector::<bool>::new();
        let mut exp_w = Vector::<usize>::new();
        fill(&mut head, n, false);
        fill(&mut exp_w, n, 0usize);
        let mut k_rev = n;
        while k_rev > 0 {
            k_rev -= 1;
            let inst_k = b.insts[base as usize + k_rev];
            let op = inst_k.op;
            let mut has_h_user = false;
            let mut e = u_head[k_rev];
            while e != NONE {
                if head[u_to[e as usize] as usize] {
                    has_h_user = true;
                    break;
                }
                e = u_next[e as usize];
            }
            let is_exp_extr = op == O_VEXTRACT && inst_k.a != VNONE && (inst_k.a & (VPARAM | VFLAG)) == 0 && inst_k.a >= base && inst_k.a < end && (b.insts[inst_k.a as usize].op == O_FDIV || b.insts[inst_k.a as usize].op == O_FSQRT);
            let is_exp = op == O_FDIV || op == O_FSQRT || is_exp_extr;
            if is_exp && !has_h_user {
                exp_w[k_rev] = if is_vec(inst_k.ty) {
                    lanes(inst_k.ty) as usize
                } else {
                    1usize
                };
            }
            head[k_rev] = is_exp || has_h_user;
        }
        let mut rem_users = Vector::<u32>::new();
        rem_users.extend_copy(&used_in);
        let mut ready = Vector::<usize>::new();
        for k in 0..n {
            if npred[k] == 0 {
                ready.push(k);
            }
        }
        let mut live: usize = 0;
        let mut exp_live: usize = 0;
        let mut order = Vector::<u32>::new();
        while ready.len() != 0 {
            let mut best_ri: usize = NONE as usize;
            let mut best_k: usize = 0;
            let mut best_pri = false;
            let mut best_delta: i32 = 1000000;
            let want_head = exp_live < FSCHED_EXP_CAP;
            for ri in 0..ready.len() {
                let r = ready[ri];
                let rpri = if want_head {
                    head[r]
                } else {
                    !head[r]
                };
                let mut delta: i32 = 0;
                if !want_head && live >= FSCHED_CAP {
                    if used_in[r] > 0 {
                        delta += 1;
                    }
                    let mut e = p_head[r];
                    while e != NONE {
                        let p = p_to[e as usize] as usize;
                        if rem_users[p] == 1 {
                            let mut ue = u_head[p];
                            while ue != NONE {
                                if u_to[ue as usize] as usize == r {
                                    delta -= 1;
                                    break;
                                }
                                ue = u_next[ue as usize];
                            }
                        }
                        e = p_next[e as usize];
                    }
                }
                if best_ri == NONE as usize || rpri && !best_pri || rpri == best_pri && (!want_head && live >= FSCHED_CAP && delta < best_delta || (want_head || live < FSCHED_CAP || delta == best_delta) && r < best_k) {
                    best_ri = ri;
                    best_k = r;
                    best_pri = rpri;
                    best_delta = delta;
                }
            }
            let last_r = ready.pop().unwrap();
            if best_ri < ready.len() {
                ready[best_ri] = last_r;
            }
            order.push(best_k as u32);
            let mut e = p_head[best_k];
            while e != NONE {
                let p = p_to[e as usize] as usize;
                let mut is_data = false;
                let mut ue = u_head[p];
                while ue != NONE {
                    if u_to[ue as usize] as usize == best_k {
                        is_data = true;
                        break;
                    }
                    ue = u_next[ue as usize];
                }
                if is_data && rem_users[p] > 0 {
                    rem_users[p] -= 1;
                    if rem_users[p] == 0 {
                        live -= 1;
                        exp_live -= exp_w[p];
                    }
                }
                e = p_next[e as usize];
            }
            if used_in[best_k] > 0 {
                live += 1;
                exp_live += exp_w[best_k];
            }
            let mut se = s_head[best_k];
            while se != NONE {
                let su = s_to[se as usize] as usize;
                npred[su] -= 1;
                if npred[su] == 0 {
                    ready.push(su);
                }
                se = s_next[se as usize];
            }
        }
        if order.len() != n {
            continue;
        }
        let mut same = true;
        for j in 0..n {
            if order[j] as usize != j {
                same = false;
                break;
            }
        }
        if same {
            continue;
        }
        // Phase 3: permute block instructions/locs/inl in place and remap all references across the body.
        let mut inv = Vector::<u32>::new();
        fill(&mut inv, n, 0u32);
        let mut new_insts = Vector::<Inst>::new();
        let mut new_locs = Vector::<u32>::new();
        let mut new_inl = Vector::<u32>::new();
        let has_inl = b.inl.len() != 0;
        for j in 0..n {
            let old_k = order[j] as usize;
            inv[old_k] = j as u32;
            new_insts.push(b.insts[base as usize + old_k]);
            new_locs.push(b.locs[base as usize + old_k]);
            if has_inl {
                new_inl.push(b.inl[base as usize + old_k]);
            }
        }
        for j in 0..n {
            b.insts[base as usize + j] = new_insts[j];
            b.locs[base as usize + j] = new_locs[j];
            if has_inl {
                b.inl[base as usize + j] = new_inl[j];
            }
        }
        let mut pool_done = Vector::<bool>::new();
        fill(&mut pool_done, b.pool.len(), false);
        for i in 0..b.insts.len() {
            let mut t = b.insts[i];
            let f = op_form(t.op);
            if lv::operand_a(f) {
                t.a = fsched_remap_val(t.a, base, end, &inv);
            }
            if lv::operand_b(f) {
                t.b = fsched_remap_val(t.b, base, end, &inv);
            }
            if lv::operand_c(f) {
                t.c = fsched_remap_val(t.c, base, end, &inv);
            }
            b.insts[i] = t;
            if f == F_CALL || f == F_CALLIND {
                for q in 0..t.aux as u32 {
                    let idx = (t.c + q) as usize;
                    if !pool_done[idx] {
                        pool_done[idx] = true;
                        b.pool[idx] = fsched_remap_val(b.pool[idx], base, end, &inv);
                    }
                }
            } else if f == F_VOP || f == F_ASM {
                for q in 0..t.b {
                    let idx = (t.a + q) as usize;
                    if !pool_done[idx] {
                        pool_done[idx] = true;
                        b.pool[idx] = fsched_remap_val(b.pool[idx], base, end, &inv);
                    }
                }
            } else if f == F_JMP || f == F_BR || f == F_SWITCH {
                b.succ_edges(t, &mut edges);
                for ei in 0..edges.len() {
                    let e = edges[ei];
                    for q in 0..b.edge_nargs(e) {
                        let idx = (e + 2 + q) as usize;
                        if !pool_done[idx] {
                            pool_done[idx] = true;
                            b.pool[idx] = fsched_remap_val(b.pool[idx], base, end, &inv);
                        }
                    }
                }
            }
        }
        for si in 0..b.scopes.len() {
            let sc = b.scopes[si];
            let nr = fsched_remap_val(sc.root, base, end, &inv);
            if nr != sc.root {
                b.scopes[si] = Scope { site: sc.site, group: sc.group, root: nr };
            }
        }
        any_changed = true;
    }
    return any_changed;
}

const CPU_VEC_FLAGS: u32 = CPU_VROUND | CPU_SSE41 | CPU_VTBL | CPU_ADDSUB | CPU_FMA | CPU_RELAXED | CPU_VPRED | CPU_VNNI | CPU_DOT_SUM;

const fn tier_adds_vec(lo: Cpu, hi: Cpu) bool {
    if hi.vector > lo.vector || hi.half > lo.half {
        return true;
    }
    if (hi.vec_bits & ~lo.vec_bits) != 0 || (hi.vec_mulw & ~lo.vec_mulw) != 0 || (hi.vec_dot & ~lo.vec_dot) != 0 {
        return true;
    }
    if hi.vec_perm3 != 0 && hi.vec_perm3 != lo.vec_perm3 {
        return true;
    }
    return (hi.flags() & ~lo.flags() & CPU_VEC_FLAGS) != 0;
}

const fn has_vec_tier(base: Cpu, tiers: &Vector<SimdTier>) bool {
    for k in 0..tiers.len() {
        if tier_adds_vec(base, tiers[k].cpu) {
            return true;
        }
    }
    return false;
}

pub(package) const fn vec_codegen_differs(b: &Body, lo: Cpu, hi: Cpu) bool {
    if lo == hi {
        return false;
    }
    if !lo.within(hi) {
        return true;
    }
    let df = hi.flags() & ~lo.flags();
    let vdot_diff = (hi.vec_dot & ~lo.vec_dot) != 0 || (df & (CPU_VNNI | CPU_DOT_SUM)) != 0;
    let vpred_diff = (df & CPU_VPRED) != 0;
    let vfma_diff = (df & CPU_FMA) != 0;
    let vsse_diff = (df & (CPU_SSE41 | CPU_VTBL | CPU_VROUND | CPU_ADDSUB)) != 0 || (hi.vec_mulw & ~lo.vec_mulw) != 0 || (hi.vec_bits & ~lo.vec_bits) != 0 || hi.vec_perm3 != lo.vec_perm3 || hi.half != lo.half;
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        let op = t.op;
        if is_vec(t.ty) && type_bytes(t.ty, 8) > lo.vector {
            return true;
        }
        if op == O_STORE && t.b != VNONE {
            let st = b.type_of(t.b);
            if is_vec(st) && type_bytes(st, 8) > lo.vector {
                return true;
            }
        }
        if (op == O_VDOT || op == O_VSUMW) && vdot_diff {
            return true;
        }
        if vpred_diff && vop_is_pred(t) {
            return true;
        }
        if op == O_FMA && is_vec(t.ty) && vfma_diff {
            return true;
        }
        if vsse_diff {
            if op == O_VOP || op == O_VMULW || op == O_VSUMW || op == O_VCMP || op == O_VSEL || op == O_VEXTRACT || op == O_VINSERT || op == O_VUNZIP || op == O_VZIPLO || op == O_VZIPHI {
                return true;
            }
            if is_vec(t.ty) && (op == O_MUL || op == O_SEXT || op == O_ZEXT || op == O_TRUNC || op == O_SPLAT) {
                return true;
            }
        }
    }
    return false;
}

const fn slp_tier_worth(lo: &Body, hi: &Body, cmp_cpu: Cpu) bool {
    let mut vops: u32 = 0;
    let mut vcompute: u32 = 0;
    let mut wider_compute = false;
    let mut has_call = false;
    for i in 0..hi.insts.len() {
        let t = hi.insts[i];
        if t.op == O_CALL || t.op == O_CALLIND || t.op == O_SYS || t.op == O_ASM {
            has_call = true;
        } else if t.op != O_SPLAT && t.op != O_WCONST && t.op != O_BITCAST && (is_vec(t.ty) || t.op == O_STORE && is_vec(
            hi.type_of(t.b),
        )) {
            vops += 1;
            if t.op != O_LOAD && t.op != O_STORE {
                vcompute += 1;
                if is_vec(t.ty) && type_bytes(t.ty, 8) > cmp_cpu.vector {
                    wider_compute = true;
                }
            }
        }
    }
    if vcompute == 0 {
        return false;
    }
    if wider_compute && !has_call {
        return vops >= 4;
    }
    let min_vops: u32 = ast::pick(has_call, 8u32, 4u32);
    return vops >= min_vops && hi.insts.len() + 4 <= lo.insts.len();
}

const fn has_simd_lv_sym(p: &Package, b: &Body) bool {
    for i in 0..b.syms.len() {
        if p.spell(p.syms[b.syms[i] as usize].name) == "__sc_simd_lv" {
            return true;
        }
    }
    return false;
}

fn has_entry_pred_run(b: &Body) bool {
    let mut edges = Vector::<u32>::new();
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        if bk.len == 0 {
            continue;
        }
        b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut edges);
        for ei in 0..edges.len() {
            if b.edge_target(edges[ei]) == 0 {
                return true;
            }
        }
    }
    return false;
}

fn retarget_self_calls(b: &mut Body, orig_sym: u32, clone_sym: u32) {
    let mut clone_local = NONE;
    for i in 0..b.insts.len() {
        let t = b.insts[i];
        if t.op == O_CALL && b.syms[t.a as usize] == orig_sym {
            if clone_local == NONE {
                clone_local = b.syms.len() as u32;
                b.syms.push(clone_sym);
            }
            b.insts.index_mut(i).a = clone_local;
        }
    }
}

fn body_sym(b: &mut Body, sym: u32) u32 {
    for i in 0..b.syms.len() {
        if b.syms[i] == sym {
            return i as u32;
        }
    }
    b.syms.push(sym);
    return b.syms.len() as u32 - 1;
}

fn wrap_dispatch(pk: &Package, b: &mut Body, lv_sym: u32, tiers: &Vector<(u8, bool, u32)>, o: &mut Opt) {
    let orig_nb = b.blocks.len();
    let nt = tiers.len();
    if orig_nb == 0 || nt == 0 || b.sig == NONE {
        return;
    }
    let old_b0 = b.blocks[0];
    let np = old_b0.param_len as u32;
    let pstart = old_b0.param_start;
    let has_inl = b.inl.len() != 0;
    let has_counts = b.counts.len() == orig_nb;
    let entry_cnt = if has_counts {
        b.counts[0]
    } else {
        0u64
    };
    let mut edges = Vector::<u32>::new();
    let mut edge_done = Vector::<bool>::new();
    edge_done.resize_default(b.pool.len());
    for k in 0..orig_nb {
        let bk = b.blocks[k];
        if bk.len == 0 {
            continue;
        }
        b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut edges);
        for ei in 0..edges.len() {
            let e = edges[ei] as usize;
            if !edge_done[e] {
                edge_done[e] = true;
                b.pool[e] += 1;
            }
        }
    }
    let mut new_blocks = Vector::<Block>::with_capacity(orig_nb + 1 + (nt - 1) + nt);
    new_blocks.push(Block { start: 0, len: 0, param_start: pstart, param_len: old_b0.param_len, flags: 0 });
    for k in 0..orig_nb {
        let mut bk = b.blocks[k];
        if k == 0 {
            bk.param_start = 0;
            bk.param_len = 0;
        }
        new_blocks.push(bk);
    }
    b.blocks = new_blocks;
    if has_counts {
        let mut new_counts = Vector::<u64>::with_capacity(orig_nb + 1 + (nt - 1) + nt);
        new_counts.push(entry_cnt);
        for k in 0..orig_nb {
            new_counts.push(b.counts[k]);
        }
        b.counts = new_counts;
    }
    let check_base = b.blocks.len() as u32;
    for _ in 1..nt {
        b.blocks.push(Block { start: 0, len: 0, param_start: 0, param_len: 0, flags: 0 });
        if has_counts {
            b.counts.push(entry_cnt);
        }
    }
    let take_base = b.blocks.len() as u32;
    for _ in 0..nt {
        b.blocks.push(Block { start: 0, len: 0, param_start: 0, param_len: 0, flags: 0 });
        if has_counts {
            b.counts.push(entry_cnt);
        }
    }
    let lv_local = body_sym(b, lv_sym);
    let empty_args = Vector::<Value>::new();
    let mut ps = Vector::<Value>::with_capacity(np as usize);
    for q in 0..np {
        ps.push(VPARAM | pstart + q);
    }
    let ret = b.pool[b.sig as usize + 2];
    let rty = ast::pick((ret & AGG) != 0, T_NONE, (ret & 0xFF) as u8);
    b.begin(0);
    let la = b.emit(Inst { op: O_SYMADDR, ty: T_PTR, aux: 0, a: lv_local, b: 0, c: VNONE }, 0);
    let lvl = b.emit(Inst { op: O_ALOAD, ty: T_I8, aux: MO_RELAXED, a: la, b: VNONE, c: 0 }, 0);
    for i in 0..nt {
        if i != 0 {
            b.begin(check_base + (i - 1) as u32);
        }
        let (lev, cmp_eq, _) = tiers[i];
        let kv = b.emit(Inst { op: O_ICONST, ty: T_I8, aux: 0, a: lev, b: 0, c: VNONE }, 0);
        let cmp = b.emit(Inst { op: O_ICMP, ty: T_I8, aux: ast::pick(cmp_eq, C_EQ, C_UGE), a: lvl, b: kv, c: VNONE }, 0);
        let e_take = b.edge(take_base + i as u32, empty_args[0..0]);
        let next_blk = if i + 1 < nt {
            check_base + i as u32
        } else {
            1u32
        };
        let e_fall = b.edge(next_blk, empty_args[0..0]);
        let _ = b.emit(Inst { op: O_BR, ty: T_NONE, aux: 0, a: cmp, b: e_take, c: e_fall }, 0);
    }
    for i in 0..nt {
        let (_, _, csym) = tiers[i];
        let c_local = body_sym(b, csym);
        b.begin(take_base + i as u32);
        let at = b.pool_list(ps[0..ps.len()]);
        let call = b.emit(Inst { op: O_CALL, ty: rty, aux: np as u16, a: c_local, b: b.sig, c: at }, 0);
        let _ = b.emit(
            Inst { op: O_RET, ty: T_NONE, aux: 0, a: ast::pick(rty != T_NONE, call, VNONE), b: VNONE, c: VNONE },
            0,
        );
    }
    if has_inl {
        while b.inl.len() < b.insts.len() {
            b.inl.push(0);
        }
    }
    o.renumber(pk, b);
}
