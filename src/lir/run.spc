// The LIR optimizer's job graph (`Run`): the bodies, the facts the inliner reads of each, the jobs that
// optimize them (`Run::job`, the passes of `lir::opt`) and their results between builds (`lir::ocache`).
// The bodies live in this file's `Run` alone: a pass reaches the run only through `opt::Pools`, and a job
// reaches the other jobs' results only through `ocache::Reads`, which notes each read for the job's
// entry.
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

/// The optimization of a package's bodies as a job graph: `new` takes the bodies, `job` optimizes one,
/// `finish` gives them back. Callees go first: each body inlines the callees that fit the inline
/// budget (`lir::inline`), goes through `Opt::run`, then `Opt::loop_opts`. A body's level is one more
/// than its callees' that may inline (0 without any; a call back into a body the walk is inside does not
/// count), and a body inlines only bodies of a lower level, so each body waits for its direct callees of
/// a lower level (`edges`), and for the callees of a lower level its copies brought before it inlines
/// them (`warm_copies`, `await_marked`), each done as in the serial order: the result does not depend on
/// the schedule. A body of a unit `sealed` marks (by unit) inlines into bodies of its unit only.
pub(package) struct Run {
    /// One edge per callee a body waits for: `callee << 32 | caller`, each pair once.
    pub(package) edges: Vector<u64>,
    /// The bodies by level: a serial order every edge runs forward in.
    pub(package) order: Vector<u32>,
    /// Per body, whether its job finished (`0` = pending, `1` = done; held bodies start at `1`).
    fin: UnsafeCell<Vector<u8>>,
    fin_waiters: atm::Atomic<u32>,
    fin_mu: psync::Mutex<u32>,
    fin_cv: psync::Condvar,
    pk: *const Package,
    bodies: UnsafeCell<Vector<Body>>,
    // The first held body (`Package.held`), the body count without any.
    held: u32,
    // Per body, its direct calls before optimization, as bodies in instruction order (`calls_of`):
    // `calls[call_at[k]..call_at[k + 1]]`.
    call_at: Vector<u32>,
    calls: Vector<u32>,
    // Per body, the parameters whose memory a call of it may write (`effects`).
    wargs: Vector<u64>,
    shape: Vector<bool>,
    pre_insts: Vector<u32>,
    always: Vector<bool>, // per body, whether its function is `@always_inline` (`Sym.always`)
    // Per body, whether its one call is the only reference the package makes to it, and only its own
    // unit may name it (`Sym.internal` or local, not `@used`): its copy there replaces it, so it inlines
    // whatever its size (`il::IL_SOLE`), as LLVM's bonus for the last call of a local function does.
    sole: Vector<bool>,
    pre_rare: Vector<bool>,
    unit: Vector<u32>,
    bunit: Vector<u32>, // per body, its function's `Sym.unit` (NONE: none)
    bsym: Vector<u32>, // per body, its function's symbol (the last that names it; NONE: none)
    pub(package) level: Vector<u32>,
    // Per body, the body of its class it copies (`duplicates`), NONE for the one that runs the passes.
    dup: Vector<u32>,
    // Per body, whether a caller may inline it: written by the body's job, read by its callers' jobs.
    ok: UnsafeCell<Vector<u8>>, // per body, its inliner facts (`il::facts`; 0: callers may not inline it)
    // Per body, its post-optimization summary (`BodySum`): written by the body's job, read by callers via `oc::Reads`.
    sums: UnsafeCell<Vector<BodySum>>,
    // Per body, its immutable pre-optimization seeded summary (`Body.seed_ret_*`), safe to read across same-SCC calls.
    seed_sums: Vector<BodySum>,
    // Per body whose loop transforms or packing made vectors, or whose wide vectors split while a caller
    // may hold them whole, its final form: `bodies` holds the form before them, which callers inline
    // (`job`), until `finish` swaps the two (`take_inlined`). Boxed: few
    // bodies have one, and the table holds a pointer per body.
    finals: UnsafeCell<Vector<Option<Box<Body>>>>,
    inline: bool,
    cf: Config,
    // `SC_LIR_PRINT`: each optimized body whose function's name holds it prints to stderr (a debugging aid).
    print: String,
    // `SC_VEC_REPORT=1`: each loop the vectorizer left prints its location and why (a debugging aid).
    report: bool,
    // `--opt-report`: optional machine-readable report sink; null when off.
    opt_rep: *const optr::Report,
    // Per body whose `shape[k]` is false, why (`il::not_ok_reason`); populated once in `set_opt_report`.
    shape_why: Vector<str<'static>>,
    // The scratch the jobs share (`opt::Pools`), the only part of the run a pass reaches.
    pools: Pools,
    // One pinned scratch per fixed worker (`0..nworkers`), indexed by `worker_id` with zero locks.
    worker_sc: UnsafeCell<Vector<Option<Box<Scratch>>>>,
    // The results of the earlier build's jobs, and this build's for the next (`use_cache`); the jobs that
    // took one.
    oc: oc::Cache,
    reused: atm::Atomic<u32>,
    // `SC_OPT_CACHE_VERIFY=1`: a job whose entry serves runs the passes too and checks it (`check`).
    verify: bool,
    // `SC_LIR_TV=1`: validate eligible acyclic bodies before/after optimization via `lir::tv`.
    tv: bool,
    tv_stats: bool,
    tv_proved: UnsafeCell<u32>,
    tv_skipped: UnsafeCell<u32>,
    tv_timeout: UnsafeCell<u32>,
    // The keys hash the line rows' values (`ch::body_hash`): with debug information, which reads them, or
    // with a constant-time body, whose check reports them (`lir::ct`).
    lines: bool,
    // Keep full post-opt metadata (`inl`, `owned`, `lines`) for debugging/text/eval/report aids.
    keep_meta: bool,
    // Global PGO hot-site block count threshold (99% cumulative execution cutoff; 0 when no PGO counts).
    pgo_hot: u64,
}

// `Run::use_cache` hashes every setting of a package: a field added to it is added there. (The dyn
// tables' facts, `Package::dyn_used`, `dyn_own` and `dyn_tabs`, the native IPRA tables,
// `ipra_clob`, `ipra_owner`, `ipra_scc` and `ipra_avoid`, and `wasm_mv` are no setting: no pass reads them.)
static_assert(sizeof(usize) != 8 || sizeof(Package) == 1224, "use_cache hashes every setting of a package");

// The result of an earlier build's job (`Run::cached`): the form callers inline, the final form, the
// inliner facts, the post-opt summary, the hash of what callers read of them and the entry's place.
struct Cached {
    main: Body,
    fin: Option<Box<Body>>,
    ok: u8,
    sum: BodySum,
    out: u128,
    place: oc::Place,
}

extend Run {
    /// The job graph of `pk`'s bodies under `cf`; `pk` keeps no body until `finish`.
    pub(package) fn new(pk: &mut Package, sealed: &Vector<bool>, cf: Config) Run {
        direct_calls(pk);
        specialize(pk);
        // The jobs hold the bodies for the whole phase: in a table of about their count (the merges reserve
        // it, `lir_reserve`), not one that grew by doubling.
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
        // External read-only C library calls (`def == NONE`) never write memory, preempt, or
        // capture non-returned pointer arguments (ISO C17 7.24.4, 7.24.6). Keep `FX_STALL` so
        // calls are never hoisted above pointer validity guards or removed as dead.
        // User-supplied external summaries (`Package.ext_sums`) take precedence over defaults.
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
                }
            }
        }
        calls_of(pk, &bodies, held, &mut cs, cf.jobs);
        let mut wargs = Vector::<u64>::new();
        let mut esc = Vector::<u64>::new();
        let mut sp = Vector::<u64>::new();
        let mut sp_at = Vector::<u32>::new();
        let fx = effects(pk, &bodies, &cs, &mut wargs, &mut esc, &mut sp, &mut sp_at, cf.jobs);
        // Per body, its count, then its parameters' ranges.
        pk.spans.truncate(0);
        for s in 0..pk.syms.len() {
            let d = pk.syms[s].def;
            pk.syms.index_mut(s).span = NONE;
            if pk.syms[s].kind == SK_FUNC && d == NONE && pk.ext_summary(s as u32).is_none() && pk.isa.len() != 0 && intrin::pure(
                pk.isa,
                pk.spell(pk.syms[s].name),
            ) {
                // An intrinsic that computes from its arguments alone.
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
        // A function whose address appears in any data relocation (dyn table, static fn ptr) is not sole.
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
        let mut ok = Vector::<u8>::with_capacity(n);
        ok.resize_default(n);
        let mut unit = Vector::<u32>::with_capacity(n);
        let mut bunit = Vector::<u32>::with_capacity(n);
        for _ in 0..n {
            unit.push(NONE);
            bunit.push(NONE);
        }
        // The inliner's shape test of each body below `held` under its function's symbol (the last one
        // that names it), by chunks of bodies on worker threads.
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
                if sy.unit < sealed.len() as u32 && sealed[sy.unit as usize] {
                    unit[sy.def as usize] = sy.unit;
                }
            }
        }
        // Pre-optimization instruction counts for `levels()` so clean and held-TU builds order SCCs identically.
        let mut pre_insts = Vector::<u32>::with_capacity(n);
        for k in 0..held as usize {
            pre_insts.push(bodies[k].insts.len() as u32);
        }
        // A held body's facts are the ones its unit's build found.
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
        // The bodies by level: a counting sort, stable by index.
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
        // Counted, then listed.
        let mut seen = Vector::<u32>::new();
        let mut edges = Vector::<u64>::new();
        let ne = waits(n, &call_at, &calls, &level, &mut seen, &mut edges, false);
        edges.reserve_exact(ne);
        let _ = waits(n, &call_at, &calls, &level, &mut seen, &mut edges, true);
        let mut bsym = owner;
        for k in held as usize..n {
            bsym.push(hd.syms[k - held as usize]);
        }
        // Top-down interprocedural coldness (`pre_rare`) and uniform caller scalar/nonnull arg facts
        // before `duplicates`, `key_of`, and `Run::job`: cold-only `pkg_internal` callees skip speed-mode
        // unrolling/vectorization/aggressive inlining, and uniform call-site bounds fold inside `Run::job`.
        let mut pre_rare = Vector::<bool>::new();
        pre_rare_callees(p, &bodies, held, &order, &bsym, &mut pre_rare);
        prop_top_down(p, &mut bodies, held, &bsym);
        // Each copy waits for its class's first body: an edge forward in `order`, which keeps the bodies
        // of a level by index.
        let dup = duplicates(p, &bodies, held, &bsym, &shape, &always, &sole, &pre_rare, &bunit, &unit, &level, cf.jobs);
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
        for _ in 0..n {
            finals.push(Option::<Box<Body>>::None);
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
        return Run {
            edges: edges,
            order: order,
            pk: pkp,
            bodies: UnsafeCell::<Vector<Body>>::new(bodies),
            finals: UnsafeCell::<Vector<Option<Box<Body>>>>::new(finals),
            held: held,
            call_at: call_at,
            calls: calls,
            wargs: wargs,
            shape: shape,
            pre_insts: pre_insts,
            unit: unit,
            always: always,
            sole: sole,
            pre_rare: pre_rare,
            bunit: bunit,
            bsym: bsym,
            level: level,
            dup: dup,
            ok: UnsafeCell::<Vector<u8>>::new(ok),
            sums: UnsafeCell::<Vector<BodySum>>::new(sums),
            seed_sums: seed_sums,
            fin: UnsafeCell::<Vector<u8>>::new(fin),
            fin_waiters: atm::Atomic::<u32>::new(0u32),
            fin_mu: psync::Mutex::<u32>::new(0),
            fin_cv: psync::Condvar::new(),
            // SC_LIR_INLINE=0 inlines nothing (a debugging aid).
            inline: !stdlib::env_is("SC_LIR_INLINE", "0"),
            cf: cf,
            print: print,
            report: report,
            opt_rep: null,
            pools: Pools::new(nworkers),
            worker_sc: UnsafeCell::<Vector<Option<Box<Scratch>>>>::new(worker_sc),
            oc: oc::Cache::off(),
            reused: atm::Atomic::<u32>::new(0),
            verify: stdlib::env_is("SC_OPT_CACHE_VERIFY", "1"),
            tv: tv::enabled(),
            tv_stats: stdlib::env_is("SC_LIR_TV_STATS", "1"),
            tv_proved: UnsafeCell::<u32>::new(0),
            tv_skipped: UnsafeCell::<u32>::new(0),
            tv_timeout: UnsafeCell::<u32>::new(0),
            lines: keep_lines,
            keep_meta: keep_meta,
            pgo_hot: pgo_hot,
        };
    }

    /// Attach an `--opt-report` sink; disables duplicate-body sharing so each function reports its
    /// own locations and symbol name without changing compiled bytes.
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

    /// Take the results of the jobs of an earlier build whose jobs read what this build's would
    /// (`lir::ocache`): the entries of directory `dir` written under the same settings, the build's `salt`
    /// and the package's and run's own; this build's entries go there. Off while a debugging aid prints from
    /// the jobs.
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
        let n = unsafe (*self.bodies.get()).len();
        self.oc = oc::Cache::open(dir, h.key(), p, n);
        // A held body's result is the one its unit's build made.
        let ok = self.ok.get_ref();
        let sums = self.sums.get_ref();
        for k in self.held as usize..n {
            self.oc.set_out(k as u32, out_hash(p, unsafe &(*self.bodies.get())[k], ok[k], sums[k], self.lines));
        }
    }

    /// The bodies whose jobs run the passes or take an earlier build's result (`use_cache`), and those whose
    /// entry serves (under `SC_OPT_CACHE_VERIFY=1`, checked rather than taken).
    pub(package) fn reuse(self: &Self) (u32, u32) {
        let mut n: u32 = 0;
        for j in 0..self.held as usize {
            n += (self.dup[j] == NONE) as u32;
        }
        return (n, self.reused.load(atm::MemoryOrder::Relaxed));
    }

    /// The estimated work of body `j`'s job: its instruction count (0 for a held body, which has none,
    /// and for a copy).
    pub(package) const fn cost(self: &Self, j: u32) u64 {
        if j >= self.held || self.dup[j as usize] != NONE {
            return 0;
        }
        return (unsafe (*self.bodies.get())[j as usize].insts.len()) as u64;
    }

    /// Optimize body `j`, once every body `edges` makes it wait for is done. Jobs of one `Run` run in
    /// parallel: each writes its own body and `ok` entry, and reads its callees' ones.
    pub(package) fn job(self: &Self, j: u32) {
        self.job_worker(j, 0xFFFFFFFFusize);
    }

    /// Worker-pinned variant of `job`: uses worker `wid`'s dedicated scratch slot with zero locks.
    pub(package) fn job_worker(self: &Self, j: u32, wid: usize) {
        let r = self;
        if j >= r.held {
            return;
        }
        if r.dup[j as usize] != NONE {
            r.copy_of(j);
            return;
        }
        let p = unsafe &*r.pk;
        // The jobs at one level write their own bodies, results and flags at once: through the cells.
        let base = unsafe (*r.bodies.get()).as_mut_ptr();
        prt::preempt_mask_enter();
        let pb = unsafe &mut *(base + j as usize);
        // The body's key and symbols before the passes; an earlier build's result for them when one serves.
        let mut ins = Vector::<u32>::new();
        let key = if r.oc.on {
            r.key_of(p, j, pb, &mut ins)
        } else {
            0u128
        };
        // Under `SC_OPT_CACHE_VERIFY=1` or `SC_LIR_TV=1` the job runs the passes anyway.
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
        // The other jobs' results, read only through `rd`, which notes each one (`lir::ocache`).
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
        // The passes work on the body out of the package, which gets it back at the end at about its size
        // (`take_compact`): the rebuilds swap it with the scratch's spares, whose buffers it then keeps
        // (`recycle`).
        let mut wb = replace(pb, Body::empty());
        let b = &mut wb;
        let rep_on = r.opt_rep != null;
        let mut rep_batch = Vector::<optr::Entry>::new();
        let fn_name = if rep_on && r.bsym[j as usize] != NONE {
            p.spell(p.syms[r.bsym[j as usize] as usize].name)
        } else {
            ""
        };
        r.ready(p, j, &mut sc, true, false);
        if !r.lower_syms_done(p, j, b) {
            r.await_lower_syms(p, j, b);
        }
        r.load_sums(p, j, b, &rd, &mut sc.o);
        // The inliner reads the rare blocks, the loop transforms and the code generators too: marked before
        // the inlining (a copy takes its call's marks) and once the transforms made their blocks.
        sc.o.estimate(p, b);
        sc.il.trace = rep_on;
        sc.il.shape_why = if rep_on {
            &r.shape_why
        } else {
            null
        };
        sc.il.events.truncate(0);
        let cold_fn = r.pre_rare[j as usize];
        let inl_bu = r.cf.inline;
        let c_always = r.bsym[j as usize] != NONE && p.syms[r.bsym[j as usize] as usize].always;
        let acyc1 = sc.o.known_acyclic();
        let inlined = sc.il.run(p, &rd, &r.level, &r.unit, j, r.sole[j as usize], c_always, acyc1, inl_bu, b);
        if rep_on {
            drain_inline(p, fn_name, &mut sc.il.events, &mut rep_batch);
        }
        if inlined {
            if !r.lower_syms_done(p, j, b) {
                r.await_lower_syms(p, j, b);
            }
            r.load_sums(p, j, b, &rd, &mut sc.o);
        }
        let mut tv_before = Option::<Body>::None;
        if r.tv && tv::eligible(b) {
            let mut snap_b = Body::empty();
            b.copy_into(&mut snap_b);
            tv_before = Some(snap_b);
        }
        // The switches as compares and branches, before the first walk, which simplifies them (a test that
        // returns a value on either side returns a select).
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
        // The calls a callee's copy brought from a rare block of the callee that the walk left in a warm one
        // (a branch that folds with the caller's values: a vector known empty grows) inline as the caller's
        // own did. Two runs: the first folds the copies' branches and merges their blocks, the second forwards
        // the memory across the merged blocks (an allocation's pointer stored in a slot, read back).
        let warm = r.inline && warm_copies(b, &mut sc.il.only);
        if warm && !r.marked_done(p, j, b, &sc.il.only) {
            r.await_marked(p, j, b, &sc.il.only);
        }
        if warm {
            sc.il.trace = rep_on;
            sc.il.shape_why = if rep_on {
                &r.shape_why
            } else {
                null
            };
            sc.il.events.truncate(0);
            let acyc2 = sc.o.known_acyclic();
            let more = sc.il.run(p, &rd, &r.level, &r.unit, j, r.sole[j as usize], c_always, acyc2, inl_bu, b);
            if rep_on {
                drain_inline(p, fn_name, &mut sc.il.events, &mut rep_batch);
            }
            sc.il.only.truncate(0);
            if more {
                if !r.lower_syms_done(p, j, b) {
                    r.await_lower_syms(p, j, b);
                }
                r.load_sums(p, j, b, &rd, &mut sc.o);
                sc.o.forget();
                let _ = sc.o.run(p, b, true);
                let _ = sc.o.run(p, b, false);
            }
        }
        // The calls through a method of a constant table the walk read (`fold_ptr`, a known `&dyn`), or through
        // a function address an inlined callee's parameter took, inline as the direct ones did.
        if r.inline && r.direct_known(p, j, b, &mut sc.il.only, &rd) {
            // The memory facts the walk kept know those calls as indirect ones: also when none inlines.
            let known_acyc = sc.o.known_acyclic();
            sc.o.forget();
            sc.il.trace = rep_on;
            sc.il.shape_why = if rep_on {
                &r.shape_why
            } else {
                null
            };
            sc.il.events.truncate(0);
            let more = sc.il.run(p, &rd, &r.level, &r.unit, j, r.sole[j as usize], c_always, known_acyc, inl_bu, b);
            if rep_on {
                drain_inline(p, fn_name, &mut sc.il.events, &mut rep_batch);
            }
            sc.il.only.truncate(0);
            if !r.lower_syms_done(p, j, b) {
                r.await_lower_syms(p, j, b);
            }
            r.load_sums(p, j, b, &rd, &mut sc.o);
            if more {
                let _ = sc.o.run(p, b, true);
            }
        }
        // Re-run switch lowering after optimization/inlining so switches created by `fold_switch_chains`
        // or whose arms simplified into constants/`ptradd` get affine/bitmap/bit-test lowering too.
        let sw_nb2 = b.blocks.len();
        if p.switch_tree && sws::lower(b, p.ptr_bytes, p.switch_tables) {
            sync_switch_counts(b, sw_nb2);
            sc.o.forget();
            let _ = sc.o.run(p, b, true);
        }
        // Post-LIR-inline heap-to-stack conversion: promote non-escaping fixed-size and proven
        // upper-bounded dynamic allocations before `narrow_ints`, `promote_places`, `loop_opts`, and
        // `strip_assumes` so `O_ASSUME` bounds are live and promoted slots immediately scalarize.
        if sc.o.dead_allocs(p, b) {
            let _ = sc.o.run(p, b, true);
        }
        let returned = sc.o.return_slot(p, b);
        if returned {
            let _ = sc.o.run(p, b, true);
        }
        // No walk follows: the rebuilt body is complete, and a walk after it made larger code.
        let _ = sc.o.results_in_place(p, b);
        if sc.o.forward_tail_enum(p, b) {
            let _ = sc.o.run(p, b, true);
        }
        if sc.o.tail_self(p, b, j) {
            let _ = sc.o.run(p, b, true);
        }
        if r.inline && !cold_fn && b.insts.len() as u32 <= il::SELF_PEEL_INIT && sc.il.peel_self(p, j, inl_bu, b) {
            sc.o.forget();
            let _ = sc.o.run(p, b, true);
        }
        let bu = if cold_fn {
            lu::Budgets {
                peel: 0,
                partial: r.cf.loops.partial,
                version: r.cf.loops.version,
                version_checks: r.cf.loops.version_checks,
                unswitch: r.cf.loops.unswitch,
                rotate: r.cf.loops.rotate,
                vector: r.cf.loops.vector,
                interleave: r.cf.loops.interleave,
                fin: r.cf.loops.fin,
            }
        } else {
            r.cf.loops
        };
        if sc.o.narrow_ints(p, b, bu.vector != 0) {
            let _ = sc.o.run(p, b, true);
        }
        if sc.o.split_pairs(p, b) {
            let _ = sc.o.run(p, b, true);
        }
        // A body callers may inline keeps its form before the split of its wide vectors: a caller that
        // compiles for wider registers (`Package.vec_max`: a run-time copy that takes a backend entry made
        // for the build's registers) splits no vector its own registers hold, and a caller of the same
        // registers takes that form when the split one is past the inliner's budget (decided below, on the
        // final form): it splits its copy.
        let vec = p.cpu_of(b).vector;
        let mut wpre = Option::<Body>::None;
        let can_inline_size = il::bounded(b, r.cf.inline) || r.pgo_hot != 0 && il::bounded_pgo(b, r.cf.inline);
        if vec != 0 && r.inline && r.shape[j as usize] && !b.naked && (can_inline_size || r.always[j as usize]) && wd::has_wide(
            b,
            vec,
        ) {
            let mut s = Body::empty();
            b.copy_into(&mut s);
            wpre = Some(s);
        }
        if sc.o.split_wide(p, b) {
            let _ = sc.o.run(p, b, true);
        }
        // The places loops keep in registers, before the loop transforms: a final value then takes a sum
        // that went through memory.
        if sc.o.promote_places(p, b, false) {
            let _ = sc.o.run(p, b, true);
        }
        // A body callers may inline keeps its form before the loop transforms and the packing: when those
        // make vectors or rotate its loops (a rotated loop is no counted one a caller's vectorizer reads),
        // callers inline that form, as LLVM vectorizes after inlining. A caller packs its
        // copy once the copy's slots are values (`lir::promote`), which a vector access of a slot prevents.
        // The copy, only of a body small enough to inline: a larger one that ends with vectors inlines in
        // neither form (`fits`).
        if bu.vector != 0 && sc.o.unnest(p, b) {
            let _ = sc.o.run(p, b, true);
        }
        if bu.vector != 0 && sc.o.merge_heads(p, b) {
            let _ = sc.o.run(p, b, true);
        }
        if bu.vector != 0 && sc.o.sink_heads(p, b) {
            let _ = sc.o.run(p, b, true);
        }
        if bu.vector != 0 && sc.o.pointer_counts(p, b) {
            let _ = sc.o.run(p, b, true);
        }
        let snap = r.inline && r.shape[j as usize] && bu.vector != 0 && !packed(b);
        let want = snap && (il::bounded(b, r.cf.inline) || r.pgo_hot != 0 && il::bounded_pgo(b, r.cf.inline) || r.always[j as usize]);
        // A straight body (`Opt::straight`) keeps this form until the packing, which copies it: that copy
        // serves.
        let straight = want && sc.o.straight(p, b);
        let mut pre = if want && !straight {
            let mut s = replace(&mut sc.o.snap, Body::empty());
            b.copy_into(&mut s);
            Option::<Body>::Some(s)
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
        // A loop a round copied is innermost again for the next one. The rounds' refusals gather per loop.
        sc.o.unr.wide = false;
        sc.o.unr.narrowed = false;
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
        // Then rotation, which moves the exit tests the transforms above read; the loads each iteration
        // starts with leave the rotated loops, so their sums have final values too.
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
        // The final values compute in 128 bits (`lir::loops`): in words too.
        if sc.o.split_pairs(p, b) {
            let _ = sc.o.run(p, b, true);
        }
        // Vectors of mixed lane widths two registers wide, by parts.
        if sc.o.unr.wide && sc.o.split_wide(p, b) {
            let _ = sc.o.run(p, b, true);
        }
        if r.report && sc.o.unr.rejected.len() != 0 {
            r.vec_report(p, &sc.o.unr.rejected);
        }
        if rep_on {
            drain_loops(p, fn_name, &sc.o.unr, &mut rep_batch);
        }
        if let Some(x) = own_loops {
            r.pools.loops.give(sc.o.swap_loops(x));
        }
        // Hoist ready FP div/sqrt dependency chains before SLP so independent pairs sit adjacent
        // for `fdiv_seeds` packing without intermediate scalar uses blocking vectorization.
        let has_fdiv = (bu.vector != 0 || bu.peel != 0 || bu.partial != 0) && sc.o.has_fdiv_sqrt(b);
        if has_fdiv && schedule_fp_chains(b, p.ptr_bytes) {
            sc.o.forget();
        }
        // Then the packing of straight-line values into vectors, on the loops' final shape.
        if bu.vector != 0 {
            let form = sc.o.slp(p, b);
            let slped = form.is_some();
            if rep_on && slped {
                record_slp(p, fn_name, b, &mut rep_batch);
            }
            if straight {
                pre = form;
            } else if let Some(s) = form {
                recycle(&mut sc, s);
            }
            if slped && bu.partial != 0 && sc.o.unroll_slp_loops(p, b, bu.partial) {
                let _ = sc.o.run(p, b, true);
            }
        }
        if rep_on {
            record_kept_bounds(p, fn_name, b, &mut rep_batch);
            if rep_batch.len() != 0 {
                unsafe (*r.opt_rep).push_batch(&mut rep_batch);
            }
        }
        // Strip all `O_ASSUME` markers cleanly after `loops`/`slp` so codegen emits 0 instructions.
        let stripped = strip_assumes(b);
        if stripped {
            sc.o.forget();
        }
        // Once the walks forwarded the loads of the allocations' blocks; the run folds their null tests.
        let placed = sc.o.promote_places(p, b, true);
        // Where the backend computes them in registers: arm64 every vector; x86-64 up to 32 bytes (one
        // `pmax` where it has one, else a `pcmpgt` mask, as the select).
        let vector = p.cpu_of(b).vector;
        let minmax = vector != 0 && p.vops != 0 && vec_minmaxes(
            b,
            vector,
            p.vec_absd,
            ast::pick(p.vops != VOPS_ALL && vector >= 32, 8u32, 4u32),
        );
        if minmax {
            sc.o.forget();
        }
        // A chain of checks of one length that stores between them runs a copy without them where all
        // pass; the run then folds the copy.
        let cloned = sc.o.clone_checks(p, b);
        if sc.o.dead_allocs(p, b) || placed || minmax || cloned {
            let _ = sc.o.run(p, b, true);
        }
        if !returned && sc.o.return_slot(p, b) {
            let _ = sc.o.run(p, b, true);
        }
        // Re-lower late `O_SWITCH`es created or reshaped by `loop_opts`/`rotate`/`post_loop_cleanup`
        // and dense `>= 4`-arm `O_SELECT` chains on `x == c_i` returning `O_PTRADD(same_base, off_i)`.
        let sw_nb3 = b.blocks.len();
        let sw_late = p.switch_tree && sws::lower(b, p.ptr_bytes, p.switch_tables);
        let sel_late = p.switch_tree && p.switch_tables && sws::select_ptradd_chains(b, p.ptr_bytes, p.switch_tables);
        if sw_late || sel_late {
            sync_switch_counts(b, sw_nb3);
            sc.o.forget();
            let _ = sc.o.run(p, b, true);
        }
        // The loops' counted addresses as pointers their accesses step, on the loops' final shape.
        if p.postinc {
            let _ = sc.o.pointer_ivs(p, b);
        }
        // A counter that only meets its bound counts down to 0, on the loops' final shape.
        let _ = sc.o.down_counts(p, b);
        // A 32-bit counter an address reads extended is carried extended, where that is free.
        let _ = sc.o.wide_ivs(p, b);
        if p.sum_trees {
            sc.o.reassociate(p, b);
        }
        let _ = sc.o.split_exits(p, b);
        if p.postinc {
            let _ = sc.o.hoist_large_offsets(p, b);
        }
        let so = &mut sc.o;
        if ret_edges(b, &mut so.mark, &mut so.edges) {
            so.forget();
        }
        let _ = param_twins(b, p.ptr_bytes);
        if has_fdiv && schedule_fp_chains(b, p.ptr_bytes) {
            sc.o.forget();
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
            if !r.lower_syms_done(p, j, b) {
                r.await_lower_syms(p, j, b);
            }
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
        // Its callers copy its pool when they inline it, and the code generators read it: the passes'
        // dead records go.
        let own_cps = if sc.o.shares(b) {
            Some(replace(&mut sc.o.cps, r.pools.pools.take().unwrap_or(PoolScratch::new())))
        } else {
            Option::<PoolScratch>::None
        };
        b.compact_pool(&mut sc.o.cps);
        // No caller has wider registers, and the split form fits a call: callers inline that one (a gather
        // of 64 bytes under a mask parameter does not fit: its parts' lanes; a caller's copy of the form
        // before the split may know the mask).
        if wpre.is_some() && vec >= p.vec_max && il::small(b, r.cf.inline) {
            if let Some(w) = replace(&mut wpre, Option::<Body>::None) {
                recycle(&mut sc, w);
            }
        }
        let mut fits = r.inline && r.shape[j as usize];
        let keep = snap && (packed(b) || rotated);
        // The form callers inline: the one before the split of wide vectors, else the one before the loop
        // transforms and the packing.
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
        // Check inlinability on the pre-loop/pre-split form BEFORE compacting/boxing `fin`, so non-inlinable
        // bodies discard `form` directly with zero `fin.compact()` or `Box::new` overhead.
        let check_b = switch &form {
            Some(s) => s,
            None => &*b,
        };
        // An `@always_inline` body inlines whatever its size, as does one whose call is its only reference.
        let pgo_fit = r.pgo_hot != 0 && il::bounded_pgo(check_b, r.cf.inline);
        let facts = if fits && il::blocks_contiguous(check_b) && (il::bounded(check_b, r.cf.inline) || pgo_fit || r.always[j as usize] || r.sole[j as usize]) {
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
        }
        if let Some(x) = own_cps {
            r.pools.pools.give(replace(&mut sc.o.cps, x));
        }
        *pb = b.take_compact();
        recycle(&mut sc, wb);
        unsafe *((*r.ok.get()).as_mut_ptr() + j as usize) = facts;
        unsafe *((*r.sums.get()).as_mut_ptr() + j as usize) = sum;
        if r.oc.on {
            r.record(p, j, key, &ins, &rd, facts, sum, &mut sc.rec);
        }
        if pinned {
            unsafe *((*r.worker_sc.get()).as_mut_ptr() + wid) = Some(sc);
        } else {
            r.give(sc);
        }
        if let Some(c) = expect {
            r.check(p, j, &c, facts, sum);
        }
        prt::preempt_mask_exit();
        r.done(j);
    }

    // Lockless acquire load of whether body `c`'s job has finished.
    @always_inline
    fn is_done(self: &Self, c: u32) bool {
        return unsafe atomic::load_u8((*self.fin.get()).as_ptr() + c as usize, 1) != 0;
    }

    // Body `j`'s body, facts and final form are written: the bodies waiting to inline it go on.
    fn done(self: &Self, j: u32) {
        unsafe atomic::store_u8((*self.fin.get()).as_mut_ptr() + j as usize, 1u8, 4);
        if self.fin_waiters.load(atm::MemoryOrder::SeqCst) != 0 {
            let _g = self.fin_mu.lock();
            self.fin_cv.notify_all();
        }
    }

    // Wait until body `c`'s job has finished.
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

    // Body `j`'s key (`lir::ocache`): the settings, the facts the run holds of it and its body `b` before the
    // passes, whose symbols go into `ins`.
    fn key_of(self: &Self, p: &Package, j: u32, b: &Body, ins: &mut Vector<u32>) u128 {
        let mut h = ch::Hash128 { a: (self.oc.cfg >> 64) as u64, b: self.oc.cfg as u64 };
        h.w(
            self.shape[j as usize] as u64 | self.always[j as usize] as u64 << 1 | self.sole[j as usize] as u64 << 2 | self.pre_rare[j as usize] as u64 << 3,
        );
        ch::body_hash(&mut h, p, b, false, self.lines, ins);
        return h.key();
    }

    // Into `h`, what body `j`'s job reads of `p` (`lir::ocache`): each of symbols `syms` whole, with whether it
    // is of the body's unit (`fold_ptr`), the callee of each of calls `calls` (`call_read`), and the result of
    // each of the functions `reads` (`result_read`).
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

    // Into `h`, what the inliner of body `j` reads of a call of symbol `s` (`il::Inliner::plan`,
    // `direct_known`): the symbol whole, whether its body is of a lower level and of a unit that keeps its
    // bodies from `j`'s.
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
        let sealed = self.unit[c] != NONE && self.unit[c] != self.unit[j as usize];
        h.w(1 | lower as u64 << 1 | sealed as u64 << 2);
        if !lower && c < self.seed_sums.len() {
            let ss = self.seed_sums[c];
            h.w(ss.ret_flags as u64 | ss.ret_rel as u64 << 16);
            h.w(ss.ret_lo as u64);
            h.w(ss.ret_hi as u64);
            h.w(ss.rel0);
            h.w(ss.rel1);
        }
    }

    // Into `h`, the result of the job of function `s`'s body that body `j`'s job read (`oc::Reads`): its
    // inliner facts and the form callers inline (`out_of`), once that job ends (`wait`: a job that read them
    // waited for it). A job reads only the results of bodies of a lower level.
    fn result_read(self: &Self, h: &mut ch::Hash128, p: &Package, j: u32, s: u32, wait: bool) {
        let y = p.syms[s as usize];
        if y.kind != SK_FUNC || y.def == NONE || self.level[y.def as usize] >= self.level[j as usize] {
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

    // The result of the earlier build's job of body `j` under `key` (`lir::ocache`), when that job's reads
    // hash as they do now.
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
        let _ = self.reused.fetch_add(1, atm::MemoryOrder::AcqRel);
        return Some(Cached { main: main, fin: fin, ok: x.ok, sum: x.sum, out: x.oa as u128 << 64 | x.ob, place: place });
    }

    // Body `j`'s result `c` from the earlier build's entry (`cached`), in place of its job's.
    const fn install(self: &Self, j: u32, c: Cached) {
        let mut x = c;
        // Through references: the body before the passes and the empty final form go.
        *unsafe &mut *((*self.bodies.get()).as_mut_ptr() + j as usize) = replace(&mut x.main, Body::empty());
        *unsafe &mut *((*self.finals.get()).as_mut_ptr() + j as usize) = replace(&mut x.fin, Option::<Box<Body>>::None);
        unsafe *((*self.ok.get()).as_mut_ptr() + j as usize) = x.ok;
        unsafe *((*self.sums.get()).as_mut_ptr() + j as usize) = x.sum;
        self.oc.set_out(j, x.out);
        self.oc.keep(j, x.place);
    }

    // `SC_OPT_CACHE_VERIFY=1`: body `j`'s job, which ran the passes, made result `c` of the entry whose reads
    // hashed as its own (`cached`), with inliner facts `ok` and summary `sum`; else a read the entry does not
    // hold changed the result, and the build stops.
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

    // Keep body `j`'s result, with inliner facts `ok`, for the next build under `key` (`lir::ocache`): with
    // what its job read: the symbols of its body before the passes (`ins`) and of the copies it inlined
    // (`rd`), with the read-only data their relocations reach, from which the walk folds loads
    // (`fold_ptr`, `fold_data`); and the calls the inliner looked at.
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
        rc.syms.truncate(0);
        rc.seen.clear();
        for q in 0..ins.len() {
            if !rc.seen.contains(&ins[q]) {
                rc.seen.insert(ins[q]);
                rc.syms.push(ins[q]);
            }
        }
        rc.took.clear();
        let copies = rd.took();
        for q in 0..copies.len() {
            if rc.took.contains(&copies[q]) {
                continue;
            }
            rc.took.insert(copies[q]);
            let c = rd.body(copies[q]);
            for i in 0..c.syms.len() {
                if !rc.seen.contains(&c.syms[i]) {
                    rc.seen.insert(c.syms[i]);
                    rc.syms.push(c.syms[i]);
                }
            }
        }
        // Each symbol once: the list grows as the relocations reach new ones.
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
                if !rc.seen.contains(&t) {
                    rc.seen.insert(t);
                    rc.syms.push(t);
                }
            }
        }
        let cl = rd.calls();
        rc.calls.truncate(0);
        rc.cseen.clear();
        for q in 0..cl.len() {
            if !rc.cseen.contains(&cl[q]) {
                rc.cseen.insert(cl[q]);
                rc.calls.push(cl[q]);
            }
        }
        // The functions whose results the job read, by their symbols; none without one.
        let rl = rd.read();
        rc.reads.truncate(0);
        rc.rseen.clear();
        for q in 0..rl.len() {
            if rc.rseen.contains(&rl[q]) {
                continue;
            }
            rc.rseen.insert(rl[q]);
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
        self.oc.put(p, j, key, h.key(), out, ok, sum, &rc.syms, &rc.calls, &rc.reads, main, fin, &mut rc.put);
    }

    // Scratch `sc` set for body `j`: no analyses of another body, `param_slots` still to look at the body
    // (`pslots`), a quotient kept for the loop vectorizer (`deferred`).
    const fn ready(self: &Self, p: &Package, j: u32, sc: &mut Box<Scratch>, pslots: bool, deferred: bool) {
        sc.o.forget();
        sc.o.has_csum.truncate(0);
        sc.o.csums.truncate(0);
        sc.o.shared = &self.pools;
        sc.o.pslots = pslots;
        sc.o.unit = self.bunit[j as usize];
        // Scalar quotients by a constant stay for the loop vectorizer until the loop transforms ran.
        sc.o.defer_div = self.cf.loops.vector != 0 && p.cpu.vector != 0;
        sc.o.deferred = deferred;
        sc.il.pgo_hot = self.pgo_hot;
    }

    // Whether every defined function symbol in `b.syms` of strictly lower level than `j` has finished.
    fn lower_syms_done(self: &Self, p: &Package, j: u32, b: &Body) bool {
        let lj = self.level[j as usize];
        for ls in 0..b.syms.len() {
            let sy = p.syms[b.syms[ls] as usize];
            if sy.kind == SK_FUNC && sy.def != NONE && self.level[sy.def as usize] < lj && !self.is_done(sy.def) {
                return false;
            }
        }
        return true;
    }

    // Wait until every defined function symbol in `b.syms` of strictly lower level than `j` has finished.
    fn await_lower_syms(self: &Self, p: &Package, j: u32, b: &Body) {
        let lj = self.level[j as usize];
        for ls in 0..b.syms.len() {
            let sy = p.syms[b.syms[ls] as usize];
            if sy.kind == SK_FUNC && sy.def != NONE && self.level[sy.def as usize] < lj {
                self.await_done(sy.def);
            }
        }
    }

    // Load post-optimization summaries of all strictly-lower-level function symbols in `b.syms` through `rd`
    // into `o`, and stamp `SIG_NONNULL` onto direct calls of `RET_NONNULL` callees.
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
                    o.csums.push(rd.summary(sy.def));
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

    // The body a call of `b` that `only` marks at instruction `i` reaches when its level is lower than body
    // `j`'s (the copies brought those calls; no edge of `j` names their callees), else NONE.
    const fn marked_callee(self: &Self, p: &Package, j: u32, b: &Body, only: &Vector<bool>, i: usize) u32 {
        let c = if only[i] {
            call_target(p, b, b.insts[i])
        } else {
            NONE
        };
        return ast::pick(c == NONE || self.level[c as usize] >= self.level[j as usize], NONE, c);
    }

    // Whether the job of each body `marked_callee` names has finished.
    fn marked_done(self: &Self, p: &Package, j: u32, b: &Body, only: &Vector<bool>) bool {
        for i in 0..only.len() {
            let c = self.marked_callee(p, j, b, only, i);
            if c != NONE && !self.is_done(c) {
                return false;
            }
        }
        return true;
    }

    // Wait until the job of each body `marked_callee` names has finished. Such a body waits for bodies of
    // lower levels alone, so the wait ends.
    fn await_marked(self: &Self, p: &Package, j: u32, b: &Body, only: &Vector<bool>) {
        for i in 0..only.len() {
            let c = self.marked_callee(p, j, b, only, i);
            if c != NONE {
                self.await_done(c);
            }
        }
    }

    // `SC_VEC_REPORT`: each loop the vectorizer left (`rs`: its header's location and the reason), as
    // `file:line:col: not vectorized: reason` on stderr.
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

    // Body `j`'s text on stderr when its function's name holds `print`.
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

    // A scratch from the lockless free pool, or a new one.
    fn take(self: &Self) Box<Scratch> {
        switch self.pools.free.take() {
            Some(sc) => {
                return sc;
            },
            None => {},
        }
        return Box::new(Scratch { il: il::Inliner::new(), o: Opt::new(), rec: RecScratch::new() });
    }

    fn give(self: &Self, sc: Box<Scratch>) {
        self.pools.free.give(sc);
    }

    // Body `j` as its class's first body `d` left it (`duplicates`; `d`'s job is done: an edge makes `j`
    // wait for it): the passes give an identical body the same result. The writes go through references,
    // which drop the values they replace.
    fn copy_of(self: &Self, j: u32) {
        let d = self.dup[j as usize] as usize;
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
        self.done(j);
    }

    /// Give the bodies back to `pk`, the package `new` took them from, in their final forms, their constant
    /// slots in read-only data (`const_slots`), their runs of stores of 0 as fills (`zero_fill_bodies`).
    pub(package) fn finish(self: &mut Self, pk: &mut Package) {
        let mut sc = {
            let ws = self.worker_sc.get_mut();
            if ws.len() > 0 && ws[0].is_some() {
                replace(ws.index_mut(0), Option::<Box<Scratch>>::None).unwrap()
            } else {
                self.take()
            }
        };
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
        // Propagate post-optimization summaries back onto `pk.syms` and `self.wargs` before `hold` / DAE.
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
            self.oc.commit();
        }
        const_slots(pk, finals, self.cf.jobs);
        symbol_tables(pk, finals);
        zero_fill_bodies(pk, finals, &mut sc.o, self.cf.jobs);
        // The calls through a method a constant table holds (`fold_ptr`): the jobs, which ran at once, did
        // not read another body's signature.
        direct_calls(pk);
        // Post-inlining DAE in a bounded fixpoint loop so pass-through non-`own` dead-arg chains
        // collapse while clean and TUC-replayed builds see identical post-inlining `own` references.
        let mut dae_touched = Vector::<u32>::new();
        let mut dae_pass = Vector::<u32>::new();
        for _ in 0..4 {
            dae_pass.truncate(0);
            dead_args(pk, finals, self.held as usize, &mut dae_pass);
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
            for q in 0..dae_touched.len() {
                let tag = dae_touched[q];
                let k = (tag & 0x7FFFFFFFu32) as usize;
                if k < pk.bodies.len() && !seen_m[k] {
                    seen_m[k] = true;
                    let mut body = replace(pk.bodies.index_mut(k), Body::empty());
                    sc.o.renumber(pk, &mut body);
                    *pk.bodies.index_mut(k) = body;
                }
                if (tag & 0x80000000u32) != 0 && k < finals.len() && !seen_f[k] {
                    seen_f[k] = true;
                    if let Some(fb) = finals.index_mut(k) {
                        sc.o.renumber(pk, fb.deref_mut());
                    }
                }
            }
        }
        // Sync updated `Sym.wargs` back to `self.wargs` after post-opt DAE parameter compaction.
        for s in 0..pk.syms.len() {
            let y = pk.syms[s];
            if y.kind == SK_FUNC && y.def != NONE && y.def < self.held {
                self.wargs[y.def as usize] = y.wargs;
            }
        }
        mark_rare_callees(pk, self.held);
        self.give(sc);
    }

    /// After `finish`, the form of body `k` its callers inlined, moved out: the one before the loop
    /// transforms and the packing when those made vectors or rotated its loops, else `pk`'s, which the
    /// caller gives back (true). Each body once.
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

    /// The bodies that take their class's result rather than run the passes (`duplicates`).
    pub(package) const fn copies(self: &Self) usize {
        let mut n: usize = 0;
        for k in 0..self.dup.len() {
            n += (self.dup[k] != NONE) as usize;
        }
        return n;
    }

    /// Whether body `k` passed the inliner's shape test, and whether its callers may inline it (after its
    /// job).
    pub(package) const fn shape_of(self: &Self, k: u32) bool {
        return self.shape[k as usize];
    }

    /// Pre-optimization instruction count of body `k`, used by `levels()` and persisted in `lir::hold`.
    pub(package) const fn pre_insts_of(self: &Self, k: u32) u32 {
        return self.pre_insts[k as usize];
    }

    /// The key of the optimizer's entry body `k` keeps (`lir::ocache`), 0 when none or without the cache.
    pub(package) const fn entry_of(self: &Self, k: u32) u128 {
        if !self.oc.on {
            return 0;
        }
        return self.oc.key_at(k);
    }

    /// Whether inlinable body `b` of `k` still matches the exact `main` body stored in `.opt_cache/pack`.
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

    /// The parameters whose memory a call of body `k` may write (`FX_ARG`), a bit each.
    pub(package) const fn wargs_of(self: &Self, k: u32) u64 {
        return self.wargs[k as usize];
    }

    /// The post-optimization summary (`BodySum`) of body `k`.
    pub(package) const fn summary_of(self: &Self, k: u32) BodySum {
        return self.sums.get_ref()[k as usize];
    }

    /// The direct calls of body `k` before optimization, as bodies in instruction order with the functions
    /// whose address it takes, then the functions of the read-only tables it names.
    pub(package) const fn calls_of(self: &Self, k: u32) Slice<u32> {
        return self.calls[self.call_at[k as usize] as usize..self.call_at[k as usize + 1] as usize];
    }

    // Each indirect call of body `j` (`b`) through the address of a function `j` waits for (`edges`: one
    // `calls_of(j)` lists, of a lower level, so its job is done) whose signature the call fits: a direct call,
    // marked in `only` (per instruction). Whether any.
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

// Remove post-optimization metadata that no later pass reads: `scopes` is only read inside `Run::job`;
// `lines` and `locs` are unused when `!keep_lines` (`!debug && !ct`); `inl` is only read by `ct`; and
// `owned` is unused on non-inlinable bodies and pruned on inlinable bodies to offsets actually loaded
// directly from exclusive non-view parameters (`Inliner::scopes`).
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

// Keep in `b.owned` only `(param, offset)` entries that `Inliner::scopes` can match: a direct pointer load
// from an exclusive non-view entry parameter at that offset.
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

// The hash of a job's result as its callers read it (`lir::ocache`): its inliner facts `ok` and the form
// they inline, `b`; of a body they may not inline, its signature and reference facts alone
// (`Body::signature_only`), which is all a replayed unit's record holds of it (`lir::hold`).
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

// Each direct call of `b` that an inlined copy brought (`Body.inl`) in a block that is not rare, marked in
// `only` (per instruction). Whether any.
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

/// Worker-pinned `Run::job_worker` for `driver::sched::run_jobs_workers`.
pub(package) fn job_w(ctx: *mut void, j: u32, wid: usize) {
    (unsafe &*(ctx as *const Run)).job_worker(j, wid);
}

/// The training runs' counts `prof` (`profile_parse`) guide `pk` (`SC_PROFILE_USE`): a function of a
/// body of `pk` that no line names never ran, and is cold (`Sym.cold`: the cold text, and a call of it is
/// a rare path, which the inliner and the layout read; LLVM's profile-guided `.text.unlikely`); with
/// `hot`, each one that ran, of no section of its own, goes to `.text.hot`, which the ELF linkers place
/// before the other text, so the code that runs lies together. Whether the profile names a function: a
/// profile of another program changes nothing.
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
    // Place genuinely hot functions (top 99.5% of cumulative executed blocks) in hot text for iTLB/L1i
    // density; lukewarm once-run functions stay in default text, and unexecuted functions go to cold text.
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
                    // Single-number function-total profile entry (`profile_parse` clears len==1): function ran.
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

// Compute the package-wide PGO hot block-count threshold (top 99% of cumulative executed blocks across
// all profiled bodies), or 0 when no body carries PGO block counts.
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

// Propagate `b.counts` into blocks appended by `switches::lower` (`nb0..b.blocks.len()`), preserving
// `b.counts.len() == b.blocks.len()` across switch-tree lowering.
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
    // Seed BFS from original blocks that now branch into newly created switch-tree blocks.
    for k in 0..nb0 {
        let bk = b.blocks[k];
        if bk.len == 0 {
            continue;
        }
        let ck = b.counts[k];
        b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut edges);
        let mut nnew: u32 = 0;
        for e in 0..edges.len() {
            if b.edge_target(edges[e]) as usize >= nb0 {
                nnew += 1;
            }
        }
        if nnew == 0 {
            continue;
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
    }
    let mut qi: usize = 0;
    // Each new switch-tree block enters the queue at most once (`<= nb - nb0`).
    while qi < q.len() {
        let k = q[qi] as usize;
        qi += 1;
        let bk = b.blocks[k];
        if bk.len == 0 {
            continue;
        }
        let ck = b.counts[k];
        b.succ_edges(b.insts[(bk.start + bk.len - 1) as usize], &mut edges);
        let mut nnew: u32 = 0;
        for e in 0..edges.len() {
            if b.edge_target(edges[e]) as usize >= nb0 {
                nnew += 1;
            }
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
    }
}

// Top-down pre-job coldness analysis: tags `@cold` functions and `pkg_internal` direct-only callees
// reachable solely from cold/unlikely/rare/panic blocks or already-cold callers (`pre_rare`), so
// `Run::job_worker` skips speed-mode unrolling, vectorization, SLP, and aggressive inlining on them.
fn pre_rare_callees(
    pk: &Package,
    bodies: &Vector<Body>,
    held: u32,
    order: &Vector<u32>,
    bsym: &Vector<u32>,
    pre_rare: &mut Vector<bool>,
) {
    let n = bodies.len();
    let nb = (held as usize).min(n);
    let ns = pk.syms.len();
    fill(pre_rare, n, false);
    if nb == 0 || ns == 0 {
        return;
    }
    let mut bad = Vector::<bool>::new();
    fill(&mut bad, ns, false);
    for d in 0..pk.data.len() {
        let dt = pk.data[d];
        for r in dt.relocs..dt.relocs + dt.nrelocs {
            bad[pk.relocs[r as usize].sym as usize] = true;
        }
    }
    for c in 0..pk.held.calls.len() {
        bad[pk.held.calls[c] as usize] = true;
    }
    for k in 0..nb {
        let s = bsym[k];
        if s != NONE && pk.syms[s as usize].cold {
            pre_rare[k] = true;
        }
    }
    let mut disp = Vector::<u64>::new();
    for s in 0..ns {
        let y = pk.syms[s];
        if y.kind != SK_FUNC || y.def == NONE || y.def >= held || y.own && y.linkage != SL_LOCAL {
            bad[s] = true;
            continue;
        }
        if !(y.internal || y.pkg_internal || y.linkage == SL_LOCAL) || y.ext || y.used || y.sect != NONE || pk.spell(
            y.name,
        ) == "main" {
            bad[s] = true;
            continue;
        }
        let b = &bodies[y.def as usize];
        if b.naked || b.tail_call || b.sig == NONE || (b.pool[b.sig as usize + 1] & SIG_VARIADIC) != 0 {
            bad[s] = true;
            continue;
        }
        disp.truncate(0);
        let _ = il::dispatch_of(pk, b, true, &mut disp);
        if disp.len() != 0 {
            bad[s] = true;
            continue;
        }
    }
    // Single pass over bodies for address-taken / variadic disqualifiers and candidate warm call edges,
    // followed by up to 3 lightweight edge-list cascade rounds.
    let mut seen_call = Vector::<bool>::new();
    let mut warm_call = Vector::<bool>::new();
    fill(&mut seen_call, ns, false);
    fill(&mut warm_call, ns, false);
    let mut warm_edges = Vector::<u64>::new();
    let mut idx = order.len();
    while idx != 0 {
        idx -= 1;
        let bi = order[idx] as usize;
        if bi >= nb {
            continue;
        }
        let b = &bodies[bi];
        if b.syms.len() == 0 {
            continue;
        }
        let caller_own = bsym[bi] != NONE && pk.syms[bsym[bi] as usize].own;
        let caller_cold = pre_rare[bi];
        let nbl = b.blocks.len();
        for k in 0..nbl {
            let bk = b.blocks[k];
            let is_panic = bk.len != 0 && b.insts[(bk.start + bk.len - 1) as usize].op == O_PANIC;
            let is_cold = caller_cold || (bk.flags & (BLOCK_COLD | BLOCK_UNLIKELY | BLOCK_RARE)) != 0 || is_panic;
            for i in bk.start..bk.start + bk.len {
                let t = b.insts[i as usize];
                if t.op == O_SYMADDR {
                    bad[b.syms[t.a as usize] as usize] = true;
                } else if t.op == O_CALL {
                    let cs = b.syms[t.a as usize] as usize;
                    if caller_own && !(pk.syms[cs].own && pk.syms[cs].linkage == SL_LOCAL) {
                        bad[cs] = true;
                    } else {
                        seen_call[cs] = true;
                        if (b.pool[t.b as usize + 1] & SIG_VARIADIC) != 0 {
                            bad[cs] = true;
                        } else if !is_cold {
                            warm_call[cs] = true;
                            if !bad[cs] {
                                warm_edges.push(bi as u64 << 32 | cs as u64);
                            }
                        }
                    }
                }
            }
        }
    }
    for round in 0..4u32 {
        if round != 0 {
            for s in 0..ns {
                warm_call[s] = false;
            }
            for e in 0..warm_edges.len() {
                let edge = warm_edges[e];
                let bi = (edge >> 32) as usize;
                let cs = (edge & 0xFFFFFFFF) as usize;
                if !pre_rare[bi] {
                    warm_call[cs] = true;
                }
            }
        }
        let mut flipped = false;
        for s in 0..ns {
            if !bad[s] && seen_call[s] && !warm_call[s] {
                let d = pk.syms[s].def as usize;
                if d < nb && !pre_rare[d] {
                    pre_rare[d] = true;
                    flipped = true;
                }
            }
        }
        if !flipped {
            break;
        }
    }
}

// Whether block 0 of `b` has any internal CFG predecessor edge.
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

// Conservative unsigned/signed interval of value `v` (machine type `ty`, width `w` bits) in caller `b`.
const fn arg_int_interval(b: &Body, v: Value, ty: u8, w: u32) (u64, u64, i64, i64) {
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
        if let Some(kb) = int_bits(b, t.b) {
            let m = kb & um;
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
        if let Some(ka) = int_bits(b, t.a) {
            let m = ka & um;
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
    let _ = ty;
    return (0, um, smin, smax);
}

// Conservative non-null pointer check on call argument `v` inside caller `b`.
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

// Merge an ordered range `(q, sg, lo, hi)` into `b.ranges`, intersecting with any existing entry.
// Returns true if `b.ranges` became strictly tighter.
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

// Top-down uniform caller scalar-interval / bool / nonnull-pointer propagation into direct-only
// `pkg_internal` callees (`def < held`) before `Run::job`. Mutates only `Body.ranges`, `Body.bools`,
// and `Body.refs` (all hashed by `ch::body_hash` and compared by `Body::same`).
fn prop_top_down(pk: &Package, bodies: &mut Vector<Body>, held: u32, bsym: &Vector<u32>) {
    let n = bodies.len();
    let nb = (held as usize).min(n);
    let ns = pk.syms.len();
    if nb == 0 || ns == 0 {
        return;
    }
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
    // Disqualify address-taken, `own`-called, or mismatched-arity callees once up front so clean
    // and TUC-replayed builds see the exact same pre-inlining `own` references (`bodies` vs `held.calls`).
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
    // Flat per-parameter accumulator table for eligible callees (only up to 16 params per callee).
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
                        let (a_ulo, a_uhi, a_slo, a_shi) = arg_int_interval(b, av, ty, w);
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

// Mark defined internal functions whose every direct call site across the package is in a `BLOCK_RARE`
// block and whose address is never taken (`Sym.rare_callee`), so codegen places them in cold text with
// `preserve_most`. Replayed units keep their cached `rare_callee` (`def >= held`), and any callee a
// replayed unit called as `preserve_most` (`pk.held.pm_calls`) stays `rare_callee` for ABI consistency.
fn mark_rare_callees(pk: &mut Package, held: u32) {
    let ns = pk.syms.len();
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
        // A SIMD-dispatched function tail-jumps directly to separate `__fs*` copy symbols; skip
        // `rare_callee` so the dispatcher and all copies keep the same calling convention.
        disp.truncate(0);
        let _ = il::dispatch_of(pk, b, true, &mut disp);
        if disp.len() != 0 {
            continue;
        }
        if pinned[s] || seen_call[s] && !bad[s] {
            pk.syms.index_mut(s).rare_callee = true;
        }
    }
}

/// `Run::new`, every job in `order` on this thread, then `finish`: every pass on this thread, whatever
/// `cf.jobs`.
pub(package) fn optimize(pk: &mut Package, sealed: &Vector<bool>, cf: Config) {
    let mut one = cf;
    one.jobs = 1;
    let mut r = Run::new(pk, sealed, one);
    for k in 0..r.order.len() {
        r.job(r.order[k]);
    }
    r.finish(pk);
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

// Whether `hay` contains `needle`.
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

// Classify a bounds-check panic block `bk`: 0 = not a bounds-check panic, 1 = element, 2 = range.
// Recognizes inlined std `panic_parts` / `__sc_panic_str*` blocks whose string payload names
// `"out of bounds"`. Core IR `O_PANIC` checks are already reported by `ir::bce`.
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

// Machine-readable reason why a surviving LIR bounds-check branch on `cond` was not eliminated.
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

// Record surviving inlined bounds-check branches (e.g. Slice/Vector indexing whose check stayed
// after LIR optimization). Uses the caller's inline site location when available.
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

// Greedy critical-path list scheduler for blocks containing multiple `O_FDIV`/`O_FSQRT` chains:
// hoists ready head chains (divisions, square roots, and their transitive in-block producers) ahead
// of non-head updates while capping non-head live values at `CAP = 6`, using exact same-base
// non-overlapping load/store offsets so later chains can overlap earlier updates on both ARM64 and x86-64.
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
        // Build flat adjacency lists for data + memory/barrier dependencies.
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
                if last_bar != NONE as usize && seen[last_bar] != k as u32 {
                    seen[last_bar] = k as u32;
                    let pe = p_to.len() as u32;
                    p_to.push(last_bar as u32);
                    p_next.push(p_head[k]);
                    p_head[k] = pe;
                    let se = s_to.len() as u32;
                    s_to.push(k as u32);
                    s_next.push(s_head[last_bar]);
                    s_head[last_bar] = se;
                    npred[k] += 1;
                }
                for si in 0..stores.len() {
                    let s = stores[si];
                    let alias = mb == VNONE || mem_base[s] == VNONE || mb != mem_base[s] || mo < mem_off[s] + mem_sz[s] && mem_off[s] < mo + ms;
                    if alias && seen[s] != k as u32 {
                        seen[s] = k as u32;
                        let pe = p_to.len() as u32;
                        p_to.push(s as u32);
                        p_next.push(p_head[k]);
                        p_head[k] = pe;
                        let se = s_to.len() as u32;
                        s_to.push(k as u32);
                        s_next.push(s_head[s]);
                        s_head[s] = se;
                        npred[k] += 1;
                    }
                }
                if t.op == O_STORE {
                    for li in 0..loads.len() {
                        let l = loads[li];
                        let alias = mb == VNONE || mem_base[l] == VNONE || mb != mem_base[l] || mo < mem_off[l] + mem_sz[l] && mem_off[l] < mo + ms;
                        if alias && seen[l] != k as u32 {
                            seen[l] = k as u32;
                            let pe = p_to.len() as u32;
                            p_to.push(l as u32);
                            p_next.push(p_head[k]);
                            p_head[k] = pe;
                            let se = s_to.len() as u32;
                            s_to.push(k as u32);
                            s_next.push(s_head[l]);
                            s_head[l] = se;
                            npred[k] += 1;
                        }
                    }
                    stores.push(k);
                } else {
                    loads.push(k);
                }
            } else {
                // Full barrier for calls, atomics, traps, volatile accesses, and unknown ops.
                if last_bar != NONE as usize && seen[last_bar] != k as u32 {
                    seen[last_bar] = k as u32;
                    let pe = p_to.len() as u32;
                    p_to.push(last_bar as u32);
                    p_next.push(p_head[k]);
                    p_head[k] = pe;
                    let se = s_to.len() as u32;
                    s_to.push(k as u32);
                    s_next.push(s_head[last_bar]);
                    s_head[last_bar] = se;
                    npred[k] += 1;
                }
                for si in 0..stores.len() {
                    let s = stores[si];
                    if seen[s] != k as u32 {
                        seen[s] = k as u32;
                        let pe = p_to.len() as u32;
                        p_to.push(s as u32);
                        p_next.push(p_head[k]);
                        p_head[k] = pe;
                        let se = s_to.len() as u32;
                        s_to.push(k as u32);
                        s_next.push(s_head[s]);
                        s_head[s] = se;
                        npred[k] += 1;
                    }
                }
                for li in 0..loads.len() {
                    let l = loads[li];
                    if seen[l] != k as u32 {
                        seen[l] = k as u32;
                        let pe = p_to.len() as u32;
                        p_to.push(l as u32);
                        p_next.push(p_head[k]);
                        p_head[k] = pe;
                        let se = s_to.len() as u32;
                        s_to.push(k as u32);
                        s_next.push(s_head[l]);
                        s_head[l] = se;
                        npred[k] += 1;
                    }
                }
                last_bar = k;
                loads.truncate(0);
                stores.truncate(0);
            }
        }
        // Mark head chain: `O_FDIV`/`O_FSQRT` and every in-block dataflow producer feeding one.
        // `exp_w[k]` holds the lane width of a root `O_FDIV` or standalone `O_FSQRT` (not feeding
        // another div/sqrt) so hoisting bounds in-flight div/sqrt lanes (`FSCHED_EXP_CAP`).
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
        // Greedy list scheduling: ready heads first while fewer than `FSCHED_EXP_CAP` div/sqrt
        // lanes are in flight; otherwise prefer ready instructions with the lowest net live delta
        // (finishing consumer chains to release registers before opening new ones).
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
            // Update live pressure for dataflow predecessors of `best_k`.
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
        // Remap every reference to instructions in `[base .. end)` across the body.
        // Multiple terminators may share an edge record in `b.pool`, so deduplicate pool slots.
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
