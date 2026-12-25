// Custom static analyzer framework (`Analyzer`, `Pass`, `Runner`) over checked Compiler API sessions.
// Schedules analyzers in topological dependency order and modules in import-closure order, shares
// immutable byte-slice facts across import edges, caches per-(analyzer, module) results, and enforces
// optional per-pass time and fact-size budgets.
import api::errors as *;
import api::session as ses;
import api::syntax as syn;
import api::source as *;
import module::loader as loader;
import driver::util as dutil;
import std::platform::clock;
import stdlib;

/// Diagnostic finding and optional source edits emitted by an `Analyzer`.
pub struct Finding {
    /// UTF-8 path of the analyzed source file owning this finding.
    pub file: String,
    /// Inclusive UTF-8 byte offset of the finding span start in `file`.
    pub start: u32,
    /// Exclusive UTF-8 byte offset of the finding span end in `file`.
    pub end: u32,
    /// Severity code matching `session::SEV_ERROR` (`1`) or `session::SEV_WARNING` (`2`).
    pub severity: u8,
    /// Unique identifier of the `Analyzer` that emitted this finding.
    pub analyzer: String,
    /// Analyzer-defined rule identifier categorizing the finding.
    pub rule: String,
    /// Human-readable diagnostic message describing the finding.
    pub message: String,
    /// Optional non-overlapping UTF-8 byte-range edits fixing the finding in `file`.
    pub fix: Vector<Edit>,
}

/// Custom static analysis pass executed per non-std project module by `Runner`.
/// `id` must be non-empty and unique; `requires` declares upstream analyzer IDs whose facts `Pass::fact` may read.
pub interface Analyzer {
    fn id(self: &Self) str;

    fn version(self: &Self) u32;

    fn requires(self: &Self, out: &mut Vector<String>) {}

    fn run(self: &mut Self, pass: &mut Pass) Result<Unit, ApiError>;
}

/// Execution context for one `(Analyzer, module)` invocation, exposing session/AST access,
/// finding reporters, and upstream fact queries.
pub struct Pass<'p> {
    s: &'p ses::Session,
    tree: &'p syn::SyntaxTree,
    module: u32,
    id: str<'p>,
    config: str<'p>,
    reads: Slice<'p, u32>,
    run: &'p mut Run,
    out: Vector<Finding>,
    facts: Vector<Fact>,
    fact_bytes: usize,
}

// Immutable key-value fact published by an analyzer for one module and shared across import edges.
struct Fact {
    pub analyzer: u32, // dense analyzer index into `Runner.list`, or `NONE` before publication
    pub module: String, // `::`-separated module path that produced the fact
    pub key: String, // analyzer-defined lookup key within `(analyzer, module)`
    pub bytes: Vector<u8>, // opaque serialized fact payload
}

extend<'p> Pass<'p> {
    /// Return the checked `Session` being analyzed.
    pub const fn session(self: &Self) &'p ses::Session {
        return self.s;
    }

    /// Return the filesystem path of the module currently being analyzed.
    pub const fn file(self: &Self) str<'p> {
        return self.s.package().modules[self.module as usize].file.as_str();
    }

    /// Return the `::`-separated path of the module currently being analyzed.
    pub const fn module_path(self: &Self) str<'p> {
        return self.s.package().modules[self.module as usize].path.as_str();
    }

    /// Return the parsed `SyntaxTree` of the current module.
    pub const fn tree(self: &Self) &'p syn::SyntaxTree {
        return self.tree;
    }

    /// Return the configuration string registered for this analyzer via `Runner::configure`.
    pub const fn config(self: &Self) str<'p> {
        return self.config;
    }

    /// Report a finding at byte range `[start, end)` in the current file without an automatic fix.
    pub fn report(self: &mut Self, start: u32, end: u32, severity: u8, rule: str, message: str) {
        self.report_fix(start, end, severity, rule, message, Vector::<Edit>::new());
    }

    /// Report a finding at byte range `[start, end)` in the current file with replacement edits `fix`.
    pub fn report_fix(self: &mut Self, start: u32, end: u32, severity: u8, rule: str, message: str, fix: Vector<Edit>) {
        self.out.push(
            Finding {
                file: String::from_str(self.file()),
                start: start,
                end: end,
                severity: severity,
                analyzer: String::from_str(self.id),
                rule: String::from_str(rule),
                message: String::from_str(message),
                fix: fix,
            },
        );
    }

    /// Publish or overwrite a binary fact under `key` for the current module, readable by downstream analyzers.
    pub fn put_fact(self: &mut Self, key: str, bytes: Slice<u8>) {
        for i in 0..self.facts.len() {
            if self.facts[i].key.as_str() == key {
                self.fact_bytes = self.fact_bytes - self.facts[i].bytes.len() + bytes.len();
                self.facts[i].bytes.clear();
                self.facts[i].bytes.extend_from_slice(bytes);
                return;
            }
        }
        let mut b = Vector::<u8>::with_capacity(bytes.len());
        b.extend_from_slice(bytes);
        self.fact_bytes += bytes.len() + key.len();
        self.facts.push(
            Fact { analyzer: NONE, module: String::from_str(self.module_path()), key: String::from_str(key), bytes: b },
        );
    }

    /// Look up a fact published by `analyzer` for imported `module` under `key`, or `None` if unreachable.
    pub const fn fact(self: &Self, analyzer: str, module: str, key: str) Option<Slice<u8>> {
        let mut ai = NONE;
        for i in 0..self.reads.len() {
            if self.run.ids[self.reads[i] as usize].as_str() == analyzer {
                ai = self.reads[i];
            }
        }
        if ai == NONE || !self.run.reaches(self.module, module) {
            return None;
        }
        for i in 0..self.run.facts.len() {
            let f = &self.run.facts[i];
            if f.analyzer == ai && f.module.as_str() == module && f.key.as_str() == key {
                return Some(f.bytes.as_slice());
            }
        }
        return None;
    }
}

const NONE: u32 = 0xFFFFFFFF;

/// Error recorded when one analyzer fails or exceeds its budget on a file.
pub struct Failure {
    /// Identifier of the `Analyzer` that failed or tripped a resource cap.
    pub analyzer: String,
    /// UTF-8 path of the file being analyzed when the failure occurred.
    pub file: String,
    /// Structured error describing the failure (`PluginFailed`, `Limit`, `Deadline`, etc.).
    pub error: ApiError,
}

/// Deterministic sorted findings and analyzer failures produced by `Runner::run`.
pub struct Results {
    /// All reported findings sorted deterministically by `(file, start, end, analyzer, rule, message)`.
    pub findings: Vector<Finding>,
    /// Per-`(analyzer, file)` failures collected without aborting unrelated passes.
    pub failures: Vector<Failure>,
}

/// Per-`(analyzer, module)` resource caps (`0` means unlimited).
pub struct Budget {
    /// Wall-clock time cap per `(analyzer, module)` invocation in nanoseconds (`0` = unlimited).
    pub time_ns: u64,
    /// Maximum cumulative key + payload bytes published via `Pass::put_fact` (`0` = unlimited).
    pub fact_bytes: usize,
}

// Per-invocation workspace shared across analyzers during a single `Runner::run` call.
// Tracks published facts and the transitive import reachability matrix (`closure[from][to]`).
struct Run {
    pub ids: Vector<String>, // analyzer IDs indexed by dense analyzer index
    pub facts: Vector<Fact>, // facts committed by completed upstream `(analyzer, module)` runs
    pub closure: Vector<Vector<bool>>, // transitive import reachability matrix over `Package.modules`
    pub paths: Vector<String>, // `::`-separated module paths aligned with `closure` columns
}

extend Run {
    const fn reaches(self: &Self, m: u32, path: str) bool {
        for k in 0..self.paths.len() {
            if self.paths[k].as_str() == path {
                return self.closure[m as usize][k];
            }
        }
        return false;
    }
}

// Memoized output of one `(analyzer, module)` execution keyed by content, config, and upstream fact hash.
struct Cached {
    pub analyzer: u32, // dense analyzer index into `Runner.list`
    pub module: String, // `::`-separated module path
    pub key: u64, // FNV/hash fingerprint of module text, analyzer version/config, and reachable upstream facts
    pub findings: Vector<Finding>,
    pub facts: Vector<Fact>,
}

/// Cached scheduler that runs a validated DAG of `Analyzer`s over a `Session`.
pub struct Runner {
    list: Vector<Box<dyn Analyzer>>,
    order: Vector<u32>,
    reads: Vector<Vector<u32>>,
    config: Vector<String>,
    budget: Budget,
    cache: Vector<Cached>,
}

extend Runner {
    /// Validate analyzer IDs and `requires` edges (rejecting missing or cyclic dependencies) and build a `Runner`.
    /// Errors: `InvalidArgument` on empty/duplicate IDs, unknown dependencies, or dependency cycles.
    pub fn new(list: Vector<Box<dyn Analyzer>>) Result<Runner, ApiError> {
        let n = list.len();
        let mut ids = Vector::<String>::with_capacity(n);
        for i in 0..n {
            let id = list[i].id();
            if id.len() == 0 {
                return Err(ApiError::new(Code::InvalidArgument, "an analyzer has an empty id"));
            }
            for k in 0..ids.len() {
                if ids[k].as_str() == id {
                    return Err(ApiError::new(Code::InvalidArgument, "two analyzers share an id"));
                }
            }
            ids.push(String::from_str(id));
        }
        let mut deps = Vector::<Vector<u32>>::with_capacity(n);
        for i in 0..n {
            let mut req = Vector::<String>::new();
            list[i].requires(&mut req);
            let mut d = Vector::<u32>::new();
            for r in 0..req.len() {
                let mut k: usize = 0;
                while k < n && ids[k].as_str() != req[r].as_str() {
                    k += 1;
                }
                if k == n {
                    return Err(
                        ApiError::new(Code::InvalidArgument, "an analyzer requires one the runner does not have"),
                    );
                }
                d.push(k as u32);
            }
            deps.push(d);
        }
        let mut order = Vector::<u32>::with_capacity(n);
        let mut state = Vector::<u8>::new();
        state.resize_default(n);
        for i in 0..n {
            if !visit(&deps, i as u32, &mut state, &mut order) {
                return Err(ApiError::new(Code::InvalidArgument, "the analyzers' requirements form a cycle"));
            }
        }
        let mut reads = Vector::<Vector<u32>>::with_capacity(n);
        for i in 0..n {
            let mut seen = Vector::<bool>::new();
            seen.resize_default(n);
            let mut stack = Vector::<u32>::new();
            stack.push(i as u32);
            let mut r = Vector::<u32>::new();
            while let Some(k) = stack.pop() {
                if seen[k as usize] {
                    continue;
                }
                seen[k as usize] = true;
                r.push(k);
                for j in 0..deps[k as usize].len() {
                    stack.push(deps[k as usize][j]);
                }
            }
            r.sort();
            reads.push(r);
        }
        let mut config = Vector::<String>::with_capacity(n);
        config.resize_default(n);
        return Ok(Runner { list: list, order: order, reads: reads, config: config, budget: Budget {} });
    }

    /// Set the opaque configuration string passed to analyzer `id`; returns false if `id` is unknown.
    pub fn configure(self: &mut Self, id: str, text: str) bool {
        for i in 0..self.list.len() {
            if self.list[i].id() == id {
                self.config[i] = String::from_str(text);
                return true;
            }
        }
        return false;
    }

    /// Set the per-pass time and fact-byte budget (`0` disables a limit).
    pub const fn set_budget(self: &mut Self, b: Budget) {
        self.budget = b;
    }

    /// Execute all registered analyzers over non-std modules in `s`, reusing cached results when inputs match.
    /// Errors: `NotChecked`, `Cancelled`, or `Deadline`.
    pub fn run(self: &mut Self, s: &ses::Session, opts: &ses::RequestOptions) Result<Results, ApiError> {
        if !s.checked() {
            return Err(ApiError::new(Code::NotChecked, "the session holds no analysis of its current inputs"));
        }
        let p = s.package();
        let nm = p.modules.len();
        let mut run = Run {
            ids: Vector::<String>::new(),
            facts: Vector::<Fact>::new(),
            closure: closures(p),
            paths: Vector::<String>::new(),
        };
        for i in 0..self.list.len() {
            run.ids.push(String::from_str(self.list[i].id()));
        }
        for m in 0..nm {
            run.paths.push(p.modules[m].path.clone());
        }
        let mut res = Results { findings: Vector::<Finding>::new(), failures: Vector::<Failure>::new() };
        let mods = import_order(p);
        for mi in 0..mods.len() {
            let m = mods[mi];
            let md = &p.modules[m as usize];
            if md.pkg == loader::PKG_STD || md.pkg == loader::PKG_FFI || md.file.len() == 0 || !md.has_ast {
                continue;
            }
            let tree = syn::SyntaxTree::parse(&md.file, md.orig_source());
            for oi in 0..self.order.len() {
                if let Some(e) = stopped(opts) {
                    return Err(e);
                }
                let a = self.order[oi];
                let key = self.cache_key(&run, m, a, md.src_id);
                let ci = self.cached(a, &md.path, key);
                if ci >= 0 {
                    let c = &self.cache[ci as usize];
                    for k in 0..c.findings.len() {
                        res.findings.push(c.findings[k].clone());
                    }
                    for k in 0..c.facts.len() {
                        run.facts.push(c.facts[k].clone());
                    }
                    continue;
                }
                let t0 = clock::monotonic_ns();
                let aid = run.ids[a as usize].clone();
                let mut pass = Pass {
                    s: s,
                    tree: &tree,
                    module: m,
                    id: aid.as_str(),
                    config: self.config[a as usize].as_str(),
                    reads: self.reads[a as usize].as_slice(),
                    run: &mut run,
                    out: Vector::<Finding>::new(),
                    facts: Vector::<Fact>::new(),
                    fact_bytes: 0,
                };
                let r = self.list[a as usize].run(&mut pass);
                let spent = clock::monotonic_ns() - t0;
                let out = replace(&mut pass.out, Vector::<Finding>::new());
                let mut facts = replace(&mut pass.facts, Vector::<Fact>::new());
                let fb = pass.fact_bytes;
                let mut err = switch r {
                    Ok(_) => Option::<ApiError>::None,
                    Err(e) => Option::<ApiError>::Some(e),
                };
                if err.is_none() && self.budget.time_ns != 0 && spent > self.budget.time_ns {
                    err = Some(ApiError::new(Code::Limit, "the analyzer passed its time budget"));
                }
                if err.is_none() && self.budget.fact_bytes != 0 && fb > self.budget.fact_bytes {
                    err = Some(ApiError::new(Code::Limit, "the analyzer passed its fact budget"));
                }
                if let Some(e) = err {
                    res.failures.push(
                        Failure { analyzer: run.ids[a as usize].clone(), file: md.file.clone(), error: e },
                    );
                    continue;
                }
                for k in 0..facts.len() {
                    facts[k].analyzer = a;
                }
                facts.sort_by(|x: &Fact, y: &Fact| x.key.cmp(&y.key));
                for k in 0..out.len() {
                    res.findings.push(out[k].clone());
                }
                for k in 0..facts.len() {
                    run.facts.push(facts[k].clone());
                }
                self.store(a, &md.path, key, out, facts);
            }
        }
        res.findings.sort_by(|x: &Finding, y: &Finding| finding_cmp(x, y));
        res.failures.sort_by(
            |x: &Failure, y: &Failure| {
                let c = x.analyzer.cmp(&y.analyzer);
                if c != 0 {
                    return c;
                }
                return x.file.cmp(&y.file);
            },
        );
        return Ok(res);
    }

    fn cache_key(self: &Self, run: &Run, m: u32, a: u32, src: u64) u64 {
        let mut h = fnv_str(0xcbf29ce484222325, &run.ids[a as usize]);
        h = fnv_u64(h, self.list[a as usize].version());
        h = fnv_str(h, &self.config[a as usize]);
        h = fnv_u64(h, src);
        for i in 0..run.facts.len() {
            let f = &run.facts[i];
            if !self.reads[a as usize].contains(&f.analyzer) || !run.reaches(m, &f.module) {
                continue;
            }
            h = fnv_u64(h, f.analyzer);
            h = fnv_str(h, &f.module);
            h = fnv_str(h, &f.key);
            h = fnv_bytes(h, &f.bytes);
        }
        return h;
    }

    const fn cached(self: &Self, a: u32, module: str, key: u64) i64 {
        for i in 0..self.cache.len() {
            let c = &self.cache[i];
            if c.analyzer == a && c.key == key && c.module.as_str() == module {
                return i as i64;
            }
        }
        return -1;
    }

    fn store(self: &mut Self, a: u32, module: str, key: u64, findings: Vector<Finding>, facts: Vector<Fact>) {
        for i in 0..self.cache.len() {
            if self.cache[i].analyzer == a && self.cache[i].module.as_str() == module {
                self.cache[i] = Cached {
                    analyzer: a,
                    module: String::from_str(module),
                    key: key,
                    findings: findings,
                    facts: facts,
                };
                return;
            }
        }
        self.cache.push(
            Cached { analyzer: a, module: String::from_str(module), key: key, findings: findings, facts: facts },
        );
    }
}

fn stopped(opts: &ses::RequestOptions) Option<ApiError> {
    if let Some(t) = &opts.cancel {
        if t.is_cancelled() {
            return Some(ApiError::new(Code::Cancelled, "the request was cancelled"));
        }
    }
    if opts.deadline_ns != 0 && clock::monotonic_ns() >= opts.deadline_ns {
        return Some(ApiError::new(Code::Deadline, "the request passed its deadline"));
    }
    return None;
}

fn visit(deps: &Vector<Vector<u32>>, i: u32, state: &mut Vector<u8>, order: &mut Vector<u32>) bool {
    if state[i as usize] == 2 {
        return true;
    }
    if state[i as usize] == 1 {
        return false;
    }
    state[i as usize] = 1;
    for k in 0..deps[i as usize].len() {
        if !visit(deps, deps[i as usize][k], state, order) {
            return false;
        }
    }
    state[i as usize] = 2;
    order.push(i);
    return true;
}

fn import_order(p: &loader::Package) Vector<u32> {
    let n = p.modules.len();
    let mut state = Vector::<u8>::new();
    state.resize_default(n);
    let mut out = Vector::<u32>::with_capacity(n);
    for m in 0..n {
        if state[m] != 0 {
            continue;
        }
        let mut stack = Vector::<(u32, u32)>::new();
        stack.push((m as u32, 0));
        state[m] = 1;
        while stack.len() != 0 {
            let top = stack.len() - 1;
            let (cur, k) = stack[top];
            let lo = p.idx().mod_imports[cur as usize];
            let hi = p.idx().mod_imports[cur as usize + 1];
            if lo + k < hi {
                stack[top] = (cur, k + 1);
                let c = p.idx().imports[(lo + k) as usize];
                if state[c as usize] == 0 {
                    state[c as usize] = 1;
                    stack.push((c, 0));
                }
            } else {
                let _ = stack.pop();
                out.push(cur);
            }
        }
    }
    return out;
}

fn closures(p: &loader::Package) Vector<Vector<bool>> {
    let n = p.modules.len();
    let mut out = Vector::<Vector<bool>>::with_capacity(n);
    for m in 0..n {
        let mut seen = Vector::<bool>::new();
        seen.resize_default(n);
        let mut stack = Vector::<u32>::new();
        stack.push(m as u32);
        while let Some(cur) = stack.pop() {
            for e in p.idx().mod_imports[cur as usize]..p.idx().mod_imports[cur as usize + 1] {
                let c = p.idx().imports[e as usize];
                if !seen[c as usize] {
                    seen[c as usize] = true;
                    stack.push(c);
                }
            }
        }
        out.push(seen);
    }
    return out;
}

const fn finding_cmp(x: &Finding, y: &Finding) i32 {
    let c = x.file.cmp(&y.file);
    if c != 0 {
        return c;
    }
    if x.start != y.start {
        return x.start.cmp(&y.start);
    }
    if x.end != y.end {
        return x.end.cmp(&y.end);
    }
    let c2 = x.analyzer.cmp(&y.analyzer);
    if c2 != 0 {
        return c2;
    }
    let c3 = x.rule.cmp(&y.rule);
    if c3 != 0 {
        return c3;
    }
    return x.message.cmp(&y.message);
}

const fn fnv_u64(h: u64, v: u64) u64 {
    let mut x = h;
    for i in 0..8 {
        x = (x ^ v >> (i * 8) as u64 & 0xFF).wrapping_mul(0x100000001b3);
    }
    return x;
}

const fn fnv_bytes(h: u64, b: Slice<u8>) u64 {
    let mut x = fnv_u64(h, b.len() as u64);
    for i in 0..b.len() {
        x = (x ^ b[i] as u64).wrapping_mul(0x100000001b3);
    }
    return x;
}

const fn fnv_str(h: u64, s: str) u64 {
    let mut x = fnv_u64(h, s.len() as u64);
    for i in 0..s.len() {
        x = (x ^ s.byte_at(i) as u64).wrapping_mul(0x100000001b3);
    }
    return x;
}

extend Finding as Clone {
    /// Return a deep copy of this finding and its edits.
    pub fn clone(self: &Self) Finding {
        let mut fx = Vector::<Edit>::with_capacity(self.fix.len());
        for i in 0..self.fix.len() {
            fx.push(Edit { start: self.fix[i].start, end: self.fix[i].end, text: self.fix[i].text.clone() });
        }
        return Finding {
            file: self.file.clone(),
            start: self.start,
            end: self.end,
            severity: self.severity,
            analyzer: self.analyzer.clone(),
            rule: self.rule.clone(),
            message: self.message.clone(),
            fix: fx,
        };
    }
}

extend Fact as Clone {
    pub fn clone(self: &Self) Fact {
        let mut b = Vector::<u8>::with_capacity(self.bytes.len());
        b.extend_copy(&self.bytes);
        return Fact { analyzer: self.analyzer, module: self.module.clone(), key: self.key.clone(), bytes: b };
    }
}

/// Standalone CLI driver executing `analyzers` on a project or file from `args` (supports `--fix`).
/// Returns `0` when clean, `1` when findings or failures exist, or `2` on setup/I/O error.
pub fn main_with(args: Slice<str>, analyzers: Vector<Box<dyn Analyzer>>) i32 {
    let mut fix = false;
    let mut target = ".";
    for i in 1..args.len() {
        if args[i] == "--fix" {
            fix = true;
        } else {
            target = args[i];
        }
    }
    let std_dir = stdlib_env("SC_STD_DIR", "std");
    let manifest = loader::join2(target, "build.toml");
    let opened = if dutil::file_mtime(&manifest) != 0 {
        ses::Session::open_project(target, ses::Config::host(&std_dir))
    } else {
        ses::Session::open_file(target, ses::Config::host(&std_dir))
    };
    let mut s = switch opened {
        Ok(s) => s,
        Err(e) => {
            eprintln("error: {}", e.message.as_str());
            return 2;
        },
    };
    return run_and_print(&mut s, analyzers, fix);
}

fn run_and_print(s: &mut ses::Session, analyzers: Vector<Box<dyn Analyzer>>, fix: bool) i32 {
    if let Err(e) = s.check() {
        eprintln("error: {}", e.message.as_str());
        return 2;
    }
    let mut runner = switch Runner::new(analyzers) {
        Ok(r) => r,
        Err(e) => {
            eprintln("error: {}", e.message.as_str());
            return 2;
        },
    };
    let opts = ses::RequestOptions::none();
    let res = switch runner.run(s, &opts) {
        Ok(r) => r,
        Err(e) => {
            eprintln("error: {}", e.message.as_str());
            return 2;
        },
    };
    let mut edits = syn::WorkspaceEdit::new();
    for i in 0..res.findings.len() {
        let f = &res.findings[i];
        let text = s.text(&f.file).unwrap_or(Option::<String>::None).unwrap_or(String::new());
        let (line, col) = line_col(&text, f.start);
        println(
            "{}:{}:{}: {}: {} [{}/{}]",
            f.file.as_str(),
            line,
            col,
            if f.severity == ses::SEV_ERROR {
                "error"
            } else {
                "warning"
            },
            f.message.as_str(),
            f.analyzer.as_str(),
            f.rule.as_str(),
        );
        for k in 0..f.fix.len() {
            edits.replace(&f.file, f.fix[k].start, f.fix[k].end, &f.fix[k].text);
        }
    }
    for i in 0..res.failures.len() {
        let e = &res.failures[i];
        println("{}: error: analyzer {} failed: {}", e.file.as_str(), e.analyzer.as_str(), e.error.message.as_str());
    }
    if fix && edits.edits.len() != 0 {
        switch edits.preview(s) {
            Ok(files) => {
                for i in 0..files.len() {
                    if !dutil::write_file_atomic(&files[i].file, &files[i].text) {
                        eprintln("error: cannot write '{}'", files[i].file.as_str());
                        return 2;
                    }
                }
            },
            Err(e) => {
                eprintln("error: the fixes do not apply: {}", e.message.as_str());
                return 2;
            },
        }
    }
    return if res.findings.len() != 0 || res.failures.len() != 0 {
        1
    } else {
        0
    };
}

fn stdlib_env(name: str, default: str) String {
    let v = stdlib::get_env(name).unwrap_or(String::new());
    if v.len() == 0 {
        return String::from_str(default);
    }
    return v;
}

const fn line_col(text: str, off: u32) (u32, u32) {
    let mut line: u32 = 1;
    let mut ls: usize = 0;
    let end = (off as usize).min(text.len());
    for i in 0..end {
        if text.byte_at(i) == b'\n' {
            line += 1;
            ls = i + 1;
        }
    }
    return (line, (end - ls) as u32 + 1);
}

/// Entry point for `super-c lint` tool plugins running `analyzers` against `project` with `std_dir`.
/// Returns `0` when clean, `1` when findings or failures exist, or `2` on setup error.
pub fn lint_tools(std_dir: str, project: str, analyzers: Vector<Box<dyn Analyzer>>) i32 {
    let mut s = switch ses::Session::open_project(project, ses::Config::host(std_dir)) {
        Ok(s) => s,
        Err(e) => {
            eprintln("error: {}", e.message.as_str());
            return 2;
        },
    };
    return run_and_print(&mut s, analyzers, false);
}
