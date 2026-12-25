// Incremental compiler analysis session (`api::session`): manages virtual/disk file overlays,
// runs codegen-free resolution, typechecking, borrow checking, and proofs, and exposes sorted
// diagnostics and loaded module views with cancellation, deadline, and memory limits.
import api::errors as *;
import api::source as *;
import module::loader as loader;
import lsp::analysis as an;
import build_system::manifest as bman;
import driver_shim as shim;
import std::parallel::task as ptask;
import std::platform::clock;
import utils::diag_codes as dc;

/// Per-request cancellation token, monotonic deadline (`0` = none), and result byte cap (`0` = unlimited).
pub struct RequestOptions {
    /// Cooperative cancellation token polled during long analysis and query loops.
    pub cancel: Option<ptask::CancelToken>,
    /// Absolute monotonic clock deadline in nanoseconds (`0` disables the timeout).
    pub deadline_ns: u64,
    /// Maximum result payload size in bytes (`0` disables the cap).
    pub result_limit: usize,
}

extend RequestOptions {
    /// Return default unbounded options with no cancellation token or deadline.
    pub fn none() RequestOptions {
        return RequestOptions { cancel: None };
    }

    /// Return options with a monotonic deadline `ms` milliseconds from now.
    pub fn within_ms(ms: u64) RequestOptions {
        return RequestOptions { cancel: None, deadline_ns: clock::monotonic_ns() + ms * 1000000 };
    }
}

/// Session configuration: `std` root directory, target OS index (`-1` = host), optional virtual
/// `FileProvider`, and retained-memory cap in bytes (`0` = unlimited).
pub struct Config {
    /// Filesystem path to the Super-C `std` library root directory.
    pub std_dir: String,
    /// Target OS index (`-1` resolves to the host platform via `sc_host_platform`).
    pub target: i32,
    /// Optional virtual `FileProvider` overriding direct host disk reads (`None` uses `DiskFiles`).
    pub files: Option<Box<dyn FileProvider>>,
    /// Soft cap on retained package/overlay bytes in `Session` (`0` = unlimited).
    pub memory_limit: usize,
}

extend Config {
    /// Create a host-targeted configuration reading directly from disk with `std_dir`.
    pub fn host(std_dir: str) Config {
        return Config { std_dir: String::from_str(std_dir), target: -1, files: None };
    }

    /// Create a host-targeted configuration backed by custom `FileProvider` `files`.
    pub fn with_files(std_dir: str, files: Box<dyn FileProvider>) Config {
        return Config { std_dir: String::from_str(std_dir), target: -1, files: Some(files) };
    }
}

// Open in-memory text overlay for one canonicalized source path inside `Session`.
struct Buffer {
    pub path: String, // canonicalized file path key
    pub text: String, // latest UTF-8 overlay contents
    pub version: i64, // monotonic per-buffer edit counter starting at 0
}

/// Atomic file change applied by `Session::apply`: either full replacement (`replace = true` with
/// empty `edits`) or UTF-8 byte-range `edits`, optionally guarded by `expected_version >= 0`.
pub struct Change {
    /// Path of the target file (canonicalized by `Session::apply`).
    pub path: String,
    /// Incremental non-overlapping UTF-8 byte edits; must be empty when `replace == true`.
    pub edits: Vector<Edit>,
    /// True to replace the entire buffer with `text`; false to apply `edits`.
    pub replace: bool,
    /// Full replacement UTF-8 text used only when `replace == true`.
    pub text: String,
    /// Required current buffer version (`>= 0`), or `-1` to skip optimistic version checking.
    pub expected_version: i64,
}

const S_NONE: u8 = 0;
const S_STALE: u8 = 1;
const S_CHECKED: u8 = 2;

/// Stateful compiler workspace holding open file overlays and the latest analyzed `Package`.
/// Call `check` or `check_with` after edits before issuing semantic or diagnostic queries.
pub struct Session {
    files: Option<Box<dyn FileProvider>>,
    std_dir: String,
    target: i32,
    memory_limit: usize,
    root_file: String,
    root_dir: String,
    lint_dir: String,
    bufs: Vector<Buffer>,
    pkg: loader::Package,
    diags: Vector<an::DiagRec>,
    state: u8,
    revision: u64,
}

// Stack-scoped callback bridge forwarding `module::loader` file I/O to a session's `FileProvider`
// and capturing the first `IoError` and path across the C-style callback boundary.
struct SourceCtx {
    pub files: *mut Box<dyn FileProvider>, // non-owning pointer valid for the enclosing `check` call
    pub err: Option<IoError>, // first I/O failure observed, sticky once set
    pub err_path: String, // path associated with `err`
}

fn source_read(ctx: *mut void, path: str, out: &mut String) bool {
    let c = unsafe &mut *(ctx as *mut SourceCtx);
    return switch unsafe (*c.files).read(path, out) {
        Ok(b) => b,
        Err(e) => {
            c.note(e, path);
            false
        },
    };
}

fn source_list(ctx: *mut void, dir: str, out: &mut Vector<String>) bool {
    let c = unsafe &mut *(ctx as *mut SourceCtx);
    return switch unsafe (*c.files).list(dir, out) {
        Ok(b) => b,
        Err(e) => {
            c.note(e, dir);
            false
        },
    };
}

extend SourceCtx {
    fn note(self: &mut Self, e: IoError, path: str) {
        if self.err.is_none() {
            self.err = Some(e);
            self.err_path = String::from_str(path);
        }
    }
}

// Non-owning `FileProvider` adapter borrowing a session's provider for temporary trial checks
// (`Session::errors_with`) without transferring ownership of the boxed provider.
struct Lent {
    pub files: *mut Box<dyn FileProvider>, // borrowed provider pointer valid for the trial session's lifetime
}

extend Lent as FileProvider {
    pub fn read(self: &mut Self, path: str, out: &mut String) Result<bool, IoError> {
        return unsafe (*self.files).read(path, out);
    }

    pub fn list(self: &mut Self, dir: str, out: &mut Vector<String>) Result<bool, IoError> {
        return unsafe (*self.files).list(dir, out);
    }
}

fn bc_poll(_ctx: *mut void, _between: bool) bool {
    return loader::poll_stop();
}

extend Session {
    /// Open a project session from `build.toml` inside `dir`.
    /// Errors: `InvalidArgument` if `build.toml` is missing, `ParseFailed` if invalid, or `Io`.
    pub fn open_project(dir: str, cfg: Config) Result<Session, ApiError> {
        let mut s = Session::make(cfg);
        let mp = loader::join2(dir, "build.toml");
        let mut root = String::new();
        let mut text = String::new();
        let read = s.read_file(&mp, &mut text)?;
        if !read {
            return Err(ApiError::new(Code::InvalidArgument, "the directory holds no build.toml"));
        }
        let (mo, errs) = bman::parse_check(&text, "", false);
        if mo.is_none() || errs.has_errors() {
            return Err(ApiError::at(Code::ParseFailed, "build.toml does not load", &mp, 0, 0));
        }
        let m = mo.unwrap();
        root = loader::join2(dir, &m.root);
        s.lint_dir = s.canon(dir);
        s.root_file = s.canon(&root);
        s.root_dir = String::from_str(loader::dirname_of(&s.root_file));
        return Ok(s);
    }

    /// Open a single-file session rooted at `path`.
    pub fn open_file(path: str, cfg: Config) Result<Session, ApiError> {
        let mut s = Session::make(cfg);
        s.root_file = s.canon(path);
        s.root_dir = String::from_str(loader::dirname_of(&s.root_file));
        return Ok(s);
    }

    fn make(cfg: Config) Session {
        let mut c = cfg;
        return Session {
            files: replace(&mut c.files, Option::<Box<dyn FileProvider>>::None),
            std_dir: replace(&mut c.std_dir, String::new()),
            target: if c.target < 0 {
                unsafe shim::sc_host_platform()
            } else {
                c.target
            },
            memory_limit: c.memory_limit,
            pkg: loader::Package::new(),
            state: S_NONE,
        };
    }

    fn canon(self: &Self, path: str) String {
        if self.files.is_none() {
            return an::canon_path(path);
        }
        return String::from_str(path);
    }

    fn read_file(self: &mut Self, path: str, out: &mut String) Result<bool, ApiError> {
        let mut disk = DiskFiles {};
        let r = switch &mut self.files {
            Some(f) => f.read(path, out),
            None => disk.read(path, out),
        };
        return switch r {
            Ok(b) => Ok(b),
            Err(e) => Err(ApiError::io(e, path)),
        };
    }

    const fn buffer(self: &Self, path: str) i64 {
        for i in 0..self.bufs.len() {
            if self.bufs[i].path.as_str() == path {
                return i as i64;
            }
        }
        return -1;
    }

    /// Return the canonicalized root source file path for this session.
    pub const fn root_file(self: &Self) str {
        return self.root_file.as_str();
    }

    /// Return the monotonically increasing revision counter bumped on every input change or reload.
    pub const fn revision(self: &Self) u64 {
        return self.revision;
    }

    /// Return the current overlay buffer version for `path`, or `-1` if `path` is not open in memory.
    pub fn version(self: &Self, path: str) i64 {
        let b = self.buffer(self.canon(path).as_str());
        if b < 0 {
            return -1;
        }
        return self.bufs[b as usize].version;
    }

    /// Read the current text of `path` from the in-memory overlay or underlying `FileProvider`, or `None` if absent.
    pub fn text(self: &mut Self, path: str) Result<Option<String>, ApiError> {
        let cp = self.canon(path);
        let b = self.buffer(&cp);
        if b >= 0 {
            return Ok(Some(self.bufs[b as usize].text.clone()));
        }
        let mut t = String::new();
        if self.read_file(&cp, &mut t)? {
            return Ok(Some(t));
        }
        return Ok(None);
    }

    /// Insert or replace the in-memory buffer for `path`, mark analysis stale, and return its new buffer version.
    pub fn set_text(self: &mut Self, path: str, text: str) i64 {
        let cp = self.canon(path);
        let b = self.buffer(&cp);
        self.changed();
        if b < 0 {
            self.bufs.push(Buffer { path: cp, text: String::from_str(text), version: 0 });
            return 0;
        }
        let bb = self.bufs.index_mut(b as usize);
        bb.text = String::from_str(text);
        bb.version += 1;
        return bb.version;
    }

    /// Load `path` from the `FileProvider` into an in-memory buffer (no-op if already open) and return its version.
    /// Errors: `InvalidArgument` if `path` does not exist, or `Io`.
    pub fn open(self: &mut Self, path: str) Result<i64, ApiError> {
        let cp = self.canon(path);
        let b = self.buffer(&cp);
        if b >= 0 {
            return Ok(self.bufs[b as usize].version);
        }
        let mut t = String::new();
        if !self.read_file(&cp, &mut t)? {
            return Err(ApiError::at(Code::InvalidArgument, "no such file", &cp, 0, 0));
        }
        self.changed();
        self.bufs.push(Buffer { path: cp, text: t, version: 0 });
        return Ok(0);
    }

    /// Close the in-memory buffer for `path`, dropping cached analysis if disk contents differ; returns true if open.
    pub fn close(self: &mut Self, path: str) bool {
        let cp = self.canon(path);
        let b = self.buffer(&cp);
        if b < 0 {
            return false;
        }
        let gone = self.bufs.remove(b as usize).unwrap();
        let mut t = String::new();
        let same = switch self.read_file(&cp, &mut t) {
            Ok(b) => b && t.as_str() == gone.text.as_str(),
            Err(_) => false,
        };
        if !same {
            self.reload();
        }
        return true;
    }

    /// Drop cached analysis and increment the revision so the next `check` reloads from scratch.
    pub fn reload(self: &mut Self) {
        self.revision += 1;
        if self.state != S_NONE {
            self.drop_analysis();
        }
    }

    /// Validate and atomically apply a batch of file `changes`, returning the new session revision.
    /// Errors: `InvalidArgument` on duplicate files, version mismatch, missing file, or invalid/overlapping edits.
    pub fn apply(self: &mut Self, changes: Slice<Change>) Result<u64, ApiError> {
        let mut texts = Vector::<String>::with_capacity(changes.len());
        let mut paths = Vector::<String>::with_capacity(changes.len());
        for i in 0..changes.len() {
            let c = &changes[i];
            let cp = self.canon(&c.path);
            for k in 0..paths.len() {
                if paths[k].as_str() == cp.as_str() {
                    return Err(ApiError::at(Code::InvalidArgument, "two changes name one file", &cp, 0, 0));
                }
            }
            if c.expected_version >= 0 && self.version(&cp) != c.expected_version {
                return Err(ApiError::at(Code::InvalidArgument, "the file is not at the expected version", &cp, 0, 0));
            }
            if c.edits.len() == 0 && c.replace {
                texts.push(c.text.clone());
            } else {
                let cur = switch self.text(&cp)? {
                    Some(t) => t,
                    None => {
                        return Err(ApiError::at(Code::InvalidArgument, "no such file", &cp, 0, 0));
                    },
                };
                let mut out = String::new();
                if let Err(e) = apply_edits(&cur, &c.edits, &mut out) {
                    let mut ee = e;
                    ee.file = cp.clone();
                    return Err(ee);
                }
                texts.push(out);
            }
            paths.push(cp);
        }
        for i in 0..paths.len() {
            let _ = self.set_text(&paths[i], &texts[i]);
        }
        return Ok(self.revision);
    }

    const fn changed(self: &mut Self) {
        self.revision += 1;
        if self.state == S_CHECKED {
            self.state = S_STALE;
        }
    }

    /// Return true when cached analysis matches the current session inputs.
    pub const fn checked(self: &Self) bool {
        return self.state == S_CHECKED;
    }

    /// Analyze current inputs with unbounded `RequestOptions::none()`.
    pub fn check(self: &mut Self) Result<Unit, ApiError> {
        let opts = RequestOptions::none();
        return self.check_with(&opts);
    }

    /// Incrementally or fully analyze current inputs (including borrowck and proofs) under `opts`.
    /// Errors: `Io`, `Cancelled`, `Deadline`, `InvalidArgument` (unreadable root), or `Limit` (memory cap).
    pub fn check_with(self: &mut Self, opts: &RequestOptions) Result<Unit, ApiError> {
        if self.state == S_CHECKED {
            return Ok(Unit {});
        }
        let mut req = loader::StopReq {
            tok: switch &opts.cancel {
                Some(t) => t,
                None => null,
            },
            deadline: opts.deadline_ns,
            poll_fn: None,
            poll_ctx: null,
            stopped: false,
        };
        let mut sc = SourceCtx { files: null, err: None };
        let fsrc = loader::FileSource { ctx: &mut sc, read: source_read, list: source_list };
        if let Some(f) = &mut self.files {
            sc.files = f;
            loader::set_files(&fsrc);
        }
        let mut log = String::new();
        loader::set_load_log(&mut log);
        loader::set_stop(&mut req);
        self.analyze();
        loader::set_stop(null);
        loader::set_load_log(null);
        loader::set_files(null);
        if req.stopped || sc.err.is_some() {
            self.drop_analysis();
            if let Some(e) = sc.err {
                return Err(ApiError::io(e, &sc.err_path));
            }
            let cancelled = switch &opts.cancel {
                Some(t) => t.is_cancelled(),
                None => false,
            };
            return Err(
                if cancelled {
                    ApiError::new(Code::Cancelled, "the request was cancelled")
                } else {
                    ApiError::new(Code::Deadline, "the request passed its deadline")
                },
            );
        }
        if log.len() != 0 && !self.root_loaded() {
            self.drop_analysis();
            return Err(ApiError::at(Code::InvalidArgument, "the root file does not read", &self.root_file, 0, 0));
        }
        if self.memory_limit != 0 && self.pkg.retained_bytes() > self.memory_limit {
            self.drop_analysis();
            return Err(ApiError::new(Code::Limit, "the analysis retains more than the session's memory limit"));
        }
        self.state = S_CHECKED;
        return Ok(Unit {});
    }

    const fn root_loaded(self: &Self) bool {
        for i in 0..self.pkg.modules.len() {
            if self.pkg.modules[i].file.as_str() == self.root_file.as_str() {
                return true;
            }
        }
        return false;
    }

    fn drop_analysis(self: &mut Self) {
        self.pkg = loader::Package::new();
        self.diags = Vector::<an::DiagRec>::new();
        self.state = S_NONE;
    }

    fn analyze(self: &mut Self) {
        let mut ovf = Vector::<str>::with_capacity(self.bufs.len());
        let mut ovt = Vector::<str>::with_capacity(self.bufs.len());
        for i in 0..self.bufs.len() {
            ovf.push(&self.bufs[i].path);
            ovt.push(&self.bufs[i].text);
        }
        let mut done = false;
        if self.state == S_STALE && self.pkg.modules.len() != 0 {
            let mut st = an::RecompileStats {};
            let mut d = replace(&mut self.diags, Vector::<an::DiagRec>::new());
            done = an::recompile(
                &mut self.pkg,
                self.target,
                &self.root_file,
                &self.lint_dir,
                &ovf,
                &ovt,
                &mut d,
                &mut st,
            );
            self.diags = d;
        }
        if loader::poll_stop() {
            return;
        }
        if !done {
            let mut of = Vector::<String>::with_capacity(self.bufs.len());
            let mut ot = Vector::<String>::with_capacity(self.bufs.len());
            for i in 0..self.bufs.len() {
                of.push(self.bufs[i].path.clone());
                ot.push(self.bufs[i].text.clone());
            }
            self.pkg = loader::Package::new();
            self.diags = Vector::<an::DiagRec>::new();
            self.pkg = an::compile_keeping(
                &self.root_file,
                &self.root_dir,
                "",
                &self.std_dir,
                self.target,
                of,
                ot,
                &self.lint_dir,
                true,
                &mut self.diags,
            );
        }
        for _ in 0..self.pkg.modules.len() + 1 {
            if loader::poll_stop() || !an::borrowck_runnable(&mut self.pkg, &self.diags, &ovf) {
                return;
            }
            let r = an::borrowck_pending(&mut self.pkg, &mut self.diags, &ovf, bc_poll, null);
            if r.canceled {
                return;
            }
        }
    }

    /// Speculatively check a scratch copy of this session with `(paths, texts)` overlaid and return its error count.
    pub fn errors_with(self: &mut Self, paths: Slice<String>, texts: Slice<String>) Result<usize, ApiError> {
        let files = switch &mut self.files {
            Some(f) => Option::<Box<dyn FileProvider>>::Some(Box::new(Lent { files: f })),
            None => Option::<Box<dyn FileProvider>>::None,
        };
        let mut scratch = Session {
            files: files,
            std_dir: self.std_dir.clone(),
            target: self.target,
            root_file: self.root_file.clone(),
            root_dir: self.root_dir.clone(),
            lint_dir: self.lint_dir.clone(),
            pkg: loader::Package::new(),
            state: S_NONE,
        };
        for i in 0..self.bufs.len() {
            let _ = scratch.set_text(&self.bufs[i].path, &self.bufs[i].text);
        }
        for i in 0..paths.len() {
            let _ = scratch.set_text(&paths[i], &texts[i]);
        }
        scratch.check()?;
        let mut n: usize = 0;
        for k in 0..scratch.diags.len() {
            if scratch.diags[k].severity == SEV_ERROR {
                n += 1;
            }
        }
        return Ok(n);
    }

    /// Return approximate bytes retained by the checked `Package`.
    pub const fn retained_bytes(self: &Self) usize {
        return self.pkg.retained_bytes();
    }

    /// Return a deterministic iterator over all diagnostics of the current checked state.
    /// Errors: `NotChecked` if the session has not been checked for its current inputs.
    pub fn diagnostics(self: &Self) Result<Diagnostics, ApiError> {
        if self.state != S_CHECKED {
            return Err(ApiError::new(Code::NotChecked, "the session holds no analysis of its current inputs"));
        }
        let mut order = Vector::<u32>::with_capacity(self.diags.len());
        for i in 0..self.diags.len() {
            order.push(i as u32);
        }
        order.sort_stable_by(|a: &u32, b: &u32| self.diag_cmp(*a, *b));
        return Ok(Diagnostics { s: self, order: order, at: 0 });
    }

    const fn diag_cmp(self: &Self, a: u32, b: u32) i32 {
        let x = &self.diags[a as usize];
        let y = &self.diags[b as usize];
        let c = self.pkg.modules[x.module as usize].file.cmp(&self.pkg.modules[y.module as usize].file);
        if c != 0 {
            return c;
        }
        if x.start != y.start {
            return if x.start < y.start {
                -1
            } else {
                1
            };
        }
        if x.len != y.len {
            return if x.len < y.len {
                -1
            } else {
                1
            };
        }
        if x.severity != y.severity {
            return x.severity as i32 - y.severity as i32;
        }
        return x.msg.cmp(&y.msg);
    }

    /// Return an iterator over all loaded modules in the current checked state.
    /// Errors: `NotChecked` if the session has not been checked for its current inputs.
    pub fn modules(self: &Self) Result<Modules, ApiError> {
        if self.state != S_CHECKED {
            return Err(ApiError::new(Code::NotChecked, "the session holds no analysis of its current inputs"));
        }
        return Ok(Modules { s: self, at: 0 });
    }

    /// Look up the checked `Module` loaded from `path`, or `None` if unchecked or absent.
    pub fn module_of(self: &Self, path: str) Option<Module> {
        if self.state != S_CHECKED {
            return None;
        }
        let cp = self.canon(path);
        for i in 0..self.pkg.modules.len() {
            if self.pkg.modules[i].file.as_str() == cp.as_str() {
                return Some(Module { s: self, i: i as u32 });
            }
        }
        return None;
    }

    pub(package) const fn package(self: &Self) &loader::Package {
        return &self.pkg;
    }

    pub(package) const fn package_mut(self: &mut Self) &mut loader::Package {
        return &mut self.pkg;
    }
}

/// Diagnostic severity: fatal error.
pub const SEV_ERROR: u8 = 1;
/// Diagnostic severity: non-fatal warning.
pub const SEV_WARNING: u8 = 2;

/// Borrowed view of one diagnostic produced by `Session::check`.
pub struct Diag<'s> {
    s: &'s Session,
    i: u32,
}

extend<'s> Diag<'s> {
    const fn rec(self: &Self) &'s an::DiagRec {
        return &self.s.diags[self.i as usize];
    }

    /// Return the path of the file owning this diagnostic.
    pub const fn file(self: &Self) str<'s> {
        return self.s.pkg.modules[self.rec().module as usize].file.as_str();
    }

    /// Return the inclusive start byte offset of the diagnostic span.
    pub const fn start(self: &Self) u32 {
        return self.rec().start;
    }

    /// Return the exclusive end byte offset of the diagnostic span.
    pub const fn end(self: &Self) u32 {
        return self.rec().start + self.rec().len;
    }

    /// Return the severity code (`SEV_ERROR` or `SEV_WARNING`).
    pub const fn severity(self: &Self) u8 {
        return self.rec().severity;
    }

    /// Return the stable numeric diagnostic code from `utils::diag_codes`.
    pub const fn code(self: &Self) u16 {
        return self.rec().code;
    }

    /// Return the stable snake_case diagnostic name, or empty if uncoded.
    pub const fn code_name(self: &Self) str<'static> {
        return dc::name(self.rec().code);
    }

    /// Return the primary diagnostic message text.
    pub const fn message(self: &Self) str<'s> {
        return self.rec().msg.as_str();
    }

    /// Return the machine-applicable quick-fix `Edit`, if one was attached.
    pub fn fix(self: &Self) Option<Edit> {
        let r = self.rec();
        if r.fix_kind < 0 {
            return None;
        }
        let text = switch r.fix_kind {
            1 => String::from_str("_"),
            2 => String::from_str("const "),
            4 => r.fix_text.clone(),
            _ => String::new(),
        };
        let end = if r.fix_kind == 1 || r.fix_kind == 2 {
            r.fix_start
        } else {
            r.fix_end
        };
        return Some(Edit { start: r.fix_start, end: end, text: text });
    }
}

/// Sorted iterator yielding borrowed `Diag` handles from a checked `Session`.
pub struct Diagnostics<'s> {
    s: &'s Session,
    order: Vector<u32>,
    at: usize,
}

extend<'s> Diagnostics<'s> as Iterator<Diag<'s>> {
    /// Yield the next diagnostic in deterministic `(file, start, len, severity, message)` order.
    pub fn next(self: &mut Self) Option<Diag<'s>> {
        if self.at >= self.order.len() {
            return None;
        }
        self.at += 1;
        return Some(Diag { s: self.s, i: self.order[self.at - 1] });
    }

    /// Return the exact remaining diagnostic count.
    pub fn size_hint(self: &Self) (usize, Option<usize>) {
        let n = self.order.len() - self.at;
        return (n, Option::<usize>::Some(n));
    }
}

/// Borrowed view of a loaded module inside a checked `Session`.
pub struct Module<'s> {
    s: &'s Session,
    i: u32,
}

extend<'s> Module<'s> {
    /// Return the `::`-separated module path.
    pub const fn path(self: &Self) str<'s> {
        return self.s.pkg.modules[self.i as usize].path.as_str();
    }

    /// Return the filesystem path from which this module was loaded.
    pub const fn file(self: &Self) str<'s> {
        return self.s.pkg.modules[self.i as usize].file.as_str();
    }

    /// Return the original user source text (excluding any synthesized `gen_struct` suffix).
    pub const fn text(self: &Self) str<'s> {
        return self.s.pkg.modules[self.i as usize].orig_source();
    }

    /// Return true if this module is part of the auto-imported standard prelude.
    pub const fn prelude(self: &Self) bool {
        return self.s.pkg.modules[self.i as usize].prelude;
    }

    /// Return the dense module index within the session's `Package`.
    pub const fn index(self: &Self) u32 {
        return self.i;
    }
}

/// Iterator yielding borrowed `Module` views from a checked `Session`.
pub struct Modules<'s> {
    s: &'s Session,
    at: u32,
}

extend<'s> Modules<'s> as Iterator<Module<'s>> {
    /// Yield the next loaded module in package order.
    pub fn next(self: &mut Self) Option<Module<'s>> {
        if self.at as usize >= self.s.pkg.modules.len() {
            return None;
        }
        self.at += 1;
        return Some(Module { s: self.s, i: self.at - 1 });
    }

    /// Return the exact remaining module count.
    pub fn size_hint(self: &Self) (usize, Option<usize>) {
        let n = self.s.pkg.modules.len() - self.at as usize;
        return (n, Option::<usize>::Some(n));
    }
}
