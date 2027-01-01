// Package loading, import resolution, parallel parsing, and prelude/backend setup.
import module::loader::core as *;
import module::loader::index as *;
import stdio;
import driver_shim as shim;
import std::platform::fs;
import lexer::token as tok;
import lexer::lexer as lexer;
import lexer::token_type as tt;
import ast::ast as *;
import ast::parser as parser;
import std::parallel::atomics as atm;
import std::parallel::sync as psy;
import std::parallel::runtime as prt;
import ir::cpu_features as cf;
import target::table as tgt;
import utils::persist as *;
import driver::util as dutil;
import utils::errors as errs;
import build_system::manifest as bman;

pub(package) fn vendor_root(path: str, file: str) (String, String) {
    if !path.starts_with("vendor::") {
        return (String::new(), String::new());
    }
    let rest = path.slice(8, path.len());
    let f = rest.find("::");
    if f <= 0 {
        return (String::new(), String::new());
    }
    let name = rest.slice(0, f as usize);
    let mut key = String::from_str("vendor/");
    key.push_str(name);
    key.push_byte(b'/');
    let mut base = String::new();
    if file.starts_with(&key) {
        base.push_str(key.as_str().slice(0, key.len() - 1));
    } else {
        let mut sk = String::from_str("/");
        sk.push_str(&key);
        let at = file.find(&sk);
        if at < 0 {
            return (String::new(), String::new());
        }
        base.push_str(file.slice(0, at as usize + sk.len() - 1));
    }
    let mut prefix = String::from_str("vendor::");
    prefix.push_str(name);
    prefix.push_str("::");
    return (base, prefix);
}

fn vendor_std_internals(vbase: str) bool {
    if vbase.is_empty() {
        return false;
    }
    let mp = join2(vbase, "build.toml");
    let mut mt: i64 = 0;
    let t = read_file_mt(&mp, &mut mt);
    if t.is_none() {
        return false;
    }
    let src = t.unwrap();
    let (m, _) = bman::parse_check(&src, "", true);
    return m.is_some() && m.unwrap().std_internals;
}

fn vendor_import(
    dc: &mut DirCache,
    vbase: str,
    vprefix: str,
    ast: &Ast,
    src: str,
    parts: NodeList,
    path: &mut String,
    file: &mut String,
) bool {
    let cp = join_parts(ast, src, parts, "::");
    if cp.as_str() == "std" || cp.as_str().starts_with("std::") {
        return false;
    }
    let src_base = join2(vbase, "src");
    for (base, pre) in [(vbase, ""), (src_base.as_str(), "src::")] {
        let f = module_file_path(base, ast, src, parts);
        let i = module_index_path(base, ast, src, parts);
        let mut d = String::new();
        if dc.exists(&f) {
            *file = f;
        } else if dc.exists(&i) {
            *file = i;
        } else if dc.listed(f.as_str().slice(0, f.len() - 4)) {
            d.push_str(f.as_str().slice(0, f.len() - 4));
            d.push_byte(b'/');
            *file = d;
        } else {
            continue;
        }
        let mut mp = String::from_str(vprefix);
        mp.push_str(pre);
        mp.push_str(&cp);
        *path = mp;
        return true;
    }
    return false;
}

fn resolve_import_file(
    dc: &mut DirCache,
    root_dir: str,
    alt_root: str,
    std_root: str,
    ast: &Ast,
    src: str,
    parts: NodeList,
) String {
    let root_rel = module_file_path(root_dir, ast, src, parts);
    if dc.exists(&root_rel) {
        return root_rel;
    }
    let root_idx = module_index_path(root_dir, ast, src, parts);
    if dc.exists(&root_idx) {
        return root_idx;
    }
    if !alt_root.is_empty() {
        let alt_rel = module_file_path(alt_root, ast, src, parts);
        if dc.exists(&alt_rel) {
            return alt_rel;
        }
    }
    if std_root.is_empty() {
        return root_rel;
    }
    let std_rel = module_file_path(std_root, ast, src, parts);
    if dc.exists(&std_rel) {
        return std_rel;
    }
    let std_idx = module_index_path(std_root, ast, src, parts);
    if dc.exists(&std_idx) {
        return std_idx;
    }
    let ffi_base = join2(std_root, "ffi");
    let ffi_rel = module_file_path(&ffi_base, ast, src, parts);
    if dc.exists(&ffi_rel) {
        return ffi_rel;
    }
    for r in [root_dir, alt_root, std_root] {
        if !r.is_empty() {
            let f = module_file_path(r, ast, src, parts);
            let d = f.as_str().slice(0, f.len() - 4);
            if dc.listed(d) {
                let mut out = String::from_str(d);
                out.push_byte(b'/');
                return out;
            }
        }
    }
    return root_rel;
}

const fn is_import_ident(k: tt::TokenType) bool {
    return k == tt::TokenType::Identifier || k == tt::TokenType::Underscore || k == tt::TokenType::Static || k == tt::TokenType::StaticAssert || k == tt::TokenType::VaStart || k == tt::TokenType::VaArg || k == tt::TokenType::VaEnd;
}

fn import_rel_resolves(dc: &mut DirCache, root_dir: str, alt_root: str, std_root: str, rel: str, last: str) bool {
    let mut p = String::with_capacity(root_dir.len() + rel.len() + last.len() + 8);
    p.push_str(root_dir);
    p.push_byte(b'/');
    p.push_str(rel);
    p.push_str(".spc");
    if dc.exists(&p) {
        return true;
    }
    p.clear();
    p.push_str(root_dir);
    p.push_byte(b'/');
    p.push_str(rel);
    p.push_byte(b'/');
    p.push_str(last);
    p.push_str(".spc");
    if dc.exists(&p) {
        return true;
    }
    if !alt_root.is_empty() {
        p.clear();
        p.push_str(alt_root);
        p.push_byte(b'/');
        p.push_str(rel);
        p.push_str(".spc");
        if dc.exists(&p) {
            return true;
        }
    }
    if !std_root.is_empty() {
        p.clear();
        p.push_str(std_root);
        p.push_byte(b'/');
        p.push_str(rel);
        p.push_str(".spc");
        if dc.exists(&p) {
            return true;
        }
        p.clear();
        p.push_str(std_root);
        p.push_byte(b'/');
        p.push_str(rel);
        p.push_byte(b'/');
        p.push_str(last);
        p.push_str(".spc");
        if dc.exists(&p) {
            return true;
        }
        p.clear();
        p.push_str(std_root);
        p.push_str("/ffi/");
        p.push_str(rel);
        p.push_str(".spc");
        if dc.exists(&p) {
            return true;
        }
    }
    for r in [root_dir, alt_root, std_root] {
        if !r.is_empty() {
            p.clear();
            p.push_str(r);
            p.push_byte(b'/');
            p.push_str(rel);
            if dc.listed(&p) {
                return true;
            }
        }
    }
    return false;
}

fn extract_file_imports(
    path: str,
    recycled: &mut Vector<tok::Token>,
    out_rels: &mut Vector<String>,
    out_lasts: &mut Vector<String>,
) bool {
    let r = read_file(path);
    if r.is_none() {
        return true;
    }
    let mut src = r.unwrap();
    let mut lx = lexer::Lexer::new(&mut src, path);
    recycled.clear();
    lx.tokens = replace(recycled, Vector::<tok::Token>::new());
    lx.scan_tokens();
    let has_err = lx.has_errors();
    *recycled = lx.take_tokens();
    if has_err {
        return true;
    }
    let s = src.as_str();
    let n = recycled.len();
    let mut depth: i32 = 0;
    let mut i: usize = 0;
    while i < n {
        let k = recycled[i].kind();
        if k == tt::TokenType::LeftBrace {
            depth += 1;
            i += 1;
        } else if k == tt::TokenType::RightBrace {
            if depth > 0 {
                depth -= 1;
            }
            i += 1;
        } else if depth == 0 && k == tt::TokenType::Import {
            i += 1;
            if i < n && is_import_ident(recycled[i].kind()) {
                let mut rel = String::new();
                let mut last = String::new();
                loop {
                    let t = recycled[i];
                    let seg = s.slice(t.start() as usize, t.end() as usize);
                    if rel.len() != 0 {
                        rel.push_byte(b'/');
                    }
                    rel.push_str(seg);
                    last.clear();
                    last.push_str(seg);
                    i += 1;
                    if i + 1 < n && recycled[i].kind() == tt::TokenType::PathSeparator && is_import_ident(
                        recycled[i + 1].kind(),
                    ) {
                        i += 1;
                    } else {
                        break;
                    }
                }
                out_rels.push(rel);
                out_lasts.push(last);
            }
        } else {
            i += 1;
        }
    }
    return false;
}

fn imports_resolve_parse(dc: &mut DirCache, path: str, root_dir: str, alt_root: str, std_root: str) bool {
    let r = read_file(path);
    if r.is_none() {
        return true;
    }
    let mut src = r.unwrap();
    let pr = parse_source_q(&mut src, path, false, Vector::<tok::Token>::new(), true);
    if !pr.ok {
        return true;
    }
    let a = &pr.ast;
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let n = a.at_const(a.list(items)[i as usize]);
        if n.kind == NodeKind::NODE_IMPORT {
            let f = resolve_import_file(dc, root_dir, alt_root, std_root, a, &src, n.as_data.import_decl.path);
            if !f.as_str().ends_with("/") && !dc.exists(&f) {
                return false;
            }
        }
    }
    return true;
}

// Per-file output slot from parallel import pre-scanning in `imports_resolve_batch`.
struct ImpScanItem {
    skip: bool,
    rels: Vector<String>,
    lasts: Vector<String>,
}

// Shared atomic work-queue context for `imp_scan_worker` threads.
struct ImpScanCtx {
    files: *const Vector<String>,
    out: *mut ImpScanItem,
    next: atm::Atomic<usize>,
    n: usize,
}

fn imp_scan_worker(ctx: *const ImpScanCtx) {
    let mut recycled = Vector::<tok::Token>::new();
    loop {
        let k = unsafe (*ctx).next.fetch_add(1, atm::MemoryOrder::Relaxed);
        if k >= unsafe (*ctx).n {
            return;
        }
        let f = unsafe (*(*ctx).files).at(k).as_str();
        let slot = unsafe &mut *((*ctx).out + k);
        slot.skip = extract_file_imports(f, &mut recycled, &mut slot.rels, &mut slot.lasts);
    }
}

pub(package) fn imports_resolve_batch(files: &Vector<String>, root_dir: str, alt_root: str, std_dir: str, jobs: u32) Vector<
    bool
> {
    let n = files.len();
    let mut ok = Vector::<bool>::with_capacity(n);
    if n == 0 {
        return ok;
    }
    let mut items = Vector::<ImpScanItem>::with_capacity(n);
    for _ in 0..n {
        items.push(ImpScanItem { skip: false, rels: Vector::<String>::new(), lasts: Vector::<String>::new() });
    }
    let mut nw = if jobs == 0 {
        1usize
    } else {
        jobs as usize
    };
    if nw > n {
        nw = n;
    }
    let ctx = ImpScanCtx { files: files, out: items.index_mut(0), next: atm::Atomic::<usize>::new(0), n: n };
    if nw > 1 {
        prt::set_stack_size(8usize << 20);
        prt::set_worker_count(nw);
        let wg = psy::WaitGroup::new();
        let ctx_addr = ((&ctx) as *const ImpScanCtx) as usize;
        for _ in 1..nw {
            wg.add(1);
            let wgc = wg.clone();
            launch || {
                imp_scan_worker(ctx_addr as *const ImpScanCtx);
                wgc.done();
            };
        }
        imp_scan_worker(&ctx);
        wg.wait_masked();
    } else {
        imp_scan_worker(&ctx);
    }
    let mut dc = DirCache {};
    let std_root = dirname_of(std_dir);
    for k in 0..n {
        let it = items.at(k);
        if it.skip {
            ok.push(true);
            continue;
        }
        let mut all_ok = true;
        for j in 0..it.rels.len() {
            if !import_rel_resolves(&mut dc, root_dir, alt_root, std_root, &it.rels[j], &it.lasts[j]) {
                all_ok = false;
                break;
            }
        }
        if !all_ok {
            all_ok = imports_resolve_parse(&mut dc, files.at(k).as_str(), root_dir, alt_root, std_root);
        }
        ok.push(all_ok);
    }
    return ok;
}

pub(package) fn imports_resolve(path: str, root_dir: str, alt_root: str, std_dir: str) bool {
    let mut recycled = Vector::<tok::Token>::new();
    let mut rels = Vector::<String>::new();
    let mut lasts = Vector::<String>::new();
    if extract_file_imports(path, &mut recycled, &mut rels, &mut lasts) {
        return true;
    }
    let mut dc = DirCache {};
    let std_root = dirname_of(std_dir);
    for j in 0..rels.len() {
        if !import_rel_resolves(&mut dc, root_dir, alt_root, std_root, &rels[j], &lasts[j]) {
            return imports_resolve_parse(&mut dc, path, root_dir, alt_root, std_root);
        }
    }
    return true;
}

fn parse_source(source: &mut String, file: str, bootstrap_tags: bool, recycled: Vector<tok::Token>) ParseResult {
    return parse_source_q(source, file, bootstrap_tags, recycled, false);
}

/// Compute `(tok_id, loc_tok_id)` for a scanned token stream:
/// `tok_id` hashes `(kind, slice)` ignoring comments and whitespace;
/// `loc_tok_id` hashes `(kind, line, col, slice)` ignoring comments while preserving token positions.
/// Returns non-zero values (bit 0 set) so 0 remains the uncomputed sentinel.
pub(package) const fn hash_token_stream(src: str, toks: &Vector<tok::Token>) (u64, u64) {
    let mut ht = dutil::FNV_BASIS;
    let mut hl = dutil::FNV_BASIS;
    let mut pos: usize = 0;
    let mut line: u32 = 1;
    let mut line_start: usize = 0;
    let n = src.len();
    for i in 0..toks.len() {
        let t = toks[i];
        if t.kind() == tt::TokenType::Eof {
            continue;
        }
        let st = t.start() as usize;
        let en = t.end() as usize;
        while pos < st && pos < n {
            if src[pos] == b'\n' {
                line += 1;
                line_start = pos + 1;
            }
            pos += 1;
        }
        let col = (st - line_start) as u32 + 1;
        let sp = if st <= en && en <= n {
            src.slice(st, en)
        } else {
            ""
        };
        let k = t.kind() as u64;
        ht = dutil::fnv_cont(skey_mix(ht, k), sp);
        hl = dutil::fnv_cont(skey_mix(skey_mix(hl, k), line as u64 | col as u64 << 32), sp);
    }
    return (ht | 1, hl | 1);
}

/// Read `path`, write its raw content hash into `src_id`, and return its `loc_tok_id` (0 on read or lex error).
pub(package) fn file_loc_tok_id(path: str, src_id: &mut u64) u64 {
    let opt = read_file(path);
    if opt.is_none() {
        *src_id = 0;
        return 0;
    }
    let mut src = opt.unwrap();
    *src_id = dutil::str_id(&src);
    let mut lx = lexer::Lexer::new(&mut src, path);
    lx.scan_tokens();
    if lx.has_errors() {
        return 0;
    }
    let (_, loc) = hash_token_stream(lx.bytes, &lx.tokens);
    return loc;
}

fn parse_source_q(source: &mut String, file: str, bootstrap_tags: bool, recycled: Vector<tok::Token>, quiet: bool) ParseResult {
    let mut lx = lexer::Lexer::new(source, file);
    lx.tokens = recycled;
    lx.scan_tokens();
    if lx.has_errors() {
        if !quiet {
            lx.log_errors();
        }
        return ParseResult { ast: Ast::new(0), ok: false, tokens: lx.take_tokens(), tok_id: 0, loc_tok_id: 0 };
    }
    let toks = lx.take_tokens();
    let vectors = lx.vectors;
    let src = source.as_str();
    let (tok_id, loc_tok_id) = hash_token_stream(src, &toks);
    let mut ps = parser::Parser::new(toks, src, file);
    ps.set_bootstrap_tags(bootstrap_tags);
    ps.build_ast();
    if ps.has_errors() {
        if !quiet {
            ps.log_errors();
        }
        return ParseResult { ast: Ast::new(0), ok: false, tokens: ps.take_tokens(), tok_id: 0, loc_tok_id: 0 };
    }
    let mut out = ps.take_ast();
    out.init_types();
    out.names_vectors = vectors;
    return ParseResult { ast: out, ok: true, tokens: ps.take_tokens(), tok_id: tok_id, loc_tok_id: loc_tok_id };
}

extend PUnits {
    pub(module) fn push(self: &mut Self, path: str, file: str, resolved: bool) {
        let h = fnv(path);
        let next = switch self.heads.get(&h) {
            Some(u) => *u,
            None => SYM_NONE,
        };
        self.heads.insert(h, self.units.len() as u32);
        self.units.push(
            Box::<PUnit>::new(
                PUnit {
                    path: String::from_str(path),
                    file: String::from_str(file),
                    source: String::new(),
                    src_id: 0,
                    tok_id: 0,
                    loc_tok_id: 0,
                    mtime: 0,
                    ast: Ast::new(0),
                    ok: false,
                    resolved: resolved,
                    child_paths: Vector::<String>::new(),
                    child_files: Vector::<String>::new(),
                    child_offs: Vector::<u32>::new(),
                    log: String::new(),
                    next: next,
                },
            ),
        );
    }

    pub(module) fn find(self: &Self, path: str) usize {
        let mut u = switch self.heads.get(&fnv(path)) {
            Some(h) => *h,
            None => SYM_NONE,
        };
        while u != SYM_NONE {
            if self.units.at(u as usize).path.as_str() == path {
                return u as usize;
            }
            u = self.units.at(u as usize).next;
        }
        return self.units.len();
    }

    const fn task(self: &mut Self, k: usize, tags: bool, done: *const PDone, toks: *mut Vector<tok::Token>) PParse {
        return PParse {
            u: self.units.index_mut(k).deref_mut(),
            k: k as u32,
            tags: tags,
            done: done,
            toks: toks,
            ov_ptr: null,
            ov_len: 0,
            has_ov: false,
        };
    }
}

// Shared work-stealing context for parallel build-condition pruning (`@platform`/`@arch`/`@when`).
struct PfCtx {
    p: *mut Package,
    next: *const atm::Atomic<usize>,
    n: usize,
    target: i32,
}

// Completion queue synchronizing background `par_parse_task` workers with the main loader loop.
struct PDone {
    pub(package) m: psy::Mutex<Vector<u32>>,
    pub(package) cv: psy::Condvar,
}

// Explicit DFS stack frame used to walk imports iteratively in deterministic source order.
struct LoadFrame {
    pub(package) owner: i32,
    pub(package) paths: Vector<String>,
    pub(package) files: Vector<String>,
    pub(package) offs: Vector<u32>,
    pub(package) next: usize,
}

// Sendable worker task payload pointing to one boxed `PUnit` and optional in-memory overlay slice.
struct PParse {
    pub(package) u: *mut PUnit,
    pub(package) k: u32,
    pub(package) tags: bool,
    pub(package) done: *const PDone,
    pub(package) toks: *mut Vector<tok::Token>,
    pub(package) ov_ptr: *const u8,
    pub(package) ov_len: usize,
    pub(package) has_ov: bool,
}

unsafe extend PParse as Send {}

/// Background speculative pre-loader for user modules overlapping with prelude-image loading;
/// call `join` before transferring pre-parsed `units` into the live `Package`.
pub(package) struct UserSpec {
    pub(package) v: Package,
    pub(package) units: PUnits,
    pub(package) wg: psy::WaitGroup,
}

extend UserSpec {
    pub(package) fn new() Box<UserSpec> {
        return Box::<UserSpec>::new(UserSpec { v: Package::new(), units: PUnits {}, wg: psy::WaitGroup::new() });
    }

    pub(package) fn join(self: &Self) {
        self.wg.wait_masked();
    }
}

// Worker launch closure payload for speculative user-module parsing (`UserSpec`).
struct SpecTask {
    pub(package) s: *mut UserSpec,
    pub(package) target: i32,
}

unsafe extend SpecTask as Send {}

fn par_parse_task(t: PParse) {
    par_parse_one(t);
    let d = unsafe &*t.done;
    let mut g = d.m.lock();
    g.get_mut().push(t.k);
    d.cv.notify_one();
}

fn par_parse_one(t: PParse) {
    let u = unsafe &mut *t.u;
    if t.has_ov {
        let mut s = String::with_capacity(t.ov_len + lexer::SOURCE_PAD);
        if t.ov_len != 0 {
            s.push_str(unsafe str::from_raw(t.ov_ptr, t.ov_len));
        }
        s.pad_nul(lexer::SOURCE_PAD);
        u.src_id = dutil::str_id(&s);
        u.mtime = 0;
        u.source = s;
    } else {
        switch read_module(&u.path, &u.file, &mut u.mtime, &mut u.src_id) {
            Some(sx) => {
                u.source = sx;
            },
            None => {
                u.ok = false;
                return;
            },
        }
    }
    let mut recycled = replace(unsafe &mut *t.toks, Vector::<tok::Token>::new());
    recycled.clear();
    let mut parsed = parse_source_q(&mut u.source, &u.file, t.tags, recycled, true);
    let mut ret_toks = replace(&mut parsed.tokens, Vector::<tok::Token>::new());
    ret_toks.clear();
    *unsafe &mut *t.toks = ret_toks;
    if !parsed.ok {
        u.ok = false;
        return;
    }
    u.ast = replace(&mut parsed.ast, Ast::new(0));
    u.tok_id = parsed.tok_id;
    u.loc_tok_id = parsed.loc_tok_id;
    u.ok = true;
}

pub(package) fn package_load(root_file: str, std_dir: str, bootstrap_tags: bool, target: i32) Package {
    return package_load_rooted(root_file, dirname_of(root_file), "", std_dir, bootstrap_tags, target);
}

pub(package) fn package_load_rooted(
    root_file: str,
    root_dir: str,
    alt_dir: str,
    std_dir: str,
    bootstrap_tags: bool,
    target: i32,
) Package {
    ts_init();
    return package_load_overlaid(
        root_file,
        root_dir,
        alt_dir,
        std_dir,
        bootstrap_tags,
        target,
        Vector::<String>::new(),
        Vector::<String>::new(),
    );
}

pub(package) fn package_load_overlaid(
    root_file: str,
    root_dir: str,
    alt_dir: str,
    std_dir: str,
    bootstrap_tags: bool,
    target: i32,
    overlay_files: Vector<String>,
    overlay_texts: Vector<String>,
) Package {
    let mut p = package_base(root_dir, alt_dir, std_dir, overlay_files, overlay_texts);
    p.load_root(root_file, std_dir, bootstrap_tags, target);
    return p;
}

pub(package) fn real_path_of(path: str) String {
    return fs::realpath(path).unwrap_or(String::new());
}

pub(package) fn package_new(root_dir: str, alt_dir: str, std_dir: str) Package {
    ts_init();
    return package_base(root_dir, alt_dir, std_dir, Vector::<String>::new(), Vector::<String>::new());
}

/// Load only the std prelude into a fresh `Package` (shared starting point for batch/LSP loads).
pub(package) fn package_load_prelude(
    root_dir: str,
    alt_dir: str,
    std_dir: str,
    target: i32,
    overlay_files: Vector<String>,
    overlay_texts: Vector<String>,
) Package {
    return package_load_prelude_as(root_dir, alt_dir, std_dir, target, false, overlay_files, overlay_texts);
}

pub(package) fn package_load_prelude_as(
    root_dir: str,
    alt_dir: str,
    std_dir: str,
    target: i32,
    test_build: bool,
    overlay_files: Vector<String>,
    overlay_texts: Vector<String>,
) Package {
    let mut p = package_base(root_dir, alt_dir, std_dir, overlay_files, overlay_texts);
    p.test_build = test_build;
    p.load_prelude(std_dir, target, false);
    p.seed_core();
    p.bind_types();
    return p;
}

fn package_base(root_dir: str, alt_dir: str, std_dir: str, overlay_files: Vector<String>, overlay_texts: Vector<String>) Package {
    let mut p = Package::new();
    p.overlay_files = overlay_files;
    p.overlay_texts = overlay_texts;
    p.root_dir = String::from_str(root_dir);
    p.alt_root = String::from_str(alt_dir);
    if std_dir.len() != 0 {
        p.std_root = String::from_str(dirname_of(std_dir));
    }
    return p;
}

pub(package) fn std_tree_file(file: str, std_root: str, std_real: str) String {
    if std_real.len() == 0 {
        return String::new();
    }
    let rf = real_path_of(file);
    if rf.len() <= std_real.len() + 5 || !rf.as_str().starts_with(std_real) || rf.as_str().byte_at(std_real.len()) != b'/' {
        return String::new();
    }
    let rel = rf.as_str().slice(std_real.len() + 1, rf.len());
    if !rel.starts_with("std/") && !rel.starts_with("ffi/") {
        return String::new();
    }
    return join2(std_root, rel);
}

pub(package) fn batch_module(file: str, root: str, alt: str, std_root: str, std_real: str) (String, String) {
    let mp = batch_mod_path(file, root, alt);
    if !mp.as_str().starts_with("std::") && !mp.as_str().starts_with("ffi::") {
        let f = std_tree_file(file, std_root, std_real);
        if f.len() != 0 {
            return (batch_mod_path(&f, std_root, ""), f);
        }
    }
    return (mp, String::from_str(file));
}

pub(package) fn batch_mod_path(file: str, root: str, alt: str) String {
    let mut rel = file;
    if rel.len() > 2 && rel.byte_at(0) == b'.' && rel.byte_at(1) == b'/' {
        rel = rel.slice(2, rel.len());
    }
    let mut from_alt = false;
    if alt.len() != 0 && rel.len() > alt.len() && rel.starts_with(alt) && rel.byte_at(alt.len()) == b'/' {
        rel = rel.slice(alt.len() + 1, rel.len());
        from_alt = true;
    } else if root.len() > 1 && rel.len() > root.len() && rel.starts_with(root) && rel.byte_at(root.len()) == b'/' {
        rel = rel.slice(root.len() + 1, rel.len());
    }
    let mut end = rel.len();
    if rel.ends_with(".spc") {
        end = end - 4;
    }
    let mut ls: i64 = -1;
    let mut pv: i64 = -1;
    for i in 0..end {
        if rel.byte_at(i) == b'/' {
            pv = ls;
            ls = i as i64;
        }
    }
    if !from_alt && ls >= 0 && rel.slice(ls as usize + 1, end) == rel.slice((pv + 1) as usize, ls as usize) {
        let mut sib = String::from_str(file.slice(0, file.len() - rel.len() + ls as usize));
        sib.push_str(".spc");
        let sf = stdio::fopen(&sib, "rb");
        if sf == null {
            end = ls as usize;
        } else {
            unsafe stdio::fclose(sf);
        }
    }
    let mut out = String::new();
    for i in 0..end {
        if rel.byte_at(i) == b'/' {
            out.push_str("::");
        } else {
            out.push_byte(rel.byte_at(i));
        }
    }
    return out;
}

pub(package) fn package_from_source(src: str, std_dir: str, target: i32) Package {
    if unsafe G_ARCH >= 0 {
        let mut p = prelude_package_for(std_dir, target, unsafe G_ARCH, unsafe G_FEATURES, source_names_vectors(src));
        p.add_source_module(src, target);
        return p;
    }
    return package_from_source_arch(src, std_dir, target, unsafe shim::sc_host_arch());
}

pub(package) fn package_from_source_arch(src: str, std_dir: str, target: i32, arch: i32) Package {
    let mut p = prelude_package_arch(std_dir, target, arch, source_names_vectors(src));
    p.add_source_module(src, target);
    return p;
}

pub(package) fn source_names_vectors(src: str) bool {
    let mut source = String::from_str(src);
    let mut lx = lexer::Lexer::new(&mut source, "<harness>");
    lx.scan_tokens();
    return !lx.has_errors() && lx.vectors;
}

pub(package) fn prelude_package_arch(std_dir: str, target: i32, arch: i32, vectors: bool) Package {
    return prelude_package_for(std_dir, target, arch, tgt::baseline(target, arch), vectors);
}

fn prelude_package_for(std_dir: str, target: i32, arch: i32, features: cf::CpuFeatureSet, vectors: bool) Package {
    let mut p = package_base(".", "", std_dir, Vector::<String>::new(), Vector::<String>::new());
    p.arch = arch;
    p.features = features;
    p.load_prelude(std_dir, target, vectors);
    p.seed_core();
    p.bind_types();
    p.platform_filter(target);
    return p;
}

fn bc_scan_names(src: str, lo: u32, hi: u32, out: &mut Vector<u64>) {
    let mut i = lo as usize;
    while i < hi as usize {
        let c = src[i];
        if !bc_name_byte(c) {
            i += 1;
            continue;
        }
        let st = i;
        while i < hi as usize && bc_name_byte(src[i]) {
            i += 1;
        }
        if c < b'0' || c > b'9' {
            out.push(fnv(src.slice(st, i)));
        }
    }
}

const fn bc_name_byte(c: u8) bool {
    return c == b'_' || c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9';
}

extend Package {
    pub(package) fn platform_filter(self: &mut Self, target: i32) {
        let n = self.modules.len();
        let from = self.root_module as usize;
        if self.jobs == 1 || n <= from + 1 {
            for mi in from..n {
                self.platform_filter_module(mi, target);
            }
            return;
        }
        let nw = (self.jobs as usize).min(n - from);
        let next = atm::Atomic::<usize>::new(from);
        let ctx = PfCtx { p: self, next: &next, n: n, target: target };
        let ctx_addr = ((&ctx) as *const PfCtx) as usize;
        let wg = psy::WaitGroup::new();
        wg.add(nw as i32);
        for _ in 0..nw {
            let wgc = wg.clone();
            launch || {
                let c = unsafe &*(ctx_addr as *const PfCtx);
                let p = unsafe &mut *c.p;
                let nx = unsafe &*c.next;
                loop {
                    let mi = nx.fetch_add(1, atm::MemoryOrder::Relaxed);
                    if mi >= c.n {
                        break;
                    }
                    p.platform_filter_module(mi, c.target);
                }
                wgc.done();
            };
        }
        wg.wait_masked();
    }

    pub(package) fn settings_copy(self: &Self) Package {
        let mut q = Package::new();
        q.root_dir = self.root_dir.clone();
        q.alt_root = self.alt_root.clone();
        q.std_root = self.std_root.clone();
        q.arch = self.arch;
        q.features = self.features;
        q.simd_width = self.simd_width;
        q.simd_dispatch = self.simd_dispatch.clone();
        q.pic = self.pic;
        q.build_cfg = self.build_cfg;
        q.opt = self.opt;
        q.debug_info = self.debug_info;
        q.cg_on = self.cg_on;
        q.cg_off = self.cg_off;
        q.sysroot = self.sysroot.clone();
        q.test_build = self.test_build;
        q.profile = self.profile.clone();
        for i in 0..self.profiles.len() {
            q.profiles.push(self.profiles.at(i).clone());
        }
        q.bootstrap = self.bootstrap;
        q.prove_dir = self.prove_dir.clone();
        q.obj_dir = self.obj_dir.clone();
        return q;
    }

    pub(package) fn load_prelude_stage(self: &mut Self, std_dir: str, bootstrap_tags: bool, target: i32) {
        self.bootstrap = bootstrap_tags;
        if self.std_missing(std_dir) {
            return;
        }
        self.simd_levels_compute(target);
        if self.load_prelude_files(std_dir, target) {
            self.add_build_module(target);
        }
        self.seed_core();
        self.bind_types();
    }

    pub(package) fn spec_user(self: &Self, q: &Package, root_file: str, target: i32) Box<UserSpec> {
        if root_file.len() == 0 {
            return UserSpec::new();
        }
        let rp = stem_of(root_file);
        if unsafe G_LOAD_JOBS == 1 || self.overlay_files.len() != 0 || files_set() || q.find(&rp) >= 0 {
            return UserSpec::new();
        }
        let mut s = Box::<UserSpec>::new(
            UserSpec { v: self.settings_copy(), units: PUnits {}, wg: psy::WaitGroup::new() },
        );
        let v = &mut s.v;
        for i in 0..q.modules.len() {
            let m = q.modules.at(i);
            let _ = v.add_module(m.path.clone(), m.file.clone(), String::new(), m.src_id, m.mtime, Ast::new(0), false);
            v.modules[i].tok_id = m.tok_id;
            v.modules[i].loc_tok_id = m.loc_tok_id;
            v.modules[i].prelude = m.prelude;
        }
        v.root_module = q.modules.len() as u32;
        s.units.push(&rp, root_file, false);
        s.wg.add(1);
        let t = SpecTask { s: s.deref_mut(), target: target };
        let wgc = s.wg.clone();
        launch || {
            let us = unsafe &mut *t.s;
            us.v.par_discover(&mut us.units, us.v.bootstrap, t.target);
            wgc.done();
        };
        return s;
    }

    pub(package) fn adopt_user(self: &mut Self, mut s: Box<UserSpec>) {
        s.join();
        if s.units.units.len() == 0 {
            return;
        }
        assert(
            self.modules.len() == s.v.modules.len(),
            "the package holds the prelude the user closure was read against",
        );
        self.dir_cache = replace(&mut s.v.dir_cache, DirCache {});
        self.spec = replace(&mut s.units, PUnits {});
    }

    pub(package) fn load_user(self: &mut Self, root_file: str, std_dir: str, target: i32) {
        self.root_module = self.modules.len() as u32;
        let rp = stem_of(root_file);
        let rf = String::from_str(root_file);
        let m = self.find(&rp);
        if m >= 0 {
            eprint(
                "error: the root file '{}' names module '{}', which the std prelude loads from '{}': rename the root file\n",
                root_file,
                rp.as_str(),
                self.modules.at(m as usize).file.as_str(),
            );
            self.ok = false;
            return;
        }
        if self.spec.units.len() != 0 {
            let mut us = replace(&mut self.spec, PUnits {});
            self.root = self.par_replay(&mut us, 0, self.bootstrap, target);
        } else {
            self.root = self.load_module(&rp, &rf, self.bootstrap, target);
        }
        self.load_backend(std_dir, target, false);
    }

    pub(package) fn load_root(self: &mut Self, root_file: str, std_dir: str, bootstrap_tags: bool, target: i32) {
        self.bootstrap = bootstrap_tags;
        if self.std_missing(std_dir) {
            return;
        }
        let rp = stem_of(root_file);
        let rf = String::from_str(root_file);
        self.root = self.load_module(&rp, &rf, bootstrap_tags, target);
        self.load_prelude(std_dir, target, false);
        self.seed_core();
        self.bind_types();
    }

    fn add_build_module(self: &mut Self, target: i32) {
        if self.build_module >= 0 || self.std_root.len() == 0 {
            return;
        }
        self.build_target = target;
        let mut src = String::from_str(
            "/// The target platform (`--target`).\npub const PLATFORM: Platform = Platform::",
        );
        src.push_str(bc_variants(BC_PLATFORM)[target as usize]);
        src.push_str(";\n/// True in a `--test` build.\npub const TEST: bool = ");
        src.push_str(
            if self.test_build {
                "true"
            } else {
                "false"
            },
        );
        src.push_str(
            ";\n/// The byte order of the target.\npub const ENDIAN: Endian = Endian::Little;\n/// The build profile (`--profile`).\npub const PROFILE: str<'static> = \"",
        );
        let prof = self.profile_name();
        for i in 0..prof.len() {
            if prof[i] == b'"' || prof[i] == b'\\' {
                src.push_byte(b'\\');
            }
            src.push_byte(prof[i]);
        }
        src.push_str("\";\n");
        let cfg: []str = [
            "/// The runtime tracks lock order (the profile's `lockdep`).\npub const LOCKDEP: bool = ",
            "/// Integer overflow traps; false where the profile wraps it.\npub const OVERFLOW_CHECKS: bool = ",
        ];
        for i in 0..cfg.len() {
            src.push_str(cfg[i]);
            src.push_str(pick(self.bc_value(BC_LOCKDEP + i as i32) != 0, "true;\n", "false;\n"));
        }
        src.format_into(
            "/// The CPU features the build enables: the platform's baseline, `target-features`, `--target-feature`\n/// and what they imply. Bit `i` of word `i / 64` is the `cpu::Feature` variant of discriminant `i`.\npub const TARGET_FEATURES: [u64; 2] = [{}, {}];\n",
            self.features.w[0],
            self.features.w[1],
        );
        if self.arch >= 0 {
            src.push_str("/// The target instruction set (`--arch`).\npub const ARCH: Arch = Arch::");
            src.push_str(bc_variants(BC_ARCH)[self.arch as usize]);
            src.push_str(";\n/// The width of a pointer in bits.\npub const POINTER_WIDTH: u32 = ");
            src.push_i64(self.bc_value(BC_POINTER_WIDTH));
            src.push_str(";\n");
        }
        let mut parsed = parse_source(&mut src, "", false, Vector::<tok::Token>::new());
        assert(parsed.ok, "the build-constant module parses");
        let sid = dutil::str_id(&src);
        let id = self.add_module(
            String::from_str("__std::build"),
            String::new(),
            src,
            sid,
            0,
            replace(&mut parsed.ast, Ast::new(0)),
            true,
        );
        self.modules[id as usize].tok_id = parsed.tok_id;
        self.modules[id as usize].loc_tok_id = parsed.loc_tok_id;
        self.modules[id as usize].ast.get_mut().module = id as ModuleId;
        self.modules[id as usize].prelude = true;
        self.build_module = id;
    }

    pub(package) const fn is_root_module(self: &Self, m: ModuleId) bool {
        return m as i32 == self.root || m as usize < self.lint_set.len() && self.lint_set[m as usize];
    }

    pub(package) fn is_entry(self: &Self, m: ModuleId, f: NodeId) bool {
        if !self.is_root_module(m) {
            return false;
        }
        let a = self.modules[m as usize].ast.get_ref();
        let nm = a.at_const(a.ext_name(f)).as_data.name.text;
        if self.source_of(m as usize).slice(nm.start as usize, nm.end as usize) != "main" {
            return false;
        }
        let items = a.at_const(a.root).as_data.program.items;
        for j in 0..items.len {
            if a.list(items)[j as usize] == f {
                return true;
            }
        }
        return false;
    }

    pub(package) const fn is_target_module(self: &Self, m: ModuleId) bool {
        return m as usize < self.modules.len() && self.modules[m as usize].prelude && basename_of(
            &self.modules[m as usize].file,
        ) == "target.spc";
    }

    pub(package) const fn profile_name<'a>(self: &'a Self) str<'a> {
        if self.profile.len() == 0 {
            return "debug";
        }
        return self.profile.as_str();
    }

    pub(package) const fn bc_value(self: &Self, k: i32) i64 {
        if k == BC_PLATFORM {
            return self.build_target;
        }
        if k == BC_ARCH {
            return self.arch;
        }
        if k == BC_TEST {
            return self.test_build as i64;
        }
        if k >= BC_LOCKDEP {
            let bit = (self.build_cfg >> (k - BC_LOCKDEP) as u32 & 1u32) as i64;
            return pick(k == BC_OVERFLOW_CHECKS, 1 - bit, bit);
        }
        if k == BC_POINTER_WIDTH {
            return if self.arch < 0 {
                -1
            } else {
                tgt::isa(self.arch).ptr_bytes as i64 * 8
            };
        }
        return if k == BC_ENDIAN {
            switch tgt::target_of(self.build_target, self.arch) {
                Some(t) => t.big_endian as i64,
                None => 0,
            }
        } else {
            -1
        };
    }

    pub(package) const fn when_index(self: &Self) u32 {
        let mut w = self.bc_value(BC_TEST) as u32;
        for k in BC_LOCKDEP..BC_OVERFLOW_CHECKS + 1 {
            w = w | self.bc_value(k) as u32 << when_var(k);
        }
        return w;
    }

    pub(package) fn prune_build_sites(self: &mut Self, mi: usize) {
        let mut names = Vector::<u64>::new();
        let ns = self.modules[mi].ast.get_ref().bc_sites.len();
        for i in 0..ns {
            let a = self.modules[mi].ast.get_ref();
            let id = a.bc_sites[i];
            let n = *a.at_const(id);
            let mut take = NODE_NONE;
            if n.kind == NodeKind::NODE_IF {
                let v = self.bc_eval(mi, n.as_data.if_stmt.condition);
                if v < 0 {
                    continue;
                }
                take = pick(v == 1, n.as_data.if_stmt.then_branch, n.as_data.if_stmt.else_branch);
            } else if n.kind == NodeKind::NODE_MATCH {
                take = self.bc_arm_body(mi, n.as_data.match_expr.value, n.as_data.match_expr.arms);
                if take == NODE_NONE {
                    continue;
                }
            } else {
                continue;
            }
            let mut ks = n.span.end;
            let mut ke = n.span.end;
            if take != NODE_NONE {
                ks = self.modules[mi].ast.get_ref().at_const(take).span.start;
                ke = self.modules[mi].ast.get_ref().at_const(take).span.end;
            }
            bc_scan_names(&self.modules[mi].source, n.span.start, ks, &mut names);
            bc_scan_names(&self.modules[mi].source, ke, n.span.end, &mut names);
            let ast = self.modules[mi].ast.get_mut();
            if n.kind == NodeKind::NODE_IF {
                for b in [n.as_data.if_stmt.then_branch, n.as_data.if_stmt.else_branch] {
                    if b != NODE_NONE && b != take {
                        ast.bc_dead.push(ast.written_span(b));
                    }
                }
            } else {
                let arms = n.as_data.match_expr.arms;
                for k in 0..arms.len {
                    let arm = ast.list(arms)[k as usize];
                    if ast.at_const(arm).as_data.match_arm.body != take {
                        ast.bc_dead.push(ast.at_const(arm).span);
                    }
                }
            }
            ast.bc_cuts.push(BcCut { node: id, span: n.span });
            if take == NODE_NONE {
                *ast.at(id) = Node {
                    kind: NODE_BLOCK,
                    span: n.span,
                    as_data: NodeAs { block: BlockData { statements: NodeList { start: 0, len: 0 } } },
                };
            } else if ast.at_const(take).kind == NodeKind::NODE_BLOCK || n.kind == NodeKind::NODE_IF {
                *ast.at(id) = *ast.at_const(take);
            } else {
                let tsp = ast.at_const(take).span;
                ast.sink_body = Ast::in_body(id);
                let es = ast.add(
                    Node {
                        kind: NODE_EXPRESSION_STATEMENT,
                        span: tsp,
                        as_data: NodeAs { single: SingleData { value: take } },
                    },
                );
                let mark = ast.mark();
                ast.push(es);
                let stmts = ast.commit(mark);
                ast.sink_body = false;
                *ast.at(id) = Node {
                    kind: NODE_BLOCK,
                    span: n.span,
                    as_data: NodeAs { block: BlockData { statements: stmts } },
                };
            }
        }
        if names.len() != 0 {
            let all = &mut self.modules[mi].ast.get_mut().bc_names;
            for k in 0..names.len() {
                all.push(names[k]);
            }
            all.sort();
            all.dedup();
        }
    }

    fn bc_eval(self: &Self, mi: usize, id: NodeId) i32 {
        let n = *self.modules[mi].ast.get_ref().at_const(id);
        if n.kind == NodeKind::NODE_IDENTIFIER {
            let k = self.bc_const(mi, id);
            return if bc_is_bool(k) {
                self.bc_value(k) as i32
            } else {
                -1
            };
        }
        if n.kind == NodeKind::NODE_UNARY {
            let v = self.bc_eval(mi, n.as_data.unary.operand);
            return if v < 0 {
                -1
            } else {
                1 - v
            };
        }
        if n.kind != NodeKind::NODE_BINARY {
            return -1;
        }
        let b = n.as_binary();
        if b.op == tt::TokenType::AmpersandAmpersand || b.op == tt::TokenType::PipePipe {
            let l = self.bc_eval(mi, b.left);
            let r = self.bc_eval(mi, b.right);
            if l < 0 || r < 0 {
                return -1;
            }
            return if b.op == tt::TokenType::AmpersandAmpersand {
                l & r
            } else {
                l | r
            };
        }
        let mut e = self.bc_eq(mi, b.left, b.right);
        if e < 0 {
            e = self.bc_eq(mi, b.right, b.left);
        }
        if e < 0 {
            return -1;
        }
        return if b.op == tt::TokenType::EqualEqual {
            e
        } else {
            1 - e
        };
    }

    fn bc_eq(self: &Self, mi: usize, c: NodeId, x: NodeId) i32 {
        let k = self.bc_const(mi, c);
        if k < 0 || k == BC_PROFILE {
            return -1;
        }
        let cur = self.bc_value(k);
        if cur < 0 {
            return -1;
        }
        let a = self.modules[mi].ast.get_ref();
        let src = self.modules[mi].source.as_str();
        let xn = a.at_const(x);
        if bc_is_bool(k) || k == BC_POINTER_WIDTH {
            if xn.kind != NodeKind::NODE_LITERAL {
                return -1;
            }
            let t = xn.as_literal().token_type;
            let v = if t == tt::TokenType::True {
                1
            } else if t == tt::TokenType::False {
                0
            } else if k == BC_POINTER_WIDTH && t == tt::TokenType::IntegerLiteral {
                bc_decimal(src, xn.as_data.literal.raw)
            } else {
                -1
            };
            return if v < 0 {
                -1
            } else {
                (v == cur) as i32
            };
        }
        if xn.kind != NodeKind::NODE_MEMBER || !xn.as_member().path {
            return -1;
        }
        let sp = a.at_const(xn.as_data.member.member).as_data.name.text;
        return (bc_variant(k, src.slice(sp.start as usize, sp.end as usize)) as i64 == cur) as i32;
    }

    fn bc_arm_body(self: &Self, mi: usize, value: NodeId, arms: NodeList) NodeId {
        let k = self.bc_const(mi, value);
        let cur = self.bc_value(k);
        if cur < 0 {
            return NODE_NONE;
        }
        let a = self.modules[mi].ast.get_ref();
        for i in 0..arms.len {
            let arm = a.at_const(a.list(arms)[i as usize]).as_data.match_arm;
            let pn = a.at_const(arm.pattern);
            if pn.kind == NodeKind::NODE_PATTERN_OR {
                for j in 0..pn.as_data.pattern.children.len {
                    if self.bc_arm_hit(mi, k, cur, a.list(pn.as_data.pattern.children)[j as usize]) {
                        return arm.body;
                    }
                }
            } else if self.bc_arm_hit(mi, k, cur, arm.pattern) {
                return arm.body;
            }
        }
        return NODE_NONE;
    }

    fn bc_arm_hit(self: &Self, mi: usize, k: i32, cur: i64, pat: NodeId) bool {
        let a = self.modules[mi].ast.get_ref();
        let pn = a.at_const(pat);
        if pn.kind == NodeKind::NODE_PATTERN_WILDCARD {
            return true;
        }
        let sp = a.at_const(pn.as_data.pattern.name).as_data.name.text;
        return bc_variant(k, self.modules[mi].source.as_str().slice(sp.start as usize, sp.end as usize)) as i64 == cur;
    }

    fn bc_const(self: &Self, mi: usize, id: NodeId) i32 {
        let n = self.modules[mi].ast.get_ref().at_const(id);
        if n.kind != NodeKind::NODE_IDENTIFIER {
            return -1;
        }
        let sp = n.as_data.name.text;
        return bc_index(self.modules[mi].source.as_str().slice(sp.start as usize, sp.end as usize));
    }

    pub(package) fn platform_filter_module(self: &mut Self, mi: usize, target: i32) {
        if self.modules[mi].has_ast {
            self.prune_build_sites(mi);
        }
        let arch = self.arch;
        let when = self.when_index();
        let m = &mut self.modules[mi];
        let root = m.ast.get_mut().root;
        if m.ast.get_mut().at_const(root).kind != NodeKind::NODE_PROGRAM {
            return;
        }
        let mut dropped = Vector::<NodeId>::new();
        for k in 0..m.ast.get_mut().attrs.len() {
            let at = m.ast.get_mut().attrs.at(k);
            if at.kind == AttrKind::ATTR_PLATFORM as u8 && (at.arg >> target as u32 & 1u32) == 0 {
                dropped.push(at.owner);
            }
            if at.kind == AttrKind::ATTR_ARCH as u8 && arch >= 0 && (at.arg >> arch as u32 & 1u32) == 0 {
                dropped.push(at.owner);
            }
            if at.kind == AttrKind::ATTR_WHEN as u8 && (at.arg >> when & 1u32) == 0 {
                dropped.push(at.owner);
            }
        }
        if dropped.len() == 0 {
            m.ast.get_mut().settle_dead();
            return;
        }
        dropped.sort();
        let items = m.ast.get_mut().at_const(root).as_data.program.items;
        let mut w: u32 = 0;
        for j in 0..items.len {
            let id = m.ast.get_mut().list(items)[j as usize];
            if dropped.binary_search(&id).is_err() {
                m.ast.get_mut().children.set((items.start + w) as usize, id);
                w = w + 1;
                let n = *m.ast.get_mut().at_const(id);
                let is_ext = n.kind == NodeKind::NODE_EXTEND;
                if is_ext || n.kind == NodeKind::NODE_EXTERN_BLOCK {
                    let its = if is_ext {
                        m.ast.get_mut().ext(id).extend_def.items
                    } else {
                        n.as_data.extern_block.items
                    };
                    let mut kept: u32 = 0;
                    for k in 0..its.len {
                        let mid = m.ast.get_mut().list(its)[k as usize];
                        if dropped.binary_search(&mid).is_err() {
                            m.ast.get_mut().children.set((its.start + kept) as usize, mid);
                            kept = kept + 1;
                        } else {
                            let _ = m.ast.get_mut().member_of.remove(&mid);
                            let msp = item_span(&m.source, m.ast.get_ref(), mid);
                            m.ast.get_mut().bc_dead.push(msp);
                        }
                    }
                    if is_ext {
                        m.ast.get_mut().ext_mut(id).extend_def.items.len = kept;
                    } else {
                        m.ast.get_mut().at(id).as_data.extern_block.items.len = kept;
                    }
                }
            } else {
                let n = *m.ast.get_mut().at_const(id);
                let sp = item_span(&m.source, m.ast.get_ref(), id);
                m.ast.get_mut().bc_dead.push(sp);
                if n.kind == NodeKind::NODE_EXTEND {
                    let its = m.ast.get_ref().ext(id).extend_def.items;
                    m.ast.get_mut().set_members(NODE_NONE, its);
                } else if n.kind == NodeKind::NODE_INTERFACE {
                    let its = m.ast.get_ref().ext(id).interface_def.items;
                    m.ast.get_mut().set_members(NODE_NONE, its);
                }
            }
        }
        m.ast.get_mut().at(root).as_data.program.items.len = w;
        if m.ast.get_ref().custom_attrs.len() != 0 {
            let n_drop0 = dropped.len();
            for di in 0..n_drop0 {
                let did = dropped[di];
                let dk = m.ast.get_ref().at_const(did).kind;
                if dk == NodeKind::NODE_STRUCT || dk == NodeKind::NODE_ENUM {
                    let ms = m.ast.get_ref().ext(did).aggregate.members;
                    for mi2 in 0..ms.len {
                        let mid2 = m.ast.get_ref().list(ms)[mi2 as usize];
                        dropped.push(mid2);
                        if m.ast.get_ref().at_const(mid2).kind == NodeKind::NODE_VARIANT {
                            let pl = m.ast.get_ref().at_const(mid2).as_variant().payload;
                            for pi2 in 0..pl.len {
                                let pid2 = m.ast.get_ref().list(pl)[pi2 as usize];
                                if m.ast.get_ref().at_const(pid2).kind == NodeKind::NODE_FIELD {
                                    dropped.push(pid2);
                                }
                            }
                        }
                    }
                } else if dk == NodeKind::NODE_EXTEND {
                    let its = m.ast.get_ref().ext(did).extend_def.items;
                    for mi2 in 0..its.len {
                        dropped.push(m.ast.get_ref().list(its)[mi2 as usize]);
                    }
                }
            }
            if dropped.len() != n_drop0 {
                dropped.sort();
            }
            let mut cw: usize = 0;
            let nca = m.ast.get_ref().custom_attrs.len();
            for k in 0..nca {
                let ca = *m.ast.get_ref().custom_attrs.at(k);
                let keep_ca = dropped.binary_search(&ca.owner).is_err();
                if keep_ca {
                    if cw != k {
                        m.ast.get_mut().custom_attrs.set(cw, ca);
                    }
                    cw += 1;
                }
            }
            m.ast.get_mut().custom_attrs.truncate(cw);
        }
        m.ast.get_mut().settle_dead();
    }

    pub(package) fn add_source_module(self: &mut Self, src: str, target: i32) {
        let mut source = String::from_str(src);
        let mut parsed = parse_source(&mut source, "<harness>", false, Vector::<tok::Token>::new());
        let ok = parsed.ok;
        let sid = dutil::str_id(&source);
        let id = self.add_module(
            String::from_str("main"),
            String::from_str("<harness>"),
            source,
            sid,
            0,
            replace(&mut parsed.ast, Ast::new(0)),
            ok,
        ) as usize;
        self.modules[id].tok_id = parsed.tok_id;
        self.modules[id].loc_tok_id = parsed.loc_tok_id;
        self.root = id as i32;
        if ok {
            self.modules[id].ast.get_mut().module = id as ModuleId;
        } else {
            self.ok = false;
        }
        self.platform_filter_module(id, target);
    }

    fn add_module(
        self: &mut Self,
        path: String,
        file: String,
        source: String,
        src_id: u64,
        mtime: i64,
        ast: Ast,
        has_ast: bool,
    ) i32 {
        let id = self.modules.len() as i32;
        let h = fnv(&path);
        self.mod_chain.push(
            switch self.mod_index.get(&h) {
                Some(v) => *v,
                None => SYM_NONE,
            },
        );
        self.mod_index.insert(h, id as u32);
        let gen = has_ast && ast.has_gen_syntax;
        let (pkg, scope) = self.module_place(&path, &file);
        self.modules.push(
            Module {
                path: path,
                file: file,
                source: source,
                orig_src_len: 0xFFFFFFFF,
                src_id: src_id,
                tok_id: 0,
                loc_tok_id: 0,
                mtime: mtime,
                ast: UnsafeCell::<Ast>::new(ast),
                has_ast: has_ast,
                prelude: false,
                pkg: pkg,
                scope: scope,
                implicit_index: file.as_str().ends_with("/"),
            },
        );
        if gen {
            self.has_gen_syntax = true;
        }
        if has_ast && self.tt.deref().get_ref().len() != 0 {
            self.modules[id as usize].ast.get_mut().gt.p = self.tt.deref_mut().get_mut();
        }
        return id;
    }

    fn module_place(self: &mut Self, path: str, file: str) (u16, String) {
        let p = if path.starts_with("__std::") {
            path.slice(2, path.len())
        } else {
            path
        };
        let mut pkg = PKG_PROJECT;
        if p.starts_with("std::") {
            pkg = PKG_STD;
        } else if p.starts_with("vendor::") {
            let rest = p.slice(8, p.len());
            let f = rest.find("::");
            let name = rest.slice(
                0,
                if f < 0 {
                    rest.len()
                } else {
                    f as usize
                },
            );
            let mut k: usize = 0;
            while k < self.vendors.len() && self.vendors[k].as_str() != name {
                k += 1;
            }
            if k == self.vendors.len() {
                self.vendors.push(String::from_str(name));
                let (vb, _) = vendor_root(path, file);
                self.vendor_std.push(vendor_std_internals(&vb));
            }
            pkg = PKG_VENDOR + k as u16;
        } else if !self.std_root.is_empty() && file.starts_with(&self.std_root) && file.slice(
            self.std_root.len(),
            file.len(),
        ).starts_with("/ffi/") {
            pkg = PKG_FFI;
        }
        let mut tail = String::with_capacity(p.len() + 16);
        let mut cut: usize = 0;
        let mut last: usize = 0;
        let mut i: usize = 0;
        while i < p.len() {
            if p.byte_at(i) == b':' {
                cut = i;
                last = i + 2;
                tail.push_byte(b'/');
                i += 2;
            } else {
                tail.push_byte(p.byte_at(i));
                i += 1;
            }
        }
        tail.push_byte(b'/');
        tail.push_str(p.slice(last, p.len()));
        tail.push_str(".spc");
        if file.ends_with("/") || file.ends_with(&tail) && file.len() > tail.len() && file.byte_at(
            file.len() - tail.len() - 1,
        ) == b'/' {
            return (pkg, String::from_str(p));
        }
        return (pkg, String::from_str(p.slice(0, cut)));
    }

    fn overlay_index(self: &Self, path: str) i32 {
        if self.overlay_files.len() == 0 {
            return -1;
        }
        let real = real_path_of(path);
        let key = if real.len() != 0 {
            real.as_str()
        } else {
            path
        };
        for i in 0..self.overlay_files.len() {
            let f = self.overlay_files.at(i).as_str();
            if f == key || f == path {
                return i as i32;
            }
        }
        return -1;
    }

    fn std_shadowed(self: &Self, dc: &mut DirCache, a: &Ast, src: str, parts: NodeList, m: usize, log: &mut String) {
        let mut f = module_file_path(&self.root_dir, a, src, parts);
        if !dc.exists(&f) {
            f = module_index_path(&self.root_dir, a, src, parts);
            if !dc.exists(&f) {
                if self.alt_root.is_empty() {
                    return;
                }
                f = module_file_path(&self.alt_root, a, src, parts);
                if !dc.exists(&f) {
                    return;
                }
            }
        }
        let sf = self.modules.at(m).file.clone();
        if dutil::same_file(&f, &sf) {
            return;
        }
        let path = self.modules.at(m).path.as_str();
        log.format_into(
            "error: '{}' names module '{}', which the std prelude loads from '{}': rename the project file\n",
            f.as_str(),
            path,
            sf.as_str(),
        );
    }

    fn import_frame(self: &mut Self, id: i32, target: i32) LoadFrame {
        let mut dc = replace(&mut self.dir_cache, DirCache {});
        let mut f = LoadFrame {
            owner: id,
            paths: Vector::<String>::new(),
            files: Vector::<String>::new(),
            offs: Vector::<u32>::new(),
            next: 0,
        };
        let ap = self.modules.at(id as usize).ast.get_ref() as *const Ast;
        let src = self.modules.at(id as usize).source.as_str();
        let mp = self.modules.at(id as usize).path.as_str();
        let mf = self.modules.at(id as usize).file.as_str();
        let mut log = String::new();
        self.collect_imports(
            mp,
            mf,
            unsafe &*ap,
            src,
            &mut dc,
            &PUnits {},
            target,
            &mut f.paths,
            &mut f.files,
            &mut f.offs,
            &mut log,
        );
        self.dir_cache = dc;
        self.print_log(id, &log);
        return f;
    }

    fn print_log(self: &mut Self, id: i32, log: &String) {
        if log.len() != 0 {
            load_error(log);
            for line in log.as_str().lines() {
                let msg = if line.starts_with("error: ") {
                    line.slice(7, line.len())
                } else {
                    line
                };
                self.load_errors.push(LoadError { module: id, off: IMPORT_OFF_NONE, msg: String::from_str(msg) });
            }
            self.ok = false;
        }
    }

    fn collect_imports(
        self: &Self,
        from_path: str,
        from_file: str,
        a: &Ast,
        src: str,
        dc: &mut DirCache,
        queued: &PUnits,
        target: i32,
        child_paths: &mut Vector<String>,
        child_files: &mut Vector<String>,
        child_offs: &mut Vector<u32>,
        log: &mut String,
    ) {
        let root_dir = self.root_dir.as_str();
        let alt_root = self.alt_root.as_str();
        let std_root = self.std_root.as_str();
        let (vbase, vprefix) = vendor_root(from_path, from_file);
        let items = a.at_const(a.root).as_data.program.items;
        let ids = a.list(items);
        for i in 0..items.len {
            let n = a.at_const(ids[i as usize]);
            if n.kind == NodeKind::NODE_IMPORT {
                let id = ids[i as usize];
                let pl_out = switch a.attr_ref(id, AttrKind::ATTR_PLATFORM) {
                    Some(at) => (at.arg >> target as u32 & 1u32) == 0,
                    None => false,
                };
                let ar_out = self.arch >= 0 && (switch a.attr_ref(id, AttrKind::ATTR_ARCH) {
                    Some(at) => (at.arg >> self.arch as u32 & 1u32) == 0,
                    None => false,
                });
                let wh_out = switch a.attr_ref(id, AttrKind::ATTR_WHEN) {
                    Some(at) => (at.arg >> self.when_index() & 1u32) == 0,
                    None => false,
                };
                if pl_out || ar_out || wh_out {
                    continue;
                }
                let parts = n.as_data.import_decl.path;
                let mut cp = join_parts(a, src, parts, "::");
                let mut vfile = String::new();
                if !vbase.is_empty() {
                    let mut vp = String::new();
                    if vendor_import(dc, &vbase, &vprefix, a, src, parts, &mut vp, &mut vfile) {
                        cp = vp;
                    }
                }
                let mut pfile = String::new();
                if vfile.is_empty() && parts.len == 2 && cp.starts_with("std::") && !std_root.is_empty() {
                    let f = module_file_path(std_root, a, src, parts);
                    if dc.exists(&f) {
                        cp = format("__std::{}", cp.as_str().slice(5, cp.len()));
                        pfile = f;
                    }
                }
                let found = self.find(&cp);
                if found >= 0 {
                    if found as u32 < self.root_module && vfile.is_empty() {
                        self.std_shadowed(dc, a, src, parts, found as usize, log);
                    }
                    continue;
                }
                let u = queued.find(&cp);
                if !vfile.is_empty() {
                    child_files.push(vfile);
                } else if !pfile.is_empty() {
                    child_files.push(pfile);
                } else if u < queued.units.len() && queued.units.at(u).resolved {
                    child_files.push(queued.units.at(u).file.clone());
                } else {
                    child_files.push(resolve_import_file(dc, root_dir, alt_root, std_root, a, src, parts));
                }
                child_paths.push(cp);
                child_offs.push(n.span.start);
            }
        }
        if std_root.len() != 0 {
            if (a.sugar_marks & SUGAR_LAUNCH) != 0 {
                let mut rf = String::from_str(std_root);
                rf.push_str("/std/parallel/runtime.spc");
                child_paths.push(String::from_str("std::parallel::runtime"));
                child_files.push(rf);
                child_offs.push(IMPORT_OFF_NONE);
            }
            if (a.sugar_marks & SUGAR_SELECT) != 0 {
                let mut sf = String::from_str(std_root);
                sf.push_str("/std/parallel/selector.spc");
                child_paths.push(String::from_str("std::parallel::selector"));
                child_files.push(sf);
                child_offs.push(IMPORT_OFF_NONE);
            }
            if (a.sugar_marks & SUGAR_PARFOR) != 0 {
                let mut df = String::from_str(std_root);
                df.push_str("/std/parallel/data.spc");
                child_paths.push(String::from_str("std::parallel::data"));
                child_files.push(df);
                child_offs.push(IMPORT_OFF_NONE);
                let mut djf = String::from_str(std_root);
                djf.push_str("/std/parallel/disjoint.spc");
                child_paths.push(String::from_str("std::parallel::disjoint"));
                child_files.push(djf);
                child_offs.push(IMPORT_OFF_NONE);
            }
            let mut has_blocking = false;
            for ai in 0..a.attrs.len() {
                if a.attrs[ai].kind == AttrKind::ATTR_BLOCKING as u8 {
                    has_blocking = true;
                    break;
                }
            }
            if has_blocking {
                let mut bf = String::from_str(std_root);
                bf.push_str("/std/parallel/blocking.spc");
                child_paths.push(String::from_str("std::parallel::blocking"));
                child_files.push(bf);
                child_offs.push(IMPORT_OFF_NONE);
            }
        }
    }

    pub(package) fn load_module(self: &mut Self, mod_path: str, file_path: str, bootstrap_tags: bool, target: i32) i32 {
        if unsafe G_LOAD_JOBS != 1 && !files_set() {
            return self.load_module_par(mod_path, file_path, bootstrap_tags, target);
        }
        return self.load_module_serial(mod_path, file_path, -1, IMPORT_OFF_NONE, bootstrap_tags, target);
    }

    fn load_module_par(self: &mut Self, mod_path: str, file_path: str, bootstrap_tags: bool, target: i32) i32 {
        let existing = self.find(mod_path);
        if existing >= 0 {
            return existing;
        }
        let mut us = PUnits {};
        us.push(mod_path, file_path, false);
        self.par_discover(&mut us, bootstrap_tags, target);
        return self.par_replay(&mut us, 0, bootstrap_tags, target);
    }

    pub(package) fn load_modules_batch(self: &mut Self, files: &Vector<String>, root: str, alt: str, target: i32) Vector<
        i32
    > {
        let mut by_base = Map::<String, Vector<usize>>::new();
        for m in 0..self.modules.len() {
            if self.modules[m].has_ast {
                let k = String::from_str(basename_of(&self.modules[m].file));
                if let Some(v) = by_base.get_mut(&k) {
                    v.push(m);
                } else {
                    let mut v = Vector::<usize>::new();
                    v.push(m);
                    by_base.insert(k, v);
                }
            }
        }
        let std_real = real_path_of(&self.std_root);
        let n = files.len();
        let mut mids = Vector::<i32>::with_capacity(n);
        let par = unsafe G_LOAD_JOBS != 1 && !files_set() && n > 1;
        if par {
            let mut us = PUnits {};
            let mut unit_idx = Vector::<usize>::with_capacity(n);
            for k in 0..n {
                let fc = files.at(k).as_str();
                let bk = String::from_str(basename_of(fc));
                let mut found: i32 = -1;
                if let Some(v) = by_base.get(&bk) {
                    for j in 0..v.len() {
                        let m = v[j];
                        if self.modules[m].has_ast && dutil::same_file(fc, &self.modules[m].file) {
                            found = m as i32;
                            break;
                        }
                    }
                }
                if found >= 0 {
                    unit_idx.push(usize::MAX);
                } else {
                    let (mp, mf) = batch_module(fc, root, alt, &self.std_root, &std_real);
                    let ex = us.find(&mp);
                    if ex < us.units.len() {
                        unit_idx.push(ex);
                    } else {
                        unit_idx.push(us.units.len());
                        us.push(&mp, &mf, false);
                    }
                }
            }
            if us.units.len() != 0 {
                self.par_discover(&mut us, false, target);
            }
            for k in 0..n {
                let fc = files.at(k).as_str();
                let bk = String::from_str(basename_of(fc));
                let mut mid: i32 = -1;
                if let Some(v) = by_base.get(&bk) {
                    for j in 0..v.len() {
                        let m = v[j];
                        if self.modules[m].has_ast && dutil::same_file(fc, &self.modules[m].file) {
                            mid = m as i32;
                            break;
                        }
                    }
                }
                if mid < 0 {
                    let ui = unit_idx[k];
                    if ui != usize::MAX {
                        let prev = self.modules.len();
                        mid = self.par_replay(&mut us, ui, false, target);
                        for m in prev..self.modules.len() {
                            if self.modules[m].has_ast {
                                let mk = String::from_str(basename_of(&self.modules[m].file));
                                if let Some(v) = by_base.get_mut(&mk) {
                                    v.push(m);
                                } else {
                                    let mut v = Vector::<usize>::new();
                                    v.push(m);
                                    by_base.insert(mk, v);
                                }
                            }
                        }
                    }
                }
                mids.push(mid);
            }
            return mids;
        }
        for k in 0..n {
            let fc = files.at(k).as_str();
            let bk = String::from_str(basename_of(fc));
            let mut mid: i32 = -1;
            if let Some(v) = by_base.get(&bk) {
                for j in 0..v.len() {
                    let m = v[j];
                    if self.modules[m].has_ast && dutil::same_file(fc, &self.modules[m].file) {
                        mid = m as i32;
                        break;
                    }
                }
            }
            if mid < 0 {
                let prev = self.modules.len();
                let (mp, mf) = batch_module(fc, root, alt, &self.std_root, &std_real);
                mid = self.load_module(&mp, &mf, false, target);
                for m in prev..self.modules.len() {
                    if self.modules[m].has_ast {
                        let mk = String::from_str(basename_of(&self.modules[m].file));
                        if let Some(v) = by_base.get_mut(&mk) {
                            v.push(m);
                        } else {
                            let mut v = Vector::<usize>::new();
                            v.push(m);
                            by_base.insert(mk, v);
                        }
                    }
                }
            }
            mids.push(mid);
        }
        return mids;
    }

    fn par_discover(self: &mut Self, us: &mut PUnits, bootstrap_tags: bool, target: i32) {
        let mut dc = replace(&mut self.dir_cache, DirCache {});
        let done = PDone { m: psy::Mutex::<Vector<u32>>::new(Vector::<u32>::new()), cv: psy::Condvar::new() };
        let wg = psy::WaitGroup::new();
        let mut started: usize = 0;
        let mut busy: usize = 0;
        let max_busy = (unsafe G_LOAD_JOBS).max(1) as usize * 2;
        let mut tok_pool = Vector::<Box<Vector<tok::Token>>>::with_capacity(max_busy);
        let mut free_slots = Vector::<usize>::with_capacity(max_busy);
        for s in 0..max_busy {
            tok_pool.push(Box::<Vector<tok::Token>>::new(Vector::<tok::Token>::new()));
            free_slots.push(s);
        }
        let mut unit_slot = Vector::<usize>::new();
        let mut ready = Vector::<u32>::new();
        loop {
            if busy == 0 && us.units.len() - started == 1 {
                let mut t = us.task(started, bootstrap_tags, &done, tok_pool.index_mut(0).deref_mut());
                if self.overlay_files.len() != 0 {
                    let ovi = self.overlay_index(&us.units.at(started).file);
                    if ovi >= 0 {
                        let ot = self.overlay_texts.at(ovi as usize);
                        t.ov_ptr = ot.as_str().ptr();
                        t.ov_len = ot.len();
                        t.has_ov = true;
                    }
                }
                par_parse_one(t);
                unit_slot.push(usize::MAX);
                ready.push(started as u32);
                started += 1;
            }
            while started < us.units.len() && busy < max_busy {
                let sid = free_slots.pop().unwrap();
                let mut t = us.task(started, bootstrap_tags, &done, tok_pool.index_mut(sid).deref_mut());
                if self.overlay_files.len() != 0 {
                    let ovi = self.overlay_index(&us.units.at(started).file);
                    if ovi >= 0 {
                        let ot = self.overlay_texts.at(ovi as usize);
                        t.ov_ptr = ot.as_str().ptr();
                        t.ov_len = ot.len();
                        t.has_ov = true;
                    }
                }
                unit_slot.push(sid);
                wg.add(1);
                let wgc = wg.clone();
                launch || {
                    par_parse_task(t);
                    wgc.done();
                };
                busy += 1;
                started += 1;
            }
            if ready.len() == 0 {
                if busy == 0 {
                    break;
                }
                let mut g = done.m.lock();
                while g.get().len() == 0 {
                    done.cv.wait_masked(&g);
                }
                ready = replace(g.get_mut(), ready);
                busy -= ready.len();
            }
            for r in 0..ready.len() {
                let k = ready[r] as usize;
                let sid = unit_slot[k];
                if sid != usize::MAX {
                    free_slots.push(sid);
                    unit_slot.set(k, usize::MAX);
                }
                if !us.units.at(k).ok {
                    continue;
                }
                let ap = (&us.units.at(k).ast) as *const Ast;
                let sp2 = us.units.at(k).source.as_str();
                let up = us.units.at(k).path.as_str();
                let uf = us.units.at(k).file.as_str();
                let mut all_paths = Vector::<String>::new();
                let mut all_files = Vector::<String>::new();
                let mut all_offs = Vector::<u32>::new();
                let mut log = String::new();
                self.collect_imports(
                    up,
                    uf,
                    unsafe &*ap,
                    sp2,
                    &mut dc,
                    us,
                    target,
                    &mut all_paths,
                    &mut all_files,
                    &mut all_offs,
                    &mut log,
                );
                us.units.index_mut(k).log = log;
                for c in 0..all_paths.len() {
                    let cp = all_paths[c].as_str();
                    if self.find(cp) >= 0 {
                        continue;
                    }
                    let seen = us.find(cp) < us.units.len();
                    us.units.index_mut(k).child_paths.push(String::from_str(cp));
                    us.units.index_mut(k).child_files.push(String::from_str(&all_files[c]));
                    us.units.index_mut(k).child_offs.push(all_offs[c]);
                    if !seen {
                        us.push(cp, &all_files[c], true);
                    }
                }
            }
            ready.clear();
        }
        wg.wait_masked();
        dc.sort();
        self.dir_cache = dc;
    }

    fn par_replay(self: &mut Self, us: &mut PUnits, r: usize, bootstrap_tags: bool, target: i32) i32 {
        let mut expand = false;
        let root = self.par_visit(us, r, -1, IMPORT_OFF_NONE, bootstrap_tags, target, &mut expand);
        let mut stack = Vector::<u64>::new();
        let mut ids = Vector::<i32>::new();
        if expand {
            stack.push(r as u64 << 32);
            ids.push(root);
        }
        while stack.len() != 0 {
            let top = stack.len() - 1;
            let ui = (stack[top] >> 32) as usize;
            let c = (stack[top] & 0xFFFFFFFFu64) as usize;
            if c == us.units.at(ui).child_paths.len() {
                let _ = stack.pop();
                let _ = ids.pop();
                continue;
            }
            stack.set(top, stack[top] + 1);
            let cp = us.units.at(ui).child_paths.at(c).as_str();
            if self.find(cp) >= 0 {
                continue;
            }
            let ci = us.find(cp);
            assert(ci < us.units.len());
            let off = us.units.at(ui).child_offs[c];
            let id = self.par_visit(us, ci, ids[top], off, bootstrap_tags, target, &mut expand);
            if expand {
                stack.push(ci as u64 << 32);
                ids.push(id);
            }
        }
        return root;
    }

    fn par_visit(
        self: &mut Self,
        us: &mut PUnits,
        ui: usize,
        from: i32,
        off: u32,
        bootstrap_tags: bool,
        target: i32,
        expand: &mut bool,
    ) i32 {
        *expand = false;
        let ex = self.find(&us.units.at(ui).path);
        if ex >= 0 {
            return ex;
        }
        if !us.units.at(ui).ok {
            let pth = String::from_str(&us.units.at(ui).path);
            let fl = String::from_str(&us.units.at(ui).file);
            return self.load_module_serial(&pth, &fl, from, off, bootstrap_tags, target);
        }
        let u = us.units.index_mut(ui).deref_mut();
        let id = self.add_module(
            replace(&mut u.path, String::new()),
            replace(&mut u.file, String::new()),
            replace(&mut u.source, String::new()),
            u.src_id,
            u.mtime,
            replace(&mut u.ast, Ast::new(0)),
            true,
        );
        self.modules[id as usize].tok_id = u.tok_id;
        self.modules[id as usize].loc_tok_id = u.loc_tok_id;
        self.modules[id as usize].ast.get_mut().module = id as ModuleId;
        let log = replace(&mut us.units.index_mut(ui).log, String::new());
        self.print_log(id, &log);
        *expand = true;
        return id;
    }

    fn load_module_serial(
        self: &mut Self,
        mod_path: str,
        file_path: str,
        from: i32,
        off: u32,
        bootstrap_tags: bool,
        target: i32,
    ) i32 {
        let existing = self.find(mod_path);
        if existing >= 0 {
            return existing;
        }
        let root = self.parse_module(mod_path, file_path, from, off, bootstrap_tags);
        if root < 0 || !self.modules[root as usize].has_ast {
            return root;
        }
        let mut stack = Vector::<LoadFrame>::new();
        stack.push(self.import_frame(root, target));
        while stack.len() != 0 {
            if poll_stop() {
                return root;
            }
            let top = stack.len() - 1;
            let k = stack.at(top).next;
            if k == stack.at(top).paths.len() {
                let _ = stack.pop();
                continue;
            }
            stack.index_mut(top).next = k + 1;
            let cp = replace(stack.index_mut(top).paths.index_mut(k), String::new());
            let cf = replace(stack.index_mut(top).files.index_mut(k), String::new());
            let from = stack.at(top).owner;
            let off = stack.at(top).offs[k];
            if self.find(&cp) >= 0 {
                continue;
            }
            if unsafe G_LOAD_JOBS != 1 && self.overlay_files.len() == 0 && !files_set() {
                let _ = self.load_module_par(&cp, &cf, bootstrap_tags, target);
                continue;
            }
            let id = self.parse_module(&cp, &cf, from, off, bootstrap_tags);
            if id >= 0 && self.modules[id as usize].has_ast {
                stack.push(self.import_frame(id, target));
            }
        }
        return root;
    }

    fn parse_module(self: &mut Self, mod_path: str, file_path: str, from: i32, off: u32, bootstrap_tags: bool) i32 {
        let mut source = String::new();
        let mut mt: i64 = 0;
        let mut sid: u64 = 0;
        let ovi = self.overlay_index(file_path);
        if ovi >= 0 {
            let t = self.overlay_texts.at(ovi as usize);
            let mut s = String::with_capacity(t.len() + lexer::SOURCE_PAD);
            s.push_str(t.as_str());
            s.pad_nul(lexer::SOURCE_PAD);
            sid = dutil::str_id(&s);
            source = s;
        } else {
            switch read_module(mod_path, file_path, &mut mt, &mut sid) {
                Some(s) => {
                    source = s;
                },
                None => {
                    let mut msg = String::new();
                    if from >= 0 {
                        let m = self.modules.at(from as usize);
                        msg.push_string(&m.file);
                        if off != IMPORT_OFF_NONE {
                            msg.format_into(":{}", errs::line_of(&m.source, off));
                        }
                        msg.push_str(": ");
                    }
                    msg.format_into("error: cannot open module '{}' ({})\n", mod_path, file_path);
                    load_error(&msg);
                    self.load_errors.push(
                        LoadError {
                            module: from,
                            off: off,
                            msg: format("cannot open module '{}' ({})", mod_path, file_path),
                        },
                    );
                    self.ok = false;
                    return -1;
                },
            }
        }

        let mut tsc = replace(&mut self.tok_scratch, Vector::<tok::Token>::new());
        tsc.clear();
        let mut parsed = parse_source(&mut source, file_path, bootstrap_tags, tsc);
        self.tok_scratch = replace(&mut parsed.tokens, Vector::<tok::Token>::new());
        let ok = parsed.ok;
        let id = self.add_module(
            String::from_str(mod_path),
            String::from_str(file_path),
            source,
            sid,
            mt,
            replace(&mut parsed.ast, Ast::new(0)),
            ok,
        );
        self.modules[id as usize].tok_id = parsed.tok_id;
        self.modules[id as usize].loc_tok_id = parsed.loc_tok_id;
        if !ok {
            self.ok = false;
            return id;
        }
        self.modules[id as usize].ast.get_mut().module = id as ModuleId;
        return id;
    }

    pub(package) const fn names_vectors(self: &Self) bool {
        for i in 0..self.modules.len() {
            let md = &self.modules[i];
            if md.has_ast && md.ast.get_ref().names_vectors && !md.prelude {
                return true;
            }
        }
        return false;
    }

    pub(package) const fn levels_plan_vectors(self: &Self) bool {
        let build = cf::close(self.features);
        for k in 0..self.simd_levels.len() {
            for i in 0..self.simd_table.len() {
                let efs = self.simd_table.at(i).fs;
                if cf::contains(self.simd_levels[k], efs) && !cf::contains(build, efs) {
                    return true;
                }
            }
        }
        return false;
    }

    pub(package) const fn levels_add_scalar(self: &Self) bool {
        let build = cf::close(self.features);
        let names: [str; 9] = ["popcnt", "lzcnt", "bmi1", "bmi2", "movbe", "fma", "lse", "rcpc", "cssc"];
        for k in 0..self.simd_levels.len() {
            for nm in names {
                let f = cf::find(nm, self.arch);
                if f >= 0 && cf::row(f as usize).arch == self.arch && cf::has(self.simd_levels[k], f as usize) && !cf::has(
                    build,
                    f as usize,
                ) {
                    return true;
                }
            }
        }
        return false;
    }

    fn simd_levels_compute(self: &mut Self, target: i32) {
        self.simd_levels.clear();
        self.simd_hwcap.clear();
        if cf::is_empty(self.features) || self.simd_dispatch.as_str() == "off" {
            return;
        }
        if let Some(r) = tgt::target_of(target, self.arch) {
            if r.run_time.len() != 0 {
                let mut q: usize = 0;
                for lv in r.run_time.split(";") {
                    let mut s = self.features;
                    let mut err = String::new();
                    if cf::apply(lv, target, self.arch, false, &mut s, &mut err) && !cf::contains(
                        cf::close(self.features),
                        s,
                    ) {
                        self.simd_levels.push(cf::close(s));
                        self.simd_hwcap.push(r.run_time_hwcap[2 * q]);
                        self.simd_hwcap.push(r.run_time_hwcap[2 * q + 1]);
                    }
                    q += 1;
                }
                return;
            }
        }
        if !tgt::isa(self.arch).levels {
            return;
        }
        let build = cf::close(self.features);
        // Pinning features above the target baseline (e.g. `--target-cpu=x86-64-v3`) opts out of
        // higher default runtime-dispatch tiers unless `--simd-dispatch` explicitly requests them.
        if self.simd_dispatch.len() == 0 && !cf::contains(cf::close(tgt::baseline(target, self.arch)), build) {
            return;
        }
        let spec = if self.simd_dispatch.len() == 0 {
            "x86-64-v2,x86-64-v3,x86-64-v4+"
        } else {
            self.simd_dispatch.as_str()
        };
        let mut at: usize = 0;
        while at <= spec.len() {
            let mut end = at;
            while end < spec.len() && spec[end] != b',' {
                end += 1;
            }
            let mut s = self.features;
            let mut err = String::new();
            if cf::level(spec.slice(at, end), 0, true, &mut s, &mut err) {
                s = cf::close(s);
                let mut dup = cf::contains(build, s);
                for i in 0..self.simd_levels.len() {
                    dup = dup || cf::contains(self.simd_levels[i], s) && cf::contains(s, self.simd_levels[i]);
                }
                if !dup {
                    let mut k = self.simd_levels.len();
                    self.simd_levels.push(s);
                    while k > 0 && cf::count(self.simd_levels[k - 1]) > cf::count(s) {
                        self.simd_levels.set(k, self.simd_levels[k - 1]);
                        k -= 1;
                    }
                    self.simd_levels.set(k, s);
                }
            }
            at = end + 1;
        }
    }

    fn std_missing(self: &mut Self, std_dir: str) bool {
        if std_dir.len() == 0 || dutil::is_dir(std_dir) {
            return false;
        }
        unsafe stdio::fprintf(
            stdio::stderr(),
            "error: cannot find the standard library: '%.*s' is not a directory\n  = note: std is looked up beside the compiler and in its two parent directories; SC_STD_DIR names another one\n".ptr() as *const char,
            std_dir.len() as i32,
            std_dir.ptr(),
        );
        self.ok = false;
        return true;
    }

    fn load_prelude(self: &mut Self, std_dir: str, target: i32, user_vectors: bool) {
        self.simd_levels_compute(target);
        if self.std_missing(std_dir) || !self.load_prelude_files(std_dir, target) {
            return;
        }
        self.load_backend(std_dir, target, user_vectors);
        self.add_build_module(target);
    }

    fn load_prelude_files(self: &mut Self, std_dir: str, target: i32) bool {
        if std_dir.len() == 0 {
            return false;
        }
        let opened = fs::read_dir(std_dir);
        if opened.is_err() {
            return false;
        }
        let mut d = opened.unwrap();
        let mut names = Vector::<String>::new();
        while let Some(Ok(e)) = d.next() {
            if e.name.len() < 5 || !e.name.ends_with(".spc") {
                continue;
            }
            let dir = if let Some(k) = e.kind {
                k == fs::FileKind::Dir
            } else {
                dutil::is_dir(join2(std_dir, e.name).as_str())
            };
            if !dir {
                names.push(String::from_str(e.name));
            }
        }
        names.sort();
        let m0 = self.modules.len();
        let par = unsafe G_LOAD_JOBS != 1 && self.overlay_files.len() == 0 && !files_set();
        let mut us = PUnits {};
        let mut rpaths = Vector::<String>::new();
        for k in 0..names.len() {
            let file = join2(std_dir, &names[k]);
            let mut dup = false;
            for i2 in 0..m0 {
                if basename_of(&self.modules[i2].file) != names[k].as_str() {
                    continue;
                }
                if dutil::same_file(&file, &self.modules[i2].file) {
                    self.modules[i2].prelude = true;
                    dup = true;
                    break;
                }
            }
            if !dup {
                let stem = stem_of(&names[k]);
                let mut modpath = String::from_str("__std::");
                modpath.push_str(&stem);
                let ex = self.find(&modpath);
                if ex >= 0 {
                    self.modules[ex as usize].prelude = true;
                    continue;
                }
                if par {
                    us.push(&modpath, &file, false);
                    rpaths.push(modpath);
                } else {
                    let id = self.load_module(&modpath, &file, self.bootstrap, target);
                    if id >= 0 {
                        self.modules[id as usize].prelude = true;
                    }
                }
            }
        }
        let roots = us.units.len();
        if roots != 0 {
            self.par_discover(&mut us, self.bootstrap, target);
        }
        for k in 0..roots {
            let mut id = self.find(&rpaths[k]);
            if id < 0 {
                id = self.par_replay(&mut us, k, self.bootstrap, target);
            }
            if id >= 0 {
                self.modules[id as usize].prelude = true;
            }
        }
        return true;
    }

    pub(package) fn load_backend(self: &mut Self, std_dir: str, target: i32, user_vectors: bool) {
        if std_dir.len() == 0 {
            return;
        }
        let rf = join2(std_dir, "rt/base.spc");
        if self.rt_module < 0 && dutil::file_mtime(&rf) != 0 {
            self.rt_module = self.load_module("std::rt::base", &rf, self.bootstrap, target);
        }
        let tf = join2(std_dir, "rt/test.spc");
        if self.test_build && self.rt_test < 0 && dutil::file_mtime(&tf) != 0 {
            self.rt_test = self.load_module("std::rt::test", &tf, self.bootstrap, target);
        }
        let kf = join2(std_dir, "rt/counts.spc");
        if (self.cg_on & bman::CG_BLOCK_COUNTS) != 0 && self.rt_counts < 0 && dutil::file_mtime(&kf) != 0 {
            self.rt_counts = self.load_module("std::rt::counts", &kf, self.bootstrap, target);
        }
        let bhf = join2(std_dir, "rt/branch_hints.spc");
        if (self.cg_on & bman::CG_BRANCH_HINTS) != 0 && self.rt_branch_hints < 0 && dutil::file_mtime(&bhf) != 0 {
            self.rt_branch_hints = self.load_module("std::rt::branch_hints", &bhf, self.bootstrap, target);
        }
        let spf = join2(std_dir, "rt/sampler.spc");
        if (self.cg_on & bman::CG_SAMPLE_PROFILE) != 0 && self.rt_sampler < 0 && dutil::file_mtime(&spf) != 0 {
            self.rt_sampler = self.load_module("std::rt::sampler", &spf, self.bootstrap, target);
        }
        let bf0 = join2(std_dir, "rt/builtins.spc");
        if !tgt::os(target).darwin && self.rt_builtins < 0 && dutil::file_mtime(&bf0) != 0 {
            self.rt_builtins = self.load_module("std::rt::builtins", &bf0, self.bootstrap, target);
        }
        if tgt::os(target).own_libc && self.rt_libc < 0 {
            let cf = join2(std_dir, "rt/libc.spc");
            let mf = join2(std_dir, "rt/libm.spc");
            if dutil::file_mtime(&cf) != 0 && dutil::file_mtime(&mf) != 0 {
                self.rt_libc = self.load_module("std::rt::libc", &cf, self.bootstrap, target);
                self.rt_libm = self.load_module("std::rt::libm", &mf, self.bootstrap, target);
            }
            if cf::has(self.features, cf::F_ATOMICS) && self.rt_libc_threads < 0 {
                let tf = join2(std_dir, "rt/libc_threads.spc");
                if dutil::file_mtime(&tf) != 0 {
                    self.rt_libc_threads = self.load_module("std::rt::libc_threads", &tf, self.bootstrap, target);
                }
            }
        }
        let vectors = user_vectors || self.names_vectors();
        let lf = join2(std_dir, "rt/lanes.spc");
        if vectors && self.rt_lanes < 0 && dutil::file_mtime(&lf) != 0 {
            self.rt_lanes = self.load_module("std::rt::lanes", &lf, self.bootstrap, target);
        }
        let bn = tgt::isa(self.arch).simd_backend;
        if bn.len() != 0 && !cf::is_empty(self.features) && vectors {
            let bf = join2(std_dir, format("simd/backend/{}.spc", bn).as_str());
            if dutil::file_mtime(&bf) != 0 {
                let id = self.load_module(format("std::simd::backend::{}", bn).as_str(), &bf, self.bootstrap, target);
                if id >= 0 {
                    self.modules[id as usize].backend = true;
                }
            }
            let ef = join2(std_dir, format("simd/backend/{}_ext.spc", bn).as_str());
            if dutil::file_mtime(&ef) != 0 {
                let eid = self.load_module(
                    format("std::simd::backend::{}_ext", bn).as_str(),
                    &ef,
                    self.bootstrap,
                    target,
                );
                if eid >= 0 {
                    self.modules[eid as usize].backend = true;
                }
            }
            for i in 0..self.modules.len() {
                if self.modules[i].path.as_str().starts_with("std::simd::backend::") {
                    self.modules[i].backend = true;
                }
            }
            let hwcap = switch tgt::target_of(target, self.arch) {
                Some(r) => r.run_time_hwcap[0] != 0,
                None => false,
            };
            if self.simd_levels.len() != 0 && !hwcap {
                let cf9 = join2(dirname_of(std_dir), "ffi/sc_cpu.spc");
                if dutil::file_mtime(&cf9) != 0 {
                    let _ = self.load_module("sc_cpu", &cf9, self.bootstrap, target);
                }
            }
        }
    }
}
