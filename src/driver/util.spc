// Shared driver utilities: content hashing (`compiler_id`, `prover_id`, `file_id`, `exe_id`,
// `str_id`), source formatting, atomic file publication, orphan output pruning, subprocess
// execution, and cross-target C/SDK flag assembly.
import stdio;
import stdlib;
import string as cstring;
import lexer::token as tok;
import lexer::lexer as lex;
import lexer::token_type as ltt;
import ast::ast as *;
import module::loader as loader;
import ast::parser as par;
import fmt::builder as fbld;
import driver_shim as shim;
import std::platform::clock;
import std::platform::fs;
import std::platform::process;
import emit::rt_h as rth;
import ir::cpu_features as cf;
import bindgen::ctarget_data as ctd;
import atomic;
import target::table as tgt;
import utils::errors as diag;
import utils::diag_codes as dc;
import build_system::ext as ext;

pub(package) const FNV_BASIS: u64 = 0xcbf29ce484222325u64;

pub(package) const fn fnv_cont(h: u64, s: str) u64 {
    let mut x = h;
    for k in 0..s.len() {
        x = (x ^ s.byte_at(k) as u64).wrapping_mul(0x100000001b3u64);
    }
    return x;
}

// Memoized per-process content hash of the running compiler; relaxed atomics are safe because
// concurrent first callers compute and store the same value.
static mut G_CID: u64 = 0;

/// Return the memoized content hash of the running compiler executable, falling back to
/// `compiler_source_hash()` when the binary path is unavailable (e.g. WASI/WebAssembly), or 0 if neither exists.
/// Cache callers disable caching when 0 is returned.
pub(package) fn compiler_id() u64 {
    let c = unsafe atomic::load_u64(&G_CID, 0);
    if c != 0 {
        return c;
    }
    let exe = exe_path();
    let mut h: u64 = 0;
    if exe.len() != 0 {
        h = exe_id(&exe);
    }
    if h == 0 {
        h = compiler_source_hash();
    }
    if h != 0 {
        unsafe atomic::store_u64(&mut G_CID, h, 0);
    }
    return h;
}

/// Return the content hash of all compiler sources, stamped in memory by
/// `driver::emit::stamp_source_hashes` during self-compilation (0 under unstamped bootstrap binaries).
@noinline
@no_const
fn compiler_source_hash() u64 {
    return 0x0000000000000000u64;
}

/// Return `compiler_source_hash()`, falling back to `compiler_id()` when unstamped.
/// Shared across debug, release, and Wasm compilers built from identical sources so `.tu_cache`
/// and `.opt_cache` stay enabled on Wasm and portable across compiler profiles.
@noinline
pub(package) fn tuc_id() u64 {
    let h = compiler_source_hash();
    if h != 0 {
        return h;
    }
    return compiler_id();
}

/// Return the content hash of prover-affecting compiler sources, stamped in memory by
/// `driver::emit::stamp_source_hashes` during self-compilation (0 under unstamped bootstrap binaries).
@noinline
@no_const
fn prover_source_hash() u64 {
    return 0x0000000000000000u64;
}

/// Return `prover_source_hash()`, falling back to `compiler_id()` when unstamped.
@noinline
pub(package) fn prover_id() u64 {
    let h = prover_source_hash();
    if h != 0 {
        return h;
    }
    return compiler_id();
}

/// Return the content hash of native-codegen/object-emission compiler sources, stamped in memory by
/// `driver::emit::stamp_source_hashes` during self-compilation (0 under unstamped bootstrap binaries).
@noinline
@no_const
fn codegen_source_hash() u64 {
    return 0x0000000000000000u64;
}

/// Return `codegen_source_hash()`, falling back to `compiler_id()` when unstamped.
@noinline
pub(package) fn codegen_id() u64 {
    let h = codegen_source_hash();
    if h != 0 {
        return h;
    }
    return compiler_id();
}

/// Return the content hash of prelude-frontend/serialization compiler sources, stamped in memory by
/// `driver::emit::stamp_source_hashes` during self-compilation (0 under unstamped bootstrap binaries).
@noinline
@no_const
fn prelude_source_hash() u64 {
    return 0x0000000000000000u64;
}

/// Return `prelude_source_hash()`, falling back to `compiler_id()` when unstamped.
@noinline
pub(package) fn prelude_id() u64 {
    let h = prelude_source_hash();
    if h != 0 {
        return h;
    }
    return compiler_id();
}

pub(package) fn exe_path() String {
    if PLATFORM == Platform::Wasm {
        return shim::argv0_path();
    }
    return process::exe_path().unwrap_or(String::new());
}

pub(package) fn ticks_ms() i64 {
    return (clock::monotonic_ns() / 1000000) as i64;
}

/// Return the modification time of `path` in whole seconds, or 0 if it does not exist.
pub(package) fn file_mtime(path: str) i64 {
    if let Ok(m) = fs::stat(path) {
        return mtime_s(m.modified_ns);
    }
    return 0;
}

pub(package) fn same_file(a: str, b: str) bool {
    if a == b {
        return true;
    }
    if loader::files_set() {
        return false;
    }
    let ma = fs::stat(a);
    let mb = fs::stat(b);
    if ma.is_err() || mb.is_err() {
        return false;
    }
    let other = mb.unwrap();
    return ma.unwrap().same_file(&other);
}

pub(package) const fn mtime_s(ns: i64) i64 {
    let s = ns / 1000000000;
    if ns % 1000000000 < 0 {
        return s - 1;
    }
    return s;
}

pub(package) const fn exit_code(st: process::ExitStatus) i32 {
    return switch st {
        Code(c) => c,
        Signal(_) => 1,
    };
}

const LANES0: [u64; 4] = [FNV_BASIS, 0x9e3779b97f4a7c15u64, 0xBF58476D1CE4E5B9u64, 0x94D049BB133111EBu64];

const fn lanes_mix(l: &mut [u64; 4], w0: u64, w1: u64, w2: u64, w3: u64) {
    l[0] = (l[0] ^ w0).wrapping_mul(0x100000001b3u64);
    l[1] = (l[1] ^ w1).wrapping_mul(0x100000001b3u64);
    l[2] = (l[2] ^ w2).wrapping_mul(0x100000001b3u64);
    l[3] = (l[3] ^ w3).wrapping_mul(0x100000001b3u64);
    l[0] = l[0] ^ l[0] >> 29;
    l[1] = l[1] ^ l[1] >> 29;
    l[2] = l[2] ^ l[2] >> 29;
    l[3] = l[3] ^ l[3] >> 29;
}

const fn lanes_end(l: &[u64; 4], tot: u64) u64 {
    let h = skey_mix(skey_mix(skey_mix(skey_mix(skey_mix(FNV_BASIS, l[0]), l[1]), l[2]), l[3]), tot);
    // Reserve 0 as the "no identity / read error" sentinel.
    return h | (h == 0) as u64;
}

/// Return a non-zero content hash of the file at `path`, or 0 on read error.
pub(package) fn file_id(path: str) u64 {
    let rf = fs::open(path, fs::OpenOptions { read: true });
    if rf.is_err() {
        return 0;
    }
    let mut f = rf.unwrap();
    let mut buf = Vector::<u8>::new();
    buf.resize_default(65536);
    let mut l = LANES0;
    let mut tot: u64 = 0;
    loop {
        let mut got: usize = 0;
        let mut eof = false;
        while got < 65536 {
            switch f.read(buf.as_mut_slice()[got..65536]) {
                Ok(n) => {
                    if n == 0 {
                        eof = true;
                        break;
                    }
                    got += n;
                },
                Err(_) => {
                    return 0;
                },
            }
        }
        if got == 0 {
            break;
        }
        tot += got as u64;
        let e = (got + 31) / 32 * 32;
        for k in got..e {
            buf[k] = 0;
        }
        let bs = buf.as_slice();
        let mut i: usize = 0;
        while i < e {
            lanes_mix(&mut l, le64(bs, i), le64(bs, i + 8), le64(bs, i + 16), le64(bs, i + 24));
            i += 32;
        }
        if eof {
            break;
        }
    }
    return lanes_end(&l, tot);
}

const EXE_HEAD: usize = 8192;

/// Return a non-zero identity for executable `path` from its linker UUID/build-id (Mach-O
/// `LC_UUID` or ELF GNU build-id in the first `EXE_HEAD` bytes), falling back to `file_id`, or 0 on error.
pub(package) fn exe_id(path: str) u64 {
    let rf = fs::open(path, fs::OpenOptions { read: true });
    if rf.is_err() {
        return 0;
    }
    let mut f = rf.unwrap();
    let mut buf = Array::<u8, 8192>::new();
    let mut got: usize = 0;
    while got < EXE_HEAD {
        switch f.read(buf.as_mut_slice()[got..EXE_HEAD]) {
            Ok(n) => {
                if n == 0 {
                    break;
                }
                got += n;
            },
            Err(_) => {
                break;
            },
        }
    }
    let h = image_id(buf.as_slice()[0..got]);
    if h != 0 {
        return h;
    }
    return file_id(path);
}

const fn image_id(b: []u8) u64 {
    let mut at: usize = 0;
    let mut n: usize = 0;
    if !image_id_span(b, &mut at, &mut n) {
        return 0;
    }
    let mut h: u64 = 0;
    for k in 0..n {
        h = h ^ b[at + k] as u64 << (8 * (k % 8)) as u64;
    }
    return h | (h == 0) as u64;
}

pub(package) const fn image_id_span(b: []u8, at: &mut usize, n: &mut usize) bool {
    if b.len() >= 32 && le32(b, 0) == 0xFEEDFACF {
        return macho_uuid(b, at, n);
    }
    if b.len() >= 64 && le32(b, 0) == 0x464C457F && b[4] == 2 && b[5] == 1 {
        return elf_build_id(b, at, n);
    }
    return false;
}

const fn macho_uuid(b: []u8, out_at: &mut usize, out_n: &mut usize) bool {
    let ncmds = le32(b, 16) as usize;
    let mut at: usize = 32;
    for _ in 0..ncmds {
        if at + 8 > b.len() {
            return false;
        }
        let size = le32(b, at + 4) as usize;
        if le32(b, at) == 0x1B && size >= 24 && at + 24 <= b.len() {
            *out_at = at + 8;
            *out_n = 16;
            return true;
        }
        if size < 8 {
            return false;
        }
        at += size;
    }
    return false;
}

const fn elf_build_id(b: []u8, out_at: &mut usize, out_n: &mut usize) bool {
    let len = b.len() as u64;
    let phoff = le64(b, 32);
    let phentsize = (le32(b, 52) >> 16) as u64;
    let phnum = (le32(b, 56) & 0xFFFF) as u64;
    if phoff > len || phentsize < 56 {
        return false;
    }
    for i in 0..phnum {
        let ph = phoff + i * phentsize;
        if ph + 56 > len {
            return false;
        }
        if le32(b, ph as usize) != 4 {
            continue;
        }
        let mut at = le64(b, ph as usize + 8);
        let size = le64(b, ph as usize + 32);
        if at > len || size > len - at {
            continue;
        }
        let end = at + size;
        while at + 12 <= end {
            let p = at as usize;
            let namesz = le32(b, p) as u64;
            let descsz = le32(b, p + 4) as u64;
            let desc = at + 12 + (namesz + 3) / 4 * 4;
            if desc + descsz > end {
                break;
            }
            if le32(b, p + 8) == 3 && namesz == 4 && le32(b, p + 12) == 0x00554E47 && descsz != 0 {
                *out_at = desc as usize;
                *out_n = descsz as usize;
                return true;
            }
            at = desc + (descsz + 3) / 4 * 4;
        }
    }
    return false;
}

const fn le32(b: []u8, at: usize) u32 {
    return b[at] as u32 | b[at + 1] as u32 << 8 | b[at + 2] as u32 << 16 | b[at + 3] as u32 << 24;
}

const fn le64(b: []u8, at: usize) u64 {
    return le32(b, at) as u64 | le32(b, at + 4) as u64 << 32;
}

pub(package) fn str_id(s: str) u64 {
    let mut l = LANES0;
    let b = str_bytes(s);
    let n = b.len();
    let mut i: usize = 0;
    while i + 32 <= n {
        lanes_mix(&mut l, le64(b, i), le64(b, i + 8), le64(b, i + 16), le64(b, i + 24));
        i += 32;
    }
    if i < n {
        let mut tail = Array::<u8, 32>::new();
        for k in 0..n - i {
            tail[k] = b[i + k];
        }
        let ts = tail.as_slice();
        lanes_mix(&mut l, le64(ts, 0), le64(ts, 8), le64(ts, 16), le64(ts, 24));
    }
    return lanes_end(&l, n as u64);
}

pub(package) type PathBuf = Array<char, 4096>;
pub(package) type Buf64 = Array<char, 64>;

/// Format `src` into `out` at `width` columns; returns `false` on lex/parse errors or a
/// comment-count mismatch (callers must discard `out`).
pub(package) fn format_source(src: &mut String, path: str, width: i32, out: &mut String) bool {
    let mut errs = diag::Errors::new();
    if format_quiet(src, path, width, out, &mut errs) {
        return true;
    }
    errs.finalize(src.as_str(), path);
    errs.log();
    return false;
}

pub(package) fn format_quiet(src: &mut String, path: str, width: i32, out: &mut String, errs: &mut diag::Errors) bool {
    let mut toks = Vector::<tok::Token>::new();
    {
        let mut lx = lex::Lexer::new(src, path);
        lx.keep_trivia = true;
        lx.scan_tokens();
        if lx.has_errors() {
            errs.append(&mut lx.errors);
            return false;
        }
        toks = lx.take_tokens();
    }
    let mut ncomments: usize = 0;
    let mut w: usize = 0;
    for i in 0..toks.len() {
        let t = *toks.at(i);
        let k = t.kind();
        if k == ltt::TokenType::LineComment || k == ltt::TokenType::BlockComment || k == ltt::TokenType::DocLineComment || k == ltt::TokenType::DocBlockComment {
            ncomments = ncomments + 1;
        } else {
            if w != i {
                toks[w] = t;
            }
            w = w + 1;
        }
    }
    toks.truncate(w);
    let mut ps = par::Parser::new(toks, src.as_str(), path);
    // Formatter reprints `@derive` attributes and source items 1:1; synthesized extends must not exist.
    ps.expand_derive = false;
    ps.build_ast();
    if ps.has_errors() {
        errs.append(&mut ps.errors);
        return false;
    }
    let ast = ps.take_ast();
    let emitted = fbld::format_program(&ast, src.as_str(), width, out);
    if emitted != ncomments {
        errs.emit(
            dc::FMT_INTERNAL_ERROR_HAS_COMMENTS_BUT,
            0,
            0,
            format("fmt: internal error: '{}' has {} comments but would print {}; refusing", path, ncomments, emitted),
        );
        return false;
    }
    return true;
}

pub(package) fn build_out_path(gen_dir: str, mod_path: str, ext: str) String {
    let mut out = String::from_str(gen_dir);
    out.push_byte(b'/');
    let n = mod_path.len();
    let mut i: usize = 0;
    while i < n {
        if mod_path.byte_at(i) == b':' && i + 1 < n && mod_path.byte_at(i + 1) == b':' {
            out.push_byte(b'/');
            i = i + 2;
        } else {
            out.push_byte(mod_path.byte_at(i));
            i = i + 1;
        }
    }
    out.push_str(ext);
    return out;
}

pub(package) fn is_dir(path: str) bool {
    if let Ok(m) = fs::stat(path) {
        return m.kind == fs::FileKind::Dir;
    }
    return false;
}

pub(package) fn split_args(out: &mut Vector<String>, s: str) {
    let mut a: usize = 0;
    for i in 0..s.len() + 1 {
        let ws = i == s.len() || s[i] == b' ' || s[i] == b'\t';
        if ws {
            if i > a {
                out.push(String::from_str(s.slice(a, i)));
            }
            a = i + 1;
        }
    }
}

pub(package) fn exec_args(args: &Vector<String>, log: str) i32 {
    return exec_at("", args, log);
}

/// Spawn `file` (or search `args[0]` in PATH when empty) with `args` and wait.
/// Returns the exit code, 1 if terminated by a signal (logged to stderr), or -1 on spawn/wait error.
pub(package) fn exec_at(file: str, args: &Vector<String>, log: str) i32 {
    let c = spawn_at(file, args, log);
    if c.is_none() {
        return -1;
    }
    let mut child = c.unwrap();
    let st = child.wait();
    if st.is_err() {
        return -1;
    }
    let s = st.unwrap();
    if let Signal(sig) = s {
        report_signal(args.at(0).as_str(), sig);
    }
    return exit_code(s);
}

@platform(macos | ios | linux | android)
fn report_signal(prog: str, sig: i32) {
    let name = unsafe str::from_cstr(strsignal(sig));
    eprintln("super-c: '{}' was terminated by signal {} ({})", prog, sig, name);
}
@platform(windows | wasm)
fn report_signal(_prog: str, _sig: i32) {}

@platform(macos | ios | linux | android)
extern "C" "string.h" {
    fn strsignal(sig: i32) *mut char;
}

pub(package) fn process_allowed(prog: str) bool {
    if ext::may_start_process() {
        return true;
    }
    eprintln("build: '{}' would run as a process, which this request does not allow", prog);
    return false;
}

pub(package) fn spawn_at(file: str, args: &Vector<String>, log: str) Option<process::Child> {
    if !process_allowed(args.at(0).as_str()) {
        return None;
    }
    let mut argv = Vector::<str>::with_capacity(args.len());
    for i in 0..args.len() {
        argv.push(args.at(i).as_str());
    }
    let mut cmd = process::Command::new(argv[0..argv.len()]);
    if file.len() != 0 {
        cmd.program = Some(file);
    }
    if log.len() != 0 {
        cmd.stdout = process::Redirect::Path(log);
        cmd.stderr = process::Redirect::Stdout;
    }
    return process::spawn(cmd).get_ok();
}

pub(package) fn push_arg(out: &mut Vector<String>, s: str) {
    out.push(String::from_str(s));
}

pub(package) fn write_file(path: str, body: str) bool {
    return write_file_parts(path, body, "");
}

pub(package) fn write_file_bytes(path: str, head: []u8, body: []u8) bool {
    let rf = fs::open(path, fs::OpenOptions { write: true, create: true, truncate: true });
    if rf.is_err() {
        return false;
    }
    let mut f = rf.unwrap();
    if head.len() != 0 && f.write_all(head).is_err() {
        return false;
    }
    if body.len() != 0 && f.write_all(body).is_err() {
        return false;
    }
    return true;
}

pub(package) fn write_file_parts(path: str, head: str, body: str) bool {
    return write_file_bytes(path, str_bytes(head), str_bytes(body));
}

pub(package) fn copy_file(srcp: str, dstp: str) bool {
    let ri = fs::open(srcp, fs::OpenOptions { read: true });
    if ri.is_err() {
        return false;
    }
    let ro = fs::open(dstp, fs::OpenOptions { write: true, create: true, truncate: true });
    if ro.is_err() {
        return false;
    }
    let mut fi = ri.unwrap();
    let mut fo = ro.unwrap();
    let mut buf = Array::<u8, 4096>::new();
    loop {
        switch fi.read(&mut buf) {
            Ok(n) => {
                if n == 0 {
                    break;
                }
                if fo.write_all(buf.as_slice()[0..n]).is_err() {
                    return false;
                }
            },
            Err(_) => {
                return false;
            },
        }
    }
    return true;
}

pub(package) fn unity_members(root: str, out: &mut Set<String>) {
    for k in 0..SHARD_MAX + 1 {
        let up = if k == 0 {
            format("{}/__sc_unity.c", root)
        } else {
            format("{}/__sc_pack{}.c", root, k - 1)
        };
        let body = loader::read_file(&up);
        if body.is_none() {
            if k != 0 {
                return;
            }
            continue;
        }
        let b = body.unwrap();
        for line in b.as_str().lines() {
            if line.starts_with("#include \"") && line.ends_with("\"") {
                out.insert(String::from_str(line.slice(10, line.len() - 1)));
            }
        }
    }
}

/// Maximum shards per module (`u8` chunk shard index) and maximum packs per emitted tree.
pub(package) const SHARD_MAX: u32 = 64;

/// Format `#include` target for real path `abs` from directory `dir`: cwd-relative when both
/// lie under cwd (keeping cache keys stable across checkouts/worktrees), else `abs`.
pub(package) fn include_name(abs: str, dir: str) String {
    let rooted = abs.starts_with("/") || abs.len() > 2 && abs[1] == b':';
    if !rooted {
        return String::from_str(abs);
    }
    let wd = fs::realpath(".");
    if wd.is_err() {
        return String::from_str(abs);
    }
    let cwd = wd.unwrap();
    let c = cwd.as_str();
    if c.len() <= 1 || !below(abs, c) || dir != c && !below(dir, c) {
        return String::from_str(abs);
    }
    let mut out = String::new();
    for i in c.len()..dir.len() {
        if dir[i] == b'/' {
            out.push_str("../");
        }
    }
    out.push_str(abs.slice(c.len() + 1, abs.len()));
    return out;
}

const fn below(p: str, d: str) bool {
    return p.len() > d.len() && p.starts_with(d) && p[d.len()] == b'/';
}

pub(package) fn write_file_atomic(path: str, body: str) bool {
    return write_file_atomic_parts(path, body, "");
}

pub(package) fn write_file_atomic_bytes(path: str, body: []u8) bool {
    let tmp = tmp_of(path);
    return settle(&tmp, path, write_file_bytes(&tmp, body, str_bytes("")));
}

pub(package) fn write_file_atomic_parts(path: str, head: str, body: str) bool {
    let tmp = tmp_of(path);
    return settle(&tmp, path, write_file_parts(&tmp, head, body));
}

pub(package) fn tmp_of(path: str) String {
    return format("{}.{}.tmp", path, process::pid().unwrap_or(0));
}

pub(package) fn settle(tmp: str, path: str, wrote: bool) bool {
    if wrote && fs::rename(tmp, path).is_ok() {
        return true;
    }
    let _ = fs::unlink(tmp);
    return false;
}

pub(package) fn list_dir(dir: str, hidden: bool) Option<Vector<String>> {
    let opened = fs::read_dir(dir);
    if opened.is_err() {
        return None;
    }
    let mut d = opened.unwrap();
    let mut names = Vector::<String>::new();
    while let Some(Ok(e)) = d.next() {
        if e.name.starts_with(".") && !hidden {
            continue;
        }
        names.push(String::from_str(e.name));
    }
    return Some(names);
}

pub(package) fn mkdir_p(path: str) {
    if path.len() == 0 || is_dir(path) {
        return;
    }
    let _ = fs::mkdir_all(path);
}

/// Ensure `path` contains `body`, creating parent directories as needed without touching mtime
/// when content matches. Returns 1 if written, 0 if unchanged, or -1 on I/O error.
pub(package) fn publish_bytes(path: str, body: []u8) i32 {
    let r = fs::publish(path, body);
    if r.is_err() {
        return -1;
    }
    return r.unwrap() as i32;
}

pub(package) fn publish_file(path: str, body: str) i32 {
    return publish_bytes(path, str_bytes(body));
}

/// Recursively delete `.c`, `.h`, and `.o` files under `dir` absent from `keep`, then remove
/// empty subdirectories while leaving hidden cache directories untouched.
pub(package) fn prune_orphans(dir: str, keep: &Vector<String>) {
    let mut ks = Set::<str>::new();
    for i in 0..keep.len() {
        ks.insert(&keep[i]);
    }
    let mut path = String::from_str(dir);
    prune_dir(&mut path, &ks);
}

fn prune_dir(dir: &mut String, keep: &Set<str>) {
    let opened = fs::read_dir(dir.as_str());
    if opened.is_err() {
        return;
    }
    let mut d = opened.unwrap();
    let base = dir.len();
    while let Some(Ok(e)) = d.next() {
        if e.name.starts_with(".") {
            continue;
        }
        let unit = e.name.ends_with(".c") || e.name.ends_with(".h") || e.name.ends_with(".o");
        dir.push_byte(b'/');
        dir.push_str(e.name);
        if !unit {
            if is_dir(dir.as_str()) {
                prune_dir(dir, keep);
                let _ = fs::rmdir(dir.as_str());
            }
        } else {
            let ds = dir.as_str();
            if !keep.contains(&ds) {
                let _ = fs::unlink(ds);
            }
        }
        dir.truncate(base);
    }
}

pub(package) fn write_super_rt(gen_dir: str, relaxed_acquire: bool) i32 {
    let mut path = build_out_path(gen_dir, "super_rt", ".h");
    let mut h = String::from_str("#ifndef SUPER_RT_H\n#define SUPER_RT_H\n");
    if relaxed_acquire {
        h.push_str("#define SC_RELAXED_ACQUIRE 1\n");
    }
    h.push_str(rth::super_rt_h());
    h.push_str("#endif\n");
    let hr = publish_file(&path, &h);
    if hr < 0 {
        unsafe stdio::perror(path.cstr());
        return -1;
    }
    return hr;
}

pub(package) fn ndk_llvm(out: &mut String) bool {
    let mut ndk = stdlib::get_env("ANDROID_NDK_HOME").unwrap_or(String::new());
    if ndk.len() == 0 {
        ndk = stdlib::get_env("ANDROID_NDK_ROOT").unwrap_or(String::new());
    }
    if ndk.len() == 0 {
        return false;
    }
    out.push_string(&ndk);
    out.push_str("/toolchains/llvm/prebuilt/");
    out.push_str(tgt::os(unsafe shim::sc_host_platform()).ndk_host);
    return true;
}

pub(package) fn wasi_sysroot(out: &mut String) bool {
    let sdkp = stdlib::get_env("WASI_SDK_PATH").unwrap_or(String::new());
    if sdkp.len() != 0 {
        out.push_string(&sdkp);
        out.push_str("/share/wasi-sysroot");
        return true;
    }
    let sr = stdlib::get_env("WASI_SYSROOT").unwrap_or(String::new());
    if sr.len() != 0 {
        out.push_string(&sr);
        return true;
    }
    let home = stdlib::get_env("HOME").unwrap_or(String::new());
    if home.len() != 0 {
        let cand = format("{}/wasi-sdk/share/wasi-sysroot", home.as_str());
        if is_dir(&cand) {
            out.push_string(&cand);
            return true;
        }
    }
    for cand in ["/opt/homebrew/share/wasi-sysroot", "/usr/local/share/wasi-sysroot", "/usr/share/wasi-sysroot"] {
        if is_dir(cand) {
            out.push_str(cand);
            return true;
        }
    }
    return false;
}

/// Append cross-target triple, macOS `-arch`, and enabled CPU feature flags to `cmd`.
/// Callers split on whitespace via `split_args`, so sysroot paths must contain no spaces.
pub(package) fn push_sdk_flags(cmd: &mut String, target: i32, arch: i32, features: cf::CpuFeatureSet) {
    push_triple(cmd, target, arch);
    let o = tgt::os(target);
    if o.darwin && o.sdk == tgt::SDK_NONE && arch != unsafe shim::sc_host_arch() {
        if let Some(t) = tgt::target_of(target, arch) {
            cmd.push_str(" -arch ");
            cmd.push_str(t.triple.slice(0, t.triple.find_byte(b'-') as usize));
        }
    }
    cf::push_c_flags(features, target, arch, cmd);
    if let Some(t) = tgt::target_of(target, arch) {
        let lse = cf::find("lse", arch);
        if t.outline_atomics && lse >= 0 && !cf::has(cf::close(features), lse as usize) {
            cmd.push_str(" -moutline-atomics");
        }
    }
}

/// Append the canonical C11 dialect, POSIX/XSI feature macros (`realpath`), `-funsigned-char`,
/// and target macro defines shared by emitted C builds and bindgen preprocessing.
pub(package) fn push_c_env(cmd: &mut String, target: i32) {
    cmd.push_str("-std=c11 -D_POSIX_C_SOURCE=200809L -D_XOPEN_SOURCE=700");
    cmd.push_str(tgt::os(target).c_std);
    cmd.push_str(" -funsigned-char");
    cmd.push_str(tgt::os(target).c_defines);
}

fn push_triple(cmd: &mut String, target: i32, arch: i32) {
    let sdk = tgt::os(target).sdk;
    let to = tgt::target_of(target, arch);
    if sdk == tgt::SDK_NONE || to.is_none() {
        return;
    }
    let t = to.unwrap();
    let rows: []ctd::Row = ctd::ROWS;
    let row = &rows[t.cenv as usize];
    if sdk != tgt::SDK_WASI {
        cmd.push_str(" -target ");
        cmd.push_str(t.triple);
        return;
    }
    let mut sr = String::new();
    if wasi_sysroot(&mut sr) {
        cmd.push_str(row.flags);
        cmd.push_str(" -target ");
        cmd.push_str(t.triple);
        cmd.push_str(" --sysroot=");
        cmd.push_string(&sr);
        return;
    }
    cmd.push_str(" -target wasm32 -nostdlib");
}
