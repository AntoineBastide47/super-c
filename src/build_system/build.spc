// `build.toml` build engine: compiles module closures into `<out-dir>/<profile>/raw` (preserving
// mtimes of unchanged files), links via `link::link`, and drives `command`, `clean`, `test`, and `bench`.
// Every child tool runs via direct argv (`process::spawn`) without a shell except `super-c command`,
// whose manifest lines are shell syntax by contract. Stamps and link records rename atomically.
import stdio;
import stdlib;
import target::table as tgt;
import time;
import driver_shim as shim;
import std::platform::clock;
import std::platform::cpu;
import std::platform::env;
import std::platform::fs;
import std::platform::process;
import driver::stats as bst;
import std::parallel::platform as platform;
import std::parallel::runtime as prt;
import module::loader as loader;
import ir::inline as inl;
import ir::interp as iri;
import driver::emit as *;
import driver::prelude_image as pimg;
import driver::ws_image as wsim;
import driver::util as *;
import build_system::manifest as mf;
import build_system::objcache as *;
import ast::ast as ast;
import ast::parser as par;
import ir::cpu_features as cf;
import link::link as lk;
import link::util as lu;
import build_system::ext as ext;
import utils::wasm_dts as wdts;

fn walk_files(dir: str, base_len: usize, out: &mut Vector<String>) {
    let names = list_dir(dir, false).unwrap_or(Vector::<String>::new());
    for i in 0..names.len() {
        let p = loader::join2(dir, names.at(i).as_str());
        if is_dir(&p) {
            walk_files(&p, base_len, out);
        } else {
            let full = p.as_str();
            out.push(String::from_str(full.slice(base_len + 1, full.len())));
        }
    }
}

fn walk_gen_files(dir: str, base_len: usize, out: &mut Vector<String>) {
    let names = list_dir(dir, false).unwrap_or(Vector::<String>::new());
    for i in 0..names.len() {
        let nm = names.at(i).as_str();
        let p = loader::join2(dir, nm);
        if !nm.ends_with(".c") && !nm.ends_with(".h") && !nm.ends_with(".o") && is_dir(&p) {
            walk_gen_files(&p, base_len, out);
        } else {
            let full = p.as_str();
            out.push(String::from_str(full.slice(base_len + 1, full.len())));
        }
    }
}

const fn contains(v: &Vector<String>, s: str) bool {
    for i in 0..v.len() {
        if v.at(i).as_str() == s {
            return true;
        }
    }
    return false;
}

// Cache retention thresholds (seconds / bytes) enforced by `sweep` and `super-c clean`.
const TREE_IDLE: i64 = 30 * 86400;
const OBJ_CACHE_MAX_BYTES: u64 = 512 * 1024 * 1024;
const SWEEP_EVERY: i64 = 30 * 60;

fn newest_mtime(dir: str) i64 {
    let mut best = file_mtime(dir);
    let names = list_dir(dir, false).unwrap_or(Vector::<String>::new());
    for i in 0..names.len() {
        let p = loader::join2(dir, names.at(i).as_str());
        let mt = file_mtime(&p);
        if mt > best {
            best = mt;
        }
    }
    return best;
}

/// Evict stale `.prelude`, `.prove`, `.obj`, and project build trees (`m` may be null for scripts).
/// Rate-limited to once per `SWEEP_EVERY` per cache dir via `.sweep` stamps unless `clean` is true.
pub(package) fn sweep(m: *const mf::Manifest, now: i64, clean: bool) {
    let pldir = prelude_dir();
    if pldir.len() != 0 && (clean || sweep_due(&pldir, now)) {
        pimg::sweep(&pldir, now);
    }
    let pdir = prove_dir();
    if pdir.len() != 0 && (clean || sweep_due(&pdir, now)) {
        sweep_proofs(&pdir, now);
    }
    let odir = obj_dir();
    if odir.len() != 0 && (clean || sweep_due(&odir, now)) {
        sweep_objs_inner(&odir, now, OBJ_CACHE_MAX_BYTES, clean);
    }
    let pddir = play_doc_dir();
    if pddir.len() != 0 && is_dir(&pddir) && (clean || sweep_due(&pddir, now)) {
        let names = list_dir(&pddir, false).unwrap_or(Vector::<String>::new());
        for i in 0..names.len() {
            let p = loader::join2(&pddir, names.at(i).as_str());
            if clean || now - file_mtime(&p) >= TREE_IDLE {
                let _ = fs::remove_all(&p);
            }
        }
    }
    if m != null && (clean || sweep_due(unsafe (*m).out_dir.as_str(), now)) {
        sweep_project(unsafe &*m, now);
    }
}

fn sweep_due(dir: str, now: i64) bool {
    let stamp = loader::join2(dir, ".sweep");
    let last = file_mtime(&stamp);
    if last != 0 && now - last < SWEEP_EVERY {
        return false;
    }
    mkdir_p(dir);
    let mut body = String::new();
    body.push_i64(now);
    return write_file_atomic(&stamp, &body);
}

fn sweep_proofs(dir: str, now: i64) {
    let names = list_dir(dir, false).unwrap_or(Vector::<String>::new());
    for i in 0..names.len() {
        let n = names.at(i).as_str();
        let p = loader::join2(dir, n);
        let idle = if n.ends_with(".tmp") {
            TMP_IDLE
        } else {
            TREE_IDLE
        };
        if now - file_mtime(&p) >= idle {
            let _ = fs::unlink(&p);
        }
    }
}

pub(package) fn sweep_objs_cap(dir: str, now: i64, max_bytes: u64) {
    sweep_objs_inner(dir, now, max_bytes, false);
}

fn sweep_objs_inner(dir: str, now: i64, max_bytes: u64, clean: bool) {
    let names = list_dir(dir, false).unwrap_or(Vector::<String>::new());
    let mut cg_pref = String::new();
    let cgid = codegen_id();
    if cgid != 0 {
        hex64(cgid, &mut cg_pref);
        cg_pref.push_byte(b'_');
    }
    let mut live_idx = Vector::<usize>::new();
    let mut live_sz = Vector::<u64>::new();
    let mut order = Vector::<u128>::new();
    let mut total: u64 = 0;
    for i in 0..names.len() {
        let n = names.at(i).as_str();
        if n == ".sweep" {
            continue;
        }
        let p = loader::join2(dir, n);
        let st = fs::stat(&p);
        if st.is_err() {
            continue;
        }
        let meta = st.unwrap();
        let mt = meta.modified_ns / 1_000_000_000;
        let is_tmp = n.ends_with(".tmp");
        let stale_o = !is_tmp && n.ends_with(".o") && cg_pref.len() == 17 && !n.starts_with(&cg_pref);
        if is_tmp && now - mt >= TMP_IDLE || stale_o && (clean || now - mt >= TMP_IDLE) || !is_tmp && !stale_o && now - mt >= TREE_IDLE {
            let _ = fs::unlink(&p);
            continue;
        }
        let k = live_idx.len();
        live_idx.push(i);
        live_sz.push(meta.size);
        let mt_u = if mt > 0 {
            mt as u64 & 0x7FFF_FFFF_FFFF_FFFFu64
        } else {
            0u64
        };
        let keep_bit: u128 = if stale_o {
            0u128
        } else {
            1u128 << 127
        };
        order.push(keep_bit | mt_u as u128 << 64 | k as u64);
        total = total.saturating_add(meta.size);
    }
    if total <= max_bytes {
        return;
    }
    order.sort();
    for j in 0..order.len() {
        if total <= max_bytes {
            break;
        }
        let k = (order[j] & 0xFFFF_FFFF_FFFF_FFFF) as usize;
        let n = names.at(live_idx[k]).as_str();
        let p = loader::join2(dir, n);
        let _ = fs::unlink(&p);
        total = total.saturating_sub(live_sz[k]);
    }
}

pub(package) fn sweep_project(m: &mf::Manifest, now: i64) {
    let out = m.out_dir.as_str();
    let names = list_dir(out, false).unwrap_or(Vector::<String>::new());
    for i in 0..names.len() {
        let p = loader::join2(out, names.at(i).as_str());
        if names.at(i).as_str() != ".sweep" && now - newest_mtime(&p) >= TREE_IDLE {
            rm_unlocked(&p);
        }
    }
    let trees = root_trees(m);
    for i in 0..trees.len() {
        let raw = loader::join2(trees.at(i).as_str(), "raw");
        if now - newest_mtime(&raw) >= TREE_IDLE {
            rm_root_tree(trees.at(i).as_str());
        }
    }
}

fn rm_unlocked(p: str) {
    let mut locks = Vector::<String>::new();
    locks.push(loader::join2(p, ".lock"));
    let subs = list_dir(p, false).unwrap_or(Vector::<String>::new());
    for i in 0..subs.len() {
        locks.push(loader::join2(loader::join2(p, subs.at(i).as_str()).as_str(), ".lock"));
    }
    let mut busy = false;
    {
        let mut held = Vector::<Lock>::new();
        for i in 0..locks.len() {
            let lp = locks.at(i).as_str();
            if !busy && file_mtime(lp) != 0 {
                let h = lock_file(lp, 0);
                busy = !h.held();
                held.push(h);
            }
        }
        if !busy {
            let _ = fs::remove_all(p);
        }
    }
    if !busy {
        let _ = fs::remove_all(p);
    }
}

fn root_trees(m: &mf::Manifest) Vector<String> {
    let mut out = Vector::<String>::new();
    let b = loader::join2(loader::dirname_of(&m.root), "build");
    let rb = loader::real_path_of(&b);
    if rb.len() != 0 && rb.as_str() == loader::real_path_of(&m.out_dir).as_str() {
        return out;
    }
    let names = list_dir(&b, false).unwrap_or(Vector::<String>::new());
    for i in 0..names.len() {
        let pd = loader::join2(&b, names.at(i).as_str());
        let rt = loader::join2(&pd, "raw/__sc_manifest");
        if file_mtime(&rt) != 0 {
            out.push(pd);
        }
    }
    return out;
}

fn rm_root_tree(pd: str) {
    let lp = loader::join2(pd, ".lock");
    {
        let h = lock_file(&lp, 0);
        if !h.held() {
            return;
        }
        let _ = fs::remove_all(loader::join2(pd, "raw").as_str());
        let _ = fs::remove_all(loader::join2(pd, "obj").as_str());
        let _ = fs::unlink(&lp);
    }
    let _ = fs::unlink(&lp);
    let _ = fs::rmdir(pd);
    let _ = fs::rmdir(loader::dirname_of(pd));
}

fn file_eq(a: str, want: str) bool {
    let f = stdio::fopen(a, "rb");
    if f == null {
        return false;
    }
    let mut buf = Array::<u8, 16384>::new();
    let mut off: usize = 0;
    let mut same = true;
    loop {
        let n = unsafe stdio::fread(&mut buf[0], 1, 16384, f);
        if n == 0 {
            break;
        }
        if off + n > want.len() || unsafe str::from_raw(&buf[0], n) != want.slice(off, off + n) {
            same = false;
            break;
        }
        off += n;
    }
    if unsafe stdio::ferror(f) != 0 {
        same = false;
    }
    unsafe stdio::fclose(f);
    return same && off == want.len();
}

fn render_cmd(args: &Vector<String>) String {
    let mut out = String::new();
    for i in 0..args.len() {
        if i != 0 {
            out.push_byte(b' ');
        }
        let a = args.at(i).as_str();
        let mut plain = a.len() != 0;
        for k in 0..a.len() {
            if a[k] == b' ' || a[k] == b'\t' || a[k] == b'"' {
                plain = false;
            }
        }
        if plain {
            out.push_str(a);
        } else {
            out.push_byte(b'"');
            out.push_str(a);
            out.push_byte(b'"');
        }
    }
    return out;
}

pub(package) fn profile_names(m: &mf::Manifest) Vector<String> {
    let mut out = Vector::<String>::new();
    for i in 0..m.profiles.len() {
        out.push(String::from_str(m.profiles.at(i).name));
    }
    return out;
}

pub(package) const fn apply_profile(m: &mf::Manifest, name: str, p: &mut loader::Package) {
    let pi = m.profile_index(name);
    if pi < 0 {
        return;
    }
    let prof = m.profiles.at(pi as usize);
    p.opt = prof.opt;
    p.debug_info = prof.debug;
    p.cg_on = prof.cg_on;
    p.cg_off = prof.cg_off;
    p.build_cfg = pick(prof.arith_wraps(), 1u32 << (ast::BC_OVERFLOW_CHECKS - ast::BC_LOCKDEP) as u32, 0u32) | pick(
        prof.lockdep,
        1u32,
        0u32,
    );
}

pub(package) const fn apply_flags(opt: i32, on: u64, off: u64, p: &mut loader::Package) {
    if opt != mf::OPT_NONE {
        p.opt = opt;
    }
    p.cg_on = on;
    p.cg_off = off;
}

pub(package) fn profile_strip(name: str) bool {
    let m = mf::builtins_only();
    let pi = m.profile_index(name);
    return pi >= 0 && m.profiles.at(pi as usize).strip;
}

const fn field_of(s: str, sep: u8, idx: usize) str {
    let mut a: usize = 0;
    let mut k: usize = 0;
    for i in 0..s.len() {
        if s[i] == sep {
            if k == idx {
                return s.slice(a, i);
            }
            k += 1;
            a = i + 1;
        }
    }
    if k == idx {
        return s.slice(a, s.len());
    }
    return s.slice(0, 0);
}

extend Lock {
    pub(package) const fn held(self: &Lock) bool {
        return switch self {
            Held(_) => true,
            _ => false,
        };
    }
    pub(package) const fn busy(self: &Lock) bool {
        return switch self {
            Busy => true,
            _ => false,
        };
    }
}

pub(package) fn lib_file(name: str, shared: bool, target: i32) String {
    let mut s = String::new();
    let o = tgt::os(target);
    if shared {
        s.push_str(o.shared_prefix);
        s.push_str(name);
        s.push_str(o.shared_suffix);
        return s;
    }
    s.push_str("lib");
    s.push_str(name);
    s.push_str(".a");
    return s;
}

pub(package) fn exe_name(base: str, target: i32) String {
    let mut s = String::from_str(base);
    let sfx = tgt::os(target).exe_suffix;
    if !base.ends_with(sfx) {
        s.push_str(sfx);
    }
    return s;
}

fn profile_bin(m: &mf::Manifest, prof_name: str, target: i32) String {
    let dir = loader::join2(&m.out_dir, prof_name);
    let leaf = exe_name(loader::basename_of(&m.bin), target);
    return loader::join2(&dir, &leaf);
}

fn install_bin(from: str, to: str) i32 {
    let cur = loader::read_file(from);
    if cur.is_none() {
        eprintln("build: cannot read '{}'", from);
        return 1;
    }
    let body = cur.unwrap();
    if file_eq(to, &body) {
        return 0;
    }
    let mut tmp = String::from_str(to);
    tmp.push_str(".tmp");
    if !write_file(&tmp, &body) {
        let _ = fs::unlink(&tmp);
        eprintln("build: cannot write '{}'", tmp.as_str());
        return 1;
    }
    let _ = fs::set_permissions(&tmp, 0o755);
    if fs::rename(&tmp, to).is_err() {
        eprintln("build: cannot replace '{}'", to);
        return 1;
    }
    return 0;
}

pub(package) const fn resolve_profile<'a>(m: &'a mf::Manifest<'a>, cli: str<'a>) str<'a> {
    if cli.len() != 0 {
        return cli;
    }
    return m.default_profile.as_str();
}

const STAMP_HEAD: str<'static> = "sc-emit-stamp v5";

const fn stamp_field(line: str, idx: usize) str {
    return field_of(line, b'\t', idx);
}

const fn stamp_u64(line: str, idx: usize) u64 {
    return stamp_field(line, idx).parse_u64().unwrap_or(0);
}

// Cached project-stamp baseline capturing wall-clock start and `std` tree modification/hash fingerprint.
struct StampLoad {
    pub(package) t0: i64,
    pub(package) std_mt: i64,
    pub(package) std_h: u64,
}

fn stamp_load(std_dir: str) StampLoad {
    let mut sl = StampLoad { t0: ticks_ms(), std_mt: 0, std_h: 0 };
    if std_dir.len() != 0 {
        sl.std_mt = file_mtime(std_dir);
        sl.std_h = stamp_dir_hash(std_dir);
    }
    return sl;
}

fn stamp_lag(t0: i64) u64 {
    return ((ticks_ms() - t0 + 999) / 1000) as u64;
}

fn stamp_exe_line(out: &mut String, cid: u64, lag: u64) {
    out.push_str("exe\t");
    out.push_u64(cid);
    out.push_str("\t");
    out.push_u64(lag);
    out.push_str("\n");
}

fn stamp_line(out: &mut String, kind: str, mt: u64, h: u64, path: str) {
    out.push_str(kind);
    out.push_u64(mt);
    out.push_str("\t");
    out.push_u64(h);
    out.push_str("\t");
    out.push_str(path);
    out.push_str("\n");
}

fn stamp_tok_line(out: &mut String, mt: u64, h: u64, lt: u64, path: str) {
    out.push_str("in_t\t");
    out.push_u64(mt);
    out.push_str("\t");
    out.push_u64(h);
    out.push_str("\t");
    out.push_u64(lt);
    out.push_str("\t");
    out.push_str(path);
    out.push_str("\n");
}

fn stamp_dir_hash(dir: str) u64 {
    let opened = fs::read_dir(dir);
    if opened.is_err() {
        return 0;
    }
    let mut d = opened.unwrap();
    let mut h: u64 = 0;
    while let Some(Ok(e)) = d.next() {
        if e.name.ends_with(".spc") {
            h = h.wrapping_add(fnv(e.name));
        }
    }
    return h;
}

fn stamp_push_dir(out: &mut String, dir: str, h: u64) bool {
    let mt = file_mtime(dir);
    if stamp_dir_hash(dir) != h {
        return false;
    }
    stamp_line(out, "dir\t", mt as u64, h, dir);
    return true;
}

pub(package) const fn profile_codegen(m: &mf::Manifest, name: str) (i32, u64) {
    let pi = m.profile_index(name);
    if pi < 0 {
        return (mf::OPT_NONE, 0u64);
    }
    let prof = m.profiles.at(pi as usize);
    return (prof.opt, mf::cg_effective(prof.opt, prof.cg_on, prof.cg_off));
}

fn stamp_opt_line(
    out: &mut String,
    target: i32,
    arch: i32,
    feats: cf::CpuFeatureSet,
    width: u32,
    disp: str,
    bootstrap: bool,
    lint: bool,
    deny_warnings: bool,
    ccount: u64,
    root_dir: str,
    std_dir: str,
    cg: (i32, u64),
    ntc: &Vector<String>,
    fcap: &Vector<String>,
) {
    out.push_str("opt\t");
    out.push_u64(target as u64);
    out.push_str("\t");
    out.push_u64(arch as u64 & 0xFF);
    out.format_into("\t{}.{}.{}.{}\t", feats.w[0], feats.w[1], width, disp);
    out.push_u64(bootstrap as u64);
    out.push_str("\t");
    out.push_u64(lint as u64 | deny_warnings as u64 << 1);
    out.push_str("\t");
    out.push_u64(ccount);
    out.push_str("\t");
    out.push_str(root_dir);
    out.push_str("\t");
    out.push_str(std_dir);
    out.push_str("\t");
    for i in 0..inl::EMIT_MODE_ENV_N {
        stamp_push_env(out, inl::emit_mode_env(i));
    }
    stamp_push_env(out, "SC_UNITY_MAX");
    out.format_into("\tO{} {}", cg.0, cg.1);
    out.format_into("\text {}", ext::id());
    if ntc.len() != 0 {
        out.push_str("\tntc");
        for i in 0..ntc.len() {
            out.push_byte(b',');
            out.push_str(ntc.at(i).as_str());
        }
    }
    if fcap.len() != 0 {
        out.push_str("\tfcap");
        for i in 0..fcap.len() {
            out.push_byte(b';');
            out.push_str(fcap.at(i).as_str());
        }
    }
    out.push_byte(b'\n');
}

fn stamp_push_env(out: &mut String, name: str) {
    let v = stdlib::get_env(name);
    out.push_str(";");
    if v.is_some() {
        let vs = v.unwrap();
        out.push_string(&vs);
    }
}

fn stamp_write(
    path: str,
    p: &loader::Package,
    m: &mf::Manifest,
    prof_name: str,
    std_dir: str,
    root_dir: str,
    target: i32,
    bootstrap: bool,
    lint: bool,
    deny_warnings: bool,
    ccount: u64,
    cid: u64,
    sl: &StampLoad,
) {
    if cid == 0 {
        return;
    }
    let mut out = String::from_str(STAMP_HEAD);
    out.push_str("\n");
    stamp_exe_line(&mut out, cid, stamp_lag(sl.t0));
    stamp_opt_line(
        &mut out,
        target,
        m.arch,
        p.features,
        p.simd_width,
        &p.simd_dispatch,
        bootstrap,
        lint,
        deny_warnings,
        ccount,
        root_dir,
        std_dir,
        profile_codegen(m, prof_name),
        &m.no_trusted_code,
        &m.forbid_capabilities,
    );
    if m.src_id != 0 {
        stamp_line(&mut out, "in\t", m.mtime as u64, m.src_id, "build.toml");
    }
    for i in 0..p.modules.len() {
        let md = p.modules.at(i);
        if md.file.len() != 0 && !md.implicit_index {
            if md.loc_tok_id != 0 && md.path.as_str() != "__std::tuple" && md.path.as_str() != "__std::target" {
                stamp_tok_line(&mut out, md.mtime as u64, md.src_id, md.loc_tok_id, &md.file);
            } else {
                stamp_line(&mut out, "in\t", md.mtime as u64, md.src_id, &md.file);
            }
        }
    }
    for i in 0..p.header_files.len() {
        let hp = p.header_files.at(i).as_str();
        let h = file_id(hp);
        if h == 0 {
            return;
        }
        stamp_line(&mut out, "in\t", file_mtime(hp) as u64, h, hp);
    }
    let dc = &p.dir_cache;
    for i in 0..dc.dirs.len() {
        let mut h: u64 = 0;
        if dc.state[i] == loader::DIR_LISTED {
            let ents = dc.entries.at(i);
            for k in 0..ents.len() {
                if ents.at(k).as_str().ends_with(".spc") {
                    h = h.wrapping_add(fnv(ents.at(k).as_str()));
                }
            }
        }
        if !stamp_push_dir(&mut out, dc.dirs.at(i).as_str(), h) {
            return;
        }
    }
    if std_dir.len() != 0 {
        stamp_line(&mut out, "dir\t", sl.std_mt as u64, sl.std_h, std_dir);
    }
    out.push_str("end\n");
    let _ = write_file_atomic(path, &out);
}

// Validate the on-disk transpile stamp at `path` against compiler identity `cid`, target/codegen
// flags, `std_dir`, and every recorded source file's mtime/hash; populates `rels` and rewrites
// refreshed mtimes when content hashes still match. Returns true when transpilation can be skipped.
fn stamp_fresh(
    path: str,
    root_dir: str,
    std_dir: str,
    cg: (i32, u64),
    target: i32,
    arch: i32,
    feats: cf::CpuFeatureSet,
    width: u32,
    disp: str,
    bootstrap: bool,
    lint: bool,
    deny_warnings: bool,
    gen: str,
    cid: u64,
    ntc: &Vector<String>,
    fcap: &Vector<String>,
    rels: &mut Vector<String>,
) bool {
    if cid == 0 {
        return false;
    }
    let t0 = ticks_ms();
    let body0 = loader::read_file(path);
    if body0.is_none() {
        return false;
    }
    let body = body0.unwrap();
    let s = body.as_str();
    let mut recent = file_mtime(path) - 2;
    let mut fresh = true;
    let mut drift = false;
    let mut saw_end = false;
    let mut ccount: u64 = 0xFFFFFFFFFFFFFFFFu64;
    let mut rewritten = String::new();
    let mut a: usize = 0;
    let mut lno: usize = 0;
    for i2 in 0..s.len() + 1 {
        if i2 != s.len() && s[i2] != b'\n' {
            continue;
        }
        let line = s.slice(a, i2);
        a = i2 + 1;
        if line.len() == 0 {
            continue;
        }
        lno += 1;
        if lno == 1 {
            if line != STAMP_HEAD {
                return false;
            }
            continue;
        }
        let kind = stamp_field(line, 0);
        if lno == 2 {
            if kind != "exe" || stamp_u64(line, 1) != cid {
                return false;
            }
            recent -= stamp_u64(line, 2) as i64;
        } else if kind == "opt" {
            ccount = stamp_u64(line, 6);
            let mut want = String::new();
            stamp_opt_line(
                &mut want,
                target,
                arch,
                feats,
                width,
                disp,
                bootstrap,
                lint,
                deny_warnings,
                ccount,
                root_dir,
                std_dir,
                cg,
                ntc,
                fcap,
            );
            if want.as_str().slice(0, want.len() - 1) != line {
                return false;
            }
            rewritten.push_string(&want);
        } else if kind == "in" {
            let mt0 = stamp_u64(line, 1) as i64;
            let fp = stamp_field(line, 3);
            let mt = file_mtime(fp);
            if mt == 0 {
                return false;
            }
            if mt == mt0 && mt0 < recent {
                rewritten.push_str(line);
                rewritten.push_str("\n");
                continue;
            }
            let h = file_id(fp);
            if h == 0 {
                return false;
            }
            if h != stamp_u64(line, 2) {
                fresh = false;
                break;
            }
            if mt != mt0 {
                drift = true;
            }
            stamp_line(&mut rewritten, "in\t", mt as u64, h, fp);
        } else if kind == "in_t" {
            let mt0 = stamp_u64(line, 1) as i64;
            let h0 = stamp_u64(line, 2);
            let lt0 = stamp_u64(line, 3);
            let fp = stamp_field(line, 4);
            let mt = file_mtime(fp);
            if mt == 0 {
                return false;
            }
            if mt == mt0 && mt0 < recent {
                rewritten.push_str(line);
                rewritten.push_str("\n");
                continue;
            }
            let mut h = file_id(fp);
            if h == 0 {
                return false;
            }
            if h != h0 {
                if lt0 == 0 {
                    fresh = false;
                    break;
                }
                let lt = loader::file_loc_tok_id(fp, &mut h);
                if h == 0 || lt != lt0 {
                    fresh = false;
                    break;
                }
                drift = true;
            } else if mt != mt0 {
                drift = true;
            }
            stamp_tok_line(&mut rewritten, mt as u64, h, lt0, fp);
        } else if kind == "dir" {
            let mt0 = stamp_u64(line, 1) as i64;
            let dp = stamp_field(line, 3);
            let mt = file_mtime(dp);
            if mt == mt0 && mt0 < recent {
                rewritten.push_str(line);
                rewritten.push_str("\n");
                continue;
            }
            let h = stamp_dir_hash(dp);
            if h != stamp_u64(line, 2) {
                fresh = false;
                break;
            }
            if mt != mt0 {
                drift = true;
            }
            stamp_line(&mut rewritten, "dir\t", mt as u64, h, dp);
        } else if kind == "end" {
            saw_end = true;
            rewritten.push_str("end\n");
        } else {
            return false;
        }
    }
    if !fresh || !saw_end || ccount == 0 {
        return false;
    }
    walk_gen_files(gen, gen.len(), rels);
    let mut nc: u64 = 0;
    for i in 0..rels.len() {
        nc += (rels.at(i).as_str().ends_with(".c") || rels.at(i).as_str().ends_with(".o")) as u64;
    }
    if nc != ccount {
        return false;
    }
    if drift {
        let mut out = String::from_str(STAMP_HEAD);
        out.push_str("\n");
        stamp_exe_line(&mut out, cid, stamp_lag(t0));
        out.push_string(&rewritten);
        let _ = write_file_atomic(path, &out);
    }
    return true;
}

/// Borrowed per-invocation build configuration forwarded from CLI flags into the build-system engine.
pub(package) struct BuildCtx<'a> {
    pub(package) jobs: u32,
    pub(package) std_dir: str<'a>,
    pub(package) ce_steps: u32,
    pub(package) ce_mem: u64,
    pub(package) target: i32,
    pub(package) bootstrap_tags: bool,
    pub(package) lint: bool,
    pub(package) deny_warnings: bool,
    pub(package) transpiler: str<'a>,
    pub(package) target_features: str<'a>,
    pub(package) simd_width: u32,
    pub(package) simd_dispatch: str<'a>,
    pub(package) sysroot: str<'a>,
    pub(package) opt_report: str<'a>,
    pub(package) layout_report: str<'a>,
    pub(package) emit_dts: str<'a>,
}

pub(package) const fn simd_width(m: &mf::Manifest, cx: &BuildCtx) u32 {
    return pick(cx.simd_width != 0, cx.simd_width, pick(m.simd_width != 0, m.simd_width, 256));
}

pub(package) const fn simd_dispatch<'a>(m: &'a mf::Manifest, cx: &BuildCtx<'a>) str<'a> {
    return if cx.simd_dispatch.len() != 0 {
        cx.simd_dispatch
    } else {
        m.simd_dispatch.as_str()
    };
}

pub(package) const fn dispatch_for<'a>(m: &mf::Manifest, prof: str, spec: str<'a>) str<'a> {
    let pi = m.profile_index(prof);
    let slow = prof.len() == 0 || pi >= 0 && m.profiles.at(pi as usize).opt >= 0 && m.profiles.at(pi as usize).opt <= 1;
    if spec.len() == 0 && slow {
        return "off";
    }
    return spec;
}

pub(package) fn check_features(m: &mf::Manifest, cli: str) bool {
    let mut s = tgt::baseline(m.target, m.arch);
    let mut err = String::new();
    let mut ok = cf::level(&m.target_cpu, m.arch, false, &mut s, &mut err);
    for i in 0..m.target_features.len() {
        ok = ok && cf::apply(m.target_features.at(i).as_str(), m.target, m.arch, false, &mut s, &mut err);
    }
    for k in 0..m.profiles.len() {
        let tf = &m.profiles.at(k).target_features;
        for i in 0..tf.len() {
            ok = ok && cf::apply(tf.at(i).as_str(), m.target, m.arch, false, &mut s, &mut err);
        }
    }
    ok = ok && cf::apply(cli, m.target, m.arch, true, &mut s, &mut err);
    if !ok {
        eprintln("error: {}", err.as_str());
    }
    return ok;
}

pub(package) fn features_for(m: &mf::Manifest, prof_name: str, cli: str) cf::CpuFeatureSet {
    let mut s = tgt::baseline(m.target, m.arch);
    let mut err = String::new();
    let _ = cf::level(&m.target_cpu, m.arch, false, &mut s, &mut err);
    let pi = m.profile_index(prof_name);
    let tf = if pi >= 0 && m.profiles.at(pi as usize).has_features {
        &m.profiles.at(pi as usize).target_features
    } else {
        &m.target_features
    };
    for i in 0..tf.len() {
        let _ = cf::apply(tf.at(i).as_str(), m.target, m.arch, false, &mut s, &mut err);
    }
    let _ = cf::apply(cli, m.target, m.arch, true, &mut s, &mut err);
    return cf::close(s);
}

fn emit_closure(
    m: &mf::Manifest,
    prof_name: str,
    root: str,
    root_dir: str,
    alt: str,
    srcgen: str,
    jobs: u32,
    cx: &BuildCtx,
    topts: *const TestOpts,
    sink: *mut EmitSink,
    stamp: str,
    cid: u64,
) i32 {
    let sl = if cid != 0 {
        stamp_load(cx.std_dir)
    } else {
        StampLoad { t0: 0, std_mt: 0, std_h: 0 }
    };
    loader::set_load_jobs(jobs);
    let tl0 = ticks_ms();
    let mut p = loader::package_new(root_dir, alt, cx.std_dir);
    p.arch = m.arch;
    p.features = features_for(m, prof_name, cx.target_features);
    p.simd_width = simd_width(m, cx);
    p.simd_dispatch = String::from_str(dispatch_for(m, prof_name, simd_dispatch(m, cx)));
    apply_profile(m, prof_name, &mut p);
    p.sysroot = String::from_str(cx.sysroot);
    p.pic = m.lib_shared && tgt::obj_of(cx.target).pic;
    p.test_build = topts != null && unsafe (*topts).enabled;
    p.profile = String::from_str(prof_name);
    p.profiles = profile_names(m);
    p.bootstrap = cx.bootstrap_tags;
    p.std_internals = m.std_internals;
    p.prove_steps = m.prove_steps;
    p.lib_build = m.lib_name.len() != 0 && root == m.lib_root.as_str();
    p.lib_exports_c = p.lib_build && m.lib_exports_c;
    p.opt_report = String::from_str(cx.opt_report);
    p.layout_report = String::from_str(cx.layout_report);
    p.dts_out = String::from_str(cx.emit_dts);
    for k in 0..m.no_trusted_code.len() {
        p.no_trusted_code.push(m.no_trusted_code.at(k).clone());
    }
    for k in 0..m.forbid_capabilities.len() {
        p.forbid_capabilities.push(m.forbid_capabilities.at(k).clone());
    }
    p.prove_dir = prove_dir();
    p.obj_dir = obj_dir();
    p.gen_root = String::from_str(srcgen);
    for i in 0..m.shards.len() {
        p.shard_rules.push(
            loader::ShardRule {
                module: m.shards.at(i).module.clone(),
                tus: m.shards.at(i).tus,
                insts: m.shards.at(i).insts,
            },
        );
    }
    p.jobs = jobs;
    let so_env = stdlib::get_env("SC_LIR_OPT");
    let eff_lir_opt = if so_env.is_some() {
        so_env.unwrap().as_str() == "1"
    } else {
        p.opt > 0
    };
    let ws_on = sink != null && !p.test_build && cid != 0 && !p.lib_exports_c && p.opt_report.len() == 0 && p.layout_report.len() == 0 && p.dts_out.len() == 0 && ext::hooks() == null && !eff_lir_opt && stdlib::getenv(
        "SC_NO_CACHE",
    ) == null && stdlib::getenv("SC_NO_TU_CACHE") == null && stdlib::getenv("SC_NO_EMIT_CACHE") == null && stdlib::getenv(
        "SC_LIR_EVAL",
    ) == null && stdlib::getenv("SC_BC_VALIDATE") == null && stdlib::getenv("SC_FACTS_CHECK") == null;
    if ws_on {
        let fast_rc = try_fast_package(&mut p, cx.std_dir, root, cx.target, cx.lint, cx.ce_steps, cx.ce_mem, sink);
        if fast_rc >= 0 {
            loader::set_load_jobs(1);
            if fast_rc != 0 {
                return fast_rc;
            }
            let mut rc = 0;
            if p.lib_build && !write_exports(&p, srcgen) {
                rc = 1;
            }
            if rc == 0 && cid != 0 {
                stamp_write(
                    stamp,
                    &p,
                    m,
                    prof_name,
                    cx.std_dir,
                    root_dir,
                    cx.target,
                    cx.bootstrap_tags,
                    cx.lint,
                    cx.deny_warnings,
                    p.unit_files,
                    cid,
                    &sl,
                );
            }
            bst::mark(bst::B_PUBLISH);
            return rc;
        }
    }
    let mut ws_cfg = WsSaveCfg {
        key: 0,
        nonce: 0,
        taken: 0,
        std_dir: String::from_str(cx.std_dir),
        std_id: 0,
        bt_mt: m.mtime,
        bt_id: m.src_id,
        prove_blob: String::new(),
    };
    if ws_on {
        p.cg = mf::cg_effective(p.opt, p.cg_on, p.cg_off);
        p.ce_steps = cx.ce_steps;
        p.ce_mem = cx.ce_mem;
        ws_cfg.key = wsim::ws_key(&p, cx.std_dir, root, cx.target, cx.lint);
        ws_cfg.taken = clock::wall_ns();
        ws_cfg.nonce = skey_mix(ws_cfg.key, ws_cfg.taken as u64) | 1;
        ws_cfg.std_id = if cx.std_dir.len() != 0 {
            pimg::dir_id(cx.std_dir)
        } else {
            0
        };
    }
    let pkg = (&mut p) as *mut loader::Package;
    let mut cirv = iri::interp_master(pkg, cx.ce_steps, cx.ce_mem);
    let cdir = prelude_dir();
    if prelude_stage(&mut p, &mut cirv, cx.std_dir, root, cx.target, jobs, &cdir) {
        p.std_internals = m.std_internals;
        p.prove_steps = m.prove_steps;
        p.lib_build = m.lib_name.len() != 0 && root == m.lib_root.as_str();
        p.lib_exports_c = p.lib_build && m.lib_exports_c;
        p.load_user(root, cx.std_dir, cx.target);
    }
    p.opt_report = String::from_str(cx.opt_report);
    p.layout_report = String::from_str(cx.layout_report);
    p.dts_out = String::from_str(cx.emit_dts);
    p.no_trusted_code.clear();
    for k in 0..m.no_trusted_code.len() {
        p.no_trusted_code.push(m.no_trusted_code.at(k).clone());
    }
    p.forbid_capabilities.clear();
    for k in 0..m.forbid_capabilities.len() {
        p.forbid_capabilities.push(m.forbid_capabilities.at(k).clone());
    }
    p.prove_dir = prove_dir();
    p.obj_dir = obj_dir();
    bst::mark(bst::B_LOAD);
    if stdlib::getenv("SC_CEMIT_STATS") != null {
        eprintln("phase load: {} ms", ticks_ms() - tl0);
    }
    loader::set_load_jobs(1);
    if !p.ok {
        if jobs != 1 {
            prt::shutdown();
        }
        return 1;
    }
    p.gen_root = String::from_str(srcgen);
    p.shard_rules.clear();
    for i in 0..m.shards.len() {
        p.shard_rules.push(
            loader::ShardRule {
                module: m.shards.at(i).module.clone(),
                tus: m.shards.at(i).tus,
                insts: m.shards.at(i).insts,
            },
        );
    }
    p.jobs = jobs;
    p.cir = &mut cirv;
    let mut rc = run_package_ws(
        &mut p,
        topts,
        "",
        cx.target,
        cx.lint,
        sink,
        if ws_on {
            &mut ws_cfg
        } else {
            null
        },
    );
    if rc == 0 && p.lib_build && !write_exports(&p, srcgen) {
        rc = 1;
    }
    if rc == 0 && cid != 0 {
        stamp_write(
            stamp,
            &p,
            m,
            prof_name,
            cx.std_dir,
            root_dir,
            cx.target,
            cx.bootstrap_tags,
            cx.lint,
            cx.deny_warnings,
            p.unit_files,
            cid,
            &sl,
        );
    }
    bst::mark(bst::B_PUBLISH);
    return rc;
}

fn write_exports(p: &loader::Package, gen: str) bool {
    let mut out = String::new();
    for m in 0..p.modules.len() {
        let md = &p.modules[m];
        if !md.has_ast || md.prelude || md.pkg == loader::PKG_STD || md.pkg == loader::PKG_FFI || md.path.as_str().starts_with(
            "std::",
        ) {
            continue;
        }
        let a = p.modules[m].ast.get_ref();
        let src = p.modules[m].source.as_str();
        for i in 0..a.attrs.len() {
            let at = a.attrs.at(i);
            if at.kind == AttrKind::ATTR_EXPORT as u8 && at.str_span.end > at.str_span.start {
                out.push_str(src.slice(at.str_span.start as usize, at.str_span.end as usize));
                out.push_byte(b'\n');
            }
        }
    }
    let path = loader::join2(gen, "__sc_exports");
    if !write_file(&path, &out) {
        eprintln("build: cannot write '{}'", path.as_str());
        return false;
    }
    return true;
}

fn export_flags(gen: str, pdir: str, target: i32, out: &mut Vector<String>) bool {
    let names = switch loader::read_file(loader::join2(gen, "__sc_exports").as_str()) {
        Some(t) => t,
        None => {
            eprintln("build: the library's export list is missing; build it again");
            return false;
        },
    };
    let exp = tgt::obj_of(target).export_list;
    let mut list = String::new();
    let path = loader::join2(
        pdir,
        if exp == tgt::EXP_MACHO {
            "exports.txt"
        } else if exp == tgt::EXP_COFF {
            "exports.def"
        } else {
            "exports.map"
        },
    );
    if exp == tgt::EXP_MACHO {
        for line in names.as_str().lines() {
            list.format_into("_{}\n", line);
        }
        out.push(format("-Wl,-exported_symbols_list,{}", path.as_str()));
    } else if exp == tgt::EXP_COFF {
        list.push_str("EXPORTS\n");
        for line in names.as_str().lines() {
            list.format_into("    {}\n", line);
        }
        out.push(path.clone());
    } else {
        list.push_str("{\n  global:\n");
        for line in names.as_str().lines() {
            list.format_into("    {};\n", line);
        }
        list.push_str("  local: *;\n};\n");
        out.push(format("-Wl,--version-script={}", path.as_str()));
    }
    if !write_file(&path, &list) {
        eprintln("build: cannot write '{}'", path.as_str());
        return false;
    }
    return true;
}

fn transpiler_id(cmd: str) u64 {
    let mut words = Vector::<String>::new();
    split_args(&mut words, cmd);
    let mut h = fnv_cont(FNV_BASIS, "transpiler");
    for i in 0..words.len() {
        let w = words.at(i).as_str();
        h = skey_mix(fnv_cont(h, w), w.len() as u64);
        let mut path = String::new();
        let mt = if i == 0 {
            which_path(w, &mut path)
        } else {
            path.push_str(w);
            file_mtime(&path)
        };
        if mt != 0 && !is_dir(&path) {
            h = skey_mix(h, file_id(&path));
        }
    }
    return h | (h == 0) as u64;
}

fn run_transpiler(m: &mf::Manifest, prof_name: str, root: str, sub: str, cx: &BuildCtx, cid: u64, c_tree: bool) i32 {
    let mut args = Vector::<String>::new();
    split_args(&mut args, cx.transpiler);
    push_arg(&mut args, root);
    args.push(format("--emit-sub={}", sub));
    if c_tree {
        push_arg(&mut args, "--emit-c");
    }
    let cwd = fs::realpath(".");
    if cwd.is_err() {
        eprintln("build: cannot resolve the working directory for the transpiler");
        return 1;
    }
    args.push(format("--manifest-dir={}", cwd.unwrap().as_str()));
    args.push(format("--out-dir={}", m.out_dir.as_str()));
    args.push(format("--profile={}", prof_name));
    let pi = m.profile_index(prof_name);
    if pi >= 0 {
        let prof = m.profiles.at(pi as usize);
        let mut fl = String::new();
        mf::cg_spell(prof.opt, prof.cg_on, prof.cg_off, &mut fl);
        split_args(&mut args, &fl);
    }
    args.push(format("--target={}", tgt::os(cx.target).name));
    args.push(format("--arch={}", tgt::isa(m.arch).name));
    if cx.target_features.len() != 0 {
        args.push(format("--target-feature={}", cx.target_features));
    }
    if simd_width(m, cx) == 512 {
        push_arg(&mut args, "--simd-width=512");
    }
    if simd_dispatch(m, cx).len() != 0 {
        args.push(format("--simd-dispatch={}", simd_dispatch(m, cx)));
    }
    if cx.bootstrap_tags {
        push_arg(&mut args, "--bootstrap-tags");
    }
    if !cx.lint {
        push_arg(&mut args, "--no-lint");
    }
    if cx.deny_warnings {
        push_arg(&mut args, "--deny-warnings");
    }
    if cx.ce_steps != 0 {
        args.push(format("--const-eval-steps={}", cx.ce_steps));
    }
    if cx.ce_mem != 0 {
        args.push(format("--const-eval-memory={}", cx.ce_mem));
    }
    if cid != 0 {
        args.push(format("--emit-id={}", cid));
    }
    if cx.sysroot.len() != 0 {
        args.push(format("--sysroot={}", cx.sysroot));
    }
    let rc = exec_args(&args, "");
    if rc != 0 {
        eprintln("build: transpiler failed (exit {}): {}", rc, render_cmd(&args).as_str());
        return 1;
    }
    return 0;
}

// Accumulated rewrite trace recording transpiled source transformations relative to `root_len`.
struct RewriteLog {
    pub(package) root_len: usize,
    pub(package) text: String,
}

fn log_rewritten(ctx: *mut void, path: str, _text: str, _kind: i32, changed: bool) {
    if changed {
        let l = unsafe &mut *(ctx as *mut RewriteLog);
        l.text.push_str(path.slice(l.root_len + 1, path.len()));
        l.text.push_byte(b'\n');
    }
}

pub(package) fn manifest_emit(m: &mf::Manifest, profile: str, root: str, sub: str, cx: &BuildCtx, id: u64, c: bool) i32 {
    let prof_name = resolve_profile(m, profile);
    if m.profile_index(prof_name) < 0 {
        eprintln("build: unknown profile '{}'", prof_name);
        return 1;
    }
    let pdir = loader::join2(&m.out_dir, sub);
    let srcgen = loader::join2(&pdir, "raw");
    let stamp = loader::join2(&pdir, ".emit_stamp.new");
    let cur = ext::Current {
        profile: String::from_str(prof_name),
        dir: pdir.clone(),
        os: cx.target,
        isa: m.arch,
        id: ext_id(m),
    };
    ext::begin(&cur);
    defer {
        ext::end();
    }
    let mut log = RewriteLog { root_len: srcgen.len(), text: String::new() };
    let mut sink = EmitSink { ctx: (&mut log) as *mut RewriteLog, notify: log_rewritten, objs: null };
    let rc = emit_closure(
        m,
        prof_name,
        root,
        loader::dirname_of(&m.root),
        "",
        &srcgen,
        build_jobs(m, cx),
        cx,
        null,
        if c {
            null
        } else {
            &mut sink
        },
        &stamp,
        id,
    );
    if rc == 0 {
        let _ = write_file_atomic(loader::join2(&pdir, ".emit_rewritten").as_str(), &log.text);
    }
    return rc;
}

fn build_jobs(m: &mf::Manifest, cx: &BuildCtx) u32 {
    if cx.jobs != 0 {
        return cx.jobs;
    }
    if m.jobs != 0 {
        return m.jobs;
    }
    return cpu_count();
}

/// Result of the transpilation/frontend step, reporting exit code `rc`, cache-skip flag, and emitted files.
pub(package) struct Transpiled {
    pub(package) rc: i32,
    pub(package) skipped: bool,
    pub(package) cid: u64,
    pub(package) gen_files: Vector<String>,
}

pub(package) fn transpile_step(
    m: &mf::Manifest,
    prof_name: str,
    root: str,
    root_dir: str,
    alt: str,
    sub: str,
    jobs: u32,
    cx: &BuildCtx,
    topts: *const TestOpts,
    sink: *mut EmitSink,
) Transpiled {
    let pdir = loader::join2(&m.out_dir, sub);
    let srcgen = loader::join2(&pdir, "raw");
    let stamp_path = loader::join2(&pdir, ".emit_stamp");
    let mut stamp_new = stamp_path.clone();
    stamp_new.push_str(".new");
    let cache_on = stdlib::getenv("SC_NO_EMIT_CACHE") == null && stdlib::getenv("SC_LIR_EVAL") == null && stdlib::getenv(
        "SC_OPT_CACHE_VERIFY",
    ) == null && cx.opt_report.len() == 0 && cx.layout_report.len() == 0 && cx.emit_dts.len() == 0;
    let external = cx.transpiler.len() != 0;
    let c_tree = sink == null && (topts == null || !unsafe (*topts).enabled);
    let cid = if !cache_on {
        0 as u64
    } else if external {
        transpiler_id(cx.transpiler) ^ c_tree as u64
    } else {
        let mut sel = String::from_str(pick(c_tree, "c|", "o|"));
        for v in ["SC_LIR_OPT", "SC_LIR_INLINE", "SC_LIR_PROMOTE"] {
            sel.format_into("{}|", stdlib::get_env(v).unwrap_or(String::from_str("-")).as_str());
        }
        compiler_id() ^ fnv_cont(FNV_BASIS, &sel)
    };
    let mut gen_files = Vector::<String>::new();
    let skipped = cache_on && stamp_fresh(
        &stamp_path,
        root_dir,
        cx.std_dir,
        profile_codegen(m, prof_name),
        cx.target,
        m.arch,
        features_for(m, prof_name, cx.target_features),
        simd_width(m, cx),
        dispatch_for(m, prof_name, simd_dispatch(m, cx)),
        cx.bootstrap_tags,
        cx.lint,
        cx.deny_warnings,
        &srcgen,
        cid,
        &m.no_trusted_code,
        &m.forbid_capabilities,
        &mut gen_files,
    );
    bst::mark(bst::B_STAMP);
    if skipped {
        return Transpiled { rc: 0, skipped: true, cid: cid, gen_files: gen_files };
    }
    let _ = fs::unlink(&stamp_path);
    let _ = fs::unlink(&stamp_new);
    if external {
        let rw = loader::join2(&pdir, ".emit_rewritten");
        let _ = fs::unlink(&rw);
    }
    let rc = if external {
        run_transpiler(m, prof_name, root, sub, cx, cid, c_tree)
    } else {
        emit_closure(m, prof_name, root, root_dir, alt, &srcgen, jobs, cx, topts, sink, &stamp_new, cid)
    };
    return Transpiled { rc: rc, skipped: false, cid: cid, gen_files: Vector::<String>::new() };
}

fn stamp_publish(m: &mf::Manifest, sub: str) {
    let stamp_path = loader::join2(loader::join2(&m.out_dir, sub).as_str(), ".emit_stamp");
    let mut stamp_new = stamp_path.clone();
    stamp_new.push_str(".new");
    let _ = fs::rename(&stamp_new, &stamp_path);
}

pub(package) fn manifest_emit_c(m: &mf::Manifest, profile: str, cx: &BuildCtx) i32 {
    let prof_name = resolve_profile(m, profile);
    if m.profile_index(prof_name) < 0 {
        eprintln("build: unknown profile '{}'", prof_name);
        return 1;
    }
    let pdir = loader::join2(&m.out_dir, prof_name);
    let lk = tree_lock(&pdir);
    if !lk.held() {
        return 1;
    }
    let root = m.root.as_str();
    let tr = transpile_step(
        m,
        prof_name,
        root,
        loader::dirname_of(root),
        "",
        prof_name,
        build_jobs(m, cx),
        cx,
        null,
        null,
    );
    if tr.rc != 0 {
        return tr.rc;
    }
    if !tr.skipped && tr.cid != 0 {
        stamp_publish(m, prof_name);
    }
    println("{}/raw", pdir.as_str());
    return 0;
}

pub(package) fn root_transpile(m: &mf::Manifest, prof_name: str, cx: &BuildCtx, sink: *mut EmitSink) i32 {
    let root = m.root.as_str();
    return transpile_step(
        m,
        prof_name,
        root,
        loader::dirname_of(root),
        "",
        prof_name,
        build_jobs(m, cx),
        cx,
        null,
        sink,
    ).rc;
}

fn engine_build(
    m: &mf::Manifest,
    prof_name: str,
    root: str,
    root_dir: str,
    alt: str,
    sub: str,
    bin: str,
    cx: &BuildCtx,
    link_kind: i32,
    topts: *const TestOpts,
) i32 {
    let pdir = loader::join2(&m.out_dir, sub);
    let lk = tree_lock(&pdir);
    if !lk.held() {
        return 1;
    }
    bst::begin();
    let rc = engine_build_i(m, prof_name, root, root_dir, alt, sub, bin, cx, link_kind, topts);
    bst::finish(rc);
    return rc;
}

const TREE_LOCK_WAIT_MS: i64 = 30 * 60 * 1000;

pub(package) fn tree_lock(dir: str) Lock {
    mkdir_p(dir);
    let p = loader::join2(dir, ".lock");
    let mut h = lock_file(&p, 0);
    if h.busy() {
        eprintln("build: waiting for another build of '{}'", dir);
        h = lock_file(&p, TREE_LOCK_WAIT_MS);
        if h.busy() {
            eprintln("build: another build held '{}' for {} minutes", dir, TREE_LOCK_WAIT_MS / 60000);
            return Failed;
        }
    }
    if !h.held() {
        eprintln("build: cannot lock '{}'", p.as_str());
    }
    return h;
}

/// Non-blocking build-directory lock acquisition outcome guarding concurrent writes to the same output tree.
pub(package) enum Lock {
    Held(Option<fs::File>),
    Busy,
    Failed,
}

pub(package) fn lock_file(p: str, wait_ms: i64) Lock {
    if PLATFORM == Platform::Wasm {
        return Held(None);
    }
    let opened = fs::open(p, fs::OpenOptions { read: true, write: true, create: true, mode: 0o644 });
    if opened.is_err() {
        return Failed;
    }
    let mut f = opened.unwrap();
    let r = f.lock_exclusive(wait_ms as u64 * 1000000);
    if r.is_ok() {
        return Held(Some(f));
    }
    if r.unwrap_err().kind == IoErrorKind::TimedOut {
        return Busy;
    }
    return Failed;
}

pub(package) fn file_mtime_ns(path: str) i64 {
    return fs::stat(path).map(|m: fs::Metadata| m.modified_ns).unwrap_or(0);
}

pub(package) fn cpu_count() u32 {
    return cpu::count().unwrap_or(1) as u32;
}

/// Fingerprint `[step.*]` and installed hooks for cache invalidation; returns 0 when neither is present.
pub(package) fn ext_id(m: &mf::Manifest) u64 {
    let h = ext::hooks();
    if m.steps.len() == 0 && h == null {
        return 0;
    }
    let mut t = String::new();
    for i in 0..m.steps.len() {
        let st = &m.steps[i];
        t.format_into("step\t{}\t{}\n", st.name.as_str(), st.cache);
        let lists: [&Vector<String>; 4] = [&st.argv, &st.inputs, &st.outputs, &st.env];
        for l in lists {
            for k in 0..l.len() {
                t.format_into("\t{}\n", l[k].as_str());
            }
            t.push_str("-\n");
        }
    }
    if h != null {
        t.format_into("hooks\t{}\n", unsafe (*h).id);
    }
    return str_id(&t) | 1;
}

const fn plain_path(path: str) str {
    let mut p = path;
    while p.starts_with("./") {
        p = p.slice(2, p.len());
    }
    return p;
}

fn is_file(path: str) bool {
    return switch fs::stat(path) {
        Ok(md) => md.kind == fs::FileKind::File,
        Err(_) => false,
    };
}

fn push_file_hash(path: str, out: &mut String) bool {
    return switch loader::read_file(path) {
        Some(t) => {
            hex64(str_id(&t), out);
            true
        },
        None => false,
    };
}

fn step_record(st: &mf::Step, prog: &mut String, rec: &mut String) bool {
    let nm = st.name.as_str();
    for k in 0..st.argv.len() {
        let a = st.argv[k].as_str();
        let mut c = a;
        let eq = a.find("=");
        if a.starts_with("-") && eq > 0 {
            c = a.slice(eq as usize + 1, a.len());
        }
        let f = plain_path(c);
        if (k == 0 || f.len() != 0 && c.byte_at(0) != b'-') && mf::project_path(f) && is_file(f) {
            let fs0 = String::from_str(f);
            if !st.inputs.contains(&fs0) && !st.outputs.contains(&fs0) {
                eprintln("build: [step.{}] names the project file '{}' in its argv but not in 'inputs'", nm, f);
                return false;
            }
        }
        rec.format_into("a\t{}\n", a);
    }
    let a0 = st.argv[0].as_str();
    if a0.contains("/") {
        prog.push_str(a0);
    } else if which_path(a0, prog) == 0 {
        eprintln("build: [step.{}]: the program '{}' is not in PATH", nm, a0);
        return false;
    }
    switch fs::stat(prog.as_str()) {
        Ok(md) => {
            rec.format_into("prog\t{}\t{}\t{}\n", prog.as_str(), md.size, md.modified_ns);
        },
        Err(_) => {
            eprintln("build: [step.{}]: the program '{}' does not exist", nm, prog.as_str());
            return false;
        },
    }
    for k in 0..st.env.len() {
        let key = st.env[k].as_str();
        switch stdlib::get_env(key) {
            Some(v) => rec.format_into("env\t{}={}\n", key, v.as_str()),
            None => rec.format_into("env\t{}\n", key),
        }
    }
    for k in 0..st.inputs.len() {
        let f = plain_path(&st.inputs[k]);
        rec.format_into("in\t{}\t", f);
        if !is_file(f) || !push_file_hash(f, rec) {
            eprintln("build: [step.{}]: the input '{}' does not exist", nm, f);
            return false;
        }
        rec.push_str("\n");
    }
    return true;
}

fn step_outputs(st: &mf::Step, rec: &String, out: &mut String) bool {
    out.push_string(rec);
    for k in 0..st.outputs.len() {
        let f = plain_path(&st.outputs[k]);
        out.format_into("out\t{}\t", f);
        if !is_file(f) || !push_file_hash(f, out) {
            return false;
        }
        out.push_str("\n");
    }
    return true;
}

pub(package) fn step_current(m: &mf::Manifest, i: usize) bool {
    let st = &m.steps[i];
    let mut prog = String::new();
    let mut rec = String::new();
    let mut now = String::new();
    let rpath = loader::join2(loader::join2(&m.out_dir, ".steps").as_str(), &st.name);
    return st.cache && step_record(st, &mut prog, &mut rec) && step_outputs(st, &rec, &mut now) && file_eq(&rpath, &now);
}

pub(package) fn run_steps(m: &mf::Manifest, ran: &mut Vector<String>) i32 {
    if m.steps.len() == 0 {
        return 0;
    }
    let rdir = loader::join2(&m.out_dir, ".steps");
    mkdir_p(&rdir);
    let lk = lock_file(loader::join2(&rdir, ".lock").as_str(), TREE_LOCK_WAIT_MS);
    if !lk.held() {
        eprintln("build: cannot lock '{}'", rdir.as_str());
        return 1;
    }
    for i in 0..m.steps.len() {
        let st = &m.steps[i];
        let nm = st.name.as_str();
        let mut prog = String::new();
        let mut rec = String::new();
        if !step_record(st, &mut prog, &mut rec) {
            return 1;
        }
        let rpath = loader::join2(&rdir, nm);
        if st.cache {
            let mut now = String::new();
            if step_outputs(st, &rec, &mut now) && file_eq(&rpath, &now) {
                continue;
            }
        }
        let _ = fs::unlink(&rpath);
        let mut envs = Vector::<String>::with_capacity(st.env.len());
        for k in 0..st.env.len() {
            if let Some(v) = stdlib::get_env(&st.env[k]) {
                envs.push(format("{}={}", st.env[k].as_str(), v.as_str()));
            }
        }
        let mut ev = Vector::<str>::with_capacity(envs.len());
        for k in 0..envs.len() {
            ev.push(&envs[k]);
        }
        let mut av = Vector::<str>::with_capacity(st.argv.len());
        for k in 0..st.argv.len() {
            av.push(&st.argv[k]);
        }
        if !process_allowed(&prog) {
            return 1;
        }
        let mut cmd = process::Command::new(&av);
        cmd.program = Some(prog.as_str());
        cmd.env = Some(ev.as_slice());
        let rc = wait_code(process::spawn(cmd));
        if rc != 0 {
            eprintln("build: [step.{}] failed (exit {})", nm, rc);
            return 1;
        }
        let mut done = String::new();
        if !step_outputs(st, &rec, &mut done) {
            for k in 0..st.outputs.len() {
                if !is_file(plain_path(&st.outputs[k])) {
                    eprintln("build: [step.{}] did not write '{}'", nm, st.outputs[k].as_str());
                }
            }
            return 1;
        }
        if !write_file_atomic(&rpath, &done) {
            eprintln("build: cannot write '{}'; the step runs again next build", rpath.as_str());
        }
        ran.push(st.name.clone());
    }
    return 0;
}

fn engine_stage(stage: u32, cur: &ext::Current, arts: *const Vector<String>) bool {
    let h = ext::hooks();
    if h == null {
        return true;
    }
    let d = ext::StageData {
        stage: stage,
        profile: &cur.profile,
        dir: &cur.dir,
        os: cur.os,
        isa: cur.isa,
        pkg: null,
        prog: null,
        artifacts: arts,
    };
    return unsafe (*h).run((*h).ctx, &d);
}

// Streaming collector receiving native object files from the compiler pipeline for incremental linking.
struct NatSink {
    pub(package) objs: Vector<String>,
    pub(package) fresh: usize,
    pub(package) pending: String,
    pub(package) marked: bool,
    pub(package) ret: i32,
    pub(package) record: bool,
    pub(package) units: Vector<ext::CompileUnit>,
    pub(package) mem: lu::Mem,
}

fn nat_notify(ctx: *mut void, path: str, _text: str, kind: i32, changed: bool) {
    let s = unsafe &mut *(ctx as *mut NatSink);
    if kind != 3 {
        return;
    }
    s.add(path, changed);
}

extend NatSink {
    fn add(self: &mut Self, path: str, changed: bool) {
        if changed {
            self.mark();
        }
        self.objs.push(String::from_str(path));
        if self.record {
            self.units.push(ext::CompileUnit { object: String::from_str(path), compiled: changed });
        }
    }

    fn mark(self: &mut Self) {
        self.fresh += 1;
        if self.marked {
            return;
        }
        self.marked = true;
        if !write_file(&self.pending, "") {
            eprintln("build: cannot write '{}'", self.pending.as_str());
            self.ret = 1;
        }
    }
}

pub(package) fn link_args(
    m: &mf::Manifest,
    prof: &mf::Profile,
    cx: &BuildCtx,
    gen: str,
    link_kind: i32,
    out: str,
    soname: str,
    objs: &Vector<String>,
) Vector<String> {
    let mut a = Vector::<String>::new();
    if link_kind == 2 {
        push_arg(&mut a, "-shared");
        let so = tgt::obj_of(cx.target).soname;
        if so.len() != 0 {
            a.push(format("{}{}", so, soname));
        }
    }
    link_head(&mut a, out, objs, cx.sysroot, cx.target, mf::cg_effective(prof.opt, prof.cg_on, prof.cg_off));
    for i in 0..m.ldflags.len() {
        split_args(&mut a, m.ldflags.at(i).as_str());
    }
    for i in 0..prof.ldflags.len() {
        split_args(&mut a, prof.ldflags.at(i).as_str());
    }
    for i in 0..prof.link_args.len() {
        a.push(format("-Wl,{}", prof.link_args.at(i).as_str()));
    }
    push_ldflags(&mut a, loader::join2(gen, "__ldflags").as_str());
    for i in 0..m.ldlibs.len() {
        split_args(&mut a, m.ldlibs.at(i).as_str());
    }
    return a;
}

pub(package) fn link_head(a: &mut Vector<String>, out: str, objs: &Vector<String>, sysroot: str, target: i32, cg: u64) {
    push_arg(a, "-o");
    push_arg(a, out);
    for i in 0..objs.len() {
        a.push(objs.at(i).clone());
    }
    if sysroot.len() != 0 {
        a.push(format("--sysroot={}", sysroot));
    }
    split_args(a, tgt::os(target).exe_link);
    let gc = mf::link_gc(cg, tgt::obj_of(target).name == "macho");
    if gc.len() != 0 {
        push_arg(a, gc);
    }
    let fold = mf::link_fold(cg);
    if fold.len() != 0 {
        push_arg(a, fold);
    }
}

// Build a single binary, library, or test artifact under manifest `m` and profile `prof_name`:
// run cached pre-build steps, transpile or emit native objects into `sub`, compile stale C shards,
// link `bin` (with `link_kind`), and invoke post-build hooks. Returns 0 on success.
fn engine_build_i(
    m: &mf::Manifest,
    prof_name: str,
    root: str,
    root_dir: str,
    alt: str,
    sub: str,
    bin: str,
    cx: &BuildCtx,
    link_kind: i32,
    topts: *const TestOpts,
) i32 {
    let pi = m.profile_index(prof_name);
    if pi < 0 {
        eprintln("build: unknown profile '{}'", prof_name);
        return 1;
    }
    let prof = m.profiles.at(pi as usize);
    let t0 = ticks_ms();
    bst::mark(bst::B_START);
    let pdir = loader::join2(&m.out_dir, sub);
    let gen = loader::join2(&pdir, "raw");
    let cur = ext::Current {
        profile: String::from_str(prof_name),
        dir: pdir.clone(),
        os: cx.target,
        isa: m.arch,
        id: ext_id(m),
    };
    ext::begin(&cur);
    defer {
        ext::end();
    }
    if ext::hooks() != null && cx.transpiler.len() != 0 {
        eprintln("build: the hooks run in this compiler's own transpile, which --transpiler replaces");
        return 1;
    }
    let mut steps_ran = Vector::<String>::new();
    if run_steps(m, &mut steps_ran) != 0 || !engine_stage(ext::STAGE_BEFORE_ANALYSIS, &cur, null) {
        return 1;
    }
    let jobs = build_jobs(m, cx);
    if topts != null && unsafe (*topts).enabled && lir_eval_check() {
        return transpile_step(m, prof_name, root, root_dir, alt, sub, jobs, cx, topts, null).rc;
    }
    let stats = bst::last();
    if stats != null {
        let g = unsafe &mut *stats;
        g.profile.push_str(prof_name);
        g.bin.push_str(bin);
        g.jobs = jobs;
    }
    let lrec = link_record(&m.out_dir, bin);
    let mut fppath = lrec.clone();
    fppath.push_str(".cmd");
    let mut pending = fppath.clone();
    pending.push_str(".pending");
    let mut ns = NatSink {
        objs: Vector::<String>::new(),
        fresh: 0,
        pending: pending,
        marked: false,
        ret: 0,
        record: ext::report() != null,
        units: Vector::<ext::CompileUnit>::new(),
        mem: lu::Mem::new(),
    };
    let mut sink = EmitSink { ctx: (&mut ns) as *mut NatSink, notify: nat_notify, objs: &mut ns.mem };
    bst::mark(bst::B_SETUP);

    let mut dts_auto = String::new();
    let mut cx_eff = *cx;
    if cx.emit_dts == "*" {
        dts_auto = wdts::default_path(bin);
        cx_eff.emit_dts = dts_auto.as_str();
    }
    let mut tr = transpile_step(m, prof_name, root, root_dir, alt, sub, jobs, &cx_eff, topts, &mut sink);
    let skip_emit = tr.skipped;
    let external = cx.transpiler.len() != 0;
    if stats != null {
        unsafe (*stats).skip_emit = skip_emit;
    }
    if !skip_emit {
        if tr.rc != 0 {
            return tr.rc;
        }
        if tr.cid != 0 {
            stamp_publish(m, sub);
        }
    }
    let t_transpile = ticks_ms();
    bst::mark(bst::B_SYNC);
    if skip_emit || external {
        let mut rels = replace(&mut tr.gen_files, Vector::<String>::new());
        if !skip_emit {
            walk_gen_files(&gen, gen.len(), &mut rels);
        }
        let mut rewritten = Set::<String>::new();
        let mut all_new = false;
        if external && !skip_emit {
            switch loader::read_file(loader::join2(&pdir, ".emit_rewritten").as_str()) {
                Some(t) => {
                    for line in t.as_str().lines() {
                        rewritten.insert(String::from_str(line));
                    }
                },
                None => {
                    all_new = true;
                },
            }
        }
        for i in 0..rels.len() {
            if rels.at(i).as_str().ends_with(".o") {
                ns.add(loader::join2(&gen, rels.at(i).as_str()).as_str(), all_new || rewritten.contains(rels.at(i)));
            }
        }
    }
    let mut ret = ns.ret;
    let mut linked = false;
    let mut t_link = t_transpile;
    let mut link_argv = Vector::<String>::new();
    if ret == 0 {
        ns.objs.sort();
        let objs = &ns.objs;
        let bmt = file_mtime(bin);
        let mut tmp = String::from_str(bin);
        tmp.push_str(".tmp");
        let tmp_dir = tmp.clone();
        if link_kind == 2 {
            mkdir_p(&tmp_dir);
            tmp = loader::join2(&tmp_dir, loader::basename_of(bin));
        }
        let mut largs = link_args(m, prof, cx, &gen, link_kind, &tmp, loader::basename_of(bin), objs);
        if link_kind == 2 && m.lib_exports_c && !export_flags(&gen, &pdir, cx.target, &mut largs) {
            return 1;
        }
        let strip = prof.strip && (prof.cg_on & mf::CG_SAMPLE_PROFILE) == 0 && (link_kind == 0 || link_kind == 2 && m.lib_exports_c);
        let mut fp = render_cmd(&largs);
        if link_kind == 1 {
            fp.push_str(" +archive");
        }
        if strip {
            fp.push_str(" +strip");
        }
        fp.format_into(" +linker {}", compiler_id());
        let mut need = bmt == 0 || file_mtime(&ns.pending) != 0 || compiler_id() == 0;
        for i in 0..objs.len() {
            need = need || file_mtime(objs.at(i).as_str()) > bmt;
        }
        if !need {
            need = (switch loader::read_file(&fppath) {
                Some(old) => old.as_str() != fp.as_str(),
                None => true,
            });
        }
        if need {
            linked = true;
            if ns.record {
                link_argv = largs.clone();
            }
            let _ = fs::unlink(&tmp);
            let mut why = String::new();
            let r = if link_kind == 1 {
                lk::archive(m.target, &tmp, objs, &mut why)
            } else {
                lk::link_args(m.target, m.arch, &largs, strip, jobs, &mut ns.mem, &mut why)
            };
            if jobs != 1 {
                prt::shutdown();
            }
            if r != lk::LINKED {
                eprintln(
                    "build: {} failed: {}",
                    if link_kind == 1 {
                        "archive"
                    } else {
                        "link"
                    },
                    why.as_str(),
                );
                ret = 1;
            } else if fs::rename(&tmp, bin).is_err() {
                eprintln("build: cannot move '{}' into place", bin);
                ret = 1;
            } else if link_kind == 2 && fs::rmdir(&tmp_dir).is_err() {
                eprintln("build: cannot remove '{}'", tmp_dir.as_str());
                ret = 1;
            } else if write_file_atomic(&fppath, &fp) {
                let _ = fs::unlink(&ns.pending);
            } else {
                eprintln("build: cannot write '{}'; the next build relinks", fppath.as_str());
            }
        }
        t_link = ticks_ms();
        if ret == 0 {
            sweep(m, time::now(), false);
        }
    }
    if ret == 0 {
        let mut arts = Vector::<String>::with_capacity(1);
        arts.push(String::from_str(bin));
        if !engine_stage(ext::STAGE_AFTER_ARTIFACTS, &cur, &arts) {
            ret = 1;
        }
    }
    let rp = ext::report();
    if rp != null {
        unsafe (*rp).targets.push(
            ext::TargetReport {
                artifact: String::from_str(bin),
                emitted: !skip_emit,
                units: replace(&mut ns.units, Vector::<ext::CompileUnit>::new()),
                link: link_argv,
                linked: linked,
                steps_run: steps_ran,
                transpile_ms: t_transpile - t0,
                link_ms: t_link - t_transpile,
            },
        );
    }
    if stats != null {
        unsafe (*stats).linked = linked;
        unsafe (*stats).total_c = ns.objs.len();
        unsafe (*stats).stale_n = ns.fresh;
    }
    if stdlib::getenv("SC_TIMINGS") != null {
        eprintln(
            "timings[{}->{}]: transpile {}ms | link {}ms ({}) | total {}ms",
            prof_name,
            bin,
            t_transpile - t0,
            t_link - t_transpile,
            if linked {
                "relinked"
            } else {
                "cached"
            },
            t_link - t0,
        );
    }
    return ret;
}

pub(package) fn link_record(out_dir: str, bin: str) String {
    let mut h1 = FNV_BASIS;
    let mut h2: u64 = 0x9e3779b97f4a7c15;
    ch_mix_bytes(&mut h1, &mut h2, bin.ptr(), bin.len());
    let mut name = String::from_str("__link-");
    hex64(h1, &mut name);
    hex64(h2, &mut name);
    return loader::join2(out_dir, &name);
}

pub(package) fn manifest_build(m: &mf::Manifest, profile: str, bin_override: str, sel_bin: str, cx: &BuildCtx) i32 {
    let prof_name = resolve_profile(m, profile);
    if bin_override.len() != 0 {
        let ob = exe_name(bin_override, cx.target);
        if sel_bin.len() == 0 || sel_bin == m.bin.as_str() {
            return root_build(m, prof_name, &ob, cx);
        }
        for i in 0..m.bins.len() {
            let bt = m.bins.at(i);
            if bt.name.as_str() == sel_bin {
                let mut sub = String::from_str(prof_name);
                sub.push_str("-bin-");
                sub.push_string(&bt.name);
                let dir = loader::dirname_of(&m.root);
                return engine_build(m, prof_name, &bt.root, dir, "", &sub, &ob, cx, 0, null);
            }
        }
        eprintln("build: no target named '{}' (check `bin` and [bin.NAME] sections)", sel_bin);
        return 1;
    }
    let mut path = String::new();
    let rc = build_into_profile(m, prof_name, cx, &mut path);
    if rc != 0 {
        return rc;
    }
    let dest = exe_name(&m.bin, cx.target);
    return install_bin(&path, &dest);
}

fn target_build(
    m: &mf::Manifest,
    prof_name: str,
    root: str,
    suffix: str,
    leaf: str,
    link_kind: i32,
    cx: &BuildCtx,
    out: &mut String,
) i32 {
    let mut sub = String::from_str(prof_name);
    sub.push_str(suffix);
    let dir = loader::join2(&m.out_dir, &sub);
    let path = loader::join2(&dir, leaf);
    let rc = engine_build(m, prof_name, root, loader::dirname_of(&m.root), "", &sub, &path, cx, link_kind, null);
    *out = path;
    return rc;
}

fn root_build(m: &mf::Manifest, prof_name: str, bin: str, cx: &BuildCtx) i32 {
    let root = m.root.as_str();
    return engine_build(m, prof_name, root, loader::dirname_of(root), "", prof_name, bin, cx, 0, null);
}

fn bin_build(m: &mf::Manifest, prof_name: str, bt: &mf::BinTarget, cx: &BuildCtx, out: &mut String) i32 {
    let mut suffix = String::from_str("-bin-");
    suffix.push_string(&bt.name);
    let leaf = exe_name(&bt.name, cx.target);
    return target_build(m, prof_name, &bt.root, &suffix, &leaf, 0, cx, out);
}

pub(package) fn manifest_build_all(m: &mf::Manifest, profile: str, sel_bin: str, sel_lib: bool, cx: &BuildCtx) i32 {
    let prof_name = resolve_profile(m, profile);
    let selected = sel_bin.len() != 0 || sel_lib;
    let mut matched = false;
    if m.lib_name.len() != 0 && (!selected || sel_lib) {
        matched = true;
        let mut nolint = *cx;
        nolint.lint = false;
        for kind in 1..3 {
            let shared = kind == 2;
            if shared && !m.lib_shared || !shared && !m.lib_static {
                continue;
            }
            let leaf = lib_file(&m.lib_name, shared, cx.target);
            let mut path = String::new();
            let rc = target_build(
                m,
                prof_name,
                &m.lib_root,
                "-lib",
                &leaf,
                kind,
                if shared && m.lib_static {
                    &nolint
                } else {
                    cx
                },
                &mut path,
            );
            if rc != 0 {
                return rc;
            }
            println("built {}", path.as_str());
        }
    }
    if m.bin.len() != 0 && (!selected || sel_bin == m.bin.as_str()) {
        matched = true;
        let rc = manifest_build(m, profile, "", "", cx);
        if rc != 0 {
            return rc;
        }
    }
    for i in 0..m.bins.len() {
        let bt = m.bins.at(i);
        if selected && sel_bin != bt.name.as_str() {
            continue;
        }
        matched = true;
        let mut path = String::new();
        let rc = bin_build(m, prof_name, bt, cx, &mut path);
        if rc != 0 {
            return rc;
        }
        println("built {}", path.as_str());
    }
    if !matched {
        if sel_lib {
            eprintln("build: this manifest declares no [lib] target");
        } else {
            eprintln("build: no target named '{}' (check `bin` and [bin.NAME] sections)", sel_bin);
        }
        return 1;
    }
    return 0;
}

pub(package) fn artifact_paths(m: &mf::Manifest, prof_name: str, target: i32, out: &mut Vector<String>) {
    if m.lib_name.len() != 0 {
        let dir = loader::join2(&m.out_dir, format("{}-lib", prof_name).as_str());
        for kind in 1..3 {
            let shared = kind == 2;
            if shared && m.lib_shared || !shared && m.lib_static {
                out.push(loader::join2(&dir, lib_file(&m.lib_name, shared, target).as_str()));
            }
        }
    }
    if m.bin.len() != 0 {
        out.push(profile_bin(m, prof_name, target));
    }
    for i in 0..m.bins.len() {
        let bt = m.bins.at(i);
        let dir = loader::join2(&m.out_dir, format("{}-bin-{}", prof_name, bt.name.as_str()).as_str());
        out.push(loader::join2(&dir, exe_name(&bt.name, target).as_str()));
    }
}

pub(package) fn scaffold_project(dir: str, name: str) i32 {
    let mut valid = name.len() != 0 && name != "." && name != "..";
    for i in 0..name.len() {
        let c = name[i];
        if c < 0x20u8 || c == b'"' || c == b'\\' || c == b'/' || c == b'{' || c == b'}' {
            valid = false;
        }
    }
    if !valid {
        eprintln("init: '{}' is not a valid project name", name);
        return 1;
    }
    let man = loader::join2(dir, "build.toml");
    let probe = stdio::fopen(&man, "rb");
    if probe != null {
        unsafe stdio::fclose(probe);
        eprintln("init: '{}' already exists", man.as_str());
        return 1;
    }
    let srcdir = loader::join2(dir, "src");
    mkdir_p(&srcdir);
    let mut toml = String::new();
    toml.push_str("bin = \"");
    toml.push_str(name);
    toml.push_str("\"\nroot = \"src/main.spc\"\n");
    if !write_file(&man, &toml) {
        eprintln("init: cannot write '{}'", man.as_str());
        return 1;
    }
    let mainp = loader::join2(&srcdir, "main.spc");
    let mut mains = String::new();
    mains.push_str("fn main() i32 {\n    println(\"Hello from ");
    mains.push_str(name);
    mains.push_str("!\");\n    return 0;\n}\n");
    if !write_file(&mainp, &mains) {
        eprintln("init: cannot write '{}'", mainp.as_str());
        return 1;
    }
    let gi = loader::join2(dir, ".gitignore");
    let gprobe = stdio::fopen(&gi, "rb");
    if gprobe != null {
        unsafe stdio::fclose(gprobe);
    } else {
        let _ = write_file(&gi, "/build\n");
    }
    let gitdir = loader::join2(dir, ".git");
    if !is_dir(&gitdir) {
        let mut ga = Vector::<String>::new();
        push_arg(&mut ga, "git");
        push_arg(&mut ga, "init");
        push_arg(&mut ga, "-q");
        push_arg(&mut ga, dir);
        let _ = exec_args(&ga, "");
    }
    println("created {} project at {}", name, dir);
    return 0;
}

const COPY_TREE_DEPTH: u32 = 64;

pub(package) fn copy_tree(srcd: str, dstd: str, depth: u32) bool {
    if depth == COPY_TREE_DEPTH {
        eprintln("vendor: '{}' nests deeper than {} directories (a directory link cycle?)", srcd, COPY_TREE_DEPTH);
        return false;
    }
    mkdir_p(dstd);
    let lo = list_dir(srcd, true);
    if lo.is_none() {
        return false;
    }
    let names = lo.unwrap();
    let mut ok = true;
    for i in 0..names.len() {
        if names.at(i).as_str() == ".git" {
            continue;
        }
        let s = loader::join2(srcd, names.at(i).as_str());
        let d = loader::join2(dstd, names.at(i).as_str());
        if is_dir(&s) {
            if !copy_tree(&s, &d, depth + 1) {
                ok = false;
            }
        } else if !copy_file(&s, &d) {
            ok = false;
        }
    }
    return ok;
}

fn strip_git(dir: str) {
    let lo = list_dir(dir, true);
    if lo.is_none() {
        return;
    }
    let names = lo.unwrap();
    for i in 0..names.len() {
        let d = loader::join2(dir, names.at(i).as_str());
        if names.at(i).as_str() == ".git" {
            let _ = fs::remove_all(&d);
        } else if fs::lstat(&d).map(|m: fs::Metadata| m.kind == fs::FileKind::Dir).unwrap_or(false) {
            strip_git(&d);
        }
    }
}

pub(package) fn vendor_dep(root: str, src: str, name_arg: str, ref_arg: str, force: bool) i32 {
    let mut base = src;
    if base.ends_with(".git") {
        base = base.slice(0, base.len() - 4);
    }
    while base.len() > 0 && base[base.len() - 1] == b'/' {
        base = base.slice(0, base.len() - 1);
    }
    let mut k = base.len();
    while k > 0 && base[k - 1] != b'/' && base[k - 1] != b':' {
        k = k - 1;
    }
    let name = if name_arg.len() != 0 {
        name_arg
    } else {
        base.slice(k, base.len())
    };
    if name.len() == 0 {
        eprintln("vendor: cannot derive a name from '{}' (name one: super-c vendor <src> <name>)", src);
        return 1;
    }
    if name == "." || name == ".." || name.find_byte(b'/') >= 0 || name.find_byte(b'\\') >= 0 {
        eprintln("vendor: '{}' is not a directory name (name one: super-c vendor <src> <name>)", name);
        return 1;
    }
    let vdir = loader::join2(root, "vendor");
    let dest = loader::join2(&vdir, name);
    if is_dir(&dest) {
        if !force {
            eprintln("vendor: '{}' already exists (replace it with --force)", dest.as_str());
            return 1;
        }
        let _ = fs::remove_all(&dest);
    }
    let is_git = src.starts_with("git@") || src.ends_with(".git") || scheme_len(src) != 0;
    if !is_git && ref_arg.len() != 0 {
        eprintln("vendor: --ref pins a git source; '{}' is a local directory", src);
        return 1;
    }
    mkdir_p(&vdir);
    let mut stamp = String::from_str("source = \"");
    stamp.push_str(src);
    stamp.push_str("\"\n");
    if is_git {
        let mut ga = Vector::<String>::new();
        push_arg(&mut ga, "git");
        push_arg(&mut ga, "clone");
        push_arg(&mut ga, "-q");
        push_arg(&mut ga, "--recurse-submodules");
        push_arg(&mut ga, src);
        ga.push(dest.clone());
        if exec_args(&ga, "") != 0 {
            eprintln("vendor: git clone failed for '{}'", src);
            return 1;
        }
        if ref_arg.len() != 0 {
            let mut co = Vector::<String>::new();
            push_arg(&mut co, "git");
            push_arg(&mut co, "-C");
            co.push(dest.clone());
            push_arg(&mut co, "checkout");
            push_arg(&mut co, "-q");
            push_arg(&mut co, "--detach");
            push_arg(&mut co, ref_arg);
            if exec_args(&co, "") != 0 {
                eprintln("vendor: no ref '{}' in '{}'", ref_arg, src);
                let _ = fs::remove_all(&dest);
                return 1;
            }
            let mut su = Vector::<String>::new();
            push_arg(&mut su, "git");
            push_arg(&mut su, "-C");
            su.push(dest.clone());
            push_arg(&mut su, "submodule");
            push_arg(&mut su, "update");
            push_arg(&mut su, "-q");
            push_arg(&mut su, "--init");
            push_arg(&mut su, "--recursive");
            if exec_args(&su, "") != 0 {
                eprintln("vendor: submodule update failed at '{}' in '{}'", ref_arg, src);
                let _ = fs::remove_all(&dest);
                return 1;
            }
        }
        let head = git_head(&dest);
        if head.len() != 0 {
            stamp.push_str("commit = \"");
            stamp.push_str(&head);
            stamp.push_str("\"\n");
        }
        strip_git(&dest);
    } else {
        if !is_dir(src) {
            eprintln("vendor: '{}' is not a directory (a git source needs a scheme, git@, or .git)", src);
            return 1;
        }
        if !copy_tree(src, &dest, 0) {
            eprintln("vendor: copy failed for '{}'", src);
            let _ = fs::remove_all(&dest);
            return 1;
        }
    }
    let sf = loader::join2(&dest, ".vendor");
    let _ = write_file(&sf, &stamp);
    println("vendored {} at {} (import vendor::{}::<module>;)", name, dest.as_str(), name);
    return 0;
}

fn git_capture(dir: str, tmp: str, a: str, b: str, c: str) String {
    let mut ga = Vector::<String>::new();
    push_arg(&mut ga, "git");
    push_arg(&mut ga, "-C");
    push_arg(&mut ga, dir);
    push_arg(&mut ga, a);
    if b.len() != 0 {
        push_arg(&mut ga, b);
    }
    if c.len() != 0 {
        push_arg(&mut ga, c);
    }
    let rc = exec_args(&ga, tmp);
    let mut out = String::new();
    if rc == 0 {
        switch loader::read_file(tmp) {
            Some(t) => {
                out = t;
                while out.len() > 0 && (out.as_str()[out.len() - 1] == b'\n' || out.as_str()[out.len() - 1] == b'\r') {
                    out.truncate(out.len() - 1);
                }
            },
            None => {},
        }
    }
    let _ = fs::remove_all(tmp);
    return out;
}

fn git_head(dir: str) String {
    let tmp = loader::join2(dir, ".vendor-head");
    return git_capture(dir, &tmp, "rev-parse", "HEAD", "");
}

fn git_build_id(dir: str, tmp_dir: str) String {
    if PLATFORM == Platform::Wasm {
        return String::from_str("unknown");
    }
    let tmp = loader::join2(tmp_dir, ".bench_git");
    let mut id = git_capture(dir, &tmp, "rev-parse", "--short=12", "HEAD");
    if id.len() == 0 {
        id.push_str("unknown");
        return id;
    }
    let st = git_capture(dir, &tmp, "status", "--porcelain", "--untracked-files=no");
    if st.len() != 0 {
        id.push_str("-dirty");
    }
    return id;
}

const fn scheme_len(s: str) usize {
    for i in 0..s.len() {
        let c = s[i];
        if c == b':' {
            if i + 2 < s.len() && s[i + 1] == b'/' && s[i + 2] == b'/' {
                return i + 3;
            }
            return 0;
        }
        if !(c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' || c == b'+' || c == b'-' || c == b'.') {
            return 0;
        }
    }
    return 0;
}

fn build_into_profile(m: &mf::Manifest, prof_name: str, cx: &BuildCtx, out: &mut String) i32 {
    let path = profile_bin(m, prof_name, cx.target);
    let rc = root_build(m, prof_name, &path, cx);
    *out = path;
    return rc;
}

pub(package) fn manifest_run_bin(m: &mf::Manifest, profile: str, bin_override: str, sel_bin: str, cx: &BuildCtx) i32 {
    let prof_name = resolve_profile(m, profile);
    let mut built = String::new();
    if sel_bin.len() != 0 && sel_bin != m.bin.as_str() {
        let mut bi: i64 = -1;
        for i in 0..m.bins.len() {
            if m.bins.at(i).name.as_str() == sel_bin {
                bi = i as i64;
            }
        }
        if bi < 0 {
            eprintln("run: no binary target named '{}'", sel_bin);
            return 1;
        }
        let mut path = String::new();
        let trc = bin_build(m, prof_name, m.bins.at(bi as usize), cx, &mut path);
        if trc != 0 {
            return trc;
        }
        let mut ra0 = Vector::<String>::new();
        ra0.push(path.clone());
        return exec_args(&ra0, "");
    }
    let rc = if bin_override.len() != 0 {
        built = exe_name(bin_override, cx.target);
        root_build(m, prof_name, &built, cx)
    } else {
        build_into_profile(m, prof_name, cx, &mut built)
    };
    if rc != 0 {
        return rc;
    }
    let mut path = String::new();
    if built.as_str().find_byte(b'/') < 0 {
        path.push_str("./");
    }
    path.push_string(&built);
    let mut ra = Vector::<String>::new();
    ra.push(path.clone());
    return exec_args(&ra, "");
}

fn lir_eval_check() bool {
    return stdlib::getenv("SC_LIR") != null && stdlib::getenv("SC_LIR_EVAL") != null;
}

pub(package) fn manifest_test(m: &mf::Manifest, profile: str, cx: &BuildCtx, topts: *const TestOpts) i32 {
    let mut nolint = *cx;
    nolint.lint = false;
    let no_build = unsafe (*topts).no_build;
    let no_run = unsafe (*topts).no_run;
    if !no_build && !is_dir(&m.test_dir) {
        eprintln("test: no {}/ directory next to src/", m.test_dir.as_str());
        return 1;
    }
    let check = lir_eval_check();
    let ov = stdlib::get_env("SC_TEST_SUPERC").unwrap_or(String::new());
    let filter = if unsafe (*topts).filter != null {
        unsafe str::from_cstr((*topts).filter)
    } else {
        ""
    };
    if loader::real_path_of("std/core.spc").len() != 0 && stdlib::get_env("SC_STD_DIR").is_none() {
        let sd = loader::real_path_of("std");
        let _ = unsafe env::set("SC_STD_DIR", &sd);
    }
    let mut binp = String::new();
    let rc = if check || ov.len() != 0 {
        0
    } else if no_build {
        if profile.len() == 0 {
            let dir = loader::join2(&m.out_dir, "test-bin");
            let leaf = exe_name(loader::basename_of(&m.bin), cx.target);
            binp = loader::join2(&dir, &leaf);
            if !is_file(&binp) && filter.len() != 0 {
                let dbg = profile_bin(m, "debug", cx.target);
                if is_file(&dbg) {
                    binp = dbg;
                }
            }
        } else {
            binp = profile_bin(m, profile, cx.target);
        }
        if !is_file(&binp) {
            eprintln("test: --no-build: '{}' does not exist (run 'super-c test --no-run' first)", binp.as_str());
            1
        } else {
            0
        }
    } else if profile.len() == 0 && filter.len() != 0 {
        build_into_profile(
            m,
            "debug",
            if cx.deny_warnings {
                cx
            } else {
                &nolint
            },
            &mut binp,
        )
    } else if profile.len() == 0 {
        let leaf = exe_name(loader::basename_of(&m.bin), cx.target);
        target_build(
            m,
            "test",
            &m.root,
            "-bin",
            &leaf,
            0,
            if cx.deny_warnings {
                cx
            } else {
                &nolint
            },
            &mut binp,
        )
    } else {
        build_into_profile(
            m,
            profile,
            if cx.deny_warnings {
                cx
            } else {
                &nolint
            },
            &mut binp,
        )
    };
    if rc != 0 {
        return rc;
    }
    let tsub = "test";
    let tdir_out = loader::join2(&m.out_dir, tsub);
    let tbin = loader::join2(&tdir_out, exe_name("__tests", cx.target).as_str());
    if no_build {
        if !is_file(&tbin) {
            eprintln("test: --no-build: '{}' does not exist (run 'super-c test --no-run' first)", tbin.as_str());
            return 1;
        }
    }
    let mut binb = String::new();
    if ov.len() != 0 {
        binb.push_string(&ov);
    } else {
        if binp.as_str().find_byte(b'/') < 0 {
            binb.push_str("./");
        }
        binb.push_string(&binp);
    }
    let _ = unsafe env::set("SUPERC", &binb);
    if !no_build {
        mkdir_p(&m.out_dir);
        let mut src = String::new();
        let mut matched_mods = Vector::<String>::new();
        if filter.len() != 0 {
            let frc = test_filter_cached(m, &tdir_out, cx, filter, &mut src, &mut matched_mods);
            if frc != 0 {
                return frc;
            }
        } else if suite_import_root(&m.test_dir, "test", &mut src) == 0 {
            eprintln("test: no .spc files under {}/", m.test_dir.as_str());
            return 1;
        }
        src.push_str("\nfn main() i32 {\n    return 0;\n}\n");
        let rootp = loader::join2(&m.out_dir, "test_root.spc");
        let bin_ref = if ov.len() != 0 {
            ov.as_str()
        } else {
            binp.as_str()
        };
        let reuse_superset = filter.len() != 0 && can_reuse_test_root(&rootp, &tbin, bin_ref, &matched_mods);
        if !reuse_superset && !file_eq(&rootp, &src) {
            if !write_file(&rootp, &src) {
                eprintln("test: cannot write '{}'", rootp.as_str());
                return 1;
            }
        }
        let brc = engine_build(m, tsub, &rootp, ".", loader::dirname_of(&m.root), tsub, &tbin, &nolint, 0, topts);
        if brc != 0 || check || no_run {
            return brc;
        }
    }
    let mut durp = loader::join2(&m.test_dir, "durations.tsv");
    let mut o = unsafe *topts;
    if o.durations == null {
        o.durations = durp.cstr();
    }
    let kept = stdlib::get_env("SC_TEST_CACHE_DIR").unwrap_or(String::new());
    let fresh = stdlib::get_env("SC_TEST_FRESH_CACHE").unwrap_or(String::new());
    let tcache = if kept.len() != 0 {
        kept.clone()
    } else {
        loader::join2(&tdir_out, "cache")
    };
    if kept.len() == 0 && fresh.len() != 0 {
        let _ = fs::remove_all(&tcache);
    }
    mkdir_p(&tcache);
    let ac = loader::real_path_of(&tcache);
    let _ = unsafe env::set("SC_CACHE_DIR", &ac);
    let trc = test_run_runner(&o, &tbin);
    if kept.len() == 0 && fresh.len() != 0 {
        let _ = fs::remove_all(&tcache);
    }
    return trc;
}

fn suite_import_root(bdir: str, cmd: str, out: &mut String) usize {
    let mut rels = Vector::<String>::new();
    walk_files(bdir, bdir.len(), &mut rels);
    rels.sort();
    out.push_str("// generated by `super-c ");
    out.push_str(cmd);
    out.push_str("` -- do not edit\n");
    let mut n: usize = 0;
    for i in 0..rels.len() {
        let rel = rels.at(i).as_str();
        if !rel.ends_with(".spc") {
            continue;
        }
        out.push_str("import ");
        push_module_path(out, bdir);
        out.push_str("::");
        push_module_path(out, rel.slice(0, rel.len() - 4));
        out.push_str(";\n");
        n = n + 1;
    }
    return n;
}

fn push_module_path(out: &mut String, stem: str) {
    for k in 0..stem.len() {
        if stem[k] == b'/' {
            out.push_str("::");
        } else {
            out.push_byte(stem[k]);
        }
    }
}

fn suite_scan(rootp: str, src_dir: str, cx: &BuildCtx, arch: i32) loader::Package {
    let mut p = loader::package_new(".", src_dir, cx.std_dir);
    p.arch = arch;
    p.load_root(rootp, cx.std_dir, cx.bootstrap_tags, cx.target);
    if p.ok {
        p.platform_filter(cx.target);
    }
    return p;
}

// Cached metadata for one discovered test file used to skip re-scanning unchanged `tests/*.spc` files.
struct TestIndexEntry {
    rel: String,
    mtime_ns: i64,
    size: u64,
    mod_path: String,
    names: String,
}

fn load_test_index(path: str, want_hdr: str, out: &mut Map<String, TestIndexEntry>) usize {
    let ro = loader::read_file(path);
    if ro.is_none() {
        return 0;
    }
    let raw = ro.unwrap();
    let mut first = true;
    let mut count: usize = 0;
    for line in raw.as_str().lines() {
        if first {
            first = false;
            if line != want_hdr {
                return 0;
            }
            continue;
        }
        if line.len() == 0 {
            continue;
        }
        let mut p1: i64 = -1;
        let mut p2: i64 = -1;
        let mut p3: i64 = -1;
        let mut p4: i64 = -1;
        let mut tab: usize = 0;
        for i in 0..line.len() {
            if line[i] == b'\t' {
                tab += 1;
                if tab == 1 {
                    p1 = i as i64;
                } else if tab == 2 {
                    p2 = i as i64;
                } else if tab == 3 {
                    p3 = i as i64;
                } else if tab == 4 {
                    p4 = i as i64;
                    break;
                }
            }
        }
        if p4 < 0 {
            continue;
        }
        let rel = line.slice(0, p1 as usize);
        let mto = line.slice((p1 + 1) as usize, p2 as usize).parse_i64();
        if mto.is_none() {
            continue;
        }
        let mt = mto.unwrap();
        let szo = line.slice((p2 + 1) as usize, p3 as usize).parse_u64();
        if szo.is_none() {
            continue;
        }
        let sz = szo.unwrap();
        let mp = line.slice((p3 + 1) as usize, p4 as usize);
        let names = line.slice((p4 + 1) as usize, line.len());
        out.insert(
            String::from_str(rel),
            TestIndexEntry {
                rel: String::from_str(rel),
                mtime_ns: mt,
                size: sz,
                mod_path: String::from_str(mp),
                names: String::from_str(names),
            },
        );
        count += 1;
    }
    return count;
}

fn append_test_names(a: &Ast, src: str, id: NodeId, path: str, ty: str, out: &mut String) {
    let f = a.at_const(id);
    if f.kind != NodeKind::NODE_FUNCTION || a.attr_of(id, AttrKind::ATTR_TEST) == null {
        return;
    }
    let nm = a.at_const(a.ext_name(id)).as_data.name.text;
    let fname = src.slice(nm.start as usize, nm.end as usize);
    if out.len() != 0 {
        out.push_byte(b',');
    }
    out.push_str(path);
    out.push_str("::");
    out.push_str(fname);
    if ty.len() != 0 && a.ext(id).function.params.len != 0 {
        out.push_byte(b',');
        out.push_str(path);
        out.push_str("::");
        out.push_str(ty);
        out.push_str("::");
        out.push_str(fname);
    }
}

fn test_collect_module_names(p: &loader::Package, prefix: str, out: &mut Map<String, String>) {
    for m in 0..p.modules.len() {
        let path = p.modules[m].path.as_str();
        if !p.modules[m].has_ast || p.modules[m].prelude || !path.starts_with(prefix) {
            continue;
        }
        let src = p.modules[m].source.as_str();
        let a = p.module_ast_const(m as ModuleId);
        let items = a.at_const(a.root).as_data.program.items;
        let mut names = String::new();
        for i in 0..items.len {
            let id = a.list(items)[i as usize];
            let item = a.at_const(id);
            if item.kind == NodeKind::NODE_FUNCTION {
                append_test_names(a, src, id, path, "", &mut names);
            } else if item.kind == NodeKind::NODE_EXTEND {
                let ts = a.at_const(a.ext(id).extend_def.target_type).span;
                let mut cut = ts.start as usize;
                for k in cut + 1..ts.end as usize {
                    if src[k - 1] == b':' && src[k] == b':' {
                        cut = k + 1;
                    }
                }
                let ty = src.slice(cut, ts.end as usize);
                let ed = a.ext_extend(id);
                for j in 0..ed.items.len {
                    append_test_names(a, src, a.list(ed.items)[j as usize], path, ty, &mut names);
                }
            }
        }
        out.insert(String::from_str(path), names);
    }
}

const fn test_names_match(names: str, filter: str) bool {
    let mut start: usize = 0;
    let n = names.len();
    for i in 0..n + 1 {
        if i == n || names[i] == b',' {
            if i > start && names.slice(start, i).contains(filter) {
                return true;
            }
            start = i + 1;
        }
    }
    return false;
}

fn test_filter_cached(
    m: &mf::Manifest,
    tdir_out: str,
    cx: &BuildCtx,
    filter: str,
    out_src: &mut String,
    matched: &mut Vector<String>,
) i32 {
    let mut rels = Vector::<String>::new();
    walk_files(&m.test_dir, m.test_dir.len(), &mut rels);
    rels.sort();
    let mut spc_rels = Vector::<String>::new();
    for i in 0..rels.len() {
        if rels.at(i).as_str().ends_with(".spc") {
            spc_rels.push(rels.at(i).clone());
        }
    }
    if spc_rels.len() == 0 {
        eprintln("test: no .spc files under {}/", m.test_dir.as_str());
        return 1;
    }
    let hdr = format(
        "v1 {} {} {}",
        cx.target,
        m.arch,
        if cx.bootstrap_tags {
            1
        } else {
            0
        },
    );
    let idxp = loader::join2(tdir_out, ".test_index");
    let mut cached = Map::<String, TestIndexEntry>::new();
    let cached_n = load_test_index(&idxp, &hdr, &mut cached);

    let mut tpref = String::new();
    push_module_path(&mut tpref, &m.test_dir);
    tpref.push_str("::");

    let mut entries = Vector::<TestIndexEntry>::with_capacity(spc_rels.len());
    let mut dirty_idx = Vector::<usize>::new();
    let mut dirty_src = String::from_str("// generated by `super-c test` -- do not edit\n");

    for i in 0..spc_rels.len() {
        let rel = spc_rels.at(i).as_str();
        let fp = loader::join2(&m.test_dir, rel);
        let (mt, sz) = switch fs::stat(&fp) {
            Ok(md) => (md.modified_ns, md.size),
            Err(_) => (0i64, 0u64),
        };
        let mut mp = String::new();
        push_module_path(&mut mp, &m.test_dir);
        mp.push_str("::");
        push_module_path(&mut mp, rel.slice(0, rel.len() - 4));
        let mut hit = false;
        let mut hit_names = String::new();
        if mt != 0 {
            let rel_key = String::from_str(rel);
            if let Some(ce) = cached.get(&rel_key) {
                if ce.mtime_ns == mt && ce.size == sz && ce.mod_path.as_str() == mp.as_str() {
                    hit = true;
                    hit_names = ce.names.clone();
                }
            }
        }
        let ei = entries.len();
        entries.push(
            TestIndexEntry {
                rel: String::from_str(rel),
                mtime_ns: mt,
                size: sz,
                mod_path: mp.clone(),
                names: hit_names,
            },
        );
        if !hit {
            dirty_idx.push(ei);
            dirty_src.push_str("import ");
            dirty_src.push_str(&mp);
            dirty_src.push_str(";\n");
        }
    }

    if dirty_idx.len() != 0 {
        let scanp = loader::join2(&m.out_dir, "test_scan.spc");
        if !write_file(&scanp, &dirty_src) {
            eprintln("test: cannot write '{}'", scanp.as_str());
            return 1;
        }
        let p = suite_scan(&scanp, loader::dirname_of(&m.root), cx, m.arch);
        if !p.ok {
            return 1;
        }
        let mut scanned = Map::<String, String>::new();
        test_collect_module_names(&p, &tpref, &mut scanned);
        for k in 0..dirty_idx.len() {
            let ei = dirty_idx[k];
            let mp_key = entries.at(ei).mod_path.clone();
            if let Some(ns) = scanned.get(&mp_key) {
                entries.index_mut(ei).names = ns.clone();
            }
        }
    }

    if dirty_idx.len() != 0 || entries.len() != cached_n {
        let mut body = String::new();
        body.push_str(&hdr);
        body.push_byte(b'\n');
        for i in 0..entries.len() {
            let e = entries.at(i);
            body.format_into(
                "{}\t{}\t{}\t{}\t{}\n",
                e.rel.as_str(),
                e.mtime_ns,
                e.size,
                e.mod_path.as_str(),
                e.names.as_str(),
            );
        }
        mkdir_p(tdir_out);
        let _ = write_file_atomic(&idxp, &body);
    }

    out_src.clear();
    out_src.push_str("// generated by `super-c test` -- do not edit\n");
    for i in 0..entries.len() {
        let e = entries.at(i);
        if test_names_match(&e.names, filter) {
            out_src.push_str("import ");
            out_src.push_str(&e.mod_path);
            out_src.push_str(";\n");
            matched.push(e.mod_path.clone());
        }
    }
    if matched.len() == 0 {
        eprintln("test: no test name contains '{}'", filter);
        return 1;
    }
    return 0;
}

fn mod_path_to_file(mp: str) String {
    let mut out = String::with_capacity(mp.len() + 4);
    let mut i: usize = 0;
    while i < mp.len() {
        if i + 1 < mp.len() && mp[i] == b':' && mp[i + 1] == b':' {
            out.push_byte(b'/');
            i += 2;
        } else {
            out.push_byte(mp[i]);
            i += 1;
        }
    }
    out.push_str(".spc");
    return out;
}

fn can_reuse_test_root(rootp: str, tbin: str, bin_ref: str, needed: &Vector<String>) bool {
    if !is_file(tbin) {
        return false;
    }
    let tbin_mt = file_mtime_ns(tbin);
    if tbin_mt == 0 {
        return false;
    }
    if bin_ref.len() != 0 && file_mtime_ns(bin_ref) > tbin_mt {
        return false;
    }
    let ro = loader::read_file(rootp);
    if ro.is_none() {
        return false;
    }
    let raw = ro.unwrap();
    let mut existing = Set::<String>::new();
    let mut existing_list = Vector::<String>::new();
    for line in raw.as_str().lines() {
        if line.starts_with("import ") && line.ends_with(";") {
            let mp = line.slice(7, line.len() - 1);
            let s = String::from_str(mp);
            if !existing.contains(&s) {
                existing.insert(s.clone());
                existing_list.push(s);
            }
        }
    }
    let mut need_set = Set::<String>::new();
    for i in 0..needed.len() {
        let mp = needed.at(i);
        if !existing.contains(mp) {
            return false;
        }
        need_set.insert(mp.clone());
    }
    for i in 0..existing_list.len() {
        let mp = existing_list.at(i);
        if need_set.contains(mp) {
            continue;
        }
        let fp = mod_path_to_file(mp.as_str());
        let mt = file_mtime_ns(&fp);
        if mt == 0 || mt > tbin_mt {
            return false;
        }
    }
    return true;
}

fn bench_collect(p: &loader::Package, prefix: str, out: &mut Vector<String>) bool {
    let n = p.modules.len();
    for m in 0..n {
        if !p.modules[m].has_ast || p.modules[m].prelude {
            continue;
        }
        let mid = m as ModuleId;
        let path = p.modules[m].path.as_str();
        if !path.starts_with(prefix) {
            continue;
        }
        let src = p.modules[m].source.as_str();
        let a = p.module_ast_const(mid);
        let items = a.at_const(a.root).as_data.program.items;
        for i in 0..items.len {
            let id = a.list(items)[i as usize];
            let at = switch a.attr_ref(id, AttrKind::ATTR_BENCH) {
                Some(at) => *at,
                None => {
                    continue;
                },
            };
            let fnode = a.at_const(id);
            if fnode.kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            if a.ext(id).function.vis != VIS_PUB {
                let sp = fnode.span;
                eprintln(
                    "bench: '@bench' function at {}:{} must be 'pub' -- the generated runner calls it from another module",
                    path,
                    sp.start,
                );
                return false;
            }
            let nm = a.at_const(a.ext_name(id)).as_data.name.text;
            let mut entry = String::new();
            if at.arg != 0 {
                entry.push_byte(b'-');
            }
            entry.push_str(path);
            entry.push_str("::");
            entry.push_str(src.slice(nm.start as usize, nm.end as usize));
            out.push(entry);
        }
    }
    return true;
}

fn bench_run_root(found: &Vector<String>, prefix: str, build_id: str, flags: str, out: &mut String) {
    out.push_str("// generated by `super-c bench` -- do not edit\n");
    let mut seen = Vector::<String>::new();
    for i in 0..found.len() {
        let raw = found.at(i).as_str();
        let full = if raw[0] == b'-' {
            raw.slice(1, raw.len())
        } else {
            raw
        };
        let mut cut: usize = 0;
        for k in 0..full.len() {
            if k + 1 < full.len() && full[k] == b':' && full[k + 1] == b':' {
                cut = k;
            }
        }
        if cut == 0 {
            continue;
        }
        let modpath = full.slice(0, cut);
        if contains(&seen, modpath) {
            continue;
        }
        seen.push(String::from_str(modpath));
        out.push_str("import ");
        out.push_str(modpath);
        out.push_str(";\n");
    }

    out.push_str("import std::testing::bench as __bench;\n\nfn main(argv: Vector<str>) i32 {\n    __bench::begin(\"");
    out.push_str(build_id);
    out.push_str("\", \"");
    out.push_str(flags);
    out.push_str("\");\n    let mut __run = __bench::Run::new(&argv);\n");
    for i in 0..found.len() {
        let raw = found.at(i).as_str();
        let quiet = raw[0] == b'-';
        let full = if quiet {
            raw.slice(1, raw.len())
        } else {
            raw
        };
        let name = if full.starts_with(prefix) {
            full.slice(prefix.len(), full.len())
        } else {
            full
        };
        out.push_str("    if __run.wants(\"");
        out.push_str(name);
        out.push_str("\") {\n        let mut __b = __bench::Bencher::new(\"");
        out.push_str(name);
        out.push_str("\");\n        ");
        out.push_str(full);
        out.push_str("(&mut __b);\n        let __code = __run.done(&mut __b, ");
        out.push_str(
            if quiet {
                "true"
            } else {
                "false"
            },
        );
        out.push_str(");\n        if __code >= 0 {\n            return __code;\n        }\n    }\n");
    }
    out.push_str("    return __run.end();\n}\n");
}

fn read_bench_file(path: str, out: &mut String) bool {
    let rf = fs::open(path, fs::OpenOptions { read: true });
    if rf.is_err() {
        return false;
    }
    let mut f = rf.unwrap();
    let mut buf = Array::<u8, 8192>::new();
    let max_bytes: usize = 64 * 1024 * 1024;
    for _ in 0..8193 {
        switch f.read(buf.as_mut_slice()[0..8192]) {
            Ok(n) => {
                if n == 0 {
                    return true;
                }
                if out.len() + n > max_bytes {
                    return false;
                }
                for i in 0..n {
                    out.push_byte(buf[i]);
                }
            },
            Err(_) => {
                return false;
            },
        }
    }
    return false;
}

fn json_find_str<'a>(obj: str<'a>, key: str) str<'a> {
    let mut pat = String::with_capacity(key.len() + 4);
    pat.push_byte(b'"');
    pat.push_str(key);
    pat.push_str("\":\"");
    let pos = obj.find(&pat);
    if pos < 0 {
        return "";
    }
    let start = pos as usize + pat.len();
    let mut i = start;
    while i < obj.len() {
        let c = obj[i];
        if c == b'\\' && i + 1 < obj.len() {
            i += 2;
            continue;
        }
        if c == b'"' {
            return obj.slice(start, i);
        }
        i += 1;
    }
    return "";
}

fn json_find_num(obj: str, key: str) (bool, f64) {
    let mut pat = String::with_capacity(key.len() + 3);
    pat.push_byte(b'"');
    pat.push_str(key);
    pat.push_str("\":");
    let pos = obj.find(&pat);
    if pos < 0 {
        return false, 0.0;
    }
    let mut i = pos as usize + pat.len();
    while i < obj.len() && (obj[i] == b' ' || obj[i] == b'\t') {
        i += 1;
    }
    let start = i;
    while i < obj.len() {
        let c = obj[i];
        let ok_ch = c >= b'0' && c <= b'9' || c == b'-' || c == b'+' || c == b'.' || c == b'e' || c == b'E';
        if !ok_ch {
            break;
        }
        i += 1;
    }
    if i == start {
        return false, 0.0;
    }
    return switch obj.slice(start, i).parse_f64() {
        Some(v) => (true, v),
        None => (false, 0.0),
    };
}

fn json_find_nested_num(obj: str, outer: str, inner: str) (bool, f64) {
    let mut pat = String::with_capacity(outer.len() + 4);
    pat.push_byte(b'"');
    pat.push_str(outer);
    pat.push_str("\":{");
    let pos = obj.find(&pat);
    if pos < 0 {
        return false, 0.0;
    }
    let start = pos as usize + pat.len() - 1;
    let mut depth: i32 = 0;
    let mut i = start;
    while i < obj.len() {
        let c = obj[i];
        if c == b'{' {
            depth += 1;
        } else if c == b'}' {
            depth -= 1;
            if depth == 0 {
                return json_find_num(obj.slice(start, i + 1), inner);
            }
        }
        i += 1;
    }
    return false, 0.0;
}

// Single benchmark measurement parsed from `super-c bench` output for baseline comparison tables.
struct BenchMetric {
    pub name: String,
    pub wall_ms: f64,
    pub mcyc: f64,
}

fn parse_bench_records(text: str, out: &mut Vector<BenchMetric>) {
    if text.contains("\"v\":3") {
        let lane = json_find_str(text, "lane");
        let mpos = text.find("\"modes\":[");
        if mpos < 0 {
            return;
        }
        let mut i = mpos as usize + 9;
        while i < text.len() {
            while i < text.len() && text[i] != b'{' && text[i] != b']' {
                i += 1;
            }
            if i >= text.len() || text[i] == b']' {
                break;
            }
            let obj_start = i;
            let mut depth: i32 = 0;
            let mut in_str = false;
            while i < text.len() {
                let c = text[i];
                if in_str {
                    if c == b'\\' && i + 1 < text.len() {
                        i += 2;
                        continue;
                    }
                    if c == b'"' {
                        in_str = false;
                    }
                } else if c == b'"' {
                    in_str = true;
                } else if c == b'{' {
                    depth += 1;
                } else if c == b'}' {
                    depth -= 1;
                    if depth == 0 {
                        i += 1;
                        break;
                    }
                }
                i += 1;
            }
            let obj = text.slice(obj_start, i);
            let (ok_j, jv) = json_find_num(obj, "jobs");
            let (ok_w, wv) = json_find_nested_num(obj, "wall_ms", "median");
            let (ok_m, mv) = json_find_nested_num(obj, "mcyc", "median");
            if ok_j && ok_w {
                let mut nm = String::from_str(
                    if lane.len() != 0 {
                        lane
                    } else {
                        "bench"
                    },
                );
                nm.format_into(" (jobs={})", jv as i64);
                out.push(
                    BenchMetric {
                        name: nm,
                        wall_ms: wv,
                        mcyc: if ok_m {
                            mv
                        } else {
                            -1.0
                        },
                    },
                );
            }
        }
        return;
    }
    let mut start: usize = 0;
    while start < text.len() {
        let mut end = start;
        while end < text.len() && text[end] != b'\n' {
            end += 1;
        }
        let line = text.slice(start, end);
        start = if end < text.len() {
            end + 1
        } else {
            text.len()
        };
        let nm = json_find_str(line, "name");
        if nm.len() == 0 {
            continue;
        }
        let (ok_w, wv) = json_find_nested_num(line, "ms", "median");
        if !ok_w {
            continue;
        }
        let (ok_m, mv) = json_find_num(line, "mcyc_per_round");
        out.push(
            BenchMetric {
                name: String::from_str(nm),
                wall_ms: wv,
                mcyc: if ok_m {
                    mv
                } else {
                    -1.0
                },
            },
        );
    }
}

fn print_bench_against(against_path: str, base_text: str, cur_text: str) {
    let mut base = Vector::<BenchMetric>::new();
    let mut cur = Vector::<BenchMetric>::new();
    parse_bench_records(base_text, &mut base);
    parse_bench_records(cur_text, &mut cur);
    println("\ncomparison against {}:", against_path);
    unsafe stdio::printf(
        "  %-34s %10s %10s %10s %9s %10s\n".ptr() as *const char,
        "benchmark".ptr() as *const char,
        "base ms".ptr() as *const char,
        "cur ms".ptr() as *const char,
        "delta ms".ptr() as *const char,
        "delta %".ptr() as *const char,
        "mcyc %".ptr() as *const char,
    );
    let mut matched: usize = 0;
    for ci in 0..cur.len() {
        let cm = cur.at(ci);
        let mut bi = base.len();
        for k in 0..base.len() {
            if base.at(k).name.as_str() == cm.name.as_str() {
                bi = k;
                break;
            }
        }
        if bi >= base.len() {
            continue;
        }
        matched += 1;
        let bm = base.at(bi);
        let diff = cm.wall_ms - bm.wall_ms;
        let pct = if bm.wall_ms != 0.0 {
            diff / bm.wall_ms * 100.0
        } else {
            0.0
        };
        if bm.mcyc > 0.0 && cm.mcyc > 0.0 {
            let mpct = (cm.mcyc - bm.mcyc) / bm.mcyc * 100.0;
            unsafe stdio::printf(
                "  %-34.*s %10.3f %10.3f %+10.3f %+8.2f%% %+9.2f%%\n".ptr() as *const char,
                cm.name.len() as i32,
                cm.name.as_str().ptr() as *const char,
                bm.wall_ms,
                cm.wall_ms,
                diff,
                pct,
                mpct,
            );
        } else {
            unsafe stdio::printf(
                "  %-34.*s %10.3f %10.3f %+10.3f %+8.2f%% %10s\n".ptr() as *const char,
                cm.name.len() as i32,
                cm.name.as_str().ptr() as *const char,
                bm.wall_ms,
                cm.wall_ms,
                diff,
                pct,
                "n/a".ptr() as *const char,
            );
        }
    }
    if matched == 0 {
        println("  (no matching benchmarks found in baseline)");
    }
}

pub(package) fn manifest_bench(m: &mf::Manifest, profile: str, no_run: bool, filter: str, against: str, cx: &BuildCtx) i32 {
    let mut base_text = String::new();
    if against.len() != 0 && !read_bench_file(against, &mut base_text) {
        eprintln("bench: cannot read baseline '{}'", against);
        return 1;
    }
    let mut nolint = *cx;
    nolint.lint = false;
    if !is_dir(&m.bench_dir) {
        eprintln("bench: no {}/ directory next to src/", m.bench_dir.as_str());
        return 1;
    }
    let mut bpref = String::new();
    push_module_path(&mut bpref, &m.bench_dir);
    bpref.push_str("::");
    let mut listing = String::new();
    let nmods = suite_import_root(&m.bench_dir, "bench", &mut listing);
    if nmods == 0 {
        eprintln("bench: no .spc files under {}/", m.bench_dir.as_str());
        return 1;
    }
    mkdir_p(&m.out_dir);
    let scanp = loader::join2(&m.out_dir, "bench_scan.spc");
    if !write_file(&scanp, &listing) {
        eprintln("bench: cannot write '{}'", scanp.as_str());
        return 1;
    }
    let p = suite_scan(&scanp, loader::dirname_of(&m.root), cx, m.arch);
    let mut found = Vector::<String>::new();
    if !p.ok || !bench_collect(&p, &bpref, &mut found) {
        return 1;
    }
    if found.len() == 0 {
        eprintln("bench: no '@bench' functions under {}/", m.bench_dir.as_str());
        return 1;
    }
    if filter.len() != 0 {
        let mut kept = Vector::<String>::new();
        for i in 0..found.len() {
            let e = found.at(i).as_str();
            let quiet = if e[0] == b'-' {
                1 as usize
            } else {
                0 as usize
            };
            if e.slice(quiet + bpref.len(), e.len()).contains(filter) {
                kept.push(String::from_str(e));
            }
        }
        if kept.len() == 0 {
            eprintln("bench: no benchmark name contains '{}'", filter);
            return 1;
        }
        found = kept;
    }
    let build_id = git_build_id(".", &m.out_dir);
    let prof_name = if profile.len() != 0 {
        profile
    } else {
        "bench"
    };
    let mut flags = String::from_str(prof_name);
    let pi = m.profile_index(prof_name);
    if pi >= 0 {
        let prof = m.profiles.at(pi as usize);
        flags.format_into(" opt-level={} debug={}", prof.opt, prof.debug);
    }
    for i in 0..flags.len() {
        if flags.as_str()[i] == b'"' || flags.as_str()[i] == b'\\' {
            flags.set_byte(i, b' ');
        }
    }
    let mut rootsrc = String::new();
    bench_run_root(&found, &bpref, &build_id, &flags, &mut rootsrc);
    let genp = loader::join2(&m.out_dir, "bench_root.spc");
    if !write_file(&genp, &rootsrc) {
        eprintln("bench: cannot write '{}'", genp.as_str());
        return 1;
    }
    let rootp = genp.as_str();
    let sub = loader::join2("bench", prof_name);
    let leaf = exe_name("bench-bin", cx.target);
    let bin = loader::join2(&m.out_dir, &leaf);
    let rc = engine_build(m, prof_name, rootp, ".", loader::dirname_of(&m.root), &sub, &bin, &nolint, 0, null);
    if rc != 0 || no_run {
        return rc;
    }
    return bench_exec_and_compare(&bin, &m.out_dir, against, &base_text);
}

fn bench_exec_and_compare(bin: str, out_dir: str, against: str, base_text: str) i32 {
    let mut ra = Vector::<String>::new();
    ra.push(String::from_str(bin));
    if against.len() == 0 {
        return exec_args(&ra, "");
    }
    let is_v3 = base_text.contains("\"v\":3");
    let env_key = if is_v3 {
        "SC_BENCH_OUT"
    } else {
        "SC_BENCH_LOG"
    };
    let tmp_log = loader::join2(out_dir, "bench-against-cur.json");
    let _ = fs::unlink(&tmp_log);
    let prev_env = env::get(env_key).unwrap_or(None);
    let _ = unsafe env::set(env_key, &tmp_log);
    let run_rc = exec_args(&ra, "");
    switch &prev_env {
        Some(pv) => {
            let _ = unsafe env::set(env_key, pv.as_str());
        },
        None => {
            let _ = unsafe env::unset(env_key);
        },
    }
    let mut cur_text = String::new();
    let got_cur = read_bench_file(&tmp_log, &mut cur_text);
    let _ = fs::unlink(&tmp_log);
    if run_rc != 0 {
        return run_rc;
    }
    if !got_cur || cur_text.len() == 0 {
        eprintln("bench: no benchmark JSON output produced to compare against '{}'", against);
        return 1;
    }
    if !is_v3 {
        if let Some(user_log) = &prev_env {
            let rf = fs::open(user_log.as_str(), fs::OpenOptions { write: true, create: true, append: true });
            if let Ok(mut uf) = rf {
                let _ = uf.write_all(str_bytes(&cur_text));
            }
        }
    }
    print_bench_against(against, base_text, &cur_text);
    return 0;
}

pub(package) fn script_bench(
    file: str,
    out_bin: str,
    profile: str,
    no_run: bool,
    filter: str,
    against: str,
    out_dir: str,
    arch: i32,
    opt: i32,
    cg_on: u64,
    cg_off: u64,
    target_cpu: str,
    cx: &BuildCtx,
) i32 {
    let mut base_text = String::new();
    if against.len() != 0 && !read_bench_file(against, &mut base_text) {
        eprintln("bench: cannot read baseline '{}'", against);
        return 1;
    }
    let mut m = mf::builtins_only();
    m.arch = arch;
    m.target = cx.target;
    m.override_profiles(opt, cg_on, cg_off);
    if target_cpu.len() != 0 {
        m.target_cpu = String::from_str(target_cpu);
    }
    if out_dir.len() != 0 {
        m.out_dir = String::from_str(out_dir);
    } else if m.out_dir.len() == 0 {
        m.out_dir = String::from_str("build");
    }
    let dir = loader::dirname_of(file);
    let alt = if is_dir("src") {
        "src"
    } else {
        dir
    };
    let mut nolint = *cx;
    nolint.lint = false;
    let p = suite_scan(file, alt, cx, m.arch);
    if !p.ok || p.modules.len() == 0 {
        return 1;
    }
    let mod_path = p.modules[0].path.as_str();
    let mut bpref = String::from_str(mod_path);
    bpref.push_str("::");
    let mut found = Vector::<String>::new();
    if !bench_collect(&p, mod_path, &mut found) {
        return 1;
    }
    if found.len() == 0 {
        eprintln("bench: no '@bench' functions found in '{}'", file);
        return 1;
    }
    if filter.len() != 0 {
        let mut kept = Vector::<String>::new();
        for i in 0..found.len() {
            let e = found.at(i).as_str();
            let quiet = if e[0] == b'-' {
                1 as usize
            } else {
                0 as usize
            };
            let nm = if e.slice(quiet, e.len()).starts_with(&bpref) {
                e.slice(quiet + bpref.len(), e.len())
            } else {
                e.slice(quiet, e.len())
            };
            if nm.contains(filter) {
                kept.push(String::from_str(e));
            }
        }
        if kept.len() == 0 {
            eprintln("bench: no benchmark name contains '{}'", filter);
            return 1;
        }
        found = kept;
    }
    mkdir_p(&m.out_dir);
    let build_id = git_build_id(dir, &m.out_dir);
    let prof_name = if profile.len() != 0 {
        profile
    } else {
        "bench"
    };
    let mut flags = String::from_str(prof_name);
    let pi = m.profile_index(prof_name);
    if pi >= 0 {
        let prof = m.profiles.at(pi as usize);
        flags.format_into(" opt-level={} debug={}", prof.opt, prof.debug);
    }
    for i in 0..flags.len() {
        if flags.as_str()[i] == b'"' || flags.as_str()[i] == b'\\' {
            flags.set_byte(i, b' ');
        }
    }
    let mut rootsrc = String::new();
    bench_run_root(&found, &bpref, &build_id, &flags, &mut rootsrc);
    let genp = loader::join2(&m.out_dir, "bench_root.spc");
    if !write_file(&genp, &rootsrc) {
        eprintln("bench: cannot write '{}'", genp.as_str());
        return 1;
    }
    let sub = loader::join2("bench", prof_name);
    let bin = if out_bin.len() != 0 {
        exe_name(out_bin, cx.target)
    } else {
        let leaf = exe_name("bench-bin", cx.target);
        loader::join2(&m.out_dir, &leaf)
    };
    let rc = engine_build(&m, prof_name, &genp, dir, alt, &sub, &bin, &nolint, 0, null);
    if rc != 0 || no_run {
        return rc;
    }
    return bench_exec_and_compare(&bin, &m.out_dir, against, &base_text);
}

pub(package) fn manifest_tools(m: &mf::Manifest, args: Slice<str>, cx: &BuildCtx) i32 {
    if PLATFORM == Platform::Wasm {
        eprintln("tools: the tool compiler runs as a process, which WASI does not have");
        return 1;
    }
    let mut cpath = String::new();
    push_module_path(&mut cpath, &m.tools_compiler);
    let mut root = String::new();
    root.format_into("import {}::src::api::cli as compiler;\n", cpath.as_str());
    if m.tools.len() != 0 {
        root.format_into("import {}::src::api::analysis as an;\n", cpath.as_str());
    }
    if m.hooks.len() != 0 {
        root.format_into("import {}::src::api::build as bld;\n", cpath.as_str());
    }
    let nt = m.tools.len();
    for k in 0..nt + m.hooks.len() {
        let t = if k < nt {
            m.tools.at(k).as_str()
        } else {
            m.hooks.at(k - nt).as_str()
        };
        if !t.ends_with(".spc") || file_mtime(t) == 0 {
            eprintln("tools: [tools] module '{}' is no .spc file of the project", t);
            return 1;
        }
        let mut mp = String::new();
        push_module_path(&mut mp, t.slice(0, t.len() - 4));
        root.format_into("import {} as t{};\n", mp.as_str(), k);
    }
    if nt != 0 {
        root.push_str("\n// The project's analyzers, after the compiler's own lint.\nfn tools(std_dir: str) i32 {\n");
        root.push_str("    let mut list = Vector::<Box<dyn an::Analyzer>>::new();\n");
        for k in 0..nt {
            root.format_into(
                "    let mut v{} = t{}::analyzers();\n    v{}.reverse();\n    while let Some(a) = v{}.pop() {{\n        list.push(a);\n    }}\n",
                k,
                k,
                k,
                k,
            );
        }
        root.push_str("    return an::lint_tools(std_dir, \".\", list);\n}\n");
    }
    root.push_str("\nfn main(args: Vector<str>) i32 {\n");
    if m.hooks.len() != 0 {
        root.push_str("    let mut hooks = Vector::<Box<dyn bld::Hook>>::new();\n");
        for k in nt..nt + m.hooks.len() {
            root.format_into(
                "    let mut v{} = t{}::hooks();\n    v{}.reverse();\n    while let Some(h) = v{}.pop() {{\n        hooks.push(h);\n    }}\n",
                k,
                k,
                k,
                k,
            );
        }
        root.push_str(
            "    let _installed = switch bld::install(hooks) {\n        Ok(i) => i,\n        Err(e) => {\n            eprintln(\"error: {}\", e.message.as_str());\n            return 1;\n        },\n    };\n",
        );
    }
    if nt != 0 {
        root.push_str("    let rc = compiler::run(args, Option::<compiler::LintTools>::Some(tools));\n");
    } else {
        root.push_str("    let rc = compiler::run(args, Option::<compiler::LintTools>::None);\n");
    }
    root.push_str("    return rc;\n}\n");
    mkdir_p(&m.out_dir);
    let genp = loader::join2(&m.out_dir, "tools_root.spc");
    if !file_eq(&genp, &root) {
        if !write_file(&genp, &root) {
            eprintln("tools: cannot write '{}'", genp.as_str());
            return 1;
        }
    }
    let mut nolint = *cx;
    nolint.lint = false;
    let leaf = exe_name("tools-super-c", cx.target);
    let bin = loader::join2(&m.out_dir, &leaf);
    let rc = engine_build(m, "debug", &genp, ".", loader::dirname_of(&m.root), "tools", &bin, &nolint, 0, null);
    if rc != 0 {
        return rc;
    }
    if unsafe env::set("SC_TOOLS_RUN", "1").is_err() || unsafe env::set("SC_STD_DIR", cx.std_dir).is_err() {
        eprintln("tools: cannot set the tool compiler's environment");
        return 1;
    }
    let mut ra = Vector::<String>::with_capacity(args.len());
    ra.push(bin.clone());
    for i in 1..args.len() {
        ra.push(String::from_str(args[i]));
    }
    return exec_args(&ra, "");
}

pub(package) fn manifest_run(m: &mf::Manifest, name: str, profile: str, cx: &BuildCtx) i32 {
    let ci = m.command_index(name);
    if ci < 0 {
        eprintln("run: no command '{}' in build.toml", name);
        return 1;
    }
    let c = m.commands.at(ci as usize);
    if c.needs_build {
        let rc = manifest_build(m, profile, "", "", cx);
        if rc != 0 {
            return rc;
        }
    }
    for e in 0..c.env_k.len() {
        let k = c.env_k.at(e).as_str();
        if unsafe env::set(k, c.env_v.at(e).as_str()).is_err() {
            eprintln("command: cannot set environment variable '{}'", k);
            return 1;
        }
    }
    for i in 0..c.run.len() {
        let rc = run_line(c.run.at(i).as_str());
        if rc != 0 {
            return rc;
        }
    }
    return 0;
}

pub(package) fn run_line(line: str) i32 {
    if !process_allowed(line) {
        return -1;
    }
    let sh: [str; 3] = ["sh", "-c", line];
    let none: [str; 0] = [];
    let mut cmd = if PLATFORM == Platform::Windows {
        process::Command::new(none)
    } else {
        process::Command::new(sh)
    };
    if PLATFORM == Platform::Windows {
        cmd.command_line = Some(line);
    } else {
        cmd.program = Some("/bin/sh");
    }
    return wait_code(process::spawn(cmd));
}

pub(package) fn wait_code(c: Result<process::Child, IoError>) i32 {
    if c.is_err() {
        return -1;
    }
    let mut child = c.unwrap();
    return switch child.wait() {
        Ok(Code(code)) => code,
        _ => -1,
    };
}

pub(package) fn manifest_clean(m: &mf::Manifest, full: bool) i32 {
    if !full {
        sweep(m, time::now(), true);
        return 0;
    }
    let _ = fs::remove_all(&m.out_dir);
    let trees = root_trees(m);
    for i in 0..trees.len() {
        rm_root_tree(trees.at(i).as_str());
    }
    return 0;
}
