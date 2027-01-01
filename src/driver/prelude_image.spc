// Checked std prelude serialization and `<cache>/.prelude` image cache.
// Serializes post-prelude `Package` and `Interp` state so cached and freshly checked builds
// continue stage 2 identically. Images key on `(settings hash, prelude_id)`, omit disk-backed
// `std` sources and rebuildable hash tables, LZ4-compress the on-disk payload, and validate
// against recorded std file hashes/mtimes and directory listings; `sweep` prunes stale entries.
import module::loader as loader;
import std::platform::fs;
import ir::interp as iri;
import ast::ast as *;
import lexer::lexer as lexer;
import build_system::objcache as ocache;
import std::compress::lz4::block as lz4;
import driver::util as *;
import utils::persist as *;

// Format version; bump whenever any persisted struct layout or wire format changes.
const IMAGE_VER: u64 = 16;
const IMAGE_LZ4: u64 = 1;

// Minimum mtime age (2 s, covering FAT timestamp granularity) before load to trust mtime without rehashing.
const SAME_SECOND: i64 = 2000000000;

/// Compute the cache key for `p`'s prelude-affecting settings and type-table hash mode.
pub(package) fn key(p: &loader::Package, std_dir: str, target: i32) u64 {
    let mut h = skey_mix(FNV_BASIS, IMAGE_VER);
    h = mix_str(h, std_dir);
    h = mix_str(h, &p.std_root);
    h = skey_mix(h, target as u64);
    h = skey_mix(h, p.arch as u64);
    h = skey_mix(h, p.features.w[0]);
    h = skey_mix(h, p.features.w[1]);
    h = skey_mix(h, p.simd_width);
    h = mix_str(h, &p.simd_dispatch);
    h = skey_mix(h, p.build_cfg);
    h = skey_mix(h, p.test_build as u64);
    h = skey_mix(h, p.bootstrap as u64);
    h = mix_str(h, p.profile_name());
    // Type-table hash buckets depend on `TS_COLLIDE`.
    return skey_mix(h, (unsafe TS_COLLIDE) as u64);
}

const fn mix_str(h: u64, s: str) u64 {
    return skey_mix(fnv_cont(h, s), s.len() as u64);
}

/// Return `prelude_id()` for cache keying, or 0 when `dir` is empty (caching disabled).
pub(package) fn cache_id(dir: str) u64 {
    if dir.len() == 0 {
        return 0;
    }
    return prelude_id();
}

fn image_path(dir: str, key: u64, cid: u64) String {
    return loader::join2(dir, image_name(key, cid).as_str());
}

fn image_name(key: u64, cid: u64) String {
    let mut name = String::new();
    ocache::hex64(key, &mut name);
    ocache::hex64(cid, &mut name);
    name.push_str(".img");
    return name;
}

/// Acquire a per-key exclusive lock inside `dir` before building a missing prelude image so
/// concurrent workers on a cold cache build each prelude once instead of racing.
pub(package) fn lock_key(dir: str, key: u64, cid: u64) Option<fs::File> {
    if PLATFORM == Platform::Wasm || dir.len() == 0 || cid == 0 {
        return None;
    }
    mkdir_p(dir);
    let mut name = String::from_str(".");
    ocache::hex64(key, &mut name);
    ocache::hex64(cid, &mut name);
    name.push_str(".lock");
    let path = loader::join2(dir, &name);
    let opened = fs::open(&path, fs::OpenOptions { read: true, write: true, create: true, mode: 0o644 });
    if opened.is_err() {
        return None;
    }
    let mut f = opened.unwrap();
    if f.lock_exclusive(600000000000u64).is_ok() {
        return Some(f);
    }
    return None;
}

pub(package) fn dir_id(dir: str) u64 {
    let mut names = Vector::<String>::new();
    let st = loader::dir_listing(dir, &mut names);
    return listing_id(st, &names);
}

const fn listing_id(st: u8, names: &Vector<String>) u64 {
    let mut h = skey_mix(FNV_BASIS, st);
    for i in 0..names.len() {
        h = mix_str(h, names.at(i).as_str());
    }
    return h;
}

// Persisted dependency manifest stored inside a prelude image for fast staleness validation.
@derive(Persist)
struct Deps {
    pub(package) files: Vector<String>,
    pub(package) file_ids: Vector<u64>, // content/stat fingerprints aligned with `files`
    pub(package) file_mts: Vector<i64>, // mtimes aligned with `files`
    pub(package) taken: i64, // wall-clock timestamp when the snapshot was captured
    pub(package) dirs: Vector<String>,
    pub(package) dir_ids: Vector<u64>, // directory listing fingerprints aligned with `dirs`
}

fn deps_of(q: &loader::Package, std_dir: str, std_id: u64, taken: i64) Deps {
    let mut d = Deps { taken: taken };
    for m in 0..q.modules.len() {
        // Synthesized build-constants module has no backing file; its content is hashed in `key`.
        if q.build_module == m as i32 {
            continue;
        }
        let f = &q.modules.at(m).file;
        d.files.push(f.clone());
        d.file_ids.push(q.modules.at(m).src_id);
        d.file_mts.push(modified_ns(f.as_str()));
    }
    d.dirs.push(String::from_str(std_dir));
    d.dir_ids.push(std_id);
    let dc = &q.dir_cache;
    for i in 0..dc.dirs.len() {
        d.dirs.push(dc.dirs.at(i).clone());
        d.dir_ids.push(listing_id(dc.state[i], dc.entries.at(i)));
    }
    return d;
}

fn modified_ns(path: str) i64 {
    if let Ok(m) = fs::stat(path) {
        return m.modified_ns;
    }
    return 0;
}

// Process-local memoization cache for file and directory fingerprints during image checks.
struct Ids {
    files: Map<String, u64>,
    dirs: Map<String, u64>,
}

extend Ids {
    fn new() Ids {
        return Ids { files: Map::<String, u64>::new(), dirs: Map::<String, u64>::new() };
    }

    fn file(self: &mut Ids, path: &String) u64 {
        if !self.files.contains_key(path) {
            self.files.insert(path.clone(), file_id(path.as_str()));
        }
        return *self.files.get(path).unwrap();
    }

    fn dir(self: &mut Ids, path: &String) u64 {
        if !self.dirs.contains_key(path) {
            self.dirs.insert(path.clone(), dir_id(path.as_str()));
        }
        return *self.dirs.get(path).unwrap();
    }
}

fn deps_current(d: &Deps, ids: &mut Ids) bool {
    for i in 0..d.files.len() {
        let mt = d.file_mts[i];
        if mt != 0 && mt <= d.taken - SAME_SECOND && modified_ns(d.files.at(i).as_str()) == mt {
            continue;
        }
        if ids.file(d.files.at(i)) != d.file_ids[i] {
            return false;
        }
    }
    for i in 0..d.dirs.len() {
        if ids.dir(d.dirs.at(i)) != d.dir_ids[i] {
            return false;
        }
    }
    return true;
}

/// Serialize `q`'s post-prelude state and `e`'s deferred checks into one contiguous byte buffer.
pub(package) fn save(q: &loader::Package, e: &iri::Interp) String {
    let mut m = Writer::sizing();
    save_into(q, e, &mut m);
    let mut w = Writer::new();
    w.buf.reserve_exact(m.len());
    save_into(q, e, &mut w);
    return replace(&mut w.buf, String::new());
}

const fn is_disk_source(m: &loader::Module) bool {
    let mp = m.path.as_str();
    return m.file.len() != 0 && m.mtime != 0 && !m.implicit_index && !m.file.as_str().ends_with("/") && mp != "__std::tuple" && mp != "__std::target";
}

fn save_module(m: &loader::Module, w: &mut Writer) {
    m.path.save(w);
    m.file.save(w);
    m.orig_src_len.save(w);
    if is_disk_source(m) {
        let base_len = if m.orig_src_len != 0xFFFFFFFF && m.orig_src_len as usize <= m.source.len() {
            m.orig_src_len as usize
        } else {
            m.source.len()
        };
        let suf = m.source.as_str().slice(base_len, m.source.len());
        w.u64(1);
        w.u64(base_len as u64);
        w.u64(suf.len() as u64);
        w.bytes(suf.ptr(), suf.len());
    } else {
        w.u64(0);
        m.source.save(w);
    }
    m.src_id.save(w);
    m.tok_id.save(w);
    m.loc_tok_id.save(w);
    m.mtime.save(w);
    m.ast.save(w);
    m.has_ast.save(w);
    m.prelude.save(w);
    m.backend.save(w);
    m.pkg.save(w);
    m.scope.save(w);
    m.implicit_index.save(w);
}

fn load_module(r: &mut Reader) loader::Module {
    let mut m = unsafe zeroed::<loader::Module>();
    m.path.load(r);
    m.file.load(r);
    m.orig_src_len.load(r);
    let disk = r.u64();
    if disk == 1 {
        let base_len = r.u64() as usize;
        let mut tail = String::new();
        tail.load(r);
        if r.ok {
            switch loader::read_file(&m.file) {
                Some(mut base) => {
                    if base.len() != base_len {
                        r.ok = false;
                    } else if tail.len() != 0 {
                        base.push_str(&tail);
                        base.pad_nul(lexer::SOURCE_PAD);
                    }
                    m.source = base;
                },
                None => {
                    r.ok = false;
                },
            }
        }
    } else if disk == 0 {
        m.source.load(r);
        if r.ok {
            m.source.pad_nul(lexer::SOURCE_PAD);
        }
    } else {
        r.ok = false;
    }
    m.src_id.load(r);
    m.tok_id.load(r);
    m.loc_tok_id.load(r);
    m.mtime.load(r);
    m.ast.load(r);
    m.has_ast.load(r);
    m.prelude.load(r);
    m.backend.load(r);
    m.pkg.load(r);
    m.scope.load(r);
    m.implicit_index.load(r);
    return m;
}

fn save_into(q: &loader::Package, e: &iri::Interp, w: &mut Writer) {
    w.u64(q.modules.len() as u64);
    for i in 0..q.modules.len() {
        save_module(q.modules.at(i), w);
    }
    q.simd_levels.save(w);
    q.simd_hwcap.save(w);
    q.build_module.save(w);
    q.build_target.save(w);
    q.core_module.save(w);
    q.core_seeded.save(w);
    w.bytes(((&q.builtin_decls[0]) as *const NodeId) as *const u8, sizeof([NodeId; loader::BT_COUNT_N]));
    q.method_used.save(w);
    q.always_methods.save(w);
    q.c_shaped.save(w);
    q.tt.deref().get_ref().save(w);
    q.pub_map.save(w);
    q.publications.save(w);
    q.tt_class.save(w);
    q.idx().save(w);
    q.lint_warnings.save(w);
    q.carry.save(w);
    q.ce_reads.get_ref().save(w);
    q.ce_vals.get_ref().save(w);
    q.ce_breads.get_ref().save(w);
    e.pending.save(w);
    e.pending_consts.save(w);
    e.pending_strict.save(w);
    e.inst_asserts.save(w);
}

/// Deserialize `img` (from `save`) into an empty package `p` and engine `e`.
/// Returns `false` on truncation or trailing bytes, leaving partial state in `p` for the caller to drop.
pub(package) fn load(p: &mut loader::Package, e: &mut iri::Interp, img: str) bool {
    let mut r = Reader::new(img.ptr(), img.len());
    let nm = r.u64() as usize;
    if !r.ok || nm > r.left() {
        return false;
    }
    p.modules = Vector::<loader::Module>::with_capacity(nm);
    p.mod_index = Map::<u64, u32>::new();
    p.mod_chain = Vector::<u32>::with_capacity(nm);
    for id in 0..nm {
        let m = load_module(&mut r);
        let h = fnv(&m.path);
        let prev = switch p.mod_index.get(&h) {
            Some(v) => *v,
            None => loader::SYM_NONE,
        };
        p.mod_chain.push(prev);
        p.mod_index.insert(h, id as u32);
        p.modules.push(m);
    }
    p.simd_levels.load(&mut r);
    p.simd_hwcap.load(&mut r);
    p.build_module.load(&mut r);
    p.build_target.load(&mut r);
    p.core_module.load(&mut r);
    p.core_seeded.load(&mut r);
    r.bytes(((&mut p.builtin_decls[0]) as *mut NodeId) as *mut u8, sizeof([NodeId; loader::BT_COUNT_N]));
    p.method_used.load(&mut r);
    p.always_methods.load(&mut r);
    p.c_shaped.load(&mut r);
    p.tt.deref_mut().get_mut().load(&mut r);
    p.pub_map.load(&mut r);
    p.publications.load(&mut r);
    p.tt_class.load(&mut r);
    p.idx_mut().load(&mut r);
    p.lint_warnings.load(&mut r);
    p.carry.load(&mut r);
    p.ce_reads.get_mut().load(&mut r);
    p.ce_vals.get_mut().load(&mut r);
    p.ce_breads.get_mut().load(&mut r);
    e.pending.load(&mut r);
    e.pending_consts.load(&mut r);
    e.pending_strict.load(&mut r);
    e.inst_asserts.load(&mut r);
    if !r.ok || r.left() != 0 {
        return false;
    }
    p.bind_types();
    p.refresh_gen_syntax();
    return true;
}

fn header(key: u64, cid: u64, raw_len: usize, flags: u64, disk_len: usize) Writer {
    let mut w = Writer::new();
    w.u64(IMAGE_VER);
    w.u64(key);
    w.u64(cid);
    w.u64(raw_len as u64);
    w.u64(flags);
    w.u64(disk_len as u64);
    return w;
}

/// Atomically store `img` (LZ4-compressed when smaller) and its dependency header in `dir`.
pub(package) fn write(
    dir: str,
    key: u64,
    cid: u64,
    q: &loader::Package,
    std_dir: str,
    std_id: u64,
    taken: i64,
    img: &String,
) {
    let path = image_path(dir, key, cid);
    let mut comp = Vector::<u8>::new();
    let mut flags: u64 = 0;
    if img.len() >= 64 {
        comp.reserve(img.len() / 2 + 16);
        lz4::compress_block_into(str_bytes(img.as_str()), &mut comp);
        if comp.len() < img.len() {
            flags = IMAGE_LZ4;
        }
    }
    let disk_len = if flags != 0 {
        comp.len()
    } else {
        img.len()
    };
    let mut w = header(key, cid, img.len(), flags, disk_len);
    deps_of(q, std_dir, std_id, taken).save(&mut w);
    w.align();
    mkdir_p(dir);
    if flags != 0 {
        let _ = write_file_atomic_parts(&path, &w.buf, unsafe str::from_raw(comp.as_ptr(), comp.len()));
    } else {
        let _ = write_file_atomic_parts(&path, &w.buf, img.as_str());
    }
}

/// Load a validated cached image from `dir`, writing its payload offset to `*at`.
/// Touches the file mtime on hit for `sweep` LRU retention; returns `None` on miss or stale deps.
pub(package) fn read(dir: str, key: u64, cid: u64, at: &mut usize) Option<String> {
    let path = image_path(dir, key, cid);
    let body = loader::read_file(&path);
    if body.is_none() {
        return None;
    }
    let b = body.unwrap();
    let mut d = Deps {};
    let mut ids = Ids::new();
    let mut raw_len: usize = 0;
    let mut flags: u64 = 0;
    let mut pay_at: usize = 0;
    if !parse(&b, b.len(), key, cid, &mut d, &mut raw_len, &mut flags, &mut pay_at) || !deps_current(&d, &mut ids) {
        return None;
    }
    let _ = fs::set_times(&path, fs::FileTime::Now, fs::FileTime::Now);
    if (flags & IMAGE_LZ4) != 0 {
        let mut dec = Vector::<u8>::new();
        dec.truncate(0);
        if lz4::decompress_block_into(str_bytes(b.as_str().slice(pay_at, b.len())), raw_len, &mut dec).is_err() {
            return None;
        }
        let mut out = String::with_capacity(dec.len());
        out.push_str(unsafe str::from_raw(dec.as_ptr(), dec.len()));
        *at = 0;
        return Some(out);
    }
    *at = pay_at;
    return Some(b);
}

fn parse(h: str, size: usize, key: u64, cid: u64, d: &mut Deps, raw_len: &mut usize, flags: &mut u64, at: &mut usize) bool {
    let mut r = Reader::new(h.ptr(), h.len());
    let ver = r.u64();
    let k = r.u64();
    let c = r.u64();
    let rl = r.u64() as usize;
    let fl = r.u64();
    let dl = r.u64() as usize;
    d.load(&mut r);
    r.align();
    *raw_len = rl;
    *flags = fl;
    *at = h.len() - r.left();
    return r.ok && ver == IMAGE_VER && k == key && c == cid && size >= *at && size - *at == dl && ((fl & IMAGE_LZ4) != 0 || dl == rl);
}

const HEAD_READ: usize = 64 << 10;

const IMAGE_KEEP: usize = 5;
const IMAGE_IDLE: i64 = 86400;
const PRELUDE_MAX_BYTES: u64 = 128 * 1024 * 1024;

// Candidate prelude image cache file retained during LRU eviction by modification time `mt`.
struct Kept {
    pub(package) name: String,
    pub(package) mt: i64,
    pub(package) size: u64,
}

const fn kept_newer(a: &Kept, b: &Kept) i32 {
    if a.mt > b.mt {
        return -1;
    }
    if a.mt < b.mt {
        return 1;
    }
    return 0;
}

/// Evict stale prelude images (mismatched version/name, changed `prelude_id` or std deps),
/// stale `.tmp` files, images idle >= `IMAGE_IDLE` beyond `IMAGE_KEEP`, and oldest entries past `PRELUDE_MAX_BYTES`.
pub(package) fn sweep(dir: str, now: i64) {
    sweep_cap(dir, now, PRELUDE_MAX_BYTES);
}

/// Same as `sweep`, with an explicit byte cap for live entries beyond `IMAGE_KEEP`.
pub(package) fn sweep_cap(dir: str, now: i64, max_bytes: u64) {
    let names = list_dir(dir, false).unwrap_or(Vector::<String>::new());
    let mut ids = Ids::new();
    let mut kept = Vector::<Kept>::new();
    let cur_pid = prelude_id();
    for i in 0..names.len() {
        let n = names.at(i).as_str();
        let p = loader::join2(dir, n);
        let mut mt: i64 = 0;
        let mut sz: u64 = 0;
        if n.ends_with(".tmp") {
            if now - file_mtime(&p) >= ocache::TMP_IDLE {
                let _ = fs::unlink(&p);
            }
        } else if live(&p, n, cur_pid, &mut ids, &mut mt, &mut sz) {
            kept.push(Kept { name: String::from_str(n), mt: mt, size: sz });
        } else {
            let _ = fs::unlink(&p);
        }
    }
    kept.sort_by(kept_newer);
    let mut total: u64 = 0;
    for i in 0..kept.len() {
        let over_idle = i >= IMAGE_KEEP && now - kept[i].mt >= IMAGE_IDLE;
        let over_cap = i >= IMAGE_KEEP && total.saturating_add(kept[i].size) > max_bytes;
        if over_idle || over_cap {
            let p = loader::join2(dir, &kept.at(i).name);
            let _ = fs::unlink(&p);
        } else {
            total = total.saturating_add(kept[i].size);
        }
    }
}

fn live(path: str, name: str, cur_pid: u64, ids: &mut Ids, mt: &mut i64, sz: &mut u64) bool {
    let opened = fs::open(path, fs::OpenOptions { read: true });
    if opened.is_err() {
        return false;
    }
    let mut f = opened.unwrap();
    let md = f.metadata();
    if md.is_err() {
        return false;
    }
    let m = md.unwrap();
    if m.kind != fs::FileKind::File {
        return false;
    }
    *mt = mtime_s(m.modified_ns);
    *sz = m.size;
    let size = m.size as i64;
    let want = (size as usize).min(HEAD_READ);
    let mut h = String::with_capacity(want);
    // Safety: `spare_mut(want)` yields `want` writable bytes; `advance_len(want)` runs only after reading all `want` bytes.
    let got = f.read_full(unsafe SliceMut::<u8> { ptr: h.spare_mut(want), len: want });
    if got.is_err() || got.unwrap() != want || f.close().is_err() {
        return false;
    }
    h.advance_len(want);
    let mut r = Reader::new(h.as_str().ptr(), h.len());
    let ver = r.u64();
    let key = r.u64();
    let cid = r.u64();
    if !r.ok || ver != IMAGE_VER || image_name(key, cid).as_str() != name {
        return false;
    }
    if cur_pid != 0 && cid != cur_pid {
        return false;
    }
    let mut d = Deps {};
    let mut raw_len: usize = 0;
    let mut flags: u64 = 0;
    let mut at: usize = 0;
    if !parse(&h, size as usize, key, cid, &mut d, &mut raw_len, &mut flags, &mut at) {
        if want == size as usize {
            return false;
        }
        let b = loader::read_file(path).unwrap_or(String::new());
        d = Deps {};
        if !parse(&b, b.len(), key, cid, &mut d, &mut raw_len, &mut flags, &mut at) {
            return false;
        }
    }
    return deps_current(&d, ids);
}
