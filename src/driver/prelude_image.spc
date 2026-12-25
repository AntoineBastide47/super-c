// Checked std prelude serialization and `<cache>/.prelude` image cache.
// Serializes post-prelude `Package` and `Interp` state so cached and freshly checked builds
// continue stage 2 identically. Images key on `(settings hash, compiler_id)` and validate
// against recorded std file hashes/mtimes and directory listings; `sweep` prunes stale entries.
import module::loader as loader;
import std::platform::fs;
import ir::interp as iri;
import ast::ast as *;
import build_system::objcache as ocache;
import build_system::manifest as bman;
import driver::util as *;
import utils::persist as *;

// Format version; bump whenever any persisted struct layout changes.
const IMAGE_VER: u64 = 14;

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
    h = skey_mix(h, p.cg_on & (bman::CG_BLOCK_COUNTS | bman::CG_BRANCH_HINTS | bman::CG_SAMPLE_PROFILE));
    h = skey_mix(h, p.bootstrap as u64);
    h = mix_str(h, p.profile_name());
    h = skey_mix(h, p.profiles.len() as u64);
    for i in 0..p.profiles.len() {
        h = mix_str(h, p.profiles.at(i).as_str());
    }
    // Type-table hash buckets depend on `TS_COLLIDE`.
    return skey_mix(h, (unsafe TS_COLLIDE) as u64);
}

const fn mix_str(h: u64, s: str) u64 {
    return skey_mix(fnv_cont(h, s), s.len() as u64);
}

/// Return `compiler_id()` for cache keying, or 0 when `dir` is empty (caching disabled).
pub(package) fn cache_id(dir: str) u64 {
    if dir.len() == 0 {
        return 0;
    }
    return compiler_id();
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
    pub(package) exe: String, // compiler binary path that produced the image
    pub(package) files: Vector<String>,
    pub(package) file_ids: Vector<u64>, // content/stat fingerprints aligned with `files`
    pub(package) file_mts: Vector<i64>, // mtimes aligned with `files`
    pub(package) taken: i64, // wall-clock timestamp when the snapshot was captured
    pub(package) dirs: Vector<String>,
    pub(package) dir_ids: Vector<u64>, // directory listing fingerprints aligned with `dirs`
}

fn deps_of(q: &loader::Package, std_dir: str, std_id: u64, taken: i64) Deps {
    let mut d = Deps { exe: loader::real_path_of(exe_path().as_str()), taken: taken };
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

// Process-local memoization cache for file, executable, and directory fingerprints during image checks.
struct Ids {
    files: Map<String, u64>,
    exes: Map<String, u64>,
    dirs: Map<String, u64>,
}

extend Ids {
    fn new() Ids {
        return Ids {
            files: Map::<String, u64>::new(),
            exes: Map::<String, u64>::new(),
            dirs: Map::<String, u64>::new(),
        };
    }

    fn exe(self: &mut Ids, path: &String) u64 {
        if !self.exes.contains_key(path) {
            self.exes.insert(path.clone(), exe_id(path.as_str()));
        }
        return *self.exes.get(path).unwrap();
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

fn save_into(q: &loader::Package, e: &iri::Interp, w: &mut Writer) {
    q.modules.save(w);
    q.mod_index.save(w);
    q.mod_chain.save(w);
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
    p.modules.load(&mut r);
    p.mod_index.load(&mut r);
    p.mod_chain.load(&mut r);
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

fn header(key: u64, cid: u64, payload: &String) Writer {
    let mut w = Writer::new();
    w.u64(IMAGE_VER);
    w.u64(key);
    w.u64(cid);
    w.u64(payload.len() as u64);
    return w;
}

/// Atomically store `img` and its dependency header in `dir`; write failures are silently ignored.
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
    let mut w = header(key, cid, img);
    deps_of(q, std_dir, std_id, taken).save(&mut w);
    w.align();
    mkdir_p(dir);
    let _ = write_file_atomic_parts(&path, &w.buf, img.as_str());
}

/// Load a validated cached image from `dir`, writing its 16-byte-aligned payload offset to `*at`.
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
    if !parse(&b, b.len(), key, cid, &mut d, at) || !deps_current(&d, &mut ids) {
        return None;
    }
    let _ = fs::set_times(&path, fs::FileTime::Now, fs::FileTime::Now);
    return Some(b);
}

fn parse(h: str, size: usize, key: u64, cid: u64, d: &mut Deps, at: &mut usize) bool {
    let mut r = Reader::new(h.ptr(), h.len());
    let ver = r.u64();
    let k = r.u64();
    let c = r.u64();
    let n = r.u64() as usize;
    d.load(&mut r);
    r.align();
    *at = h.len() - r.left();
    return r.ok && ver == IMAGE_VER && k == key && c == cid && size - *at == n;
}

const HEAD_READ: usize = 64 << 10;

const IMAGE_KEEP: usize = 5;
const IMAGE_IDLE: i64 = 86400;

// Candidate prelude image cache file retained during LRU eviction by modification time `mt`.
struct Kept {
    pub(package) name: String,
    pub(package) mt: i64,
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

/// Evict stale prelude images (mismatched version/name, changed compiler or std deps),
/// stale `.tmp` files, and images idle >= `IMAGE_IDLE` beyond the `IMAGE_KEEP` most recent.
pub(package) fn sweep(dir: str, now: i64) {
    let names = list_dir(dir, false).unwrap_or(Vector::<String>::new());
    let mut ids = Ids::new();
    let mut kept = Vector::<Kept>::new();
    for i in 0..names.len() {
        let n = names.at(i).as_str();
        let p = loader::join2(dir, n);
        let mut mt: i64 = 0;
        if n.ends_with(".tmp") {
            if now - file_mtime(&p) >= ocache::TMP_IDLE {
                let _ = fs::unlink(&p);
            }
        } else if live(&p, n, &mut ids, &mut mt) {
            kept.push(Kept { name: String::from_str(n), mt: mt });
        } else {
            let _ = fs::unlink(&p);
        }
    }
    kept.sort_by(kept_newer);
    for i in IMAGE_KEEP..kept.len() {
        if now - kept[i].mt >= IMAGE_IDLE {
            let p = loader::join2(dir, &kept.at(i).name);
            let _ = fs::unlink(&p);
        }
    }
}

fn live(path: str, name: str, ids: &mut Ids, mt: &mut i64) bool {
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
    let mut d = Deps {};
    let mut at: usize = 0;
    if !parse(&h, size as usize, key, cid, &mut d, &mut at) {
        if want == size as usize {
            return false;
        }
        let b = loader::read_file(path).unwrap_or(String::new());
        d = Deps {};
        if !parse(&b, b.len(), key, cid, &mut d, &mut at) {
            return false;
        }
    }
    return ids.exe(&d.exe) == cid && deps_current(&d, ids);
}
