// Shared linker infrastructure for ELF, Mach-O, PE/COFF, and Wasm linkers: file/in-memory object
// I/O, binary patching (`Img`), interned symbol tables (`SymTab`), reachability GC (`Gc`),
// partition-refinement safe ICF (`fold`/`run_fold`), Ext-TSP call-graph function ordering (`order`),
// arm64 page/line padding (`keep_pad`), and deterministic chunk-parallel relocation dispatch.

import std::platform::fs;
import std::platform::vm;
import codegen::obj as ob;
import utils::par as par;
import utils::names as nm;
import ast::ast as ast;
import std::spec::arith as arith;

pub(package) const NONE: u32 = 0xFFFFFFFF;
pub(package) const G_UNDEF: u8 = 0;
pub(package) const G_DEF: u8 = 1;
pub(package) const G_IMPORT: u8 = 2;
pub(package) const G_COMMON: u8 = 3;
pub(package) const G_SYNTH: u8 = 4;
pub(package) const LIB_NONE: u8 = 0;
pub(package) const LIB_SHARED: u8 = 1;
pub(package) const LIB_ARCHIVE: u8 = 2;
pub(package) const DEF_SKIP: u8 = 0;
pub(package) const DEF_TAKE: u8 = 1;
pub(package) const DEF_DUP: u8 = 2;

pub(package) fn read(path: str) Option<Vector<u8>> {
    let mut b = Vector::<u8>::new();
    if !read_append(path, &mut b) {
        return None;
    }
    return Some(b);
}

pub(package) fn read_append(path: str, out: &mut Vector<u8>) bool {
    let opened = fs::open(path, fs::OpenOptions { read: true });
    if opened.is_err() {
        return false;
    }
    let mut f = opened.unwrap();
    let md = f.metadata();
    if md.is_err() {
        return false;
    }
    let at0 = out.len();
    let n = md.unwrap().size as usize;
    out.resize_default(at0 + n);
    let mut at: usize = 0;
    while at < n {
        let r = f.read(out.as_mut_slice()[at0 + at..at0 + n]);
        if r.is_err() || r.unwrap() == 0 {
            out.truncate(at0);
            return false;
        }
        at += r.unwrap();
    }
    return true;
}

/// Read-only object, archive, or library input backed by `vm::Mapping` (POSIX `mmap`), an owned
/// `Vector<u8>` (in-memory compiler buffers or non-mmap platforms), or a borrowed archive slice.
pub(package) struct Input {
    ptr: *const u8,
    len: usize,
    map: Option<vm::Mapping>,
    buf: Vector<u8>,
}

extend Input {
    pub(package) fn empty() Input {
        return Input { ptr: null, len: 0, map: None, buf: Vector::<u8>::new() };
    }

    pub(package) fn from_vec(v: Vector<u8>) Input {
        if v.len() == 0 {
            return Input::empty();
        }
        let p = v.as_ptr();
        let n = v.len();
        return Input { ptr: p, len: n, map: None, buf: v };
    }

    pub(package) fn slice_view(b: []u8) Input {
        return Input {
            ptr: if b.len() == 0 {
                null
            } else {
                b.as_ptr()
            },
            len: b.len(),
            map: None,
            buf: Vector::<u8>::new(),
        };
    }

    pub(package) fn open(path: str) Option<Input> {
        switch vm::map_file_readonly(path) {
            Ok(m) => {
                let p = m.as_ptr();
                let n = m.len();
                return Some(Input { ptr: p, len: n, map: Some(m), buf: Vector::<u8>::new() });
            },
            Err(e) => {
                if e.kind == IoErrorKind::Unsupported {
                    let mut b = Vector::<u8>::new();
                    if !read_append(path, &mut b) {
                        return None;
                    }
                    return Some(Input::from_vec(b));
                }
                if e.kind == IoErrorKind::InvalidInput {
                    let st = fs::stat(path);
                    if st.is_ok() && st.unwrap().kind == fs::FileKind::File && st.unwrap().size == 0 {
                        return Some(Input::empty());
                    }
                }
                return None;
            },
        }
    }

    pub(package) fn open_err(path: str, err: &mut String) Option<Input> {
        let r = Input::open(path);
        if r.is_none() {
            err.format_into("cannot read '{}'", path);
        }
        return r;
    }

    pub(package) const fn as_slice(self: &Self) []u8 {
        if self.len == 0 {
            return ast::str_bytes("");
        }
        // Safety: `self.ptr` stays valid for `self.len` bytes across `Mapping`, owned `Vector<u8>`,
        // and non-owning archive views whose backing `Archives` outlives `self`.
        return unsafe Slice::<u8> { ptr: self.ptr, len: self.len };
    }
}

/// Collection of linker input buffers indexed by `IFile` / `ISec.file`.
pub(package) struct Inputs {
    items: Vector<Input>,
}

extend Inputs {
    pub(package) fn new() Inputs {
        return Inputs { items: Vector::<Input>::new() };
    }

    pub(package) fn open_err(self: &mut Self, path: str, err: &mut String) Option<u32> {
        let d = Input::open_err(path, err);
        if d.is_none() {
            return None;
        }
        return Some(self.push(d.unwrap()));
    }

    /// Consume in-memory object bytes for `path` from `mem` (when non-null) without copying.
    pub(package) fn take_held(self: &mut Self, mem: *mut Mem, path: str) Option<u32> {
        if mem == null {
            return None;
        }
        // Safety: caller guarantees non-null `mem` is exclusively borrowed during sequential input loading.
        let m = unsafe &mut *mem;
        if m.objs.len() == 0 {
            return None;
        }
        let key = String::from_str(path);
        switch m.objs.remove(&key) {
            Some(b) => {
                return Some(self.push(Input::from_vec(b)));
            },
            None => {
                return None;
            },
        }
    }

    pub(package) fn add_slice(self: &mut Self, b: []u8) u32 {
        return self.push(Input::slice_view(b));
    }

    fn push(self: &mut Self, inp: Input) u32 {
        let idx = self.items.len() as u32;
        self.items.push(inp);
        return idx;
    }

    pub(package) const fn len(self: &Self) usize {
        return self.items.len();
    }

    pub(package) const fn slice(self: &Self, i: usize) []u8 {
        return self.items[i].as_slice();
    }

    pub(package) fn clear_free(self: &mut Self) {
        self.items.free();
    }
}

/// In-memory object-file cache passed from compiler drivers to linkers to skip disk round-trips.
/// Entries are removed on consumption via `Inputs::take_held`.
pub(package) struct Mem {
    pub(package) objs: Map<String, Vector<u8>>,
}

extend Mem {
    pub(package) fn new() Mem {
        return Mem { objs: Map::<String, Vector<u8>>::new() };
    }
}

pub(package) fn write_out(path: str, bytes: []u8, err: &mut String) bool {
    if !write(path, bytes, 0o755) {
        err.format_into("cannot write '{}'", path);
        return false;
    }
    return true;
}

/// Write `bytes` to a fresh file at `path` with permissions `mode`. Creates missing parent
/// directories and unlinks any existing file first so running or macOS code-signed binaries keep
/// their mapped pages intact.
pub(package) fn write(path: str, bytes: []u8, mode: u32) bool {
    let mut slash: usize = 0;
    for i in 0..path.len() {
        if path[i] == b'/' || path[i] == b'\\' {
            slash = i;
        }
    }
    if slash != 0 {
        let _ = fs::mkdir_all(path.slice(0, slash));
    }
    let _ = fs::unlink(path);
    let opened = fs::open(path, fs::OpenOptions { write: true, create: true, truncate: true, mode: mode });
    if opened.is_err() {
        return false;
    }
    let mut f = opened.unwrap();
    return f.write_all(bytes).is_ok() && f.close().is_ok() && keep_mode(path, mode);
}

@platform(!wasm)
fn keep_mode(path: str, mode: u32) bool {
    return fs::set_permissions(path, mode).is_ok();
}
@platform(wasm)
const fn keep_mode(_path: str, _mode: u32) bool {
    return true;
}

@always_inline
pub(package) const fn r16(b: []u8, at: usize) u32 {
    return b[at] as u32 | b[at + 1] as u32 << 8;
}

@always_inline
pub(package) const fn r32(b: []u8, at: usize) u32 {
    return r16(b, at) | r16(b, at + 2) << 16;
}

@always_inline
pub(package) const fn r64(b: []u8, at: usize) u64 {
    return r32(b, at) as u64 | r32(b, at + 4) as u64 << 32;
}

pub(package) const fn p16(b: &mut Vector<u8>, at: usize, v: u32) {
    b[at] = (v & 0xFF) as u8;
    b[at + 1] = (v >> 8 & 0xFF) as u8;
}

pub(package) const fn p32(b: &mut Vector<u8>, at: usize, v: u32) {
    p16(b, at, v & 0xFFFF);
    p16(b, at + 2, v >> 16);
}

pub(package) const fn p64(b: &mut Vector<u8>, at: usize, v: u64) {
    p32(b, at, v as u32);
    p32(b, at + 4, (v >> 32) as u32);
}

pub(package) const fn p32s(b: &mut Vector<u8>, at: usize, ws: []u32) {
    for i in 0..ws.len() {
        p32(b, at + 4 * i, ws[i]);
    }
}

pub(package) const fn p64s(b: &mut Vector<u8>, at: usize, ws: []u64) {
    for i in 0..ws.len() {
        p64(b, at + 8 * i, ws[i]);
    }
}

pub(package) fn w16s(o: &mut Vector<u8>, ws: []u32) {
    for w in ws {
        ob::w16(o, w);
    }
}

pub(package) fn w32s(o: &mut Vector<u8>, ws: []u32) {
    for w in ws {
        ob::w32(o, w);
    }
}

pub(package) fn w64s(o: &mut Vector<u8>, ws: []u64) {
    for w in ws {
        ob::w64(o, w);
    }
}

pub(package) fn w32s_be(o: &mut Vector<u8>, ws: []u32) {
    for w in ws {
        ob::w32be(o, w);
    }
}

pub(package) fn w64s_be(o: &mut Vector<u8>, ws: []u64) {
    for w in ws {
        w32s_be(o, [(w >> 32) as u32, w as u32]);
    }
}

pub(package) fn pad_align(o: &mut Vector<u8>, a: u64) {
    ob::pad(o, align_up(o.len() as u64, a));
}

pub(package) const fn put_str_at(img: &mut Vector<u8>, at: usize, s: str) {
    for i in 0..s.len() {
        img[at + i] = s.byte_at(i);
    }
}

pub(package) const fn fill(img: &mut Vector<u8>, at: usize, len: usize, v: u8) {
    for i in at..at + len {
        img[i] = v;
    }
}

pub(package) const fn fits(v: i64, bits: u32) bool {
    return v >= -(1i64 << (bits - 1) as i64) && v < 1i64 << (bits - 1) as i64;
}

pub(package) const fn a64_page_delta(target: u64, pc: u64) i64 {
    return (target & ~0xFFFu64).wrapping_sub(pc & ~0xFFFu64) as i64 >> 12;
}

pub(package) const fn a64_adrp(insn: u32, delta: i64) u32 {
    let imm = delta as u32;
    return insn & 0x9F00001F | (imm & 3) << 29 | (imm >> 2 & 0x7FFFF) << 5;
}

pub(package) const fn a64_lo12(insn: u32, target: u64, sh: u32) u32 {
    return insn & 0xFFC003FF | (target & 0xFFF) as u32 >> sh << 10;
}

pub(package) const fn a64_branch26(insn: u32, delta: i64) u32 {
    return insn & 0xFC000000 | (delta >> 2) as u32 & 0x3FFFFFF;
}

pub(package) const fn hash_str(seed: u64, s: str) u64 {
    let mut h = seed.wrapping_mul(0x9E3779B97F4A7C15);
    for c in s.bytes() {
        h = (h ^ c as u64).wrapping_mul(0x100000001B3);
    }
    return h;
}

pub(package) const fn parse_dec(s: str) Option<u64> {
    if s.len() == 0 {
        return None;
    }
    let mut v: u64 = 0;
    for i in 0..s.len() {
        let c = s.byte_at(i);
        if c < b'0' || c > b'9' {
            return None;
        }
        v = v * 10 + (c - b'0') as u64;
    }
    return Some(v);
}

pub(package) const fn fat_arm64(b: []u8) (bool, usize, usize) {
    if b.len() < 8 || be32(b, 0) != 0xCAFEBABE {
        return (true, 0, b.len());
    }
    let n = be32(b, 4) as usize;
    for i in 0..n {
        let e = 8 + 20 * i;
        if e + 20 > b.len() {
            return (false, 0, 0);
        }
        let off = be32(b, e + 8) as usize;
        let size = be32(b, e + 12) as usize;
        if be32(b, e) == 0x0100000C && off + size <= b.len() {
            return (true, off, size);
        }
    }
    return (false, 0, 0);
}

pub(package) fn sort_reorder<T: Copy>(items: &mut Vector<T>, keys: &mut Vector<u64>) Vector<u32> {
    keys.sort();
    let n = items.len();
    let mut newix = Vector::<u32>::new();
    newix.resize_default(n);
    let mut sorted = Vector::<T>::with_capacity(n);
    for i in 0..n {
        let old = (keys[i] & 0xFFFFFFFF) as usize;
        newix[old] = i as u32;
        sorted.push(items[old]);
    }
    *items = sorted;
    return newix;
}

pub(package) const fn bsearch<F: fn(usize) bool>(mut lo: usize, mut hi: usize, pred: F) usize {
    while lo < hi {
        let mid = (lo + hi) / 2;
        if pred(mid) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

pub(package) const fn remap(o: u32, ix: &Vector<u32>) u32 {
    if o == NONE {
        return NONE;
    }
    return ix[o as usize];
}

pub(package) const fn keep_pad_step(
    b: []u8,
    off: usize,
    size: u64,
    addr: u64,
    align: u64,
    line: u64,
    is_code: bool,
    cur_at: u64,
    moved: &mut u64,
) u64 {
    let mut at = align_up(cur_at + *moved, align);
    if is_code {
        at += keep_pad(b[off..off + size as usize], addr + at, align.max(4), line);
    }
    *moved = at - cur_at;
    return at;
}

/// Non-owning view into a fixed-size output image buffer for parallel section copy/relocation.
/// Callers must keep the backing `Vector<u8>` pinned for the stage and assign disjoint byte ranges per worker.
pub(package) struct Img {
    ptr: *mut u8,
    len: usize,
}

extend Img as Copy {}

// Safety: `run_relocs` ensures the backing image outlives all workers and each worker mutates
// only the disjoint output byte ranges belonging to its assigned input sections.
unsafe extend Img as Send {}

extend Img {
    pub(package) const fn of(v: &mut Vector<u8>) Img {
        return Img { ptr: v.as_mut_ptr(), len: v.len() };
    }

    fn at(self: Img, at: usize, n: usize) *mut u8 {
        assert(at + n <= self.len, "an access past the image");
        // Safety: `at + n <= self.len` guarantees the returned pointer stays within the pinned image.
        return unsafe (self.ptr + at);
    }

    pub(package) fn r8(self: Img, at: usize) u8 {
        // Safety: `self.at(at, 1)` bounds-checked 1 byte within the pinned image.
        return unsafe self.at(at, 1)[0];
    }

    pub(package) fn p8(self: Img, at: usize, v: u8) {
        // Safety: `self.at(at, 1)` bounds-checked 1 byte within the caller's disjoint section slice.
        unsafe self.at(at, 1)[0] = v;
    }

    pub(package) fn r16(self: Img, at: usize) u32 {
        let p = self.at(at, 2);
        // Safety: `self.at(at, 2)` bounds-checked 2 bytes within the pinned image.
        return (unsafe p[0]) as u32 | (unsafe p[1]) as u32 << 8;
    }

    pub(package) fn r32(self: Img, at: usize) u32 {
        return self.r16(at) | self.r16(at + 2) << 16;
    }

    pub(package) fn r64(self: Img, at: usize) u64 {
        return self.r32(at) as u64 | self.r32(at + 4) as u64 << 32;
    }

    pub(package) fn p16(self: Img, at: usize, v: u32) {
        let p = self.at(at, 2);
        // Safety: `self.at(at, 2)` bounds-checked 2 bytes within the caller's disjoint section slice.
        unsafe p[0] = (v & 0xFF) as u8;
        unsafe p[1] = (v >> 8 & 0xFF) as u8;
    }

    pub(package) fn p32(self: Img, at: usize, v: u32) {
        self.p16(at, v & 0xFFFF);
        self.p16(at + 2, v >> 16);
    }

    pub(package) fn p64(self: Img, at: usize, v: u64) {
        self.p32(at, v as u32);
        self.p32(at + 4, (v >> 32) as u32);
    }

    pub(package) fn put(self: Img, at: usize, b: []u8) {
        let p = self.at(at, b.len());
        // Safety: `self.at(at, b.len())` bounds-checked `b.len()` bytes; source `b` is separate input memory.
        unsafe SliceMut::<u8> { ptr: p, len: b.len() }.copy_from_slice(b);
    }
}

/// Fixed relocation chunk count so parallel work partitioning and output order are independent of `jobs`.
pub(package) const SEC_CHUNKS: u64 = 64;

pub(package) fn chunk_ends(w: &Vector<u64>, out: &mut Vector<u32>) {
    out.truncate(0);
    let mut tot: u64 = 0;
    for i in 0..w.len() {
        tot += w[i];
    }
    let mut acc: u64 = 0;
    for i in 0..w.len() {
        acc += w[i];
        if i + 1 == w.len() || acc * SEC_CHUNKS >= tot * (out.len() as u64 + 1) {
            out.push(i as u32 + 1);
        }
    }
}

pub(package) const fn uleb_len(v: u64) usize {
    let mut n: usize = 1;
    let mut x = v >> 7;
    while x != 0 {
        n += 1;
        x = x >> 7;
    }
    return n;
}

pub(package) const fn read_uleb(b: []u8, at: &mut usize) u64 {
    let mut v: u64 = 0;
    let mut sh: u64 = 0;
    while *at < b.len() && sh < 64 {
        let c = b[*at];
        *at += 1;
        v |= (c & 0x7F) as u64 << sh;
        if (c & 0x80) == 0 {
            return v;
        }
        sh += 7;
    }
    return v;
}

/// Return the NUL-terminated string starting at `at` in `b` (or through `b.len()` if unterminated).
pub(package) const fn cstr<'a>(b: Slice<'a, u8>, at: usize) str<'a> {
    let mut e = at;
    while e < b.len() && b[e] != 0 {
        e += 1;
    }
    // Safety: `at <= e <= b.len()`, so `[at, e)` is a valid subslice of `b` with lifetime `'a`.
    return unsafe str::from_raw(b.as_ptr() + at, e - at);
}

pub(package) fn is_file(p: str) bool {
    let m = fs::stat(p);
    return m.is_ok() && m.unwrap().kind == fs::FileKind::File;
}

pub(package) const fn basename(p: str) str {
    let mut i = p.len();
    while i > 0 && p.byte_at(i - 1) != b'/' {
        i -= 1;
    }
    return p.slice(i, p.len());
}

pub(package) const fn be32(b: []u8, at: usize) u32 {
    return b[at] as u32 << 24 | b[at + 1] as u32 << 16 | b[at + 2] as u32 << 8 | b[at + 3] as u32;
}

pub(package) const fn align_up(v: u64, a: u64) u64 {
    return v + a - 1 & ~(a - 1);
}

pub(package) lemma align_up_holds(v: u64, k: u32)
    requires k < 64 && v <= 0xFFFFFFFFFFFFFFFF - (1u64 << k)
    ensures align_up(v, 1u64 << k) % (1u64 << k) == 0
    ensures v <= align_up(v, 1u64 << k) && align_up(v, 1u64 << k) < v + (1u64 << k)
{
    let a = 1u64 << k;
    let n = v + a - 1;
    let r = n & ~(a - 1);
    let lo = n & a - 1;
    assert r + lo == n && lo < a by {};
    assert r >> k << k == r by {};
    assert (r >> k) * a == r >> k << k by {};
    arith::mod_unique(r as int, (r >> k) as int, 0, a as int);
}

pub(package) const fn sdk_settings_version(b: []u8) u32 {
    let key = "\"Version\"";
    let n = b.len();
    let k = key.len();
    for at in 0..n {
        if at + k > n {
            break;
        }
        if b[at..at + k] != ast::str_bytes(key) {
            continue;
        }
        let mut i = at + k;
        while i < n && (b[i] == b' ' || b[i] == b':') {
            i += 1;
        }
        if i >= n || b[i] != b'"' {
            return 0;
        }
        i += 1;
        let mut v: u32 = 0;
        for part in 0..3u32 {
            let mut x: u32 = 0;
            while i < n && b[i] >= b'0' && b[i] <= b'9' && x < 6553 {
                x = x * 10 + (b[i] - b'0') as u32;
                i += 1;
            }
            v |= (x & ast::pick(part == 0, 0xFFFFu32, 0xFFu32)) << 16 - 8 * part;
            if i >= n || b[i] != b'.' {
                break;
            }
            i += 1;
        }
        return v;
    }
    return 0;
}

// Avoid 4 KiB page boundaries inside short arm64 functions and hot loops (<= 128 B): Apple
// M-series frontends incur a 1-cycle fetch stall per crossing; `KEEP_LINE` (64 B) also keeps
// single-line functions from straddling a cache line on Neoverse N2.
const KEEP_PAGE: u64 = 4096;
const KEEP_MAX: u64 = 128;
const KEEP_TRIES: u32 = 8;

pub(package) const KEEP_LINE: u64 = 64;

/// Compute padding bytes before arm64 `code` placed at aligned `addr` so short functions and loops
/// (`<= KEEP_MAX` bytes) avoid crossing `KEEP_PAGE` (and `line`-byte cache-line boundaries when `line != 0`).
pub(package) const fn keep_pad(code: []u8, addr: u64, align: u64, line: u64) u64 {
    let n = code.len() as u64;
    let first = if line != 0 && n <= line && addr % line + n > line {
        align_up(addr, line) - addr
    } else {
        0u64
    };
    let mut pad = first;
    for _ in 0..KEEP_TRIES {
        let start = addr + pad;
        let mut bd = align_up(start + 1, KEEP_PAGE);
        let mut d: u64 = 0;
        for _ in 0..n / KEEP_PAGE + 1 {
            if d != 0 || bd >= start + n {
                break;
            }
            d = bd - start - kept_start(code, bd - start);
            bd += KEEP_PAGE;
        }
        if d == 0 {
            return pad;
        }
        pad += align_up(d, align.max(line));
    }
    return first;
}

const fn kept_start(code: []u8, o: u64) u64 {
    let n = code.len() as u64;
    if n <= KEEP_MAX {
        return 0;
    }
    let mut h = o;
    let mut x = o & ~3u64;
    for _ in 0..KEEP_MAX / 4 {
        if x + 4 > n {
            break;
        }
        let back = a64_back(r32(code, x as usize));
        if back != 0 && back <= x && back <= KEEP_MAX && x - back < h {
            h = x - back;
        }
        x += 4;
    }
    return h;
}

const fn a64_back(w: u32) u64 {
    let (bits, at) = if (w & 0xFF000010) == 0x54000000 || (w & 0x7E000000) == 0x34000000 {
        (19u32, 5u32)
    } else if (w & 0x7E000000) == 0x36000000 {
        (14u32, 5u32)
    } else if (w & 0xFC000000) == 0x14000000 {
        (26u32, 0u32)
    } else {
        return 0;
    };
    let f = w >> at & (1u32 << bits) - 1;
    if f >> bits - 1 == 0 {
        return 0;
    }
    return ((1u32 << bits) - f) as u64 * 4;
}

pub(package) fn listed(exports: &Option<Set<String>>, name: str) bool {
    return switch exports {
        Some(s) => {
            let k = String::from_str(name);
            s.contains(&k)
        },
        None => true,
    };
}

/// Undefined-symbol diagnostic accumulator capping reported names at 20 while counting total misses.
pub(package) struct Missing {
    n: usize,
    names: String,
}

extend Missing {
    pub(package) fn new() Missing {
        return Missing { n: 0, names: String::new() };
    }

    pub(package) fn add(self: &mut Self, s: str) {
        self.n += 1;
        if self.n <= 20 {
            self.names.format_into("\n  {}", s);
        }
    }

    pub(package) fn report(self: &Self, err: &mut String) bool {
        if self.n == 0 {
            return true;
        }
        err.format_into("{} undefined symbol(s):{}", self.n, self.names.as_str());
        if self.n > 20 {
            err.push_str("\n  ...");
        }
        return false;
    }
}

/// One identical-code-folding (ICF) candidate section slice and its normalized relocation range.
/// Before `run_fold` extracts relocations, callers temporarily store the section index in `r0`.
pub(package) struct FoldPart {
    pub(package) at: usize, /// byte offset into the shared input arena `b`
    pub(package) len: usize, /// payload length in bytes
    pub(package) key: u64, /// compatibility partition key (e.g. flags/alignment/signature)
    pub(package) hash: u64, /// FNV-style content hash populated by `fold_hashes`
    pub(package) r0: u32, /// first `FoldRel` index (or item index prior to `run_fold`)
    pub(package) rn: u32, /// `FoldRel` count
}

/// Format-neutral relocation entry compared during safe ICF equivalence refinement.
/// Internal candidate references set `part != FOLD_NONE` (compared by current class); external
/// targets set `part == FOLD_NONE` and encode `FOLD_GLOBAL`/`FOLD_ABS`/`FOLD_SECTION` in `tgt`.
pub(package) struct FoldRel {
    pub(package) off: u32, /// byte offset inside the candidate section
    pub(package) kind: u32, /// format-specific relocation type
    pub(package) part: u32, /// candidate index for intra-ICF targets, or `FOLD_NONE`
    pub(package) tgt: u64, /// tagged non-candidate target (`FOLD_GLOBAL`/`FOLD_ABS`/`FOLD_SECTION` | id)
    pub(package) val: u64, /// relocation addend or secondary payload
}

extend FoldPart as Copy {}
extend FoldRel as Copy {}

pub(package) const FOLD_NONE: u32 = 0xFFFFFFFF;
pub(package) const FOLD_GLOBAL: u64 = 1u64 << 32;
pub(package) const FOLD_ABS: u64 = 2u64 << 32;
pub(package) const FOLD_SECTION: u64 = 3u64 << 32;

pub(package) fn fold_hashes(ps: &mut Vector<FoldPart>, b: []u8, jobs: u32) {
    let empty: []u32 = [];
    fold_hashes_raw(ps, empty, null, b, jobs);
}

fn fold_hashes_raw(ps: &mut Vector<FoldPart>, files: []u32, inputs: *const Inputs, single: []u8, jobs: u32) {
    let mut fc = FoldCtx { ps: ps.as_mut_ptr(), n: ps.len(), files: files.ptr, inputs: inputs, single: single.ptr };
    par::chunks((ps.len() + FOLD_CHUNK - 1) / FOLD_CHUNK, jobs, fold_chunk, (&mut fc) as *mut FoldCtx);
}

const FOLD_CHUNK: usize = 256;

// Worker context for parallel `fold_hashes`; points into caller-owned `FoldPart` slice and input buffers.
struct FoldCtx {
    ps: *mut FoldPart,
    n: usize,
    files: *const u32,
    inputs: *const Inputs,
    single: *const u8,
}

const fn fold_chunk(ctx: *mut void, c: usize) {
    // Safety: `fold_hashes_raw` keeps `fc` alive across all workers; each chunk `c` exclusively writes
    // `fc.ps[lo..hi]` and reads valid `b[p.at..p.at + p.len]` slices.
    let fc = unsafe &*(ctx as *const FoldCtx);
    let lo = c * FOLD_CHUNK;
    let hi = (lo + FOLD_CHUNK).min(fc.n);
    for i in lo..hi {
        let p = unsafe &mut fc.ps[i];
        let base = if fc.inputs == null {
            unsafe (fc.single + p.at)
        } else {
            unsafe ((&*fc.inputs).slice(fc.files[i] as usize).ptr + p.at)
        };
        let mut h = (p.key ^ p.len as u64).wrapping_mul(0x9E3779B97F4A7C15);
        let mut k: usize = 0;
        while k + 8 <= p.len {
            let v = unsafe *((base + k) as *const u64);
            h = (h ^ v).wrapping_mul(0x100000001B3);
            k += 8;
        }
        while k < p.len {
            h = (h ^ (unsafe base[k]) as u64).wrapping_mul(0x100000001B3);
            k += 1;
        }
        p.hash = h;
    }
}

/// Partition-refinement identical code folding over `ps` and `rs` (LLD `--icf=safe` semantics).
/// Returns per-part canonical target index (the lowest index in its equivalence class), or `FOLD_NONE`
/// for canonical representatives and singletons.
pub(package) fn fold(ps: &Vector<FoldPart>, rs: &Vector<FoldRel>, b: []u8) Vector<u32> {
    let empty: []u32 = [];
    return fold_raw(ps, rs, empty, null, b);
}

fn fold_raw(ps: &Vector<FoldPart>, rs: &Vector<FoldRel>, files: []u32, inputs: *const Inputs, single: []u8) Vector<u32> {
    let n = ps.len();
    let mut cls = Vector::<u32>::new();
    cls.resize_default(n);
    let mut keys = Vector::<u128>::with_capacity(n);
    let mut dep = Vector::<u32>::new();
    for i in 0..n {
        let p = ps[i];
        let mut h = p.hash;
        let mut d = false;
        for r in p.r0..p.r0 + p.rn {
            let x = rs[r as usize];
            h = (h ^ x.off as u64 << 32 ^ x.kind ^ (x.part == FOLD_NONE) as u64).wrapping_mul(0x100000001B3);
            h = (h ^ x.tgt ^ x.val.rotate_left(17)).wrapping_mul(0x100000001B3);
            d = d || x.part != FOLD_NONE;
        }
        keys.push(h as u128 << 32 | i as u64);
        if d {
            dep.push(i as u32);
        }
    }
    keys.sort();
    let empty_cls: []u32 = [];
    let mut nc = fold_group(
        &keys,
        empty_cls,
        &mut cls,
        0,
        false,
        |x: usize, y: usize| {
            let bx = if inputs == null {
                single
            } else {
                unsafe (&*inputs).slice(files[x] as usize)
            };
            let by = if inputs == null {
                single
            } else {
                unsafe (&*inputs).slice(files[y] as usize)
            };
            return fold_same(&ps[x], &ps[y], rs, bx, by);
        },
    );
    let mut next = Vector::<u32>::new();
    next.resize_default(n);
    for _ in 0..n + 1 {
        keys.truncate(0);
        for k in 0..dep.len() {
            let i = dep[k] as usize;
            let p = ps[i];
            let mut h = (cls[i] as u64).wrapping_mul(0x9E3779B97F4A7C15);
            for r in p.r0..p.r0 + p.rn {
                if rs[r as usize].part != FOLD_NONE {
                    h = (h ^ cls[rs[r as usize].part as usize] as u64).wrapping_mul(0x100000001B3);
                }
            }
            keys.push(cls[i] as u128 << 96 | h as u128 << 32 | i as u64);
        }
        keys.sort();
        next[0..n].copy_from_slice(&cls);
        let m = fold_group(
            &keys,
            &cls,
            &mut next,
            nc,
            true,
            |x: usize, y: usize| fold_targets(&ps[x], &ps[y], rs, &cls),
        );
        let done = m == nc;
        let t = replace(&mut cls, Vector::<u32>::new());
        cls = replace(&mut next, t);
        nc = m;
        if done {
            break;
        }
    }
    let mut first = Vector::<u32>::new();
    for _ in 0..nc {
        first.push(FOLD_NONE);
    }
    let mut out = Vector::<u32>::with_capacity(n);
    for i in 0..n {
        let c = cls[i] as usize;
        if first[c] == FOLD_NONE {
            first[c] = i as u32;
            out.push(FOLD_NONE);
        } else {
            out.push(first[c]);
        }
    }
    return out;
}

fn fold_group<F: fn(usize, usize) bool>(
    keys: &Vector<u128>,
    cls: []u32,
    out: &mut Vector<u32>,
    nc0: u32,
    refine: bool,
    same: F,
) u32 {
    let mut nc = nc0;
    let mut heads = Vector::<u32>::new();
    let mut kept = false;
    for k in 0..keys.len() {
        let i = (keys[k] & 0xFFFFFFFF) as usize;
        if refine && (k == 0 || keys[k] >> 96 != keys[k - 1] >> 96) {
            kept = false;
        }
        if k == 0 || keys[k] >> 32 != keys[k - 1] >> 32 {
            heads.truncate(0);
        }
        let mut c = FOLD_NONE;
        for q in heads.iter() {
            if same((*q) as usize, i) {
                c = out[(*q) as usize];
                break;
            }
        }
        if c == FOLD_NONE {
            if refine && !kept {
                c = cls[i];
                kept = true;
            } else {
                c = nc;
                nc += 1;
            }
            heads.push(i as u32);
        }
        out[i] = c;
    }
    return nc;
}
const fn fold_same(p: &FoldPart, q: &FoldPart, rs: &Vector<FoldRel>, bx: []u8, by: []u8) bool {
    if p.key != q.key || p.len != q.len || p.rn != q.rn || bx[p.at..p.at + p.len] != by[q.at..q.at + q.len] {
        return false;
    }
    for k in 0..p.rn {
        let x = rs[(p.r0 + k) as usize];
        let y = rs[(q.r0 + k) as usize];
        if x.off != y.off || x.kind != y.kind || x.part == FOLD_NONE != (y.part == FOLD_NONE) || x.tgt != y.tgt || x.val != y.val {
            return false;
        }
    }
    return true;
}

const fn fold_targets(p: &FoldPart, q: &FoldPart, rs: &Vector<FoldRel>, cls: &Vector<u32>) bool {
    for k in 0..p.rn {
        let x = rs[(p.r0 + k) as usize];
        let y = rs[(q.r0 + k) as usize];
        if x.part != FOLD_NONE && cls[x.part as usize] != cls[y.part as usize] {
            return false;
        }
    }
    return true;
}

/// Directed weighted call edge between dense node indices in `CallGraph` (`order` input).
pub(package) struct OrderCall {
    pub(package) from: u32,
    pub(package) to: u32,
    pub(package) w: u32,
}

extend OrderCall as Copy {}

/// Sparse-to-dense call-graph builder feeding Ext-TSP code ordering (`order`) for one bucket.
pub(package) struct CallGraph {
    of: Vector<u32>, // dense node id -> section id
    size: Vector<u64>, // dense node byte sizes
    cs: Vector<OrderCall>,
}

extend CallGraph {
    pub(package) fn new() CallGraph {
        return CallGraph { of: Vector::<u32>::new(), size: Vector::<u64>::new(), cs: Vector::<OrderCall>::new() };
    }

    pub(package) fn call(self: &mut Self, node: &mut Vector<u32>, from: u32, fs: u64, to: u32, ts: u64, w: u32) {
        for (x, z) in [(from, fs), (to, ts)] {
            if node[x as usize] == ob::NONE32 {
                let n = self.of.len() as u32;
                node[x as usize] = n;
                self.of.push(x);
                self.size.push(z);
            }
        }
        self.cs.push(OrderCall { from: node[from as usize], to: node[to as usize], w: w });
    }

    pub(package) fn sections(self: &Self) Vector<u32> {
        let ord = order(&self.size, &self.cs);
        let mut out = Vector::<u32>::with_capacity(ord.len());
        for i in 0..ord.len() {
            out.push(self.of[ord[i] as usize]);
        }
        return out;
    }
}

/// Bucketed inter-function call-graph layout shared by ELF, Mach-O, and PE linkers: orders each
/// code bucket (hot/normal/cold) independently with Ext-TSP (`order`) so cold sections never
/// distort distances inside hot code.
pub(package) struct CallBuckets {
    gs: Vector<CallGraph>,
    bucket: Vector<u32>,
    node: Vector<u32>, // section id -> dense node id in its unique bucket (`NONE32` if unseen)
}

extend CallBuckets {
    pub(package) fn new(ns: usize, nb: usize, bucket: Vector<u32>) CallBuckets {
        let mut gs = Vector::<CallGraph>::with_capacity(nb);
        for _ in 0..nb {
            gs.push(CallGraph::new());
        }
        let mut node = Vector::<u32>::with_capacity(ns);
        for _ in 0..ns {
            node.push(ob::NONE32);
        }
        return CallBuckets { gs: gs, bucket: bucket, node: node };
    }

    pub(package) fn edge(self: &mut Self, from: u32, fs: u64, to: u32, ts: u64, w: u32) {
        if from == NONE || to == NONE || from == to || w == 0 {
            return;
        }
        let bf = self.bucket[from as usize];
        if bf != NONE && bf == self.bucket[to as usize] {
            self.gs.index_mut(bf as usize).call(&mut self.node, from, fs, to, ts, w);
        }
    }

    pub(package) fn read_records<F: fn(u32) (u32, u64)>(
        self: &mut Self,
        b: []u8,
        off: usize,
        size: u64,
        sym0: u32,
        resolve: F,
    ) {
        for e in 0..(size / 12) as usize {
            let at = off + 12 * e;
            let (from, fs) = resolve(sym0 + r32(b, at));
            let (to, ts) = resolve(sym0 + r32(b, at + 4));
            self.edge(from, fs, to, ts, r32(b, at + 8));
        }
    }

    pub(package) fn seq(self: &Self, text: &Vector<bool>) Vector<u32> {
        let ns = text.len();
        let nb = self.gs.len();
        let mut bhead = Vector::<u32>::new();
        bhead.resize_default(nb + 1);
        for s in 0..ns {
            if text[s] && self.node[s] == ob::NONE32 {
                let bi = self.bucket[s] as usize;
                if bi < nb {
                    bhead[bi + 1] += 1;
                }
            }
        }
        for bi in 0..nb {
            bhead[bi + 1] += bhead[bi];
        }
        let mut unnamed = Vector::<u32>::new();
        unnamed.resize_default(bhead[nb] as usize);
        let mut cur = bhead.clone();
        for s in 0..ns {
            if text[s] && self.node[s] == ob::NONE32 {
                let bi = self.bucket[s] as usize;
                if bi < nb {
                    let pos = cur[bi] as usize;
                    cur[bi] = (pos + 1) as u32;
                    unnamed[pos] = s as u32;
                }
            }
        }
        let mut placed = Vector::<u32>::new();
        for bi in 0..nb {
            let ord = self.gs[bi].sections();
            placed.extend_copy(&ord);
            let lo = bhead[bi] as usize;
            let hi = bhead[bi + 1] as usize;
            if lo < hi {
                placed.extend_from_slice(unnamed.index_range(lo..hi));
            }
        }
        return place_seq(text, &placed);
    }

    pub(package) fn rank(self: &Self) Vector<u64> {
        let ns = self.bucket.len();
        let nb = self.gs.len();
        let mut out = Vector::<u64>::with_capacity(ns);
        for s in 0..ns {
            let b = self.bucket[s];
            out.push(
                if b == NONE {
                    nb as u64 << 32 | s as u64
                } else {
                    b as u64 << 32 | 0x80000000u64 | s as u64
                },
            );
        }
        for bi in 0..nb {
            let ord = self.gs[bi].sections();
            for i in 0..ord.len() {
                out[ord[i] as usize] = bi as u64 << 32 | i as u64;
            }
        }
        return out;
    }
}

pub(package) fn place_seq(text: &Vector<bool>, placed: &Vector<u32>) Vector<u32> {
    let mut seq = Vector::<u32>::with_capacity(text.len());
    let mut k: usize = 0;
    for s in 0..text.len() {
        if text[s] {
            seq.push(placed[k]);
            k += 1;
        } else {
            seq.push(s as u32);
        }
    }
    return seq;
}

const ORDER_CLUSTER: u64 = 1 << 20;
const ORDER_DENSITY: u64 = 8;
const ORDER_RUNS_MAX: u64 = 1 << 16;

const ETSP_NEAR: u64 = 4096;
const ETSP_MID: u64 = 16384;
const ETSP_FAR: u64 = 65536;
const ETSP_MAX: u64 = 262144;
const ETSP_NBR_CAP: usize = 64;
const ETSP_EVAL_CAP: usize = 256;
const ETSP_SPLIT_BIG: u32 = 16;
const ETSP_SPLIT_SMALL: u32 = 8;
const ETSP_SPLIT_BYTES: u64 = 4096;

// Max-heap entry for Ext-TSP chain merging in `order`; `sa`/`sb` stamps reject stale pairs after merges.
struct MergeCand {
    gain: u128, // Ext-TSP score delta of placing `first` before `second`
    first: u32, // head chain root id
    second: u32, // tail chain root id
    sa: u32, // `stamp[first]` snapshot at insertion
    sb: u32, // `stamp[second]` snapshot at insertion
}

extend MergeCand as Copy {}

const fn ext_tsp_edge(w: u128, dist: u64, forward: bool) u128 {
    if dist >= ETSP_MAX || w == 0 {
        return 0;
    }
    let s256 = (ETSP_MAX - dist) as u128 * 64 / ETSP_MAX;
    let s64 = if dist < ETSP_FAR {
        (ETSP_FAR - dist) as u128 * 256 / ETSP_FAR
    } else {
        0u128
    };
    let s16 = if dist < ETSP_MID {
        (ETSP_MID - dist) as u128 * 512 / ETSP_MID
    } else {
        0u128
    };
    let s4 = if dist < ETSP_NEAR {
        (ETSP_NEAR - dist) as u128 * 1024 / ETSP_NEAR
    } else {
        0u128
    };
    let raw = s4 + s16 + s64 + s256;
    if forward {
        return w * raw;
    }
    return w * (raw / 2);
}

const fn cand_gt(x: MergeCand, y: MergeCand) bool {
    if x.gain != y.gain {
        return x.gain > y.gain;
    }
    if x.first != y.first {
        return x.first < y.first;
    }
    return x.second < y.second;
}

fn heap_push(h: &mut Vector<MergeCand>, c: MergeCand) {
    let mut i = h.len();
    h.push(c);
    while i > 0 {
        let p = (i - 1) / 2;
        if !cand_gt(h[i], h[p]) {
            break;
        }
        let tmp = h[p];
        h[p] = h[i];
        h[i] = tmp;
        i = p;
    }
}

fn heap_pop(h: &mut Vector<MergeCand>) MergeCand {
    let top = h[0];
    let last = h.pop().unwrap();
    let n = h.len();
    if n == 0 {
        return top;
    }
    h[0] = last;
    let mut i: usize = 0;
    for _ in 0..n {
        let l = 2 * i + 1;
        if l >= n {
            break;
        }
        let r = l + 1;
        let best = if r < n && cand_gt(h[r], h[l]) {
            r
        } else {
            l
        };
        if !cand_gt(h[best], h[i]) {
            break;
        }
        let tmp = h[i];
        h[i] = h[best];
        h[best] = tmp;
        i = best;
    }
    return top;
}

const fn chains_compatible(wa: u64, ba: u64, wb: u64, bb: u64) bool {
    if ba + bb > ORDER_CLUSTER {
        return false;
    }
    let w1 = wa as u128;
    let b1 = ba as u128;
    let w2 = wb as u128;
    let b2 = bb as u128;
    let ws = w1 + w2;
    let bs = b1 + b2;
    if w1 * b2 >= w2 * b1 {
        if ws * b1 * ORDER_DENSITY >= w1 * bs {
            return true;
        }
        return bb >= 16384 && w2 >= w1 && ba <= 16384;
    }
    if ws * b2 * ORDER_DENSITY >= w2 * bs {
        return true;
    }
    return ba >= 16384 && w1 >= w2 && bb <= 16384;
}

const fn eval_chain_pair(
    ca: u32,
    cb_id: u32,
    sz: &Vector<u64>,
    pos: &Vector<u64>,
    head: &Vector<u32>,
    next: &Vector<u32>,
    clen: &Vector<u32>,
    cw: &Vector<u64>,
    cb: &Vector<u64>,
    stamp: &Vector<u32>,
    up: &mut Vector<u32>,
    deg: &Vector<u32>,
    eo: &Vector<u32>,
    ew: &Vector<u128>,
    odeg: &Vector<u32>,
    out_to: &Vector<u32>,
    out_w: &Vector<u128>,
) MergeCand {
    let empty = MergeCand { gain: 0, first: ca, second: cb_id, sa: 0, sb: 0 };
    if ca == cb_id || !chains_compatible(cw[ca as usize], cb[ca as usize], cw[cb_id as usize], cb[cb_id as usize]) {
        return empty;
    }
    let sm = if clen[ca as usize] <= clen[cb_id as usize] {
        ca
    } else {
        cb_id
    };
    let lg = if sm == ca {
        cb_id
    } else {
        ca
    };
    let ba = cb[ca as usize];
    let bb = cb[cb_id as usize];
    let mut g_ab: u128 = 0;
    let mut g_ba: u128 = 0;
    let mut u = head[sm as usize];
    let mut steps: usize = 0;
    while u != ob::NONE32 && steps < ETSP_EVAL_CAP {
        steps += 1;
        let pu = pos[u as usize];
        let su = sz[u as usize];
        let mid_u = pu + su / 2;
        if pu >= ETSP_MAX && cb[sm as usize] > pu + su + ETSP_MAX {
            u = next[u as usize];
            continue;
        }
        for oe in odeg[u as usize] as usize..odeg[u as usize + 1] as usize {
            let v = out_to[oe];
            if order_root(up, v) != lg {
                continue;
            }
            let pv = pos[v as usize];
            let w = out_w[oe];
            if sm == ca {
                g_ab += ext_tsp_edge(w, ba + pv - mid_u, true);
                g_ba += ext_tsp_edge(w, bb + mid_u - pv, false);
            } else {
                g_ab += ext_tsp_edge(w, ba + mid_u - pv, false);
                g_ba += ext_tsp_edge(w, bb + pv - mid_u, true);
            }
        }
        for ie in deg[u as usize] as usize..deg[u as usize + 1] as usize {
            let v = eo[ie];
            if order_root(up, v) != lg {
                continue;
            }
            let pv = pos[v as usize];
            let mid_v = pv + sz[v as usize] / 2;
            let w = ew[ie];
            if sm == ca {
                g_ab += ext_tsp_edge(w, ba + mid_v - pu, false);
                g_ba += ext_tsp_edge(w, bb + pu - mid_v, true);
            } else {
                g_ab += ext_tsp_edge(w, ba + pu - mid_v, true);
                g_ba += ext_tsp_edge(w, bb + mid_v - pu, false);
            }
        }
        u = next[u as usize];
    }
    if g_ab == 0 && g_ba == 0 {
        return empty;
    }
    if g_ab > g_ba {
        return MergeCand { gain: g_ab, first: ca, second: cb_id, sa: stamp[ca as usize], sb: stamp[cb_id as usize] };
    }
    if g_ba > g_ab {
        return MergeCand { gain: g_ba, first: cb_id, second: ca, sa: stamp[cb_id as usize], sb: stamp[ca as usize] };
    }
    let f = if ca > cb_id {
        ca
    } else {
        cb_id
    };
    let s = if ca > cb_id {
        cb_id
    } else {
        ca
    };
    return MergeCand { gain: g_ab, first: f, second: s, sa: stamp[f as usize], sb: stamp[s as usize] };
}

const fn seq_ext_tsp_score(
    seq: &Vector<u32>,
    sz: &Vector<u64>,
    tmp_pos: &mut Vector<u64>,
    tmp_mark: &mut Vector<u32>,
    mark_id: u32,
    odeg: &Vector<u32>,
    out_to: &Vector<u32>,
    out_w: &Vector<u128>,
) u128 {
    let mut off: u64 = 0;
    for i in 0..seq.len() {
        let v = seq[i] as usize;
        tmp_pos[v] = off;
        tmp_mark[v] = mark_id;
        off += sz[v];
    }
    let mut score: u128 = 0;
    for i in 0..seq.len() {
        let u = seq[i] as usize;
        let mid_u = tmp_pos[u] + sz[u] / 2;
        for oe in odeg[u] as usize..odeg[u + 1] as usize {
            let v = out_to[oe] as usize;
            if tmp_mark[v] != mark_id {
                continue;
            }
            let pv = tmp_pos[v];
            if pv >= mid_u {
                score += ext_tsp_edge(out_w[oe], pv - mid_u, true);
            } else {
                score += ext_tsp_edge(out_w[oe], mid_u - pv, false);
            }
        }
    }
    return score;
}

/// Order code sections by call graph `cs` using Newell & Pupyrev's Ext-TSP chain clustering and
/// interior splitting (tiered 4/16/64/256 KiB windows, 1/2 backward discount, deterministic ties).
pub(package) fn order(size: &Vector<u64>, cs: &Vector<OrderCall>) Vector<u32> {
    let n = size.len();
    if n == 0 {
        return Vector::<u32>::new();
    }
    // Phase 1: estimate per-node execution runs via SCC condensation and build incoming/outgoing CSR edges.
    let mut comp = Vector::<u32>::new();
    let r = runs(n, cs, &mut comp);
    let mut scc_r = Vector::<u64>::new();
    for v in 0..n {
        let cid = comp[v] as usize;
        while scc_r.len() <= cid {
            scc_r.push(0);
        }
        if r[v] > scc_r[cid] {
            scc_r[cid] = r[v];
        }
    }
    let mut deg = Vector::<u32>::new();
    deg.resize_default(n + 1);
    let mut odeg = Vector::<u32>::new();
    odeg.resize_default(n + 1);
    for k in 0..cs.len() {
        let c = cs[k];
        if c.from != c.to && c.from as usize < n && c.to as usize < n {
            deg[c.to as usize + 1] += 1;
            odeg[c.from as usize + 1] += 1;
        }
    }
    for v in 0..n {
        deg[v + 1] += deg[v];
        odeg[v + 1] += odeg[v];
    }
    let m = deg[n] as usize;
    let mut cur = Vector::<u32>::with_capacity(n);
    let mut ocur = Vector::<u32>::with_capacity(n);
    for v in 0..n {
        cur.push(deg[v]);
        ocur.push(odeg[v]);
    }
    let mut eo = Vector::<u32>::new();
    eo.resize_default(m);
    let mut ew = Vector::<u128>::new();
    ew.resize_default(m);
    let mut out_to = Vector::<u32>::new();
    out_to.resize_default(m);
    let mut out_w = Vector::<u128>::new();
    out_w.resize_default(m);
    for k in 0..cs.len() {
        let c = cs[k];
        if c.from == c.to || c.from as usize >= n || c.to as usize >= n {
            continue;
        }
        let rf = if comp[c.from as usize] == comp[c.to as usize] {
            scc_r[comp[c.from as usize] as usize]
        } else {
            r[c.from as usize]
        };
        let w = rf as u128 * c.w;
        let p1 = cur[c.to as usize] as usize;
        cur[c.to as usize] += 1;
        eo[p1] = c.from;
        ew[p1] = w;
        let p2 = ocur[c.from as usize] as usize;
        ocur[c.from as usize] += 1;
        out_to[p2] = c.to;
        out_w[p2] = w;
    }
    // Phase 2: initialize singleton chains and seed the max-heap with pairwise Ext-TSP merge gains.
    let mut up = Vector::<u32>::with_capacity(n);
    let mut head = Vector::<u32>::with_capacity(n);
    let mut tail = Vector::<u32>::with_capacity(n);
    let mut next = Vector::<u32>::with_capacity(n);
    let mut clen = Vector::<u32>::with_capacity(n);
    let mut pos = Vector::<u64>::new();
    pos.resize_default(n);
    let mut sz = Vector::<u64>::with_capacity(n);
    let mut cw = Vector::<u64>::with_capacity(n);
    let mut cb = Vector::<u64>::with_capacity(n);
    let mut stamp = Vector::<u32>::new();
    stamp.resize_default(n);
    for v in 0..n {
        up.push(v as u32);
        head.push(v as u32);
        tail.push(v as u32);
        next.push(ob::NONE32);
        clen.push(1);
        let bsz = size[v].max(1);
        sz.push(bsz);
        cw.push(r[v]);
        cb.push(bsz);
    }
    let mut heap = Vector::<MergeCand>::with_capacity(m.min(n * 8) + 1);
    let mut seen = Vector::<u32>::new();
    seen.resize_default(n);
    let mut seen_tok: u32 = 0;
    for u in 0..n {
        seen_tok += 1;
        let mut pushed: usize = 0;
        for oe in odeg[u] as usize..odeg[u + 1] as usize {
            let v = out_to[oe] as usize;
            if v > u && seen[v] != seen_tok && pushed < ETSP_NBR_CAP {
                seen[v] = seen_tok;
                let mc = eval_chain_pair(
                    u as u32,
                    v as u32,
                    &sz,
                    &pos,
                    &head,
                    &next,
                    &clen,
                    &cw,
                    &cb,
                    &stamp,
                    &mut up,
                    &deg,
                    &eo,
                    &ew,
                    &odeg,
                    &out_to,
                    &out_w,
                );
                if mc.gain != 0 {
                    heap_push(&mut heap, mc);
                    pushed += 1;
                }
            }
        }
        for ie in deg[u] as usize..deg[u + 1] as usize {
            let v = eo[ie] as usize;
            if v > u && seen[v] != seen_tok && pushed < ETSP_NBR_CAP {
                seen[v] = seen_tok;
                let mc = eval_chain_pair(
                    u as u32,
                    v as u32,
                    &sz,
                    &pos,
                    &head,
                    &next,
                    &clen,
                    &cw,
                    &cb,
                    &stamp,
                    &mut up,
                    &deg,
                    &eo,
                    &ew,
                    &odeg,
                    &out_to,
                    &out_w,
                );
                if mc.gain != 0 {
                    heap_push(&mut heap, mc);
                    pushed += 1;
                }
            }
        }
    }
    // Phase 3: greedily merge highest-gain compatible chains, testing interior splice points for small chains.
    let mut tmp_pos = Vector::<u64>::new();
    tmp_pos.resize_default(n);
    let mut tmp_mark = Vector::<u32>::new();
    tmp_mark.resize_default(n);
    let mut mark_tok: u32 = 0;
    let mut a_nodes = Vector::<u32>::new();
    let mut b_nodes = Vector::<u32>::new();
    let mut trial = Vector::<u32>::new();
    let mut nbrs = Vector::<u32>::new();
    let pop_limit = heap.len() + n * ETSP_NBR_CAP + 1;
    for _ in 0..pop_limit {
        if heap.len() == 0 {
            break;
        }
        let mc = heap_pop(&mut heap);
        let f = mc.first;
        let s = mc.second;
        if up[f as usize] != f || up[s as usize] != s || stamp[f as usize] != mc.sa || stamp[s as usize] != mc.sb {
            continue;
        }
        if !chains_compatible(cw[f as usize], cb[f as usize], cw[s as usize], cb[s as usize]) {
            continue;
        }
        let mut did_split = false;
        let (big, sml) = if clen[f as usize] >= 2 && clen[f as usize] <= ETSP_SPLIT_BIG && clen[s as usize] <= ETSP_SPLIT_SMALL && cb[s as usize] <= ETSP_SPLIT_BYTES {
            (f, s)
        } else if clen[s as usize] >= 2 && clen[s as usize] <= ETSP_SPLIT_BIG && clen[f as usize] <= ETSP_SPLIT_SMALL && cb[f as usize] <= ETSP_SPLIT_BYTES {
            (s, f)
        } else {
            (ob::NONE32, ob::NONE32)
        };
        if big != ob::NONE32 {
            a_nodes.truncate(0);
            let mut x = head[big as usize];
            while x != ob::NONE32 {
                a_nodes.push(x);
                x = next[x as usize];
            }
            b_nodes.truncate(0);
            let mut y = head[sml as usize];
            while y != ob::NONE32 {
                b_nodes.push(y);
                y = next[y as usize];
            }
            trial.truncate(0);
            if f == big {
                trial.extend_copy(&a_nodes);
                trial.extend_copy(&b_nodes);
            } else {
                trial.extend_copy(&b_nodes);
                trial.extend_copy(&a_nodes);
            }
            mark_tok += 1;
            let mut best_score = seq_ext_tsp_score(
                &trial,
                &sz,
                &mut tmp_pos,
                &mut tmp_mark,
                mark_tok,
                &odeg,
                &out_to,
                &out_w,
            );
            let mut best_cut: usize = 0;
            for cut in 1..a_nodes.len() {
                trial.truncate(0);
                for q in 0..cut {
                    trial.push(a_nodes[q]);
                }
                trial.extend_copy(&b_nodes);
                for q in cut..a_nodes.len() {
                    trial.push(a_nodes[q]);
                }
                mark_tok += 1;
                let sc = seq_ext_tsp_score(&trial, &sz, &mut tmp_pos, &mut tmp_mark, mark_tok, &odeg, &out_to, &out_w);
                if sc > best_score {
                    best_score = sc;
                    best_cut = cut;
                }
            }
            if best_cut != 0 {
                let prev = a_nodes[best_cut - 1];
                let after = a_nodes[best_cut];
                next[prev as usize] = head[sml as usize];
                next[tail[sml as usize] as usize] = after;
                let new_head = head[big as usize];
                let new_tail = tail[big as usize];
                up[s as usize] = f;
                head[f as usize] = new_head;
                tail[f as usize] = new_tail;
                did_split = true;
            }
        }
        if !did_split {
            up[s as usize] = f;
            next[tail[f as usize] as usize] = head[s as usize];
            tail[f as usize] = tail[s as usize];
        }
        let wf = cw[f as usize] as u128;
        let ws = cw[s as usize] as u128;
        cw[f as usize] = if wf + ws > ORDER_RUNS_MAX {
            ORDER_RUNS_MAX
        } else {
            (wf + ws) as u64
        };
        cb[f as usize] += cb[s as usize];
        clen[f as usize] += clen[s as usize];
        stamp[f as usize] += 1;
        let mut off: u64 = 0;
        let mut x = head[f as usize];
        let mut steps: usize = 0;
        while x != ob::NONE32 && steps < n {
            steps += 1;
            pos[x as usize] = off;
            off += sz[x as usize];
            x = next[x as usize];
        }
        seen_tok += 1;
        seen[f as usize] = seen_tok;
        nbrs.truncate(0);
        let mut u = head[f as usize];
        let mut usteps: usize = 0;
        while u != ob::NONE32 && usteps < ETSP_EVAL_CAP && nbrs.len() < ETSP_NBR_CAP {
            usteps += 1;
            let pu = pos[u as usize];
            if pu >= ETSP_MAX && cb[f as usize] > pu + sz[u as usize] + ETSP_MAX {
                u = next[u as usize];
                continue;
            }
            for oe in odeg[u as usize] as usize..odeg[u as usize + 1] as usize {
                let nr = order_root(&mut up, out_to[oe]);
                if seen[nr as usize] != seen_tok {
                    seen[nr as usize] = seen_tok;
                    nbrs.push(nr);
                    if nbrs.len() >= ETSP_NBR_CAP {
                        break;
                    }
                }
            }
            if nbrs.len() < ETSP_NBR_CAP {
                for ie in deg[u as usize] as usize..deg[u as usize + 1] as usize {
                    let nr = order_root(&mut up, eo[ie]);
                    if seen[nr as usize] != seen_tok {
                        seen[nr as usize] = seen_tok;
                        nbrs.push(nr);
                        if nbrs.len() >= ETSP_NBR_CAP {
                            break;
                        }
                    }
                }
            }
            u = next[u as usize];
        }
        for ni in 0..nbrs.len() {
            let cand = eval_chain_pair(
                f,
                nbrs[ni],
                &sz,
                &pos,
                &head,
                &next,
                &clen,
                &cw,
                &cb,
                &stamp,
                &mut up,
                &deg,
                &eo,
                &ew,
                &odeg,
                &out_to,
                &out_w,
            );
            if cand.gain != 0 {
                heap_push(&mut heap, cand);
            }
        }
    }
    // Phase 4: sort surviving chain roots by descending density (`weight / bytes`) and flatten into section order.
    let mut roots = Vector::<u32>::new();
    for v in 0..n {
        if up[v] == v as u32 {
            roots.push(v as u32);
        }
    }
    roots.as_mut_slice().sort_stable_by(
        |x: &u32, y: &u32| {
            let dx = cw[(*x) as usize] as u128 * cb[(*y) as usize];
            let dy = cw[(*y) as usize] as u128 * cb[(*x) as usize];
            if dx > dy {
                return -1;
            }
            return if dx < dy {
                1
            } else {
                0
            };
        },
    );
    let mut out = Vector::<u32>::with_capacity(n);
    for i in 0..roots.len() {
        let mut v = head[roots[i] as usize];
        while v != ob::NONE32 {
            out.push(v);
            v = next[v as usize];
        }
    }
    return out;
}

const fn order_root(up: &mut Vector<u32>, v: u32) u32 {
    let mut r = v;
    while up[r as usize] != r {
        r = up[r as usize];
    }
    let mut x = v;
    while up[x as usize] != r {
        let nx = up[x as usize];
        up[x as usize] = r;
        x = nx;
    }
    return r;
}

fn runs(n: usize, cs: &Vector<OrderCall>, comp_out: &mut Vector<u32>) Vector<u64> {
    let mut of = Vector::<u32>::new();
    of.resize_default(n + 1);
    let mut inf = Vector::<u32>::new();
    inf.resize_default(n + 1);
    for k in 0..cs.len() {
        of[cs[k].from as usize + 1] += 1;
        inf[cs[k].to as usize + 1] += 1;
    }
    for v in 0..n {
        of[v + 1] += of[v];
        inf[v + 1] += inf[v];
    }
    let mut outs = Vector::<u32>::new();
    outs.resize_default(cs.len());
    let mut ins = Vector::<u32>::new();
    ins.resize_default(cs.len());
    let mut fo = of.clone();
    let mut fi = inf.clone();
    for k in 0..cs.len() {
        let c = cs[k];
        outs[fo[c.from as usize] as usize] = k as u32;
        fo[c.from as usize] += 1;
        ins[fi[c.to as usize] as usize] = k as u32;
        fi[c.to as usize] += 1;
    }
    let mut index = Vector::<u32>::with_capacity(n);
    let mut comp = Vector::<u32>::with_capacity(n);
    for _ in 0..n {
        index.push(ob::NONE32);
        comp.push(ob::NONE32);
    }
    let mut low = Vector::<u32>::new();
    low.resize_default(n);
    let mut on = Vector::<bool>::new();
    on.resize_default(n);
    let mut stk = Vector::<u32>::new();
    let mut frames = Vector::<(u32, u32)>::new();
    let mut done = Vector::<u32>::with_capacity(n);
    let mut t: u32 = 0;
    let mut nc: u32 = 0;
    for s in 0..n {
        if index[s] != ob::NONE32 {
            continue;
        }
        index[s] = t;
        low[s] = t;
        t += 1;
        stk.push(s as u32);
        on[s] = true;
        frames.push((s as u32, of[s]));
        while frames.len() != 0 {
            let top = frames.len() - 1;
            let (v, e) = frames[top];
            if e < of[v as usize + 1] {
                frames[top] = (v, e + 1);
                let w = cs[outs[e as usize] as usize].to;
                if index[w as usize] == ob::NONE32 {
                    index[w as usize] = t;
                    low[w as usize] = t;
                    t += 1;
                    stk.push(w);
                    on[w as usize] = true;
                    frames.push((w, of[w as usize]));
                } else if on[w as usize] {
                    low[v as usize] = low[v as usize].min(index[w as usize]);
                }
                continue;
            }
            let _ = frames.pop();
            if low[v as usize] == index[v as usize] {
                loop {
                    let x = stk.pop().unwrap();
                    on[x as usize] = false;
                    comp[x as usize] = nc;
                    done.push(x);
                    if x == v {
                        break;
                    }
                }
                nc += 1;
            }
            if frames.len() != 0 {
                let p = frames[frames.len() - 1].0;
                low[p as usize] = low[p as usize].min(low[v as usize]);
            }
        }
    }
    let mut r = Vector::<u64>::with_capacity(n);
    for _ in 0..n {
        r.push(ob::CALL_UNIT);
    }
    let mut i = done.len();
    while i != 0 {
        i -= 1;
        let v = done[i] as usize;
        let mut x = ob::CALL_UNIT as u128;
        for j in inf[v]..inf[v + 1] {
            let c = cs[ins[j as usize] as usize];
            if comp[c.from as usize] != comp[v] {
                x += r[c.from as usize] as u128 * c.w / ob::CALL_UNIT;
            }
        }
        r[v] = if x > ORDER_RUNS_MAX {
            ORDER_RUNS_MAX
        } else {
            x as u64
        };
    }
    *comp_out = comp;
    return r;
}

// Per-worker slice `[lo, hi)` and output/error collector for parallel relocation (`run_relocs`).
struct RelChunk<R> {
    lo: u32,
    hi: u32,
    out: Vector<R>,
    bad: bool,
    err: String,
}

// Read-only linker/input pointers plus disjoint output buffer `img` shared across `rel_chunk_run` workers.
struct RelCtx<L, R> {
    l: *const L,
    inputs: *const Inputs,
    img: Img,
    chunks: *mut RelChunk<R>,
    f: fn(&L, &Inputs, Img, usize, &mut Vector<R>, &mut String) bool,
}

fn rel_chunk_run<L, R>(ctx: *mut void, c: usize) {
    // Safety: `run_relocs` keeps `RelCtx`, `l`, `inputs`, and `chunks` alive across all workers; each
    // chunk `c` exclusively owns `chunks[c]` and writes disjoint output byte ranges in `x.img`.
    let x = unsafe &*(ctx as *const RelCtx<L, R>);
    let ch = unsafe &mut *(x.chunks + c);
    let inputs = unsafe &*x.inputs;
    for s in ch.lo as usize..ch.hi as usize {
        if !x.f(unsafe &*x.l, inputs, x.img, s, &mut ch.out, &mut ch.err) {
            ch.bad = true;
            return;
        }
    }
}

/// Copy and relocate sections `0..n` in parallel across `SEC_CHUNKS` weight-balanced chunks,
/// merging per-chunk outputs into `out` in deterministic section order and failing on the first error.
pub(package) fn run_relocs<L, R: Copy>(
    l: &L,
    inputs: &Inputs,
    img: &mut Vector<u8>,
    n: usize,
    weight: fn(&L, usize) u64,
    jobs: u32,
    f: fn(&L, &Inputs, Img, usize, &mut Vector<R>, &mut String) bool,
    out: &mut Vector<R>,
    err: &mut String,
) bool {
    let mut w = Vector::<u64>::with_capacity(n);
    for s in 0..n {
        w.push(weight(l, s));
    }
    let mut ends = Vector::<u32>::new();
    chunk_ends(&w, &mut ends);
    let mut chunks = Vector::<RelChunk<R>>::with_capacity(ends.len());
    for c in 0..ends.len() {
        chunks.push(
            RelChunk::<R> {
                lo: if c == 0 {
                    0
                } else {
                    ends[c - 1]
                },
                hi: ends[c],
                out: Vector::<R>::new(),
                bad: false,
                err: String::new(),
            },
        );
    }
    let mut cx = RelCtx::<L, R> { l: l, inputs: inputs, img: Img::of(img), chunks: chunks.as_mut_ptr(), f: f };
    par::chunks(chunks.len(), jobs, rel_chunk_run::<L, R>, (&mut cx) as *mut RelCtx<L, R>);
    for c in 0..chunks.len() {
        let ch = chunks.index_mut(c);
        out.extend_from_slice(&ch.out);
        if ch.bad {
            err.push_string(&ch.err);
            return false;
        }
    }
    return true;
}

pub(package) interface FoldHost {
    fn fold_rels(self: &mut Self, inputs: &Inputs, s: u32, ci: &Vector<u32>, rs: &mut Vector<FoldRel>);
    fn fold_apply(self: &mut Self, from: u32, into: u32);
}

/// Run two-stage safe ICF over candidates `all` (each `r0` carries its item index in `0..n`):
/// parallel byte hashing filters to hash-colliding candidates before extracting relocations and refining.
pub(package) fn run_fold<H: FoldHost>(h: &mut H, all: &mut Vector<FoldPart>, b: []u8, n: usize, jobs: u32) {
    let empty: []u32 = [];
    let dummy = Inputs::new();
    run_fold_impl(h, all, empty, &dummy, null, b, n, jobs);
}

pub(package) fn run_fold_inputs<H: FoldHost>(
    h: &mut H,
    all: &mut Vector<FoldPart>,
    files: []u32,
    inputs: &Inputs,
    n: usize,
    jobs: u32,
) {
    let empty: []u8 = [];
    run_fold_impl(h, all, files, inputs, inputs, empty, n, jobs);
}

fn run_fold_impl<H: FoldHost>(
    h: &mut H,
    all: &mut Vector<FoldPart>,
    files: []u32,
    host_inputs: &Inputs,
    raw_inputs: *const Inputs,
    single: []u8,
    n: usize,
    jobs: u32,
) {
    if all.len() < 2 {
        return;
    }
    fold_hashes_raw(all, files, raw_inputs, single, jobs);
    let mut hs = Vector::<u128>::with_capacity(all.len());
    for i in 0..all.len() {
        hs.push(all[i].hash as u128 << 32 | i as u64);
    }
    hs.sort();
    let mut shared = Vector::<bool>::new();
    shared.resize_default(all.len());
    for k in 0..hs.len() {
        if k > 0 && hs[k] >> 32 == hs[k - 1] >> 32 || k + 1 < hs.len() && hs[k] >> 32 == hs[k + 1] >> 32 {
            shared[(hs[k] & 0xFFFFFFFF) as usize] = true;
        }
    }
    let mut ci = Vector::<u32>::new();
    ci.resize_default(n);
    let mut ps = Vector::<FoldPart>::new();
    let mut idx = Vector::<u32>::new();
    let mut sfiles = Vector::<u32>::new();
    for i in 0..all.len() {
        if shared[i] {
            let s = all[i].r0;
            ci[s as usize] = ps.len() as u32 + 1;
            idx.push(s);
            ps.push(all[i]);
            if files.len() != 0 {
                sfiles.push(files[i]);
            }
        }
    }
    if ps.len() < 2 {
        return;
    }
    let mut rs = Vector::<FoldRel>::new();
    for i in 0..ps.len() {
        let r0 = rs.len() as u32;
        h.fold_rels(host_inputs, idx[i], &ci, &mut rs);
        let pi = ps.index_mut(i);
        pi.r0 = r0;
        pi.rn = rs.len() as u32 - r0;
    }
    let into = fold_raw(&ps, &rs, &sfiles, raw_inputs, single);
    for i in 0..into.len() {
        if into[i] != FOLD_NONE {
            h.fold_apply(idx[i], idx[into[i] as usize]);
        }
    }
}

pub(package) interface LinkGlobal: Copy {
    fn blank(id: u32) Self;
}

/// Global linker symbol table mapping interned names (`names`) to dense `gs` entries.
/// `glob[name_id]` stores `gs_idx + 1` (`0` = absent) for O(1) lookup without secondary hashing.
pub(package) struct SymTab<G: LinkGlobal> {
    pub(package) names: nm::Names,
    pub(package) glob: Vector<u32>, /// `name_id -> gs_idx + 1` (`0` = unallocated)
    pub(package) gs: Vector<G>,
}

extend<G: LinkGlobal> SymTab<G> {
    pub(package) fn new() SymTab<G> {
        return SymTab::<G> {
            names: nm::Names::with_capacity(1 << 20, 1 << 14),
            glob: Vector::<u32>::new(),
            gs: Vector::<G>::new(),
        };
    }

    pub(package) fn get(self: &mut Self, id: u32) u32 {
        if self.glob.len() <= id as usize {
            self.glob.resize_default(id as usize + 1);
        }
        if self.glob[id as usize] == 0 {
            self.gs.push(G::blank(id));
            self.glob[id as usize] = self.gs.len() as u32;
        }
        return self.glob[id as usize] - 1;
    }

    pub(package) fn intern(self: &mut Self, s: str) u32 {
        let id = self.names.intern(s);
        return self.get(id);
    }

    pub(package) const fn find(self: &Self, s: str) u32 {
        let id = self.names.find(s);
        if id < 0 || id as usize >= self.glob.len() || self.glob[id as usize] == 0 {
            return NONE;
        }
        return self.glob[id as usize] - 1;
    }

    pub(package) const fn of(self: &Self, id: u32) u32 {
        return self.glob[id as usize] - 1;
    }

    pub(package) const fn spell(self: &Self, id: u32) str {
        return self.names.spell(id);
    }
}

pub(package) const fn check_def(kind: u8, inc_weak: bool, prev_weak: bool) u8 {
    if kind != G_DEF {
        return DEF_TAKE;
    }
    if inc_weak {
        return DEF_SKIP;
    }
    return ast::pick(prev_weak, DEF_TAKE, DEF_DUP);
}

pub(package) fn dup_err(err: &mut String, name: str, prev: str, cur: str) bool {
    err.format_into("duplicate symbol '{}' in '{}' and '{}'", name, prev, cur);
    return false;
}

/// Reusable BFS worklist and liveness/address-taken flags for linker section garbage collection.
/// `taken[s]` tracks address-taken sections (bit 0) so safe ICF preserves pointer-identity semantics.
pub(package) struct Gc {
    pub(package) live: Vector<bool>,
    pub(package) work: Vector<u32>,
    pub(package) taken: Vector<u8>, /// non-zero if section address is taken (disables unsafe ICF merging)
}

extend Gc {
    pub(package) fn new(n: usize, ntaken: usize) Gc {
        let mut live = Vector::<bool>::new();
        live.resize_default(n);
        let mut taken = Vector::<u8>::new();
        if ntaken != 0 {
            taken.resize_default(ntaken);
        }
        return Gc { live: live, work: Vector::<u32>::new(), taken: taken };
    }

    pub(package) fn mark(self: &mut Self, s: u32) {
        if s != NONE && !self.live[s as usize] {
            self.live[s as usize] = true;
            self.work.push(s);
        }
    }

    pub(package) const fn take(self: &mut Self, s: u32) {
        if s != NONE && s as usize < self.taken.len() {
            self.taken[s as usize] |= 1;
        }
    }

    pub(package) fn root(self: &mut Self, s: u32) {
        self.mark(s);
        self.take(s);
    }
}

pub(package) interface GcHost {
    fn gc_visit(self: &mut Self, inputs: &Inputs, s: u32, gc: &mut Gc);
    fn gc_extra(self: &mut Self, inputs: &Inputs, gc: &mut Gc) bool;
}

pub(package) fn run_gc<H: GcHost>(h: &mut H, inputs: &Inputs, gc: &mut Gc) {
    loop {
        while let Some(s) = gc.work.pop() {
            h.gc_visit(inputs, s, gc);
        }
        if !h.gc_extra(inputs, gc) || gc.work.len() == 0 {
            break;
        }
    }
}

lemma fits_sext_holds(v: i64, bits: u32)
    requires bits == 16 || bits == 21 || bits == 28 || bits == 32
    ensures fits(v, bits) == (v << (64 - bits) as i64 >> (64 - bits) as i64 == v)
{
    if bits == 16 {} else if bits == 21 {} else if bits == 28 {} else {}
}

lemma a64_branch26_holds(insn: u32, delta: i64)
    requires fits(delta, 28) && (delta & 3) == 0
    ensures (a64_branch26(insn, delta) & 0xFC000000) == (insn & 0xFC000000)
    ensures (a64_branch26(insn, delta) & 0x3FFFFFF) as i64 << 38 >> 38 << 2 == delta
{}

lemma a64_adrp_holds(insn: u32, delta: i64)
    requires fits(delta, 21)
    ensures (a64_adrp(insn, delta) & 0x9F00001F) == (insn & 0x9F00001F)
    ensures ((a64_adrp(insn, delta) >> 5 & 0x7FFFF) << 2 | a64_adrp(insn, delta) >> 29 & 3) as i64 << 43 >> 43 == delta
{}

lemma a64_lo12_holds(insn: u32, target: u64, sh: u32)
    requires sh <= 4
    ensures (a64_lo12(insn, target, sh) & 0xFFC003FF) == (insn & 0xFFC003FF)
    ensures ((target & 0xFFF) as u32 & (1u32 << sh) - 1) != 0 || ((a64_lo12(insn, target, sh) >> 10 & 0xFFF) << sh) as u64 == (target & 0xFFF)
{
    if sh == 0 {} else if sh == 1 {} else if sh == 2 {} else if sh == 3 {} else {}
}

lemma a64_adrp_lo12_reconstructs(insn_hi: u32, insn_lo: u32, target: u64, pc: u64, sh: u32)
    requires sh <= 4 && ((target & 0xFFF) as u32 & (1u32 << sh) - 1) == 0
    requires fits(a64_page_delta(target, pc), 21)
    ensures (pc & ~0xFFFu64).wrapping_add(
        (((a64_adrp(insn_hi, a64_page_delta(target, pc)) >> 5 & 0x7FFFF) << 2 | a64_adrp(
            insn_hi,
            a64_page_delta(target, pc),
        ) >> 29 & 3) as i64 << 43 >> 43 << 12) as u64,
    ).wrapping_add((a64_lo12(insn_lo, target, sh) >> 10 & 0xFFF) << sh) == target
{
    let d = a64_page_delta(target, pc);
    a64_adrp_holds(insn_hi, d);
    a64_lo12_holds(insn_lo, target, sh);
    assert (pc & ~0xFFFu64).wrapping_add((d << 12) as u64) == (target & ~0xFFFu64) by {};
}

lemma align_up_idempotent(v: u64, k: u32)
    requires k < 64 && v <= 0xFFFFFFFFFFFFFFFF - (1u64 << k) && (v & (1u64 << k) - 1) == 0
    ensures align_up(v, 1u64 << k) == v
{}

lemma uleb_len_holds(v: u64)
    ensures v >= 128 || v >> 7 == 0
    ensures v < 128 || v >= 16384 || v >> 7 != 0 && v >> 14 == 0
    ensures v < 16384 || v >= 0x200000 || v >> 14 != 0 && v >> 21 == 0
{}
