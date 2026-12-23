// Shared linker core: file I/O, binary helpers, symbol table, GC worklist, ICF, parallel relocs.
import std::platform::fs;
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

/// The bytes of file `path`, None when it cannot be read in full.
pub(package) fn read(path: str) Option<Vector<u8>> {
    let mut b = Vector::<u8>::new();
    if !read_append(path, &mut b) {
        return None;
    }
    return Some(b);
}

/// The bytes of file `path`, None with `"cannot read '...'"` in `err` on failure.
pub(package) fn read_err(path: str, err: &mut String) Option<Vector<u8>> {
    let mut b = Vector::<u8>::new();
    if !read_input(path, &mut b, err) {
        return None;
    }
    return Some(b);
}

/// `read_append` of input `path`, its failure the reason in `err`.
pub(package) fn read_input(path: str, out: &mut Vector<u8>, err: &mut String) bool {
    if read_append(path, out) {
        return true;
    }
    err.format_into("cannot read '{}'", path);
    return false;
}

/// Append the bytes of file `path` to `out`; false when it cannot be read.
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
    // Bounded by the file's size: each step reads at least one byte or stops.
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

/// The objects a link takes from memory in place of their files, by path: the ones the build that links
/// them just wrote.
pub(package) struct Mem {
    pub(package) objs: Map<String, Vector<u8>>,
}

extend Mem {
    pub(package) fn new() Mem {
        return Mem { objs: Map::<String, Vector<u8>>::new() };
    }
}

/// Append the bytes of object `path` that `mem` holds (null: none) to `blob`, and let them go; false when
/// it holds none.
pub(package) fn take_held(mem: *mut Mem, path: str, blob: &mut Vector<u8>) bool {
    if mem == null {
        return false;
    }
    let m = unsafe &mut *mem;
    if m.objs.len() == 0 {
        return false;
    }
    let key = String::from_str(path);
    switch m.objs.remove(&key) {
        Some(b) => {
            blob.extend_from_slice(&b);
            return true;
        },
        None => {
            return false;
        },
    }
}

/// Write `bytes` to `path` with mode 0o755, formatting `"cannot write '...'"` into `err` on failure.
pub(package) fn write_out(path: str, bytes: []u8, err: &mut String) bool {
    if !write(path, bytes, 0o755) {
        err.format_into("cannot write '{}'", path);
        return false;
    }
    return true;
}

/// Write `bytes` to a new file `path` with permission bits `mode`: any file there is removed first, so a
/// running or code-signed copy keeps its own bytes. False when a step fails.
pub(package) fn write(path: str, bytes: []u8, mode: u32) bool {
    let _ = fs::unlink(path);
    let opened = fs::open(path, fs::OpenOptions { write: true, create: true, truncate: true, mode: mode });
    if opened.is_err() {
        return false;
    }
    let mut f = opened.unwrap();
    return f.write_all(bytes).is_ok() && f.close().is_ok() && keep_mode(path, mode);
}

// Give `path` permission bits `mode` past the umask.
@platform(!wasm)
fn keep_mode(path: str, mode: u32) bool {
    return fs::set_permissions(path, mode).is_ok();
}
// WASI files have no permission bits.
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

/// Locate the arm64 slice of a Mach-O universal binary (`0xCAFEBABE`), or `(true, 0, b.len())` if not fat.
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

/// Reorder `items` in place by ascending `keys` (low 32 bits = old index), returning `old -> new`.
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

/// First index in `lo..hi` where `pred(i)` is false.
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

/// Advance arm64 code section placement with `keep_pad`, updating `moved` and returning the new offset.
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

/// An output image by its address and size: the tasks that copy and relocate input sections write
/// through it, each into its own sections' bytes, and nothing resizes the image meanwhile.
pub(package) struct Img {
    ptr: *mut u8,
    len: usize,
}

extend Img as Copy {}

// The image outlives the tasks of the stage that writes it; their byte ranges are disjoint.
unsafe extend Img as Send {}

extend Img {
    pub(package) const fn of(v: &mut Vector<u8>) Img {
        return Img { ptr: v.as_mut_ptr(), len: v.len() };
    }

    fn at(self: Img, at: usize, n: usize) *mut u8 {
        assert(at + n <= self.len, "an access past the image");
        return unsafe (self.ptr + at);
    }

    pub(package) fn r8(self: Img, at: usize) u8 {
        return unsafe self.at(at, 1)[0];
    }

    pub(package) fn p8(self: Img, at: usize, v: u8) {
        unsafe self.at(at, 1)[0] = v;
    }

    pub(package) fn r16(self: Img, at: usize) u32 {
        let p = self.at(at, 2);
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

    /// `b` at `at`.
    pub(package) fn put(self: Img, at: usize, b: []u8) {
        let p = self.at(at, b.len());
        unsafe SliceMut::<u8> { ptr: p, len: b.len() }.copy_from_slice(b);
    }
}

/// The chunks of a linker's input sections: a fixed count, so a chunk's work does not depend on the workers.
pub(package) const SEC_CHUNKS: u64 = 64;

/// Into `out`, the end of each chunk of `w.len()` items of about equal total weight `w` (SEC_CHUNKS of them,
/// fewer when the items are few).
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

/// The size of `v` as unsigned LEB128.
pub(package) const fn uleb_len(v: u64) usize {
    let mut n: usize = 1;
    let mut x = v >> 7;
    while x != 0 {
        n += 1;
        x = x >> 7;
    }
    return n;
}

/// The unsigned LEB128 at `*at` of `b`, `*at` moved past it; `b.len()` ends a truncated one.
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

/// The NUL-terminated string at `at` of `b` (to the end when unterminated).
pub(package) const fn cstr<'a>(b: Slice<'a, u8>, at: usize) str<'a> {
    let mut e = at;
    while e < b.len() && b[e] != 0 {
        e += 1;
    }
    return unsafe str::from_raw(b.as_ptr() + at, e - at);
}

/// Whether `p` names a regular file.
pub(package) fn is_file(p: str) bool {
    let m = fs::stat(p);
    return m.is_ok() && m.unwrap().kind == fs::FileKind::File;
}

/// The last component of POSIX path `p`.
pub(package) const fn basename(p: str) str {
    let mut i = p.len();
    while i > 0 && p.byte_at(i - 1) != b'/' {
        i -= 1;
    }
    return p.slice(i, p.len());
}

/// The big-endian 32-bit word at `at` of `b`.
pub(package) const fn be32(b: []u8, at: usize) u32 {
    return b[at] as u32 << 24 | b[at + 1] as u32 << 16 | b[at + 2] as u32 << 8 | b[at + 3] as u32;
}

/// `v` rounded up to a multiple of `a` (a power of two).
pub(package) const fn align_up(v: u64, a: u64) u64 {
    return v + a - 1 & ~(a - 1);
}

// `align_up` of a power of two: the least multiple of it at or above `v`. Clearing the low bits of `v + a -
// 1` leaves the multiple of `a` below it.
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

/// The version an Apple SDK's `SDKSettings.json` (`b`) names, as a Mach-O version word (major << 16 |
/// minor << 8 | patch): the string of its first `"Version"` key; 0 when it has none.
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
        // The colon and the string's quote.
        let mut i = at + k;
        while i < n && (b[i] == b' ' || b[i] == b':') {
            i += 1;
        }
        if i >= n || b[i] != b'"' {
            return 0;
        }
        i += 1;
        let mut v: u32 = 0;
        // Up to three numbers between dots.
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

/// arm64 code stays off a boundary of this many bytes (`keep_pad`): a processor runs code that holds one
/// a cycle late each time it passes it (Apple M-series: a function of 5 instructions or a loop of 7 that
/// holds one takes 4 cycles in place of 3; boundaries of 64 to 2048 bytes cost nothing).
const KEEP_PAGE: u64 = 4096;
// A function or a loop of at most this many bytes stays off the boundary: longer code passes it once in
// more cycles, and each move costs up to this many bytes of padding.
const KEEP_MAX: u64 = 128;
// `keep_pad` moves its code at most this many times.
const KEEP_TRIES: u32 = 8;

/// A function that fits one line of this many bytes stays inside one where the link's processors show
/// the cost of the boundary between two (`keep_pad`; a Neoverse N2 runs a function of 5 instructions
/// that holds one 6% slower and a loop no slower; Apple M-series: nothing).
pub(package) const KEEP_LINE: u64 = 64;

/// The bytes to leave before arm64 code `code` (a function, or an object's whole code) that would start
/// at address `addr`, a multiple of `align` (a power of two, 4 at least): first, with lines of `line`
/// bytes (0: the link keeps no lines), the move to the next line of code that fits one line and would
/// hold a boundary between two; then the fewest more, the place in the line kept, after which no
/// KEEP_PAGE boundary falls inside the code when it has at most KEEP_MAX bytes, nor inside a loop of at
/// most KEEP_MAX bytes of it. The first move alone when KEEP_TRIES moves find no such place.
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
        // One step per boundary inside the code.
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

// The least offset in arm64 code `code` of what must not hold a boundary at offset `o` inside (`keep_pad`):
// 0 for code of at most KEEP_MAX bytes, else the head of the widest loop of at most KEEP_MAX bytes (the
// target of a backward branch, up to the branch) that begins before `o` and ends at it or after; `o`
// when none does.
const fn kept_start(code: []u8, o: u64) u64 {
    let n = code.len() as u64;
    if n <= KEEP_MAX {
        return 0;
    }
    let mut h = o;
    let mut x = o & ~3u64;
    // The branch of such a loop is less than KEEP_MAX bytes after `o`.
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

// The bytes arm64 instruction `w` branches back by: a conditional branch, a compare or test and branch, or
// a jump, to a lower address; 0 for any other word.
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

/// Whether export list `exports` (None: every global) names `name`.
pub(package) fn listed(exports: &Option<Set<String>>, name: str) bool {
    return switch exports {
        Some(s) => {
            let k = String::from_str(name);
            s.contains(&k)
        },
        None => true,
    };
}

/// The undefined symbols of a link: their count and the names of the first 20.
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

    /// Whether no symbol is missing; else the report in `err`.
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

// ---- identical code folding ------------------------------------------------------------------------------

/// A function a link may fold into an identical one (`fold`): its bytes `at .. at + len` of the input, what
/// else must be the same (`key`: the format's alignment, flags and unwind rules), the hash of both
/// (`fold_hashes`), and its relocations `rels[r0 .. r0 + rn]`, in place order.
pub(package) struct FoldPart {
    pub(package) at: usize,
    pub(package) len: usize,
    pub(package) key: u64,
    pub(package) hash: u64,
    pub(package) r0: u32,
    pub(package) rn: u32,
}

/// A relocation of a `FoldPart`: its place in the part, its kind (the format's fields but the target and the
/// addend), and its target: part `part`, or (`part` NONE) any other target `tgt` (the format's exact name of a
/// symbol or section, `FOLD_GLOBAL`, `FOLD_ABS`, `FOLD_SECTION`), at `val` (offset and addend).
pub(package) struct FoldRel {
    pub(package) off: u32,
    pub(package) kind: u32,
    pub(package) part: u32,
    pub(package) tgt: u64,
    pub(package) val: u64,
}

extend FoldPart as Copy {}
extend FoldRel as Copy {}

pub(package) const FOLD_NONE: u32 = 0xFFFFFFFF;
/// The tags of a `FoldRel`'s other target: a global symbol (its id below), an absolute value (`val`), an input
/// section (its index below).
pub(package) const FOLD_GLOBAL: u64 = 1u64 << 32;
pub(package) const FOLD_ABS: u64 = 2u64 << 32;
pub(package) const FOLD_SECTION: u64 = 3u64 << 32;

/// Each part's `hash` of its key and bytes, on `jobs` workers. Only parts of one hash may fold: a caller
/// lists the relocations of those alone, and takes the others as the targets they are.
pub(package) fn fold_hashes(ps: &mut Vector<FoldPart>, b: []u8, jobs: u32) {
    let mut fc = FoldCtx { ps: ps.as_mut_ptr(), n: ps.len(), b: b.ptr, blen: b.len };
    par::chunks((ps.len() + FOLD_CHUNK - 1) / FOLD_CHUNK, jobs, fold_chunk, (&mut fc) as *mut FoldCtx);
}

// The parts a job of `fold_hashes` takes.
const FOLD_CHUNK: usize = 256;

// What `fold_chunk` reads and writes: the parts and the bytes.
struct FoldCtx {
    ps: *mut FoldPart,
    n: usize,
    b: *const u8,
    blen: usize,
}

// The hashes of chunk `c` of the parts, each part's into its own `hash`.
const fn fold_chunk(ctx: *mut void, c: usize) {
    let fc = unsafe &*(ctx as *const FoldCtx);
    let lo = c * FOLD_CHUNK;
    let hi = (lo + FOLD_CHUNK).min(fc.n);
    for i in lo..hi {
        let p = unsafe &mut fc.ps[i];
        let mut h = (p.key ^ p.len as u64).wrapping_mul(0x9E3779B97F4A7C15);
        let base = unsafe (fc.b + p.at);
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

/// Per part of `ps`, the part it folds into: the first of its class, NONE for that one and for a part alone. A
/// class holds parts of the same key, bytes and relocations, a relocation's target part counting by its
/// class: the classes split until every part's targets' classes agree (partition refinement, as LLD's
/// identical code folding), so two parts of a class run the same code on the same data.
pub(package) fn fold(ps: &Vector<FoldPart>, rs: &Vector<FoldRel>, b: []u8) Vector<u32> {
    let n = ps.len();
    let mut cls = Vector::<u32>::new();
    cls.resize_default(n);
    let mut keys = Vector::<u128>::with_capacity(n);
    // The parts with a relocation against a part: the others never split after the first classes.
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
    // The first classes: the same constant parts (`fold_same`).
    let empty_cls: []u32 = [];
    let mut nc = fold_group(&keys, empty_cls, &mut cls, 0, false, |x: usize, y: usize| fold_same(&ps[x], &ps[y], rs, b));
    let mut next = Vector::<u32>::new();
    next.resize_default(n);
    // Each round splits a class or ends: at most one round per part.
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
        // A class keeps its id when no part of it moves; a split gives the moved parts new ones.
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
    // The first part of each class, by index.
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

// Group sorted `keys` (`[old << 96 |] hash << 32 | part`) into classes in `out` (`refine`: keep first
// group's old class from `cls`, else allocate fresh ids from `nc0`). Returns the class count.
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
// Whether parts `p` and `q` have the same constant parts: key, bytes, relocations but their target parts.
const fn fold_same(p: &FoldPart, q: &FoldPart, rs: &Vector<FoldRel>, b: []u8) bool {
    if p.key != q.key || p.len != q.len || p.rn != q.rn || b[p.at..p.at + p.len] != b[q.at..q.at + q.len] {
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

// Whether the target parts of `p`'s and `q`'s relocations (the same constant parts) are of one class each.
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

/// A call between two code sections a link orders (`order`): from section `from` to section `to`, weight
/// `w` (`ob::OCall`: `ob::CALL_UNIT` per run of the caller).
pub(package) struct OrderCall {
    pub(package) from: u32,
    pub(package) to: u32,
    pub(package) w: u32,
}

extend OrderCall as Copy {}

/// The calls between code sections a link reads from the objects' records (`ob::OCall`), the sections
/// they name numbered in the order they come (`order`'s sections).
pub(package) struct CallGraph {
    node: Vector<u32>, // per input section, its number (NONE32: none)
    of: Vector<u32>, // per number, its input section
    size: Vector<u64>,
    cs: Vector<OrderCall>,
}

extend CallGraph {
    /// No calls yet, of a link of `ns` input sections.
    pub(package) fn new(ns: usize) CallGraph {
        let mut node = Vector::<u32>::with_capacity(ns);
        for _ in 0..ns {
            node.push(ob::NONE32);
        }
        return CallGraph {
            node: node,
            of: Vector::<u32>::new(),
            size: Vector::<u64>::new(),
            cs: Vector::<OrderCall>::new(),
        };
    }

    /// A call record of section `from` (of `fs` bytes) to section `to` (`ts` bytes), weight `w`.
    pub(package) fn call(self: &mut Self, from: u32, fs: u64, to: u32, ts: u64, w: u32) {
        for (x, z) in [(from, fs), (to, ts)] {
            if self.node[x as usize] == ob::NONE32 {
                let n = self.of.len() as u32;
                self.node[x as usize] = n;
                self.of.push(x);
                self.size.push(z);
            }
        }
        self.cs.push(OrderCall { from: self.node[from as usize], to: self.node[to as usize], w: w });
    }

    /// Whether a record names input section `s`.
    pub(package) const fn named(self: &Self, s: usize) bool {
        return self.node[s] != ob::NONE32;
    }

    /// The input sections the records name, in the order of the calls between them (`order`).
    pub(package) fn sections(self: &Self) Vector<u32> {
        let ord = order(&self.size, &self.cs);
        let mut out = Vector::<u32>::with_capacity(ord.len());
        for i in 0..ord.len() {
            out.push(self.of[ord[i] as usize]);
        }
        return out;
    }
}

/// Bucketed inter-function call-graph layout shared by ELF, Mach-O, and PE linkers.
/// Orders each code bucket (e.g. hot / normal / cold) independently via `CallGraph` + Ext-TSP
/// (`order`) so distances inside hot or warm code are never distorted by cold sections.
pub(package) struct CallBuckets {
    gs: Vector<CallGraph>,
    bucket: Vector<u32>, // per input section: dense bucket index 0..gs.len(), or NONE if not live code
}

extend CallBuckets {
    pub(package) fn new(ns: usize, nb: usize, bucket: Vector<u32>) CallBuckets {
        let mut gs = Vector::<CallGraph>::with_capacity(nb);
        for _ in 0..nb {
            gs.push(CallGraph::new(ns));
        }
        return CallBuckets { gs: gs, bucket: bucket };
    }

    /// Record one intra-bucket call edge `from -> to` of weight `w` between live code sections.
    pub(package) fn edge(self: &mut Self, from: u32, fs: u64, to: u32, ts: u64, w: u32) {
        if from == NONE || to == NONE || from == to || w == 0 {
            return;
        }
        let bf = self.bucket[from as usize];
        if bf != NONE && bf == self.bucket[to as usize] {
            self.gs.index_mut(bf as usize).call(from, fs, to, ts, w);
        }
    }

    /// Decode 12-byte `OCall` records at `b[off..off+size]` (symbol base `sym0`), resolving each
    /// symbol to its canonical surviving `(section, size)` with `resolve` (`NONE` for none).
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

    /// Build the full input-section layout sequence (`L.seq`), ordering each bucket independently
    /// and keeping unnamed code sections of each bucket in input order.
    pub(package) fn seq(self: &Self, text: &Vector<bool>) Vector<u32> {
        let ns = text.len();
        let nb = self.gs.len();
        let mut placed = Vector::<u32>::new();
        for bi in 0..nb {
            let ord = self.gs[bi].sections();
            placed.extend_copy(&ord);
            for s in 0..ns {
                if text[s] && self.bucket[s] == bi as u32 && !self.gs[bi].named(s) {
                    placed.push(s as u32);
                }
            }
        }
        return place_seq(text, &placed);
    }

    /// Build per-section layout ranks (used by PE COFF), assigning dense ranks `(bi << 32) | i` per
    /// bucket and stable input-order ranks after the ordered sections of each bucket.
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

/// The input sections `0 .. text.len()` in their order, but those of `text` in the order of `placed` (each
/// of them once).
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

// The most bytes a cluster of `order` grows to, and how many times its density (runs per byte) may fall
// when a section joins it (LLD's call graph sort's).
const ORDER_CLUSTER: u64 = 1 << 20;
const ORDER_DENSITY: u64 = 8;
// The runs `order` counts a section at most (4096x CALL_UNIT prevents exponential static blowup across deep call graphs).
const ORDER_RUNS_MAX: u64 = 1 << 16;

// Ext-TSP distance thresholds (bytes): 4 KiB L1i hot window, 16 KiB iTLB page, 64 KiB L2i, 256 KiB cluster cutoff.
const ETSP_NEAR: u64 = 4096;
const ETSP_MID: u64 = 16384;
const ETSP_FAR: u64 = 65536;
const ETSP_MAX: u64 = 262144;
// Maximum neighboring chains re-evaluated per merge, and maximum nodes scanned per chain endpoint.
const ETSP_NBR_CAP: usize = 64;
const ETSP_EVAL_CAP: usize = 256;
// Maximum chain sizes eligible for interior chain splitting (`A[0..s] + B + A[s..]`).
const ETSP_SPLIT_BIG: u32 = 16;
const ETSP_SPLIT_SMALL: u32 = 8;
const ETSP_SPLIT_BYTES: u64 = 4096;

// Candidate chain merge in `order`'s max-heap (`sa`, `sb` are the roots' generation stamps).
struct MergeCand {
    gain: u128,
    first: u32,
    second: u32,
    sa: u32,
    sb: u32,
}

extend MergeCand as Copy {}

// Tiered continuous ext-TSP score for a call edge of weight `w` across byte distance `dist`:
// strong locality within 4 KiB (L1i), decaying smoothly through 16 KiB, 64 KiB, and 256 KiB;
// backward calls are discounted by 1/2 (Newell & Pupyrev).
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

// Evaluate all cross-chain edges between roots `ca` and `cb_id` across exact byte offsets in both
// orientations (`ca + cb_id` vs `cb_id + ca`), returning the winning merge candidate (gain == 0 if none).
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
        // Skip interior nodes strictly further than ETSP_MAX from both ends of `sm`.
        if pu >= ETSP_MAX && cb[sm as usize] > pu + su + ETSP_MAX {
            u = next[u as usize];
            continue;
        }
        // Outgoing edges `u -> v` into `lg`.
        for oe in odeg[u as usize] as usize..odeg[u as usize + 1] as usize {
            let v = out_to[oe];
            if order_root(up, v) != lg {
                continue;
            }
            let pv = pos[v as usize];
            let w = out_w[oe];
            if sm == ca {
                // `u` in `ca`, `v` in `cb_id`: forward in `ca + cb_id`, backward in `cb_id + ca`.
                g_ab += ext_tsp_edge(w, ba + pv - mid_u, true);
                g_ba += ext_tsp_edge(w, bb + mid_u - pv, false);
            } else {
                // `u` in `cb_id`, `v` in `ca`: backward in `ca + cb_id`, forward in `cb_id + ca`.
                g_ab += ext_tsp_edge(w, ba + mid_u - pv, false);
                g_ba += ext_tsp_edge(w, bb + pv - mid_u, true);
            }
        }
        // Incoming edges `v -> u` from `lg`.
        for ie in deg[u as usize] as usize..deg[u as usize + 1] as usize {
            let v = eo[ie];
            if order_root(up, v) != lg {
                continue;
            }
            let pv = pos[v as usize];
            let mid_v = pv + sz[v as usize] / 2;
            let w = ew[ie];
            if sm == ca {
                // `v` in `cb_id`, `u` in `ca`: backward in `ca + cb_id`, forward in `cb_id + ca`.
                g_ab += ext_tsp_edge(w, ba + mid_v - pu, false);
                g_ba += ext_tsp_edge(w, bb + pu - mid_v, true);
            } else {
                // `v` in `ca`, `u` in `cb_id`: forward in `ca + cb_id`, backward in `cb_id + ca`.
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
    // Symmetric tie (e.g. equal mutual callers): put higher root first to preserve C3 tie-breaking.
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

// Total ext-TSP score of all edges with both endpoints inside ordered node list `seq`.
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

/// The order of the code sections of sizes `size` by the calls `cs` between them, using Newell & Pupyrev's
/// ext-TSP chain clustering and splitting: execution runs are estimated first (`runs`), then a max-heap
/// greedily merges chains by exact ext-TSP score gain across all cross-chain edges (tiered 4 KiB / 16 KiB /
/// 64 KiB windows, backward calls discounted by 1/2), evaluating both orientations (`A + B` vs `B + A`) and
/// interior chain splitting (`A[0..s] + B + A[s..]`) within `ORDER_CLUSTER` bytes and `ORDER_DENSITY` density
/// ratio. Finally, clusters are ordered densest first with deterministic tie-breaking.
pub(package) fn order(size: &Vector<u64>, cs: &Vector<OrderCall>) Vector<u32> {
    let n = size.len();
    if n == 0 {
        return Vector::<u32>::new();
    }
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
    // Incoming (`eo`, `ew`) and outgoing (`out_to`, `out_w`) CSR call graphs with edge weight `runs[from] * w`.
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
    // Chains: union-find forest (`up`), ordered list (`head`, `tail`, `next`), node count (`clen`),
    // byte offset inside chain (`pos`), runs (`cw`), bytes (`cb`), and merge generation (`stamp`).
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
    // Seed max-heap with every unique adjacent pair `(u, v)` (`u < v`).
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
    // Scratch buffers for chain splitting and neighbor collection.
    let mut tmp_pos = Vector::<u64>::new();
    tmp_pos.resize_default(n);
    let mut tmp_mark = Vector::<u32>::new();
    tmp_mark.resize_default(n);
    let mut mark_tok: u32 = 0;
    let mut a_nodes = Vector::<u32>::new();
    let mut b_nodes = Vector::<u32>::new();
    let mut trial = Vector::<u32>::new();
    let mut nbrs = Vector::<u32>::new();
    // Each pop either discards a stale candidate or merges two chains (`<= n - 1` merges total).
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
        // Check whether interior chain splitting (`A[0..cut] + B + A[cut..]`) strictly improves total ext-TSP score.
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
            // Baseline score of concatenation `f + s`.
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
                // Splice `sml` into `big` after `a_nodes[best_cut - 1]`, keeping `f` as the union-find root.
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
        // Recompute exact byte offsets inside merged chain `f`.
        let mut off: u64 = 0;
        let mut x = head[f as usize];
        let mut steps: usize = 0;
        while x != ob::NONE32 && steps < n {
            steps += 1;
            pos[x as usize] = off;
            off += sz[x as usize];
            x = next[x as usize];
        }
        // Collect unique active neighbor chains of `f` (bounded to ETSP_NBR_CAP) and re-score.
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
    let mut roots = Vector::<u32>::new();
    for v in 0..n {
        if up[v] == v as u32 {
            roots.push(v as u32);
        }
    }
    roots.as_mut_slice().sort_stable_by(
        |x: &u32, y: &u32| {
            // Density by cross products: runs below 2^62, bytes below 2^32 a cluster's past ORDER_CLUSTER.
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
        // Each step passes one section of the cluster: at most n steps in all.
        while v != ob::NONE32 {
            out.push(v);
            v = next[v as usize];
        }
    }
    return out;
}

// The root of section `v`'s cluster in `order`'s forest `up`, the path to it shortened.
const fn order_root(up: &mut Vector<u32>, v: u32) u32 {
    let mut r = v;
    // Each step climbs one level: at most the forest's height.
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

// How often each of the `n` sections runs, in `ob::CALL_UNIT`s, from the calls `cs`: once, plus for each
// call into it the caller's runs by the call's weight, the callers first. The sections that call each other
// in a cycle (a strongly connected component, Tarjan's) are counted together: the calls between them bring
// nothing. At most ORDER_RUNS_MAX.
fn runs(n: usize, cs: &Vector<OrderCall>, comp_out: &mut Vector<u32>) Vector<u64> {
    // The calls by caller and by callee.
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
    // Tarjan's components without recursion: `comp` per section, `done` the sections as their components
    // complete (callees' first).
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
        // Each step passes one call or completes one section: at most n + cs.len() steps per root.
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
                // Each step pops one section of the component.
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
    // The components in reverse: every caller outside a section's component is counted before it.
    let mut r = Vector::<u64>::with_capacity(n);
    for _ in 0..n {
        r.push(ob::CALL_UNIT);
    }
    let mut i = done.len();
    // Each step counts one section.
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

struct RelChunk<R> {
    lo: u32,
    hi: u32,
    out: Vector<R>,
    bad: bool,
    err: String,
}

struct RelCtx<L, R> {
    l: *const L,
    b: *const u8,
    blen: usize,
    img: Img,
    chunks: *mut RelChunk<R>,
    f: fn(&L, []u8, Img, usize, &mut Vector<R>, &mut String) bool,
}

fn rel_chunk_run<L, R>(ctx: *mut void, c: usize) {
    let x = unsafe &*(ctx as *const RelCtx<L, R>);
    let ch = unsafe &mut *(x.chunks + c);
    let b = unsafe Slice::<u8> { ptr: x.b, len: x.blen };
    for s in ch.lo as usize..ch.hi as usize {
        if !x.f(unsafe &*x.l, b, x.img, s, &mut ch.out, &mut ch.err) {
            ch.bad = true;
            return;
        }
    }
}

/// Apply per-section relocation callback `f` across `0..n` in parallel chunks weighted by `weight`,
/// merging per-chunk outputs into `out` in section order. Fails on the first chunk error in section order.
pub(package) fn run_relocs<L, R: Copy>(
    l: &L,
    b: []u8,
    img: &mut Vector<u8>,
    n: usize,
    weight: fn(&L, usize) u64,
    jobs: u32,
    f: fn(&L, []u8, Img, usize, &mut Vector<R>, &mut String) bool,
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
    let mut cx = RelCtx::<L, R> { l: l, b: b.ptr, blen: b.len(), img: Img::of(img), chunks: chunks.as_mut_ptr(), f: f };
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

/// Format-specific hooks for identical code folding (`run_fold`).
pub(package) interface FoldHost {
    /// Emit relocations of shared candidate `s` into `rs`, using 1-based candidate index `ci`.
    fn fold_rels(self: &mut Self, b: []u8, s: u32, ci: &Vector<u32>, rs: &mut Vector<FoldRel>);
    /// Fold item `from` into canonical item `into`.
    fn fold_apply(self: &mut Self, from: u32, into: u32);
}

/// Run safe identical code folding over candidate `all` (each `r0` its item index in `0..n`).
pub(package) fn run_fold<H: FoldHost>(h: &mut H, all: &mut Vector<FoldPart>, b: []u8, n: usize, jobs: u32) {
    if all.len() < 2 {
        return;
    }
    fold_hashes(all, b, jobs);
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
    for i in 0..all.len() {
        if shared[i] {
            let s = all[i].r0;
            ci[s as usize] = ps.len() as u32 + 1;
            idx.push(s);
            ps.push(all[i]);
        }
    }
    if ps.len() < 2 {
        return;
    }
    let mut rs = Vector::<FoldRel>::new();
    for i in 0..ps.len() {
        let r0 = rs.len() as u32;
        h.fold_rels(b, idx[i], &ci, &mut rs);
        let pi = ps.index_mut(i);
        pi.r0 = r0;
        pi.rn = rs.len() as u32 - r0;
    }
    let into = fold(&ps, &rs, b);
    for i in 0..into.len() {
        if into[i] != FOLD_NONE {
            h.fold_apply(idx[i], idx[into[i] as usize]);
        }
    }
}

// ---- shared global symbol table -------------------------------------------------------------------------

/// A linker's global symbol entry, default-initialized for a name id.
pub(package) interface LinkGlobal: Copy {
    fn blank(id: u32) Self;
}

/// Shared interned global symbol table: name pool, name-id -> 1-based global map, and global entries.
pub(package) struct SymTab<G: LinkGlobal> {
    pub(package) names: nm::Names,
    pub(package) glob: Vector<u32>,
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

    /// Global index for interned name `id`, creating an undefined entry when new.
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

    /// Intern `s` and return its global index.
    pub(package) fn intern(self: &mut Self, s: str) u32 {
        let id = self.names.intern(s);
        return self.get(id);
    }

    /// Global index of `s` when already present, else NONE.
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

/// Resolution outcome for an incoming definition against an existing global of `kind`.
pub(package) const fn check_def(kind: u8, inc_weak: bool, prev_weak: bool) u8 {
    if kind != G_DEF {
        return DEF_TAKE;
    }
    if inc_weak {
        return DEF_SKIP;
    }
    return ast::pick(prev_weak, DEF_TAKE, DEF_DUP);
}

/// Record a duplicate symbol diagnostic in `err` and return false.
pub(package) fn dup_err(err: &mut String, name: str, prev: str, cur: str) bool {
    err.format_into("duplicate symbol '{}' in '{}' and '{}'", name, prev, cur);
    return false;
}

// ---- shared section garbage collection ------------------------------------------------------------------

/// Reachability worklist and safe-ICF address-taken flags shared by all linkers.
pub(package) struct Gc {
    pub(package) live: Vector<bool>,
    pub(package) work: Vector<u32>,
    pub(package) taken: Vector<u8>,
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

/// Format-specific hooks for reachability garbage collection (`run_gc`).
pub(package) interface GcHost {
    /// Scan live item `s`, marking targets live and non-call targets taken.
    fn gc_visit(self: &mut Self, b: []u8, s: u32, gc: &mut Gc);
    /// Format-specific side edges (`SHF_LINK_ORDER`, `.eh_frame`, COMDAT assoc); false if none.
    fn gc_extra(self: &mut Self, b: []u8, gc: &mut Gc) bool;
}

/// Drain `gc.work` to a fixed point via `h`.
pub(package) fn run_gc<H: GcHost>(h: &mut H, b: []u8, gc: &mut Gc) {
    loop {
        while let Some(s) = gc.work.pop() {
            h.gc_visit(b, s, gc);
        }
        if !h.gc_extra(b, gc) || gc.work.len() == 0 {
            break;
        }
    }
}

// ---- Relocation bit-packing, range, and alignment proofs ----

// `fits(v, bits)`: for every linker relocation width (16, 21, 28, 32), `v` fits in a signed `bits`-bit
// two's-complement field iff truncating and sign-extending from `bits` bits recovers `v`.
lemma fits_sext_holds(v: i64, bits: u32)
    requires bits == 16 || bits == 21 || bits == 28 || bits == 32
    ensures fits(v, bits) == (v << (64 - bits) as i64 >> (64 - bits) as i64 == v)
{
    if bits == 16 {} else if bits == 21 {} else if bits == 28 {} else {}
}

// `a64_branch26`: preserves opcode bits [31:26] and encodes a 4-byte aligned displacement in ±128 MiB
// (`fits(delta, 28)`) so the processor's sign-extended 26-bit word offset * 4 recovers `delta`.
lemma a64_branch26_holds(insn: u32, delta: i64)
    requires fits(delta, 28) && (delta & 3) == 0
    ensures (a64_branch26(insn, delta) & 0xFC000000) == (insn & 0xFC000000)
    ensures (a64_branch26(insn, delta) & 0x3FFFFFF) as i64 << 38 >> 38 << 2 == delta
{}

// `a64_adrp`: preserves opcode and Rd (`0x9F00001F`), splits a 21-bit signed delta into `immlo` [30:29] and
// `immhi` [23:5], and sign-extension of `immhi:immlo` recovers `delta`.
lemma a64_adrp_holds(insn: u32, delta: i64)
    requires fits(delta, 21)
    ensures (a64_adrp(insn, delta) & 0x9F00001F) == (insn & 0x9F00001F)
    ensures ((a64_adrp(insn, delta) >> 5 & 0x7FFFF) << 2 | a64_adrp(insn, delta) >> 29 & 3) as i64 << 43 >> 43 == delta
{}

// `a64_lo12`: preserves opcode and registers (`0xFFC003FF`), packs `(target & 0xFFF) >> sh` into [21:10]
// without overflow, and when `target` is aligned to `1 << sh`, shifting back recovers `target & 0xFFF`.
lemma a64_lo12_holds(insn: u32, target: u64, sh: u32)
    requires sh <= 4
    ensures (a64_lo12(insn, target, sh) & 0xFFC003FF) == (insn & 0xFFC003FF)
    ensures ((target & 0xFFF) as u32 & (1u32 << sh) - 1) != 0 || ((a64_lo12(insn, target, sh) >> 10 & 0xFFF) << sh) as u64 == (target & 0xFFF)
{
    if sh == 0 {} else if sh == 1 {} else if sh == 2 {} else if sh == 3 {} else {}
}

// `a64_page_delta` + `a64_adrp` + `a64_lo12`: the ADRP page base plus the scaled LO12 offset reconstructs
// the exact target address `target` whenever the page delta fits in 21 signed bits and `target` is aligned
// to `1 << sh`.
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

// `align_up` is idempotent on multiples of `2^k`.
lemma align_up_idempotent(v: u64, k: u32)
    requires k < 64 && v <= 0xFFFFFFFFFFFFFFFF - (1u64 << k) && (v & (1u64 << k) - 1) == 0
    ensures align_up(v, 1u64 << k) == v
{}

// `uleb_len`: exact byte-length bounds for 1-byte (`< 128`) and 2-byte (`128..16383`) unsigned LEB128.
lemma uleb_len_holds(v: u64)
    ensures v >= 128 || v >> 7 == 0
    ensures v < 128 || v >= 16384 || v >> 7 != 0 && v >> 14 == 0
    ensures v < 16384 || v >= 0x200000 || v >> 14 != 0 && v >> 21 == 0
{}
