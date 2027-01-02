// Format-independent native object buffer filled by code generators and consumed by ELF, Mach-O,
// and COFF writers. Stores sections, symbols, relocations, unwind frames, DWARF line metadata, and
// static call-graph weights. Relocation kinds stay ISA-native (`R_*`) and symbol names stay unprefixed;
// format writers translate relocation types and apply target symbol prefixes.

import utils::names as nm;
import ast::ast as ast;

// Built-in section kinds in emission order; `S_BSS`/`S_TBSS` carry zero-filled `size` with empty `bytes`.
pub(package) const S_TEXT: u8 = 0;
pub(package) const S_CSTR: u8 = 1;
pub(package) const S_RODATA: u8 = 2;
pub(package) const S_RELRO: u8 = 3;
pub(package) const S_DATA: u8 = 4;
pub(package) const S_TDATA: u8 = 5;
pub(package) const S_BSS: u8 = 6;
pub(package) const S_TBSS: u8 = 7;
pub(package) const S_COUNT: u8 = 8;
pub(package) const NOSEC: u8 = 255;
pub(package) const S_MAX: u8 = 240; /// hard cap including built-in, user named, and `S_OWN` writer-reserved sections
const S_OWN: u8 = 8; // reserved slots for format-writer unwind and debug sections

/// Raw section payload owned by `Obj`. Zero-filled sections (`S_BSS`/`S_TBSS`) track `size`
/// with an empty `bytes` buffer; user sections appended past `S_COUNT` set `name` and `code`.
pub(package) struct Section {
    pub(package) bytes: Vector<u8>,
    pub(package) size: u64,
    pub(package) align_log2: u8,
    pub(package) name: String,
    pub(package) code: bool, /// true for executable sections (triggers code padding)
}

pub(package) const SF_GLOBAL: u8 = 1;
pub(package) const SF_FUNC: u8 = 2;
pub(package) const SF_TLS: u8 = 4;
pub(package) const SF_USED: u8 = 8; /// keep even when unreferenced by the linker
pub(package) const SF_HIDDEN: u8 = 16;
pub(package) const SF_WEAK: u8 = 32;
pub(package) const SF_ALT: u8 = 64; /// interior entry point (`N_ALT_ENTRY`): do not split section here
pub(package) const SF_TEMP: u8 = 128; /// linker-private local (Mach-O `l` prefix): keeps atom bounds, strips name

/// Return symbol flags for unowned duplicated data (e.g. string literals): hidden weak global when
/// `SPLIT_DATA` is active so linkers deduplicate sections, otherwise local.
pub(package) const fn copy_flags(split: u8) u8 {
    return if (split & SPLIT_DATA) != 0 {
        SF_GLOBAL | SF_HIDDEN | SF_WEAK
    } else {
        0
    };
}

/// Deduplicated per-object C-string pool (`__sc_msg.<n>` in `S_CSTR`) for panic messages.
pub(package) struct CStrs {
    syms: Map<String, u32>,
    key: String,
    n: u32,
}

extend CStrs {
    pub(package) fn new() CStrs {
        return CStrs { syms: Map::<String, u32>::new(), key: String::new(), n: 0 };
    }

    pub(package) fn clear(self: &mut Self) {
        self.syms.clear();
        self.key.clear();
        self.n = 0;
    }

    pub(package) fn sym(self: &mut Self, o: &mut Obj, text: str) u32 {
        self.key.clear();
        self.key.push_str(text);
        if let Some(k) = self.syms.get(&self.key) {
            return *k;
        }
        let name = format("__sc_msg.{}", self.n);
        self.n += 1;
        let k = o.sym(&name);
        let _ = o.define(k, S_CSTR, 0, text.len() as u64 + 1, 0);
        o.put_str(S_CSTR, text);
        let z: [u8; 1] = [0];
        o.put(S_CSTR, z);
        self.syms.insert(self.key.clone(), k);
        return k;
    }
}

/// Symbol entry in `Obj.syms` referencing an unprefixed name in `Obj.names`.
/// Format writers apply target prefixes (`_` on Mach-O) and split sections around `lead` bytes.
pub(package) struct OSym {
    pub(package) name: u32, /// `Obj.names` id
    pub(package) sec: u8, /// defining section, or `NOSEC` if undefined
    pub(package) flags: u8,
    pub(package) al: u8, /// requested log2 alignment (`define_led`)
    pub(package) lead: u8, /// code-fill bytes preceding symbol inside its split part (`define_led`)
    pub(package) off: u64,
    pub(package) size: u64,
}

/// Relocation at `off` in `sec` for `sym + addend`. When `part` is true, ELF lowers the target to
/// its containing section symbol so read-only tables cannot be interposed in shared objects.
pub(package) struct ORel {
    pub(package) sec: u8,
    pub(package) kind: u8,
    pub(package) part: bool,
    pub(package) off: u32,
    pub(package) sym: u32,
    pub(package) addend: i64,
}

/// Unwind metadata for one function (or sub-range starting at `off` for rare-frame compact unwind):
/// `cfi_at..cfi_at+cfi_len` indexes `Obj.cfi` for `.eh_frame`, and `compact` holds Mach-O compact unwind.
pub(package) struct OFrame {
    pub(package) sym: u32,
    pub(package) size: u32,
    pub(package) cfi_at: u32,
    pub(package) cfi_len: u32,
    pub(package) compact: u32,
    pub(package) off: u32,
}

/// Source line mapping at byte offset `off` relative to its owning `OFunc` start.
pub(package) struct OLine {
    pub(package) off: u32,
    pub(package) file: u32, /// index into package debug file table
    pub(package) line: u32,
    pub(package) col: u32,
}

/// Emitted function debug record linking symbol `sym` to its line slice `lines[start..start + n]`.
pub(package) struct OFunc {
    pub(package) sym: u32, /// `Obj.syms` index
    pub(package) size: u32, /// emitted byte length
    pub(package) start: u32, /// first `OLine` index in `Obj.lines`
    pub(package) n: u32, /// `OLine` entry count
    pub(package) body: u32, /// LIR `Package.bodies` index (`NONE` for synthetic stubs)
    pub(package) nocall: bool, /// true for non-C calling convention (`DW_CC_nocall`)
}

/// Static call-edge weight (`CALL_UNIT` = 1 call per caller entry) emitted into `CALLS_*` sections
/// for linker function-ordering (`link::util::order`) and stripped from final images.
pub(package) struct OCall {
    pub(package) from: u32,
    pub(package) to: u32,
    pub(package) w: u32,
}

pub(package) const CALL_UNIT: u32 = 16;

pub(package) const CALLS_ELF: str = ".sc.calls";
pub(package) const CALLS_MACHO: str = "__sc_calls";
pub(package) const CALLS_COFF: str = ".sc_calls";

/// Format-neutral 32-bit debug section-offset relocation resolved in place on Mach-O and emitted
/// against a section-start symbol on ELF and COFF.
pub(package) const R_SECOFF32: u8 = 200;

pub(package) fn w16(o: &mut Vector<u8>, v: u32) {
    o.push((v & 0xFF) as u8);
    o.push((v >> 8 & 0xFF) as u8);
}

pub(package) fn pad(o: &mut Vector<u8>, n: u64) {
    if o.len() as u64 < n {
        o.resize_default(n as usize);
    }
}

pub(package) fn w32(o: &mut Vector<u8>, v: u32) {
    w16(o, v & 0xFFFF);
    w16(o, v >> 16);
}

pub(package) fn w64(o: &mut Vector<u8>, v: u64) {
    w32(o, v as u32);
    w32(o, (v >> 32) as u32);
}

extend OSym as Copy {}
extend ORel as Copy {}
extend OFrame as Copy {}
extend OLine as Copy {}
extend OFunc as Copy {}

/// Reusable format-independent object accumulator populated by target emitters and drained by
/// ELF/Mach-O/COFF writers. Always reserves `S_COUNT` built-in sections; `clear` keeps capacity.
pub(package) struct Obj {
    pub(package) secs: Vector<Section>,
    pub(package) syms: Vector<OSym>,
    pub(package) rels: Vector<ORel>,
    pub(package) frames: Vector<OFrame>,
    pub(package) cfi: Vector<u8>,
    pub(package) lines: Vector<OLine>,
    pub(package) funcs: Vector<OFunc>,
    pub(package) calls: Vector<OCall>,
    pub(package) names: nm::Names,
    sym_of: Vector<u32>, // `name_id -> sym_idx + 1` (0 = absent)
    pub(package) code_fill: u8, /// inter-function code pad byte (`0xCC` on x86-64, `0` on arm64)
}

extend Obj {
    pub(package) fn new() Obj {
        let mut o = Obj {
            secs: Vector::<Section>::with_capacity(S_COUNT as usize),
            names: nm::Names::with_capacity(1 << 12, 1 << 8),
        };
        for _ in 0..S_COUNT {
            o.secs.push(
                Section { bytes: Vector::<u8>::new(), size: 0, align_log2: 0, name: String::new(), code: false },
            );
        }
        return o;
    }

    pub(package) fn clear(self: &mut Self) {
        self.secs.truncate(S_COUNT as usize);
        for k in 0..S_COUNT as usize {
            let s = self.secs.index_mut(k);
            s.bytes.truncate(0);
            s.size = 0;
            s.align_log2 = 0;
            s.name.clear();
            s.code = false;
        }
        self.syms.truncate(0);
        self.rels.truncate(0);
        self.frames.truncate(0);
        self.cfi.truncate(0);
        self.lines.truncate(0);
        self.funcs.truncate(0);
        self.calls.truncate(0);
        self.names.clear();
        self.sym_of.truncate(0);
        self.code_fill = 0;
    }

    /// Release bloated section/relocation/symbol buffers after an outlier large piece.
    pub(package) fn shrink_if_large(self: &mut Self) {
        let mut big = self.syms.capacity() > 8192 || self.rels.capacity() > 16384 || self.lines.capacity() > 16384 || self.cfi.capacity() > 262144;
        if !big {
            for k in 0..self.secs.len() {
                if self.secs[k].bytes.capacity() > 524288 {
                    big = true;
                    break;
                }
            }
        }
        if big {
            *self = Obj::new();
        }
    }

    /// Return the index of named section `spec`, creating it if absent, or `NOSEC` when `S_MAX - S_OWN` is full.
    pub(package) fn named(self: &mut Self, spec: str, code: bool) u8 {
        return self.named_in(spec, code, S_MAX - S_OWN);
    }

    /// Create or return a writer-owned data section (unwind/debug) from the `S_OWN` reserved slots.
    /// Panics: exceeds `S_MAX`.
    pub(package) fn own_section(self: &mut Self, spec: str) u8 {
        let s = self.named_in(spec, false, S_MAX);
        assert(s != NOSEC, "obj: more sections of the writers' own than S_OWN");
        return s;
    }

    fn named_in(self: &mut Self, spec: str, code: bool, max: u8) u8 {
        for k in S_COUNT as usize..self.secs.len() {
            if self.secs[k].name.as_str() == spec {
                self.secs.index_mut(k).code = self.secs[k].code || code;
                return k as u8;
            }
        }
        if self.secs.len() >= max as usize {
            return NOSEC;
        }
        self.secs.push(
            Section { bytes: Vector::<u8>::new(), size: 0, align_log2: 0, name: String::from_str(spec), code: code },
        );
        return (self.secs.len() - 1) as u8;
    }

    pub(package) fn sym(self: &mut Self, name: str) u32 {
        let id = self.names.intern(name);
        while self.sym_of.len() <= id as usize {
            self.sym_of.push(0);
        }
        if self.sym_of[id as usize] == 0 {
            self.syms.push(OSym { name: id, sec: NOSEC, flags: 0, al: 0, lead: 0, off: 0, size: 0 });
            self.sym_of[id as usize] = self.syms.len() as u32;
        }
        return self.sym_of[id as usize] - 1;
    }

    pub(package) fn align(self: &mut Self, s: u8, al: u8) u64 {
        let sec = self.secs.index_mut(s as usize);
        if al > sec.align_log2 {
            sec.align_log2 = al;
        }
        let a = 1u64 << al as u64;
        let at = sec.size + a - 1 & ~(a - 1);
        if s != S_BSS && s != S_TBSS {
            let fill = ast::pick(sec.code || s == S_TEXT, self.code_fill, 0);
            while sec.bytes.len() as u64 < at {
                sec.bytes.push(fill);
            }
        }
        sec.size = at;
        return at;
    }

    pub(package) fn define(self: &mut Self, k: u32, s: u8, al: u8, size: u64, flags: u8) u64 {
        return self.define_led(k, s, al, 0, size, flags);
    }

    /// Define symbol `k` at the aligned end of section `s` plus `lead` code-fill bytes, returning its offset.
    /// The lead bytes stay attached to `k`'s split part (`parts_of`) so its address remains `lead` past `1 << al`.
    pub(package) fn define_led(self: &mut Self, k: u32, s: u8, al: u8, lead: u8, size: u64, flags: u8) u64 {
        let at = self.align(s, al) + lead as u64;
        if lead != 0 {
            let fill = self.code_fill;
            let sec = self.secs.index_mut(s as usize);
            for _ in 0..lead {
                sec.bytes.push(fill);
            }
            sec.size = at;
        }
        let y = self.syms.index_mut(k as usize);
        y.sec = s;
        y.off = at;
        y.size = size;
        y.flags = flags;
        y.al = al;
        y.lead = lead;
        if s == S_BSS || s == S_TBSS {
            self.secs.index_mut(s as usize).size = at + size;
        }
        return at;
    }

    pub(package) fn put(self: &mut Self, s: u8, bytes: []u8) {
        let sec = self.secs.index_mut(s as usize);
        sec.bytes.extend_from_slice(bytes);
        sec.size = sec.bytes.len() as u64;
    }

    pub(package) fn put_str(self: &mut Self, s: u8, text: str) {
        // Safety: `text` guarantees a valid, readable byte buffer of length `text.len()`.
        self.put(s, unsafe Slice::<u8> { ptr: text.ptr(), len: text.len() });
    }

    pub(package) fn put_words(self: &mut Self, s: u8, ws: []u32) {
        let sec = self.secs.index_mut(s as usize);
        if ENDIAN == Endian::Little {
            // Safety: `ws` is a valid contiguous `[u32]` slice, so reinterpreting as `4 * ws.len()`
            // little-endian bytes stays within bounds and aligned for `u8`.
            sec.bytes.extend_from_slice(unsafe Slice::<u8> { ptr: ws.as_ptr() as *const u8, len: 4 * ws.len() });
            sec.size = sec.bytes.len() as u64;
            return;
        }
        sec.bytes.reserve(4 * ws.len());
        for i in 0..ws.len() {
            let w = ws[i];
            sec.bytes.push((w & 0xFF) as u8);
            sec.bytes.push((w >> 8 & 0xFF) as u8);
            sec.bytes.push((w >> 16 & 0xFF) as u8);
            sec.bytes.push((w >> 24) as u8);
        }
        sec.size = sec.bytes.len() as u64;
    }

    pub(package) fn pad_to(self: &mut Self, s: u8, n: u64) {
        let sec = self.secs.index_mut(s as usize);
        pad(&mut sec.bytes, n);
        sec.size = sec.bytes.len() as u64;
    }

    pub(package) fn reloc(self: &mut Self, s: u8, kind: u8, off: u32, sym: u32, addend: i64) {
        self.rels.push(ORel { sec: s, kind: kind, part: false, off: off, sym: sym, addend: addend });
    }

    pub(package) fn reloc_part(self: &mut Self, s: u8, kind: u8, off: u32, sym: u32, addend: i64) {
        self.rels.push(ORel { sec: s, kind: kind, part: true, off: off, sym: sym, addend: addend });
    }

    pub(package) const fn name_of(self: &Self, k: u32) str {
        return self.names.spell(self.syms[k as usize].name);
    }
}

/// One emitted file-section slice `lo..hi` of `Obj.secs[k]` produced by `parts_of` under
/// `-ffunction-sections` / `-fdata-sections`. `sym` is `NONE32` for unsplit sections or leading bytes.
pub(package) struct Part {
    pub(package) k: u8,
    pub(package) al: u8,
    pub(package) lo: u64,
    pub(package) hi: u64,
    pub(package) sym: u32,
    pub(package) hdr: u32,
}

extend Part as Copy {}

const fn splits(o: &Obj, k: u8, split: u8) bool {
    if k == S_TEXT {
        return (split & SPLIT_FUNCS) != 0;
    }
    if k >= S_COUNT && o.secs[k as usize].code {
        let nm = o.secs[k as usize].name.as_str();
        return (split & SPLIT_FUNCS) != 0 && (nm == ".text.hot" || nm == ".text.unlikely" || nm == ".text$h" || nm == ".text$u");
    }
    return (split & SPLIT_DATA) != 0 && k != S_CSTR && k < S_COUNT;
}

/// Split non-empty sections of `o` into per-symbol `Part` ranges according to `split` (`SPLIT_*`),
/// filling CSR index `first` (`first[k]..first[k + 1]` are section `k`'s parts).
pub(package) fn parts_of(o: &Obj, split: u8, parts: &mut Vector<Part>, first: &mut Vector<u32>) {
    let mut starts = Vector::<u64>::new();
    first.resize_default(o.secs.len() + 1);
    for k in 0..o.secs.len() {
        first[k] = parts.len() as u32;
        let size = o.secs[k].size;
        if size == 0 {
            continue;
        }
        starts.truncate(0);
        let sal = o.secs[k].align_log2;
        let code = k == S_TEXT as usize || o.secs[k].code;
        let mut has_alt = false;
        if splits(o, k as u8, split) {
            for y in 0..o.syms.len() {
                let sy = o.syms[y];
                if sy.sec as usize == k && sy.off < size {
                    if (sy.flags & SF_ALT) != 0 {
                        has_alt = true;
                    } else {
                        starts.push(sy.off - ast::pick(code, sy.lead, 0) as u64 << 32 | y as u64);
                    }
                }
            }
            starts.sort();
        }
        let mut ends = Vector::<u64>::new();
        if starts.len() == 0 || starts[0] >> 32 != 0 {
            parts.push(Part { k: k as u8, al: sal, lo: 0, hi: size, sym: NONE32, hdr: 0 });
            ends.push(0);
        }
        for i in 0..starts.len() {
            let lo = starts[i] >> 32;
            let y = (starts[i] & 0xFFFFFFFF) as u32;
            let sy = o.syms[y as usize];
            let end = if sy.size != 0 {
                sy.off + sy.size
            } else {
                0u64
            };
            let al = if code && sy.al != 0 {
                sy.al
            } else {
                sal
            };
            if i > 0 && starts[i - 1] >> 32 == lo {
                let last = parts.len() - 1;
                if al > parts[last].al {
                    parts.index_mut(last).al = al;
                }
                let el = ends.len() - 1;
                ends[el] = if ends[el] != 0 && end != 0 {
                    ends[el].max(end)
                } else {
                    0
                };
                continue;
            }
            if parts.len() as u32 > first[k] {
                parts.index_mut(parts.len() - 1).hi = lo;
            }
            parts.push(Part { k: k as u8, al: al, lo: lo, hi: size, sym: y, hdr: 0 });
            ends.push(end);
        }
        // Trim inter-function alignment padding so identical functions have equal section sizes for ICF.
        if code && !has_alt && splits(o, k as u8, split) {
            let p0 = first[k] as usize;
            for q in 0..ends.len() {
                if ends[q] != 0 && ends[q] < parts[p0 + q].hi {
                    parts.index_mut(p0 + q).hi = ends[q];
                }
            }
        }
    }
    first[o.secs.len()] = parts.len() as u32;
}

/// Return the `Part` index in section `k` containing `off`, or `NONE32` if section `k` is empty.
pub(package) const fn part_at(parts: &Vector<Part>, first: &Vector<u32>, k: u8, off: u64) u32 {
    let mut lo = first[k as usize];
    let mut hi = first[k as usize + 1];
    if lo == hi {
        return NONE32;
    }
    while hi - lo > 1 {
        let mid = (lo + hi) / 2;
        if parts[mid as usize].lo <= off {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    return lo;
}

pub(package) const NONE32: u32 = 0xFFFFFFFF;
pub(package) const SPLIT_FUNCS: u8 = 1;
pub(package) const SPLIT_DATA: u8 = 2;

pub(package) fn uleb(o: &mut Vector<u8>, x0: u64) {
    let mut x = x0;
    for _ in 0..10 {
        let b = (x & 0x7F) as u8;
        x = x >> 7;
        if x == 0 {
            o.push(b);
            return;
        }
        o.push(b | 0x80);
    }
}

pub(package) fn sleb(o: &mut Vector<u8>, x0: i64) {
    let mut x = x0;
    for _ in 0..10 {
        let b = (x & 0x7F) as u8;
        x = x >> 7;
        if x == 0 && (b & 0x40) == 0 || x == -1 && (b & 0x40) != 0 {
            o.push(b);
            return;
        }
        o.push(b | 0x80);
    }
}

pub(package) fn put_str(t: &mut Vector<u8>, s: str) u32 {
    let at = t.len() as u32;
    for i in 0..s.len() {
        t.push(s.byte_at(i));
    }
    t.push(0);
    return at;
}

pub(package) fn put_padded(o: &mut Vector<u8>, s: str, n: usize) {
    for i in 0..n {
        o.push(
            if i < s.len() {
                s.byte_at(i)
            } else {
                0
            },
        );
    }
}

pub(package) fn w32be(o: &mut Vector<u8>, v: u32) {
    o.push((v >> 24) as u8);
    o.push((v >> 16 & 0xFF) as u8);
    o.push((v >> 8 & 0xFF) as u8);
    o.push((v & 0xFF) as u8);
}

pub(package) fn put_calls(out: &mut Vector<u8>, calls: &Vector<OCall>, symix: &Vector<u32>) {
    for c in 0..calls.len() {
        let x = calls[c];
        w32(out, symix[x.from as usize]);
        w32(out, symix[x.to as usize]);
        w32(out, x.w);
    }
}
