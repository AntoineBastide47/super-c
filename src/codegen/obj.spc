// The object a native backend fills and an object format writes: sections of bytes, symbols and
// relocations, in the terms every format shares. A relocation kind is the instruction set's (`R_*` of
// its encoder); the format writer maps it to its own type. Names are C names: the writer adds the
// format's prefix.
import utils::names as nm;
import ast::ast as ast;

// Section kinds, in the order the writer lays them out.
pub(package) const S_TEXT: u8 = 0; // code
pub(package) const S_CSTR: u8 = 1; // NUL-terminated strings, merged by the linker
pub(package) const S_RODATA: u8 = 2; // read-only data without relocations
pub(package) const S_RELRO: u8 = 3; // read-only data with pointer relocations
pub(package) const S_DATA: u8 = 4;
pub(package) const S_TDATA: u8 = 5; // thread-local initial values
pub(package) const S_BSS: u8 = 6; // zero-filled: no bytes
pub(package) const S_TBSS: u8 = 7; // thread-local zero-filled
pub(package) const S_COUNT: u8 = 8;
pub(package) const NOSEC: u8 = 255;
/// The most sections an object holds: the kinds, then the named ones (`named`), then the ones the format
/// writers add (`own_section`: unwind and debug information).
pub(package) const S_MAX: u8 = 240;
const S_OWN: u8 = 8;

/// A section: its bytes (none for the zero-filled kinds), its size and alignment. A named section (past
/// the kinds) carries its format's spelling and whether it holds code.
pub(package) struct Section {
    pub(package) bytes: Vector<u8>,
    pub(package) size: u64,
    pub(package) align_log2: u8,
    pub(package) name: String,
    pub(package) code: bool,
}

/// Symbol flags.
pub(package) const SF_GLOBAL: u8 = 1;
pub(package) const SF_FUNC: u8 = 2;
pub(package) const SF_TLS: u8 = 4; // a thread-local variable: its section holds its initial value
pub(package) const SF_USED: u8 = 8; // the linker keeps it though nothing refers to it
pub(package) const SF_HIDDEN: u8 = 16; // a global symbol the linked image does not export
pub(package) const SF_WEAK: u8 = 32; // a global definition the link keeps one of among the objects'
// A symbol inside the code or data before it: no part of a section split at its symbols starts here
// (`parts_of`; Mach-O `N_ALT_ENTRY`, `.alt_entry`, for the linker).
pub(package) const SF_ALT: u8 = 64;
// Linker-private local symbol (Mach-O `l` prefix): preserves subsection atom boundaries for dead-stripping
// while letting the linker strip its name from `__LINKEDIT`.
pub(package) const SF_TEMP: u8 = 128;

/// The flags of an object's copy of data no unit owns (a string literal), which each object that names
/// it defines: with the data split (`SPLIT_DATA`), a hidden weak global, so the link keeps one copy and
/// drops the others' sections; else a local symbol.
pub(package) const fn copy_flags(split: u8) u8 {
    return if (split & SPLIT_DATA) != 0 {
        SF_GLOBAL | SF_HIDDEN | SF_WEAK
    } else {
        0
    };
}

/// The C strings of an object (panic messages): one symbol per text, `__sc_msg.<n>` in S_CSTR.
pub(package) struct CStrs {
    syms: Map<String, u32>, // per text, its symbol
    key: String, // `sym`'s lookup key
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

    /// The symbol of C string `text` in object `o`, defined at its first use.
    pub(package) fn sym(self: &mut Self, o: &mut Obj, text: str) u32 {
        // The key in a reused buffer: a text seen before allocates nothing.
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

/// A symbol: defined in section `sec` at `off` (NOSEC: another object defines it).
pub(package) struct OSym {
    pub(package) name: u32, // `names` id
    pub(package) sec: u8,
    pub(package) flags: u8,
    /// The log2 of the alignment its definition asked for, and the fill bytes before it that belong to its
    /// part (`define_led`): the part of a code section that starts at it aligns so and starts at them.
    pub(package) al: u8,
    pub(package) lead: u8,
    pub(package) off: u64,
    pub(package) size: u64,
}

/// A relocation at byte `off` of section `sec`: the kind's field there holds symbol `sym` plus `addend`.
/// `part`: through the section part that holds `sym` (ELF: its section symbol, the addend from the part's
/// start), as a read-only table's reference into code must not take a global symbol, which a shared object
/// may interpose.
pub(package) struct ORel {
    pub(package) sec: u8,
    pub(package) kind: u8,
    pub(package) part: bool,
    pub(package) off: u32,
    pub(package) sym: u32,
    pub(package) addend: i64,
}

/// The unwind rules of one function: the function symbol, its code size, its DWARF call frame
/// instructions, `cfi_len` bytes at `cfi_at` of `Obj.cfi` (after the format's common entry, which states
/// the rules at the function's first byte) for ELF's `.eh_frame`, and its compact unwind encoding for
/// Mach-O's `__compact_unwind`, which may cover `size` bytes from byte `off` of the function alone (a
/// function whose frame its rare code alone sets up has two).
pub(package) struct OFrame {
    pub(package) sym: u32,
    pub(package) size: u32,
    pub(package) cfi_at: u32,
    pub(package) cfi_len: u32,
    pub(package) compact: u32,
    pub(package) off: u32,
}

/// A row of a function's line table: from byte `off` of the function its code comes from line `line`,
/// column `col` of package file `file` (`lir::ir::Package.files`).
pub(package) struct OLine {
    pub(package) off: u32,
    pub(package) file: u32,
    pub(package) line: u32,
    pub(package) col: u32,
}

/// A function the debug information describes: its symbol, its code size, its line rows
/// `Obj.lines[start .. start + n]`, the byte its body starts at past the prologue, and whether it uses a
/// non-C calling convention (`DW_CC_nocall`).
pub(package) struct OFunc {
    pub(package) sym: u32,
    pub(package) size: u32,
    pub(package) start: u32,
    pub(package) n: u32,
    pub(package) body: u32,
    pub(package) nocall: bool,
}

/// The calls of function `from` to symbol `to`, weighed by how often they run for one entry into `from`
/// (`CALL_UNIT` per run, a static estimate): the link places a function near the callers that call it most
/// (`link::util::order`).
pub(package) struct OCall {
    pub(package) from: u32,
    pub(package) to: u32,
    pub(package) w: u32,
}

/// An `OCall` weight of a call that runs once per entry into its caller.
pub(package) const CALL_UNIT: u32 = 16;

/// The section of the `OCall` records, which the link reads and drops: per record the format's symbol
/// index of the caller and of the callee and the weight, 32-bit little-endian each. Mach-O's is a debug
/// section of segment `__DWARF`.
pub(package) const CALLS_ELF: str = ".sc.calls";
pub(package) const CALLS_MACHO: str = "__sc_calls";
pub(package) const CALLS_COFF: str = ".sc_calls";

/// A 32-bit offset into the section that defines the symbol (a debug section's start), plus the addend:
/// the format resolves it (Mach-O), or relocates it against the section (ELF, COFF).
pub(package) const R_SECOFF32: u8 = 200;

/// Append the low 16 bits of `v` to `o`, little-endian.
pub(package) fn w16(o: &mut Vector<u8>, v: u32) {
    o.push((v & 0xFF) as u8);
    o.push((v >> 8 & 0xFF) as u8);
}

/// `o` grown with zero bytes to `n` bytes, when shorter.
pub(package) fn pad(o: &mut Vector<u8>, n: u64) {
    if o.len() as u64 < n {
        o.resize_default(n as usize);
    }
}

/// Append `v` to `o`, little-endian.
pub(package) fn w32(o: &mut Vector<u8>, v: u32) {
    w16(o, v & 0xFFFF);
    w16(o, v >> 16);
}

/// Append `v` to `o`, little-endian.
pub(package) fn w64(o: &mut Vector<u8>, v: u64) {
    w32(o, v as u32);
    w32(o, (v >> 32) as u32);
}

extend OSym as Copy {}
extend ORel as Copy {}
extend OFrame as Copy {}
extend OLine as Copy {}
extend OFunc as Copy {}

pub(package) struct Obj {
    pub(package) secs: Vector<Section>,
    pub(package) syms: Vector<OSym>,
    pub(package) rels: Vector<ORel>,
    pub(package) frames: Vector<OFrame>,
    pub(package) cfi: Vector<u8>,
    pub(package) lines: Vector<OLine>,
    pub(package) funcs: Vector<OFunc>, // with debug information, every function
    pub(package) calls: Vector<OCall>, // with functions in sections of their own, each caller's callees
    pub(package) names: nm::Names,
    sym_of: Vector<u32>, // per name id, its symbol plus 1 (0: none)
    /// The byte that pads code sections between functions: x86-64's `int3` (0xCC), so that the processor
    /// decodes no memory access past a `ret`; 0 (arm64's `udf`) else.
    pub(package) code_fill: u8,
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

    /// Empty all sections, symbols, relocations, and debug tables while retaining buffer capacity.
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

    /// The named section `spec` (its format's spelling), added when new; holding `code` when a function
    /// goes there. NOSEC when the object holds S_MAX - S_OWN sections already.
    pub(package) fn named(self: &mut Self, spec: str, code: bool) u8 {
        return self.named_in(spec, code, S_MAX - S_OWN);
    }

    /// A data section `spec` a format writer adds (unwind or debug information), from the room `named`
    /// leaves: at most S_OWN of them.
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

    /// The symbol named `name`, added undefined when new.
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

    /// Align section `s` to `1 << al` (its alignment grows to cover it); the new end.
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

    /// Define symbol `k` at the end of section `s`, aligned to `1 << al`, as the next `size` bytes;
    /// their offset. Bytes are the caller's to append (`put`), none in a zero-filled section.
    pub(package) fn define(self: &mut Self, k: u32, s: u8, al: u8, size: u64, flags: u8) u64 {
        return self.define_led(k, s, al, 0, size, flags);
    }

    /// `define`, `lead` fill bytes after the alignment and before the symbol: its address is `lead` past a
    /// multiple of `1 << al`, also when its section splits at its symbols (the part starts at the fill).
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

    /// Append `bytes` to section `s`.
    pub(package) fn put(self: &mut Self, s: u8, bytes: []u8) {
        let sec = self.secs.index_mut(s as usize);
        sec.bytes.extend_from_slice(bytes);
        sec.size = sec.bytes.len() as u64;
    }

    /// Append the bytes of `text` to section `s`.
    pub(package) fn put_str(self: &mut Self, s: u8, text: str) {
        self.put(s, unsafe Slice::<u8> { ptr: text.ptr(), len: text.len() });
    }

    /// Append `ws` to section `s` as little-endian words.
    pub(package) fn put_words(self: &mut Self, s: u8, ws: []u32) {
        let sec = self.secs.index_mut(s as usize);
        // A little-endian host holds the words as their bytes: one copy.
        if ENDIAN == Endian::Little {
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

    /// Append zero bytes to section `s` up to size `n`.
    pub(package) fn pad_to(self: &mut Self, s: u8, n: u64) {
        let sec = self.secs.index_mut(s as usize);
        pad(&mut sec.bytes, n);
        sec.size = sec.bytes.len() as u64;
    }

    pub(package) fn reloc(self: &mut Self, s: u8, kind: u8, off: u32, sym: u32, addend: i64) {
        self.rels.push(ORel { sec: s, kind: kind, part: false, off: off, sym: sym, addend: addend });
    }

    /// A relocation through the part that holds `sym` (`ORel.part`).
    pub(package) fn reloc_part(self: &mut Self, s: u8, kind: u8, off: u32, sym: u32, addend: i64) {
        self.rels.push(ORel { sec: s, kind: kind, part: true, off: off, sym: sym, addend: addend });
    }

    /// The spelling of symbol `k`.
    pub(package) const fn name_of(self: &Self, k: u32) str {
        return self.names.spell(self.syms[k as usize].name);
    }
}

/// A file section's share of an object section, for the writers that split sections at their symbols
/// (`-ffunction-sections`, `-fdata-sections`): bytes `lo .. hi` of section `k`, named after symbol `sym`
/// when the section splits (NONE32: its whole, or the bytes before its first symbol), at the writer's
/// section number `hdr`.
pub(package) struct Part {
    pub(package) k: u8,
    /// The log2 of its alignment: its section's, or in a code section its symbol's own (`OSym.al`, when
    /// set).
    pub(package) al: u8,
    pub(package) lo: u64,
    pub(package) hi: u64,
    pub(package) sym: u32,
    pub(package) hdr: u32,
}

extend Part as Copy {}

// Whether section `k` splits at its symbols under `split` (`SPLIT_*`): the code with the functions
// (including compiler-generated ELF `.text.hot` and `.text.unlikely` sections), the variables' kinds with
// the data; not the merged strings nor a user named section.
const fn splits(o: &Obj, k: u8, split: u8) bool {
    if k == S_TEXT {
        return (split & SPLIT_FUNCS) != 0;
    }
    if k >= S_COUNT && o.secs[k as usize].code {
        let nm = o.secs[k as usize].name.as_str();
        return (split & SPLIT_FUNCS) != 0 && (nm == ".text.hot" || nm == ".text.unlikely");
    }
    return (split & SPLIT_DATA) != 0 && k != S_CSTR && k < S_COUNT;
}

/// The parts of `o`'s non-empty sections, in section order, each split one at its symbols under `split`
/// (`SPLIT_*`); `first[k]` the first of section `k`'s (its parts run to `first[k + 1]`).
pub(package) fn parts_of(o: &Obj, split: u8, parts: &mut Vector<Part>, first: &mut Vector<u32>) {
    let mut starts = Vector::<u64>::new(); // offset << 32 | symbol
    first.resize_default(o.secs.len() + 1);
    for k in 0..o.secs.len() {
        first[k] = parts.len() as u32;
        let size = o.secs[k].size;
        if size == 0 {
            continue;
        }
        starts.truncate(0);
        let sal = o.secs[k].align_log2;
        // A code section's parts start at their symbols' lead bytes and take their symbols' alignments.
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
            // A symbol defined with no alignment of its own (an assembler label): the section's.
            let al = if code && sy.al != 0 {
                sy.al
            } else {
                sal
            };
            if i > 0 && starts[i - 1] >> 32 == lo {
                // Another symbol at the part's start: the greater alignment.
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
            // The section's previous part ends here.
            if parts.len() as u32 > first[k] {
                parts.index_mut(parts.len() - 1).hi = lo;
            }
            parts.push(Part { k: k as u8, al: al, lo: lo, hi: size, sym: y, hdr: 0 });
            ends.push(end);
        }
        // Drop inter-function alignment padding appended for the next function so identical functions
        // keep equal section sizes regardless of what follows them.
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

/// The part of section `k` that holds byte `off`: the last one starting at or before it; NONE32 when the
/// section has no part (it is empty).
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
/// `split` (`lir::ir::Package.split`): functions in sections of their own, variables in sections of their
/// own.
pub(package) const SPLIT_FUNCS: u8 = 1;
pub(package) const SPLIT_DATA: u8 = 2;

/// Append `x0` to `o` as an unsigned LEB128.
pub(package) fn uleb(o: &mut Vector<u8>, x0: u64) {
    let mut x = x0;
    // At most 10 bytes: each takes 7 bits.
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

/// Append `x0` to `o` as a signed LEB128.
pub(package) fn sleb(o: &mut Vector<u8>, x0: i64) {
    let mut x = x0;
    // At most 10 bytes: each takes 7 bits.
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

/// Append `s` and a terminating zero to string table `t`; its offset.
pub(package) fn put_str(t: &mut Vector<u8>, s: str) u32 {
    let at = t.len() as u32;
    for i in 0..s.len() {
        t.push(s.byte_at(i));
    }
    t.push(0);
    return at;
}

/// `s` in `n` bytes, cut or padded with zeros.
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

/// A 32-bit big-endian word.
pub(package) fn w32be(o: &mut Vector<u8>, v: u32) {
    o.push((v >> 24) as u8);
    o.push((v >> 16 & 0xFF) as u8);
    o.push((v >> 8 & 0xFF) as u8);
    o.push((v & 0xFF) as u8);
}

/// Append `calls` as 12-byte little-endian `(from, to, weight)` records mapped through `symix`.
pub(package) fn put_calls(out: &mut Vector<u8>, calls: &Vector<OCall>, symix: &Vector<u32>) {
    for c in 0..calls.len() {
        let x = calls[c];
        w32(out, symix[x.from as usize]);
        w32(out, symix[x.to as usize]);
        w32(out, x.w);
    }
}
