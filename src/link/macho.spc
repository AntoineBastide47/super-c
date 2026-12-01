// The Mach-O arm64 linker: objects plus the SDK's libraries (`.tbd` stubs or Mach-O dylibs) into a
// position-independent executable or a dylib for macOS 12 or later. Imports bind through chained fixups
// (`DYLD_CHAINED_PTR_64_OFFSET`, no lazy binding): a call to an imported function goes through a stub
// that loads its `__got` slot. The image carries `__unwind_info` from the objects' compact unwind
// entries, the symbol table with a debug map for each object with DWARF (as `dsymutil` and lldb read
// it), the exports trie, the function starts and an ad-hoc linker signature, which arm64 macOS needs to
// run the code. Output is a function of the inputs alone: no timestamps.
import link::util as lu;
import utils::par as par;
import link::ar;
import link::tbd;
import target::native as nat;
import link::sha256 as sha;
import utils::names as nm;
import std::platform::fs;
import std::parallel::data as parallel;
import ast::ast as ast;
import codegen::obj as ob;
import target::macho as *;

const NONE: u32 = 0xFFFFFFFF;
const PAGE: u64 = 0x4000;
const EXE_BASE: u64 = 0x100000000;

const FAT_MAGIC: u32 = 0xBEBAFECA; // 0xCAFEBABE as read little-endian
const CPU_ARM64: u32 = 0x0100000C;
const MH_EXECUTE: u32 = 2;
const MH_DYLIB: u32 = 6;

const LC_LOAD_DYLIB: u32 = 0xC;
const LC_ID_DYLIB: u32 = 0xD;
const LC_LOAD_DYLINKER: u32 = 0xE;
const LC_UUID: u32 = 0x1B;
const LC_CODE_SIGNATURE: u32 = 0x1D;
const LC_REEXPORT_DYLIB: u32 = 0x8000001F;
const LC_DYLD_INFO_ONLY: u32 = 0x80000022;
const LC_FUNCTION_STARTS: u32 = 0x26;
const LC_MAIN: u32 = 0x80000028;
const LC_DYLD_EXPORTS_TRIE: u32 = 0x80000033;
const LC_DYLD_CHAINED_FIXUPS: u32 = 0x80000034;

const MH_NOUNDEFS: u32 = 0x1;
const MH_DYLDLINK: u32 = 0x4;
const MH_TWOLEVEL: u32 = 0x80;
const MH_PIE: u32 = 0x200000;
const MH_HAS_TLV_DESCRIPTORS: u32 = 0x800000;
const MH_NO_REEXPORTED_DYLIBS: u32 = 0x100000;

const S_TYPE: u32 = 0xFF;
const S_NON_LAZY_SYMBOL_POINTERS: u32 = 6;
const S_SYMBOL_STUBS: u32 = 8;
const S_MOD_INIT_FUNC_POINTERS: u32 = 9;
const S_MOD_TERM_FUNC_POINTERS: u32 = 0xA;
const S_GB_ZEROFILL: u32 = 0xC;
const S_ATTR_DEBUG: u32 = 0x02000000;
const S_ATTR_NO_DEAD_STRIP: u32 = 0x10000000;
const S_ATTR_LIVE_SUPPORT: u32 = 0x08000000;
const SG_READ_ONLY: u32 = 0x10;

const N_STAB: u8 = 0xE0;
const N_TYPE: u8 = 0x0E;
const N_EXT: u8 = 0x01;
const N_SECT: u8 = 0x0E;
const N_ABS: u8 = 0x02;
const N_WEAK_DEF: u16 = 0x80;
const N_NO_DEAD_STRIP: u16 = 0x20;
const N_ALT_ENTRY: u16 = 0x200;
const N_SO: u8 = 0x64;
const N_OSO: u8 = 0x66;
const N_BNSYM: u8 = 0x2E;
const N_FUN: u8 = 0x24;
const N_ENSYM: u8 = 0x4E;

const R_UNSIGNED: u32 = 0;
const R_SUBTRACTOR: u32 = 1;
const R_BRANCH26: u32 = 2;
const R_PAGE21: u32 = 3;
const R_PAGEOFF12: u32 = 4;
const R_GOT_LOAD_PAGE21: u32 = 5;
const R_GOT_LOAD_PAGEOFF12: u32 = 6;
const R_POINTER_TO_GOT: u32 = 7;
const R_TLVP_LOAD_PAGE21: u32 = 8;
const R_TLVP_LOAD_PAGEOFF12: u32 = 9;
const R_ADDEND: u32 = 10;

const DYLD_CHAINED_PTR_64_OFFSET: u32 = 6;
const DYLD_CHAINED_IMPORT_ADDEND: u32 = 2;

/// What a link produces.
pub(package) const K_EXE: u8 = 0;
pub(package) const K_DYLIB: u8 = 1;

/// A link: the objects, the libraries (`-l` names searched in `dirs`, then the SDK's `usr/lib`;
/// frameworks searched in `fdirs`, then the SDK's), the SDK root, the output and its kind (a dylib's
/// install name `install`), whether to leave out the local symbols and the debug map (`strip`), and whether
/// to drop the parts of the input no root reaches (`dead_strip`, `split_sections`), and whether to fold
/// identical functions whose address nothing takes (`fold`, `fold_code`; with `dead_strip`).
pub(package) struct Opts {
    pub(package) out: String,
    pub(package) kind: u8,
    pub(package) install: String,
    pub(package) objs: Vector<String>,
    pub(package) libs: Vector<String>,
    pub(package) dirs: Vector<String>,
    pub(package) fworks: Vector<String>,
    pub(package) fdirs: Vector<String>,
    pub(package) sdk: String,
    pub(package) strip: bool,
    pub(package) jobs: u32, // 1: the signature's page hashes in this thread, else on the task pool
    pub(package) dead_strip: bool, // keep only what the entry, the exports and the kept symbols reach
    pub(package) fold: bool, // one copy of identical functions whose address nothing takes (`--icf=safe`)
    /// A shared library's exports: None, every default-visibility global; else the globals named.
    pub(package) exports: Option<Set<String>>,
    pub(package) mem: *mut lu::Mem, // the objects held in memory (`lu::take_held`)
}

// An input file: its bytes in the blob, its sections and symbols.
struct IFile {
    pub(package) path: u32, // `L.paths` index
    pub(package) at: usize,
    pub(package) len: usize,
    pub(package) sec0: u32,
    pub(package) nsec: u32,
    pub(package) sym0: u32,
    pub(package) nsym: u32,
    pub(package) debug: bool, // holds DWARF: the debug map names it
    pub(package) subs: bool, // its symbols delimit its sections' parts (`MH_SUBSECTIONS_VIA_SYMBOLS`)
}

// An input section: names (`sn` ids), flags, alignment, the object's address and size, its bytes and
// relocations in the blob, and where it lands: output section `out` at offset `at`. A section dead
// stripping split holds its parts `p0 .. p0 + pn` (input sections of their own) and is not `live`; a part
// no root reaches is not `live` either. A part identical code folding left out (`fold_code`) is not `live`
// and lands where part `fold` does, which the image holds in its place.
struct ISec {
    pub(package) file: u32,
    pub(package) seg: u32,
    pub(package) sect: u32,
    pub(package) flags: u32,
    pub(package) align: u8,
    pub(package) addr: u64,
    pub(package) size: u64,
    pub(package) off: usize,
    pub(package) reloff: usize,
    pub(package) nreloc: u32,
    pub(package) out: u32,
    pub(package) at: u64,
    pub(package) p0: u32,
    pub(package) pn: u32,
    pub(package) live: bool,
    pub(package) fold: u32,
}

// An input symbol: its name (`names` id), nlist type, section (1-based in its file, 0 none), desc and value.
struct ISym {
    pub(package) name: u32,
    pub(package) ty: u8,
    pub(package) sect: u8,
    pub(package) desc: u16,
    pub(package) value: u64,
    pub(package) file: u32,
}

// A global symbol's state.
const G_UNDEF: u8 = 0;
const G_DEF: u8 = 1; // an object defines it: `sym`
const G_DYLIB: u8 = 2; // library `lib` (1-based ordinal) exports it
const G_COMMON: u8 = 3; // a tentative definition: `size` bytes aligned to `1 << align`, at `at` of `__common`
const G_HEADER: u8 = 4; // the image's own Mach-O header

struct GSym {
    pub(package) name: u32,
    pub(package) kind: u8,
    pub(package) sym: u32,
    pub(package) lib: u32,
    pub(package) size: u64,
    pub(package) align: u8,
    pub(package) at: u64,
    pub(package) got: u32,
    pub(package) stub: u32,
    pub(package) imp: u32,
    pub(package) tlv: bool, // exported as a thread-local variable
    pub(package) weak: bool,
}

// An output section: its segment (`SEG_*` or a later index for another segment), names, flags,
// alignment, its order within the segment, size, address and file offset.
struct OSec {
    pub(package) seg: u32,
    pub(package) segname: u32, // `sn` id
    pub(package) sect: u32, // `sn` id
    pub(package) flags: u32,
    pub(package) align: u8,
    pub(package) rank: u32,
    pub(package) size: u64,
    pub(package) addr: u64,
    pub(package) off: u64,
}

// An output segment: its sections `first .. first + n` of the sorted output sections.
struct OSeg {
    pub(package) name: String,
    pub(package) first: u32,
    pub(package) n: u32,
    pub(package) addr: u64,
    pub(package) vmsize: u64,
    pub(package) off: u64,
    pub(package) filesize: u64,
    pub(package) prot: u32,
    pub(package) flags: u32,
}

// A chained fixup: the pointer at image offset `at` gets the image offset `target` (rebase) or import
// `imp`.
struct Fix {
    pub(package) at: u64,
    pub(package) target: u64,
    pub(package) imp: u32,
}

// An import: a library's symbol plus an addend.
struct Imp {
    pub(package) name: u32,
    pub(package) lib: u32,
    pub(package) addend: i64,
    pub(package) weak: bool,
}

// A library the image loads: its install name and versions.
struct Lib {
    pub(package) install: String,
    pub(package) cur: u32,
    pub(package) compat: u32,
}

// A compact unwind range: where a function starts (input section `sec` at object address `v`, or image
// address `v` when `sec` is NONE) and its encoding.
struct Unw {
    pub(package) sec: u32,
    pub(package) v: u64,
    pub(package) enc: u32,
}

extend IFile as Copy {}
extend ISec as Copy {}
extend ISym as Copy {}
extend GSym as Copy {}
extend Fix as Copy {}
extend Imp as Copy {}
extend Unw as Copy {}
extend OSec as Copy {}

const SEG_TEXT: u32 = 0;
const SEG_DCONST: u32 = 1;
const SEG_DATA: u32 = 2;

struct L {
    pub(package) kind: u8,
    pub(package) install: String,
    pub(package) base: u64,
    pub(package) files: Vector<IFile>,
    pub(package) paths: Vector<String>,
    pub(package) secs: Vector<ISec>,
    pub(package) syms: Vector<ISym>,
    pub(package) names: nm::Names,
    pub(package) sn: nm::Names, // segment and section names
    pub(package) glob: Vector<u32>, // per name id: its `gs` index plus 1 (0: not global)
    pub(package) gs: Vector<GSym>,
    pub(package) libs: Vector<Lib>,
    pub(package) osecs: Vector<OSec>,
    pub(package) segs: Vector<OSeg>,
    pub(package) fixes: Vector<Fix>,
    pub(package) imps: Vector<Imp>,
    pub(package) got: Vector<u32>, // per slot: its `gs` index
    pub(package) stubs: Vector<u32>, // per stub: its `gs` index
    pub(package) unw: Vector<Unw>,
    pub(package) unw_enc: Vector<u32>, // the distinct encodings: `__unwind_info`'s common table when at most 127
    pub(package) o_stubs: u32,
    pub(package) o_got: u32,
    pub(package) o_unwind: u32,
    pub(package) o_common: u32,
    pub(package) tlv_start: u64, // the thread-local template's image offset
    pub(package) tlv: bool,
    pub(package) seq: Vector<u32>, // the input sections in the order the layout places them (`code_order`)
    pub(package) err: String,
}

/// Link `o`. False with the reason in `err` when it fails.
pub(package) fn link(o: &Opts, err: &mut String) bool {
    let mut l = L {
        kind: o.kind,
        install: o.install.clone(),
        base: ast::pick(o.kind == K_EXE, EXE_BASE, 0u64),
        files: Vector::<IFile>::new(),
        paths: Vector::<String>::new(),
        secs: Vector::<ISec>::new(),
        syms: Vector::<ISym>::new(),
        names: nm::Names::with_capacity(1 << 20, 1 << 14),
        sn: nm::Names::with_capacity(1 << 10, 1 << 6),
        glob: Vector::<u32>::new(),
        gs: Vector::<GSym>::new(),
        libs: Vector::<Lib>::new(),
        osecs: Vector::<OSec>::new(),
        segs: Vector::<OSeg>::new(),
        fixes: Vector::<Fix>::new(),
        imps: Vector::<Imp>::new(),
        got: Vector::<u32>::new(),
        stubs: Vector::<u32>::new(),
        unw: Vector::<Unw>::new(),
        unw_enc: Vector::<u32>::new(),
        o_stubs: NONE,
        o_got: NONE,
        o_unwind: NONE,
        o_common: NONE,
        tlv_start: 0,
        tlv: false,
        seq: Vector::<u32>::new(),
        err: String::new(),
    };
    let mut blob = Vector::<u8>::new();
    let ok = run(&mut l, o, &mut blob);
    if !ok {
        err.push_string(&l.err);
    }
    return ok;
}

fn run(l: &mut L, o: &Opts, blob: &mut Vector<u8>) bool {
    let mut ars = ar::Archives::new();
    for i in 0..o.objs.len() {
        let p = o.objs[i].as_str();
        let at = blob.len();
        let held = lu::take_held(o.mem, p, blob);
        if !held && ar::is_archive(p) {
            if !ars.add(nat::OBJ_MACHO, p, &mut l.err) {
                return false;
            }
        } else if !held && !lu::read_input(p, blob, &mut l.err) || !parse_object(l, p, at, blob) {
            return false;
        }
    }
    // Each `-l` library's kind and file (`find_lib`), found once.
    let mut kinds = Vector::<u8>::with_capacity(o.libs.len());
    let mut found = Vector::<String>::with_capacity(o.libs.len());
    for i in 0..o.libs.len() {
        let mut path = String::new();
        let kind = find_lib(o, &o.libs[i], &mut path);
        if kind == LIB_ARCHIVE && !ars.add(nat::OBJ_MACHO, &path, &mut l.err) {
            return false;
        }
        kinds.push(kind);
        found.push(path);
    }
    // An executable exports its header, as ld64 defines it.
    if o.kind == K_EXE {
        let _ = global(l, l.names.intern("__mh_execute_header"));
    }
    if !resolve_objects(l, 0) || !ar::take_members(l, &mut ars, blob) {
        return false;
    }
    if o.dead_strip {
        split_sections(l, blob);
    }
    let b = blob.as_slice();
    if !load_libraries(l, o, &kinds, &found) || !finish_symbols(l) {
        return false;
    }
    if o.dead_strip {
        // The parts whose address the input takes, for the folding (`fold_code`): marked as the relocations
        // turn them live.
        let mut taken = Vector::<u8>::new();
        if o.fold {
            taken.resize_default(l.secs.len());
        }
        mark_live(l, b, &mut taken);
        if o.fold {
            fold_code(l, b, o.jobs, &taken);
        }
    }
    if !scan_relocations(l, b) {
        return false;
    }
    if !layout(l, b) {
        return false;
    }
    let mut img = Vector::<u8>::new();
    let end = l.segs[l.segs.len() - 1].off;
    img.resize_default(end as usize);
    if !apply_relocations(l, b, &mut img, o.jobs) {
        return false;
    }
    if !write_synthetic(l, &mut img) {
        return false;
    }
    finish(l, o, b, &mut img);
    if !lu::write(&o.out, &img, 0o755) {
        l.err.format_into("cannot write '{}'", o.out.as_str());
        return false;
    }
    return true;
}

extend L as ar::Members {
    fn globals(self: &Self) usize {
        return self.gs.len();
    }

    fn wanted(self: &Self, g: usize) bool {
        return self.gs[g].kind == G_UNDEF;
    }

    fn global_name(self: &Self, g: usize) str {
        return self.names.spell(self.gs[g].name);
    }

    fn enter_member(self: &mut Self, name: str, at: usize, blob: &mut Vector<u8>) bool {
        let s0 = self.syms.len();
        return parse_object(self, name, at, blob) && resolve_objects(self, s0);
    }
}

// ---- input ----------------------------------------------------------------------------------------------

// Record the sections and symbols of the object at `at` of the blob, named `path`.
fn parse_object(l: &mut L, path: str, at: usize, blob: &Vector<u8>) bool {
    let b = blob.as_slice();
    let n = b.len() - at;
    if n < 32 || lu::r32(b, at) != MH_MAGIC_64 || lu::r32(b, at + 4) != CPU_ARM64 || lu::r32(b, at + 12) != MH_OBJECT {
        l.err.format_into("'{}' is not an arm64 Mach-O object", path);
        return false;
    }
    let fi = l.files.len() as u32;
    l.paths.push(String::from_str(path));
    let mut f = IFile {
        path: (l.paths.len() - 1) as u32,
        at: at,
        len: n,
        sec0: l.secs.len() as u32,
        nsec: 0,
        sym0: l.syms.len() as u32,
        nsym: 0,
        debug: false,
        subs: (lu::r32(b, at + 24) & MH_SUBSECTIONS_VIA_SYMBOLS) != 0,
    };
    let ncmds = lu::r32(b, at + 16);
    let mut c = at + 32;
    for _ in 0..ncmds {
        if c + 8 > at + n {
            l.err.format_into("'{}': truncated load commands", path);
            return false;
        }
        let cmd = lu::r32(b, c);
        let size = lu::r32(b, c + 4) as usize;
        if cmd == LC_SEGMENT_64 {
            let nsect = lu::r32(b, c + 64);
            for k in 0..nsect as usize {
                let s = c + 72 + 80 * k;
                let flags = lu::r32(b, s + 64);
                let seg = l.sn.intern(lu::cstr(b[s + 16..s + 32], 0));
                let sect = l.sn.intern(lu::cstr(b[s..s + 16], 0));
                if (flags & S_ATTR_DEBUG) != 0 {
                    f.debug = true;
                }
                l.secs.push(
                    ISec {
                        file: fi,
                        seg: seg,
                        sect: sect,
                        flags: flags,
                        align: lu::r32(b, s + 52) as u8,
                        addr: lu::r64(b, s + 32),
                        size: lu::r64(b, s + 40),
                        off: at + lu::r32(b, s + 48) as usize,
                        reloff: at + lu::r32(b, s + 56) as usize,
                        nreloc: lu::r32(b, s + 60),
                        out: NONE,
                        at: 0,
                        p0: NONE,
                        pn: 0,
                        live: true,
                        fold: NONE,
                    },
                );
                f.nsec += 1;
            }
        } else if cmd == LC_SYMTAB {
            let symoff = at + lu::r32(b, c + 8) as usize;
            let nsyms = lu::r32(b, c + 12);
            let stroff = at + lu::r32(b, c + 16) as usize;
            let strs = b[stroff..at + n];
            for k in 0..nsyms as usize {
                let e = symoff + 16 * k;
                l.syms.push(
                    ISym {
                        name: l.names.intern(lu::cstr(strs, lu::r32(b, e) as usize)),
                        ty: b[e + 4],
                        sect: b[e + 5],
                        desc: lu::r16(b, e + 6) as u16,
                        value: lu::r64(b, e + 8),
                        file: fi,
                    },
                );
            }
            f.nsym = nsyms;
        }
        c += size;
    }
    l.files.push(f);
    return true;
}

// The `gs` index of global name `id`, added undefined when new.
fn global(l: &mut L, id: u32) u32 {
    while l.glob.len() <= id as usize {
        l.glob.push(0);
    }
    if l.glob[id as usize] == 0 {
        l.gs.push(
            GSym {
                name: id,
                kind: G_UNDEF,
                sym: NONE,
                lib: 0,
                size: 0,
                align: 0,
                at: 0,
                got: NONE,
                stub: NONE,
                imp: NONE,
                tlv: false,
                weak: false,
            },
        );
        l.glob[id as usize] = l.gs.len() as u32;
    }
    return l.glob[id as usize] - 1;
}

// Enter the external symbols from `from` on into the global table: a definition, a tentative one (the
// largest size wins) or a reference. Two strong definitions of a name are an error.
fn resolve_objects(l: &mut L, from: usize) bool {
    for k in from..l.syms.len() {
        let y = l.syms[k];
        if (y.ty & N_STAB) != 0 || (y.ty & N_EXT) == 0 {
            continue;
        }
        let g = global(l, y.name);
        let mut gy = l.gs[g as usize];
        let t = y.ty & N_TYPE;
        if t == N_SECT || t == N_ABS {
            let weak = (y.desc & N_WEAK_DEF) != 0;
            if gy.kind == G_DEF {
                if weak {
                    continue;
                }
                if !gy.weak {
                    l.err.format_into(
                        "duplicate symbol '{}' in '{}' and '{}'",
                        l.names.spell(y.name),
                        l.paths[l.files[l.syms[gy.sym as usize].file as usize].path as usize].as_str(),
                        l.paths[l.files[y.file as usize].path as usize].as_str(),
                    );
                    return false;
                }
            }
            gy.kind = G_DEF;
            gy.sym = k as u32;
            gy.weak = weak;
            gy.tlv = t == N_SECT && sec_type(l, y.file, y.sect) == S_THREAD_LOCAL_VARIABLES;
        } else if y.value != 0 && gy.kind != G_DEF {
            // A common symbol: its value is its size, its desc bits 8.. its alignment.
            gy.kind = G_COMMON;
            if y.value > gy.size {
                gy.size = y.value;
            }
            let al = (y.desc >> 8 & 0xF) as u8;
            if al > gy.align {
                gy.align = al;
            }
        }
        l.gs[g as usize] = gy;
    }
    return true;
}

// The section type of section `sect` (1-based) of file `f`.
const fn sec_type(l: &L, f: u32, sect: u8) u32 {
    return l.secs[(l.files[f as usize].sec0 + sect as u32 - 1) as usize].flags & S_TYPE;
}

// ---- libraries ------------------------------------------------------------------------------------------

// The stub targets an arm64 macOS image links against: Apple's system stubs list only arm64e.
const WANT: [str; 2] = ["arm64-macos", "arm64e-macos"];

// Load libSystem, then each `-l` shared library (of kind `kinds[i]` in file `found[i]`, `find_lib`) and
// framework in order; each one's exports resolve the undefined globals not yet resolved. A file loads once:
// the SDK's `libm.tbd` and `libpthread.tbd` are links to libSystem's.
fn load_libraries(l: &mut L, o: &Opts, kinds: &Vector<u8>, found: &Vector<String>) bool {
    let sys = format("{}/usr/lib/libSystem.tbd", o.sdk.as_str());
    if !load_file(l, o, &sys) {
        return false;
    }
    let mut loaded = Vector::<String>::new();
    loaded.push(fs::realpath(&sys).unwrap_or(sys));
    for i in 0..o.libs.len() {
        let name = o.libs[i].as_str();
        if kinds[i] == LIB_ARCHIVE {
            continue; // `take_members` read it
        }
        if kinds[i] != LIB_SHARED {
            l.err.format_into("library not found: -l{}", name);
            return false;
        }
        let rp = fs::realpath(&found[i]).unwrap_or(found[i].clone());
        if loaded.contains(&rp) {
            continue;
        }
        if !load_file(l, o, &found[i]) {
            return false;
        }
        loaded.push(rp);
    }
    for i in 0..o.fworks.len() {
        let name = o.fworks[i].as_str();
        let mut found = String::new();
        for d in 0..o.fdirs.len() + 1 {
            let dir = if d < o.fdirs.len() {
                o.fdirs[d].clone()
            } else {
                format("{}/System/Library/Frameworks", o.sdk.as_str())
            };
            for ext in [".tbd", ""] {
                let c = format("{}/{}.framework/{}{}", dir.as_str(), name, name, ext);
                if found.len() == 0 && lu::is_file(&c) {
                    found = c;
                }
            }
        }
        if found.len() == 0 {
            l.err.format_into("framework not found: {}", name);
            return false;
        }
        if !load_file(l, o, &found) {
            return false;
        }
    }
    return true;
}

/// What `find_lib` finds.
pub(package) const LIB_NONE: u8 = 0;
pub(package) const LIB_SHARED: u8 = 1; // a stub or a dylib
pub(package) const LIB_ARCHIVE: u8 = 2;

/// Library `-l<name>` of link `o`, as ld64 searches: each directory of `dirs`, then the SDK's
/// `usr/lib`, for `lib<name>.tbd`, `.dylib`, then `.a`; its path into `path`.
pub(package) fn find_lib(o: &Opts, name: str, path: &mut String) u8 {
    for d in 0..o.dirs.len() + 1 {
        let dir = if d < o.dirs.len() {
            o.dirs[d].clone()
        } else {
            format("{}/usr/lib", o.sdk.as_str())
        };
        for k in 0..3usize {
            let ext = if k == 0 {
                ".tbd"
            } else if k == 1 {
                ".dylib"
            } else {
                ".a"
            };
            let c = format("{}/lib{}{}", dir.as_str(), name, ext);
            if lu::is_file(&c) {
                path.clear();
                path.push_string(&c);
                return ast::pick(k == 2, LIB_ARCHIVE, LIB_SHARED);
            }
        }
    }
    return LIB_NONE;
}

// Load the library in file `path` (a stub or a dylib): it gets the next ordinal unless an earlier
// library has its install name.
fn load_file(l: &mut L, o: &Opts, path: str) bool {
    let data = lu::read(path);
    if data.is_none() {
        l.err.format_into("cannot read '{}'", path);
        return false;
    }
    let d = data.unwrap();
    let b = d.as_slice();
    if path.ends_with(".tbd") {
        let mut docs = Vector::<tbd::Doc>::new();
        if !tbd::parse(b, WANT, &mut docs) || docs.len() == 0 {
            l.err.format_into("'{}' is not a text-based stub this linker reads", path);
            return false;
        }
        let install = tbd::span(b, docs[0].install);
        let ord = ordinal(l, install, 0x10000, 0x10000);
        if ord == NONE {
            return true;
        }
        // Each re-exported library's symbols bind through this one: from a document of the same file,
        // else from its own stub in the SDK. A stub names each at most once; the depth is the SDK's.
        let mut todo = Vector::<String>::new();
        todo.push(String::from_str(install));
        let mut done = Vector::<String>::new();
        while todo.len() != 0 {
            let name = todo.pop().unwrap();
            if done.contains(&name) {
                continue;
            }
            let mut hit = false;
            for k in 0..docs.len() {
                if !hit && tbd::span(b, docs[k].install) == name.as_str() {
                    hit = true;
                    export_doc(l, b, &docs[k], ord);
                    for r in 0..docs[k].reexports.len() {
                        todo.push(String::from_str(tbd::span(b, docs[k].reexports[r])));
                    }
                }
            }
            if !hit && !reexport_file(l, o, &name, ord, &mut todo) {
                return false;
            }
            done.push(name);
        }
        return true;
    }
    return load_dylib(l, o, b, path, NONE);
}

// The ordinal of the library with install name `install`, added when new; NONE when an earlier
// library has it (its symbols bound already).
fn ordinal(l: &mut L, install: str, cur: u32, compat: u32) u32 {
    for i in 0..l.libs.len() {
        if l.libs[i].install.as_str() == install {
            return NONE;
        }
    }
    l.libs.push(Lib { install: String::from_str(install), cur: cur, compat: compat });
    return l.libs.len() as u32;
}

// Bind every undefined global document `d` of stub `b` exports to library `ord`.
fn export_doc(l: &mut L, b: []u8, d: &tbd::Doc, ord: u32) {
    for i in 0..d.exports.len() {
        let e = d.exports[i];
        let s = tbd::span(b, e);
        if e.kind == tbd::E_PLAIN {
            bind_export(l, s, ord);
        } else if e.kind == tbd::E_OBJC_CLASS {
            bind_export(l, format("_OBJC_CLASS_$_{}", s).as_str(), ord);
            bind_export(l, format("_OBJC_METACLASS_$_{}", s).as_str(), ord);
        } else if e.kind == tbd::E_OBJC_EH {
            bind_export(l, format("_OBJC_EHTYPE_$_{}", s).as_str(), ord);
        } else {
            bind_export(l, format("_OBJC_IVAR_$_{}", s).as_str(), ord);
        }
    }
}

fn bind_export(l: &mut L, s: str, ord: u32) {
    let id = l.names.find(s);
    if id < 0 || id as usize >= l.glob.len() || l.glob[id as usize] == 0 {
        return;
    }
    let g = (l.glob[id as usize] - 1) as usize;
    if l.gs[g].kind == G_UNDEF {
        l.gs.index_mut(g).kind = G_DYLIB;
        l.gs.index_mut(g).lib = ord;
    }
}

// A re-exported library `install` of library `ord` whose stub is its own file in the SDK: its exports,
// and its own re-exports onto `todo`.
fn reexport_file(l: &mut L, o: &Opts, install: str, ord: u32, todo: &mut Vector<String>) bool {
    let mut stem = String::from_str(install);
    if install.ends_with(".dylib") {
        stem = String::from_str(install.slice(0, install.len() - 6));
    }
    let path = format("{}{}.tbd", o.sdk.as_str(), stem.as_str());
    let data = lu::read(&path);
    if data.is_none() {
        l.err.format_into("cannot find the stub of re-exported library '{}'", install);
        return false;
    }
    let d = data.unwrap();
    let b = d.as_slice();
    let mut docs = Vector::<tbd::Doc>::new();
    if !tbd::parse(b, WANT, &mut docs) || docs.len() == 0 {
        l.err.format_into("'{}' is not a text-based stub this linker reads", path.as_str());
        return false;
    }
    export_doc(l, b, &docs[0], ord);
    for r in 0..docs[0].reexports.len() {
        todo.push(String::from_str(tbd::span(b, docs[0].reexports[r])));
    }
    return true;
}

// A Mach-O dylib (or the arm64 slice of a universal one) at `path`: library `ord` (NONE: a new ordinal
// from its install name), its exports trie, and the libraries it re-exports.
fn load_dylib(l: &mut L, o: &Opts, d: []u8, path: str, ord0: u32) bool {
    let mut at: usize = 0;
    if d.len() >= 8 && lu::r32(d, 0) == FAT_MAGIC {
        let n = lu::be32(d, 4) as usize;
        let mut hit = false;
        for k in 0..n {
            let e = 8 + 20 * k;
            if !hit && e + 20 <= d.len() && lu::be32(d, e) == CPU_ARM64 {
                at = lu::be32(d, e + 8) as usize;
                hit = true;
            }
        }
        if !hit {
            l.err.format_into("'{}' has no arm64 slice", path);
            return false;
        }
    }
    if d.len() < at + 32 || lu::r32(d, at) != MH_MAGIC_64 || lu::r32(d, at + 12) != MH_DYLIB {
        l.err.format_into("'{}' is not an arm64 dylib", path);
        return false;
    }
    let ncmds = lu::r32(d, at + 16);
    let mut ord = ord0;
    let mut trie_off: usize = 0;
    let mut trie_size: usize = 0;
    let mut reexp = Vector::<String>::new();
    let mut c = at + 32;
    for _ in 0..ncmds {
        let cmd = lu::r32(d, c);
        if cmd == LC_ID_DYLIB && ord == NONE {
            let name = lu::cstr(d, c + lu::r32(d, c + 8) as usize);
            ord = ordinal(l, name, lu::r32(d, c + 16), lu::r32(d, c + 20));
            if ord == NONE {
                return true;
            }
        } else if cmd == LC_DYLD_EXPORTS_TRIE {
            trie_off = at + lu::r32(d, c + 8) as usize;
            trie_size = lu::r32(d, c + 12) as usize;
        } else if cmd == LC_DYLD_INFO_ONLY {
            trie_off = at + lu::r32(d, c + 40) as usize;
            trie_size = lu::r32(d, c + 44) as usize;
        } else if cmd == LC_REEXPORT_DYLIB {
            reexp.push(String::from_str(lu::cstr(d, c + lu::r32(d, c + 8) as usize)));
        }
        c += lu::r32(d, c + 4) as usize;
    }
    if ord == NONE {
        l.err.format_into("'{}' has no install name", path);
        return false;
    }
    // Walk the trie depth-first with an explicit stack of (node offset, name start, name length): each
    // entry's whole name in `names`, after the names of the entries below it.
    let t = d[trie_off..trie_off + trie_size];
    let mut names = Vector::<u8>::new();
    let mut stack = Vector::<(usize, usize, usize)>::new();
    if trie_size != 0 {
        stack.push((0usize, 0usize, 0usize));
    }
    let mut steps: usize = 0;
    while stack.len() != 0 {
        steps += 1;
        if steps > trie_size {
            l.err.format_into("'{}': malformed exports trie", path);
            return false;
        }
        let (node, at, nl) = stack.pop().unwrap();
        // The entries above this one are done: their names go.
        names.truncate(at + nl);
        let mut p = node;
        let term = lu::read_uleb(t, &mut p) as usize;
        if term != 0 {
            bind_export(l, unsafe str::from_raw(names.as_ptr() + at, nl), ord);
        }
        p += term;
        if p >= t.len() {
            continue;
        }
        let nchild = t[p] as usize;
        p += 1;
        for _ in 0..nchild {
            let es = p;
            while p < t.len() && t[p] != 0 {
                p += 1;
            }
            let edge = t[es..p];
            p += 1;
            let child = lu::read_uleb(t, &mut p) as usize;
            // The child's name: this node's, then the edge.
            let cat = names.len();
            for k in 0..nl {
                let c = names[at + k];
                names.push(c);
            }
            names.extend_from_slice(edge);
            stack.push((child, cat, nl + edge.len()));
        }
    }
    for i in 0..reexp.len() {
        let r = reexp[i].as_str();
        let p = format("{}{}", o.sdk.as_str(), r);
        let rd = lu::read(&p);
        if rd.is_none() {
            continue;
        }
        let rb = rd.unwrap();
        if !load_dylib(l, o, &rb, &p, ord) {
            return false;
        }
    }
    return true;
}

// The symbols no input defines: `__mh_execute_header` (or `__mh_dylib_header`) and `___dso_handle` (the
// key `__cxa_atexit` takes) are the image's header, a `___sc_zst_<A>` sentinel a fresh `A`-aligned byte.
// Any other one is an error.
fn finish_symbols(l: &mut L) bool {
    let mut miss = lu::Missing::new();
    for g in 0..l.gs.len() {
        let gy = l.gs[g];
        if gy.kind != G_UNDEF {
            continue;
        }
        let s = l.names.spell(gy.name);
        if s == "__mh_execute_header" || s == "__mh_dylib_header" || s == "___dso_handle" {
            l.gs.index_mut(g).kind = G_HEADER;
            continue;
        }
        if s.starts_with("___sc_zst_") {
            let a = parse_u64(s.slice(10, s.len()));
            if a != 0 && (a & a - 1) == 0 {
                let y = l.gs.index_mut(g);
                y.kind = G_COMMON;
                y.size = 1;
                y.align = log2(a);
                continue;
            }
        }
        miss.add(s);
    }
    return miss.report(&mut l.err);
}

const fn parse_u64(s: str) u64 {
    let mut v: u64 = 0;
    for i in 0..s.len() {
        let c = s.byte_at(i);
        if c < b'0' || c > b'9' || v > 0xFFFFFFFF {
            return 0;
        }
        v = v * 10 + (c - b'0') as u64;
    }
    return v;
}

const fn log2(a: u64) u8 {
    let mut n: u8 = 0;
    while 1u64 << n as u64 < a {
        n += 1;
    }
    return n;
}

// ---- relocations: what needs a GOT slot, a stub or an import --------------------------------------------

// The global a relocation's symbol `y` refers to, or NONE for a local symbol.
const fn gof(l: &L, y: ISym) u32 {
    if (y.ty & N_EXT) == 0 || (y.ty & N_STAB) != 0 {
        return NONE;
    }
    return l.glob[y.name as usize] - 1;
}

fn scan_relocations(l: &mut L, b: []u8) bool {
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if dropped(l, sc) || !sc.live {
            continue;
        }
        let f = l.files[sc.file as usize];
        for r in 0..sc.nreloc as usize {
            let w1 = lu::r32(b, sc.reloff + 8 * r + 4);
            let ty = w1 >> 28;
            if (w1 >> 27 & 1) == 0 || ty == R_ADDEND {
                continue;
            }
            let y = l.syms[(f.sym0 + (w1 & 0xFFFFFF)) as usize];
            let g = gof(l, y);
            if g == NONE {
                if ty == R_GOT_LOAD_PAGE21 || ty == R_GOT_LOAD_PAGEOFF12 || ty == R_POINTER_TO_GOT {
                    l.err.format_into(
                        "'{}': a GOT reference to local symbol '{}'",
                        l.paths[f.path as usize].as_str(),
                        l.names.spell(y.name),
                    );
                    return false;
                }
                continue;
            }
            let k = l.gs[g as usize].kind;
            if ty == R_GOT_LOAD_PAGE21 || ty == R_GOT_LOAD_PAGEOFF12 || ty == R_POINTER_TO_GOT {
                if l.gs[g as usize].got == NONE {
                    l.gs.index_mut(g as usize).got = l.got.len() as u32;
                    l.got.push(g);
                }
            } else if ty == R_BRANCH26 && k == G_DYLIB {
                if l.gs[g as usize].stub == NONE {
                    l.gs.index_mut(g as usize).stub = l.stubs.len() as u32;
                    l.stubs.push(g);
                    if l.gs[g as usize].got == NONE {
                        l.gs.index_mut(g as usize).got = l.got.len() as u32;
                        l.got.push(g);
                    }
                }
            } else if (ty == R_TLVP_LOAD_PAGE21 || ty == R_TLVP_LOAD_PAGEOFF12) && k == G_DYLIB {
                l.err.format_into(
                    "'{}': thread-local variable '{}' comes from a library",
                    l.paths[f.path as usize].as_str(),
                    l.names.spell(y.name),
                );
                return false;
            } else if (ty == R_PAGE21 || ty == R_PAGEOFF12) && k == G_DYLIB {
                l.err.format_into(
                    "'{}': a direct reference to '{}', which a library defines",
                    l.paths[f.path as usize].as_str(),
                    l.names.spell(y.name),
                );
                return false;
            }
        }
    }
    return true;
}

// Whether input section `s` stays out of the image: debug information, and the linker's own input
// (`__LD`: the compact unwind entries `__unwind_info` replaces).
const fn dropped(l: &L, s: ISec) bool {
    return (s.flags & S_ATTR_DEBUG) != 0 || l.sn.spell(s.seg) == "__LD";
}

// ---- dead stripping --------------------------------------------------------------------------------------

// The input section that holds object address `v` of input section `s`: `s`, or the part of it that
// holds `v` when dead stripping split it (the last part starting at or before `v`).
const fn part(l: &L, s: u32, v: u64) u32 {
    let c = l.secs[s as usize];
    if c.pn == 0 {
        return s;
    }
    let mut lo = c.p0;
    let mut hi = c.p0 + c.pn;
    while hi - lo > 1 {
        let mid = (lo + hi) / 2;
        if l.secs[mid as usize].addr <= v {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    return lo;
}

// Whether dead stripping splits input section `sc` at its symbols: code and data of the image, not the
// literals (whole strings and constants), the thread-local sections (one template), the initializer
// lists, the sections that keep themselves alive and what stays out of the image.
const fn splittable(l: &L, sc: ISec) bool {
    let t = sc.flags & S_TYPE;
    return (t == S_REGULAR || t == S_ZEROFILL) && (sc.flags & (S_ATTR_NO_DEAD_STRIP | S_ATTR_LIVE_SUPPORT)) == 0 && !dropped(
        l,
        sc,
    );
}

// Split every section `splittable` takes of each object whose symbols delimit its parts into those parts,
// as ld64 does: a part starts at the section's start and at each symbol that is no alternate entry
// (`N_ALT_ENTRY`), and reaches the next one. Each part becomes an input section after the existing ones,
// its relocations copied to the end of `blob` with addresses from its own start; the split section keeps
// its range of parts.
fn split_sections(l: &mut L, blob: &mut Vector<u8>) {
    let mut cuts = Vector::<u64>::new();
    let mut pidx = Vector::<u32>::new();
    let mut at = Vector::<u32>::new();
    let mut put = Vector::<u32>::new();
    // Per section of the file at hand, the addresses of its symbols that may start a part.
    let mut starts = Vector::<Vector<u64>>::new();
    for fi in 0..l.files.len() {
        let f = l.files[fi];
        if !f.subs {
            continue;
        }
        // Each step adds one section's list.
        while starts.len() < f.nsec as usize {
            starts.push(Vector::<u64>::new());
        }
        for q in 0..f.nsec as usize {
            starts[q].truncate(0);
        }
        for k in f.sym0..f.sym0 + f.nsym {
            let y = l.syms[k as usize];
            if (y.ty & N_STAB) != 0 || (y.ty & N_TYPE) != N_SECT || (y.desc & N_ALT_ENTRY) != 0 || y.sect == 0 || y.sect as u32 > f.nsec {
                continue;
            }
            starts[y.sect as usize - 1].push(y.value);
        }
        for s in f.sec0..f.sec0 + f.nsec {
            let sc = l.secs[s as usize];
            if !splittable(l, sc) {
                continue;
            }
            cuts.truncate(0);
            cuts.push(sc.addr);
            let ss = &starts[(s - f.sec0) as usize];
            for k in 0..ss.len() {
                if ss[k] > sc.addr && ss[k] < sc.addr + sc.size {
                    cuts.push(ss[k]);
                }
            }
            if cuts.len() < 2 {
                continue;
            }
            cuts.sort();
            let mut nd: usize = 1;
            for i in 1..cuts.len() {
                if cuts[i] != cuts[nd - 1] {
                    cuts[nd] = cuts[i];
                    nd += 1;
                }
            }
            cuts.truncate(nd);
            // Each relocation's part (the last cut at or before its address, NONE past the section),
            // then the parts' relocations in their order, each part's together: one pass, not one per part.
            let np = cuts.len();
            let nrel = sc.nreloc as usize;
            at.truncate(0);
            at.resize_default(np + 1);
            pidx.truncate(0);
            for r in 0..nrel {
                let a = sc.addr + lu::r32(blob.as_slice(), sc.reloff + 8 * r) as u64;
                let mut q = NONE;
                if a >= cuts[0] && a < sc.addr + sc.size {
                    let mut lo: usize = 0;
                    let mut hi = np;
                    // Each step halves the range: at most 64 steps.
                    while hi - lo > 1 {
                        let mid = (lo + hi) / 2;
                        if cuts[mid] <= a {
                            lo = mid;
                        } else {
                            hi = mid;
                        }
                    }
                    q = lo as u32;
                    at[lo + 1] += 1;
                }
                pidx.push(q);
            }
            for i in 0..np {
                at[i + 1] += at[i];
            }
            let rel = blob.len();
            blob.resize_default(rel + 8 * at[np] as usize);
            put.truncate(0);
            for i in 0..np {
                put.push(at[i]);
            }
            for r in 0..nrel {
                let q = pidx[r];
                if q == NONE {
                    continue;
                }
                let w0 = lu::r32(blob.as_slice(), sc.reloff + 8 * r);
                let w1 = lu::r32(blob.as_slice(), sc.reloff + 8 * r + 4);
                let dst = rel + 8 * put[q as usize] as usize;
                lu::p32(blob, dst, w0 - (cuts[q as usize] - sc.addr) as u32);
                lu::p32(blob, dst + 4, w1);
                put[q as usize] += 1;
            }
            let p0 = l.secs.len() as u32;
            for i in 0..np {
                let lo = cuts[i];
                let hi = if i + 1 < np {
                    cuts[i + 1]
                } else {
                    sc.addr + sc.size
                };
                let mut pc = sc;
                pc.addr = lo;
                pc.size = hi - lo;
                pc.off = sc.off + (lo - sc.addr) as usize;
                pc.reloff = rel + 8 * at[i] as usize;
                pc.nreloc = at[i + 1] - at[i];
                l.secs.push(pc);
            }
            let c = l.secs.index_mut(s as usize);
            c.p0 = p0;
            c.pn = cuts.len() as u32;
            c.live = false;
        }
    }
}

// Keep only what a root reaches through relocations: the entry (`_main`), a dylib's exports, the symbols
// kept though nothing refers to them (`N_NO_DEAD_STRIP`), the initializer and terminator lists and the
// sections that keep themselves (`S_ATTR_NO_DEAD_STRIP`, and `S_ATTR_LIVE_SUPPORT`: `__eh_frame` keeps
// the functions it describes). A tentative definition and the image's header are always kept. Every
// other input section (a part, or a section not split) that no relocation of a kept one names is left
// out (not `live`).
// With `taken` as long as the input sections (folding, `fold_code`), each part whose address a relocation
// other than a call takes, or a root symbol is, gets TAKEN, and each part with a relocation against a
// section SECTION_REF.
fn mark_live(l: &mut L, b: []u8, taken: &mut Vector<u8>) {
    let fold = taken.len() != 0;
    let mut work = Vector::<u32>::new();
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if dropped(l, sc) || sc.pn != 0 {
            continue;
        }
        let t = sc.flags & S_TYPE;
        let root = t == S_MOD_INIT_FUNC_POINTERS || t == S_MOD_TERM_FUNC_POINTERS || (sc.flags & (S_ATTR_NO_DEAD_STRIP | S_ATTR_LIVE_SUPPORT)) != 0;
        l.secs.index_mut(s).live = root;
        if root {
            work.push(s as u32);
        }
    }
    for k in 0..l.syms.len() {
        let y = l.syms[k];
        if (y.ty & N_STAB) != 0 || (y.ty & N_TYPE) != N_SECT {
            continue;
        }
        let exported = l.kind != K_EXE && (y.ty & N_EXT) != 0 && (y.ty & N_PEXT) == 0;
        if exported || (y.desc & N_NO_DEAD_STRIP) != 0 {
            let t = part(l, l.files[y.file as usize].sec0 + y.sect as u32 - 1, y.value);
            reach(l, t, &mut work);
            if fold {
                taken[t as usize] |= TAKEN;
            }
        }
    }
    if l.kind == K_EXE {
        let main = l.names.find("_main");
        if main >= 0 && main as usize < l.glob.len() && l.glob[main as usize] != 0 {
            let gy = l.gs[(l.glob[main as usize] - 1) as usize];
            if gy.kind == G_DEF {
                reach_sym(l, gy.sym, &mut work);
                if fold {
                    take_sym(l, gy.sym, taken);
                }
            }
        }
    }
    // Each section enters the work list once, when it turns live.
    while let Some(s) = work.pop() {
        let sc = l.secs[s as usize];
        let f = l.files[sc.file as usize];
        for r in 0..sc.nreloc as usize {
            let w0 = lu::r32(b, sc.reloff + 8 * r);
            let w1 = lu::r32(b, sc.reloff + 8 * r + 4);
            let ty = w1 >> 28;
            if ty == R_ADDEND {
                continue;
            }
            let num = w1 & 0xFFFFFF;
            if (w1 >> 27 & 1) != 0 {
                reach_sym(l, f.sym0 + num, &mut work);
                if fold && ty != R_BRANCH26 {
                    take_sym(l, f.sym0 + num, taken);
                }
            } else if num != 0 && num <= f.nsec {
                // Against a section: the object address the field holds names the part.
                let c = f.sec0 + num - 1;
                let at = sc.off + w0 as usize;
                let v = if (w1 >> 25 & 3) == 3 {
                    lu::r64(b, at)
                } else {
                    lu::r32(b, at) as u64
                };
                let t = part(l, c, v);
                reach(l, t, &mut work);
                if fold {
                    taken[t as usize] |= TAKEN;
                    taken[s as usize] |= SECTION_REF;
                }
            }
        }
    }
}

// `mark_live`'s marks: a part whose address the input takes, and one with a relocation against a section.
const TAKEN: u8 = 1;
const SECTION_REF: u8 = 2;

// Mark the part that defines symbol `k` (or its global's definition) TAKEN.
const fn take_sym(l: &L, k: u32, taken: &mut Vector<u8>) {
    let d = defining(l, k);
    if d != NONE && (l.syms[d as usize].ty & N_TYPE) == N_SECT {
        let y = l.syms[d as usize];
        taken[part(l, l.files[y.file as usize].sec0 + y.sect as u32 - 1, y.value) as usize] |= TAKEN;
    }
}

// ---- identical code folding -----------------------------------------------------------------------------

// Fold each live code part into the first identical one (`lu::fold`), as LLD's `--icf=safe` does: the parts
// whose address nothing takes (`taken`, `mark_live`), so no two functions a program can tell apart by address
// share one (a call, `R_BRANCH26`, takes none; any other relocation, an export, an entry or a kept symbol
// does). A part's key holds its section, flags, alignment and compact unwind entries (place, length and
// encoding); a part with a relocation against a section (the target in its bytes) stays.
fn fold_code(l: &mut L, b: []u8, jobs: u32, taken: &Vector<u8>) {
    let ns = l.secs.len();
    // Per input section, whether it is a candidate (1).
    let mut cand = Vector::<u32>::new();
    cand.resize_default(ns);
    let mut nc: u32 = 0;
    for s in 0..ns {
        let sc = l.secs[s];
        if taken[s] == 0 && sc.live && sc.pn == 0 && !dropped(l, sc) && code(sc) && (sc.flags & S_TYPE) == S_REGULAR && sc.size != 0 {
            nc += 1;
            cand[s] = nc;
        }
    }
    if nc < 2 {
        return;
    }
    // Per input symbol, the part (plus 1, 0: not resolved yet; NONE: no object's) and the object address of its
    // definition: relocations name few symbols many times.
    let mut rp = Vector::<u32>::new();
    rp.resize_default(l.syms.len());
    let mut rv = Vector::<u64>::new();
    rv.resize_default(l.syms.len());
    // The compact unwind entries of each candidate: a sum of their places, lengths and encodings.
    let mut unw = Vector::<u64>::new();
    unw.resize_default(ns);
    let ld = l.sn.find("__LD");
    let cu = l.sn.find("__compact_unwind");
    for s in 0..ns {
        let sc = l.secs[s];
        if sc.seg as i64 != ld || sc.sect as i64 != cu {
            continue;
        }
        let f = l.files[sc.file as usize];
        for r in 0..sc.nreloc as usize {
            let w0 = lu::r32(b, sc.reloff + 8 * r);
            let w1 = lu::r32(b, sc.reloff + 8 * r + 4);
            if w0 % 32 != 0 {
                continue;
            }
            let e = sc.off + w0 as usize;
            let t = fold_target(l, f, w1, lu::r64(b, e), &mut rp, &mut rv);
            if t.0 == NONE || cand[t.0 as usize] == 0 {
                continue;
            }
            let at = t.1 - l.secs[t.0 as usize].addr;
            let x = (at << 32 | lu::r32(b, e + 8) as u64) ^ (lu::r32(b, e + 12) as u64).wrapping_mul(0x9E3779B97F4A7C15);
            unw[t.0 as usize] = unw[t.0 as usize].wrapping_add(x.wrapping_mul(0xBF58476D1CE4E5B9) ^ x >> 29);
        }
    }
    // The candidates' keys and bytes hashed; only those that share a hash with another stay candidates.
    let mut all = Vector::<lu::FoldPart>::new();
    for s in 0..ns {
        if cand[s] == 0 {
            continue;
        }
        let sc = l.secs[s];
        let k1 = sc.seg as u64 << 40 ^ sc.sect as u64 << 20 ^ sc.flags as u64 ^ sc.align as u64 << 58;
        all.push(
            lu::FoldPart {
                at: sc.off,
                len: sc.size as usize,
                key: k1 ^ unw[s].wrapping_mul(0x9E3779B97F4A7C15),
                hash: 0,
                r0: s as u32,
                rn: 0,
            },
        );
    }
    lu::fold_hashes(&mut all, b, jobs);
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
    // The candidates in section order, their relocations' targets as candidates or as places.
    let mut ps = Vector::<lu::FoldPart>::new();
    let mut idx = Vector::<u32>::new();
    for s in 0..ns {
        cand[s] = 0;
    }
    for i in 0..all.len() {
        if shared[i] {
            idx.push(all[i].r0);
            cand[all[i].r0 as usize] = ps.len() as u32 + 1;
            ps.push(all[i]);
        }
    }
    let mut rs = Vector::<lu::FoldRel>::new();
    for i in 0..idx.len() {
        let sc = l.secs[idx[i] as usize];
        let f = l.files[sc.file as usize];
        let r0 = rs.len() as u32;
        for r in 0..sc.nreloc as usize {
            let w0 = lu::r32(b, sc.reloff + 8 * r);
            let w1 = lu::r32(b, sc.reloff + 8 * r + 4);
            let mut fr = lu::FoldRel { off: w0, kind: w1 & 0xFF000000, part: lu::FOLD_NONE, tgt: 0, val: 0 };
            if w1 >> 28 == R_ADDEND {
                fr.kind = w1;
            } else {
                let t = fold_target(l, f, w1, 0, &mut rp, &mut rv);
                if t.0 == NONE {
                    // A library's symbol, an absolute one, or one nothing defines: its global or its value.
                    let y = l.syms[(f.sym0 + (w1 & 0xFFFFFF)) as usize];
                    let g = gof(l, y);
                    if g != NONE {
                        fr.tgt = lu::FOLD_GLOBAL | g as u64;
                    } else {
                        fr.tgt = lu::FOLD_ABS;
                        fr.val = y.value;
                    }
                } else if cand[t.0 as usize] != 0 {
                    fr.part = cand[t.0 as usize] - 1;
                    fr.val = t.1 - l.secs[t.0 as usize].addr;
                } else {
                    fr.tgt = lu::FOLD_SECTION | t.0 as u64;
                    fr.val = t.1 - l.secs[t.0 as usize].addr;
                }
            }
            rs.push(fr);
        }
        let pi = ps.index_mut(i);
        pi.r0 = r0;
        pi.rn = rs.len() as u32 - r0;
    }
    let into = lu::fold(&ps, &rs, b);
    for i in 0..into.len() {
        if into[i] != lu::FOLD_NONE {
            let s = idx[i] as usize;
            l.secs.index_mut(s).live = false;
            l.secs.index_mut(s).fold = idx[into[i] as usize];
        }
    }
}

// The input section (a part when split) and object address relocation word `w1` of file `f` names: its
// symbol's definition, resolved once per symbol into `rp` and `rv` (NONE when no object defines it, or an
// absolute symbol), or the place `v` of its section.
const fn fold_target(l: &L, f: IFile, w1: u32, v: u64, rp: &mut Vector<u32>, rv: &mut Vector<u64>) (u32, u64) {
    let num = w1 & 0xFFFFFF;
    if (w1 >> 27 & 1) == 0 {
        if num == 0 || num > f.nsec {
            return NONE, 0;
        }
        return part(l, f.sec0 + num - 1, v), v;
    }
    let k = (f.sym0 + num) as usize;
    if rp[k] == 0 {
        let d = defining(l, k as u32);
        if d == NONE || (l.syms[d as usize].ty & N_TYPE) != N_SECT {
            rp[k] = NONE;
        } else {
            let y = l.syms[d as usize];
            rp[k] = part(l, l.files[y.file as usize].sec0 + y.sect as u32 - 1, y.value) + 1;
            rv[k] = y.value;
        }
    }
    if rp[k] == NONE {
        return NONE, 0;
    }
    return rp[k] - 1, rv[k] + v;
}

// Mark the input section that defines symbol `k` (or its global's definition) live.
fn reach_sym(l: &mut L, k: u32, work: &mut Vector<u32>) {
    let d = defining(l, k);
    if d == NONE {
        return;
    }
    let y = l.syms[d as usize];
    if (y.ty & N_TYPE) == N_SECT {
        reach(l, part(l, l.files[y.file as usize].sec0 + y.sect as u32 - 1, y.value), work);
    }
}

fn reach(l: &mut L, s: u32, work: &mut Vector<u32>) {
    if !l.secs[s as usize].live && !dropped(l, l.secs[s as usize]) {
        l.secs.index_mut(s as usize).live = true;
        work.push(s);
    }
}

// ---- layout ---------------------------------------------------------------------------------------------

// The output section of segment `seg`, section `sect` with `flags`, added when new.
fn out_section(l: &mut L, segname: str, sect: str, flags: u32) u32 {
    let sg = l.sn.intern(segname);
    let st = l.sn.intern(sect);
    return out_section_of(l, sg, st, flags);
}

// `out_section` of the interned names `sg` and `st`.
fn out_section_of(l: &mut L, sg: u32, st: u32, flags: u32) u32 {
    for i in 0..l.osecs.len() {
        if l.osecs[i].segname == sg && l.osecs[i].sect == st {
            return i as u32;
        }
    }
    let segname = l.sn.spell(sg);
    let sect = l.sn.spell(st);
    let rk = rank(segname, sect, flags);
    let seg = if segname == "__TEXT" {
        SEG_TEXT
    } else if segname == "__DATA_CONST" {
        SEG_DCONST
    } else if segname == "__DATA" {
        SEG_DATA
    } else {
        3 + l.osecs.len() as u32
    };
    l.osecs.push(OSec { seg: seg, segname: sg, sect: st, flags: flags, align: 0, rank: rk, size: 0, addr: 0, off: 0 });
    return (l.osecs.len() - 1) as u32;
}

// A section's order within its segment: code first, the unwind table last in __TEXT; the thread-local
// sections together (their template is one range) and every zero-filled one last in __DATA.
const fn rank(seg: str, sect: str, flags: u32) u32 {
    let t = flags & S_TYPE;
    if seg == "__TEXT" {
        if sect == "__text" {
            return 0;
        }
        if sect == "__stubs" {
            return 1;
        }
        if (flags & S_ATTR_SOME_INSTRUCTIONS) != 0 {
            return 2;
        }
        return ast::pick(sect == "__unwind_info", 9, 5);
    }
    if seg == "__DATA_CONST" {
        return ast::pick(sect == "__got", 0, 5);
    }
    if t == S_THREAD_LOCAL_VARIABLES {
        return 6;
    }
    if t == S_THREAD_LOCAL_REGULAR {
        return 7;
    }
    if t == S_THREAD_LOCAL_ZEROFILL {
        return 8;
    }
    if t == S_ZEROFILL || t == S_GB_ZEROFILL {
        return 9;
    }
    return ast::pick(sect == "__data", 0, 5);
}

// Whether section flags `fl` hold no file bytes.
const fn zerofill(fl: u32) bool {
    let t = fl & S_TYPE;
    return t == S_ZEROFILL || t == S_GB_ZEROFILL || t == S_THREAD_LOCAL_ZEROFILL;
}

// Assign every kept input section its output section and offset, add the synthetic sections, sort the
// sections into segments, then give the segments and sections their addresses and file offsets.
fn layout(l: &mut L, b: []u8) bool {
    if l.stubs.len() != 0 {
        l.o_stubs = out_section(
            l,
            "__TEXT",
            "__stubs",
            S_SYMBOL_STUBS | S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS,
        );
    }
    if l.got.len() != 0 {
        l.o_got = out_section(l, "__DATA_CONST", "__got", S_NON_LAZY_SYMBOL_POINTERS);
    }
    let data = l.sn.intern("__DATA");
    let dconst = l.sn.intern("__DATA_CONST");
    let cnst = l.sn.intern("__const");
    l.seq = code_order(l, b);
    for i in 0..l.seq.len() {
        let s = l.seq[i] as usize;
        let sc = l.secs[s];
        if dropped(l, sc) || !sc.live || sc.size == 0 && (sc.flags & S_TYPE) != S_THREAD_LOCAL_VARIABLES {
            continue;
        }
        // Read-only after the fixups: constant data with pointers and the initializers.
        let seg = ast::pick(
            sc.seg == data && (sc.sect == cnst || (sc.flags & S_TYPE) == S_MOD_INIT_FUNC_POINTERS),
            dconst,
            sc.seg,
        );
        let o = out_section_of(l, seg, sc.sect, sc.flags);
        let os = l.osecs.index_mut(o as usize);
        if sc.align > os.align {
            os.align = sc.align;
        }
        let a = 1u64 << sc.align as u64;
        os.size = lu::align_up(os.size, a);
        let at = os.size;
        os.size += sc.size;
        os.flags |= sc.flags & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS);
        let ms = l.secs.index_mut(s);
        ms.out = o;
        ms.at = at;
    }
    let mut ncommon: usize = 0;
    for g in 0..l.gs.len() {
        if l.gs[g].kind == G_COMMON {
            ncommon += 1;
        }
    }
    if ncommon != 0 {
        l.o_common = out_section(l, "__DATA", "__common", S_ZEROFILL);
        for g in 0..l.gs.len() {
            let gy = l.gs[g];
            if gy.kind != G_COMMON {
                continue;
            }
            let os = l.osecs.index_mut(l.o_common as usize);
            if gy.align > os.align {
                os.align = gy.align;
            }
            os.size = lu::align_up(os.size, 1u64 << gy.align as u64);
            l.gs.index_mut(g).at = os.size;
            os.size += gy.size;
        }
    }
    if l.stubs.len() != 0 {
        let os = l.osecs.index_mut(l.o_stubs as usize);
        os.size = 12 * l.stubs.len() as u64;
        os.align = 2;
    }
    if l.got.len() != 0 {
        let os = l.osecs.index_mut(l.o_got as usize);
        os.size = 8 * l.got.len() as u64;
        os.align = 3;
    }
    if !collect_unwind(l, b) {
        return false;
    }
    l.o_unwind = out_section(l, "__TEXT", "__unwind_info", S_REGULAR);
    let uo = l.o_unwind as usize;
    l.osecs.index_mut(uo).size = unwind_size(l);
    l.osecs.index_mut(uo).align = 2;
    // Sort by segment, then rank, then first appearance; remap the input sections and the synthetic ones.
    let n = l.osecs.len();
    let mut keys = Vector::<u64>::with_capacity(n);
    for i in 0..n {
        let os = &l.osecs[i];
        keys.push(os.seg as u64 << 40 | os.rank as u64 << 32 | i as u64);
    }
    keys.sort();
    let mut newix = Vector::<u32>::new();
    newix.resize_default(n);
    let mut sorted = Vector::<OSec>::with_capacity(n);
    for i in 0..n {
        let old = (keys[i] & 0xFFFFFFFF) as usize;
        newix[old] = i as u32;
        sorted.push(l.osecs[old]);
    }
    l.osecs = sorted;
    for s in 0..l.secs.len() {
        if l.secs[s].out != NONE {
            l.secs.index_mut(s).out = newix[l.secs[s].out as usize];
        }
    }
    l.o_stubs = remap(l.o_stubs, &newix);
    l.o_got = remap(l.o_got, &newix);
    l.o_common = remap(l.o_common, &newix);
    l.o_unwind = remap(l.o_unwind, &newix);
    // Segments: __PAGEZERO for an executable, then one per segment name in order, then __LINKEDIT.
    if l.kind == K_EXE {
        l.segs.push(
            OSeg {
                name: String::from_str("__PAGEZERO"),
                first: 0,
                n: 0,
                addr: 0,
                vmsize: EXE_BASE,
                off: 0,
                filesize: 0,
                prot: 0,
                flags: 0,
            },
        );
    }
    let mut i: usize = 0;
    while i < n {
        let first = i;
        while i < n && l.osecs[i].seg == l.osecs[first].seg {
            i += 1;
        }
        let name = String::from_str(l.sn.spell(l.osecs[first].segname));
        let prot = ast::pick(name.as_str() == "__TEXT", 5u32, 3u32);
        let flags = ast::pick(name.as_str() == "__DATA_CONST", SG_READ_ONLY, 0u32);
        l.segs.push(
            OSeg {
                name: name,
                first: first as u32,
                n: (i - first) as u32,
                addr: 0,
                vmsize: 0,
                off: 0,
                filesize: 0,
                prot: prot,
                flags: flags,
            },
        );
    }
    l.segs.push(
        OSeg {
            name: String::from_str("__LINKEDIT"),
            first: n as u32,
            n: 0,
            addr: 0,
            vmsize: 0,
            off: 0,
            filesize: 0,
            prot: 1,
            flags: 0,
        },
    );
    // Addresses: __TEXT holds the header and load commands; each segment starts on a page.
    let hdr = 32 + cmds_size(l);
    let mut va: u64 = 0;
    let mut fo: u64 = 0;
    for k in 0..l.segs.len() {
        let sg = &l.segs[k];
        if sg.name.as_str() == "__PAGEZERO" {
            continue;
        }
        let first = sg.first as usize;
        let cnt = sg.n as usize;
        let seg_va = va;
        let seg_fo = fo;
        let mut at: u64 = ast::pick(k == 0 || l.segs[k - 1].name.as_str() == "__PAGEZERO", hdr, 0u64);
        let mut fend: u64 = at;
        for q in first..first + cnt {
            let zf = zerofill(l.osecs[q].flags);
            at = lu::align_up(at, 1u64 << l.osecs[q].align as u64);
            let addr = l.base + seg_va + at;
            let size = keep_code(l, b, q as u32, addr);
            let os = l.osecs.index_mut(q);
            os.addr = addr;
            os.off = if zf {
                0u64
            } else {
                seg_fo + at
            };
            os.size = size;
            at += size;
            if !zf {
                fend = at;
            }
        }
        let msg = l.segs.index_mut(k);
        msg.addr = l.base + seg_va;
        msg.off = seg_fo;
        msg.vmsize = lu::align_up(at, PAGE);
        msg.filesize = lu::align_up(fend, PAGE);
        if msg.name.as_str() == "__LINKEDIT" {
            msg.vmsize = 0;
            msg.filesize = 0;
        }
        va += msg.vmsize;
        fo += msg.filesize;
    }
    // The thread-local template: the thread-local sections' range, from the first one's start.
    let mut found = false;
    for q in 0..n {
        let t = l.osecs[q].flags & S_TYPE;
        if (t == S_THREAD_LOCAL_REGULAR || t == S_THREAD_LOCAL_ZEROFILL) && !found {
            found = true;
            l.tlv_start = l.osecs[q].addr;
        }
        if t == S_THREAD_LOCAL_VARIABLES {
            l.tlv = true;
        }
    }
    // A folded part lands where its copy does (`fold_code`).
    for s in 0..l.secs.len() {
        let d = l.secs[s].fold;
        if d != NONE {
            let c = l.secs[d as usize];
            let ms = l.secs.index_mut(s);
            ms.out = c.out;
            ms.at = c.at;
        }
    }
    return true;
}

// The order the layout places the input sections in (`L.seq`): their input order, but the live code in
// the order of the calls between the functions (`lu::order`, from the objects' `__DWARF,ob::CALLS_MACHO`
// records), then the code no record names in input order.
fn code_order(l: &L, b: []u8) Vector<u32> {
    let ns = l.secs.len();
    let dwarf = l.sn.find("__DWARF");
    let calls = l.sn.find(ob::CALLS_MACHO);
    // Per section, whether it is live code.
    let mut text = Vector::<bool>::with_capacity(ns);
    for s in 0..ns {
        let sc = l.secs[s];
        text.push(sc.live && code(sc) && !dropped(l, sc));
    }
    let mut g = lu::CallGraph::new(ns);
    for s in 0..ns {
        let sc = l.secs[s];
        if sc.seg as i64 != dwarf || sc.sect as i64 != calls {
            continue;
        }
        let f = l.files[sc.file as usize];
        for e in 0..(sc.size / 12) as usize {
            let at = sc.off + 12 * e;
            let from = code_part(l, f.sym0 + lu::r32(b, at));
            let to = code_part(l, f.sym0 + lu::r32(b, at + 4));
            if from != NONE && to != NONE && text[from as usize] && text[to as usize] {
                g.call(from, l.secs[from as usize].size, to, l.secs[to as usize].size, lu::r32(b, at + 8));
            }
        }
    }
    let mut placed = g.sections();
    for s in 0..ns {
        if text[s] && !g.named(s) {
            placed.push(s as u32);
        }
    }
    return lu::place_seq(&text, &placed);
}

// The input section (a part, when split) that defines symbol `k` (NONE: none).
const fn code_part(l: &L, k: u32) u32 {
    let d = defining(l, k);
    if d == NONE {
        return NONE;
    }
    let y = l.syms[d as usize];
    if (y.ty & N_TYPE) != N_SECT {
        return NONE;
    }
    return part(l, l.files[y.file as usize].sec0 + y.sect as u32 - 1, y.value);
}

// The input sections of output section `q`, whose address is `addr`, placed again in their order, each
// one of code moved forward off a page boundary that would fall inside a short function or loop of it
// (`lu::keep_pad`): the bytes between two functions never run. The output section's size.
fn keep_code(l: &mut L, b: []u8, q: u32, addr: u64) u64 {
    let mut size = l.osecs[q as usize].size;
    // The bytes the sections before the one at hand moved by.
    let mut moved: u64 = 0;
    for i in 0..l.seq.len() {
        let s = l.seq[i] as usize;
        let sc = l.secs[s];
        if sc.out != q {
            continue;
        }
        let a = 1u64 << sc.align as u64;
        let mut at = lu::align_up(sc.at + moved, a);
        if code(sc) && (sc.flags & S_TYPE) == S_REGULAR {
            at += lu::keep_pad(b[sc.off..sc.off + sc.size as usize], addr + at, a.max(4), 0);
        }
        moved = at - sc.at;
        l.secs.index_mut(s).at = at;
        size = at + sc.size;
    }
    return size;
}

const fn remap(o: u32, newix: &Vector<u32>) u32 {
    if o == NONE {
        return NONE;
    }
    return newix[o as usize];
}

// The size of the load commands (header excluded).
const fn cmds_size(l: &L) u64 {
    let mut n: u64 = 0;
    for k in 0..l.segs.len() {
        n += 72 + 80 * l.segs[k].n as u64;
    }
    n += 16 + 16 + 24 + 80 + 24 + 24 + 16 + 16;
    if l.kind == K_EXE {
        n += 32 + 24;
    } else {
        n += lu::align_up(24 + l.install.len() as u64 + 1, 8);
    }
    for i in 0..l.libs.len() {
        n += lu::align_up(24 + l.libs[i].install.len() as u64 + 1, 8);
    }
    return n;
}

// ---- symbol addresses -----------------------------------------------------------------------------------

// The address of input symbol `k` (defined in its file).
const fn sym_addr(l: &L, k: u32) u64 {
    let y = l.syms[k as usize];
    if (y.ty & N_TYPE) == N_ABS {
        return y.value;
    }
    let s = l.secs[part(l, l.files[y.file as usize].sec0 + y.sect as u32 - 1, y.value) as usize];
    if s.out == NONE {
        return 0;
    }
    return (l.osecs[s.out as usize].addr + s.at).wrapping_add(y.value.wrapping_sub(s.addr));
}

// The address of global `g` (not a library's).
const fn g_addr(l: &L, g: u32) u64 {
    let gy = l.gs[g as usize];
    if gy.kind == G_DEF {
        return sym_addr(l, gy.sym);
    }
    if gy.kind == G_COMMON {
        return l.osecs[l.o_common as usize].addr + gy.at;
    }
    return l.base;
}

// ---- section bytes and relocations ----------------------------------------------------------------------

// The import of library symbol `g` plus `addend`, added when new.
fn import_of(l: &mut L, g: u32, addend: i64) u32 {
    let gy = l.gs[g as usize];
    if addend == 0 && gy.imp != NONE {
        return gy.imp;
    }
    for i in 0..l.imps.len() {
        if l.imps[i].name == gy.name && l.imps[i].addend == addend {
            return i as u32;
        }
    }
    l.imps.push(Imp { name: gy.name, lib: gy.lib, addend: addend, weak: false });
    let i = (l.imps.len() - 1) as u32;
    if addend == 0 {
        l.gs.index_mut(g as usize).imp = i;
    }
    return i;
}

// A pointer at image address `at` to `value`, or to library symbol `g` plus `addend` when `g` is not
// NONE: a chained fixup.
fn pointer(l: &mut L, at: u64, value: u64, g: u32, addend: i64) {
    if g != NONE {
        let imp = import_of(l, g, addend);
        l.fixes.push(Fix { at: at - l.base, target: 0, imp: imp });
    } else {
        l.fixes.push(Fix { at: at - l.base, target: value - l.base, imp: NONE });
    }
}

// Copy each input section into the image and apply its relocations: the sections by chunks on worker
// threads unless `jobs` is 1 (each writes its own bytes), then the pointers they store in section order
// (`pointer`), which is the image's fixup order. The first error in section order fails the link.
fn apply_relocations(l: &mut L, b: []u8, img: &mut Vector<u8>, jobs: u32) bool {
    let mut w = Vector::<u64>::with_capacity(l.secs.len());
    for s in 0..l.secs.len() {
        w.push(l.secs[s].nreloc as u64 + 1);
    }
    let mut ends = Vector::<u32>::new();
    lu::chunk_ends(&w, &mut ends);
    let mut chunks = Vector::<RelChunk>::with_capacity(ends.len());
    for c in 0..ends.len() {
        chunks.push(
            RelChunk {
                lo: if c == 0 {
                    0
                } else {
                    ends[c - 1]
                },
                hi: ends[c],
                ptrs: Vector::<Ptr>::new(),
                bad: false,
                err: String::new(),
            },
        );
    }
    let mut cx = RelCtx { l: l, b: b.ptr, blen: b.len(), img: lu::Img::of(img), chunks: chunks.as_mut_ptr() };
    par::chunks(chunks.len(), jobs, rel_chunk, (&mut cx) as *mut RelCtx);
    for c in 0..chunks.len() {
        let ch = chunks.index_mut(c);
        for i in 0..ch.ptrs.len() {
            let q = ch.ptrs[i];
            pointer(l, q.at, q.value, q.g, q.addend);
        }
        if ch.bad {
            l.err.push_string(&ch.err);
            return false;
        }
    }
    return true;
}

// A pointer a relocation stores (`pointer`'s arguments).
struct Ptr {
    at: u64,
    value: u64,
    g: u32,
    addend: i64,
}

extend Ptr as Copy {}

// One chunk of `apply_relocations`: input sections `lo..hi`, the pointers they store in order, and whether
// one failed (`err`: why; the sections after it in the chunk stay as they are).
struct RelChunk {
    lo: u32,
    hi: u32,
    ptrs: Vector<Ptr>,
    bad: bool,
    err: String,
}

// What the chunks read, the image they write, and the chunks, each written by its own task alone.
struct RelCtx {
    l: *const L,
    b: *const u8,
    blen: usize,
    img: lu::Img,
    chunks: *mut RelChunk,
}

fn rel_chunk(ctx: *mut void, c: usize) {
    let x = unsafe &*(ctx as *const RelCtx);
    let ch = unsafe &mut *(x.chunks + c);
    let b = unsafe Slice::<u8> { ptr: x.b, len: x.blen };
    for s in ch.lo as usize..ch.hi as usize {
        if !relocate(unsafe &*x.l, b, x.img, s, &mut ch.ptrs, &mut ch.err) {
            ch.bad = true;
            return;
        }
    }
}

// Input section `s` into image `img`, its relocations applied: the pointers it stores into `ptrs`, in order.
// False, with the reason in `err`, when a relocation cannot be applied.
fn relocate(l: &L, b: []u8, img: lu::Img, s: usize, ptrs: &mut Vector<Ptr>, err: &mut String) bool {
    let sc = l.secs[s];
    if sc.out == NONE || sc.fold != NONE {
        return true;
    }
    if !zerofill(sc.flags) {
        img.put((l.osecs[sc.out as usize].off + sc.at) as usize, b[sc.off..sc.off + sc.size as usize]);
    }
    let os = l.osecs[sc.out as usize];
    let f = l.files[sc.file as usize];
    let writable = l.sn.spell(os.segname) != "__TEXT";
    let tvars = (sc.flags & S_TYPE) == S_THREAD_LOCAL_VARIABLES;
    let mut addend: i64 = 0;
    let mut sub: u64 = 0;
    let mut has_sub = false;
    for r in 0..sc.nreloc as usize {
        let w0 = lu::r32(b, sc.reloff + 8 * r);
        let w1 = lu::r32(b, sc.reloff + 8 * r + 4);
        let off = w0 as u64;
        let symnum = w1 & 0xFFFFFF;
        let pcrel = (w1 >> 24 & 1) != 0;
        let len = w1 >> 25 & 3;
        let ext = (w1 >> 27 & 1) != 0;
        let ty = w1 >> 28;
        if ty == R_ADDEND {
            addend = (symnum << 8) as i32 >> 8;
            continue;
        }
        let p_addr = os.addr + sc.at + off;
        let p = (os.off + sc.at + off) as usize;
        // The target: a symbol (local, global or a library's), or a section of the object.
        let mut g = NONE;
        let mut target: u64 = 0;
        if ext {
            let k = f.sym0 + symnum;
            let y = l.syms[k as usize];
            g = gof(l, y);
            if g == NONE {
                target = sym_addr(l, k);
            } else if l.gs[g as usize].kind != G_DYLIB {
                target = g_addr(l, g);
                g = NONE;
            }
        } else if ty != R_UNSIGNED && ty != R_SUBTRACTOR {
            err.format_into("'{}': a section-relative relocation of type {}", l.paths[f.path as usize].as_str(), ty);
            return false;
        }
        if ty == R_SUBTRACTOR {
            if g != NONE {
                err.format_into("'{}': a difference with a library's symbol", l.paths[f.path as usize].as_str());
                return false;
            }
            sub = target;
            has_sub = true;
            continue;
        }
        if ty == R_UNSIGNED {
            let stored = if len == 3 {
                img.r64(p)
            } else {
                img.r32(p) as u64
            };
            if !ext {
                target = section_relative(l, f, symnum, stored);
            }
            let v = if ext {
                target.wrapping_add(stored)
            } else {
                target
            };
            if has_sub {
                has_sub = false;
                let d = v.wrapping_sub(sub);
                if len == 3 {
                    img.p64(p, d);
                } else {
                    img.p32(p, d as u32);
                }
                continue;
            }
            if len != 3 || pcrel {
                err.format_into("'{}': a 32-bit absolute address", l.paths[f.path as usize].as_str());
                return false;
            }
            if tvars && off % 24 == 16 {
                // A descriptor's third word: its variable's offset in the thread-local template.
                img.p64(p, v - l.tlv_start);
                continue;
            }
            if !writable {
                err.format_into(
                    "'{}': an absolute address in read-only section {},{}",
                    l.paths[f.path as usize].as_str(),
                    l.sn.spell(os.segname),
                    l.sn.spell(os.sect),
                );
                return false;
            }
            if (p_addr & 3) != 0 {
                err.format_into("'{}': a pointer at an address not a multiple of 4", l.paths[f.path as usize].as_str());
                return false;
            }
            img.p64(p, 0);
            ptrs.push(Ptr { at: p_addr, value: v, g: g, addend: stored as i64 });
            continue;
        }
        let insn = img.r32(p);
        if ty == R_BRANCH26 {
            let t = if g != NONE {
                l.osecs[l.o_stubs as usize].addr + 12 * l.gs[g as usize].stub as u64
            } else {
                target
            }.wrapping_add(addend as u64);
            let d = t.wrapping_sub(p_addr) as i64;
            if d < -(1i64 << 27) || d >= 1i64 << 27 {
                err.format_into("'{}': a branch beyond 128 MiB", l.paths[f.path as usize].as_str());
                return false;
            }
            img.p32(p, insn & 0xFC000000 | (d >> 2) as u32 & 0x3FFFFFF);
        } else if ty == R_PAGE21 || ty == R_GOT_LOAD_PAGE21 || ty == R_TLVP_LOAD_PAGE21 {
            let t = if ty == R_GOT_LOAD_PAGE21 {
                got_addr(l, f, symnum)
            } else {
                target.wrapping_add(addend as u64)
            };
            let d = (t & ~0xFFFu64).wrapping_sub(p_addr & ~0xFFFu64) as i64 >> 12;
            if d < -(1i64 << 20) || d >= 1i64 << 20 {
                err.format_into("'{}': a page reference beyond 4 GiB", l.paths[f.path as usize].as_str());
                return false;
            }
            let imm = d as u32;
            img.p32(p, insn & 0x9F00001F | (imm & 3) << 29 | (imm >> 2 & 0x7FFFF) << 5);
        } else if ty == R_PAGEOFF12 || ty == R_GOT_LOAD_PAGEOFF12 {
            let t = if ty == R_GOT_LOAD_PAGEOFF12 {
                got_addr(l, f, symnum)
            } else {
                target.wrapping_add(addend as u64)
            };
            let lo = (t & 0xFFF) as u32;
            let mut sh: u32 = 0;
            if (insn & 0x3B000000) == 0x39000000 {
                sh = insn >> 30;
                if (insn & 0x04800000) == 0x04800000 {
                    sh = 4;
                }
            }
            if (lo & (1u32 << sh) - 1) != 0 {
                err.format_into("'{}': a misaligned page offset", l.paths[f.path as usize].as_str());
                return false;
            }
            img.p32(p, insn & 0xFFC003FF | lo >> sh << 10);
        } else if ty == R_TLVP_LOAD_PAGEOFF12 {
            // The descriptor is the image's own: the load of its address becomes an add.
            let lo = (target.wrapping_add(addend as u64) & 0xFFF) as u32;
            img.p32(p, 0x91000000 | lo << 10 | (insn >> 5 & 31) << 5 | insn & 31);
        } else if ty == R_POINTER_TO_GOT && pcrel && len == 2 {
            let d = got_addr(l, f, symnum).wrapping_sub(p_addr);
            img.p32(p, d as u32);
        } else {
            err.format_into("'{}': relocation type {} is not supported", l.paths[f.path as usize].as_str(), ty);
            return false;
        }
        addend = 0;
    }
    return true;
}

// The address of the GOT slot of symbol `symnum` of file `f`.
const fn got_addr(l: &L, f: IFile, symnum: u32) u64 {
    let y = l.syms[(f.sym0 + symnum) as usize];
    let g = gof(l, y);
    return l.osecs[l.o_got as usize].addr + 8 * l.gs[g as usize].got as u64;
}

// The image address of object address `v` in section `sect` (1-based) of file `f`.
const fn section_relative(l: &L, f: IFile, sect: u32, v: u64) u64 {
    let s = l.secs[part(l, f.sec0 + sect - 1, v) as usize];
    return (l.osecs[s.out as usize].addr + s.at).wrapping_add(v.wrapping_sub(s.addr));
}

// The stubs, the GOT slots and the unwind table.
fn write_synthetic(l: &mut L, img: &mut Vector<u8>) bool {
    if l.stubs.len() != 0 {
        let os = l.osecs[l.o_stubs as usize];
        let got = l.osecs[l.o_got as usize].addr;
        for i in 0..l.stubs.len() {
            let a = os.addr + 12 * i as u64;
            let p = (os.off + 12 * i as u64) as usize;
            let slot = got + 8 * l.gs[l.stubs[i] as usize].got as u64;
            let d = (slot & ~0xFFFu64).wrapping_sub(a & ~0xFFFu64) as i64 >> 12;
            let imm = d as u32;
            // adrp x16, slot@PAGE; ldr x16, [x16, slot@PAGEOFF]; br x16
            lu::p32(img, p, 0x90000010 | (imm & 3) << 29 | (imm >> 2 & 0x7FFFF) << 5);
            lu::p32(img, p + 4, 0xF9400210 | ((slot & 0xFFF) >> 3) as u32 << 10);
            lu::p32(img, p + 8, 0xD61F0200);
        }
    }
    if l.got.len() != 0 {
        let os = l.osecs[l.o_got as usize];
        for i in 0..l.got.len() {
            let g = l.got[i];
            let a = os.addr + 8 * i as u64;
            if l.gs[g as usize].kind == G_DYLIB {
                pointer(l, a, 0, g, 0);
            } else {
                let v = g_addr(l, g);
                pointer(l, a, v, NONE, 0);
            }
        }
    }
    return write_unwind(l, img);
}

// ---- unwind information ---------------------------------------------------------------------------------

// Whether input section `s` holds code.
const fn code(s: ISec) bool {
    return (s.flags & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS)) != 0;
}

// The defining input symbol of symbol `k`: the global's definition for an external one (another object's
// for a weak definition that lost), else itself when defined; NONE when no object defines it.
const fn defining(l: &L, k: u32) u32 {
    let y = l.syms[k as usize];
    if (y.ty & N_TYPE) == N_SECT && (y.ty & N_EXT) == 0 {
        return k;
    }
    let g = gof(l, y);
    if g == NONE || l.gs[g as usize].kind != G_DEF {
        return NONE;
    }
    return l.gs[g as usize].sym;
}

// The compact unwind ranges: each object's `__LD,__compact_unwind` entries, plus encoding 0 at each
// function start no entry covers (assembly without unwind rules) and at the stubs, so no address takes
// an earlier function's rules. Their distinct encodings into `unw_enc`.
fn collect_unwind(l: &mut L, b: []u8) bool {
    // Each entry's function, as (input section << 40 | object address), and its length.
    let mut keys = Vector::<u64>::new();
    let mut lens = Vector::<u64>::new();
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if l.sn.spell(sc.seg) != "__LD" || l.sn.spell(sc.sect) != "__compact_unwind" {
            continue;
        }
        let f = l.files[sc.file as usize];
        for r in 0..sc.nreloc as usize {
            let w0 = lu::r32(b, sc.reloff + 8 * r);
            let w1 = lu::r32(b, sc.reloff + 8 * r + 4);
            let off = w0 as usize;
            if off % 32 != 0 {
                l.err.format_into(
                    "'{}': compact unwind with a personality or language data",
                    l.paths[f.path as usize].as_str(),
                );
                return false;
            }
            let e = sc.off + off;
            let stored = lu::r64(b, e);
            let mut sec: u32 = NONE;
            let mut v: u64 = stored;
            if (w1 >> 27 & 1) != 0 {
                let k = defining(l, f.sym0 + (w1 & 0xFFFFFF));
                if k != NONE {
                    let y = l.syms[k as usize];
                    let yf = l.files[y.file as usize];
                    sec = part(l, yf.sec0 + y.sect as u32 - 1, y.value);
                    v = y.value + stored;
                }
            } else {
                sec = part(l, f.sec0 + (w1 & 0xFFFFFF) - 1, v);
            }
            if sec == NONE || l.secs[sec as usize].out == NONE {
                continue;
            }
            let enc = lu::r32(b, e + 12);
            l.unw.push(Unw { sec: sec, v: v, enc: enc });
            keys.push(sec as u64 << 40 | v);
            lens.push(lu::r32(b, e + 8));
        }
    }
    // Function starts no entry covers: binary search the entries, (key, end) sorted by key; a start
    // without one gets an entry of its own (`added`), which covers that start alone.
    let mut order = Vector::<(u64, u64)>::with_capacity(keys.len());
    for i in 0..keys.len() {
        order.push((keys[i], keys[i] + lens[i]));
    }
    order.sort();
    let mut added = Set::<u64>::new();
    for k in 0..l.syms.len() {
        let y = l.syms[k];
        if (y.ty & N_STAB) != 0 || (y.ty & N_TYPE) != N_SECT {
            continue;
        }
        let sec = part(l, l.files[y.file as usize].sec0 + y.sect as u32 - 1, y.value);
        let sc = l.secs[sec as usize];
        if sc.out == NONE || !code(sc) {
            continue;
        }
        let key = sec as u64 << 40 | y.value;
        let mut lo: usize = 0;
        let mut hi = order.len();
        while lo < hi {
            let mid = (lo + hi) / 2;
            if order[mid].0 <= key {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        let covered = lo != 0 && order[lo - 1].0 >> 40 == sec as u64 && key < order[lo - 1].1 || added.contains(&key);
        if !covered {
            l.unw.push(Unw { sec: sec, v: y.value, enc: 0 });
            added.insert(key);
        }
    }
    if l.stubs.len() != 0 {
        l.unw.push(Unw { sec: NONE, v: 0, enc: 0 });
    }
    // The distinct encodings in order of first use.
    let mut seen = Set::<u32>::new();
    for i in 0..l.unw.len() {
        let e = l.unw[i].enc;
        if !seen.contains(&e) {
            seen.insert(e);
            l.unw_enc.push(e);
        }
    }
    return true;
}

// Compressed second-level pages when the encodings fit the common table, else regular ones.
const fn compressed(l: &L) bool {
    return l.unw_enc.len() <= 127;
}

const fn per_page(l: &L) usize {
    return ast::pick(compressed(l), 1021, 511);
}

// The size of `__unwind_info`: the header, the common encodings, the first-level index (a sentinel
// after the pages) and the pages.
const fn unwind_size(l: &L) u64 {
    let n = l.unw.len();
    let pp = per_page(l);
    let npages = (n + pp - 1) / pp;
    let mut size = 28 + 12 * (npages as u64 + 1);
    if compressed(l) {
        size += 4 * l.unw_enc.len() as u64 + 12 * npages as u64 + 4 * n as u64;
    } else {
        size += 8 * npages as u64 + 8 * n as u64;
    }
    return size;
}

fn write_unwind(l: &mut L, img: &mut Vector<u8>) bool {
    // Image offsets of the ranges, sorted; the stubs' at the stubs.
    let n = l.unw.len();
    let mut keyed = Vector::<u64>::with_capacity(n);
    for i in 0..n {
        let u = l.unw[i];
        let a = if u.sec == NONE {
            l.osecs[l.o_stubs as usize].addr
        } else {
            let sc = l.secs[u.sec as usize];
            l.osecs[sc.out as usize].addr + sc.at + u.v - sc.addr
        } - l.base;
        keyed.push(a << 24 | i as u64);
    }
    keyed.sort();
    let mut end: u64 = 0;
    for q in 0..l.osecs.len() {
        let os = &l.osecs[q];
        if (os.flags & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS)) != 0 && os.addr + os.size - l.base > end {
            end = os.addr + os.size - l.base;
        }
    }
    let os = l.osecs[l.o_unwind as usize];
    let at = os.off as usize;
    let comp = compressed(l);
    let pp = per_page(l);
    let npages = (n + pp - 1) / pp;
    let nc = if comp {
        l.unw_enc.len()
    } else {
        0usize
    };
    // Each common encoding's index.
    let mut enc_ix = Map::<u32, u32>::new();
    for i in 0..nc {
        enc_ix.insert(l.unw_enc[i], i as u32);
    }
    let mut o = Vector::<u8>::with_capacity(os.size as usize);
    let idx = 28 + 4 * nc;
    let lsda = idx + 12 * (npages + 1);
    ob::w32(&mut o, 1);
    ob::w32(&mut o, 28);
    ob::w32(&mut o, nc as u32);
    ob::w32(&mut o, idx as u32);
    ob::w32(&mut o, 0);
    ob::w32(&mut o, idx as u32);
    ob::w32(&mut o, npages as u32 + 1);
    for i in 0..nc {
        ob::w32(&mut o, l.unw_enc[i]);
    }
    // The first-level index, its page offsets filled as the pages go.
    let mut page_at = lsda;
    for pg in 0..npages {
        let first = keyed[pg * pp] >> 24;
        ob::w32(&mut o, first as u32);
        ob::w32(&mut o, page_at as u32);
        ob::w32(&mut o, lsda as u32);
        let cnt = (n - pg * pp).min(pp);
        page_at += if comp {
            12 + 4 * cnt
        } else {
            8 + 8 * cnt
        };
    }
    ob::w32(&mut o, end as u32);
    ob::w32(&mut o, 0);
    ob::w32(&mut o, lsda as u32);
    for pg in 0..npages {
        let cnt = (n - pg * pp).min(pp);
        let base = keyed[pg * pp] >> 24;
        if comp {
            ob::w32(&mut o, 3);
            ob::w16(&mut o, 12);
            ob::w16(&mut o, cnt as u32);
            ob::w16(&mut o, (12 + 4 * cnt) as u32);
            ob::w16(&mut o, 0);
        } else {
            ob::w32(&mut o, 2);
            ob::w16(&mut o, 8);
            ob::w16(&mut o, cnt as u32);
        }
        for j in 0..cnt {
            let kv = keyed[pg * pp + j];
            let a = kv >> 24;
            let enc = l.unw[(kv & 0xFFFFFF) as usize].enc;
            if comp {
                let d = a - base;
                if d >= 1u64 << 24 {
                    l.err.push_str("unwind information: a page spans more than 16 MiB of code");
                    return false;
                }
                let ei = *enc_ix.get(&enc).unwrap();
                ob::w32(&mut o, d as u32 | ei << 24);
            } else {
                ob::w32(&mut o, a as u32);
                ob::w32(&mut o, enc);
            }
        }
    }
    assert(o.len() as u64 == os.size, "macho: the unwind table's size");
    img[at..at + o.len()].copy_from_slice(&o);
    return true;
}

fn bw64(o: &mut Vector<u8>, v: u64) {
    ob::w32be(o, (v >> 32) as u32);
    ob::w32be(o, v as u32);
}

// ---- chained fixups -------------------------------------------------------------------------------------

// The `LC_DYLD_CHAINED_FIXUPS` payload: the header, each segment's chain starts, the imports and their
// names. Each fixup's pointer in `img` becomes its chain entry.
fn chained_fixups(l: &mut L, img: &mut Vector<u8>) Vector<u8> {
    let mut keyed = Vector::<u64>::with_capacity(l.fixes.len());
    for i in 0..l.fixes.len() {
        keyed.push(l.fixes[i].at << 24 | i as u64);
    }
    keyed.sort();
    let mut o = Vector::<u8>::new();
    o.resize_default(o.len() + 28);
    while o.len() % 8 != 0 {
        o.push(0);
    }
    let starts = o.len();
    let nseg = l.segs.len();
    ob::w32(&mut o, nseg as u32);
    for _ in 0..nseg {
        ob::w32(&mut o, 0);
    }
    let mut q: usize = 0;
    for k in 0..nseg {
        let sg = &l.segs[k];
        if sg.addr < l.base {
            continue;
        }
        let so = sg.addr - l.base;
        let se = so + sg.vmsize;
        let mut first = q;
        while first < keyed.len() && keyed[first] >> 24 < so {
            first += 1;
        }
        let mut last = first;
        while last < keyed.len() && keyed[last] >> 24 < se {
            last += 1;
        }
        q = last;
        if first == last {
            continue;
        }
        while o.len() % 8 != 0 {
            o.push(0);
        }
        let rel = (o.len() - starts) as u32;
        lu::p32(&mut o, starts + 4 + 4 * k, rel);
        // The pages with file bytes: dyld's page-in linking maps that many from the file, so a count that
        // reached into the zero-filled tail would map the file's next bytes there.
        let npages = ((sg.filesize + PAGE - 1) / PAGE) as usize;
        ob::w32(&mut o, (22 + 2 * npages) as u32);
        ob::w16(&mut o, PAGE as u32);
        ob::w16(&mut o, DYLD_CHAINED_PTR_64_OFFSET);
        ob::w64(&mut o, so);
        ob::w32(&mut o, 0);
        ob::w16(&mut o, npages as u32);
        let ps = o.len();
        for _ in 0..npages {
            ob::w16(&mut o, 0xFFFF);
        }
        let mut cur = npages;
        for i in first..last {
            let at = keyed[i] >> 24;
            let fx = l.fixes[(keyed[i] & 0xFFFFFF) as usize];
            let page = ((at - so) / PAGE) as usize;
            if page != cur {
                cur = page;
                lu::p16(&mut o, ps + 2 * page, ((at - so) % PAGE) as u32);
            }
            let mut next: u64 = 0;
            if i + 1 < last {
                let na = keyed[i + 1] >> 24;
                if (na - so) / PAGE == page as u64 {
                    next = (na - at) / 4;
                }
            }
            let v = if fx.imp != NONE {
                fx.imp as u64 | next << 51 | 1u64 << 63
            } else {
                fx.target | next << 51
            };
            let fo = file_off(l, at);
            lu::p64(img, fo as usize, v);
        }
    }
    while o.len() % 4 != 0 {
        o.push(0);
    }
    let imports = o.len();
    let mut syms = Vector::<u8>::new();
    for i in 0..l.imps.len() {
        let im = l.imps[i];
        let ord = l.gs[(l.glob[im.name as usize] - 1) as usize].lib;
        ob::w32(&mut o, ord & 0xFF | ast::pick(im.weak, 1u32, 0u32) << 8 | syms.len() as u32 << 9);
        ob::w32(&mut o, im.addend as u32);
        let s = l.names.spell(im.name);
        for j in 0..s.len() {
            syms.push(s.byte_at(j));
        }
        syms.push(0);
    }
    let symbols = o.len();
    o.extend_from_slice(&syms);
    while o.len() % 8 != 0 {
        o.push(0);
    }
    lu::p32(&mut o, 4, starts as u32);
    lu::p32(&mut o, 8, imports as u32);
    lu::p32(&mut o, 12, symbols as u32);
    lu::p32(&mut o, 16, l.imps.len() as u32);
    lu::p32(&mut o, 20, DYLD_CHAINED_IMPORT_ADDEND);
    return o;
}

// The file offset of image offset `at` (in a segment with file bytes).
fn file_off(l: &L, at: u64) u64 {
    for k in 0..l.segs.len() {
        let sg = &l.segs[k];
        if sg.addr >= l.base && at >= sg.addr - l.base && at < sg.addr - l.base + sg.vmsize {
            return sg.off + at - (sg.addr - l.base);
        }
    }
    assert(false, "macho: an image offset outside the segments");
    return 0;
}

// ---- exports trie ---------------------------------------------------------------------------------------

// A trie node: whether a name ends here (its flags and image offset), its edges `e0 .. e0 + ne` in
// `TEdge`s, and its offset in the trie.
struct TNode {
    pub(package) term: bool,
    pub(package) flags: u64,
    pub(package) addr: u64,
    pub(package) e0: u32,
    pub(package) ne: u32,
    pub(package) off: u32,
}

// An edge: bytes `a .. b` of name `name` (index into the sorted names), to node `to`.
struct TEdge {
    pub(package) name: u32,
    pub(package) a: u32,
    pub(package) b: u32,
    pub(package) to: u32,
}

extend TNode as Copy {}
extend TEdge as Copy {}

// The exports trie of `names` (sorted, distinct) with their flags and image offsets.
fn exports_trie(l: &L, names: &Vector<u32>, flags: &Vector<u64>, addrs: &Vector<u64>) Vector<u8> {
    let mut nodes = Vector::<TNode>::new();
    let mut edges = Vector::<TEdge>::new();
    nodes.push(TNode { term: false, flags: 0, addr: 0, e0: 0, ne: 0, off: 0 });
    if names.len() != 0 {
        // Build breadth-first: each work item is a node and the names under it sharing `depth` bytes.
        let mut work = Vector::<(u32, u32, u32, u32)>::new(); // node, lo, hi, depth
        work.push((0u32, 0u32, names.len() as u32, 0u32));
        let mut w: usize = 0;
        while w < work.len() {
            let (node, lo0, hi, depth) = work[w];
            w += 1;
            let mut lo = lo0;
            let d = depth as usize;
            if l.names.spell(names[lo as usize]).len() == d {
                let nd = nodes.index_mut(node as usize);
                nd.term = true;
                nd.flags = flags[lo as usize];
                nd.addr = addrs[lo as usize];
                lo += 1;
            }
            let e0 = edges.len() as u32;
            let mut i = lo;
            while i < hi {
                let si = l.names.spell(names[i as usize]);
                let c = si.byte_at(d);
                let mut j = i + 1;
                while j < hi && l.names.spell(names[j as usize]).byte_at(d) == c {
                    j += 1;
                }
                // The group's common prefix: the first and last name's, as the names are sorted.
                let sl = l.names.spell(names[(j - 1) as usize]);
                let mut cp = d + 1;
                while cp < si.len() && cp < sl.len() && si.byte_at(cp) == sl.byte_at(cp) {
                    cp += 1;
                }
                let child = nodes.len() as u32;
                nodes.push(TNode { term: false, flags: 0, addr: 0, e0: 0, ne: 0, off: 0 });
                edges.push(TEdge { name: i, a: depth, b: cp as u32, to: child });
                work.push((child, i, j, cp as u32));
                i = j;
            }
            let nd = nodes.index_mut(node as usize);
            nd.e0 = e0;
            nd.ne = edges.len() as u32 - e0;
        }
    }
    // Offsets: a node's size depends on its children's offsets; iterate to a fixed point. Offsets only
    // grow, so it ends.
    let mut changed = true;
    while changed {
        changed = false;
        let mut off: u32 = 0;
        for i in 0..nodes.len() {
            if nodes[i].off != off {
                nodes.index_mut(i).off = off;
                changed = true;
            }
            off += node_size(l, names, &nodes, &edges, i) as u32;
        }
    }
    let mut o = Vector::<u8>::new();
    for i in 0..nodes.len() {
        let nd = nodes[i];
        if nd.term {
            let ts = lu::uleb_len(nd.flags) + lu::uleb_len(nd.addr);
            ob::uleb(&mut o, ts as u64);
            ob::uleb(&mut o, nd.flags);
            ob::uleb(&mut o, nd.addr);
        } else {
            o.push(0);
        }
        o.push(nd.ne as u8);
        for k in nd.e0..nd.e0 + nd.ne {
            let e = edges[k as usize];
            let s = l.names.spell(names[e.name as usize]);
            for c in e.a..e.b {
                o.push(s.byte_at(c as usize));
            }
            o.push(0);
            ob::uleb(&mut o, nodes[e.to as usize].off);
        }
    }
    while o.len() % 8 != 0 {
        o.push(0);
    }
    return o;
}

const fn node_size(l: &L, names: &Vector<u32>, nodes: &Vector<TNode>, edges: &Vector<TEdge>, i: usize) usize {
    let nd = nodes[i];
    let mut n: usize = 1;
    if nd.term {
        let ts = lu::uleb_len(nd.flags) + lu::uleb_len(nd.addr);
        n = lu::uleb_len(ts as u64) + ts;
    }
    n += 1;
    for k in nd.e0..nd.e0 + nd.ne {
        let e = edges[k as usize];
        n += (e.b - e.a) as usize + 1 + lu::uleb_len(nodes[e.to as usize].off);
    }
    let _ = names;
    let _ = l;
    return n;
}

// ---- __LINKEDIT and the header --------------------------------------------------------------------------

// An output symbol table entry.
struct OSym {
    pub(package) name: u32, // offset in the string table
    pub(package) ty: u8,
    pub(package) sect: u8,
    pub(package) desc: u16,
    pub(package) value: u64,
}

extend OSym as Copy {}

// The output section number (1-based) of input symbol `k`'s section.
const fn out_sect(l: &L, k: u32) u8 {
    let y = l.syms[k as usize];
    let s = l.secs[part(l, l.files[y.file as usize].sec0 + y.sect as u32 - 1, y.value) as usize];
    return (s.out + 1) as u8;
}

// Whether input symbol `k` is defined in a section the image keeps.
const fn kept(l: &L, k: u32) bool {
    let y = l.syms[k as usize];
    if (y.ty & N_TYPE) != N_SECT {
        return (y.ty & N_TYPE) == N_ABS;
    }
    return l.secs[part(l, l.files[y.file as usize].sec0 + y.sect as u32 - 1, y.value) as usize].out != NONE;
}

// The compile unit's directory and name in the DWARF of file `f` (`DW_AT_comp_dir`, `DW_AT_name`, as
// inline strings or `.debug_str` offsets); empty when not found.
const fn cu_names<'a>(l: &L, b: Slice<'a, u8>, f: IFile, dir: &mut str<'a>, name: &mut str<'a>) {
    let mut info = NONE;
    let mut abbrev = NONE;
    let mut strs = NONE;
    for s in f.sec0..f.sec0 + f.nsec {
        let sect = l.sn.spell(l.secs[s as usize].sect);
        if sect == "__debug_info" {
            info = s;
        } else if sect == "__debug_abbrev" {
            abbrev = s;
        } else if sect == "__debug_str" {
            strs = s;
        }
    }
    if info == NONE || abbrev == NONE {
        return;
    }
    let si = l.secs[info as usize];
    let sa = l.secs[abbrev as usize];
    let ib = b[si.off..si.off + si.size as usize];
    let ab = b[sa.off..sa.off + sa.size as usize];
    if ib.len() < 11 || lu::r16(ib, 4) > 4 {
        return;
    }
    let mut p: usize = 11;
    let code = lu::read_uleb(ib, &mut p);
    // The abbreviation: its code, tag, children flag, then (attribute, form) pairs.
    let mut q: usize = lu::r32(ib, 6) as usize;
    let mut found = false;
    while q < ab.len() && !found {
        let c = lu::read_uleb(ab, &mut q);
        if c == 0 {
            return;
        }
        let _tag = lu::read_uleb(ab, &mut q);
        q += 1;
        if c == code {
            found = true;
        } else {
            // Skip its attribute pairs.
            loop {
                let at = lu::read_uleb(ab, &mut q);
                let fo = lu::read_uleb(ab, &mut q);
                if at == 0 && fo == 0 || q >= ab.len() {
                    break;
                }
            }
        }
    }
    if !found {
        return;
    }
    // Each step reads one attribute; the pair (0, 0) ends them.
    while q < ab.len() && p < ib.len() {
        let at = lu::read_uleb(ab, &mut q);
        let fo = lu::read_uleb(ab, &mut q);
        if at == 0 && fo == 0 {
            return;
        }
        let mut v = "";
        let mut is_str = false;
        if fo == 0x08 {
            v = lu::cstr(ib, p);
            p += v.len() + 1;
            is_str = true;
        } else if fo == 0x0E {
            let o = lu::r32(ib, p) as usize;
            p += 4;
            if strs != NONE {
                let ss = l.secs[strs as usize];
                v = lu::cstr(b[ss.off..ss.off + ss.size as usize], o);
                is_str = true;
            }
        } else if fo == 0x01 || fo == 0x07 {
            p += 8;
        } else if fo == 0x0B || fo == 0x0C {
            p += 1;
        } else if fo == 0x05 {
            p += 2;
        } else if fo == 0x06 || fo == 0x17 || fo == 0x10 {
            p += 4;
        } else if fo == 0x0F || fo == 0x0D {
            let _ = lu::read_uleb(ib, &mut p);
        } else if fo != 0x19 {
            return;
        }
        if is_str && at == 0x03 {
            *name = v;
        } else if is_str && at == 0x1B {
            *dir = v;
        }
    }
}

// Build `__LINKEDIT`, write the header and load commands, then the UUID and the signature.
// The oldest macOS an image runs on, as a Mach-O version word: 12.0.
const MIN_OS: u32 = 0x000C0000;

// The version of the SDK whose libraries link `o` reads, for LC_BUILD_VERSION: its `SDKSettings.json`
// names it; MIN_OS when the SDK has no such file. The system's libraries behave as that version asks
// (macOS picks its newer allocator for an image linked with a recent SDK), so the image names the SDK
// it was linked with, as `ld` does, not the oldest system it runs on.
fn sdk_version(o: &Opts) u32 {
    let data = lu::read(format("{}/SDKSettings.json", o.sdk.as_str()).as_str());
    if data.is_none() {
        return MIN_OS;
    }
    let v = lu::sdk_settings_version(data.unwrap().as_slice());
    return ast::pick(v == 0, MIN_OS, v);
}

fn finish(l: &mut L, o: &Opts, b: []u8, img: &mut Vector<u8>) {
    let fixups = chained_fixups(l, img);
    // The symbol table: the debug map and the local symbols, the exported ones, the imports.
    let mut st = Vector::<u8>::new();
    st.push(b' ');
    st.push(0);
    let mut locs = Vector::<OSym>::new();
    let mut exts = Vector::<OSym>::new();
    let mut unds = Vector::<OSym>::new();
    if !o.strip {
        for fi in 0..l.files.len() {
            let f = l.files[fi];
            if f.debug {
                debug_map(l, b, f, &mut st, &mut locs);
            }
        }
        for k in 0..l.syms.len() {
            let y = l.syms[k];
            if (y.ty & N_STAB) != 0 || (y.ty & N_TYPE) != N_SECT || !kept(l, k as u32) {
                continue;
            }
            let s = l.names.spell(y.name);
            // A global the export list leaves out is private to the image, as `N_PEXT` makes one.
            let private = (y.ty & N_PEXT) != 0 || !lu::listed(&o.exports, s);
            if (y.ty & N_EXT) != 0 && !private {
                continue;
            }
            if s.len() == 0 || s.starts_with("L") || s.starts_with("l") {
                continue;
            }
            locs.push(
                OSym {
                    name: ob::put_str(&mut st, s),
                    ty: N_SECT | ast::pick((y.ty & N_EXT) != 0 && private, N_PEXT, 0),
                    sect: out_sect(l, k as u32),
                    desc: 0,
                    value: sym_addr(l, k as u32),
                },
            );
        }
    }
    // Exported names, sorted for the trie: a stripped executable's header alone, as `strip` leaves it.
    // `___dso_handle` stays private to the image, as ld64 keeps it.
    let mut enames = Vector::<u32>::new();
    let mut eflags = Vector::<u64>::new();
    let mut eaddrs = Vector::<u64>::new();
    let mut keyed = Vector::<u32>::new();
    let all = !o.strip || o.kind != K_EXE;
    for g in 0..l.gs.len() {
        let gy = l.gs[g];
        let exported = all && (gy.kind == G_COMMON || gy.kind == G_DEF && (l.syms[gy.sym as usize].ty & N_PEXT) == 0 && kept(
            l,
            gy.sym,
        )) && lu::listed(&o.exports, l.names.spell(gy.name)) || gy.kind == G_HEADER && l.names.spell(gy.name) != "___dso_handle";
        if exported {
            keyed.push(g as u32);
        }
    }
    let nm = &l.names;
    let gs = &l.gs;
    keyed.sort_stable_in_place_by(
        |x: &u32, y: &u32| {
            let ys = nm.spell(gs[(*y) as usize].name);
            return nm.spell(gs[(*x) as usize].name).cmp(&ys);
        },
    );
    for i in 0..keyed.len() {
        let g = keyed[i];
        let gy = l.gs[g as usize];
        let a = g_addr(l, g);
        let abs = gy.kind == G_DEF && (l.syms[gy.sym as usize].ty & N_TYPE) == N_ABS;
        let (sect, desc) = if gy.kind == G_HEADER {
            (1u8, 0x10u16)
        } else if abs {
            (0u8, 0u16)
        } else if gy.kind == G_COMMON {
            ((l.o_common + 1) as u8, 0u16)
        } else {
            (out_sect(l, gy.sym), ast::pick(gy.weak, N_WEAK_DEF, 0u16))
        };
        let ty = if abs {
            N_ABS | N_EXT
        } else {
            N_SECT | N_EXT
        };
        exts.push(OSym { name: ob::put_str(&mut st, l.names.spell(gy.name)), ty: ty, sect: sect, desc: desc, value: a });
        enames.push(gy.name);
        eflags.push(ast::pick(gy.tlv, 1u64, 0u64) | ast::pick(gy.weak, 4u64, 0u64));
        eaddrs.push(a - l.base);
    }
    let mut undix = Vector::<u32>::new(); // per `gs` index: its symbol table index (imports only)
    undix.resize_default(l.gs.len());
    for g in 0..l.gs.len() {
        let gy = l.gs[g];
        if gy.kind == G_DYLIB {
            undix[g] = (locs.len() + exts.len() + unds.len()) as u32;
            unds.push(
                OSym {
                    name: ob::put_str(&mut st, l.names.spell(gy.name)),
                    ty: N_EXT,
                    sect: 0,
                    desc: (gy.lib << 8) as u16,
                    value: 0,
                },
            );
        }
    }
    let trie = exports_trie(l, &enames, &eflags, &eaddrs);
    // Function starts: every function symbol's address, ascending.
    let mut starts = Vector::<u64>::new();
    for k in 0..l.syms.len() {
        let y = l.syms[k];
        if (y.ty & N_STAB) != 0 || (y.ty & N_TYPE) != N_SECT || !kept(l, k as u32) {
            continue;
        }
        let sc = l.secs[part(l, l.files[y.file as usize].sec0 + y.sect as u32 - 1, y.value) as usize];
        if code(sc) {
            starts.push(sym_addr(l, k as u32));
        }
    }
    starts.sort();
    let mut fstarts = Vector::<u8>::new();
    let text0 = l.segs[ast::pick(l.kind == K_EXE, 1usize, 0usize)].addr;
    let mut prev = text0;
    for i in 0..starts.len() {
        if i != 0 && starts[i] == starts[i - 1] {
            continue;
        }
        ob::uleb(&mut fstarts, starts[i] - prev);
        prev = starts[i];
    }
    fstarts.push(0);
    while fstarts.len() % 8 != 0 {
        fstarts.push(0);
    }
    // The indirect symbols: one per stub, then one per GOT slot.
    let mut ind = Vector::<u8>::new();
    for i in 0..l.stubs.len() {
        ob::w32(&mut ind, undix[l.stubs[i] as usize]);
    }
    for i in 0..l.got.len() {
        let g = l.got[i];
        ob::w32(
            &mut ind,
            if l.gs[g as usize].kind == G_DYLIB {
                undix[g as usize]
            } else {
                0x80000000u32
            },
        );
    }
    while st.len() % 8 != 0 {
        st.push(0);
    }
    // __LINKEDIT: fixups, trie, function starts, symbols, indirect symbols, strings, then the signature.
    let le = l.segs.len() - 1;
    let le_off = l.segs[le].off;
    let fix_off = le_off;
    let trie_off = fix_off + fixups.len() as u64;
    let fs_off = trie_off + trie.len() as u64;
    let sym_off = fs_off + fstarts.len() as u64;
    let nsyms = locs.len() + exts.len() + unds.len();
    let ind_off = sym_off + 16 * nsyms as u64;
    let str_off = lu::align_up(ind_off + ind.len() as u64, 8);
    let sig_off = lu::align_up(str_off + st.len() as u64, 16);
    let ident = lu::basename(&o.out);
    let npages = (sig_off + 4095) / 4096;
    let sig_size = 20 + 88 + ident.len() as u64 + 1 + 32 * npages;
    let le_size = sig_off + sig_size - le_off;
    img.extend_from_slice(&fixups);
    img.extend_from_slice(&trie);
    img.extend_from_slice(&fstarts);
    let mut tab = Vector::<u8>::with_capacity(16 * nsyms);
    for grp in 0..3 {
        let v = if grp == 0 {
            &locs
        } else if grp == 1 {
            &exts
        } else {
            &unds
        };
        for i in 0..v.len() {
            let e = v[i];
            ob::w32(&mut tab, e.name);
            tab.push(e.ty);
            tab.push(e.sect);
            ob::w16(&mut tab, e.desc);
            ob::w64(&mut tab, e.value);
        }
    }
    img.extend_from_slice(&tab);
    img.extend_from_slice(&ind);
    while img.len() as u64 < str_off {
        img.push(0);
    }
    img.extend_from_slice(&st);
    while img.len() as u64 < sig_off {
        img.push(0);
    }
    let lsg = l.segs.index_mut(le);
    lsg.filesize = le_size;
    lsg.vmsize = lu::align_up(le_size, PAGE);
    // The header and load commands.
    let mut h = Vector::<u8>::new();
    let ncmds_at: usize = 16;
    ob::w32(&mut h, MH_MAGIC_64);
    ob::w32(&mut h, CPU_ARM64);
    ob::w32(&mut h, 0);
    ob::w32(&mut h, ast::pick(l.kind == K_EXE, MH_EXECUTE, MH_DYLIB));
    ob::w32(&mut h, 0);
    ob::w32(&mut h, 0);
    let mut flags = MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL;
    if l.kind == K_EXE {
        flags |= MH_PIE;
    } else {
        flags |= MH_NO_REEXPORTED_DYLIBS;
    }
    if l.tlv {
        flags |= MH_HAS_TLV_DESCRIPTORS;
    }
    ob::w32(&mut h, flags);
    ob::w32(&mut h, 0);
    let mut ncmds: u32 = 0;
    for k in 0..l.segs.len() {
        let sg = &l.segs[k];
        ob::w32(&mut h, LC_SEGMENT_64);
        ob::w32(&mut h, 72 + 80 * sg.n);
        ob::put_padded(&mut h, &sg.name, 16);
        ob::w64(&mut h, sg.addr);
        ob::w64(&mut h, sg.vmsize);
        ob::w64(&mut h, sg.off);
        ob::w64(&mut h, sg.filesize);
        ob::w32(&mut h, ast::pick(sg.name.as_str() == "__PAGEZERO", 0u32, sg.prot));
        ob::w32(&mut h, sg.prot);
        ob::w32(&mut h, sg.n);
        ob::w32(&mut h, sg.flags);
        for q in sg.first..sg.first + sg.n {
            let os = &l.osecs[q as usize];
            ob::put_padded(&mut h, l.sn.spell(os.sect), 16);
            ob::put_padded(&mut h, l.sn.spell(os.segname), 16);
            ob::w64(&mut h, os.addr);
            ob::w64(&mut h, os.size);
            ob::w32(&mut h, os.off as u32);
            ob::w32(&mut h, os.align);
            ob::w32(&mut h, 0);
            ob::w32(&mut h, 0);
            ob::w32(&mut h, os.flags);
            let (r1, r2) = if q == l.o_stubs {
                (0u32, 12u32)
            } else if q == l.o_got {
                (l.stubs.len() as u32, 0u32)
            } else {
                (0u32, 0u32)
            };
            ob::w32(&mut h, r1);
            ob::w32(&mut h, r2);
            ob::w32(&mut h, 0);
        }
        ncmds += 1;
    }
    linkedit_cmd(&mut h, LC_DYLD_CHAINED_FIXUPS, fix_off, fixups.len() as u64);
    linkedit_cmd(&mut h, LC_DYLD_EXPORTS_TRIE, trie_off, trie.len() as u64);
    ob::w32(&mut h, LC_SYMTAB);
    ob::w32(&mut h, 24);
    ob::w32(&mut h, sym_off as u32);
    ob::w32(&mut h, nsyms as u32);
    ob::w32(&mut h, str_off as u32);
    ob::w32(&mut h, st.len() as u32);
    ob::w32(&mut h, LC_DYSYMTAB);
    ob::w32(&mut h, 80);
    ob::w32(&mut h, 0);
    ob::w32(&mut h, locs.len() as u32);
    ob::w32(&mut h, locs.len() as u32);
    ob::w32(&mut h, exts.len() as u32);
    ob::w32(&mut h, (locs.len() + exts.len()) as u32);
    ob::w32(&mut h, unds.len() as u32);
    for _ in 0..6 {
        ob::w32(&mut h, 0);
    }
    ob::w32(&mut h, ind_off as u32);
    ob::w32(&mut h, (ind.len() / 4) as u32);
    for _ in 0..4 {
        ob::w32(&mut h, 0);
    }
    ncmds += 4;
    if l.kind == K_EXE {
        ob::w32(&mut h, LC_LOAD_DYLINKER);
        ob::w32(&mut h, 32);
        ob::w32(&mut h, 12);
        put_padded(&mut h, "/usr/lib/dyld", 20);
    } else {
        dylib_cmd(&mut h, LC_ID_DYLIB, &l.install, 0x10000, 0x10000);
    }
    ncmds += 1;
    let uuid_at = h.len() + 8;
    ob::w32(&mut h, LC_UUID);
    ob::w32(&mut h, 24);
    h.resize_default(h.len() + 16);
    ob::w32(&mut h, LC_BUILD_VERSION);
    ob::w32(&mut h, 24);
    ob::w32(&mut h, 1);
    ob::w32(&mut h, MIN_OS);
    ob::w32(&mut h, sdk_version(o));
    ob::w32(&mut h, 0);
    ncmds += 2;
    if l.kind == K_EXE {
        let main = l.names.find("_main");
        let mut entry: u64 = 0;
        if main >= 0 && main as usize < l.glob.len() && l.glob[main as usize] != 0 {
            entry = file_off(l, g_addr(l, l.glob[main as usize] - 1) - l.base);
        }
        ob::w32(&mut h, LC_MAIN);
        ob::w32(&mut h, 24);
        ob::w64(&mut h, entry);
        ob::w64(&mut h, 0);
        ncmds += 1;
    }
    for i in 0..l.libs.len() {
        dylib_cmd(&mut h, LC_LOAD_DYLIB, &l.libs[i].install, l.libs[i].cur, l.libs[i].compat);
        ncmds += 1;
    }
    linkedit_cmd(&mut h, LC_FUNCTION_STARTS, fs_off, fstarts.len() as u64);
    linkedit_cmd(&mut h, LC_CODE_SIGNATURE, sig_off, sig_size);
    ncmds += 2;
    let sizeofcmds = (h.len() - 32) as u32;
    assert(sizeofcmds as u64 == cmds_size(l), "macho: the load commands' size");
    lu::p32(&mut h, ncmds_at, ncmds);
    lu::p32(&mut h, ncmds_at + 4, sizeofcmds);
    for i in 0..h.len() {
        img[i] = h[i];
    }
    sign(l, img, ident, sig_off, uuid_at, o.jobs);
}

// The SHA-256 of each 4 KiB page of `img` below `end` into `out`: in this thread for one job, else in
// parallel.
fn page_hashes(img: &Vector<u8>, end: usize, jobs: u32, out: &mut Vector<u8>) {
    out.resize_default(32 * ((end + 4095) / 4096));
    if jobs == 1 {
        let mut dg = [0u8; 32];
        for pg in 0..out.len() / 32 {
            let a = 4096 * pg;
            sha::digest(img.index_range(a..(a + 4096).min(end)), &mut dg);
            for i in 0..32usize {
                out[32 * pg + i] = unsafe dg[i];
            }
        }
        return;
    }
    let base = out.as_ptr() as usize;
    // 64 pages (256 KiB of input) per task.
    parallel::chunks_mut(
        out[0..out.len()],
        32 * 64,
        |c: []mut u8| {
            let pg0 = (c.as_ptr() as usize - base) / 32;
            let mut dg = [0u8; 32];
            for k in 0..c.len() / 32 {
                let a = 4096 * (pg0 + k);
                sha::digest(img.index_range(a..(a + 4096).min(end)), &mut dg);
                for i in 0..32usize {
                    c[32 * k + i] = unsafe dg[i];
                }
            }
        },
    );
}

// The debug map of file `f`: its source and object names, then each of its functions' address and size.
fn debug_map(l: &L, b: []u8, f: IFile, st: &mut Vector<u8>, locs: &mut Vector<OSym>) {
    let mut dir: str = "";
    let mut name: str = "";
    cu_names(l, b, f, &mut dir, &mut name);
    if name.len() == 0 {
        name = lu::basename(&l.paths[f.path as usize]);
    }
    let mut d = String::from_str(dir);
    if d.len() != 0 && !d.as_str().ends_with("/") {
        d.push_byte(b'/');
    }
    locs.push(OSym { name: ob::put_str(st, &d), ty: N_SO, sect: 0, desc: 0, value: 0 });
    locs.push(OSym { name: ob::put_str(st, name), ty: N_SO, sect: 0, desc: 0, value: 0 });
    locs.push(OSym { name: ob::put_str(st, &l.paths[f.path as usize]), ty: N_OSO, sect: 0, desc: 1, value: 0 });
    // The functions sorted by address; each one's size reaches the next one or its section's end. A folded
    // function has none: its copy's debug information describes the code (as LLD's default).
    let mut fk = Vector::<u64>::new();
    for k in f.sym0..f.sym0 + f.nsym {
        let y = l.syms[k as usize];
        if (y.ty & N_STAB) != 0 || (y.ty & N_TYPE) != N_SECT || !kept(l, k) {
            continue;
        }
        let sc = l.secs[part(l, f.sec0 + y.sect as u32 - 1, y.value) as usize];
        if code(sc) && sc.fold == NONE {
            fk.push(sym_addr(l, k) << 24 | (k - f.sym0) as u64);
        }
    }
    fk.sort();
    for i in 0..fk.len() {
        let k = f.sym0 + (fk[i] & 0xFFFFFF) as u32;
        let a = fk[i] >> 24;
        let y = l.syms[k as usize];
        let sc = l.secs[part(l, f.sec0 + y.sect as u32 - 1, y.value) as usize];
        let send = l.osecs[sc.out as usize].addr + sc.at + sc.size;
        let mut e = send;
        if i + 1 < fk.len() && fk[i + 1] >> 24 < send {
            e = fk[i + 1] >> 24;
        }
        if e == a {
            continue;
        }
        let sect = out_sect(l, k);
        locs.push(OSym { name: 1, ty: N_BNSYM, sect: sect, desc: 0, value: a });
        locs.push(OSym { name: ob::put_str(st, l.names.spell(y.name)), ty: N_FUN, sect: sect, desc: 0, value: a });
        locs.push(OSym { name: 1, ty: N_FUN, sect: 0, desc: 0, value: e - a });
        locs.push(OSym { name: 1, ty: N_ENSYM, sect: sect, desc: 0, value: e - a });
    }
    locs.push(OSym { name: 1, ty: N_SO, sect: 1, desc: 0, value: 0 });
}

fn put_padded(h: &mut Vector<u8>, s: str, n: usize) {
    for i in 0..n {
        h.push(
            if i < s.len() {
                s.byte_at(i)
            } else {
                0u8
            },
        );
    }
}

fn linkedit_cmd(h: &mut Vector<u8>, cmd: u32, off: u64, size: u64) {
    ob::w32(h, cmd);
    ob::w32(h, 16);
    ob::w32(h, off as u32);
    ob::w32(h, size as u32);
}

fn dylib_cmd(h: &mut Vector<u8>, cmd: u32, name: str, cur: u32, compat: u32) {
    let size = lu::align_up(24 + name.len() as u64 + 1, 8) as u32;
    ob::w32(h, cmd);
    ob::w32(h, size);
    ob::w32(h, 24);
    ob::w32(h, 2);
    ob::w32(h, cur);
    ob::w32(h, compat);
    put_padded(h, name, (size - 24) as usize);
}

// The ad-hoc linker signature at `sig_off`: one code directory hashing each 4 KiB page before it.
// The UUID (at `uuid_at`, zero until now) is a hash of the page hashes, so the image is hashed once:
// then the page that holds it is hashed again.
fn sign(l: &L, img: &mut Vector<u8>, ident: str, sig_off: u64, uuid_at: usize, jobs: u32) {
    let npages = (sig_off + 4095) / 4096;
    let id_off: u32 = 88;
    let hash_off = id_off + ident.len() as u32 + 1;
    let cd_len = hash_off + 32 * npages as u32;
    let mut s = Vector::<u8>::new();
    ob::w32be(&mut s, 0xFADE0CC0);
    ob::w32be(&mut s, 20 + cd_len);
    ob::w32be(&mut s, 1);
    ob::w32be(&mut s, 0);
    ob::w32be(&mut s, 20);
    ob::w32be(&mut s, 0xFADE0C02);
    ob::w32be(&mut s, cd_len);
    ob::w32be(&mut s, 0x20400);
    ob::w32be(&mut s, 0x20002); // ad-hoc, linker-signed
    ob::w32be(&mut s, hash_off);
    ob::w32be(&mut s, id_off);
    ob::w32be(&mut s, 0);
    ob::w32be(&mut s, npages as u32);
    ob::w32be(&mut s, sig_off as u32);
    s.push(32);
    s.push(2); // SHA-256
    s.push(0);
    s.push(12); // 4 KiB pages
    ob::w32be(&mut s, 0);
    ob::w32be(&mut s, 0);
    ob::w32be(&mut s, 0);
    ob::w32be(&mut s, 0);
    bw64(&mut s, 0);
    // The executable segment: __TEXT.
    let text = &l.segs[ast::pick(l.kind == K_EXE, 1usize, 0usize)];
    bw64(&mut s, text.off);
    bw64(&mut s, text.filesize);
    bw64(&mut s, ast::pick(l.kind == K_EXE, 1u64, 0u64));
    for i in 0..ident.len() {
        s.push(ident.byte_at(i));
    }
    s.push(0);
    let end = sig_off as usize;
    let mut hashes = Vector::<u8>::new();
    page_hashes(img, end, jobs, &mut hashes);
    let mut dg = [0u8; 32];
    sha::digest(&hashes, &mut dg);
    for i in 0..16usize {
        img[uuid_at + i] = unsafe dg[i];
    }
    img[uuid_at + 6] = img[uuid_at + 6] & 0x0F | 0x40;
    img[uuid_at + 8] = img[uuid_at + 8] & 0x3F | 0x80;
    let pg = uuid_at / 4096;
    for q in pg..(uuid_at + 15) / 4096 + 1 {
        sha::digest(img.index_range(4096 * q..(4096 * q + 4096).min(end)), &mut dg);
        for i in 0..32usize {
            hashes[32 * q + i] = unsafe dg[i];
        }
    }
    s.extend_from_slice(&hashes);
    img.extend_from_slice(&s);
}
