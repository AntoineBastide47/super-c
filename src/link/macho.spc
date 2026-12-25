// The Mach-O arm64 linker: objects plus the SDK's libraries (`.tbd` stubs or Mach-O dylibs) into a
// position-independent executable or a dylib for macOS 12 or later. Imports bind through chained fixups
// (`DYLD_CHAINED_PTR_64_OFFSET`, no lazy binding): a call to an imported function goes through a stub
// that loads its `__got` slot. The image carries `__unwind_info` from the objects' compact unwind
// entries, the symbol table with a debug map for each object with DWARF (as `dsymutil` and lldb read
// it), the exports trie, the function starts and an ad-hoc linker signature, which arm64 macOS needs to
// run the code. Output is a function of the inputs alone: no timestamps.
import link::util as lu;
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

const PAGE: u64 = 0x4000;
const EXE_BASE: u64 = 0x100000000;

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
const DYLD_CHAINED_IMPORT_ADDEND64: u32 = 3;
const UNWIND_ARM64_MODE_DWARF: u32 = 0x03000000;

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
    pub(package) split_rel: bool,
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
    pub(package) used: bool,
}

extend GSym as lu::LinkGlobal {
    fn blank(id: u32) GSym {
        return GSym {
            name: id,
            kind: lu::G_UNDEF,
            sym: lu::NONE,
            lib: 0,
            size: 0,
            align: 0,
            at: 0,
            got: lu::NONE,
            stub: lu::NONE,
            imp: lu::NONE,
            tlv: false,
            weak: false,
            used: false,
        };
    }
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
    pub(package) st: lu::SymTab<GSym>,
    pub(package) sn: nm::Names, // segment and section names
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
    pub(package) split_rels: Vector<u8>, // relocations written by `split_sections`, separate from `blob` so `blob` never doubles
    pub(package) err: String,
}

@always_inline
const fn rel_r32(l: &L, b: []u8, sc: ISec, off: usize) u32 {
    if sc.split_rel {
        return lu::r32(&l.split_rels, off);
    }
    return lu::r32(b, off);
}

/// Link `o`. False with the reason in `err` when it fails.
pub(package) fn link(o: &Opts, err: &mut String) bool {
    let mut l = L {
        kind: o.kind,
        install: o.install.clone(),
        base: ast::pick(o.kind == K_EXE, EXE_BASE, 0u64),
        st: lu::SymTab::<GSym>::new(),
        sn: nm::Names::with_capacity(1 << 10, 1 << 6),
        o_stubs: lu::NONE,
        o_got: lu::NONE,
        o_unwind: lu::NONE,
        o_common: lu::NONE,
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
    if !ar::load_inputs(l, &mut ars, nat::OBJ_MACHO, &o.objs, o.mem, blob, parse_object) {
        return false;
    }
    // Each `-l` library's kind and file (`find_lib`), found once.
    let mut kinds = Vector::<u8>::with_capacity(o.libs.len());
    let mut found = Vector::<String>::with_capacity(o.libs.len());
    for i in 0..o.libs.len() {
        let mut path = String::new();
        let kind = find_lib(o, &o.libs[i], &mut path);
        if kind == lu::LIB_ARCHIVE && !ars.add(nat::OBJ_MACHO, &path, &mut l.err) {
            return false;
        }
        kinds.push(kind);
        found.push(path);
    }
    // An executable exports its header, as ld64 defines it.
    if o.kind == K_EXE {
        let _ = l.st.intern("__mh_execute_header");
    }
    if !resolve_objects(l, 0) || !ar::take_members(l, &mut ars, blob) {
        return false;
    }
    if o.dead_strip {
        split_sections(l, blob.as_slice());
    }
    let b = blob.as_slice();
    if !load_libraries(l, o, &kinds, &found) || !finish_symbols(l) {
        return false;
    }
    if o.dead_strip {
        mark_live(l, b, &o.exports, o.fold, o.jobs);
    }
    if !scan_relocations(l, b) || !layout(l, b) {
        return false;
    }
    let le_off = l.segs[l.segs.len() - 1].off as usize;
    let mut img = Vector::<u8>::with_capacity(le_off + le_off / 4 + 65536);
    img.resize_default(le_off);
    if !apply_relocations(l, b, &mut img, o.jobs) || !write_synthetic(l, &mut img) {
        return false;
    }
    finish(l, o, b, &mut img);
    return lu::write_out(&o.out, &img, &mut l.err);
}

extend L as ar::Members {
    fn globals(self: &Self) usize {
        return self.st.gs.len();
    }

    fn wanted(self: &Self, g: usize) bool {
        return self.st.gs[g].kind == lu::G_UNDEF;
    }

    fn global_name(self: &Self, g: usize) str {
        return self.st.spell(self.st.gs[g].name);
    }

    fn enter_member(self: &mut Self, name: str, at: usize, blob: &mut Vector<u8>) bool {
        let s0 = self.syms.len();
        return parse_object(self, name, at, blob) && resolve_objects(self, s0);
    }

    fn err_mut(self: &mut Self) &mut String {
        return &mut self.err;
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
                        out: lu::NONE,
                        at: 0,
                        p0: lu::NONE,
                        pn: 0,
                        live: true,
                        split_rel: false,
                        fold: lu::NONE,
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
                        name: l.st.names.intern(lu::cstr(strs, lu::r32(b, e) as usize)),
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

// Enter the external symbols from `from` on into the global table: a definition, a tentative one (the
// largest size wins) or a reference. Two strong definitions of a name are an error.
fn resolve_objects(l: &mut L, from: usize) bool {
    for k in from..l.syms.len() {
        let y = l.syms[k];
        if (y.ty & N_STAB) != 0 || (y.ty & N_EXT) == 0 {
            continue;
        }
        let g = l.st.get(y.name);
        let mut gy = l.st.gs[g as usize];
        let t = y.ty & N_TYPE;
        if t == N_SECT || t == N_ABS {
            let weak = (y.desc & N_WEAK_DEF) != 0;
            let r = lu::check_def(gy.kind, weak, gy.weak);
            if r == lu::DEF_SKIP {
                continue;
            }
            if r == lu::DEF_DUP {
                let pf = l.syms[gy.sym as usize].file as usize;
                return lu::dup_err(
                    &mut l.err,
                    l.st.spell(y.name),
                    &l.paths[l.files[pf].path as usize],
                    &l.paths[l.files[y.file as usize].path as usize],
                );
            }
            gy.kind = lu::G_DEF;
            gy.sym = k as u32;
            gy.weak = weak;
            gy.tlv = t == N_SECT && sec_type(l, y.file, y.sect) == S_THREAD_LOCAL_VARIABLES;
        } else if y.value != 0 && gy.kind != lu::G_DEF {
            gy.kind = lu::G_COMMON;
            gy.size = gy.size.max(y.value);
            gy.align = gy.align.max((y.desc >> 8 & 0xF) as u8);
        }
        l.st.gs[g as usize] = gy;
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
        if kinds[i] == lu::LIB_ARCHIVE {
            continue; // `take_members` read it
        }
        if kinds[i] != lu::LIB_SHARED {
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

/// Library `-l<name>` of link `o`, as ld64 searches: each directory of `dirs`, then the SDK's
/// `usr/lib`, for `lib<name>.tbd`, `.dylib`, then `.a`; its path into `path`.
pub(package) fn find_lib(o: &Opts, name: str, path: &mut String) u8 {
    let exts: [str; 3] = [".tbd", ".dylib", ".a"];
    for d in 0..o.dirs.len() + 1 {
        let dir = if d < o.dirs.len() {
            o.dirs[d].clone()
        } else {
            format("{}/usr/lib", o.sdk.as_str())
        };
        for k in 0..3usize {
            let c = format("{}/lib{}{}", dir.as_str(), name, exts[k]);
            if lu::is_file(&c) {
                path.clear();
                path.push_string(&c);
                return ast::pick(k == 2, lu::LIB_ARCHIVE, lu::LIB_SHARED);
            }
        }
    }
    return lu::LIB_NONE;
}

// Load the library in file `path` (a stub or a dylib): it gets the next ordinal unless an earlier
// library has its install name.
fn load_file(l: &mut L, o: &Opts, path: str) bool {
    let data = lu::read_err(path, &mut l.err);
    if data.is_none() {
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
        if ord == lu::NONE {
            return true;
        }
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
                    push_doc(l, b, &docs[k], ord, &mut todo);
                }
            }
            if !hit && !reexport_file(l, o, &name, ord, &mut todo) {
                return false;
            }
            done.push(name);
        }
        return true;
    }
    return load_dylib(l, o, b, path, lu::NONE);
}

// The ordinal of the library with install name `install`, added when new; NONE when an earlier
// library has it (its symbols bound already).
fn ordinal(l: &mut L, install: str, cur: u32, compat: u32) u32 {
    for i in 0..l.libs.len() {
        if l.libs[i].install.as_str() == install {
            return lu::NONE;
        }
    }
    l.libs.push(Lib { install: String::from_str(install), cur: cur, compat: compat });
    return l.libs.len() as u32;
}

// Bind every undefined global document `d` of stub `b` exports to library `ord` and queue its re-exports.
fn push_doc(l: &mut L, b: []u8, d: &tbd::Doc, ord: u32, todo: &mut Vector<String>) {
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
    for r in 0..d.reexports.len() {
        todo.push(String::from_str(tbd::span(b, d.reexports[r])));
    }
}

fn bind_export(l: &mut L, s: str, ord: u32) {
    let g = l.st.find(s);
    if g != lu::NONE && l.st.gs[g as usize].kind == lu::G_UNDEF {
        let y = l.st.gs.index_mut(g as usize);
        y.kind = lu::G_IMPORT;
        y.lib = ord;
    }
}

// A re-exported library `install` of library `ord` whose stub is its own file in the SDK: its exports,
// and its own re-exports onto `todo`.
fn reexport_file(l: &mut L, o: &Opts, install: str, ord: u32, todo: &mut Vector<String>) bool {
    let stem = ast::pick(install.ends_with(".dylib"), install.slice(0, install.len().saturating_sub(6)), install);
    let path = format("{}{}.tbd", o.sdk.as_str(), stem);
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
    push_doc(l, b, &docs[0], ord, todo);
    return true;
}

// A Mach-O dylib (or the arm64 slice of a universal one) at `path`: library `ord` (NONE: a new ordinal
// from its install name), its exports trie, and the libraries it re-exports.
fn load_dylib(l: &mut L, o: &Opts, d: []u8, path: str, ord0: u32) bool {
    let (ok_fat, at, _) = lu::fat_arm64(d);
    if !ok_fat {
        l.err.format_into("'{}' has no arm64 slice", path);
        return false;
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
        if cmd == LC_ID_DYLIB && ord == lu::NONE {
            let name = lu::cstr(d, c + lu::r32(d, c + 8) as usize);
            ord = ordinal(l, name, lu::r32(d, c + 16), lu::r32(d, c + 20));
            if ord == lu::NONE {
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
    if ord == lu::NONE {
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
    for g in 0..l.st.gs.len() {
        let gy = l.st.gs[g];
        if gy.kind != lu::G_UNDEF {
            continue;
        }
        let s = l.st.spell(gy.name);
        if s == "__mh_execute_header" || s == "__mh_dylib_header" || s == "___dso_handle" {
            l.st.gs.index_mut(g).kind = lu::G_SYNTH;
            continue;
        }
        if s.starts_with("___sc_zst_") {
            let a = s.slice(10, s.len()).parse_u64().unwrap_or(0);
            if a != 0 && (a & a - 1) == 0 {
                let y = l.st.gs.index_mut(g);
                y.kind = lu::G_COMMON;
                y.size = 1;
                y.align = a.trailing_zeros() as u8;
                continue;
            }
        }
        miss.add(s);
    }
    return miss.report(&mut l.err);
}

// ---- relocations: what needs a GOT slot, a stub or an import --------------------------------------------

// The global a relocation's symbol `y` refers to, or NONE for a local symbol.
const fn gof(l: &L, y: ISym) u32 {
    if (y.ty & N_EXT) == 0 || (y.ty & N_STAB) != 0 {
        return lu::NONE;
    }
    return l.st.of(y.name);
}

fn need_got(l: &mut L, g: u32) {
    if l.st.gs[g as usize].got == lu::NONE {
        l.st.gs.index_mut(g as usize).got = l.got.len() as u32;
        l.got.push(g);
    }
}

fn scan_relocations(l: &mut L, b: []u8) bool {
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if dropped(l, sc) || !sc.live {
            continue;
        }
        let f = l.files[sc.file as usize];
        for r in 0..sc.nreloc as usize {
            let w1 = rel_r32(l, b, sc, sc.reloff + 8 * r + 4);
            let ty = w1 >> 28;
            if (w1 >> 27 & 1) == 0 || ty == R_ADDEND {
                continue;
            }
            let y = l.syms[(f.sym0 + (w1 & 0xFFFFFF)) as usize];
            let path = l.paths[f.path as usize].as_str();
            let g = gof(l, y);
            if g == lu::NONE {
                if ty == R_GOT_LOAD_PAGE21 || ty == R_GOT_LOAD_PAGEOFF12 || ty == R_POINTER_TO_GOT {
                    l.err.format_into("'{}': a GOT reference to local symbol '{}'", path, l.st.spell(y.name));
                    return false;
                }
                continue;
            }
            let k = l.st.gs[g as usize].kind;
            if ty == R_GOT_LOAD_PAGE21 || ty == R_GOT_LOAD_PAGEOFF12 || ty == R_POINTER_TO_GOT {
                need_got(l, g);
            } else if ty == R_BRANCH26 && k == lu::G_IMPORT {
                if l.st.gs[g as usize].stub == lu::NONE {
                    l.st.gs.index_mut(g as usize).stub = l.stubs.len() as u32;
                    l.stubs.push(g);
                    need_got(l, g);
                }
            } else if (ty == R_TLVP_LOAD_PAGE21 || ty == R_TLVP_LOAD_PAGEOFF12) && k == lu::G_IMPORT {
                l.err.format_into("'{}': thread-local variable '{}' comes from a library", path, l.st.spell(y.name));
                return false;
            } else if (ty == R_PAGE21 || ty == R_PAGEOFF12) && k == lu::G_IMPORT {
                l.err.format_into("'{}': a direct reference to '{}', which a library defines", path, l.st.spell(y.name));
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
    return (lu::bsearch(c.p0 as usize + 1, (c.p0 + c.pn) as usize, |m: usize| l.secs[m].addr <= v) - 1) as u32;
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
fn split_sections(l: &mut L, b: []u8) {
    let mut est_rels: usize = 0;
    for fi in 0..l.files.len() {
        let f = l.files[fi];
        if !f.subs {
            continue;
        }
        for s in f.sec0..f.sec0 + f.nsec {
            let sc = l.secs[s as usize];
            if splittable(l, sc) {
                est_rels += sc.nreloc as usize;
            }
        }
    }
    if est_rels != 0 {
        l.split_rels.reserve_exact(8 * est_rels);
    }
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
                let a = sc.addr + lu::r32(b, sc.reloff + 8 * r) as u64;
                let mut q = lu::NONE;
                if a >= cuts[0] && a < sc.addr + sc.size {
                    let lo = lu::bsearch(1, np, |m: usize| cuts[m] <= a) - 1;
                    q = lo as u32;
                    at[lo + 1] += 1;
                }
                pidx.push(q);
            }
            for i in 0..np {
                at[i + 1] += at[i];
            }
            let rel = l.split_rels.len();
            l.split_rels.resize_default(rel + 8 * at[np] as usize);
            put.truncate(0);
            for i in 0..np {
                put.push(at[i]);
            }
            for r in 0..nrel {
                let q = pidx[r];
                if q == lu::NONE {
                    continue;
                }
                let w0 = lu::r32(b, sc.reloff + 8 * r);
                let w1 = lu::r32(b, sc.reloff + 8 * r + 4);
                let dst = rel + 8 * put[q as usize] as usize;
                lu::p32(&mut l.split_rels, dst, w0 - (cuts[q as usize] - sc.addr) as u32);
                lu::p32(&mut l.split_rels, dst + 4, w1);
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
                pc.split_rel = true;
                l.secs.push(pc);
            }
            let c = l.secs.index_mut(s as usize);
            c.p0 = p0;
            c.pn = cuts.len() as u32;
            c.live = false;
        }
    }
}

const SECTION_REF: u8 = 2;

// The part that defines symbol `k` (or its global's definition), or NONE.
const fn sym_part(l: &L, k: u32) u32 {
    let d = defining(l, k);
    if d == lu::NONE || (l.syms[d as usize].ty & N_TYPE) != N_SECT {
        return lu::NONE;
    }
    let y = l.syms[d as usize];
    return part(l, l.files[y.file as usize].sec0 + y.sect as u32 - 1, y.value);
}

fn reach_part(l: &L, s: u32, gc: &mut lu::Gc) {
    if s != lu::NONE && !dropped(l, l.secs[s as usize]) {
        gc.mark(s);
    }
}

extend L as lu::GcHost {
    fn gc_visit(self: &mut Self, b: []u8, s: u32, gc: &mut lu::Gc) {
        let sc = self.secs[s as usize];
        let f = self.files[sc.file as usize];
        for r in 0..sc.nreloc as usize {
            let w0 = rel_r32(self, b, sc, sc.reloff + 8 * r);
            let w1 = rel_r32(self, b, sc, sc.reloff + 8 * r + 4);
            let ty = w1 >> 28;
            if ty == R_ADDEND {
                continue;
            }
            let num = w1 & 0xFFFFFF;
            if (w1 >> 27 & 1) != 0 {
                let t = sym_part(self, f.sym0 + num);
                reach_part(self, t, gc);
                if ty != R_BRANCH26 {
                    gc.take(t);
                }
            } else if num != 0 && num <= f.nsec {
                let at = sc.off + w0 as usize;
                let v = if (w1 >> 25 & 3) == 3 {
                    lu::r64(b, at)
                } else {
                    lu::r32(b, at) as u64
                };
                let t = part(self, f.sec0 + num - 1, v);
                reach_part(self, t, gc);
                gc.take(t);
                if gc.taken.len() != 0 {
                    gc.taken[s as usize] |= SECTION_REF;
                }
            }
        }
    }

    fn gc_extra(self: &mut Self, _b: []u8, _gc: &mut lu::Gc) bool {
        return false;
    }
}

// Keep only what a root reaches through relocations (`lu::run_gc`), then fold identical functions if `fold`.
fn mark_live(l: &mut L, b: []u8, exports: &Option<Set<String>>, fold: bool, jobs: u32) {
    let mut gc = lu::Gc::new(l.secs.len(), ast::pick(fold, l.secs.len(), 0usize));
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if dropped(l, sc) || sc.pn != 0 {
            continue;
        }
        let t = sc.flags & S_TYPE;
        if t == S_MOD_INIT_FUNC_POINTERS || t == S_MOD_TERM_FUNC_POINTERS || (sc.flags & (S_ATTR_NO_DEAD_STRIP | S_ATTR_LIVE_SUPPORT)) != 0 {
            gc.mark(s as u32);
        }
    }
    for k in 0..l.syms.len() {
        let y = l.syms[k];
        if (y.ty & N_STAB) != 0 || (y.ty & N_TYPE) != N_SECT {
            continue;
        }
        let exported = l.kind != K_EXE && (y.ty & N_EXT) != 0 && (y.ty & N_PEXT) == 0 && lu::listed(
            exports,
            l.st.spell(y.name),
        );
        if exported || (y.desc & N_NO_DEAD_STRIP) != 0 {
            let t = part(l, l.files[y.file as usize].sec0 + y.sect as u32 - 1, y.value);
            reach_part(l, t, &mut gc);
            gc.take(t);
        }
    }
    if l.kind == K_EXE {
        let g = l.st.find("_main");
        if g != lu::NONE && l.st.gs[g as usize].kind == lu::G_DEF {
            let t = sym_part(l, l.st.gs[g as usize].sym);
            reach_part(l, t, &mut gc);
            gc.take(t);
        }
    }
    lu::run_gc(l, b, &mut gc);
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if !dropped(l, sc) && sc.pn == 0 {
            l.secs.index_mut(s).live = gc.live[s];
        }
    }
    if fold {
        fold_code(l, b, jobs, &gc.taken);
    }
}

// ---- identical code folding -----------------------------------------------------------------------------

struct MachoFold<'a> {
    l: &'a mut L,
    rp: &'a mut Vector<u32>,
    rv: &'a mut Vector<u64>,
}

extend<'a> MachoFold<'a> as lu::FoldHost {
    fn fold_rels(self: &mut Self, b: []u8, s: u32, ci: &Vector<u32>, rs: &mut Vector<lu::FoldRel>) {
        let sc = self.l.secs[s as usize];
        let f = self.l.files[sc.file as usize];
        for r in 0..sc.nreloc as usize {
            let w0 = rel_r32(self.l, b, sc, sc.reloff + 8 * r);
            let w1 = rel_r32(self.l, b, sc, sc.reloff + 8 * r + 4);
            let mut fr = lu::FoldRel { off: w0, kind: w1 & 0xFF000000, part: lu::FOLD_NONE, tgt: 0, val: 0 };
            if w1 >> 28 == R_ADDEND {
                fr.kind = w1;
            } else {
                let t = fold_target(self.l, f, w1, 0, self.rp, self.rv);
                if t.0 == lu::NONE {
                    let y = self.l.syms[(f.sym0 + (w1 & 0xFFFFFF)) as usize];
                    let g = gof(self.l, y);
                    if g != lu::NONE {
                        fr.tgt = lu::FOLD_GLOBAL | g as u64;
                    } else {
                        fr.tgt = lu::FOLD_ABS;
                        fr.val = y.value;
                    }
                } else if ci[t.0 as usize] != 0 {
                    fr.part = ci[t.0 as usize] - 1;
                    fr.val = t.1 - self.l.secs[t.0 as usize].addr;
                } else {
                    fr.tgt = lu::FOLD_SECTION | t.0 as u64;
                    fr.val = t.1 - self.l.secs[t.0 as usize].addr;
                }
            }
            rs.push(fr);
        }
    }

    fn fold_apply(self: &mut Self, from: u32, into: u32) {
        let ms = self.l.secs.index_mut(from as usize);
        ms.live = false;
        ms.fold = into;
    }
}

// Fold each live code part into the first identical one (`lu::run_fold`), as LLD's `--icf=safe` does.
fn fold_code(l: &mut L, b: []u8, jobs: u32, taken: &Vector<u8>) {
    let ns = l.secs.len();
    let mut cand = Vector::<bool>::new();
    cand.resize_default(ns);
    let mut nc: u32 = 0;
    for s in 0..ns {
        let sc = l.secs[s];
        if taken[s] == 0 && sc.live && sc.pn == 0 && !dropped(l, sc) && code(sc) && (sc.flags & S_TYPE) == S_REGULAR && sc.size != 0 {
            cand[s] = true;
            nc += 1;
        }
    }
    if nc < 2 {
        return;
    }
    let mut rp = Vector::<u32>::new();
    rp.resize_default(l.syms.len());
    let mut rv = Vector::<u64>::new();
    rv.resize_default(l.syms.len());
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
            let w0 = rel_r32(l, b, sc, sc.reloff + 8 * r);
            let w1 = rel_r32(l, b, sc, sc.reloff + 8 * r + 4);
            if w0 % 32 != 0 {
                continue;
            }
            let e = sc.off + w0 as usize;
            let t = fold_target(l, f, w1, lu::r64(b, e), &mut rp, &mut rv);
            if t.0 == lu::NONE || !cand[t.0 as usize] {
                continue;
            }
            let at = t.1 - l.secs[t.0 as usize].addr;
            let x = (at << 32 | lu::r32(b, e + 8) as u64) ^ (lu::r32(b, e + 12) as u64).wrapping_mul(0x9E3779B97F4A7C15);
            unw[t.0 as usize] = unw[t.0 as usize].wrapping_add(x.wrapping_mul(0xBF58476D1CE4E5B9) ^ x >> 29);
        }
    }
    let mut all = Vector::<lu::FoldPart>::new();
    for s in 0..ns {
        if !cand[s] {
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
    let mut mf = MachoFold { l: l, rp: &mut rp, rv: &mut rv };
    lu::run_fold(&mut mf, &mut all, b, ns, jobs);
}

// The input section (a part when split) and object address relocation word `w1` of file `f` names.
const fn fold_target(l: &L, f: IFile, w1: u32, v: u64, rp: &mut Vector<u32>, rv: &mut Vector<u64>) (u32, u64) {
    let num = w1 & 0xFFFFFF;
    if (w1 >> 27 & 1) == 0 {
        if num == 0 || num > f.nsec {
            return lu::NONE, 0;
        }
        return part(l, f.sec0 + num - 1, v), v;
    }
    let k = (f.sym0 + num) as usize;
    if rp[k] == 0 {
        let d = defining(l, k as u32);
        if d == lu::NONE || (l.syms[d as usize].ty & N_TYPE) != N_SECT {
            rp[k] = lu::NONE;
        } else {
            let y = l.syms[d as usize];
            rp[k] = part(l, l.files[y.file as usize].sec0 + y.sect as u32 - 1, y.value) + 1;
            rv[k] = y.value;
        }
    }
    if rp[k] == lu::NONE {
        return lu::NONE, 0;
    }
    return rp[k] - 1, rv[k] + v;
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
    let mut seg = if segname == "__TEXT" {
        SEG_TEXT
    } else if segname == "__DATA_CONST" {
        SEG_DCONST
    } else if segname == "__DATA" {
        SEG_DATA
    } else {
        lu::NONE
    };
    if seg == lu::NONE {
        for i in 0..l.osecs.len() {
            if l.osecs[i].segname == sg {
                seg = l.osecs[i].seg;
                break;
            }
        }
        if seg == lu::NONE {
            seg = 3 + l.osecs.len() as u32;
        }
    }
    l.osecs.push(OSec { seg: seg, segname: sg, sect: st, flags: flags, align: 0, rank: rk, size: 0, addr: 0, off: 0 });
    return (l.osecs.len() - 1) as u32;
}

// A section's order within its segment: code first, the unwind table last in __TEXT; the thread-local
// sections together (their template is one range) and every zero-filled one last in __DATA.
const fn rank(seg: str, sect: str, flags: u32) u32 {
    let t = flags & S_TYPE;
    if seg == "__TEXT" {
        if sect == "__text_hot" {
            return 0;
        }
        if sect == "__text" {
            return 1;
        }
        if sect == "__stubs" {
            return 2;
        }
        if (flags & S_ATTR_SOME_INSTRUCTIONS) != 0 {
            return 3;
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

fn grow(l: &mut L, o: u32, size: u64, align: u8) u64 {
    let os = l.osecs.index_mut(o as usize);
    os.align = os.align.max(align);
    os.size = lu::align_up(os.size, 1u64 << align as u64);
    let at = os.size;
    os.size += size;
    return at;
}

fn seg_new(name: str, first: u32, n: u32, vmsize: u64, prot: u32, flags: u32) OSeg {
    return OSeg {
        name: String::from_str(name),
        first: first,
        n: n,
        addr: 0,
        vmsize: vmsize,
        off: 0,
        filesize: 0,
        prot: prot,
        flags: flags,
    };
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
        let at = grow(l, o, sc.size, sc.align);
        l.osecs.index_mut(o as usize).flags |= sc.flags & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS);
        let ms = l.secs.index_mut(s);
        ms.out = o;
        ms.at = at;
    }
    for g in 0..l.st.gs.len() {
        let gy = l.st.gs[g];
        if gy.kind != lu::G_COMMON {
            continue;
        }
        if l.o_common == lu::NONE {
            l.o_common = out_section(l, "__DATA", "__common", S_ZEROFILL);
        }
        let at = grow(l, l.o_common, gy.size, gy.align);
        l.st.gs.index_mut(g).at = at;
    }
    if l.stubs.len() != 0 {
        let _ = grow(l, l.o_stubs, 12 * l.stubs.len() as u64, 2);
    }
    if l.got.len() != 0 {
        let _ = grow(l, l.o_got, 8 * l.got.len() as u64, 3);
    }
    if !collect_unwind(l, b) {
        return false;
    }
    l.o_unwind = out_section(l, "__TEXT", "__unwind_info", S_REGULAR);
    let _ = grow(l, l.o_unwind, unwind_size(l), 2);
    // Sort by segment, then rank, then first appearance; remap the input sections and the synthetic ones.
    let n = l.osecs.len();
    let mut keys = Vector::<u64>::with_capacity(n);
    for i in 0..n {
        let os = &l.osecs[i];
        keys.push(os.seg as u64 << 40 | os.rank as u64 << 32 | i as u64);
    }
    let newix = lu::sort_reorder(&mut l.osecs, &mut keys);
    for s in 0..l.secs.len() {
        l.secs.index_mut(s).out = lu::remap(l.secs[s].out, &newix);
    }
    l.o_stubs = lu::remap(l.o_stubs, &newix);
    l.o_got = lu::remap(l.o_got, &newix);
    l.o_common = lu::remap(l.o_common, &newix);
    l.o_unwind = lu::remap(l.o_unwind, &newix);
    // Segments: __PAGEZERO for an executable, then one per segment name in order, then __LINKEDIT.
    if l.kind == K_EXE {
        l.segs.push(seg_new("__PAGEZERO", 0, 0, EXE_BASE, 0, 0));
    }
    let mut i: usize = 0;
    while i < n {
        let first = i;
        while i < n && l.osecs[i].seg == l.osecs[first].seg {
            i += 1;
        }
        let name = l.sn.spell(l.osecs[first].segname);
        let prot = ast::pick(name == "__TEXT", 5u32, 3u32);
        let flags = ast::pick(name == "__DATA_CONST", SG_READ_ONLY, 0u32);
        l.segs.push(seg_new(name, first as u32, (i - first) as u32, 0, prot, flags));
    }
    l.segs.push(seg_new("__LINKEDIT", n as u32, 0, 0, 1, 0));
    // `dyld` allocates each thread's TLV block aligned to the maximum alignment across all TLS
    // sections and uses the total template span from `__thread_data` through `__thread_bss`.
    // Propagate the maximum TLS alignment to every TLS section and pad the final TLS section to it.
    let mut max_tls_al: u8 = 0;
    let mut first_tls: usize = n;
    let mut last_tls: usize = n;
    for q in 0..n {
        let t = l.osecs[q].flags & S_TYPE;
        if t == S_THREAD_LOCAL_REGULAR || t == S_THREAD_LOCAL_ZEROFILL {
            if first_tls == n {
                first_tls = q;
            }
            last_tls = q;
            if l.osecs[q].align > max_tls_al {
                max_tls_al = l.osecs[q].align;
            }
        }
    }
    for q in 0..n {
        let t = l.osecs[q].flags & S_TYPE;
        if (t == S_THREAD_LOCAL_REGULAR || t == S_THREAD_LOCAL_ZEROFILL) && l.osecs[q].align < max_tls_al {
            l.osecs.index_mut(q).align = max_tls_al;
        }
    }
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
            let size = if (l.osecs[q].flags & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS)) != 0 {
                keep_code(l, b, q as u32, addr)
            } else {
                l.osecs[q].size
            };
            let os = l.osecs.index_mut(q);
            os.addr = addr;
            os.off = ast::pick(zf, 0u64, seg_fo + at);
            os.size = size;
            at += size;
            if q == last_tls && max_tls_al != 0 {
                let al = 1u64 << max_tls_al as u64;
                let span = l.osecs[q].addr + l.osecs[q].size - l.osecs[first_tls].addr;
                let pad = lu::align_up(span, al) - span;
                if pad != 0 {
                    l.osecs.index_mut(q).size += pad;
                    at += pad;
                }
            }
            if !zf {
                fend = at;
            }
        }
        let msg = l.segs.index_mut(k);
        msg.addr = l.base + seg_va;
        msg.off = seg_fo;
        let le = msg.name.as_str() == "__LINKEDIT";
        msg.vmsize = ast::pick(le, 0u64, lu::align_up(at, PAGE));
        msg.filesize = ast::pick(le, 0u64, lu::align_up(fend, PAGE));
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
        if d != lu::NONE {
            let c = l.secs[d as usize];
            let ms = l.secs.index_mut(s);
            ms.out = c.out;
            ms.at = c.at;
        }
    }
    return true;
}

// Follow identical-code-folding redirects (`fold_code`) to the canonical surviving input part.
const fn canon_part(l: &L, mut sec: u32) u32 {
    for _ in 0..4u32 {
        if sec == lu::NONE || l.secs[sec as usize].fold == lu::NONE {
            break;
        }
        sec = l.secs[sec as usize].fold;
    }
    return sec;
}

// The order the layout places the input sections in (`L.seq`): their input order, but each distinct live
// code output section (`__TEXT,__text_hot`, `__TEXT,__text`, `__TEXT,__text_cold`, ...) ordered independently
// by the intra-section calls between its functions (`lu::CallBuckets`, from `__DWARF,ob::CALLS_MACHO` records
// or static `R_BRANCH26` call-relocation fallback for objects without call records), resolving ICF-folded
// endpoints to their canonical surviving part.
fn code_order(l: &L, b: []u8) Vector<u32> {
    let ns = l.secs.len();
    let dwarf = l.sn.find("__DWARF");
    let calls = l.sn.find(ob::CALLS_MACHO);
    let mut text = Vector::<bool>::with_capacity(ns);
    let mut skey = Vector::<u64>::with_capacity(ns);
    let mut ukeys = Vector::<u64>::new();
    let mut ss_keys = Vector::<u64>::new();
    for s in 0..ns {
        let sc = l.secs[s];
        let is_text = sc.live && code(sc) && !dropped(l, sc);
        text.push(is_text);
        if !is_text {
            skey.push(0);
            continue;
        }
        let ssk = sc.seg as u64 << 32 | sc.sect as u64;
        let mut ssi = lu::NONE;
        for q in 0..ss_keys.len() {
            if ss_keys[q] == ssk {
                ssi = q as u32;
                break;
            }
        }
        if ssi == lu::NONE {
            ssi = ss_keys.len() as u32;
            ss_keys.push(ssk);
        }
        let k = ssi as u64 << 32 | sc.file as u64;
        skey.push(k);
        ukeys.push(k);
    }
    ukeys.sort();
    let mut nb: usize = 0;
    for i in 0..ukeys.len() {
        if nb == 0 || ukeys[i] != ukeys[nb - 1] {
            ukeys[nb] = ukeys[i];
            nb += 1;
        }
    }
    ukeys.truncate(nb);
    let mut bucket = Vector::<u32>::with_capacity(ns);
    for s in 0..ns {
        if !text[s] {
            bucket.push(lu::NONE);
            continue;
        }
        let k = skey[s];
        let mut lo: usize = 0;
        let mut hi = nb;
        while lo < hi {
            let mid = (lo + hi) / 2;
            if ukeys[mid] < k {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        bucket.push(lo as u32);
    }
    let mut cb = lu::CallBuckets::new(ns, nb, bucket);
    let mut has_calls = Vector::<bool>::new();
    for _ in 0..l.files.len() {
        has_calls.push(false);
    }
    for s in 0..ns {
        let sc = l.secs[s];
        if sc.seg as i64 == dwarf && sc.sect as i64 == calls && sc.size >= 12 {
            has_calls[sc.file as usize] = true;
            cb.read_records(
                b,
                sc.off,
                sc.size,
                l.files[sc.file as usize].sym0,
                |k: u32| {
                    let sec = canon_part(l, code_part(l, k));
                    return (
                        sec,
                        if sec == lu::NONE {
                            0u64
                        } else {
                            l.secs[sec as usize].size
                        }
                    );
                },
            );
        }
    }
    // Fallback for objects without `__DWARF,ob::CALLS_MACHO`: derive unit-weight edges from direct
    // `R_BRANCH26` external-symbol relocations, following ICF folds.
    for s in 0..ns {
        if !text[s] {
            continue;
        }
        let sc = l.secs[s];
        if has_calls[sc.file as usize] || sc.nreloc == 0 {
            continue;
        }
        let f = l.files[sc.file as usize];
        for r in 0..sc.nreloc as usize {
            let w1 = rel_r32(l, b, sc, sc.reloff + 8 * r + 4);
            let ty = w1 >> 28;
            if ty == R_BRANCH26 && (w1 >> 27 & 1) != 0 {
                let to = canon_part(l, code_part(l, f.sym0 + (w1 & 0xFFFFFF)));
                if to != lu::NONE {
                    cb.edge(s as u32, sc.size, to, l.secs[to as usize].size, ob::CALL_UNIT);
                }
            }
        }
    }
    return cb.seq(&text);
}

// The input section (a part, when split) that defines symbol `k` (lu::NONE: none).
const fn code_part(l: &L, k: u32) u32 {
    let d = defining(l, k);
    if d == lu::NONE {
        return lu::NONE;
    }
    let y = l.syms[d as usize];
    if (y.ty & N_TYPE) != N_SECT {
        return lu::NONE;
    }
    return part(l, l.files[y.file as usize].sec0 + y.sect as u32 - 1, y.value);
}

// Place arm64 code sections of output section `q` off page boundaries (`lu::keep_pad_step`).
fn keep_code(l: &mut L, b: []u8, q: u32, addr: u64) u64 {
    let mut size = l.osecs[q as usize].size;
    let mut moved: u64 = 0;
    for i in 0..l.seq.len() {
        let s = l.seq[i] as usize;
        let sc = l.secs[s];
        if sc.out != q {
            continue;
        }
        let is_code = code(sc) && (sc.flags & S_TYPE) == S_REGULAR;
        let at = lu::keep_pad_step(b, sc.off, sc.size, addr, 1u64 << sc.align as u64, 0, is_code, sc.at, &mut moved);
        l.secs.index_mut(s).at = at;
        size = at + sc.size;
    }
    return size;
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
    if s.out == lu::NONE {
        return 0;
    }
    return (l.osecs[s.out as usize].addr + s.at).wrapping_add(y.value.wrapping_sub(s.addr));
}

// The address of global `g` (not a library's).
const fn g_addr(l: &L, g: u32) u64 {
    let gy = l.st.gs[g as usize];
    if gy.kind == lu::G_DEF {
        return sym_addr(l, gy.sym);
    }
    if gy.kind == lu::G_COMMON {
        return l.osecs[l.o_common as usize].addr + gy.at;
    }
    return l.base;
}

// ---- section bytes and relocations ----------------------------------------------------------------------

// The import of library symbol `g` plus `addend`, added when new.
fn import_of(l: &mut L, g: u32, addend: i64) u32 {
    l.st.gs.index_mut(g as usize).used = true;
    let gy = l.st.gs[g as usize];
    if addend == 0 && gy.imp != lu::NONE {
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
        l.st.gs.index_mut(g as usize).imp = i;
    }
    return i;
}

// A pointer at image address `at` to `value`, or to library symbol `g` plus `addend` when `g` is not
// NONE: a chained fixup.
fn pointer(l: &mut L, at: u64, value: u64, g: u32, addend: i64) {
    if g != lu::NONE {
        let imp = import_of(l, g, addend);
        l.fixes.push(Fix { at: at - l.base, target: 0, imp: imp });
    } else {
        l.fixes.push(Fix { at: at - l.base, target: value - l.base, imp: lu::NONE });
    }
}

const fn reloc_weight(l: &L, s: usize) u64 {
    return l.secs[s].nreloc as u64 + 1;
}

// Copy each input section into the image and apply its relocations: the sections by chunks on worker
// threads unless `jobs` is 1 (each writes its own bytes), then the pointers they store in section order
// (`pointer`), which is the image's fixup order. The first error in section order fails the link.
fn apply_relocations(l: &mut L, b: []u8, img: &mut Vector<u8>, jobs: u32) bool {
    let mut ptrs = Vector::<Ptr>::new();
    let mut err = String::new();
    let ok = lu::run_relocs(l, b, img, l.secs.len(), reloc_weight, jobs, relocate, &mut ptrs, &mut err);
    for i in 0..ptrs.len() {
        let q = ptrs[i];
        pointer(l, q.at, q.value, q.g, q.addend);
    }
    if !ok {
        l.err.push_string(&err);
    }
    return ok;
}

// A pointer a relocation stores (`pointer`'s arguments).
struct Ptr {
    at: u64,
    value: u64,
    g: u32,
    addend: i64,
}

extend Ptr as Copy {}

// Input section `s` into image `img`, its relocations applied: the pointers it stores into `ptrs`, in order.
// False, with the reason in `err`, when a relocation cannot be applied.
fn relocate(l: &L, b: []u8, img: lu::Img, s: usize, ptrs: &mut Vector<Ptr>, err: &mut String) bool {
    let sc = l.secs[s];
    if sc.out == lu::NONE || sc.fold != lu::NONE {
        return true;
    }
    if !zerofill(sc.flags) {
        img.put((l.osecs[sc.out as usize].off + sc.at) as usize, b[sc.off..sc.off + sc.size as usize]);
    }
    let os = l.osecs[sc.out as usize];
    let f = l.files[sc.file as usize];
    let path = l.paths[f.path as usize].as_str();
    let writable = l.sn.spell(os.segname) != "__TEXT";
    let tvars = (sc.flags & S_TYPE) == S_THREAD_LOCAL_VARIABLES;
    let mut addend: i64 = 0;
    let mut sub: u64 = 0;
    let mut has_sub = false;
    for r in 0..sc.nreloc as usize {
        let w0 = rel_r32(l, b, sc, sc.reloff + 8 * r);
        let w1 = rel_r32(l, b, sc, sc.reloff + 8 * r + 4);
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
        let mut g = lu::NONE;
        let mut target: u64 = 0;
        let mut is_abs = false;
        if ext {
            let k = f.sym0 + symnum;
            let y = l.syms[k as usize];
            g = gof(l, y);
            if g == lu::NONE {
                target = sym_addr(l, k);
                is_abs = (y.ty & N_TYPE) == N_ABS;
            } else if l.st.gs[g as usize].kind != lu::G_IMPORT {
                target = g_addr(l, g);
                let gy = l.st.gs[g as usize];
                is_abs = gy.kind == lu::G_DEF && (l.syms[gy.sym as usize].ty & N_TYPE) == N_ABS;
                g = lu::NONE;
            }
        } else if ty != R_UNSIGNED && ty != R_SUBTRACTOR {
            err.format_into("'{}': a section-relative relocation of type {}", path, ty);
            return false;
        }
        if ty == R_SUBTRACTOR {
            if g != lu::NONE {
                err.format_into("'{}': a difference with a library's symbol", path);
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
            let v = ast::pick(ext, target.wrapping_add(stored), target);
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
            if is_abs {
                if len == 3 {
                    img.p64(p, v);
                } else {
                    img.p32(p, v as u32);
                }
                continue;
            }
            if len != 3 || pcrel {
                err.format_into("'{}': a 32-bit absolute address", path);
                return false;
            }
            if tvars && off % 24 == 16 {
                img.p64(p, v - l.tlv_start);
                continue;
            }
            if !writable {
                err.format_into(
                    "'{}': an absolute address in read-only section {},{}",
                    path,
                    l.sn.spell(os.segname),
                    l.sn.spell(os.sect),
                );
                return false;
            }
            if (p_addr & 3) != 0 {
                err.format_into("'{}': a pointer at an address not a multiple of 4", path);
                return false;
            }
            if (p_addr & PAGE - 1) > PAGE - 8 {
                err.format_into("'{}': a pointer straddles a 16 KiB page boundary", path);
                return false;
            }
            img.p64(p, 0);
            ptrs.push(Ptr { at: p_addr, value: v, g: g, addend: stored as i64 });
            continue;
        }
        let insn = img.r32(p);
        if ty == R_BRANCH26 {
            let t = if g != lu::NONE {
                l.osecs[l.o_stubs as usize].addr + 12 * l.st.gs[g as usize].stub as u64
            } else {
                target
            }.wrapping_add(addend as u64);
            let d = t.wrapping_sub(p_addr) as i64;
            if !lu::fits(d, 28) {
                err.format_into("'{}': a branch beyond 128 MiB", path);
                return false;
            }
            img.p32(p, lu::a64_branch26(insn, d));
        } else if ty == R_PAGE21 || ty == R_GOT_LOAD_PAGE21 || ty == R_TLVP_LOAD_PAGE21 {
            let t = if ty == R_GOT_LOAD_PAGE21 {
                got_addr(l, f, symnum)
            } else {
                target.wrapping_add(addend as u64)
            };
            let d = lu::a64_page_delta(t, p_addr);
            if !lu::fits(d, 21) {
                err.format_into("'{}': a page reference beyond 4 GiB", path);
                return false;
            }
            img.p32(p, lu::a64_adrp(insn, d));
        } else if ty == R_PAGEOFF12 || ty == R_GOT_LOAD_PAGEOFF12 {
            let t = if ty == R_GOT_LOAD_PAGEOFF12 {
                got_addr(l, f, symnum)
            } else {
                target.wrapping_add(addend as u64)
            };
            let mut sh: u32 = 0;
            if (insn & 0x3B000000) == 0x39000000 {
                sh = ast::pick((insn & 0x04800000) == 0x04800000, 4u32, insn >> 30);
            }
            if ((t & 0xFFF) as u32 & (1u32 << sh) - 1) != 0 {
                err.format_into("'{}': a misaligned page offset", path);
                return false;
            }
            img.p32(p, lu::a64_lo12(insn, t, sh));
        } else if ty == R_TLVP_LOAD_PAGEOFF12 {
            let lo = (target.wrapping_add(addend as u64) & 0xFFF) as u32;
            img.p32(p, 0x91000000 | lo << 10 | (insn >> 5 & 31) << 5 | insn & 31);
        } else if ty == R_POINTER_TO_GOT && pcrel && len == 2 {
            img.p32(p, got_addr(l, f, symnum).wrapping_sub(p_addr) as u32);
        } else {
            err.format_into("'{}': relocation type {} is not supported", path, ty);
            return false;
        }
        addend = 0;
    }
    return true;
}

// The address of the GOT slot of symbol `symnum` of file `f`.
const fn got_addr(l: &L, f: IFile, symnum: u32) u64 {
    let g = gof(l, l.syms[(f.sym0 + symnum) as usize]);
    return l.osecs[l.o_got as usize].addr + 8 * l.st.gs[g as usize].got as u64;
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
            let slot = got + 8 * l.st.gs[l.stubs[i] as usize].got as u64;
            lu::p32s(
                img,
                p,
                [lu::a64_adrp(0x90000010, lu::a64_page_delta(slot, a)), lu::a64_lo12(0xF9400210, slot, 3), 0xD61F0200],
            );
        }
    }
    if l.got.len() != 0 {
        let os = l.osecs[l.o_got as usize];
        for i in 0..l.got.len() {
            let g = l.got[i];
            let a = os.addr + 8 * i as u64;
            let gy = l.st.gs[g as usize];
            if gy.kind == lu::G_IMPORT {
                pointer(l, a, 0, g, 0);
            } else if gy.kind == lu::G_DEF && (l.syms[gy.sym as usize].ty & N_TYPE) == N_ABS {
                lu::p64(img, (os.off + 8 * i as u64) as usize, g_addr(l, g));
            } else {
                let v = g_addr(l, g);
                pointer(l, a, v, lu::NONE, 0);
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
    if g == lu::NONE || l.st.gs[g as usize].kind != lu::G_DEF {
        return lu::NONE;
    }
    return l.st.gs[g as usize].sym;
}

// The compact unwind ranges: each object's `__LD,__compact_unwind` entries, plus encoding 0 at each
// function start no entry covers (assembly without unwind rules) and at the stubs, so no address takes
// an earlier function's rules. Their distinct encodings into `unw_enc`.
fn collect_unwind(l: &mut L, b: []u8) bool {
    let mut keys = Vector::<u64>::new();
    let mut lens = Vector::<u64>::new();
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if l.sn.spell(sc.seg) != "__LD" || l.sn.spell(sc.sect) != "__compact_unwind" {
            continue;
        }
        let f = l.files[sc.file as usize];
        for r in 0..sc.nreloc as usize {
            let w0 = rel_r32(l, b, sc, sc.reloff + 8 * r);
            let w1 = rel_r32(l, b, sc, sc.reloff + 8 * r + 4);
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
            let mut sec: u32 = lu::NONE;
            let mut v: u64 = stored;
            if (w1 >> 27 & 1) != 0 {
                let k = defining(l, f.sym0 + (w1 & 0xFFFFFF));
                if k != lu::NONE {
                    let y = l.syms[k as usize];
                    let yf = l.files[y.file as usize];
                    sec = part(l, yf.sec0 + y.sect as u32 - 1, y.value);
                    v = y.value + stored;
                }
            } else {
                sec = part(l, f.sec0 + (w1 & 0xFFFFFF) - 1, v);
            }
            if sec == lu::NONE || l.secs[sec as usize].out == lu::NONE {
                continue;
            }
            l.unw.push(Unw { sec: sec, v: v, enc: lu::r32(b, e + 12) });
            keys.push(sec as u64 << 40 | v);
            lens.push(lu::r32(b, e + 8));
        }
    }
    // Resolve `UNWIND_ARM64_MODE_DWARF` entries to their FDE offsets in output `__TEXT,__eh_frame`.
    let mut need_dwarf_fde = false;
    for i in 0..l.unw.len() {
        if l.unw[i].enc == UNWIND_ARM64_MODE_DWARF {
            need_dwarf_fde = true;
            break;
        }
    }
    if need_dwarf_fde {
        let mut fde_map = Map::<u64, u32>::new();
        for s in 0..l.secs.len() {
            let sc = l.secs[s];
            if sc.out == lu::NONE || l.sn.spell(sc.seg) != "__TEXT" || l.sn.spell(sc.sect) != "__eh_frame" {
                continue;
            }
            let f = l.files[sc.file as usize];
            let mut has_sub = false;
            let mut sub_off: u64 = 0;
            for r in 0..sc.nreloc as usize {
                let w0 = rel_r32(l, b, sc, sc.reloff + 8 * r);
                let w1 = rel_r32(l, b, sc, sc.reloff + 8 * r + 4);
                let ty = w1 >> 28;
                let ext = (w1 >> 27 & 1) != 0;
                let symnum = w1 & 0xFFFFFF;
                if ty == R_SUBTRACTOR {
                    has_sub = true;
                    sub_off = 0;
                    if ext {
                        let k = defining(l, f.sym0 + symnum);
                        if k != lu::NONE {
                            sub_off = l.syms[k as usize].value.wrapping_sub(sc.addr);
                        }
                    }
                    continue;
                }
                if ty == R_UNSIGNED && has_sub {
                    has_sub = false;
                    let off = w0 as usize;
                    if off < 8 || off + 8 > sc.size as usize {
                        continue;
                    }
                    let stored = lu::r64(b, sc.off + off);
                    let adj = stored.wrapping_add(off as u64).wrapping_sub(sub_off);
                    let mut tsec = lu::NONE;
                    let mut tv: u64 = 0;
                    if ext {
                        let k = defining(l, f.sym0 + symnum);
                        if k != lu::NONE {
                            let y = l.syms[k as usize];
                            let yf = l.files[y.file as usize];
                            tsec = part(l, yf.sec0 + y.sect as u32 - 1, y.value);
                            tv = y.value.wrapping_add(adj);
                        }
                    }
                    if tsec != lu::NONE && l.secs[tsec as usize].out != lu::NONE {
                        fde_map.insert(tsec as u64 << 40 | tv, (sc.at + (off - 8) as u64) as u32);
                    }
                }
            }
        }
        for i in 0..l.unw.len() {
            let u = l.unw[i];
            if u.enc == UNWIND_ARM64_MODE_DWARF {
                let key = u.sec as u64 << 40 | u.v;
                if let Some(fde_off) = fde_map.get(&key) {
                    l.unw.index_mut(i).enc = UNWIND_ARM64_MODE_DWARF | *fde_off & 0x00FFFFFF;
                }
            }
        }
    }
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
        if sc.out == lu::NONE || !code(sc) {
            continue;
        }
        let key = sec as u64 << 40 | y.value;
        let lo = lu::bsearch(0, order.len(), |m: usize| order[m].0 <= key);
        let covered = lo != 0 && order[lo - 1].0 >> 40 == sec as u64 && key < order[lo - 1].1 || added.contains(&key);
        if !covered {
            l.unw.push(Unw { sec: sec, v: y.value, enc: 0 });
            added.insert(key);
        }
    }
    if l.stubs.len() != 0 {
        l.unw.push(Unw { sec: lu::NONE, v: 0, enc: 0 });
    }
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

const fn unwind_size(l: &L) u64 {
    let n = l.unw.len();
    let comp = l.unw_enc.len() <= 127;
    let pp: usize = ast::pick(comp, 1021, 511);
    let npages = (n + pp - 1) / pp;
    let body = ast::pick(
        comp,
        4 * l.unw_enc.len() as u64 + 12 * npages as u64 + 4 * n as u64,
        8 * npages as u64 + 8 * n as u64,
    );
    return 28 + 12 * (npages as u64 + 1) + body;
}

fn write_unwind(l: &mut L, img: &mut Vector<u8>) bool {
    let n = l.unw.len();
    let mut keyed = Vector::<u64>::with_capacity(n);
    for i in 0..n {
        let u = l.unw[i];
        let a = if u.sec == lu::NONE {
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
        if (os.flags & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS)) != 0 {
            end = end.max(os.addr + os.size - l.base);
        }
    }
    let os = l.osecs[l.o_unwind as usize];
    let at = os.off as usize;
    let comp = l.unw_enc.len() <= 127;
    let pp: usize = ast::pick(comp, 1021, 511);
    let npages = (n + pp - 1) / pp;
    let nc = ast::pick(comp, l.unw_enc.len(), 0usize);
    let mut enc_ix = Map::<u32, u32>::new();
    for i in 0..nc {
        enc_ix.insert(l.unw_enc[i], i as u32);
    }
    let mut o = Vector::<u8>::with_capacity(os.size as usize);
    let idx = 28 + 4 * nc;
    let lsda = idx + 12 * (npages + 1);
    lu::w32s(&mut o, [1, 28, nc as u32, idx as u32, 0, idx as u32, npages as u32 + 1]);
    for i in 0..nc {
        ob::w32(&mut o, l.unw_enc[i]);
    }
    let mut page_at = lsda;
    for pg in 0..npages {
        lu::w32s(&mut o, [(keyed[pg * pp] >> 24) as u32, page_at as u32, lsda as u32]);
        let cnt = (n - pg * pp).min(pp);
        page_at += ast::pick(comp, 12 + 4 * cnt, 8 + 8 * cnt);
    }
    lu::w32s(&mut o, [end as u32, 0, lsda as u32]);
    for pg in 0..npages {
        let cnt = (n - pg * pp).min(pp);
        let base = keyed[pg * pp] >> 24;
        if comp {
            ob::w32(&mut o, 3);
            lu::w16s(&mut o, [12, cnt as u32, (12 + 4 * cnt) as u32, 0]);
        } else {
            ob::w32(&mut o, 2);
            lu::w16s(&mut o, [8, cnt as u32]);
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
                ob::w32(&mut o, d as u32 | *enc_ix.get(&enc).unwrap() << 24);
            } else {
                lu::w32s(&mut o, [a as u32, enc]);
            }
        }
    }
    assert(o.len() as u64 == os.size, "macho: the unwind table's size");
    img[at..at + o.len()].copy_from_slice(&o);
    return true;
}

// ---- chained fixups -------------------------------------------------------------------------------------

fn chained_fixups(l: &mut L, img: &mut Vector<u8>) Vector<u8> {
    let mut keyed = Vector::<u64>::with_capacity(l.fixes.len());
    for i in 0..l.fixes.len() {
        keyed.push(l.fixes[i].at << 24 | i as u64);
    }
    keyed.sort();
    let mut o = Vector::<u8>::new();
    o.resize_default(32);
    let starts = o.len();
    let nseg = l.segs.len();
    ob::w32(&mut o, nseg as u32);
    o.resize_default(o.len() + 4 * nseg);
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
        lu::pad_align(&mut o, 8);
        lu::p32(&mut o, starts + 4 + 4 * k, (o.len() - starts) as u32);
        let npages = ((sg.filesize + PAGE - 1) / PAGE) as usize;
        ob::w32(&mut o, (22 + 2 * npages) as u32);
        lu::w16s(&mut o, [PAGE as u32, DYLD_CHAINED_PTR_64_OFFSET]);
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
            let v = ast::pick(fx.imp != lu::NONE, fx.imp as u64 | next << 51 | 1u64 << 63, fx.target | next << 51);
            lu::p64(img, file_off(l, at) as usize, v);
        }
    }
    let mut syms = Vector::<u8>::new();
    let mut sym_offs = Map::<u32, u32>::new();
    let mut offs = Vector::<u32>::with_capacity(l.imps.len());
    let mut need64 = false;
    for i in 0..l.imps.len() {
        let im = l.imps[i];
        let ord = l.st.gs[l.st.of(im.name) as usize].lib;
        let off = if let Some(p) = sym_offs.get(&im.name) {
            *p
        } else {
            let o0 = ob::put_str(&mut syms, l.st.spell(im.name));
            sym_offs.insert(im.name, o0);
            o0
        };
        offs.push(off);
        if im.addend < -(1i64 << 31) || im.addend > 0x7FFFFFFFi64 || ord > 127 || off >= 1u32 << 23 {
            need64 = true;
        }
    }
    lu::pad_align(&mut o, ast::pick(need64, 8u64, 4u64));
    let imports = o.len();
    for i in 0..l.imps.len() {
        let im = l.imps[i];
        let ord = l.st.gs[l.st.of(im.name) as usize].lib;
        let off = offs[i];
        if need64 {
            let w0 = (ord & 0xFFFF) as u64 | ast::pick(im.weak, 1u64, 0u64) << 16 | off as u64 << 32;
            ob::w64(&mut o, w0);
            ob::w64(&mut o, im.addend as u64);
        } else {
            lu::w32s(&mut o, [ord & 0xFF | ast::pick(im.weak, 1u32, 0u32) << 8 | off << 9, im.addend as u32]);
        }
    }
    let symbols = o.len();
    o.extend_from_slice(&syms);
    lu::pad_align(&mut o, 8);
    lu::p32s(
        &mut o,
        4,
        [
            starts as u32,
            imports as u32,
            symbols as u32,
            l.imps.len() as u32,
            ast::pick(need64, DYLD_CHAINED_IMPORT_ADDEND64, DYLD_CHAINED_IMPORT_ADDEND),
        ],
    );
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

struct TNode {
    pub(package) term: bool,
    pub(package) flags: u64,
    pub(package) addr: u64,
    pub(package) e0: u32,
    pub(package) ne: u32,
    pub(package) off: u32,
}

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
        let mut work = Vector::<(u32, u32, u32, u32)>::new();
        work.push((0u32, 0u32, names.len() as u32, 0u32));
        let mut w: usize = 0;
        while w < work.len() {
            let (node, lo0, hi, depth) = work[w];
            w += 1;
            let mut lo = lo0;
            let d = depth as usize;
            if l.st.spell(names[lo as usize]).len() == d {
                let nd = nodes.index_mut(node as usize);
                nd.term = true;
                nd.flags = flags[lo as usize];
                nd.addr = addrs[lo as usize];
                lo += 1;
            }
            let e0 = edges.len() as u32;
            let mut i = lo;
            while i < hi {
                let si = l.st.spell(names[i as usize]);
                let c = si.byte_at(d);
                let mut j = i + 1;
                while j < hi && l.st.spell(names[j as usize]).byte_at(d) == c {
                    j += 1;
                }
                let sl = l.st.spell(names[(j - 1) as usize]);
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
    let mut changed = true;
    while changed {
        changed = false;
        let mut off: u32 = 0;
        for i in 0..nodes.len() {
            if nodes[i].off != off {
                nodes.index_mut(i).off = off;
                changed = true;
            }
            off += node_size(&nodes, &edges, i) as u32;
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
            let s = l.st.spell(names[e.name as usize]);
            for c in e.a..e.b {
                o.push(s.byte_at(c as usize));
            }
            o.push(0);
            ob::uleb(&mut o, nodes[e.to as usize].off);
        }
    }
    lu::pad_align(&mut o, 8);
    return o;
}

const fn node_size(nodes: &Vector<TNode>, edges: &Vector<TEdge>, i: usize) usize {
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
    return n;
}

// ---- __LINKEDIT and the header --------------------------------------------------------------------------

struct OSym {
    pub(package) name: u32,
    pub(package) ty: u8,
    pub(package) sect: u8,
    pub(package) desc: u16,
    pub(package) value: u64,
}

extend OSym as Copy {}

const fn out_sect(l: &L, k: u32) u8 {
    let y = l.syms[k as usize];
    return (l.secs[part(l, l.files[y.file as usize].sec0 + y.sect as u32 - 1, y.value) as usize].out + 1) as u8;
}

const fn kept(l: &L, k: u32) bool {
    let y = l.syms[k as usize];
    if (y.ty & N_TYPE) != N_SECT {
        return (y.ty & N_TYPE) == N_ABS;
    }
    return l.secs[part(l, l.files[y.file as usize].sec0 + y.sect as u32 - 1, y.value) as usize].out != lu::NONE;
}

const fn cu_names<'a>(l: &L, b: Slice<'a, u8>, f: IFile, dir: &mut str<'a>, name: &mut str<'a>) {
    let mut info = lu::NONE;
    let mut abbrev = lu::NONE;
    let mut strs = lu::NONE;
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
    if info == lu::NONE || abbrev == lu::NONE {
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
    let mut q: usize = lu::r32(ib, 6) as usize;
    loop {
        if q >= ab.len() {
            return;
        }
        let c = lu::read_uleb(ab, &mut q);
        if c == 0 {
            return;
        }
        let _ = lu::read_uleb(ab, &mut q);
        q += 1;
        if c == code {
            break;
        }
        while q < ab.len() {
            if lu::read_uleb(ab, &mut q) == 0 && lu::read_uleb(ab, &mut q) == 0 {
                break;
            }
        }
    }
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
            if strs != lu::NONE {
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

const MIN_OS: u32 = 0x000C0000;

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
            let s = l.st.spell(y.name);
            let private = (y.ty & N_PEXT) != 0 || !lu::listed(&o.exports, s);
            if (y.ty & N_EXT) != 0 && !private || s.len() == 0 || s.starts_with("L") || s.starts_with("l") {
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
    let mut enames = Vector::<u32>::new();
    let mut eflags = Vector::<u64>::new();
    let mut eaddrs = Vector::<u64>::new();
    let mut keyed = Vector::<u32>::new();
    let all = !o.strip || o.kind != K_EXE;
    for g in 0..l.st.gs.len() {
        let gy = l.st.gs[g];
        let exported = all && (gy.kind == lu::G_COMMON || gy.kind == lu::G_DEF && (l.syms[gy.sym as usize].ty & N_PEXT) == 0 && kept(
            l,
            gy.sym,
        )) && lu::listed(&o.exports, l.st.spell(gy.name)) || gy.kind == lu::G_SYNTH && l.st.spell(gy.name) != "___dso_handle";
        if exported {
            keyed.push(g as u32);
        }
    }
    let st_ref = &l.st;
    keyed.sort_stable_in_place_by(
        |x: &u32, y: &u32| {
            let ys = st_ref.spell(st_ref.gs[(*y) as usize].name);
            return st_ref.spell(st_ref.gs[(*x) as usize].name).cmp(&ys);
        },
    );
    for i in 0..keyed.len() {
        let g = keyed[i];
        let gy = l.st.gs[g as usize];
        let a = g_addr(l, g);
        let abs = gy.kind == lu::G_DEF && (l.syms[gy.sym as usize].ty & N_TYPE) == N_ABS;
        let (sect, desc) = if gy.kind == lu::G_SYNTH {
            (1u8, 0x10u16)
        } else if abs {
            (0u8, 0u16)
        } else if gy.kind == lu::G_COMMON {
            ((l.o_common + 1) as u8, 0u16)
        } else {
            (out_sect(l, gy.sym), ast::pick(gy.weak, N_WEAK_DEF, 0u16))
        };
        let ty = ast::pick(abs, N_ABS | N_EXT, N_SECT | N_EXT);
        exts.push(OSym { name: ob::put_str(&mut st, l.st.spell(gy.name)), ty: ty, sect: sect, desc: desc, value: a });
        enames.push(gy.name);
        eflags.push(ast::pick(abs, 2u64, ast::pick(gy.tlv, 1u64, 0u64)) | ast::pick(gy.weak, 4u64, 0u64));
        eaddrs.push(ast::pick(abs, a, a - l.base));
    }
    let mut undix = Vector::<u32>::new();
    undix.resize_default(l.st.gs.len());
    for g in 0..l.st.gs.len() {
        let gy = l.st.gs[g];
        if gy.kind == lu::G_IMPORT && (!o.dead_strip || gy.stub != lu::NONE || gy.got != lu::NONE || gy.used) {
            undix[g] = (locs.len() + exts.len() + unds.len()) as u32;
            unds.push(
                OSym {
                    name: ob::put_str(&mut st, l.st.spell(gy.name)),
                    ty: N_EXT,
                    sect: 0,
                    desc: (gy.lib << 8) as u16,
                    value: 0,
                },
            );
        }
    }
    let trie = exports_trie(l, &enames, &eflags, &eaddrs);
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
    let mut prev = l.segs[ast::pick(l.kind == K_EXE, 1usize, 0usize)].addr;
    for i in 0..starts.len() {
        if i == 0 || starts[i] != starts[i - 1] {
            ob::uleb(&mut fstarts, starts[i] - prev);
            prev = starts[i];
        }
    }
    fstarts.push(0);
    lu::pad_align(&mut fstarts, 8);
    let mut ind = Vector::<u8>::new();
    for i in 0..l.stubs.len() {
        ob::w32(&mut ind, undix[l.stubs[i] as usize]);
    }
    for i in 0..l.got.len() {
        let g = l.got[i];
        ob::w32(&mut ind, ast::pick(l.st.gs[g as usize].kind == lu::G_IMPORT, undix[g as usize], 0x80000000u32));
    }
    lu::pad_align(&mut st, 8);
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
    put_osyms(&mut tab, &locs);
    put_osyms(&mut tab, &exts);
    put_osyms(&mut tab, &unds);
    img.extend_from_slice(&tab);
    img.extend_from_slice(&ind);
    ob::pad(img, str_off);
    img.extend_from_slice(&st);
    ob::pad(img, sig_off);
    let lsg = l.segs.index_mut(le);
    lsg.filesize = le_size;
    lsg.vmsize = lu::align_up(le_size, PAGE);
    // The header and load commands.
    let mut h = Vector::<u8>::new();
    let flags = MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL | ast::pick(l.kind == K_EXE, MH_PIE, MH_NO_REEXPORTED_DYLIBS) | ast::pick(
        l.tlv,
        MH_HAS_TLV_DESCRIPTORS,
        0u32,
    );
    lu::w32s(&mut h, [MH_MAGIC_64, CPU_ARM64, 0, ast::pick(l.kind == K_EXE, MH_EXECUTE, MH_DYLIB), 0, 0, flags, 0]);
    let mut ncmds: u32 = 0;
    for k in 0..l.segs.len() {
        let sg = &l.segs[k];
        lu::w32s(&mut h, [LC_SEGMENT_64, 72 + 80 * sg.n]);
        ob::put_padded(&mut h, &sg.name, 16);
        lu::w64s(&mut h, [sg.addr, sg.vmsize, sg.off, sg.filesize]);
        lu::w32s(&mut h, [ast::pick(sg.name.as_str() == "__PAGEZERO", 0u32, sg.prot), sg.prot, sg.n, sg.flags]);
        for q in sg.first..sg.first + sg.n {
            let os = &l.osecs[q as usize];
            ob::put_padded(&mut h, l.sn.spell(os.sect), 16);
            ob::put_padded(&mut h, l.sn.spell(os.segname), 16);
            lu::w64s(&mut h, [os.addr, os.size]);
            let r1 = ast::pick(q == l.o_got, l.stubs.len() as u32, 0u32);
            let r2 = ast::pick(q == l.o_stubs, 12u32, 0u32);
            lu::w32s(&mut h, [os.off as u32, os.align, 0, 0, os.flags, r1, r2, 0]);
        }
        ncmds += 1;
    }
    linkedit_cmd(&mut h, LC_DYLD_CHAINED_FIXUPS, fix_off, fixups.len() as u64);
    linkedit_cmd(&mut h, LC_DYLD_EXPORTS_TRIE, trie_off, trie.len() as u64);
    lu::w32s(&mut h, [LC_SYMTAB, 24, sym_off as u32, nsyms as u32, str_off as u32, st.len() as u32]);
    lu::w32s(
        &mut h,
        [
            LC_DYSYMTAB,
            80,
            0,
            locs.len() as u32,
            locs.len() as u32,
            exts.len() as u32,
            (locs.len() + exts.len()) as u32,
            unds.len() as u32,
        ],
    );
    lu::w32s(&mut h, [0, 0, 0, 0, 0, 0, ind_off as u32, (ind.len() / 4) as u32, 0, 0, 0, 0]);
    ncmds += 4;
    if l.kind == K_EXE {
        lu::w32s(&mut h, [LC_LOAD_DYLINKER, 32, 12]);
        ob::put_padded(&mut h, "/usr/lib/dyld", 20);
    } else {
        dylib_cmd(&mut h, LC_ID_DYLIB, &l.install, 0x10000, 0x10000);
    }
    ncmds += 1;
    let uuid_at = h.len() + 8;
    lu::w32s(&mut h, [LC_UUID, 24, 0, 0, 0, 0, LC_BUILD_VERSION, 24, 1, MIN_OS, sdk_version(o), 0]);
    ncmds += 2;
    if l.kind == K_EXE {
        let g = l.st.find("_main");
        let entry = if g != lu::NONE {
            file_off(l, g_addr(l, g) - l.base)
        } else {
            0u64
        };
        lu::w32s(&mut h, [LC_MAIN, 24]);
        lu::w64s(&mut h, [entry, 0]);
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
    lu::p32(&mut h, 16, ncmds);
    lu::p32(&mut h, 20, sizeofcmds);
    img[0..h.len()].copy_from_slice(&h);
    sign(l, img, ident, sig_off, uuid_at, o.jobs);
}

fn hash_pages(img: &Vector<u8>, end: usize, pg0: usize, c: []mut u8) {
    let mut dg = [0u8; 32];
    for k in 0..c.len() / 32 {
        let a = 4096 * (pg0 + k);
        sha::digest(img.index_range(a..(a + 4096).min(end)), &mut dg);
        for i in 0..32usize {
            c[32 * k + i] = dg[i];
        }
    }
}

// The SHA-256 of each 4 KiB page of `img` below `end` into `out`: sequential for 1 job, else parallel.
fn page_hashes(img: &Vector<u8>, end: usize, jobs: u32, out: &mut Vector<u8>) {
    out.resize_default(32 * ((end + 4095) / 4096));
    if jobs == 1 {
        hash_pages(img, end, 0, out[0..out.len()]);
        return;
    }
    let base = out.as_ptr() as usize;
    parallel::chunks_mut(
        out[0..out.len()],
        32 * 64,
        |c: []mut u8| hash_pages(img, end, (c.as_ptr() as usize - base) / 32, c),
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
    let mut fk = Vector::<u64>::new();
    for k in f.sym0..f.sym0 + f.nsym {
        let y = l.syms[k as usize];
        if (y.ty & N_STAB) != 0 || (y.ty & N_TYPE) != N_SECT || !kept(l, k) {
            continue;
        }
        let sc = l.secs[part(l, f.sec0 + y.sect as u32 - 1, y.value) as usize];
        if code(sc) && sc.fold == lu::NONE {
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
        locs.push(OSym { name: ob::put_str(st, l.st.spell(y.name)), ty: N_FUN, sect: sect, desc: 0, value: a });
        locs.push(OSym { name: 1, ty: N_FUN, sect: 0, desc: 0, value: e - a });
        locs.push(OSym { name: 1, ty: N_ENSYM, sect: sect, desc: 0, value: e - a });
    }
    locs.push(OSym { name: 1, ty: N_SO, sect: 1, desc: 0, value: 0 });
}

fn put_osyms(tab: &mut Vector<u8>, v: &Vector<OSym>) {
    for i in 0..v.len() {
        let e = v[i];
        ob::w32(tab, e.name);
        tab.push(e.ty);
        tab.push(e.sect);
        ob::w16(tab, e.desc);
        ob::w64(tab, e.value);
    }
}

fn linkedit_cmd(h: &mut Vector<u8>, cmd: u32, off: u64, size: u64) {
    lu::w32s(h, [cmd, 16, off as u32, size as u32]);
}

fn dylib_cmd(h: &mut Vector<u8>, cmd: u32, name: str, cur: u32, compat: u32) {
    let size = lu::align_up(24 + name.len() as u64 + 1, 8) as u32;
    lu::w32s(h, [cmd, size, 24, 2, cur, compat]);
    ob::put_padded(h, name, (size - 24) as usize);
}

fn sign(l: &L, img: &mut Vector<u8>, ident: str, sig_off: u64, uuid_at: usize, jobs: u32) {
    let npages = (sig_off + 4095) / 4096;
    let id_off: u32 = 88;
    let hash_off = id_off + ident.len() as u32 + 1;
    let cd_len = hash_off + 32 * npages as u32;
    let mut s = Vector::<u8>::new();
    lu::w32s_be(
        &mut s,
        [
            0xFADE0CC0,
            20 + cd_len,
            1,
            0,
            20,
            0xFADE0C02,
            cd_len,
            0x20400,
            0x20002,
            hash_off,
            id_off,
            0,
            npages as u32,
            sig_off as u32,
        ],
    );
    s.extend_from_slice([32u8, 2, 0, 12]);
    lu::w32s_be(&mut s, [0, 0, 0, 0]);
    let text = &l.segs[ast::pick(l.kind == K_EXE, 1usize, 0usize)];
    lu::w64s_be(&mut s, [0, text.off, text.filesize, ast::pick(l.kind == K_EXE, 1u64, 0u64)]);
    let _ = ob::put_str(&mut s, ident);
    let end = sig_off as usize;
    let mut hashes = Vector::<u8>::new();
    page_hashes(img, end, jobs, &mut hashes);
    let mut dg = [0u8; 32];
    sha::digest(&hashes, &mut dg);
    for i in 0..16usize {
        img[uuid_at + i] = dg[i];
    }
    img[uuid_at + 6] = img[uuid_at + 6] & 0x0F | 0x40;
    img[uuid_at + 8] = img[uuid_at + 8] & 0x3F | 0x80;
    let pg = uuid_at / 4096;
    for q in pg..(uuid_at + 15) / 4096 + 1 {
        sha::digest(img.index_range(4096 * q..(4096 * q + 4096).min(end)), &mut dg);
        for i in 0..32usize {
            hashes[32 * q + i] = dg[i];
        }
    }
    s.extend_from_slice(&hashes);
    img.extend_from_slice(&s);
}

// ---- Mach-O relocation and chained-fixup bit-packing proofs ----

// `relocation_info` word 1: `symnum` [23:0], `pcrel` [24], `len` [26:25], `ext` [27], `ty` [31:28]
// partition all 32 bits cleanly.
lemma macho_reloc_word1_fields(symnum: u32, pcrel: bool, len: u32, ext: bool, ty: u32)
    requires symnum < 0x1000000 && len < 4 && ty < 16
    ensures ((symnum | pcrel as u32 << 24 | len << 25 | ext as u32 << 27 | ty << 28) & 0xFFFFFF) == symnum
    ensures ((symnum | pcrel as u32 << 24 | len << 25 | ext as u32 << 27 | ty << 28) >> 24 & 1) != 0 == pcrel
    ensures ((symnum | pcrel as u32 << 24 | len << 25 | ext as u32 << 27 | ty << 28) >> 25 & 3) == len
    ensures ((symnum | pcrel as u32 << 24 | len << 25 | ext as u32 << 27 | ty << 28) >> 27 & 1) != 0 == ext
    ensures (symnum | pcrel as u32 << 24 | len << 25 | ext as u32 << 27 | ty << 28) >> 28 == ty
{}

// `R_ADDEND`: 24-bit signed addend in `symnum` sign-extends to `[-2^23, 2^23 - 1]` and preserves its low
// 24 bits.
lemma macho_addend24_holds(symnum: u32)
    requires symnum < 0x1000000
    ensures (symnum << 8) as i32 >> 8 >= -8388608 && (symnum << 8) as i32 >> 8 < 8388608
    ensures (((symnum << 8) as i32 >> 8) as u32 & 0xFFFFFF) == symnum
{}

// `R_PAGEOFF12` load/store scale decoder: yields shift 0..4 for every instruction, matching 1/2/4/8/16-byte
// AArch64 unsigned-offset loads/stores and 0 for ADD.
lemma macho_pageoff12_shift_holds(insn: u32)
    ensures if (insn & 0x3B000000) == 0x39000000 {
        ast::pick((insn & 0x04800000) == 0x04800000, 4u32, insn >> 30)
    } else {
        0u32
    } <= 4
{}

// `R_TLVP_LOAD_PAGEOFF12`: rewrites LDR into `ADD Xd, Xn, #(t & 0xFFF)` with non-overlapping fields.
lemma macho_tlvp_add_holds(insn: u32, t: u64)
    ensures ((0x91000000u32 | (t & 0xFFF) as u32 << 10 | (insn >> 5 & 31) << 5 | insn & 31) & 31) == (insn & 31)
    ensures ((0x91000000u32 | (t & 0xFFF) as u32 << 10 | (insn >> 5 & 31) << 5 | insn & 31) >> 5 & 31) == (insn >> 5 & 31)
    ensures ((0x91000000u32 | (t & 0xFFF) as u32 << 10 | (insn >> 5 & 31) << 5 | insn & 31) >> 10 & 0xFFF) == (t & 0xFFF) as u32
{}

// Chained fixup pointer word (`DYLD_CHAINED_PTR_64_OFFSET`): rebase (`bind = 0`, target in [35:0], next
// delta in [62:51]) and bind (`bind = 1`, ordinal in [23:0], next in [62:51]) pack without overlap.
lemma macho_chained_ptr_holds(target: u64, imp: u32, next: u64)
    requires target < 1u64 << 36 && imp < 0x1000000 && next < 4096
    ensures ((target | next << 51) & 0xFFFFFFFFF) == target
    ensures ((target | next << 51) >> 51 & 0xFFF) == next
    ensures (target | next << 51) >> 63 == 0
    ensures ((imp as u64 | next << 51 | 1u64 << 63) & 0xFFFFFF) == imp as u64
    ensures ((imp as u64 | next << 51 | 1u64 << 63) >> 51 & 0xFFF) == next
    ensures (imp as u64 | next << 51 | 1u64 << 63) >> 63 == 1
{}
