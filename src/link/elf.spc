// The ELF linker for x86-64 and arm64 Linux: objects plus the system's shared libraries (glibc's, read
// for their exported symbols and versions) into a position-independent executable or a shared library.
// Imports bind at load (BIND_NOW): a call to an imported function goes through a stub that jumps through
// its GOT slot; a pointer in writable data is a dynamic relocation. The executable starts at its own
// `_start`, which calls glibc's `__libc_start_main` (version GLIBC_2.34, which runs the executable's
// initializers itself) with `main`. Thread-local accesses relax to the local-exec model in an
// executable and to initial-exec in a shared library, which exports its default-visibility globals and
// leaves what no input defines to the program that loads it. The image carries
// `.eh_frame` with its binary search table, the symbol table, the debug sections with their
// relocations applied, and the section headers.
import link::util as lu;
import utils::par as par;
import link::ar;
import driver::util as dutil;
import target::native as nat;
import utils::names as nm;
import std::platform::fs;
import ast::ast as ast;
import codegen::obj as ob;
import target::elf as *;

const NONE: u32 = 0xFFFFFFFF;

/// What a link produces: an executable, or a shared library (`soname` its name).
pub(package) const K_EXE: u8 = 0;
pub(package) const K_SHARED: u8 = 1;

/// A link: the objects, the libraries (`-l` names searched in `dirs`, then the system's directories
/// under `sysroot`), the output, the instruction set (`a64`: arm64, else x86-64), and whether to leave
/// out the symbol table and the debug sections (`strip`).
pub(package) struct Opts {
    pub(package) out: String,
    pub(package) kind: u8,
    pub(package) objs: Vector<String>,
    pub(package) libs: Vector<String>,
    pub(package) dirs: Vector<String>,
    pub(package) sysroot: String,
    pub(package) a64: bool,
    pub(package) strip: bool,
    pub(package) soname: String,
    pub(package) gc: bool, // drop the sections nothing reaches (`--gc-sections`, `collect`)
    pub(package) fold: bool, // one copy of identical functions whose address nothing takes (`--icf=safe`, with `gc`)
    /// A shared library's exports: None, every default-visibility global; else the globals named.
    pub(package) exports: Option<Set<String>>,
    pub(package) mem: *mut lu::Mem, // the objects held in memory (`lu::take_held`)
    pub(package) jobs: u32, // 1: the sections relocate in this thread, else on the task pool
}

const SHT_HASH: u32 = 5;
const SHT_DYNAMIC: u32 = 6;
const SHT_DYNSYM: u32 = 11;
const SHT_GROUP: u32 = 17;
const SHT_NOTE: u32 = 7;
const SHT_GNU_VERDEF: u32 = 0x6FFFFFFD;
const SHT_GNU_VERNEED: u32 = 0x6FFFFFFE;
const SHT_GNU_VERSYM: u32 = 0x6FFFFFFF;

const SHF_LINK_ORDER: u64 = 0x80;

const SHN_UNDEF: u32 = 0;
const SHN_ABS: u32 = 0xFFF1;
const SHN_COMMON: u32 = 0xFFF2;

const STB_LOCAL: u8 = 0;
const STB_GLOBAL: u8 = 1;
const STB_WEAK: u8 = 2;
const STT_NOTYPE: u8 = 0;
const STT_OBJECT: u8 = 1;
const STT_FUNC: u8 = 2;
const STT_SECTION: u8 = 3;
const STT_FILE: u8 = 4;
const STT_TLS: u8 = 6;
const STT_GNU_IFUNC: u8 = 10;
const STV_DEFAULT: u8 = 0;

const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_INTERP: u32 = 3;
const PT_NOTE: u32 = 4;
const PT_PHDR: u32 = 6;
const PT_TLS: u32 = 7;
const PT_GNU_EH_FRAME: u32 = 0x6474E550;
const PT_GNU_STACK: u32 = 0x6474E551;
const PT_GNU_RELRO: u32 = 0x6474E552;

const DT_NULL: u64 = 0;
const DT_NEEDED: u64 = 1;
const DT_HASH: u64 = 4;
const DT_STRTAB: u64 = 5;
const DT_SYMTAB: u64 = 6;
const DT_RELA: u64 = 7;
const DT_RELASZ: u64 = 8;
const DT_RELAENT: u64 = 9;
const DT_STRSZ: u64 = 10;
const DT_SYMENT: u64 = 11;
const DT_DEBUG: u64 = 21;
const DT_INIT_ARRAY: u64 = 25;
const DT_FINI_ARRAY: u64 = 26;
const DT_INIT_ARRAYSZ: u64 = 27;
const DT_FINI_ARRAYSZ: u64 = 28;
const DT_FLAGS: u64 = 30;
const DT_PREINIT_ARRAY: u64 = 32;
const DT_PREINIT_ARRAYSZ: u64 = 33;
const DT_RELACOUNT: u64 = 0x6FFFFFF9;
const DT_FLAGS_1: u64 = 0x6FFFFFFB;
const DT_VERSYM: u64 = 0x6FFFFFF0;
const DT_VERNEED: u64 = 0x6FFFFFFE;
const DT_VERNEEDNUM: u64 = 0x6FFFFFFF;
const DF_BIND_NOW: u64 = 8;
const DF_STATIC_TLS: u64 = 0x10;
const DT_SONAME: u64 = 14;
const DF_1_NOW: u64 = 1;
const DF_1_PIE: u64 = 0x08000000;

// x86-64 relocation types.
const X_GLOB_DAT: u32 = 6;
const X_RELATIVE: u32 = 8;
const X_GOTPCREL: u32 = 9;
const X_32S: u32 = 11;
const X_PC64: u32 = 24;
const X_TPOFF64: u32 = 18;

// arm64 relocation types.
const A_PREL64: u32 = 260;
const A_LD_PREL_LO19: u32 = 273;
const A_ADR_PREL_LO21: u32 = 274;
const A_TSTBR14: u32 = 279;
const A_CONDBR19: u32 = 280;
const A_TLSIE_ADR_GOTTPREL_PAGE21: u32 = 541;
const A_TLSIE_LD64_GOTTPREL_LO12_NC: u32 = 542;
const A_TLSLE_MOVW_TPREL_G2: u32 = 544;
const A_TLSLE_MOVW_TPREL_G0_NC: u32 = 548;
const A_TLSLE_ADD_TPREL_HI12: u32 = 549;
const A_TLSLE_ADD_TPREL_LO12: u32 = 550;
const A_TLSLE_ADD_TPREL_LO12_NC: u32 = 551;
const A_TLSLE_LDST8_TPREL_LO12: u32 = 552;
const A_TLSLE_LDST64_TPREL_LO12_NC: u32 = 559;
const A_TLSLE_LDST128_TPREL_LO12: u32 = 570;
const A_TLSLE_LDST128_TPREL_LO12_NC: u32 = 571;
const A_GLOB_DAT: u32 = 1025;
const A_RELATIVE: u32 = 1027;
const A_TLS_TPREL64: u32 = 1030;

// The system directories glibc's own linker searches, per instruction set.
const DIRS_X64: [str; 6] = [
    "/lib/x86_64-linux-gnu",
    "/usr/lib/x86_64-linux-gnu",
    "/lib64",
    "/usr/lib64",
    "/lib",
    "/usr/lib",
];
const DIRS_A64: [str; 6] = [
    "/lib/aarch64-linux-gnu",
    "/usr/lib/aarch64-linux-gnu",
    "/lib64",
    "/usr/lib64",
    "/lib",
    "/usr/lib",
];

// An input file: its bytes in the blob, its sections (one per section header) and symbols.
struct IFile {
    pub(package) path: u32,
    pub(package) at: usize,
    pub(package) sec0: u32,
    pub(package) sym0: u32,
    pub(package) nsym: u32,
}

// An input section: name (`sn` id), type, flags, alignment, size, its bytes in the blob, the index of the
// relocation section that applies to it (NONE: none), its linked section (`sh_link`, in its file), and
// where it lands. Garbage collection leaves a section nothing reaches not `live`, and gives a `.eh_frame`
// its records `L.eh[eh .. eh + neh]` (`eh` NONE: copied whole), `size` then their kept bytes. A section
// identical code folding left out (`fold_code`) is not `live` and lands where section `fold` does.
struct ISec {
    pub(package) file: u32,
    pub(package) name: u32,
    pub(package) ty: u32,
    pub(package) flags: u64,
    pub(package) align: u64,
    pub(package) size: u64,
    pub(package) off: usize,
    pub(package) rela: u32,
    pub(package) out: u32,
    pub(package) at: u64,
    pub(package) link: u32,
    pub(package) live: bool,
    pub(package) eh: u32,
    pub(package) neh: u32,
    pub(package) fold: u32,
}

// A record of an input `.eh_frame`: bytes `old .. old + len` (its length field included), at `new` in the
// section's kept bytes, NONE when dropped (a frame entry of a function the link drops, or a common entry
// no kept one names).
struct EhRec {
    pub(package) old: u32,
    pub(package) len: u32,
    pub(package) new: u32,
    pub(package) cie: bool,
}

// An input symbol.
struct ISym {
    pub(package) name: u32,
    pub(package) info: u8,
    pub(package) other: u8,
    pub(package) shndx: u32,
    pub(package) value: u64,
    pub(package) size: u64,
    pub(package) file: u32,
}

const G_UNDEF: u8 = 0;
const G_DEF: u8 = 1; // an object defines it: `sym`
const G_SHARED: u8 = 2; // library `lib` exports it, version `ver` of that library
const G_COMMON: u8 = 3; // tentative: `size` bytes aligned to `align`, at `at` of `.bss`
const G_SYNTH: u8 = 4; // the linker defines it: image address `at`

struct GSym {
    pub(package) name: u32,
    pub(package) kind: u8,
    pub(package) sym: u32,
    pub(package) lib: u32,
    pub(package) ver: u32, // `vers` index, NONE: unversioned
    pub(package) size: u64,
    pub(package) align: u64,
    pub(package) at: u64,
    pub(package) got: u32,
    pub(package) plt: u32,
    pub(package) dynix: u32, // `.dynsym` index
    pub(package) used: bool, // a kept relocation refers to it
    pub(package) strong: bool, // an object references it with a global (not weak) undefined symbol
    pub(package) func: bool,
}

// An output section.
struct OSec {
    pub(package) name: u32,
    pub(package) ty: u32,
    pub(package) flags: u64,
    pub(package) align: u64,
    pub(package) rank: u32,
    pub(package) size: u64,
    pub(package) addr: u64,
    pub(package) off: u64,
    pub(package) link: u32,
    pub(package) info: u32,
    pub(package) entsize: u64,
}

// A library: its name for DT_NEEDED and whether a symbol binds to it.
struct Lib {
    pub(package) soname: String,
    pub(package) used: bool,
}

// A symbol version a library defines: its library and name.
struct Ver {
    pub(package) lib: u32,
    pub(package) name: String,
    pub(package) index: u32, // `.gnu.version` index once needed (0: not needed)
}

// A dynamic relocation: at image address `at`, type `ty`, dynamic symbol `sym` (0: none), `addend`.
struct DRel {
    pub(package) at: u64,
    pub(package) ty: u32,
    pub(package) sym: u32,
    pub(package) addend: i64,
}

extend IFile as Copy {}
extend ISec as Copy {}
extend EhRec as Copy {}
extend ISym as Copy {}
extend GSym as Copy {}
extend OSec as Copy {}
extend DRel as Copy {}

struct L {
    pub(package) a64: bool,
    pub(package) page: u64,
    pub(package) files: Vector<IFile>,
    pub(package) paths: Vector<String>,
    pub(package) secs: Vector<ISec>,
    pub(package) syms: Vector<ISym>,
    pub(package) names: nm::Names,
    pub(package) sn: nm::Names,
    pub(package) glob: Vector<u32>,
    pub(package) gs: Vector<GSym>,
    pub(package) libs: Vector<Lib>,
    pub(package) vers: Vector<Ver>,
    pub(package) osecs: Vector<OSec>,
    pub(package) got: Vector<u32>, // per slot: its `gs` index
    pub(package) plt: Vector<u32>, // per stub: its `gs` index
    pub(package) drels: Vector<DRel>,
    pub(package) dyns: Vector<u32>, // `.dynsym` after the null entry: `gs` indices
    pub(package) skip: Vector<u64>, // relaxed sequences: (input section << 32 | offset) of each relocation they consume
    pub(package) eh: Vector<EhRec>, // the `.eh_frame` records garbage collection parsed (`ISec.eh`)
    pub(package) nfde: u32,
    pub(package) tls_start: u64,
    pub(package) tls_size: u64,
    pub(package) tls_align: u64,
    pub(package) o: Vector<u32>, // output section indices by role (`O_*`)
    pub(package) start_at: u64, // `_start`'s address
    pub(package) nph: u32, // program headers
    pub(package) shared: bool, // a shared library: no entry, exported symbols, thread-locals as initial-exec
    pub(package) lgot: Vector<u32>, // the GOT slots of local symbols (after `got`): their input symbols
    pub(package) lgot_slot: Map<u32, u32>, // input symbol -> its `lgot` slot
    pub(package) tls_keys: Vector<u64>, // a shared library's thread-local GOT slots (after `lgot`): their symbols
    pub(package) tls_slot: Map<u64, u32>, // symbol key (`tls_key`) -> slot
    pub(package) seq: Vector<u32>, // the input sections in the order the layout places them (`code_order`)
    pub(package) err: String,
}

// Output section roles.
const O_INTERP: usize = 0;
const O_HASH: usize = 1;
const O_DYNSYM: usize = 2;
const O_DYNSTR: usize = 3;
const O_VERSYM: usize = 4;
const O_VERNEED: usize = 5;
const O_RELA: usize = 6;
const O_EHHDR: usize = 7;
const O_EH: usize = 8;
const O_TEXT: usize = 9;
const O_PLT: usize = 10;
const O_DYNAMIC: usize = 11;
const O_GOT: usize = 12;
const O_BSS: usize = 13;
const O_NOTE: usize = 14;
const O_COUNT: usize = 15;

// The build-id note: its name ("GNU" and its terminator), its type and its descriptor's size, a content
// hash of the image.
const NT_GNU_BUILD_ID: u32 = 3;
const BUILD_ID_SIZE: u64 = 8;
const NOTE_SIZE: u64 = 16 + BUILD_ID_SIZE;

/// Link `o`. False with the reason in `err` when it fails.
pub(package) fn link(o: &Opts, err: &mut String) bool {
    let mut l = L {
        a64: o.a64,
        page: ast::pick(o.a64, 0x10000u64, 0x1000u64),
        files: Vector::<IFile>::new(),
        paths: Vector::<String>::new(),
        secs: Vector::<ISec>::new(),
        syms: Vector::<ISym>::new(),
        names: nm::Names::with_capacity(1 << 20, 1 << 14),
        sn: nm::Names::with_capacity(1 << 10, 1 << 6),
        glob: Vector::<u32>::new(),
        gs: Vector::<GSym>::new(),
        libs: Vector::<Lib>::new(),
        vers: Vector::<Ver>::new(),
        osecs: Vector::<OSec>::new(),
        got: Vector::<u32>::new(),
        plt: Vector::<u32>::new(),
        drels: Vector::<DRel>::new(),
        dyns: Vector::<u32>::new(),
        skip: Vector::<u64>::new(),
        eh: Vector::<EhRec>::new(),
        nfde: 0,
        tls_start: 0,
        tls_size: 0,
        tls_align: 1,
        o: Vector::<u32>::new(),
        start_at: 0,
        nph: 0,
        shared: o.kind == K_SHARED,
        lgot: Vector::<u32>::new(),
        lgot_slot: Map::<u32, u32>::new(),
        tls_keys: Vector::<u64>::new(),
        tls_slot: Map::<u64, u32>::new(),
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
    // The archives, positional and of the libraries, take part before the shared libraries.
    let mut ars = ar::Archives::new();
    for i in 0..o.objs.len() {
        let p = o.objs[i].as_str();
        let at = blob.len();
        let held = lu::take_held(o.mem, p, blob);
        if !held && ar::is_archive(p) {
            if !ars.add(nat::OBJ_ELF, p, &mut l.err) {
                return false;
            }
        } else if !held && !lu::read_input(p, blob, &mut l.err) || !parse_object(l, p, at, blob) {
            return false;
        }
    }
    let mut sos = Vector::<String>::new();
    if !lib_files(l, o, &mut sos, &mut ars) {
        return false;
    }
    // An executable's entry references `main` and glibc's start routine.
    let mut main = NONE;
    let mut lsm = NONE;
    if !l.shared {
        main = global(l, l.names.intern("main"));
        lsm = global(l, l.names.intern("__libc_start_main"));
        l.gs.index_mut(main as usize).used = true;
        l.gs.index_mut(lsm as usize).used = true;
    }
    if !resolve_objects(l, 0) || !ar::take_members(l, &mut ars, blob) {
        return false;
    }
    let b = blob.as_slice();
    if o.gc {
        collect(l, b, main, o.fold, o.jobs);
    }
    mark_used(l, b);
    if !load_libraries(l, &sos) || !finish_symbols(l) || !l.shared && !check_glibc(l, lsm) {
        return false;
    }
    if !scan(l, b, lsm) {
        return false;
    }
    layout(l, o, b);
    let end = file_end(l);
    let mut img = Vector::<u8>::new();
    img.resize_default(end as usize);
    if !apply(l, b, &mut img, o.jobs) {
        return false;
    }
    if !l.shared {
        write_start(l, main, lsm, &mut img);
    }
    write_synthetic(l, b, &mut img);
    finish(l, o, b, &mut img);
    build_id(l, &mut img);
    if !lu::write(&o.out, &img, 0o755) {
        l.err.format_into("cannot write '{}'", o.out.as_str());
        return false;
    }
    return true;
}

// The build-id note's descriptor: the content hash (`str_id`) of the complete image, taken while the
// descriptor is still zero. A reader of the file's head knows the image by it (`driver::util::exe_id`).
fn build_id(l: &L, img: &mut Vector<u8>) {
    let h = dutil::str_id(unsafe str::from_raw(img.as_ptr(), img.len()));
    lu::p64(img, l.osecs[l.o[O_NOTE] as usize].off as usize + 16, h);
}

extend L as ar::Members {
    fn globals(self: &Self) usize {
        return self.gs.len();
    }

    fn wanted(self: &Self, g: usize) bool {
        return self.gs[g].kind == G_UNDEF && self.gs[g].strong;
    }

    fn global_name(self: &Self, g: usize) str {
        return self.names.spell(self.gs[g].name);
    }

    fn enter_member(self: &mut Self, name: str, at: usize, blob: &mut Vector<u8>) bool {
        let f0 = self.files.len();
        return parse_object(self, name, at, blob) && resolve_objects(self, f0);
    }
}

// ---- input ----------------------------------------------------------------------------------------------

// Record the sections and symbols of the object at `at` of the blob, named `path`.
fn parse_object(l: &mut L, path: str, at: usize, blob: &Vector<u8>) bool {
    let b = blob.as_slice();
    let mach: u32 = ast::pick(l.a64, 183, 62);
    if b.len() - at < 64 || lu::r32(b, at) != 0x464C457F || b[at + 4] != 2 || lu::r16(b, at + 16) != 1 || lu::r16(
        b,
        at + 18,
    ) != mach {
        l.err.format_into("'{}' is not a 64-bit relocatable ELF object of the target", path);
        return false;
    }
    l.paths.push(String::from_str(path));
    let fi = l.files.len() as u32;
    let shoff = at + lu::r64(b, at + 0x28) as usize;
    let shnum = lu::r16(b, at + 0x3C) as usize;
    let shstr = lu::r16(b, at + 0x3E) as usize;
    let strs_at = at + lu::r64(b, shoff + 64 * shstr + 24) as usize;
    let sec0 = l.secs.len() as u32;
    let mut symtab: usize = 0;
    for k in 0..shnum {
        let h = shoff + 64 * k;
        let ty = lu::r32(b, h + 4);
        let name = l.sn.intern(lu::cstr(b[strs_at..b.len()], lu::r32(b, h) as usize));
        l.secs.push(
            ISec {
                file: fi,
                name: name,
                ty: ty,
                flags: lu::r64(b, h + 8),
                align: lu::r64(b, h + 48).max(1),
                size: lu::r64(b, h + 32),
                off: at + lu::r64(b, h + 24) as usize,
                rela: NONE,
                out: NONE,
                at: 0,
                link: lu::r32(b, h + 40),
                live: true,
                eh: NONE,
                neh: 0,
                fold: NONE,
            },
        );
        if ty == SHT_SYMTAB {
            symtab = h;
        }
    }
    // Each relocation section to the section it applies to.
    for k in 0..shnum {
        let h = shoff + 64 * k;
        if lu::r32(b, h + 4) == SHT_RELA {
            let target = lu::r32(b, h + 44);
            l.secs.index_mut((sec0 + target) as usize).rela = sec0 + k as u32;
        }
    }
    let sym0 = l.syms.len() as u32;
    let mut nsym: u32 = 0;
    if symtab != 0 {
        let so = at + lu::r64(b, symtab + 24) as usize;
        let n = lu::r64(b, symtab + 32) as usize / 24;
        let strh = shoff + 64 * lu::r32(b, symtab + 40) as usize;
        let st = at + lu::r64(b, strh + 24) as usize;
        for k in 0..n {
            let e = so + 24 * k;
            l.syms.push(
                ISym {
                    name: l.names.intern(lu::cstr(b[st..b.len()], lu::r32(b, e) as usize)),
                    info: b[e + 4],
                    other: b[e + 5],
                    shndx: lu::r16(b, e + 6),
                    value: lu::r64(b, e + 8),
                    size: lu::r64(b, e + 16),
                    file: fi,
                },
            );
        }
        nsym = n as u32;
    }
    l.files.push(IFile { path: (l.paths.len() - 1) as u32, at: at, sec0: sec0, sym0: sym0, nsym: nsym });
    return true;
}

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
                lib: NONE,
                ver: NONE,
                size: 0,
                align: 1,
                at: 0,
                got: NONE,
                plt: NONE,
                dynix: 0,
                used: false,
                strong: false,
                func: false,
            },
        );
        l.glob[id as usize] = l.gs.len() as u32;
    }
    return l.glob[id as usize] - 1;
}

const fn bind_of(y: ISym) u8 {
    return y.info >> 4;
}

const fn type_of(y: ISym) u8 {
    return y.info & 15;
}

// Enter every object's global symbols: a strong definition beats a weak one, two strong ones are an
// error; a tentative one takes the largest size.
fn resolve_objects(l: &mut L, from: usize) bool {
    for f in from..l.files.len() {
        let fl = l.files[f];
        for k in fl.sym0..fl.sym0 + fl.nsym {
            let y = l.syms[k as usize];
            if bind_of(y) == STB_LOCAL {
                continue;
            }
            let g = global(l, y.name);
            let mut gy = l.gs[g as usize];
            if y.shndx == SHN_UNDEF {
                if bind_of(y) == STB_GLOBAL {
                    gy.strong = true;
                }
                l.gs[g as usize] = gy;
                continue;
            }
            if y.shndx == SHN_COMMON {
                if gy.kind != G_DEF {
                    gy.kind = G_COMMON;
                    gy.size = gy.size.max(y.size);
                    gy.align = gy.align.max(y.value);
                }
                l.gs[g as usize] = gy;
                continue;
            }
            let weak = bind_of(y) == STB_WEAK;
            if gy.kind == G_DEF {
                if weak {
                    continue;
                }
                let prev = l.syms[gy.sym as usize];
                if bind_of(prev) != STB_WEAK {
                    l.err.format_into(
                        "duplicate symbol '{}' in '{}' and '{}'",
                        l.names.spell(y.name),
                        l.paths[l.files[prev.file as usize].path as usize].as_str(),
                        l.paths[fl.path as usize].as_str(),
                    );
                    return false;
                }
            }
            gy.kind = G_DEF;
            gy.sym = k;
            gy.func = type_of(y) == STT_FUNC;
            l.gs[g as usize] = gy;
        }
    }
    return true;
}

// ---- libraries ------------------------------------------------------------------------------------------

// The shared libraries `lib_files` found, in order; each one's exports bind the globals still undefined.
fn load_libraries(l: &mut L, sos: &Vector<String>) bool {
    for i in 0..sos.len() {
        if !load_so(l, &sos[i]) {
            return false;
        }
    }
    return true;
}

// The files of each `-l` library of link `o`, then of libc: shared libraries into `sos`, static ones into
// `ars`. A GNU ld script gives each file it names (its `AS_NEEDED` ones too: a library no symbol binds to
// gets no DT_NEEDED anyway).
fn lib_files(l: &mut L, o: &Opts, sos: &mut Vector<String>, ars: &mut ar::Archives) bool {
    // Each library once.
    let mut names = Vector::<String>::new();
    for i in 0..o.libs.len() + 1 {
        let nm = if i < o.libs.len() {
            o.libs[i].as_str()
        } else {
            "c"
        };
        let s = String::from_str(nm);
        if !names.contains(&s) {
            names.push(s);
        }
    }
    let mut ld = lib_dirs(o);
    let mut files = Vector::<String>::new();
    let mut taken = Vector::<String>::new();
    for i in 0..names.len() {
        let mut path = String::new();
        let kind = find(&mut ld, &names[i], &mut path);
        if kind == LIB_NONE {
            l.err.format_into("library not found: -l{}", names[i].as_str());
            return false;
        }
        files.truncate(0);
        if kind == LIB_SHARED && !script_files(o, &path, &mut files) {
            files.push(path);
        } else if kind == LIB_ARCHIVE {
            files.push(path);
        }
        for k in 0..files.len() {
            let f = files[k].as_str();
            // A file two libraries name (a script's, libc's) loads once.
            if taken.contains(&files[k]) {
                continue;
            }
            taken.push(files[k].clone());
            if ar::is_archive(f) {
                if !ars.add(nat::OBJ_ELF, f, &mut l.err) {
                    return false;
                }
            } else {
                sos.push(files[k].clone());
            }
        }
    }
    return true;
}

/// What `find_lib` finds.
pub(package) const LIB_NONE: u8 = 0;
pub(package) const LIB_SHARED: u8 = 1;
pub(package) const LIB_ARCHIVE: u8 = 2;

// The library directories of a link, in search order (its own, then the system's), each with its entries
// once `newest_version` listed it.
struct LibDirs {
    dirs: Vector<String>,
    ents: Vector<Option<Vector<String>>>,
}

// The library directories of link `o`.
fn lib_dirs(o: &Opts) LibDirs {
    let sys: []str = ast::pick(o.a64, DIRS_A64, DIRS_X64);
    let mut ld = LibDirs { dirs: Vector::<String>::new(), ents: Vector::<Option<Vector<String>>>::new() };
    for i in 0..o.dirs.len() {
        ld.dirs.push(o.dirs[i].clone());
    }
    for i in 0..sys.len() {
        ld.dirs.push(format("{}{}", o.sysroot.as_str(), sys[i]));
    }
    for _ in 0..ld.dirs.len() {
        ld.ents.push(None);
    }
    return ld;
}

/// Library `-l<name>` in directories `ld`, as glibc's linker searches: each directory for `lib<name>.so` (a
/// shared library or a GNU ld script), `lib<name>.so.<N>`, then `lib<name>.a`; its path into `path`.
fn find(ld: &mut LibDirs, name: str, path: &mut String) u8 {
    for d in 0..ld.dirs.len() {
        let so = format("{}/lib{}.so", ld.dirs[d].as_str(), name);
        if lu::is_file(&so) {
            path.clear();
            path.push_string(&so);
            return LIB_SHARED;
        }
        let v = newest_version(ld, d, name);
        if v.len() != 0 {
            path.clear();
            path.push_string(&v);
            return LIB_SHARED;
        }
        let a = format("{}/lib{}.a", ld.dirs[d].as_str(), name);
        if lu::is_file(&a) {
            path.clear();
            path.push_string(&a);
            return LIB_ARCHIVE;
        }
    }
    return LIB_NONE;
}

// The newest `lib<name>.so.<N>` of directory `d` of `ld` (the largest N), empty when none.
fn newest_version(ld: &mut LibDirs, d: usize, name: str) String {
    let mut best = String::new();
    let mut best_v: u64 = 0;
    if ld.ents[d].is_none() {
        let mut ents = Vector::<String>::new();
        let opened = fs::read_dir(&ld.dirs[d]);
        if opened.is_ok() {
            let mut rd = opened.unwrap();
            // Bounded by the directory's entries.
            while let Some(Ok(e)) = rd.next() {
                ents.push(String::from_str(e.name));
            }
        }
        ld.ents[d] = Some(ents);
    }
    let dir = ld.dirs[d].as_str();
    let ents = ld.ents[d].as_ref().unwrap();
    let pre = format("lib{}.so.", name);
    for k in 0..ents.len() {
        let en = ents[k].as_str();
        if !en.starts_with(&pre) {
            continue;
        }
        let rest = en.slice(pre.len(), en.len());
        let mut v: u64 = 0;
        let mut ok = rest.len() != 0;
        for i in 0..rest.len() {
            let c = rest.byte_at(i);
            if c < b'0' || c > b'9' {
                ok = false;
            } else if ok {
                v = v * 10 + (c - b'0') as u64;
            }
        }
        if ok && (best.len() == 0 || v > best_v) {
            best_v = v;
            best = format("{}/{}", dir, en);
        }
    }
    return best;
}

// The files GNU ld script `path` names into `out` (each absolute word ending in `.so`, `.so.<N>` or `.a`),
// under the sysroot of link `o` when the script is and the file is there (a cross C library's scripts name
// their files by full path); false when `path` is an ELF file, not a script.
fn script_files(o: &Opts, path: str, out: &mut Vector<String>) bool {
    let data = lu::read(path);
    if data.is_none() {
        return false;
    }
    let d = data.unwrap();
    if d.len() >= 4 && lu::r32(&d, 0) == 0x464C457F {
        return false;
    }
    let root = if o.sysroot.len() != 0 && path.starts_with(&o.sysroot) {
        o.sysroot.as_str()
    } else {
        ""
    };
    let t = unsafe str::from_raw(d.as_ptr(), d.len());
    let mut i: usize = 0;
    // Each step consumes one word.
    while i < t.len() {
        while i < t.len() && is_script_space(t.byte_at(i)) {
            i += 1;
        }
        let s = i;
        while i < t.len() && !is_script_space(t.byte_at(i)) {
            i += 1;
        }
        let w = t.slice(s, i);
        if w.starts_with("/") && (w.ends_with(".so") || w.contains(".so.") || w.ends_with(".a")) {
            let f = format("{}{}", root, w);
            if root.len() != 0 && !lu::is_file(&f) {
                out.push(String::from_str(w));
            } else {
                out.push(f);
            }
        }
    }
    return out.len() != 0;
}

const fn is_script_space(c: u8) bool {
    return c == b' ' || c == b'\n' || c == b'\t' || c == b'(' || c == b')';
}

// Load shared library `path`: its soname, its version definitions and its exported symbols; each export
// an undefined global takes binds it here, at the export's default version.
fn load_so(l: &mut L, path: str) bool {
    let data = lu::read(path);
    if data.is_none() {
        l.err.format_into("cannot read '{}'", path);
        return false;
    }
    let d = data.unwrap();
    let b = d.as_slice();
    if b.len() < 64 || lu::r32(b, 0) != 0x464C457F || lu::r16(b, 16) != 3 {
        l.err.format_into("'{}' is not an ELF shared library", path);
        return false;
    }
    let shoff = lu::r64(b, 0x28) as usize;
    let shnum = lu::r16(b, 0x3C) as usize;
    let mut dynsym: usize = 0;
    let mut versym: usize = 0;
    let mut verdef: usize = 0;
    let mut dynamic: usize = 0;
    for k in 0..shnum {
        let h = shoff + 64 * k;
        let ty = lu::r32(b, h + 4);
        if ty == SHT_DYNSYM {
            dynsym = h;
        } else if ty == SHT_GNU_VERSYM {
            versym = h;
        } else if ty == SHT_GNU_VERDEF {
            verdef = h;
        } else if ty == SHT_DYNAMIC {
            dynamic = h;
        }
    }
    if dynsym == 0 {
        l.err.format_into("'{}' has no dynamic symbol table", path);
        return false;
    }
    let strh = shoff + 64 * lu::r32(b, dynsym + 40) as usize;
    let st = lu::r64(b, strh + 24) as usize;
    let strs = b[st..b.len()];
    // The soname: DT_SONAME, else the file's name.
    let mut soname = String::from_str(lu::basename(path));
    if dynamic != 0 {
        let doff = lu::r64(b, dynamic + 24) as usize;
        let dn = lu::r64(b, dynamic + 32) as usize / 16;
        for k in 0..dn {
            if lu::r64(b, doff + 16 * k) == 14 {
                soname = String::from_str(lu::cstr(strs, lu::r64(b, doff + 16 * k + 8) as usize));
            }
        }
    }
    let lib = l.libs.len() as u32;
    l.libs.push(Lib { soname: soname, used: false });
    // Version definitions: index to `vers` entry.
    let mut vix = Vector::<u32>::new();
    if verdef != 0 {
        let mut p = lu::r64(b, verdef + 24) as usize;
        let n = lu::r32(b, verdef + 44) as usize;
        for _ in 0..n {
            let ndx = lu::r16(b, p + 4) as usize;
            let aux = p + lu::r32(b, p + 12) as usize;
            let vname = lu::cstr(strs, lu::r32(b, aux) as usize);
            while vix.len() <= ndx {
                vix.push(NONE);
            }
            vix[ndx] = l.vers.len() as u32;
            l.vers.push(Ver { lib: lib, name: String::from_str(vname), index: 0 });
            let next = lu::r32(b, p + 16) as usize;
            if next == 0 {
                break;
            }
            p += next;
        }
    }
    let so = lu::r64(b, dynsym + 24) as usize;
    let n = lu::r64(b, dynsym + 32) as usize / 24;
    let vs = if versym != 0 {
        lu::r64(b, versym + 24) as usize
    } else {
        0usize
    };
    for k in 1..n {
        let e = so + 24 * k;
        let shndx = lu::r16(b, e + 6);
        let bind = b[e + 4] >> 4;
        if shndx == SHN_UNDEF || bind == STB_LOCAL {
            continue;
        }
        let mut ver = NONE;
        if versym != 0 {
            let v = lu::r16(b, vs + 2 * k);
            // A hidden version is an old one: new links take the default.
            if (v & 0x8000) != 0 {
                continue;
            }
            if v as usize < vix.len() && v > 1 {
                ver = vix[v as usize];
            }
        }
        let id = l.names.find(lu::cstr(strs, lu::r32(b, e) as usize));
        if id < 0 || id as usize >= l.glob.len() || l.glob[id as usize] == 0 {
            continue;
        }
        let g = (l.glob[id as usize] - 1) as usize;
        if l.gs[g].kind == G_UNDEF {
            let y = l.gs.index_mut(g);
            y.kind = G_SHARED;
            y.lib = lib;
            y.ver = ver;
            y.func = (b[e + 4] & 15) == STT_FUNC || (b[e + 4] & 15) == STT_GNU_IFUNC;
        }
    }
    return true;
}

// The symbols no input defines: `__dso_handle` is the image itself (the key glibc's `__cxa_atexit` takes);
// a `__sc_zst_<A>` sentinel, a weak reference and any other undefined one are errors but for a weak one,
// which stays zero.
fn finish_symbols(l: &mut L) bool {
    let mut miss = lu::Missing::new();
    for g in 0..l.gs.len() {
        let gy = l.gs[g];
        if gy.kind != G_UNDEF {
            continue;
        }
        let s = l.names.spell(gy.name);
        if s == "__dso_handle" || s == "__ehdr_start" {
            l.gs.index_mut(g).kind = G_SYNTH;
            continue;
        }
        if !gy.used || !gy.strong {
            continue;
        }
        if l.shared {
            // The program that loads the library defines it; bound weakly, it does not stop the load.
            let m = l.gs.index_mut(g);
            m.kind = G_SHARED;
            m.lib = NONE;
            continue;
        }
        miss.add(s);
    }
    return miss.report(&mut l.err);
}

// glibc 2.34's `__libc_start_main` runs the executable's initializers itself; an older one leaves them to
// the C toolchain's start files.
fn check_glibc(l: &mut L, lsm: u32) bool {
    let gy = l.gs[lsm as usize];
    if gy.kind == G_SHARED && gy.ver != NONE {
        let v = l.vers[gy.ver as usize].name.as_str();
        if v.starts_with("GLIBC_2.") {
            let minor = v.slice(8, v.len());
            let mut m: u32 = 0;
            for i in 0..minor.len() {
                let c = minor.byte_at(i);
                if c < b'0' || c > b'9' {
                    break;
                }
                m = m * 10 + (c - b'0') as u32;
            }
            if m >= 34 {
                return true;
            }
        }
    }
    l.err.push_str("the C library is not glibc 2.34 or later: its `__libc_start_main` does not run the initializers");
    return false;
}

// ---- relocation scan ------------------------------------------------------------------------------------

// The global an input symbol refers to (NONE: a local symbol).
const fn gof(l: &L, k: u32) u32 {
    let y = l.syms[k as usize];
    if bind_of(y) == STB_LOCAL {
        return NONE;
    }
    return l.glob[y.name as usize] - 1;
}

// Whether input section `s` is part of the loaded image.
const fn alloc(s: ISec) bool {
    return (s.flags & SHF_ALLOC) != 0;
}

// Whether input section `s` is kept at all: loaded (and reached, under garbage collection), or debug
// information.
const fn kept(l: &L, s: ISec) bool {
    if s.ty == SHT_RELA || s.ty == SHT_SYMTAB || s.ty == SHT_STRTAB || s.ty == SHT_GROUP || s.ty == 0 {
        return false;
    }
    return alloc(s) && s.live || l.sn.spell(s.name).starts_with(".debug_");
}

// ---- garbage collection ---------------------------------------------------------------------------------

// Keep only the loaded sections a root reaches through relocations (`--gc-sections`, as lld does): the
// entry's `main` or a shared library's exported symbols, the initializer and finalizer lists, the notes
// and the sections marked to stay (`SHF_GNU_RETAIN`). A section linked to another (`SHF_LINK_ORDER`)
// stays with it. `.eh_frame` is no root: a frame entry stays when its function does, and keeps what it
// names (its language data), its common entry with it (`eh_records`). Each round marks a new section or
// ends the loop. With `fold`, the identical functions whose address nothing takes fold (`fold_code`) before
// the frame entries are kept: the roots and the relocations but a call's mark the taken ones.
fn collect(l: &mut L, b: []u8, main: u32, fold: bool, jobs: u32) {
    let mut work = Vector::<u32>::new();
    let mut taken = Vector::<bool>::new();
    if fold {
        taken.resize_default(l.secs.len());
    }
    let mut ehs = Vector::<u32>::new();
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if !alloc(sc) {
            continue;
        }
        let name = l.sn.spell(sc.name);
        if name == ".eh_frame" {
            ehs.push(s as u32);
            l.secs.index_mut(s).live = false;
            continue;
        }
        let root = sc.ty == SHT_INIT_ARRAY || sc.ty == SHT_FINI_ARRAY || sc.ty == SHT_PREINIT_ARRAY || sc.ty == SHT_NOTE || (sc.flags & SHF_GNU_RETAIN) != 0 || name.starts_with(
            ".ctors",
        ) || name.starts_with(".dtors") || name == ".init" || name == ".fini";
        l.secs.index_mut(s).live = root;
        if root {
            work.push(s as u32);
        }
    }
    if main != NONE {
        let gy = l.gs[main as usize];
        if gy.kind == G_DEF {
            reach_sym(l, gy.sym, &mut work);
            take(l, gy.sym, &mut taken);
        }
    }
    if l.shared {
        for g in 0..l.gs.len() {
            let gy = l.gs[g];
            if gy.kind == G_DEF && (l.syms[gy.sym as usize].other & 3) == STV_DEFAULT {
                reach_sym(l, gy.sym, &mut work);
                take(l, gy.sym, &mut taken);
            }
        }
    }
    // Each `.eh_frame` section's relocations by offset: a frame entry's take a binary search.
    let mut ix = Vector::<Vector<u64>>::with_capacity(ehs.len());
    for i in 0..ehs.len() {
        ix.push(rel_index(l, b, ehs[i]));
    }
    loop {
        while let Some(s) = work.pop() {
            reach_relocs(l, b, s, &mut work, &mut taken);
        }
        // Sections linked to a kept one, then the frame entries of the kept functions.
        for s in 0..l.secs.len() {
            let sc = l.secs[s];
            if alloc(sc) && !sc.live && (sc.flags & SHF_LINK_ORDER) != 0 && sc.link != 0 {
                let f = l.files[sc.file as usize];
                if l.secs[(f.sec0 + sc.link) as usize].live {
                    l.secs.index_mut(s).live = true;
                    work.push(s as u32);
                }
            }
        }
        for i in 0..ehs.len() {
            eh_reach(l, b, ehs[i], &ix[i], &mut work);
        }
        if work.len() == 0 {
            break;
        }
    }
    if fold {
        fold_code(l, b, &ehs, &ix, &taken, jobs);
    }
    for i in 0..ehs.len() {
        eh_records(l, b, ehs[i], &ix[i]);
    }
}

const NONE32: u32 = 0xFFFFFFFF;

// The relocations of section `s` as offset << 32 | index, sorted: by offset, then in their order.
fn rel_index(l: &L, b: []u8, s: u32) Vector<u64> {
    let sc = l.secs[s as usize];
    let mut ix = Vector::<u64>::new();
    if sc.rela == NONE {
        return ix;
    }
    let rs = l.secs[sc.rela as usize];
    let n = (rs.size / 24) as usize;
    ix.reserve(n);
    for i in 0..n {
        ix.push(rel_at(b, rs, i).off << 32 | i as u64);
    }
    ix.sort();
    return ix;
}

// The first entry of relocation index `ix` (`rel_index`) at offset `off` or after.
const fn first_at(ix: []u64, off: u64) usize {
    let mut lo: usize = 0;
    let mut hi = ix.len();
    // Each step halves the range: at most 64 steps.
    while lo < hi {
        let mid = (lo + hi) / 2;
        if ix[mid] >> 32 < off {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

// Mark live what the relocations of section `s` (index `ix`) at offsets `lo .. hi` refer to.
fn reach_range(l: &mut L, b: []u8, s: u32, ix: []u64, work: &mut Vector<u32>, lo: u64, hi: u64) {
    let sc = l.secs[s as usize];
    let rs = l.secs[sc.rela as usize];
    let f = l.files[sc.file as usize];
    for k in first_at(ix, lo)..ix.len() {
        if ix[k] >> 32 >= hi {
            break;
        }
        let r = rel_at(b, rs, (ix[k] & 0xFFFFFFFF) as usize);
        reach_sym(l, f.sym0 + r.sym, work);
    }
}

// Mark live what the relocations of section `s` refer to; with `taken` as long as the sections (folding),
// mark taken what a relocation other than a call refers to.
fn reach_relocs(l: &mut L, b: []u8, s: u32, work: &mut Vector<u32>, taken: &mut Vector<bool>) {
    let sc = l.secs[s as usize];
    if sc.rela == NONE {
        return;
    }
    let rs = l.secs[sc.rela as usize];
    let f = l.files[sc.file as usize];
    let n = (rs.size / 24) as usize;
    for i in 0..n {
        let r = rel_at(b, rs, i);
        reach_sym(l, f.sym0 + r.sym, work);
        if !call_rel(l, r.ty) {
            take(l, f.sym0 + r.sym, taken);
        }
    }
}

// Whether relocation type `ty` is a call's or a jump's, which takes no address.
const fn call_rel(l: &L, ty: u32) bool {
    return ast::pick(l.a64, ty == R_AARCH64_CALL26 || ty == R_AARCH64_JUMP26, ty == R_X86_64_PLT32);
}

// Mark the section that defines symbol `k` taken, when `taken` is in use.
const fn take(l: &L, k: u32, taken: &mut Vector<bool>) {
    if taken.len() != 0 {
        let s = def_section(l, k);
        if s != NONE32 {
            taken[s as usize] = true;
        }
    }
}

// ---- identical code folding -----------------------------------------------------------------------------

// Fold each live code section into the first identical one (`lu::fold`), as LLD's `--icf=safe` does: the
// sections whose address nothing takes (`taken`), so no two functions a program can tell apart by address
// share one. A section's key holds its output section, flags and alignment. One whose frame entry names
// language data, whose common entry names a personality routine, or that a section follows
// (`SHF_LINK_ORDER`) stays: its unwinding or its metadata is its own. A folded section's frame entry goes
// (`eh_records`): its copy's describes the same code. `.eh_frame` sections `ehs`, their relocation indexes
// `ix`.
fn fold_code(l: &mut L, b: []u8, ehs: &Vector<u32>, ix: &Vector<Vector<u64>>, taken: &Vector<bool>, jobs: u32) {
    let ns = l.secs.len();
    let mut cand = Vector::<bool>::new();
    cand.resize_default(ns);
    let mut nc: u32 = 0;
    for s in 0..ns {
        let sc = l.secs[s];
        if !taken[s] && sc.live && alloc(sc) && (sc.flags & SHF_EXECINSTR) != 0 && sc.ty == SHT_PROGBITS && sc.size != 0 {
            cand[s] = true;
            nc += 1;
        }
    }
    if nc < 2 {
        return;
    }
    for s in 0..ns {
        let sc = l.secs[s];
        if alloc(sc) && (sc.flags & SHF_LINK_ORDER) != 0 && sc.link != 0 {
            cand[(l.files[sc.file as usize].sec0 + sc.link) as usize] = false;
        }
    }
    for i in 0..ehs.len() {
        let sc = l.secs[ehs[i] as usize];
        let x = ix[i].as_slice();
        let mut p: usize = 0;
        let end = sc.size as usize;
        // Each step reads one record.
        while p + 8 <= end {
            let len = lu::r32(b, sc.off + p) as usize;
            if len == 0 || len == 0xFFFFFFFF {
                break;
            }
            let id = lu::r32(b, sc.off + p + 4) as usize;
            if id != 0 && id <= p + 4 {
                let fs = reloc_section(l, b, ehs[i], x, (p + 8) as u64);
                let cie = p + 4 - id;
                let cend = cie + 4 + lu::r32(b, sc.off + cie) as usize;
                // Past the function's start: the language data; in the common entry: the personality.
                let own = first_at(x, (p + 9) as u64) < first_at(x, (p + 4 + len) as u64);
                let personality = first_at(x, cie as u64) < first_at(x, cend as u64);
                if fs != NONE32 && (own || personality) {
                    cand[fs as usize] = false;
                }
            }
            p += 4 + len;
        }
    }
    // The candidates' keys and bytes hashed; only those that share a hash with another stay candidates.
    let mut all = Vector::<lu::FoldPart>::new();
    for s in 0..ns {
        if !cand[s] {
            continue;
        }
        let sc = l.secs[s];
        let mut rank: u32 = 0;
        let name = out_name(l, sc, &mut rank);
        let mut key = (sc.flags ^ sc.align << 40 ^ rank as u64 << 20).wrapping_mul(0x9E3779B97F4A7C15);
        for c in name.bytes() {
            key = (key ^ c as u64).wrapping_mul(0x100000001B3);
        }
        all.push(lu::FoldPart { at: sc.off, len: sc.size as usize, key: key, hash: 0, r0: s as u32, rn: 0 });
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
    // Per input section, its index among the candidates plus 1 (0: none).
    let mut ci = Vector::<u32>::new();
    ci.resize_default(ns);
    let mut ps = Vector::<lu::FoldPart>::new();
    for i in 0..all.len() {
        if shared[i] {
            ci[all[i].r0 as usize] = ps.len() as u32 + 1;
            ps.push(all[i]);
        }
    }
    // The candidates' relocations, their targets as candidates, globals (a library's may be another's at run
    // time) or places.
    let mut rs = Vector::<lu::FoldRel>::new();
    for i in 0..ps.len() {
        let s = ps[i].r0 as usize;
        let sc = l.secs[s];
        let f = l.files[sc.file as usize];
        let r0 = rs.len() as u32;
        if sc.rela != NONE {
            let ra = l.secs[sc.rela as usize];
            for j in 0..(ra.size / 24) as usize {
                let r = rel_at(b, ra, j);
                let k = f.sym0 + r.sym;
                let mut fr = lu::FoldRel {
                    off: r.off as u32,
                    kind: r.ty,
                    part: lu::FOLD_NONE,
                    tgt: 0,
                    val: r.addend as u64,
                };
                let g = gof(l, k);
                let y = l.syms[k as usize];
                let d = def_section(l, k);
                if d != NONE32 && ci[d as usize] != 0 {
                    // A candidate's global is no library's export (each one is taken): its definition counts.
                    let dk = if g != NONE {
                        l.gs[g as usize].sym
                    } else {
                        k
                    };
                    fr.part = ci[d as usize] - 1;
                    fr.val = l.syms[dk as usize].value.wrapping_add(r.addend as u64);
                } else if g != NONE {
                    fr.tgt = lu::FOLD_GLOBAL | g as u64;
                } else if y.shndx == SHN_ABS {
                    fr.tgt = lu::FOLD_ABS;
                    fr.val = y.value.wrapping_add(r.addend as u64);
                } else if d != NONE32 {
                    fr.tgt = lu::FOLD_SECTION | d as u64;
                    fr.val = y.value.wrapping_add(r.addend as u64);
                } else {
                    // A local symbol in no section of the image: itself.
                    fr.tgt = lu::FOLD_SECTION | 1u64 << 31 | k as u64;
                }
                rs.push(fr);
            }
        }
        let pi = ps.index_mut(i);
        pi.r0 = r0;
        pi.rn = rs.len() as u32 - r0;
    }
    let into = lu::fold(&ps, &rs, b);
    let mut idx = Vector::<u32>::with_capacity(ps.len());
    for s in 0..ns {
        if ci[s] != 0 {
            idx.push(s as u32);
        }
    }
    for i in 0..into.len() {
        if into[i] != lu::FOLD_NONE {
            let ms = l.secs.index_mut(idx[i] as usize);
            ms.live = false;
            ms.fold = idx[into[i] as usize];
        }
    }
}

// The input section that symbol `k` (through its global) is defined in, or NONE32 when it is undefined or
// absolute.
const fn def_section(l: &L, k: u32) u32 {
    let mut d = k;
    let g = gof(l, k);
    if g != NONE {
        if l.gs[g as usize].kind != G_DEF {
            return NONE32;
        }
        d = l.gs[g as usize].sym;
    }
    let y = l.syms[d as usize];
    if y.shndx == SHN_UNDEF || y.shndx >= 0xFF00 {
        return NONE32;
    }
    return l.files[y.file as usize].sec0 + y.shndx;
}

// Mark live the section that defines symbol `k` (a global: its definition).
fn reach_sym(l: &mut L, k: u32, work: &mut Vector<u32>) {
    let s = def_section(l, k);
    if s == NONE32 {
        return;
    }
    let sc = l.secs[s as usize];
    if alloc(sc) && !sc.live && l.sn.spell(sc.name) != ".eh_frame" {
        l.secs.index_mut(s as usize).live = true;
        work.push(s);
    }
}

// The section the first relocation at offset `off` of section `s` (index `ix`) refers to (NONE32: none,
// or no relocation there).
const fn reloc_section(l: &L, b: []u8, s: u32, ix: []u64, off: u64) u32 {
    let k = first_at(ix, off);
    if k < ix.len() && ix[k] >> 32 == off {
        let sc = l.secs[s as usize];
        let rs = l.secs[sc.rela as usize];
        let f = l.files[sc.file as usize];
        let r = rel_at(b, rs, (ix[k] & 0xFFFFFFFF) as usize);
        return def_section(l, f.sym0 + r.sym);
    }
    return NONE32;
}

// Each frame entry of `.eh_frame` section `e` whose function is live keeps what its relocations name and
// its common entry's (the personality routine). Each record is read once per round.
fn eh_reach(l: &mut L, b: []u8, e: u32, ix: []u64, work: &mut Vector<u32>) {
    let sc = l.secs[e as usize];
    let mut p: usize = 0;
    let end = sc.size as usize;
    while p + 8 <= end {
        let len = lu::r32(b, sc.off + p) as usize;
        if len == 0 || len == 0xFFFFFFFF {
            break;
        }
        let id = lu::r32(b, sc.off + p + 4) as usize;
        if id != 0 && id <= p + 4 {
            let fs = reloc_section(l, b, e, ix, (p + 8) as u64);
            if fs != NONE32 && l.secs[fs as usize].live {
                reach_range(l, b, e, ix, work, (p + 12) as u64, (p + 4 + len) as u64);
                let cie = p + 4 - id;
                reach_range(l, b, e, ix, work, cie as u64, cie as u64 + 4 + lu::r32(b, sc.off + cie) as u64);
            }
        }
        p += 4 + len;
    }
}

// The records of `.eh_frame` section `e` into `L.eh`: the frame entries of live functions, the common
// entries they name and a terminator stay, packed from the section's start; the section's size becomes
// theirs, and it stays out when no entry is left. A frame entry's common entry precedes it.
fn eh_records(l: &mut L, b: []u8, e: u32, ix: []u64) {
    let sc = l.secs[e as usize];
    let first = l.eh.len() as u32;
    let mut p: usize = 0;
    let end = sc.size as usize;
    // Each step reads one record.
    while p + 4 <= end {
        let len = lu::r32(b, sc.off + p) as usize;
        if len == 0 {
            l.eh.push(EhRec { old: p as u32, len: 4, new: 0, cie: false });
            break;
        }
        let cie = lu::r32(b, sc.off + p + 4) == 0;
        let mut keep = false;
        if !cie {
            let fs = reloc_section(l, b, e, ix, (p + 8) as u64);
            keep = fs == NONE32 || l.secs[fs as usize].live;
        }
        l.eh.push(EhRec { old: p as u32, len: (4 + len) as u32, new: ast::pick(keep, 0u32, NONE32), cie: cie });
        p += 4 + len;
    }
    let last = l.eh.len() as u32;
    for i in first..last {
        let r = l.eh[i as usize];
        if r.cie || r.len == 4 || r.new == NONE32 {
            continue;
        }
        let j = eh_find(l, first, last, r.old + 4 - lu::r32(b, sc.off + r.old as usize + 4));
        if j != NONE32 {
            l.eh.index_mut(j as usize).new = 0;
        }
    }
    let mut size: u32 = 0;
    let mut any = false;
    for i in first..last {
        let r = l.eh[i as usize];
        if r.new != NONE32 {
            l.eh.index_mut(i as usize).new = size;
            size += r.len;
            any = any || r.len != 4;
        }
    }
    let ms = l.secs.index_mut(e as usize);
    ms.eh = first;
    ms.neh = last - first;
    ms.size = size;
    ms.live = any;
}

// The record of `L.eh[first .. last]` that holds offset `off` of its section (NONE32: none).
const fn eh_find(l: &L, first: u32, last: u32, off: u32) u32 {
    if first == last || off < l.eh[first as usize].old {
        return NONE32;
    }
    let mut lo = first;
    let mut hi = last;
    while hi - lo > 1 {
        let mid = (lo + hi) / 2;
        if l.eh[mid as usize].old <= off {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let r = l.eh[lo as usize];
    return ast::pick(off < r.old + r.len, lo, NONE32);
}

// One relocation of a section: offset, type, symbol (file-relative), addend.
struct Rel {
    pub(package) off: u64,
    pub(package) ty: u32,
    pub(package) sym: u32,
    pub(package) addend: i64,
}

extend Rel as Copy {}

const fn rel_at(b: []u8, rs: ISec, i: usize) Rel {
    let e = rs.off + 24 * i;
    let info = lu::r64(b, e + 8);
    return Rel {
        off: lu::r64(b, e),
        ty: (info & 0xFFFFFFFF) as u32,
        sym: (info >> 32) as u32,
        addend: lu::r64(b, e + 16) as i64,
    };
}

// Mark the relocation at `off` of input section `s` consumed by a relaxed sequence.
fn skip_rel(l: &mut L, s: u32, off: u64) {
    l.skip.push(s as u64 << 32 | off);
}

const fn skipped(l: &L, s: u32, off: u64) bool {
    return l.skip.binary_search(&(s as u64 << 32 | off)).is_ok();
}

// The globals the kept relocations refer to; a relaxed thread-local sequence's call of `__tls_get_addr` is
// no reference.
fn mark_used(l: &mut L, b: []u8) {
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if sc.rela == NONE || !kept(l, sc) {
            continue;
        }
        let rs = l.secs[sc.rela as usize];
        let n = (rs.size / 24) as usize;
        for i in 0..n {
            let r = rel_at(b, rs, i);
            if r.ty == R_X86_64_TLSGD && !l.a64 {
                // data16 lea x@tlsgd(%rip), %rdi; data16 data16 rex.W call __tls_get_addr@PLT: the call's
                // relocation is 8 bytes on.
                skip_rel(l, s as u32, r.off + 8);
            }
        }
    }
    l.skip.sort();
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if sc.rela == NONE || !kept(l, sc) {
            continue;
        }
        let rs = l.secs[sc.rela as usize];
        let f = l.files[sc.file as usize];
        let n = (rs.size / 24) as usize;
        for i in 0..n {
            let r = rel_at(b, rs, i);
            if skipped(l, s as u32, r.off) {
                continue;
            }
            let g = gof(l, f.sym0 + r.sym);
            if g != NONE {
                l.gs.index_mut(g as usize).used = true;
            }
        }
    }
}

// What each kept relocation needs: a GOT slot, a stub, a dynamic relocation; relaxed thread-local
// sequences drop their call of `__tls_get_addr`.
fn scan(l: &mut L, b: []u8, lsm: u32) bool {
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if sc.rela == NONE || !kept(l, sc) {
            continue;
        }
        let rs = l.secs[sc.rela as usize];
        let f = l.files[sc.file as usize];
        let n = (rs.size / 24) as usize;
        for i in 0..n {
            let r = rel_at(b, rs, i);
            if skipped(l, s as u32, r.off) {
                continue;
            }
            let k = f.sym0 + r.sym;
            let g = gof(l, k);
            if g == NONE && tls_ie(l, r.ty) {
                tls_slot(l, g, k);
                continue;
            }
            let op = if r.off >= 2 {
                b[sc.off + r.off as usize - 2] as u16 << 8 | b[sc.off + r.off as usize - 1] as u16
            } else {
                0u16
            };
            if call_relaxes(l, g, r, op) {
                if g != NONE {
                    l.gs.index_mut(g as usize).used = true;
                }
                continue;
            }
            if g == NONE {
                if alloc(sc) && (sc.flags & SHF_WRITE) != 0 && (r.ty == R_X86_64_64 && !l.a64 || r.ty == R_AARCH64_ABS64 && l.a64) {
                    l.drels.push(DRel { at: 0, ty: 0, sym: 0, addend: 0 });
                } else if is_got(l, r.ty) && l.lgot_slot.get(&k).is_none() {
                    let n = l.lgot.len() as u32;
                    let _ = l.lgot_slot.insert(k, n);
                    l.lgot.push(k);
                }
                continue;
            }
            l.gs.index_mut(g as usize).used = true;
            let shared = l.gs[g as usize].kind == G_SHARED;
            if tls_ie(l, r.ty) {
                tls_slot(l, g, k);
            } else if is_got(l, r.ty) {
                need_got(l, g);
            } else if (r.ty == R_X86_64_PLT32 && !l.a64 || (r.ty == R_AARCH64_CALL26 || r.ty == R_AARCH64_JUMP26) && l.a64) && shared {
                if l.gs[g as usize].plt == NONE {
                    l.gs.index_mut(g as usize).plt = l.plt.len() as u32;
                    l.plt.push(g);
                    need_got(l, g);
                }
            } else if (r.ty == R_X86_64_64 && !l.a64 || r.ty == R_AARCH64_ABS64 && l.a64) && alloc(sc) {
                if (sc.flags & SHF_WRITE) == 0 {
                    l.err.format_into(
                        "'{}': an absolute address in read-only section {}",
                        l.paths[f.path as usize].as_str(),
                        l.sn.spell(sc.name),
                    );
                    return false;
                }
                l.drels.push(DRel { at: 0, ty: 0, sym: 0, addend: 0 });
            } else if shared && alloc(sc) {
                l.err.format_into(
                    "'{}': relocation type {} to '{}', which a library defines",
                    l.paths[f.path as usize].as_str(),
                    r.ty,
                    l.names.spell(l.gs[g as usize].name),
                );
                return false;
            }
        }
    }
    if !l.shared {
        need_got(l, lsm);
    }
    // The binding of each used import; its library is needed.
    for g in 0..l.gs.len() {
        let gy = l.gs[g];
        if gy.kind == G_SHARED && gy.used && gy.lib != NONE {
            l.libs.index_mut(gy.lib as usize).used = true;
            if gy.ver != NONE {
                l.vers.index_mut(gy.ver as usize).index = 1;
            }
        }
    }
    return true;
}

// Whether relocation `ty` starts a thread-local sequence a shared library relaxes to initial-exec.
const fn tls_ie(l: &L, ty: u32) bool {
    return l.shared && (ty == R_X86_64_TLSGD && !l.a64 || (ty == R_AARCH64_TLSDESC_ADR_PAGE21 || ty == A_TLSIE_ADR_GOTTPREL_PAGE21) && l.a64);
}

// The key of thread-local symbol `k` (global `g`, or NONE for a local one).
const fn tls_key(g: u32, k: u32) u64 {
    if g != NONE {
        return 1u64 << 63 | g as u64;
    }
    return k;
}

fn tls_slot(l: &mut L, g: u32, k: u32) {
    let key = tls_key(g, k);
    if l.tls_slot.get(&key).is_none() {
        let n = l.tls_keys.len() as u32;
        let _ = l.tls_slot.insert(key, n);
        l.tls_keys.push(key);
    }
}

// The address of the GOT slot that holds the thread pointer offset of thread-local symbol `k`.
fn tls_got_addr(l: &L, k: u32) u64 {
    let slot = *l.tls_slot.get(&tls_key(gof(l, k), k)).unwrap();
    return l.osecs[l.o[O_GOT] as usize].addr + 8 * (l.got.len() + l.lgot.len() + slot as usize) as u64;
}

// The GOT slot of the target of relocation symbol `k` (global `g`, or NONE for a local one).
fn slot_addr(l: &L, g: u32, k: u32) u64 {
    if g != NONE {
        return got_addr(l, g);
    }
    return l.osecs[l.o[O_GOT] as usize].addr + 8 * (l.got.len() as u64 + (*l.lgot_slot.get(&k).unwrap()) as u64);
}

// Whether x86-64 relocation `r` against global `g` (NONE: a local symbol) is a call through a GOT slot,
// `call *x@GOTPCREL(%rip)` (`op` its two opcode bytes), of a function the output defines and no library
// may replace: it becomes `addr32 call x` (the psABI's relaxation), which needs no slot.
const fn call_relaxes(l: &L, g: u32, r: Rel, op: u16) bool {
    if l.a64 || r.ty != R_X86_64_GOTPCRELX || op != 0xFF15 {
        return false;
    }
    return g == NONE || l.gs[g as usize].kind == G_DEF && !(l.shared && exported(l, g));
}

const fn is_got(l: &L, ty: u32) bool {
    if l.a64 {
        return ty == R_AARCH64_ADR_GOT_PAGE || ty == R_AARCH64_LD64_GOT_LO12_NC;
    }
    return ty == X_GOTPCREL || ty == R_X86_64_GOTPCRELX || ty == R_X86_64_REX_GOTPCRELX;
}

fn need_got(l: &mut L, g: u32) {
    if l.gs[g as usize].got == NONE {
        l.gs.index_mut(g as usize).got = l.got.len() as u32;
        l.got.push(g);
    }
}

// ---- layout ---------------------------------------------------------------------------------------------

// The output section named `name`, added when new.
fn out_section(l: &mut L, name: str, ty: u32, flags: u64, rank: u32) u32 {
    let id = l.sn.intern(name);
    for i in 0..l.osecs.len() {
        if l.osecs[i].name == id {
            return i as u32;
        }
    }
    l.osecs.push(
        OSec {
            name: id,
            ty: ty,
            flags: flags,
            align: 1,
            rank: rank,
            size: 0,
            addr: 0,
            off: 0,
            link: 0,
            info: 0,
            entsize: 0,
        },
    );
    return (l.osecs.len() - 1) as u32;
}

// An input section's output name and its rank: the order within the image, which groups the segments.
// R: headers, dynamic linking tables, read-only data, unwind tables; RX: code; RW (relro): thread-local
// templates, initializer arrays, read-only-after-relocation data, the dynamic section, the GOT; RW: data,
// then zero-filled data; then the sections the image does not load.
const fn out_name<'a>(l: &'a L, s: ISec, rank: &mut u32) str<'a> {
    let n = l.sn.spell(s.name);
    if !alloc(s) {
        *rank = 900;
        return n;
    }
    if (s.flags & SHF_TLS) != 0 {
        if s.ty == SHT_NOBITS {
            *rank = 410;
            return ".tbss";
        }
        *rank = 400;
        return ".tdata";
    }
    if (s.flags & SHF_EXECINSTR) != 0 {
        *rank = 300;
        return if n.starts_with(".text") {
            ".text"
        } else {
            n
        };
    }
    if s.ty == SHT_INIT_ARRAY || n.starts_with(".init_array") {
        *rank = 420;
        return ".init_array";
    }
    if s.ty == SHT_FINI_ARRAY || n.starts_with(".fini_array") {
        *rank = 421;
        return ".fini_array";
    }
    if s.ty == SHT_PREINIT_ARRAY {
        *rank = 419;
        return ".preinit_array";
    }
    if n == ".eh_frame" {
        *rank = 210;
        return n;
    }
    if (s.flags & SHF_WRITE) == 0 {
        *rank = 100;
        return if n.starts_with(".rodata") {
            ".rodata"
        } else {
            n
        };
    }
    if n.starts_with(".data.rel.ro") {
        *rank = 430;
        return ".data.rel.ro";
    }
    if s.ty == SHT_NOBITS {
        *rank = 600;
        return if n.starts_with(".bss") {
            ".bss"
        } else {
            n
        };
    }
    *rank = 500;
    return if n.starts_with(".data") {
        ".data"
    } else {
        n
    };
}

// The segment of rank `r`: 0 R, 1 RX, 2 RW relro, 3 RW, 4 not loaded.
const fn seg_of(r: u32) u32 {
    if r < 300 {
        return 0;
    }
    if r < 400 {
        return 1;
    }
    if r < 500 {
        return 2;
    }
    return ast::pick(r < 900, 3, 4);
}

fn layout(l: &mut L, o: &Opts, b: []u8) {
    for _ in 0..O_COUNT {
        l.o.push(NONE);
    }
    if !l.shared {
        role(l, O_INTERP, ".interp", SHT_PROGBITS, SHF_ALLOC, 10);
    }
    // After `.interp`, in the first page, where a reader of the file's head finds it.
    role(l, O_NOTE, ".note.gnu.build-id", SHT_NOTE, SHF_ALLOC, 10);
    set(l, O_NOTE, NOTE_SIZE, 4, 0);
    role(l, O_HASH, ".hash", SHT_HASH, SHF_ALLOC, 11);
    role(l, O_DYNSYM, ".dynsym", SHT_DYNSYM, SHF_ALLOC, 12);
    role(l, O_DYNSTR, ".dynstr", SHT_STRTAB, SHF_ALLOC, 13);
    role(l, O_VERSYM, ".gnu.version", SHT_GNU_VERSYM, SHF_ALLOC, 14);
    role(l, O_VERNEED, ".gnu.version_r", SHT_GNU_VERNEED, SHF_ALLOC, 15);
    role(l, O_RELA, ".rela.dyn", SHT_RELA, SHF_ALLOC, 16);
    role(l, O_TEXT, ".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, 300);
    if l.plt.len() != 0 {
        role(l, O_PLT, ".plt", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, 310);
    }
    role(l, O_DYNAMIC, ".dynamic", SHT_DYNAMIC, SHF_ALLOC | SHF_WRITE, 440);
    role(l, O_GOT, ".got", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, 450);
    // `_start` leads the code.
    let text = l.o[O_TEXT] as usize;
    l.osecs.index_mut(text).size = if l.shared {
        0u64
    } else {
        start_size(l.a64)
    };
    l.osecs.index_mut(text).align = 16;
    let mut has_eh = false;
    // The last input's output section and its name: the next input of that name joins it.
    let mut prev = String::new();
    let mut prev_o = NONE;
    l.seq = code_order(l, b);
    for i in 0..l.seq.len() {
        let s = l.seq[i] as usize;
        let sc = l.secs[s];
        if !kept(l, sc) || l.sn.spell(sc.name) == ".note.GNU-stack" {
            continue;
        }
        let mut rank: u32 = 0;
        let o = if prev_o != NONE && out_name(l, sc, &mut rank) == prev.as_str() {
            prev_o
        } else {
            let name = String::from_str(out_name(l, sc, &mut rank));
            let ty = ast::pick(sc.ty == SHT_X86_64_UNWIND, SHT_PROGBITS, sc.ty);
            prev_o = out_section(l, &name, ty, sc.flags & (SHF_ALLOC | SHF_WRITE | SHF_EXECINSTR | SHF_TLS), rank);
            has_eh = has_eh || name.as_str() == ".eh_frame";
            prev = name;
            prev_o
        };
        let os = l.osecs.index_mut(o as usize);
        os.align = os.align.max(sc.align);
        os.size = lu::align_up(os.size, sc.align);
        let at = os.size;
        os.size += sc.size;
        let ms = l.secs.index_mut(s);
        ms.out = o;
        ms.at = at;
    }
    // Tentative definitions: in `.bss`.
    for g in 0..l.gs.len() {
        let gy = l.gs[g];
        if gy.kind != G_COMMON {
            continue;
        }
        role(l, O_BSS, ".bss", SHT_NOBITS, SHF_ALLOC | SHF_WRITE, 600);
        let os = l.osecs.index_mut(l.o[O_BSS] as usize);
        os.align = os.align.max(gy.align);
        os.size = lu::align_up(os.size, gy.align);
        let at = os.size;
        os.size += gy.size;
        l.gs.index_mut(g).at = at;
    }
    if has_eh {
        l.nfde = count_fdes(l, b);
        role(l, O_EHHDR, ".eh_frame_hdr", SHT_PROGBITS, SHF_ALLOC, 200);
        role(l, O_EH, ".eh_frame", SHT_PROGBITS, SHF_ALLOC, 210);
        let eh = l.o[O_EH];
        // A zero terminator after the frames.
        l.osecs.index_mut(eh as usize).size += 4;
        let hh = l.o[O_EHHDR] as usize;
        l.osecs.index_mut(hh).size = 12 + 8 * l.nfde as u64;
        l.osecs.index_mut(hh).align = 4;
    }
    // The dynamic linking tables' sizes.
    dyn_tables(l, o);
    // Sort by rank, then first appearance; remap the inputs and roles.
    let n = l.osecs.len();
    let mut keys = Vector::<u64>::with_capacity(n);
    for i in 0..n {
        keys.push(l.osecs[i].rank as u64 << 32 | i as u64);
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
    for r in 0..O_COUNT {
        if l.o[r] != NONE {
            let v = newix[l.o[r] as usize];
            l.o[r] = v;
        }
    }
    l.nph = nphdrs(l);
    // Addresses: the headers, then each segment from a new page in memory, its file offset congruent to
    // its address.
    let hdr = 64 + 56 * l.nph as u64;
    let mut off = hdr;
    let mut va = hdr;
    let mut prev_seg: u32 = 0;
    for i in 0..n {
        let os = l.osecs[i];
        let seg = seg_of(os.rank);
        if seg == 4 {
            continue;
        }
        if seg != prev_seg {
            va = lu::align_up(va, l.page) + off % l.page;
            prev_seg = seg;
        }
        if os.ty == SHT_NOBITS {
            va = lu::align_up(va, os.align);
            // No bytes in the file; its offset congruent to its address all the same.
            let mut no = off - off % l.page + va % l.page;
            if no < off {
                no += l.page;
            }
            let m = l.osecs.index_mut(i);
            m.addr = va;
            m.off = no;
            if (os.flags & SHF_TLS) == 0 {
                va += os.size;
            }
            continue;
        }
        off = lu::align_up(off, os.align);
        va = lu::align_up(va, os.align);
        // The file offset congruent to the address within the page: the next such offset.
        if off % l.page != va % l.page {
            let mut no = off - off % l.page + va % l.page;
            if no < off {
                no += l.page;
            }
            off = no;
        }
        let size = keep_code(l, b, i as u32, va);
        let m = l.osecs.index_mut(i);
        m.addr = va;
        m.off = off;
        m.size = size;
        off += size;
        va += size;
    }
    // The thread-local template: `.tdata` then `.tbss`.
    let mut first = true;
    for i in 0..n {
        let os = l.osecs[i];
        if (os.flags & SHF_TLS) != 0 {
            if first {
                l.tls_start = os.addr;
                first = false;
            }
            l.tls_size = os.addr + os.size - l.tls_start;
            l.tls_align = l.tls_align.max(os.align);
        }
    }
    // A folded section lands where its copy does (`fold_code`).
    for s in 0..l.secs.len() {
        let d = l.secs[s].fold;
        if d != NONE {
            let c = l.secs[d as usize];
            let ms = l.secs.index_mut(s);
            ms.out = c.out;
            ms.at = c.at;
        }
    }
}

// The order the layout places the input sections in (`L.seq`): their input order, but the code that goes
// to `.text` in the order of the calls between the functions (`lu::order`, from the objects' `ob::CALLS_ELF`
// records): `.text.hot` first, then the called and calling functions, then the others in input order,
// `.text.unlikely` last.
fn code_order(l: &L, b: []u8) Vector<u32> {
    let ns = l.secs.len();
    // Per section, whether it is code of `.text`.
    let mut text = Vector::<bool>::with_capacity(ns);
    for s in 0..ns {
        let sc = l.secs[s];
        text.push(kept(l, sc) && (sc.flags & SHF_EXECINSTR) != 0 && l.sn.spell(sc.name).starts_with(".text"));
    }
    let mut g = lu::CallGraph::new(ns);
    for s in 0..ns {
        let sc = l.secs[s];
        if sc.ty != SHT_PROGBITS || l.sn.spell(sc.name) != ob::CALLS_ELF {
            continue;
        }
        let f = l.files[sc.file as usize];
        for e in 0..(sc.size / 12) as usize {
            let at = sc.off + 12 * e;
            let from = def_section(l, f.sym0 + lu::r32(b, at));
            let to = def_section(l, f.sym0 + lu::r32(b, at + 4));
            if from != NONE32 && to != NONE32 && text[from as usize] && text[to as usize] {
                g.call(from, l.secs[from as usize].size, to, l.secs[to as usize].size, lu::r32(b, at + 8));
            }
        }
    }
    let ord = g.sections();
    let mut placed = Vector::<u32>::new();
    for cl in 0..3u32 {
        for i in 0..ord.len() {
            if text_class(l.sn.spell(l.secs[ord[i] as usize].name)) == cl {
                placed.push(ord[i]);
            }
        }
        for s in 0..ns {
            if text[s] && !g.named(s) && text_class(l.sn.spell(l.secs[s].name)) == cl {
                placed.push(s as u32);
            }
        }
    }
    return lu::place_seq(&text, &placed);
}

// The class of a section of code by its name: 0 `.text.hot`, 2 `.text.unlikely` (each with `.` and a
// function's name or alone), 1 another.
const fn text_class(n: str) u32 {
    if n == ".text.hot" || n.starts_with(".text.hot.") {
        return 0;
    }
    return ast::pick(n == ".text.unlikely" || n.starts_with(".text.unlikely."), 2u32, 1u32);
}

// The input sections of output section `q`, whose address is `addr`, placed again in their order, each
// one of arm64 code moved forward off a page boundary that would fall inside a short function or loop of
// it, and one that fits a 64-byte line into one line (`lu::keep_pad`): the bytes between two functions
// never run. The output section's size.
fn keep_code(l: &mut L, b: []u8, q: u32, addr: u64) u64 {
    let os = l.osecs[q as usize];
    let mut size = os.size;
    if !l.a64 || (os.flags & SHF_EXECINSTR) == 0 || os.ty != SHT_PROGBITS {
        return size;
    }
    // The bytes the sections before the one at hand moved by.
    let mut moved: u64 = 0;
    for i in 0..l.seq.len() {
        let s = l.seq[i] as usize;
        let sc = l.secs[s];
        if sc.out != q {
            continue;
        }
        let mut at = lu::align_up(sc.at + moved, sc.align);
        if sc.ty == SHT_PROGBITS && (sc.flags & SHF_EXECINSTR) != 0 {
            at += lu::keep_pad(b[sc.off..sc.off + sc.size as usize], addr + at, sc.align.max(4), lu::KEEP_LINE);
        }
        moved = at - sc.at;
        l.secs.index_mut(s).at = at;
        size = at + sc.size;
    }
    return size;
}

// The output section of role `r`, added when new.
fn role(l: &mut L, r: usize, name: str, ty: u32, flags: u64, rank: u32) {
    let o = out_section(l, name, ty, flags, rank);
    l.o[r] = o;
}

// Whether the image has thread-locals.
const fn has_tls(l: &L) bool {
    for i in 0..l.osecs.len() {
        if (l.osecs[i].flags & SHF_TLS) != 0 {
            return true;
        }
    }
    return false;
}

// Whether loadable segment `seg` has a section.
const fn seg_used(l: &L, seg: u32) bool {
    for i in 0..l.osecs.len() {
        if seg_of(l.osecs[i].rank) == seg {
            return true;
        }
    }
    return seg == 0;
}

// The number of program headers: PHDR, INTERP, NOTE, a LOAD per used segment, DYNAMIC, GNU_STACK,
// GNU_RELRO, and TLS and GNU_EH_FRAME when the image has thread-locals and frames.
const fn nphdrs(l: &L) u32 {
    let mut n: u32 = 5 + (!l.shared) as u32 + has_tls(l) as u32 + (l.o[O_EHHDR] != NONE) as u32;
    for seg in 0..4u32 {
        n += seg_used(l, seg) as u32;
    }
    return n;
}

// The end of the file's loaded bytes.
const fn file_end(l: &L) u64 {
    let mut e: u64 = 0;
    for i in 0..l.osecs.len() {
        let os = l.osecs[i];
        if seg_of(os.rank) != 4 && os.ty != SHT_NOBITS && os.off + os.size > e {
            e = os.off + os.size;
        }
    }
    return e;
}

// The dynamic linking tables: the symbols (the imports, in binding order), their names and versions, the
// hash table, the needed versions, the relocations and the dynamic section.
fn dyn_tables(l: &mut L, o: &Opts) {
    let mut strsz: u64 = 1 + o.soname.len() as u64 + 1;
    for g in 0..l.gs.len() {
        let gy = l.gs[g];
        if gy.kind == G_SHARED && gy.used || l.shared && exported(l, g as u32) && lu::listed(
            &o.exports,
            l.names.spell(gy.name),
        ) {
            l.dyns.push(g as u32);
            l.gs.index_mut(g).dynix = l.dyns.len() as u32;
            strsz += l.names.spell(gy.name).len() as u64 + 1;
        }
    }
    let mut nneed: u64 = 0;
    let mut nver: u64 = 0;
    for i in 0..l.libs.len() {
        if l.libs[i].used {
            nneed += 1;
            strsz += l.libs[i].soname.len() as u64 + 1;
        }
    }
    let mut idx: u32 = 2;
    for v in 0..l.vers.len() {
        if l.vers[v].index != 0 {
            l.vers.index_mut(v).index = idx;
            idx += 1;
            nver += 1;
            strsz += l.vers[v].name.len() as u64 + 1;
        }
    }
    let nsym = l.dyns.len() as u64 + 1;
    if !l.shared {
        set(l, O_INTERP, interp(l).len() as u64 + 1, 1, 0);
    }
    set(l, O_DYNSYM, 24 * nsym, 8, 24);
    set(l, O_DYNSTR, strsz, 1, 0);
    set(l, O_HASH, 8 + 4 * nbucket(nsym) + 4 * nsym, 8, 4);
    set(l, O_VERSYM, 2 * nsym, 2, 2);
    // The libraries with a needed version each get a Verneed record; each version a Vernaux.
    let mut nvlib: u64 = 0;
    for i in 0..l.libs.len() {
        let mut any = false;
        for v in 0..l.vers.len() {
            any = any || l.vers[v].lib == i as u32 && l.vers[v].index != 0;
        }
        if any {
            nvlib += 1;
        }
    }
    set(l, O_VERNEED, 16 * nvlib + 16 * nver, 8, 0);
    // A dynamic relocation per pointer in writable data and per GOT slot (one already per pointer).
    let nrel = l.drels.len() as u64 + l.got.len() as u64 + l.lgot.len() as u64 + l.tls_keys.len() as u64;
    set(l, O_RELA, 24 * nrel, 8, 24);
    let mut ndyn: u64 = nneed + 18;
    for i in 0..l.osecs.len() {
        let nm = l.sn.spell(l.osecs[i].name);
        if nm == ".init_array" || nm == ".fini_array" || nm == ".preinit_array" {
            ndyn += 2;
        }
    }
    set(l, O_DYNAMIC, 16 * ndyn, 8, 16);
    set(l, O_GOT, 8 * (l.got.len() + l.lgot.len() + l.tls_keys.len()) as u64, 8, 8);
    if l.plt.len() != 0 {
        set(l, O_PLT, 16 * l.plt.len() as u64, 16, 16);
    }
}

// The program interpreter, glibc's dynamic linker.
const fn interp(l: &L) str<'static> {
    if l.a64 {
        return "/lib/ld-linux-aarch64.so.1";
    }
    return "/lib64/ld-linux-x86-64.so.2";
}

// Whether a shared library exports global `g`: an object defines it, visible by default.
const fn exported(l: &L, g: u32) bool {
    let gy = l.gs[g as usize];
    if gy.kind == G_COMMON {
        return true;
    }
    return gy.kind == G_DEF && (l.syms[gy.sym as usize].other & 3) == STV_DEFAULT;
}

fn set(l: &mut L, role: usize, size: u64, align: u64, entsize: u64) {
    let os = l.osecs.index_mut(l.o[role] as usize);
    os.size = size;
    os.align = align;
    os.entsize = entsize;
}

const fn nbucket(nsym: u64) u64 {
    return (nsym / 2).max(1);
}

// The frame description entries of the inputs' `.eh_frame` sections.
const fn count_fdes(l: &L, b: []u8) u32 {
    let mut n: u32 = 0;
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if sc.out == NONE || l.sn.spell(sc.name) != ".eh_frame" {
            continue;
        }
        if sc.eh != NONE {
            for j in sc.eh..sc.eh + sc.neh {
                let r = l.eh[j as usize];
                n += (r.new != NONE32 && !r.cie && r.len != 4) as u32;
            }
            continue;
        }
        let mut p: usize = 0;
        let e = sc.size as usize;
        // Each step reads one record.
        while p + 8 <= e {
            let len = lu::r32(b, sc.off + p) as usize;
            if len == 0 {
                break;
            }
            if lu::r32(b, sc.off + p + 4) != 0 {
                n += 1;
            }
            p += 4 + len;
        }
    }
    return n;
}

// ---- addresses ------------------------------------------------------------------------------------------

const fn sym_addr(l: &L, k: u32) u64 {
    let y = l.syms[k as usize];
    if y.shndx == SHN_ABS {
        return y.value;
    }
    if y.shndx == SHN_UNDEF || y.shndx >= 0xFF00 {
        return 0;
    }
    let f = l.files[y.file as usize];
    let s = l.secs[(f.sec0 + y.shndx) as usize];
    if s.out == NONE {
        return 0;
    }
    return l.osecs[s.out as usize].addr + s.at + y.value;
}

const fn g_addr(l: &L, g: u32) u64 {
    let gy = l.gs[g as usize];
    if gy.kind == G_DEF {
        return sym_addr(l, gy.sym);
    }
    if gy.kind == G_COMMON {
        return l.osecs[l.o[O_BSS] as usize].addr + gy.at;
    }
    if gy.kind == G_SHARED && gy.plt != NONE {
        return l.osecs[l.o[O_PLT] as usize].addr + 16 * gy.plt as u64;
    }
    return 0;
}

// The address of a relocation's target symbol `k` (a library's function: its stub).
const fn target(l: &L, k: u32) u64 {
    let g = gof(l, k);
    if g == NONE {
        return sym_addr(l, k);
    }
    return g_addr(l, g);
}

const fn got_addr(l: &L, g: u32) u64 {
    return l.osecs[l.o[O_GOT] as usize].addr + 8 * l.gs[g as usize].got as u64;
}

// The thread pointer offset of thread-local address `a`: x86-64 places the block below the thread
// pointer, arm64 after a 16-byte control block.
const fn tpoff(l: &L, a: u64) i64 {
    if l.a64 {
        return (lu::align_up(16, l.tls_align) + a - l.tls_start) as i64;
    }
    return (a - l.tls_start) as i64 - lu::align_up(l.tls_size, l.tls_align) as i64;
}

// ---- section bytes and relocations ----------------------------------------------------------------------

// x86-64 code sections: `int3` between the inputs, so that the processor decodes no memory access past a
// `ret` (arm64's 0 words are `udf`).
const fn fill_code(l: &L, img: &mut Vector<u8>) {
    if !l.a64 {
        for k in 0..l.osecs.len() {
            let os = l.osecs[k];
            if (os.flags & SHF_EXECINSTR) != 0 && os.ty != SHT_NOBITS {
                for q in os.off..os.off + os.size {
                    img[q as usize] = 0xCC;
                }
            }
        }
    }
}

// Copy each input section into the image and apply its relocations: the sections by chunks on worker
// threads unless `jobs` is 1 (each writes its own bytes), then the dynamic relocations they add in section
// order. The first error in section order fails the link.
fn apply(l: &mut L, b: []u8, img: &mut Vector<u8>, jobs: u32) bool {
    fill_code(l, img);
    let mut w = Vector::<u64>::with_capacity(l.secs.len());
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        w.push(
            1 + if sc.rela == NONE {
                0u64
            } else {
                l.secs[sc.rela as usize].size / 24
            },
        );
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
                drels: Vector::<DRel>::new(),
                bad: false,
                err: String::new(),
            },
        );
    }
    let mut cx = RelCtx { l: l, b: b.ptr, blen: b.len(), img: lu::Img::of(img), chunks: chunks.as_mut_ptr() };
    par::chunks(chunks.len(), jobs, rel_chunk, (&mut cx) as *mut RelCtx);
    for c in 0..chunks.len() {
        let ch = chunks.index_mut(c);
        l.drels.extend_from_slice(&ch.drels);
        if ch.bad {
            l.err.push_string(&ch.err);
            return false;
        }
    }
    return true;
}

// One chunk of `apply`: input sections `lo..hi`, the dynamic relocations they add in order, and whether one
// failed (`err`: why; the sections after it in the chunk stay as they are).
struct RelChunk {
    lo: u32,
    hi: u32,
    drels: Vector<DRel>,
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
        if !relocate(unsafe &*x.l, b, x.img, s, &mut ch.drels, &mut ch.err) {
            ch.bad = true;
            return;
        }
    }
}

// Input section `s` into image `img`, its relocations applied: the dynamic relocations it adds into
// `drels`, in order. False, with the reason in `err`, when a relocation cannot be applied.
fn relocate(l: &L, b: []u8, img: lu::Img, s: usize, drels: &mut Vector<DRel>, err: &mut String) bool {
    let sc = l.secs[s];
    if sc.out == NONE || sc.fold != NONE || seg_of(l.osecs[sc.out as usize].rank) == 4 {
        return true;
    }
    if sc.ty != SHT_NOBITS {
        let at = (l.osecs[sc.out as usize].off + sc.at) as usize;
        if sc.eh != NONE {
            copy_eh(l, b, sc, img, at);
        } else {
            img.put(at, b[sc.off..sc.off + sc.size as usize]);
        }
    }
    if sc.rela == NONE {
        return true;
    }
    let rs = l.secs[sc.rela as usize];
    let f = l.files[sc.file as usize];
    let os = l.osecs[sc.out as usize];
    let n = (rs.size / 24) as usize;
    for i in 0..n {
        let r = rel_at(b, rs, i);
        if skipped(l, s as u32, r.off) {
            continue;
        }
        // In a packed `.eh_frame`, the field's place among the kept records.
        let mut off = r.off;
        if sc.eh != NONE {
            let j = eh_find(l, sc.eh, sc.eh + sc.neh, r.off as u32);
            if j == NONE32 || l.eh[j as usize].new == NONE32 {
                continue;
            }
            off = r.off - l.eh[j as usize].old as u64 + l.eh[j as usize].new as u64;
        }
        let k = f.sym0 + r.sym;
        let p_addr = os.addr + sc.at + off;
        let p = (os.off + sc.at + off) as usize;
        if !reloc(l, img, drels, err, s as u32, f, k, r, p_addr, p, (sc.flags & SHF_WRITE) != 0) {
            return false;
        }
    }
    return true;
}

const fn fits(v: i64, bits: u32) bool {
    return v >= -(1i64 << (bits - 1) as i64) && v < 1i64 << (bits - 1) as i64;
}

// Apply relocation `r` (of input section `s`, symbol `k` of file `f`) at image address `pa`, file offset
// `p`.
fn reloc(
    l: &L,
    img: lu::Img,
    drels: &mut Vector<DRel>,
    err: &mut String,
    s: u32,
    f: IFile,
    k: u32,
    r: Rel,
    pa: u64,
    p: usize,
    writable: bool,
) bool {
    let sv = target(l, k);
    let g = gof(l, k);
    let shared = g != NONE && l.gs[g as usize].kind == G_SHARED;
    let sa = sv.wrapping_add(r.addend as u64);
    let path = l.paths[f.path as usize].as_str();
    if !l.a64 {
        if r.ty == R_X86_64_64 {
            if writable {
                if shared {
                    drel(drels, pa, R_X86_64_64, l.gs[g as usize].dynix, r.addend);
                } else {
                    drel(drels, pa, X_RELATIVE, 0, sa as i64);
                }
                img.p64(p, 0);
            } else {
                img.p64(p, sa);
            }
            return true;
        }
        if r.ty == R_X86_64_PC32 || r.ty == R_X86_64_PLT32 {
            let d = sa.wrapping_sub(pa) as i64;
            if !fits(d, 32) {
                err.format_into("'{}': a 32-bit displacement out of range", path);
                return false;
            }
            img.p32(p, d as u32);
            return true;
        }
        if r.ty == X_PC64 {
            img.p64(p, sa.wrapping_sub(pa));
            return true;
        }
        if r.ty == X_GOTPCREL || r.ty == R_X86_64_GOTPCRELX || r.ty == R_X86_64_REX_GOTPCRELX {
            if p >= 2 && call_relaxes(l, g, r, img.r8(p - 2) as u16 << 8 | img.r8(p - 1) as u16) {
                let d = sa.wrapping_sub(pa) as i64;
                if !fits(d, 32) {
                    err.format_into("'{}': a 32-bit displacement out of range", path);
                    return false;
                }
                img.p8(p - 2, 0x67);
                img.p8(p - 1, 0xE8);
                img.p32(p, d as u32);
                return true;
            }
            let d = slot_addr(l, g, k).wrapping_add(r.addend as u64).wrapping_sub(pa) as i64;
            img.p32(p, d as u32);
            return true;
        }
        if r.ty == R_X86_64_32 || r.ty == X_32S {
            img.p32(p, sa as u32);
            return true;
        }
        if r.ty == R_X86_64_TLSGD {
            // Relaxed to local-exec: mov %fs:0, %rax; lea tpoff(%rax), %rax. A shared library's to
            // initial-exec: mov %fs:0, %rax; add slot(%rip), %rax.
            let st = p - 4;
            let seq: [u8; 12] = if l.shared {
                [0x64, 0x48, 0x8B, 0x04, 0x25, 0, 0, 0, 0, 0x48, 0x03, 0x05]
            } else {
                [0x64, 0x48, 0x8B, 0x04, 0x25, 0, 0, 0, 0, 0x48, 0x8D, 0x80]
            };
            for j in 0..12usize {
                img.p8(st + j, unsafe seq[j]);
            }
            let v = if l.shared {
                tls_got_addr(l, k).wrapping_sub(pa - 4 + 16)
            } else {
                tpoff(l, sv) as u64
            };
            img.p32(st + 12, v as u32);
            let _ = s;
            return true;
        }
        if r.ty == R_X86_64_TPOFF32 {
            img.p32(p, tpoff(l, sv).wrapping_add(r.addend) as u32);
            return true;
        }
        err.format_into("'{}': x86-64 relocation type {} is not supported", path, r.ty);
        return false;
    }
    let insn = img.r32(p);
    if r.ty == R_AARCH64_ABS64 {
        if writable {
            if shared {
                drel(drels, pa, R_AARCH64_ABS64, l.gs[g as usize].dynix, r.addend);
            } else {
                drel(drels, pa, A_RELATIVE, 0, sa as i64);
            }
            img.p64(p, 0);
        } else {
            img.p64(p, sa);
        }
        return true;
    }
    if r.ty == R_AARCH64_ABS32 {
        img.p32(p, sa as u32);
        return true;
    }
    if r.ty == R_AARCH64_PREL32 {
        img.p32(p, sa.wrapping_sub(pa) as u32);
        return true;
    }
    if r.ty == A_PREL64 {
        img.p64(p, sa.wrapping_sub(pa));
        return true;
    }
    if r.ty == R_AARCH64_CALL26 || r.ty == R_AARCH64_JUMP26 {
        let d = sa.wrapping_sub(pa) as i64;
        if !fits(d, 28) {
            err.format_into("'{}': a branch beyond 128 MiB", path);
            return false;
        }
        img.p32(p, insn & 0xFC000000 | (d >> 2) as u32 & 0x3FFFFFF);
        return true;
    }
    if r.ty == A_CONDBR19 || r.ty == A_LD_PREL_LO19 {
        let d = sa.wrapping_sub(pa) as i64;
        img.p32(p, insn & 0xFF00001F | ((d >> 2) as u32 & 0x7FFFF) << 5);
        return true;
    }
    if r.ty == A_TSTBR14 {
        let d = sa.wrapping_sub(pa) as i64;
        img.p32(p, insn & 0xFFF8001F | ((d >> 2) as u32 & 0x3FFF) << 5);
        return true;
    }
    if r.ty == A_ADR_PREL_LO21 {
        let d = sa.wrapping_sub(pa) as u32;
        img.p32(p, insn & 0x9F00001F | (d & 3) << 29 | (d >> 2 & 0x7FFFF) << 5);
        return true;
    }
    if r.ty == R_AARCH64_ADR_PREL_PG_HI21 || r.ty == R_AARCH64_ADR_GOT_PAGE {
        let t = if r.ty == R_AARCH64_ADR_GOT_PAGE {
            slot_addr(l, g, k)
        } else {
            sa
        };
        let d = (t & ~0xFFFu64).wrapping_sub(pa & ~0xFFFu64) as i64 >> 12;
        if !fits(d, 21) {
            err.format_into("'{}': a page reference beyond 4 GiB", path);
            return false;
        }
        let imm = d as u32;
        img.p32(p, insn & 0x9F00001F | (imm & 3) << 29 | (imm >> 2 & 0x7FFFF) << 5);
        return true;
    }
    if r.ty == R_AARCH64_ADD_ABS_LO12_NC || r.ty == R_AARCH64_LDST8_ABS_LO12_NC || r.ty == R_AARCH64_LDST16_ABS_LO12_NC || r.ty == R_AARCH64_LDST32_ABS_LO12_NC || r.ty == R_AARCH64_LDST64_ABS_LO12_NC || r.ty == R_AARCH64_LDST128_ABS_LO12_NC || r.ty == R_AARCH64_LD64_GOT_LO12_NC {
        let t = if r.ty == R_AARCH64_LD64_GOT_LO12_NC {
            slot_addr(l, g, k)
        } else {
            sa
        };
        let sh: u32 = if r.ty == R_AARCH64_LDST16_ABS_LO12_NC {
            1
        } else if r.ty == R_AARCH64_LDST32_ABS_LO12_NC {
            2
        } else if r.ty == R_AARCH64_LDST64_ABS_LO12_NC || r.ty == R_AARCH64_LD64_GOT_LO12_NC {
            3
        } else if r.ty == R_AARCH64_LDST128_ABS_LO12_NC {
            4
        } else {
            0
        };
        let lo = (t & 0xFFF) as u32;
        img.p32(p, insn & 0xFFC003FF | lo >> sh << 10);
        return true;
    }
    // A thread-local descriptor sequence relaxed to local-exec: movz x0, #hi16, lsl #16; movk x0, #lo16;
    // nop; nop.
    // A shared library's: adrp x0, slot; ldr x0, [x0, :lo12:slot]; nop; nop (initial-exec).
    if r.ty == R_AARCH64_TLSDESC_ADR_PAGE21 && l.shared {
        let slot = tls_got_addr(l, k);
        let d = ((slot & ~0xFFFu64).wrapping_sub(pa & ~0xFFFu64) as i64 >> 12) as u32;
        img.p32(p, 0x90000000 | (d & 3) << 29 | (d >> 2 & 0x7FFFF) << 5);
        return true;
    }
    if r.ty == R_AARCH64_TLSDESC_LD64_LO12 && l.shared {
        let slot = tls_got_addr(l, k);
        img.p32(p, 0xF9400000 | ((slot & 0xFFF) >> 3) as u32 << 10);
        return true;
    }
    if r.ty == R_AARCH64_TLSDESC_ADR_PAGE21 {
        let t = tpoff(l, sv) as u64;
        if t >= 1u64 << 32 {
            err.format_into("'{}': thread-locals beyond 4 GiB", path);
            return false;
        }
        img.p32(p, 0xD2A00000 | (t >> 16 & 0xFFFF) as u32 << 5);
        return true;
    }
    if r.ty == R_AARCH64_TLSDESC_LD64_LO12 {
        let t = tpoff(l, sv) as u64;
        img.p32(p, 0xF2800000 | (t & 0xFFFF) as u32 << 5);
        return true;
    }
    if r.ty == R_AARCH64_TLSDESC_ADD_LO12 || r.ty == R_AARCH64_TLSDESC_CALL {
        img.p32(p, 0xD503201F);
        return true;
    }
    // Initial-exec: the GOT slot of the offset in a shared library; in an executable the offset itself
    // (movz xN, #hi16, lsl #16; movk xN, #lo16), as LLD relaxes it.
    let rd = insn & 0x1F;
    if r.ty == A_TLSIE_ADR_GOTTPREL_PAGE21 && l.shared {
        let slot = tls_got_addr(l, k);
        let d = ((slot & ~0xFFFu64).wrapping_sub(pa & ~0xFFFu64) as i64 >> 12) as u32;
        img.p32(p, 0x90000000 | rd | (d & 3) << 29 | (d >> 2 & 0x7FFFF) << 5);
        return true;
    }
    if r.ty == A_TLSIE_LD64_GOTTPREL_LO12_NC && l.shared {
        let slot = tls_got_addr(l, k);
        img.p32(p, insn & 0xFFC003FF | ((slot & 0xFFF) >> 3) as u32 << 10);
        return true;
    }
    // Local-exec: the thread pointer offset itself.
    let tp = tpoff(l, sv).wrapping_add(r.addend) as u64;
    let le = r.ty >= A_TLSLE_MOVW_TPREL_G2 && r.ty <= A_TLSLE_LDST64_TPREL_LO12_NC || r.ty == A_TLSLE_LDST128_TPREL_LO12 || r.ty == A_TLSLE_LDST128_TPREL_LO12_NC;
    if (r.ty == A_TLSIE_ADR_GOTTPREL_PAGE21 || r.ty == A_TLSIE_LD64_GOTTPREL_LO12_NC || le) && l.shared {
        err.format_into("'{}': a local-exec thread-local access in a shared library", path);
        return false;
    }
    if r.ty == A_TLSIE_ADR_GOTTPREL_PAGE21 || r.ty == A_TLSIE_LD64_GOTTPREL_LO12_NC || r.ty == A_TLSLE_ADD_TPREL_HI12 {
        if tp >= 1u64 << 24 && r.ty == A_TLSLE_ADD_TPREL_HI12 || tp >= 1u64 << 32 {
            err.format_into("'{}': thread-locals beyond the reach of their access", path);
            return false;
        }
    }
    if r.ty == A_TLSIE_ADR_GOTTPREL_PAGE21 {
        img.p32(p, 0xD2A00000 | rd | (tp >> 16 & 0xFFFF) as u32 << 5);
        return true;
    }
    if r.ty == A_TLSIE_LD64_GOTTPREL_LO12_NC {
        img.p32(p, 0xF2800000 | rd | (tp & 0xFFFF) as u32 << 5);
        return true;
    }
    if r.ty >= A_TLSLE_MOVW_TPREL_G2 && r.ty <= A_TLSLE_MOVW_TPREL_G0_NC {
        // G2, G1, G1_NC, G0, G0_NC: the 16 bits at 32, 16, 16, 0, 0.
        let sh: u64 = if r.ty == A_TLSLE_MOVW_TPREL_G2 {
            32
        } else if r.ty < A_TLSLE_MOVW_TPREL_G0_NC - 1 {
            16
        } else {
            0
        };
        img.p32(p, insn & 0xFFE0001F | (tp >> sh & 0xFFFF) as u32 << 5);
        return true;
    }
    if r.ty == A_TLSLE_ADD_TPREL_HI12 {
        img.p32(p, insn & 0xFFC003FF | (tp >> 12 & 0xFFF) as u32 << 10);
        return true;
    }
    if r.ty == A_TLSLE_ADD_TPREL_LO12 || r.ty == A_TLSLE_ADD_TPREL_LO12_NC {
        img.p32(p, insn & 0xFFC003FF | (tp & 0xFFF) as u32 << 10);
        return true;
    }
    if le {
        // LDST8, 16, 32, 64 (each with its NC form), then LDST128: the low 12 bits scaled by the access.
        let sh: u32 = if r.ty >= A_TLSLE_LDST128_TPREL_LO12 {
            4
        } else {
            (r.ty - A_TLSLE_LDST8_TPREL_LO12) / 2
        };
        img.p32(p, insn & 0xFFC003FF | (tp & 0xFFF) as u32 >> sh << 10);
        return true;
    }
    err.format_into("'{}': arm64 relocation type {} is not supported", path, r.ty);
    return false;
}

fn dyn_rel(l: &mut L, at: u64, ty: u32, sym: u32, addend: i64) {
    drel(&mut l.drels, at, ty, sym, addend);
}

// Apply the relocations of the debug sections: addresses at their link-time values, offsets into other
// debug sections at the merged section's.
// Dynamic relocation `(at, ty, sym, addend)` into `d`.
fn drel(d: &mut Vector<DRel>, at: u64, ty: u32, sym: u32, addend: i64) {
    d.push(DRel { at: at, ty: ty, sym: sym, addend: addend });
}

const fn apply_debug(l: &L, b: []u8, img: &mut Vector<u8>, dbg_off: &Vector<u64>) {
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if sc.rela == NONE || sc.out == NONE || seg_of(l.osecs[sc.out as usize].rank) != 4 {
            continue;
        }
        let rs = l.secs[sc.rela as usize];
        let f = l.files[sc.file as usize];
        let n = (rs.size / 24) as usize;
        for i in 0..n {
            let r = rel_at(b, rs, i);
            let k = f.sym0 + r.sym;
            let y = l.syms[k as usize];
            let p = (dbg_off[sc.out as usize] + sc.at + r.off) as usize;
            let mut v = target(l, k).wrapping_add(r.addend as u64);
            let dn = l.sn.spell(sc.name);
            if dropped_target(l, k, dn == ".debug_line") {
                // A dropped function's address: lld's tombstones, 1 where 0 would end a list.
                v = (dn == ".debug_ranges" || dn == ".debug_loc") as u64;
            }
            // A section symbol of a debug section: the offset within the merged section.
            if type_of(y) == STT_SECTION {
                let ts = l.secs[(f.sec0 + y.shndx) as usize];
                if ts.out != NONE && seg_of(l.osecs[ts.out as usize].rank) == 4 {
                    v = ts.at.wrapping_add(r.addend as u64);
                }
            }
            if r.ty == R_X86_64_64 && !l.a64 || r.ty == R_AARCH64_ABS64 && l.a64 {
                lu::p64(img, p, v);
            } else {
                lu::p32(img, p, v as u32);
            }
        }
    }
}

// Whether symbol `k` (a global: its definition) lies in a loaded section garbage collection dropped, or
// identical code folding did and the reference is no line table's (`line`): as LLD's, a folded function's
// debug information describes no code, while its lines stay on its copy, for breakpoints.
const fn dropped_target(l: &L, k: u32, line: bool) bool {
    let x = def_section(l, k);
    if x == NONE32 {
        return false;
    }
    let s = l.secs[x as usize];
    return alloc(s) && !s.live && (s.fold == NONE || !line);
}

// Copy the kept records of packed `.eh_frame` section `sc` to `img` at `at`, each frame entry's pointer to
// its common entry recomputed.
fn copy_eh(l: &L, b: []u8, sc: ISec, img: lu::Img, at: usize) {
    for j in sc.eh..sc.eh + sc.neh {
        let r = l.eh[j as usize];
        if r.new == NONE32 {
            continue;
        }
        let dst = at + r.new as usize;
        img.put(dst, b[sc.off + r.old as usize..sc.off + r.old as usize + r.len as usize]);
        if r.cie || r.len == 4 {
            continue;
        }
        let c = eh_find(l, sc.eh, sc.eh + sc.neh, r.old + 4 - lu::r32(b, sc.off + r.old as usize + 4));
        img.p32(dst + 4, r.new + 4 - l.eh[c as usize].new);
    }
}

// ---- the entry ------------------------------------------------------------------------------------------

const fn start_size(a64: bool) u64 {
    return ast::pick(a64, 56, 48);
}

// `_start`: the stack's argc and argv, the dynamic linker's finalizer, then
// `__libc_start_main(main, argc, argv, 0, 0, rtld_fini, stack_end)`, which does not return.
const fn write_start(l: &mut L, main: u32, lsm: u32, img: &mut Vector<u8>) {
    let os = l.osecs[l.o[O_TEXT] as usize];
    let a = os.addr;
    let p = os.off as usize;
    l.start_at = a;
    let ma = g_addr(l, main);
    let slot = got_addr(l, lsm);
    if l.a64 {
        let code: [u32; 14] = [
            0xD280001D, // mov x29, #0
            0xD280001E, // mov x30, #0
            0xAA0003E5, // mov x5, x0
            0xF94003E1, // ldr x1, [sp]
            0x910023E2, // add x2, sp, #8
            0x910003E6, // mov x6, sp
            0x90000000, // adrp x0, main
            0x91000000, // add x0, x0, :lo12:main
            0xD2800003, // mov x3, #0
            0xD2800004, // mov x4, #0
            0x90000010, // adrp x16, slot
            0xF9400210, // ldr x16, [x16, :lo12:slot]
            0xD63F0200, // blr x16
            0xD4200000, // brk #0
        ];
        for i in 0..14usize {
            lu::p32(img, p + 4 * i, unsafe code[i]);
        }
        let pm = ((ma & ~0xFFFu64).wrapping_sub(a + 24 & ~0xFFFu64) as i64 >> 12) as u32;
        lu::p32(img, p + 24, 0x90000000 | (pm & 3) << 29 | (pm >> 2 & 0x7FFFF) << 5);
        lu::p32(img, p + 28, 0x91000000 | (ma & 0xFFF) as u32 << 10);
        let ps = ((slot & ~0xFFFu64).wrapping_sub(a + 40 & ~0xFFFu64) as i64 >> 12) as u32;
        lu::p32(img, p + 40, 0x90000010 | (ps & 3) << 29 | (ps >> 2 & 0x7FFFF) << 5);
        lu::p32(img, p + 44, 0xF9400210 | ((slot & 0xFFF) >> 3) as u32 << 10);
        return;
    }
    let code: [u8; 32] = [
        0x31,
        0xED, // xor %ebp, %ebp
        0x49,
        0x89,
        0xD1, // mov %rdx, %r9
        0x5E, // pop %rsi
        0x48,
        0x89,
        0xE2, // mov %rsp, %rdx
        0x48,
        0x83,
        0xE4,
        0xF0, // and $-16, %rsp
        0x50, // push %rax
        0x54, // push %rsp
        0x45,
        0x31,
        0xC0, // xor %r8d, %r8d
        0x31,
        0xC9, // xor %ecx, %ecx
        0x48,
        0x8D,
        0x3D,
        0,
        0,
        0,
        0, // lea main(%rip), %rdi
        0xFF,
        0x15,
        0,
        0,
        0, // call *slot(%rip) (the last byte is the next row's)
    ];
    for i in 0..32usize {
        img[p + i] = unsafe code[i];
    }
    img[p + 32] = 0;
    img[p + 33] = 0xF4; // hlt
    lu::p32(img, p + 23, ma.wrapping_sub(a + 27) as u32);
    lu::p32(img, p + 29, slot.wrapping_sub(a + 33) as u32);
}

// ---- synthetic sections ---------------------------------------------------------------------------------

fn write_synthetic(l: &mut L, b: []u8, img: &mut Vector<u8>) {
    // The stubs: jmp *slot(%rip); arm64: adrp x16, slot; ldr x17, [x16, :lo12:slot]; br x17.
    if l.plt.len() != 0 {
        let os = l.osecs[l.o[O_PLT] as usize];
        for i in 0..l.plt.len() {
            let a = os.addr + 16 * i as u64;
            let p = (os.off + 16 * i as u64) as usize;
            let slot = got_addr(l, l.plt[i]);
            if l.a64 {
                let d = ((slot & ~0xFFFu64).wrapping_sub(a & ~0xFFFu64) as i64 >> 12) as u32;
                lu::p32(img, p, 0x90000010 | (d & 3) << 29 | (d >> 2 & 0x7FFFF) << 5);
                lu::p32(img, p + 4, 0xF9400211 | ((slot & 0xFFF) >> 3) as u32 << 10);
                lu::p32(img, p + 8, 0xD61F0220);
                lu::p32(img, p + 12, 0xD503201F);
            } else {
                img[p] = 0xFF;
                img[p + 1] = 0x25;
                lu::p32(img, p + 2, slot.wrapping_sub(a + 6) as u32);
                for j in 6..16usize {
                    img[p + j] = 0xCC;
                }
            }
        }
    }
    // The GOT: a local target's address (a relative relocation), an import's binding.
    let gos = l.osecs[l.o[O_GOT] as usize];
    for i in 0..l.got.len() {
        let g = l.got[i];
        let a = gos.addr + 8 * i as u64;
        if l.gs[g as usize].kind == G_SHARED {
            let ty = ast::pick(l.a64, A_GLOB_DAT, X_GLOB_DAT);
            dyn_rel(l, a, ty, l.gs[g as usize].dynix, 0);
        } else {
            let ty = ast::pick(l.a64, A_RELATIVE, X_RELATIVE);
            dyn_rel(l, a, ty, 0, g_addr(l, g) as i64);
        }
    }
    // The local symbols' slots: their addresses.
    for i in 0..l.lgot.len() {
        let a = gos.addr + 8 * (l.got.len() + i) as u64;
        let ty = ast::pick(l.a64, A_RELATIVE, X_RELATIVE);
        dyn_rel(l, a, ty, 0, sym_addr(l, l.lgot[i]) as i64);
    }
    // A shared library's thread-local slots: the offset from the thread pointer the dynamic linker places
    // the library's block at, plus the variable's offset in it.
    for i in 0..l.tls_keys.len() {
        let key = l.tls_keys[i];
        let a = gos.addr + 8 * (l.got.len() + l.lgot.len() + i) as u64;
        let va = if key >> 63 != 0 {
            g_addr(l, (key & 0xFFFFFFFF) as u32)
        } else {
            sym_addr(l, key as u32)
        };
        let ty = ast::pick(l.a64, A_TLS_TPREL64, X_TPOFF64);
        dyn_rel(l, a, ty, 0, (va - l.tls_start) as i64);
    }
    if l.o[O_EH] != NONE {
        write_eh_hdr(l, b, img);
    }
}

// `.eh_frame_hdr`: the frames' address, their count and the table of (start, entry) sorted by start,
// both relative to the header.
fn write_eh_hdr(l: &L, b: []u8, img: &mut Vector<u8>) {
    let _ = b;
    let eh = l.osecs[l.o[O_EH] as usize];
    let hh = l.osecs[l.o[O_EHHDR] as usize];
    let mut ent = Vector::<u64>::with_capacity(l.nfde as usize);
    let mut fdes = Vector::<u64>::with_capacity(l.nfde as usize);
    // Walk the merged frames as relocated: each CIE's pointer encoding, each FDE's start.
    let base = eh.off as usize;
    let end = base + eh.size as usize - 4;
    let mut p = base;
    let mut enc: u8 = 0x1B;
    let mut cie_enc = Map::<u64, u8>::new();
    while p + 8 <= end {
        let len = lu::r32(img.as_slice(), p) as usize;
        if len == 0 {
            break;
        }
        let id = lu::r32(img.as_slice(), p + 4);
        if id == 0 {
            enc = cie_fde_enc(img.as_slice(), p);
            let _ = cie_enc.insert((p - base) as u64, enc);
        } else {
            let cie = p + 4 - id as usize;
            let ce = cie_enc.get(&((cie - base) as u64));
            let e = if ce.is_some() {
                *ce.unwrap()
            } else {
                enc
            };
            let field = p + 8;
            let fa = eh.addr + (field - base) as u64;
            let v = lu::r32(img.as_slice(), field);
            let start = if (e & 0x70) == 0x10 {
                fa.wrapping_add(((v as i32) as i64) as u64)
            } else {
                v as u64
            };
            ent.push(start);
            fdes.push(eh.addr + (p - base) as u64);
        }
        p += 4 + len;
    }
    let mut keyed = Vector::<u64>::with_capacity(ent.len());
    for i in 0..ent.len() {
        keyed.push(ent[i] - hh.addr << 24 | i as u64);
    }
    keyed.sort();
    let h = hh.off as usize;
    img[h] = 1;
    img[h + 1] = 0x1B;
    img[h + 2] = 0x03;
    img[h + 3] = 0x3B;
    lu::p32(img, h + 4, eh.addr.wrapping_sub(hh.addr + 4) as u32);
    lu::p32(img, h + 8, keyed.len() as u32);
    for i in 0..keyed.len() {
        let j = (keyed[i] & 0xFFFFFF) as usize;
        lu::p32(img, h + 12 + 8 * i, (ent[j] - hh.addr) as u32);
        lu::p32(img, h + 16 + 8 * i, (fdes[j] - hh.addr) as u32);
    }
}

// The FDE pointer encoding of the CIE at `p` ('R' in its augmentation; absolute otherwise).
const fn cie_fde_enc(b: []u8, p: usize) u8 {
    let mut q = p + 9;
    let aug = q;
    while b[q] != 0 {
        q += 1;
    }
    let augs = unsafe str::from_raw(b.as_ptr() + aug, q - aug);
    q += 1;
    let _ = lu::read_uleb(b, &mut q);
    let _ = lu::read_uleb(b, &mut q);
    let _ = lu::read_uleb(b, &mut q);
    if !augs.starts_with("z") {
        return 0;
    }
    let _ = lu::read_uleb(b, &mut q);
    for i in 1..augs.len() {
        let c = augs.byte_at(i);
        if c == b'R' {
            return b[q];
        }
        if c == b'P' {
            let pe = b[q];
            q += 1 + ptr_size(pe);
        } else if c == b'L' {
            q += 1;
        }
    }
    return 0;
}

const fn ptr_size(e: u8) usize {
    let f = e & 0x0F;
    if f == 0x02 || f == 0x0A {
        return 2;
    }
    return ast::pick(f == 0x03 || f == 0x0B, 4, 8);
}

// ---- the dynamic tables, the headers, the symbol table --------------------------------------------------

// The SysV ELF hash of `s`.
const fn elf_hash(s: str) u32 {
    let mut h: u32 = 0;
    for i in 0..s.len() {
        h = (h << 4) + s.byte_at(i) as u32;
        let g = h & 0xF0000000;
        if g != 0 {
            h ^= g >> 24;
        }
        h &= ~g;
    }
    return h;
}

fn finish(l: &mut L, o: &Opts, b: []u8, img: &mut Vector<u8>) {
    if !l.shared {
        let ip = interp(l);
        let oi = l.osecs[l.o[O_INTERP] as usize];
        for i in 0..ip.len() {
            img[oi.off as usize + i] = ip.byte_at(i);
        }
    }
    // The build-id note's header; `build_id` fills its descriptor once the image is complete.
    let on = l.osecs[l.o[O_NOTE] as usize].off as usize;
    lu::p32(img, on, 4);
    lu::p32(img, on + 4, BUILD_ID_SIZE as u32);
    lu::p32(img, on + 8, NT_GNU_BUILD_ID);
    lu::p32(img, on + 12, 0x00554E47); // "GNU\0"
    // .dynstr and .dynsym.
    let mut ds = Vector::<u8>::new();
    ds.push(0);
    let soname = if l.shared {
        ob::put_str(&mut ds, &o.soname)
    } else {
        0u32
    };
    let mut sym_name = Vector::<u32>::new();
    for i in 0..l.dyns.len() {
        sym_name.push(ob::put_str(&mut ds, l.names.spell(l.gs[l.dyns[i] as usize].name)));
    }
    let mut lib_name = Vector::<u32>::new();
    for i in 0..l.libs.len() {
        lib_name.push(
            if l.libs[i].used {
                ob::put_str(&mut ds, &l.libs[i].soname)
            } else {
                0u32
            },
        );
    }
    let mut ver_name = Vector::<u32>::new();
    for v in 0..l.vers.len() {
        ver_name.push(
            if l.vers[v].index != 0 {
                ob::put_str(&mut ds, &l.vers[v].name)
            } else {
                0u32
            },
        );
    }
    let odstr = l.osecs[l.o[O_DYNSTR] as usize];
    for i in 0..ds.len() {
        img[odstr.off as usize + i] = ds[i];
    }
    let odsym = l.osecs[l.o[O_DYNSYM] as usize];
    let ovs = l.osecs[l.o[O_VERSYM] as usize];
    for i in 0..l.dyns.len() {
        let g = l.dyns[i];
        let gy = l.gs[g as usize];
        let e = odsym.off as usize + 24 * (i + 1);
        lu::p32(img, e, sym_name[i]);
        if gy.kind == G_DEF || gy.kind == G_COMMON {
            // An export: its address and size in its output section.
            let (info, shndx, size) = if gy.kind == G_COMMON {
                (STB_GLOBAL << 4 | STT_OBJECT, l.o[O_BSS] + 1, gy.size)
            } else {
                let y = l.syms[gy.sym as usize];
                let f = l.files[y.file as usize];
                (y.info, l.secs[(f.sec0 + y.shndx) as usize].out + 1, y.size)
            };
            img[e + 4] = info;
            lu::p16(img, e + 6, shndx);
            lu::p64(img, e + 8, g_addr(l, g));
            lu::p64(img, e + 16, size);
            lu::p16(img, ovs.off as usize + 2 * (i + 1), 1);
            continue;
        }
        // An import; one no library defines binds weakly (a shared library's).
        img[e + 4] = ast::pick(gy.lib == NONE, STB_WEAK, STB_GLOBAL) << 4 | ast::pick(gy.func, STT_FUNC, STT_OBJECT);
        lu::p16(
            img,
            ovs.off as usize + 2 * (i + 1),
            if gy.ver != NONE {
                l.vers[gy.ver as usize].index
            } else {
                1u32
            },
        );
    }
    // .hash
    let nsym = l.dyns.len() as u64 + 1;
    let nb = nbucket(nsym);
    let oh = l.osecs[l.o[O_HASH] as usize];
    let h = oh.off as usize;
    lu::p32(img, h, nb as u32);
    lu::p32(img, h + 4, nsym as u32);
    for i in 0..l.dyns.len() {
        let si = (i + 1) as u32;
        let bk = (elf_hash(l.names.spell(l.gs[l.dyns[i] as usize].name)) as u64 % nb) as usize;
        // Prepend to the bucket's chain.
        let head = lu::r32(img.as_slice(), h + 8 + 4 * bk);
        lu::p32(img, h + 8 + 4 * nb as usize + 4 * si as usize, head);
        lu::p32(img, h + 8 + 4 * bk, si);
    }
    // .gnu.version_r: per library with needed versions, its Verneed then the Vernaux records.
    let ovn = l.osecs[l.o[O_VERNEED] as usize];
    let mut q = ovn.off as usize;
    let mut nvlib: u32 = 0;
    let mut last_vn: usize = 0;
    for i in 0..l.libs.len() {
        let mut cnt: u32 = 0;
        for v in 0..l.vers.len() {
            if l.vers[v].lib == i as u32 && l.vers[v].index != 0 {
                cnt += 1;
            }
        }
        if cnt == 0 {
            continue;
        }
        if nvlib != 0 {
            lu::p32(img, last_vn + 12, (q - last_vn) as u32);
        }
        nvlib += 1;
        last_vn = q;
        lu::p16(img, q, 1);
        lu::p16(img, q + 2, cnt);
        lu::p32(img, q + 4, lib_name[i]);
        lu::p32(img, q + 8, 16);
        lu::p32(img, q + 12, 0);
        q += 16;
        let mut k: u32 = 0;
        for v in 0..l.vers.len() {
            if l.vers[v].lib != i as u32 || l.vers[v].index == 0 {
                continue;
            }
            k += 1;
            lu::p32(img, q, elf_hash(&l.vers[v].name));
            lu::p16(img, q + 4, 0);
            lu::p16(img, q + 6, l.vers[v].index);
            lu::p32(img, q + 8, ver_name[v]);
            lu::p32(img, q + 12, ast::pick(k < cnt, 16u32, 0u32));
            q += 16;
        }
    }
    // .rela.dyn: the relative relocations first (DT_RELACOUNT), each group by address.
    let mut keyed = Vector::<u64>::with_capacity(l.drels.len());
    let mut nrel: u64 = 0;
    for i in 0..l.drels.len() {
        let dr = l.drels[i];
        if dr.ty == 0 {
            continue;
        }
        let rel = dr.ty == X_RELATIVE && !l.a64 || dr.ty == A_RELATIVE && l.a64;
        if rel {
            nrel += 1;
        }
        keyed.push((!rel) as u64 << 63 | dr.at << 20 | i as u64);
    }
    keyed.sort();
    let ora = l.osecs[l.o[O_RELA] as usize];
    let mut nwritten: usize = 0;
    for i in 0..keyed.len() {
        let dr = l.drels[(keyed[i] & 0xFFFFF) as usize];
        let e = ora.off as usize + 24 * i;
        lu::p64(img, e, dr.at);
        lu::p64(img, e + 8, dr.sym as u64 << 32 | dr.ty as u64);
        lu::p64(img, e + 16, dr.addend as u64);
        nwritten += 1;
    }
    let rela_size = 24 * nwritten as u64;
    // .dynamic
    let od = l.osecs[l.o[O_DYNAMIC] as usize];
    let mut dv = Vector::<u64>::new();
    for i in 0..l.libs.len() {
        if l.libs[i].used {
            dv.push(DT_NEEDED);
            dv.push(lib_name[i]);
        }
    }
    let pairs: [u64; 22] = [
        DT_HASH,
        oh.addr,
        DT_STRTAB,
        odstr.addr,
        DT_SYMTAB,
        odsym.addr,
        DT_STRSZ,
        ds.len() as u64,
        DT_SYMENT,
        24,
        DT_RELA,
        ora.addr,
        DT_RELASZ,
        rela_size,
        DT_RELAENT,
        24,
        DT_RELACOUNT,
        nrel,
        DT_VERSYM,
        ovs.addr,
        ast::pick(l.shared, DT_SONAME, DT_DEBUG),
        soname,
    ];
    let ps: []u64 = pairs;
    for i in 0..ps.len() {
        dv.push(ps[i]);
    }
    if nvlib != 0 {
        dv.push(DT_VERNEED);
        dv.push(ovn.addr);
        dv.push(DT_VERNEEDNUM);
        dv.push(nvlib);
    }
    for i in 0..l.osecs.len() {
        let os = l.osecs[i];
        let nm = l.sn.spell(os.name);
        if nm == ".init_array" {
            dv.push(DT_INIT_ARRAY);
            dv.push(os.addr);
            dv.push(DT_INIT_ARRAYSZ);
            dv.push(os.size);
        } else if nm == ".fini_array" {
            dv.push(DT_FINI_ARRAY);
            dv.push(os.addr);
            dv.push(DT_FINI_ARRAYSZ);
            dv.push(os.size);
        } else if nm == ".preinit_array" {
            dv.push(DT_PREINIT_ARRAY);
            dv.push(os.addr);
            dv.push(DT_PREINIT_ARRAYSZ);
            dv.push(os.size);
        }
    }
    dv.push(DT_FLAGS);
    dv.push(DF_BIND_NOW | ast::pick(l.tls_keys.len() != 0, DF_STATIC_TLS, 0u64));
    dv.push(DT_FLAGS_1);
    dv.push(DF_1_NOW | ast::pick(l.shared, 0u64, DF_1_PIE));
    dv.push(DT_NULL);
    dv.push(0);
    assert(8 * dv.len() as u64 <= od.size, "elf: the dynamic section's size");
    for i in 0..dv.len() {
        lu::p64(img, od.off as usize + 8 * i, dv[i]);
    }
    let _ = b;
    // The sections the image does not load: debug information, then the symbol and string tables.
    let mut shstr = Vector::<u8>::new();
    shstr.push(0);
    let mut sh_name = Vector::<u32>::new();
    for i in 0..l.osecs.len() {
        sh_name.push(ob::put_str(&mut shstr, l.sn.spell(l.osecs[i].name)));
    }
    let mut dbg_off = Vector::<u64>::new();
    dbg_off.resize_default(l.osecs.len());
    if !o.strip {
        for i in 0..l.osecs.len() {
            let os = l.osecs[i];
            if seg_of(os.rank) != 4 {
                continue;
            }
            while img.len() % os.align as usize != 0 {
                img.push(0);
            }
            dbg_off[i] = img.len() as u64;
            l.osecs.index_mut(i).off = img.len() as u64;
            let n0 = img.len();
            img.resize_default(n0 + os.size as usize);
        }
        for s in 0..l.secs.len() {
            let sc = l.secs[s];
            if sc.out == NONE || seg_of(l.osecs[sc.out as usize].rank) != 4 {
                continue;
            }
            let at = (dbg_off[sc.out as usize] + sc.at) as usize;
            img[at..at + sc.size as usize].copy_from_slice(b[sc.off..sc.off + sc.size as usize]);
        }
        apply_debug(l, b, img, &dbg_off);
    }
    // .symtab: the locals (the files', then `_start`), then the globals.
    let mut st = Vector::<u8>::new();
    st.push(0);
    let mut syms = Vector::<u8>::new();
    syms.resize_default(syms.len() + 24);
    let mut nloc: u32 = 1;
    if !o.strip {
        for k in 0..l.syms.len() {
            let y = l.syms[k];
            if bind_of(y) != STB_LOCAL || type_of(y) == STT_SECTION || type_of(y) == STT_FILE || y.shndx == SHN_UNDEF || y.shndx >= 0xFF00 {
                continue;
            }
            let f = l.files[y.file as usize];
            let s = l.secs[(f.sec0 + y.shndx) as usize];
            if s.out == NONE || seg_of(l.osecs[s.out as usize].rank) == 4 || l.names.spell(y.name).len() == 0 {
                continue;
            }
            put_sym(
                &mut syms,
                ob::put_str(&mut st, l.names.spell(y.name)),
                y.info,
                s.out + 1,
                sym_addr(l, k as u32),
                y.size,
            );
            nloc += 1;
        }
        if !l.shared {
            let ts = l.o[O_TEXT] + 1;
            put_sym(
                &mut syms,
                ob::put_str(&mut st, "_start"),
                STB_LOCAL << 4 | STT_FUNC,
                ts,
                l.start_at,
                start_size(l.a64),
            );
            nloc += 1;
        }
        for g in 0..l.gs.len() {
            let gy = l.gs[g];
            if gy.kind == G_DEF {
                let y = l.syms[gy.sym as usize];
                let f = l.files[y.file as usize];
                if y.shndx != SHN_ABS && l.secs[(f.sec0 + y.shndx) as usize].out == NONE {
                    continue; // in a section garbage collection dropped
                }
                let sh = if y.shndx == SHN_ABS {
                    SHN_ABS
                } else {
                    l.secs[(f.sec0 + y.shndx) as usize].out + 1
                };
                put_sym(
                    &mut syms,
                    ob::put_str(&mut st, l.names.spell(gy.name)),
                    y.info,
                    sh,
                    g_addr(l, g as u32),
                    y.size,
                );
            } else if gy.kind == G_SHARED && gy.used {
                put_sym(
                    &mut syms,
                    ob::put_str(&mut st, l.names.spell(gy.name)),
                    STB_GLOBAL << 4 | ast::pick(gy.func, STT_FUNC, STT_NOTYPE),
                    0,
                    0,
                    0,
                );
            }
        }
    }
    let shstrtab_name = ob::put_str(&mut shstr, ".shstrtab");
    let symtab_name = ob::put_str(&mut shstr, ".symtab");
    let strtab_name = ob::put_str(&mut shstr, ".strtab");
    while img.len() % 8 != 0 {
        img.push(0);
    }
    let symtab_off = img.len() as u64;
    img.extend_from_slice(&syms);
    let strtab_off = img.len() as u64;
    img.extend_from_slice(&st);
    let shstr_off = img.len() as u64;
    img.extend_from_slice(&shstr);
    while img.len() % 8 != 0 {
        img.push(0);
    }
    // The section headers: null, the output sections, .symtab, .strtab, .shstrtab.
    let shoff = img.len() as u64;
    let nsh = l.osecs.len() + 4;
    img.resize_default(img.len() + 64);
    let dynstr_ix = l.o[O_DYNSTR] + 1;
    let dynsym_ix = l.o[O_DYNSYM] + 1;
    for i in 0..l.osecs.len() {
        let os = l.osecs[i];
        let loaded = seg_of(os.rank) != 4;
        if !loaded && o.strip {
            put_shdr(img, sh_name[i], SHT_PROGBITS, 0, 0, 0, 0, 0, 0, 1, 0);
            continue;
        }
        let (link, info) = if i as u32 == l.o[O_DYNSYM] {
            (dynstr_ix, 1u32)
        } else if i as u32 == l.o[O_HASH] || i as u32 == l.o[O_VERSYM] || i as u32 == l.o[O_RELA] {
            (dynsym_ix, 0u32)
        } else if i as u32 == l.o[O_VERNEED] {
            (dynstr_ix, nvlib)
        } else if i as u32 == l.o[O_DYNAMIC] {
            (dynstr_ix, 0u32)
        } else {
            (0u32, 0u32)
        };
        let size = ast::pick(i as u32 == l.o[O_RELA], rela_size, os.size);
        put_shdr(
            img,
            sh_name[i],
            os.ty,
            os.flags,
            ast::pick(loaded, os.addr, 0u64),
            os.off,
            size,
            link,
            info,
            os.align,
            os.entsize,
        );
    }
    put_shdr(img, symtab_name, SHT_SYMTAB, 0, 0, symtab_off, syms.len() as u64, nsh as u32 - 2, nloc, 8, 24);
    put_shdr(img, strtab_name, SHT_STRTAB, 0, 0, strtab_off, st.len() as u64, 0, 0, 1, 0);
    put_shdr(img, shstrtab_name, SHT_STRTAB, 0, 0, shstr_off, shstr.len() as u64, 0, 0, 1, 0);
    write_headers(l, img, shoff, nsh as u32);
}

fn put_sym(o: &mut Vector<u8>, name: u32, info: u8, shndx: u32, value: u64, size: u64) {
    ob::w32(o, name);
    o.push(info);
    o.push(STV_DEFAULT);
    ob::w16(o, shndx);
    ob::w64(o, value);
    ob::w64(o, size);
}

fn put_shdr(
    o: &mut Vector<u8>,
    name: u32,
    ty: u32,
    flags: u64,
    addr: u64,
    off: u64,
    size: u64,
    link: u32,
    info: u32,
    align: u64,
    entsize: u64,
) {
    ob::w32(o, name);
    ob::w32(o, ty);
    ob::w64(o, flags);
    ob::w64(o, addr);
    ob::w64(o, off);
    ob::w64(o, size);
    ob::w32(o, link);
    ob::w32(o, info);
    ob::w64(o, align);
    ob::w64(o, entsize);
}

// The ELF header and the program headers.
fn write_headers(l: &L, img: &mut Vector<u8>, shoff: u64, nsh: u32) {
    let mut h = Vector::<u8>::new();
    ob::w64(&mut h, 0x00010102464C457F);
    ob::w64(&mut h, 0);
    ob::w16(&mut h, 3); // ET_DYN: position-independent
    ob::w16(&mut h, ast::pick(l.a64, 183u32, 62u32));
    ob::w32(&mut h, 1);
    ob::w64(&mut h, l.start_at);
    ob::w64(&mut h, 64);
    ob::w64(&mut h, shoff);
    ob::w32(&mut h, 0);
    ob::w16(&mut h, 64);
    ob::w16(&mut h, 56);
    ob::w16(&mut h, l.nph);
    ob::w16(&mut h, 64);
    ob::w16(&mut h, nsh);
    ob::w16(&mut h, nsh - 1);
    let nph = l.nph as u64;
    phdr(&mut h, PT_PHDR, 4, 64, 64, 56 * nph, 56 * nph, 8);
    if !l.shared {
        let oi = l.osecs[l.o[O_INTERP] as usize];
        phdr(&mut h, PT_INTERP, 4, oi.off, oi.addr, oi.size, oi.size, 1);
    }
    let on = l.osecs[l.o[O_NOTE] as usize];
    phdr(&mut h, PT_NOTE, 4, on.off, on.addr, on.size, on.size, 4);
    // The four loadable segments: each one's first section to its last.
    for seg in 0..4u32 {
        let mut lo: u64 = 0;
        let mut flo: u64 = 0;
        let mut hi: u64 = 0;
        let mut fhi: u64 = 0;
        let mut any = false;
        for i in 0..l.osecs.len() {
            let os = l.osecs[i];
            if seg_of(os.rank) != seg {
                continue;
            }
            if !any {
                lo = os.addr;
                flo = os.off;
                any = true;
            }
            if (os.flags & SHF_TLS) == 0 || os.ty != SHT_NOBITS {
                hi = hi.max(os.addr + os.size);
            }
            if os.ty != SHT_NOBITS {
                fhi = fhi.max(os.off + os.size);
            }
        }
        if seg == 0 {
            lo = 0;
            flo = 0;
        }
        let flags: u32 = if seg == 0 {
            4
        } else if seg == 1 {
            5
        } else {
            6
        };
        if !any && seg != 0 {
            continue;
        }
        phdr(&mut h, PT_LOAD, flags, flo, lo, fhi.max(flo) - flo, hi - lo, l.page);
    }
    let od = l.osecs[l.o[O_DYNAMIC] as usize];
    phdr(&mut h, PT_DYNAMIC, 6, od.off, od.addr, od.size, od.size, 8);
    let mut tls_file: u64 = 0;
    // The template's file offset: its first section's (an empty one's is congruent to its address too).
    let mut tls_off: u64 = 0;
    let mut first = true;
    for i in 0..l.osecs.len() {
        let os = l.osecs[i];
        if (os.flags & SHF_TLS) != 0 && first {
            tls_off = os.off;
            first = false;
        }
        if (os.flags & SHF_TLS) != 0 && os.ty != SHT_NOBITS {
            tls_file = os.addr + os.size - l.tls_start;
        }
    }
    if has_tls(l) {
        phdr(&mut h, PT_TLS, 4, tls_off, l.tls_start, tls_file, l.tls_size, l.tls_align);
    }
    if l.o[O_EHHDR] != NONE {
        let hh = l.osecs[l.o[O_EHHDR] as usize];
        phdr(&mut h, PT_GNU_EH_FRAME, 4, hh.off, hh.addr, hh.size, hh.size, 4);
    }
    phdr(&mut h, PT_GNU_STACK, 6, 0, 0, 0, 0, 16);
    // The relro range: the third segment.
    let mut rlo: u64 = 0;
    let mut rhi: u64 = 0;
    let mut rfo: u64 = 0;
    for i in 0..l.osecs.len() {
        let os = l.osecs[i];
        if seg_of(os.rank) == 2 {
            if rlo == 0 {
                rlo = os.addr;
                rfo = os.off;
            }
            rhi = rhi.max(os.addr + os.size);
        }
    }
    phdr(&mut h, PT_GNU_RELRO, 4, rfo, rlo, rhi - rlo, rhi - rlo, 1);
    assert(h.len() as u64 == 64 + 56 * nph, "elf: the program headers' size");
    for i in 0..h.len() {
        img[i] = h[i];
    }
}

fn phdr(h: &mut Vector<u8>, ty: u32, flags: u32, off: u64, addr: u64, filesz: u64, memsz: u64, align: u64) {
    ob::w32(h, ty);
    ob::w32(h, flags);
    ob::w64(h, off);
    ob::w64(h, addr);
    ob::w64(h, addr);
    ob::w64(h, filesz);
    ob::w64(h, memsz);
    ob::w64(h, align);
}
