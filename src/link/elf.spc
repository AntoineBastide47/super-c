// ELF64 Linux linker for x86-64 and arm64: links ELF objects, archives, GNU ld scripts, and glibc
// shared libraries into a PIE executable (`BIND_NOW`, synthesized `_start` calling `GLIBC_2.34`
// `__libc_start_main`) or shared library. Handles local-exec/initial-exec TLS relaxation, `.eh_frame`
// + `.eh_frame_hdr` search table, `--gc-sections`, `--icf=safe`, Ext-TSP ordering, and build-id hash.

import link::util as lu;
import link::ar;
import driver::util as dutil;
import target::native as nat;
import utils::names as nm;
import std::platform::fs;
import ast::ast as ast;
import codegen::obj as ob;
import target::elf as *;
import std::spec::arith as arith;

pub(package) const K_EXE: u8 = 0;
pub(package) const K_SHARED: u8 = 1;

/// Configuration for an ELF64 PIE executable or shared library link (x86-64 or AArch64).
pub(package) struct Opts {
    pub(package) out: String,
    pub(package) kind: u8, /// `K_EXE` or `K_SHARED`
    pub(package) objs: Vector<String>,
    pub(package) libs: Vector<String>,
    pub(package) dirs: Vector<String>,
    pub(package) sysroot: String,
    pub(package) a64: bool, /// true for AArch64, false for x86-64
    pub(package) strip: bool, /// omit `.symtab` and DWARF debug sections
    pub(package) soname: String,
    pub(package) gc: bool, /// drop unreferenced sections (`--gc-sections`)
    pub(package) fold: bool, /// fold identical non-address-taken code sections (`--icf=safe`)
    pub(package) exports: Option<Set<String>>, /// shared-library export filter (`None` exports all default-visibility globals)
    pub(package) mem: *mut lu::Mem,
    pub(package) jobs: u32,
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
const SHN_LORESERVE: u32 = 0xFF00;
const SHN_ABS_RAW: u32 = 0xFFF1;
const SHN_COMMON_RAW: u32 = 0xFFF2;
const SHN_XINDEX: u32 = 0xFFFF;
const SHN_SPECIAL: u32 = 0xFFFF0000;
const SHN_ABS: u32 = SHN_SPECIAL | SHN_ABS_RAW;
const SHN_COMMON: u32 = SHN_SPECIAL | SHN_COMMON_RAW;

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

const X_GLOB_DAT: u32 = 6;
const X_RELATIVE: u32 = 8;
const X_GOTPCREL: u32 = 9;
const X_32S: u32 = 11;
const X_DTPOFF64: u32 = 17;
const X_TPOFF64: u32 = 18;
const X_TLSLD: u32 = 20;
const X_DTPOFF32: u32 = 21;
const X_PC64: u32 = 24;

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

// Loaded ELF64 relocatable object indexing into `L.secs` and `L.syms`.
struct IFile {
    pub(package) path: u32, // index into `L.paths`
    pub(package) sec0: u32,
    pub(package) sym0: u32,
    pub(package) nsym: u32,
}

// Input ELF section owned by `L.secs`; tracks linked `.rela.*`, `.eh_frame` record span, GC liveness, and ICF target.
struct ISec {
    pub(package) file: u32,
    pub(package) name: u32, // interned in `L.sn`
    pub(package) ty: u32, // `SHT_*` section type
    pub(package) rela: u32, // matching `SHT_RELA` section index in `L.secs`, or `lu::NONE`
    pub(package) out: u32, // output section index in `L.osecs`, or `lu::NONE`
    pub(package) link: u32, // `sh_link` resolved to `L.secs` for `SHF_LINK_ORDER`
    pub(package) eh: u32, // first `EhRec` index in `L.eh` (for `.eh_frame` sections)
    pub(package) neh: u32, // number of `EhRec` records parsed from this `.eh_frame`
    pub(package) fold: u32, // canonical ICF target section index, or `lu::NONE`
    pub(package) live: bool,
    pub(package) flags: u64, // `SHF_*` flags
    pub(package) align: u64,
    pub(package) size: u64,
    pub(package) off: usize, // raw payload offset in `inputs.slice(file as usize)`
    pub(package) at: u64, // byte offset inside output section `out`
}

// Parsed CIE/FDE record inside an input `.eh_frame` section; maps old offset to compacted output offset (`lu::NONE` if GC'd).
struct EhRec {
    pub(package) old: u32,
    pub(package) len: u32,
    pub(package) new: u32, // output offset in merged `.eh_frame`, or `lu::NONE` when dropped
    pub(package) cie: bool,
}

// Normalized ELF64 symbol entry (`shndx` carries `SHN_ABS`/`SHN_COMMON` sentinels or resolved `SHT_SYMTAB_SHNDX`).
struct ISym {
    pub(package) name: u32,
    pub(package) info: u8, // `(bind << 4) | type`
    pub(package) other: u8, // `STV_*` visibility
    pub(package) shndx: u32,
    pub(package) value: u64,
    pub(package) size: u64,
    pub(package) file: u32,
}

// Merged global symbol in `L.st`; records strong/weak binding, shared-library symbol version, and GOT/PLT/dynsym slots.
struct GSym {
    pub(package) name: u32,
    pub(package) kind: u8, // `lu::G_*` resolution state
    pub(package) sym: u32, // defining `ISym` index, or `lu::NONE`
    pub(package) lib: u32, // provider `Lib` index for shared imports, or `lu::NONE`
    pub(package) ver: u32, // provider `Ver` index for `VERNEED`, or `lu::NONE`
    pub(package) size: u64,
    pub(package) align: u64,
    pub(package) at: u64, // `.bss` offset for `G_COMMON`
    pub(package) got: u32, // index into `L.got`, or `lu::NONE`
    pub(package) plt: u32, // index into `L.plt`, or `lu::NONE`
    pub(package) dynix: u32, // 1-based `.dynsym` index (0 if not exported/imported dynamically)
    pub(package) used: bool,
    pub(package) strong: bool,
    pub(package) func: bool,
    pub(package) tls: bool,
}

extend GSym as lu::LinkGlobal {
    fn blank(id: u32) GSym {
        return GSym {
            name: id,
            kind: lu::G_UNDEF,
            sym: lu::NONE,
            lib: lu::NONE,
            ver: lu::NONE,
            size: 0,
            align: 1,
            at: 0,
            got: lu::NONE,
            plt: lu::NONE,
            dynix: 0,
            used: false,
            strong: false,
            func: false,
            tls: false,
        };
    }
}

// Output ELF section ordered by `rank` into PT_LOAD segments (RO, RX, RELRO RW, RW, or non-loaded debug).
struct OSec {
    pub(package) name: u32, // interned in `L.sn`
    pub(package) ty: u32,
    pub(package) flags: u64,
    pub(package) align: u64,
    pub(package) rank: u32, // segment-order sort key mapped via `seg_of(rank)`
    pub(package) size: u64,
    pub(package) addr: u64,
    pub(package) off: u64,
    pub(package) entsize: u64,
}

// Discovered shared library (`DT_SONAME`) candidate; `used` marks libraries emitting a `DT_NEEDED` entry.
struct Lib {
    pub(package) soname: String,
    pub(package) used: bool,
}

// GNU symbol version requirement entry (`SHT_GNU_VERNEED`) bound to a specific `Lib`.
struct Ver {
    pub(package) lib: u32,
    pub(package) name: String,
    pub(package) index: u32, // assigned `VERSYM` tag (>= 2), or 0 if unused
}

// Dynamic relocation queued for `.rela.dyn`; `ty == 0` marks a suppressed entry.
struct DRel {
    pub(package) at: u64, // target virtual address
    pub(package) ty: u32, // architecture `R_*` dynamic relocation type
    pub(package) sym: u32, // `.dynsym` index (0 for `*_RELATIVE`)
    pub(package) addend: i64,
}

// Deduplicated initial-exec TLS GOT slot key (`(is_global << 63) | sym_or_global_id`, `addend`).
struct TlsSlot {
    pub(package) key: u64,
    pub(package) addend: i64,
}

extend IFile as Copy {}
extend ISec as Copy {}
extend EhRec as Copy {}
extend ISym as Copy {}
extend GSym as Copy {}
extend OSec as Copy {}
extend DRel as Copy {}
extend TlsSlot as Copy {}

// Linker state for one ELF64 link; owns input/output tables, GOT/PLT/TLS slots, and synthetic role indices.
struct L {
    pub(package) a64: bool,
    pub(package) page: u64, // segment alignment (4 KiB x86-64, 64 KiB AArch64)
    pub(package) files: Vector<IFile>,
    pub(package) paths: Vector<String>,
    pub(package) secs: Vector<ISec>,
    pub(package) syms: Vector<ISym>,
    pub(package) st: lu::SymTab<GSym>,
    pub(package) sn: nm::Names,
    pub(package) libs: Vector<Lib>,
    pub(package) vers: Vector<Ver>,
    pub(package) osecs: Vector<OSec>,
    pub(package) got: Vector<u32>, // global indices occupying `.got`
    pub(package) plt: Vector<u32>, // global indices emitting `.plt` stubs
    pub(package) drels: Vector<DRel>,
    pub(package) dyns: Vector<u32>, // global indices emitted into `.dynsym` (1-based)
    pub(package) skip: Vector<u64>, // `(sec << 32) | rel_idx` entries suppressed by TLS/GOT relaxation
    pub(package) eh: Vector<EhRec>,
    pub(package) nfde: u32, // live FDE count written into `.eh_frame_hdr`
    pub(package) tls_start: u64,
    pub(package) tls_off: u64,
    pub(package) tls_file: u64, // initialized `.tdata` byte span for `PT_TLS.p_filesz`
    pub(package) tls_size: u64, // total `.tdata` + `.tbss` byte span for `PT_TLS.p_memsz`
    pub(package) tls_align: u64,
    pub(package) o: Vector<u32>, // `O_*` role index -> `L.osecs` index (`lu::NONE` if absent)
    pub(package) start_at: u64, // virtual address of synthesized `_start`
    pub(package) nph: u32, // emitted ELF program header count
    pub(package) shared: bool,
    pub(package) lgot: Vector<u32>, // local `ISym` indices requiring private GOT slots
    pub(package) lgot_slot: Map<u32, u32>,
    pub(package) tls_keys: Vector<TlsSlot>,
    pub(package) tls_slot: Map<u64, u32>,
    pub(package) seq: Vector<u32>, // input section indices sorted by Ext-TSP and init-array priority
    pub(package) err: String,
}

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

const NT_GNU_BUILD_ID: u32 = 3;
const BUILD_ID_SIZE: u64 = 8;
const NOTE_SIZE: u64 = 16 + BUILD_ID_SIZE;

/// Link ELF64 objects, archives, and shared libraries configured in `o` into `o.out`.
/// Returns false with the failure reason in `err`.
pub(package) fn link(o: &Opts, err: &mut String) bool {
    let mut l = L {
        a64: o.a64,
        page: ast::pick(o.a64, 0x10000u64, 0x1000u64),
        st: lu::SymTab::<GSym>::new(),
        sn: nm::Names::with_capacity(1 << 10, 1 << 6),
        tls_align: 1,
        shared: o.kind == K_SHARED,
    };
    let ok = run(&mut l, o);
    if !ok {
        err.push_string(&l.err);
    }
    return ok;
}

fn run(l: &mut L, o: &Opts) bool {
    let mut ars = ar::Archives::new();
    let mut inputs = lu::Inputs::new();
    if !ar::load_inputs(l, &mut ars, nat::OBJ_ELF, &o.objs, o.mem, &mut inputs, parse_object) {
        return false;
    }
    let mut sos = Vector::<String>::new();
    if !lib_files(l, o, &mut sos, &mut ars) {
        return false;
    }
    let mut main = lu::NONE;
    let mut lsm = lu::NONE;
    if !l.shared {
        main = l.st.intern("main");
        lsm = l.st.intern("__libc_start_main");
        l.st.gs.index_mut(main as usize).used = true;
        l.st.gs.index_mut(lsm as usize).used = true;
    }
    if !resolve_objects(l, 0) || !ar::take_members(l, &mut ars, &mut inputs) {
        return false;
    }
    if o.gc {
        collect(l, &inputs, main, &o.exports, o.fold, o.jobs);
    }
    mark_used(l, &inputs);
    if !load_libraries(l, &sos) || !finish_symbols(l) || !l.shared && !check_glibc(l, lsm) || !scan(l, &inputs, lsm) {
        return false;
    }
    layout(l, o, &inputs);
    let mut img = Vector::<u8>::new();
    img.resize_default(file_end(l) as usize);
    if !apply(l, &inputs, &mut img, o.jobs) {
        return false;
    }
    if o.strip {
        inputs.clear_free();
        ars.clear_free();
    }
    if !l.shared {
        write_start(l, main, lsm, &mut img);
    }
    write_synthetic(l, &mut img);
    finish(l, o, &mut inputs, &mut ars, &mut img);
    build_id(l, &mut img);
    return lu::write_out(&o.out, &img, &mut l.err);
}

// Hash the complete image while the 8-byte build-id descriptor is still zero (`driver::util::exe_id`).
fn build_id(l: &L, img: &mut Vector<u8>) {
    // Safety: `dutil::str_id` hashes raw bytes without UTF-8 assumptions; `img` is valid for `img.len()`.
    let h = dutil::str_id(unsafe str::from_raw(img.as_ptr(), img.len()));
    lu::p64(img, l.osecs[l.o[O_NOTE] as usize].off as usize + 16, h);
}

extend L as ar::Members {
    fn globals(self: &Self) usize {
        return self.st.gs.len();
    }

    fn wanted(self: &Self, g: usize) bool {
        return self.st.gs[g].kind == lu::G_UNDEF && self.st.gs[g].strong;
    }

    fn global_name(self: &Self, g: usize) str {
        return self.st.spell(self.st.gs[g].name);
    }

    fn enter_member(self: &mut Self, name: str, file_idx: u32, inputs: &lu::Inputs) bool {
        let f0 = self.files.len();
        return parse_object(self, name, file_idx, inputs) && resolve_objects(self, f0);
    }

    fn err_mut(self: &mut Self) &mut String {
        return &mut self.err;
    }
}

fn parse_object(l: &mut L, path: str, file_idx: u32, inputs: &lu::Inputs) bool {
    let b = inputs.slice(file_idx as usize);
    let mach: u32 = ast::pick(l.a64, 183, 62);
    if b.len() < 64 || lu::r32(b, 0) != 0x464C457F || b[4] != 2 || lu::r16(b, 16) != 1 || lu::r16(b, 18) != mach {
        l.err.format_into("'{}' is not a 64-bit relocatable ELF object of the target", path);
        return false;
    }
    l.paths.push(String::from_str(path));
    let fi = l.files.len() as u32;
    assert(fi == file_idx, "elf: input index mismatch");
    let shoff = lu::r64(b, 0x28) as usize;
    let raw_shnum = lu::r16(b, 0x3C) as usize;
    let shnum = if raw_shnum == 0 {
        lu::r64(b, shoff + 32) as usize
    } else {
        raw_shnum
    };
    let raw_shstr = lu::r16(b, 0x3E) as usize;
    let shstr = if raw_shstr == SHN_XINDEX as usize {
        lu::r32(b, shoff + 40) as usize
    } else {
        raw_shstr
    };
    let strs_at = lu::r64(b, shoff + 64 * shstr + 24) as usize;
    let sec0 = l.secs.len() as u32;
    l.secs.reserve(shnum);
    let mut symtab: usize = 0;
    let mut symtab_shndx: usize = 0;
    for k in 0..shnum {
        let h = shoff + 64 * k;
        let ty = lu::r32(b, h + 4);
        let name = l.sn.intern(lu::cstr(b[strs_at..b.len()], lu::r32(b, h) as usize));
        l.secs.push(
            ISec {
                file: fi,
                name: name,
                ty: ty,
                rela: lu::NONE,
                out: lu::NONE,
                link: lu::r32(b, h + 40),
                eh: lu::NONE,
                neh: 0,
                fold: lu::NONE,
                live: true,
                flags: lu::r64(b, h + 8),
                align: lu::r64(b, h + 48).max(1),
                size: lu::r64(b, h + 32),
                off: lu::r64(b, h + 24) as usize,
                at: 0,
            },
        );
        if ty == SHT_SYMTAB {
            symtab = h;
        } else if ty == SHT_SYMTAB_SHNDX {
            symtab_shndx = h;
        }
    }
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
        let so = lu::r64(b, symtab + 24) as usize;
        let n = lu::r64(b, symtab + 32) as usize / 24;
        let strh = shoff + 64 * lu::r32(b, symtab + 40) as usize;
        let st = lu::r64(b, strh + 24) as usize;
        let xoff = ast::pick(symtab_shndx != 0, lu::r64(b, symtab_shndx + 24) as usize, 0usize);
        l.syms.reserve(n);
        for k in 0..n {
            let e = so + 24 * k;
            let raw_sh = lu::r16(b, e + 6);
            let sh = if raw_sh == SHN_XINDEX && symtab_shndx != 0 {
                lu::r32(b, xoff + 4 * k)
            } else if raw_sh >= SHN_LORESERVE {
                SHN_SPECIAL | raw_sh
            } else {
                raw_sh
            };
            l.syms.push(
                ISym {
                    name: l.st.names.intern(lu::cstr(b[st..b.len()], lu::r32(b, e) as usize)),
                    info: b[e + 4],
                    other: b[e + 5],
                    shndx: sh,
                    value: lu::r64(b, e + 8),
                    size: lu::r64(b, e + 16),
                    file: fi,
                },
            );
        }
        nsym = n as u32;
    }
    l.files.push(IFile { path: (l.paths.len() - 1) as u32, sec0: sec0, sym0: sym0, nsym: nsym });
    return true;
}

const fn bind_of(y: ISym) u8 {
    return y.info >> 4;
}

const fn type_of(y: ISym) u8 {
    return y.info & 15;
}

fn resolve_objects(l: &mut L, from: usize) bool {
    for f in from..l.files.len() {
        let fl = l.files[f];
        for k in fl.sym0..fl.sym0 + fl.nsym {
            let y = l.syms[k as usize];
            if bind_of(y) == STB_LOCAL {
                continue;
            }
            let g = l.st.get(y.name);
            let mut gy = l.st.gs[g as usize];
            if y.shndx == SHN_UNDEF {
                gy.strong = gy.strong || bind_of(y) == STB_GLOBAL;
                gy.tls = gy.tls || type_of(y) == STT_TLS;
                l.st.gs[g as usize] = gy;
                continue;
            }
            if y.shndx == SHN_COMMON {
                if gy.kind != lu::G_DEF {
                    gy.kind = lu::G_COMMON;
                    gy.size = gy.size.max(y.size);
                    gy.align = gy.align.max(y.value);
                }
                l.st.gs[g as usize] = gy;
                continue;
            }
            let prev_weak = gy.kind == lu::G_DEF && bind_of(l.syms[gy.sym as usize]) == STB_WEAK;
            let r = lu::check_def(gy.kind, bind_of(y) == STB_WEAK, prev_weak);
            if r == lu::DEF_SKIP {
                continue;
            }
            if r == lu::DEF_DUP {
                let pf = l.syms[gy.sym as usize].file as usize;
                return lu::dup_err(
                    &mut l.err,
                    l.st.spell(y.name),
                    &l.paths[l.files[pf].path as usize],
                    &l.paths[fl.path as usize],
                );
            }
            gy.kind = lu::G_DEF;
            gy.sym = k;
            gy.func = type_of(y) == STT_FUNC;
            gy.tls = type_of(y) == STT_TLS;
            l.st.gs[g as usize] = gy;
        }
    }
    return true;
}

fn load_libraries(l: &mut L, sos: &Vector<String>) bool {
    for i in 0..sos.len() {
        if !load_so(l, &sos[i]) {
            return false;
        }
    }
    return true;
}

fn lib_files(l: &mut L, o: &Opts, sos: &mut Vector<String>, ars: &mut ar::Archives) bool {
    let mut names = Vector::<String>::new();
    for i in 0..o.libs.len() + 1 {
        let s = String::from_str(
            if i < o.libs.len() {
                o.libs[i].as_str()
            } else {
                "c"
            },
        );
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
        if kind == lu::LIB_NONE {
            l.err.format_into("library not found: -l{}", names[i].as_str());
            return false;
        }
        files.truncate(0);
        if kind == lu::LIB_SHARED && !script_files(o, &path, &mut files) || kind == lu::LIB_ARCHIVE {
            files.push(path);
        }
        for k in 0..files.len() {
            let f = files[k].as_str();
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

// Cached library search directories with lazily populated directory listings to avoid repeated `readdir` calls.
struct LibDirs {
    dirs: Vector<String>,
    ents: Vector<Option<Vector<String>>>,
}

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

fn find(ld: &mut LibDirs, name: str, path: &mut String) u8 {
    for d in 0..ld.dirs.len() {
        let so = format("{}/lib{}.so", ld.dirs[d].as_str(), name);
        let a = format("{}/lib{}.a", ld.dirs[d].as_str(), name);
        if lu::is_file(&so) {
            *path = so;
            return lu::LIB_SHARED;
        }
        let v = newest_version(ld, d, name);
        if v.len() != 0 {
            *path = v;
            return lu::LIB_SHARED;
        }
        if lu::is_file(&a) {
            *path = a;
            return lu::LIB_ARCHIVE;
        }
    }
    return lu::LIB_NONE;
}

fn newest_version(ld: &mut LibDirs, d: usize, name: str) String {
    let mut best = String::new();
    let mut best_v: u64 = 0;
    if ld.ents[d].is_none() {
        let mut ents = Vector::<String>::new();
        if let Ok(mut rd) = fs::read_dir(&ld.dirs[d]) {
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
        if let Some(v) = lu::parse_dec(en.slice(pre.len(), en.len())) {
            if best.len() == 0 || v > best_v {
                best_v = v;
                best = format("{}/{}", dir, en);
            }
        }
    }
    return best;
}

fn script_files(o: &Opts, path: str, out: &mut Vector<String>) bool {
    let data = lu::Input::open(path);
    if data.is_none() {
        return false;
    }
    let d = data.unwrap();
    let b = d.as_slice();
    if b.len() >= 4 && lu::r32(b, 0) == 0x464C457F {
        return false;
    }
    let root = if o.sysroot.len() != 0 && path.starts_with(&o.sysroot) {
        o.sysroot.as_str()
    } else {
        ""
    };
    // Safety: `b` is non-ELF linker script text of length `b.len()`, scanned byte-by-byte below.
    let t = unsafe str::from_raw(b.as_ptr(), b.len());
    let mut i: usize = 0;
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

fn load_so(l: &mut L, path: str) bool {
    let data = lu::Input::open_err(path, &mut l.err);
    if data.is_none() {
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
    let mut vix = Vector::<u32>::new();
    if verdef != 0 {
        let mut p = lu::r64(b, verdef + 24) as usize;
        let n = lu::r32(b, verdef + 44) as usize;
        for _ in 0..n {
            let ndx = lu::r16(b, p + 4) as usize;
            let aux = p + lu::r32(b, p + 12) as usize;
            let vname = lu::cstr(strs, lu::r32(b, aux) as usize);
            while vix.len() <= ndx {
                vix.push(lu::NONE);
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
    let vs = ast::pick(versym != 0, lu::r64(b, versym + 24) as usize, 0usize);
    for k in 1..n {
        let e = so + 24 * k;
        let shndx = lu::r16(b, e + 6);
        let bind = b[e + 4] >> 4;
        if shndx == SHN_UNDEF || bind == STB_LOCAL {
            continue;
        }
        let mut ver = lu::NONE;
        if versym != 0 {
            let v = lu::r16(b, vs + 2 * k);
            if (v & 0x8000) != 0 {
                continue;
            }
            if v as usize < vix.len() && v > 1 {
                ver = vix[v as usize];
            }
        }
        let g = l.st.find(lu::cstr(strs, lu::r32(b, e) as usize));
        if g == lu::NONE || l.st.gs[g as usize].kind != lu::G_UNDEF {
            continue;
        }
        let y = l.st.gs.index_mut(g as usize);
        y.kind = lu::G_IMPORT;
        y.lib = lib;
        y.ver = ver;
        y.func = (b[e + 4] & 15) == STT_FUNC || (b[e + 4] & 15) == STT_GNU_IFUNC;
        y.tls = (b[e + 4] & 15) == STT_TLS;
    }
    return true;
}

fn finish_symbols(l: &mut L) bool {
    let mut miss = lu::Missing::new();
    for g in 0..l.st.gs.len() {
        let gy = l.st.gs[g];
        if gy.kind != lu::G_UNDEF {
            continue;
        }
        let s = l.st.spell(gy.name);
        if s == "__dso_handle" || s == "__ehdr_start" {
            l.st.gs.index_mut(g).kind = lu::G_SYNTH;
            continue;
        }
        if !gy.used || !gy.strong {
            continue;
        }
        if l.shared {
            let m = l.st.gs.index_mut(g);
            m.kind = lu::G_IMPORT;
            m.lib = lu::NONE;
            continue;
        }
        miss.add(s);
    }
    return miss.report(&mut l.err);
}

// glibc 2.34's `__libc_start_main` runs `.init_array` itself; older versions rely on C start files.
fn check_glibc(l: &mut L, lsm: u32) bool {
    let gy = l.st.gs[lsm as usize];
    if gy.kind == lu::G_IMPORT && gy.ver != lu::NONE {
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

const fn gof(l: &L, k: u32) u32 {
    let y = l.syms[k as usize];
    if bind_of(y) == STB_LOCAL {
        return lu::NONE;
    }
    return l.st.of(y.name);
}

const fn alloc(s: ISec) bool {
    return (s.flags & SHF_ALLOC) != 0;
}

const fn kept(l: &L, s: ISec) bool {
    if s.ty == SHT_RELA || s.ty == SHT_SYMTAB || s.ty == SHT_SYMTAB_SHNDX || s.ty == SHT_STRTAB || s.ty == SHT_GROUP || s.ty == 0 {
        return false;
    }
    return alloc(s) && s.live || l.sn.spell(s.name).starts_with(".debug_");
}

// `lu::GcHost` adapter traversing ELF `.rela.*` edges plus reverse `.eh_frame` FDE references.
struct ElfGc<'a> {
    l: &'a mut L,
    ehs: &'a Vector<u32>, // `.eh_frame` input section indices
    ix: &'a Vector<Vector<u64>>, // per-section incoming FDE reverse-edge index
}

extend<'a> ElfGc<'a> as lu::GcHost {
    fn gc_visit(self: &mut Self, inputs: &lu::Inputs, s: u32, gc: &mut lu::Gc) {
        let sc = self.l.secs[s as usize];
        if sc.rela == lu::NONE {
            return;
        }
        let rs = self.l.secs[sc.rela as usize];
        let rb = inputs.slice(rs.file as usize);
        let f = self.l.files[sc.file as usize];
        for i in 0..(rs.size / 24) as usize {
            let r = rel_at(rb, rs, i);
            let k = f.sym0 + r.sym;
            reach_sym(self.l, k, gc);
            if !call_rel(self.l, r.ty) {
                gc.take(def_section(self.l, k));
            }
        }
    }

    fn gc_extra(self: &mut Self, inputs: &lu::Inputs, gc: &mut lu::Gc) bool {
        let n0 = gc.work.len();
        for s in 0..self.l.secs.len() {
            let sc = self.l.secs[s];
            if alloc(sc) && !gc.live[s] && (sc.flags & SHF_LINK_ORDER) != 0 && sc.link != 0 {
                if gc.live[(self.l.files[sc.file as usize].sec0 + sc.link) as usize] {
                    gc.mark(s as u32);
                }
            }
        }
        for i in 0..self.ehs.len() {
            eh_reach(self.l, inputs, self.ehs[i], &self.ix[i], gc);
        }
        return gc.work.len() != n0;
    }
}

fn collect(l: &mut L, inputs: &lu::Inputs, main: u32, exports: &Option<Set<String>>, fold: bool, jobs: u32) {
    let mut gc = lu::Gc::new(l.secs.len(), ast::pick(fold, l.secs.len(), 0usize));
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
        if sc.ty == SHT_INIT_ARRAY || sc.ty == SHT_FINI_ARRAY || sc.ty == SHT_PREINIT_ARRAY || sc.ty == SHT_NOTE || (sc.flags & SHF_GNU_RETAIN) != 0 || name.starts_with(
            ".ctors",
        ) || name.starts_with(".dtors") || name == ".init" || name == ".fini" {
            gc.mark(s as u32);
        }
    }
    if main != lu::NONE && l.st.gs[main as usize].kind == lu::G_DEF {
        let k = l.st.gs[main as usize].sym;
        reach_sym(l, k, &mut gc);
        gc.take(def_section(l, k));
    }
    if l.shared {
        for g in 0..l.st.gs.len() {
            let gy = l.st.gs[g];
            if gy.kind == lu::G_DEF && (l.syms[gy.sym as usize].other & 3) == STV_DEFAULT && lu::listed(
                exports,
                l.st.spell(gy.name),
            ) {
                reach_sym(l, gy.sym, &mut gc);
                gc.take(def_section(l, gy.sym));
            }
        }
    }
    let mut ix = Vector::<Vector<u64>>::with_capacity(ehs.len());
    for i in 0..ehs.len() {
        ix.push(rel_index(l, inputs, ehs[i]));
    }
    {
        let mut h = ElfGc { l: l, ehs: &ehs, ix: &ix };
        lu::run_gc(&mut h, inputs, &mut gc);
    }
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if alloc(sc) && l.sn.spell(sc.name) != ".eh_frame" {
            l.secs.index_mut(s).live = gc.live[s];
        }
    }
    if fold {
        fold_code(l, inputs, &ehs, &ix, &gc.taken, jobs);
    }
    for i in 0..ehs.len() {
        eh_records(l, inputs, ehs[i], &ix[i]);
    }
}

fn rel_index(l: &L, inputs: &lu::Inputs, s: u32) Vector<u64> {
    let sc = l.secs[s as usize];
    let mut ix = Vector::<u64>::new();
    if sc.rela == lu::NONE {
        return ix;
    }
    let rs = l.secs[sc.rela as usize];
    let b = inputs.slice(rs.file as usize);
    let n = (rs.size / 24) as usize;
    ix.reserve(n);
    for i in 0..n {
        ix.push(rel_at(b, rs, i).off << 32 | i as u64);
    }
    ix.sort();
    return ix;
}

const fn first_at(ix: []u64, off: u64) usize {
    return lu::bsearch(0, ix.len(), |m: usize| ix[m] >> 32 < off);
}

const fn eh_fdes<F: fn(usize, usize, usize)>(b: []u8, sc: ISec, f: F) {
    let mut p: usize = 0;
    let end = sc.size as usize;
    while p + 8 <= end {
        let len = lu::r32(b, sc.off + p) as usize;
        if len == 0 || len == 0xFFFFFFFF {
            break;
        }
        let id = lu::r32(b, sc.off + p + 4) as usize;
        if id != 0 && id <= p + 4 {
            f(p, len, id);
        }
        p += 4 + len;
    }
}

fn reach_range(l: &L, inputs: &lu::Inputs, s: u32, ix: []u64, gc: &mut lu::Gc, lo: u64, hi: u64) {
    let sc = l.secs[s as usize];
    let rs = l.secs[sc.rela as usize];
    let b = inputs.slice(rs.file as usize);
    let f = l.files[sc.file as usize];
    for k in first_at(ix, lo)..ix.len() {
        if ix[k] >> 32 >= hi {
            break;
        }
        let r = rel_at(b, rs, (ix[k] & 0xFFFFFFFF) as usize);
        reach_sym(l, f.sym0 + r.sym, gc);
    }
}

const fn call_rel(l: &L, ty: u32) bool {
    return ast::pick(l.a64, ty == R_AARCH64_CALL26 || ty == R_AARCH64_JUMP26, ty == R_X86_64_PLT32);
}

extend L as lu::FoldHost {
    fn fold_rels(self: &mut Self, inputs: &lu::Inputs, s: u32, ci: &Vector<u32>, rs: &mut Vector<lu::FoldRel>) {
        let sc = self.secs[s as usize];
        if sc.rela == lu::NONE {
            return;
        }
        let f = self.files[sc.file as usize];
        let ra = self.secs[sc.rela as usize];
        let b = inputs.slice(ra.file as usize);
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
            let g = gof(self, k);
            let y = self.syms[k as usize];
            let d = def_section(self, k);
            if d != lu::NONE && ci[d as usize] != 0 {
                let mut dk = k;
                if g != lu::NONE {
                    dk = self.st.gs[g as usize].sym;
                }
                fr.part = ci[d as usize] - 1;
                fr.val = self.syms[dk as usize].value.wrapping_add(r.addend as u64);
            } else if g != lu::NONE {
                fr.tgt = lu::FOLD_GLOBAL | g as u64;
            } else if y.shndx == SHN_ABS {
                fr.tgt = lu::FOLD_ABS;
                fr.val = y.value.wrapping_add(r.addend as u64);
            } else if d != lu::NONE {
                fr.tgt = lu::FOLD_SECTION | d as u64;
                fr.val = y.value.wrapping_add(r.addend as u64);
            } else {
                fr.tgt = lu::FOLD_SECTION | 1u64 << 31 | k as u64;
            }
            rs.push(fr);
        }
    }

    fn fold_apply(self: &mut Self, from: u32, into: u32) {
        let ms = self.secs.index_mut(from as usize);
        ms.live = false;
        ms.fold = into;
    }
}

fn fold_code(l: &mut L, inputs: &lu::Inputs, ehs: &Vector<u32>, ix: &Vector<Vector<u64>>, taken: &Vector<u8>, jobs: u32) {
    let ns = l.secs.len();
    let mut cand = Vector::<bool>::new();
    cand.resize_default(ns);
    let mut nc: u32 = 0;
    for s in 0..ns {
        let sc = l.secs[s];
        if taken[s] == 0 && sc.live && alloc(sc) && (sc.flags & SHF_EXECINSTR) != 0 && sc.ty == SHT_PROGBITS && sc.size != 0 {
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
        let b = inputs.slice(sc.file as usize);
        let x = ix[i].as_slice();
        eh_fdes(
            b,
            sc,
            |p: usize, len: usize, id: usize| {
                let fs = reloc_section(l, inputs, ehs[i], x, (p + 8) as u64);
                let cie = p + 4 - id;
                let cend = cie + 4 + lu::r32(b, sc.off + cie) as usize;
                let own = first_at(x, (p + 9) as u64) < first_at(x, (p + 4 + len) as u64);
                let personality = first_at(x, cie as u64) < first_at(x, cend as u64);
                if fs != lu::NONE && (own || personality) {
                    cand[fs as usize] = false;
                }
            },
        );
    }
    let mut all = Vector::<lu::FoldPart>::new();
    let mut pfiles = Vector::<u32>::new();
    for s in 0..ns {
        if !cand[s] {
            continue;
        }
        let sc = l.secs[s];
        let mut rank: u32 = 0;
        let name = out_name(l, sc, &mut rank);
        let key = lu::hash_str(sc.flags ^ sc.align << 40 ^ rank as u64 << 20, name);
        all.push(lu::FoldPart { at: sc.off, len: sc.size as usize, key: key, hash: 0, r0: s as u32, rn: 0 });
        pfiles.push(sc.file);
    }
    lu::run_fold_inputs(l, &mut all, &pfiles, inputs, ns, jobs);
}

const fn def_section(l: &L, k: u32) u32 {
    let mut d = k;
    let g = gof(l, k);
    if g != lu::NONE {
        if l.st.gs[g as usize].kind != lu::G_DEF {
            return lu::NONE;
        }
        d = l.st.gs[g as usize].sym;
    }
    let y = l.syms[d as usize];
    if y.shndx == SHN_UNDEF || y.shndx >= SHN_SPECIAL {
        return lu::NONE;
    }
    return l.files[y.file as usize].sec0 + y.shndx;
}

fn reach_sym(l: &L, k: u32, gc: &mut lu::Gc) {
    let s = def_section(l, k);
    if s != lu::NONE {
        let sc = l.secs[s as usize];
        if alloc(sc) && l.sn.spell(sc.name) != ".eh_frame" {
            gc.mark(s);
        }
    }
}

const fn reloc_section(l: &L, inputs: &lu::Inputs, s: u32, ix: []u64, off: u64) u32 {
    let k = first_at(ix, off);
    if k < ix.len() && ix[k] >> 32 == off {
        let sc = l.secs[s as usize];
        let rs = l.secs[sc.rela as usize];
        let f = l.files[sc.file as usize];
        let r = rel_at(inputs.slice(rs.file as usize), rs, (ix[k] & 0xFFFFFFFF) as usize);
        return def_section(l, f.sym0 + r.sym);
    }
    return lu::NONE;
}

fn eh_reach(l: &L, inputs: &lu::Inputs, e: u32, ix: []u64, gc: &mut lu::Gc) {
    let sc = l.secs[e as usize];
    let b = inputs.slice(sc.file as usize);
    eh_fdes(
        b,
        sc,
        |p: usize, len: usize, id: usize| {
            let fs = reloc_section(l, inputs, e, ix, (p + 8) as u64);
            if fs != lu::NONE && gc.live[fs as usize] {
                reach_range(l, inputs, e, ix, gc, (p + 12) as u64, (p + 4 + len) as u64);
                let cie = p + 4 - id;
                reach_range(l, inputs, e, ix, gc, cie as u64, cie as u64 + 4 + lu::r32(b, sc.off + cie) as u64);
            }
        },
    );
}

fn eh_records(l: &mut L, inputs: &lu::Inputs, e: u32, ix: []u64) {
    let sc = l.secs[e as usize];
    let b = inputs.slice(sc.file as usize);
    let first = l.eh.len() as u32;
    let mut p: usize = 0;
    let end = sc.size as usize;
    while p + 4 <= end {
        let len = lu::r32(b, sc.off + p) as usize;
        if len == 0 {
            l.eh.push(EhRec { old: p as u32, len: 4, new: 0, cie: false });
            break;
        }
        let cie = lu::r32(b, sc.off + p + 4) == 0;
        let mut keep = false;
        if !cie {
            let fs = reloc_section(l, inputs, e, ix, (p + 8) as u64);
            keep = fs == lu::NONE || l.secs[fs as usize].live;
        }
        l.eh.push(EhRec { old: p as u32, len: (4 + len) as u32, new: ast::pick(keep, 0u32, lu::NONE), cie: cie });
        p += 4 + len;
    }
    let last = l.eh.len() as u32;
    for i in first..last {
        let r = l.eh[i as usize];
        if r.cie || r.len == 4 || r.new == lu::NONE {
            continue;
        }
        let j = eh_find(l, first, last, r.old + 4 - lu::r32(b, sc.off + r.old as usize + 4));
        if j != lu::NONE {
            l.eh.index_mut(j as usize).new = 0;
        }
    }
    let mut size: u32 = 0;
    let mut any = false;
    for i in first..last {
        let r = l.eh[i as usize];
        if r.new != lu::NONE {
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

const fn eh_find(l: &L, first: u32, last: u32, off: u32) u32 {
    let i = lu::bsearch(first as usize, last as usize, |m: usize| l.eh[m].old <= off);
    if i == first as usize {
        return lu::NONE;
    }
    let r = l.eh[i - 1];
    return ast::pick(off < r.old + r.len, (i - 1) as u32, lu::NONE);
}

// Decoded 24-byte `Elf64_Rela` entry read from an input relocation section.
struct Rel {
    pub(package) off: u64,
    pub(package) ty: u32,
    pub(package) sym: u32, // object-local symbol table index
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

fn skip_rel(l: &mut L, s: u32, off: u64) {
    l.skip.push(s as u64 << 32 | off);
}

const fn skipped(l: &L, s: u32, off: u64) bool {
    return l.skip.binary_search(&(s as u64 << 32 | off)).is_ok();
}

fn mark_used(l: &mut L, inputs: &lu::Inputs) {
    if !l.a64 {
        for s in 0..l.secs.len() {
            let sc = l.secs[s];
            if sc.rela == lu::NONE || !kept(l, sc) {
                continue;
            }
            let b = inputs.slice(sc.file as usize);
            let rs = l.secs[sc.rela as usize];
            let rb = inputs.slice(rs.file as usize);
            for i in 0..(rs.size / 24) as usize {
                let r = rel_at(rb, rs, i);
                if r.ty == R_X86_64_TLSGD {
                    skip_rel(l, s as u32, r.off + 8);
                } else if r.ty == X_TLSLD && !l.shared {
                    let p = sc.off + r.off as usize + 4;
                    if p + 2 <= b.len() && (b[p] == 0xFF && b[p + 1] == 0x15 || b[p] == 0x67 && b[p + 1] == 0xE8) {
                        skip_rel(l, s as u32, r.off + 6);
                    } else if p < b.len() && b[p] == 0xE8 {
                        skip_rel(l, s as u32, r.off + 5);
                    }
                }
            }
        }
        l.skip.sort();
    }
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if sc.rela == lu::NONE || !kept(l, sc) {
            continue;
        }
        let rs = l.secs[sc.rela as usize];
        let rb = inputs.slice(rs.file as usize);
        let f = l.files[sc.file as usize];
        for i in 0..(rs.size / 24) as usize {
            let r = rel_at(rb, rs, i);
            if skipped(l, s as u32, r.off) {
                continue;
            }
            let g = gof(l, f.sym0 + r.sym);
            if g != lu::NONE {
                l.st.gs.index_mut(g as usize).used = true;
            }
        }
    }
}

fn scan(l: &mut L, inputs: &lu::Inputs, lsm: u32) bool {
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if sc.rela == lu::NONE || !kept(l, sc) {
            continue;
        }
        let b = inputs.slice(sc.file as usize);
        let rs = l.secs[sc.rela as usize];
        let rb = inputs.slice(rs.file as usize);
        let f = l.files[sc.file as usize];
        for i in 0..(rs.size / 24) as usize {
            let r = rel_at(rb, rs, i);
            if skipped(l, s as u32, r.off) {
                continue;
            }
            let k = f.sym0 + r.sym;
            let g = gof(l, k);
            if tls_desc_nop(l, r.ty) {
                continue;
            }
            if tls_uses_ie(l, g, r.ty) {
                let add = ast::pick(!l.a64 && r.ty == R_X86_64_TLSGD, r.addend + 4, r.addend);
                tls_slot(l, g, k, add);
                continue;
            }
            if !l.a64 && r.ty == X_TLSLD && l.shared {
                l.err.format_into(
                    "'{}': x86-64 local-dynamic TLS (TLSLD) is not supported in a shared library",
                    l.paths[f.path as usize].as_str(),
                );
                return false;
            }
            if !l.a64 && r.ty == R_X86_64_TPOFF32 && l.shared {
                l.err.format_into(
                    "'{}': a local-exec thread-local access in a shared library",
                    l.paths[f.path as usize].as_str(),
                );
                return false;
            }
            let op = if r.off >= 2 {
                b[sc.off + r.off as usize - 2] as u16 << 8 | b[sc.off + r.off as usize - 1] as u16
            } else {
                0u16
            };
            if call_relaxes(l, g, r, op) {
                continue;
            }
            let abs64 = r.ty == R_X86_64_64 && !l.a64 || r.ty == R_AARCH64_ABS64 && l.a64;
            if g == lu::NONE {
                if alloc(sc) && abs64 {
                    if (sc.flags & SHF_WRITE) == 0 {
                        l.err.format_into(
                            "'{}': an absolute address in read-only section {}",
                            l.paths[f.path as usize].as_str(),
                            l.sn.spell(sc.name),
                        );
                        return false;
                    }
                    l.drels.push(DRel { at: 0, ty: 0, sym: 0, addend: 0 });
                } else if is_got(l, r.ty) && l.lgot_slot.get(&k).is_none() {
                    let n = l.lgot.len() as u32;
                    let _ = l.lgot_slot.insert(k, n);
                    l.lgot.push(k);
                }
                continue;
            }
            let shared = l.st.gs[g as usize].kind == lu::G_IMPORT;
            let undef_weak = l.st.gs[g as usize].kind == lu::G_UNDEF;
            if is_got(l, r.ty) {
                need_got(l, g);
            } else if call_rel(l, r.ty) && shared {
                if l.st.gs[g as usize].plt == lu::NONE {
                    l.st.gs.index_mut(g as usize).plt = l.plt.len() as u32;
                    l.plt.push(g);
                    need_got(l, g);
                }
            } else if abs64 && alloc(sc) {
                if (sc.flags & SHF_WRITE) == 0 {
                    l.err.format_into(
                        "'{}': an absolute address in read-only section {}",
                        l.paths[f.path as usize].as_str(),
                        l.sn.spell(sc.name),
                    );
                    return false;
                }
                if !undef_weak {
                    l.drels.push(DRel { at: 0, ty: 0, sym: 0, addend: 0 });
                }
            } else if shared && alloc(sc) {
                l.err.format_into(
                    "'{}': relocation type {} to '{}', which a library defines",
                    l.paths[f.path as usize].as_str(),
                    r.ty,
                    l.st.spell(l.st.gs[g as usize].name),
                );
                return false;
            }
        }
    }
    if !l.shared {
        need_got(l, lsm);
    }
    for g in 0..l.st.gs.len() {
        let gy = l.st.gs[g];
        if gy.kind == lu::G_IMPORT && gy.used && gy.lib != lu::NONE {
            l.libs.index_mut(gy.lib as usize).used = true;
            if gy.ver != lu::NONE {
                l.vers.index_mut(gy.ver as usize).index = 1;
            }
        }
    }
    return true;
}

const fn tls_desc_nop(l: &L, ty: u32) bool {
    return l.a64 && (ty == R_AARCH64_TLSDESC_ADD_LO12 || ty == R_AARCH64_TLSDESC_CALL);
}

const fn tls_uses_ie(l: &L, g: u32, ty: u32) bool {
    let ie = l.shared || g != lu::NONE && l.st.gs[g as usize].kind == lu::G_IMPORT;
    if !ie {
        return false;
    }
    return !l.a64 && ty == R_X86_64_TLSGD || l.a64 && (ty == R_AARCH64_TLSDESC_ADR_PAGE21 || ty == R_AARCH64_TLSDESC_LD64_LO12 || ty == A_TLSIE_ADR_GOTTPREL_PAGE21 || ty == A_TLSIE_LD64_GOTTPREL_LO12_NC);
}

const fn tls_key(g: u32, k: u32) u64 {
    return ast::pick(g != lu::NONE, 1u64 << 63 | g as u64, k);
}

fn tls_slot(l: &mut L, g: u32, k: u32, addend: i64) {
    let key = tls_key(g, k);
    if addend == 0 {
        if l.tls_slot.get(&key).is_none() {
            let n = l.tls_keys.len() as u32;
            let _ = l.tls_slot.insert(key, n);
            l.tls_keys.push(TlsSlot { key: key, addend: 0 });
        }
        return;
    }
    for i in 0..l.tls_keys.len() {
        if l.tls_keys[i].key == key && l.tls_keys[i].addend == addend {
            return;
        }
    }
    l.tls_keys.push(TlsSlot { key: key, addend: addend });
}

fn tls_got_addr(l: &L, k: u32, addend: i64) u64 {
    let key = tls_key(gof(l, k), k);
    let mut slot: u32 = 0;
    if addend == 0 {
        slot = *l.tls_slot.get(&key).unwrap();
    } else {
        for i in 0..l.tls_keys.len() {
            if l.tls_keys[i].key == key && l.tls_keys[i].addend == addend {
                slot = i as u32;
                break;
            }
        }
    }
    return l.osecs[l.o[O_GOT] as usize].addr + 8 * (l.got.len() + l.lgot.len() + slot as usize) as u64;
}

fn slot_addr(l: &L, g: u32, k: u32) u64 {
    if g != lu::NONE {
        return got_addr(l, g);
    }
    return l.osecs[l.o[O_GOT] as usize].addr + 8 * (l.got.len() as u64 + (*l.lgot_slot.get(&k).unwrap()) as u64);
}

const fn call_relaxes(l: &L, g: u32, r: Rel, op: u16) bool {
    if l.a64 || r.ty != R_X86_64_GOTPCRELX || op != 0xFF15 || r.addend != -4 {
        return false;
    }
    return g == lu::NONE || l.st.gs[g as usize].kind == lu::G_DEF && !(l.shared && exported(l, g));
}

const fn is_got(l: &L, ty: u32) bool {
    return ast::pick(
        l.a64,
        ty == R_AARCH64_ADR_GOT_PAGE || ty == R_AARCH64_LD64_GOT_LO12_NC,
        ty == X_GOTPCREL || ty == R_X86_64_GOTPCRELX || ty == R_X86_64_REX_GOTPCRELX,
    );
}

fn need_got(l: &mut L, g: u32) {
    if l.st.gs[g as usize].got == lu::NONE {
        l.st.gs.index_mut(g as usize).got = l.got.len() as u32;
        l.got.push(g);
    }
}

fn out_section(l: &mut L, name: str, ty: u32, flags: u64, rank: u32) u32 {
    let id = l.sn.intern(name);
    for i in 0..l.osecs.len() {
        if l.osecs[i].name == id {
            return i as u32;
        }
    }
    l.osecs.push(OSec { name: id, ty: ty, flags: flags, align: 1, rank: rank, size: 0, addr: 0, off: 0, entsize: 0 });
    return (l.osecs.len() - 1) as u32;
}

const fn out_name<'a>(l: &'a L, s: ISec, rank: &mut u32) str<'a> {
    let n = l.sn.spell(s.name);
    if !alloc(s) {
        *rank = 900;
        return n;
    }
    if (s.flags & SHF_TLS) != 0 {
        *rank = ast::pick(s.ty == SHT_NOBITS, 410u32, 400u32);
        return ast::pick(s.ty == SHT_NOBITS, ".tbss", ".tdata");
    }
    if (s.flags & SHF_EXECINSTR) != 0 {
        *rank = 300;
        return ast::pick(n.starts_with(".text"), ".text", n);
    }
    if s.ty == SHT_INIT_ARRAY || n.starts_with(".init_array") {
        *rank = 420;
        return ".init_array";
    }
    if s.ty == SHT_FINI_ARRAY || n.starts_with(".fini_array") {
        *rank = 421;
        return ".fini_array";
    }
    if s.ty == SHT_PREINIT_ARRAY || n.starts_with(".preinit_array") {
        *rank = 419;
        return ".preinit_array";
    }
    if n == ".eh_frame" {
        *rank = 210;
        return n;
    }
    if (s.flags & SHF_WRITE) == 0 {
        *rank = 100;
        return ast::pick(n.starts_with(".rodata"), ".rodata", n);
    }
    if n.starts_with(".data.rel.ro") {
        *rank = 430;
        return ".data.rel.ro";
    }
    if s.ty == SHT_NOBITS {
        *rank = 600;
        return ast::pick(n.starts_with(".bss"), ".bss", n);
    }
    *rank = 500;
    return ast::pick(n.starts_with(".data"), ".data", n);
}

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

fn grow(l: &mut L, o: u32, size: u64, align: u64) u64 {
    let os = l.osecs.index_mut(o as usize);
    os.align = os.align.max(align);
    os.size = lu::align_up(os.size, align);
    let at = os.size;
    os.size += size;
    return at;
}

const fn congruent(off: u64, va: u64, page: u64) u64 {
    let no = off - off % page + va % page;
    if no < off {
        return no + page;
    }
    return no;
}

// Assign live input sections, COMMON globals, `.eh_frame`/`.eh_frame_hdr`, and dynamic tables to
// ranked output sections, then compute page-congruent virtual addresses and file offsets for each
// PT_LOAD segment, record `PT_TLS` bounds, and redirect ICF-folded sections to their canonical offset.
fn layout(l: &mut L, o: &Opts, inputs: &lu::Inputs) {
    for _ in 0..O_COUNT {
        l.o.push(lu::NONE);
    }
    // Create fixed dynamic/runtime output sections and place live input sections in Ext-TSP / init-array order.
    if !l.shared {
        role(l, O_INTERP, ".interp", SHT_PROGBITS, SHF_ALLOC, 10);
    }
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
    let text = l.o[O_TEXT] as usize;
    l.osecs.index_mut(text).size = ast::pick(l.shared, 0u64, start_size(l.a64));
    l.osecs.index_mut(text).align = ast::pick(l.a64 && !l.shared, lu::KEEP_LINE, 16u64);
    let mut has_eh = false;
    let mut prev = String::new();
    let mut prev_o = lu::NONE;
    l.seq = code_order(l, inputs);
    sort_init_fini(l);
    for i in 0..l.seq.len() {
        let s = l.seq[i] as usize;
        let sc = l.secs[s];
        if !kept(l, sc) || l.sn.spell(sc.name) == ".note.GNU-stack" {
            continue;
        }
        let mut rank: u32 = 0;
        let o = if prev_o != lu::NONE && out_name(l, sc, &mut rank) == prev.as_str() {
            prev_o
        } else {
            let name = String::from_str(out_name(l, sc, &mut rank));
            let ty = ast::pick(sc.ty == SHT_X86_64_UNWIND, SHT_PROGBITS, sc.ty);
            prev_o = out_section(l, &name, ty, sc.flags & (SHF_ALLOC | SHF_WRITE | SHF_EXECINSTR | SHF_TLS), rank);
            has_eh = has_eh || name.as_str() == ".eh_frame";
            prev = name;
            prev_o
        };
        let at = grow(l, o, sc.size, sc.align);
        let ms = l.secs.index_mut(s);
        ms.out = o;
        ms.at = at;
    }
    for g in 0..l.st.gs.len() {
        let gy = l.st.gs[g];
        if gy.kind != lu::G_COMMON {
            continue;
        }
        role(l, O_BSS, ".bss", SHT_NOBITS, SHF_ALLOC | SHF_WRITE, 600);
        let at = grow(l, l.o[O_BSS], gy.size, gy.align);
        l.st.gs.index_mut(g).at = at;
    }
    if has_eh {
        l.nfde = count_fdes(l, inputs);
        role(l, O_EHHDR, ".eh_frame_hdr", SHT_PROGBITS, SHF_ALLOC, 200);
        role(l, O_EH, ".eh_frame", SHT_PROGBITS, SHF_ALLOC, 210);
        l.osecs.index_mut(l.o[O_EH] as usize).size += 4;
        set(l, O_EHHDR, 12 + 8 * l.nfde as u64, 4, 0);
    }
    dyn_tables(l, o);
    // Order output sections by segment rank (RO, RX, RELRO RW, RW, debug) and remap all indices.
    let n = l.osecs.len();
    let mut keys = Vector::<u64>::with_capacity(n);
    for i in 0..n {
        keys.push(l.osecs[i].rank as u64 << 32 | i as u64);
    }
    let newix = lu::sort_reorder(&mut l.osecs, &mut keys);
    for s in 0..l.secs.len() {
        l.secs.index_mut(s).out = lu::remap(l.secs[s].out, &newix);
    }
    for r in 0..O_COUNT {
        l.o[r] = lu::remap(l.o[r], &newix);
    }
    l.nph = nphdrs(l);
    let mut max_tls_al: u64 = 0;
    let mut first_tls: usize = n;
    for i in 0..n {
        if (l.osecs[i].flags & SHF_TLS) != 0 {
            if first_tls == n {
                first_tls = i;
            }
            max_tls_al = max_tls_al.max(l.osecs[i].align);
        }
    }
    // Propagate max TLS alignment to the first TLS section so `PT_TLS.p_vaddr % PT_TLS.p_align == 0`.
    if first_tls != n && l.osecs[first_tls].align < max_tls_al {
        l.osecs.index_mut(first_tls).align = max_tls_al;
    }
    // Assign page-congruent file offsets and virtual addresses across PT_LOAD segments, running AArch64 keep-code layout.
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
            let m = l.osecs.index_mut(i);
            m.addr = va;
            m.off = congruent(off, va, l.page);
            if (os.flags & SHF_TLS) == 0 {
                va += os.size;
            }
            continue;
        }
        off = lu::align_up(off, os.align);
        va = lu::align_up(va, os.align);
        if off % l.page != va % l.page {
            off = congruent(off, va, l.page);
        }
        let size = keep_code(l, inputs, i as u32, va);
        let m = l.osecs.index_mut(i);
        m.addr = va;
        m.off = off;
        m.size = size;
        off += size;
        va += size;
    }
    // Compute PT_TLS extent (filesz/memsz/align) and alias ICF-folded input sections to their canon.
    let mut first = true;
    for i in 0..n {
        let os = l.osecs[i];
        if (os.flags & SHF_TLS) != 0 {
            if first {
                l.tls_start = os.addr;
                l.tls_off = os.off;
                first = false;
            }
            if os.ty != SHT_NOBITS {
                l.tls_file = os.addr + os.size - l.tls_start;
            }
            l.tls_size = os.addr + os.size - l.tls_start;
            l.tls_align = l.tls_align.max(os.align);
        }
    }
    for s in 0..l.secs.len() {
        let d = l.secs[s].fold;
        if d != lu::NONE {
            let c = l.secs[d as usize];
            let ms = l.secs.index_mut(s);
            ms.out = c.out;
            ms.at = c.at;
        }
    }
}

const fn array_prio(name: str, base: str) u64 {
    if name.len() > base.len() + 1 && name.starts_with(base) && name.byte_at(base.len()) == b'.' {
        if let Some(v) = lu::parse_dec(name.slice(base.len() + 1, name.len())) {
            return v;
        }
    }
    return 65536;
}

fn sort_init_fini(l: &mut L) {
    let bases: [str; 3] = [".init_array", ".fini_array", ".preinit_array"];
    let tys: [u32; 3] = [SHT_INIT_ARRAY, SHT_FINI_ARRAY, SHT_PREINIT_ARRAY];
    for kind in 0..3usize {
        let mut pos = Vector::<usize>::new();
        let mut items = Vector::<(u64, usize, u32)>::new();
        for i in 0..l.seq.len() {
            let s = l.seq[i];
            let sc = l.secs[s as usize];
            if !kept(l, sc) {
                continue;
            }
            let n = l.sn.spell(sc.name);
            if sc.ty == tys[kind] || n.starts_with(bases[kind]) {
                pos.push(i);
                items.push((array_prio(n, bases[kind]), i, s));
            }
        }
        if items.len() > 1 {
            items.sort();
            for j in 0..items.len() {
                l.seq[pos[j]] = items[j].2;
            }
        }
    }
}

const fn canon_sec(l: &L, mut sec: u32) u32 {
    for _ in 0..4u32 {
        if sec == lu::NONE || l.secs[sec as usize].fold == lu::NONE {
            break;
        }
        sec = l.secs[sec as usize].fold;
    }
    return sec;
}

fn code_order(l: &L, inputs: &lu::Inputs) Vector<u32> {
    let ns = l.secs.len();
    let mut text = Vector::<bool>::with_capacity(ns);
    let mut skey = Vector::<u64>::with_capacity(ns);
    let mut ukeys = Vector::<u64>::new();
    for s in 0..ns {
        let sc = l.secs[s];
        let nm = l.sn.spell(sc.name);
        let is_text = kept(l, sc) && (sc.flags & SHF_EXECINSTR) != 0 && nm.starts_with(".text");
        text.push(is_text);
        if is_text {
            let cl = text_class(nm) as u64;
            let k = cl << 32 | sc.file as u64;
            skey.push(k);
            ukeys.push(k);
        } else {
            skey.push(0);
        }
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
        let lo = lu::bsearch(0, nb, |m: usize| ukeys[m] < k);
        bucket.push(lo as u32);
    }
    let mut cb = lu::CallBuckets::new(ns, nb, bucket);
    let mut has_calls = Vector::<bool>::new();
    for _ in 0..l.files.len() {
        has_calls.push(false);
    }
    for s in 0..ns {
        let sc = l.secs[s];
        if sc.ty == SHT_PROGBITS && sc.size >= 12 && l.sn.spell(sc.name) == ob::CALLS_ELF {
            has_calls[sc.file as usize] = true;
            cb.read_records(
                inputs.slice(sc.file as usize),
                sc.off,
                sc.size,
                l.files[sc.file as usize].sym0,
                |k: u32| {
                    let sec = canon_sec(l, def_section(l, k));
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
    for s in 0..ns {
        if !text[s] {
            continue;
        }
        let sc = l.secs[s];
        if has_calls[sc.file as usize] || sc.rela == lu::NONE {
            continue;
        }
        let rs = l.secs[sc.rela as usize];
        let rb = inputs.slice(rs.file as usize);
        let f = l.files[sc.file as usize];
        for i in 0..(rs.size / 24) as usize {
            let r = rel_at(rb, rs, i);
            if call_rel(l, r.ty) {
                let to = canon_sec(l, def_section(l, f.sym0 + r.sym));
                if to != lu::NONE {
                    cb.edge(s as u32, sc.size, to, l.secs[to as usize].size, ob::CALL_UNIT);
                }
            }
        }
    }
    return cb.seq(&text);
}

const fn text_class(n: str) u32 {
    if n == ".text.hot" || n.starts_with(".text.hot.") {
        return 0;
    }
    return ast::pick(n == ".text.unlikely" || n.starts_with(".text.unlikely."), 2u32, 1u32);
}

fn keep_code(l: &mut L, inputs: &lu::Inputs, q: u32, addr: u64) u64 {
    let os = l.osecs[q as usize];
    let mut size = os.size;
    if !l.a64 || (os.flags & SHF_EXECINSTR) == 0 || os.ty != SHT_PROGBITS {
        return size;
    }
    let mut moved: u64 = 0;
    for i in 0..l.seq.len() {
        let s = l.seq[i] as usize;
        let sc = l.secs[s];
        if sc.out != q {
            continue;
        }
        let is_code = sc.ty == SHT_PROGBITS && (sc.flags & SHF_EXECINSTR) != 0;
        let at = lu::keep_pad_step(
            inputs.slice(sc.file as usize),
            sc.off,
            sc.size,
            addr,
            sc.align,
            lu::KEEP_LINE,
            is_code,
            sc.at,
            &mut moved,
        );
        l.secs.index_mut(s).at = at;
        size = at + sc.size;
    }
    return size;
}

fn role(l: &mut L, r: usize, name: str, ty: u32, flags: u64, rank: u32) {
    let o = out_section(l, name, ty, flags, rank);
    l.o[r] = o;
}

const fn has_tls(l: &L) bool {
    for i in 0..l.osecs.len() {
        if (l.osecs[i].flags & SHF_TLS) != 0 {
            return true;
        }
    }
    return false;
}

const fn seg_used(l: &L, seg: u32) bool {
    for i in 0..l.osecs.len() {
        if seg_of(l.osecs[i].rank) == seg {
            return true;
        }
    }
    return seg == 0;
}

const fn nphdrs(l: &L) u32 {
    let mut n: u32 = 5 + (!l.shared) as u32 + has_tls(l) as u32 + (l.o[O_EHHDR] != lu::NONE) as u32;
    for seg in 0..4u32 {
        n += seg_used(l, seg) as u32;
    }
    return n;
}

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

fn dyn_tables(l: &mut L, o: &Opts) {
    let mut strsz: u64 = 1 + o.soname.len() as u64 + 1;
    for g in 0..l.st.gs.len() {
        let gy = l.st.gs[g];
        if gy.kind == lu::G_IMPORT && gy.used || l.shared && exported(l, g as u32) && lu::listed(
            &o.exports,
            l.st.spell(gy.name),
        ) {
            l.dyns.push(g as u32);
            l.st.gs.index_mut(g).dynix = l.dyns.len() as u32;
            strsz += l.st.spell(gy.name).len() as u64 + 1;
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
    let mut ngot_rel: u64 = 0;
    for i in 0..l.got.len() {
        if l.st.gs[l.got[i] as usize].kind != lu::G_UNDEF {
            ngot_rel += 1;
        }
    }
    let nrel = l.drels.len() as u64 + ngot_rel + l.lgot.len() as u64 + l.tls_keys.len() as u64;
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

const fn interp(l: &L) str<'static> {
    return ast::pick(l.a64, "/lib/ld-linux-aarch64.so.1", "/lib64/ld-linux-x86-64.so.2");
}

const fn exported(l: &L, g: u32) bool {
    let gy = l.st.gs[g as usize];
    if gy.kind == lu::G_COMMON {
        return true;
    }
    return gy.kind == lu::G_DEF && (l.syms[gy.sym as usize].other & 3) == STV_DEFAULT;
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

const fn count_fdes(l: &L, inputs: &lu::Inputs) u32 {
    let mut n: u32 = 0;
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if sc.out == lu::NONE || l.sn.spell(sc.name) != ".eh_frame" {
            continue;
        }
        if sc.eh != lu::NONE {
            for j in sc.eh..sc.eh + sc.neh {
                let r = l.eh[j as usize];
                n += (r.new != lu::NONE && !r.cie && r.len != 4) as u32;
            }
            continue;
        }
        eh_fdes(
            inputs.slice(sc.file as usize),
            sc,
            |_p: usize, _len: usize, _id: usize| {
                n += 1;
            },
        );
    }
    return n;
}

const fn sym_addr(l: &L, k: u32) u64 {
    let y = l.syms[k as usize];
    if y.shndx == SHN_ABS {
        return y.value;
    }
    if y.shndx == SHN_UNDEF || y.shndx >= SHN_SPECIAL {
        return 0;
    }
    let s = l.secs[(l.files[y.file as usize].sec0 + y.shndx) as usize];
    if s.out == lu::NONE {
        return 0;
    }
    return l.osecs[s.out as usize].addr + s.at + y.value;
}

const fn g_addr(l: &L, g: u32) u64 {
    let gy = l.st.gs[g as usize];
    if gy.kind == lu::G_DEF {
        return sym_addr(l, gy.sym);
    }
    if gy.kind == lu::G_COMMON {
        return l.osecs[l.o[O_BSS] as usize].addr + gy.at;
    }
    if gy.kind == lu::G_IMPORT && gy.plt != lu::NONE {
        return l.osecs[l.o[O_PLT] as usize].addr + 16 * gy.plt as u64;
    }
    return 0;
}

const fn target(l: &L, k: u32) u64 {
    let g = gof(l, k);
    if g == lu::NONE {
        return sym_addr(l, k);
    }
    return g_addr(l, g);
}

const fn got_addr(l: &L, g: u32) u64 {
    return l.osecs[l.o[O_GOT] as usize].addr + 8 * l.st.gs[g as usize].got as u64;
}

// Compute thread-pointer offset honoring ELF TLS `p_vaddr % p_align` congruence (Variant I on
// arm64 after the 16-byte TCB; Variant II on x86-64 below TP).
const fn tpoff(l: &L, a: u64) i64 {
    let al = l.tls_align.max(1);
    if l.a64 {
        let mis = l.tls_start.wrapping_sub(16) & al - 1;
        return (16 + mis + (a - l.tls_start)) as i64;
    }
    let mis = 0u64.wrapping_sub(l.tls_size).wrapping_sub(l.tls_start) & al - 1;
    return (a - l.tls_start) as i64 - (l.tls_size + mis) as i64;
}

const fn fill_code(l: &L, img: &mut Vector<u8>) {
    if !l.a64 {
        for k in 0..l.osecs.len() {
            let os = l.osecs[k];
            if (os.flags & SHF_EXECINSTR) != 0 && os.ty != SHT_NOBITS {
                lu::fill(img, os.off as usize, os.size as usize, 0xCC);
            }
        }
    }
}

const fn reloc_weight(l: &L, s: usize) u64 {
    let r = l.secs[s].rela;
    return 1 + if r == lu::NONE {
        0u64
    } else {
        l.secs[r as usize].size / 24
    };
}

fn apply(l: &mut L, inputs: &lu::Inputs, img: &mut Vector<u8>, jobs: u32) bool {
    fill_code(l, img);
    let mut drels = Vector::<DRel>::new();
    let mut err = String::new();
    let ok = lu::run_relocs(l, inputs, img, l.secs.len(), reloc_weight, jobs, relocate, &mut drels, &mut err);
    l.drels.extend_from_slice(&drels);
    if !ok {
        l.err.push_string(&err);
    }
    return ok;
}

fn relocate(l: &L, inputs: &lu::Inputs, img: lu::Img, s: usize, drels: &mut Vector<DRel>, err: &mut String) bool {
    let sc = l.secs[s];
    if sc.out == lu::NONE || sc.fold != lu::NONE || seg_of(l.osecs[sc.out as usize].rank) == 4 {
        return true;
    }
    let b = inputs.slice(sc.file as usize);
    if sc.ty != SHT_NOBITS {
        let at = (l.osecs[sc.out as usize].off + sc.at) as usize;
        if sc.eh != lu::NONE {
            copy_eh(l, b, sc, img, at);
        } else {
            img.put(at, b[sc.off..sc.off + sc.size as usize]);
        }
    }
    if sc.rela == lu::NONE {
        return true;
    }
    let rs = l.secs[sc.rela as usize];
    let rb = inputs.slice(rs.file as usize);
    let f = l.files[sc.file as usize];
    let os = l.osecs[sc.out as usize];
    for i in 0..(rs.size / 24) as usize {
        let r = rel_at(rb, rs, i);
        if skipped(l, s as u32, r.off) {
            continue;
        }
        let mut off = r.off;
        if sc.eh != lu::NONE {
            let j = eh_find(l, sc.eh, sc.eh + sc.neh, r.off as u32);
            if j == lu::NONE || l.eh[j as usize].new == lu::NONE {
                continue;
            }
            off = r.off - l.eh[j as usize].old as u64 + l.eh[j as usize].new as u64;
        }
        let k = f.sym0 + r.sym;
        if !reloc(
            l,
            img,
            drels,
            err,
            f,
            k,
            r,
            os.addr + sc.at + off,
            (os.off + sc.at + off) as usize,
            (sc.flags & SHF_WRITE) != 0,
        ) {
            return false;
        }
    }
    return true;
}

// Patch a single ELF64 relocation `r` at image offset `p` (virtual address `pa`), queuing any
// required `.rela.dyn` entry into `drels` and performing x86-64/AArch64 GOT and TLS relaxations
// (GOTPCRELX indirect call -> direct call, GD/LD/TLSDESC -> IE/LE).
fn reloc(
    l: &L,
    img: lu::Img,
    drels: &mut Vector<DRel>,
    err: &mut String,
    f: IFile,
    k: u32,
    r: Rel,
    pa: u64,
    p: usize,
    writable: bool,
) bool {
    let sv = target(l, k);
    let g = gof(l, k);
    let shared = g != lu::NONE && l.st.gs[g as usize].kind == lu::G_IMPORT;
    let undef_weak = g != lu::NONE && l.st.gs[g as usize].kind == lu::G_UNDEF;
    let interpose = l.shared && g != lu::NONE && exported(l, g) && l.st.gs[g as usize].dynix != 0;
    let sa = sv.wrapping_add(r.addend as u64);
    let path = l.paths[f.path as usize].as_str();
    // 64-bit pointer relocations in writable segments become dynamic RELATIVE or symbol-bound RELA entries.
    if !l.a64 && r.ty == R_X86_64_64 || l.a64 && r.ty == R_AARCH64_ABS64 {
        if writable {
            if shared || interpose {
                drel(drels, pa, r.ty, l.st.gs[g as usize].dynix, r.addend);
                img.p64(p, 0);
            } else if undef_weak {
                img.p64(p, r.addend as u64);
            } else {
                drel(drels, pa, ast::pick(l.a64, A_RELATIVE, X_RELATIVE), 0, sa as i64);
                img.p64(p, 0);
            }
        } else {
            img.p64(p, sa);
        }
        return true;
    }
    // x86-64 relocations: PC32/PLT32 (with GOTPCRELX call relaxation), GOT loads, and TLS GD/LD/LE.
    if !l.a64 {
        let got_relax = r.ty == R_X86_64_GOTPCRELX && p >= 2 && call_relaxes(
            l,
            g,
            r,
            img.r8(p - 2) as u16 << 8 | img.r8(p - 1) as u16,
        );
        if r.ty == R_X86_64_PC32 || r.ty == R_X86_64_PLT32 || got_relax {
            let d = sa.wrapping_sub(pa) as i64;
            if !lu::fits(d, 32) {
                err.format_into("'{}': a 32-bit displacement out of range", path);
                return false;
            }
            if got_relax {
                img.p8(p - 2, 0x67);
                img.p8(p - 1, 0xE8);
            }
            img.p32(p, d as u32);
            return true;
        }
        if r.ty == X_PC64 {
            img.p64(p, sa.wrapping_sub(pa));
            return true;
        }
        if r.ty == X_GOTPCREL || r.ty == R_X86_64_GOTPCRELX || r.ty == R_X86_64_REX_GOTPCRELX {
            img.p32(p, slot_addr(l, g, k).wrapping_add(r.addend as u64).wrapping_sub(pa) as u32);
            return true;
        }
        if r.ty == R_X86_64_32 || r.ty == X_32S {
            img.p32(p, sa as u32);
            return true;
        }
        if r.ty == R_X86_64_TLSGD {
            let st = p - 4;
            let ie = l.shared || shared;
            let seq: []u8 = ast::pick(
                ie,
                [0x64u8, 0x48, 0x8B, 0x04, 0x25, 0, 0, 0, 0, 0x48, 0x03, 0x05],
                [0x64u8, 0x48, 0x8B, 0x04, 0x25, 0, 0, 0, 0, 0x48, 0x8D, 0x80],
            );
            img.put(st, seq);
            let add = r.addend + 4;
            let v = if ie {
                tls_got_addr(l, k, add).wrapping_sub(pa - 4 + 16)
            } else {
                tpoff(l, sv).wrapping_add(add) as u64
            };
            img.p32(st + 12, v as u32);
            return true;
        }
        if r.ty == X_TLSLD {
            if l.shared {
                err.format_into("'{}': x86-64 local-dynamic TLS (TLSLD) is not supported in a shared library", path);
                return false;
            }
            let st = p - 3;
            let is13 = img.r8(p + 4) == 0xFF && img.r8(p + 5) == 0x15 || img.r8(p + 4) == 0x67 && img.r8(p + 5) == 0xE8;
            img.put(st, [0x66u8, 0x66, 0x66, 0x64, 0x48, 0x8B, 0x04, 0x25, 0, 0, 0, 0]);
            if is13 {
                img.p8(st + 12, 0x90);
            }
            return true;
        }
        if r.ty == X_DTPOFF32 {
            img.p32(p, tpoff(l, sv).wrapping_add(r.addend) as u32);
            return true;
        }
        if r.ty == X_DTPOFF64 {
            img.p64(p, tpoff(l, sv).wrapping_add(r.addend) as u64);
            return true;
        }
        if r.ty == R_X86_64_TPOFF32 {
            img.p32(p, tpoff(l, sv).wrapping_add(r.addend) as u32);
            return true;
        }
        err.format_into("'{}': x86-64 relocation type {} is not supported", path, r.ty);
        return false;
    }
    // AArch64 relocations: 26/19/14-bit branches, ADRP/LO12 page pairs, and TLSDESC/IE/LE TLS sequences.
    let insn = img.r32(p);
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
        if !lu::fits(d, 28) {
            err.format_into("'{}': a branch beyond 128 MiB", path);
            return false;
        }
        img.p32(p, lu::a64_branch26(insn, d));
        return true;
    }
    if r.ty == A_CONDBR19 || r.ty == A_LD_PREL_LO19 {
        let d = sa.wrapping_sub(pa) as i64;
        if !lu::fits(d, 21) || (d & 3) != 0 {
            err.format_into("'{}': a 19-bit PC-relative target out of range", path);
            return false;
        }
        img.p32(p, insn & 0xFF00001F | ((d >> 2) as u32 & 0x7FFFF) << 5);
        return true;
    }
    if r.ty == A_TSTBR14 {
        let d = sa.wrapping_sub(pa) as i64;
        if !lu::fits(d, 16) || (d & 3) != 0 {
            err.format_into("'{}': a 14-bit test-and-branch target out of range", path);
            return false;
        }
        img.p32(p, insn & 0xFFF8001F | ((d >> 2) as u32 & 0x3FFF) << 5);
        return true;
    }
    if r.ty == A_ADR_PREL_LO21 {
        let d = sa.wrapping_sub(pa) as i64;
        if !lu::fits(d, 21) {
            err.format_into("'{}': a 21-bit ADR target out of range", path);
            return false;
        }
        img.p32(p, lu::a64_adrp(insn, d));
        return true;
    }
    if r.ty == R_AARCH64_ADR_PREL_PG_HI21 || r.ty == R_AARCH64_ADR_GOT_PAGE {
        let t = if r.ty == R_AARCH64_ADR_GOT_PAGE {
            slot_addr(l, g, k)
        } else {
            sa
        };
        let d = lu::a64_page_delta(t, pa);
        if !lu::fits(d, 21) {
            err.format_into("'{}': a page reference beyond 4 GiB", path);
            return false;
        }
        img.p32(p, lu::a64_adrp(insn, d));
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
        img.p32(p, lu::a64_lo12(insn, t, sh));
        return true;
    }
    if r.ty == R_AARCH64_TLSDESC_ADD_LO12 || r.ty == R_AARCH64_TLSDESC_CALL {
        img.p32(p, 0xD503201F);
        return true;
    }
    let rd = insn & 0x1F;
    let is_desc = r.ty == R_AARCH64_TLSDESC_ADR_PAGE21 || r.ty == R_AARCH64_TLSDESC_LD64_LO12;
    let is_hi = r.ty == R_AARCH64_TLSDESC_ADR_PAGE21 || r.ty == A_TLSIE_ADR_GOTTPREL_PAGE21;
    let is_lo = r.ty == R_AARCH64_TLSDESC_LD64_LO12 || r.ty == A_TLSIE_LD64_GOTTPREL_LO12_NC;
    let ie = l.shared || shared;
    if is_hi && ie {
        img.p32(
            p,
            lu::a64_adrp(
                0x90000000 | ast::pick(is_desc, 0u32, rd),
                lu::a64_page_delta(tls_got_addr(l, k, r.addend), pa),
            ),
        );
        return true;
    }
    if is_lo && ie {
        img.p32(p, lu::a64_lo12(ast::pick(is_desc, 0xF9400000u32, insn), tls_got_addr(l, k, r.addend), 3));
        return true;
    }
    let tp = tpoff(l, sv).wrapping_add(r.addend) as u64;
    let le = r.ty >= A_TLSLE_MOVW_TPREL_G2 && r.ty <= A_TLSLE_LDST64_TPREL_LO12_NC || r.ty == A_TLSLE_LDST128_TPREL_LO12 || r.ty == A_TLSLE_LDST128_TPREL_LO12_NC;
    if le && l.shared {
        err.format_into("'{}': a local-exec thread-local access in a shared library", path);
        return false;
    }
    if (is_hi || is_lo && !is_desc || r.ty == A_TLSLE_ADD_TPREL_HI12) && (tp >= 1u64 << 24 && r.ty == A_TLSLE_ADD_TPREL_HI12 || tp >= 1u64 << 32) {
        err.format_into("'{}': thread-locals beyond the reach of their access", path);
        return false;
    }
    if is_hi || is_lo {
        let r0 = ast::pick(is_desc, 0u32, rd);
        let op = ast::pick(is_hi, 0xD2A00000u32, 0xF2800000u32);
        let imm = ast::pick(is_hi, tp >> 16, tp) & 0xFFFF;
        img.p32(p, op | r0 | imm as u32 << 5);
        return true;
    }
    if r.ty >= A_TLSLE_MOVW_TPREL_G2 && r.ty <= A_TLSLE_MOVW_TPREL_G0_NC {
        let sh: u64 = ast::pick(
            r.ty == A_TLSLE_MOVW_TPREL_G2,
            32u64,
            ast::pick(r.ty < A_TLSLE_MOVW_TPREL_G0_NC - 1, 16u64, 0u64),
        );
        img.p32(p, insn & 0xFFE0001F | (tp >> sh & 0xFFFF) as u32 << 5);
        return true;
    }
    if r.ty == A_TLSLE_ADD_TPREL_HI12 || r.ty == A_TLSLE_ADD_TPREL_LO12 || r.ty == A_TLSLE_ADD_TPREL_LO12_NC {
        let sh: u64 = ast::pick(r.ty == A_TLSLE_ADD_TPREL_HI12, 12u64, 0u64);
        img.p32(p, insn & 0xFFC003FF | (tp >> sh & 0xFFF) as u32 << 10);
        return true;
    }
    if le {
        let sh: u32 = ast::pick(r.ty >= A_TLSLE_LDST128_TPREL_LO12, 4u32, (r.ty - A_TLSLE_LDST8_TPREL_LO12) / 2);
        img.p32(p, lu::a64_lo12(insn, tp, sh));
        return true;
    }
    err.format_into("'{}': arm64 relocation type {} is not supported", path, r.ty);
    return false;
}

fn drel(d: &mut Vector<DRel>, at: u64, ty: u32, sym: u32, addend: i64) {
    d.push(DRel { at: at, ty: ty, sym: sym, addend: addend });
}

const fn apply_debug(l: &L, inputs: &lu::Inputs, img: &mut Vector<u8>) {
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if sc.rela == lu::NONE || sc.out == lu::NONE || seg_of(l.osecs[sc.out as usize].rank) != 4 {
            continue;
        }
        let rs = l.secs[sc.rela as usize];
        let rb = inputs.slice(rs.file as usize);
        let f = l.files[sc.file as usize];
        for i in 0..(rs.size / 24) as usize {
            let r = rel_at(rb, rs, i);
            let k = f.sym0 + r.sym;
            let y = l.syms[k as usize];
            let p = (l.osecs[sc.out as usize].off + sc.at + r.off) as usize;
            let mut v = target(l, k).wrapping_add(r.addend as u64);
            let dn = l.sn.spell(sc.name);
            if dropped_target(l, k, dn == ".debug_line") {
                v = ast::pick(dn == ".debug_ranges" || dn == ".debug_loc", 0xFFFFFFFFFFFFFFFEu64, 0xFFFFFFFFFFFFFFFFu64);
            }
            if type_of(y) == STT_SECTION {
                let ts = l.secs[(f.sec0 + y.shndx) as usize];
                if ts.out != lu::NONE && seg_of(l.osecs[ts.out as usize].rank) == 4 {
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

const fn dropped_target(l: &L, k: u32, line: bool) bool {
    let y = l.syms[k as usize];
    if y.shndx != SHN_UNDEF && y.shndx < SHN_SPECIAL {
        let ls = l.secs[(l.files[y.file as usize].sec0 + y.shndx) as usize];
        if alloc(ls) && !ls.live && (ls.fold == lu::NONE || !line) {
            return true;
        }
    }
    let x = def_section(l, k);
    if x == lu::NONE {
        return false;
    }
    let s = l.secs[x as usize];
    return alloc(s) && !s.live && (s.fold == lu::NONE || !line);
}

fn copy_eh(l: &L, b: []u8, sc: ISec, img: lu::Img, at: usize) {
    for j in sc.eh..sc.eh + sc.neh {
        let r = l.eh[j as usize];
        if r.new == lu::NONE {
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

const fn start_size(a64: bool) u64 {
    return ast::pick(a64, 56, 48);
}

const START_X64: []u8 = [
    0x31,
    0xED,
    0x49,
    0x89,
    0xD1,
    0x5E,
    0x48,
    0x89,
    0xE2,
    0x48,
    0x83,
    0xE4,
    0xF0,
    0x50,
    0x54,
    0x45,
    0x31,
    0xC0,
    0x31,
    0xC9,
    0x48,
    0x8D,
    0x3D,
    0,
    0,
    0,
    0,
    0xFF,
    0x15,
    0,
    0,
    0,
    0,
    0xF4,
];

const fn write_start(l: &mut L, main: u32, lsm: u32, img: &mut Vector<u8>) {
    let os = l.osecs[l.o[O_TEXT] as usize];
    let a = os.addr;
    let p = os.off as usize;
    l.start_at = a;
    let ma = g_addr(l, main);
    let slot = got_addr(l, lsm);
    if l.a64 {
        lu::p32s(
            img,
            p,
            [
                0xD280001D,
                0xD280001E,
                0xAA0003E5,
                0xF94003E1,
                0x910023E2,
                0x910003E6,
                lu::a64_adrp(0x90000000, lu::a64_page_delta(ma, a + 24)),
                lu::a64_lo12(0x91000000, ma, 0),
                0xD2800003,
                0xD2800004,
                lu::a64_adrp(0x90000010, lu::a64_page_delta(slot, a + 40)),
                lu::a64_lo12(0xF9400210, slot, 3),
                0xD63F0200,
                0xD4200000,
            ],
        );
        return;
    }
    img[p..p + 34].copy_from_slice(START_X64);
    lu::p32(img, p + 23, ma.wrapping_sub(a + 27) as u32);
    lu::p32(img, p + 29, slot.wrapping_sub(a + 33) as u32);
}

fn write_synthetic(l: &mut L, img: &mut Vector<u8>) {
    if l.plt.len() != 0 {
        let os = l.osecs[l.o[O_PLT] as usize];
        for i in 0..l.plt.len() {
            let a = os.addr + 16 * i as u64;
            let p = (os.off + 16 * i as u64) as usize;
            let slot = got_addr(l, l.plt[i]);
            if l.a64 {
                lu::p32s(
                    img,
                    p,
                    [
                        lu::a64_adrp(0x90000010, lu::a64_page_delta(slot, a)),
                        lu::a64_lo12(0xF9400211, slot, 3),
                        0xD61F0220,
                        0xD503201F,
                    ],
                );
            } else {
                img[p] = 0xFF;
                img[p + 1] = 0x25;
                lu::p32(img, p + 2, slot.wrapping_sub(a + 6) as u32);
                lu::fill(img, p + 6, 10, 0xCC);
            }
        }
    }
    let gos = l.osecs[l.o[O_GOT] as usize];
    let rel_ty = ast::pick(l.a64, A_RELATIVE, X_RELATIVE);
    let glob_ty = ast::pick(l.a64, A_GLOB_DAT, X_GLOB_DAT);
    for i in 0..l.got.len() {
        let g = l.got[i];
        let a = gos.addr + 8 * i as u64;
        let gy = l.st.gs[g as usize];
        if gy.kind == lu::G_UNDEF {
            continue;
        }
        if gy.kind == lu::G_IMPORT || l.shared && exported(l, g) && gy.dynix != 0 {
            drel(&mut l.drels, a, glob_ty, gy.dynix, 0);
        } else {
            drel(&mut l.drels, a, rel_ty, 0, g_addr(l, g) as i64);
        }
    }
    for i in 0..l.lgot.len() {
        drel(&mut l.drels, gos.addr + 8 * (l.got.len() + i) as u64, rel_ty, 0, sym_addr(l, l.lgot[i]) as i64);
    }
    let tpoff_ty = ast::pick(l.a64, A_TLS_TPREL64, X_TPOFF64);
    for i in 0..l.tls_keys.len() {
        let ts = l.tls_keys[i];
        let a = gos.addr + 8 * (l.got.len() + l.lgot.len() + i) as u64;
        if ts.key >> 63 != 0 {
            let g = (ts.key & 0xFFFFFFFF) as u32;
            let gy = l.st.gs[g as usize];
            if gy.kind == lu::G_IMPORT {
                drel(&mut l.drels, a, tpoff_ty, gy.dynix, ts.addend);
                continue;
            }
            let va = g_addr(l, g);
            drel(&mut l.drels, a, tpoff_ty, 0, (va - l.tls_start) as i64 + ts.addend);
        } else {
            let va = sym_addr(l, ts.key as u32);
            drel(&mut l.drels, a, tpoff_ty, 0, (va - l.tls_start) as i64 + ts.addend);
        }
    }
    if l.o[O_EH] != lu::NONE {
        write_eh_hdr(l, img);
    }
}

fn write_eh_hdr(l: &L, img: &mut Vector<u8>) {
    let eh = l.osecs[l.o[O_EH] as usize];
    let hh = l.osecs[l.o[O_EHHDR] as usize];
    let mut ent = Vector::<u64>::with_capacity(l.nfde as usize);
    let mut fdes = Vector::<u64>::with_capacity(l.nfde as usize);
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
            ent.push(ast::pick((e & 0x70) == 0x10, fa.wrapping_add(((v as i32) as i64) as u64), v));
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
    img[h..h + 4].copy_from_slice([1u8, 0x1B, 0x03, 0x3B]);
    lu::p32s(img, h + 4, [eh.addr.wrapping_sub(hh.addr + 4) as u32, keyed.len() as u32]);
    for i in 0..keyed.len() {
        let j = (keyed[i] & 0xFFFFFF) as usize;
        lu::p32s(img, h + 12 + 8 * i, [(ent[j] - hh.addr) as u32, (fdes[j] - hh.addr) as u32]);
    }
}

const fn cie_fde_enc(b: []u8, p: usize) u8 {
    let mut q = p + 9;
    let aug = q;
    while b[q] != 0 {
        q += 1;
    }
    // Safety: CIE augmentation strings in `.eh_frame` are NUL-terminated ASCII starting at `aug <= q`.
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

fn put_opt_str(ds: &mut Vector<u8>, cond: bool, s: str) u32 {
    if !cond {
        return 0;
    }
    return ob::put_str(ds, s);
}

// Populate all synthetic ELF metadata sections into `img` after code/data relocations complete:
// `.interp`, GNU build-id note, `.dynstr`/`.dynsym`/`.hash`/`.gnu.version*`, sorted `.rela.dyn`,
// `.dynamic`, optional DWARF debug and `.symtab`/`.strtab`/`.shstrtab`, and final section/program headers.
fn finish(l: &mut L, o: &Opts, inputs: &mut lu::Inputs, ars: &mut ar::Archives, img: &mut Vector<u8>) {
    // Emit `.interp`, GNU build-id note header, `.dynstr`, `.dynsym`, `.gnu.version`, SysV `.hash`, and `.gnu.version_r`.
    if !l.shared {
        lu::put_str_at(img, l.osecs[l.o[O_INTERP] as usize].off as usize, interp(l));
    }
    let on = l.osecs[l.o[O_NOTE] as usize].off as usize;
    lu::p32s(img, on, [4, BUILD_ID_SIZE as u32, NT_GNU_BUILD_ID, 0x00554E47]);
    let mut ds = Vector::<u8>::new();
    ds.push(0);
    let soname = put_opt_str(&mut ds, l.shared, &o.soname);
    let mut sym_name = Vector::<u32>::new();
    for i in 0..l.dyns.len() {
        sym_name.push(ob::put_str(&mut ds, l.st.spell(l.st.gs[l.dyns[i] as usize].name)));
    }
    let mut lib_name = Vector::<u32>::new();
    for i in 0..l.libs.len() {
        lib_name.push(put_opt_str(&mut ds, l.libs[i].used, &l.libs[i].soname));
    }
    let mut ver_name = Vector::<u32>::new();
    for v in 0..l.vers.len() {
        ver_name.push(put_opt_str(&mut ds, l.vers[v].index != 0, &l.vers[v].name));
    }
    let odstr = l.osecs[l.o[O_DYNSTR] as usize];
    img[odstr.off as usize..odstr.off as usize + ds.len()].copy_from_slice(&ds);
    let odsym = l.osecs[l.o[O_DYNSYM] as usize];
    let ovs = l.osecs[l.o[O_VERSYM] as usize];
    for i in 0..l.dyns.len() {
        let g = l.dyns[i];
        let gy = l.st.gs[g as usize];
        let e = odsym.off as usize + 24 * (i + 1);
        lu::p32(img, e, sym_name[i]);
        if gy.kind == lu::G_DEF || gy.kind == lu::G_COMMON {
            let (info, shndx, size) = if gy.kind == lu::G_COMMON {
                (STB_GLOBAL << 4 | STT_OBJECT, l.o[O_BSS] + 1, gy.size)
            } else {
                let y = l.syms[gy.sym as usize];
                let sh = if y.shndx == SHN_ABS {
                    SHN_ABS_RAW
                } else {
                    l.secs[(l.files[y.file as usize].sec0 + y.shndx) as usize].out + 1
                };
                (y.info, sh, y.size)
            };
            img[e + 4] = info;
            lu::p16(img, e + 6, shndx);
            lu::p64(img, e + 8, g_addr(l, g));
            lu::p64(img, e + 16, size);
            lu::p16(img, ovs.off as usize + 2 * (i + 1), 1);
            continue;
        }
        let sym_ty = if gy.tls {
            STT_TLS
        } else if gy.func {
            STT_FUNC
        } else {
            STT_OBJECT
        };
        img[e + 4] = ast::pick(gy.lib == lu::NONE, STB_WEAK, STB_GLOBAL) << 4 | sym_ty;
        lu::p16(
            img,
            ovs.off as usize + 2 * (i + 1),
            if gy.ver != lu::NONE {
                l.vers[gy.ver as usize].index
            } else {
                1u32
            },
        );
    }
    let nsym = l.dyns.len() as u64 + 1;
    let nb = nbucket(nsym);
    let oh = l.osecs[l.o[O_HASH] as usize];
    let h = oh.off as usize;
    lu::p32s(img, h, [nb as u32, nsym as u32]);
    for i in 0..l.dyns.len() {
        let si = (i + 1) as u32;
        let bk = (elf_hash(l.st.spell(l.st.gs[l.dyns[i] as usize].name)) as u64 % nb) as usize;
        let head = lu::r32(img.as_slice(), h + 8 + 4 * bk);
        lu::p32(img, h + 8 + 4 * nb as usize + 4 * si as usize, head);
        lu::p32(img, h + 8 + 4 * bk, si);
    }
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
    // Sort `.rela.dyn` with RELATIVE entries first (required by `DT_RELACOUNT`) and serialize `.dynamic`.
    let mut keyed = Vector::<u64>::with_capacity(l.drels.len());
    let mut nrel: u64 = 0;
    for i in 0..l.drels.len() {
        let dr = l.drels[i];
        if dr.ty == 0 {
            continue;
        }
        let rel = dr.ty == X_RELATIVE && !l.a64 || dr.ty == A_RELATIVE && l.a64;
        nrel += rel as u64;
        keyed.push((!rel) as u64 << 63 | dr.at << 20 | i as u64);
    }
    keyed.sort();
    let ora = l.osecs[l.o[O_RELA] as usize];
    for i in 0..keyed.len() {
        let dr = l.drels[(keyed[i] & 0xFFFFF) as usize];
        lu::p64s(img, ora.off as usize + 24 * i, [dr.at, dr.sym as u64 << 32 | dr.ty as u64, dr.addend as u64]);
    }
    let rela_size = 24 * keyed.len() as u64;
    let od = l.osecs[l.o[O_DYNAMIC] as usize];
    let mut dv = Vector::<u64>::new();
    for i in 0..l.libs.len() {
        if l.libs[i].used {
            dv.extend_from_slice([DT_NEEDED, lib_name[i] as u64]);
        }
    }
    dv.extend_from_slice([DT_HASH, oh.addr, DT_STRTAB, odstr.addr, DT_SYMTAB, odsym.addr, DT_STRSZ, ds.len() as u64]);
    dv.extend_from_slice([DT_SYMENT, 24, DT_RELA, ora.addr, DT_RELASZ, rela_size, DT_RELAENT, 24]);
    dv.extend_from_slice(
        [DT_RELACOUNT, nrel, DT_VERSYM, ovs.addr, ast::pick(l.shared, DT_SONAME, DT_DEBUG), soname as u64],
    );
    if nvlib != 0 {
        dv.extend_from_slice([DT_VERNEED, ovn.addr, DT_VERNEEDNUM, nvlib as u64]);
    }
    for i in 0..l.osecs.len() {
        let os = l.osecs[i];
        let nm = l.sn.spell(os.name);
        if nm == ".init_array" {
            dv.extend_from_slice([DT_INIT_ARRAY, os.addr, DT_INIT_ARRAYSZ, os.size]);
        } else if nm == ".fini_array" {
            dv.extend_from_slice([DT_FINI_ARRAY, os.addr, DT_FINI_ARRAYSZ, os.size]);
        } else if nm == ".preinit_array" {
            dv.extend_from_slice([DT_PREINIT_ARRAY, os.addr, DT_PREINIT_ARRAYSZ, os.size]);
        }
    }
    let df = DF_BIND_NOW | ast::pick(l.tls_keys.len() != 0, DF_STATIC_TLS, 0u64);
    let df1 = DF_1_NOW | ast::pick(l.shared, 0u64, DF_1_PIE);
    dv.extend_from_slice([DT_FLAGS, df, DT_FLAGS_1, df1, DT_NULL, 0]);
    assert(8 * dv.len() as u64 <= od.size, "elf: the dynamic section's size");
    for i in 0..dv.len() {
        lu::p64(img, od.off as usize + 8 * i, dv[i]);
    }
    // Append non-loaded DWARF debug sections, build `.symtab`/`.strtab`/`.shstrtab`, and write ELF headers.
    let mut shstr = Vector::<u8>::new();
    shstr.push(0);
    let mut sh_name = Vector::<u32>::new();
    for i in 0..l.osecs.len() {
        sh_name.push(ob::put_str(&mut shstr, l.sn.spell(l.osecs[i].name)));
    }
    if !o.strip {
        for i in 0..l.osecs.len() {
            let os = l.osecs[i];
            if seg_of(os.rank) != 4 {
                continue;
            }
            lu::pad_align(img, os.align);
            l.osecs.index_mut(i).off = img.len() as u64;
            img.resize_default(img.len() + os.size as usize);
        }
        for s in 0..l.secs.len() {
            let sc = l.secs[s];
            if sc.out == lu::NONE || seg_of(l.osecs[sc.out as usize].rank) != 4 {
                continue;
            }
            let at = (l.osecs[sc.out as usize].off + sc.at) as usize;
            let sb = inputs.slice(sc.file as usize);
            img[at..at + sc.size as usize].copy_from_slice(sb[sc.off..sc.off + sc.size as usize]);
        }
        apply_debug(l, inputs, img);
        inputs.clear_free();
        ars.clear_free();
    }
    let mut st = Vector::<u8>::new();
    st.push(0);
    let mut syms = Vector::<u8>::new();
    syms.resize_default(24);
    let mut nloc: u32 = 1;
    if !o.strip {
        for k in 0..l.syms.len() {
            let y = l.syms[k];
            if bind_of(y) != STB_LOCAL || type_of(y) == STT_SECTION || type_of(y) == STT_FILE || y.shndx == SHN_UNDEF || y.shndx >= SHN_SPECIAL {
                continue;
            }
            let s = l.secs[(l.files[y.file as usize].sec0 + y.shndx) as usize];
            if s.out == lu::NONE || seg_of(l.osecs[s.out as usize].rank) == 4 || l.st.spell(y.name).len() == 0 {
                continue;
            }
            put_sym(
                &mut syms,
                ob::put_str(&mut st, l.st.spell(y.name)),
                y.info,
                s.out + 1,
                sym_addr(l, k as u32),
                y.size,
            );
            nloc += 1;
        }
        if !l.shared {
            put_sym(
                &mut syms,
                ob::put_str(&mut st, "_start"),
                STB_LOCAL << 4 | STT_FUNC,
                l.o[O_TEXT] + 1,
                l.start_at,
                start_size(l.a64),
            );
            nloc += 1;
        }
        for g in 0..l.st.gs.len() {
            let gy = l.st.gs[g];
            if gy.kind == lu::G_DEF {
                let y = l.syms[gy.sym as usize];
                let f = l.files[y.file as usize];
                if y.shndx != SHN_ABS && l.secs[(f.sec0 + y.shndx) as usize].out == lu::NONE {
                    continue;
                }
                let sh = if y.shndx == SHN_ABS {
                    SHN_ABS_RAW
                } else {
                    l.secs[(f.sec0 + y.shndx) as usize].out + 1
                };
                put_sym(&mut syms, ob::put_str(&mut st, l.st.spell(gy.name)), y.info, sh, g_addr(l, g as u32), y.size);
            } else if gy.kind == lu::G_IMPORT && gy.used {
                let info = STB_GLOBAL << 4 | ast::pick(gy.func, STT_FUNC, STT_NOTYPE);
                put_sym(&mut syms, ob::put_str(&mut st, l.st.spell(gy.name)), info, 0, 0, 0);
            }
        }
    }
    let shstrtab_name = ob::put_str(&mut shstr, ".shstrtab");
    let symtab_name = ob::put_str(&mut shstr, ".symtab");
    let strtab_name = ob::put_str(&mut shstr, ".strtab");
    lu::pad_align(img, 8);
    let symtab_off = img.len() as u64;
    img.extend_from_slice(&syms);
    let strtab_off = img.len() as u64;
    img.extend_from_slice(&st);
    let shstr_off = img.len() as u64;
    img.extend_from_slice(&shstr);
    lu::pad_align(img, 8);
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
    lu::w64s(o, [value, size]);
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
    lu::w32s(o, [name, ty]);
    lu::w64s(o, [flags, addr, off, size]);
    lu::w32s(o, [link, info]);
    lu::w64s(o, [align, entsize]);
}

fn write_headers(l: &L, img: &mut Vector<u8>, shoff: u64, nsh: u32) {
    let mut h = Vector::<u8>::new();
    lu::w64s(&mut h, [0x00010102464C457F, 0]);
    lu::w16s(&mut h, [3, ast::pick(l.a64, 183u32, 62u32)]);
    ob::w32(&mut h, 1);
    lu::w64s(&mut h, [l.start_at, 64, shoff]);
    ob::w32(&mut h, 0);
    lu::w16s(&mut h, [64, 56, l.nph, 64, nsh, nsh - 1]);
    let nph = l.nph as u64;
    phdr(&mut h, PT_PHDR, 4, 64, 64, 56 * nph, 56 * nph, 8);
    if !l.shared {
        let oi = l.osecs[l.o[O_INTERP] as usize];
        phdr(&mut h, PT_INTERP, 4, oi.off, oi.addr, oi.size, oi.size, 1);
    }
    let on = l.osecs[l.o[O_NOTE] as usize];
    phdr(&mut h, PT_NOTE, 4, on.off, on.addr, on.size, on.size, 4);
    let mut rfo: u64 = 0;
    let mut rlo: u64 = 0;
    let mut rhi: u64 = 0;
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
            let nobits_tls = (os.flags & SHF_TLS) != 0 && os.ty == SHT_NOBITS;
            if !nobits_tls {
                hi = hi.max(os.addr + os.size);
            }
            if os.ty != SHT_NOBITS {
                fhi = fhi.max(os.off + os.size);
            }
            if seg == 2 && !nobits_tls {
                if rlo == 0 {
                    rlo = os.addr;
                    rfo = os.off;
                }
                rhi = rhi.max(os.addr + os.size);
            }
        }
        if seg == 0 {
            lo = 0;
            flo = 0;
        }
        if !any && seg != 0 {
            continue;
        }
        if seg == 2 && rhi > rlo {
            hi = hi.max(lu::align_up(rhi, l.page));
        }
        let flags: u32 = ast::pick(seg == 0, 4u32, ast::pick(seg == 1, 5u32, 6u32));
        phdr(&mut h, PT_LOAD, flags, flo, lo, fhi.max(flo) - flo, hi - lo, l.page);
    }
    let od = l.osecs[l.o[O_DYNAMIC] as usize];
    phdr(&mut h, PT_DYNAMIC, 6, od.off, od.addr, od.size, od.size, 8);
    if has_tls(l) {
        phdr(&mut h, PT_TLS, 4, l.tls_off, l.tls_start, l.tls_file, l.tls_size, l.tls_align);
    }
    if l.o[O_EHHDR] != lu::NONE {
        let hh = l.osecs[l.o[O_EHHDR] as usize];
        phdr(&mut h, PT_GNU_EH_FRAME, 4, hh.off, hh.addr, hh.size, hh.size, 4);
    }
    phdr(&mut h, PT_GNU_STACK, 6, 0, 0, 0, 0, 16);
    let rend = ast::pick(rhi > rlo, lu::align_up(rhi, l.page), rhi);
    phdr(&mut h, PT_GNU_RELRO, 4, rfo, rlo, rhi - rlo, rend - rlo, 1);
    assert(h.len() as u64 == 64 + 56 * nph, "elf: the program headers' size");
    img[0..h.len()].copy_from_slice(&h);
}

fn phdr(h: &mut Vector<u8>, ty: u32, flags: u32, off: u64, addr: u64, filesz: u64, memsz: u64, align: u64) {
    lu::w32s(h, [ty, flags]);
    lu::w64s(h, [off, addr, addr, filesz, memsz, align]);
}

lemma elf_congruent_holds(off: u64, va: u64, page: u64)
    requires page >= 1 && page <= 0x1000000 && off <= 0xFFFFFFFFFFFFFFFF - page
    ensures congruent(off, va, page) >= off && congruent(off, va, page) < off + page
    ensures congruent(off, va, page) % page == va % page
{
    arith::div_mod(off as int, page as int);
    arith::div_mod(va as int, page as int);
    let q = off / page;
    let r = va % page;
    let no = off - off % page + r;
    if no < off {
        arith::mod_unique((no + page) as int, q as int + 1, r as int, page as int);
    } else {
        arith::mod_unique(no as int, q as int, r as int, page as int);
    }
}

lemma elf_x64_pc32_holds(sa: u64, pa: u64)
    requires lu::fits(sa.wrapping_sub(pa) as i64, 32)
    ensures pa.wrapping_add(((((sa.wrapping_sub(pa) as i64) as u32) as i32) as i64) as u64) == sa
{}

lemma elf_a64_condbr19_holds(insn: u32, d: i64)
    requires lu::fits(d, 21) && (d & 3) == 0
    ensures ((insn & 0xFF00001F | ((d >> 2) as u32 & 0x7FFFF) << 5) & 0xFF00001F) == (insn & 0xFF00001F)
    ensures ((insn & 0xFF00001F | ((d >> 2) as u32 & 0x7FFFF) << 5) >> 5 & 0x7FFFF) as i64 << 45 >> 45 << 2 == d
{}

lemma elf_a64_tstbr14_holds(insn: u32, d: i64)
    requires lu::fits(d, 16) && (d & 3) == 0
    ensures ((insn & 0xFFF8001F | ((d >> 2) as u32 & 0x3FFF) << 5) & 0xFFF8001F) == (insn & 0xFFF8001F)
    ensures ((insn & 0xFFF8001F | ((d >> 2) as u32 & 0x3FFF) << 5) >> 5 & 0x3FFF) as i64 << 50 >> 50 << 2 == d
{}

lemma elf_a64_tls_le_holds(insn: u32, rd: u32, tp: u64)
    requires rd < 32
    ensures tp >= 1u64 << 32 || (((0xD2A00000u32 | rd | (tp >> 16 & 0xFFFF) as u32 << 5) >> 5 & 0xFFFF) as u64 << 16 | ((0xF2800000u32 | rd | (tp & 0xFFFF) as u32 << 5) >> 5 & 0xFFFF) as u64) == tp
    ensures tp >= 1u64 << 24 || (((insn & 0xFFC003FF | (tp >> 12 & 0xFFF) as u32 << 10) >> 10 & 0xFFF) as u64 << 12 | ((insn & 0xFFC003FF | (tp & 0xFFF) as u32 << 10) >> 10 & 0xFFF) as u64) == tp
    ensures ((insn & 0xFFE0001F | (tp & 0xFFFF) as u32 << 5) & 0xFFE0001F) == (insn & 0xFFE0001F)
{}
