// PE/COFF x86-64 Windows linker: links COFF objects, static/import archives, and system DLLs
// (`ucrtbase.dll` + `-l` libs) into a relocatable console executable or DLL with IAT thunks,
// synthesized CRT/DLL entry points, `.pdata` unwind table, TLS directory (`.CRT$XL*`), base
// relocations, and optional GC, safe ICF, Ext-TSP code ordering, and DWARF/CodeView debug sections.

import link::ar;
import link::util as lu;
import target::native as nat;
import utils::names as nm;
import stdlib;
import ast::ast as ast;
import codegen::obj as ob;
import target::coff as *;

/// Configuration for a PE32+ executable or DLL link.
pub(package) struct Opts {
    pub(package) out: String,
    pub(package) shared: bool,
    pub(package) objs: Vector<String>,
    pub(package) libs: Vector<String>,
    pub(package) dirs: Vector<String>,
    pub(package) strip: bool,
    pub(package) stack: u64, /// main-thread stack reserve bytes (0 = 2 MiB mingw-w64 default)
    pub(package) gc: bool, /// drop unreferenced COMDAT sections (`--gc-sections`)
    pub(package) fold: bool, /// fold identical non-address-taken functions (`--icf=safe`)
    pub(package) exports: Option<Set<String>>, /// DLL export filter (`None` exports all defined globals)
    pub(package) mem: *mut lu::Mem,
    pub(package) jobs: u32,
}

const SCN_IDATA: u32 = 0x40;
const SCN_UDATA: u32 = 0x80;
const SCN_LNK_INFO: u32 = 0x200;
const SCN_LNK_REMOVE: u32 = 0x800;

const REL_ABSOLUTE: u32 = 0;
const REL_ADDR32: u32 = 2;
const REL_REL32_5: u32 = 9;
const REL_SECTION: u32 = 10;

const CLASS_EXTERNAL: u8 = 2;
const CLASS_STATIC: u8 = 3;
const CLASS_WEAK: u8 = 105;
const SEL_NODUPLICATES: u8 = 1;
const SEL_ASSOCIATIVE: u8 = 5;
const CLASS_AUX: u8 = 0xFF;

const EXE_BASE: u64 = 0x140000000;
const DLL_BASE: u64 = 0x180000000;
const SECT_ALIGN: u64 = 0x1000;
const FILE_ALIGN: u64 = 0x200;

const CRT_DLL: str = "ucrtbase.dll";
const ENTRY_IMPORTS: []str = [
    "_set_invalid_parameter_handler",
    "_set_app_type",
    "_configure_narrow_argv",
    "_initialize_narrow_environment",
    "__p___argc",
    "__p___argv",
    "exit",
];

const DLL_IMPORTS: []str = ["_initialize_onexit_table", "_register_onexit_function", "_execute_onexit_table"];

// UCRT exports that mingw-w64 headers alias via `__MINGW_ASM_CALL` (`stat`/`fstat` -> `_*64i32`).
const RENAMES: [](str, str) = [
    ("atexit", "_crt_atexit"),
    ("time", "_time64"),
    ("hypotf", "_hypotf"),
    ("stat", "_stat64i32"),
    ("fstat", "_fstat64i32"),
];

const DEFAULT_DLLS: []str = ["kernel32.dll", CRT_DLL];
const LATE_DLLS: []str = ["user32.dll", "advapi32.dll", "shell32.dll"];

// Windows API set contract (`api-ms-win-core-synch-l1-2-0.def`): loader maps it without a file on disk.
const SYNCH_DLL: str = "api-ms-win-core-synch-l1-2-0.dll";
const SYNCH_EXPORTS: []str = ["WaitOnAddress", "WakeByAddressAll", "WakeByAddressSingle"];

// Loaded COFF input object indexing into `L.secs` and `L.syms`.
struct IFile {
    pub(package) path: u32, // index into `L.paths`
    pub(package) sec0: u32,
    pub(package) nsec: u32,
    pub(package) sym0: u32,
    pub(package) nsym: u32,
}

// Input COFF section owned by `L.secs`; discarded/folded sections carry `out == lu::NONE` or `fold != lu::NONE`.
struct ISec {
    pub(package) file: u32,
    pub(package) name: u32, // interned in `L.sn`
    pub(package) flags: u32,
    pub(package) align: u64,
    pub(package) size: u64,
    pub(package) off: usize, // raw payload offset in `inputs.slice(file as usize)`
    pub(package) reloff: usize, // relocation table offset in `inputs.slice(file as usize)`
    pub(package) nreloc: u32,
    pub(package) out: u32, // index into `L.osecs`, or `lu::NONE` if discarded
    pub(package) at: u64, // byte offset within output section `out`
    pub(package) assoc: u32, // associative COMDAT leader section index, or `lu::NONE`
    pub(package) sel: u8, // COFF COMDAT selection rule (`SEL_*`)
    pub(package) fold: u32, // canonical ICF target section index, or `lu::NONE`
}

// Raw COFF symbol table entry normalized into `L.syms` (`sec` is 1-based; <= 0 for undef/abs/debug).
struct ISym {
    pub(package) name: u32, // interned in `L.st.names`
    pub(package) value: u32,
    pub(package) sec: i32,
    pub(package) class: u8, // COFF storage class (`CLASS_*`)
    pub(package) file: u32,
}

// Resolved global symbol stored in `L.st`; tracks COMDAT precedence, weak defaults, and IAT binding.
struct GSym {
    pub(package) name: u32,
    pub(package) kind: u8, // `lu::G_*` resolution state
    pub(package) sym: u32, // defining `ISym` index, or `lu::NONE`
    pub(package) lib: u32, // owning `Lib` index for DLL imports, or `lu::NONE`
    pub(package) hint: u32, // PE import hint ordinal
    pub(package) size: u64,
    pub(package) align: u64,
    pub(package) at: u64, // `.bss` offset for `G_COMMON`
    pub(package) alias: u32, // target global index for renamed/aliased imports, or `lu::NONE`
    pub(package) iat: bool, // true when referenced through `__imp_<name>`
    pub(package) strong: bool,
    pub(package) need: bool, // reachable from live code/data (emits IAT slot)
    pub(package) slot: u32, // index into `L.imports`, or `lu::NONE`
    pub(package) wdef: u32, // weak-external fallback symbol index, or `lu::NONE`
}

extend GSym as lu::LinkGlobal {
    fn blank(id: u32) GSym {
        return GSym {
            name: id,
            kind: lu::G_UNDEF,
            sym: lu::NONE,
            lib: lu::NONE,
            hint: 0,
            size: 0,
            align: 1,
            at: 0,
            alias: lu::NONE,
            iat: false,
            strong: false,
            need: false,
            slot: lu::NONE,
            wdef: lu::NONE,
        };
    }
}

// Output PE section descriptor assigned virtual RVAs (4 KiB aligned) and raw file extents (512 B aligned).
struct OSec {
    pub(package) name: u32, // interned in `L.sn`
    pub(package) flags: u32,
    pub(package) align: u64,
    pub(package) size: u64, // virtual size before file rounding
    pub(package) rva: u64,
    pub(package) off: u64, // raw file offset (0 for uninitialized `.bss`)
    pub(package) raw: u64, // file-aligned raw payload size
}

// Referenced DLL tracked in `L.libs`; `used` is set once at least one import slot binds to it.
struct Lib {
    pub(package) dll: String,
    pub(package) used: bool,
}

extend IFile as Copy {}
extend ISec as Copy {}
extend ISym as Copy {}
extend GSym as Copy {}
extend OSec as Copy {}

// Linker state for a single PE/COFF link invocation; owns all parsed tables and synthetic directory offsets.
struct L {
    pub(package) files: Vector<IFile>,
    pub(package) paths: Vector<String>,
    pub(package) secs: Vector<ISec>,
    pub(package) syms: Vector<ISym>,
    pub(package) st: lu::SymTab<GSym>,
    pub(package) sn: nm::Names, // section-name interner separate from symbol table
    pub(package) libs: Vector<Lib>,
    pub(package) osecs: Vector<OSec>,
    pub(package) imports: Vector<u32>, // global symbol indices grouped by DLL
    pub(package) relocs: Vector<u32>, // RVA list for `.reloc` DIR64 base relocations
    pub(package) o_text: u32,
    pub(package) o_rdata: u32,
    pub(package) o_data: u32,
    pub(package) o_bss: u32,
    pub(package) o_idata: u32,
    pub(package) o_tls: u32,
    pub(package) o_pdata: u32,
    pub(package) entry_at: u64, // `.text` offset of synthesized CRT/DLL entry stub
    pub(package) thunks_at: u64, // `.text` offset of indirect `jmp [rip+iat]` thunks
    pub(package) xdata_at: u64, // `.rdata` offset of entry stub `UNWIND_INFO`
    pub(package) tlsdir_at: u64, // `.rdata` offset of `IMAGE_TLS_DIRECTORY64`
    pub(package) tls_index_at: u64, // `.data` offset of `_tls_index` slot
    pub(package) xc_lo: u64, // `.CRT$XC*` C++ initializer range start in `.rdata`
    pub(package) xc_hi: u64,
    pub(package) xl_lo: u64, // `.CRT$XL*` TLS callback array start in `.rdata`
    pub(package) xl_hi: u64,
    pub(package) tls_used: bool,
    pub(package) tlsdir: bool,
    pub(package) entry_pdata_at: u64, // `.pdata` offset of entry stub `RUNTIME_FUNCTION`
    pub(package) shared: bool,
    pub(package) base: u64, // preferred image base (`EXE_BASE` or `DLL_BASE`)
    pub(package) onexit_at: u64, // `.data` offset of DLL `_onexit_table_t`
    pub(package) exports: Vector<u32>, // sorted global indices for `.edata`
    pub(package) edata_at: u64,
    pub(package) edata_size: u64,
    pub(package) err: String,
}

const ENTRY_SIZE: u64 = 128;

/// Link COFF inputs and DLLs configured in `o` into a PE32+ executable or DLL.
/// Returns false with the failure reason in `err`.
pub(package) fn link(o: &Opts, err: &mut String) bool {
    let mut l = L {
        st: lu::SymTab::<GSym>::new(),
        sn: nm::Names::with_capacity(1 << 10, 1 << 6),
        o_text: lu::NONE,
        o_rdata: lu::NONE,
        o_data: lu::NONE,
        o_bss: lu::NONE,
        o_idata: lu::NONE,
        o_tls: lu::NONE,
        o_pdata: lu::NONE,
        shared: o.shared,
        base: ast::pick(o.shared, DLL_BASE, EXE_BASE),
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
    if !ar::load_inputs(l, &mut ars, nat::OBJ_COFF, &o.objs, o.mem, &mut inputs, parse_object) {
        return false;
    }
    for i in 0..o.libs.len() {
        let mut path = String::new();
        if static_lib(o, &o.libs[i], &mut path) && !ars.add(nat::OBJ_COFF, &path, &mut l.err) {
            return false;
        }
    }
    let main = l.st.intern("main");
    l.st.gs.index_mut(main as usize).strong = !l.shared;
    if !resolve_objects(l, 0) || !ar::take_members(l, &mut ars, &mut inputs) {
        return false;
    }
    bind_weak(l);
    if !ar::take_members(l, &mut ars, &mut inputs) {
        return false;
    }
    bind_weak(l);
    if !resolve_imports(l, o) || !finish_symbols(l, main) || !no_dtors(l) {
        return false;
    }
    if o.gc {
        collect(l, &inputs, main, &o.exports, o.fold, o.jobs);
    }
    layout(l, o, &inputs);
    let mut img = Vector::<u8>::new();
    img.resize_default(file_end(l) as usize);
    if !apply(l, &inputs, &mut img, o.jobs) {
        return false;
    }
    inputs.clear_free();
    ars.clear_free();
    write_synthetic(l, o, main, &mut img);
    finish(l, o, &mut img);
    return lu::write_out(&o.out, &img, &mut l.err);
}

extend L as ar::Members {
    fn globals(self: &Self) usize {
        return self.st.gs.len();
    }

    fn wanted(self: &Self, g: usize) bool {
        return self.st.gs[g].kind == lu::G_UNDEF && self.st.gs[g].strong && self.st.gs[g].wdef == lu::NONE;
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
    if b.len() < 20 || lu::r16(b, 0) != 0x8664 || lu::r16(b, 16) != 0 {
        l.err.format_into("'{}' is not an x86-64 COFF object", path);
        return false;
    }
    l.paths.push(String::from_str(path));
    let fi = l.files.len() as u32;
    assert(fi == file_idx, "pe: input index mismatch");
    let nsec = lu::r16(b, 2) as usize;
    let symtab = lu::r32(b, 8) as usize;
    let nsym = lu::r32(b, 12) as usize;
    let strtab = symtab + 18 * nsym;
    let sec0 = l.secs.len() as u32;
    l.secs.reserve(nsec);
    for k in 0..nsec {
        let h = 20 + 40 * k;
        let mut name = lu::cstr(b[h..h + 8], 0);
        if name.starts_with("/") {
            name = lu::cstr(b, strtab + lu::parse_dec(name.slice(1, name.len())).unwrap_or(0) as usize);
        }
        let flags = lu::r32(b, h + 36);
        let al = flags >> 20 & 0xF;
        let raw = lu::r32(b, h + 20) as usize;
        let nrel0 = lu::r16(b, h + 32);
        let ovfl = (flags & SCN_NRELOC_OVFL) != 0 && nrel0 == 0xFFFF;
        let reloff = lu::r32(b, h + 24) as usize;
        let nrel = if ovfl {
            lu::r32(b, reloff) - 1
        } else {
            nrel0
        };
        l.secs.push(
            ISec {
                file: fi,
                name: l.sn.intern(name),
                flags: flags,
                align: ast::pick(al == 0, 1u64, 1u64 << (al.max(1) - 1) as u64),
                size: lu::r32(b, h + 16),
                off: raw,
                reloff: ast::pick(ovfl, reloff + 10, reloff),
                nreloc: nrel,
                out: lu::NONE,
                at: 0,
                assoc: lu::NONE,
                sel: 0,
                fold: lu::NONE,
            },
        );
    }
    let sym0 = l.syms.len() as u32;
    l.syms.reserve(nsym);
    let mut k: usize = 0;
    while k < nsym {
        let e = symtab + 18 * k;
        let name = if lu::r32(b, e) == 0 {
            lu::cstr(b, strtab + lu::r32(b, e + 4) as usize)
        } else {
            lu::cstr(b[e..e + 8], 0)
        };
        let naux = b[e + 17] as usize;
        let sec = lu::r16(b, e + 12) as i16;
        if b[e + 16] == CLASS_STATIC && naux != 0 && sec > 0 && sec as usize <= nsec {
            let s = (sec0 + sec as u32 - 1) as usize;
            let a = e + 18;
            if (l.secs[s].flags & SCN_LNK_COMDAT) != 0 {
                l.secs.index_mut(s).sel = b[a + 14];
                if b[a + 14] == SEL_ASSOCIATIVE && lu::r16(b, a + 12) != 0 {
                    l.secs.index_mut(s).assoc = sec0 + lu::r16(b, a + 12) - 1;
                }
            }
        }
        l.syms.push(
            ISym {
                name: l.st.names.intern(name),
                value: if b[e + 16] == CLASS_WEAK && naux != 0 {
                    lu::r32(b, e + 18)
                } else {
                    lu::r32(b, e + 8)
                },
                sec: sec,
                class: b[e + 16],
                file: fi,
            },
        );
        for _ in 0..naux {
            l.syms.push(ISym { name: 0, value: 0, sec: 0, class: CLASS_AUX, file: fi });
        }
        k += 1 + naux;
    }
    l.files.push(
        IFile {
            path: (l.paths.len() - 1) as u32,
            sec0: sec0,
            nsec: nsec as u32,
            sym0: sym0,
            nsym: l.syms.len() as u32 - sym0,
        },
    );
    return true;
}

const fn gof(l: &L, k: u32) u32 {
    let y = l.syms[k as usize];
    if y.class != CLASS_EXTERNAL && y.class != CLASS_WEAK {
        return lu::NONE;
    }
    return l.st.of(y.name);
}

fn resolve_objects(l: &mut L, from: usize) bool {
    for f in from..l.files.len() {
        let fl = l.files[f];
        for k in fl.sym0..fl.sym0 + fl.nsym {
            let y = l.syms[k as usize];
            if y.class == CLASS_WEAK {
                let g = l.st.get(y.name);
                if l.st.gs[g as usize].kind == lu::G_UNDEF && l.st.gs[g as usize].wdef == lu::NONE {
                    l.st.gs.index_mut(g as usize).wdef = fl.sym0 + y.value;
                }
                continue;
            }
            if y.class != CLASS_EXTERNAL {
                continue;
            }
            let g = l.st.get(y.name);
            let mut gy = l.st.gs[g as usize];
            if y.sec == 0 && y.value == 0 {
                gy.strong = true;
                l.st.gs[g as usize] = gy;
                continue;
            }
            if y.sec == 0 {
                if gy.kind != lu::G_DEF {
                    gy.kind = lu::G_COMMON;
                    gy.size = gy.size.max(y.value);
                    let mut a: u64 = 1;
                    while a < 16 && y.value as u64 % (2 * a) == 0 {
                        a *= 2;
                    }
                    gy.align = gy.align.max(a);
                }
                l.st.gs[g as usize] = gy;
                continue;
            }
            if gy.kind == lu::G_DEF && y.sec > 0 {
                let s = fl.sec0 + y.sec as u32 - 1;
                if (l.secs[s as usize].flags & SCN_LNK_COMDAT) != 0 && l.secs[s as usize].sel != SEL_NODUPLICATES && def_sel(
                    l,
                    gy.sym,
                ) != SEL_NODUPLICATES {
                    drop_section(l, s);
                    continue;
                }
            }
            if gy.kind == lu::G_DEF {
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
            gy.wdef = lu::NONE;
            l.st.gs[g as usize] = gy;
        }
    }
    return true;
}

// Reject GCC `.dtors` tables explicitly because the synthesized entry only runs `.CRT$XC*` hooks.
fn no_dtors(l: &mut L) bool {
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if sc.size != 0 && (sc.flags & SCN_LNK_REMOVE) == 0 && l.sn.spell(sc.name).starts_with(".dtors") {
            l.err.format_into(
                "'{}': a destructor (`.dtors`), which this linker does not run",
                l.paths[l.files[sc.file as usize].path as usize].as_str(),
            );
            return false;
        }
    }
    return true;
}

const fn def_sel(l: &L, k: u32) u8 {
    let y = l.syms[k as usize];
    if y.sec <= 0 {
        return 0;
    }
    return l.secs[(l.files[y.file as usize].sec0 + (y.sec - 1) as u32) as usize].sel;
}

fn drop_section(l: &mut L, s: u32) {
    l.secs.index_mut(s as usize).flags |= SCN_LNK_REMOVE;
    let f = l.secs[s as usize].file;
    for i in s as usize + 1..l.secs.len() {
        if l.secs[i].file != f {
            break;
        }
        if l.secs[i].assoc == s {
            drop_section(l, i as u32);
        }
    }
}

fn bind_weak(l: &mut L) {
    for g in 0..l.st.gs.len() {
        let gy = l.st.gs[g];
        if gy.kind == lu::G_UNDEF && gy.alias == lu::NONE && gy.wdef != lu::NONE {
            let wy = l.syms[gy.wdef as usize];
            if wy.class == CLASS_EXTERNAL || wy.class == CLASS_WEAK {
                let target = l.st.of(wy.name);
                if target != lu::NONE && target != g as u32 {
                    l.st.gs.index_mut(g).alias = target;
                    if gy.strong {
                        l.st.gs.index_mut(target as usize).strong = true;
                    }
                    continue;
                }
            }
            let m = l.st.gs.index_mut(g);
            m.kind = lu::G_DEF;
            m.sym = gy.wdef;
        }
    }
}

fn mark_sec(l: &L, s: u32, gc: &mut lu::Gc) {
    if s != lu::NONE && (l.secs[s as usize].flags & SCN_LNK_REMOVE) == 0 {
        gc.mark(s);
    }
}

extend L as lu::GcHost {
    fn gc_visit(self: &mut Self, inputs: &lu::Inputs, s: u32, gc: &mut lu::Gc) {
        let sc = self.secs[s as usize];
        let b = inputs.slice(sc.file as usize);
        let f = self.files[sc.file as usize];
        for i in 0..sc.nreloc as usize {
            let e = sc.reloff + 10 * i;
            let k = f.sym0 + lu::r32(b, e + 4);
            let t = def_sec(self, k, gof(self, k));
            mark_sec(self, t, gc);
            if t != lu::NONE && sc.assoc != t && !call_at(b, sc, lu::r32(b, e) as usize, lu::r16(b, e + 8)) {
                gc.take(t);
            }
        }
    }

    fn gc_extra(self: &mut Self, _inputs: &lu::Inputs, gc: &mut lu::Gc) bool {
        let n0 = gc.work.len();
        for s in 0..self.secs.len() {
            let a = self.secs[s].assoc;
            if a != lu::NONE && gc.live[a as usize] && (self.secs[s].flags & SCN_LNK_REMOVE) == 0 {
                gc.mark(s as u32);
            }
        }
        return gc.work.len() != n0;
    }
}

fn root_sec(l: &L, s: u32, gc: &mut lu::Gc) {
    mark_sec(l, s, gc);
    gc.take(s);
}

fn collect(l: &mut L, inputs: &lu::Inputs, main: u32, exports: &Option<Set<String>>, fold: bool, jobs: u32) {
    let mut gc = lu::Gc::new(l.secs.len(), ast::pick(fold, l.secs.len(), 0usize));
    for s in 0..l.secs.len() {
        if (l.secs[s].flags & (SCN_LNK_COMDAT | SCN_LNK_INFO | SCN_LNK_REMOVE | SCN_DISCARDABLE)) == 0 {
            gc.mark(s as u32);
        }
    }
    if !l.shared {
        root_sec(l, def_sec(l, l.st.gs[main as usize].sym, main), &mut gc);
    } else {
        for g in 0..l.st.gs.len() {
            if l.st.gs[g].alias == lu::NONE && lu::listed(exports, l.st.spell(l.st.gs[g].name)) {
                root_sec(l, def_sec(l, l.st.gs[g].sym, g as u32), &mut gc);
            }
        }
    }
    lu::run_gc(l, inputs, &mut gc);
    for s in 0..l.secs.len() {
        if (l.secs[s].flags & SCN_LNK_COMDAT) != 0 && !gc.live[s] {
            l.secs.index_mut(s).flags |= SCN_LNK_REMOVE;
        }
    }
    if fold {
        fold_code(l, inputs, &gc.taken, jobs);
    }
}

const fn def_sec(l: &L, k: u32, g: u32) u32 {
    let mut kk = k;
    if g != lu::NONE {
        let t = res(l, g);
        if l.st.gs[t as usize].kind != lu::G_DEF {
            return lu::NONE;
        }
        kk = l.st.gs[t as usize].sym;
    }
    let y = l.syms[kk as usize];
    if y.sec <= 0 {
        return lu::NONE;
    }
    return l.files[y.file as usize].sec0 + (y.sec - 1) as u32;
}

const fn call_at(b: []u8, sc: ISec, at: usize, ty: u32) bool {
    if ty != REL_REL32 || (sc.flags & SCN_CODE) == 0 || at == 0 {
        return false;
    }
    let op = b[sc.off + at - 1];
    return op == 0xE8 || op == 0xE9 || at >= 2 && b[sc.off + at - 2] == 0x0F && (op & 0xF0) == 0x80;
}

extend L as lu::FoldHost {
    fn fold_rels(self: &mut Self, inputs: &lu::Inputs, s: u32, ci: &Vector<u32>, rs: &mut Vector<lu::FoldRel>) {
        let sc = self.secs[s as usize];
        let b = inputs.slice(sc.file as usize);
        let f = self.files[sc.file as usize];
        for j in 0..sc.nreloc as usize {
            let e = sc.reloff + 10 * j;
            let k = f.sym0 + lu::r32(b, e + 4);
            let g = gof(self, k);
            let mut fr = lu::FoldRel {
                off: lu::r32(b, e),
                kind: lu::r16(b, e + 8),
                part: lu::FOLD_NONE,
                tgt: 0,
                val: 0,
            };
            let d = def_sec(self, k, g);
            if d != lu::NONE && ci[d as usize] != 0 {
                fr.part = ci[d as usize] - 1;
                let mut dk = k;
                if g != lu::NONE {
                    dk = self.st.gs[res(self, g) as usize].sym;
                }
                fr.val = self.syms[dk as usize].value;
            } else if g != lu::NONE {
                fr.tgt = lu::FOLD_GLOBAL | res(self, g) as u64;
                fr.val = self.st.gs[g as usize].iat as u64;
            } else if d != lu::NONE {
                fr.tgt = lu::FOLD_SECTION | d as u64;
                fr.val = self.syms[k as usize].value;
            } else {
                let y = self.syms[k as usize];
                fr.tgt = lu::FOLD_ABS;
                fr.val = (y.sec as u16) as u64 << 32 | y.value as u64;
            }
            rs.push(fr);
        }
    }

    fn fold_apply(self: &mut Self, from: u32, into: u32) {
        let ms = self.secs.index_mut(from as usize);
        ms.flags |= SCN_LNK_REMOVE;
        ms.fold = into;
    }
}

fn fold_code(l: &mut L, inputs: &lu::Inputs, taken: &Vector<u8>, jobs: u32) {
    let ns = l.secs.len();
    let mut cand = Vector::<bool>::new();
    cand.resize_default(ns);
    let mut nc: u32 = 0;
    for s in 0..ns {
        let sc = l.secs[s];
        let comdat = (sc.flags & (SCN_LNK_COMDAT | SCN_LNK_REMOVE | SCN_WRITE)) == SCN_LNK_COMDAT;
        if taken[s] == 0 && comdat && sc.assoc == lu::NONE && (sc.flags & SCN_CODE) != 0 && sc.size != 0 && sc.off != 0 {
            cand[s] = true;
            nc += 1;
        }
    }
    if nc < 2 {
        return;
    }
    for s in 0..ns {
        let sc = l.secs[s];
        if sc.assoc != lu::NONE && sc.nreloc != 0 && l.sn.spell(sc.name).starts_with(".xdata") {
            cand[sc.assoc as usize] = false;
        }
    }
    let mut all = Vector::<lu::FoldPart>::new();
    let mut pfiles = Vector::<u32>::new();
    for s in 0..ns {
        if !cand[s] {
            continue;
        }
        let sc = l.secs[s];
        let key = lu::hash_str(sc.flags as u64 ^ sc.align << 40, out_name(l.sn.spell(sc.name), sc.flags));
        all.push(lu::FoldPart { at: sc.off, len: sc.size as usize, key: key, hash: 0, r0: s as u32, rn: 0 });
        pfiles.push(sc.file);
    }
    lu::run_fold_inputs(l, &mut all, &pfiles, inputs, ns, jobs);
    for s in 0..ns {
        let sc = l.secs[s];
        if sc.assoc != lu::NONE && l.secs[sc.assoc as usize].fold != lu::NONE && (sc.flags & SCN_DISCARDABLE) == 0 {
            l.secs.index_mut(s).flags |= SCN_LNK_REMOVE;
        }
    }
}

fn dll_of(o: &Opts, name: str, out: &mut String) bool {
    let mut path = String::new();
    if name == "m" || static_lib(o, name, &mut path) {
        return false;
    }
    if name == "synchronization" {
        out.push_str(SYNCH_DLL);
    } else {
        out.format_into("{}.dll", name);
    }
    return true;
}

fn system_dir(out: &mut String) bool {
    let root = stdlib::get_env("SystemRoot");
    if root.is_none() {
        return false;
    }
    out.format_into("{}\\System32", root.unwrap().as_str());
    return true;
}

/// Locate `dll` across `-L` directories, `%SystemRoot%\System32`, known API sets (leaving `path`
/// empty), or COFF import libraries (`lib<stem>.a`/`.dll.a`/`<stem>.lib`) for cross-linking.
pub(package) fn find_dll(o: &Opts, dll: str, path: &mut String) bool {
    for i in 0..o.dirs.len() {
        let p = format("{}/{}", o.dirs[i].as_str(), dll);
        if lu::is_file(&p) {
            path.push_string(&p);
            return true;
        }
    }
    let mut sys = String::new();
    if system_dir(&mut sys) {
        let p = format("{}\\{}", sys.as_str(), dll);
        if lu::is_file(&p) {
            path.push_string(&p);
            return true;
        }
    }
    if dll == SYNCH_DLL {
        return true;
    }
    let stem = if dll.ends_with(".dll") || dll.ends_with(".DLL") {
        dll.slice(0, dll.len() - 4)
    } else {
        dll
    };
    const IMP_FORMS: [](str, str) = [("lib", ".a"), ("lib", ".dll.a"), ("", ".lib"), ("lib", ".lib")];
    for i in 0..o.dirs.len() {
        for f in 0..IMP_FORMS.len() {
            let p = format("{}/{}{}{}", o.dirs[i].as_str(), IMP_FORMS[f].0, stem, IMP_FORMS[f].1);
            if lu::is_file(&p) {
                path.push_string(&p);
                return true;
            }
        }
    }
    return false;
}

/// Verify every required DLL (defaults plus `-l` libraries) is discoverable; writes the first missing name into `why`.
pub(package) fn has_dlls(o: &Opts, why: &mut String) bool {
    let mut want = Vector::<String>::new();
    for i in 0..o.libs.len() {
        let mut d = String::new();
        if dll_of(o, &o.libs[i], &mut d) {
            want.push(d);
        }
    }
    for i in 0..DEFAULT_DLLS.len() {
        want.push(String::from_str(DEFAULT_DLLS[i]));
    }
    for i in 0..want.len() {
        let mut p = String::new();
        if !find_dll(o, &want[i], &mut p) {
            why.format_into("no '{}'", want[i].as_str());
            return false;
        }
    }
    return true;
}

/// Locate a pure static archive (containing COFF objects and no import stubs) for `-l<name>` in `o.dirs`.
pub(package) fn static_lib(o: &Opts, name: str, path: &mut String) bool {
    const FORMS: [](str, str) = [("lib", ".a"), ("", ".lib"), ("lib", ".lib")];
    for i in 0..o.dirs.len() {
        for f in 0..FORMS.len() {
            let p = format("{}/{}{}{}", o.dirs[i].as_str(), FORMS[f].0, name, FORMS[f].1);
            if !lu::is_file(&p) {
                continue;
            }
            let d = lu::Input::open(&p);
            if d.is_none() {
                continue;
            }
            let data = d.unwrap();
            let mut ms = Vector::<ar::Member>::new();
            let mut syms = Vector::<(str, u32)>::new();
            let mut why = String::new();
            let mut imports = false;
            if ar::read(nat::OBJ_COFF, data.as_slice(), &mut ms, &mut syms, &mut imports, &mut why) && ms.len() != 0 && !imports {
                path.push_string(&p);
                return true;
            }
        }
    }
    return false;
}

fn prepare_imports(l: &mut L) {
    let n = l.st.gs.len();
    for g in 0..n {
        let gy = l.st.gs[g];
        let s = l.st.spell(gy.name);
        if gy.kind == lu::G_UNDEF && s.starts_with("__imp_") {
            let base = String::from_str(s.slice(6, s.len()));
            let t = l.st.intern(&base);
            let m = l.st.gs.index_mut(g);
            m.alias = t;
            m.iat = true;
        } else if gy.kind == lu::G_UNDEF && !s.starts_with("_") {
            let old = format("_{}", s);
            let _ = l.st.intern(&old);
        }
    }
    for i in 0..RENAMES.len() {
        let _ = l.st.intern(RENAMES[i].1);
    }
    let ei = entry_imports(l.shared);
    for i in 0..ei.len() {
        let _ = l.st.intern(ei[i]);
    }
    if l.shared {
        let _ = l.st.intern("__sc_dll_atexit");
    }
}

const fn entry_imports(shared: bool) Slice<'static, str<'static>> {
    return ast::pick(shared, DLL_IMPORTS, ENTRY_IMPORTS);
}

const fn open(l: &L) bool {
    for g in 0..l.st.gs.len() {
        let gy = l.st.gs[g];
        if gy.kind == lu::G_UNDEF && gy.alias == lu::NONE && gy.strong {
            return true;
        }
    }
    return false;
}

fn resolve_imports(l: &mut L, o: &Opts) bool {
    prepare_imports(l);
    let mut dlls = Vector::<String>::new();
    for i in 0..o.libs.len() {
        let mut d = String::new();
        if dll_of(o, &o.libs[i], &mut d) {
            dlls.push(d);
        }
    }
    for i in 0..DEFAULT_DLLS.len() {
        dlls.push(String::from_str(DEFAULT_DLLS[i]));
    }
    for i in 0..dlls.len() {
        if !load_dll(l, o, &dlls[i], true) {
            return false;
        }
    }
    for i in 0..LATE_DLLS.len() {
        if open(l) {
            let _ = load_dll(l, o, LATE_DLLS[i], false);
        }
    }
    for g in 0..l.st.gs.len() {
        let gy = l.st.gs[g];
        if gy.kind != lu::G_UNDEF || gy.alias != lu::NONE {
            continue;
        }
        let s = String::from_str(l.st.spell(gy.name));
        if l.shared && s.as_str() == "atexit" {
            l.st.gs.index_mut(g).alias = l.st.find("__sc_dll_atexit");
            continue;
        }
        for i in 0..RENAMES.len() {
            if s.as_str() == RENAMES[i].0 {
                let t = l.st.find(RENAMES[i].1);
                if l.st.gs[t as usize].kind == lu::G_IMPORT {
                    l.st.gs.index_mut(g).alias = t;
                }
            }
        }
        if l.st.gs[g].alias == lu::NONE && !s.as_str().starts_with("_") {
            let t = l.st.find(format("_{}", s.as_str()).as_str());
            if t != lu::NONE && l.st.gs[t as usize].kind == lu::G_IMPORT {
                l.st.gs.index_mut(g).alias = t;
            }
        }
        if l.st.gs[g].alias == lu::NONE {
            let t = l.st.find(format("__sc_ucrt_{}", s.as_str()).as_str());
            if t != lu::NONE && l.st.gs[t as usize].kind == lu::G_DEF {
                l.st.gs.index_mut(g).alias = t;
            }
        }
    }
    return true;
}

fn load_dll(l: &mut L, o: &Opts, dll: str, required: bool) bool {
    let lib = l.libs.len() as u32;
    l.libs.push(Lib { dll: String::from_str(dll), used: false });
    let mut path = String::new();
    if !find_dll(o, dll, &mut path) {
        if required {
            l.err.format_into("DLL not found: {}", dll);
        }
        return !required;
    }
    if path.len() == 0 {
        for i in 0..SYNCH_EXPORTS.len() {
            bind_export(l, lib, SYNCH_EXPORTS[i], i as u32);
        }
        return true;
    }
    let data = lu::Input::open_err(&path, &mut l.err);
    if data.is_none() {
        return false;
    }
    let d = data.unwrap();
    let b = d.as_slice();
    if b.len() >= 8 && lu::cstr(b[0..8], 0) == "!<arch>\n" {
        let mut imps = Vector::<(str, u32)>::new();
        if !ar::read_coff_imports(b, &mut imps, &mut l.err) {
            return false;
        }
        for i in 0..imps.len() {
            bind_export(l, lib, imps[i].0, imps[i].1);
        }
        return true;
    }
    if b.len() < 64 || lu::r16(b, 0) != 0x5A4D {
        l.err.format_into("'{}' is not a PE file", path.as_str());
        return false;
    }
    let pe = lu::r32(b, 0x3C) as usize;
    let nsec = lu::r16(b, pe + 6) as usize;
    let opt = pe + 24;
    let dd = opt + ast::pick(lu::r16(b, opt) == 0x20B, 112usize, 96usize);
    let erva = lu::r32(b, dd);
    if erva == 0 {
        return true;
    }
    let sh = opt + lu::r16(b, pe + 20) as usize;
    let e = rva_off(b, sh, nsec, erva);
    let nnames = lu::r32(b, e + 24) as usize;
    let names = rva_off(b, sh, nsec, lu::r32(b, e + 32));
    for i in 0..nnames {
        let at = rva_off(b, sh, nsec, lu::r32(b, names + 4 * i));
        bind_export(l, lib, lu::cstr(b, at), i as u32);
    }
    return true;
}

const fn rva_off(b: []u8, sh: usize, nsec: usize, rva: u32) usize {
    for k in 0..nsec {
        let h = sh + 40 * k;
        let va = lu::r32(b, h + 12);
        let size = lu::r32(b, h + 8).max(lu::r32(b, h + 16));
        if rva >= va && rva < va + size {
            return (rva - va + lu::r32(b, h + 20)) as usize;
        }
    }
    return 0;
}

fn bind_export(l: &mut L, lib: u32, name: str, hint: u32) {
    let g = l.st.find(name);
    if g == lu::NONE {
        return;
    }
    let y = l.st.gs.index_mut(g as usize);
    if y.kind == lu::G_UNDEF && y.alias == lu::NONE {
        y.kind = lu::G_IMPORT;
        y.lib = lib;
        y.hint = hint;
    }
}

const fn res(l: &L, mut g: u32) u32 {
    for _ in 0..16u32 {
        let a = l.st.gs[g as usize].alias;
        if a == lu::NONE {
            break;
        }
        g = a;
    }
    return g;
}

fn finish_symbols(l: &mut L, main: u32) bool {
    for g in 0..l.st.gs.len() {
        let gy = l.st.gs[g];
        if gy.kind == lu::G_UNDEF && gy.alias == lu::NONE {
            let s = l.st.spell(gy.name);
            if s == "_tls_index" || s == "_tls_used" || s == "__ImageBase" || s == "__sc_dll_atexit" && l.shared {
                l.tls_used = l.tls_used || s == "_tls_used";
                l.st.gs.index_mut(g).kind = lu::G_SYNTH;
            }
        }
    }
    if !l.shared && l.st.gs[main as usize].kind != lu::G_DEF {
        l.err.push_str("undefined symbol: main");
        return false;
    }
    let mut miss = lu::Missing::new();
    for g in 0..l.st.gs.len() {
        let gy = l.st.gs[g];
        let s = l.st.spell(gy.name);
        let mut entry = false;
        let ei = entry_imports(l.shared);
        for i in 0..ei.len() {
            entry = entry || s == ei[i];
        }
        if !gy.strong && !entry {
            continue;
        }
        let t = res(l, g as u32);
        let k = l.st.gs[t as usize].kind;
        if k == lu::G_IMPORT {
            l.st.gs.index_mut(t as usize).need = true;
            continue;
        }
        if k != lu::G_UNDEF && !(gy.iat && k != lu::G_IMPORT) {
            continue;
        }
        miss.add(s);
    }
    return miss.report(&mut l.err);
}

fn out_section(l: &mut L, name: str, flags: u32) u32 {
    let id = l.sn.intern(name);
    for i in 0..l.osecs.len() {
        if l.osecs[i].name == id {
            return i as u32;
        }
    }
    l.osecs.push(OSec { name: id, flags: flags, align: 1, size: 0, rva: 0, off: 0, raw: 0 });
    return (l.osecs.len() - 1) as u32;
}

const fn is_debug_sec(name: str) bool {
    return name.starts_with(".debug_") || name == ".debug" || name.starts_with(".debug$");
}

const fn out_name<'a>(n: str<'a>, f: u32) str<'a> {
    let mut base = n;
    let d = n.find("$");
    if d > 0 {
        base = n.slice(0, d as usize);
    }
    if base == ".tls" || base == ".pdata" || is_debug_sec(base) || !std_section(base) {
        return base;
    }
    if base == ".CRT" {
        return ".rdata";
    }
    if (f & SCN_CODE) != 0 {
        return ".text";
    }
    if (f & SCN_UDATA) != 0 {
        return ".bss";
    }
    if (f & SCN_WRITE) != 0 {
        return ".data";
    }
    return ".rdata";
}

const fn std_section(base: str) bool {
    let dotted: [str; 4] = [".text", ".data", ".rodata", ".bss"];
    for x in dotted {
        if base == x || base.starts_with(x) && base.byte_at(x.len()) == b'.' {
            return true;
        }
    }
    return base == ".rdata" || base == ".xdata" || base == ".CRT" || base == ".ctors" || base == ".dtors" || base == ".eh_frame" || base == ".gcc_except_table";
}

const fn out_flags(name: str) u32 {
    if name == ".text" {
        return SCN_CODE | SCN_EXEC | SCN_READ;
    }
    if name == ".bss" {
        return SCN_UDATA | SCN_READ | SCN_WRITE;
    }
    if name == ".data" || name == ".idata" || name == ".tls" {
        return SCN_IDATA | SCN_READ | SCN_WRITE;
    }
    if is_debug_sec(name) || name == ".reloc" {
        return SCN_IDATA | SCN_DISCARDABLE | SCN_READ;
    }
    return SCN_IDATA | SCN_READ;
}

fn grow(l: &mut L, o: u32, size: u64, align: u64) u64 {
    let os = l.osecs.index_mut(o as usize);
    os.align = os.align.max(align);
    os.size = lu::align_up(os.size, align);
    let at = os.size;
    os.size += size;
    return at;
}

// Assign every surviving COFF section, COMMON symbol, import thunk, and synthetic PE directory
// (unwind info, TLS directory, DLL export table, and `.idata`) to an output section, compact away
// empty sections, compute page-aligned RVAs and 512-byte file offsets, and alias ICF-folded sections.
fn layout(l: &mut L, o: &Opts, inputs: &lu::Inputs) {
    l.o_text = out_section(l, ".text", out_flags(".text"));
    l.o_rdata = out_section(l, ".rdata", out_flags(".rdata"));
    l.o_data = out_section(l, ".data", out_flags(".data"));
    l.o_bss = out_section(l, ".bss", out_flags(".bss"));
    l.o_idata = out_section(l, ".idata", out_flags(".idata"));
    l.o_tls = out_section(l, ".tls", out_flags(".tls"));
    l.o_pdata = out_section(l, ".pdata", out_flags(".pdata"));
    l.entry_at = grow(l, l.o_text, ENTRY_SIZE, 16);
    // Sort live input sections by CRT `$`-suffix order and Ext-TSP code rank so `.CRT$XC*`/`.CRT$XL*` stay contiguous.
    let rank = code_rank(l, inputs);
    let mut keyed = Vector::<(String, u64, u32)>::new();
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if (sc.flags & (SCN_LNK_INFO | SCN_LNK_REMOVE)) != 0 || sc.size == 0 {
            continue;
        }
        let n = l.sn.spell(sc.name);
        if o.strip && is_debug_sec(n) {
            continue;
        }
        keyed.push((init_key(n), rank[s], s as u32));
    }
    keyed.sort();
    let mut xc_first = true;
    let mut xl_first = true;
    let mut prev_o = lu::NONE;
    let mut prev = "";
    for i in 0..keyed.len() {
        let s = keyed[i].2;
        let sc = l.secs[s as usize];
        let n = keyed[i].0.as_str();
        let on = out_name(n, sc.flags);
        if !xl_first && l.xl_hi == l.osecs[l.o_rdata as usize].size && !n.starts_with(".CRT$XL") {
            let _ = grow(l, l.o_rdata, 8, 8);
        }
        if prev_o == lu::NONE || on != prev {
            let mut fl = out_flags(on);
            if on != ".text" && on != ".rdata" && on != ".data" && on != ".bss" && on != ".tls" && on != ".pdata" && !is_debug_sec(
                on,
            ) {
                fl = sc.flags & (SCN_CODE | SCN_IDATA | SCN_UDATA | SCN_DISCARDABLE | SCN_EXEC | SCN_READ | SCN_WRITE);
            }
            prev_o = out_section(l, on, fl);
            prev = on;
        }
        let out = prev_o;
        let al = ast::pick(out == l.o_pdata, sc.align.min(4), sc.align);
        let at = grow(l, out, sc.size, al);
        let m = l.secs.index_mut(s as usize);
        m.out = out;
        m.at = at;
        if n.starts_with(".CRT$XC") {
            if xc_first {
                l.xc_lo = at;
                xc_first = false;
            }
            l.xc_hi = at + sc.size;
        }
        if n.starts_with(".CRT$XL") {
            if xl_first {
                l.xl_lo = at;
                xl_first = false;
            }
            l.xl_hi = at + sc.size;
        }
    }
    if !xl_first && l.xl_hi == l.osecs[l.o_rdata as usize].size {
        let _ = grow(l, l.o_rdata, 8, 8);
    }
    // Allocate COMMON globals in `.bss` and group required DLL imports by library for `.idata`.
    for g in 0..l.st.gs.len() {
        let gy = l.st.gs[g];
        if gy.kind == lu::G_COMMON {
            let at = grow(l, l.o_bss, gy.size, gy.align);
            l.st.gs.index_mut(g).at = at;
        }
    }
    let mut nimp: u64 = 0;
    for li in 0..l.libs.len() {
        for g in 0..l.st.gs.len() {
            let gy = l.st.gs[g];
            if gy.kind == lu::G_IMPORT && gy.need && gy.lib == li as u32 {
                l.st.gs.index_mut(g).slot = l.imports.len() as u32;
                l.imports.push(g as u32);
                l.libs.index_mut(li).used = true;
                nimp += 1;
            }
        }
    }
    // Reserve space for IAT jump thunks, entry unwind metadata, TLS directory, DLL exports, and `.idata`.
    l.thunks_at = grow(l, l.o_text, 8 * nimp, 8);
    l.xdata_at = grow(l, l.o_rdata, 12, 4);
    l.entry_pdata_at = grow(l, l.o_pdata, 12, 4);
    l.tlsdir = l.osecs[l.o_tls as usize].size != 0 || l.xl_hi != l.xl_lo || l.tls_used;
    if l.tlsdir {
        l.tlsdir_at = grow(l, l.o_rdata, 48, 8);
    }
    l.tls_index_at = grow(l, l.o_data, 4, 4);
    if l.shared {
        l.onexit_at = grow(l, l.o_data, 24, 8);
        let mut keyed = Vector::<(String, u32)>::new();
        for g in 0..l.st.gs.len() {
            let gy = l.st.gs[g];
            if (gy.kind == lu::G_DEF || gy.kind == lu::G_COMMON) && gy.alias == lu::NONE && lu::listed(
                &o.exports,
                l.st.spell(gy.name),
            ) {
                keyed.push((String::from_str(l.st.spell(gy.name)), g as u32));
            }
        }
        keyed.sort();
        let mut size = 40 + o.out.len() as u64 + 1;
        for i in 0..keyed.len() {
            l.exports.push(keyed[i].1);
            size += 10 + keyed[i].0.len() as u64 + 1;
        }
        l.edata_at = grow(l, l.o_rdata, size, 4);
        l.edata_size = size;
    }
    let mut nlib: u64 = 0;
    let mut names: u64 = 0;
    for li in 0..l.libs.len() {
        if l.libs[li].used {
            nlib += 1;
            names += l.libs[li].dll.len() as u64 + 1;
        }
    }
    for i in 0..l.imports.len() {
        names += lu::align_up(2 + l.st.spell(l.st.gs[l.imports[i] as usize].name).len() as u64 + 1, 2);
    }
    let _ = grow(l, l.o_idata, 20 * (nlib + 1) + 16 * (nimp + nlib) + names, 8);
    // Drop empty output sections, assign page-aligned RVAs and file offsets, and point ICF duplicates to their canon.
    let mut keep = Vector::<u32>::new();
    let mut kept = Vector::<OSec>::new();
    for i in 0..l.osecs.len() {
        if l.osecs[i].size != 0 {
            keep.push(kept.len() as u32);
            kept.push(l.osecs[i]);
        } else {
            keep.push(lu::NONE);
        }
    }
    l.osecs = kept;
    for s in 0..l.secs.len() {
        if l.secs[s].out != lu::NONE {
            l.secs.index_mut(s).out = keep[l.secs[s].out as usize];
        }
    }
    l.o_text = keep[l.o_text as usize];
    l.o_rdata = keep[l.o_rdata as usize];
    l.o_data = keep[l.o_data as usize];
    l.o_bss = lu::remap(l.o_bss, &keep);
    l.o_idata = keep[l.o_idata as usize];
    l.o_tls = lu::remap(l.o_tls, &keep);
    l.o_pdata = keep[l.o_pdata as usize];
    let mut rva = lu::align_up(headers_size(l.osecs.len() + 1), SECT_ALIGN);
    let mut off = lu::align_up(headers_size(l.osecs.len() + 1), FILE_ALIGN);
    for i in 0..l.osecs.len() {
        let os = l.osecs.index_mut(i);
        os.rva = rva;
        rva = lu::align_up(rva + os.size, SECT_ALIGN);
        if (os.flags & SCN_UDATA) == 0 {
            os.off = off;
            os.raw = lu::align_up(os.size, FILE_ALIGN);
            off += os.raw;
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

const fn text_bucket(n: str) u8 {
    if n == ".text$h" {
        return 0;
    }
    return ast::pick(n == ".text$u", 2u8, 1u8);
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

fn code_rank(l: &L, inputs: &lu::Inputs) Vector<u64> {
    let ns = l.secs.len();
    let mut text = Vector::<bool>::with_capacity(ns);
    let mut skey = Vector::<u64>::with_capacity(ns);
    let mut ukeys = Vector::<u64>::new();
    for s in 0..ns {
        let sc = l.secs[s];
        let is_text = (sc.flags & SCN_CODE) != 0 && (sc.flags & (SCN_LNK_INFO | SCN_LNK_REMOVE)) == 0 && sc.fold == lu::NONE;
        text.push(is_text);
        if is_text {
            let cl = text_bucket(l.sn.spell(sc.name)) as u64;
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
        if (sc.flags & SCN_LNK_REMOVE) != 0 && sc.size >= 12 && l.sn.spell(sc.name) == ob::CALLS_COFF {
            has_calls[sc.file as usize] = true;
            cb.read_records(
                inputs.slice(sc.file as usize),
                sc.off,
                sc.size,
                l.files[sc.file as usize].sym0,
                |k: u32| {
                    let sec = canon_sec(l, def_sec(l, k, gof(l, k)));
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
        if has_calls[sc.file as usize] || sc.nreloc == 0 {
            continue;
        }
        let b = inputs.slice(sc.file as usize);
        let f = l.files[sc.file as usize];
        for i in 0..sc.nreloc as usize {
            let e = sc.reloff + 10 * i;
            if call_at(b, sc, lu::r32(b, e) as usize, lu::r16(b, e + 8)) {
                let k = f.sym0 + lu::r32(b, e + 4);
                let to = canon_sec(l, def_sec(l, k, gof(l, k)));
                if to != lu::NONE {
                    cb.edge(s as u32, sc.size, to, l.secs[to as usize].size, ob::CALL_UNIT);
                }
            }
        }
    }
    return cb.rank();
}

fn init_key(n: str) String {
    if n == ".text$h" {
        return String::from_str(".text$0h");
    }
    if n == ".text" {
        return String::from_str(".text$1");
    }
    if n == ".text$u" {
        return String::from_str(".text$zu");
    }
    if n == ".ctors" {
        return String::from_str(".CRT$XCU");
    }
    if n.starts_with(".ctors.") && n.len() == 12 {
        if let Some(v) = lu::parse_dec(n.slice(7, 12)) {
            let mut k = String::from_str(".CRT$XCT");
            let p = 65535 - (v as u32).min(65535);
            for d in [10000u32, 1000, 100, 10, 1] {
                k.push_byte(b'0' + (p / d % 10) as u8);
            }
            return k;
        }
    }
    return String::from_str(n);
}

const fn headers_size(nsec: usize) u64 {
    return 64 + 4 + 20 + 240 + 40 * nsec as u64;
}

const fn file_end(l: &L) u64 {
    let mut e = lu::align_up(headers_size(l.osecs.len() + 1), FILE_ALIGN);
    for i in 0..l.osecs.len() {
        e = e.max(l.osecs[i].off + l.osecs[i].raw);
    }
    return e;
}

const fn sec_rva(l: &L, s: u32) u64 {
    let sc = l.secs[s as usize];
    return l.osecs[sc.out as usize].rva + sc.at;
}

const fn sym_rva(l: &L, k: u32) u64 {
    let y = l.syms[k as usize];
    let f = l.files[y.file as usize];
    if y.sec <= 0 {
        return y.value;
    }
    return sec_rva(l, f.sec0 + (y.sec - 1) as u32) + y.value as u64;
}

const fn thunk_rva(l: &L, g: u32) u64 {
    return l.osecs[l.o_text as usize].rva + l.thunks_at + 8 * l.st.gs[g as usize].slot as u64;
}

const fn iat_rva(l: &L, g: u32) u64 {
    let (_lookup, iat) = import_tables(l);
    let gy = l.st.gs[g as usize];
    let mut before: u64 = 0;
    for li in 0..gy.lib as usize {
        before += l.libs[li].used as u64;
    }
    return iat + 8 * (gy.slot as u64 + before);
}

const fn used_libs(l: &L) u64 {
    let mut n: u64 = 0;
    for li in 0..l.libs.len() {
        n += l.libs[li].used as u64;
    }
    return n;
}

const fn import_tables(l: &L) (u64, u64) {
    let nlib = used_libs(l);
    let base = l.osecs[l.o_idata as usize].rva + 20 * (nlib + 1);
    return (base, base + 8 * (l.imports.len() as u64 + nlib));
}

const fn g_rva(l: &L, g0: u32) u64 {
    let g = res(l, g0);
    let gy = l.st.gs[g as usize];
    if l.st.gs[g0 as usize].iat {
        return iat_rva(l, g);
    }
    if gy.kind == lu::G_DEF {
        return sym_rva(l, gy.sym);
    }
    if gy.kind == lu::G_IMPORT {
        return thunk_rva(l, g);
    }
    if gy.kind == lu::G_COMMON {
        return l.osecs[l.o_bss as usize].rva + gy.at;
    }
    let s = l.st.spell(gy.name);
    if s == "_tls_index" {
        return l.osecs[l.o_data as usize].rva + l.tls_index_at;
    }
    if s == "_tls_used" {
        return l.osecs[l.o_rdata as usize].rva + l.tlsdir_at;
    }
    if s == "__sc_dll_atexit" {
        return l.osecs[l.o_text as usize].rva + l.entry_at + DLL_ATEXIT;
    }
    return 0;
}

const fn target_rva(l: &L, k: u32) u64 {
    let g = gof(l, k);
    if g == lu::NONE {
        return sym_rva(l, k);
    }
    return g_rva(l, g);
}

const fn target_osec(l: &L, k: u32) u32 {
    let s = def_sec(l, k, gof(l, k));
    if s == lu::NONE {
        return lu::NONE;
    }
    return l.secs[s as usize].out;
}

const fn in_section(l: &L, k: u32) bool {
    return def_sec(l, k, gof(l, k)) != lu::NONE;
}

const fn fill_code(l: &L, img: &mut Vector<u8>) {
    for k in 0..l.osecs.len() {
        let os = l.osecs[k];
        if (os.flags & SCN_CODE) != 0 && os.raw != 0 {
            lu::fill(img, os.off as usize, os.size.min(os.raw) as usize, 0xCC);
        }
    }
}

const fn reloc_weight(l: &L, s: usize) u64 {
    return l.secs[s].nreloc as u64 + 1;
}

fn apply(l: &mut L, inputs: &lu::Inputs, img: &mut Vector<u8>, jobs: u32) bool {
    fill_code(l, img);
    let mut rels = Vector::<u32>::new();
    let mut err = String::new();
    let ok = lu::run_relocs(l, inputs, img, l.secs.len(), reloc_weight, jobs, relocate, &mut rels, &mut err);
    l.relocs.extend_from_slice(&rels);
    if !ok {
        l.err.push_string(&err);
    }
    return ok;
}

fn relocate(l: &L, inputs: &lu::Inputs, img: lu::Img, s: usize, rels: &mut Vector<u32>, err: &mut String) bool {
    let sc = l.secs[s];
    if sc.out == lu::NONE || sc.fold != lu::NONE {
        return true;
    }
    let b = inputs.slice(sc.file as usize);
    if sc.off != 0 && (l.osecs[sc.out as usize].flags & SCN_UDATA) == 0 {
        img.put((l.osecs[sc.out as usize].off + sc.at) as usize, b[sc.off..sc.off + sc.size as usize]);
    }
    if sc.nreloc == 0 {
        return true;
    }
    let f = l.files[sc.file as usize];
    let os_off = l.osecs[sc.out as usize].off;
    let os_rva = l.osecs[sc.out as usize].rva;
    let debug = (l.osecs[sc.out as usize].flags & SCN_DISCARDABLE) != 0;
    for i in 0..sc.nreloc as usize {
        let e = sc.reloff + 10 * i;
        let at = lu::r32(b, e) as u64;
        let k = f.sym0 + lu::r32(b, e + 4);
        let ty = lu::r16(b, e + 8);
        let p = (os_off + sc.at + at) as usize;
        let pr = os_rva + sc.at + at;
        if debug {
            let y = l.syms[k as usize];
            let local_sec = if y.sec > 0 {
                l.files[y.file as usize].sec0 + (y.sec - 1) as u32
            } else {
                lu::NONE
            };
            let dropped = local_sec != lu::NONE && (l.secs[local_sec as usize].out == lu::NONE || l.secs[local_sec as usize].fold != lu::NONE) || target_osec(
                l,
                k,
            ) == lu::NONE && in_section(l, k);
            if dropped {
                if ty == REL_ADDR64 {
                    let on = l.sn.spell(l.osecs[sc.out as usize].name);
                    let tomb = ast::pick(
                        on == ".debug_ranges" || on == ".debug_loc",
                        0xFFFFFFFFFFFFFFFEu64,
                        0xFFFFFFFFFFFFFFFFu64,
                    );
                    img.p64(p, tomb);
                }
                continue;
            }
        }
        let t = target_rva(l, k);
        if ty == REL_ADDR64 {
            img.p64(p, img.r64(p).wrapping_add(l.base + t));
            if !debug {
                rels.push(pr as u32);
            }
        } else if ty == REL_ADDR32NB {
            img.p32(p, img.r32(p).wrapping_add(t as u32));
        } else if ty >= REL_REL32 && ty <= REL_REL32_5 {
            let d = t.wrapping_sub(pr + 4 + (ty - REL_REL32) as u64) as u32;
            img.p32(p, img.r32(p).wrapping_add(d));
        } else if ty == REL_SECREL {
            let o = target_osec(l, k);
            let base = if o == lu::NONE {
                0u64
            } else {
                l.osecs[o as usize].rva
            };
            img.p32(p, img.r32(p).wrapping_add(t.wrapping_sub(base) as u32));
        } else if ty == REL_SECTION {
            let o = target_osec(l, k);
            img.p16(p, ast::pick(o == lu::NONE, 0u32, o.wrapping_add(1)));
        } else if ty == REL_ADDR32 {
            err.format_into(
                "'{}': a 32-bit absolute address (the image loads above 4 GiB)",
                l.paths[f.path as usize].as_str(),
            );
            return false;
        } else if ty != REL_ABSOLUTE {
            err.format_into("'{}': COFF relocation type {} is not supported", l.paths[f.path as usize].as_str(), ty);
            return false;
        }
    }
    return true;
}

// Synthesized x86-64 EXE entry (40-byte unwind frame; trailing `ret` at byte 113 serves as the
// UCRT invalid-parameter handler) configuring UCRT, running `.CRT$XC*`, and calling `exit(main)`.
const ENTRY: []u8 = [
    0x48,
    0x83,
    0xEC,
    0x28,
    0x48,
    0x8D,
    0x0D,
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
    0xB9,
    1,
    0,
    0,
    0,
    0xFF,
    0x15,
    0,
    0,
    0,
    0,
    0xB9,
    1,
    0,
    0,
    0,
    0xFF,
    0x15,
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
    0x48,
    0x8D,
    0x35,
    0,
    0,
    0,
    0,
    0x48,
    0x8D,
    0x3D,
    0,
    0,
    0,
    0,
    0x48,
    0x39,
    0xFE,
    0x73,
    0x10,
    0x48,
    0x8B,
    0x06,
    0x48,
    0x83,
    0xC6,
    0x08,
    0x48,
    0x85,
    0xC0,
    0x74,
    0xEF,
    0xFF,
    0xD0,
    0xEB,
    0xEB,
    0xFF,
    0x15,
    0,
    0,
    0,
    0,
    0x8B,
    0x18,
    0xFF,
    0x15,
    0,
    0,
    0,
    0,
    0x48,
    0x8B,
    0x10,
    0x89,
    0xD9,
    0xE8,
    0,
    0,
    0,
    0,
    0x89,
    0xC1,
    0xFF,
    0x15,
    0,
    0,
    0,
    0,
    0xCC,
    0xC3,
];

const ENTRY_CALLS: []u64 = [13, 24, 35, 41, 82, 90, 108];

const DLL_ENTRY: []u8 = [
    0x56,
    0x57,
    0x48,
    0x83,
    0xEC,
    0x28,
    0x83,
    0xFA,
    0x01,
    0x74,
    0x13,
    0x85,
    0xD2,
    0x75,
    0x3F,
    0x48,
    0x8D,
    0x0D,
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
    0xEB,
    0x30,
    0x48,
    0x8D,
    0x0D,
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
    0x48,
    0x8D,
    0x35,
    0,
    0,
    0,
    0,
    0x48,
    0x8D,
    0x3D,
    0,
    0,
    0,
    0,
    0x48,
    0x39,
    0xFE,
    0x73,
    0x10,
    0x48,
    0x8B,
    0x06,
    0x48,
    0x83,
    0xC6,
    0x08,
    0x48,
    0x85,
    0xC0,
    0x74,
    0xEF,
    0xFF,
    0xD0,
    0xEB,
    0xEB,
    0x48,
    0x83,
    0xC4,
    0x28,
    0x5F,
    0x5E,
    0xB8,
    1,
    0,
    0,
    0,
    0xC3,
];

const DLL_ATEXIT: u64 = 96;
const DLL_ATEXIT_CODE: []u8 = [0x48, 0x89, 0xCA, 0x48, 0x8D, 0x0D, 0, 0, 0, 0, 0xFF, 0x25, 0, 0, 0, 0];

const fn entry_slot(l: &L, name: str) u64 {
    return iat_rva(l, res(l, l.st.find(name)));
}

const fn write_entry_unwind(l: &L, img: &mut Vector<u8>, er: u64, len: u64, xd: []u8) {
    let rd = l.osecs[l.o_rdata as usize];
    let x = (rd.off + l.xdata_at) as usize;
    img[x..x + xd.len()].copy_from_slice(xd);
    let pd = l.osecs[l.o_pdata as usize];
    lu::p32s(img, (pd.off + l.entry_pdata_at) as usize, [er as u32, (er + len) as u32, (rd.rva + l.xdata_at) as u32]);
}

fn write_dll_entry(l: &mut L, img: &mut Vector<u8>) {
    let text = l.osecs[l.o_text as usize];
    let e = (text.off + l.entry_at) as usize;
    let er = text.rva + l.entry_at;
    lu::fill(img, e, ENTRY_SIZE as usize, 0xCC);
    img[e..e + 90].copy_from_slice(DLL_ENTRY);
    img[e + DLL_ATEXIT as usize..e + DLL_ATEXIT as usize + 16].copy_from_slice(DLL_ATEXIT_CODE);
    let rel = |img: &mut Vector<u8>, field: u64, target: u64| {
        lu::p32(img, e + field as usize, target.wrapping_sub(er + field + 4) as u32);
    };
    let table = l.osecs[l.o_data as usize].rva + l.onexit_at;
    let rd = l.osecs[l.o_rdata as usize];
    rel(img, 18, table);
    rel(img, 24, entry_slot(l, "_execute_onexit_table"));
    rel(img, 33, table);
    rel(img, 39, entry_slot(l, "_initialize_onexit_table"));
    rel(img, 46, rd.rva + l.xc_lo);
    rel(img, 53, rd.rva + l.xc_hi);
    rel(img, DLL_ATEXIT + 6, table);
    rel(img, DLL_ATEXIT + 12, entry_slot(l, "_register_onexit_function"));
    write_entry_unwind(l, img, er, 90, [0x01u8, 0x06, 0x03, 0x00, 0x06, 0x42, 0x02, 0x70, 0x01, 0x60, 0x00, 0x00]);
}

const fn write_exports(l: &L, o: &Opts, img: &mut Vector<u8>) {
    let rd = l.osecs[l.o_rdata as usize];
    let d = (rd.off + l.edata_at) as usize;
    let dr = rd.rva + l.edata_at;
    let n = l.exports.len() as u64;
    let eat = dr + 40;
    let enpt = eat + 4 * n;
    let eord = enpt + 4 * n;
    let mut str_at = eord + 2 * n;
    let leaf = ar::base(&o.out);
    let name_rva = str_at;
    lu::put_str_at(img, d + (str_at - dr) as usize, leaf);
    str_at += leaf.len() as u64 + 1;
    lu::p32s(img, d + 12, [name_rva as u32, 1, n as u32, n as u32, eat as u32, enpt as u32, eord as u32]);
    for i in 0..l.exports.len() {
        let g = l.exports[i];
        lu::p32(img, d + (eat - dr) as usize + 4 * i, g_rva(l, g) as u32);
        lu::p32(img, d + (enpt - dr) as usize + 4 * i, str_at as u32);
        lu::p16(img, d + (eord - dr) as usize + 2 * i, i as u32);
        let s = l.st.spell(l.st.gs[g as usize].name);
        lu::put_str_at(img, d + (str_at - dr) as usize, s);
        str_at += s.len() as u64 + 1;
    }
}

fn write_synthetic(l: &mut L, o: &Opts, main: u32, img: &mut Vector<u8>) {
    if l.shared {
        write_dll_entry(l, img);
        write_exports(l, o, img);
    } else {
        write_entry(l, main, img);
    }
    write_tables(l, img);
}

fn write_entry(l: &mut L, main: u32, img: &mut Vector<u8>) {
    let text = l.osecs[l.o_text as usize];
    let e = (text.off + l.entry_at) as usize;
    let er = text.rva + l.entry_at;
    lu::fill(img, e, ENTRY_SIZE as usize, 0xCC);
    img[e..e + 114].copy_from_slice(ENTRY);
    let rel = |img: &mut Vector<u8>, field: u64, target: u64| {
        lu::p32(img, e + field as usize, target.wrapping_sub(er + field + 4) as u32);
    };
    rel(img, 7, er + 113);
    for i in 0..ENTRY_IMPORTS.len() {
        rel(img, ENTRY_CALLS[i], entry_slot(l, ENTRY_IMPORTS[i]));
    }
    let rd = l.osecs[l.o_rdata as usize];
    rel(img, 48, rd.rva + l.xc_lo);
    rel(img, 55, rd.rva + l.xc_hi);
    rel(img, 100, g_rva(l, main));
    write_entry_unwind(l, img, er, 114, [0x01u8, 0x04, 0x01, 0x00, 0x04, 0x42, 0x00, 0x00]);
}

fn write_tables(l: &mut L, img: &mut Vector<u8>) {
    let text = l.osecs[l.o_text as usize];
    let rd = l.osecs[l.o_rdata as usize];
    for i in 0..l.imports.len() {
        let g = l.imports[i];
        let t = (text.off + l.thunks_at + 8 * i as u64) as usize;
        let tr = text.rva + l.thunks_at + 8 * i as u64;
        img[t] = 0xFF;
        img[t + 1] = 0x25;
        lu::p32(img, t + 2, iat_rva(l, g).wrapping_sub(tr + 6) as u32);
        img[t + 6] = 0xCC;
        img[t + 7] = 0xCC;
    }
    if l.tlsdir {
        let d = (rd.off + l.tlsdir_at) as usize;
        let dr = rd.rva + l.tlsdir_at;
        let (t0, t1, ta) = if l.o_tls != lu::NONE {
            let tl = l.osecs[l.o_tls as usize];
            (tl.rva, tl.rva + tl.size, tl.align)
        } else {
            (dr, dr, 1u64)
        };
        lu::p64s(
            img,
            d,
            [
                l.base + t0,
                l.base + t1,
                l.base + l.osecs[l.o_data as usize].rva + l.tls_index_at,
                l.base + ast::pick(l.xl_hi != l.xl_lo, rd.rva + l.xl_lo, dr + 40),
            ],
        );
        lu::p32s(img, d + 32, [0, ta.trailing_zeros() as u32 + 1 << 20]);
        for q in 0..4u64 {
            l.relocs.push((dr + 8 * q) as u32);
        }
    }
    write_imports(l, img);
    let pd2 = l.osecs[l.o_pdata as usize];
    let n = (pd2.size / 12) as usize;
    let mut keyed = Vector::<u64>::with_capacity(n);
    for i in 0..n {
        keyed.push(lu::r32(img.as_slice(), pd2.off as usize + 12 * i) as u64 << 32 | i as u64);
    }
    keyed.sort();
    let mut sorted = Vector::<u8>::with_capacity(12 * n);
    for i in 0..n {
        let j = pd2.off as usize + 12 * (keyed[i] & 0xFFFFFFFF) as usize;
        sorted.extend_from_slice(&img.as_slice()[j..j + 12]);
    }
    img[pd2.off as usize..pd2.off as usize + sorted.len()].copy_from_slice(&sorted);
}

const fn write_imports(l: &L, img: &mut Vector<u8>) {
    let id = l.osecs[l.o_idata as usize];
    let (lookup, iat) = import_tables(l);
    let mut names = iat + (iat - lookup);
    let mut slot: u64 = 0;
    let mut dir = id.off as usize;
    for li in 0..l.libs.len() {
        if !l.libs[li].used {
            continue;
        }
        let first = slot;
        for i in 0..l.imports.len() {
            let gy = l.st.gs[l.imports[i] as usize];
            if gy.lib != li as u32 {
                continue;
            }
            let hn = names;
            let ho = (id.off + hn - id.rva) as usize;
            lu::p16(img, ho, gy.hint);
            let s = l.st.spell(gy.name);
            lu::put_str_at(img, ho + 2, s);
            names += lu::align_up(2 + s.len() as u64 + 1, 2);
            lu::p64(img, (id.off + lookup + 8 * slot - id.rva) as usize, hn);
            lu::p64(img, (id.off + iat + 8 * slot - id.rva) as usize, hn);
            slot += 1;
        }
        slot += 1;
        let dn = names;
        let dll = l.libs[li].dll.as_str();
        lu::put_str_at(img, (id.off + dn - id.rva) as usize, dll);
        names += dll.len() as u64 + 1;
        lu::p32(img, dir, (lookup + 8 * first) as u32);
        lu::p32(img, dir + 12, dn as u32);
        lu::p32(img, dir + 16, (iat + 8 * first) as u32);
        dir += 20;
    }
}

fn finish(l: &mut L, o: &Opts, img: &mut Vector<u8>) {
    l.relocs.sort();
    let mut rb = Vector::<u8>::new();
    let mut i: usize = 0;
    while i < l.relocs.len() {
        let page = l.relocs[i] & ~0xFFFu32;
        let start = rb.len();
        ob::w32(&mut rb, page);
        ob::w32(&mut rb, 0);
        while i < l.relocs.len() && (l.relocs[i] & ~0xFFFu32) == page {
            ob::w16(&mut rb, 0xA000 | l.relocs[i] & 0xFFF);
            i += 1;
        }
        if (rb.len() - start) % 4 != 0 {
            ob::w16(&mut rb, 0);
        }
        let sz = (rb.len() - start) as u32;
        lu::p32(&mut rb, start + 4, sz);
    }
    let mut rel_rva = lu::align_up(headers_size(l.osecs.len() + 1), SECT_ALIGN);
    for k in 0..l.osecs.len() {
        rel_rva = rel_rva.max(lu::align_up(l.osecs[k].rva + l.osecs[k].size, SECT_ALIGN));
    }
    let rel_off = img.len() as u64;
    let rel_raw = lu::align_up(rb.len() as u64, FILE_ALIGN);
    let rel_vsz = lu::align_up(rb.len() as u64, SECT_ALIGN);
    let nrel_sec = (rb.len() != 0) as usize;
    img.extend_from_slice(&rb);
    img.resize_default((rel_off + rel_raw) as usize);
    let mut strs = Vector::<u8>::new();
    ob::w32(&mut strs, 0);
    let mut hdr_names = Vector::<String>::new();
    for k in 0..l.osecs.len() {
        let n = l.sn.spell(l.osecs[k].name);
        if n.len() <= 8 {
            hdr_names.push(String::from_str(n));
        } else {
            hdr_names.push(format("/{}", strs.len()));
            let _ = ob::put_str(&mut strs, n);
        }
    }
    let mut syms = Vector::<u8>::new();
    let mut nsyms: u32 = 0;
    for f in 0..l.files.len() {
        let fl = l.files[f];
        for k in fl.sym0..fl.sym0 + fl.nsym {
            let y = l.syms[k as usize];
            if o.strip || y.class != CLASS_EXTERNAL && y.class != CLASS_STATIC || y.sec <= 0 {
                continue;
            }
            let sc = l.secs[(fl.sec0 + y.sec as u32 - 1) as usize];
            let n = l.st.spell(y.name);
            if sc.out == lu::NONE || n.len() == 0 || n.starts_with(".") || (l.osecs[sc.out as usize].flags & SCN_DISCARDABLE) != 0 {
                continue;
            }
            if n.len() <= 8 {
                ob::put_padded(&mut syms, n, 8);
            } else {
                ob::w32(&mut syms, 0);
                let at = ob::put_str(&mut strs, n);
                ob::w32(&mut syms, at);
            }
            ob::w32(&mut syms, (sc.at + y.value as u64) as u32);
            lu::w16s(&mut syms, [sc.out + 1, ast::pick((sc.flags & SCN_CODE) != 0, 0x20u32, 0u32)]);
            syms.push(y.class);
            syms.push(0);
            nsyms += 1;
        }
    }
    let sym_off = ast::pick(strs.len() > 4 || nsyms != 0, img.len() as u64, 0u64);
    if sym_off != 0 {
        img.extend_from_slice(&syms);
        let n = strs.len() as u32;
        lu::p32(&mut strs, 0, n);
        img.extend_from_slice(&strs);
    }
    let nsec = l.osecs.len() + nrel_sec;
    let mut h = Vector::<u8>::new();
    ob::w16(&mut h, 0x5A4D);
    ob::pad(&mut h, 60);
    lu::w32s(&mut h, [64, 0x00004550]);
    lu::w16s(&mut h, [0x8664, nsec as u32]);
    lu::w32s(&mut h, [0, sym_off as u32, nsyms]);
    lu::w16s(&mut h, [240, ast::pick(l.shared, 0x2022u32, 0x0022u32)]);
    let mut code: u64 = 0;
    let mut idata: u64 = 0;
    let mut udata: u64 = 0;
    for k in 0..l.osecs.len() {
        let os = &l.osecs[k];
        if (os.flags & SCN_CODE) != 0 {
            code += os.raw;
        } else if (os.flags & SCN_UDATA) != 0 {
            udata += lu::align_up(os.size, FILE_ALIGN);
        } else {
            idata += os.raw;
        }
    }
    idata += rel_raw * nrel_sec as u64;
    let image_end = rel_rva + rel_vsz * nrel_sec as u64;
    let text = &l.osecs[l.o_text as usize];
    ob::w16(&mut h, 0x20B);
    h.push(14);
    h.push(0);
    lu::w32s(&mut h, [code as u32, idata as u32, udata as u32, (text.rva + l.entry_at) as u32, text.rva as u32]);
    ob::w64(&mut h, l.base);
    lu::w32s(&mut h, [SECT_ALIGN as u32, FILE_ALIGN as u32]);
    lu::w16s(&mut h, [6, 0, 0, 0, 6, 0]);
    lu::w32s(&mut h, [0, image_end as u32, lu::align_up(headers_size(nsec), FILE_ALIGN) as u32, 0]);
    lu::w16s(&mut h, [3, 0x8160]);
    lu::w64s(&mut h, [ast::pick(o.stack != 0, o.stack, 0x200000u64), 0x1000, 0x100000, 0x1000]);
    lu::w32s(&mut h, [0, 16]);
    let (_lookup, iat) = import_tables(l);
    let nlib = used_libs(l);
    let idt = l.osecs[l.o_idata as usize].rva;
    let pd = &l.osecs[l.o_pdata as usize];
    for d in 0..16u32 {
        let (rva, size) = if d == 0 && l.shared {
            (l.osecs[l.o_rdata as usize].rva + l.edata_at, l.edata_size)
        } else if d == 1 {
            (idt, 20 * (nlib + 1))
        } else if d == 3 {
            (pd.rva, pd.size)
        } else if d == 5 && nrel_sec != 0 {
            (rel_rva, rb.len() as u64)
        } else if d == 9 && l.tlsdir {
            (l.osecs[l.o_rdata as usize].rva + l.tlsdir_at, 40u64)
        } else if d == 12 {
            (iat, 8 * (l.imports.len() as u64 + nlib))
        } else {
            (0u64, 0u64)
        };
        lu::w32s(&mut h, [rva as u32, size as u32]);
    }
    for k in 0..l.osecs.len() {
        let os = &l.osecs[k];
        section_header(&mut h, &hdr_names[k], os.size, os.rva, os.raw, os.off, os.flags);
    }
    if nrel_sec != 0 {
        section_header(&mut h, ".reloc", rb.len() as u64, rel_rva, rel_raw, rel_off, out_flags(".reloc"));
    }
    assert(h.len() as u64 == headers_size(nsec), "pe: the headers' size");
    img[0..h.len()].copy_from_slice(&h);
}

fn section_header(h: &mut Vector<u8>, name: str, vsize: u64, rva: u64, raw: u64, off: u64, flags: u32) {
    ob::put_padded(h, name, 8);
    lu::w32s(h, [vsize as u32, rva as u32, raw as u32, ast::pick(raw == 0, 0u32, off as u32), 0, 0, 0, flags]);
}

lemma pe_rel32_family_holds(t: u64, pr: u64, ty: u16, stored: u32)
    requires ty >= REL_REL32 && ty <= REL_REL32_5 && pr <= 0xFFFFFFFFFFFFFFF0
    requires lu::fits(
        t.wrapping_add(((stored as i32) as i64) as u64).wrapping_sub(pr + 4 + (ty - REL_REL32) as u64) as i64,
        32,
    )
    ensures (pr + 4 + (ty - REL_REL32) as u64).wrapping_add(
        ((stored.wrapping_add(t.wrapping_sub(pr + 4 + (ty - REL_REL32) as u64) as u32) as i32) as i64) as u64,
    ) == t.wrapping_add(((stored as i32) as i64) as u64)
{
    let end = pr + 4 + (ty - REL_REL32) as u64;
    let d = t.wrapping_add(((stored as i32) as i64) as u64).wrapping_sub(end) as i64;
    assert stored.wrapping_add(t.wrapping_sub(end) as u32) == d as u32 by {};
    assert ((d as u32) as i32) as i64 == d by {};
}

lemma pe_base_reloc_entry_holds(rva: u32)
    ensures (0xA000u32 | rva & 0xFFF) >> 12 == 10
    ensures ((0xA000u32 | rva & 0xFFF) & 0xFFF) == (rva & 0xFFF)
    ensures (rva & ~0xFFFu32) + ((0xA000u32 | rva & 0xFFF) & 0xFFF) == rva
{}

lemma pe_secrel_holds(t: u64, base: u64, stored: u32)
    requires t >= base && t - base <= 0xFFFFFFFF && stored as u64 <= 0xFFFFFFFF - (t - base)
    ensures stored.wrapping_add(t.wrapping_sub(base) as u32) as u64 == t - base + stored as u64
{}
