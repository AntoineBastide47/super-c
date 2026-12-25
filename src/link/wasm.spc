// The wasm linker: relocatable wasm objects (the tool conventions' Linking.md, as `target::wasmobj` writes
// them) into a WASI command module. A WASI call is an import its object names with a module; every other
// symbol must be defined. The module exports `_start` and the memory; the stack comes first in memory or
// after the data (wasm-ld's `--stack-first`), then the data, then the heap (`__heap_base`). The
// constructors (`.init_array` segments) run from the linker's `__wasm_call_ctors`. Function pointers are
// slots of the module's one table. The module carries a name section and the debug sections unless
// stripped.
import link::ar;
import link::util as lu;
import target::native as nat;
import target::wasm as w;
import ast::ast as ast;
import codegen::obj as ob;
import target::wasmobj as *;

/// A link: the objects, the output, the stack's size and place, reactor/freestanding flags, export list,
/// and whether to leave out the names and the debug sections.
pub(package) struct Opts {
    pub(package) out: String,
    pub(package) objs: Vector<String>, // objects and archives
    pub(package) libs: Vector<String>, // the `-l` archives' paths
    pub(package) stack: u64, // 0: wasm-ld's 64 KiB
    pub(package) stack_first: bool,
    pub(package) shared: bool, // reactor/library module: no `_start`, exports functions
    pub(package) no_entry: bool, // freestanding/reactor module: no `_start` required
    pub(package) strip: bool,
    pub(package) gc: bool, // drop the bodies and data segments nothing reaches (`--gc-sections`, `collect`)
    pub(package) fold: bool, // one copy of identical functions whose address nothing takes (`--icf=safe`, with `gc`)
    pub(package) exports: Option<Set<String>>, // explicit exported function names; None: all globals in reactor mode
    pub(package) mem: *mut lu::Mem, // the objects held in memory (`lu::take_held`)
}

// Symbol kinds and flags (the linking conventions').

// An input file: its bytes in the blob, and where its parts start in the per-file tables.
struct IFile {
    pub(package) path: u32,
    pub(package) at: usize,
    pub(package) sym0: u32,
    pub(package) nsym: u32,
    pub(package) type0: u32, // `types`: the file's types
    pub(package) imp0: u32, // `fimps`: its function imports
    pub(package) nimp: u32,
    pub(package) fn0: u32, // `funcs`: its bodies
    pub(package) seg0: u32, // `segs`: its data segments
    pub(package) nseg: u32,
    pub(package) sec0: u32, // `secs`: its sections
    pub(package) nsec: u32,
    pub(package) gimp0: u32, // `gimps`: the names of its global imports
    pub(package) timp0: u32, // `timps`: the names of its table imports
}

// A section of an input: its id, the custom section's name (`sn` id), its payload in the blob.
struct ISec {
    pub(package) id: u8,
    pub(package) name: u32,
    pub(package) at: usize,
    pub(package) len: usize,
    pub(package) out: u64, // a debug section: where its payload lands in its output section
}

// A function import of an input: module and field (`names` ids) and type (output type index).
struct IImp {
    pub(package) module: u32,
    pub(package) field: u32,
    pub(package) ty: u32,
}

// A function body of an input: its type, its entry (size field first) in the blob, where it lands; not
// `live` when garbage collection drops it, or identical code folding does (`fold_code`): then its index
// is body `fold`'s.
struct IFunc {
    pub(package) ty: u32,
    pub(package) at: usize,
    pub(package) len: usize,
    pub(package) index: u32, // the output function index
    pub(package) out: u64, // the entry's offset in the output code section's payload
    pub(package) live: bool,
    pub(package) fold: u32,
}

// A data segment of an input: name, alignment, bytes in the blob, its address once placed (NONE: a
// constructor table or dropped, not placed); not `live` when garbage collection drops it.
struct ISeg {
    pub(package) name: u32,
    pub(package) align: u32,
    pub(package) at: usize,
    pub(package) len: usize,
    pub(package) addr: u32,
    pub(package) live: bool,
}

// A symbol of an input.
struct ISym {
    pub(package) kind: u8,
    pub(package) flags: u32,
    pub(package) name: u32, // `names` id; 0 for a section symbol
    pub(package) index: u32, // function, global, table or section index; data: segment
    pub(package) off: u32, // data: offset in the segment
    pub(package) size: u32,
    pub(package) file: u32,
}

struct GSym {
    pub(package) name: u32,
    pub(package) kind: u8,
    pub(package) sym: u32,
    pub(package) imp: u32, // `oimps` index
    pub(package) addr: u32,
    pub(package) index: u32, // output function index (a defined or imported function)
    pub(package) weak_ref: bool, // every reference is weak
    pub(package) strong: bool, // a strong reference
}

extend IFile as Copy {}
extend ISec as Copy {}
extend IImp as Copy {}
extend IFunc as Copy {}
extend ISeg as Copy {}
extend ISym as Copy {}
extend GSym as Copy {}
extend GSym as lu::LinkGlobal {
    fn blank(id: u32) GSym {
        return GSym {
            name: id,
            kind: lu::G_UNDEF,
            sym: lu::NONE,
            imp: lu::NONE,
            addr: 0,
            index: lu::NONE,
            weak_ref: true,
            strong: false,
        };
    }
}

struct L {
    pub(package) files: Vector<IFile>,
    pub(package) paths: Vector<String>,
    pub(package) secs: Vector<ISec>,
    pub(package) types: Vector<Vector<u8>>, // output types: params then results, as encoded
    pub(package) ftypes: Vector<u32>, // per input type: its output type
    pub(package) fimps: Vector<IImp>,
    pub(package) gimps: Vector<u32>,
    pub(package) timps: Vector<u32>,
    pub(package) funcs: Vector<IFunc>,
    pub(package) func_order: Vector<u32>, // live `funcs` indices in output function-index order
    pub(package) segs: Vector<ISeg>,
    pub(package) syms: Vector<ISym>,
    pub(package) st: lu::SymTab<GSym>,
    pub(package) oimps: Vector<IImp>,
    pub(package) table: Vector<u32>, // the table's functions (output indices) from slot 1
    pub(package) slot_of: Map<u32, u32>, // output function index -> its table slot
    pub(package) dead_slot_of: Map<u64, u32>, // pruned/uninvoked table symbol key -> unique sentinel slot
    pub(package) live_ty: Vector<bool>, // output types reached by live `call_indirect` / `return_call_indirect`
    pub(package) has_indirect: bool, // any live body references the indirect function table
    pub(package) need_ctor: bool, // `__wasm_call_ctors` is called or has constructors
    pub(package) ctors: Vector<u32>, // output function indices `__wasm_call_ctors` calls
    pub(package) inits: Vector<(u32, u32)>, // the init functions: (priority, input symbol)
    pub(package) ctor_fn: u32, // `__wasm_call_ctors`'s output index (NONE when omitted)
    pub(package) ctor_ty: u32,
    pub(package) sp: u32, // the stack pointer's initial value
    pub(package) heap_base: u32,
    pub(package) data_end: u32,
    pub(package) data_lo: u32,
    pub(package) err: String,
}

/// Link `o`. False with the reason in `err` when it fails.
pub(package) fn link(o: &Opts, err: &mut String) bool {
    let mut l = L { st: lu::SymTab::<GSym>::new(), ctor_fn: lu::NONE, ctor_ty: lu::NONE };
    let _ = l.st.names.intern("");
    let mut blob = Vector::<u8>::new();
    let ok = run(&mut l, o, &mut blob);
    if !ok {
        err.push_string(&l.err);
    }
    return ok;
}

fn run(l: &mut L, o: &Opts, blob: &mut Vector<u8>) bool {
    // The archives, positional and the `-l` ones, give the members the objects need.
    let mut ars = ar::Archives::new();
    if !ar::load_inputs(l, &mut ars, nat::OBJ_WASM, &o.objs, o.mem, blob, parse_object) {
        return false;
    }
    for i in 0..o.libs.len() {
        if !ars.add(nat::OBJ_WASM, &o.libs[i], &mut l.err) {
            return false;
        }
    }
    if !enter(l, 0) || !ar::take_members(l, &mut ars, blob) {
        return false;
    }
    mark_synth(l);
    let b = blob.as_slice();
    let reactor = o.shared || o.no_entry;
    if o.gc || reactor {
        collect(l, o, b, o.fold);
    } else {
        init_all_live(l, b);
    }
    if !resolve(l, o, b) {
        return false;
    }
    prune_imports(l, o, b);
    if !assign_functions(l, o, b) {
        return false;
    }
    populate_table(l, b);
    layout_memory(l, o);
    let mut m = Vector::<u8>::new();
    if !write_module(l, o, b, &mut m) {
        return false;
    }
    return lu::write_out(&o.out, &m, &mut l.err);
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

    fn enter_member(self: &mut Self, name: str, at: usize, blob: &mut Vector<u8>) bool {
        let f0 = self.files.len();
        return parse_object(self, name, at, blob) && enter(self, f0);
    }

    fn err_mut(self: &mut Self) &mut String {
        return &mut self.err;
    }
}

// ---- reading --------------------------------------------------------------------------------------------

const fn rd_name<'a>(b: Slice<'a, u8>, p: &mut usize) str<'a> {
    let n = lu::read_uleb(b, p) as usize;
    let s = unsafe str::from_raw(b.as_ptr() + *p, n);
    *p += n;
    return s;
}

const fn rd_rel(b: []u8, q: &mut usize) (u8, usize, u32, i64) {
    let ty = b[*q];
    *q += 1;
    let off = lu::read_uleb(b, q) as usize;
    let k = lu::read_uleb(b, q) as u32;
    let addend = if w::has_addend(ty) {
        sleb(b, q)
    } else {
        0i64
    };
    return (ty, off, k, addend);
}

const fn sleb(b: []u8, p: &mut usize) i64 {
    let mut r: i64 = 0;
    let mut sh: u32 = 0;
    // At most 10 bytes for 64 bits.
    loop {
        let c = b[*p];
        *p += 1;
        r |= (c & 0x7F) as i64 << sh as i64;
        sh += 7;
        if (c & 0x80) == 0 {
            if sh < 64 && (c & 0x40) != 0 {
                r |= -1i64 << sh as i64;
            }
            return r;
        }
    }
}

// The output index of type `enc` (added when new).
fn type_index(l: &mut L, enc: []u8) u32 {
    for i in 0..l.types.len() {
        if l.types.at(i).as_slice() == enc {
            return i as u32;
        }
    }
    let mut v = Vector::<u8>::new();
    v.extend_from_slice(enc);
    l.types.push(v);
    return (l.types.len() - 1) as u32;
}

// Enter the object at `at` of `blob` (named `path` in messages).
fn parse_object(l: &mut L, path: str, at: usize, blob: &Vector<u8>) bool {
    let b = blob.as_slice();
    let end = b.len();
    if end - at < 8 || lu::r32(b, at) != 0x6D736100 || lu::r32(b, at + 4) != 1 {
        l.err.format_into("'{}' is not a wasm object", path);
        return false;
    }
    l.paths.push(String::from_str(path));
    let fi = l.files.len() as u32;
    let mut f = IFile {
        path: fi,
        at: at,
        sym0: l.syms.len() as u32,
        nsym: 0,
        type0: l.ftypes.len() as u32,
        imp0: l.fimps.len() as u32,
        nimp: 0,
        fn0: l.funcs.len() as u32,
        seg0: l.segs.len() as u32,
        nseg: 0,
        sec0: l.secs.len() as u32,
        nsec: 0,
        gimp0: l.gimps.len() as u32,
        timp0: l.timps.len() as u32,
    };
    let mut p = at + 8;
    let mut linking: usize = 0;
    let mut linking_end: usize = 0;
    // Each step reads one section.
    while p < end {
        let id = b[p];
        p += 1;
        let len = lu::read_uleb(b, &mut p) as usize;
        let mut q = p;
        let mut name: u32 = 0;
        if id == 0 {
            let n = String::from_str(rd_name(b, &mut q));
            name = l.st.names.intern(&n);
            if n.as_str() == "linking" {
                linking = q;
                linking_end = p + len;
            }
        }
        l.secs.push(ISec { id: id, name: name, at: q, len: p + len - q, out: 0 });
        f.nsec += 1;
        if id == 1 {
            let n = lu::read_uleb(b, &mut q);
            for _ in 0..n {
                q += 1; // 0x60
                let s = q;
                let np = lu::read_uleb(b, &mut q) as usize;
                q += np;
                let nr = lu::read_uleb(b, &mut q) as usize;
                q += nr;
                let t = type_index(l, b[s..q]);
                l.ftypes.push(t);
            }
        } else if id == 2 {
            let n = lu::read_uleb(b, &mut q);
            for _ in 0..n {
                let module = String::from_str(rd_name(b, &mut q));
                let field = String::from_str(rd_name(b, &mut q));
                let kind = b[q];
                q += 1;
                if kind == 0 {
                    let ty = lu::read_uleb(b, &mut q) as u32;
                    l.fimps.push(
                        IImp {
                            module: l.st.names.intern(&module),
                            field: l.st.names.intern(&field),
                            ty: l.ftypes[(f.type0 + ty) as usize],
                        },
                    );
                    f.nimp += 1;
                } else if kind == 1 || kind == 2 {
                    if kind == 1 {
                        l.timps.push(l.st.names.intern(&field));
                        q += 1;
                    }
                    let fl = lu::read_uleb(b, &mut q);
                    let _ = lu::read_uleb(b, &mut q);
                    if (fl & 1) != 0 {
                        let _ = lu::read_uleb(b, &mut q);
                    }
                } else {
                    l.gimps.push(l.st.names.intern(&field));
                    q += 2;
                }
            }
        } else if id == 3 {
            let n = lu::read_uleb(b, &mut q);
            for _ in 0..n {
                let ty = lu::read_uleb(b, &mut q) as u32;
                l.funcs.push(
                    IFunc {
                        ty: l.ftypes[(f.type0 + ty) as usize],
                        at: 0,
                        len: 0,
                        index: lu::NONE,
                        out: 0,
                        live: true,
                        fold: lu::NONE,
                    },
                );
            }
        } else if id == 10 {
            let n = lu::read_uleb(b, &mut q);
            for k in 0..n as u32 {
                let s = q;
                let sz = lu::read_uleb(b, &mut q) as usize;
                q += sz;
                let fx = l.funcs.index_mut((f.fn0 + k) as usize);
                fx.at = s;
                fx.len = q - s;
            }
        } else if id == 11 {
            let n = lu::read_uleb(b, &mut q);
            for _ in 0..n {
                let flags = lu::read_uleb(b, &mut q);
                if flags != 0 {
                    l.err.format_into("'{}': a passive or indexed data segment", path);
                    return false;
                }
                // i32.const <offset> end
                q += 1;
                let _ = sleb(b, &mut q);
                q += 1;
                let sz = lu::read_uleb(b, &mut q) as usize;
                l.segs.push(ISeg { name: 0, align: 0, at: q, len: sz, addr: 0, live: true });
                f.nseg += 1;
                q += sz;
            }
        }
        p += len;
    }
    if linking == 0 {
        l.err.format_into("'{}' has no linking section", path);
        return false;
    }
    // linking: version 2, then its subsections.
    let mut q = linking;
    if lu::read_uleb(b, &mut q) != 2 {
        l.err.format_into("'{}': a linking section of another version", path);
        return false;
    }
    while q < linking_end {
        let sub = b[q];
        q += 1;
        let slen = lu::read_uleb(b, &mut q) as usize;
        let send = q + slen;
        if sub == 8 {
            let n = lu::read_uleb(b, &mut q);
            for _ in 0..n {
                let kind = b[q];
                q += 1;
                let flags = lu::read_uleb(b, &mut q) as u32;
                let mut y = ISym { kind: kind, flags: flags, name: 0, index: 0, off: 0, size: 0, file: fi };
                if kind == K_DATA {
                    y.name = l.st.names.intern(rd_name(b, &mut q));
                    if (flags & F_UNDEFINED) == 0 {
                        y.index = lu::read_uleb(b, &mut q) as u32;
                        y.off = lu::read_uleb(b, &mut q) as u32;
                        y.size = lu::read_uleb(b, &mut q) as u32;
                    }
                } else if kind == K_SECTION {
                    y.index = lu::read_uleb(b, &mut q) as u32;
                } else {
                    y.index = lu::read_uleb(b, &mut q) as u32;
                    if (flags & F_UNDEFINED) == 0 || (flags & F_EXPLICIT_NAME) != 0 {
                        y.name = l.st.names.intern(rd_name(b, &mut q));
                    } else if kind == K_FUNC {
                        // An import's symbol takes the import's field as its name.
                        y.name = l.fimps[(f.imp0 + y.index) as usize].field;
                    } else if kind == K_GLOBAL {
                        y.name = l.gimps[(f.gimp0 + y.index) as usize];
                    } else {
                        y.name = l.timps[(f.timp0 + y.index) as usize];
                    }
                }
                l.syms.push(y);
                f.nsym += 1;
            }
        } else if sub == 5 {
            let n = lu::read_uleb(b, &mut q);
            for k in 0..n as u32 {
                let nmv = l.st.names.intern(rd_name(b, &mut q));
                let al = lu::read_uleb(b, &mut q) as u32;
                let _ = lu::read_uleb(b, &mut q);
                let sg = l.segs.index_mut((f.seg0 + k) as usize);
                sg.name = nmv;
                sg.align = al;
            }
        } else if sub == 6 {
            // The init functions (C constructors): a priority and a function symbol each.
            let n = lu::read_uleb(b, &mut q);
            for _ in 0..n {
                let prio = lu::read_uleb(b, &mut q) as u32;
                let k = lu::read_uleb(b, &mut q) as u32;
                l.inits.push((prio, f.sym0 + k));
            }
        }
        q = send;
    }
    l.files.push(f);
    return true;
}

// ---- symbols --------------------------------------------------------------------------------------------

// The global symbol an input symbol names (lu::NONE: a local one or a section).
const fn gof(l: &L, k: u32) u32 {
    let y = l.syms[k as usize];
    if (y.flags & F_LOCAL) != 0 || y.kind == K_SECTION {
        return lu::NONE;
    }
    return l.st.of(y.name);
}

// Enter the symbols of the objects from file `from` on: a strong definition beats a weak one, two strong
// ones are an error; an undefined function with a module other than `env` is an import of that module (a
// WASI call).
fn enter(l: &mut L, from: usize) bool {
    for fi in from..l.files.len() {
        let f = l.files[fi];
        for k in f.sym0..f.sym0 + f.nsym {
            let y = l.syms[k as usize];
            if (y.flags & F_LOCAL) != 0 || y.kind == K_SECTION {
                continue;
            }
            let g = l.st.get(y.name);
            let mut gy = l.st.gs[g as usize];
            if (y.flags & F_UNDEFINED) != 0 {
                let strong = (y.flags & F_WEAK) == 0;
                gy.weak_ref = gy.weak_ref && !strong;
                gy.strong = gy.strong || strong;
                if y.kind == K_FUNC && gy.kind == lu::G_UNDEF {
                    let im = l.fimps[(f.imp0 + y.index) as usize];
                    if l.st.spell(im.module) != "env" {
                        gy.kind = lu::G_IMPORT;
                        gy.imp = add_import(l, im);
                    }
                }
                l.st.gs[g as usize] = gy;
                continue;
            }
            let prev_weak = gy.kind == lu::G_DEF && (l.syms[gy.sym as usize].flags & F_WEAK) != 0;
            let d = lu::check_def(gy.kind, (y.flags & F_WEAK) != 0, prev_weak);
            if d == lu::DEF_SKIP {
                continue;
            }
            if d == lu::DEF_DUP {
                return lu::dup_err(
                    &mut l.err,
                    l.st.spell(y.name),
                    &l.paths[l.syms[gy.sym as usize].file as usize],
                    &l.paths[fi],
                );
            }
            gy.kind = lu::G_DEF;
            gy.sym = k;
            l.st.gs[g as usize] = gy;
        }
    }
    return true;
}

// Mark linker-synthesized globals (`G_SYNTH`) before reachability analysis.
fn mark_synth(l: &mut L) {
    for g in 0..l.st.gs.len() {
        let gy = l.st.gs[g];
        if gy.kind != lu::G_UNDEF {
            continue;
        }
        let s = l.st.spell(gy.name);
        if s == "__heap_base" || s == "__data_end" || s == "__wasm_call_ctors" || s == "__stack_pointer" || s == "__indirect_function_table" || s == "__dso_handle" || s == "__tls_base" {
            l.st.gs.index_mut(g).kind = lu::G_SYNTH;
        }
    }
}

// When GC does not run: every type is indirectly callable, and table presence follows live `R_TABLE_NUMBER_LEB`.
fn init_all_live(l: &mut L, b: []u8) {
    l.live_ty.truncate(0);
    for _ in 0..l.types.len() {
        l.live_ty.push(true);
    }
    l.has_indirect = false;
    for fi in 0..l.files.len() {
        let f = l.files[fi];
        for s in f.sec0..f.sec0 + f.nsec {
            let sc = l.secs[s as usize];
            if sc.id != 0 || !l.st.spell(sc.name).starts_with("reloc.") {
                continue;
            }
            let mut q = sc.at;
            let ts = l.secs[(f.sec0 + lu::read_uleb(b, &mut q) as u32) as usize];
            if ts.id != 10 {
                continue;
            }
            let cnt = lu::read_uleb(b, &mut q);
            for _ in 0..cnt {
                let (ty, _, _, _) = rd_rel(b, &mut q);
                if ty == w::R_TABLE_NUMBER_LEB {
                    l.has_indirect = true;
                }
            }
        }
    }
}

// Verify every strong reference (from live code/data when GC or reactor mode ran, else all globals) is defined.
fn resolve(l: &mut L, o: &Opts, b: []u8) bool {
    let mut miss = lu::Missing::new();
    if !o.gc && !o.shared && !o.no_entry {
        for g in 0..l.st.gs.len() {
            let gy = l.st.gs[g];
            if gy.kind == lu::G_UNDEF && !gy.weak_ref {
                miss.add(l.st.spell(gy.name));
            }
        }
        return miss.report(&mut l.err);
    }
    let mut seen = Vector::<bool>::new();
    seen.resize_default(l.st.gs.len());
    for fi in 0..l.files.len() {
        let f = l.files[fi];
        for s in f.sec0..f.sec0 + f.nsec {
            let sc = l.secs[s as usize];
            if sc.id != 0 || !l.st.spell(sc.name).starts_with("reloc.") {
                continue;
            }
            let mut q = sc.at;
            let ts = l.secs[(f.sec0 + lu::read_uleb(b, &mut q) as u32) as usize];
            if ts.id != 10 && ts.id != 11 {
                continue;
            }
            let cnt = lu::read_uleb(b, &mut q);
            for _ in 0..cnt {
                let (ty, off, k, _) = rd_rel(b, &mut q);
                if ty == w::R_TYPE_INDEX_LEB || ty == w::R_TABLE_NUMBER_LEB || ty == w::R_FUNCTION_OFFSET_I32 || ty == w::R_SECTION_OFFSET_I32 {
                    continue;
                }
                let src = ts.at + off;
                let alive = if ts.id == 10 {
                    l.funcs[func_at(l, src)].live
                } else {
                    l.segs[seg_of(l, src)].live
                };
                if !alive {
                    continue;
                }
                let sk = f.sym0 + k;
                let y = l.syms[sk as usize];
                if (y.flags & F_WEAK) != 0 {
                    continue;
                }
                let g = gof(l, sk);
                if g != lu::NONE && l.st.gs[g as usize].kind == lu::G_UNDEF && !seen[g as usize] {
                    seen[g as usize] = true;
                    miss.add(l.st.spell(l.st.gs[g as usize].name));
                }
            }
        }
    }
    return miss.report(&mut l.err);
}

// Keep only function imports referenced by live code, live constructors, or live indirect-callable table
// slots; also determine whether `__wasm_call_ctors` is referenced by live code.
fn prune_imports(l: &mut L, o: &Opts, b: []u8) {
    let mut imp_live = Vector::<bool>::new();
    imp_live.resize_default(l.oimps.len());
    l.need_ctor = false;
    let ctor_ty_idx = find_void_type(l);
    for fi in 0..l.files.len() {
        let f = l.files[fi];
        for s in f.sec0..f.sec0 + f.nsec {
            let sc = l.secs[s as usize];
            if sc.id != 0 || !l.st.spell(sc.name).starts_with("reloc.") {
                continue;
            }
            let mut q = sc.at;
            let ts = l.secs[(f.sec0 + lu::read_uleb(b, &mut q) as u32) as usize];
            if ts.id != 10 && ts.id != 11 {
                continue;
            }
            let cnt = lu::read_uleb(b, &mut q);
            for _ in 0..cnt {
                let (ty, off, k, _) = rd_rel(b, &mut q);
                if ty != w::R_FUNCTION_INDEX_LEB && ty != w::R_TABLE_INDEX_SLEB && ty != w::R_TABLE_INDEX_I32 {
                    continue;
                }
                let src = ts.at + off;
                let mut is_init_arr = false;
                let alive = if ts.id == 10 {
                    l.funcs[func_at(l, src)].live
                } else {
                    let sg = seg_of(l, src);
                    is_init_arr = l.st.spell(l.segs[sg].name).starts_with(".init_array");
                    l.segs[sg].live
                };
                if !alive {
                    continue;
                }
                let g = gof(l, f.sym0 + k);
                if g == lu::NONE {
                    continue;
                }
                let gy = l.st.gs[g as usize];
                let direct = ty == w::R_FUNCTION_INDEX_LEB || is_init_arr;
                if gy.kind == lu::G_IMPORT {
                    let im = gy.imp as usize;
                    if direct || l.oimps[im].ty as usize < l.live_ty.len() && l.live_ty[l.oimps[im].ty as usize] {
                        imp_live[im] = true;
                    }
                } else if gy.kind == lu::G_SYNTH && l.st.spell(gy.name) == "__wasm_call_ctors" {
                    if direct || ctor_ty_idx != lu::NONE && ctor_ty_idx as usize < l.live_ty.len() && l.live_ty[ctor_ty_idx as usize] {
                        l.need_ctor = true;
                    }
                }
            }
        }
    }
    for i in 0..l.inits.len() {
        let g = gof(l, l.inits[i].1);
        if g != lu::NONE && l.st.gs[g as usize].kind == lu::G_IMPORT {
            imp_live[l.st.gs[g as usize].imp as usize] = true;
        }
    }
    // Keep any explicitly exported import in reactor/command mode.
    if o.exports.is_some() {
        for g in 0..l.st.gs.len() {
            let gy = l.st.gs[g];
            if gy.kind == lu::G_IMPORT && lu::listed(&o.exports, l.st.spell(gy.name)) {
                imp_live[gy.imp as usize] = true;
            }
        }
    }
    let mut remap = Vector::<u32>::with_capacity(l.oimps.len());
    let mut kept = Vector::<IImp>::new();
    for i in 0..l.oimps.len() {
        if imp_live[i] {
            remap.push(kept.len() as u32);
            kept.push(l.oimps[i]);
        } else {
            remap.push(lu::NONE);
        }
    }
    l.oimps = kept;
    for g in 0..l.st.gs.len() {
        if l.st.gs[g].kind == lu::G_IMPORT {
            l.st.gs.index_mut(g).imp = remap[l.st.gs[g].imp as usize];
        }
    }
}

const fn find_void_type(l: &L) u32 {
    for i in 0..l.types.len() {
        let t = l.types.at(i).as_slice();
        if t.len() == 2 && t[0] == 0 && t[1] == 0 {
            return i as u32;
        }
    }
    return lu::NONE;
}

fn add_import(l: &mut L, im: IImp) u32 {
    for i in 0..l.oimps.len() {
        if l.oimps[i].module == im.module && l.oimps[i].field == im.field {
            return i as u32;
        }
    }
    l.oimps.push(im);
    return (l.oimps.len() - 1) as u32;
}

// Whether the linked output carries DWARF `.debug_*` sections (whose intra-body offsets require fixed
// 5-byte relocation slots and input function order).
const fn has_debug_secs(l: &L, o: &Opts) bool {
    if o.strip {
        return false;
    }
    for s in 0..l.secs.len() {
        let sc = l.secs[s];
        if sc.id == 0 && l.st.spell(sc.name).starts_with(".debug_") {
            return true;
        }
    }
    return false;
}

// The output function indices: the imports, the live bodies (most-called first when no DWARF debug
// sections are kept so frequent `call` immediates shrink to 1-2 byte LEB128), then `__wasm_call_ctors`;
// the constructors, from the `.init_array` segments' relocations.
fn assign_functions(l: &mut L, o: &Opts, b: []u8) bool {
    l.func_order.truncate(0);
    for i in 0..l.funcs.len() {
        if l.funcs[i].live {
            l.func_order.push(i as u32);
        }
    }
    if !has_debug_secs(l, o) && l.func_order.len() > 1 {
        let nf = l.funcs.len();
        let mut counts = Vector::<u32>::new();
        counts.resize_default(nf);
        for fi in 0..l.files.len() {
            let f = l.files[fi];
            for s in f.sec0..f.sec0 + f.nsec {
                let sc = l.secs[s as usize];
                if sc.id != 0 || !l.st.spell(sc.name).starts_with("reloc.") {
                    continue;
                }
                let mut q = sc.at;
                let ts = l.secs[(f.sec0 + lu::read_uleb(b, &mut q) as u32) as usize];
                if ts.id != 10 {
                    continue;
                }
                let cnt = lu::read_uleb(b, &mut q);
                for _ in 0..cnt {
                    let (ty, off, k, _) = rd_rel(b, &mut q);
                    if ty != w::R_FUNCTION_INDEX_LEB {
                        continue;
                    }
                    let caller = func_at(l, ts.at + off);
                    if !l.funcs[caller].live {
                        continue;
                    }
                    let mut x = item_of(l, f.sym0 + k);
                    if x != lu::NONE && x as usize < nf {
                        let d = l.funcs[x as usize].fold;
                        if d != lu::NONE {
                            x = d;
                        }
                        if l.funcs[x as usize].live {
                            counts[x as usize] += 1;
                        }
                    }
                }
            }
        }
        let mut keys = Vector::<u64>::with_capacity(l.func_order.len());
        for q in 0..l.func_order.len() {
            let fi = l.func_order[q];
            keys.push((u32::MAX - counts[fi as usize]) as u64 << 32 | fi as u64);
        }
        keys.sort();
        for q in 0..keys.len() {
            l.func_order[q] = (keys[q] & 0xFFFFFFFF) as u32;
        }
    }
    for i in 0..l.funcs.len() {
        l.funcs.index_mut(i).index = lu::NONE;
    }
    let mut nx = l.oimps.len() as u32;
    for q in 0..l.func_order.len() {
        let fi = l.func_order[q] as usize;
        l.funcs.index_mut(fi).index = nx;
        nx += 1;
    }
    for i in 0..l.funcs.len() {
        let d = l.funcs[i].fold;
        if d != lu::NONE {
            l.funcs.index_mut(i).index = l.funcs[d as usize].index;
        }
    }
    for g in 0..l.st.gs.len() {
        let gy = l.st.gs[g];
        if gy.kind == lu::G_IMPORT {
            l.st.gs.index_mut(g).index = gy.imp;
        } else if gy.kind == lu::G_DEF && l.syms[gy.sym as usize].kind == K_FUNC {
            let y = l.syms[gy.sym as usize];
            let f = l.files[y.file as usize];
            l.st.gs.index_mut(g).index = l.funcs[(f.fn0 + y.index - f.nimp) as usize].index;
        } else {
            l.st.gs.index_mut(g).index = lu::NONE;
        }
    }
    // The constructor tables, in input order (live segments only).
    for fi in 0..l.files.len() {
        let f = l.files[fi];
        for s in f.sec0..f.sec0 + f.nsec {
            let sc = l.secs[s as usize];
            if sc.id != 0 || !l.st.spell(sc.name).starts_with("reloc.") {
                continue;
            }
            let mut q = sc.at;
            let data = l.secs[(f.sec0 + lu::read_uleb(b, &mut q) as u32) as usize];
            if data.id != 11 {
                continue;
            }
            let n = lu::read_uleb(b, &mut q);
            for _ in 0..n {
                let (ty, off, k, _) = rd_rel(b, &mut q);
                let sg = seg_at(l, f, data.at + off);
                if sg != lu::NONE && l.segs[sg as usize].live && l.st.spell(l.segs[sg as usize].name).starts_with(
                    ".init_array",
                ) && ty == w::R_TABLE_INDEX_I32 {
                    l.ctors.push(func_index(l, f.sym0 + k));
                    l.segs.index_mut(sg as usize).addr = lu::NONE;
                }
            }
        }
    }
    // Then the init functions by priority, each priority's in input order.
    let mut inits = Vector::<(u32, u32, u32)>::new();
    for i in 0..l.inits.len() {
        inits.push((l.inits[i].0, i as u32, l.inits[i].1));
    }
    inits.sort();
    for i in 0..inits.len() {
        l.ctors.push(func_index(l, inits[i].2));
    }
    if l.ctors.len() != 0 {
        l.need_ctor = true;
    }
    if l.need_ctor {
        l.ctor_fn = nx;
        l.ctor_ty = type_index(l, [0u8, 0]);
        while l.live_ty.len() < l.types.len() {
            l.live_ty.push(false);
        }
        for g in 0..l.st.gs.len() {
            let gy = l.st.gs[g];
            if gy.kind == lu::G_SYNTH && l.st.spell(gy.name) == "__wasm_call_ctors" {
                l.st.gs.index_mut(g).index = l.ctor_fn;
            }
        }
    } else {
        l.ctor_fn = lu::NONE;
        l.ctor_ty = lu::NONE;
    }
    return true;
}

// The segment of file `f` that holds blob offset `at` (lu::NONE: none).
const fn seg_at(l: &L, f: IFile, at: usize) u32 {
    for s in f.seg0..f.seg0 + f.nseg {
        let sg = l.segs[s as usize];
        if at >= sg.at && at < sg.at + sg.len {
            return s;
        }
    }
    return lu::NONE;
}

// The output function index input symbol `k` (a function) stands for.
const fn func_index(l: &L, k: u32) u32 {
    let g = gof(l, k);
    if g != lu::NONE {
        return l.st.gs[g as usize].index;
    }
    let y = l.syms[k as usize];
    let f = l.files[y.file as usize];
    return l.funcs[(f.fn0 + y.index - f.nimp) as usize].index;
}

// The output type of input function symbol `k` as its file declares it.
const fn sym_type(l: &L, k: u32) u32 {
    let y = l.syms[k as usize];
    let f = l.files[y.file as usize];
    if y.index < f.nimp {
        return l.fimps[(f.imp0 + y.index) as usize].ty;
    }
    return l.funcs[(f.fn0 + y.index - f.nimp) as usize].ty;
}

// The output type of the function input symbol `k` stands for (`func_index`).
const fn target_type(l: &L, k: u32) u32 {
    let g = gof(l, k);
    if g == lu::NONE {
        return sym_type(l, k);
    }
    let gy = l.st.gs[g as usize];
    if gy.kind == lu::G_DEF {
        return sym_type(l, gy.sym);
    }
    if gy.kind == lu::G_IMPORT {
        if gy.imp != lu::NONE {
            return l.oimps[gy.imp as usize].ty;
        }
        return sym_type(l, k);
    }
    if l.ctor_ty != lu::NONE {
        return l.ctor_ty;
    }
    return sym_type(l, k);
}

// ---- garbage collection ---------------------------------------------------------------------------------

// Keep only the bodies and data segments a root reaches through relocations (`--gc-sections`, as wasm-ld
// does) with signature-based `call_indirect` table pruning: a table-index relocation (`R_TABLE_INDEX_*`,
// outside `.init_array`) only marks its target function live once a live body invokes `call_indirect` or
// `return_call_indirect` with that function's Wasm type signature. With `fold`, identical functions whose
// address nothing takes fold (`fold_code`).
fn collect(l: &mut L, o: &Opts, b: []u8, fold: bool) {
    let nf = l.funcs.len() as u32;
    let n = nf as usize + l.segs.len();
    let reactor = o.shared || o.no_entry;
    l.live_ty.truncate(0);
    l.live_ty.resize_default(l.types.len());
    l.has_indirect = false;
    // Normal edges, signature-gated table edges, and per-function `call_indirect` output type indices.
    let mut edges = Vector::<u64>::new();
    let mut tab_edges = Vector::<u64>::new();
    let mut ci_types = Vector::<u64>::new();
    let mut uses_table = Vector::<bool>::new();
    uses_table.resize_default(nf as usize);
    let mut gc = lu::Gc::new(n, ast::pick(fold, nf as usize, 0usize));
    // With `fold`, the relocations of the bodies, in blob order.
    let mut crel = Vector::<WRel>::new();
    for fi in 0..l.files.len() {
        let f = l.files[fi];
        for s in f.sec0..f.sec0 + f.nsec {
            let sc = l.secs[s as usize];
            if sc.id != 0 || !l.st.spell(sc.name).starts_with("reloc.") {
                continue;
            }
            let mut q = sc.at;
            let ts = l.secs[(f.sec0 + lu::read_uleb(b, &mut q) as u32) as usize];
            if ts.id != 10 && ts.id != 11 {
                continue;
            }
            let cnt = lu::read_uleb(b, &mut q);
            for _ in 0..cnt {
                let (ty, off, k, addend) = rd_rel(b, &mut q);
                let src = ts.at + off;
                if fold && ts.id == 10 {
                    crel.push(WRel { src: src, file: fi as u32, k: k, ty: ty, addend: addend });
                }
                if ts.id == 10 && ty == w::R_TYPE_INDEX_LEB {
                    if src > ts.at && (b[src - 1] == w::CALL_INDIRECT || b[src - 1] == w::RETURN_CALL_INDIRECT) {
                        let caller = func_at(l, src) as u32;
                        let oty = l.ftypes[(f.type0 + k) as usize];
                        ci_types.push(caller as u64 << 32 | oty as u64);
                    }
                    continue;
                }
                if ts.id == 10 && ty == w::R_TABLE_NUMBER_LEB {
                    uses_table[func_at(l, src)] = true;
                    continue;
                }
                let to = item_of(l, f.sym0 + k);
                if fold && to < nf && ty != w::R_FUNCTION_INDEX_LEB {
                    gc.take(to);
                }
                if to == lu::NONE {
                    continue;
                }
                let mut is_init_arr = false;
                let from = if ts.id == 10 {
                    func_at(l, src) as u32
                } else {
                    let sg = seg_of(l, src);
                    is_init_arr = l.st.spell(l.segs[sg].name).starts_with(".init_array");
                    nf + sg as u32
                };
                if (ty == w::R_TABLE_INDEX_SLEB || ty == w::R_TABLE_INDEX_I32) && !is_init_arr && to < nf {
                    tab_edges.push(from as u64 << 32 | to as u64);
                } else {
                    edges.push(from as u64 << 32 | to as u64);
                }
            }
        }
    }
    edges.sort();
    let mut first = Vector::<u32>::new();
    first.resize_default(n + 1);
    for i in 0..edges.len() {
        first[(edges[i] >> 32) as usize + 1] += 1;
    }
    for i in 0..n {
        first[i + 1] += first[i];
    }
    tab_edges.sort();
    let mut tfirst = Vector::<u32>::new();
    tfirst.resize_default(n + 1);
    for i in 0..tab_edges.len() {
        tfirst[(tab_edges[i] >> 32) as usize + 1] += 1;
    }
    for i in 0..n {
        tfirst[i + 1] += tfirst[i];
    }
    ci_types.sort();
    let mut cfirst = Vector::<u32>::new();
    cfirst.resize_default(nf as usize + 1);
    for i in 0..ci_types.len() {
        cfirst[(ci_types[i] >> 32) as usize + 1] += 1;
    }
    for i in 0..nf as usize {
        cfirst[i + 1] += cfirst[i];
    }
    if !reactor {
        let sg = l.st.find("_start");
        if sg != lu::NONE && l.st.gs[sg as usize].kind == lu::G_DEF {
            gc.root(item_of(l, l.st.gs[sg as usize].sym));
        }
        for k in 0..l.syms.len() {
            if (l.syms[k].flags & F_UNDEFINED) == 0 && (l.syms[k].flags & (F_NO_STRIP | F_EXPORTED)) != 0 {
                gc.root(item_of(l, k as u32));
            }
        }
        if o.exports.is_some() {
            for g in 0..l.st.gs.len() {
                let gy = l.st.gs[g];
                if gy.kind == lu::G_DEF && lu::listed(&o.exports, l.st.spell(gy.name)) {
                    gc.root(item_of(l, gy.sym));
                }
            }
        }
    } else {
        for g in 0..l.st.gs.len() {
            let gy = l.st.gs[g];
            if gy.kind != lu::G_DEF {
                continue;
            }
            let nm = l.st.spell(gy.name);
            let keep = if o.exports.is_some() {
                lu::listed(&o.exports, nm)
            } else {
                l.syms[gy.sym as usize].kind == K_FUNC && nm != "_start"
            };
            if keep {
                gc.root(item_of(l, gy.sym));
            }
        }
        for k in 0..l.syms.len() {
            let y = l.syms[k];
            if y.kind == K_DATA && (y.flags & (F_NO_STRIP | F_UNDEFINED)) == F_NO_STRIP {
                gc.root(item_of(l, k as u32));
            }
        }
    }
    for i in 0..l.inits.len() {
        gc.root(item_of(l, l.inits[i].1));
    }
    for i in 0..l.segs.len() {
        if l.st.spell(l.segs[i].name).starts_with(".init_array") {
            gc.mark(nf + i as u32);
        }
    }
    // Flat singly-linked lists of table-referenced functions waiting for their signature's `call_indirect`.
    let mut pend_head = Vector::<u32>::with_capacity(l.types.len());
    for _ in 0..l.types.len() {
        pend_head.push(lu::NONE);
    }
    let mut pend_item = Vector::<u32>::new();
    let mut pend_next = Vector::<u32>::new();
    while let Some(x) = gc.work.pop() {
        for e in first[x as usize]..first[x as usize + 1] {
            gc.mark((edges[e as usize] & 0xFFFFFFFF) as u32);
        }
        if x < nf {
            if uses_table[x as usize] {
                l.has_indirect = true;
            }
            for e in cfirst[x as usize]..cfirst[x as usize + 1] {
                let ty = (ci_types[e as usize] & 0xFFFFFFFF) as usize;
                if !l.live_ty[ty] {
                    l.live_ty[ty] = true;
                    let mut cur = pend_head[ty];
                    pend_head[ty] = lu::NONE;
                    while cur != lu::NONE {
                        gc.mark(pend_item[cur as usize]);
                        cur = pend_next[cur as usize];
                    }
                }
            }
        }
        for e in tfirst[x as usize]..tfirst[x as usize + 1] {
            let to = (tab_edges[e as usize] & 0xFFFFFFFF) as u32;
            let ty = l.funcs[to as usize].ty as usize;
            if l.live_ty[ty] {
                gc.mark(to);
            } else {
                let node = pend_item.len() as u32;
                pend_item.push(to);
                pend_next.push(pend_head[ty]);
                pend_head[ty] = node;
            }
        }
    }
    for i in 0..nf as usize {
        l.funcs.index_mut(i).live = gc.live[i];
    }
    for i in 0..l.segs.len() {
        if !gc.live[nf as usize + i] {
            let s = l.segs.index_mut(i);
            s.live = false;
            s.addr = lu::NONE;
        }
    }
    if fold {
        fold_code(l, b, &gc.taken, &crel);
    }
}

// A relocation of a body: its place in the blob, its file, symbol (file-relative; a type index for
// `R_TYPE_INDEX_LEB`), type and addend.
struct WRel {
    src: usize,
    file: u32,
    k: u32,
    ty: u8,
    addend: i64,
}

extend WRel as Copy {}

// ---- identical code folding -----------------------------------------------------------------------------

struct WasmFold<'a> {
    l: &'a mut L,
    relocs: &'a Vector<WRel>,
    cur: usize,
}

extend<'a> WasmFold<'a> as lu::FoldHost {
    fn fold_rels(self: &mut Self, _b: []u8, s: u32, ci: &Vector<u32>, rs: &mut Vector<lu::FoldRel>) {
        let nf = self.l.funcs.len();
        let fx = self.l.funcs[s as usize];
        while self.cur < self.relocs.len() && self.relocs[self.cur].src < fx.at {
            self.cur += 1;
        }
        while self.cur < self.relocs.len() && self.relocs[self.cur].src < fx.at + fx.len {
            let r = self.relocs[self.cur];
            self.cur += 1;
            let f = self.l.files[r.file as usize];
            let mut fr = lu::FoldRel {
                off: (r.src - fx.at) as u32,
                kind: r.ty,
                part: lu::FOLD_NONE,
                tgt: lu::FOLD_ABS,
                val: r.addend as u64,
            };
            if r.ty == w::R_TYPE_INDEX_LEB {
                fr.val = self.l.ftypes[(f.type0 + r.k) as usize];
            } else if r.ty == w::R_GLOBAL_INDEX_LEB || r.ty == w::R_GLOBAL_INDEX_I32 || r.ty == w::R_TABLE_NUMBER_LEB {
                fr.val = self.l.syms[(f.sym0 + r.k) as usize].name;
            } else {
                let k = f.sym0 + r.k;
                let x = item_of(self.l, k);
                let g = gof(self.l, k);
                if x != lu::NONE && x as usize < nf && ci[x as usize] != 0 {
                    fr.part = ci[x as usize] - 1;
                } else if x != lu::NONE {
                    let d = if g != lu::NONE {
                        self.l.st.gs[g as usize].sym
                    } else {
                        k
                    };
                    fr.tgt = lu::FOLD_SECTION | x as u64;
                    fr.val = (self.l.syms[d as usize].off as i64 + r.addend) as u64;
                } else if g != lu::NONE {
                    fr.tgt = lu::FOLD_GLOBAL | g as u64;
                } else {
                    // A local symbol that names no body nor segment: itself.
                    fr.tgt = lu::FOLD_SECTION | 1u64 << 31 | k as u64;
                }
            }
            rs.push(fr);
        }
    }

    fn fold_apply(self: &mut Self, from: u32, into: u32) {
        let fx = self.l.funcs.index_mut(from as usize);
        fx.live = false;
        fx.fold = into;
    }
}

// Fold each live body into the first identical one (`lu::run_fold`), as LLD's `--icf=safe` does with the
// sections of other formats: the bodies whose address (table slot) nothing takes (`taken`), so no two
// functions a program can tell apart by address share one. A body's key is its type. The bodies compare
// with their relocation fields cleared (`relocs`, in blob order): a field holds its object's own index of
// the target, which the relocation names. A folded body's debug information gets the tombstones of a
// dropped one.
fn fold_code(l: &mut L, b: []u8, taken: &Vector<u8>, relocs: &Vector<WRel>) {
    let nf = l.funcs.len();
    // Per body, its place in `nb` plus 1 (0: no candidate); `nb` the candidates' bytes.
    let mut at = Vector::<usize>::new();
    at.resize_default(nf);
    let mut nb = Vector::<u8>::new();
    let mut all = Vector::<lu::FoldPart>::new();
    for i in 0..nf {
        let fx = l.funcs[i];
        if fx.live && taken[i] == 0 && fx.len != 0 {
            at[i] = nb.len() + 1;
            all.push(lu::FoldPart { at: nb.len(), len: fx.len, key: fx.ty, hash: 0, r0: i as u32, rn: 0 });
            nb.extend_from_slice(b[fx.at..fx.at + fx.len]);
        }
    }
    if all.len() < 2 {
        return;
    }
    for r in relocs.iter() {
        let i = func_at(l, r.src);
        if at[i] != 0 {
            let p = at[i] - 1 + (r.src - l.funcs[i].at);
            let width: usize = ast::pick(
                r.ty == w::R_TABLE_INDEX_I32 || r.ty == w::R_MEMORY_ADDR_I32 || r.ty == w::R_GLOBAL_INDEX_I32,
                4,
                5,
            );
            lu::fill(&mut nb, p, width, 0);
        }
    }
    let mut wf = WasmFold { l: l, relocs: relocs, cur: 0 };
    lu::run_fold(&mut wf, &mut all, &nb, nf, 1);
}

// The item (`collect`) that defines the target of input symbol `k`: a body, `funcs.len()` plus a segment,
// or lu::NONE (an import, the linker's, a global).
const fn item_of(l: &L, k: u32) u32 {
    let mut d = k;
    let g = gof(l, k);
    if g != lu::NONE {
        if l.st.gs[g as usize].kind != lu::G_DEF {
            return lu::NONE;
        }
        d = l.st.gs[g as usize].sym;
    }
    let y = l.syms[d as usize];
    if (y.flags & F_UNDEFINED) != 0 {
        return lu::NONE;
    }
    let f = l.files[y.file as usize];
    if y.kind == K_FUNC {
        return f.fn0 + y.index - f.nimp;
    }
    if y.kind == K_DATA {
        return l.funcs.len() as u32 + f.seg0 + y.index;
    }
    return lu::NONE;
}

// Whether garbage collection dropped the target of input symbol `k`.
const fn dropped(l: &L, k: u32) bool {
    let x = item_of(l, k);
    if x == lu::NONE {
        return false;
    }
    if x < l.funcs.len() as u32 {
        return !l.funcs[x as usize].live;
    }
    return !l.segs[(x - l.funcs.len() as u32) as usize].live;
}

// ---- memory ---------------------------------------------------------------------------------------------

// The order of the output segments: read-only data, data, zero-filled data.
const fn seg_rank(n: str) u32 {
    if n.starts_with(".rodata") {
        return 0;
    }
    return ast::pick(n.starts_with(".bss"), 2, 1);
}

// Place the stack and the segments: the stack first (`stack_first`) or after the data at wasm-ld's
// global base 1024, each segment on its alignment; the heap after both, on 16 bytes.
fn layout_memory(l: &mut L, o: &Opts) {
    let stack = ast::pick(o.stack != 0, o.stack as u32, 65536u32);
    let mut at: u32 = 1024;
    if o.stack_first {
        at = stack;
        l.sp = stack;
    }
    l.data_lo = at;
    for rank in 0..3u32 {
        for s in 0..l.segs.len() {
            let sg = l.segs[s];
            if sg.addr == lu::NONE || seg_rank(l.st.spell(sg.name)) != rank {
                continue;
            }
            let al = 1u32 << sg.align;
            at = at + al - 1 & ~(al - 1);
            l.segs.index_mut(s).addr = at;
            at += sg.len as u32;
        }
    }
    l.data_end = at;
    if !o.stack_first {
        at = (at + 15 & ~15u32) + stack;
        l.sp = at;
    }
    l.heap_base = at + 15 & ~15u32;
}

// The address of data symbol `k` (a weak undefined one: 0).
const fn data_addr(l: &L, k: u32) u32 {
    let g = gof(l, k);
    let mut kk = k;
    if g != lu::NONE {
        let gy = l.st.gs[g as usize];
        if gy.kind == lu::G_SYNTH {
            let s = l.st.spell(gy.name);
            if s == "__heap_base" {
                return l.heap_base;
            }
            return ast::pick(s == "__data_end", l.data_end, 0);
        }
        if gy.kind != lu::G_DEF {
            return 0;
        }
        kk = gy.sym;
    }
    let y = l.syms[kk as usize];
    let f = l.files[y.file as usize];
    return l.segs[(f.seg0 + y.index) as usize].addr + y.off;
}

// The table slot of function `fx` (added on first use; slot 0 is the null pointer).
fn slot(l: &mut L, fx: u32) u32 {
    let s = l.slot_of.get(&fx);
    if s.is_some() {
        return *s.unwrap();
    }
    l.table.push(fx);
    let n = l.table.len() as u32;
    let _ = l.slot_of.insert(fx, n);
    return n;
}

// Pre-populate all real indirect-callable table slots so dead sentinel slots can sit strictly past the table.
fn populate_table(l: &mut L, b: []u8) {
    for fi in 0..l.files.len() {
        let f = l.files[fi];
        for s in f.sec0..f.sec0 + f.nsec {
            let sc = l.secs[s as usize];
            if sc.id != 0 || !l.st.spell(sc.name).starts_with("reloc.") {
                continue;
            }
            let mut q = sc.at;
            let ts = l.secs[(f.sec0 + lu::read_uleb(b, &mut q) as u32) as usize];
            if ts.id != 10 && ts.id != 11 {
                continue;
            }
            let cnt = lu::read_uleb(b, &mut q);
            for _ in 0..cnt {
                let (ty, off, k, _) = rd_rel(b, &mut q);
                if ty != w::R_TABLE_INDEX_SLEB && ty != w::R_TABLE_INDEX_I32 {
                    continue;
                }
                let src = ts.at + off;
                let alive = if ts.id == 10 {
                    l.funcs[func_at(l, src)].live
                } else {
                    let sg = seg_of(l, src);
                    l.segs[sg].live && !l.st.spell(l.segs[sg].name).starts_with(".init_array")
                };
                if !alive {
                    continue;
                }
                let sk = f.sym0 + k;
                let fx = func_index(l, sk);
                let ft = target_type(l, sk);
                if fx != lu::NONE && ft as usize < l.live_ty.len() && l.live_ty[ft as usize] {
                    let _ = slot(l, fx);
                }
            }
        }
    }
}

// Canonical identity for a pruned/uninvoked function pointer symbol so equal pointers share one sentinel slot.
const fn sym_key(l: &L, k: u32) u64 {
    let g = gof(l, k);
    if g != lu::NONE {
        return g;
    }
    return 1u64 << 32 | k as u64;
}

// A unique nonzero out-of-table integer for a function pointer whose signature is never indirectly called.
fn dead_slot(l: &mut L, key: u64) u32 {
    let s = l.dead_slot_of.get(&key);
    if s.is_some() {
        return *s.unwrap();
    }
    let n = l.table.len() as u32 + 1 + l.dead_slot_of.len() as u32;
    let _ = l.dead_slot_of.insert(key, n);
    return n;
}

// The table index for relocation against function symbol `k`: real slot when indirectly callable, 0 for an
// undefined weak function, or a unique out-of-table sentinel when pruned by signature-based table pruning.
fn table_slot(l: &mut L, k: u32) u32 {
    let fx = func_index(l, k);
    let ft = target_type(l, k);
    if fx != lu::NONE && ft as usize < l.live_ty.len() && l.live_ty[ft as usize] {
        return slot(l, fx);
    }
    let g = gof(l, k);
    if g != lu::NONE && l.st.gs[g as usize].kind == lu::G_UNDEF {
        return 0;
    }
    return dead_slot(l, sym_key(l, k));
}

// ---- output ---------------------------------------------------------------------------------------------

// Where relocated blob offset `src` lands in its output: the code section's payload (`P_CODE`), the memory
// image (`P_DATA`, `usize::MAX` for a constructor table), or a debug section whose input payload at blob
// offset `tsat` lands at `base` (`P_DEBUG`).
const P_CODE: u8 = 0;
const P_DATA: u8 = 1;
const P_DEBUG: u8 = 2;

const fn rel_pos(l: &L, mode: u8, base: usize, tsat: usize, src: usize) usize {
    if mode == P_CODE {
        return code_pos(l, src);
    }
    if mode == P_DATA {
        return data_pos(l, src);
    }
    return base + (src - tsat);
}

// Apply relocation section `sc` of file `f` to `out`, which holds its target's payload (`rel_pos`).
fn apply_rels(l: &mut L, f: IFile, b: []u8, sc: ISec, out: &mut Vector<u8>, mode: u8, base: usize) bool {
    let mut q = sc.at;
    let target = lu::read_uleb(b, &mut q) as u32;
    let tsec = l.secs[(f.sec0 + target) as usize];
    let n = lu::read_uleb(b, &mut q);
    for _ in 0..n {
        let (ty, off, k, addend) = rd_rel(b, &mut q);
        let src = tsec.at + off;
        let p = rel_pos(l, mode, base, tsec.at, src);
        if p == usize::MAX {
            continue;
        }
        if mode == P_DEBUG && dropped(l, f.sym0 + k) {
            // Debug information on a dropped body or segment: wasm-ld's tombstones, -2 where -1 would end
            // a list.
            let dn = l.st.spell(tsec.name);
            lu::p32(out, p, ast::pick(dn == ".debug_ranges" || dn == ".debug_loc", 0xFFFFFFFEu32, 0xFFFFFFFFu32));
            continue;
        }
        if ty == w::R_FUNCTION_INDEX_LEB {
            let path = l.paths[f.path as usize].as_str();
            let sname = l.st.spell(l.syms[(f.sym0 + k) as usize].name);
            let fx = func_index(l, f.sym0 + k);
            if fx == lu::NONE {
                l.err.format_into("'{}': a call of undefined weak function '{}'", path, sname);
                return false;
            }
            if sym_type(l, f.sym0 + k) != target_type(l, f.sym0 + k) {
                // A call through a declaration of another type than the definition's: invalid code.
                l.err.format_into("'{}': function '{}' is declared with another type than its definition", path, sname);
                return false;
            }
            w::patch_uleb5(out, p, fx);
        } else if ty == w::R_TYPE_INDEX_LEB {
            w::patch_uleb5(out, p, l.ftypes[(f.type0 + k) as usize]);
        } else if ty == w::R_GLOBAL_INDEX_LEB || ty == w::R_GLOBAL_INDEX_I32 {
            // The module's globals: the stack pointer, then the thread-local block's base (`tls_base`).
            let gn = l.st.spell(l.syms[(f.sym0 + k) as usize].name);
            if gn != "__stack_pointer" && gn != "__tls_base" {
                l.err.format_into("'{}': global '{}'", l.paths[f.path as usize].as_str(), gn);
                return false;
            }
            let gx: u32 = ast::pick(gn == "__tls_base", 1, 0);
            if ty == w::R_GLOBAL_INDEX_LEB {
                w::patch_uleb5(out, p, gx);
            } else {
                lu::p32(out, p, gx);
            }
        } else if ty == w::R_TABLE_NUMBER_LEB {
            w::patch_uleb5(out, p, 0);
        } else if ty == w::R_TABLE_INDEX_SLEB || ty == w::R_TABLE_INDEX_I32 {
            let s = table_slot(l, f.sym0 + k);
            if ty == w::R_TABLE_INDEX_SLEB {
                w::patch_sleb5(out, p, s as i32);
            } else {
                lu::p32(out, p, s);
            }
        } else if ty == w::R_MEMORY_ADDR_LEB || ty == w::R_MEMORY_ADDR_SLEB || ty == w::R_MEMORY_ADDR_I32 {
            let a = (data_addr(l, f.sym0 + k) as i64 + addend) as u32;
            if ty == w::R_MEMORY_ADDR_LEB {
                w::patch_uleb5(out, p, a);
            } else if ty == w::R_MEMORY_ADDR_SLEB {
                w::patch_sleb5(out, p, a as i32);
            } else {
                lu::p32(out, p, a);
            }
        } else if ty == w::R_FUNCTION_OFFSET_I32 {
            let y = l.syms[(f.sym0 + k) as usize];
            let mut v: u64 = 0;
            if y.kind == K_FUNC && (y.flags & F_UNDEFINED) == 0 {
                v = l.funcs[(f.fn0 + y.index - f.nimp) as usize].out;
            }
            lu::p32(out, p, (v as i64 + addend) as u32);
        } else if ty == w::R_SECTION_OFFSET_I32 {
            let y = l.syms[(f.sym0 + k) as usize];
            let v = l.secs[(f.sec0 + y.index) as usize].out;
            lu::p32(out, p, (v as i64 + addend) as u32);
        } else {
            l.err.format_into("'{}': wasm relocation type {} is not supported", l.paths[f.path as usize].as_str(), ty);
            return false;
        }
    }
    return true;
}

// Where blob offset `src` (in some body) lands in the output code section's payload (`usize::MAX`: a
// dropped body).
const fn code_pos(l: &L, src: usize) usize {
    let fx = l.funcs[func_at(l, src)];
    if !fx.live {
        return usize::MAX;
    }
    return fx.out as usize + (src - fx.at);
}

// The body that holds blob offset `src`.
const fn func_at(l: &L, src: usize) usize {
    return lu::bsearch(0, l.funcs.len(), |m: usize| l.funcs[m].at + l.funcs[m].len <= src);
}

// Where blob offset `src` (in some segment) lands in the memory image (`usize::MAX`: a constructor table
// or a dropped segment).
const fn data_pos(l: &L, src: usize) usize {
    let sg = l.segs[seg_of(l, src)];
    if sg.addr == lu::NONE {
        return usize::MAX;
    }
    return (sg.addr - l.data_lo) as usize + (src - sg.at);
}

// The segment that holds blob offset `src`.
const fn seg_of(l: &L, src: usize) usize {
    return lu::bsearch(0, l.segs.len(), |m: usize| l.segs[m].at + l.segs[m].len <= src);
}

fn emit_sec(m: &mut Vector<u8>, id: u8, s: &mut Vector<u8>) {
    w::section(m, id, s);
    s.truncate(0);
}

// Emit one code relocation `r` in compact minimal LEB128 (or 4-byte i32) into `out`, returning the
// number of padded bytes consumed from the input body (5 for LEB, 4 for I32), or -1 on error.
fn emit_code_rel(l: &mut L, r: WRel, out: &mut Vector<u8>) i32 {
    let f = l.files[r.file as usize];
    let ty = r.ty;
    let k = r.k;
    if ty == w::R_FUNCTION_INDEX_LEB {
        let path = l.paths[f.path as usize].as_str();
        let sname = l.st.spell(l.syms[(f.sym0 + k) as usize].name);
        let fx = func_index(l, f.sym0 + k);
        if fx == lu::NONE {
            l.err.format_into("'{}': a call of undefined weak function '{}'", path, sname);
            return -1;
        }
        if sym_type(l, f.sym0 + k) != target_type(l, f.sym0 + k) {
            l.err.format_into("'{}': function '{}' is declared with another type than its definition", path, sname);
            return -1;
        }
        ob::uleb(out, fx);
        return 5;
    }
    if ty == w::R_TYPE_INDEX_LEB {
        ob::uleb(out, l.ftypes[(f.type0 + k) as usize]);
        return 5;
    }
    if ty == w::R_GLOBAL_INDEX_LEB || ty == w::R_GLOBAL_INDEX_I32 {
        let gn = l.st.spell(l.syms[(f.sym0 + k) as usize].name);
        if gn != "__stack_pointer" && gn != "__tls_base" {
            l.err.format_into("'{}': global '{}'", l.paths[f.path as usize].as_str(), gn);
            return -1;
        }
        let gx: u32 = ast::pick(gn == "__tls_base", 1, 0);
        if ty == w::R_GLOBAL_INDEX_LEB {
            ob::uleb(out, gx);
            return 5;
        }
        lu::w32s(out, [gx]);
        return 4;
    }
    if ty == w::R_TABLE_NUMBER_LEB {
        ob::uleb(out, 0);
        return 5;
    }
    if ty == w::R_TABLE_INDEX_SLEB || ty == w::R_TABLE_INDEX_I32 {
        let s = table_slot(l, f.sym0 + k);
        if ty == w::R_TABLE_INDEX_SLEB {
            ob::sleb(out, s as i32);
            return 5;
        }
        lu::w32s(out, [s]);
        return 4;
    }
    if ty == w::R_MEMORY_ADDR_LEB || ty == w::R_MEMORY_ADDR_SLEB || ty == w::R_MEMORY_ADDR_I32 {
        let a = (data_addr(l, f.sym0 + k) as i64 + r.addend) as u32;
        if ty == w::R_MEMORY_ADDR_LEB {
            ob::uleb(out, a);
            return 5;
        }
        if ty == w::R_MEMORY_ADDR_SLEB {
            ob::sleb(out, a as i32);
            return 5;
        }
        lu::w32s(out, [a]);
        return 4;
    }
    l.err.format_into("'{}': wasm relocation type {} is not supported", l.paths[f.path as usize].as_str(), ty);
    return -1;
}

fn write_module(l: &mut L, o: &Opts, b: []u8, m: &mut Vector<u8>) bool {
    // The code: when no DWARF debug sections are kept, unpad each relocated 5-byte LEB128 to its minimal
    // encoding directly during emission; otherwise copy verbatim so debug offsets stay aligned.
    let shrink_code = !has_debug_secs(l, o);
    let nlive = l.func_order.len() as u64;
    let nfuncs = nlive + ast::pick(l.need_ctor, 1u64, 0u64);
    let mut code = Vector::<u8>::new();
    ob::uleb(&mut code, nfuncs);
    if shrink_code {
        let mut crel = Vector::<WRel>::new();
        let mut sorted = true;
        for fi in 0..l.files.len() {
            let f = l.files[fi];
            for s in f.sec0..f.sec0 + f.nsec {
                let sc = l.secs[s as usize];
                if sc.id != 0 || !l.st.spell(sc.name).starts_with("reloc.") {
                    continue;
                }
                let mut q = sc.at;
                let ts = l.secs[(f.sec0 + lu::read_uleb(b, &mut q) as u32) as usize];
                if ts.id != 10 {
                    continue;
                }
                let cnt = lu::read_uleb(b, &mut q);
                for _ in 0..cnt {
                    let (ty, off, k, addend) = rd_rel(b, &mut q);
                    let src = ts.at + off;
                    if crel.len() != 0 && src < crel[crel.len() - 1].src {
                        sorted = false;
                    }
                    crel.push(WRel { src: src, file: fi as u32, k: k, ty: ty, addend: addend });
                }
            }
        }
        if !sorted {
            crel.sort_by(|a: &WRel, b: &WRel| a.src.cmp(&b.src));
        }
        let nf = l.funcs.len();
        let mut rstart = Vector::<u32>::new();
        let mut rend = Vector::<u32>::new();
        rstart.resize_default(nf);
        rend.resize_default(nf);
        let mut ci: usize = 0;
        for fi in 0..nf {
            let fx = l.funcs[fi];
            while ci < crel.len() && crel[ci].src < fx.at {
                ci += 1;
            }
            rstart[fi] = ci as u32;
            while ci < crel.len() && crel[ci].src < fx.at + fx.len {
                ci += 1;
            }
            rend[fi] = ci as u32;
        }
        let mut tmp = Vector::<u8>::new();
        for q in 0..l.func_order.len() {
            let fi = l.func_order[q] as usize;
            let fx = l.funcs[fi];
            l.funcs.index_mut(fi).out = code.len() as u64;
            let mut p = fx.at;
            let _ = lu::read_uleb(b, &mut p);
            let body_end = fx.at + fx.len;
            tmp.truncate(0);
            for ri in rstart[fi]..rend[fi] {
                let r = crel[ri as usize];
                if r.src < p || r.src >= body_end {
                    continue;
                }
                tmp.extend_from_slice(b[p..r.src]);
                let step = emit_code_rel(l, r, &mut tmp);
                if step < 0 {
                    return false;
                }
                p = r.src + step as usize;
            }
            if p < body_end {
                tmp.extend_from_slice(b[p..body_end]);
            }
            let mut tp: usize = 0;
            let nparams = lu::read_uleb(&l.types[fx.ty as usize], &mut tp) as u32;
            peephole_wasm_body(&mut tmp, nparams);
            ob::uleb(&mut code, tmp.len() as u64);
            code.extend_from_slice(&tmp);
        }
    } else {
        for q in 0..l.func_order.len() {
            let fi = l.func_order[q] as usize;
            let fx = l.funcs[fi];
            l.funcs.index_mut(fi).out = code.len() as u64;
            code.extend_from_slice(b[fx.at..fx.at + fx.len]);
        }
    }
    if l.need_ctor {
        let mut cb = Vector::<u8>::new();
        cb.push(0);
        for i in 0..l.ctors.len() {
            cb.push(w::CALL);
            ob::uleb(&mut cb, l.ctors[i]);
        }
        cb.push(w::END);
        ob::uleb(&mut code, cb.len() as u64);
        code.extend_from_slice(&cb);
    }
    // The memory image of the data.
    let mut mem = Vector::<u8>::new();
    mem.resize_default((l.data_end - l.data_lo) as usize);
    for s in 0..l.segs.len() {
        let sg = l.segs[s];
        if sg.addr == lu::NONE {
            continue;
        }
        let at = (sg.addr - l.data_lo) as usize;
        mem[at..at + sg.len].copy_from_slice(b[sg.at..sg.at + sg.len]);
    }
    // The debug sections: merged per name in input order in a single pass.
    let mut dnames = Vector::<u32>::new();
    let mut dbg = Vector::<Vector<u8>>::new();
    if !o.strip {
        for s in 0..l.secs.len() {
            let sc = l.secs[s];
            if sc.id != 0 || !l.st.spell(sc.name).starts_with(".debug_") {
                continue;
            }
            let mut d = lu::NONE;
            for i in 0..dnames.len() {
                if dnames[i] == sc.name {
                    d = i as u32;
                }
            }
            if d == lu::NONE {
                d = dnames.len() as u32;
                dnames.push(sc.name);
                dbg.push(Vector::<u8>::new());
            }
            l.secs.index_mut(s).out = dbg[d as usize].len() as u64;
            dbg.index_mut(d as usize).extend_from_slice(b[sc.at..sc.at + sc.len]);
        }
    }
    // The relocations.
    for fi in 0..l.files.len() {
        let f = l.files[fi];
        for s in f.sec0..f.sec0 + f.nsec {
            let sc = l.secs[s as usize];
            if sc.id != 0 || !l.st.spell(sc.name).starts_with("reloc.") {
                continue;
            }
            let mut q = sc.at;
            let ts = l.secs[(f.sec0 + lu::read_uleb(b, &mut q) as u32) as usize];
            let mut ok = true;
            if ts.id == 10 {
                if !shrink_code {
                    ok = apply_rels(l, f, b, sc, &mut code, P_CODE, 0);
                }
            } else if ts.id == 11 {
                ok = apply_rels(l, f, b, sc, &mut mem, P_DATA, 0);
            } else {
                for i in 0..dnames.len() {
                    if dnames[i] == ts.name {
                        ok = apply_rels(l, f, b, sc, dbg.index_mut(i), P_DEBUG, ts.out as usize);
                    }
                }
            }
            if !ok {
                return false;
            }
        }
    }
    let reactor = o.shared || o.no_entry;
    let mut exp_fns = Vector::<(String, u32)>::new();
    if !reactor {
        let start = l.st.find("_start");
        if start == lu::NONE || l.st.gs[start as usize].kind != lu::G_DEF || l.st.gs[start as usize].index == lu::NONE {
            l.err.push_str("undefined symbol: _start");
            return false;
        }
        exp_fns.push((String::from_str("_start"), l.st.gs[start as usize].index));
        for g in 0..l.st.gs.len() {
            let gy = l.st.gs[g];
            if gy.index == lu::NONE {
                continue;
            }
            let nm = l.st.spell(gy.name);
            if nm == "_start" || nm == "memory" {
                continue;
            }
            let listed = o.exports.is_some() && lu::listed(&o.exports, nm);
            let exported_fn = gy.kind == lu::G_DEF && l.syms[gy.sym as usize].kind == K_FUNC && (l.syms[gy.sym as usize].flags & F_EXPORTED) != 0;
            if listed || exported_fn {
                exp_fns.push((String::from_str(nm), gy.index));
            }
        }
    } else {
        let mut has_init = false;
        for g in 0..l.st.gs.len() {
            let gy = l.st.gs[g];
            if gy.index == lu::NONE {
                continue;
            }
            let is_fn = gy.kind == lu::G_IMPORT || gy.kind == lu::G_DEF && l.syms[gy.sym as usize].kind == K_FUNC;
            if !is_fn {
                continue;
            }
            let nm = l.st.spell(gy.name);
            let keep = if o.exports.is_some() {
                lu::listed(&o.exports, nm)
            } else {
                gy.kind == lu::G_DEF && nm != "_start"
            };
            if keep {
                if nm == "_initialize" {
                    has_init = true;
                }
                exp_fns.push((String::from_str(nm), gy.index));
            }
        }
        if l.ctors.len() != 0 && !has_init && l.ctor_fn != lu::NONE {
            exp_fns.push((String::from_str("_initialize"), l.ctor_fn));
        }
    }
    exp_fns.sort_by(|a: &(String, u32), b: &(String, u32)| a.0.cmp(&b.0));
    // The module.
    m.extend_from_slice([0x00u8, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]);
    let mut s = Vector::<u8>::new();
    if l.types.len() != 0 {
        ob::uleb(&mut s, l.types.len() as u64);
        for i in 0..l.types.len() {
            s.push(0x60);
            s.extend_from_slice(l.types.at(i).as_slice());
        }
        emit_sec(m, 1, &mut s);
    }
    if l.oimps.len() != 0 {
        ob::uleb(&mut s, l.oimps.len() as u64);
        for i in 0..l.oimps.len() {
            let im = l.oimps[i];
            w::name(&mut s, l.st.spell(im.module));
            w::name(&mut s, l.st.spell(im.field));
            s.push(0);
            ob::uleb(&mut s, im.ty);
        }
        emit_sec(m, 2, &mut s);
    }
    if nfuncs != 0 {
        ob::uleb(&mut s, nfuncs);
        for q in 0..l.func_order.len() {
            ob::uleb(&mut s, l.funcs[l.func_order[q] as usize].ty);
        }
        if l.need_ctor {
            ob::uleb(&mut s, l.ctor_ty);
        }
        emit_sec(m, 3, &mut s);
    }
    // The table: the null slot and every indirectly callable function, omitted when unused.
    if l.table.len() != 0 || l.has_indirect {
        let nslots = l.table.len() as u64 + 1;
        s.extend_from_slice([1u8, w::FUNCREF, 1]);
        ob::uleb(&mut s, nslots);
        ob::uleb(&mut s, nslots);
        emit_sec(m, 4, &mut s);
    }
    // The memory: enough pages for the stack, the data and the heap's start.
    s.extend_from_slice([1u8, 0]);
    ob::uleb(&mut s, (l.heap_base as u64 + 65535) / 65536);
    emit_sec(m, 5, &mut s);
    // The stack pointer; then, when an object names it, `__tls_base`: the thread-local data's start (the
    // first `.tdata` segment's, as wasm-ld defines it without shared memory), immutable.
    let tls = l.st.find("__tls_base") != lu::NONE;
    s.extend_from_slice([ast::pick(tls, 2u8, 1u8), w::I32, 1, w::I32_CONST]);
    ob::sleb(&mut s, l.sp);
    s.push(w::END);
    if tls {
        let mut at: u32 = 0;
        for i in 0..l.segs.len() {
            let sg = l.segs[i];
            if sg.addr != lu::NONE && l.st.spell(sg.name).starts_with(".tdata") && (at == 0 || sg.addr < at) {
                at = sg.addr;
            }
        }
        s.extend_from_slice([w::I32, 0, w::I32_CONST]);
        ob::sleb(&mut s, at);
        s.push(w::END);
    }
    emit_sec(m, 6, &mut s);
    ob::uleb(&mut s, (1 + exp_fns.len()) as u64);
    w::name(&mut s, "memory");
    s.extend_from_slice([2u8, 0]);
    for i in 0..exp_fns.len() {
        w::name(&mut s, &exp_fns.at(i).0);
        s.push(0);
        ob::uleb(&mut s, exp_fns.at(i).1);
    }
    emit_sec(m, 7, &mut s);
    if l.table.len() != 0 {
        s.extend_from_slice([1u8, 0, w::I32_CONST, 1, w::END]);
        ob::uleb(&mut s, l.table.len() as u64);
        for i in 0..l.table.len() {
            ob::uleb(&mut s, l.table[i]);
        }
        emit_sec(m, 9, &mut s);
    }
    if nfuncs != 0 {
        w::section(m, 10, &code);
    }
    // The data: the image's runs, split at 32 zero bytes or more, the trailing zeros left out.
    let mut runs = Vector::<(u32, u32)>::new();
    let mut i: usize = 0;
    let n = mem.len();
    // Each step finds one run.
    while i < n {
        while i < n && mem[i] == 0 {
            i += 1;
        }
        if i == n {
            break;
        }
        let st = i;
        let mut z: usize = 0;
        while i < n && z < 32 {
            z = ast::pick(mem[i] == 0, z + 1, 0);
            i += 1;
        }
        runs.push((st as u32, (i - z) as u32));
    }
    if runs.len() != 0 {
        ob::uleb(&mut s, runs.len() as u64);
        for r in 0..runs.len() {
            let (a, e) = runs[r];
            s.extend_from_slice([0u8, w::I32_CONST]);
            ob::sleb(&mut s, l.data_lo + a);
            s.push(w::END);
            ob::uleb(&mut s, e - a);
            s.extend_from_slice(mem[a as usize..e as usize]);
        }
        emit_sec(m, 11, &mut s);
    }
    if !o.strip {
        // The names of the functions.
        let mut fnames = Vector::<(u32, u32)>::new();
        for g in 0..l.st.gs.len() {
            let gy = l.st.gs[g];
            if gy.index != lu::NONE {
                fnames.push((gy.index, gy.name));
            }
        }
        for fi in 0..l.files.len() {
            let f = l.files[fi];
            for k in f.sym0..f.sym0 + f.nsym {
                let y = l.syms[k as usize];
                if y.kind == K_FUNC && (y.flags & F_LOCAL) != 0 && (y.flags & F_UNDEFINED) == 0 {
                    let fx = l.funcs[(f.fn0 + y.index - f.nimp) as usize];
                    if fx.live {
                        fnames.push((fx.index, y.name));
                    }
                }
            }
        }
        fnames.sort();
        let mut cnt: u64 = 0;
        let mut body = Vector::<u8>::new();
        for q in 0..fnames.len() {
            if q != 0 && fnames[q].0 == fnames[q - 1].0 {
                continue;
            }
            ob::uleb(&mut body, fnames[q].0);
            w::name(&mut body, l.st.spell(fnames[q].1));
            cnt += 1;
        }
        let mut nsec = Vector::<u8>::new();
        nsec.push(1);
        ob::uleb(&mut nsec, (lu::uleb_len(cnt) + body.len()) as u64);
        ob::uleb(&mut nsec, cnt);
        nsec.extend_from_slice(&body);
        w::custom(m, "name", &nsec);
        for d in 0..dnames.len() {
            w::custom(m, l.st.spell(dnames[d]), dbg.at(d));
        }
    }
    return true;
}

// ---- Post-link Wasm bytecode peephole & local compaction ----

struct WInst {
    op: u8,
    start: u32,
    len: u32, // 0 when synthesized/modified by a peephole rule
    imm: i64,
}

extend WInst as Copy {}

const fn try_uleb(b: []u8, p: &mut usize, out: &mut u64) bool {
    let mut r: u64 = 0;
    let mut sh: u32 = 0;
    while *p < b.len() && sh < 64 {
        let c = b[*p];
        *p += 1;
        r |= (c & 0x7F) as u64 << sh as u64;
        if (c & 0x80) == 0 {
            *out = r;
            return true;
        }
        sh += 7;
    }
    return false;
}

const fn try_sleb(b: []u8, p: &mut usize, out: &mut i64) bool {
    let mut r: i64 = 0;
    let mut sh: u32 = 0;
    while *p < b.len() && sh < 70 {
        let c = b[*p];
        *p += 1;
        if sh < 64 {
            r |= (c & 0x7F) as i64 << sh as i64;
        }
        sh += 7;
        if (c & 0x80) == 0 {
            if sh < 64 && (c & 0x40) != 0 {
                r |= -1i64 << sh as i64;
            }
            *out = r;
            return true;
        }
    }
    return false;
}

const fn invert_int_cmp(op: u8) u8 {
    if op == w::I32_EQ {
        return w::I32_NE;
    }
    if op == w::I32_NE {
        return w::I32_EQ;
    }
    if op == w::I32_LT_S {
        return w::I32_GE_S;
    }
    if op == w::I32_GE_S {
        return w::I32_LT_S;
    }
    if op == w::I32_LT_U {
        return w::I32_GE_U;
    }
    if op == w::I32_GE_U {
        return w::I32_LT_U;
    }
    if op == w::I32_GT_S {
        return w::I32_LE_S;
    }
    if op == w::I32_LE_S {
        return w::I32_GT_S;
    }
    if op == w::I32_GT_U {
        return w::I32_LE_U;
    }
    if op == w::I32_LE_U {
        return w::I32_GT_U;
    }
    if op == w::I64_EQ {
        return w::I64_NE;
    }
    if op == w::I64_NE {
        return w::I64_EQ;
    }
    if op == w::I64_LT_S {
        return w::I64_GE_S;
    }
    if op == w::I64_GE_S {
        return w::I64_LT_S;
    }
    if op == w::I64_LT_U {
        return w::I64_GE_U;
    }
    if op == w::I64_GE_U {
        return w::I64_LT_U;
    }
    if op == w::I64_GT_S {
        return w::I64_LE_S;
    }
    if op == w::I64_LE_S {
        return w::I64_GT_S;
    }
    if op == w::I64_GT_U {
        return w::I64_LE_U;
    }
    if op == w::I64_LE_U {
        return w::I64_GT_U;
    }
    return 0;
}

const fn is_pure_push(op: u8) bool {
    return op == w::I32_CONST || op == w::I64_CONST || op == w::F32_CONST || op == w::F64_CONST || op == w::LOCAL_GET || op == w::GLOBAL_GET;
}

const fn is_uncond_xfer(op: u8) bool {
    return op == w::UNREACHABLE || op == w::BR || op == w::BR_TABLE || op == w::RETURN || op == w::RETURN_CALL || op == w::RETURN_CALL_INDIRECT;
}

const fn fold_i32_bin(op: u8, a64: i64, b64: i64, out: &mut i64) bool {
    let a = a64 as u32;
    let b = b64 as u32;
    if op == w::I32_ADD {
        *out = a.wrapping_add(b) as i32;
        return true;
    }
    if op == w::I32_SUB {
        *out = a.wrapping_sub(b) as i32;
        return true;
    }
    if op == w::I32_MUL {
        *out = a.wrapping_mul(b) as i32;
        return true;
    }
    if op == w::I32_AND {
        *out = (a & b) as i32;
        return true;
    }
    if op == w::I32_OR {
        *out = (a | b) as i32;
        return true;
    }
    if op == w::I32_XOR {
        *out = (a ^ b) as i32;
        return true;
    }
    return false;
}

const fn fold_i64_bin(op: u8, a64: i64, b64: i64, out: &mut i64) bool {
    let a = a64 as u64;
    let b = b64 as u64;
    if op == w::I64_ADD {
        *out = a.wrapping_add(b) as i64;
        return true;
    }
    if op == w::I64_SUB {
        *out = a.wrapping_sub(b) as i64;
        return true;
    }
    if op == w::I64_MUL {
        *out = a.wrapping_mul(b) as i64;
        return true;
    }
    if op == w::I64_AND {
        *out = (a & b) as i64;
        return true;
    }
    if op == w::I64_OR {
        *out = (a | b) as i64;
        return true;
    }
    if op == w::I64_XOR {
        *out = (a ^ b) as i64;
        return true;
    }
    return false;
}

fn decode_wasm_insts(b: []u8, start: usize, out: &mut Vector<WInst>) bool {
    let mut p = start;
    while p < b.len() {
        let s = p;
        let op = b[p];
        p += 1;
        let mut imm: i64 = 0;
        if op == w::UNREACHABLE || op == w::NOP || op == w::ELSE || op == w::END || op == w::RETURN || op == w::DROP || op == w::SELECT {
            // 0 immediates
        } else if op == w::BLOCK || op == w::LOOP || op == w::IF {
            if p >= b.len() {
                return false;
            }
            let bt = b[p];
            if bt == 0x40 || bt >= 0x70 && bt <= 0x7F {
                p += 1;
                imm = bt;
            } else if !try_sleb(b, &mut p, &mut imm) {
                return false;
            }
        } else if op == w::BR || op == w::BR_IF || op == w::CALL || op == w::RETURN_CALL || op == w::LOCAL_GET || op == w::LOCAL_SET || op == w::LOCAL_TEE || op == w::GLOBAL_GET || op == w::GLOBAL_SET {
            let mut u: u64 = 0;
            if !try_uleb(b, &mut p, &mut u) {
                return false;
            }
            imm = u as i64;
        } else if op == w::BR_TABLE {
            let mut n: u64 = 0;
            if !try_uleb(b, &mut p, &mut n) || n > 65536 {
                return false;
            }
            for _ in 0..n + 1 {
                let mut u: u64 = 0;
                if !try_uleb(b, &mut p, &mut u) {
                    return false;
                }
            }
        } else if op == w::CALL_INDIRECT || op == w::RETURN_CALL_INDIRECT {
            let mut u0: u64 = 0;
            let mut u1: u64 = 0;
            if !try_uleb(b, &mut p, &mut u0) || !try_uleb(b, &mut p, &mut u1) {
                return false;
            }
        } else if op == 0x1C {
            let mut n: u64 = 0;
            if !try_uleb(b, &mut p, &mut n) || p + n as usize > b.len() {
                return false;
            }
            p += n as usize;
        } else if op >= 0x28 && op <= 0x3E {
            let mut al: u64 = 0;
            let mut off: u64 = 0;
            if !try_uleb(b, &mut p, &mut al) || !try_uleb(b, &mut p, &mut off) {
                return false;
            }
        } else if op == 0x3F || op == 0x40 {
            if p >= b.len() {
                return false;
            }
            p += 1;
        } else if op == w::I32_CONST {
            if !try_sleb(b, &mut p, &mut imm) {
                return false;
            }
            imm = imm as i32;
        } else if op == w::I64_CONST {
            if !try_sleb(b, &mut p, &mut imm) {
                return false;
            }
        } else if op == w::F32_CONST {
            if p + 4 > b.len() {
                return false;
            }
            p += 4;
        } else if op == w::F64_CONST {
            if p + 8 > b.len() {
                return false;
            }
            p += 8;
        } else if op >= 0x45 && op <= 0xC4 {
            // 0 immediates
        } else if op == 0xFC {
            let mut sub: u64 = 0;
            if !try_uleb(b, &mut p, &mut sub) {
                return false;
            }
            if sub <= 7 {
                // trunc_sat: 0 extra bytes
            } else if sub == 8 {
                let mut d: u64 = 0;
                if !try_uleb(b, &mut p, &mut d) || p >= b.len() {
                    return false;
                }
                p += 1;
            } else if sub == 9 {
                let mut d: u64 = 0;
                if !try_uleb(b, &mut p, &mut d) {
                    return false;
                }
            } else if sub == 10 {
                if p + 2 > b.len() {
                    return false;
                }
                p += 2;
            } else if sub == 11 {
                if p >= b.len() {
                    return false;
                }
                p += 1;
            } else {
                return false;
            }
        } else if op == 0xFD {
            let mut sub: u64 = 0;
            if !try_uleb(b, &mut p, &mut sub) || sub > 0x113 {
                return false;
            }
            if sub <= 0x0B || sub == 0x5C || sub == 0x5D {
                let mut al: u64 = 0;
                let mut off: u64 = 0;
                if !try_uleb(b, &mut p, &mut al) || !try_uleb(b, &mut p, &mut off) {
                    return false;
                }
            } else if sub == 0x0C || sub == 0x0D {
                if p + 16 > b.len() {
                    return false;
                }
                p += 16;
            } else if sub >= 0x15 && sub <= 0x22 {
                if p >= b.len() {
                    return false;
                }
                p += 1;
            } else if sub >= 0x54 && sub <= 0x5B {
                let mut al: u64 = 0;
                let mut off: u64 = 0;
                if !try_uleb(b, &mut p, &mut al) || !try_uleb(b, &mut p, &mut off) || p >= b.len() {
                    return false;
                }
                p += 1;
            }
        } else {
            return false;
        }
        out.push(WInst { op: op, start: s as u32, len: (p - s) as u32, imm: imm });
    }
    return true;
}

fn peephole_pass(inp: &Vector<WInst>, out: &mut Vector<WInst>) bool {
    out.truncate(0);
    let mut changed = false;
    let mut skip = false;
    let mut skip_depth: u32 = 0;
    for i in 0..inp.len() {
        let cur = inp[i];
        if skip {
            if cur.op == w::BLOCK || cur.op == w::LOOP || cur.op == w::IF {
                skip_depth += 1;
                changed = true;
                continue;
            }
            if cur.op == w::ELSE {
                if skip_depth == 0 {
                    skip = false;
                } else {
                    changed = true;
                    continue;
                }
            } else if cur.op == w::END {
                if skip_depth == 0 {
                    skip = false;
                } else {
                    skip_depth -= 1;
                    changed = true;
                    continue;
                }
            } else {
                changed = true;
                continue;
            }
        }
        if cur.op == w::NOP {
            changed = true;
            continue;
        }
        let n = out.len();
        // `local.set X; local.get X` -> `local.tee X`.
        if cur.op == w::LOCAL_GET && n >= 1 && out[n - 1].op == w::LOCAL_SET && out[n - 1].imm == cur.imm {
            out.index_mut(n - 1).op = w::LOCAL_TEE;
            out.index_mut(n - 1).len = 0;
            changed = true;
            continue;
        }
        // `local.tee X; drop` -> `local.set X`.
        if cur.op == w::DROP && n >= 1 && out[n - 1].op == w::LOCAL_TEE {
            out.index_mut(n - 1).op = w::LOCAL_SET;
            out.index_mut(n - 1).len = 0;
            changed = true;
            continue;
        }
        // Pure push followed by `drop` -> remove both.
        if cur.op == w::DROP && n >= 1 && is_pure_push(out[n - 1].op) {
            let _ = out.pop();
            changed = true;
            continue;
        }
        // Constant folding: `i32.const A; i32.const B; op` -> `i32.const (A op B)`.
        if n >= 2 && out[n - 2].op == w::I32_CONST && out[n - 1].op == w::I32_CONST {
            let mut r: i64 = 0;
            if fold_i32_bin(cur.op, out[n - 2].imm, out[n - 1].imm, &mut r) {
                let _ = out.pop();
                out.index_mut(n - 2).imm = r;
                out.index_mut(n - 2).len = 0;
                changed = true;
                continue;
            }
        }
        if n >= 2 && out[n - 2].op == w::I64_CONST && out[n - 1].op == w::I64_CONST {
            let mut r: i64 = 0;
            if fold_i64_bin(cur.op, out[n - 2].imm, out[n - 1].imm, &mut r) {
                let _ = out.pop();
                out.index_mut(n - 2).imm = r;
                out.index_mut(n - 2).len = 0;
                changed = true;
                continue;
            }
        }
        // Identity constants: `i32.const 0; add/sub/or/xor/shl/shr_*`, `i32.const 1; mul`, `const 0; eq/ne`.
        if n >= 1 && out[n - 1].op == w::I32_CONST {
            let v = out[n - 1].imm;
            if v == 0 && (cur.op == w::I32_ADD || cur.op == w::I32_SUB || cur.op == w::I32_OR || cur.op == w::I32_XOR || cur.op == w::I32_SHL || cur.op == w::I32_SHR_S || cur.op == w::I32_SHR_U) || v == 1 && cur.op == w::I32_MUL {
                let _ = out.pop();
                changed = true;
                continue;
            }
            if v == 0 && cur.op == w::I32_EQ {
                out.index_mut(n - 1).op = w::I32_EQZ;
                out.index_mut(n - 1).len = 0;
                changed = true;
                continue;
            }
            if v == 0 && cur.op == w::I32_NE {
                out.index_mut(n - 1).op = w::I32_EQZ;
                out.index_mut(n - 1).len = 0;
                out.push(WInst { op: w::I32_EQZ, start: 0, len: 0, imm: 0 });
                changed = true;
                continue;
            }
        }
        if n >= 1 && out[n - 1].op == w::I64_CONST {
            let v = out[n - 1].imm;
            if v == 0 && (cur.op == w::I64_ADD || cur.op == w::I64_SUB || cur.op == w::I64_OR || cur.op == w::I64_XOR || cur.op == w::I64_SHL || cur.op == w::I64_SHR_S || cur.op == w::I64_SHR_U) || v == 1 && cur.op == w::I64_MUL {
                let _ = out.pop();
                changed = true;
                continue;
            }
            if v == 0 && cur.op == w::I64_EQ {
                out.index_mut(n - 1).op = w::I64_EQZ;
                out.index_mut(n - 1).len = 0;
                changed = true;
                continue;
            }
            if v == 0 && cur.op == w::I64_NE {
                out.index_mut(n - 1).op = w::I64_EQZ;
                out.index_mut(n - 1).len = 0;
                out.push(WInst { op: w::I32_EQZ, start: 0, len: 0, imm: 0 });
                changed = true;
                continue;
            }
        }
        // `cmp; i32.eqz` -> inverted integer comparison (never float, for NaN).
        if cur.op == w::I32_EQZ && n >= 1 {
            let inv = invert_int_cmp(out[n - 1].op);
            if inv != 0 {
                out.index_mut(n - 1).op = inv;
                out.index_mut(n - 1).len = 0;
                changed = true;
                continue;
            }
        }
        // `i32.eqz; i32.eqz; (br_if | if | select | i32.eqz)` -> drop both `i32.eqz`.
        if n >= 2 && out[n - 1].op == w::I32_EQZ && out[n - 2].op == w::I32_EQZ && (cur.op == w::BR_IF || cur.op == w::IF || cur.op == w::SELECT || cur.op == w::I32_EQZ) {
            let _ = out.pop();
            let _ = out.pop();
            changed = true;
            out.push(cur);
            continue;
        }
        out.push(cur);
        if is_uncond_xfer(cur.op) {
            skip = true;
            skip_depth = 0;
        }
    }
    // Redundant `return` immediately before the function's closing `end`.
    if out.len() >= 2 && out[out.len() - 1].op == w::END && out[out.len() - 2].op == w::RETURN {
        let end_inst = out.pop().unwrap();
        let _ = out.pop();
        out.push(end_inst);
        changed = true;
    }
    return changed;
}

pub(package) fn peephole_wasm_body(body: &mut Vector<u8>, nparams: u32) {
    let b = body.as_slice();
    let mut p: usize = 0;
    let mut ng: u64 = 0;
    if !try_uleb(b, &mut p, &mut ng) || ng > 4096 {
        return;
    }
    let mut ltypes = Vector::<u8>::new();
    for _ in 0..ng {
        let mut cnt: u64 = 0;
        if !try_uleb(b, &mut p, &mut cnt) || p >= b.len() || ltypes.len() as u64 + cnt > 65536 {
            return;
        }
        let ty = b[p];
        p += 1;
        for _ in 0..cnt {
            ltypes.push(ty);
        }
    }
    let mut cur = Vector::<WInst>::new();
    if !decode_wasm_insts(b, p, &mut cur) {
        return;
    }
    let mut next = Vector::<WInst>::new();
    for _ in 0..3 {
        if !peephole_pass(&cur, &mut next) {
            break;
        }
        let tmp = cur;
        cur = next;
        next = tmp;
    }
    // Count references per local, prune dead locals, and group by valtype (hot-first when > 128).
    let ntotal = nparams as usize + ltypes.len();
    let mut uses = Vector::<u32>::with_capacity(ntotal);
    uses.resize_default(ntotal);
    for i in 0..cur.len() {
        let op = cur[i].op;
        if op == w::LOCAL_GET || op == w::LOCAL_SET || op == w::LOCAL_TEE {
            let idx = cur[i].imm as usize;
            if idx >= ntotal {
                return;
            }
            uses[idx] += 1;
        }
    }
    let mut live = Vector::<u32>::new();
    for k in 0..ltypes.len() {
        if uses[nparams as usize + k] != 0 {
            live.push(k as u32);
        }
    }
    let mut remap = Vector::<u32>::with_capacity(ntotal);
    for i in 0..ntotal {
        remap.push(i as u32);
    }
    let hot_slots = if nparams < 128 {
        (128 - nparams) as usize
    } else {
        0usize
    };
    if live.len() > hot_slots && hot_slots != 0 {
        live.sort_by(
            |a: &u32, b: &u32| {
                let ua = uses[nparams as usize + (*a) as usize];
                let ub = uses[nparams as usize + (*b) as usize];
                if ub != ua {
                    return ub.cmp(&ua);
                }
                return a.cmp(b);
            },
        );
    }
    let mut new_types = Vector::<u8>::with_capacity(live.len());
    let mut new_idx = nparams;
    // Emit hot locals (1-byte LEB128) grouped by valtype, then cold locals grouped by valtype.
    let split = ast::pick(live.len() > hot_slots && hot_slots != 0, hot_slots, live.len());
    let types_order: [u8; 5] = [w::I32, w::I64, w::F32, w::F64, w::V128];
    let mut pass_lo: usize = 0;
    for part in 0..2 {
        let pass_hi = ast::pick(part == 0, split, live.len());
        if pass_lo >= pass_hi {
            continue;
        }
        for ti in 0..5 {
            let wt = types_order[ti];
            for j in pass_lo..pass_hi {
                let k = live[j] as usize;
                if ltypes[k] == wt {
                    remap[nparams as usize + k] = new_idx;
                    new_types.push(wt);
                    new_idx += 1;
                }
            }
        }
        // Any non-standard valtype (e.g. funcref) appended in original order.
        for j in pass_lo..pass_hi {
            let k = live[j] as usize;
            let wt = ltypes[k];
            if wt != w::I32 && wt != w::I64 && wt != w::F32 && wt != w::F64 && wt != w::V128 {
                remap[nparams as usize + k] = new_idx;
                new_types.push(wt);
                new_idx += 1;
            }
        }
        pass_lo = pass_hi;
    }
    // Re-encode local header + instructions; commit only if strictly smaller.
    let mut out = Vector::<u8>::with_capacity(body.len());
    let mut run_ty = Vector::<u8>::new();
    let mut run_cnt = Vector::<u32>::new();
    for i in 0..new_types.len() {
        let t = new_types[i];
        if run_ty.len() != 0 && run_ty[run_ty.len() - 1] == t {
            run_cnt[run_cnt.len() - 1] += 1;
        } else {
            run_ty.push(t);
            run_cnt.push(1);
        }
    }
    ob::uleb(&mut out, run_ty.len() as u64);
    for i in 0..run_ty.len() {
        ob::uleb(&mut out, run_cnt[i]);
        out.push(run_ty[i]);
    }
    for i in 0..cur.len() {
        let ins = cur[i];
        if ins.op == w::LOCAL_GET || ins.op == w::LOCAL_SET || ins.op == w::LOCAL_TEE {
            out.push(ins.op);
            ob::uleb(&mut out, remap[ins.imm as usize]);
        } else if ins.len != 0 {
            out.extend_from_slice(b[ins.start as usize..(ins.start + ins.len) as usize]);
        } else if ins.op == w::I32_CONST {
            out.push(w::I32_CONST);
            ob::sleb(&mut out, ins.imm as i32);
        } else if ins.op == w::I64_CONST {
            out.push(w::I64_CONST);
            ob::sleb(&mut out, ins.imm);
        } else {
            out.push(ins.op);
        }
    }
    if out.len() < body.len() {
        body.truncate(0);
        body.extend_from_slice(&out);
    }
}

// ---- Wasm linker LEB128 decode and relocation arithmetic proofs ----

// `sleb` final-byte sign extension: for 1-byte (`sh = 7`) and 2-byte (`sh = 14`) signed LEB128 values,
// OR-ing `-1 << sh` when bit 6 of the final byte is set equals arithmetic sign extension from bit `sh - 1`.
lemma wasm_sleb_sign_ext_holds(c0: u8, c1: u8)
    ensures (c0 & 0x80) != 0 || ((c0 & 0x7F) as i64 | ast::pick((c0 & 0x40) != 0, -1i64 << 7, 0i64)) == (c0 & 0x7F) as i64 << 57 >> 57
    ensures (c1 & 0x80) != 0 || ((c0 & 0x7F) as i64 | (c1 & 0x7F) as i64 << 7 | ast::pick(
        (c1 & 0x40) != 0,
        -1i64 << 14,
        0i64,
    )) == ((c0 & 0x7F) as i64 | (c1 & 0x7F) as i64 << 7) << 50 >> 50
{}

// Wasm memory-address relocation (`R_MEMORY_ADDR_LEB`/`SLEB`/`I32`): when `addr + addend` stays in
// `[0, 2^32)`, the patched `u32` equals `addr + addend` exactly and round-trips through 5-byte `uleb5` and
// `sleb5`.
lemma wasm_mem_addr_reloc_holds(addr: u32, addend: i64)
    requires addend >= -0x100000000 && addend <= 0x100000000
    requires addr as i64 + addend >= 0 && addr as i64 + addend <= 0xFFFFFFFF
    ensures ((addr as i64 + addend) as u32) as i64 == addr as i64 + addend
    ensures (((addr as i64 + addend) as u32 & 0x7F | ((addr as i64 + addend) as u32 >> 7 & 0x7F) << 7 | ((addr as i64 + addend) as u32 >> 14 & 0x7F) << 14 | ((addr as i64 + addend) as u32 >> 21 & 0x7F) << 21) as u64 | ((addr as i64 + addend) as u32 >> 28 & 0x0F) as u64 << 28) == (addr as i64 + addend) as u64
{}

// `layout_memory`: stack/data alignment to 16 bytes keeps every segment aligned and non-overlapping.
lemma wasm_mem_align16_holds(pos: u64)
    requires pos <= 0xFFFFFFFF - 16
    ensures lu::align_up(pos, 16) % 16 == 0 && pos <= lu::align_up(pos, 16) && lu::align_up(pos, 16) < pos + 16
{
    lu::align_up_holds(pos, 4);
}
