// Wasm32 linker: links relocatable Wasm objects (Linking.md v2, produced by `target::wasmobj`)
// and static archives into a WASI command or reactor/freestanding `.wasm` module. Synthesizes
// linear-memory layout (stack, data, `__heap_base`), `__wasm_call_ctors`, signature-pruned
// indirect function table, safe ICF, compact LEB128 relocations, and post-link bytecode peepholes.

import link::ar;
import link::util as lu;
import target::native as nat;
import target::wasm as w;
import ast::ast as ast;
import codegen::obj as ob;
import target::wasmobj as *;

/// Configuration for a Wasm32 link into a WASI command or reactor module.
pub(package) struct Opts {
    pub(package) out: String,
    pub(package) objs: Vector<String>,
    pub(package) libs: Vector<String>,
    pub(package) stack: u64, /// stack bytes (0 = 64 KiB wasm-ld default)
    pub(package) stack_first: bool, /// place stack before static data (`--stack-first`)
    pub(package) shared: bool, /// reactor/library module (no `_start`)
    pub(package) no_entry: bool, /// freestanding/reactor module (no `_start` required)
    pub(package) strip: bool,
    pub(package) gc: bool, /// reachability GC with signature-gated `call_indirect` pruning
    pub(package) fold: bool, /// fold identical non-address-taken bodies (`--icf=safe`)
    pub(package) shared_memory: bool, /// emit shared linear memory, passive data, and TLS init
    pub(package) import_memory: bool, /// import linear memory from `env.memory`
    pub(package) max_memory: u64, /// max linear memory bytes (0 = 2 GiB default when shared)
    pub(package) exports: Option<Set<String>>, /// explicit export set (`None` exports all globals in reactor mode)
    pub(package) mem: *mut lu::Mem,
}

// Per-object slice offsets into `L`'s flat symbol, type, import, function, segment, and section tables.
struct IFile {
    pub(package) path: u32, // index into `L.paths`
    pub(package) sym0: u32,
    pub(package) nsym: u32,
    pub(package) type0: u32, // start in `L.ftypes` (file-local type index -> merged type index)
    pub(package) imp0: u32, // start in `L.fimps` (function imports only)
    pub(package) nimp: u32,
    pub(package) fn0: u32, // start in `L.funcs` (defined functions)
    pub(package) nfn: u32,
    pub(package) seg0: u32, // start in `L.segs`
    pub(package) nseg: u32,
    pub(package) sec0: u32, // start in `L.secs`
    pub(package) nsec: u32,
    pub(package) gimp0: u32, // start in `L.gimps` (global import names)
    pub(package) timp0: u32, // start in `L.timps` (table import names)
}

// Raw Wasm section span in `inputs.slice(file as usize)`; custom sections (`id == 0`) carry an interned name.
struct ISec {
    pub(package) file: u32,
    pub(package) id: u8,
    pub(package) name: u32,
    pub(package) at: usize, // payload start byte offset in `inputs.slice(file as usize)`
    pub(package) len: usize,
    pub(package) out: u64, // concatenated byte offset in merged DWARF output section
}

// Deduplicated function import descriptor (module name, field name, merged type index).
struct IImp {
    pub(package) module: u32,
    pub(package) field: u32,
    pub(package) ty: u32, // index into `L.types`
}

// Defined Wasm function body tracked in `L.funcs`; `index` is the final output function index (`lu::NONE` if dead).
struct IFunc {
    pub(package) file: u32,
    pub(package) ty: u32, // merged signature index into `L.types`
    pub(package) at: usize, // byte offset of length-prefixed body in `inputs.slice(file as usize)`
    pub(package) len: usize,
    pub(package) index: u32, // output Wasm function index, or `lu::NONE`
    pub(package) out: u64, // byte offset inside the emitted code section
    pub(package) live: bool,
    pub(package) fold: u32, // canonical ICF target function index, or `lu::NONE`
}

// Active data segment from an input object; `addr == lu::NONE` once discarded by GC.
struct ISeg {
    pub(package) file: u32,
    pub(package) name: u32,
    pub(package) align: u32, // log2 alignment from Linking.md segment-info subsection
    pub(package) at: usize, // payload start byte offset in `inputs.slice(file as usize)`
    pub(package) len: usize,
    pub(package) addr: u32, // assigned linear-memory address (or TLS offset when `tls`), or `lu::NONE` if dead
    pub(package) live: bool,
    pub(package) tls: bool,
}

// Input symbol from the Linking.md v2 symbol-table subsection (`K_*` kind and `F_*` flags).
struct ISym {
    pub(package) kind: u8,
    pub(package) flags: u32,
    pub(package) name: u32,
    pub(package) index: u32, // object-local function, segment, global, or section index
    pub(package) off: u32, // byte offset within data segment `index` for `K_DATA`
    pub(package) file: u32,
}

// Merged global symbol in `L.st` resolving strong/weak definitions and Wasm host imports.
struct GSym {
    pub(package) name: u32,
    pub(package) kind: u8, // `lu::G_*` resolution state
    pub(package) sym: u32, // defining `ISym` index, or `lu::NONE`
    pub(package) imp: u32, // winning `IImp` index for imported functions, or `lu::NONE`
    pub(package) index: u32, // final output function index (or linear-memory address for synthetic globals)
    pub(package) weak_ref: bool, // true if every undefined reference so far was weak
    pub(package) strong: bool,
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
            index: lu::NONE,
            weak_ref: true,
            strong: false,
        };
    }
}

// Linker state for one Wasm32 link; owns merged type/import/function/segment arenas and layout bounds.
struct L {
    pub(package) files: Vector<IFile>,
    pub(package) paths: Vector<String>,
    pub(package) secs: Vector<ISec>,
    pub(package) types: Vector<Vector<u8>>, // deduplicated encoded function signatures (without leading `0x60`)
    pub(package) ftypes: Vector<u32>,
    pub(package) fimps: Vector<IImp>,
    pub(package) gimps: Vector<u32>,
    pub(package) timps: Vector<u32>,
    pub(package) funcs: Vector<IFunc>,
    pub(package) func_order: Vector<u32>, // live non-folded `IFunc` indices in final emission order
    pub(package) segs: Vector<ISeg>,
    pub(package) syms: Vector<ISym>,
    pub(package) st: lu::SymTab<GSym>,
    pub(package) oimps: Vector<IImp>, // output imported functions preceding defined functions in index space
    pub(package) table: Vector<u32>, // indirect function table slots starting at index 1 (0 is null)
    pub(package) slot_of: Map<u32, u32>, // output function index -> indirect table slot
    pub(package) dead_slot_of: Map<u64, u32>, // sentinel table slots for dead-code references
    pub(package) live_ty: Vector<bool>, // signatures reachable by a live `call_indirect`
    pub(package) has_indirect: bool,
    pub(package) need_ctor: bool,
    pub(package) need_tls_init: bool,
    pub(package) shared_memory: bool,
    pub(package) ctors: Vector<u32>, // sorted output function indices invoked by `__wasm_call_ctors`
    pub(package) inits: Vector<(u32, u32)>, // `(priority, sym_idx)` from Linking.md init-func subsections
    pub(package) ctor_fn: u32, // output index of synthesized `__wasm_call_ctors`, or `lu::NONE`
    pub(package) ctor_ty: u32, // `() -> ()` type index for `__wasm_call_ctors`, or `lu::NONE`
    pub(package) tls_init_fn: u32, // output index of synthesized `__wasm_init_tls`, or `lu::NONE`
    pub(package) tls_init_ty: u32, // `(i32) -> ()` type index for `__wasm_init_tls`, or `lu::NONE`
    pub(package) mem_init_fn: u32, // output index of synthesized `__wasm_init_memory`, or `lu::NONE`
    pub(package) mem_init_ty: u32, // `() -> ()` type index for `__wasm_init_memory`, or `lu::NONE`
    pub(package) init_flag_addr: u32, // atomic once-guard word for `__wasm_init_memory`
    pub(package) tls_size: u32, // total TLS block size in bytes (aligned to `tls_align`)
    pub(package) tls_align: u32, // required TLS block alignment in bytes
    pub(package) main_tls_addr: u32, // linear-memory address of main thread TLS block
    pub(package) sp: u32, // initial `__stack_pointer` global value
    pub(package) heap_base: u32, // `__heap_base` address (determines initial linear memory pages)
    pub(package) data_end: u32,
    pub(package) data_lo: u32, // lowest linear-memory address covered by active data segments
    pub(package) err: String,
}

/// Link relocatable Wasm objects and archives described by `o` into `o.out`.
/// Returns false with the failure reason in `err`.
pub(package) fn link(o: &Opts, err: &mut String) bool {
    let mut l = L {
        st: lu::SymTab::<GSym>::new(),
        shared_memory: o.shared_memory,
        ctor_fn: lu::NONE,
        ctor_ty: lu::NONE,
        tls_init_fn: lu::NONE,
        tls_init_ty: lu::NONE,
        mem_init_fn: lu::NONE,
        mem_init_ty: lu::NONE,
        tls_align: 1,
    };
    let _ = l.st.names.intern("");
    let ok = run(&mut l, o);
    if !ok {
        err.push_string(&l.err);
    }
    return ok;
}

fn run(l: &mut L, o: &Opts) bool {
    let mut ars = ar::Archives::new();
    let mut inputs = lu::Inputs::new();
    if !ar::load_inputs(l, &mut ars, nat::OBJ_WASM, &o.objs, o.mem, &mut inputs, parse_object) {
        return false;
    }
    for i in 0..o.libs.len() {
        if !ars.add(nat::OBJ_WASM, &o.libs[i], &mut l.err) {
            return false;
        }
    }
    if !enter(l, 0) || !ar::take_members(l, &mut ars, &mut inputs) {
        return false;
    }
    mark_synth(l);
    let reactor = o.shared || o.no_entry;
    if o.gc || reactor {
        collect(l, o, &inputs, o.fold);
    } else {
        init_all_live(l, &inputs);
    }
    if !resolve(l, o, &inputs) {
        return false;
    }
    prune_imports(l, o, &inputs);
    assign_functions(l, o, &inputs);
    populate_table(l, &inputs);
    layout_memory(l, o);
    let mut m = Vector::<u8>::new();
    if !write_module(l, o, &inputs, &mut m) {
        return false;
    }
    inputs.clear_free();
    ars.clear_free();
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

    fn enter_member(self: &mut Self, name: str, file_idx: u32, inputs: &lu::Inputs) bool {
        let f0 = self.files.len();
        return parse_object(self, name, file_idx, inputs) && enter(self, f0);
    }

    fn err_mut(self: &mut Self) &mut String {
        return &mut self.err;
    }
}

const fn rd_name<'a>(b: Slice<'a, u8>, p: &mut usize) str<'a> {
    let n = lu::read_uleb(b, p) as usize;
    // Safety: validated Wasm object strings satisfy `*p + n <= b.len()` and are valid UTF-8.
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

// Decode one relocatable Wasm object at `file_idx` in `inputs`, deduplicating its type section,
// indexing its imports, code bodies, active data segments, and Linking.md v2 symbol/init subsections.
fn parse_object(l: &mut L, path: str, file_idx: u32, inputs: &lu::Inputs) bool {
    let b = inputs.slice(file_idx as usize);
    let end = b.len();
    if end < 8 || lu::r32(b, 0) != 0x6D736100 || lu::r32(b, 4) != 1 {
        l.err.format_into("'{}' is not a wasm object", path);
        return false;
    }
    l.paths.push(String::from_str(path));
    let fi = l.files.len() as u32;
    assert(fi == file_idx, "wasm: input index mismatch");
    let mut f = IFile {
        path: fi,
        sym0: l.syms.len() as u32,
        nsym: 0,
        type0: l.ftypes.len() as u32,
        imp0: l.fimps.len() as u32,
        nimp: 0,
        fn0: l.funcs.len() as u32,
        nfn: 0,
        seg0: l.segs.len() as u32,
        nseg: 0,
        sec0: l.secs.len() as u32,
        nsec: 0,
        gimp0: l.gimps.len() as u32,
        timp0: l.timps.len() as u32,
    };
    let mut p: usize = 8;
    let mut linking: usize = 0;
    let mut linking_end: usize = 0;
    // Scan standard Wasm sections (1=type, 2=import, 3=func, 10=code, 11=data) and record the `linking` custom section.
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
        l.secs.push(ISec { file: fi, id: id, name: name, at: q, len: p + len - q, out: 0 });
        f.nsec += 1;
        if id == 1 {
            let n = lu::read_uleb(b, &mut q);
            for _ in 0..n {
                q += 1;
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
                        file: fi,
                        ty: l.ftypes[(f.type0 + ty) as usize],
                        at: 0,
                        len: 0,
                        index: lu::NONE,
                        out: 0,
                        live: true,
                        fold: lu::NONE,
                    },
                );
                f.nfn += 1;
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
                q += 1;
                let _ = sleb(b, &mut q);
                q += 1;
                let sz = lu::read_uleb(b, &mut q) as usize;
                l.segs.push(ISeg { file: fi, name: 0, align: 0, at: q, len: sz, addr: 0, live: true, tls: false });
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
    let mut q = linking;
    if lu::read_uleb(b, &mut q) != 2 {
        l.err.format_into("'{}': a linking section of another version", path);
        return false;
    }
    // Parse Linking.md v2 subsections: symbol table (8), segment metadata (5), and init functions (6).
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
                let mut y = ISym { kind: kind, flags: flags, name: 0, index: 0, off: 0, file: fi };
                if kind == K_DATA {
                    y.name = l.st.names.intern(rd_name(b, &mut q));
                    if (flags & F_UNDEFINED) == 0 {
                        y.index = lu::read_uleb(b, &mut q) as u32;
                        y.off = lu::read_uleb(b, &mut q) as u32;
                        let _ = lu::read_uleb(b, &mut q);
                    }
                } else if kind == K_SECTION {
                    y.index = lu::read_uleb(b, &mut q) as u32;
                } else {
                    y.index = lu::read_uleb(b, &mut q) as u32;
                    if (flags & F_UNDEFINED) == 0 || (flags & F_EXPLICIT_NAME) != 0 {
                        y.name = l.st.names.intern(rd_name(b, &mut q));
                    } else if kind == K_FUNC {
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
                let fl = lu::read_uleb(b, &mut q) as u32;
                let sg = l.segs.index_mut((f.seg0 + k) as usize);
                sg.name = nmv;
                sg.align = al;
                let sn = l.st.spell(nmv);
                sg.tls = (fl & SEG_TLS) != 0 || sn.starts_with(".tdata") || sn.starts_with(".tbss");
            }
        } else if sub == 6 {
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

const fn gof(l: &L, k: u32) u32 {
    let y = l.syms[k as usize];
    if (y.flags & F_LOCAL) != 0 || y.kind == K_SECTION {
        return lu::NONE;
    }
    return l.st.of(y.name);
}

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

fn mark_synth(l: &mut L) {
    for g in 0..l.st.gs.len() {
        let gy = l.st.gs[g];
        if gy.kind != lu::G_UNDEF {
            continue;
        }
        let s = l.st.spell(gy.name);
        if s == "__heap_base" || s == "__data_end" || s == "__wasm_call_ctors" || s == "__stack_pointer" || s == "__indirect_function_table" || s == "__dso_handle" || s == "__tls_base" || s == "__tls_size" || s == "__tls_align" || s == "__wasm_init_tls" {
            l.st.gs.index_mut(g).kind = lu::G_SYNTH;
        }
    }
}

fn init_all_live(l: &mut L, inputs: &lu::Inputs) {
    l.live_ty.truncate(0);
    for _ in 0..l.types.len() {
        l.live_ty.push(true);
    }
    l.has_indirect = false;
    for fi in 0..l.files.len() {
        let f = l.files[fi];
        let b = inputs.slice(fi);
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

fn resolve(l: &mut L, o: &Opts, inputs: &lu::Inputs) bool {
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
        let b = inputs.slice(fi);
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
                    l.funcs[func_at(l, fi as u32, src)].live
                } else {
                    l.segs[seg_of(l, fi as u32, src)].live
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

fn prune_imports(l: &mut L, o: &Opts, inputs: &lu::Inputs) {
    let mut imp_live = Vector::<bool>::new();
    imp_live.resize_default(l.oimps.len());
    l.need_ctor = false;
    l.need_tls_init = false;
    let ctor_ty_idx = find_void_type(l);
    for fi in 0..l.files.len() {
        let f = l.files[fi];
        let b = inputs.slice(fi);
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
                    l.funcs[func_at(l, fi as u32, src)].live
                } else {
                    let sg = seg_of(l, fi as u32, src);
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
                } else if gy.kind == lu::G_SYNTH && l.st.spell(gy.name) == "__wasm_init_tls" {
                    l.need_tls_init = true;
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

fn assign_functions(l: &mut L, o: &Opts, inputs: &lu::Inputs) {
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
            let b = inputs.slice(fi);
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
                    let caller = func_at(l, fi as u32, ts.at + off);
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
    for fi in 0..l.files.len() {
        let f = l.files[fi];
        let b = inputs.slice(fi);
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
        nx += 1;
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
    if l.need_tls_init || o.shared_memory {
        l.tls_init_fn = nx;
        nx += 1;
        l.tls_init_ty = type_index(l, [1u8, w::I32, 0]);
        while l.live_ty.len() < l.types.len() {
            l.live_ty.push(false);
        }
        for g in 0..l.st.gs.len() {
            let gy = l.st.gs[g];
            if gy.kind == lu::G_SYNTH && l.st.spell(gy.name) == "__wasm_init_tls" {
                l.st.gs.index_mut(g).index = l.tls_init_fn;
            }
        }
    } else {
        l.tls_init_fn = lu::NONE;
        l.tls_init_ty = lu::NONE;
    }
    if o.shared_memory {
        l.mem_init_fn = nx;
        nx += 1;
        l.mem_init_ty = type_index(l, [0u8, 0]);
        while l.live_ty.len() < l.types.len() {
            l.live_ty.push(false);
        }
    } else {
        l.mem_init_fn = lu::NONE;
        l.mem_init_ty = lu::NONE;
    }
}

const fn seg_at(l: &L, f: IFile, at: usize) u32 {
    for s in f.seg0..f.seg0 + f.nseg {
        let sg = l.segs[s as usize];
        if at >= sg.at && at < sg.at + sg.len {
            return s;
        }
    }
    return lu::NONE;
}

const fn func_index(l: &L, k: u32) u32 {
    let g = gof(l, k);
    if g != lu::NONE {
        return l.st.gs[g as usize].index;
    }
    let y = l.syms[k as usize];
    let f = l.files[y.file as usize];
    return l.funcs[(f.fn0 + y.index - f.nimp) as usize].index;
}

const fn sym_type(l: &L, k: u32) u32 {
    let y = l.syms[k as usize];
    let f = l.files[y.file as usize];
    if y.index < f.nimp {
        return l.fimps[(f.imp0 + y.index) as usize].ty;
    }
    return l.funcs[(f.fn0 + y.index - f.nimp) as usize].ty;
}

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
    let sn = l.st.spell(gy.name);
    if sn == "__wasm_call_ctors" && l.ctor_ty != lu::NONE {
        return l.ctor_ty;
    }
    if sn == "__wasm_init_tls" && l.tls_init_ty != lu::NONE {
        return l.tls_init_ty;
    }
    return sym_type(l, k);
}

// Perform reachability GC over functions and data segments with signature-gated `call_indirect`
// pruning: table-referenced functions remain dormant until a live `call_indirect` uses their type
// index. When `fold` is true, also records address-taken functions and runs safe ICF.
fn collect(l: &mut L, o: &Opts, inputs: &lu::Inputs, fold: bool) {
    let nf = l.funcs.len() as u32;
    let n = nf as usize + l.segs.len();
    let reactor = o.shared || o.no_entry;
    l.live_ty.truncate(0);
    l.live_ty.resize_default(l.types.len());
    l.has_indirect = false;
    // Collect direct edges, indirect-table edges, and `call_indirect` type uses from all `reloc.*` sections.
    let mut edges = Vector::<u64>::new();
    let mut tab_edges = Vector::<u64>::new();
    let mut ci_types = Vector::<u64>::new();
    let mut uses_table = Vector::<bool>::new();
    uses_table.resize_default(nf as usize);
    let mut gc = lu::Gc::new(n, ast::pick(fold, nf as usize, 0usize));
    let mut crel = Vector::<WRel>::new();
    let mut csorted = true;
    for fi in 0..l.files.len() {
        let f = l.files[fi];
        let b = inputs.slice(fi);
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
                    if crel.len() != 0 && wrel_before(
                        WRel { src: src, file: fi as u32, k: 0, ty: 0, addend: 0 },
                        crel[crel.len() - 1].file,
                        crel[crel.len() - 1].src,
                    ) {
                        csorted = false;
                    }
                    crel.push(WRel { src: src, file: fi as u32, k: k, ty: ty, addend: addend });
                }
                if ts.id == 10 && ty == w::R_TYPE_INDEX_LEB {
                    if src > ts.at && (b[src - 1] == w::CALL_INDIRECT || b[src - 1] == w::RETURN_CALL_INDIRECT) {
                        let caller = func_at(l, fi as u32, src) as u32;
                        let oty = l.ftypes[(f.type0 + k) as usize];
                        ci_types.push(caller as u64 << 32 | oty as u64);
                    }
                    continue;
                }
                if ts.id == 10 && ty == w::R_TABLE_NUMBER_LEB {
                    uses_table[func_at(l, fi as u32, src)] = true;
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
                    func_at(l, fi as u32, src) as u32
                } else {
                    let sg = seg_of(l, fi as u32, src);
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
    // Seed GC roots from `_start` / exported symbols / `F_NO_STRIP` definitions and init-array entries.
    if !reactor {
        let sg = l.st.find("_start");
        if sg != lu::NONE && l.st.gs[sg as usize].kind == lu::G_DEF {
            gc.root(item_of(l, l.st.gs[sg as usize].sym));
        }
        if o.shared_memory {
            let ts = l.st.find("wasi_thread_start");
            if ts != lu::NONE && l.st.gs[ts as usize].kind == lu::G_DEF {
                gc.root(item_of(l, l.st.gs[ts as usize].sym));
            }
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
    // Worklist BFS: release pending table-referenced functions as soon as their signature becomes live.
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
        if !csorted {
            sort_wrels(&mut crel);
        }
        fold_code(l, inputs, &gc.taken, &crel);
    }
}

// Flattened code-section relocation entry sorted by `(file, src)` for streaming ICF and emission.
struct WRel {
    src: usize,
    file: u32,
    k: u32, // object-local symbol or type index
    ty: u8, // Wasm relocation kind (`w::R_*`)
    addend: i64,
}

extend WRel as Copy {}

const fn wrel_before(r: WRel, file: u32, src: usize) bool {
    return r.file < file || r.file == file && r.src < src;
}

fn sort_wrels(crel: &mut Vector<WRel>) {
    crel.sort_by(
        |a: &WRel, b: &WRel| if a.file != b.file {
            a.file.cmp(&b.file)
        } else {
            a.src.cmp(&b.src)
        },
    );
}

// `lu::FoldHost` adapter exposing per-function Wasm relocations to the generic safe-ICF partitioner.
struct WasmFold<'a> {
    l: &'a mut L,
    relocs: &'a Vector<WRel>,
    cur: usize, // monotonic cursor over `relocs` sorted by `(file, src)`
}

extend<'a> WasmFold<'a> as lu::FoldHost {
    fn fold_rels(self: &mut Self, _inputs: &lu::Inputs, s: u32, ci: &Vector<u32>, rs: &mut Vector<lu::FoldRel>) {
        let nf = self.l.funcs.len();
        let fx = self.l.funcs[s as usize];
        while self.cur < self.relocs.len() && wrel_before(self.relocs[self.cur], fx.file, fx.at) {
            self.cur += 1;
        }
        while self.cur < self.relocs.len() && self.relocs[self.cur].file == fx.file && self.relocs[self.cur].src < fx.at + fx.len {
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

fn fold_code(l: &mut L, inputs: &lu::Inputs, taken: &Vector<u8>, relocs: &Vector<WRel>) {
    let nf = l.funcs.len();
    let mut at = Vector::<usize>::new();
    at.resize_default(nf);
    let mut nb = Vector::<u8>::new();
    let mut all = Vector::<lu::FoldPart>::new();
    for i in 0..nf {
        let fx = l.funcs[i];
        if fx.live && taken[i] == 0 && fx.len != 0 {
            at[i] = nb.len() + 1;
            all.push(lu::FoldPart { at: nb.len(), len: fx.len, key: fx.ty, hash: 0, r0: i as u32, rn: 0 });
            nb.extend_from_slice(inputs.slice(fx.file as usize)[fx.at..fx.at + fx.len]);
        }
    }
    if all.len() < 2 {
        return;
    }
    for r in relocs.iter() {
        let i = func_at(l, r.file, r.src);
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

const fn seg_rank(n: str) u32 {
    if n.starts_with(".rodata") {
        return 0;
    }
    return ast::pick(n.starts_with(".bss"), 2, 1);
}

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
            if sg.addr == lu::NONE || o.shared_memory && sg.tls || seg_rank(l.st.spell(sg.name)) != rank {
                continue;
            }
            let al = 1u32 << sg.align;
            at = at + al - 1 & ~(al - 1);
            l.segs.index_mut(s).addr = at;
            at += sg.len as u32;
        }
    }
    l.data_end = at;
    l.tls_size = 0;
    l.tls_align = 1;
    l.init_flag_addr = 0;
    l.main_tls_addr = 0;
    if o.shared_memory {
        let mut tls_at: u32 = 0;
        let mut tls_al: u32 = 1;
        for pass in 0..2u32 {
            for s in 0..l.segs.len() {
                let sg = l.segs[s];
                if sg.addr == lu::NONE || !sg.tls {
                    continue;
                }
                let is_tbss = l.st.spell(sg.name).starts_with(".tbss");
                if pass == 0 && is_tbss || pass == 1 && !is_tbss {
                    continue;
                }
                let al = 1u32 << sg.align;
                if al > tls_al {
                    tls_al = al;
                }
                tls_at = tls_at + al - 1 & ~(al - 1);
                l.segs.index_mut(s).addr = tls_at;
                tls_at += sg.len as u32;
            }
        }
        l.tls_align = tls_al;
        l.tls_size = tls_at + tls_al - 1 & ~(tls_al - 1);
        at = at + 3 & ~3u32;
        l.init_flag_addr = at;
        at += 4;
        let ma = ast::pick(l.tls_align < 16, 16u32, l.tls_align);
        at = at + ma - 1 & ~(ma - 1);
        l.main_tls_addr = at;
        at += l.tls_size;
    }
    if !o.stack_first {
        at = (at + 15 & ~15u32) + stack;
        l.sp = at;
    }
    l.heap_base = at + 15 & ~15u32;
}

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
            if s == "__data_end" {
                return l.data_end;
            }
            if s == "__tls_size" {
                return l.tls_size;
            }
            return ast::pick(s == "__tls_align", l.tls_align, 0);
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

fn populate_table(l: &mut L, inputs: &lu::Inputs) {
    for fi in 0..l.files.len() {
        let f = l.files[fi];
        let b = inputs.slice(fi);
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
                    l.funcs[func_at(l, fi as u32, src)].live
                } else {
                    let sg = seg_of(l, fi as u32, src);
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

const fn sym_key(l: &L, k: u32) u64 {
    let g = gof(l, k);
    if g != lu::NONE {
        return g;
    }
    return 1u64 << 32 | k as u64;
}

// Assign a unique non-zero out-of-table sentinel index for a function pointer whose signature is
// never invoked by `call_indirect`, preserving pointer inequality without inflating the table.
fn dead_slot(l: &mut L, key: u64) u32 {
    let s = l.dead_slot_of.get(&key);
    if s.is_some() {
        return *s.unwrap();
    }
    let n = l.table.len() as u32 + 1 + l.dead_slot_of.len() as u32;
    let _ = l.dead_slot_of.insert(key, n);
    return n;
}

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

const P_CODE: u8 = 0;
const P_DATA: u8 = 1;
const P_DEBUG: u8 = 2;
const P_TLS_DATA: u8 = 3;

const fn rel_pos(l: &L, mode: u8, base: usize, file: u32, tsat: usize, src: usize) usize {
    if mode == P_CODE {
        return code_pos(l, file, src);
    }
    if mode == P_DATA {
        return data_pos(l, file, src);
    }
    if mode == P_TLS_DATA {
        return tls_data_pos(l, file, src);
    }
    return base + (src - tsat);
}

fn apply_rels(l: &mut L, file: u32, f: IFile, b: []u8, sc: ISec, out: &mut Vector<u8>, mode: u8, base: usize) bool {
    let mut q = sc.at;
    let target = lu::read_uleb(b, &mut q) as u32;
    let tsec = l.secs[(f.sec0 + target) as usize];
    let n = lu::read_uleb(b, &mut q);
    for _ in 0..n {
        let (ty, off, k, addend) = rd_rel(b, &mut q);
        let src = tsec.at + off;
        let p = rel_pos(l, mode, base, file, tsec.at, src);
        if p == usize::MAX {
            continue;
        }
        if mode == P_DEBUG && dropped(l, f.sym0 + k) {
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
                l.err.format_into("'{}': function '{}' is declared with another type than its definition", path, sname);
                return false;
            }
            w::patch_uleb5(out, p, fx);
        } else if ty == w::R_TYPE_INDEX_LEB {
            w::patch_uleb5(out, p, l.ftypes[(f.type0 + k) as usize]);
        } else if ty == w::R_GLOBAL_INDEX_LEB || ty == w::R_GLOBAL_INDEX_I32 {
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
        } else if ty == w::R_MEMORY_ADDR_LEB || ty == w::R_MEMORY_ADDR_SLEB || ty == w::R_MEMORY_ADDR_I32 || ty == w::R_MEMORY_ADDR_TLS_SLEB {
            let a = (data_addr(l, f.sym0 + k) as i64 + addend) as u32;
            if ty == w::R_MEMORY_ADDR_LEB {
                w::patch_uleb5(out, p, a);
            } else if ty == w::R_MEMORY_ADDR_SLEB || ty == w::R_MEMORY_ADDR_TLS_SLEB {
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

const fn code_pos(l: &L, file: u32, src: usize) usize {
    let fx = l.funcs[func_at(l, file, src)];
    if !fx.live {
        return usize::MAX;
    }
    return fx.out as usize + (src - fx.at);
}

const fn func_at(l: &L, file: u32, src: usize) usize {
    let f = l.files[file as usize];
    return lu::bsearch(f.fn0 as usize, (f.fn0 + f.nfn) as usize, |m: usize| l.funcs[m].at + l.funcs[m].len <= src);
}

const fn data_pos(l: &L, file: u32, src: usize) usize {
    let sg = l.segs[seg_of(l, file, src)];
    if sg.addr == lu::NONE || l.shared_memory && sg.tls {
        return usize::MAX;
    }
    return (sg.addr - l.data_lo) as usize + (src - sg.at);
}

const fn tls_data_pos(l: &L, file: u32, src: usize) usize {
    let sg = l.segs[seg_of(l, file, src)];
    if sg.addr == lu::NONE || !sg.tls {
        return usize::MAX;
    }
    return sg.addr as usize + (src - sg.at);
}

const fn seg_of(l: &L, file: u32, src: usize) usize {
    let f = l.files[file as usize];
    return lu::bsearch(f.seg0 as usize, (f.seg0 + f.nseg) as usize, |m: usize| l.segs[m].at + l.segs[m].len <= src);
}

fn emit_sec(m: &mut Vector<u8>, id: u8, s: &mut Vector<u8>) {
    w::section(m, id, s);
    s.truncate(0);
}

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
    if ty == w::R_MEMORY_ADDR_LEB || ty == w::R_MEMORY_ADDR_SLEB || ty == w::R_MEMORY_ADDR_I32 || ty == w::R_MEMORY_ADDR_TLS_SLEB {
        let a = (data_addr(l, f.sym0 + k) as i64 + r.addend) as u32;
        if ty == w::R_MEMORY_ADDR_LEB {
            ob::uleb(out, a);
            return 5;
        }
        if ty == w::R_MEMORY_ADDR_SLEB || ty == w::R_MEMORY_ADDR_TLS_SLEB {
            ob::sleb(out, a as i32);
            return 5;
        }
        lu::w32s(out, [a]);
        return 4;
    }
    l.err.format_into("'{}': wasm relocation type {} is not supported", l.paths[f.path as usize].as_str(), ty);
    return -1;
}

// Serialize the linked Wasm32 module into `m`: relocate and optionally LEB-shrink/peephole code
// bodies, build the active data image and retained DWARF sections, determine command/reactor exports,
// and emit standard sections 1..11 plus optional `name` and debug custom sections.
fn write_module(l: &mut L, o: &Opts, inputs: &lu::Inputs, m: &mut Vector<u8>) bool {
    // Only unpad 5-byte LEB128 relocations when no DWARF debug sections are retained (DWARF offsets
    // expect verbatim input body layout).
    let shrink_code = !has_debug_secs(l, o);
    let nlive = l.func_order.len() as u64;
    let nfuncs = nlive + ast::pick(l.need_ctor, 1u64, 0u64) + ast::pick(l.tls_init_fn != lu::NONE, 1u64, 0u64) + ast::pick(
        l.mem_init_fn != lu::NONE,
        1u64,
        0u64,
    );
    let mut code = Vector::<u8>::new();
    ob::uleb(&mut code, nfuncs);
    // Emit code bodies: stream-rewrite padded LEB128 relocations and peephole when DWARF is absent.
    if shrink_code {
        let mut crel = Vector::<WRel>::new();
        let mut sorted = true;
        for fi in 0..l.files.len() {
            let f = l.files[fi];
            let b = inputs.slice(fi);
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
                    if crel.len() != 0 && wrel_before(
                        WRel { src: src, file: fi as u32, k: 0, ty: 0, addend: 0 },
                        crel[crel.len() - 1].file,
                        crel[crel.len() - 1].src,
                    ) {
                        sorted = false;
                    }
                    crel.push(WRel { src: src, file: fi as u32, k: k, ty: ty, addend: addend });
                }
            }
        }
        if !sorted {
            sort_wrels(&mut crel);
        }
        let nf = l.funcs.len();
        let mut rstart = Vector::<u32>::new();
        let mut rend = Vector::<u32>::new();
        rstart.resize_default(nf);
        rend.resize_default(nf);
        let mut ci: usize = 0;
        for fi in 0..nf {
            let fx = l.funcs[fi];
            while ci < crel.len() && wrel_before(crel[ci], fx.file, fx.at) {
                ci += 1;
            }
            rstart[fi] = ci as u32;
            while ci < crel.len() && crel[ci].file == fx.file && crel[ci].src < fx.at + fx.len {
                ci += 1;
            }
            rend[fi] = ci as u32;
        }
        let mut tmp = Vector::<u8>::new();
        for q in 0..l.func_order.len() {
            let fi = l.func_order[q] as usize;
            let fx = l.funcs[fi];
            let b = inputs.slice(fx.file as usize);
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
            code.extend_from_slice(inputs.slice(fx.file as usize)[fx.at..fx.at + fx.len]);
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
    // Materialize linear-memory data segments, TLS template image, and retained `.debug_*` sections, then apply relocations.
    let mut mem = Vector::<u8>::new();
    mem.resize_default((l.data_end - l.data_lo) as usize);
    let mut tls_mem = Vector::<u8>::new();
    if o.shared_memory && l.tls_size != 0 {
        tls_mem.resize_default(l.tls_size as usize);
    }
    for s in 0..l.segs.len() {
        let sg = l.segs[s];
        if sg.addr == lu::NONE {
            continue;
        }
        let sb = inputs.slice(sg.file as usize);
        if o.shared_memory && sg.tls {
            let at = sg.addr as usize;
            tls_mem[at..at + sg.len].copy_from_slice(sb[sg.at..sg.at + sg.len]);
        } else {
            let at = (sg.addr - l.data_lo) as usize;
            mem[at..at + sg.len].copy_from_slice(sb[sg.at..sg.at + sg.len]);
        }
    }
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
            dbg.index_mut(d as usize).extend_from_slice(inputs.slice(sc.file as usize)[sc.at..sc.at + sc.len]);
        }
    }
    for fi in 0..l.files.len() {
        let f = l.files[fi];
        let b = inputs.slice(fi);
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
                    ok = apply_rels(l, fi as u32, f, b, sc, &mut code, P_CODE, 0);
                }
            } else if ts.id == 11 {
                ok = apply_rels(l, fi as u32, f, b, sc, &mut mem, P_DATA, 0);
                if ok && o.shared_memory && l.tls_size != 0 {
                    ok = apply_rels(l, fi as u32, f, b, sc, &mut tls_mem, P_TLS_DATA, 0);
                }
            } else {
                for i in 0..dnames.len() {
                    if dnames[i] == ts.name {
                        ok = apply_rels(l, fi as u32, f, b, sc, dbg.index_mut(i), P_DEBUG, ts.out as usize);
                    }
                }
            }
            if !ok {
                return false;
            }
        }
    }
    // Split linear memory into non-zero data runs, skipping zero stretches >= 32 bytes (or >= 128 bytes
    // under shared memory so fewer passive `memory.init` + `data.drop` pairs execute on worker startup).
    let gap_lim: usize = ast::pick(o.shared_memory, 128usize, 32usize);
    let mut runs = Vector::<(u32, u32)>::new();
    let mut i: usize = 0;
    let n = mem.len();
    while i < n {
        while i < n && mem[i] == 0 {
            i += 1;
        }
        if i == n {
            break;
        }
        let st = i;
        let mut z: usize = 0;
        while i < n && z < gap_lim {
            z = ast::pick(mem[i] == 0, z + 1, 0);
            i += 1;
        }
        runs.push((st as u32, (i - z) as u32));
    }
    let mut tls_init_len: u32 = 0;
    if o.shared_memory && tls_mem.len() != 0 {
        let mut te = tls_mem.len();
        while te > 0 && tls_mem[te - 1] == 0 {
            te -= 1;
        }
        tls_init_len = te as u32;
    }
    let tls_seg_idx = runs.len() as u32;
    let n_data_segs = runs.len() + ast::pick(tls_init_len != 0, 1usize, 0usize);
    if l.tls_init_fn != lu::NONE {
        let mut tb = Vector::<u8>::new();
        tb.push(0); // 0 local decls
        if o.shared_memory {
            tb.extend_from_slice([w::LOCAL_GET, 0, w::GLOBAL_SET, 1]);
        }
        if tls_init_len != 0 {
            tb.extend_from_slice([w::LOCAL_GET, 0, w::I32_CONST, 0, w::I32_CONST]);
            ob::sleb(&mut tb, tls_init_len as i32);
            tb.extend_from_slice([0xFCu8, 8]);
            ob::uleb(&mut tb, tls_seg_idx);
            tb.push(0);
        }
        if l.tls_size > tls_init_len {
            tb.extend_from_slice([w::LOCAL_GET, 0]);
            if tls_init_len != 0 {
                tb.push(w::I32_CONST);
                ob::sleb(&mut tb, tls_init_len as i32);
                tb.push(w::I32_ADD);
            }
            tb.extend_from_slice([w::I32_CONST, 0, w::I32_CONST]);
            ob::sleb(&mut tb, (l.tls_size - tls_init_len) as i32);
            tb.extend_from_slice([0xFCu8, 11, 0]);
        }
        tb.push(w::END);
        ob::uleb(&mut code, tb.len() as u64);
        code.extend_from_slice(&tb);
    }
    if l.mem_init_fn != lu::NONE {
        let mut mb = Vector::<u8>::new();
        mb.push(0); // 0 local decls
        mb.extend_from_slice([w::BLOCK, 0x40, w::BLOCK, 0x40, w::BLOCK, 0x40]);
        mb.push(w::I32_CONST);
        ob::sleb(&mut mb, l.init_flag_addr as i32);
        mb.extend_from_slice([w::I32_CONST, 0, w::I32_CONST, 1, w::ATOMIC, w::I32_ATOMIC_RMW_CMPXCHG as u8, 2, 0]);
        mb.extend_from_slice([w::BR_TABLE, 2, 0, 1, 2]);
        mb.push(w::END); // $init
        for r in 0..runs.len() {
            let (a, e) = runs[r];
            mb.push(w::I32_CONST);
            ob::sleb(&mut mb, (l.data_lo + a) as i32);
            mb.extend_from_slice([w::I32_CONST, 0, w::I32_CONST]);
            ob::sleb(&mut mb, (e - a) as i32);
            mb.extend_from_slice([0xFCu8, 8]);
            ob::uleb(&mut mb, r as u64);
            mb.push(0);
        }
        if l.tls_init_fn != lu::NONE {
            mb.push(w::I32_CONST);
            ob::sleb(&mut mb, l.main_tls_addr as i32);
            mb.push(w::CALL);
            ob::uleb(&mut mb, l.tls_init_fn);
        }
        mb.push(w::I32_CONST);
        ob::sleb(&mut mb, l.init_flag_addr as i32);
        mb.extend_from_slice([w::I32_CONST, 2, w::ATOMIC, w::I32_ATOMIC_STORE as u8, 2, 0]);
        mb.push(w::I32_CONST);
        ob::sleb(&mut mb, l.init_flag_addr as i32);
        mb.extend_from_slice([w::I32_CONST, 0x7F, w::ATOMIC, w::MEMORY_ATOMIC_NOTIFY as u8, 2, 0, w::DROP]);
        mb.extend_from_slice([w::BR, 1]);
        mb.push(w::END); // $wait
        mb.extend_from_slice([w::LOOP, w::BLOCK_EMPTY]);
        mb.push(w::I32_CONST);
        ob::sleb(&mut mb, l.init_flag_addr as i32);
        mb.extend_from_slice(
            [w::I32_CONST, 1, w::I64_CONST, 0x7F, w::ATOMIC, w::MEMORY_ATOMIC_WAIT32 as u8, 2, 0, w::DROP],
        );
        mb.push(w::I32_CONST);
        ob::sleb(&mut mb, l.init_flag_addr as i32);
        mb.extend_from_slice([w::ATOMIC, w::I32_ATOMIC_LOAD as u8, 2, 0, w::I32_CONST, 1, w::I32_EQ, w::BR_IF, 0]);
        mb.push(w::END); // $wait_loop
        mb.push(w::END); // $done
        for r in 0..runs.len() {
            mb.extend_from_slice([0xFCu8, 9]);
            ob::uleb(&mut mb, r as u64);
        }
        mb.push(w::END);
        ob::uleb(&mut code, mb.len() as u64);
        code.extend_from_slice(&mb);
    }
    // Gather sorted function exports for command (`_start`) or reactor (`_initialize`) mode.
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
            let thread_start = o.shared_memory && nm == "wasi_thread_start" && gy.kind == lu::G_DEF && l.syms[gy.sym as usize].kind == K_FUNC;
            if listed || exported_fn || thread_start {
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
    // Write Wasm binary header and standard sections 1..12 in required spec order.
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
    let init_pages = (l.heap_base as u64 + 65535) / 65536;
    let raw_max = ast::pick(o.max_memory != 0, (o.max_memory + 65535) / 65536, 32768u64);
    let max_pages = ast::pick(raw_max < init_pages, init_pages, raw_max);
    let nimp = l.oimps.len() as u64 + ast::pick(o.import_memory, 1u64, 0u64);
    if nimp != 0 {
        ob::uleb(&mut s, nimp);
        if o.import_memory {
            w::name(&mut s, "env");
            w::name(&mut s, "memory");
            s.push(2);
            if o.shared_memory {
                s.push(3);
                ob::uleb(&mut s, init_pages);
                ob::uleb(&mut s, max_pages);
            } else if o.max_memory != 0 {
                s.push(1);
                ob::uleb(&mut s, init_pages);
                ob::uleb(&mut s, max_pages);
            } else {
                s.push(0);
                ob::uleb(&mut s, init_pages);
            }
        }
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
        if l.tls_init_fn != lu::NONE {
            ob::uleb(&mut s, l.tls_init_ty);
        }
        if l.mem_init_fn != lu::NONE {
            ob::uleb(&mut s, l.mem_init_ty);
        }
        emit_sec(m, 3, &mut s);
    }
    if l.table.len() != 0 || l.has_indirect {
        let nslots = l.table.len() as u64 + 1;
        s.extend_from_slice([1u8, w::FUNCREF, 1]);
        ob::uleb(&mut s, nslots);
        ob::uleb(&mut s, nslots);
        emit_sec(m, 4, &mut s);
    }
    if !o.import_memory {
        if o.shared_memory {
            s.extend_from_slice([1u8, 3]);
            ob::uleb(&mut s, init_pages);
            ob::uleb(&mut s, max_pages);
        } else if o.max_memory != 0 {
            s.extend_from_slice([1u8, 1]);
            ob::uleb(&mut s, init_pages);
            ob::uleb(&mut s, max_pages);
        } else {
            s.extend_from_slice([1u8, 0]);
            ob::uleb(&mut s, init_pages);
        }
        emit_sec(m, 5, &mut s);
    }
    let tls = o.shared_memory || l.st.find("__tls_base") != lu::NONE;
    s.extend_from_slice([ast::pick(tls, 2u8, 1u8), w::I32, 1, w::I32_CONST]);
    ob::sleb(&mut s, l.sp);
    s.push(w::END);
    if tls {
        let mut at: u32 = l.main_tls_addr;
        if !o.shared_memory {
            at = 0;
            for i in 0..l.segs.len() {
                let sg = l.segs[i];
                if sg.addr != lu::NONE && l.st.spell(sg.name).starts_with(".tdata") && (at == 0 || sg.addr < at) {
                    at = sg.addr;
                }
            }
        }
        s.extend_from_slice([w::I32, ast::pick(o.shared_memory, 1u8, 0u8), w::I32_CONST]);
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
    if l.mem_init_fn != lu::NONE {
        ob::uleb(&mut s, l.mem_init_fn);
        emit_sec(m, 8, &mut s);
    }
    if l.table.len() != 0 {
        s.extend_from_slice([1u8, 0, w::I32_CONST, 1, w::END]);
        ob::uleb(&mut s, l.table.len() as u64);
        for i in 0..l.table.len() {
            ob::uleb(&mut s, l.table[i]);
        }
        emit_sec(m, 9, &mut s);
    }
    if o.shared_memory && n_data_segs != 0 {
        ob::uleb(&mut s, n_data_segs as u64);
        emit_sec(m, 12, &mut s);
    }
    if nfuncs != 0 {
        w::section(m, 10, &code);
    }
    if !o.shared_memory {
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
    } else if n_data_segs != 0 {
        ob::uleb(&mut s, n_data_segs as u64);
        for r in 0..runs.len() {
            let (a, e) = runs[r];
            s.push(1); // passive data segment
            ob::uleb(&mut s, e - a);
            s.extend_from_slice(mem[a as usize..e as usize]);
        }
        if tls_init_len != 0 {
            s.push(1); // passive TLS template segment
            ob::uleb(&mut s, tls_init_len);
            s.extend_from_slice(tls_mem[0..tls_init_len as usize]);
        }
        emit_sec(m, 11, &mut s);
    }
    if !o.strip {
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

// Decoded Wasm bytecode instruction span used by the post-link local/stack peephole optimizer.
struct WInst {
    op: u8,
    start: u32, // byte offset within the function body
    len: u32,
    imm: i64, // decoded LEB128 immediate (local index or constant)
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
        if op == w::UNREACHABLE || op == w::NOP || op == w::ELSE || op == w::END || op == w::RETURN || op == w::DROP || op == w::SELECT {} else if op == w::BLOCK || op == w::LOOP || op == w::IF {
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
        } else if op >= 0x45 && op <= 0xC4 {} else if op == 0xFC {
            let mut sub: u64 = 0;
            if !try_uleb(b, &mut p, &mut sub) {
                return false;
            }
            if sub <= 7 {} else if sub == 8 {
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
        } else if op == 0xFE {
            let mut sub: u64 = 0;
            if !try_uleb(b, &mut p, &mut sub) {
                return false;
            }
            imm = sub as i64;
            if sub == 0x03 {
                if p >= b.len() {
                    return false;
                }
                p += 1;
            } else if sub <= 0x02 || sub >= 0x10 && sub <= 0x4E {
                let mut al: u64 = 0;
                let mut off: u64 = 0;
                if !try_uleb(b, &mut p, &mut al) || !try_uleb(b, &mut p, &mut off) {
                    return false;
                }
            } else {
                return false;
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
        if cur.op == w::ATOMIC && cur.imm == w::ATOMIC_FENCE as i64 && n >= 1 && out[n - 1].op == w::ATOMIC && out[n - 1].imm == w::ATOMIC_FENCE as i64 {
            changed = true;
            continue;
        }
        if cur.op == w::LOCAL_GET && n >= 1 && out[n - 1].op == w::LOCAL_SET && out[n - 1].imm == cur.imm {
            out.index_mut(n - 1).op = w::LOCAL_TEE;
            out.index_mut(n - 1).len = 0;
            changed = true;
            continue;
        }
        if cur.op == w::DROP && n >= 1 && out[n - 1].op == w::LOCAL_TEE {
            out.index_mut(n - 1).op = w::LOCAL_SET;
            out.index_mut(n - 1).len = 0;
            changed = true;
            continue;
        }
        if cur.op == w::DROP && n >= 1 && is_pure_push(out[n - 1].op) {
            let _ = out.pop();
            changed = true;
            continue;
        }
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
        // Invert integer comparisons before `i32.eqz` only (never float comparisons, due to NaN).
        if cur.op == w::I32_EQZ && n >= 1 {
            let inv = invert_int_cmp(out[n - 1].op);
            if inv != 0 {
                out.index_mut(n - 1).op = inv;
                out.index_mut(n - 1).len = 0;
                changed = true;
                continue;
            }
        }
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

lemma wasm_sleb_sign_ext_holds(c0: u8, c1: u8)
    ensures (c0 & 0x80) != 0 || ((c0 & 0x7F) as i64 | ast::pick((c0 & 0x40) != 0, -1i64 << 7, 0i64)) == (c0 & 0x7F) as i64 << 57 >> 57
    ensures (c1 & 0x80) != 0 || ((c0 & 0x7F) as i64 | (c1 & 0x7F) as i64 << 7 | ast::pick(
        (c1 & 0x40) != 0,
        -1i64 << 14,
        0i64,
    )) == ((c0 & 0x7F) as i64 | (c1 & 0x7F) as i64 << 7) << 50 >> 50
{}

lemma wasm_mem_addr_reloc_holds(addr: u32, addend: i64)
    requires addend >= -0x100000000 && addend <= 0x100000000
    requires addr as i64 + addend >= 0 && addr as i64 + addend <= 0xFFFFFFFF
    ensures ((addr as i64 + addend) as u32) as i64 == addr as i64 + addend
    ensures (((addr as i64 + addend) as u32 & 0x7F | ((addr as i64 + addend) as u32 >> 7 & 0x7F) << 7 | ((addr as i64 + addend) as u32 >> 14 & 0x7F) << 14 | ((addr as i64 + addend) as u32 >> 21 & 0x7F) << 21) as u64 | ((addr as i64 + addend) as u32 >> 28 & 0x0F) as u64 << 28) == (addr as i64 + addend) as u64
{}

lemma wasm_mem_align16_holds(pos: u64)
    requires pos <= 0xFFFFFFFF - 16
    ensures lu::align_up(pos, 16) % 16 == 0 && pos <= lu::align_up(pos, 16) && lu::align_up(pos, 16) < pos + 16
{
    lu::align_up_holds(pos, 4);
}
