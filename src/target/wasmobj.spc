// Relocatable WebAssembly object builder and serializer for `wasm-ld` (tool-conventions Linking.md).
// Code generators populate `WObj` with types, functions, data segments, and symbols; `write` emits
// standard sections, `linking`, `reloc.*`, `target_features`, and optional DWARF debug sections.
// Relocations reference symbol indices except `R_TYPE_INDEX_LEB`, which stores a type index in `sym`.
import target::wasm as w;
import utils::names as nm;
import codegen::obj as ob;
import codegen::dwarf as dw;
import ast::ast as ast;

pub(package) const K_FUNC: u8 = 0;
pub(package) const K_DATA: u8 = 1;
pub(package) const K_GLOBAL: u8 = 2;
pub(package) const K_SECTION: u8 = 3;
pub(package) const K_TABLE: u8 = 5;

pub(package) const F_WEAK: u32 = 1;
pub(package) const F_LOCAL: u32 = 2;
pub(package) const F_HIDDEN: u32 = 4;
pub(package) const F_UNDEFINED: u32 = 0x10;
pub(package) const F_EXPORTED: u32 = 0x20;
pub(package) const F_EXPLICIT_NAME: u32 = 0x40;
pub(package) const F_NO_STRIP: u32 = 0x80;

pub(package) const SEG_TLS: u32 = 2;
const SEG_RETAIN: u32 = 4;

pub(package) const NONE: u32 = 0xFFFFFFFF;

/// Single Wasm Linking.md v2 relocation targeting a code body, data segment, or DWARF custom section.
pub(package) struct WRel {
    pub(package) kind: u8,
    pub(package) off: u32,
    pub(package) sym: u32, /// symbol index, or type index for `R_TYPE_INDEX_LEB`
    pub(package) addend: i32,
}

extend WRel as Copy {}

/// Wasm object symbol table entry (`K_*` kind and `F_*` flags) stored in `WObj.syms`.
pub(package) struct WSym {
    pub(package) name: u32, /// `WObj.names` id
    pub(package) kind: u8,
    pub(package) flags: u32,
    pub(package) ty: u32,
    pub(package) def: u32, /// index into `funcs` or `segs`, or `NONE` if undefined
    pub(package) size: u32,
    pub(package) imod: u32, /// import module `names` id, or `NONE` for `"env"`
    pub(package) iname: u32, /// import field `names` id, or `NONE` for `name`
}

extend WSym as Copy {}

/// Defined Wasm function payload (local types, bytecode, relocations, and optional DWARF line table).
pub(package) struct WFunc {
    pub(package) sym: u32,
    pub(package) locals: Vector<u8>,
    pub(package) code: Vector<u8>,
    pub(package) rels: Vector<WRel>,
    pub(package) lines: Vector<ob::OLine>,
    pub(package) body: u32,
}

/// Active linear-memory data segment with alignment, raw bytes, relocations, and GC/TLS flags.
pub(package) struct WSeg {
    pub(package) name: String,
    pub(package) align_log2: u32,
    pub(package) bytes: Vector<u8>,
    pub(package) rels: Vector<WRel>,
    pub(package) retain: bool,
    pub(package) tls: bool,
}

/// Relocatable WebAssembly object builder holding interned symbols, deduplicated types, functions, data, and feature flags.
pub(package) struct WObj {
    pub(package) names: nm::Names,
    pub(package) syms: Vector<WSym>,
    pub(package) types: Vector<Vector<u8>>,
    pub(package) funcs: Vector<WFunc>,
    pub(package) segs: Vector<WSeg>,
    pub(package) simd: bool,
    pub(package) relaxed_simd: bool,
    pub(package) nontrapping_fptoint: bool,
    pub(package) bulk: bool,
    pub(package) atomics: bool,
    pub(package) tail_call: bool,
    pub(package) multivalue: bool,
    pub(package) debug: bool,
    pub(package) files: Vector<String>,
    pub(package) comp_dir: String,
    sym_of: Vector<u32>,
}

extend WObj {
    pub(package) fn new() WObj {
        return WObj { names: nm::Names::with_capacity(1 << 10, 1 << 6) };
    }

    /// Intern symbol `s` of `kind`, creating an undefined `WSym` on first use.
    pub(package) fn sym(self: &mut Self, s: str, kind: u8) u32 {
        let id = self.names.intern(s);
        while self.sym_of.len() <= id as usize {
            self.sym_of.push(0);
        }
        if self.sym_of[id as usize] != 0 {
            return self.sym_of[id as usize] - 1;
        }
        let k = self.syms.len() as u32;
        self.syms.push(
            WSym { name: id, kind: kind, flags: F_UNDEFINED, ty: NONE, def: NONE, size: 0, imod: NONE, iname: NONE },
        );
        self.sym_of[id as usize] = k + 1;
        return k;
    }

    pub(package) const fn name_of(self: &Self, k: u32) str {
        return self.names.spell(self.syms[k as usize].name);
    }

    /// Intern encoded function type `enc` and return its deduplicated type index.
    pub(package) fn type_index(self: &mut Self, enc: &Vector<u8>) u32 {
        for i in 0..self.types.len() {
            if self.types.at(i).as_slice() == enc.as_slice() {
                return i as u32;
            }
        }
        let mut c = Vector::<u8>::with_capacity(enc.len());
        c.extend_copy(enc);
        self.types.push(c);
        return self.types.len() as u32 - 1;
    }

    pub(package) fn define_func(self: &mut Self, k: u32, ty: u32, flags: u32, f: WFunc) {
        let s = self.syms.index_mut(k as usize);
        s.ty = ty;
        s.flags = flags;
        s.def = self.funcs.len() as u32;
        self.funcs.push(f);
    }

    pub(package) fn define_data(self: &mut Self, k: u32, flags: u32, g: WSeg) {
        let s = self.syms.index_mut(k as usize);
        s.flags = flags;
        s.def = self.segs.len() as u32;
        s.size = g.bytes.len() as u32;
        self.segs.push(g);
    }

    /// Record the function type of undefined symbol `k` if not yet assigned.
    pub(package) fn import_type(self: &mut Self, k: u32, ty: u32) {
        let s = self.syms.index_mut(k as usize);
        if s.ty == NONE {
            s.ty = ty;
        }
    }
}

// Assigned Wasm index-space slots computed before serialization (imports precede defined functions).
struct Spaces {
    pub(package) fidx: Vector<u32>, // `WSym` index -> Wasm function index (`NONE` for non-functions)
    pub(package) gidx: Vector<u32>, // `WSym` index -> Wasm global index (`NONE` for non-globals)
    pub(package) glist: Vector<u32>, // `K_GLOBAL` `WSym` indices in import order
    pub(package) nfimports: u32,
    pub(package) table_sym: u32, // `__indirect_function_table` symbol index, or `NONE`
}

/// Serialize `o` as a relocatable `.o` WebAssembly module into `out`.
/// Assigns Wasm index spaces, writes standard sections (type, import, function, datacount, code,
/// data), emits optional DWARF custom sections, and appends Linking.md v2 `linking`, `reloc.*`,
/// and `target_features` custom sections.
pub(package) fn write(o: &WObj, out: &mut Vector<u8>) {
    // Assign function index space (imports first, then defined bodies) and locate special global/table symbols.
    let mut sp = Spaces {
        fidx: Vector::<u32>::new(),
        gidx: Vector::<u32>::new(),
        glist: Vector::<u32>::new(),
        nfimports: 0,
        table_sym: NONE,
    };
    for k in 0..o.syms.len() {
        sp.fidx.push(NONE);
        sp.gidx.push(NONE);
        let s = o.syms[k];
        if s.kind == K_FUNC && s.def == NONE {
            sp.fidx[k] = sp.nfimports;
            sp.nfimports += 1;
        } else if s.kind == K_GLOBAL {
            sp.gidx[k] = sp.glist.len() as u32;
            sp.glist.push(k as u32);
        } else if s.kind == K_TABLE {
            sp.table_sym = k as u32;
        }
    }
    for k in 0..o.syms.len() {
        let s = o.syms[k];
        if s.kind == K_FUNC && s.def != NONE {
            sp.fidx[k] = sp.nfimports + s.def;
        }
    }
    out.extend_from_slice([0x00u8, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]);
    let mut sec = Vector::<u8>::new();
    let mut nsec: u32 = 0;
    ob::uleb(&mut sec, o.types.len() as u64);
    for i in 0..o.types.len() {
        sec.push(0x60);
        sec.extend_copy(o.types.at(i));
    }
    let _ = put_section(out, 1, &mut sec, &mut nsec);
    let nimp = 1 + (sp.table_sym != NONE) as u32 + sp.glist.len() as u32 + sp.nfimports;
    ob::uleb(&mut sec, nimp);
    w::name(&mut sec, "env");
    w::name(&mut sec, "__linear_memory");
    sec.push(2);
    if o.atomics {
        sec.push(3);
        ob::uleb(&mut sec, 0);
        ob::uleb(&mut sec, 65536);
    } else {
        sec.push(0);
        ob::uleb(&mut sec, 0);
    }
    if sp.table_sym != NONE {
        w::name(&mut sec, "env");
        w::name(&mut sec, "__indirect_function_table");
        sec.push(1);
        sec.push(w::FUNCREF);
        sec.push(0);
        ob::uleb(&mut sec, 0);
    }
    for gi in 0..sp.glist.len() {
        w::name(&mut sec, "env");
        w::name(&mut sec, o.name_of(sp.glist[gi]));
        sec.push(3);
        sec.push(w::I32);
        sec.push(1);
    }
    for k in 0..o.syms.len() {
        let s = o.syms[k];
        if s.kind == K_FUNC && s.def == NONE {
            w::name(
                &mut sec,
                if s.imod != NONE {
                    o.names.spell(s.imod)
                } else {
                    "env"
                },
            );
            w::name(
                &mut sec,
                if s.iname != NONE {
                    o.names.spell(s.iname)
                } else {
                    o.name_of(k as u32)
                },
            );
            sec.push(0);
            ob::uleb(&mut sec, s.ty);
        }
    }
    let _ = put_section(out, 2, &mut sec, &mut nsec);
    ob::uleb(&mut sec, o.funcs.len() as u64);
    for i in 0..o.funcs.len() {
        ob::uleb(&mut sec, o.syms[o.funcs.at(i).sym as usize].ty);
    }
    let _ = put_section(out, 3, &mut sec, &mut nsec);
    ob::uleb(&mut sec, o.segs.len() as u64);
    let _ = put_section(out, 12, &mut sec, &mut nsec);
    // Emit Code (10) with run-length-encoded locals and Data (11), recording adjusted section-relative relocations.
    let mut code_rels = Vector::<WRel>::new();
    ob::uleb(&mut sec, o.funcs.len() as u64);
    let mut head = Vector::<u8>::new();
    let mut entry = Vector::<u32>::with_capacity(o.funcs.len());
    let mut inst_at = Vector::<u32>::with_capacity(o.funcs.len());
    let mut body_size = Vector::<u32>::with_capacity(o.funcs.len());
    for i in 0..o.funcs.len() {
        let f = o.funcs.at(i);
        entry.push(sec.len() as u32);
        head.truncate(0);
        let mut runs: u32 = 0;
        let mut j: usize = 0;
        while j < f.locals.len() {
            let mut e = j + 1;
            while e < f.locals.len() && f.locals[e] == f.locals[j] {
                e += 1;
            }
            runs += 1;
            j = e;
        }
        ob::uleb(&mut head, runs);
        j = 0;
        while j < f.locals.len() {
            let mut e = j + 1;
            while e < f.locals.len() && f.locals[e] == f.locals[j] {
                e += 1;
            }
            ob::uleb(&mut head, (e - j) as u64);
            head.push(f.locals[j]);
            j = e;
        }
        body_size.push((head.len() + f.code.len()) as u32);
        ob::uleb(&mut sec, (head.len() + f.code.len()) as u64);
        sec.extend_copy(&head);
        let base = sec.len() as u32;
        inst_at.push(base - entry[i]);
        let at0 = sec.len();
        sec.extend_copy(&f.code);
        for q in 0..f.rels.len() {
            let r = f.rels[q];
            let mut rr = r;
            rr.off = base + r.off;
            code_rels.push(rr);
            fill_reloc(&mut sec, at0 + r.off as usize, r, &sp);
        }
    }
    let code_index = put_section(out, 10, &mut sec, &mut nsec);
    let mut data_rels = Vector::<WRel>::new();
    ob::uleb(&mut sec, o.segs.len() as u64);
    let mut addr: u32 = 0;
    for i in 0..o.segs.len() {
        let g = o.segs.at(i);
        let al = 1u32 << g.align_log2;
        addr = addr + al - 1 & ~(al - 1);
        sec.push(0);
        sec.push(w::I32_CONST);
        ob::sleb(&mut sec, addr);
        sec.push(w::END);
        ob::uleb(&mut sec, g.bytes.len() as u64);
        let base = sec.len() as u32;
        sec.extend_copy(&g.bytes);
        for q in 0..g.rels.len() {
            let mut rr = g.rels[q];
            rr.off = base + g.rels[q].off;
            data_rels.push(rr);
        }
        addr += g.bytes.len() as u32;
    }
    let data_index = put_section(out, 11, &mut sec, &mut nsec);
    let mut dbg_index = Vector::<u32>::new();
    let mut dbg_rels = Vector::<Vector<WRel>>::new();
    if o.debug {
        let mut d = debug_info(o, &inst_at, &body_size);
        let names: []str = dw::NAMES;
        for k in 0..dw::D_COUNT as usize {
            dbg_rels.push(Vector::<WRel>::new());
        }
        for x in 0..d.fixes.len() {
            let f = d.fixes[x];
            let b = d.secs.index_mut(f.sec as usize);
            let (kind, sym, v) = if f.kind == dw::FX_ADDR {
                (w::R_FUNCTION_OFFSET_I32, f.sym, entry[o.syms[f.sym as usize].def as usize] as i64 + f.addend)
            } else {
                (w::R_SECTION_OFFSET_I32, o.syms.len() as u32 + f.sym, f.addend)
            };
            for j in 0..4u32 {
                b[(f.off + j) as usize] = (v as u64 >> (8 * j) as u64 & 0xFF) as u8;
            }
            dbg_rels.index_mut(f.sec as usize).push(WRel { kind: kind, off: f.off, sym: sym, addend: f.addend as i32 });
        }
        for k in 0..dw::D_COUNT as usize {
            dbg_index.push(put_custom(out, names[k], d.secs.at(k), &mut nsec));
        }
    }
    // Emit Linking.md v2 `linking` (symbol table + segment info), `reloc.*`, and `target_features` custom sections.
    let mut lk = Vector::<u8>::new();
    ob::uleb(&mut lk, 2);
    let mut sub = Vector::<u8>::new();
    ob::uleb(&mut sub, (o.syms.len() + dbg_index.len()) as u64);
    for k in 0..o.syms.len() {
        let s = o.syms[k];
        sub.push(s.kind);
        let explicit = s.kind == K_FUNC && s.def == NONE && s.iname != NONE;
        ob::uleb(
            &mut sub,
            if explicit {
                s.flags | F_EXPLICIT_NAME
            } else {
                s.flags
            },
        );
        if s.kind == K_DATA {
            w::name(&mut sub, o.name_of(k as u32));
            if s.def != NONE {
                ob::uleb(&mut sub, s.def);
                ob::uleb(&mut sub, 0);
                ob::uleb(&mut sub, s.size);
            }
            continue;
        }
        let idx = if s.kind == K_FUNC {
            sp.fidx[k]
        } else if s.kind == K_GLOBAL {
            sp.gidx[k]
        } else {
            0u32
        };
        ob::uleb(&mut sub, idx);
        if s.def != NONE || explicit {
            w::name(&mut sub, o.name_of(k as u32));
        }
    }
    for k in 0..dbg_index.len() {
        sub.push(K_SECTION);
        ob::uleb(&mut sub, F_LOCAL);
        ob::uleb(&mut sub, dbg_index[k]);
    }
    w::section(&mut lk, 8, &sub);
    sub.truncate(0);
    if o.segs.len() != 0 {
        ob::uleb(&mut sub, o.segs.len() as u64);
        for i in 0..o.segs.len() {
            let g = o.segs.at(i);
            w::name(&mut sub, &g.name);
            ob::uleb(&mut sub, g.align_log2);
            ob::uleb(&mut sub, ast::pick(g.retain, SEG_RETAIN, 0) | ast::pick(g.tls, SEG_TLS, 0));
        }
        w::section(&mut lk, 5, &sub);
    }
    let _ = put_custom(out, "linking", &lk, &mut nsec);
    if code_rels.len() != 0 {
        let rc = rel_section(code_index, &code_rels);
        let _ = put_custom(out, "reloc.CODE", &rc, &mut nsec);
    }
    if data_rels.len() != 0 {
        let rd = rel_section(data_index, &data_rels);
        let _ = put_custom(out, "reloc.DATA", &rd, &mut nsec);
    }
    let names: []str = dw::NAMES;
    for k in 0..dbg_index.len() {
        if dbg_rels.at(k).len() != 0 {
            let rs = rel_section(dbg_index[k], dbg_rels.at(k));
            let _ = put_custom(out, format("reloc.{}", names[k]).as_str(), &rs, &mut nsec);
        }
    }
    let mut tf = Vector::<u8>::new();
    let mut feats = Vector::<str>::new();
    feats.push("mutable-globals");
    feats.push("sign-ext");
    if sp.table_sym != NONE {
        feats.push("reference-types");
    }
    if o.simd {
        feats.push("simd128");
    }
    if o.relaxed_simd {
        feats.push("relaxed-simd");
    }
    if o.nontrapping_fptoint {
        feats.push("nontrapping-fptoint");
    }
    if o.bulk {
        feats.push("bulk-memory");
    }
    if o.atomics {
        feats.push("atomics");
    }
    if o.tail_call {
        feats.push("tail-call");
    }
    if o.multivalue {
        feats.push("multivalue");
    }
    ob::uleb(&mut tf, feats.len() as u64);
    for i in 0..feats.len() {
        tf.push(b'+');
        w::name(&mut tf, feats[i]);
    }
    let _ = put_custom(out, "target_features", &tf, &mut nsec);
}

fn debug_info(o: &WObj, inst_at: &Vector<u32>, body_size: &Vector<u32>) dw::Dwarf {
    let mut funcs = Vector::<ob::OFunc>::new();
    let mut lines = Vector::<ob::OLine>::new();
    let mut names = Vector::<str>::new();
    let mut globals = Vector::<bool>::new();
    for i in 0..o.funcs.len() {
        let f = o.funcs.at(i);
        let start = lines.len() as u32;
        for r in 0..f.lines.len() {
            let mut l = f.lines[r];
            l.off = inst_at[i] + l.off;
            lines.push(l);
        }
        funcs.push(
            ob::OFunc {
                sym: f.sym,
                size: body_size[i],
                start: start,
                n: f.lines.len() as u32,
                body: inst_at[i] + f.body,
                nocall: false,
            },
        );
        names.push(o.name_of(f.sym));
        globals.push((o.syms[f.sym as usize].flags & F_LOCAL) == 0);
    }
    let mut files = Vector::<str>::with_capacity(o.files.len());
    for k in 0..o.files.len() {
        files.push(o.files.at(k).as_str());
    }
    return dw::Dwarf::build(&funcs, &lines, &names, &globals, &files, &o.comp_dir, 4);
}

const fn fill_reloc(sec: &mut Vector<u8>, at: usize, r: WRel, sp: &Spaces) {
    if r.kind == w::R_FUNCTION_INDEX_LEB {
        w::patch_uleb5(sec, at, sp.fidx[r.sym as usize]);
    } else if r.kind == w::R_TYPE_INDEX_LEB {
        w::patch_uleb5(sec, at, r.sym);
    } else if r.kind == w::R_GLOBAL_INDEX_LEB {
        w::patch_uleb5(sec, at, sp.gidx[r.sym as usize]);
    }
}

fn put_section(out: &mut Vector<u8>, id: u8, sec: &mut Vector<u8>, n: &mut u32) u32 {
    w::section(out, id, sec);
    sec.truncate(0);
    *n += 1;
    return *n - 1;
}

fn put_custom(out: &mut Vector<u8>, name: str, body: &Vector<u8>, n: &mut u32) u32 {
    w::custom(out, name, body);
    *n += 1;
    return *n - 1;
}

fn rel_section(index: u32, rels: &Vector<WRel>) Vector<u8> {
    let mut c = Vector::<u8>::new();
    ob::uleb(&mut c, index);
    ob::uleb(&mut c, rels.len() as u64);
    for q in 0..rels.len() {
        let r = rels[q];
        c.push(r.kind);
        ob::uleb(&mut c, r.off);
        ob::uleb(&mut c, r.sym);
        if w::has_addend(r.kind) {
            ob::sleb(&mut c, r.addend);
        }
    }
    return c;
}
