// Held records: what a unit's own object gives the optimization of the other units, kept in the per-TU
// cache (`driver::tuc`), so a build that replays the object optimizes the rest as a build that renders it
// does (`lir::run::Run`). Per function of the object: the walk facts (the shape test, the direct calls
// before optimization) and, when its callers may inline it, its optimized body with the kind, C-library
// mark and recorded signature of every symbol the body names. Per data definition of the object: the
// definition, which the optimizer folds loads from. The data no unit claims that an inlinable body names
// (a string literal: each object that names one has its copy), with the data their relocations reach, stay
// defined for the emission, as the lowering of the body defines them. A record names symbols, messages
// and files by their spellings, so it loads into any package.
import lir::ir as *;
import lir::run as lrun;
import lir::ocache as oc;
import utils::persist as *;
import ast::ast as ast;
import std::parallel::sync as psync;

// A symbol an inlinable body names: its spelling (`Rec.names`), kind, C-library mark (`Sym.ext`) and
// recorded signature (`Rec.decls`, NONE for none).
@derive(Copy)
pub(package) struct HRef {
    pub(package) name: u32,
    pub(package) kind: u8,
    pub(package) ext: bool,
    pub(package) sig: u32,
}

extend HRef as Persist {}

// A function of the object: its spelling, walk facts (`HELD_*`), section (`Sym.sect`, a spelling; NONE for
// its kind's), effects (`Sym.fx`), the parameters
// whose memory it may write and those it may let escape (`Sym.esc`), its parameters' byte ranges
// (`Sym.span`'s entries), direct calls (spellings, in instruction order) and, with HELD_OK, its optimized
// body, whose symbols are `refs`, whose messages and line files are spellings; without, its signature
// and reference facts alone (`Body::signature_only`), which a caller's call through its address
// (`lv::call_fits`) and a caller's `const_slots` read; the key of the optimizer's entry for its body (`Run::entry_of`, both lanes 0: none).
pub(package) struct HFunc {
    pub(package) name: u32,
    pub(package) flags: u16,
    pub(package) pre_insts: u32,
    pub(package) sect: u32,
    pub(package) fx: u8,
    pub(package) ret_flags: u16,
    pub(package) ret_rel: u32,
    pub(package) wargs: u64,
    pub(package) esc: u64,
    pub(package) ret_lo: i64,
    pub(package) ret_hi: i64,
    pub(package) rel0: u64,
    pub(package) rel1: u64,
    pub(package) spans: Vector<u64>,
    pub(package) calls: Vector<u32>,
    pub(package) pm_calls: Vector<u32>,
    pub(package) emit_refs: Vector<u32>,
    pub(package) body: Body,
    pub(package) refs: Vector<HRef>,
    pub(package) ka: u64,
    pub(package) kb: u64,
}

extend HFunc as Persist {}

// A relocation of a data definition: the target's spelling and kind.
@derive(Copy)
pub(package) struct HReloc {
    pub(package) offset: u32,
    pub(package) sym: u32,
    pub(package) kind: u8,
    pub(package) addend: i64,
}

extend HReloc as Persist {}

pub(package) struct HData {
    pub(package) name: u32,
    pub(package) kind: u8,
    pub(package) size: u32,
    pub(package) align_log2: u8,
    pub(package) readonly: bool,
    pub(package) bytes: Vector<u8>,
    pub(package) relocs: Vector<HReloc>,
}

extend HData as Persist {}

/// A unit's held record (`record`, `read`). `Held::save` writes it field by field, as its conformance does:
/// a field added here is added there.
pub(package) struct Rec {
    pub(package) names: Vector<String>,
    pub(package) funcs: Vector<HFunc>,
    pub(package) data: Vector<HData>,
    pub(package) free: Vector<HData>,
    pub(package) decls: Vector<Body>,
    /// What the unit's own bodies add to `Package::dyn_used`, each once.
    pub(package) dyns: Vector<u64>,
}

extend Rec as Persist {}

// A body of the package a record holds while it is written (`Held`): the record's function `func`, body
// `body`, with the package's symbols, messages and line files.
struct Lent {
    func: u32,
    body: u32,
    syms: Vector<u32>,
    msgs: Vector<u32>,
    files: Vector<u32>,
}

// A record under construction: spellings get indices in first-use order. Its names are the package's name
// ids (`names`), spelled when it is saved (`Held::save`); `rec.names` stays empty.
struct Saver {
    pub(package) rec: Rec,
    pub(package) names: Vector<u32>,
    pub(package) ids: Map<u32, u32>, // package name id -> index into `names`
}

extend Saver {
    // Data definition `d` of symbol `s` as a record entry.
    fn data(self: &mut Self, pk: &Package, s: u32) HData {
        let sy = pk.syms[s as usize];
        let d = pk.data[sy.def as usize];
        let mut hd = HData {
            name: self.name(sy.name),
            kind: sy.kind,
            size: d.size,
            align_log2: d.align_log2,
            readonly: d.readonly,
            bytes: Vector::<u8>::new(),
            relocs: Vector::<HReloc>::with_capacity(d.nrelocs as usize),
        };
        hd.bytes.extend_from_slice(pk.data_bytes(&d));
        for j in d.relocs..d.relocs + d.nrelocs {
            let rl = pk.relocs[j as usize];
            let ry = pk.syms[rl.sym as usize];
            hd.relocs.push(HReloc { offset: rl.offset, sym: self.name(ry.name), kind: ry.kind, addend: rl.addend });
        }
        return hd;
    }

    fn name(self: &mut Self, id: u32) u32 {
        if let Some(k) = self.ids.get(&id) {
            return *k;
        }
        let k = self.names.len() as u32;
        self.names.push(id);
        self.ids.insert(id, k);
        return k;
    }
}

/// What the records of the units `want` marks hold (`units`): per unit, its own function symbols and
/// data definition symbols (`Sym.own`), in symbol order; per body, its function symbol.
pub(package) struct Units {
    bsym: Vector<u32>,
    fs: Vector<Vector<u32>>,
    ds: Vector<Vector<u32>>,
}

/// A unit's record while it is written: it holds the package's bodies it lent until `restore`.
pub(package) struct Held {
    sv: Saver,
    lent: Vector<Lent>,
}

/// The `Units` of `pk` for the units `want` marks.
pub(package) fn units(pk: &Package, want: &Vector<bool>) Units {
    let n = want.len();
    let nb = pk.bodies.len();
    let mut bsym = Vector::<u32>::with_capacity(nb);
    for _ in 0..nb {
        bsym.push(NONE);
    }
    let mut fs = Vector::<Vector<u32>>::new();
    let mut ds = Vector::<Vector<u32>>::new();
    fs.resize_default(n);
    ds.resize_default(n);
    for s in 0..pk.syms.len() {
        let sy = pk.syms[s];
        if sy.def == NONE {
            continue;
        }
        if sy.kind == SK_FUNC {
            bsym[sy.def as usize] = s as u32;
        }
        if !sy.own || sy.unit as usize >= n || !want[sy.unit as usize] {
            continue;
        }
        if sy.kind == SK_FUNC {
            fs.index_mut(sy.unit as usize).push(s as u32);
        } else {
            ds.index_mut(sy.unit as usize).push(s as u32);
        }
    }
    return Units { bsym: bsym, fs: fs, ds: ds };
}

/// The record of unit `u` of `us`, from `pk` after `r` optimized its bodies and gave them back. It takes
/// the inlined forms `r` kept (`Run::take_inlined`) and holds `pk`'s bodies until `restore`.
pub(package) fn record(pk: &mut Package, r: &mut lrun::Run, us: &Units, u: usize) Held {
    let mut sv = Saver {
        rec: Rec {
            names: Vector::<String>::new(),
            funcs: Vector::<HFunc>::with_capacity(us.fs.at(u).len()),
            data: Vector::<HData>::with_capacity(us.ds.at(u).len()),
            free: Vector::<HData>::new(),
            decls: Vector::<Body>::new(),
            dyns: Vector::<u64>::new(),
        },
        names: Vector::<u32>::new(),
        ids: Map::<u32, u32>::new(),
    };
    // The free data the inlinable bodies name, then the free data their relocations reach.
    let mut free = Vector::<u32>::new();
    let mut seen = Set::<u32>::new();
    // Per package signature, its index in `decls`: each one recorded once.
    let mut sigs = Map::<u32, u32>::new();
    // The package's bodies the record holds, with their own symbols, messages and line files.
    let mut lent = Vector::<Lent>::new();
    let mut sig_map = Vector::<u64>::new();
    let mut seen_emit = Set::<u32>::new();
    let mut seen_pm = Set::<u32>::new();
    let mut addr = Vector::<bool>::new();
    for q in 0..us.fs.at(u).len() {
        let s = us.fs.at(u)[q];
        let sy = pk.syms[s as usize];
        let k = sy.def;
        let ok = r.inlinable(k);
        let key = r.entry_of(k);
        let sum = r.summary_of(k);
        let mut f = HFunc {
            name: sv.name(sy.name),
            flags: ast::pick(r.shape_of(k), HELD_SHAPE, 0u16) | ast::pick(ok, HELD_OK, 0u16) | ast::pick(
                sy.cold,
                HELD_COLD,
                0u16,
            ) | ast::pick(sy.always, HELD_ALWAYS, 0u16) | ast::pick(sy.sec, HELD_SEC, 0u16) | ast::pick(
                sy.used,
                HELD_USED,
                0u16,
            ) | ast::pick(sy.noinline, HELD_NOINLINE, 0u16) | ast::pick(sy.internal, HELD_INTERNAL, 0u16) | ast::pick(
                sy.pkg_internal,
                HELD_PKG_INTERNAL,
                0u16,
            ) | ast::pick(sy.rare_callee, HELD_RARE_CALLEE, 0u16) | ast::pick(sy.hot, HELD_HOT, 0u16) | ast::pick(
                sy.no_retain,
                HELD_NO_RETAIN,
                0u16,
            ),
            pre_insts: r.pre_insts_of(k),
            sect: if sy.sect == NONE {
                NONE
            } else {
                sv.name(sy.sect)
            },
            fx: sy.fx,
            ret_flags: sum.ret_flags,
            ret_rel: sum.ret_rel,
            wargs: r.wargs_of(k),
            esc: sy.esc,
            ret_lo: sum.ret_lo,
            ret_hi: sum.ret_hi,
            rel0: sum.rel0,
            rel1: sum.rel1,
            spans: Vector::<u64>::new(),
            calls: Vector::<u32>::new(),
            pm_calls: Vector::<u32>::new(),
            emit_refs: Vector::<u32>::new(),
            // An inlinable function's is its body (`take_inlined`).
            body: Body::empty(),
            refs: Vector::<HRef>::new(),
            ka: (key >> 64) as u64,
            kb: key as u64,
        };
        if !ok {
            pk.bodies[k as usize].signature_only_into(&mut f.body, &mut sig_map);
        }
        if sy.span != NONE {
            let n = pk.spans[sy.span as usize] as usize;
            f.spans.extend_from_slice(pk.spans[sy.span as usize + 1..sy.span as usize + 1 + n]);
        }
        let cs = r.calls_of(k);
        f.calls.reserve_exact(cs.len());
        for c in 0..cs.len() {
            let cy = pk.syms[us.bsym[cs[c] as usize] as usize];
            f.calls.push(sv.name(cy.name));
        }
        // Record the exact post-optimization function references emitted in this body's object file:
        // `pm_calls` for `preserve_most` calls (`Sym.rare_callee`), `emit_refs` for normal calls,
        // `O_SYMADDR`, and `O_ASM` symbols, so incremental replay matches a clean build byte-for-byte.
        seen_emit.clear();
        seen_pm.clear();
        let pb = &pk.bodies[k as usize];
        let mut has_asm = false;
        for i in 0..pb.insts.len() {
            let t = pb.insts[i];
            if t.op == O_ASM {
                has_asm = true;
                continue;
            }
            if t.op != O_CALL && t.op != O_SYMADDR {
                continue;
            }
            let cy = pk.syms[pb.syms[t.a as usize] as usize];
            if cy.kind != SK_FUNC {
                continue;
            }
            let nm = sv.name(cy.name);
            if t.op == O_CALL && cy.rare_callee {
                if !seen_pm.contains(&nm) {
                    seen_pm.insert(nm);
                    f.pm_calls.push(nm);
                }
            } else if !seen_emit.contains(&nm) {
                seen_emit.insert(nm);
                f.emit_refs.push(nm);
            }
        }
        if has_asm {
            for x in 0..pb.syms.len() {
                let cy = pk.syms[pb.syms[x] as usize];
                if cy.kind != SK_FUNC {
                    continue;
                }
                let nm = sv.name(cy.name);
                if !seen_emit.contains(&nm) {
                    seen_emit.insert(nm);
                    f.emit_refs.push(nm);
                }
            }
        }
        if ok {
            let (b, of_pk) = r.take_inlined(pk, k);
            fill(&mut addr, b.syms.len(), false);
            for i in 0..b.insts.len() {
                if b.insts[i].op == O_SYMADDR {
                    addr[b.insts[i].a as usize] = true;
                }
            }
            f.refs.reserve_exact(b.syms.len());
            for i in 0..b.syms.len() {
                let ry = pk.syms[b.syms[i] as usize];
                if ry.kind != SK_FUNC && ry.def != NONE && ry.unit == NONE && !seen.contains(&b.syms[i]) {
                    seen.insert(b.syms[i]);
                    free.push(b.syms[i]);
                }
                let mut sig = NONE;
                if ry.sig != NONE {
                    sig = (switch sigs.get(&ry.sig) {
                        Some(x) => *x,
                        None => {
                            let x = sv.rec.decls.len() as u32;
                            sv.rec.decls.push(pk.decls[ry.sig as usize].compact());
                            sigs.insert(ry.sig, x);
                            x
                        },
                    });
                } else if ry.kind == SK_FUNC && addr[i] && ry.def != NONE {
                    let bk = ry.def | 0x80000000u32;
                    sig = (switch sigs.get(&bk) {
                        Some(x) => *x,
                        None => {
                            let d = pk.bodies[ry.def as usize].signature_only();
                            if d.sig != NONE {
                                let x = sv.rec.decls.len() as u32;
                                sv.rec.decls.push(d);
                                sigs.insert(bk, x);
                                x
                            } else {
                                NONE
                            }
                        },
                    });
                }
                f.refs.push(HRef { name: sv.name(ry.name), kind: ry.kind, ext: ry.ext, sig: sig });
            }
            if r.main_unchanged(pk, k, &b) {
                // `.opt_cache/pack` already holds this exact `main` body under `(f.ka, f.kb)`: reference it.
                f.flags |= HELD_OC_BODY;
                if of_pk {
                    pk.bodies.set(k as usize, b);
                }
            } else {
                f.body = b;
                let syms = replace(&mut f.body.syms, Vector::<u32>::new());
                if of_pk {
                    let mut l = Lent {
                        func: sv.rec.funcs.len() as u32,
                        body: k,
                        syms: syms,
                        msgs: Vector::<u32>::with_capacity(f.body.msgs.len()),
                        files: Vector::<u32>::with_capacity(f.body.lines.len()),
                    };
                    l.msgs.extend_copy(&f.body.msgs);
                    for i in 0..f.body.lines.len() {
                        l.files.push(f.body.lines[i].file);
                    }
                    lent.push(l);
                }
                for i in 0..f.body.msgs.len() {
                    f.body.msgs[i] = sv.name(pk.msgs[f.body.msgs[i] as usize]);
                }
                for i in 1..f.body.lines.len() {
                    f.body.lines.index_mut(i).file = sv.name(pk.files[f.body.lines[i].file as usize]);
                }
            }
        }
        sv.rec.funcs.push(f);
    }
    for q in 0..us.ds.at(u).len() {
        let hd = sv.data(pk, us.ds.at(u)[q]);
        sv.rec.data.push(hd);
    }
    // Each free definition once: the list grows as the relocations reach new ones.
    let mut q: usize = 0;
    while q < free.len() {
        let d = pk.data[pk.syms[free[q] as usize].def as usize];
        for j in d.relocs..d.relocs + d.nrelocs {
            let t = pk.relocs[j as usize].sym;
            let ty = pk.syms[t as usize];
            if ty.kind != SK_FUNC && ty.def != NONE && ty.unit == NONE && !seen.contains(&t) {
                seen.insert(t);
                free.push(t);
            }
        }
        let hd = sv.data(pk, free[q]);
        sv.rec.free.push(hd);
        q += 1;
    }
    if u < pk.dyn_own.len() {
        sv.rec.dyns.extend_copy(pk.dyn_own.at(u));
        sv.rec.dyns.sort();
        sv.rec.dyns.dedup();
    }
    return Held { sv: sv, lent: lent };
}

extend Held {
    pub(package) fn write(self: &Self, pk: &Package, w: &mut Writer) {
        self.save(pk, w);
    }

    // The record as `Rec`'s conformance saves it, field by field, its names spelled from `pk`
    // (`Saver::names`): what `read` loads.
    fn save(self: &Self, pk: &Package, w: &mut Writer) {
        w.u64(self.sv.names.len() as u64);
        for i in 0..self.sv.names.len() {
            let s = pk.spell(self.sv.names[i]);
            w.u64(s.len() as u64);
            w.bytes(s.ptr(), s.len());
        }
        self.sv.rec.funcs.save(w);
        self.sv.rec.data.save(w);
        self.sv.rec.free.save(w);
        self.sv.rec.decls.save(w);
        self.sv.rec.dyns.save(w);
    }

    /// Give `pk` the bodies the record holds back, as they were.
    pub(package) fn restore(self: &mut Self, pk: &mut Package) {
        for x in 0..self.lent.len() {
            let l = self.lent.index_mut(x);
            let mut b = replace(&mut self.sv.rec.funcs.index_mut(l.func as usize).body, Body::empty());
            b.syms = replace(&mut l.syms, Vector::<u32>::new());
            b.msgs = replace(&mut l.msgs, Vector::<u32>::new());
            for i in 0..b.lines.len() {
                b.lines.index_mut(i).file = l.files[i];
            }
            pk.bodies.set(l.body as usize, b);
        }
        self.lent.truncate(0);
    }
}

// One unit's record for `records`: the package and the run of every task, the unit, its bytes' slot.
struct RecTask {
    pk: *mut Package,
    r: *mut lrun::Run,
    us: *const Units,
    u: usize,
    out: *mut String,
}

// A task lends and gives back its own unit's bodies and the run's slots of them, which no other task
// of the batch touches; everything else it reads.
unsafe extend RecTask as Send {}

fn rec_task(t: RecTask) {
    let pk = unsafe &mut *t.pk;
    let mut h = record(pk, unsafe &mut *t.r, unsafe &*t.us, t.u);
    // A record starts at a multiple of 16 bytes in the image, so its own padding is the image's.
    let mut w = Writer::new();
    h.write(pk, &mut w);
    h.restore(pk);
    unsafe *t.out = replace(&mut w.buf, String::new());
}

/// Into `outs[i]`, the bytes `Held::write` gives for unit `units[i]` of `us` (`record`), the bodies
/// given back (`restore`): on worker threads unless `jobs` is 1. The units' own bodies are disjoint, so
/// the bytes do not depend on the schedule.
pub(package) fn records(
    pk: &mut Package,
    r: &mut lrun::Run,
    us: &Units,
    units: &Vector<u32>,
    outs: &mut Vector<String>,
    jobs: u32,
) {
    outs.truncate(0);
    outs.resize_default(units.len());
    let t0 = RecTask { pk: pk, r: r, us: us, u: 0, out: null };
    let wg = psync::WaitGroup::new();
    for i in 0..units.len() {
        let mut t = t0;
        t.u = units[i] as usize;
        t.out = outs.index_mut(i);
        if jobs == 1 || units.len() == 1 {
            rec_task(t);
            continue;
        }
        wg.add(1);
        let wgc = wg.clone();
        launch || {
            rec_task(t);
            wgc.done();
        };
    }
    wg.wait_masked();
}

/// Record `img` (from `Held::write`, 16-byte aligned) for a package of `ptr_bytes`-byte pointers,
/// resolving `HELD_OC_BODY` entries from `oc` (`.opt_cache` read-only view); None when it does not read,
/// names past its tables, or lacks a referenced `.opt_cache` entry.
pub(package) fn read(img: str, ptr_bytes: u32, oc: *const oc::View) Option<Rec> {
    let mut r = Reader::new(img.ptr(), img.len());
    let mut rec = load_new::<Rec>(&mut r);
    if !r.ok || r.left() != 0 || !valid(&rec, ptr_bytes) {
        return None;
    }
    let mut oc_map = Map::<u32, u32>::new();
    for q in 0..rec.funcs.len() {
        if (rec.funcs.at(q).flags & HELD_OC_BODY) == 0 {
            continue;
        }
        if oc == null {
            return None;
        }
        let ocv = unsafe &*oc;
        let key = rec.funcs.at(q).ka as u128 << 64 | rec.funcs.at(q).kb;
        let mut b = switch ocv.lookup_main(key) {
            Some(x) => x,
            None => {
                return None;
            },
        };
        if b.syms.len() != rec.funcs.at(q).refs.len() {
            return None;
        }
        b.syms.truncate(0);
        for i in 0..b.msgs.len() {
            b.msgs[i] = oc_name(ocv, b.msgs[i], &mut rec.names, &mut oc_map);
        }
        for i in 1..b.lines.len() {
            b.lines.index_mut(i).file = oc_name(ocv, b.lines[i].file, &mut rec.names, &mut oc_map);
        }
        rec.funcs.index_mut(q).body = b;
        rec.funcs.index_mut(q).flags &= ~HELD_OC_BODY;
    }
    return Some(rec);
}

// Intern `.opt_cache` string id `sid` into `names` once per `Rec`.
fn oc_name(ocv: &oc::View, sid: u32, names: &mut Vector<String>, map: &mut Map<u32, u32>) u32 {
    if let Some(k) = map.get(&sid) {
        return *k;
    }
    let k = names.len() as u32;
    names.push(String::from_str(ocv.spell(sid)));
    map.insert(sid, k);
    return k;
}

// Whether every index of `rec` is in its table and every data definition holds its bytes and relocations.
const fn valid(rec: &Rec, ptr_bytes: u32) bool {
    let nn = rec.names.len() as u32;
    for q in 0..rec.funcs.len() {
        let f = rec.funcs.at(q);
        let mut ok = f.name < nn;
        for c in 0..f.calls.len() {
            ok = ok && f.calls[c] < nn;
        }
        for i in 0..f.refs.len() {
            let h = *f.refs.at(i);
            ok = ok && h.name < nn && (h.sig == NONE || h.sig as usize < rec.decls.len());
        }
        for i in 0..f.body.msgs.len() {
            ok = ok && f.body.msgs[i] < nn;
        }
        for i in 1..f.body.lines.len() {
            ok = ok && f.body.lines[i].file < nn;
        }
        if !ok {
            return false;
        }
    }
    return valid_data(&rec.data, nn, ptr_bytes) && valid_data(&rec.free, nn, ptr_bytes);
}

// Whether every data definition of `ds` holds its bytes and relocations, with its spellings below `nn`.
const fn valid_data(ds: &Vector<HData>, nn: u32, ptr_bytes: u32) bool {
    for q in 0..ds.len() {
        let d = ds.at(q);
        let mut ok = d.name < nn && d.kind != SK_FUNC && d.bytes.len() <= d.size as usize;
        for j in 0..d.relocs.len() {
            let h = *d.relocs.at(j);
            ok = ok && h.sym < nn && h.offset as u64 + ptr_bytes as u64 <= d.size as u64;
        }
        if !ok {
            return false;
        }
    }
    return true;
}

/// Define in `pk` the free data of record `rec` (`read`) that it does not define yet. Before any `add`:
/// these stay defined.
pub(package) fn add_free(pk: &mut Package, rec: &Rec) {
    for q in 0..rec.free.len() {
        let _ = define(pk, rec, rec.free.at(q));
    }
}

// Define data `d` of record `rec` in `pk` unless its symbol is defined or of another kind; its symbol, or
// NONE when it does not define it.
fn define(pk: &mut Package, rec: &Rec, d: &HData) u32 {
    let s = pk.symbol(rec.names.at(d.name as usize).as_str(), d.kind);
    if pk.syms[s as usize].kind != d.kind || pk.syms[s as usize].def != NONE {
        return NONE;
    }
    let mut rs = Vector::<Reloc>::with_capacity(d.relocs.len());
    for j in 0..d.relocs.len() {
        let h = *d.relocs.at(j);
        rs.push(
            Reloc { offset: h.offset, sym: pk.symbol(rec.names.at(h.sym as usize).as_str(), h.kind), addend: h.addend },
        );
    }
    let added = pk.add_data(s, d.size, d.align_log2, d.readonly, &d.bytes, rs[0..rs.len()]);
    assert(added, "lir: a data definition `read` checked does not add");
    return s;
}

/// Add record `rec` (`read`) of unit `unit` to `pk` as held bodies and data definitions (`Package.held`),
/// after every body and data definition the package has; a function or data object the package defines
/// already keeps its definition.
pub(package) fn add(pk: &mut Package, unit: u32, rec: &Rec) {
    if pk.held.body == NONE {
        pk.held.body = pk.bodies.len() as u32;
        pk.held.data = pk.data.len() as u32;
        pk.held.bytes = pk.bytes.len() as u32;
        pk.held.relocs = pk.relocs.len() as u32;
        pk.held.at.push(0);
        pk.held.span_at.push(0);
    }
    for q in 0..rec.funcs.len() {
        let f = rec.funcs.at(q);
        let s = pk.symbol(rec.names.at(f.name as usize).as_str(), SK_FUNC);
        if pk.syms[s as usize].kind != SK_FUNC || pk.syms[s as usize].def != NONE {
            continue;
        }
        let mut b = f.body.compact();
        if (f.flags & HELD_OK) != 0 {
            for i in 0..f.refs.len() {
                let h = *f.refs.at(i);
                let rs = pk.symbol(rec.names.at(h.name as usize).as_str(), h.kind);
                if h.ext {
                    pk.syms.index_mut(rs as usize).ext = true;
                }
                if h.sig != NONE && pk.syms[rs as usize].sig == NONE {
                    pk.decls.push(rec.decls.at(h.sig as usize).compact());
                    pk.syms.index_mut(rs as usize).sig = pk.decls.len() as u32 - 1;
                }
                b.syms.push(rs);
            }
            for i in 0..b.msgs.len() {
                b.msgs[i] = pk.add_message(rec.names.at(b.msgs[i] as usize).as_str());
            }
            for i in 1..b.lines.len() {
                b.lines.index_mut(i).file = pk.add_file(rec.names.at(b.lines[i].file as usize).as_str());
            }
        }
        pk.bodies.push(b);
        if f.sect != NONE {
            pk.set_section(s, rec.names.at(f.sect as usize).as_str());
        }
        let y = pk.syms.index_mut(s as usize);
        y.def = pk.bodies.len() as u32 - 1;
        y.unit = unit;
        y.own = true;
        y.cold = (f.flags & HELD_COLD) != 0;
        y.always = (f.flags & HELD_ALWAYS) != 0;
        y.sec = (f.flags & HELD_SEC) != 0;
        y.used = y.used || (f.flags & HELD_USED) != 0;
        y.noinline = (f.flags & HELD_NOINLINE) != 0;
        y.internal = (f.flags & HELD_INTERNAL) != 0;
        y.pkg_internal = (f.flags & HELD_PKG_INTERNAL) != 0;
        y.rare_callee = (f.flags & HELD_RARE_CALLEE) != 0;
        y.hot = (f.flags & HELD_HOT) != 0;
        y.no_retain = (f.flags & HELD_NO_RETAIN) != 0;
        pk.held.syms.push(s);
        pk.held.flags.push(f.flags);
        pk.held.pre_insts.push(f.pre_insts);
        pk.held.fx.push(f.fx);
        pk.held.wargs.push(f.wargs);
        pk.held.esc.push(f.esc);
        pk.held.sums.push(
            BodySum {
                fx: f.fx,
                ret_flags: f.ret_flags,
                ret_rel: f.ret_rel,
                wargs: f.wargs,
                esc: f.esc,
                ret_lo: f.ret_lo,
                ret_hi: f.ret_hi,
                rel0: f.rel0,
                rel1: f.rel1,
            },
        );
        pk.held.spans.extend_copy(&f.spans);
        pk.held.span_at.push(pk.held.spans.len() as u32);
        for c in 0..f.calls.len() {
            pk.held.calls.push(pk.symbol(rec.names.at(f.calls[c] as usize).as_str(), SK_FUNC));
        }
        for c in 0..f.pm_calls.len() {
            pk.held.pm_calls.push(pk.symbol(rec.names.at(f.pm_calls[c] as usize).as_str(), SK_FUNC));
        }
        for c in 0..f.emit_refs.len() {
            pk.held.emit_refs.push(pk.symbol(rec.names.at(f.emit_refs[c] as usize).as_str(), SK_FUNC));
        }
        pk.held.at.push(pk.held.calls.len() as u32);
        pk.held.keys.push(f.ka as u128 << 64 | f.kb);
    }
    for q in 0..rec.data.len() {
        let s = define(pk, rec, rec.data.at(q));
        if s == NONE {
            continue;
        }
        let y = pk.syms.index_mut(s as usize);
        y.unit = unit;
        y.own = true;
        pk.held.dsyms.push(s);
    }
    for k in 0..rec.dyns.len() {
        pk.dyn_used.insert(rec.dyns[k]);
    }
    pk.held.data_end = pk.data.len() as u32;
    pk.held.bytes_end = pk.bytes.len() as u32;
    pk.held.relocs_end = pk.relocs.len() as u32;
}

/// Per unit `u` that `want` marks, into `outs[u]`, the record a build without the LIR optimizer keeps of
/// the unit (`add_defs`): the symbols it defines with the facts the other units' code reads of them
/// (`chash::sym_ref`, `Package::defines`): its count, then per symbol its kind, linkage, flags (bit 0
/// `Sym.used`, bit 1 `Sym.ext`, bit 3 `Sym.pkg_internal`, bit 4 `Sym.cold`, bit 5 `Sym.no_retain`),
/// spelling and section spelling (length all ones for its kind's).
pub(package) fn defs(pk: &Package, want: &Vector<bool>, outs: &mut Vector<String>) {
    outs.truncate(0);
    outs.resize_default(want.len());
    let mut cnt = Vector::<u32>::new();
    cnt.resize_default(want.len());
    for s in 0..pk.syms.len() {
        let y = pk.syms[s];
        if y.unit == NONE || y.unit as usize >= want.len() || !want[y.unit as usize] {
            continue;
        }
        let o = outs.index_mut(y.unit as usize);
        o.push_byte(y.kind);
        o.push_byte(y.linkage);
        o.push_byte(
            y.used as u8 | y.ext as u8 << 1 | y.pkg_internal as u8 << 3 | y.cold as u8 << 4 | y.no_retain as u8 << 5,
        );
        def_str(o, pk.spell(y.name));
        if y.sect == NONE {
            def_u32(o, NONE);
        } else {
            def_str(o, pk.spell(y.sect));
        }
        cnt[y.unit as usize] += 1;
    }
    for u in 0..want.len() {
        if want[u] {
            let mut h = String::with_capacity(4 + outs.at(u).len());
            def_u32(&mut h, cnt[u]);
            h.push_string(outs.at(u));
            outs.set(u, h);
        }
    }
}

/// Whether record `img` (`defs`) reads.
pub(package) fn defs_ok(img: str) bool {
    return def_walk(img, |_k: u8, _l: u8, _f: u8, _n: str, _s: str| {});
}

/// Give the symbols record `img` (`defs`, which `defs_ok` read) names unit `unit` and its facts, as the
/// build that lowered the unit gave them: a build that replays the unit's object without the optimizer,
/// which reads no held record (`add`), so the other units' code reads of them what it read then. A symbol
/// no other unit names stays absent.
pub(package) fn add_defs(pk: &mut Package, unit: u32, img: str) {
    let ok = def_walk(
        img,
        |kind: u8, linkage: u8, fl: u8, name: str, sect: str| {
            let s = pk.find_symbol(name);
            if s == NONE || pk.syms[s as usize].kind != kind {
                return;
            }
            if (fl & 4) != 0 {
                pk.set_section(s, sect);
            }
            let y = pk.syms.index_mut(s as usize);
            y.unit = unit;
            y.linkage = linkage;
            y.used = y.used || (fl & 1) != 0;
            y.ext = y.ext || (fl & 2) != 0;
            y.pkg_internal = (fl & 8) != 0;
            y.cold = y.cold || (fl & 16) != 0;
            y.no_retain = (fl & 32) != 0;
        },
    );
    assert(ok, "lir: a definitions record `defs_ok` read does not read");
}

// Each symbol of record `img` (`defs`) to `f`: its kind, linkage, flags (bit 2: it has a section), spelling
// and section spelling; false when the record does not read.
fn def_walk<F: fn(u8, u8, u8, str, str)>(img: str, f: F) bool {
    let mut at: usize = 0;
    let n = def_r32(img, &mut at);
    if n == NONE {
        return false;
    }
    for _ in 0..n {
        if at + 3 > img.len() {
            return false;
        }
        let kind = img.byte_at(at);
        let linkage = img.byte_at(at + 1);
        let fl = img.byte_at(at + 2) & 59;
        at += 3;
        let nl = def_r32(img, &mut at);
        if nl == NONE || at + nl as usize > img.len() {
            return false;
        }
        let name = img.slice(at, at + nl as usize);
        at += nl as usize;
        let sl = def_r32(img, &mut at);
        if sl == NONE {
            f(kind, linkage, fl, name, "");
            continue;
        }
        if at + sl as usize > img.len() {
            return false;
        }
        f(kind, linkage, fl | 4, name, img.slice(at, at + sl as usize));
        at += sl as usize;
    }
    return at == img.len();
}

// `v` into `o`, little-endian.
fn def_u32(o: &mut String, v: u32) {
    for k in 0..4u32 {
        o.push_byte((v >> 8 * k) as u8);
    }
}

// `s` into `o`, after its length.
fn def_str(o: &mut String, s: str) {
    def_u32(o, s.len() as u32);
    o.push_str(s);
}

// The little-endian word of `img` at `*at`, past it; NONE when `img` ends first.
const fn def_r32(img: str, at: &mut usize) u32 {
    if *at + 4 > img.len() {
        *at = img.len() + 1;
        return NONE;
    }
    let mut v: u32 = 0;
    for k in 0..4usize {
        v |= img.byte_at(*at + k) as u32 << 8 * k as u32;
    }
    *at += 4;
    return v;
}
