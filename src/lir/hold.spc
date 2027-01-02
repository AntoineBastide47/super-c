// Per-TU held records for incremental builds: captures what a replayed unit's object contributes
// to optimizing other units (walk facts, post-opt ABI references, inlinable bodies, and constant
// data definitions). Serializes spellings instead of package indices so records load into any
// `Package` and preserve byte-identical output between clean and replayed builds.
import lir::ir as *;
import lir::inline as il;
import lir::run as lrun;
import lir::ocache as oc;
import utils::persist as *;
import ast::ast as ast;
import std::parallel::sync as psync;

/// Serialized symbol reference inside an inlinable held body (`HFunc.refs`).
/// `name` indexes `Rec.names`; `sig` indexes `Rec.decls` or is `NONE`.
@derive(Copy)
pub(package) struct HRef {
    pub(package) name: u32, // string index into `Rec.names`
    pub(package) kind: u8, // `SK_*` symbol kind
    pub(package) ext: bool,
    pub(package) sig: u32, // `Rec.decls` index or `NONE`
}

extend HRef as Persist {}

/// Serialized per-function summary, post-opt ABI references, and optional inlinable body.
/// Captures interprocedural facts (`fx`, `ret_*`, `wargs`, `esc`, `rel0`/`rel1`) and
/// `.opt_cache` key halves (`ka`, `kb`) so replayed TUs match clean builds byte-for-byte.
pub(package) struct HFunc {
    pub(package) name: u32,
    pub(package) flags: u16, // `HELD_*` bitmask (shape, inlinability, ABI/hotness, OC dedup)
    pub(package) pre_insts: u32,
    pub(package) sect: u32, // `Rec.names` index or `NONE`
    pub(package) fx: u8, // `FX_*` interprocedural effect summary
    pub(package) ret_flags: u16,
    pub(package) ret_rel: u32,
    pub(package) wargs: u64, // bitmask of pointer parameters written by the callee
    pub(package) esc: u64, // bitmask of pointer parameters that may escape
    pub(package) ret_lo: i64,
    pub(package) ret_hi: i64,
    pub(package) rel0: u64,
    pub(package) rel1: u64,
    pub(package) spans: Vector<u64>,
    pub(package) calls: Vector<u32>, // direct callees (`Rec.names` indices)
    pub(package) pm_calls: Vector<u32>, // `preserve_most` rare callees in emitted object
    pub(package) emit_refs: Vector<u32>, // non-rare function refs in emitted object
    pub(package) emit_data_refs: Vector<u32>, // `pkg_internal` data refs (e.g. vtables) in emitted object
    pub(package) body: Body, // full body if inlinable and not `HELD_OC_BODY`, else signature-only
    pub(package) refs: Vector<HRef>,
    pub(package) ka: u64, // high 64 bits of `.opt_cache` entry key
    pub(package) kb: u64, // low 64 bits of `.opt_cache` entry key
}

extend HFunc as Persist {}

/// Serialized relocation entry inside `HData.relocs`; `sym` indexes `Rec.names`.
@derive(Copy)
pub(package) struct HReloc {
    pub(package) offset: u32,
    pub(package) sym: u32,
    pub(package) kind: u8,
    pub(package) addend: i64,
}

extend HReloc as Persist {}

/// Serialized global/constant data definition owned by a held TU or reachable from its
/// inlinable bodies (`Rec.free`).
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

/// Per-TU held record serialized by [`Held::write`] and decoded by [`read`].
/// `Held::write` serializes fields explicitly; any field added here must be updated there too.
pub(package) struct Rec {
    pub(package) names: Vector<String>,
    pub(package) funcs: Vector<HFunc>,
    pub(package) data: Vector<HData>,
    pub(package) free: Vector<HData>,
    pub(package) decls: Vector<Body>,
    pub(package) dyns: Vector<u64>,
}

extend Rec as Persist {}

// Undo record for a `Body` moved out of `pk.bodies` during serialization.
// `Held::restore` moves the body back and restores package-local `syms`, `msgs`, and `lines`.
struct Lent {
    func: u32, // index into `sv.rec.funcs`
    body: u32, // index into `pk.bodies`
    syms: Vector<u32>,
    msgs: Vector<u32>,
    files: Vector<u32>,
}

// Per-unit spelling interner and `Rec` builder; maps package string IDs to dense `Rec.names` indices.
struct Saver {
    pub(package) rec: Rec,
    pub(package) names: Vector<u32>, // package string IDs in `Rec.names` order
    pub(package) ids: Map<u32, u32>, // package string ID -> `Rec.names` index
}

extend Saver {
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

/// Pre-partitioned symbol lists per compilation unit built once by [`units`] so parallel
/// [`records`] workers touch disjoint slices of `Package`.
pub(package) struct Units {
    bsym: Vector<u32>, // body index -> owning symbol index (or `NONE`)
    fs: Vector<Vector<u32>>, // per-unit owned function symbol indices
    ds: Vector<Vector<u32>>, // per-unit owned data symbol indices
}

/// In-flight held record that temporarily borrows bodies out of `Package`; call [`Held::restore`]
/// after [`Held::write`] to return them.
pub(package) struct Held {
    sv: Saver,
    lent: Vector<Lent>,
}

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
        if sy.kind == SK_FUNC && sy.synth && sy.linkage == SL_LOCAL {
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

/// Build an in-flight `Held` record for compilation unit `u` from post-optimization state `r`.
/// Captures per-function summaries, exact emitted ABI/liveness refs, inlinable bodies (deduped
/// against `.opt_cache` when unchanged), unit data, and transitive unitless data closures.
/// Borrows bodies from `pk.bodies`; callers must invoke [`Held::restore`] after [`Held::write`].
pub(package) fn record(pk: &mut Package, r: &mut lrun::Run, us: &Units, dead: &Vector<bool>, u: usize) Held {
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
    let mut free = Vector::<u32>::new();
    let mut seen = Set::<u32>::new();
    let mut sigs = Map::<u32, u32>::new();
    let mut lent = Vector::<Lent>::new();
    let mut sig_map = Vector::<u64>::new();
    let mut seen_emit = Set::<u32>::new();
    let mut seen_pm = Set::<u32>::new();
    let mut seen_data = Set::<u32>::new();
    let mut disp_hold = Vector::<u64>::new();
    let mut addr = Vector::<bool>::new();
    // Collect per-function summaries, call graphs, ABI refs, and optional inlinable bodies.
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
            ) | ast::pick(sy.no_pm, HELD_NO_PM, 0u16) | ast::pick(sy.inline_hint, HELD_INLINE_HINT, 0u16),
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
            emit_data_refs: Vector::<u32>::new(),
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
        // Record exact post-opt function references emitted by this body's object so
        // incremental replay preserves `preserve_most` ABI decisions and liveness byte-for-byte.
        // Skip detached own-internal functions that will not be emitted in this unit's object.
        if !(s as usize < dead.len() && dead[s as usize]) {
            seen_emit.clear();
            seen_pm.clear();
            seen_data.clear();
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
                if cy.kind == SK_DATA {
                    if cy.pkg_internal || cy.synth {
                        let nm = sv.name(cy.name);
                        if !seen_data.contains(&nm) {
                            seen_data.insert(nm);
                            f.emit_data_refs.push(nm);
                        }
                    }
                    continue;
                }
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
                    if cy.kind == SK_DATA {
                        if cy.pkg_internal || cy.synth {
                            let nm = sv.name(cy.name);
                            if !seen_data.contains(&nm) {
                                seen_data.insert(nm);
                                f.emit_data_refs.push(nm);
                            }
                        }
                        continue;
                    }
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
            // Also record external/data/pm refs made inside local tier clones of a dispatch stub.
            disp_hold.truncate(0);
            let _ = il::dispatch_of(pk, pb, true, &mut disp_hold);
            for dq in 0..disp_hold.len() {
                let cs = pb.syms[(disp_hold[dq] as u32) as usize];
                let csy = pk.syms[cs as usize];
                if csy.kind != SK_FUNC || csy.linkage != SL_LOCAL || !csy.synth || csy.def == NONE {
                    continue;
                }
                let cb = &pk.bodies[csy.def as usize];
                let mut c_asm = false;
                for ci in 0..cb.insts.len() {
                    let ct = cb.insts[ci];
                    if ct.op == O_ASM {
                        c_asm = true;
                        continue;
                    }
                    if ct.op != O_CALL && ct.op != O_SYMADDR {
                        continue;
                    }
                    let cy = pk.syms[cb.syms[ct.a as usize] as usize];
                    if cy.kind == SK_DATA {
                        if cy.pkg_internal || cy.synth {
                            let nm = sv.name(cy.name);
                            if !seen_data.contains(&nm) {
                                seen_data.insert(nm);
                                f.emit_data_refs.push(nm);
                            }
                        }
                        continue;
                    }
                    if cy.kind != SK_FUNC {
                        continue;
                    }
                    let nm = sv.name(cy.name);
                    if ct.op == O_CALL && cy.rare_callee {
                        if !seen_pm.contains(&nm) {
                            seen_pm.insert(nm);
                            f.pm_calls.push(nm);
                        }
                    } else if !seen_emit.contains(&nm) {
                        seen_emit.insert(nm);
                        f.emit_refs.push(nm);
                    }
                }
                if c_asm {
                    for cx in 0..cb.syms.len() {
                        let cy = pk.syms[cb.syms[cx] as usize];
                        if cy.kind == SK_DATA {
                            if cy.pkg_internal || cy.synth {
                                let nm = sv.name(cy.name);
                                if !seen_data.contains(&nm) {
                                    seen_data.insert(nm);
                                    f.emit_data_refs.push(nm);
                                }
                            }
                            continue;
                        }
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
            }
        }
        // Capture symbol/signature refs and borrow the inlinable body unless `.opt_cache` already holds it.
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
            // `.opt_cache/pack` already stores this exact `main` body under `(f.ka, f.kb)`.
            if r.main_unchanged(pk, k, &b) {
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
    // Serialize unit-owned data, transitive unitless data referenced by inlinable bodies, and dyn hooks.
    for q in 0..us.ds.at(u).len() {
        let hd = sv.data(pk, us.ds.at(u)[q]);
        sv.rec.data.push(hd);
    }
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

// Parallel worker payload for [`records`]; all pointers target disjoint per-unit slots.
struct RecTask {
    pk: *mut Package,
    r: *mut lrun::Run,
    us: *const Units,
    dead: *const Vector<bool>,
    u: usize,
    out: *mut String,
}

// Safety: each task in `records` mutates only its own unit's disjoint bodies, run slots, and
// output slot; all other package fields are read-only during the batch.
unsafe extend RecTask as Send {}

fn rec_task(t: RecTask) {
    // Safety: `t.pk`, `t.r`, `t.us`, `t.dead`, and `t.out` outlive the WaitGroup and target disjoint slots per unit.
    let pk = unsafe &mut *t.pk;
    let mut h = record(pk, unsafe &mut *t.r, unsafe &*t.us, unsafe &*t.dead, t.u);
    let mut w = Writer::new();
    h.write(pk, &mut w);
    h.restore(pk);
    unsafe *t.out = replace(&mut w.buf, String::new());
}

/// Serialize held records for `units` into `outs` (in parallel when `jobs > 1`), restoring all
/// borrowed bodies to `pk`. Units' bodies are disjoint, so output bytes are schedule-independent.
pub(package) fn records(
    pk: &mut Package,
    r: &mut lrun::Run,
    us: &Units,
    dead: &Vector<bool>,
    units: &Vector<u32>,
    outs: &mut Vector<String>,
    jobs: u32,
) {
    outs.truncate(0);
    outs.resize_default(units.len());
    let t0 = RecTask { pk: pk, r: r, us: us, dead: dead, u: 0, out: null };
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

/// Decode a 16-byte-aligned held record `img`, resolving `HELD_OC_BODY` entries from `oc`.
/// Returns `None` if malformed, out of bounds, or missing a referenced `.opt_cache` entry.
/// Safety: if non-null, `oc` must point to a valid `oc::View` for the duration of the call.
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
        // Safety: `oc` was checked non-null above and caller guarantees it points to a valid `oc::View`.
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

fn oc_name(ocv: &oc::View, sid: u32, names: &mut Vector<String>, map: &mut Map<u32, u32>) u32 {
    if let Some(k) = map.get(&sid) {
        return *k;
    }
    let k = names.len() as u32;
    names.push(String::from_str(ocv.spell(sid)));
    map.insert(sid, k);
    return k;
}

const fn valid(rec: &Rec, ptr_bytes: u32) bool {
    let nn = rec.names.len() as u32;
    for q in 0..rec.funcs.len() {
        let f = rec.funcs.at(q);
        let mut ok = f.name < nn;
        for c in 0..f.calls.len() {
            ok = ok && f.calls[c] < nn;
        }
        for c in 0..f.pm_calls.len() {
            ok = ok && f.pm_calls[c] < nn;
        }
        for c in 0..f.emit_refs.len() {
            ok = ok && f.emit_refs[c] < nn;
        }
        for c in 0..f.emit_data_refs.len() {
            ok = ok && f.emit_data_refs[c] < nn;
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

/// Define free data from `rec` (literals not owned by any unit) in `pk` if not yet defined.
/// Call before [`add`] so free definitions stay emitted rather than dropped as held data.
pub(package) fn add_free(pk: &mut Package, rec: &Rec) {
    for q in 0..rec.free.len() {
        let _ = define(pk, rec, rec.free.at(q));
    }
}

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

/// Append `rec`'s bodies and data definitions to `pk` as held items (`Package.held`) after `pk`'s
/// own definitions; symbols already defined in `pk` keep their existing definition.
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
        y.no_pm = (f.flags & HELD_NO_PM) != 0;
        y.inline_hint = (f.flags & HELD_INLINE_HINT) != 0;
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
        for c in 0..f.emit_data_refs.len() {
            pk.held.emit_data_refs.push(pk.symbol(rec.names.at(f.emit_data_refs[c] as usize).as_str(), SK_DATA));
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

/// Serialize minimal symbol-fact records for unoptimized builds (consumed by [`add_defs`]) so
/// other units observe the same `chash::sym_ref` and `Package::defines` facts on TU replay.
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
        let al: u8 = if y.kind == SK_DATA && y.def != NONE && y.def as usize < pk.data.len() {
            pk.data[y.def as usize].align_log2
        } else {
            0
        };
        o.push_byte(al);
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

pub(package) fn defs_ok(img: str) bool {
    return def_walk(img, |_k: u8, _l: u8, _f: u8, _a: u8, _n: str, _s: str| {});
}

pub(package) fn add_defs(pk: &mut Package, unit: u32, img: str) {
    let ok = def_walk(
        img,
        |kind: u8, linkage: u8, fl: u8, al: u8, name: str, sect: str| {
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
            if kind == SK_DATA {
                pk.held.dalign.insert(s, al);
            }
        },
    );
    assert(ok, "lir: a definitions record `defs_ok` read does not read");
}

fn def_walk<F: fn(u8, u8, u8, u8, str, str)>(img: str, f: F) bool {
    let mut at: usize = 0;
    let n = def_r32(img, &mut at);
    if n == NONE {
        return false;
    }
    for _ in 0..n {
        if at + 4 > img.len() {
            return false;
        }
        let kind = img.byte_at(at);
        let linkage = img.byte_at(at + 1);
        let fl = img.byte_at(at + 2) & 59;
        let al = img.byte_at(at + 3);
        at += 4;
        let nl = def_r32(img, &mut at);
        if nl == NONE || at + nl as usize > img.len() {
            return false;
        }
        let name = img.slice(at, at + nl as usize);
        at += nl as usize;
        let sl = def_r32(img, &mut at);
        if sl == NONE {
            f(kind, linkage, fl, al, name, "");
            continue;
        }
        if at + sl as usize > img.len() {
            return false;
        }
        f(kind, linkage, fl | 4, al, name, img.slice(at, at + sl as usize));
        at += sl as usize;
    }
    return at == img.len();
}

fn def_u32(o: &mut String, v: u32) {
    for k in 0..4u32 {
        o.push_byte((v >> 8 * k) as u8);
    }
}

fn def_str(o: &mut String, s: str) {
    def_u32(o, s.len() as u32);
    o.push_str(s);
}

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
