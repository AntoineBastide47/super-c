// Streaming C declaration emitter: renders aggregate forward typedefs, tag enums, closure env
// structs, and struct/union definitions in by-value dependency order. Reads package AST pools and
// instance descriptors only (no name resolution or interning); constructs outside the frozen subset
// are counted in `skipped`/`refused` rather than guessed.
import ast::ast as *;
import emit::mangle as mbe;
import ir::layout as lay;
import ir::interp as iri;
import module::loader as loader;

/// Aggregate declaration to emit; `aty == TYPE_NONE` names a concrete decl, otherwise an anchor
/// `TYPE_INSTANCE` in `amod` binding generic parameters.
pub(package) struct AggItem {
    pub(package) m: ModuleId,
    pub(package) decl: NodeId,
    pub(package) amod: ModuleId,
    pub(package) aty: TypeId,
}

/// Declaration-layer emitter state for one translation unit.
/// `fwd2` holds forward typedefs kept separate from `out` so assembly can replicate them ahead of
/// pointer uses; `chunk_*` records each definition chunk's byte offset, owner module, and C name.
pub(package) struct TuEmit {
    pub(package) pkg: *const loader::Package,
    pub(package) mg: mbe::Mangler,
    pub(package) out: String,
    pub(package) fwd2: String,
    pub(package) skipped: u64, // aggregates outside the frozen subset
    pub(package) refused: u64, // named aggregates whose body failed emission (fatal to build)
    pub(package) env_defined: Vector<u64>, // FNV hashes of closure envs already defined here
    pub(package) emitted: u64,
    pub(package) chunk_off: Vector<u32>,
    pub(package) chunk_own: Vector<ModuleId>,
    pub(package) chunk_enum: Vector<bool>, // payload-less enums (replicated across headers with guards)
    pub(package) chunk_name: String,
    pub(package) chunk_name_end: Vector<u32>,
    state: Map<u64, u64>, // FNV(mangled name) -> 0 absent, 1 in progress, 2 done
    fwds: Map<u64, u64>,
    lay_built: Vector<bool>,
    lay_attrs: Map<u64, u64>, // (module << 32 | owner) -> (align << 1) | packed
    bodies: Vector<String>,
}

extend TuEmit {
    /// Ownership: `pkg` must remain valid and immutable for the lifetime of the returned emitter.
    pub(package) fn new(pkg: *const loader::Package) TuEmit {
        return TuEmit {
            pkg: pkg,
            mg: mbe::Mangler::new(pkg),
            out: String::new(),
            fwd2: String::new(),
            skipped: 0,
            refused: 0,
            emitted: 0,
            chunk_off: Vector::<u32>::new(),
            chunk_own: Vector::<ModuleId>::new(),
            chunk_enum: Vector::<bool>::new(),
            chunk_name: String::new(),
            chunk_name_end: Vector::<u32>::new(),
            env_defined: Vector::<u64>::new(),
            state: Map::<u64, u64>::new(),
            fwds: Map::<u64, u64>::new(),
            lay_built: Vector::<bool>::new(),
            lay_attrs: Map::<u64, u64>::new(),
            bodies: Vector::<String>::new(),
        };
    }

    fn push_chunk(self: &mut Self, body: &String, nm: str, own: ModuleId, is_enum: bool) {
        if body.len() == 0 {
            return;
        }
        self.chunk_off.push(self.out.len() as u32);
        self.chunk_own.push(own);
        self.chunk_enum.push(is_enum);
        self.chunk_name.push_str(nm);
        self.chunk_name_end.push(self.chunk_name.len() as u32);
        self.out.push_string(body);
    }

    const fn p<'a>(self: &Self) &'a loader::Package {
        // Safety: `TuEmit::new` requires `self.pkg` to outlive `self` as a valid immutable Package.
        return unsafe &*self.pkg;
    }

    fn bind_item(self: &mut Self, it: &AggItem) i64 {
        if it.aty == TYPE_NONE {
            return 0;
        }
        let aa = self.p().module_ast_const(it.amod);
        let y = *aa.type_at(it.aty);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return -1;
        }
        let inst = *aa.instance(y.as_data.inst);
        let da = self.p().module_ast_const(it.m);
        let gens = da.ext(it.decl).aggregate.generics;
        if gens.len as u8 > inst.n {
            return -1;
        }
        return self.mg.push_generics(it.m, gens, it.amod, &inst) as i64;
    }

    fn item_name(self: &mut Self, it: &AggItem, out: &mut String) bool {
        if it.aty == TYPE_NONE {
            self.mg.qualified(it.m, self.p().module_ast_const(it.m).ext_name(it.decl), out);
            return true;
        }
        return self.mg.type_name(it.amod, it.aty, out);
    }

    /// Emit `it` and its transitive by-value aggregate dependencies.
    /// Return false only on a by-value cycle (state 1); out-of-subset items increment `skipped`.
    pub(package) fn emit_agg(self: &mut Self, it: &AggItem) bool {
        let mut nm = String::new();
        if !self.item_name(it, &mut nm) {
            self.skipped += 1;
            return true;
        }
        let key = fnv(&nm);
        let st = switch self.state.get(&key) {
            Some(v) => *v,
            None => 0u64,
        };
        if st != 0 {
            return st != 1;
        }
        self.state.insert(key, 1);
        self.emit_fwd(it);
        let nb = self.bind_item(it);
        if nb < 0 {
            self.skipped += 1;
        } else {
            self.agg_chunk(it, &nm, nb as usize);
        }
        self.state.insert(key, 2);
        return true;
    }

    fn agg_chunk(self: &mut Self, it: &AggItem, nm: str, nb: usize) {
        let da = self.p().module_ast_const(it.m);
        let is_enum = da.at_const(it.decl).kind == NodeKind::NODE_ENUM;
        let mut body = self.bodies.pop().unwrap_or(String::new());
        let ok = if is_enum {
            self.enum_body(it, nm, &mut body)
        } else {
            self.struct_body(it, nm, &mut body)
        };
        self.mg.pop_subs(nb);
        if ok {
            self.finish_chunk(&body, nm, it.m, is_enum && !da.enum_has_payload(it.decl));
        } else {
            self.skipped += 1;
            self.refused += 1;
        }
        body.clear();
        self.bodies.push(body);
    }

    fn finish_chunk(self: &mut Self, body: &String, nm: str, own: ModuleId, is_enum: bool) {
        self.push_chunk(body, nm, own, is_enum);
        self.emitted += 1;
    }

    /// Emit by-value dependencies for field type `(pm, t)`; pointers and references emit forward
    /// typedefs only without recursing, and capturing closures define their `_env` struct once.
    pub(package) fn field_dep(self: &mut Self, pm: ModuleId, t: TypeId) bool {
        let mut rm = pm;
        let mut rt = t;
        let mut env: usize = 0;
        if !self.mg.resolve_env(pm, t, &mut rm, &mut rt, &mut env) {
            return false;
        }
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            let dep = AggItem { m: y.module, decl: y.as_data.decl, amod: rm, aty: TYPE_NONE };
            return self.emit_agg(&dep);
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let inst = *a.instance(y.as_data.inst);
            let dep = AggItem { m: inst.module, decl: inst.decl, amod: rm, aty: rt };
            return self.emit_agg(&dep);
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.field_dep(rm, y.as_data.arr.elem);
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
            let mut em2 = rm;
            let mut et2 = y.as_data.elem;
            if self.mg.resolve(rm, y.as_data.elem, &mut em2, &mut et2) {
                let e = *self.p().module_ast_const(em2).type_at(et2);
                if e.kind == TypeKind::TYPE_STRUCT || e.kind == TypeKind::TYPE_ENUM {
                    self.emit_fwd(&AggItem { m: e.module, decl: e.as_data.decl, amod: em2, aty: TYPE_NONE });
                } else if e.kind == TypeKind::TYPE_INSTANCE {
                    let inst = *self.p().module_ast_const(em2).instance(e.as_data.inst);
                    self.emit_fwd(&AggItem { m: inst.module, decl: inst.decl, amod: em2, aty: et2 });
                }
            }
            return true;
        }
        if y.kind == TypeKind::TYPE_FUNCTION {
            let ca = self.p().module_ast_const(y.module);
            if let Some(cf) = ca.closure_fact_ref(y.as_data.decl) {
                if cf.ncaps != 0 {
                    let cf_val = *cf;
                    let caps = ca.caps_slice(&cf_val);
                    let h0 = self.mg.hide_from(env, rm, rt);
                    let mut nm = String::new();
                    if !self.mg.closure_sym_ty(rm, &y, &mut nm) {
                        self.mg.unhide(h0);
                        return false;
                    }
                    nm.push_str("_env");
                    let key = fnv(&nm);
                    let st = switch self.state.get(&key) {
                        Some(v) => *v,
                        None => 0u64,
                    };
                    if st != 0 {
                        self.mg.unhide(h0);
                        return st != 1;
                    }
                    self.state.insert(key, 1);
                    self.env_defined.push(key);
                    self.fwd2.push_str("typedef struct ");
                    self.fwd2.push_str(&nm);
                    self.fwd2.push_str(" ");
                    self.fwd2.push_str(&nm);
                    self.fwd2.push_str(";\n");
                    let mut body = String::from_str("struct ");
                    body.push_str(&nm);
                    body.push_str(" { ");
                    let cn = self.mg.push_closure_subs(rm, &y);
                    let mut ok = true;
                    let mut cmat: usize = 0;
                    for k in 0..cf_val.ncaps {
                        let cty = caps[k as usize].ty;
                        if cty == TYPE_NONE {
                            ok = false;
                            break;
                        }
                        if self.mg.is_zst(y.module, cty) {
                            continue;
                        }
                        cmat += 1;
                        if !self.field_dep(y.module, cty) {
                            ok = false;
                            break;
                        }
                        let csp = caps[k as usize].name;
                        let mut cnm = String::new();
                        self.mg.ident(y.module, csp, &mut cnm);
                        if !self.mg.env_field(y.module, cty, &cnm, &cf_val, k, &mut body) {
                            ok = false;
                            break;
                        }
                        body.push_str("; ");
                    }
                    if cn != 0 {
                        self.mg.pop_subs(cn);
                    }
                    self.mg.unhide(h0);
                    // All captures are ZST: C forbids empty structs, so emit a 1-byte placeholder for the env pointer.
                    if cmat == 0 {
                        body.push_str("unsigned char _sc_zenv; ");
                    }
                    body.push_str("};\n");
                    if ok {
                        self.finish_chunk(&body, &nm, y.module, false);
                    } else {
                        self.skipped += 1;
                        self.refused += 1;
                    }
                    self.state.insert(key, 2);
                }
            }
            return true;
        }
        return true;
    }

    fn layout_attrs(self: &mut Self, m: ModuleId, decl: NodeId) u64 {
        if self.lay_built.len() == 0 {
            self.lay_built.resize_default(self.p().modules.len());
        }
        if !self.lay_built[m as usize] {
            self.lay_built.set(m as usize, true);
            let a = self.p().module_ast_const(m);
            for i in 0..a.attrs.len() {
                let at = a.attrs.at(i);
                let packed = at.kind == AttrKind::ATTR_PACKED as u8;
                if !packed && at.kind != AttrKind::ATTR_ALIGN as u8 {
                    continue;
                }
                let k = m as u64 << 32 | at.owner as u64;
                let mut al = at.arg as u64;
                if !packed && at.expr {
                    let av = a.attr_value(at.owner, AttrKind::ATTR_ALIGN);
                    if !av.ok {
                        continue;
                    }
                    al = av.v;
                }
                let old = switch self.lay_attrs.get(&k) {
                    Some(v) => *v,
                    None => 0u64,
                };
                self.lay_attrs.insert(
                    k,
                    if packed {
                        old | 1
                    } else {
                        al << 1 | old & 1
                    },
                );
            }
        }
        return switch self.lay_attrs.get(&(m as u64 << 32 | decl as u64)) {
            Some(v) => *v,
            None => 0u64,
        };
    }

    fn struct_body(self: &mut Self, it: &AggItem, nm: str, body: &mut String) bool {
        let da = self.p().module_ast_const(it.m);
        if da.ext_agg(it.decl).is_extern {
            return true;
        }
        let is_union = da.ext_agg(it.decl).is_union;
        let is_tuple = da.ext_agg(it.decl).is_tuple;
        let ms = da.ext(it.decl).aggregate.members;
        let la = self.layout_attrs(it.m, it.decl);
        let packed = (la & 1) != 0;
        let mut align_attr = la >> 1;
        // `std::int::Int<128>` and `UInt<128>` match C `__int128` 16-byte alignment.
        if !packed && align_attr < 16 {
            let pth = self.p().modules.at(it.m as usize).path.as_str();
            if pth == "__std::int" || pth == "std::int" {
                let sp = da.at_const(da.ext_name(it.decl)).as_data.name.text;
                let dnm = self.p().modules.at(it.m as usize).source.as_str().slice(sp.start as usize, sp.end as usize);
                if (dnm == "Int" || dnm == "UInt") && nm.ends_with("__128") {
                    align_attr = 16;
                }
            }
        }
        // Elide zero-sized and `void` fields (`keep`: 0 elided, 1 stored, 2 non-field); an all-ZST
        // struct gets only a forward typedef. Over-aligned elided fields trigger `zst_pad_plan`.
        let mut keep = Vector::<u8>::new();
        let mut mat: usize = 0;
        let mut zalign_hi = false;
        for i in 0..ms.len {
            let fid = da.list(ms)[i as usize];
            if !is_tuple && da.at_const(fid).kind != NodeKind::NODE_FIELD {
                keep.push(2);
                continue;
            }
            let fty = da.member_ty(fid);
            if fty == TYPE_NONE {
                return false;
            }
            if self.mg.is_zst(it.m, fty) || (self.mg.zclass(it.m, fty) & 4) != 0 {
                keep.push(0);
                if !packed && !zalign_hi {
                    let lo9 = self.mg.layout_sub(it.m, fty);
                    zalign_hi = lo9.ok && lo9.align > 1;
                }
            } else {
                keep.push(1);
                mat += 1;
            }
        }
        if mat == 0 {
            return true;
        }
        let mut order = Vector::<u32>::new();
        if !self.member_order(it, ms, is_tuple, self.mg.lay.ordered_prefix(it.m, it.decl), packed, &mut order) {
            return false;
        }
        let mut pads = Vector::<u64>::new();
        let mut tail_pad: u64 = 0;
        let mut force_align: u64 = 0;
        if zalign_hi && !self.zst_pad_plan(
            it,
            &keep,
            &order,
            is_union,
            align_attr,
            &mut pads,
            &mut tail_pad,
            &mut force_align,
        ) {
            return false;
        }
        let kw = mbe::if_s(is_union, "union ", "struct ");
        body.push_str(kw);
        if packed {
            body.push_str("__attribute__((packed)) ");
        }
        if align_attr != 0 {
            body.push_str("__attribute__((aligned(");
            body.push_u64(align_attr);
            body.push_str("))) ");
        }
        body.push_str(nm);
        body.push_str(" {\n");
        let mut mi: usize = 0;
        for oi in 0..order.len() {
            let i = order[oi];
            if keep[i as usize] != 1 {
                continue;
            }
            let fid = da.list(ms)[i as usize];
            let fty = da.member_ty(fid);
            if !self.field_dep(it.m, fty) {
                return false;
            }
            if mi < pads.len() && pads[mi] != 0 {
                body.push_str("  unsigned char _sc_pad");
                body.push_u64(mi as u64);
                body.push_str("[");
                body.push_u64(pads[mi]);
                body.push_str("];\n");
            }
            let mut fnm = String::new();
            if is_tuple {
                fnm.push_str("_");
                fnm.push_u64(i);
            } else {
                self.mg.ident(it.m, da.at_const(da.at_const(fid).as_data.field.name).as_data.name.text, &mut fnm);
            }
            body.push_str("  ");
            if mi == 0 && force_align != 0 {
                body.push_str("_Alignas(");
                body.push_u64(force_align);
                body.push_str(") ");
            }
            if !self.mg.ctype(it.m, fty, &fnm, body) {
                return false;
            }
            body.push_str(";\n");
            mi += 1;
        }
        if tail_pad != 0 {
            body.push_str("  unsigned char _sc_padt[");
            body.push_u64(tail_pad);
            body.push_str("];\n");
        }
        body.push_str("};\n");
        return true;
    }

    fn member_order(
        self: &mut Self,
        it: &AggItem,
        ms: NodeList,
        all: bool,
        prefix: u32,
        packed: bool,
        out: &mut Vector<u32>,
    ) bool {
        let da = self.p().module_ast_const(it.m);
        let mut v = Vector::<lay::MemberAt>::new();
        for i in 0..ms.len {
            let fid = da.list(ms)[i as usize];
            if !all && da.at_const(fid).kind != NodeKind::NODE_FIELD {
                continue;
            }
            let mut at = lay::MemberAt { pos: i, size: 0, align: 1, off: 0 };
            if prefix != lay::ORDER_ALL && (self.mg.zclass(it.m, da.member_ty(fid)) & 4) == 0 {
                let lo = self.mg.layout_sub(it.m, da.member_ty(fid));
                if !lo.ok {
                    return false;
                }
                at.size = lo.size;
                at.align = if packed {
                    1
                } else {
                    lo.align
                };
            }
            v.push(at);
        }
        lay::sort_members(&mut v, 0, prefix);
        for k in 0..v.len() {
            out.push(v[k].pos);
        }
        return true;
    }

    // Dual layout walk when an elided ZST field has alignment > 1: compare semantic offsets of all
    // fields against C offsets of stored fields and emit explicit pads + `_Alignas` on divergence.
    fn zst_pad_plan(
        self: &mut Self,
        it: &AggItem,
        keep: &Vector<u8>,
        order: &Vector<u32>,
        is_union: bool,
        align_attr: u64,
        pads: &mut Vector<u64>,
        tail_pad: &mut u64,
        force_align: &mut u64,
    ) bool {
        let da = self.p().module_ast_const(it.m);
        let ms = da.ext(it.decl).aggregate.members;
        let mut soff: u64 = 0;
        let mut moff: u64 = 0;
        let mut samax: u64 = 1;
        let mut mamax: u64 = 1;
        let mut ssize: u64 = 0;
        let mut msize: u64 = 0;
        let mut diverged = false;
        for oi in 0..order.len() {
            let i = order[oi];
            let fid = da.list(ms)[i as usize];
            let fty = da.member_ty(fid);
            let lo = self.mg.layout_sub(it.m, fty);
            if !lo.ok {
                return false;
            }
            if is_union {
                if lo.size > ssize {
                    ssize = lo.size;
                }
                if lo.align > samax {
                    samax = lo.align;
                }
                if keep[i as usize] == 1 {
                    if lo.size > msize {
                        msize = lo.size;
                    }
                    if lo.align > mamax {
                        mamax = lo.align;
                    }
                }
                continue;
            }
            soff = (soff + lo.align - 1) / lo.align * lo.align;
            if keep[i as usize] == 1 {
                moff = (moff + lo.align - 1) / lo.align * lo.align;
                if moff != soff {
                    diverged = true;
                    pads.push(soff - moff);
                    moff = soff;
                } else {
                    pads.push(0);
                }
                moff += lo.size;
                if lo.align > mamax {
                    mamax = lo.align;
                }
            }
            soff += lo.size;
            if lo.align > samax {
                samax = lo.align;
            }
        }
        if align_attr > samax {
            samax = align_attr;
        }
        if align_attr > mamax {
            mamax = align_attr;
        }
        if is_union {
            soff = ssize;
            moff = msize;
        }
        let stotal = (soff + samax - 1) / samax * samax;
        let mtotal = (moff + mamax - 1) / mamax * mamax;
        if !diverged && stotal == mtotal && samax == mamax {
            pads.truncate(0);
            return true;
        }
        *force_align = samax;
        if is_union {
            *tail_pad = stotal;
        } else if stotal > moff {
            *tail_pad = stotal - moff;
        }
        return true;
    }

    fn enum_body(self: &mut Self, it: &AggItem, nm: str, body: &mut String) bool {
        let da = self.p().module_ast_const(it.m);
        if da.ext_agg(it.decl).is_extern {
            return true;
        }
        let ms = da.ext(it.decl).aggregate.members;
        let has_payload = da.enum_has_payload(it.decl);
        let mut q = String::new();
        self.mg.qualified(it.m, da.ext_name(it.decl), &mut q);
        body.push_str(mbe::if_s(has_payload, "#ifndef SUPER_ENUMTAG_", "#ifndef SUPER_ENUM_"));
        body.push_string(&q);
        body.push_str("\n");
        body.push_str(mbe::if_s(has_payload, "#define SUPER_ENUMTAG_", "#define SUPER_ENUM_"));
        body.push_string(&q);
        let bi = if has_payload {
            0u8
        } else {
            lay::bare_int(self.p(), it.m, it.decl)
        };
        let small = bi != 0 && (bi & ~ENUM_INT_SIGNED) < 4;
        body.push_str(mbe::if_s(small, "\nenum { ", "\ntypedef enum { "));
        let mut first = true;
        let mut cur: i64 = 0 - 1;
        for i in 0..ms.len {
            let vid = da.list(ms)[i as usize];
            if da.at_const(vid).kind != NodeKind::NODE_VARIANT {
                continue;
            }
            if !first {
                body.push_str(", ");
            }
            first = false;
            self.mg.enum_tag(it.m, it.decl, vid, body);
            if da.at_const(vid).as_data.variant.value == NODE_NONE {
                cur += 1;
                continue;
            }
            let cev = self.p().cir as *mut iri::Interp;
            // Safety: non-null `Package.cir` points to the live const interpreter during emission.
            if cev == null || !unsafe (*cev).discr(it.m, vid, cur, &mut cur) {
                return false;
            }
            body.push_str(" = ");
            body.push_i64(cur);
        }
        if small {
            body.push_str(" };\ntypedef ");
            body.push_str(mbe::if_s((bi & ENUM_INT_SIGNED) != 0, "int", "uint"));
            body.push_str(mbe::if_s((bi & ~ENUM_INT_SIGNED) == 1, "8_t ", "16_t "));
        } else {
            body.push_str(" } ");
        }
        body.push_string(&q);
        if has_payload {
            body.push_str("Tag");
        }
        body.push_str(";\n#endif\n");
        if !has_payload {
            return true;
        }
        body.push_str("struct ");
        body.push_str(nm);
        body.push_str(" {\n");
        let mut ns = NODE_NONE;
        let mut nn = NODE_NONE;
        let nk = self.mg.niche(it.m, it.decl, &mut ns, &mut nn);
        if nk.kind == lay::NK_NONE {
            if da.enum_tag_is_byte(it.decl) {
                body.push_str("  uint8_t tag;\n");
            } else {
                body.push_str("  ");
                body.push_string(&q);
                body.push_str("Tag tag;\n");
            }
        }
        // Buffer the payload union: if all variant payloads are ZST, omit the union (C forbids empty unions).
        let hold = body.len();
        body.push_str("  union {\n");
        let mut upay: usize = 0;
        for i in 0..ms.len {
            let vid = da.list(ms)[i as usize];
            let vn = da.at_const(vid);
            if vn.kind != NodeKind::NODE_VARIANT || vn.as_data.variant.payload.len == 0 {
                continue;
            }
            let pl = vn.as_data.variant.payload;
            let mut vmat: usize = 0;
            for k in 0..pl.len {
                let pid = da.list(pl)[k as usize];
                let pty = da.member_ty(pid);
                if pty == TYPE_NONE {
                    return false;
                }
                if !self.mg.is_zst(it.m, pty) {
                    vmat += 1;
                }
            }
            if vmat == 0 {
                continue;
            }
            upay += 1;
            let mut order = Vector::<u32>::new();
            if !self.member_order(it, pl, true, self.mg.lay.payload_prefix(it.m, it.decl, pl), false, &mut order) {
                return false;
            }
            body.push_str("    struct { ");
            for oi in 0..order.len() {
                let k = order[oi];
                let pid = da.list(pl)[k as usize];
                let pty = da.member_ty(pid);
                if self.mg.is_zst(it.m, pty) {
                    continue;
                }
                if !self.field_dep(it.m, pty) {
                    return false;
                }
                let mut fnm = String::new();
                if vn.as_variant().struct_payload && da.at_const(pid).kind == NodeKind::NODE_FIELD {
                    self.mg.ident(it.m, da.at_const(da.at_const(pid).as_data.field.name).as_data.name.text, &mut fnm);
                } else {
                    fnm.push_str("_");
                    fnm.push_u64(k);
                }
                if !self.mg.ctype(it.m, pty, &fnm, body) {
                    return false;
                }
                body.push_str("; ");
            }
            body.push_str("} ");
            self.mg.ident(it.m, da.at_const(vn.as_data.variant.name).as_data.name.text, body);
            body.push_str(";\n");
        }
        if upay == 0 {
            body.truncate(hold);
            body.push_str("};\n");
            return true;
        }
        if nk.kind == lay::NK_BOOL {
            body.push_str("    uint8_t __sc_niche;\n");
        }
        body.push_str("  } payload;\n};\n");
        return true;
    }

    pub(package) fn emit_fwd(self: &mut Self, it: &AggItem) {
        let mut nm = String::new();
        if !self.item_name(it, &mut nm) {
            return;
        }
        self.emit_fwd_named(it.m, it.decl, &nm);
    }

    fn emit_fwd_named(self: &mut Self, m: ModuleId, decl: NodeId, nm: str) {
        let da = self.p().module_ast_const(m);
        let n = da.at_const(decl);
        if da.ext_agg(decl).is_extern {
            return;
        }
        let fk = fnv(nm);
        switch self.fwds.get(&fk) {
            Some(_v) => {
                return;
            },
            None => {},
        }
        self.fwds.insert(fk, 1);
        if n.kind == NodeKind::NODE_ENUM {
            if !da.enum_has_payload(decl) {
                return;
            }
        }
        let kw = mbe::if_s(n.kind != NodeKind::NODE_ENUM && da.ext_agg(decl).is_union, "union", "struct");
        self.fwd2.push_str("typedef ");
        self.fwd2.push_str(kw);
        self.fwd2.push_str(" ");
        self.fwd2.push_str(nm);
        self.fwd2.push_str(" ");
        self.fwd2.push_str(nm);
        self.fwd2.push_str(";\n");
    }

    pub(package) fn mark_env_done(self: &mut Self, h: u64) {
        self.state.insert(h, 2);
    }
    pub(package) fn env_done(self: &Self, h: u64) bool {
        return switch self.state.get(&h) {
            Some(v) => *v == 2,
            None => false,
        };
    }

    /// Emit an instance aggregate directly from its `TyInstance` descriptor when no anchor `TypeId` exists.
    pub(package) fn emit_agg_inst(self: &mut Self, pm: ModuleId, inst0: TyInstance) bool {
        let inst = &inst0;
        let mut nm = String::new();
        if !self.mg.inst_type_name(pm, inst, &mut nm) {
            self.skipped += 1;
            return true;
        }
        let key = fnv(&nm);
        let st = switch self.state.get(&key) {
            Some(v) => *v,
            None => 0u64,
        };
        if st != 0 {
            return st != 1;
        }
        let gens = self.p().module_ast_const(inst.module).ext(inst.decl).aggregate.generics;
        if gens.len as u8 > inst.n {
            self.skipped += 1;
            return true;
        }
        self.state.insert(key, 1);
        self.emit_fwd_named(inst.module, inst.decl, &nm);
        let nb = self.mg.push_generics(inst.module, gens, pm, inst);
        let it = AggItem { m: inst.module, decl: inst.decl, amod: pm, aty: TYPE_NONE };
        self.agg_chunk(&it, &nm, nb);
        self.state.insert(key, 2);
        return true;
    }
}
