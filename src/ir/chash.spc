// Canonical content hashes of lowered `CoreBody`s for incremental proof-cache invalidation.
// Hashes are invariant to module load order (`ModuleId`), local `TypeId` numbering, and source byte
// offsets (`Span`), so edits invalidate only modules whose lowered IR or contract surface changed.
import ast::ast as *;
import ir::core as ir;
import lexer::token as tok;
import module::loader as loader;

const BASIS: u64 = 0xCBF29CE484222325u64;

const fn mix(h: u64, v: u64) u64 {
    let mut z = (h ^ v).wrapping_add(0x9E3779B97F4A7C15u64);
    z = (z ^ z >> 30).wrapping_mul(0xBF58476D1CE4E5B9u64);
    z = (z ^ z >> 27).wrapping_mul(0x94D049BB133111EBu64);
    return z ^ z >> 31;
}

const fn mix_str(mut h: u64, s: str) u64 {
    h = mix(h, s.len() as u64);
    let mut i: usize = 0;
    while i < s.len() {
        h = (h ^ s.byte_at(i) as u64).wrapping_mul(0x100000001b3u64);
        i += 1;
    }
    return h;
}

const fn mix_span_text(h: u64, src: str, sp: tok::Span) u64 {
    if sp.start <= sp.end && sp.end as usize <= src.len() {
        return mix_str(h, src.slice(sp.start as usize, sp.end as usize));
    }
    return mix(h, 0);
}

/// Flat `(module, node) -> sym_id` table (`0` if absent), indexed by `mod_off[m] + node`.
/// Invariant to `NodeId` shifts across unrelated edits; avoids per-declaration hash-map lookups.
pub(package) struct SymTable {
    pub(package) mod_off: Vector<u32>,
    pub(package) mod_len: Vector<u32>,
    pub(package) sids: Vector<u64>,
}

extend SymTable {
    pub(package) const fn new() SymTable {
        return SymTable { mod_off: Vector::<u32>::new(), mod_len: Vector::<u32>::new(), sids: Vector::<u64>::new() };
    }

    pub(package) const fn get(self: &SymTable, m: usize, node: u32) u64 {
        if m >= self.mod_len.len() || node >= self.mod_len[m] {
            return 0;
        }
        return self.sids[(self.mod_off[m] + node) as usize];
    }

    pub(package) const fn get_dk(self: &SymTable, dk: u64) u64 {
        return self.get((dk >> 32) as usize, (dk & 0xFFFFFFFF) as u32);
    }

    /// Build the reverse map (`sym_id -> (module << 32) | node`), called lazily when `@id` cache reads occur.
    pub(package) fn build_rev(self: &SymTable) Map<u64, u64> {
        let mut rev = Map::<u64, u64>::new();
        let nm = self.mod_len.len();
        for m in 0..nm {
            let off = self.mod_off[m] as usize;
            let len = self.mod_len[m] as usize;
            let mhi = m as u64 << 32;
            for node in 1..len {
                let sid = self.sids[off + node];
                if sid != 0 {
                    rev.insert(sid, mhi | node as u64);
                }
            }
        }
        return rev;
    }
}

/// Append one module's canonical symbol IDs into `out_sids` and return its slot count (`decl_end`).
pub(package) fn build_sym_mod(a: &Ast, src: str, mh: u64, out_sids: &mut Vector<u64>) u32 {
    let nb = pick(a.decl_end != 0, a.decl_end as usize, a.nodes.len());
    let base_off = out_sids.len();
    out_sids.resize_default(base_off + nb);
    let mut owner_h = Vector::<u64>::new();
    owner_h.resize_default(nb);
    let mut seen = Map::<u64, u32>::new();
    for id in 1..nb {
        let nid = id as NodeId;
        let nd = a.at_const(nid);
        if nd.kind == NodeKind::NODE_EXTEND {
            let ex = unsafe a.ext(nid).extend_def;
            let mut oh = mix(mh, 0x4558545F3031u64);
            if ex.target_type != NODE_NONE {
                oh = mix_span_text(oh, src, a.at_const(ex.target_type).span);
            }
            if ex.interface_type != NODE_NONE {
                oh = mix_span_text(oh, src, a.at_const(ex.interface_type).span);
            }
            for j in 0..ex.items.len {
                let mid = a.list(ex.items)[j as usize];
                if mid as usize < nb {
                    owner_h.set(mid as usize, oh);
                }
            }
        } else if nd.kind == NodeKind::NODE_INTERFACE {
            let it = a.ext(nid).interface_def;
            let mut oh = mix(mh, 0x4946435F3031u64);
            let inm = a.item_name(nid);
            if inm != NODE_NONE {
                oh = mix_span_text(oh, src, a.at_const(inm).as_data.name.text);
            }
            for j in 0..it.items.len {
                let mid = a.list(it.items)[j as usize];
                if mid as usize < nb {
                    owner_h.set(mid as usize, oh);
                }
            }
        }
    }
    for id in 1..nb {
        let nid = id as NodeId;
        let nd = a.at_const(nid);
        let nm = a.item_name(nid);
        let mut nsp = tok::Span { start: 0, end: 0 };
        if nm != NODE_NONE && a.valid(nm) && a.at_const(nm).kind == NodeKind::NODE_IDENTIFIER {
            nsp = a.at_const(nm).as_data.name.text;
        } else if nd.kind == NodeKind::NODE_LET {
            let sn = nd.as_data.let_stmt.name;
            if sn != NODE_NONE && a.valid(sn) && a.at_const(sn).kind == NodeKind::NODE_IDENTIFIER {
                nsp = a.at_const(sn).as_data.name.text;
            }
        } else {
            continue;
        }
        if nsp.end <= nsp.start {
            continue;
        }
        let oh = owner_h[id];
        let base = mix_span_text(mix(mix(mh, nd.kind as u64), oh), src, nsp);
        let ord = seen.get(&base).map(|x: &u32| *x).unwrap_or(0);
        seen.insert(base, ord + 1);
        let sid = mix(base, ord) | 1;
        out_sids.set(base_off + id, sid);
    }
    return nb as u32;
}

/// Build a flat `SymTable` across all modules in `p`, reusing `p.carry.prove_sids` for prelude
/// modules when `pre_n > 0`.
pub(package) fn build_sym_table(p: &loader::Package, mh_id: &Vector<u64>, pre_n: usize) SymTable {
    let n = p.modules.len();
    let mut out = SymTable::new();
    out.mod_off.reserve(n);
    out.mod_len.reserve(n);
    let mut start_m: usize = 0;
    if pre_n > 0 && pre_n <= n && p.carry.prove_sym_off.len() == pre_n && p.carry.prove_sym_len.len() == pre_n {
        out.mod_off.extend_copy(&p.carry.prove_sym_off);
        out.mod_len.extend_copy(&p.carry.prove_sym_len);
        out.sids.extend_copy(&p.carry.prove_sids);
        start_m = pre_n;
    }
    for m in start_m..n {
        out.mod_off.push(out.sids.len() as u32);
        if !p.modules.at(m).has_ast {
            out.mod_len.push(0);
            continue;
        }
        let a = p.module_ast_const(m as ModuleId);
        let src = p.modules.at(m).source.as_str();
        let mh = if m < mh_id.len() {
            mh_id[m]
        } else {
            m as u64
        };
        let nb = build_sym_mod(a, src, mh, &mut out.sids);
        out.mod_len.push(nb);
    }
    return out;
}

/// Hash all non-function declarations and struct invariants of module `m`, invariant to edits of
/// top-level functions, lemmas, or non-invariant `extend` methods.
pub(package) fn nonfn_mod_hash(p: &loader::Package, m: usize) u64 {
    if m >= p.modules.len() || !p.modules.at(m).has_ast {
        return 0;
    }
    let a = p.module_ast_const(m as ModuleId);
    if a.root == NODE_NONE || !a.valid(a.root) || a.at_const(a.root).kind != NodeKind::NODE_PROGRAM {
        return 0;
    }
    let src = p.modules.at(m).source.as_str();
    let items = a.at_const(a.root).as_data.program.items;
    let mut h = BASIS ^ 0x4E4F4E464E5F3031u64;
    for j in 0..items.len {
        let id = a.list(items)[j as usize];
        if !a.valid(id) {
            continue;
        }
        let nd = a.at_const(id);
        if nd.kind == NodeKind::NODE_FUNCTION {
            let sp = nd.span;
            if sp.end >= sp.start + 9 && sp.end as usize <= src.len() && src.slice(
                sp.start as usize,
                sp.start as usize + 9,
            ) == "invariant" {
                h = mix_span_text(mix(h, 0x494E565F464Eu64), src, sp);
            }
            continue;
        }
        if nd.kind == NodeKind::NODE_EXTEND {
            let ex = a.ext_extend(id);
            h = mix(h, 0x4558545F484452u64 | ex.is_unsafe as u64 << 56);
            if ex.target_type != NODE_NONE {
                h = mix_span_text(h, src, a.at_const(ex.target_type).span);
            }
            if ex.interface_type != NODE_NONE {
                h = mix_span_text(h, src, a.at_const(ex.interface_type).span);
            }
            for k in 0..ex.items.len {
                let mid = a.list(ex.items)[k as usize];
                if !a.valid(mid) {
                    continue;
                }
                let mnd = a.at_const(mid);
                if mnd.kind == NodeKind::NODE_FUNCTION {
                    let sp = mnd.span;
                    if sp.end >= sp.start + 9 && sp.end as usize <= src.len() && src.slice(
                        sp.start as usize,
                        sp.start as usize + 9,
                    ) == "invariant" {
                        h = mix_span_text(mix(h, 0x494E565F4558u64), src, sp);
                    }
                } else {
                    h = mix_span_text(mix(h, mnd.kind as u64), src, mnd.span);
                }
            }
            continue;
        }
        h = mix_span_text(mix(h, nd.kind as u64), src, nd.span);
    }
    return h;
}

pub(package) const fn def_key(mh_id: &Vector<u64>, sym_map: *const SymTable, d: DefId) u64 {
    if d.node == NODE_NONE {
        return 0;
    }
    if sym_map != null && (d.node & NODE_BODY) == 0 {
        let s = unsafe (*sym_map).get(d.module as usize, d.node);
        if s != 0 {
            return s;
        }
    }
    let mh = if d.module as usize < mh_id.len() {
        mh_id[d.module as usize]
    } else {
        d.module as u64
    };
    return mix(mh, d.node);
}

fn ty_hash_rec(
    p: &loader::Package,
    m: ModuleId,
    t: TypeId,
    mh_id: &Vector<u64>,
    sym_map: *const SymTable,
    cache: &mut Map<u32, u64>,
    depth: u32,
) u64 {
    if t == TYPE_NONE || depth > 32 {
        return 0xFF;
    }
    if let Some(v) = cache.get(&t) {
        return *v;
    }
    if m as usize >= p.modules.len() || !p.modules.at(m as usize).has_ast {
        return mix(0x54595F4348415348u64, t) | 1;
    }
    let a = p.module_ast_const(m);
    let ty = *a.type_at(t);
    let k = ty.kind;
    let mut h = mix(mix(0x54595F4348415348u64, k as u64), ty.qualifier);
    if k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_SLICE {
        h = mix(h, ty_hash_rec(p, m, ty.as_data.elem, mh_id, sym_map, cache, depth + 1));
    } else if ty.arr_sym() {
        h = mix(h, ty_hash_rec(p, m, ty.as_data.arr.len, mh_id, sym_map, cache, depth + 1));
        h = mix(h, ty_hash_rec(p, m, ty.as_data.arr.elem, mh_id, sym_map, cache, depth + 1));
    } else if k == TypeKind::TYPE_ARRAY {
        h = mix(mix(h, ty.as_data.arr.len), ty_hash_rec(p, m, ty.as_data.arr.elem, mh_id, sym_map, cache, depth + 1));
    } else if ty.fn_sig() {
        let nr = a.sig_len(&ty, true);
        let np = a.sig_len(&ty, false);
        let nl = a.sig_lt_len(&ty);
        h = mix(h, nr as u64 | np as u64 << 24 | nl as u64 << 48);
        for i in 0..nr {
            h = mix(h, ty_hash_rec(p, m, a.sig_at(&ty, true, i), mh_id, sym_map, cache, depth + 1));
        }
        for i in 0..np {
            h = mix(h, ty_hash_rec(p, m, a.sig_at(&ty, false, i), mh_id, sym_map, cache, depth + 1));
        }
        for i in 0..nl {
            h = mix(h, a.sig_lt_class(&ty, i));
        }
    } else if k == TypeKind::TYPE_INSTANCE || k == TypeKind::TYPE_DYN || k == TypeKind::TYPE_ASSOC {
        let inst = *a.instance(ty.as_data.inst);
        h = mix(h, def_key(mh_id, sym_map, DefId { module: inst.module, node: inst.decl }));
        h = mix(h, inst.n);
        for i in 0..inst.n {
            h = mix(h, ty_hash_rec(p, m, inst.args[i as usize], mh_id, sym_map, cache, depth + 1));
        }
    } else if k == TypeKind::TYPE_BUILTIN {
        h = mix(h, ty.builtin() as u64);
    } else if k == TypeKind::TYPE_CONST {
        h = mix(h, ty.as_data.value as u64);
    } else if k == TypeKind::TYPE_FIELD_PROJECTION {
        h = mix(h, def_key(mh_id, sym_map, DefId { module: ty.module, node: ty.as_data.proj.binder }));
        h = mix(h, ty_hash_rec(p, m, ty.as_data.proj.owner, mh_id, sym_map, cache, depth + 1));
    } else if k == TypeKind::TYPE_STRUCT || k == TypeKind::TYPE_ENUM || k == TypeKind::TYPE_OPAQUE || k == TypeKind::TYPE_GENERIC || k == TypeKind::TYPE_FUNCTION || k == TypeKind::TYPE_CONST_EXPR {
        h = mix(h, def_key(mh_id, sym_map, DefId { module: ty.module, node: ty.as_data.decl }));
    }
    h = h | 1;
    if depth <= 28 {
        cache.insert(t, h);
    }
    return h;
}

fn ty_key(
    p: &loader::Package,
    m: ModuleId,
    t: TypeId,
    mh_id: &Vector<u64>,
    sym_map: *const SymTable,
    cache: &mut Map<u32, u64>,
) u64 {
    if t == TYPE_NONE {
        return 0;
    }
    if let Some(v) = cache.get(&t) {
        return *v;
    }
    return ty_hash_rec(p, m, t, mh_id, sym_map, cache, 0);
}

fn hash_const(
    p: &loader::Package,
    b: &ir::CoreBody,
    c: ir::Constant,
    mh_id: &Vector<u64>,
    sym_map: *const SymTable,
    tcache: &mut Map<u32, u64>,
    mut h: u64,
) u64 {
    h = mix(mix(h, c.kind), ty_key(p, b.module, c.ty, mh_id, sym_map, tcache));
    if c.kind == ir::CK_INT || c.kind == ir::CK_BOOL || c.kind == ir::CK_FBITS {
        return mix(h, c.val as u64);
    }
    if c.kind == ir::CK_FLOAT || c.kind == ir::CK_STR {
        let sm = if c.item.node != NODE_NONE && c.item.module as usize < p.modules.len() {
            c.item.module
        } else {
            b.module
        };
        return mix_span_text(h, &p.modules.at(sm as usize).source, c.raw);
    }
    if c.kind == ir::CK_WIDE {
        let sm = if c.item.node != NODE_NONE && c.item.module as usize < p.modules.len() {
            c.item.module
        } else {
            b.module
        };
        if sm as usize < p.modules.len() && p.modules.at(sm as usize).has_ast {
            let lits = &p.module_ast_const(sm).wide_lits;
            if c.val >= 0 && c.val as usize < lits.len() {
                let wl = *lits.at(c.val as usize);
                for j in 0..16 {
                    h = mix(h, wl.limbs[j]);
                }
                return h;
            }
        }
        return mix(h, c.val as u64);
    }
    if c.kind == ir::CK_BYTES {
        let st = (c.val as u64 >> 32) as usize;
        let ln = (c.val as u64 & 0xFFFFFFFFu64) as usize;
        h = mix(h, ln as u64);
        if st <= b.bytes.len() && ln <= b.bytes.len() - st {
            for j in 0..ln {
                h = (h ^ b.bytes[st + j] as u64).wrapping_mul(0x100000001b3u64);
            }
        }
        return h;
    }
    if c.kind == ir::CK_ITEM {
        h = mix(h, def_key(mh_id, sym_map, c.item));
        let st = c.targ_start() as usize;
        let ln = c.targ_len() as usize;
        h = mix(h, ln as u64);
        if st <= b.targ_pool.len() && ln <= b.targ_pool.len() - st {
            for j in 0..ln {
                h = mix(h, ty_key(p, b.module, b.targ_pool[st + j], mh_id, sym_map, tcache));
            }
        }
        return h;
    }
    return h;
}

/// Compute the full canonical Core IR hash of `b`, using `tcache` to memoize `TypeId` hashes for `b.module`.
/// Mixes owner identity, prover-relevant attributes, IR tables, CFG blocks/terminators, and contract/range/quantifier
/// metadata while omitting spans and codegen-only flags so proof cache keys stay stable across formatting edits.
pub(package) fn body_hash(
    p: &loader::Package,
    b: &ir::CoreBody,
    mh_id: &Vector<u64>,
    sym_map: *const SymTable,
    tcache: &mut Map<u32, u64>,
) u64 {
    // Header: canonical owner key, arity, body flags, and proof-affecting function attributes.
    let mut h = mix(BASIS, def_key(mh_id, sym_map, b.owner));
    h = mix(h, b.args as u64 | b.returns as u64 << 32);
    // Omit `inst_ticks`: it is a codegen-only preemption flag the prover never reads, so hashing it
    // would invalidate std proof records whenever a build adds or removes `launch`.
    let flags: u64 = b.is_generic as u64 | b.has_reflect as u64 << 1 | b.has_lists as u64 << 2 | b.has_unchecked as u64 << 3 | b.has_zst_cond as u64 << 4 | b.has_uninit_decl as u64 << 5 | b.elaborated as u64 << 6;
    h = mix(h, flags);
    if (b.owner.node & NODE_BODY) == 0 && b.owner.module as usize < p.modules.len() && p.modules.at(
        b.owner.module as usize,
    ).has_ast {
        let a = p.module_ast_const(b.owner.module);
        if a.valid(b.owner.node) && a.at_const(b.owner.node).kind == NodeKind::NODE_FUNCTION {
            let fn_flags = a.ext(b.owner.node).function.flags as u64;
            let mut abits: u64 = fn_flags;
            if a.attr_of(b.owner.node, AttrKind::ATTR_OPAQUE) != null {
                abits |= 1u64 << 8;
            }
            if a.attr_of(b.owner.node, AttrKind::ATTR_PROVE_EXHAUSTIVE) != null {
                abits |= 1u64 << 9;
            }
            if a.attr_of(b.owner.node, AttrKind::ATTR_TRUSTED) != null {
                abits |= 1u64 << 10;
            }
            if a.attr_of(b.owner.node, AttrKind::ATTR_ASSOCIATIVE_MATH) != null {
                abits |= 1u64 << 11;
            }
            if a.attr_of(b.owner.node, AttrKind::ATTR_NORETURN) != null {
                abits |= 1u64 << 12;
            }
            let uattr = a.attr_of(b.owner.node, AttrKind::ATTR_UNSAFE);
            if uattr != null {
                abits |= 1u64 << 13 | (unsafe (*uattr).arg) as u64 << 16;
            }
            h = mix(h, abits);
            let rattr = a.attr_of(b.owner.node, AttrKind::ATTR_REFINES);
            if rattr != null {
                let sp = unsafe (*rattr).str_span;
                let src = p.modules.at(b.owner.module as usize).source.as_str();
                if sp.end as usize <= src.len() && sp.start <= sp.end {
                    h = mix(h, mix_str(0x524546494E4553u64, src.slice(sp.start as usize, sp.end as usize)));
                } else {
                    h = mix(h, 0x524546494E4553u64);
                }
            }
        }
    }

    // Value/expression pools: locals, projections, places, operands, constants, rvalues, and auxiliary pools.
    let nl = b.locals_len();
    h = mix(h, nl as u64);
    for i in 0..nl {
        let l = b.local(i as u32);
        let lf = l.storage as u64 | l.is_mutable as u64 << 8 | l.dkind as u64 << 16;
        h = mix(mix(mix(h, ty_key(p, b.module, l.ty, mh_id, sym_map, tcache)), lf), def_key(mh_id, sym_map, l.item));
    }

    let npj = b.projs_len();
    h = mix(h, npj as u64);
    for i in 0..npj {
        let pj = b.proj(i as u32);
        let d = if pj.kind == ir::PJ_FIELD {
            ir::field_data(&pj)
        } else {
            pj.data
        };
        h = mix(
            mix(mix(h, pj.kind), d as u64 | pj.sub as u64 << 32),
            ty_key(p, b.module, pj.ty, mh_id, sym_map, tcache),
        );
    }

    let npl = b.places_len();
    h = mix(h, npl as u64);
    for i in 0..npl {
        let pl = b.place(i as u32);
        h = mix(
            mix(mix(h, pl.base), pl.proj_start as u64 | pl.proj_len as u64 << 32),
            ty_key(p, b.module, pl.ty, mh_id, sym_map, tcache),
        );
    }

    let nop = b.operands_len();
    h = mix(h, nop as u64);
    for i in 0..nop {
        let op = b.operand(i as u32);
        h = mix(mix(h, op.kind as u64 | op.data as u64 << 8), ty_key(p, b.module, op.ty, mh_id, sym_map, tcache));
    }

    let nc = b.consts_len();
    h = mix(h, nc as u64);
    for i in 0..nc {
        h = hash_const(p, b, b.constant(i as u32), mh_id, sym_map, tcache, h);
    }

    let nrv = b.rvalues_len();
    h = mix(h, nrv as u64);
    for i in 0..nrv {
        let r = b.rvalue_ref(i as u32);
        let tag = r.kind as u64 | r.c as u64 << 8 | r.pflags as u64 << 16;
        h = mix(mix(h, tag), ty_key(p, b.module, r.target, mh_id, sym_map, tcache));
        if r.kind == ir::RV_DYN {
            h = mix(mix(h, r.a), ty_key(p, b.module, r.b, mh_id, sym_map, tcache));
        } else if r.kind == ir::RV_INTRINSIC && ir::type_payload(r.c) {
            h = mix(mix(mix(h, r.a), ty_key(p, b.module, r.b, mh_id, sym_map, tcache)), def_key(mh_id, sym_map, r.item));
        } else if r.kind == ir::RV_SLICE || r.kind == ir::RV_SIMD {
            h = mix(mix(h, r.a as u64 | r.b as u64 << 32), r.item.node);
        } else {
            h = mix(mix(h, r.a as u64 | r.b as u64 << 32), def_key(mh_id, sym_map, r.item));
        }
    }

    let nopol = b.oper_pool_len();
    h = mix(h, nopol as u64);
    for i in 0..nopol {
        h = mix(h, b.oper_arg(i));
    }

    let ndpol = b.dest_pool_len();
    h = mix(h, ndpol as u64);
    for i in 0..ndpol {
        h = mix(h, b.dest_arg(i));
    }

    let nsw = b.switch_pool_len();
    h = mix(h, nsw as u64);
    for i in 0..nsw {
        h = mix(h, b.switch_pair(i));
    }

    h = mix(h, b.simd_aux.len() as u64);
    for i in 0..b.simd_aux.len() {
        h = mix(h, b.simd_aux[i]);
    }

    h = mix(h, b.tail_jumps.len() as u64);
    for i in 0..b.tail_jumps.len() {
        h = mix(h, b.tail_jumps[i]);
    }

    if b.asms.len() != 0 {
        let src = p.modules.at(b.module as usize).source.as_str();
        h = mix(h, b.asms.len() as u64);
        for i in 0..b.asms.len() {
            let ar = b.asms[i];
            h = mix_span_text(h, src, ar.template);
            h = mix(h, ar.nout as u64 | ar.nin as u64 << 16 | ar.nclob as u64 << 32);
            let total = (ar.nout + ar.nin + ar.nclob) as usize;
            let st = ar.cons as usize;
            if st <= b.asm_spans.len() && total <= b.asm_spans.len() - st {
                for j in 0..total {
                    h = mix_span_text(h, src, b.asm_spans[st + j]);
                }
            }
        }
    }

    // Control-flow and verification metadata: statements, blocks/terminators, contracts, range loops, and quantifiers.
    let nst = b.stmts_len();
    h = mix(h, nst as u64);
    for i in 0..nst {
        let st = b.stmt_ref(i as u32);
        h = mix(mix(h, st.kind as u64 | st.a as u64 << 8), st.place as u64 | st.rvalue as u64 << 32);
    }

    let nbb = b.blocks_len();
    h = mix(h, nbb as u64);
    for i in 0..nbb {
        let bb = b.block_ref(i as u32);
        let t = bb.term;
        h = mix(h, bb.stmt_start as u64 | bb.stmt_len as u64 << 32);
        let tflags = t.kind as u64 | t.is_variadic as u64 << 8 | t.intr as u64 << 16 | t.proved as u64 << 24 | bb.sealed as u64 << 32;
        h = mix(mix(h, tflags), t.a as u64 | t.t0 as u64 << 32);
        h = mix(h, t.args_start as u64 | t.args_len as u64 << 32);
        h = mix(h, t.dests_start as u64 | t.dests_len as u64 << 32);
        h = mix(h, t.sw_start as u64 | t.sw_len as u64 << 32);
        h = mix(h, def_key(mh_id, sym_map, t.callee));
        h = mix(
            mix(h, ty_key(p, b.module, t.iface, mh_id, sym_map, tcache)),
            ty_key(p, b.module, t.recv, mh_id, sym_map, tcache),
        );
        if t.targs_len != 0 {
            let st = t.targs_start as usize;
            let ln = t.targs_len as usize;
            h = mix(h, ln as u64);
            if st <= b.targ_pool.len() && ln <= b.targ_pool.len() - st {
                for j in 0..ln {
                    h = mix(h, ty_key(p, b.module, b.targ_pool[st + j], mh_id, sym_map, tcache));
                }
            }
        }
    }

    h = mix(h, b.contracts.len() as u64);
    for i in 0..b.contracts.len() {
        let cs = b.contracts.at(i);
        h = mix(h, cs.pred as u64 | cs.chain as u64 << 32);
        h = mix(h, cs.check as u64 | cs.cont as u64 << 32);
        h = mix(h, cs.kind as u64 | cs.value as u64 << 32);
    }

    h = mix(h, b.ranges.len() as u64);
    for i in 0..b.ranges.len() {
        let rl = b.ranges.at(i);
        h = mix(h, rl.head as u64 | rl.ind as u64 << 32);
        h = mix(h, rl.end_pl as u64 | rl.end_k as u64 << 32);
    }

    h = mix(h, b.quants.len() as u64);
    for i in 0..b.quants.len() {
        let qs = b.quants.at(i);
        h = mix(h, qs.entry as u64 | qs.body as u64 << 32);
        h = mix(h, qs.check as u64 | qs.exit as u64 << 32);
        h = mix(h, qs.var as u64 | qs.lo as u64 << 32);
        h = mix(h, qs.hi as u64 | qs.result as u64 << 32);
        h = mix(h, qs.flags);
    }

    return h | 1;
}

const fn is_caller_contract(kind: u32) bool {
    return kind == CT_REQUIRES || kind == CT_ENSURES || kind == CT_OLD || kind == CT_OLD_RUN || kind == CT_TYPE_INVARIANT || kind == CT_PANICS;
}

// Return/arg locals keep fixed indices; temps inside contract chains number by first encounter
// so unrelated body edits do not perturb the contract-surface hash.
fn canon_local(
    p: &loader::Package,
    b: &ir::CoreBody,
    l: u32,
    fixed: u32,
    lmap: &mut Map<u32, u32>,
    next_l: &mut u32,
    tcache: &mut Map<u32, u64>,
    mh_id: &Vector<u64>,
    sym_map: *const SymTable,
    mut h: u64,
) u64 {
    if l < fixed {
        return mix(h, l);
    }
    if let Some(id) = lmap.get(&l) {
        return mix(h, *id);
    }
    let id = *next_l;
    *next_l += 1;
    lmap.insert(l, id);
    h = mix(h, id);
    if l as usize < b.locals_len() {
        let ld = b.local(l);
        let lf = ld.storage as u64 | ld.is_mutable as u64 << 8 | ld.dkind as u64 << 16;
        h = mix(mix(mix(h, ty_key(p, b.module, ld.ty, mh_id, sym_map, tcache)), lf), def_key(mh_id, sym_map, ld.item));
    }
    return h;
}

fn canon_place(
    p: &loader::Package,
    b: &ir::CoreBody,
    pl_id: u32,
    fixed: u32,
    lmap: &mut Map<u32, u32>,
    next_l: &mut u32,
    tcache: &mut Map<u32, u64>,
    mh_id: &Vector<u64>,
    sym_map: *const SymTable,
    mut h: u64,
    depth: u32,
) u64 {
    if pl_id == ir::IR_NONE || pl_id as usize >= b.places_len() || depth > 12 {
        return mix(h, 0xFF);
    }
    let pl = b.place(pl_id);
    h = canon_local(p, b, pl.base, fixed, lmap, next_l, tcache, mh_id, sym_map, h);
    h = mix(mix(h, pl.proj_len), ty_key(p, b.module, pl.ty, mh_id, sym_map, tcache));
    let npj = b.projs_len();
    for j in 0..pl.proj_len {
        let idx = pl.proj_start as usize + j as usize;
        if idx >= npj {
            break;
        }
        let pj = b.proj(idx as u32);
        h = mix(mix(h, pj.kind), ty_key(p, b.module, pj.ty, mh_id, sym_map, tcache));
        if pj.kind == ir::PJ_INDEX_OP {
            h = canon_op(p, b, pj.data, fixed, lmap, next_l, tcache, mh_id, sym_map, h, depth + 1);
        } else {
            let d = if pj.kind == ir::PJ_FIELD {
                ir::field_data(&pj)
            } else {
                pj.data
            };
            h = mix(h, d as u64 | pj.sub as u64 << 32);
        }
    }
    return h;
}

fn canon_op(
    p: &loader::Package,
    b: &ir::CoreBody,
    op_id: u32,
    fixed: u32,
    lmap: &mut Map<u32, u32>,
    next_l: &mut u32,
    tcache: &mut Map<u32, u64>,
    mh_id: &Vector<u64>,
    sym_map: *const SymTable,
    mut h: u64,
    depth: u32,
) u64 {
    if op_id == ir::IR_NONE || op_id as usize >= b.operands_len() || depth > 12 {
        return mix(h, 0xFE);
    }
    let op = b.operand(op_id);
    h = mix(mix(h, op.kind), ty_key(p, b.module, op.ty, mh_id, sym_map, tcache));
    if op.kind == ir::OP_CONST {
        if op.data as usize < b.consts_len() {
            return hash_const(p, b, b.constant(op.data), mh_id, sym_map, tcache, h);
        }
        return mix(h, 0);
    }
    return canon_place(p, b, op.data, fixed, lmap, next_l, tcache, mh_id, sym_map, h, depth + 1);
}

fn canon_rvalue(
    p: &loader::Package,
    b: &ir::CoreBody,
    rv_id: u32,
    fixed: u32,
    lmap: &mut Map<u32, u32>,
    next_l: &mut u32,
    tcache: &mut Map<u32, u64>,
    mh_id: &Vector<u64>,
    sym_map: *const SymTable,
    mut h: u64,
) u64 {
    if rv_id == ir::IR_NONE || rv_id as usize >= b.rvalues_len() {
        return mix(h, 0xFD);
    }
    let r = b.rvalue_ref(rv_id);
    let tag = r.kind as u64 | r.c as u64 << 8 | r.pflags as u64 << 16;
    h = mix(mix(h, tag), ty_key(p, b.module, r.target, mh_id, sym_map, tcache));
    if r.kind == ir::RV_USE {
        h = mix(h, r.b);
        return canon_op(p, b, r.a, fixed, lmap, next_l, tcache, mh_id, sym_map, h, 0);
    }
    if r.kind == ir::RV_REF || r.kind == ir::RV_ADDR {
        h = mix(h, r.b);
        return canon_place(p, b, r.a, fixed, lmap, next_l, tcache, mh_id, sym_map, h, 0);
    }
    if r.kind == ir::RV_LEN || r.kind == ir::RV_DISCRIMINANT {
        return canon_place(p, b, r.a, fixed, lmap, next_l, tcache, mh_id, sym_map, h, 0);
    }
    if r.kind == ir::RV_UNARY || r.kind == ir::RV_CAST {
        h = mix(h, r.b);
        return canon_op(p, b, r.a, fixed, lmap, next_l, tcache, mh_id, sym_map, h, 0);
    }
    if r.kind == ir::RV_BINARY || r.kind == ir::RV_REPEAT {
        h = mix(h, def_key(mh_id, sym_map, r.item));
        h = canon_op(p, b, r.a, fixed, lmap, next_l, tcache, mh_id, sym_map, h, 0);
        return canon_op(p, b, r.b, fixed, lmap, next_l, tcache, mh_id, sym_map, h, 0);
    }
    if r.kind == ir::RV_DYN {
        h = mix(h, ty_key(p, b.module, r.b, mh_id, sym_map, tcache));
        return canon_op(p, b, r.a, fixed, lmap, next_l, tcache, mh_id, sym_map, h, 0);
    }
    if r.kind == ir::RV_INTRINSIC && ir::type_payload(r.c) {
        return mix(mix(mix(h, r.a), ty_key(p, b.module, r.b, mh_id, sym_map, tcache)), def_key(mh_id, sym_map, r.item));
    }
    if r.kind == ir::RV_SLICE {
        h = canon_place(p, b, r.a, fixed, lmap, next_l, tcache, mh_id, sym_map, h, 0);
        h = canon_op(p, b, r.b, fixed, lmap, next_l, tcache, mh_id, sym_map, h, 0);
        return canon_op(p, b, r.item.node, fixed, lmap, next_l, tcache, mh_id, sym_map, h, 0);
    }
    if ir::has_op_range(r) {
        if r.kind == ir::RV_SIMD {
            let st = r.item.node as usize;
            if r.item.node != ir::IR_NONE && st < b.simd_aux.len() {
                let nlanes = b.simd_aux[st] as usize;
                let nwords = 1 + (nlanes + 3) / 4;
                h = mix(h, nlanes as u64);
                for j in 1..nwords {
                    if st + j < b.simd_aux.len() {
                        h = mix(h, b.simd_aux[st + j]);
                    }
                }
            } else {
                h = mix(h, 0);
            }
        } else {
            h = mix(h, def_key(mh_id, sym_map, r.item));
        }
        let nopol = b.oper_pool_len();
        h = mix(h, r.b);
        for j in 0..r.b {
            let idx = r.a as usize + j as usize;
            if idx >= nopol {
                break;
            }
            h = canon_op(p, b, b.oper_arg(idx), fixed, lmap, next_l, tcache, mh_id, sym_map, h, 0);
        }
        return h;
    }
    return mix(mix(h, r.a as u64 | r.b as u64 << 32), def_key(mh_id, sym_map, r.item));
}

const fn rel_blk(blk: u32, lo: u32, hi: u32) u32 {
    if blk >= lo && blk <= hi {
        return blk - lo;
    }
    return ir::IR_NONE;
}

/// Compute the canonical hash of `b`'s caller-visible contract surface, or `0` if `b` is neither
/// a `spec fn` nor has `requires`/`ensures`/`old`/`panics if`/`invariant` clauses.
/// Reuses caller-owned `lmap` and `seen_cl` scratch maps across calls; alpha-renames temporary
/// locals and normalizes block IDs relative to each contract chain so body-only edits keep the hash fixed.
pub(package) fn contract_hash_reuse(
    p: &loader::Package,
    b: &ir::CoreBody,
    bh: u64,
    mh_id: &Vector<u64>,
    sym_map: *const SymTable,
    tcache: &mut Map<u32, u64>,
    lmap: &mut Map<u32, u32>,
    seen_cl: &mut Set<u64>,
) u64 {
    // Fast-path `spec fn` (its full body is part of the caller contract) and contract-free functions.
    let om = b.owner.module as usize;
    let mut is_spec = false;
    if om < p.modules.len() && p.modules.at(om).has_ast && (b.owner.node & NODE_BODY) == 0 {
        let a = p.module_ast_const(b.owner.module);
        if a.valid(b.owner.node) && a.at_const(b.owner.node).kind == NodeKind::NODE_FUNCTION {
            is_spec = a.ext(b.owner.node).function.is_spec();
        }
    }
    if is_spec {
        return mix(bh, 0x535045435F464E31u64) | 1;
    }
    let mut any = false;
    for i in 0..b.contracts.len() {
        if is_caller_contract(b.contracts.at(i).kind) {
            any = true;
            break;
        }
    }
    if !any {
        return 0;
    }
    // Hash signature-fixed locals (`0..args+returns`), then canonicalize each distinct contract clause slice.
    let mut h = mix(BASIS ^ 0x434F4E5452414354u64, def_key(mh_id, sym_map, b.owner));
    h = mix(h, b.args as u64 | b.returns as u64 << 32);
    let fixed = (b.args + b.returns).min(b.locals_len() as u32);
    for i in 0..fixed {
        let l = b.local(i);
        h = mix(mix(h, ty_key(p, b.module, l.ty, mh_id, sym_map, tcache)), l.storage as u64 | l.is_mutable as u64 << 8);
    }
    lmap.clear();
    seen_cl.clear();
    let mut next_l = fixed;
    let nbb = b.blocks_len() as u32;
    let nst = b.stmts_len();
    let nopol = b.oper_pool_len();
    let ndpol = b.dest_pool_len();
    let nsw = b.switch_pool_len();
    for ci in 0..b.contracts.len() {
        let cs = b.contracts.at(ci);
        if !is_caller_contract(cs.kind) {
            continue;
        }
        let ck = cs.kind as u64 << 32 | cs.clause as u64;
        if seen_cl.contains(&ck) {
            continue;
        }
        seen_cl.insert(ck);
        let lo = cs.chain;
        let hi = cs.cont.min(nbb);
        h = mix(h, cs.kind as u64 | rel_blk(cs.check, lo, hi) as u64 << 32);
        h = canon_op(p, b, cs.value, fixed, lmap, &mut next_l, tcache, mh_id, sym_map, h, 0);
        if lo < hi {
            for bk in lo..hi {
                let bb = b.block_ref(bk);
                h = mix(h, bb.stmt_len);
                for si in 0..bb.stmt_len {
                    let sidx = bb.stmt_start as usize + si as usize;
                    if sidx >= nst {
                        break;
                    }
                    let st = b.stmt_ref(sidx as u32);
                    h = mix(h, st.kind);
                    if st.kind == ir::ST_ASSIGN {
                        h = canon_place(p, b, st.place, fixed, lmap, &mut next_l, tcache, mh_id, sym_map, h, 0);
                        h = canon_rvalue(p, b, st.rvalue, fixed, lmap, &mut next_l, tcache, mh_id, sym_map, h);
                    } else {
                        h = canon_local(p, b, st.a, fixed, lmap, &mut next_l, tcache, mh_id, sym_map, h);
                    }
                }
                let t = bb.term;
                let tflags = t.kind as u64 | t.is_variadic as u64 << 8 | t.intr as u64 << 16 | t.proved as u64 << 24;
                h = mix(mix(h, tflags), rel_blk(t.t0, lo, hi));
                if t.kind == ir::TM_ASSERT || t.kind == ir::TM_SWITCH {
                    h = canon_op(p, b, t.a, fixed, lmap, &mut next_l, tcache, mh_id, sym_map, h, 0);
                    if t.kind == ir::TM_SWITCH {
                        h = mix(h, t.sw_len);
                        for k in 0..t.sw_len {
                            let idx = t.sw_start as usize + k as usize;
                            if idx >= nsw {
                                break;
                            }
                            let pair = b.switch_pair(idx);
                            let val = pair >> 32;
                            let tgt = rel_blk(pair as u32, lo, hi);
                            h = mix(h, val << 32 | tgt as u64);
                        }
                    }
                } else if t.kind == ir::TM_DROP {
                    h = canon_place(p, b, t.a, fixed, lmap, &mut next_l, tcache, mh_id, sym_map, h, 0);
                } else if t.kind == ir::TM_CALL {
                    h = mix(h, def_key(mh_id, sym_map, t.callee));
                    if t.callee.node == NODE_NONE {
                        h = canon_op(p, b, t.a, fixed, lmap, &mut next_l, tcache, mh_id, sym_map, h, 0);
                    }
                    h = mix(
                        mix(h, ty_key(p, b.module, t.iface, mh_id, sym_map, tcache)),
                        ty_key(p, b.module, t.recv, mh_id, sym_map, tcache),
                    );
                    if t.targs_len != 0 {
                        let st = t.targs_start as usize;
                        let ln = t.targs_len as usize;
                        h = mix(h, ln as u64);
                        if st <= b.targ_pool.len() && ln <= b.targ_pool.len() - st {
                            for j in 0..ln {
                                h = mix(h, ty_key(p, b.module, b.targ_pool[st + j], mh_id, sym_map, tcache));
                            }
                        }
                    }
                    h = mix(h, t.args_len);
                    for j in 0..t.args_len {
                        let idx = t.args_start as usize + j as usize;
                        if idx >= nopol {
                            break;
                        }
                        h = canon_op(p, b, b.oper_arg(idx), fixed, lmap, &mut next_l, tcache, mh_id, sym_map, h, 0);
                    }
                    h = mix(h, t.dests_len);
                    for j in 0..t.dests_len {
                        let idx = t.dests_start as usize + j as usize;
                        if idx >= ndpol {
                            break;
                        }
                        h = canon_place(p, b, b.dest_arg(idx), fixed, lmap, &mut next_l, tcache, mh_id, sym_map, h, 0);
                    }
                }
            }
            for qi in 0..b.quants.len() {
                let qs = b.quants.at(qi);
                if qs.entry >= lo && qs.exit <= hi {
                    h = mix(h, rel_blk(qs.entry, lo, hi) as u64 | rel_blk(qs.body, lo, hi) as u64 << 32);
                    h = mix(h, rel_blk(qs.check, lo, hi) as u64 | rel_blk(qs.exit, lo, hi) as u64 << 32);
                    h = canon_local(p, b, qs.var, fixed, lmap, &mut next_l, tcache, mh_id, sym_map, h);
                    h = canon_op(p, b, qs.lo, fixed, lmap, &mut next_l, tcache, mh_id, sym_map, h, 0);
                    h = canon_op(p, b, qs.hi, fixed, lmap, &mut next_l, tcache, mh_id, sym_map, h, 0);
                    h = canon_place(p, b, qs.result, fixed, lmap, &mut next_l, tcache, mh_id, sym_map, h, 0);
                    h = mix(h, qs.flags);
                }
            }
        }
    }
    return h | 1;
}
