// Shared reverse-postorder body-rebuild scaffold for LIR type-legalization passes (`lir::pairs`,
// `lir::wide`, and any other pass that splits a class of LIR values across blocks and edges).
import lir::ir as *;
import lir::verify as lv;

/// Scratch buffers reused across instructions and blocks during a body rebuild.
pub(package) struct Scratch {
    types: Vector<u8>,
    args: Vector<Value>,
    edges: Vector<u32>,
}

extend Scratch {
    pub(package) fn new() Scratch {
        return Scratch { types: Vector::<u8>::new(), args: Vector::<Value>::new(), edges: Vector::<u32>::new() };
    }
}

/// Hooks a type-legalization pass supplies to the shared rebuild helpers.
pub(package) interface Rebuilder {
    fn is_split(self: &Self, t: u8) bool;
    fn push_split_types(self: &Self, t: u8, types: &mut Vector<u8>);
    fn bind_param(self: &mut Self, x: usize, t: u8, split: bool, p: u32) u32;
    fn whole_val(self: &mut Self, b: &Body, out: &mut Body, i: u32, v: Value) Value;
    fn push_edge_parts(self: &mut Self, b: &Body, out: &mut Body, i: u32, a: Value, vs: &mut Vector<Value>);
}

pub(package) const fn val_ix(ni: usize, v: Value) usize {
    if (v & VPARAM) != 0 {
        return ni + (v & ~VPARAM) as usize;
    }
    return (v & ~VFLAG) as usize;
}

pub(package) fn put(b: &Body, out: &mut Body, i: u32, t: Inst) Value {
    let v = out.emit(t, b.locs[i as usize]);
    if b.inl.len() != 0 {
        out.inl.push(b.inl[i as usize]);
    }
    return v;
}

pub(package) fn un(b: &Body, out: &mut Body, i: u32, op: u8, ty: u8, a: Value) Value {
    return put(b, out, i, Inst { op: op, ty: ty, aux: 0, a: a, b: VNONE, c: VNONE });
}

pub(package) fn un_aux(b: &Body, out: &mut Body, i: u32, op: u8, ty: u8, aux: u16, a: Value) Value {
    return put(b, out, i, Inst { op: op, ty: ty, aux: aux, a: a, b: VNONE, c: VNONE });
}

pub(package) fn bin(b: &Body, out: &mut Body, i: u32, op: u8, ty: u8, x: Value, y: Value) Value {
    return put(b, out, i, Inst { op: op, ty: ty, aux: 0, a: x, b: y, c: VNONE });
}

pub(package) fn bin_aux(b: &Body, out: &mut Body, i: u32, op: u8, ty: u8, aux: u16, x: Value, y: Value) Value {
    return put(b, out, i, Inst { op: op, ty: ty, aux: aux, a: x, b: y, c: VNONE });
}

pub(package) fn iconst(b: &Body, out: &mut Body, i: u32, ty: u8, k: u64) Value {
    return put(b, out, i, Inst { op: O_ICONST, ty: ty, aux: 0, a: k as u32, b: (k >> 32) as u32, c: VNONE });
}

/// Copy body metadata, create blocks (splitting non-entry parameters where `r.splits(t)` holds),
/// bind parameter mappings, and emit `unreachable` in unreached blocks (`rpo[k] == NONE`).
pub(package) fn init_blocks<R: Rebuilder>(r: &mut R, sc: &mut Scratch, b: &Body, rpo: []u32, out: &mut Body) {
    let ni = b.insts.len();
    b.copy_meta_into(out);
    for k in 0..b.blocks.len() {
        let bk = b.blocks[k];
        sc.types.truncate(0);
        for q in bk.param_start..bk.param_start + bk.param_len as u32 {
            let t = b.params[q as usize];
            if k != 0 && r.is_split(t) {
                r.push_split_types(t, &mut sc.types);
            } else {
                sc.types.push(t);
            }
        }
        let nk = out.add_block(&sc.types) as usize;
        out.blocks.index_mut(nk).flags = bk.flags;
        let mut p = out.blocks[nk].param_start;
        for q in bk.param_start..bk.param_start + bk.param_len as u32 {
            let t = b.params[q as usize];
            p += r.bind_param(ni + q as usize, t, k != 0 && r.is_split(t), p);
        }
    }
    for k in 0..b.blocks.len() {
        if rpo[k] == NONE {
            out.begin(k as u32);
            let _ = put(
                b,
                out,
                b.blocks[k].start,
                Inst { op: O_UNREACHABLE, ty: T_NONE, aux: 0, a: VNONE, b: VNONE, c: VNONE },
            );
        }
    }
}

/// Remap `b.scopes` into `out.scopes` using `vals` indexed by `val_ix(ni, root)`, dropping scopes
/// in unreached blocks (`VNONE`).
pub(package) fn remap_scopes(b: &Body, out: &mut Body, ni: usize, vals: []Value) {
    for x in 0..b.scopes.len() {
        let sc = b.scopes[x];
        if sc.root == VNONE {
            continue;
        }
        let mut v = vals[val_ix(ni, sc.root)];
        if v != VNONE {
            if (sc.root & VFLAG) != 0 {
                v |= VFLAG;
            }
            out.scopes.push(Scope { site: sc.site, group: sc.group, root: v });
        }
    }
}

/// Rewrite edge `e` of instruction `i`: split arguments where `tk != 0 && r.splits(ty)`.
pub(package) fn rewrite_edge<R: Rebuilder>(r: &mut R, sc: &mut Scratch, b: &Body, out: &mut Body, i: u32, e: u32) u32 {
    let tk = b.edge_target(e);
    let na = b.edge_nargs(e);
    sc.args.truncate(0);
    for q in 0..na {
        let a = b.edge_arg(e, q);
        if tk != 0 && (a & VFLAG) == 0 && r.is_split(b.type_of(a)) {
            r.push_edge_parts(b, out, i, a, &mut sc.args);
        } else {
            sc.args.push(r.whole_val(b, out, i, a));
        }
    }
    return out.edge(tk, &sc.args);
}

/// Rewrite a pool list of `n` values at `at` of `b`, each read whole.
pub(package) fn rewrite_list<R: Rebuilder>(
    r: &mut R,
    sc: &mut Scratch,
    b: &Body,
    out: &mut Body,
    i: u32,
    at: u32,
    n: u32,
) u32 {
    sc.args.truncate(0);
    for q in 0..n {
        sc.args.push(r.whole_val(b, out, i, b.pool[(at + q) as usize]));
    }
    return out.pool_list(&sc.args);
}

/// Rewrite a passthrough instruction `t` (old index `i`), remapping its scalar operands, pool lists,
/// and branch/switch edges, and emit it into `out`.
pub(package) fn rewrite_inst<R: Rebuilder>(r: &mut R, sc: &mut Scratch, b: &Body, out: &mut Body, i: u32, t: Inst) Value {
    let f = op_info(t.op).form;
    let mut u = t;
    if lv::operand_a(f) {
        u.a = r.whole_val(b, out, i, t.a);
    }
    if lv::operand_b(f) {
        u.b = r.whole_val(b, out, i, t.b);
    }
    if lv::operand_c(f) {
        u.c = r.whole_val(b, out, i, t.c);
    }
    if f == F_CALL || f == F_CALLIND {
        u.c = rewrite_list(r, sc, b, out, i, t.c, t.aux);
    } else if f == F_VOP || f == F_ASM {
        u.a = rewrite_list(r, sc, b, out, i, t.a, t.b);
    } else if f == F_JMP {
        u.a = rewrite_edge(r, sc, b, out, i, t.a);
    } else if f == F_BR {
        u.b = rewrite_edge(r, sc, b, out, i, t.b);
        u.c = rewrite_edge(r, sc, b, out, i, t.c);
    } else if f == F_SWITCH {
        sc.edges.truncate(0);
        for q in 0..t.aux as u32 + 1 {
            sc.edges.push(rewrite_edge(r, sc, b, out, i, b.switch_edge(t, q)));
        }
        u.c = out.pool_list(&sc.edges);
    }
    return put(b, out, i, u);
}
