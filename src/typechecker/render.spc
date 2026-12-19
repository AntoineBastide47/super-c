// Type rendering: a type as Super-C surface syntax, for diagnostics, hover and `TypeInfo.qualified_name`.
import lexer::token as tok;
import lexer::token_type as tt;
import ast::ast as *;
import module::loader as loader;

// Whether module `m` is the prelude tuple module: its instances are tuples.
const fn rt_tuple(pkg: &loader::Package, m: ModuleId) bool {
    return pkg.modules[m as usize].path.as_str() == "__std::tuple";
}

// The Ast to read for module `m`'s decls when rendering against the current ast `a` (mirrors
// TypeChecker::mod_ast): foreign modules come from the package, the current one from `a` itself.
const fn rt_ast<'a>(pkg: &'a loader::Package, a: &'a Ast, m: ModuleId) &'a Ast {
    if m != a.module {
        return pkg.modules[m as usize].ast.get_ref();
    }
    return a;
}
// Whether closure node `n` returns its body's value without a written result list: an expression
// body, or a block whose `return`s give one (`ClosureData.ret_infer`).
pub(module) const fn closure_body_ret(a: &Ast, n: NodeId) bool {
    return a.ext_closure(n).expr_body || a.ext_closure(n).ret_infer;
}

const fn rt_src<'a>(pkg: &'a loader::Package, a: &Ast, cur_src: str<'a>, m: ModuleId) str<'a> {
    if m != a.module {
        return pkg.modules[m as usize].source.as_str();
    }
    return cur_src;
}

// `fn(P, Q) R` from a function type's decl node. Reads the CACHED type of each parameter/return node
// rather than lowering (no checker here); an uncached slot renders `..`, so a signature never checked
// still names itself. Without this every function type printed as a bare "fn" and a mismatch between
// two of them read "expected 'fn', found 'fn'".
fn render_fn_sig_str(pkg: &loader::Package, a: &Ast, cur_src: str, ty: &Ty, out: &mut String) {
    if ty.fn_sig() {
        render_sig_str(pkg, a, cur_src, ty, out);
        return;
    }
    let ma = rt_ast(pkg, a, ty.module);
    let mut ps = NodeList { start: 0, len: 0 };
    let mut rs = NodeList { start: 0, len: 0 };
    if !ma.sig_lists(ty.as_data.decl, &mut ps, &mut rs) {
        out.push_str("fn");
        return;
    }
    out.push_str("fn(");
    for i in 0..ps.len {
        if i != 0 {
            out.push_str(", ");
        }
        render_slot_str(pkg, a, cur_src, ma, ma.list(ps)[i as usize], out);
    }
    out.push_str(")");
    let dn = ma.at_const(ty.as_data.decl);
    // A closure that lists no return and returns its body's value: the body's type is the return type.
    let bt = if dn.kind == NodeKind::NODE_CLOSURE && closure_body_ret(ma, ty.as_data.decl) && rs.len == 0 {
        ma.type_of(ma.ext(ty.as_data.decl).closure.body)
    } else {
        TYPE_NONE
    };
    if rs.len == 1 {
        out.push_str(" ");
        render_slot_str(pkg, a, cur_src, ma, ma.list(rs)[0], out);
    } else if rs.len > 1 {
        // Several results in parentheses, as `render_sig_str` spells them.
        out.push_str(" (");
        for i in 0..rs.len {
            if i != 0 {
                out.push_str(", ");
            }
            render_slot_str(pkg, a, cur_src, ma, ma.list(rs)[i as usize], out);
        }
        out.push_str(")");
    } else if bt != TYPE_NONE && !(ma.type_at(bt).kind == TypeKind::TYPE_BUILTIN && ma.type_at(bt).builtin() == BuiltinType::BT_VOID) {
        out.push_str(" ");
        render_type_str(pkg, ma, rt_src(pkg, a, cur_src, ma.module), bt, out);
    }
}

// Function-pointer type `ty` (pool `a`): `fn(P, ..) R`, `move fn(..)`, several results in parentheses.
fn render_sig_str(pkg: &loader::Package, a: &Ast, cur_src: str, ty: &Ty, out: &mut String) {
    let mut next: u8 = 0;
    let none = Vector::<String>::new();
    render_sig_lts(pkg, a, cur_src, ty, &none, &mut next, false, out);
}

// Append function-pointer type `ty` with the lifetimes it names: a lifetime it takes from outside it
// as `outer` names it (else `'1`, `'2`, ..), its own groups as letters from `*next` on, under a
// `for<..>` when `binder`.
fn render_sig_lts(
    pkg: &loader::Package,
    a: &Ast,
    cur_src: str,
    ty: &Ty,
    outer: &Vector<String>,
    next: &mut u8,
    binder: bool,
    out: &mut String,
) {
    let mut cls = Vector::<u8>::new();
    let mut fl = Vector::<u8>::new();
    let mut nres: u32 = 0;
    if a.instance(ty.as_data.fnp.sig).lts != 0 {
        pkg.sig_classes(a, ty, &mut cls, &mut fl, &mut nres, &mut loader::Invariant {});
    }
    // The name at each position.
    let first = *next;
    let mut names = Vector::<String>::new();
    let mut letter = Vector::<u8>::new();
    letter.resize_default(LC_OUTER as usize);
    for k in 0..cls.len() {
        let c = cls[k];
        let mut nm = String::new();
        if c == LC_STATIC {
            nm.push_str("'static");
        } else if c >= LC_OUTER && c != LC_TOO_MANY {
            let g = (c - LC_OUTER) as usize;
            if g < outer.len() {
                nm.push_str(&outer[g]);
            } else {
                nm.push_byte(b'\'');
                nm.push_u64(g as u64 + 1);
            }
        } else if c >= LC_GROUP && c < LC_OUTER {
            if letter[c as usize] == 0 {
                letter.set(c as usize, *next + 1);
                *next = *next + 1;
            }
            lt_letter(&mut nm, letter[c as usize] - 1);
        }
        names.push(nm);
    }
    if (ty.qualifier & FN_MOVE) != 0 {
        out.push_str("move ");
    }
    if binder && *next != first {
        out.push_str("for<");
        for l in first..*next {
            if l != first {
                out.push_str(", ");
            }
            lt_letter(out, l);
        }
        out.push_str("> ");
    }
    out.push_str("fn(");
    let np = a.sig_len(ty, false);
    let nr = a.sig_len(ty, true);
    let mut pos = nres;
    for i in 0..np {
        if i != 0 {
            out.push_str(", ");
        }
        render_lt_type(pkg, a, cur_src, a.sig_at(ty, false, i), &names, &mut pos, out, 0, next);
    }
    out.push_str(")");
    pos = 0;
    for i in 0..nr {
        if i != 0 {
            out.push_str(", ");
        } else if nr > 1 {
            out.push_str(" (");
        } else {
            out.push_str(" ");
        }
        render_lt_type(pkg, a, cur_src, a.sig_at(ty, true, i), &names, &mut pos, out, 0, next);
    }
    if nr > 1 {
        out.push_str(")");
    }
}

// Append lifetime letter `l`: `'a` .. `'z`, then `'a26` ...
fn lt_letter(out: &mut String, l: u8) {
    out.push_byte(b'\'');
    out.push_byte(b'a' + l % 26);
    if l >= 26 {
        out.push_u64(l);
    }
}

// The lifetime positions of `t` (`Package::lt_count`), 0 without a package.
fn rt_lt_count(pkg: &loader::Package, a: &Ast, t: TypeId) u32 {
    return pkg.lt_count(a, t);
}

// Append type `t` with the lifetime names `names` at its positions, from `*pos` on, and advance
// `*pos` past them (`Package::lt_walk` order; `depth` its depth there). A function type in it names
// its own lifetimes from `*next` on.
fn render_lt_type(
    pkg: &loader::Package,
    a: &Ast,
    cur_src: str,
    t: TypeId,
    names: &Vector<String>,
    pos: &mut u32,
    out: &mut String,
    depth: u32,
    next: &mut u8,
) {
    let n = if depth > 16 {
        0
    } else {
        rt_lt_count(pkg, a, t)
    };
    let mut named = false;
    for k in *pos..(*pos + n).min(names.len() as u32) {
        named = named || names[k as usize].len() != 0;
    }
    let y = *a.type_at(t);
    let k = y.kind;
    let dsig = if k == TypeKind::TYPE_DYN {
        a.dyn_fn_sig(&y)
    } else {
        TYPE_NONE
    };
    if !named && !y.fn_sig() && dsig == TYPE_NONE {
        render_type_str(pkg, a, cur_src, t, out);
        *pos = *pos + n;
        return;
    }
    if y.fn_sig() {
        render_lt_fn(pkg, a, cur_src, &y, names, pos, out, next);
        return;
    }
    switch k {
        TypeKind::TYPE_REFERENCE | TypeKind::TYPE_SLICE => {
            out.push_str(pick(k == TypeKind::TYPE_SLICE, "[]", "&"));
            render_lt_name(names, pos, out, false);
            if k == TypeKind::TYPE_REFERENCE && y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                out.push_str("mut ");
            }
            render_lt_type(pkg, a, cur_src, y.as_data.elem, names, pos, out, depth + 1, next);
        },
        TypeKind::TYPE_POINTER => {
            out.push_str(
                pick(
                    y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8,
                    "*mut ",
                    pick(y.qualifier == TypeQualifier::TYPE_QUAL_CONST as u8, "*const ", "*"),
                ),
            );
            render_lt_type(pkg, a, cur_src, y.as_data.elem, names, pos, out, depth + 1, next);
        },
        TypeKind::TYPE_ARRAY => {
            out.push_str("[");
            render_lt_type(pkg, a, cur_src, y.as_data.arr.elem, names, pos, out, depth + 1, next);
            out.push_str("; ");
            if y.arr_sym() {
                render_type_str(pkg, a, cur_src, y.as_data.arr.len, out);
            } else {
                out.push_u64(y.as_data.arr.len);
            }
            out.push_str("]");
        },
        TypeKind::TYPE_STRUCT | TypeKind::TYPE_ENUM => {
            render_type_str(pkg, a, cur_src, t, out);
            out.push_str("<");
            for i in 0..n {
                if i != 0 {
                    out.push_str(", ");
                }
                render_lt_name(names, pos, out, true);
            }
            out.push_str(">");
        },
        TypeKind::TYPE_INSTANCE | TypeKind::TYPE_DYN => {
            let mut it = *a.instance(y.as_data.inst);
            if k == TypeKind::TYPE_INSTANCE {
                let _ = a.targs_of(t, &mut it);
                if rt_tuple(pkg, it.module) {
                    out.push_str("(");
                    for i in 0..it.n {
                        if i != 0 {
                            out.push_str(", ");
                        }
                        render_lt_type(pkg, a, cur_src, it.args[i as usize], names, pos, out, depth + 1, next);
                    }
                    out.push_str(")");
                    return;
                }
            }
            let ma = rt_ast(pkg, a, it.module);
            if k == TypeKind::TYPE_DYN {
                if y.qualifier == TypeQualifier::TYPE_QUAL_NONE as u8 {
                    out.push_str("Box<");
                } else {
                    out.push_str("&");
                    render_lt_name(names, pos, out, false);
                    if y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                        out.push_str("mut ");
                    }
                }
                out.push_str("dyn ");
                if dsig != TYPE_NONE {
                    render_lt_fn(pkg, a, cur_src, a.type_at(dsig), names, pos, out, next);
                    if y.qualifier == TypeQualifier::TYPE_QUAL_NONE as u8 {
                        out.push_str(">");
                    }
                    return;
                }
            }
            let nm = ma.at_const(ma.ext_name(it.decl)).as_data.name.text;
            out.push_str(rt_src(pkg, a, cur_src, it.module).slice(nm.start as usize, nm.end as usize));
            let nlt = pkg.decl_nlt(a, it.module, it.decl);
            if nlt + it.n as u32 != 0 {
                out.push_str("<");
                for i in 0..nlt {
                    if i != 0 {
                        out.push_str(", ");
                    }
                    render_lt_name(names, pos, out, true);
                }
                for i in 0..it.n {
                    if nlt + i as u32 != 0 {
                        out.push_str(", ");
                    }
                    render_lt_type(pkg, a, cur_src, it.args[i as usize], names, pos, out, depth + 1, next);
                }
                out.push_str(">");
            }
            if k == TypeKind::TYPE_DYN && y.qualifier == TypeQualifier::TYPE_QUAL_NONE as u8 {
                out.push_str(">");
            }
        },
        _ => {},
    }
}

// Append function-pointer type `y` inside a rendered type: its positions there (`names` from `*pos`
// on) name the lifetimes it takes from outside it; one with no name is a lifetime of the enclosing
// type's own, named from `*next` on.
fn render_lt_fn(
    pkg: &loader::Package,
    a: &Ast,
    cur_src: str,
    y: &Ty,
    names: &Vector<String>,
    pos: &mut u32,
    out: &mut String,
    next: &mut u8,
) {
    let mut outer = Vector::<String>::new();
    let mut vs = Vector::<u32>::new();
    pkg.sig_outer(a, y, &mut vs, 0, &mut loader::Invariant {});
    for _ in 0..vs.len() {
        let mut nm = String::new();
        if (*pos) as usize < names.len() && names[(*pos) as usize].len() != 0 {
            nm.push_str(&names[(*pos) as usize]);
        } else {
            lt_letter(&mut nm, *next);
            *next = *next + 1;
        }
        outer.push(nm);
        *pos = *pos + 1;
    }
    render_sig_lts(pkg, a, cur_src, y, &outer, next, true, out);
}

// Append the lifetime name at position `*pos` of `names` and advance; an elided one is `'_` as an
// argument (`whole`), or nothing after `&` and `[]`. Not as an argument, a space follows a name.
fn render_lt_name(names: &Vector<String>, pos: &mut u32, out: &mut String, whole: bool) {
    let p = (*pos) as usize;
    *pos = *pos + 1;
    if p >= names.len() || names[p].len() == 0 {
        if whole {
            out.push_str("'_");
        }
        return;
    }
    out.push_str(&names[p]);
    if !whole {
        out.push_byte(b' ');
    }
}

// Text `w` on one line: each run of white space as one space.
pub(module) fn one_line(w: str) String {
    let mut s = String::new();
    let mut gap = false;
    for i in 0..w.len() {
        let c = w.byte_at(i);
        if c == b' ' || c == b'\n' || c == b'\t' || c == b'\r' {
            gap = true;
            continue;
        }
        if gap && s.len() != 0 {
            s.push_byte(b' ');
        }
        gap = false;
        s.push_byte(c);
    }
    return s;
}

// One parameter/return slot of a function type: the node is either a NODE_PARAMETER wrapping a type
// node or the type node itself. A type that names a lifetime renders as written (a type does not keep
// lifetime names).
fn render_slot_str(pkg: &loader::Package, a: &Ast, cur_src: str, ma: &Ast, slot: NodeId, out: &mut String) {
    let tn = ma.slot_type_node(slot);
    let mut t = TYPE_NONE;
    if tn != NODE_NONE {
        t = ma.type_of(tn);
        let sp = ma.at_const(tn).span;
        let w = rt_src(pkg, a, cur_src, ma.module).slice(sp.start as usize, sp.end as usize);
        if t != TYPE_NONE && w.contains("'") {
            out.push_str(one_line(w).as_str());
            return;
        }
    }
    if t == TYPE_NONE {
        t = ma.type_of(slot);
    }
    if t == TYPE_NONE {
        out.push_str("..");
        return;
    }
    render_type_str(pkg, ma, rt_src(pkg, a, cur_src, ma.module), t, out);
}

// Append name span `s` of module `m`'s source.
fn rt_put_name(pkg: &loader::Package, a: &Ast, cur_src: str, m: ModuleId, s: tok::Span, out: &mut String) {
    out.push_str(rt_src(pkg, a, cur_src, m).slice(s.start as usize, s.end as usize));
}

/// The interface instance a `dyn` type `t` erases to, as written in a bound or a conformance:
/// `Mul<Simd<f32, 4>>`, `fn(i32) i32`, appended to `out`.
pub(package) fn render_iface_str(pkg: &loader::Package, a: &Ast, cur_src: str, t: TypeId, out: &mut String) {
    let ty = *a.type_at(t);
    rt_dyn_str(pkg, a, cur_src, &ty, out);
}

// Append the interface or function type `dyn` type `ty` erases to.
fn rt_dyn_str(pkg: &loader::Package, a: &Ast, cur_src: str, ty: &Ty, out: &mut String) {
    let ma = rt_ast(pkg, a, ty.module);
    let dsig = a.dyn_fn_sig(ty);
    if dsig != TYPE_NONE {
        render_type_str(pkg, a, cur_src, dsig, out);
        return;
    }
    let ddecl = a.dyn_decl_of(ty);
    let s = ma.at_const(ma.ext_name(ddecl)).as_data.name.text;
    rt_put_name(pkg, a, cur_src, ty.module, s, out);
    let di = *a.instance(ty.as_data.inst);
    if di.n == 0 {
        return;
    }
    // A generic interface names its arguments: `&dyn I<bool>`, never a bare `&dyn I`.
    out.push_str("<");
    for i in 0..di.n {
        if i != 0 {
            out.push_str(", ");
        }
        render_type_str(pkg, a, cur_src, di.args[i as usize], out);
    }
    out.push_str(">");
}

/// Render `tid` as Super-C surface syntax. The standalone form of TypeChecker::type_str: `a` is the
/// Ast owning the type pool (a checker's in-flight ast, or a module's held ast after the build),
/// `cur_src` that module's source, `pkg` the package for cross-module decl names (null falls back to
/// `a`/`cur_src` for everything). Also serves LSP hover, which renders from a fully built package.
pub(package) fn type_str_of(pkg: &loader::Package, a: &Ast, cur_src: str, tid: TypeId) String {
    let mut out = String::new();
    render_type_str(pkg, a, cur_src, tid, &mut out);
    return out;
}

/// Append `tid` as Super-C surface syntax to `out` (`type_str_of`).
pub(package) fn render_type_str(pkg: &loader::Package, a: &Ast, cur_src: str, tid: TypeId, out: &mut String) {
    render_ty(pkg, a, cur_src, false, tid, out);
}

/// Append `tid` (a type of module `a`) as `TypeInfo.qualified_name` spells it: `render_type_str`, with
/// the trailing generic arguments that equal their parameter's default dropped (`Vector<i32>`,
/// `Vector<i32, Arena>`).
pub(package) fn render_qualified_name(pkg: &loader::Package, a: &Ast, tid: TypeId, out: &mut String) {
    render_ty(pkg, a, &pkg.modules[a.module as usize].source, true, tid, out);
}

// Does argument `arg` (a type of `a`) equal the default of generic parameter `i` of declaration
// `decl` (of `ma`)? Only a default naming a non-generic struct or enum is compared; any other keeps
// its argument.
fn default_arg(ma: &Ast, decl: NodeId, i: u32, a: &Ast, arg: TypeId) bool {
    let gens = ma.ext(decl).aggregate.generics;
    if i >= gens.len || arg == TYPE_NONE {
        return false;
    }
    let dft = ma.ext(ma.list(gens)[i as usize]).generic_param.default_type;
    if dft == NODE_NONE {
        return false;
    }
    let d = ma.resolution_def(dft);
    let y = *a.type_at(arg);
    return d.node != NODE_NONE && (y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM) && y.module == d.module && y.as_data.decl == d.node;
}

// Argument `arg` of enum-typed const parameter `i` of aggregate `decl` (module Ast `ma`) as its variant
// (`FloatFamily::FF_IEEE`), where a variant has its discriminant: each written value an integer literal, an
// unwritten one the previous plus one, as `tc_const_arg_i` computes them. False for another argument.
fn enum_arg(pkg: &loader::Package, ma: &Ast, pm: ModuleId, decl: NodeId, i: u32, a: &Ast, arg: TypeId, out: &mut String) bool {
    let y = *a.type_at(arg);
    let gens = ma.ext(decl).aggregate.generics;
    if y.kind != TypeKind::TYPE_CONST || i >= gens.len {
        return false;
    }
    let gp = ma.ext_gparam(ma.list(gens)[i as usize]);
    let ed = pkg.type_enum(pm, gp.const_type);
    if ed.node == NODE_NONE {
        return false;
    }
    let ea = rt_ast(pkg, a, ed.module);
    let src = pkg.modules[ed.module as usize].source.as_str();
    let ms = ea.ext(ed.node).aggregate.members;
    let mut next: i64 = 0;
    for j in 0..ms.len {
        let vid = ea.list(ms)[j as usize];
        let vv = ea.at_const(vid).as_data.variant.value;
        if vv != NODE_NONE {
            let mut n = ea.at_const(vv);
            let neg = n.kind == NodeKind::NODE_UNARY && n.as_unary().op == tt::TokenType::Minus;
            if neg {
                n = ea.at_const(n.as_data.unary.operand);
            }
            let mut mag: u64 = 0;
            if n.kind != NodeKind::NODE_LITERAL || !lit_int_value(src, n.as_data.literal.raw, &mut mag) || !neg && mag > i64::MAX as u64 {
                return false;
            }
            next = if neg {
                (mag as i64).wrapping_neg()
            } else {
                mag as i64
            };
        }
        if i128::from_i64(next) == y.cval() {
            let en = ea.at_const(ea.ext_name(ed.node)).as_data.name.text;
            let vn = ea.at_const(ea.at_const(vid).as_data.variant.name).as_data.name.text;
            out.push_str(src.slice(en.start as usize, en.end as usize));
            out.push_str("::");
            out.push_str(src.slice(vn.start as usize, vn.end as usize));
            return true;
        }
        if j + 1 < ms.len {
            if next == i64::MAX {
                if ea.at_const(ea.list(ms)[(j + 1) as usize]).as_data.variant.value == NODE_NONE {
                    return false;
                }
            } else {
                next += 1;
            }
        }
    }
    return false;
}

fn render_ty(pkg: &loader::Package, a: &Ast, cur_src: str, elide: bool, tid: TypeId, out: &mut String) {
    render_ty_base(pkg, a, cur_src, elide, tid, out);
    if tid == TYPE_NONE || !a.type_at(tid).has_pat() {
        return;
    }
    // A pattern type: its base, then ` is ` and the pattern.
    let ty = *a.type_at(tid);
    let p = *a.type_at(ty.pat());
    out.push_str(" is ");
    if (p.qualifier & PK_VARIANT) != 0 {
        let mut dm = ty.module;
        let mut dn = ty.as_data.decl;
        if ty.kind == TypeKind::TYPE_INSTANCE {
            let it = *a.instance(ty.as_data.inst);
            dm = it.module;
            dn = it.decl;
        }
        let ma = rt_ast(pkg, a, dm);
        let ms = ma.ext(dn).aggregate.members;
        let k = a.type_at(p.as_data.arr.elem).as_data.value as u32;
        if k < ms.len {
            let vd = ma.at_const(ma.list(ms)[k as usize]).as_variant();
            rt_put_name(pkg, a, cur_src, dm, ma.at_const(vd.name).as_data.name.text, out);
            if vd.payload.len != 0 {
                out.push_str(pick(vd.struct_payload, " { .. }", "(..)"));
            }
        }
        return;
    }
    if p.as_data.arr.elem != TYPE_NONE {
        render_ty(pkg, a, cur_src, elide, p.as_data.arr.elem, out);
    }
    out.push_str(pick(p.as_data.arr.len == TYPE_NONE || (p.qualifier & PK_HI_EXCL) != 0, "..", "..="));
    if p.as_data.arr.len != TYPE_NONE {
        render_ty(pkg, a, cur_src, elide, p.as_data.arr.len, out);
    }
}

fn render_ty_base(pkg: &loader::Package, a: &Ast, cur_src: str, elide: bool, tid: TypeId, out: &mut String) {
    if tid == TYPE_NONE {
        // No type was ever assigned: there is nothing IN the value to render. Instance arguments
        // recover the parameter's NAME from their declaration below; a bare hole has no declaration.
        out.push_str("_");
        return;
    }
    let ty = *a.type_at(tid);
    switch ty.kind {
        TypeKind::TYPE_ERROR => out.push_str("_"),
        TypeKind::TYPE_BUILTIN => out.push_str(bt_name(ty.builtin())),
        TypeKind::TYPE_NEVER => out.push_str("never"),
        TypeKind::TYPE_POINTER | TypeKind::TYPE_REFERENCE => {
            out.push_str(pick(ty.kind == TypeKind::TYPE_POINTER, "*", "&"));
            if ty.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                out.push_str("mut ");
            } else if ty.kind == TypeKind::TYPE_POINTER && ty.qualifier == TypeQualifier::TYPE_QUAL_CONST as u8 {
                // A bare `*T` and `*const T` are distinct types.
                out.push_str("const ");
            }
            render_ty(pkg, a, cur_src, elide, ty.as_data.elem, out);
        },
        TypeKind::TYPE_SLICE => {
            out.push_str("[]");
            render_ty(pkg, a, cur_src, elide, ty.as_data.elem, out);
        },
        TypeKind::TYPE_ARRAY => {
            out.push_str("[");
            render_ty(pkg, a, cur_src, elide, ty.as_data.arr.elem, out);
            out.push_str("; ");
            if ty.arr_sym() {
                render_ty(pkg, a, cur_src, elide, ty.as_data.arr.len, out);
            } else {
                out.push_u64(ty.as_data.arr.len);
            }
            out.push_str("]");
        },
        TypeKind::TYPE_STRUCT | TypeKind::TYPE_ENUM | TypeKind::TYPE_GENERIC => {
            let ma = rt_ast(pkg, a, ty.module);
            let nm = ma.ext_name(ty.as_data.decl);
            rt_put_name(pkg, a, cur_src, ty.module, ma.at_const(nm).as_data.name.text, out);
        },
        TypeKind::TYPE_OPAQUE => {
            let ma = rt_ast(pkg, a, ty.module);
            let s = ma.at_const(ma.at_const(ty.as_data.decl).as_data.type_alias.name).as_data.name.text;
            rt_put_name(pkg, a, cur_src, ty.module, s, out);
        },
        TypeKind::TYPE_ASSOC => {
            // `T::Output`: the projected type, then the associated type's name.
            let it = *a.instance(ty.as_data.inst);
            render_ty(pkg, a, cur_src, elide, it.args[0], out);
            out.push_str("::");
            let ma = rt_ast(pkg, a, it.module);
            let s = ma.at_const(ma.at_const(it.decl).as_data.type_alias.name).as_data.name.text;
            rt_put_name(pkg, a, cur_src, it.module, s, out);
        },
        TypeKind::TYPE_INSTANCE | TypeKind::TYPE_SIMD | TypeKind::TYPE_MASK => {
            let mut it = TyInstance {};
            let _ = a.targs_of(tid, &mut it);
            if rt_tuple(pkg, it.module) {
                // A tuple shows as it is written: `(A, B)`.
                out.push_str("(");
                for i in 0..it.n {
                    if i != 0 {
                        out.push_str(", ");
                    }
                    render_ty(pkg, a, cur_src, elide, it.args[i as usize], out);
                }
                out.push_str(")");
                return;
            }
            let ma = rt_ast(pkg, a, it.module);
            let s = ma.at_const(ma.ext_name(it.decl)).as_data.name.text;
            rt_put_name(pkg, a, cur_src, it.module, s, out);
            // A qualified name drops the trailing arguments that equal their parameter's default.
            let mut shown = it.n;
            while elide && shown > 0 && default_arg(ma, it.decl, shown - 1, a, it.args[(shown - 1) as usize]) {
                shown -= 1;
            }
            if shown == 0 {
                return;
            }
            out.push_str("<");
            for i in 0..shown {
                if i != 0 {
                    out.push_str(", ");
                }
                let ai = it.args[i as usize];
                if ai == TYPE_NONE || a.type_at(ai).kind == TypeKind::TYPE_ERROR {
                    // An argument inference never filled: name the declaration's own parameter;
                    // `UInt<BITS>` says WHAT is undetermined, where `UInt<?>` said nothing.
                    let gens = ma.ext(it.decl).aggregate.generics;
                    if i as u32 < gens.len {
                        let gid = ma.list(gens)[i as usize];
                        let gn = ma.at_const(ma.ext_name(gid)).as_data.name.text;
                        rt_put_name(pkg, a, cur_src, it.module, gn, out);
                    } else {
                        out.push_str("?");
                    }
                } else if !enum_arg(pkg, ma, it.module, it.decl, i, a, ai, out) {
                    render_ty(pkg, a, cur_src, elide, ai, out);
                }
            }
            out.push_str(">");
        },
        TypeKind::TYPE_FUNCTION => render_fn_sig_str(pkg, a, cur_src, &ty, out),
        TypeKind::TYPE_DYN => {
            out.push_str(
                pick(
                    ty.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8,
                    "&mut dyn ",
                    pick(ty.qualifier == TypeQualifier::TYPE_QUAL_CONST as u8, "&dyn ", "Box<dyn "),
                ),
            );
            rt_dyn_str(pkg, a, cur_src, &ty, out);
            if ty.qualifier == TypeQualifier::TYPE_QUAL_NONE as u8 {
                out.push_str(">");
            }
        },
        TypeKind::TYPE_CONST => out.push_str(ty.cval().to_string().as_str()),
        TypeKind::TYPE_CONST_EXPR => {
            // Printed from the canonical form rather than as written: two of these failing to match is the
            // one diagnostic this type produces, and the forms are what differ.
            let l = a.const_lin_at(ty.as_data.inst);
            let mut t = String::from_str("{");
            // A divisor covers the whole sum: `{(N + 63) / 64}`.
            let mut parts: u32 = pick(l.k.is_zero(), 0u32, 1u32);
            for i in 0..l.n {
                parts += pick(l.c[i as usize].is_zero(), 0u32, 1u32);
            }
            let paren = l.div_of() != i128::one() && parts > 1;
            if paren {
                t.push_str("(");
            }
            for i in 0..l.n {
                let c = unsafe &l.c[i as usize];
                if c.is_zero() {
                    continue;
                }
                let pd = l.p[i as usize];
                let pa = rt_ast(pkg, a, pd.module);
                let ns = pa.at_const(pa.ext_name(pd.node)).as_data.name.text;
                if t.len() > pick(paren, 2usize, 1usize) {
                    t.push_str(" + ");
                }
                if *c != i128::one() {
                    t.format_into("{}", *c);
                    t.push_str(" * ");
                }
                t.push_str(rt_src(pkg, a, cur_src, pd.module).slice(ns.start as usize, ns.end as usize));
            }
            if !l.k.is_zero() {
                t.push_str(" + ");
                t.format_into("{}", l.k);
            }
            if paren {
                t.push_str(")");
            }
            if l.div_of() != i128::one() {
                t.push_str(" / ");
                t.format_into("{}", l.div_of());
            }
            t.push_str("}");
            out.push_str(&t);
        },
        TypeKind::TYPE_FIELD_PROJECTION => {
            // The symbolic per-field type of a reflection loop: name it by what it projects, a field or
            // (a `variants` or `payloads` loop's) a payload.
            let pa = rt_ast(pkg, a, ty.module);
            let it = pa.ext(ty.as_data.proj.binder).for_stmt.iterable;
            let mut cl = pa.at_const(it).as_data.call.callee;
            if pa.at_const(cl).kind == NodeKind::NODE_MEMBER {
                cl = pa.at_const(cl).as_data.member.member;
            }
            let cs = pa.at_const(cl).as_data.name.text;
            let cn = rt_src(pkg, a, cur_src, ty.module).slice(cs.start as usize, cs.end as usize);
            out.push_str(pick(cn == "variants" || cn == "payloads", "payload of ", "field of "));
            render_ty(pkg, a, cur_src, elide, ty.as_data.proj.owner, out);
        },
        _ => out.push_str("?"),
    }
}

const fn fnv_byte(h: u64, b: u8) u64 {
    return (h ^ b as u64).wrapping_mul(1099511628211u64);
}

const fn fnv_str(h0: u64, s: str) u64 {
    let mut h = h0;
    for i in 0..s.len() {
        h = fnv_byte(h, s.byte_at(i));
    }
    return fnv_byte(h, 0xff);
}

const fn fnv_u64(h0: u64, v: u64) u64 {
    let mut h = h0;
    let mut x = v;
    for _ in 0..8 {
        h = fnv_byte(h, (x & 0xff) as u8);
        x = x >> 8;
    }
    return h;
}

fn canon_type_hash(pkg: &loader::Package, m: ModuleId, tid: TypeId, h0: u64, depth: u32) u64 {
    if tid == TYPE_NONE || depth > 32 {
        return fnv_byte(h0, 0);
    }
    let a = pkg.module_ast_const(m);
    let ty = *a.type_at(tid);
    let mut h = fnv_byte(h0, ty.kind as u8);
    h = fnv_byte(h, ty.qualifier);
    switch ty.kind {
        TypeKind::TYPE_BUILTIN => {
            return fnv_u64(h, ty.builtin() as u64);
        },
        TypeKind::TYPE_STRUCT | TypeKind::TYPE_ENUM | TypeKind::TYPE_OPAQUE => {
            let dm = ty.module;
            let dn = ty.as_data.decl;
            h = fnv_str(h, &pkg.modules[dm as usize].path);
            let da = pkg.module_ast_const(dm);
            let nsp = da.at_const(da.ext_name(dn)).as_data.name.text;
            let dsrc = pkg.modules[dm as usize].source.as_str();
            return fnv_str(h, dsrc.slice(nsp.start as usize, nsp.end as usize));
        },
        TypeKind::TYPE_INSTANCE => {
            let it = *a.instance(ty.as_data.inst);
            h = fnv_str(h, &pkg.modules[it.module as usize].path);
            let da = pkg.module_ast_const(it.module);
            let nsp = da.at_const(da.ext_name(it.decl)).as_data.name.text;
            let dsrc = pkg.modules[it.module as usize].source.as_str();
            h = fnv_str(h, dsrc.slice(nsp.start as usize, nsp.end as usize));
            h = fnv_u64(h, it.n);
            for i in 0..it.n {
                h = canon_type_hash(pkg, m, it.args[i as usize], h, depth + 1);
            }
            return h;
        },
        TypeKind::TYPE_POINTER | TypeKind::TYPE_REFERENCE | TypeKind::TYPE_SLICE => {
            return canon_type_hash(pkg, m, ty.as_data.elem, h, depth + 1);
        },
        TypeKind::TYPE_ARRAY => {
            h = fnv_u64(h, ty.as_data.arr.len);
            return canon_type_hash(pkg, m, ty.as_data.arr.elem, h, depth + 1);
        },
        TypeKind::TYPE_CONST => {
            let v = ty.cval();
            h = fnv_u64(h, v as u64);
            return fnv_u64(h, (v >> 64) as u64);
        },
        TypeKind::TYPE_DYN => {
            let dm = ty.module;
            let dn = ty.as_data.decl;
            h = fnv_str(h, &pkg.modules[dm as usize].path);
            if dn != NODE_NONE {
                let da = pkg.module_ast_const(dm);
                let nsp = da.at_const(da.ext_name(dn)).as_data.name.text;
                let dsrc = pkg.modules[dm as usize].source.as_str();
                h = fnv_str(h, dsrc.slice(nsp.start as usize, nsp.end as usize));
            }
            return h;
        },
        _ => {
            let mut s = String::new();
            render_qualified_name(pkg, a, tid, &mut s);
            return fnv_str(h, &s);
        },
    }
}

/// Deterministic canonical type identity hash (`Reflect::type_id::<T>()`): module-path-qualified
/// so identically named structs in different modules never collide, and independent of `ModuleId`/`TypeId`.
pub(package) fn canon_type_id(pkg: &loader::Package, m: ModuleId, tid: TypeId) u64 {
    return canon_type_hash(pkg, m, tid, 14695981039346656037u64, 0);
}

/// Structural equality of two concrete types across modules.
pub(package) fn same_concrete_type(pkg: &loader::Package, m1: ModuleId, t1: TypeId, m2: ModuleId, t2: TypeId) bool {
    return same_concrete_type_i(pkg, m1, t1, m2, t2, 0);
}

fn same_concrete_type_i(pkg: &loader::Package, m1: ModuleId, t1: TypeId, m2: ModuleId, t2: TypeId, depth: u32) bool {
    if t1 == TYPE_NONE || t2 == TYPE_NONE || depth > 32 {
        return false;
    }
    if m1 == m2 && t1 == t2 {
        return true;
    }
    let a1 = pkg.module_ast_const(m1);
    let a2 = pkg.module_ast_const(m2);
    let y1 = *a1.type_at(t1);
    let y2 = *a2.type_at(t2);
    if y1.kind != y2.kind || y1.qualifier != y2.qualifier {
        return false;
    }
    switch y1.kind {
        TypeKind::TYPE_BUILTIN => {
            return y1.builtin() == y2.builtin();
        },
        TypeKind::TYPE_STRUCT | TypeKind::TYPE_ENUM | TypeKind::TYPE_OPAQUE => {
            return y1.module == y2.module && y1.as_data.decl == y2.as_data.decl;
        },
        TypeKind::TYPE_INSTANCE => {
            let i1 = *a1.instance(y1.as_data.inst);
            let i2 = *a2.instance(y2.as_data.inst);
            if i1.module != i2.module || i1.decl != i2.decl || i1.n != i2.n {
                return false;
            }
            for k in 0..i1.n {
                if !same_concrete_type_i(pkg, m1, i1.args[k as usize], m2, i2.args[k as usize], depth + 1) {
                    return false;
                }
            }
            return true;
        },
        TypeKind::TYPE_POINTER | TypeKind::TYPE_REFERENCE | TypeKind::TYPE_SLICE => {
            return same_concrete_type_i(pkg, m1, y1.as_data.elem, m2, y2.as_data.elem, depth + 1);
        },
        TypeKind::TYPE_ARRAY => {
            return y1.as_data.arr.len == y2.as_data.arr.len && same_concrete_type_i(
                pkg,
                m1,
                y1.as_data.arr.elem,
                m2,
                y2.as_data.arr.elem,
                depth + 1,
            );
        },
        TypeKind::TYPE_CONST => {
            return y1.cval() == y2.cval();
        },
        _ => {
            return canon_type_id(pkg, m1, t1) == canon_type_id(pkg, m2, t2);
        },
    }
}

/// Whether declaration `(dm, dnode)` carries at least one custom attribute of concrete type `(am, aty)`.
pub(package) fn decl_has_custom_attr(pkg: &loader::Package, dm: ModuleId, dnode: NodeId, am: ModuleId, aty: TypeId) bool {
    if dnode == NODE_NONE || aty == TYPE_NONE {
        return false;
    }
    let da = pkg.module_ast_const(dm);
    for i in 0..da.custom_attrs.len() {
        let ca = *da.custom_attrs.at(i);
        if ca.owner != dnode {
            continue;
        }
        let cty = da.type_of(ca.expr);
        if cty != TYPE_NONE && same_concrete_type(pkg, dm, cty, am, aty) {
            return true;
        }
    }
    return false;
}
