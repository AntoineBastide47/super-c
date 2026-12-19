// Unsafe-pattern lints run over typed modules in `lint_package`:
// 1. Inline `simd::load_unaligned` / `simd::store_unaligned` on a sliceable container (`&x[i]` or
//    `x.as_ptr() + i`): suggest safe `simd::load` / `simd::store`.
// 2. Inline raw-pointer indexing or deref on a sliceable container (`x.as_ptr()[i]`,
//    `*(x.as_ptr() + i)`, `*x.as_ptr()`): suggest direct indexing or `as_slice()`.
// 3. Local `let p = x.as_ptr()` / `x.as_mut_ptr()` on a sliceable container whose uses are only
//    indexing, deref, pointer-offset deref/index, or `simd::{load,store}_unaligned`, with no
//    conflicting mutation or borrow of `x` while `p` is live: suggest `as_slice()` / `as_mut_slice()`.
import ast::ast as ast;
import lexer::token_type as tt;
import lexer::token as tok;
import module::loader as loader;
import utils::errors as diag;
import utils::diag_codes as dc;

// Context of a pointer subexpression within its immediate parent.
const UC_OTHER: u8 = 0;
const UC_INDEX_OBJ: u8 = 1; // `p[i]`
const UC_DEREF: u8 = 2; // `*p`
const UC_SIMD_PTR: u8 = 3; // arg 0 of `simd::load_unaligned` / `simd::store_unaligned`

fn id_valid(a: &ast::Ast, id: ast::NodeId) bool {
    if id == ast::NODE_NONE {
        return false;
    }
    let raw = (id & ast::NODE_BODY_MASK) as usize;
    let lim = if (id & ast::NODE_BODY) != 0 {
        a.b.nodes.len()
    } else {
        a.nodes.len()
    };
    return raw < lim;
}

fn span_text<'a>(src: str<'a>, a: &ast::Ast, id: ast::NodeId) str<'a> {
    if !id_valid(a, id) {
        return "";
    }
    let sp = a.at_const(id).span;
    if sp.start as usize <= sp.end as usize && sp.end as usize <= src.len() {
        return src[sp.start as usize..sp.end as usize];
    }
    return "";
}

fn ident_name<'a>(src: str<'a>, a: &ast::Ast, id: ast::NodeId) str<'a> {
    if !id_valid(a, id) {
        return "";
    }
    if a.at_const(id).kind == ast::NodeKind::NODE_IDENTIFIER {
        return span_text(src, a, id);
    }
    return "";
}

// Peel outer `unsafe` unary wrappers to inspect the underlying expression.
fn peel_unsafe(a: &ast::Ast, id0: ast::NodeId) ast::NodeId {
    let mut id = id0;
    for _ in 0..8 {
        if !id_valid(a, id) {
            break;
        }
        let n = a.at_const(id);
        if n.kind == ast::NodeKind::NODE_UNARY && n.as_unary().op == tt::TokenType::Unsafe {
            id = n.as_unary().operand;
        } else {
            break;
        }
    }
    return id;
}

// Whether `ty` (through references) is a known builtin/std sliceable container (`[]T`, `[T; N]`,
// `str`, `std::vector::Vector`, `std::string::String`).
fn is_sliceable_type(p: &loader::Package, a: &ast::Ast, ty0: ast::TypeId) bool {
    let mut ty = ty0;
    for _ in 0..6 {
        if ty == ast::TYPE_NONE {
            return false;
        }
        let y = *a.type_at(ty);
        if y.kind == ast::TypeKind::TYPE_REFERENCE {
            ty = y.as_data.elem;
            continue;
        }
        if y.kind == ast::TypeKind::TYPE_SLICE || y.kind == ast::TypeKind::TYPE_ARRAY {
            return true;
        }
        if y.kind == ast::TypeKind::TYPE_STRUCT || y.kind == ast::TypeKind::TYPE_INSTANCE {
            let (dm, dd) = if y.kind == ast::TypeKind::TYPE_STRUCT {
                (y.module, y.as_data.decl)
            } else {
                let inst = *a.instance(y.as_data.inst);
                (inst.module, inst.decl)
            };
            if dm as usize >= p.modules.len() || !p.modules[dm as usize].has_ast {
                return false;
            }
            let mp = p.modules[dm as usize].path.as_str();
            let is_vec_mod = mp == "std::vector" || mp == "__std::vector";
            let is_str_mod = mp == "std::string" || mp == "__std::string";
            let is_s_mod = mp == "std::str" || mp == "__std::str";
            if !is_vec_mod && !is_str_mod && !is_s_mod {
                return false;
            }
            let da = p.module_ast_const(dm);
            let dsrc = p.modules[dm as usize].orig_source();
            let nm = ident_name(dsrc, da, da.ext_name(dd));
            return is_vec_mod && nm == "Vector" || is_str_mod && nm == "String" || is_s_mod && nm == "str";
        }
        return false;
    }
    return false;
}

// Whether `id` reaches its container through a raw-pointer dereference (`(*ptr).as_mut_ptr()` or
// `(*ptr).field.as_mut_ptr()`), e.g., concurrent `UnsafeCell<Vector<T>>` disjoint-slot access where
// forming `&mut Vector<T>` via `as_mut_slice()` would alias across threads.
fn recv_through_raw_ptr(a: &ast::Ast, id0: ast::NodeId) bool {
    let mut cur = peel_unsafe(a, id0);
    for _ in 0..8 {
        if !id_valid(a, cur) {
            return false;
        }
        let n = *a.at_const(cur);
        if n.kind == ast::NodeKind::NODE_UNARY && n.as_unary().op == tt::TokenType::Star {
            let opnd = n.as_unary().operand;
            if id_valid(a, opnd) {
                let ot = a.type_of(opnd);
                if ot != ast::TYPE_NONE && a.type_at(ot).kind == ast::TypeKind::TYPE_POINTER {
                    return true;
                }
            }
            cur = peel_unsafe(a, opnd);
            continue;
        }
        if n.kind == ast::NodeKind::NODE_MEMBER && !n.as_member().path {
            cur = peel_unsafe(a, n.as_member().object);
            continue;
        }
        return false;
    }
    return false;
}

// If `id` is a 0-arg `.as_ptr()` or `.as_mut_ptr()` call on a sliceable container, returns
// `(true, is_mut, receiver_node)`.
fn as_ptr_call(p: &loader::Package, a: &ast::Ast, src: str, id0: ast::NodeId) (bool, bool, ast::NodeId) {
    let id = peel_unsafe(a, id0);
    if !id_valid(a, id) || a.at_const(id).kind != ast::NodeKind::NODE_CALL {
        return (false, false, ast::NODE_NONE);
    }
    let cd = a.at_const(id).as_data.call;
    if cd.args.len != 0 || !id_valid(a, cd.callee) {
        return (false, false, ast::NODE_NONE);
    }
    let cn = *a.at_const(cd.callee);
    if cn.kind != ast::NodeKind::NODE_MEMBER {
        return (false, false, ast::NODE_NONE);
    }
    let md = cn.as_member();
    if md.path || md.targs.len != 0 || !id_valid(a, md.object) {
        return (false, false, ast::NODE_NONE);
    }
    let mname = ident_name(src, a, md.member);
    let is_mut = mname == "as_mut_ptr";
    if !is_mut && mname != "as_ptr" {
        return (false, false, ast::NODE_NONE);
    }
    if recv_through_raw_ptr(a, md.object) {
        return (false, false, ast::NODE_NONE);
    }
    let rty = a.type_of(md.object);
    if !is_sliceable_type(p, a, rty) {
        return (false, false, ast::NODE_NONE);
    }
    return (true, is_mut, md.object);
}

// Whether `call_id` calls `std::simd::load_unaligned` (1) or `std::simd::store_unaligned` (2), else 0.
fn simd_unaligned_kind(p: &loader::Package, a: &ast::Ast, src: str, call_id: ast::NodeId) u8 {
    if !id_valid(a, call_id) || a.at_const(call_id).kind != ast::NodeKind::NODE_CALL {
        return 0;
    }
    let cd = a.at_const(call_id).as_data.call;
    if cd.args.len == 0 || !id_valid(a, cd.callee) {
        return 0;
    }
    let mut cal = cd.callee;
    if a.at_const(cal).kind == ast::NodeKind::NODE_GENERIC_SPECIALIZATION {
        cal = a.at_const(cal).as_data.specialization.expression;
    }
    if !id_valid(a, cal) {
        return 0;
    }
    let (leaf, leaf_id) = if a.at_const(cal).kind == ast::NodeKind::NODE_MEMBER {
        let mem = a.at_const(cal).as_member().member;
        (ident_name(src, a, mem), mem)
    } else if a.at_const(cal).kind == ast::NodeKind::NODE_IDENTIFIER {
        (ident_name(src, a, cal), cal)
    } else {
        ("", ast::NODE_NONE)
    };
    let kind: u8 = if leaf == "load_unaligned" {
        1
    } else if leaf == "store_unaligned" {
        2
    } else {
        0
    };
    if kind == 0 {
        return 0;
    }
    let mut fmod: usize = p.modules.len();
    if let Some(ci) = a.call_info.get(&call_id) {
        fmod = (*ci >> 40) as usize;
    } else {
        if id_valid(a, leaf_id) {
            let d = a.resolution_def(leaf_id);
            if d.node != ast::NODE_NONE {
                fmod = d.module as usize;
            }
        }
    }
    if fmod < p.modules.len() {
        let mp = p.modules[fmod].path.as_str();
        if mp == "std::simd" || mp == "__std::simd" || mp.starts_with("std::simd::") || mp.starts_with("__std::simd::") {
            return kind;
        }
    }
    return 0;
}

// Whether `expr` is an inline raw-pointer expression directly derived from a sliceable container:
// `x.as_ptr()`, `x.as_mut_ptr()`, `x.as_ptr() + idx`, or (when `allow_addr`) `&x[idx]`.
fn inline_slice_ptr(p: &loader::Package, a: &ast::Ast, src: str, id0: ast::NodeId, allow_addr: bool) bool {
    let id = peel_unsafe(a, id0);
    if !id_valid(a, id) {
        return false;
    }
    let (ok, _, _) = as_ptr_call(p, a, src, id);
    if ok {
        return true;
    }
    let n = *a.at_const(id);
    if n.kind == ast::NodeKind::NODE_BINARY && n.as_binary().op == tt::TokenType::Plus {
        let (lok, _, _) = as_ptr_call(p, a, src, n.as_binary().left);
        return lok;
    }
    if allow_addr && n.kind == ast::NodeKind::NODE_UNARY && n.as_unary().op == tt::TokenType::Ampersand {
        let opnd = peel_unsafe(a, n.as_unary().operand);
        if id_valid(a, opnd) && a.at_const(opnd).kind == ast::NodeKind::NODE_INDEX {
            let obj = a.at_const(opnd).as_data.index.object;
            if id_valid(a, obj) && is_sliceable_type(p, a, a.type_of(obj)) {
                return true;
            }
        }
    }
    return false;
}

// Extract root local binding and outermost field name for `v` or `v.field(.sub)*`.
// Returns `(root_decl_node, field_start, field_end)` where `root_decl_node == NODE_NONE` if not a local root.
fn place_root(a: &ast::Ast, mi: ast::ModuleId, id0: ast::NodeId) (ast::NodeId, u32, u32) {
    let mut cur = peel_unsafe(a, id0);
    let mut f_start: u32 = 0;
    let mut f_end: u32 = 0;
    for _ in 0..8 {
        if !id_valid(a, cur) {
            return (ast::NODE_NONE, 0, 0);
        }
        let n = *a.at_const(cur);
        if n.kind == ast::NodeKind::NODE_IDENTIFIER {
            let d = a.resolution_def(cur);
            if d.node != ast::NODE_NONE && d.module == mi {
                return (d.node, f_start, f_end);
            }
            return (ast::NODE_NONE, 0, 0);
        }
        if n.kind == ast::NodeKind::NODE_MEMBER {
            let md = n.as_member();
            if md.path || !id_valid(a, md.member) {
                return (ast::NODE_NONE, 0, 0);
            }
            let msp = a.at_const(md.member).span;
            f_start = msp.start;
            f_end = msp.end;
            cur = peel_unsafe(a, md.object);
            continue;
        }
        return (ast::NODE_NONE, 0, 0);
    }
    return (ast::NODE_NONE, 0, 0);
}

const fn is_assign_op(op: tt::TokenType) bool {
    return op == tt::TokenType::Equal || op == tt::TokenType::PlusEqual || op == tt::TokenType::MinusEqual || op == tt::TokenType::StarEqual || op == tt::TokenType::SlashEqual || op == tt::TokenType::PercentEqual || op == tt::TokenType::AmpersandEqual || op == tt::TokenType::PipeEqual || op == tt::TokenType::CaretEqual || op == tt::TokenType::LeftShiftEqual || op == tt::TokenType::RightShiftEqual;
}

const fn is_pure_read_method(name: str) bool {
    return name == "len" || name == "is_empty" || name == "cap" || name == "capacity" || name == "as_ptr" || name == "as_slice" || name == "as_str" || name == "at" || name == "get";
}

@derive(Copy)
struct PtrCand {
    decl: ast::NodeId,
    span: tok::Span,
    init_start: u32,
    init_end: u32,
    is_mut: bool,
    recv_root: ast::NodeId,
    f_start: u32,
    f_end: u32,
    last_use_end: u32,
    uses: u32,
    ok: bool,
}

@derive(Copy)
struct Conflict {
    root: ast::NodeId,
    f_start: u32,
    f_end: u32,
    whole: bool,
    is_mut_op: bool,
    start: u32,
    end: u32,
}

struct FnScan {
    cands: Vector<PtrCand>,
    conflicts: Vector<Conflict>,
    loop_ends: Vector<u32>,
    in_closure: u32,
}

extend FnScan {
    fn new() FnScan {
        return FnScan {
            cands: Vector::<PtrCand>::new(),
            conflicts: Vector::<Conflict>::new(),
            loop_ends: Vector::<u32>::new(),
            in_closure: 0,
        };
    }

    const fn find_cand(self: &Self, decl: ast::NodeId) i32 {
        for i in 0..self.cands.len() {
            if self.cands[i].decl == decl {
                return i as i32;
            }
        }
        return -1;
    }

    fn add_conflict(self: &mut Self, root: ast::NodeId, fs: u32, fe: u32, whole: bool, is_mut_op: bool, sp: tok::Span) {
        if root == ast::NODE_NONE {
            return;
        }
        self.conflicts.push(
            Conflict {
                root: root,
                f_start: fs,
                f_end: fe,
                whole: whole,
                is_mut_op: is_mut_op,
                start: sp.start,
                end: sp.end,
            },
        );
    }

    const fn note_use(self: &mut Self, idx: usize, sp: tok::Span, allowed: bool) {
        let mut c = self.cands[idx];
        c.uses += 1;
        if !allowed || self.in_closure != 0 {
            c.ok = false;
        }
        let mut end = sp.end;
        // Extend live range to the end of any enclosing loop that starts after `let p` so mutations
        // later in the same loop body conflict across the back-edge.
        for li in 0..self.loop_ends.len() {
            let le = self.loop_ends[li];
            if le > end && le > c.init_end {
                end = le;
            }
        }
        if end > c.last_use_end {
            c.last_use_end = end;
        }
        self.cands.set(idx, c);
    }
}

// Pass 1: collect candidate `let p = x.as_ptr()` / `x.as_mut_ptr()` declarations in a function body.
fn collect_cands(p: &loader::Package, a: &ast::Ast, src: str, mi: ast::ModuleId, id: ast::NodeId, st: &mut FnScan) {
    if !id_valid(a, id) {
        return;
    }
    let n = *a.at_const(id);
    switch n.kind {
        NODE_BLOCK | NODE_SELECT => {
            let list = n.as_data.block.statements;
            for i in 0..list.len {
                collect_cands(p, a, src, mi, a.list(list)[i as usize], st);
            }
        },
        NODE_LET => {
            let ld = n.as_let();
            if !ld.is_mutable && ld.name != ast::NODE_NONE && a.at_const(ld.name).kind == ast::NodeKind::NODE_IDENTIFIER && ld.value != ast::NODE_NONE {
                let (ok, is_mut, recv) = as_ptr_call(p, a, src, ld.value);
                if ok {
                    let (root, fs, fe) = place_root(a, mi, recv);
                    if root != ast::NODE_NONE {
                        let vsp = a.at_const(ld.value).span;
                        st.cands.push(
                            PtrCand {
                                decl: id,
                                span: vsp,
                                init_start: n.span.start,
                                init_end: n.span.end,
                                is_mut: is_mut,
                                recv_root: root,
                                f_start: fs,
                                f_end: fe,
                                last_use_end: 0,
                                uses: 0,
                                ok: true,
                            },
                        );
                    }
                }
            }
            collect_cands(p, a, src, mi, ld.value, st);
        },
        NODE_IF => {
            let d = n.as_data.if_stmt;
            collect_cands(p, a, src, mi, d.condition, st);
            collect_cands(p, a, src, mi, d.then_branch, st);
            collect_cands(p, a, src, mi, d.else_branch, st);
        },
        NODE_WHILE => {
            let wd = n.as_while();
            collect_cands(p, a, src, mi, wd.condition, st);
            collect_cands(p, a, src, mi, wd.body, st);
        },
        NODE_FOR | NODE_INLINE_FOR | NODE_PARALLEL_FOR => {
            let fd = a.ext_for(id);
            collect_cands(p, a, src, mi, fd.iterable, st);
            collect_cands(p, a, src, mi, fd.body, st);
        },
        NODE_MATCH => {
            let md = n.as_data.match_expr;
            collect_cands(p, a, src, mi, md.value, st);
            for i in 0..md.arms.len {
                let aid = a.list(md.arms)[i as usize];
                if id_valid(a, aid) {
                    collect_cands(p, a, src, mi, a.at_const(aid).as_data.match_arm.body, st);
                }
            }
        },
        NODE_SELECT_ARM => {
            collect_cands(p, a, src, mi, n.as_select_arm().body, st);
        },
        NODE_EXPRESSION_STATEMENT | NODE_DEFER | NODE_LAUNCH => {
            collect_cands(p, a, src, mi, n.as_single().value, st);
        },
        NODE_UNARY => {
            collect_cands(p, a, src, mi, n.as_unary().operand, st);
        },
        _ => {},
    }
}

// Pass 2: walk expressions & statements to validate uses of candidates, record receiver conflicts,
// and emit inline slice/SIMD raw-pointer warnings.
fn walk_node(
    p: &loader::Package,
    a: &ast::Ast,
    src: str,
    mi: ast::ModuleId,
    id: ast::NodeId,
    ctx: u8,
    st: &mut FnScan,
    errs: &mut diag::Errors,
) {
    if !id_valid(a, id) {
        return;
    }
    let n = *a.at_const(id);
    switch n.kind {
        NODE_BLOCK | NODE_SELECT => {
            let list = n.as_data.block.statements;
            for i in 0..list.len {
                walk_node(p, a, src, mi, a.list(list)[i as usize], UC_OTHER, st, errs);
            }
        },
        NODE_LET => {
            walk_node(p, a, src, mi, n.as_let().value, UC_OTHER, st, errs);
        },
        NODE_EXPRESSION_STATEMENT | NODE_DEFER | NODE_LAUNCH => {
            walk_node(p, a, src, mi, n.as_single().value, UC_OTHER, st, errs);
        },
        NODE_RETURN => {
            let list = n.as_data.return_stmt.values;
            for i in 0..list.len {
                walk_node(p, a, src, mi, a.list(list)[i as usize], UC_OTHER, st, errs);
            }
        },
        NODE_BREAK => {
            walk_node(p, a, src, mi, n.as_data.flow.value, UC_OTHER, st, errs);
        },
        NODE_RANGE => {
            let rd = n.as_pattern_range();
            walk_node(p, a, src, mi, rd.start, UC_OTHER, st, errs);
            walk_node(p, a, src, mi, rd.end, UC_OTHER, st, errs);
        },
        NODE_IF => {
            let d = n.as_data.if_stmt;
            walk_node(p, a, src, mi, d.condition, UC_OTHER, st, errs);
            walk_node(p, a, src, mi, d.then_branch, UC_OTHER, st, errs);
            walk_node(p, a, src, mi, d.else_branch, UC_OTHER, st, errs);
        },
        NODE_WHILE => {
            let wd = n.as_while();
            st.loop_ends.push(n.span.end);
            walk_node(p, a, src, mi, wd.condition, UC_OTHER, st, errs);
            walk_node(p, a, src, mi, wd.body, UC_OTHER, st, errs);
            let _ = st.loop_ends.pop();
        },
        NODE_FOR | NODE_INLINE_FOR | NODE_PARALLEL_FOR => {
            let fd = a.ext_for(id);
            walk_node(p, a, src, mi, fd.iterable, UC_OTHER, st, errs);
            st.loop_ends.push(n.span.end);
            walk_node(p, a, src, mi, fd.body, UC_OTHER, st, errs);
            let _ = st.loop_ends.pop();
        },
        NODE_MATCH => {
            let md = n.as_data.match_expr;
            walk_node(p, a, src, mi, md.value, UC_OTHER, st, errs);
            for i in 0..md.arms.len {
                let aid = a.list(md.arms)[i as usize];
                if id_valid(a, aid) {
                    let ma = a.at_const(aid).as_data.match_arm;
                    walk_node(p, a, src, mi, ma.guard, UC_OTHER, st, errs);
                    walk_node(p, a, src, mi, ma.body, UC_OTHER, st, errs);
                }
            }
        },
        NODE_SELECT_ARM => {
            let sa = n.as_select_arm();
            walk_node(p, a, src, mi, sa.op, UC_OTHER, st, errs);
            walk_node(p, a, src, mi, sa.value, UC_OTHER, st, errs);
            walk_node(p, a, src, mi, sa.body, UC_OTHER, st, errs);
        },
        NODE_CLOSURE => {
            st.in_closure += 1;
            walk_node(p, a, src, mi, a.ext(id).closure.body, UC_OTHER, st, errs);
            st.in_closure -= 1;
        },
        NODE_IDENTIFIER => {
            let d = a.resolution_def(id);
            if d.node != ast::NODE_NONE && d.module == mi {
                let ci = st.find_cand(d.node);
                if ci >= 0 {
                    let allowed = ctx == UC_INDEX_OBJ || ctx == UC_DEREF || ctx == UC_SIMD_PTR;
                    st.note_use(ci as usize, n.span, allowed);
                }
            }
        },
        NODE_INDEX => {
            let ix = n.as_data.index;
            if !a.bc_cut_at(id, n.span) && inline_slice_ptr(p, a, src, ix.object, false) {
                errs.warn_span(
                    dc::RAW_PTR_SLICE_ACCESS,
                    n.span,
                    format("avoid raw-pointer indexing on sliceable container; index directly or use 'as_slice()'"),
                );
            }
            walk_node(p, a, src, mi, ix.object, UC_INDEX_OBJ, st, errs);
            walk_node(p, a, src, mi, ix.index, UC_OTHER, st, errs);
        },
        NODE_UNARY => {
            let ud = n.as_unary();
            if ud.op == tt::TokenType::Unsafe {
                walk_node(p, a, src, mi, ud.operand, ctx, st, errs);
            } else if ud.op == tt::TokenType::Star {
                if !a.bc_cut_at(id, n.span) && inline_slice_ptr(p, a, src, ud.operand, false) {
                    errs.warn_span(
                        dc::RAW_PTR_SLICE_ACCESS,
                        n.span,
                        format(
                            "avoid raw-pointer dereference on sliceable container; index directly or use 'as_slice()'",
                        ),
                    );
                }
                walk_node(p, a, src, mi, ud.operand, UC_DEREF, st, errs);
            } else if ud.op == tt::TokenType::Ampersand {
                let (root, fs, fe) = place_root(a, mi, ud.operand);
                if root != ast::NODE_NONE {
                    let is_mut = ud.qualifier == ast::TypeQualifier::TYPE_QUAL_MUT;
                    st.add_conflict(root, fs, fe, fs == fe, is_mut, n.span);
                }
                walk_node(p, a, src, mi, ud.operand, UC_OTHER, st, errs);
            } else {
                walk_node(p, a, src, mi, ud.operand, UC_OTHER, st, errs);
            }
        },
        NODE_BINARY | NODE_ASSIGNMENT => {
            let bd = n.as_binary();
            if n.kind == ast::NodeKind::NODE_ASSIGNMENT || is_assign_op(bd.op) {
                let (root, fs, fe) = place_root(a, mi, bd.left);
                if root != ast::NODE_NONE {
                    st.add_conflict(root, fs, fe, fs == fe, true, n.span);
                }
                // Assignment to `v[i]` mutates `v` (or `self.v`).
                let lp = peel_unsafe(a, bd.left);
                if id_valid(a, lp) && a.at_const(lp).kind == ast::NodeKind::NODE_INDEX {
                    let (iroot, ifs, ife) = place_root(a, mi, a.at_const(lp).as_data.index.object);
                    if iroot != ast::NODE_NONE {
                        st.add_conflict(iroot, ifs, ife, ifs == ife, true, n.span);
                    }
                }
                walk_node(p, a, src, mi, bd.left, UC_OTHER, st, errs);
                walk_node(p, a, src, mi, bd.right, UC_OTHER, st, errs);
            } else if bd.op == tt::TokenType::Plus && (ctx == UC_INDEX_OBJ || ctx == UC_DEREF || ctx == UC_SIMD_PTR) {
                // `p + i` feeding directly into `*(p + i)`, `(p + i)[k]`, or `simd::{load,store}_unaligned(p + i)`.
                walk_node(p, a, src, mi, bd.left, ctx, st, errs);
                walk_node(p, a, src, mi, bd.right, UC_OTHER, st, errs);
            } else {
                walk_node(p, a, src, mi, bd.left, UC_OTHER, st, errs);
                walk_node(p, a, src, mi, bd.right, UC_OTHER, st, errs);
            }
        },
        NODE_CALL => {
            let cd = n.as_data.call;
            let sk = simd_unaligned_kind(p, a, src, id);
            if sk != 0 && cd.args.len > 0 {
                let a0 = a.list(cd.args)[0];
                if !a.bc_cut_at(id, n.span) && inline_slice_ptr(p, a, src, a0, true) {
                    if sk == 1 {
                        errs.warn_span(
                            dc::RAW_PTR_SIMD_UNALIGNED,
                            n.span,
                            format("use safe 'simd::load' on a slice instead of 'simd::load_unaligned'"),
                        );
                    } else {
                        errs.warn_span(
                            dc::RAW_PTR_SIMD_UNALIGNED,
                            n.span,
                            format("use safe 'simd::store' on a slice instead of 'simd::store_unaligned'"),
                        );
                    }
                }
            }
            // Method call receiver conflict tracking (`self.foo()`, `v.push()`, `self.buf.clear()`).
            if id_valid(a, cd.callee) && a.at_const(cd.callee).kind == ast::NodeKind::NODE_MEMBER {
                let md = a.at_const(cd.callee).as_member();
                if !md.path {
                    let mname = ident_name(src, a, md.member);
                    let (root, fs, fe) = place_root(a, mi, md.object);
                    if root != ast::NODE_NONE {
                        let is_mut_op = !is_pure_read_method(mname);
                        st.add_conflict(root, fs, fe, fs == fe, is_mut_op, n.span);
                    }
                }
            }
            walk_node(p, a, src, mi, cd.callee, UC_OTHER, st, errs);
            for i in 0..cd.args.len {
                let arg = a.list(cd.args)[i as usize];
                let actx = if sk != 0 && i == 0 {
                    UC_SIMD_PTR
                } else {
                    UC_OTHER
                };
                // Passing a local directly by value (move) or as argument can alias/mutate it.
                let (aroot, afs, afe) = place_root(a, mi, arg);
                if aroot != ast::NODE_NONE {
                    let aty = a.type_of(arg);
                    let is_ref = aty != ast::TYPE_NONE && a.type_at(aty).kind == ast::TypeKind::TYPE_REFERENCE;
                    st.add_conflict(aroot, afs, afe, afs == afe, !is_ref, a.at_const(arg).span);
                }
                walk_node(p, a, src, mi, arg, actx, st, errs);
            }
        },
        NODE_MEMBER => {
            let md = n.as_member();
            if !md.path {
                walk_node(p, a, src, mi, md.object, UC_OTHER, st, errs);
            }
        },
        NODE_CAST => {
            walk_node(p, a, src, mi, n.as_cast().expression, UC_OTHER, st, errs);
        },
        NODE_GENERIC_SPECIALIZATION => {
            walk_node(p, a, src, mi, n.as_data.specialization.expression, UC_OTHER, st, errs);
        },
        NODE_ARRAY_LITERAL | NODE_TUPLE => {
            let al = n.as_array_literal();
            for i in 0..al.elements.len {
                walk_node(p, a, src, mi, a.list(al.elements)[i as usize], UC_OTHER, st, errs);
            }
        },
        NODE_STRUCT_INITIALIZER => {
            let si = n.as_data.struct_initializer;
            for i in 0..si.fields.len {
                let fid = a.list(si.fields)[i as usize];
                if id_valid(a, fid) {
                    walk_node(p, a, src, mi, a.at_const(fid).as_data.field_initializer.value, UC_OTHER, st, errs);
                }
            }
        },
        _ => {},
    }
}

fn check_fn_body(
    p: &loader::Package,
    a: &ast::Ast,
    src: str,
    mi: ast::ModuleId,
    body: ast::NodeId,
    errs: &mut diag::Errors,
) {
    if !id_valid(a, body) {
        return;
    }
    let mut st = FnScan::new();
    collect_cands(p, a, src, mi, body, &mut st);
    walk_node(p, a, src, mi, body, UC_OTHER, &mut st, errs);
    for ci in 0..st.cands.len() {
        let mut c = st.cands[ci];
        if !c.ok || c.uses == 0 || a.bc_cut_at(c.decl, c.span) {
            continue;
        }
        let c_field = if c.f_end > c.f_start && c.f_end as usize <= src.len() {
            src[c.f_start as usize..c.f_end as usize]
        } else {
            ""
        };
        for ki in 0..st.conflicts.len() {
            let cf = st.conflicts[ki];
            if cf.root != c.recv_root {
                continue;
            }
            // Ignore the `let p = recv.as_ptr()` initializer itself.
            if cf.start >= c.init_start && cf.end <= c.init_end {
                continue;
            }
            if cf.end <= c.init_end || cf.start >= c.last_use_end {
                continue;
            }
            if !c.is_mut && !cf.is_mut_op {
                continue;
            }
            let same_field = if cf.whole || c_field.len() == 0 {
                true
            } else if cf.f_end > cf.f_start && cf.f_end as usize <= src.len() {
                src[cf.f_start as usize..cf.f_end as usize] == c_field
            } else {
                true
            };
            if same_field {
                c.ok = false;
                break;
            }
        }
        if c.ok {
            if c.is_mut {
                errs.warn_span(
                    dc::RAW_PTR_SLICE_ACCESS,
                    c.span,
                    format("avoid raw pointer 'as_mut_ptr()' for local indexing/SIMD; use 'as_mut_slice()' instead"),
                );
            } else {
                errs.warn_span(
                    dc::RAW_PTR_SLICE_ACCESS,
                    c.span,
                    format("avoid raw pointer 'as_ptr()' for local indexing/SIMD; use 'as_slice()' instead"),
                );
            }
        }
    }
}

/// Run unsafe-pattern lints on module `mi`, recording any warnings into `errs`.
pub(package) fn check_module(p: &loader::Package, mi: usize, errs: &mut diag::Errors) {
    if !p.modules[mi].has_ast {
        return;
    }
    let a = p.module_ast_const(mi as ast::ModuleId);
    let src = p.modules[mi].orig_source();
    if !id_valid(a, a.root) || a.at_const(a.root).kind != ast::NodeKind::NODE_PROGRAM {
        return;
    }
    let items = a.at_const(a.root).as_data.program.items;
    for i in 0..items.len {
        let id = a.list(items)[i as usize];
        if !id_valid(a, id) {
            continue;
        }
        let n = *a.at_const(id);
        if n.kind == ast::NodeKind::NODE_FUNCTION {
            let fd = a.ext(id).function;
            check_fn_body(p, a, src, mi as ast::ModuleId, fd.body, errs);
        } else if n.kind == ast::NodeKind::NODE_EXTEND {
            let ed = a.ext_extend(id);
            for j in 0..ed.items.len {
                let mid = a.list(ed.items)[j as usize];
                if !id_valid(a, mid) || a.at_const(mid).kind != ast::NodeKind::NODE_FUNCTION {
                    continue;
                }
                let fd = a.ext(mid).function;
                check_fn_body(p, a, src, mi as ast::ModuleId, fd.body, errs);
            }
        }
    }
}
