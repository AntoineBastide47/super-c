// Public HIR and Core IR inspection views for checked Compiler API sessions (`api::ir`).
// Exposes resolved/typed HIR nodes over a byte range (`hir_nodes`) and lowered, borrow-checked,
// drop-elaborated Core IR summaries (`core_function`) for individual functions.
import api::errors as *;
import api::session as ses;
import api::syntax as syn;
import api::semantic as sem;
import lsp::analysis as an;
import lsp::features as feat;
import ast::ast as *;
import ir::core as ir;
import ir::print as irp;
import typechecker::render as rnd;

/// Resolved and typed HIR node within a module, flagging compiler-synthesized (`lowered`) nodes.
pub struct HirNode {
    /// Syntax node classification mapped from the internal AST `NodeKind`.
    pub kind: syn::SyntaxKind,
    /// Source UTF-8 byte range `[start, end)` spanned by the node.
    pub range: syn::TextRange,
    /// True when the node was synthesized during HIR lowering rather than parsed directly from source.
    pub lowered: bool,
    /// Stable key of the referenced definition if name resolution bound this node; `None` otherwise.
    pub resolves_to: Option<sem::SymbolKey>,
    /// Rendered type string for typed expressions/bindings, or empty when untyped.
    pub ty: String,
}

const fn synthesized(a: &Ast, i: NodeId) bool {
    if Ast::in_body(i) {
        return a.hir_body != 0 && (i & NODE_BODY_MASK) >= a.hir_body;
    }
    return a.hir_base != 0 && i >= a.hir_base;
}

/// Return all HIR nodes in `file` contained within `[start, end)`, ordered by span start then outer-first.
/// Errors: `NotChecked` if `s` is unchecked, or `InvalidArgument` if `file` is not in the session.
pub fn hir_nodes(s: &ses::Session, file: str, start: u32, end: u32) Result<Vector<HirNode>, ApiError> {
    if !s.checked() {
        return Err(ApiError::new(Code::NotChecked, "the session holds no analysis of its current inputs"));
    }
    let m = switch s.module_of(file) {
        Some(md) => md.index() as usize,
        None => {
            return Err(ApiError::at(Code::InvalidArgument, "the file is not part of the analysis", file, 0, 0));
        },
    };
    let p = s.package();
    let a = p.modules[m].ast.get_ref();
    let src = p.modules[m].source.as_str();
    let mut ids = Vector::<NodeId>::new();
    let n = a.nnodes();
    for i0 in 1..n {
        let i = a.nth_id(i0);
        let sp = a.at_const(i).span;
        if sp.start >= start && sp.end <= end && sp.end > sp.start {
            ids.push(i);
        }
    }
    ids.sort_by(
        |x: &NodeId, y: &NodeId| {
            let sx = a.at_const(*x).span;
            let sy = a.at_const(*y).span;
            if sx.start != sy.start {
                return sx.start.cmp(&sy.start);
            }
            if sx.end != sy.end {
                return sy.end.cmp(&sx.end);
            }
            return y.cmp(x);
        },
    );
    let mut out = Vector::<HirNode>::with_capacity(ids.len());
    for k in 0..ids.len() {
        let i = ids[k];
        let nd = a.at_const(i);
        let mut key = Option::<sem::SymbolKey>::None;
        let d = a.resolution_def(i);
        if d.node != NODE_NONE {
            key = sem::key_of(s, d);
        }
        let mut ty = String::new();
        if a.valid(i) && a.type_of(i) != TYPE_NONE {
            rnd::render_type_str(p, a, src, a.type_of(i), &mut ty);
        }
        out.push(
            HirNode {
                kind: syn::kind_of(nd.kind),
                range: syn::TextRange { start: nd.span.start, end: nd.span.end },
                lowered: synthesized(a, i),
                resolves_to: key,
                ty: ty,
            },
        );
    }
    return Ok(out);
}

/// Control-flow terminator kind of a Core IR basic block.
@derive(Eq, Format)
pub enum Terminator {
    /// Unconditional branch to a single successor block.
    Goto,
    /// Multi-way discriminant dispatch with a default target plus switch-table edges.
    Switch,
    /// Direct or indirect function call resuming at its continuation block.
    Call,
    /// Function exit returning the value stored in local `0`.
    Return,
    /// Elaborated destructor invocation for a local place before continuing to its successor.
    Drop,
    /// Runtime invariant or bounds check continuing on success.
    Assert,
    /// Diverging terminator indicating statically unreachable control flow.
    Unreachable,
}

/// Local slot of a Core IR body (`name` is empty for compiler temporaries).
pub struct Local {
    /// Source identifier for user bindings and parameters, or empty for compiler temporaries.
    pub name: String,
    /// Rendered type of the local slot, or empty if untyped.
    pub ty: String,
    /// True when the local occupies an incoming parameter slot (`LS_ARG`).
    pub param: bool,
}

/// Summary of one Core IR basic block and its deduplicated successor block indices.
pub struct Block {
    /// Number of straight-line IR statements executed before `terminator`.
    pub statements: u32,
    /// Control-flow exit kind ending this basic block.
    pub terminator: Terminator,
    /// Deduplicated 0-based indices into `CoreFunction.blocks` reachable from `terminator`.
    pub successors: Vector<u32>,
}

/// Direct or indirect call site extracted from a Core IR block terminator.
pub struct Call {
    /// Resolved static callee symbol, or `None` for indirect/dynamic calls.
    pub callee: Option<sem::SymbolKey>,
    /// Source UTF-8 byte range of the call terminator.
    pub range: syn::TextRange,
}

/// Move, borrow (`mutable` indicates `&mut`), or drop event on a Core IR `local`.
pub struct PlaceEvent {
    /// 0-based local slot index into `CoreFunction.locals`.
    pub local: u32,
    /// Source UTF-8 byte range where the move, borrow, or drop occurs.
    pub range: syn::TextRange,
    /// True for `&mut` borrows; always `false` for moves, drops, and shared `&` borrows.
    pub mutable: bool,
}

/// Lowered, borrow-checked, and drop-elaborated Core IR view of a single function body.
pub struct CoreFunction {
    /// Human-readable textual dump of the Core IR body.
    pub text: String,
    /// True when the lowered function retains uninstantiated generic parameters.
    pub generic: bool,
    /// All local slots (return slot `0`, parameters, user locals, and temporaries) indexed by slot ID.
    pub locals: Vector<Local>,
    /// Basic blocks in control-flow graph index order starting at entry block `0`.
    pub blocks: Vector<Block>,
    /// Direct and indirect call sites collected across all block terminators.
    pub calls: Vector<Call>,
    /// User-originated value moves extracted from operands and call arguments.
    pub moves: Vector<PlaceEvent>,
    /// Shared (`&`) and exclusive (`&mut`) borrow events emitted by `RV_REF` assignments.
    pub borrows: Vector<PlaceEvent>,
    /// Elaborated destructor drop points emitted by `TM_DROP` terminators.
    pub drops: Vector<PlaceEvent>,
}

/// Lower the function referenced or defined at byte offset `off` in `file` into a `CoreFunction` view.
/// Errors: `NotChecked` if `s` is unchecked, or `InvalidArgument` if no lowerable function is at `off`.
pub fn core_function(s: &mut ses::Session, file: str, off: u32) Result<CoreFunction, ApiError> {
    if !s.checked() {
        return Err(ApiError::new(Code::NotChecked, "the session holds no analysis of its current inputs"));
    }
    let m = switch s.module_of(file) {
        Some(md) => md.index() as usize,
        None => {
            return Err(ApiError::at(Code::InvalidArgument, "the file is not part of the analysis", file, 0, 0));
        },
    };
    let d = feat::def_at(s.package(), m, off);
    if d.node == NODE_NONE || s.package().modules[d.module as usize].ast.get_ref().at_const(d.node).kind != NodeKind::NODE_FUNCTION {
        return Err(ApiError::at(Code::InvalidArgument, "no function is named here", file, off, off));
    }
    let mut body = ir::CoreBody::new(d, d.module);
    if !an::lower_item(s.package_mut(), d, &mut body) {
        return Err(ApiError::at(Code::InvalidArgument, "the function has no body to lower", file, off, off));
    }
    return Ok(materialize(s, &body));
}

fn user_move(b: &ir::CoreBody, op: u32, start: u32, end: u32, out: &mut Vector<PlaceEvent>) {
    let w = (op / 64) as usize;
    if w >= b.user_moves.len() || (b.user_moves[w] >> (op % 64) as u64 & 1) == 0 {
        return;
    }
    let o = b.operand(op);
    if o.kind == ir::OP_COPY || o.kind == ir::OP_MOVE {
        out.push(PlaceEvent { local: b.place(o.data).base, range: syn::TextRange { start: start, end: end } });
    }
}

fn materialize(s: &ses::Session, b: &ir::CoreBody) CoreFunction {
    let p = s.package();
    let a = p.modules[b.module as usize].ast.get_ref();
    let src = p.modules[b.module as usize].source.as_str();
    let mut f = CoreFunction { text: irp::print_body(b), generic: b.is_generic };
    for i in 0..b.locals_len() {
        let l = b.local(i as u32);
        let mut ty = String::new();
        if l.ty != TYPE_NONE {
            rnd::render_type_str(p, a, src, l.ty, &mut ty);
        }
        let mut name = String::new();
        if l.name_len != 0 {
            let s0 = l.span.start as usize + l.name_off as usize;
            name.push_str(src.slice(s0, s0 + l.name_len as usize));
        }
        f.locals.push(Local { name: name, ty: ty, param: l.storage == ir::LS_ARG });
    }
    for k in 0..b.blocks_len() {
        let bb = b.block(k as u32);
        let t = &bb.term;
        let kind = switch t.kind {
            ir::TM_GOTO => Terminator::Goto,
            ir::TM_SWITCH => Terminator::Switch,
            ir::TM_CALL => Terminator::Call,
            ir::TM_RETURN => Terminator::Return,
            ir::TM_DROP => Terminator::Drop,
            ir::TM_ASSERT => Terminator::Assert,
            _ => Terminator::Unreachable,
        };
        let mut succ = Vector::<u32>::new();
        if t.kind != ir::TM_RETURN && t.kind != ir::TM_UNREACHABLE {
            succ.push(t.t0);
        }
        if t.kind == ir::TM_SWITCH {
            for j in 0..t.sw_len {
                let tg = (b.switch_pair((t.sw_start + j) as usize) & 0xFFFFFFFF) as u32;
                if !succ.contains(&tg) {
                    succ.push(tg);
                }
            }
        }
        f.blocks.push(Block { statements: bb.stmt_len, terminator: kind, successors: succ });
        if t.kind == ir::TM_CALL {
            let mut callee = Option::<sem::SymbolKey>::None;
            if t.callee.node != NODE_NONE {
                callee = sem::key_of(s, t.callee);
            }
            f.calls.push(Call { callee: callee, range: syn::TextRange { start: t.span.start, end: t.span.end } });
            for j in 0..t.args_len {
                user_move(b, b.oper_arg((t.args_start + j) as usize), t.span.start, t.span.end, &mut f.moves);
            }
        }
        if t.kind == ir::TM_DROP {
            f.drops.push(
                PlaceEvent { local: b.place(t.a).base, range: syn::TextRange { start: t.span.start, end: t.span.end } },
            );
        }
        for si in bb.stmt_start..bb.stmt_start + bb.stmt_len {
            let st = b.stmt(si);
            if st.kind != ir::ST_ASSIGN {
                continue;
            }
            let rv = b.rvalue(st.rvalue);
            let r = syn::TextRange { start: st.span.start, end: st.span.end };
            if rv.kind == ir::RV_REF {
                f.borrows.push(PlaceEvent { local: b.place(rv.a).base, range: r, mutable: rv.b == 1 });
            } else if rv.kind == ir::RV_USE {
                user_move(b, rv.a, r.start, r.end, &mut f.moves);
            } else if rv.kind == ir::RV_AGGREGATE {
                for j in 0..rv.b {
                    user_move(b, b.oper_arg((rv.a + j) as usize), r.start, r.end, &mut f.moves);
                }
            }
        }
    }
    return f;
}
