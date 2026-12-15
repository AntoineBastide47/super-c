// AST-to-HIR lowering: per module, after resolve and before typecheck, every sugar-keyword marker
// (launch, select, parallel for) is rewritten in place into core-language nodes, so no later stage sees
// a sugar node; a new sugar keyword needs a lexer token, a parser marker, one entry here, and a formatter
// arm. Generated nodes take fresh ids appended to the arena and spans that borrow existing source text (a
// keyword's own bytes), so diagnostics stay exact. Resolve has already run: every identifier built here
// has its resolution seeded from the package's SugarItem table; this pass never performs a name lookup.

import ast::ast as *;
import lexer::token as tok;
import lexer::token_type as tt;
import module::loader as loader;

/// Lower module `i` to HIR in place: the Ast never leaves its slot, so shim lookups that land back on
/// this module read the live tree. Safe to call after resolve errors: unresolved markers are skipped.
pub(package) fn lower_module(p: &mut loader::Package, i: usize) {
    p.modules[i].ast.get_mut().hir_base = p.modules[i].ast.get_mut().nodes.len() as u32;
    p.modules[i].ast.get_mut().hir_body = p.modules[i].ast.get_mut().b.nodes.len() as u32;
    // No markers parsed: the arena already is the HIR.
    if p.modules[i].ast.get_ref().sugar_marks == 0 {
        return;
    }
    // The SugarItem table answers from the package index.
    p.ensure_index();
    let aptr = p.modules[i].ast.get_mut() as *mut Ast;
    desugar_ast(unsafe &mut *aptr, p);
}

fn desugar_ast(ast: &mut Ast, package: *const loader::Package) {
    // Nodes appended below hold no markers, so the pre-loop count is the whole search space. A nested
    // `select` has a LOWER id than the one containing it (the parser adds a parent after its children), so
    // it is lowered first and the outer lowering moves the finished block.
    // Each arena is scanned over its pre-loop count with the sink on that arena: a lowering
    // appends to the arena of its marker.
    let n = ast.nodes.len();
    ast.sink_body = false;
    for i in 0..n {
        lower_marker(ast, package, i as NodeId);
    }
    let nb = ast.b.nodes.len();
    ast.sink_body = true;
    for i in 0..nb {
        lower_marker(ast, package, i as NodeId | NODE_BODY);
    }
    ast.sink_body = false;
}

fn lower_marker(ast: &mut Ast, package: *const loader::Package, i: NodeId) {
    let kind = ast.at_const(i).kind;
    if kind == NodeKind::NODE_LAUNCH {
        lower_to_core_call(ast, unsafe (&*package).sugar_item(loader::SugarItem::SI_SUBMIT), i);
    } else if kind == NodeKind::NODE_SELECT {
        lower_select(ast, package, i);
    } else if kind == NodeKind::NODE_PARALLEL_FOR {
        lower_parallel_for(ast, package, i);
    } else if kind == NodeKind::NODE_BINARY && unsafe ast.at_const(i).as_data.binary.op == tt::TokenType::PipeGreater {
        lower_pipe(ast, i);
    } else if kind == NodeKind::NODE_MATCHES {
        lower_matches(ast, i);
    }
}

// `matches(val, pat [if guard])` becomes `switch val { pat [if guard] => true, _ => false }`.
// Rewritten in place so the outer node keeps its id and span; the fallback `_` has an empty span
// so unreachable-arm lint stays silent when `pat` is already irrefutable.
fn lower_matches(ast: &mut Ast, id: NodeId) {
    let md = ast.at_const(id).as_data.match_arm;
    let sp = ast.at_const(id).span;
    let t_lit = add_node(
        ast,
        Node {
            kind: NODE_LITERAL,
            span: sp,
            as_data: NodeAs { literal: LiteralData { raw: sp, token_type: tt::TokenType::True, seg: false } },
        },
    );
    let f_lit = add_node(
        ast,
        Node {
            kind: NODE_LITERAL,
            span: sp,
            as_data: NodeAs { literal: LiteralData { raw: sp, token_type: tt::TokenType::False, seg: false } },
        },
    );
    let arm_true = add_node(
        ast,
        Node {
            kind: NODE_MATCH_ARM,
            span: sp,
            as_data: NodeAs { match_arm: MatchArmData { pattern: md.pattern, guard: md.guard, body: t_lit } },
        },
    );
    let wild = add_node(ast, Node { kind: NODE_PATTERN_WILDCARD, span: tok::Span::new(sp.start, sp.start) });
    let arm_false = add_node(
        ast,
        Node {
            kind: NODE_MATCH_ARM,
            span: tok::Span::new(sp.start, sp.start),
            as_data: NodeAs { match_arm: MatchArmData { pattern: wild, guard: NODE_NONE, body: f_lit } },
        },
    );
    let mark = ast.mark();
    ast.push(arm_true);
    ast.push(arm_false);
    let arms = ast.commit(mark);
    ast.at(id).kind = NODE_MATCH;
    ast.at(id).as_data = NodeAs { match_expr: MatchData { value: md.body, arms: arms } };
}

// `lhs |> callee(a0, a1)` becomes `callee(lhs, a0, a1)`; `lhs |> callee` becomes `callee(lhs)`.
// Rewritten in place so the outer node keeps its id and span for chains `(a |> f) |> g(b)`.
fn lower_pipe(ast: &mut Ast, id: NodeId) {
    let b = unsafe ast.at_const(id).as_data.binary;
    let lhs = b.left;
    let rhs = b.right;
    let rkind = ast.at_const(rhs).kind;
    let mut callee = rhs;
    let mut extra = Vector::<NodeId>::new();
    if rkind == NodeKind::NODE_CALL {
        let rc = ast.at_const(rhs).as_data.call;
        callee = rc.callee;
        for k in 0..rc.args.len {
            extra.push(unsafe ast.list(rc.args)[k as usize]);
        }
    }
    let mark = ast.mark();
    ast.push(lhs);
    for k in 0..extra.len() {
        ast.push(extra[k]);
    }
    let new_args = ast.commit(mark);
    ast.at(id).kind = NODE_CALL;
    ast.at(id).as_data = NodeAs { call: CallData { callee: callee, args: new_args } };
}

// The marker is SingleData wrapping a `NODE_CALL` with a placeholder callee; seeding that callee's
// resolution and flipping the kind to NODE_EXPRESSION_STATEMENT (same SingleData layout) makes it an
// ordinary call. Any sugar keyword that lowers to one std call in statement position can use this.
// A NODE_NONE def (shim module not loaded) leaves the marker untouched, so a later pass reports it.
fn lower_to_core_call(ast: &mut Ast, def: DefId, id: NodeId) {
    if def.node == NODE_NONE {
        return;
    }
    let inner = ast.at_const(id).as_data.single.value;
    let callee = ast.at_const(inner).as_data.call.callee;
    ast.seed_resolution(callee, def);
    ast.at(id).kind = NODE_EXPRESSION_STATEMENT;
}

// `select { v = jobs.recv() => B0  out.send(x) => B1  timeout(d) => B2 }` becomes
//
//     {
//         let mut select = sugar_new();
//         sugar_arm_recv(&mut select, &jobs);
//         sugar_arm_send(&mut select, &out);
//         sugar_wait_timeout(&mut select, d);
//         if sugar_won(&mut select) { let v = sugar_recv(&jobs); B0 }
//         else if sugar_won(&mut select) { sugar_send(&out, x); B1 }
//         else B2
//     }
//
// Every callee is a free function in std::parallel::selector, so the only name this pass invents is the
// selector local, and it borrows the `select` keyword's own span for that: text that exists and that no
// user code can reference (it is a keyword). `sugar_won` walks the arms in registration order, so the
// if-chain needs no integer literals; the channel expression is CLONED for its second use rather than
// shared, and the sent value is evaluated inside the winning branch, not before the wait.
fn lower_select(ast: &mut Ast, package: *const loader::Package, id: NodeId) {
    let pkg = unsafe &*package;
    let f_new = pkg.sugar_item(loader::SugarItem::SI_SEL_NEW);
    let f_arm_recv = pkg.sugar_item(loader::SugarItem::SI_SEL_ARM_RECV);
    let f_arm_send = pkg.sugar_item(loader::SugarItem::SI_SEL_ARM_SEND);
    let f_wait = pkg.sugar_item(loader::SugarItem::SI_SEL_WAIT);
    let f_wait_to = pkg.sugar_item(loader::SugarItem::SI_SEL_WAIT_TIMEOUT);
    let f_poll = pkg.sugar_item(loader::SugarItem::SI_SEL_POLL);
    let f_won = pkg.sugar_item(loader::SugarItem::SI_SEL_WON);
    let f_recv = pkg.sugar_item(loader::SugarItem::SI_SEL_RECV);
    let f_send = pkg.sugar_item(loader::SugarItem::SI_SEL_SEND);
    if f_new.node == NODE_NONE || f_arm_recv.node == NODE_NONE || f_arm_send.node == NODE_NONE || f_wait.node == NODE_NONE || f_wait_to.node == NODE_NONE || f_poll.node == NODE_NONE || f_won.node == NODE_NONE || f_recv.node == NODE_NONE || f_send.node == NODE_NONE {
        return;
    }
    let span = ast.at_const(id).span;
    let kw = tok::Span::new(span.start, span.start + 6); // the `select` keyword itself: the local's name
    let arms = ast.at_const(id).as_data.block.statements;

    // Selector local: `let mut select = sugar_new();`.
    let selname = add_node(ast, ident_node(kw));
    let selinit = call_shim(ast, f_new, kw, NODE_NONE, NODE_NONE);
    let letsel = add_node(
        ast,
        Node {
            kind: NODE_LET,
            span: kw,
            as_data: NodeAs { let_stmt: LetData { name: selname, ty: NODE_NONE, value: selinit, is_mutable: true } },
        },
    );
    let mark = ast.mark();
    ast.push(letsel);
    // One registration per channel arm, in source order, which is the order `sugar_won` reports them in.
    let mut timeout_body = NODE_NONE;
    let mut timeout_dur = NODE_NONE;
    let mut has_default = false;
    for i in 0..arms.len {
        let a = unsafe ast.list(arms)[i as usize];
        let ad = unsafe ast.at_const(a).as_data.select_arm;
        let asp = ast.at_const(a).span;
        if ad.kind == SelectArmKind::SELECT_TIMEOUT {
            timeout_body = ad.body;
            timeout_dur = ad.op;
        } else if ad.kind == SelectArmKind::SELECT_DEFAULT {
            timeout_body = ad.body;
            has_default = true;
        } else {
            let f = if ad.kind == SelectArmKind::SELECT_RECV {
                f_arm_recv
            } else {
                f_arm_send
            };
            let call = call_shim(ast, f, asp, sel_ref(ast, kw, letsel), ref_of(ast, ad.op, false));
            ast.push(expr_stmt(ast, call, asp));
        }
    }
    // The wait itself: bounded by a deadline, not at all, or not a wait (a `default` arm means never block).
    let waitcall = if has_default {
        call_shim(ast, f_poll, kw, sel_ref(ast, kw, letsel), NODE_NONE)
    } else if timeout_dur != NODE_NONE {
        call_shim(ast, f_wait_to, kw, sel_ref(ast, kw, letsel), timeout_dur)
    } else {
        call_shim(ast, f_wait, kw, sel_ref(ast, kw, letsel), NODE_NONE)
    };
    ast.push(expr_stmt(ast, waitcall, kw));

    // The if-chain, built back to front so each arm's else is the chain below it.
    let mut chain = timeout_body;
    let mut k = arms.len;
    while k > 0 {
        k = k - 1;
        let a = unsafe ast.list(arms)[k as usize];
        let ad = unsafe ast.at_const(a).as_data.select_arm;
        if ad.kind == SelectArmKind::SELECT_TIMEOUT || ad.kind == SelectArmKind::SELECT_DEFAULT {
            continue;
        }
        let asp = ast.at_const(a).span;
        // The operation runs only in the branch that won it: a `Some`/`Sent` result means it went through,
        // and the value of a lost race comes back in the binding rather than vanishing.
        let takef = if ad.kind == SelectArmKind::SELECT_RECV {
            f_recv
        } else {
            f_send
        };
        let take = call_shim(ast, takef, asp, ref_of(ast, clone_place(ast, ad.op), false), ad.value);
        let stmt = if ad.binding != NODE_NONE {
            ast.at(ad.binding).as_data.let_stmt.value = take;
            ad.binding
        } else {
            expr_stmt(ast, take, asp)
        };
        let bmark = ast.mark();
        ast.push(stmt);
        ast.push(ad.body);
        let then = block_of(ast, ast.commit(bmark), asp);
        chain = add_node(
            ast,
            Node {
                kind: NODE_IF,
                span: asp,
                as_data: NodeAs {
                    if_stmt: IfData {
                        condition: call_shim(ast, f_won, asp, sel_ref(ast, kw, letsel), NODE_NONE),
                        then_branch: then,
                        else_branch: chain,
                    },
                },
            },
        );
    }
    if chain != NODE_NONE {
        ast.push(chain);
    }
    let stmts = ast.commit(mark);
    ast.at(id).kind = NODE_BLOCK;
    ast.at(id).as_data.block.statements = stmts;
}

// `parallel for i in a..b { B }` becomes `std::parallel::data::range(a..b, fn(i) { B });`. The
// closure already exists (the parser built it as the marker's body so resolve filled its captures);
// if any captured buffer is written through provably disjoint indices across iterations `i` (affine
// `a*i + k`, tiled `i*S + j` with `j in 0..W` and `W <= S`, `Distinct<usize>` lookup `d[i]`, or
// `DisjointRanges<usize>` inner loop `for j in lo..hi`), we hoist a `DisjointWrite` handle before
// `range(...)` and rewrite the buffer accesses to bounds-checked disjoint element dereferences.
fn lower_parallel_for(ast: &mut Ast, package: *const loader::Package, id: NodeId) {
    let pkg = unsafe &*package;
    let f = pkg.sugar_item(loader::SugarItem::SI_PAR_RANGE);
    if f.node == NODE_NONE {
        return;
    }
    let fr = unsafe ast.ext(id).for_stmt;
    let span = ast.at_const(id).span;
    let kw = tok::Span::new(span.start, span.start + 8); // the `parallel` keyword's own text

    let f_write_buf = pkg.sugar_item(loader::SugarItem::SI_DISJOINT_WRITE);
    let f_ptr_at = pkg.sugar_item(loader::SugarItem::SI_DISJOINT_PTR_AT);
    let f_distinct_at = pkg.sugar_item(loader::SugarItem::SI_DISTINCT_AT);
    let f_range_at = pkg.sugar_item(loader::SugarItem::SI_DISJOINT_RANGE_AT);

    if f_write_buf.node != NODE_NONE && f_ptr_at.node != NODE_NONE && f_distinct_at.node != NODE_NONE && f_range_at.node != NODE_NONE {
        let src = pkg.modules[ast.module as usize].source.as_str();
        let lets = lower_parfor_disjoint(ast, src, fr.body, kw, f_write_buf, f_ptr_at, f_distinct_at, f_range_at);
        if lets.len() != 0 {
            let call = call_shim(ast, f, kw, fr.iterable, fr.body);
            let mark = ast.mark();
            for li in 0..lets.len() {
                ast.push(lets[li]);
            }
            ast.push(expr_stmt(ast, call, span));
            let stmts = ast.commit(mark);
            ast.at(id).kind = NODE_BLOCK;
            ast.at(id).as_data = NodeAs { block: BlockData { statements: stmts } };
            return;
        }
    }

    let call = call_shim(ast, f, kw, fr.iterable, fr.body);
    ast.at(id).kind = NODE_EXPRESSION_STATEMENT;
    ast.at(id).as_data = NodeAs { single: SingleData { value: call } };
}

// Disjoint-write proof families for a captured mutable buffer inside `parallel for i in ...`.
const PROOF_NONE: u8 = 0;
const PROOF_AFFINE: u8 = 1; // `a * i + off_inv + off_const`, `a != 0`, `max_off - min_off < |a|`
const PROOF_TILED: u8 = 2; // `i * S + j + off_inv + off_const`, `j in 0..W`, `0 < W <= S`
const PROOF_DISTINCT: u8 = 3; // `d[i]` where `d: Distinct<usize>`
const PROOF_RANGES: u8 = 4; // `for j in r.0..r.1 { out[j] = ... }` where `r = ranges[i]`, `ranges: DisjointRanges<usize>`
const PROOF_FAILED: u8 = 5;

struct CapProof {
    decl: NodeId,
    written: bool,
    bad_use: bool,
    kind: u8,
    // Affine / Tiled fields
    stride: i64,
    stride_inv: DefId, // non-NONE when tiled with variable `S == W`
    min_off: i64,
    max_off: i64,
    off_inv: DefId, // optional invariant additive term
    tile_loop: NodeId,
    tile_width: i64, // literal W when `stride_inv.node == NODE_NONE`
    // Distinct / DisjointRanges witness def
    witness_def: DefId,
    // All `NODE_INDEX` sites on this buffer to rewrite to `unsafe (*sugar_ptr_at(&dw, idx))`
    sites: Vector<NodeId>,
    // `d[i]` index nodes to rewrite to `sugar_distinct_at(&d, i)`
    distinct_nodes: Vector<NodeId>,
    // `ranges[i]` index nodes to rewrite to `sugar_range_at(&ranges, i)`
    range_nodes: Vector<NodeId>,
}

struct TileLoop {
    loop_id: NodeId,
    binding_id: NodeId,
    width_lit: i64,
    width_inv: DefId,
    has_lit: bool,
    has_inv: bool,
}

struct RangeLoop {
    loop_id: NodeId,
    binding_id: NodeId,
    range_def: DefId,
    idx_node0: NodeId,
    idx_node1: NodeId,
}

struct DistinctLocal {
    decl: NodeId,
    distinct_def: DefId,
    idx_node: NodeId,
}

struct RangeTupleLocal {
    decl: NodeId,
    range_def: DefId,
    idx_node: NodeId,
}

struct RangePairLocal {
    lo_decl: NodeId,
    hi_decl: NodeId,
    range_def: DefId,
    idx_node: NodeId,
}

struct ParforCtx {
    i_decl: NodeId,
    caps: Vector<CapProof>,
    mutated: Vector<NodeId>,
    tile_loops: Vector<TileLoop>,
    range_loops: Vector<RangeLoop>,
    distinct_locals: Vector<DistinctLocal>,
    range_tuples: Vector<RangeTupleLocal>,
    range_pairs: Vector<RangePairLocal>,
}

struct LinearExpr {
    ok: bool,
    a_i: i64, // coefficient of `i` (literal)
    a_i_inv: DefId, // when `i * S` with invariant identifier `S`
    a_j: i64, // coefficient of inner tile loop var `j` (0 or 1)
    tile_idx: i32, // index into `ctx.tile_loops`, or -1
    c: i64, // constant offset
    inv: DefId, // optional single invariant additive identifier
}

const fn linear_fail() LinearExpr {
    return LinearExpr {
        ok: false,
        a_i: 0,
        a_i_inv: DefId { module: 0, node: NODE_NONE },
        a_j: 0,
        tile_idx: -1,
        c: 0,
        inv: DefId { module: 0, node: NODE_NONE },
    };
}

const fn def_eq(a: DefId, b: DefId) bool {
    return a.node == b.node && (a.node == NODE_NONE || a.module == b.module);
}

const fn vec_contains_node(v: &Vector<NodeId>, id: NodeId) bool {
    for i in 0..v.len() {
        if v[i] == id {
            return true;
        }
    }
    return false;
}

fn vec_push_unique(v: &mut Vector<NodeId>, id: NodeId) {
    if id != NODE_NONE && !vec_contains_node(v, id) {
        v.push(id);
    }
}

const fn find_cap(ctx: &ParforCtx, decl: NodeId) i32 {
    if decl == NODE_NONE {
        return -1;
    }
    for i in 0..ctx.caps.len() {
        if ctx.caps[i].decl == decl {
            return i as i32;
        }
    }
    return -1;
}

fn is_invariant_ident(ast: &Ast, ctx: &ParforCtx, id: NodeId, out_def: &mut DefId) bool {
    let e = ast.peel(id, false);
    if ast.at_const(e).kind != NodeKind::NODE_IDENTIFIER {
        return false;
    }
    let d = ast.resolution_def(e);
    if d.node == NODE_NONE {
        return false;
    }
    if d.module == ast.module {
        if d.node == ctx.i_decl {
            return false;
        }
        if vec_contains_node(&ctx.mutated, d.node) {
            return false;
        }
        // Must be captured from outside the closure (or a top-level const).
        if find_cap(ctx, d.node) >= 0 {
            *out_def = d;
            return true;
        }
        if ast.at_const(d.node).kind == NodeKind::NODE_CONST {
            *out_def = d;
            return true;
        }
        return false;
    }
    // Cross-module constant.
    *out_def = d;
    return true;
}

fn parse_int_lit(ast: &Ast, src: str, id: NodeId, out: &mut i64) bool {
    let e = ast.peel(id, false);
    let n = ast.at_const(e);
    if n.kind == NodeKind::NODE_UNARY {
        let op = unsafe n.as_data.unary.op;
        if op == tt::TokenType::Minus {
            let mut v: i64 = 0;
            if parse_int_lit(ast, src, n.as_data.unary.operand, &mut v) {
                *out = -v;
                return true;
            }
            return false;
        }
    }
    if n.kind != NodeKind::NODE_LITERAL {
        return false;
    }
    let lit = unsafe n.as_data.literal;
    if lit.token_type != tt::TokenType::IntegerLiteral {
        return false;
    }
    let s = src.slice(lit.raw.start as usize, lit.raw.end as usize);
    if s.len() == 0 {
        return false;
    }
    let mut val: i64 = 0;
    let mut i: usize = 0;
    let mut base: i64 = 10;
    if s.len() >= 2 && s.byte_at(0) == '0' as u8 {
        let c1 = s.byte_at(1);
        if c1 == 'x' as u8 || c1 == 'X' as u8 {
            base = 16;
            i = 2;
        } else if c1 == 'b' as u8 || c1 == 'B' as u8 {
            base = 2;
            i = 2;
        } else if c1 == 'o' as u8 || c1 == 'O' as u8 {
            base = 8;
            i = 2;
        }
    }
    let mut saw_digit = false;
    while i < s.len() {
        let c = s.byte_at(i);
        if c == '_' as u8 {
            i = i + 1;
            continue;
        }
        let mut d: i64 = -1;
        if c >= '0' as u8 && c <= '9' as u8 {
            d = c - '0' as u8;
        } else if base == 16 && c >= 'a' as u8 && c <= 'f' as u8 {
            d = 10 + (c - 'a' as u8);
        } else if base == 16 && c >= 'A' as u8 && c <= 'F' as u8 {
            d = 10 + (c - 'A' as u8);
        } else {
            // Type suffix like `usize`, `i64`, `u32`.
            if c == 'u' as u8 || c == 'i' as u8 {
                break;
            }
            return false;
        }
        if d < 0 || d >= base {
            return false;
        }
        if val > (0x7FFFFFFFFFFFFFFFi64 - d) / base {
            return false;
        }
        val = val * base + d;
        saw_digit = true;
        i = i + 1;
    }
    if !saw_digit {
        return false;
    }
    *out = val;
    return true;
}

fn is_loop_var_i(ast: &Ast, ctx: &ParforCtx, id: NodeId) bool {
    let e = ast.peel(id, false);
    if ast.at_const(e).kind != NodeKind::NODE_IDENTIFIER {
        return false;
    }
    let d = ast.resolution_def(e);
    return d.module == ast.module && d.node == ctx.i_decl;
}

// Match `base[i]` where `base` is an invariant identifier (candidate `Distinct<usize>` or `DisjointRanges<usize>`).
fn match_witness_index(ast: &Ast, ctx: &ParforCtx, id: NodeId, out_def: &mut DefId, out_idx_node: &mut NodeId) bool {
    let e = ast.peel(id, false);
    if ast.at_const(e).kind != NodeKind::NODE_INDEX {
        return false;
    }
    let ix = ast.at_const(e).as_data.index;
    if !is_loop_var_i(ast, ctx, ix.index) {
        return false;
    }
    if !is_invariant_ident(ast, ctx, ix.object, out_def) {
        return false;
    }
    *out_idx_node = e;
    return true;
}

// Match `expr.0` or `expr.1` on either `ranges[i]` directly or a `RangeTupleLocal`.
fn match_range_field(
    ast: &Ast,
    src: str,
    ctx: &ParforCtx,
    id: NodeId,
    want_field: u8,
    out_def: &mut DefId,
    out_idx_node: &mut NodeId,
) bool {
    let e = ast.peel(id, false);
    if ast.at_const(e).kind != NodeKind::NODE_MEMBER {
        return false;
    }
    let md = unsafe ast.at_const(e).as_data.member;
    if md.path || md.member == NODE_NONE {
        return false;
    }
    let msp = ast.at_const(md.member).span;
    let mtxt = src.slice(msp.start as usize, msp.end as usize);
    if want_field == 0 {
        if mtxt != "0" {
            return false;
        }
    } else {
        if mtxt != "1" {
            return false;
        }
    }
    let obj = ast.peel(md.object, false);
    if match_witness_index(ast, ctx, obj, out_def, out_idx_node) {
        return true;
    }
    if ast.at_const(obj).kind == NodeKind::NODE_IDENTIFIER {
        let d = ast.resolution_def(obj);
        if d.module == ast.module {
            let mut k = ctx.range_tuples.len();
            while k > 0 {
                k = k - 1;
                if ctx.range_tuples[k].decl == d.node {
                    *out_def = ctx.range_tuples[k].range_def;
                    *out_idx_node = ctx.range_tuples[k].idx_node;
                    return true;
                }
            }
        }
    }
    return false;
}

// Parse an index expression into `a_i * i + a_j * j + inv + c` (or `i * S + j + inv + c`).
fn parse_linear(ast: &Ast, src: str, ctx: &ParforCtx, id: NodeId) LinearExpr {
    let e = ast.peel(id, false);
    let n = ast.at_const(e);
    let mut v: i64 = 0;
    if parse_int_lit(ast, src, e, &mut v) {
        return LinearExpr {
            ok: true,
            a_i: 0,
            a_i_inv: DefId { module: 0, node: NODE_NONE },
            a_j: 0,
            tile_idx: -1,
            c: v,
            inv: DefId { module: 0, node: NODE_NONE },
        };
    }
    if n.kind == NodeKind::NODE_IDENTIFIER {
        let d = ast.resolution_def(e);
        if d.module == ast.module && d.node == ctx.i_decl {
            return LinearExpr {
                ok: true,
                a_i: 1,
                a_i_inv: DefId { module: 0, node: NODE_NONE },
                a_j: 0,
                tile_idx: -1,
                c: 0,
                inv: DefId { module: 0, node: NODE_NONE },
            };
        }
        // Check active inner tile loops `for j in 0..W`
        if d.module == ast.module {
            let mut k = ctx.tile_loops.len();
            while k > 0 {
                k = k - 1;
                if d.node == ctx.tile_loops[k].loop_id || d.node == ctx.tile_loops[k].binding_id {
                    return LinearExpr {
                        ok: true,
                        a_i: 0,
                        a_i_inv: DefId { module: 0, node: NODE_NONE },
                        a_j: 1,
                        tile_idx: k as i32,
                        c: 0,
                        inv: DefId { module: 0, node: NODE_NONE },
                    };
                }
            }
        }
        let mut idef = DefId { module: 0, node: NODE_NONE };
        if is_invariant_ident(ast, ctx, e, &mut idef) {
            return LinearExpr {
                ok: true,
                a_i: 0,
                a_i_inv: DefId { module: 0, node: NODE_NONE },
                a_j: 0,
                tile_idx: -1,
                c: 0,
                inv: idef,
            };
        }
        return linear_fail();
    }
    if n.kind == NodeKind::NODE_BINARY {
        let bin = unsafe n.as_data.binary;
        if bin.op == tt::TokenType::Plus || bin.op == tt::TokenType::Minus {
            let l = parse_linear(ast, src, ctx, bin.left);
            if !l.ok {
                return linear_fail();
            }
            let mut r = parse_linear(ast, src, ctx, bin.right);
            if !r.ok {
                return linear_fail();
            }
            if bin.op == tt::TokenType::Minus {
                if r.a_i_inv.node != NODE_NONE || r.inv.node != NODE_NONE {
                    return linear_fail();
                }
                r.a_i = -r.a_i;
                r.a_j = -r.a_j;
                r.c = -r.c;
            }
            let mut res = l;
            if r.a_i_inv.node != NODE_NONE {
                if res.a_i_inv.node != NODE_NONE || res.a_i != 0 {
                    return linear_fail();
                }
                res.a_i_inv = r.a_i_inv;
            } else if r.a_i != 0 {
                if res.a_i_inv.node != NODE_NONE {
                    return linear_fail();
                }
                res.a_i = res.a_i + r.a_i;
            }
            if r.a_j != 0 {
                if res.a_j != 0 && res.tile_idx != r.tile_idx {
                    return linear_fail();
                }
                res.a_j = res.a_j + r.a_j;
                res.tile_idx = r.tile_idx;
            }
            if r.inv.node != NODE_NONE {
                if res.inv.node != NODE_NONE {
                    return linear_fail();
                }
                res.inv = r.inv;
            }
            res.c = res.c + r.c;
            return res;
        }
        if bin.op == tt::TokenType::Star {
            let mut lc: i64 = 0;
            let mut rc: i64 = 0;
            if parse_int_lit(ast, src, bin.left, &mut lc) {
                let mut r = parse_linear(ast, src, ctx, bin.right);
                if !r.ok || r.a_i_inv.node != NODE_NONE || r.inv.node != NODE_NONE || r.a_j != 0 {
                    return linear_fail();
                }
                r.a_i = r.a_i * lc;
                r.c = r.c * lc;
                return r;
            }
            if parse_int_lit(ast, src, bin.right, &mut rc) {
                let mut l = parse_linear(ast, src, ctx, bin.left);
                if !l.ok || l.a_i_inv.node != NODE_NONE || l.inv.node != NODE_NONE || l.a_j != 0 {
                    return linear_fail();
                }
                l.a_i = l.a_i * rc;
                l.c = l.c * rc;
                return l;
            }
            // Support `i * S` and `S * i` where `S` is a loop-invariant identifier (for tiled `for j in 0..S`).
            let mut sdef = DefId { module: 0, node: NODE_NONE };
            if is_loop_var_i(ast, ctx, bin.left) && is_invariant_ident(ast, ctx, bin.right, &mut sdef) {
                return LinearExpr {
                    ok: true,
                    a_i: 0,
                    a_i_inv: sdef,
                    a_j: 0,
                    tile_idx: -1,
                    c: 0,
                    inv: DefId { module: 0, node: NODE_NONE },
                };
            }
            if is_loop_var_i(ast, ctx, bin.right) && is_invariant_ident(ast, ctx, bin.left, &mut sdef) {
                return LinearExpr {
                    ok: true,
                    a_i: 0,
                    a_i_inv: sdef,
                    a_j: 0,
                    tile_idx: -1,
                    c: 0,
                    inv: DefId { module: 0, node: NODE_NONE },
                };
            }
        }
    }
    return linear_fail();
}

// Prove that accessing buffer `cap_i` at index expression `idx_expr` is disjoint across `parallel for` iterations.
fn prove_index_access(ast: &Ast, src: str, ctx: &mut ParforCtx, cap_i: usize, idx_expr: NodeId) {
    if ctx.caps[cap_i].kind == PROOF_FAILED {
        return;
    }

    // 1. Check DisjointRanges inner loop: `idx_expr` is `j` from an active `for j in lo..hi` of `ranges[i]`.
    let pe = ast.peel(idx_expr, false);
    if ast.at_const(pe).kind == NodeKind::NODE_IDENTIFIER {
        let d = ast.resolution_def(pe);
        if d.module == ast.module {
            let mut k = ctx.range_loops.len();
            while k > 0 {
                k = k - 1;
                if d.node == ctx.range_loops[k].loop_id || d.node == ctx.range_loops[k].binding_id {
                    let rdef = ctx.range_loops[k].range_def;
                    let n0 = ctx.range_loops[k].idx_node0;
                    let n1 = ctx.range_loops[k].idx_node1;
                    if ctx.caps[cap_i].kind == PROOF_NONE {
                        ctx.caps[cap_i].kind = PROOF_RANGES;
                        ctx.caps[cap_i].witness_def = rdef;
                        vec_push_unique(&mut ctx.caps[cap_i].range_nodes, n0);
                        vec_push_unique(&mut ctx.caps[cap_i].range_nodes, n1);
                        return;
                    }
                    if ctx.caps[cap_i].kind == PROOF_RANGES && def_eq(ctx.caps[cap_i].witness_def, rdef) {
                        vec_push_unique(&mut ctx.caps[cap_i].range_nodes, n0);
                        vec_push_unique(&mut ctx.caps[cap_i].range_nodes, n1);
                        return;
                    }
                    ctx.caps[cap_i].kind = PROOF_FAILED;
                    return;
                }
            }
        }
    }

    // 2. Check Distinct<usize> lookup: `d[i]` directly or `let k = d[i]; out[k]`.
    let mut ddef = DefId { module: 0, node: NODE_NONE };
    let mut dnode = NODE_NONE;
    let mut matched_distinct = match_witness_index(ast, ctx, pe, &mut ddef, &mut dnode);
    if !matched_distinct && ast.at_const(pe).kind == NodeKind::NODE_IDENTIFIER {
        let d = ast.resolution_def(pe);
        if d.module == ast.module {
            let mut k = ctx.distinct_locals.len();
            while k > 0 {
                k = k - 1;
                if ctx.distinct_locals[k].decl == d.node {
                    ddef = ctx.distinct_locals[k].distinct_def;
                    dnode = ctx.distinct_locals[k].idx_node;
                    matched_distinct = true;
                    break;
                }
            }
        }
    }
    if matched_distinct {
        if ctx.caps[cap_i].kind == PROOF_NONE {
            ctx.caps[cap_i].kind = PROOF_DISTINCT;
            ctx.caps[cap_i].witness_def = ddef;
            vec_push_unique(&mut ctx.caps[cap_i].distinct_nodes, dnode);
            return;
        }
        if ctx.caps[cap_i].kind == PROOF_DISTINCT && def_eq(ctx.caps[cap_i].witness_def, ddef) {
            vec_push_unique(&mut ctx.caps[cap_i].distinct_nodes, dnode);
            return;
        }
        ctx.caps[cap_i].kind = PROOF_FAILED;
        return;
    }

    // 3. Parse affine / tiled linear expression in `i` (and optional inner `j`).
    let lin = parse_linear(ast, src, ctx, idx_expr);
    if !lin.ok {
        ctx.caps[cap_i].kind = PROOF_FAILED;
        return;
    }

    // 3a. Tiled / mixed-radix: `i * S + j (+ inv + c)` with `0 <= j < W <= S`.
    if lin.a_j == 1 && lin.tile_idx >= 0 {
        let tl = ctx.tile_loops[lin.tile_idx as usize];
        let mut valid_tile = false;
        if lin.a_i > 0 && lin.a_i_inv.node == NODE_NONE && tl.has_lit && tl.width_lit > 0 && tl.width_lit <= lin.a_i {
            valid_tile = true;
        } else if lin.a_i == 0 && lin.a_i_inv.node != NODE_NONE && tl.has_inv && def_eq(lin.a_i_inv, tl.width_inv) {
            valid_tile = true;
        }
        if !valid_tile {
            ctx.caps[cap_i].kind = PROOF_FAILED;
            return;
        }
        if ctx.caps[cap_i].kind == PROOF_NONE {
            ctx.caps[cap_i].kind = PROOF_TILED;
            ctx.caps[cap_i].stride = lin.a_i;
            ctx.caps[cap_i].stride_inv = lin.a_i_inv;
            ctx.caps[cap_i].min_off = lin.c;
            ctx.caps[cap_i].max_off = lin.c;
            ctx.caps[cap_i].off_inv = lin.inv;
            ctx.caps[cap_i].tile_loop = tl.loop_id;
            ctx.caps[cap_i].tile_width = tl.width_lit;
            return;
        }
        if ctx.caps[cap_i].kind == PROOF_TILED && ctx.caps[cap_i].stride == lin.a_i && def_eq(
            ctx.caps[cap_i].stride_inv,
            lin.a_i_inv,
        ) && def_eq(ctx.caps[cap_i].off_inv, lin.inv) && ctx.caps[cap_i].tile_loop == tl.loop_id {
            let new_min = if lin.c < ctx.caps[cap_i].min_off {
                lin.c
            } else {
                ctx.caps[cap_i].min_off
            };
            let new_max = if lin.c > ctx.caps[cap_i].max_off {
                lin.c
            } else {
                ctx.caps[cap_i].max_off
            };
            if lin.a_i_inv.node != NODE_NONE {
                if new_min == new_max {
                    return;
                }
            } else if tl.width_lit + (new_max - new_min) <= lin.a_i {
                ctx.caps[cap_i].min_off = new_min;
                ctx.caps[cap_i].max_off = new_max;
                return;
            }
        }
        ctx.caps[cap_i].kind = PROOF_FAILED;
        return;
    }

    // 3b. Pure affine: `a * i + off_inv + off_const`, `a != 0`, `a_j == 0`.
    if lin.a_j == 0 && lin.a_i != 0 && lin.a_i_inv.node == NODE_NONE {
        let abs_s = if lin.a_i < 0 {
            -lin.a_i
        } else {
            lin.a_i
        };
        if ctx.caps[cap_i].kind == PROOF_NONE {
            ctx.caps[cap_i].kind = PROOF_AFFINE;
            ctx.caps[cap_i].stride = lin.a_i;
            ctx.caps[cap_i].min_off = lin.c;
            ctx.caps[cap_i].max_off = lin.c;
            ctx.caps[cap_i].off_inv = lin.inv;
            return;
        }
        if ctx.caps[cap_i].kind == PROOF_AFFINE && ctx.caps[cap_i].stride == lin.a_i && def_eq(
            ctx.caps[cap_i].off_inv,
            lin.inv,
        ) {
            let new_min = if lin.c < ctx.caps[cap_i].min_off {
                lin.c
            } else {
                ctx.caps[cap_i].min_off
            };
            let new_max = if lin.c > ctx.caps[cap_i].max_off {
                lin.c
            } else {
                ctx.caps[cap_i].max_off
            };
            if new_max - new_min < abs_s {
                ctx.caps[cap_i].min_off = new_min;
                ctx.caps[cap_i].max_off = new_max;
                return;
            }
        }
    }

    ctx.caps[cap_i].kind = PROOF_FAILED;
}

// Find the root buffer capture if `expr` is `cap[idx]` (possibly with `.field` / `[sub]` projections on top).
fn written_cap_root(ast: &Ast, ctx: &ParforCtx, expr0: NodeId) i32 {
    let mut e = expr0;
    for _ in 0..64 {
        e = ast.peel(e, false);
        if e == NODE_NONE {
            return -1;
        }
        let n = ast.at_const(e);
        if n.kind == NodeKind::NODE_MEMBER && !unsafe n.as_data.member.path {
            e = n.as_data.member.object;
        } else if n.kind == NodeKind::NODE_UNARY && unsafe n.as_data.unary.op == tt::TokenType::Star {
            e = n.as_data.unary.operand;
        } else if n.kind == NodeKind::NODE_INDEX {
            let obj = ast.peel(n.as_data.index.object, false);
            if ast.at_const(obj).kind == NodeKind::NODE_IDENTIFIER {
                let d = ast.resolution_def(obj);
                if d.module == ast.module {
                    let ci = find_cap(ctx, d.node);
                    if ci >= 0 {
                        return ci;
                    }
                }
            }
            e = n.as_data.index.object;
        } else {
            return -1;
        }
    }
    return -1;
}

// Record the root variable of a write place (`x = ...`, `&mut x`) into `mutated`.
fn record_place_mutated(ast: &Ast, expr0: NodeId, mutated: &mut Vector<NodeId>) {
    let mut e = expr0;
    for _ in 0..64 {
        e = ast.peel(e, false);
        if e == NODE_NONE {
            return;
        }
        let n = ast.at_const(e);
        if n.kind == NodeKind::NODE_MEMBER && !unsafe n.as_data.member.path {
            e = n.as_data.member.object;
        } else if n.kind == NodeKind::NODE_INDEX {
            e = n.as_data.index.object;
        } else if n.kind == NodeKind::NODE_UNARY && unsafe n.as_data.unary.op == tt::TokenType::Star {
            e = n.as_data.unary.operand;
        } else {
            break;
        }
    }
    if e != NODE_NONE && ast.at_const(e).kind == NodeKind::NODE_IDENTIFIER {
        let d = ast.resolution_def(e);
        if d.module == ast.module && d.node != NODE_NONE {
            vec_push_unique(mutated, d.node);
        }
    }
}

// Pre-pass: collect every variable mutated directly or through projections inside `id`.
fn collect_mutated(ast: &Ast, id: NodeId, mutated: &mut Vector<NodeId>) {
    if id == NODE_NONE {
        return;
    }
    let n = ast.at_const(id);
    switch n.kind {
        NODE_BLOCK | NODE_INTERP => {
            let stmts = n.as_data.block.statements;
            for i in 0..stmts.len {
                collect_mutated(ast, unsafe ast.list(stmts)[i as usize], mutated);
            }
        },
        NODE_LET => {
            let ld = unsafe n.as_data.let_stmt;
            if ld.is_mutable {
                vec_push_unique(mutated, id);
            }
            collect_mutated(ast, ld.value, mutated);
        },
        NODE_EXPRESSION_STATEMENT | NODE_DEFER | NODE_OLD => {
            collect_mutated(ast, n.as_data.single.value, mutated);
        },
        NODE_RETURN => {
            let vals = n.as_data.return_stmt.values;
            for i in 0..vals.len {
                collect_mutated(ast, unsafe ast.list(vals)[i as usize], mutated);
            }
        },
        NODE_BREAK | NODE_CONTINUE => {
            collect_mutated(ast, n.as_data.flow.value, mutated);
        },
        NODE_IF => {
            let ifs = n.as_data.if_stmt;
            collect_mutated(ast, ifs.condition, mutated);
            collect_mutated(ast, ifs.then_branch, mutated);
            collect_mutated(ast, ifs.else_branch, mutated);
        },
        NODE_WHILE => {
            let ws = unsafe n.as_data.while_stmt;
            collect_mutated(ast, ws.condition, mutated);
            collect_mutated(ast, ws.body, mutated);
        },
        NODE_FOR | NODE_INLINE_FOR | NODE_FORALL | NODE_EXISTS => {
            let fs = unsafe ast.ext(id).for_stmt;
            collect_mutated(ast, fs.iterable, mutated);
            collect_mutated(ast, fs.body, mutated);
        },
        NODE_ASSIGNMENT => {
            let b = unsafe n.as_data.binary;
            record_place_mutated(ast, b.left, mutated);
            collect_mutated(ast, b.left, mutated);
            collect_mutated(ast, b.right, mutated);
        },
        NODE_BINARY => {
            let b = unsafe n.as_data.binary;
            collect_mutated(ast, b.left, mutated);
            collect_mutated(ast, b.right, mutated);
        },
        NODE_UNARY => {
            let u = unsafe n.as_data.unary;
            if u.op == tt::TokenType::Ampersand && u.qualifier == TYPE_QUAL_MUT {
                record_place_mutated(ast, u.operand, mutated);
            }
            collect_mutated(ast, u.operand, mutated);
        },
        NODE_CALL => {
            let c = n.as_data.call;
            collect_mutated(ast, c.callee, mutated);
            for i in 0..c.args.len {
                collect_mutated(ast, unsafe ast.list(c.args)[i as usize], mutated);
            }
        },
        NODE_INDEX => {
            let ix = n.as_data.index;
            collect_mutated(ast, ix.object, mutated);
            collect_mutated(ast, ix.index, mutated);
        },
        NODE_MEMBER => {
            collect_mutated(ast, n.as_data.member.object, mutated);
        },
        NODE_CAST => {
            collect_mutated(ast, n.as_data.cast.expression, mutated);
        },
        NODE_GENERIC_SPECIALIZATION => {
            collect_mutated(ast, n.as_data.specialization.expression, mutated);
        },
        NODE_MATCH => {
            let m = n.as_data.match_expr;
            collect_mutated(ast, m.value, mutated);
            for i in 0..m.arms.len {
                collect_mutated(ast, unsafe ast.list(m.arms)[i as usize], mutated);
            }
        },
        NODE_MATCH_ARM => {
            let a = n.as_data.match_arm;
            collect_mutated(ast, a.guard, mutated);
            collect_mutated(ast, a.body, mutated);
        },
        NODE_RANGE => {
            let r = unsafe n.as_data.pattern_range;
            collect_mutated(ast, r.start, mutated);
            collect_mutated(ast, r.end, mutated);
        },
        NODE_ARRAY_LITERAL => {
            let els = n.as_data.array_literal.elements;
            for i in 0..els.len {
                collect_mutated(ast, unsafe ast.list(els)[i as usize], mutated);
            }
        },
        NODE_TUPLE => {
            let els = n.as_data.return_stmt.values;
            for i in 0..els.len {
                collect_mutated(ast, unsafe ast.list(els)[i as usize], mutated);
            }
        },
        NODE_STRUCT_INITIALIZER => {
            let flds = n.as_data.struct_initializer.fields;
            for i in 0..flds.len {
                collect_mutated(ast, unsafe ast.list(flds)[i as usize], mutated);
            }
        },
        NODE_FIELD_INITIALIZER => {
            collect_mutated(ast, n.as_data.field_initializer.value, mutated);
        },
        NODE_CLOSURE => {
            let cl = unsafe ast.ext(id).closure;
            collect_mutated(ast, cl.body, mutated);
        },
        _ => {},
    }
}

// Mark every captured buffer referenced inside a nested closure or asm block as `bad_use`.
fn taint_caps_in_subtree(ast: &Ast, ctx: &mut ParforCtx, id: NodeId) {
    if id == NODE_NONE {
        return;
    }
    let n = ast.at_const(id);
    if n.kind == NodeKind::NODE_IDENTIFIER {
        let d = ast.resolution_def(id);
        if d.module == ast.module {
            let ci = find_cap(ctx, d.node);
            if ci >= 0 {
                ctx.caps[ci as usize].bad_use = true;
            }
        }
        return;
    }
    if n.kind == NodeKind::NODE_CLOSURE {
        let cl = unsafe ast.ext(id).closure;
        for i in 0..cl.captures.len {
            let cdecl = unsafe ast.list(cl.captures)[i as usize];
            let ci = find_cap(ctx, cdecl);
            if ci >= 0 {
                ctx.caps[ci as usize].bad_use = true;
            }
        }
        taint_caps_in_subtree(ast, ctx, cl.body);
        return;
    }
    if n.kind == NodeKind::NODE_ASM {
        let a = ast.ext(id).asm_stmt;
        for i in 0..a.outputs.len {
            taint_caps_in_subtree(ast, ctx, unsafe ast.list(a.outputs)[i as usize]);
        }
        for i in 0..a.inputs.len {
            taint_caps_in_subtree(ast, ctx, unsafe ast.list(a.inputs)[i as usize]);
        }
        return;
    }
    // Walk children conservatively for other nodes inside the tainted subtree.
    switch n.kind {
        NODE_BLOCK | NODE_INTERP => {
            let stmts = n.as_data.block.statements;
            for i in 0..stmts.len {
                taint_caps_in_subtree(ast, ctx, unsafe ast.list(stmts)[i as usize]);
            }
        },
        NODE_LET => {
            taint_caps_in_subtree(ast, ctx, n.as_data.let_stmt.value);
        },
        NODE_EXPRESSION_STATEMENT | NODE_DEFER | NODE_OLD => {
            taint_caps_in_subtree(ast, ctx, n.as_data.single.value);
        },
        NODE_RETURN | NODE_TUPLE => {
            let vals = n.as_data.return_stmt.values;
            for i in 0..vals.len {
                taint_caps_in_subtree(ast, ctx, unsafe ast.list(vals)[i as usize]);
            }
        },
        NODE_IF => {
            let ifs = n.as_data.if_stmt;
            taint_caps_in_subtree(ast, ctx, ifs.condition);
            taint_caps_in_subtree(ast, ctx, ifs.then_branch);
            taint_caps_in_subtree(ast, ctx, ifs.else_branch);
        },
        NODE_WHILE => {
            let ws = unsafe n.as_data.while_stmt;
            taint_caps_in_subtree(ast, ctx, ws.condition);
            taint_caps_in_subtree(ast, ctx, ws.body);
        },
        NODE_FOR | NODE_INLINE_FOR => {
            let fs = unsafe ast.ext(id).for_stmt;
            taint_caps_in_subtree(ast, ctx, fs.iterable);
            taint_caps_in_subtree(ast, ctx, fs.body);
        },
        NODE_ASSIGNMENT | NODE_BINARY => {
            let b = unsafe n.as_data.binary;
            taint_caps_in_subtree(ast, ctx, b.left);
            taint_caps_in_subtree(ast, ctx, b.right);
        },
        NODE_UNARY => {
            taint_caps_in_subtree(ast, ctx, n.as_data.unary.operand);
        },
        NODE_CALL => {
            let c = n.as_data.call;
            taint_caps_in_subtree(ast, ctx, c.callee);
            for i in 0..c.args.len {
                taint_caps_in_subtree(ast, ctx, unsafe ast.list(c.args)[i as usize]);
            }
        },
        NODE_INDEX => {
            let ix = n.as_data.index;
            taint_caps_in_subtree(ast, ctx, ix.object);
            taint_caps_in_subtree(ast, ctx, ix.index);
        },
        NODE_MEMBER => {
            taint_caps_in_subtree(ast, ctx, n.as_data.member.object);
        },
        NODE_CAST => {
            taint_caps_in_subtree(ast, ctx, n.as_data.cast.expression);
        },
        NODE_MATCH => {
            let m = n.as_data.match_expr;
            taint_caps_in_subtree(ast, ctx, m.value);
            for i in 0..m.arms.len {
                taint_caps_in_subtree(ast, ctx, unsafe ast.list(m.arms)[i as usize]);
            }
        },
        NODE_MATCH_ARM => {
            let a = n.as_data.match_arm;
            taint_caps_in_subtree(ast, ctx, a.guard);
            taint_caps_in_subtree(ast, ctx, a.body);
        },
        _ => {},
    }
}

// Main analysis walk over the `parallel for` closure body.
fn walk_parfor_body(ast: &Ast, src: str, ctx: &mut ParforCtx, id: NodeId) {
    if id == NODE_NONE {
        return;
    }
    let n = ast.at_const(id);
    switch n.kind {
        NODE_IDENTIFIER => {
            // Any bare reference to a captured buffer outside `NODE_INDEX.object` disqualifies it.
            let d = ast.resolution_def(id);
            if d.module == ast.module {
                let ci = find_cap(ctx, d.node);
                if ci >= 0 {
                    ctx.caps[ci as usize].bad_use = true;
                }
            }
        },
        NODE_INDEX => {
            let ix = n.as_data.index;
            let obj = ast.peel(ix.object, false);
            let mut handled_cap = false;
            if ast.at_const(obj).kind == NodeKind::NODE_IDENTIFIER {
                let d = ast.resolution_def(obj);
                if d.module == ast.module {
                    let ci = find_cap(ctx, d.node);
                    if ci >= 0 {
                        handled_cap = true;
                        let cui = ci as usize;
                        if ast.at_const(ast.peel(ix.index, false)).kind == NodeKind::NODE_RANGE {
                            ctx.caps[cui].bad_use = true;
                        } else {
                            ctx.caps[cui].sites.push(id);
                            prove_index_access(ast, src, ctx, cui, ix.index);
                        }
                    }
                }
            }
            if !handled_cap {
                walk_parfor_body(ast, src, ctx, ix.object);
            }
            walk_parfor_body(ast, src, ctx, ix.index);
        },
        NODE_ASSIGNMENT => {
            let b = unsafe n.as_data.binary;
            let ci = written_cap_root(ast, ctx, b.left);
            if ci >= 0 {
                ctx.caps[ci as usize].written = true;
            }
            walk_parfor_body(ast, src, ctx, b.left);
            walk_parfor_body(ast, src, ctx, b.right);
        },
        NODE_UNARY => {
            let u = unsafe n.as_data.unary;
            if u.op == tt::TokenType::Ampersand && u.qualifier == TYPE_QUAL_MUT {
                let ci = written_cap_root(ast, ctx, u.operand);
                if ci >= 0 {
                    ctx.caps[ci as usize].written = true;
                }
            }
            walk_parfor_body(ast, src, ctx, u.operand);
        },
        NODE_BLOCK | NODE_INTERP => {
            let saved_dl = ctx.distinct_locals.len();
            let saved_rt = ctx.range_tuples.len();
            let saved_rp = ctx.range_pairs.len();
            let stmts = n.as_data.block.statements;
            for i in 0..stmts.len {
                walk_parfor_body(ast, src, ctx, unsafe ast.list(stmts)[i as usize]);
            }
            while ctx.distinct_locals.len() > saved_dl {
                let _ = ctx.distinct_locals.pop();
            }
            while ctx.range_tuples.len() > saved_rt {
                let _ = ctx.range_tuples.pop();
            }
            while ctx.range_pairs.len() > saved_rp {
                let _ = ctx.range_pairs.pop();
            }
        },
        NODE_LET => {
            let ld = unsafe n.as_data.let_stmt;
            walk_parfor_body(ast, src, ctx, ld.value);
            if !ld.is_mutable && ld.value != NODE_NONE && !vec_contains_node(&ctx.mutated, id) {
                let mut wdef = DefId { module: 0, node: NODE_NONE };
                let mut wnode = NODE_NONE;
                if match_witness_index(ast, ctx, ld.value, &mut wdef, &mut wnode) {
                    let nk = ast.at_const(ld.name).kind;
                    if nk == NodeKind::NODE_IDENTIFIER {
                        // Could be `let k = d[i];` (Distinct) OR `let r = ranges[i];` (DisjointRanges tuple).
                        ctx.distinct_locals.push(DistinctLocal { decl: id, distinct_def: wdef, idx_node: wnode });
                        ctx.range_tuples.push(RangeTupleLocal { decl: id, range_def: wdef, idx_node: wnode });
                    } else if nk == NodeKind::NODE_PATTERN_TUPLE {
                        let ch = ast.at_const(ld.name).as_data.pattern.children;
                        if ch.len == 2 {
                            let c0 = unsafe ast.list(ch)[0];
                            let c1 = unsafe ast.list(ch)[1];
                            if !vec_contains_node(&ctx.mutated, c0) && !vec_contains_node(&ctx.mutated, c1) {
                                ctx.range_pairs.push(
                                    RangePairLocal { lo_decl: c0, hi_decl: c1, range_def: wdef, idx_node: wnode },
                                );
                            }
                        }
                    }
                }
            }
        },
        NODE_FOR => {
            let fs = unsafe ast.ext(id).for_stmt;
            walk_parfor_body(ast, src, ctx, fs.iterable);
            let mut pushed_tile = false;
            let mut pushed_range = false;
            let it = ast.peel(fs.iterable, false);
            if ast.at_const(it).kind == NodeKind::NODE_RANGE {
                let rng = unsafe ast.at_const(it).as_data.pattern_range;
                if !rng.inclusive && rng.start != NODE_NONE && rng.end != NODE_NONE {
                    // Check tile loop `for j in 0..W`
                    let mut st_v: i64 = -1;
                    if parse_int_lit(ast, src, rng.start, &mut st_v) && st_v == 0 {
                        let mut wlit: i64 = 0;
                        let mut winv = DefId { module: 0, node: NODE_NONE };
                        let has_l = parse_int_lit(ast, src, rng.end, &mut wlit) && wlit > 0;
                        let has_i = !has_l && is_invariant_ident(ast, ctx, rng.end, &mut winv);
                        if has_l || has_i {
                            ctx.tile_loops.push(
                                TileLoop {
                                    loop_id: id,
                                    binding_id: fs.binding,
                                    width_lit: wlit,
                                    width_inv: winv,
                                    has_lit: has_l,
                                    has_inv: has_i,
                                },
                            );
                            pushed_tile = true;
                        }
                    }
                    // Check DisjointRanges loop `for j in lo..hi` or `for j in r.0..r.1` or `for j in ranges[i].0..ranges[i].1`
                    let mut rdef0 = DefId { module: 0, node: NODE_NONE };
                    let mut rdef1 = DefId { module: 0, node: NODE_NONE };
                    let mut rn0 = NODE_NONE;
                    let mut rn1 = NODE_NONE;
                    let mut matched_rl = false;
                    if match_range_field(ast, src, ctx, rng.start, 0, &mut rdef0, &mut rn0) && match_range_field(
                        ast,
                        src,
                        ctx,
                        rng.end,
                        1,
                        &mut rdef1,
                        &mut rn1,
                    ) && def_eq(rdef0, rdef1) {
                        matched_rl = true;
                    } else {
                        let se = ast.peel(rng.start, false);
                        let ee = ast.peel(rng.end, false);
                        if ast.at_const(se).kind == NodeKind::NODE_IDENTIFIER && ast.at_const(ee).kind == NodeKind::NODE_IDENTIFIER {
                            let sd = ast.resolution_def(se);
                            let ed = ast.resolution_def(ee);
                            if sd.module == ast.module && ed.module == ast.module {
                                let mut k = ctx.range_pairs.len();
                                while k > 0 {
                                    k = k - 1;
                                    if ctx.range_pairs[k].lo_decl == sd.node && ctx.range_pairs[k].hi_decl == ed.node {
                                        rdef0 = ctx.range_pairs[k].range_def;
                                        rn0 = ctx.range_pairs[k].idx_node;
                                        rn1 = NODE_NONE;
                                        matched_rl = true;
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    if matched_rl {
                        ctx.range_loops.push(
                            RangeLoop {
                                loop_id: id,
                                binding_id: fs.binding,
                                range_def: rdef0,
                                idx_node0: rn0,
                                idx_node1: rn1,
                            },
                        );
                        pushed_range = true;
                    }
                }
            }
            walk_parfor_body(ast, src, ctx, fs.body);
            if pushed_tile {
                let _ = ctx.tile_loops.pop();
            }
            if pushed_range {
                let _ = ctx.range_loops.pop();
            }
        },
        NODE_INLINE_FOR | NODE_FORALL | NODE_EXISTS => {
            let fs = unsafe ast.ext(id).for_stmt;
            walk_parfor_body(ast, src, ctx, fs.iterable);
            walk_parfor_body(ast, src, ctx, fs.body);
        },
        NODE_EXPRESSION_STATEMENT | NODE_DEFER | NODE_OLD => {
            walk_parfor_body(ast, src, ctx, n.as_data.single.value);
        },
        NODE_RETURN | NODE_TUPLE => {
            let vals = n.as_data.return_stmt.values;
            for i in 0..vals.len {
                walk_parfor_body(ast, src, ctx, unsafe ast.list(vals)[i as usize]);
            }
        },
        NODE_BREAK | NODE_CONTINUE => {
            walk_parfor_body(ast, src, ctx, n.as_data.flow.value);
        },
        NODE_IF => {
            let ifs = n.as_data.if_stmt;
            walk_parfor_body(ast, src, ctx, ifs.condition);
            walk_parfor_body(ast, src, ctx, ifs.then_branch);
            walk_parfor_body(ast, src, ctx, ifs.else_branch);
        },
        NODE_WHILE => {
            let ws = unsafe n.as_data.while_stmt;
            walk_parfor_body(ast, src, ctx, ws.condition);
            walk_parfor_body(ast, src, ctx, ws.body);
        },
        NODE_BINARY => {
            let b = unsafe n.as_data.binary;
            walk_parfor_body(ast, src, ctx, b.left);
            walk_parfor_body(ast, src, ctx, b.right);
        },
        NODE_CALL => {
            let c = n.as_data.call;
            walk_parfor_body(ast, src, ctx, c.callee);
            for i in 0..c.args.len {
                walk_parfor_body(ast, src, ctx, unsafe ast.list(c.args)[i as usize]);
            }
        },
        NODE_MEMBER => {
            walk_parfor_body(ast, src, ctx, n.as_data.member.object);
        },
        NODE_CAST => {
            walk_parfor_body(ast, src, ctx, n.as_data.cast.expression);
        },
        NODE_GENERIC_SPECIALIZATION => {
            walk_parfor_body(ast, src, ctx, n.as_data.specialization.expression);
        },
        NODE_MATCH => {
            let m = n.as_data.match_expr;
            walk_parfor_body(ast, src, ctx, m.value);
            for i in 0..m.arms.len {
                walk_parfor_body(ast, src, ctx, unsafe ast.list(m.arms)[i as usize]);
            }
        },
        NODE_MATCH_ARM => {
            let a = n.as_data.match_arm;
            walk_parfor_body(ast, src, ctx, a.guard);
            walk_parfor_body(ast, src, ctx, a.body);
        },
        NODE_RANGE => {
            let r = unsafe n.as_data.pattern_range;
            walk_parfor_body(ast, src, ctx, r.start);
            walk_parfor_body(ast, src, ctx, r.end);
        },
        NODE_ARRAY_LITERAL => {
            let els = n.as_data.array_literal.elements;
            for i in 0..els.len {
                walk_parfor_body(ast, src, ctx, unsafe ast.list(els)[i as usize]);
            }
        },
        NODE_STRUCT_INITIALIZER => {
            let flds = n.as_data.struct_initializer.fields;
            for i in 0..flds.len {
                walk_parfor_body(ast, src, ctx, unsafe ast.list(flds)[i as usize]);
            }
        },
        NODE_FIELD_INITIALIZER => {
            walk_parfor_body(ast, src, ctx, n.as_data.field_initializer.value);
        },
        NODE_CLOSURE | NODE_ASM => {
            taint_caps_in_subtree(ast, ctx, id);
        },
        _ => {},
    }
}

// Whether a local or parameter declaration is already a reference type (`&T` / `&mut T`).
fn decl_is_ref(ast: &Ast, decl: NodeId) bool {
    let n = ast.at_const(decl);
    if n.kind == NodeKind::NODE_PARAMETER {
        let p = unsafe n.as_data.parameter;
        return p.ty != NODE_NONE && ast.at_const(p.ty).kind == NodeKind::NODE_REFERENCE_TYPE;
    }
    if n.kind == NodeKind::NODE_LET {
        let ld = unsafe n.as_data.let_stmt;
        if ld.ty != NODE_NONE && ast.at_const(ld.ty).kind == NodeKind::NODE_REFERENCE_TYPE {
            return true;
        }
        if ld.value != NODE_NONE {
            let v = ast.peel(ld.value, false);
            if ast.at_const(v).kind == NodeKind::NODE_UNARY && unsafe ast.at_const(v).as_data.unary.op == tt::TokenType::Ampersand {
                return true;
            }
        }
    }
    return false;
}

// Whether a local or parameter declaration is mutable (`let mut x` or `mut x: T`).
fn decl_is_mut_binding(ast: &Ast, decl: NodeId) bool {
    let n = ast.at_const(decl);
    if n.kind == NodeKind::NODE_LET {
        return unsafe n.as_data.let_stmt.is_mutable;
    }
    if n.kind == NodeKind::NODE_PARAMETER {
        let nm = n.as_data.parameter.name;
        return nm != NODE_NONE && unsafe ast.at_const(nm).as_data.name.is_mutable;
    }
    return false;
}

// Wrap `expr` in `unsafe expr` (`NODE_UNARY` with `TokenType::Unsafe`).
fn unsafe_of(ast: &mut Ast, operand: NodeId, span: tok::Span) NodeId {
    return add_node(
        ast,
        Node {
            kind: NODE_UNARY,
            span: span,
            as_data: NodeAs {
                unary: UnaryData { op: tt::TokenType::Unsafe, operand: operand, qualifier: TYPE_QUAL_NONE },
            },
        },
    );
}

// Rewrite a `NODE_INDEX(witness, i)` node in place to `shim(&witness, i)` (or `shim(witness, i)` if ref).
fn rewrite_witness_index(ast: &mut Ast, idx_node: NodeId, shim: DefId) {
    if ast.at_const(idx_node).kind != NodeKind::NODE_INDEX {
        return; // already rewritten
    }
    let sp = ast.at_const(idx_node).span;
    let ix = ast.at_const(idx_node).as_data.index;
    let obj_peeled = ast.peel(ix.object, false);
    let mut arg0 = ix.object;
    let mut already_ref = false;
    if ast.at_const(obj_peeled).kind == NodeKind::NODE_IDENTIFIER {
        let d = ast.resolution_def(obj_peeled);
        if d.module == ast.module && d.node != NODE_NONE && decl_is_ref(ast, d.node) {
            already_ref = true;
        }
    }
    if !already_ref {
        arg0 = ref_of(ast, ix.object, false);
    }
    let callee = add_node(ast, ident_node(sp));
    ast.seed_resolution(callee, shim);
    let mark = ast.mark();
    ast.push(arg0);
    ast.push(ix.index);
    let args = ast.commit(mark);
    ast.at(idx_node).kind = NODE_CALL;
    ast.at(idx_node).as_data = NodeAs { call: CallData { callee: callee, args: args } };
}

// Analyze `clos_id` (`parallel for` closure) and rewrite any provably disjoint written buffers to
// `DisjointWrite` handles. Returns the synthetic `let` declarations to hoist before `range(...)`.
fn lower_parfor_disjoint(
    ast: &mut Ast,
    src: str,
    clos_id: NodeId,
    kw: tok::Span,
    f_write_buf: DefId,
    f_ptr_at: DefId,
    f_distinct_at: DefId,
    f_range_at: DefId,
) Vector<NodeId> {
    let mut lets = Vector::<NodeId>::new();
    if ast.at_const(clos_id).kind != NodeKind::NODE_CLOSURE {
        return lets;
    }
    let cl = unsafe ast.ext(clos_id).closure;
    if cl.params.len != 1 || cl.captures.len == 0 {
        return lets;
    }
    let i_decl = unsafe ast.list(cl.params)[0];

    let mut ctx = ParforCtx {
        i_decl: i_decl,
        caps: Vector::<CapProof>::new(),
        mutated: Vector::<NodeId>::new(),
        tile_loops: Vector::<TileLoop>::new(),
        range_loops: Vector::<RangeLoop>::new(),
        distinct_locals: Vector::<DistinctLocal>::new(),
        range_tuples: Vector::<RangeTupleLocal>::new(),
        range_pairs: Vector::<RangePairLocal>::new(),
    };
    ctx.caps.reserve(cl.captures.len as usize);
    for ci in 0..cl.captures.len {
        let cdecl = unsafe ast.list(cl.captures)[ci as usize];
        ctx.caps.push(
            CapProof {
                decl: cdecl,
                written: false,
                bad_use: false,
                kind: PROOF_NONE,
                stride: 0,
                stride_inv: DefId { module: 0, node: NODE_NONE },
                min_off: 0,
                max_off: 0,
                off_inv: DefId { module: 0, node: NODE_NONE },
                tile_loop: NODE_NONE,
                tile_width: 0,
                witness_def: DefId { module: 0, node: NODE_NONE },
                sites: Vector::<NodeId>::new(),
                distinct_nodes: Vector::<NodeId>::new(),
                range_nodes: Vector::<NodeId>::new(),
            },
        );
    }

    collect_mutated(ast, cl.body, &mut ctx.mutated);
    walk_parfor_body(ast, src, &mut ctx, cl.body);

    // Check which captures are written and provably disjoint.
    let mut promoted = Vector::<NodeId>::new();
    promoted.reserve(ctx.caps.len());
    let mut any_promoted = false;
    for ci in 0..ctx.caps.len() {
        let ok = ctx.caps[ci].written && !ctx.caps[ci].bad_use && ctx.caps[ci].sites.len() != 0 && ctx.caps[ci].kind != PROOF_NONE && ctx.caps[ci].kind != PROOF_FAILED;
        if !ok {
            promoted.push(NODE_NONE);
            continue;
        }
        any_promoted = true;
        let cdecl = ctx.caps[ci].decl;
        let nsp = ast.decl_name_span(cdecl);
        let let_sp = if nsp.end > nsp.start {
            nsp
        } else {
            kw
        };

        // Build `let <name> = unsafe sugar_write_buf(&mut <orig>);` (or `sugar_write_buf(<orig>)` if already `&mut`).
        let orig_use = add_node(ast, ident_node(let_sp));
        ast.seed_resolution(orig_use, DefId { module: ast.module, node: cdecl });
        let buf_arg = if decl_is_ref(ast, cdecl) || !decl_is_mut_binding(ast, cdecl) {
            orig_use
        } else {
            ref_of(ast, orig_use, true)
        };
        let init_call = call_shim(ast, f_write_buf, kw, buf_arg, NODE_NONE);
        let init_unsafe = unsafe_of(ast, init_call, kw);
        let dw_name = add_node(ast, ident_node(let_sp));
        let let_dw = add_node(
            ast,
            Node {
                kind: NODE_LET,
                span: let_sp,
                as_data: NodeAs {
                    let_stmt: LetData { name: dw_name, ty: NODE_NONE, value: init_unsafe, is_mutable: false },
                },
            },
        );
        lets.push(let_dw);
        promoted.push(let_dw);

        // Rewrite every `out[idx]` site in place to `unsafe (*sugar_ptr_at(&dw, idx))`.
        for si in 0..ctx.caps[ci].sites.len() {
            let site_id = ctx.caps[ci].sites[si];
            let sp = ast.at_const(site_id).span;
            let idx_expr = ast.at_const(site_id).as_data.index.index;
            let dw_use = add_node(ast, ident_node(let_sp));
            ast.seed_resolution(dw_use, DefId { module: ast.module, node: let_dw });
            let dw_ref = ref_of(ast, dw_use, false);
            let ptr_call = call_shim(ast, f_ptr_at, sp, dw_ref, idx_expr);
            let deref = add_node(
                ast,
                Node {
                    kind: NODE_UNARY,
                    span: sp,
                    as_data: NodeAs {
                        unary: UnaryData { op: tt::TokenType::Star, operand: ptr_call, qualifier: TYPE_QUAL_NONE },
                    },
                },
            );
            ast.at(site_id).kind = NODE_UNARY;
            ast.at(site_id).as_data = NodeAs {
                unary: UnaryData { op: tt::TokenType::Unsafe, operand: deref, qualifier: TYPE_QUAL_NONE },
            };
        }

        // Rewrite witness index nodes so the typechecker enforces `Distinct<usize>` / `DisjointRanges<usize>`.
        for di in 0..ctx.caps[ci].distinct_nodes.len() {
            rewrite_witness_index(ast, ctx.caps[ci].distinct_nodes[di], f_distinct_at);
        }
        for ri in 0..ctx.caps[ci].range_nodes.len() {
            rewrite_witness_index(ast, ctx.caps[ci].range_nodes[ri], f_range_at);
        }
    }

    if !any_promoted {
        return lets;
    }

    // Replace each promoted capture in `closure.captures` with its `DisjointWrite` local.
    let cmark = ast.mark();
    for ci in 0..ctx.caps.len() {
        if promoted[ci] != NODE_NONE {
            ast.push(promoted[ci]);
        } else {
            ast.push(ctx.caps[ci].decl);
        }
    }
    let new_caps = ast.commit(cmark);
    ast.ext_mut(clos_id).closure.captures = new_caps;
    return lets;
}

// Every node this pass builds goes through here: the resolution side table was sized at resolve time, so it
// has to grow in lockstep or seeding a new node's resolution would run off the end.
fn add_node(ast: &mut Ast, n: Node) NodeId {
    let id = ast.add(n);
    ast.grow_resolutions();
    return id;
}

const fn ident_node(span: tok::Span) Node {
    return Node {
        kind: NODE_IDENTIFIER,
        span: span,
        as_data: NodeAs { name: NameData { text: span, is_mutable: false } },
    };
}

// `&mut select`, resolved to the synthetic local.
fn sel_ref(ast: &mut Ast, kw: tok::Span, letsel: NodeId) NodeId {
    let use_id = add_node(ast, ident_node(kw));
    ast.seed_resolution(use_id, DefId { module: ast.module, node: letsel });
    return ref_of(ast, use_id, true);
}

fn ref_of(ast: &mut Ast, operand: NodeId, mutable: bool) NodeId {
    return add_node(
        ast,
        Node {
            kind: NODE_UNARY,
            span: ast.at_const(operand).span,
            as_data: NodeAs {
                unary: UnaryData {
                    op: tt::TokenType::Ampersand,
                    operand: operand,
                    qualifier: if mutable {
                        TYPE_QUAL_MUT
                    } else {
                        TYPE_QUAL_NONE
                    },
                },
            },
        },
    );
}

// A call to a std shim: the callee is a fresh identifier whose TEXT is never read, because its resolution
// is seeded here (the same trick `lower_to_core_call` uses).
fn call_shim(ast: &mut Ast, def: DefId, span: tok::Span, a0: NodeId, a1: NodeId) NodeId {
    let callee = add_node(ast, ident_node(span));
    ast.seed_resolution(callee, def);
    let mark = ast.mark();
    if a0 != NODE_NONE {
        ast.push(a0);
    }
    if a1 != NODE_NONE {
        ast.push(a1);
    }
    let args = ast.commit(mark);
    return add_node(
        ast,
        Node { kind: NODE_CALL, span: span, as_data: NodeAs { call: CallData { callee: callee, args: args } } },
    );
}

fn expr_stmt(ast: &mut Ast, value: NodeId, span: tok::Span) NodeId {
    return add_node(
        ast,
        Node { kind: NODE_EXPRESSION_STATEMENT, span: span, as_data: NodeAs { single: SingleData { value: value } } },
    );
}

fn block_of(ast: &mut Ast, statements: NodeList, span: tok::Span) NodeId {
    return add_node(
        ast,
        Node { kind: NODE_BLOCK, span: span, as_data: NodeAs { block: BlockData { statements: statements } } },
    );
}

// A second copy of the arm's channel expression, for the take that follows the wait. Sharing one node
// between two parents would make it two nodes' worth of analysis on one id; the parser has already limited
// the shape to a name or a field path, so the copy is shallow and side-effect-free.
fn clone_place(ast: &mut Ast, id: NodeId) NodeId {
    let n = *ast.at_const(id);
    let copy = if n.kind == NodeKind::NODE_MEMBER {
        let md = unsafe n.as_data.member;
        let obj = clone_place(ast, md.object);
        add_node(
            ast,
            Node {
                kind: NODE_MEMBER,
                span: n.span,
                as_data: NodeAs { member: MemberData { object: obj, member: md.member, path: md.path } },
            },
        )
    } else {
        add_node(ast, n)
    };
    ast.seed_resolution(copy, ast.resolution_def(id));
    return copy;
}
