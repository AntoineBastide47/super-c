// Post-resolve, pre-typecheck AST-to-HIR lowering: rewrites sugar markers (`launch`, `select`,
// `parallel for`, `|>`, `matches`) in place into core nodes so downstream passes never see sugar.
// Generated nodes append to the marker's arena with borrowed keyword spans and seeded resolutions
// from `Package::sugar_item`; this pass performs no name lookups.
import ast::ast as *;
import lexer::token as tok;
import lexer::token_type as tt;
import module::loader as loader;

/// Lower module `i` in place while its `Ast` stays in its `Package` slot so shim lookups read
/// the live tree. Unresolved shims leave their markers untouched for later diagnostics.
pub(package) fn lower_module(p: &mut loader::Package, i: usize) {
    p.modules[i].ast.get_mut().hir_base = p.modules[i].ast.get_mut().nodes.len() as u32;
    p.modules[i].ast.get_mut().hir_body = p.modules[i].ast.get_mut().b.nodes.len() as u32;
    if p.modules[i].ast.get_ref().sugar_marks == 0 {
        return;
    }
    p.ensure_index();
    let aptr = p.modules[i].ast.get_mut() as *mut Ast;
    desugar_ast(unsafe &mut *aptr, p);
}

fn desugar_ast(ast: &mut Ast, package: *const loader::Package) {
    // Post-order arena ids ensure nested markers lower before their enclosing parent; appended
    // nodes contain no markers, so the pre-loop length bounds the scan.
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
    } else if kind == NodeKind::NODE_BINARY && ast.at_const(i).as_binary().op == tt::TokenType::PipeGreater {
        lower_pipe(ast, i);
    } else if kind == NodeKind::NODE_MATCHES {
        lower_matches(ast, i);
    }
}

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
    // Empty span on fallback `_` suppresses unreachable-arm lint when `pat` is irrefutable.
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

fn lower_pipe(ast: &mut Ast, id: NodeId) {
    let b = ast.at_const(id).as_binary();
    let lhs = b.left;
    let rhs = b.right;
    let rkind = ast.at_const(rhs).kind;
    let mut callee = rhs;
    let mut extra = Vector::<NodeId>::new();
    if rkind == NodeKind::NODE_CALL {
        let rc = ast.at_const(rhs).as_data.call;
        callee = rc.callee;
        for k in 0..rc.args.len {
            extra.push(ast.list(rc.args)[k as usize]);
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

fn lower_to_core_call(ast: &mut Ast, def: DefId, id: NodeId) {
    if def.node == NODE_NONE {
        return;
    }
    let inner = ast.at_const(id).as_data.single.value;
    let callee = ast.at_const(inner).as_data.call.callee;
    ast.seed_resolution(callee, def);
    ast.at(id).kind = NODE_EXPRESSION_STATEMENT;
}

// Lower `select` into a block creating a synthetic `select` local (borrowing the keyword span so
// user code cannot reference it), registering arms in source order, waiting, and chaining `sugar_won`.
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
    let kw = tok::Span::new(span.start, span.start + 6);
    let arms = ast.at_const(id).as_data.block.statements;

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
    let mut timeout_body = NODE_NONE;
    let mut timeout_dur = NODE_NONE;
    let mut has_default = false;
    for i in 0..arms.len {
        let a = ast.list(arms)[i as usize];
        let ad = ast.at_const(a).as_select_arm();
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
    let waitcall = if has_default {
        call_shim(ast, f_poll, kw, sel_ref(ast, kw, letsel), NODE_NONE)
    } else if timeout_dur != NODE_NONE {
        call_shim(ast, f_wait_to, kw, sel_ref(ast, kw, letsel), timeout_dur)
    } else {
        call_shim(ast, f_wait, kw, sel_ref(ast, kw, letsel), NODE_NONE)
    };
    ast.push(expr_stmt(ast, waitcall, kw));

    let mut chain = timeout_body;
    let mut k = arms.len;
    while k > 0 {
        k = k - 1;
        let a = ast.list(arms)[k as usize];
        let ad = ast.at_const(a).as_select_arm();
        if ad.kind == SelectArmKind::SELECT_TIMEOUT || ad.kind == SelectArmKind::SELECT_DEFAULT {
            continue;
        }
        let asp = ast.at_const(a).span;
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

// Lower `parallel for` into `std::parallel::data::range(iter, closure)`, hoisting `DisjointWrite`
// handles for captured buffers proven disjoint across iterations.
fn lower_parallel_for(ast: &mut Ast, package: *const loader::Package, id: NodeId) {
    let pkg = unsafe &*package;
    let f = pkg.sugar_item(loader::SugarItem::SI_PAR_RANGE);
    if f.node == NODE_NONE {
        return;
    }
    let fr = ast.ext_for(id);
    let span = ast.at_const(id).span;
    let kw = tok::Span::new(span.start, span.start + 8);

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

// Disjoint-write proof families for captured mutable buffers in `parallel for`.
const PROOF_NONE: u8 = 0;
const PROOF_AFFINE: u8 = 1; // `a * i + off_inv + off_const`, `a != 0`, `max_off - min_off < |a|`
const PROOF_TILED: u8 = 2; // `i * S + j + off_inv + off_const`, `j in 0..W`, `0 < W <= S`
const PROOF_DISTINCT: u8 = 3; // `d[i]` where `d: Distinct<usize>`
const PROOF_RANGES: u8 = 4; // `for j in r.0..r.1` where `r = ranges[i]`
const PROOF_FAILED: u8 = 5;

// Per-captured-buffer disjoint-write proof state accumulated across a `parallel for` body.
// Every indexed access to `decl` must unify under one `PROOF_*` family; any mismatch or
// unindexed escape sets `PROOF_FAILED` or `bad_use` so lowering rejects unsafe mutable sharing.
struct CapProof {
    decl: NodeId, // captured outer binding declaration
    written: bool, // true if any access writes or takes `&mut` of an element
    bad_use: bool, // true if captured binding escapes outside a proven index site
    kind: u8, // PROOF_* family lattice (NONE -> family -> FAILED)
    stride: i64, // literal coefficient on outer loop var `i`
    stride_inv: DefId, // loop-invariant symbolic stride when `stride == 0`
    min_off: i64, // minimum constant offset observed across sites
    max_off: i64, // maximum constant offset observed across sites
    off_inv: DefId, // loop-invariant additive base offset (must match across sites)
    tile_loop: NodeId, // enclosing `0..W` tile loop node for PROOF_TILED
    tile_width: i64, // literal tile width `W` when `has_lit`
    witness_def: DefId, // `Distinct` or `Ranges` container definition for witness proofs
    sites: Vector<NodeId>, // AST `NODE_INDEX` sites on this capture
    distinct_nodes: Vector<NodeId>, // witness index nodes to rewrite for PROOF_DISTINCT
    range_nodes: Vector<NodeId>, // range witness index nodes to rewrite for PROOF_RANGES
    fail_reason: u8, // PF_FAIL_* code recorded on first transition to PROOF_FAILED
    fail_site: NodeId, // offending `NODE_INDEX` site for PROOF_FAILED
    bad_site: NodeId, // first escaping/unindexed use site when `bad_use` is set
}

// Inner `for j in 0..W` loop tracked on `ParforCtx.tile_loops` for `PROOF_TILED` proofs.
struct TileLoop {
    loop_id: NodeId,
    binding_id: NodeId,
    width_lit: i64, // literal upper bound `W > 0` when `has_lit`
    width_inv: DefId, // loop-invariant upper bound def when `has_inv`
    has_lit: bool,
    has_inv: bool,
}

// Inner `for j in r.0..r.1` loop over an element of a disjoint-ranges witness container.
struct RangeLoop {
    loop_id: NodeId,
    binding_id: NodeId,
    range_def: DefId, // outer ranges container definition
    idx_node0: NodeId, // witness index node for range start
    idx_node1: NodeId, // witness index node for range end (NODE_NONE for destructured pairs)
}

// Immutable local initialized from `d[i]`, propagating a `PROOF_DISTINCT` witness across uses.
struct DistinctLocal {
    decl: NodeId,
    distinct_def: DefId,
    idx_node: NodeId,
}

// Immutable local initialized from `ranges[i]`, enabling `.0`/`.1` range-loop matching.
struct RangeTupleLocal {
    decl: NodeId,
    range_def: DefId,
    idx_node: NodeId,
}

// Immutable tuple-destructured `(lo, hi) = ranges[i]` bindings for `for j in lo..hi` matching.
struct RangePairLocal {
    lo_decl: NodeId,
    hi_decl: NodeId,
    range_def: DefId,
    idx_node: NodeId,
}

// Scoped analysis state for one `parallel for` body: tracks outer induction var `i_decl`,
// captured buffer proofs, mutated locals (disqualifying invariant/witness bindings), and
// lexically nested tile/range loop stacks popped on block or loop exit.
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

// Normal form `a_i * i + a_i_inv * i + a_j * j + inv + c` parsed from an index expression.
// Soundness: at most one of `a_i` or `a_i_inv` is nonzero, and at most one invariant term `inv`
// is tracked; any nonlinear or unsupported form returns `ok == false`.
struct LinearExpr {
    ok: bool,
    a_i: i64, // literal stride on outer `i`
    a_i_inv: DefId, // loop-invariant symbolic stride on outer `i`
    a_j: i64, // coefficient on inner tile loop var `j`
    tile_idx: i32, // index into `ParforCtx.tile_loops` (-1 if `a_j == 0`)
    c: i64, // constant offset
    inv: DefId, // loop-invariant additive base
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
    *out_def = d;
    return true;
}

fn parse_int_lit(ast: &Ast, src: str, id: NodeId, out: &mut i64) bool {
    let e = ast.peel(id, false);
    let n = ast.at_const(e);
    if n.kind == NodeKind::NODE_UNARY {
        let op = n.as_unary().op;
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
    let lit = n.as_literal();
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
    let md = ast.at_const(e).as_member();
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

// Parses an index AST subtree into a `LinearExpr` affine normal form over outer `i`, at most one
// enclosing tile variable `j`, and at most one loop-invariant base/stride identifier.
// Soundness: rejects subtraction of symbolic invariants, mixed tile variables, and scaling of
// symbolic/tiled terms so downstream disjointness checks cannot under-approximate aliasing.
fn parse_linear(ast: &Ast, src: str, ctx: &ParforCtx, id: NodeId) LinearExpr {
    let e = ast.peel(id, false);
    let n = ast.at_const(e);
    let mut v: i64 = 0;
    // Leaf terms: integer literals, outer `i`, enclosing tile `j`, or immutable loop-invariant bindings.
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
    // Binary affine combination: `+`/`-` merges compatible terms; `*` allows constant scaling or `i * S`.
    if n.kind == NodeKind::NODE_BINARY {
        let bin = n.as_binary();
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

const fn fail_cap_proof(cap: &mut CapProof, reason: u8, site: NodeId) {
    if cap.kind != PROOF_FAILED {
        cap.kind = PROOF_FAILED;
        cap.fail_reason = reason;
        cap.fail_site = site;
    }
}

// Classifies one index access on captured buffer `cap_i` into a disjoint-write proof family
// (`PROOF_RANGES`, `PROOF_DISTINCT`, `PROOF_TILED`, or `PROOF_AFFINE`) and joins it with prior
// accesses on the same buffer. Any incompatible family, witness, or overlapping offset window
// transitions `cap_i` monotonically to `PROOF_FAILED`.
fn prove_index_access(ast: &Ast, src: str, ctx: &mut ParforCtx, cap_i: usize, site_id: NodeId, idx_expr: NodeId) {
    if ctx.caps[cap_i].kind == PROOF_FAILED {
        return;
    }

    // Family 1: `PROOF_RANGES` via an inner loop induction variable over `ranges[i].0..ranges[i].1`.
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
                    fail_cap_proof(&mut ctx.caps[cap_i], PF_FAIL_MIXED, site_id);
                    return;
                }
            }
        }
    }

    // Family 2: `PROOF_DISTINCT` via direct `d[i]` or an immutable local bound to `d[i]`.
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
        fail_cap_proof(&mut ctx.caps[cap_i], PF_FAIL_MIXED, site_id);
        return;
    }

    // Families 3 & 4: affine parsing for `PROOF_TILED` (`i*S + j + c`, `W + span <= S`) and
    // `PROOF_AFFINE` (`a*i + c`, `max_c - min_c < |a|`).
    let lin = parse_linear(ast, src, ctx, idx_expr);
    if !lin.ok {
        fail_cap_proof(&mut ctx.caps[cap_i], PF_FAIL_NONLINEAR, site_id);
        return;
    }

    if lin.a_j == 1 && lin.tile_idx >= 0 {
        let tl = ctx.tile_loops[lin.tile_idx as usize];
        let mut valid_tile = false;
        if lin.a_i > 0 && lin.a_i_inv.node == NODE_NONE && tl.has_lit && tl.width_lit > 0 && tl.width_lit <= lin.a_i {
            valid_tile = true;
        } else if lin.a_i == 0 && lin.a_i_inv.node != NODE_NONE && tl.has_inv && def_eq(lin.a_i_inv, tl.width_inv) {
            valid_tile = true;
        }
        if !valid_tile {
            let reason = if lin.a_i == 0 && lin.a_i_inv.node == NODE_NONE {
                PF_FAIL_CONST
            } else {
                PF_FAIL_TILE
            };
            fail_cap_proof(&mut ctx.caps[cap_i], reason, site_id);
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
            fail_cap_proof(&mut ctx.caps[cap_i], PF_FAIL_TILE, site_id);
            return;
        }
        fail_cap_proof(&mut ctx.caps[cap_i], PF_FAIL_MIXED, site_id);
        return;
    }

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
            fail_cap_proof(&mut ctx.caps[cap_i], PF_FAIL_OVERLAP, site_id);
            return;
        }
        fail_cap_proof(&mut ctx.caps[cap_i], PF_FAIL_MIXED, site_id);
        return;
    }

    let reason = if lin.a_i == 0 && lin.a_i_inv.node == NODE_NONE {
        PF_FAIL_CONST
    } else {
        PF_FAIL_NONLINEAR
    };
    fail_cap_proof(&mut ctx.caps[cap_i], reason, site_id);
}

fn written_cap_root(ast: &Ast, ctx: &ParforCtx, expr0: NodeId) i32 {
    let mut e = expr0;
    for _ in 0..64 {
        e = ast.peel(e, false);
        if e == NODE_NONE {
            return -1;
        }
        let n = ast.at_const(e);
        if n.kind == NodeKind::NODE_MEMBER && !n.as_member().path {
            e = n.as_data.member.object;
        } else if n.kind == NodeKind::NODE_UNARY && n.as_unary().op == tt::TokenType::Star {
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

fn record_place_mutated(ast: &Ast, expr0: NodeId, mutated: &mut Vector<NodeId>) {
    let mut e = expr0;
    for _ in 0..64 {
        e = ast.peel(e, false);
        if e == NODE_NONE {
            return;
        }
        let n = ast.at_const(e);
        if n.kind == NodeKind::NODE_MEMBER && !n.as_member().path {
            e = n.as_data.member.object;
        } else if n.kind == NodeKind::NODE_INDEX {
            e = n.as_data.index.object;
        } else if n.kind == NodeKind::NODE_UNARY && n.as_unary().op == tt::TokenType::Star {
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

fn collect_mutated(ast: &Ast, id: NodeId, mutated: &mut Vector<NodeId>) {
    if id == NODE_NONE {
        return;
    }
    let n = ast.at_const(id);
    switch n.kind {
        NODE_BLOCK | NODE_INTERP => {
            let stmts = n.as_data.block.statements;
            for i in 0..stmts.len {
                collect_mutated(ast, ast.list(stmts)[i as usize], mutated);
            }
        },
        NODE_LET => {
            let ld = n.as_let();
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
                collect_mutated(ast, ast.list(vals)[i as usize], mutated);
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
            let ws = n.as_while();
            collect_mutated(ast, ws.condition, mutated);
            collect_mutated(ast, ws.body, mutated);
        },
        NODE_FOR | NODE_INLINE_FOR | NODE_FORALL | NODE_EXISTS => {
            let fs = ast.ext_for(id);
            collect_mutated(ast, fs.iterable, mutated);
            collect_mutated(ast, fs.body, mutated);
        },
        NODE_ASSIGNMENT => {
            let b = n.as_binary();
            record_place_mutated(ast, b.left, mutated);
            collect_mutated(ast, b.left, mutated);
            collect_mutated(ast, b.right, mutated);
        },
        NODE_BINARY => {
            let b = n.as_binary();
            collect_mutated(ast, b.left, mutated);
            collect_mutated(ast, b.right, mutated);
        },
        NODE_UNARY => {
            let u = n.as_unary();
            if u.op == tt::TokenType::Ampersand && u.qualifier == TYPE_QUAL_MUT {
                record_place_mutated(ast, u.operand, mutated);
            }
            collect_mutated(ast, u.operand, mutated);
        },
        NODE_CALL => {
            let c = n.as_data.call;
            collect_mutated(ast, c.callee, mutated);
            for i in 0..c.args.len {
                collect_mutated(ast, ast.list(c.args)[i as usize], mutated);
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
                collect_mutated(ast, ast.list(m.arms)[i as usize], mutated);
            }
        },
        NODE_MATCH_ARM => {
            let a = n.as_data.match_arm;
            collect_mutated(ast, a.guard, mutated);
            collect_mutated(ast, a.body, mutated);
        },
        NODE_RANGE => {
            let r = n.as_pattern_range();
            collect_mutated(ast, r.start, mutated);
            collect_mutated(ast, r.end, mutated);
        },
        NODE_ARRAY_LITERAL => {
            let els = n.as_data.array_literal.elements;
            for i in 0..els.len {
                collect_mutated(ast, ast.list(els)[i as usize], mutated);
            }
        },
        NODE_TUPLE => {
            let els = n.as_data.return_stmt.values;
            for i in 0..els.len {
                collect_mutated(ast, ast.list(els)[i as usize], mutated);
            }
        },
        NODE_STRUCT_INITIALIZER => {
            let flds = n.as_data.struct_initializer.fields;
            for i in 0..flds.len {
                collect_mutated(ast, ast.list(flds)[i as usize], mutated);
            }
        },
        NODE_FIELD_INITIALIZER => {
            collect_mutated(ast, n.as_data.field_initializer.value, mutated);
        },
        NODE_CLOSURE => {
            let cl = ast.ext_closure(id);
            collect_mutated(ast, cl.body, mutated);
        },
        _ => {},
    }
}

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
                if ctx.caps[ci as usize].bad_site == NODE_NONE {
                    ctx.caps[ci as usize].bad_site = id;
                }
            }
        }
        return;
    }
    if n.kind == NodeKind::NODE_CLOSURE {
        let cl = ast.ext_closure(id);
        for i in 0..cl.captures.len {
            let cdecl = ast.list(cl.captures)[i as usize];
            let ci = find_cap(ctx, cdecl);
            if ci >= 0 {
                ctx.caps[ci as usize].bad_use = true;
                if ctx.caps[ci as usize].bad_site == NODE_NONE {
                    ctx.caps[ci as usize].bad_site = id;
                }
            }
        }
        taint_caps_in_subtree(ast, ctx, cl.body);
        return;
    }
    if n.kind == NodeKind::NODE_ASM {
        let a = ast.ext(id).asm_stmt;
        for i in 0..a.outputs.len {
            taint_caps_in_subtree(ast, ctx, ast.list(a.outputs)[i as usize]);
        }
        for i in 0..a.inputs.len {
            taint_caps_in_subtree(ast, ctx, ast.list(a.inputs)[i as usize]);
        }
        return;
    }
    switch n.kind {
        NODE_BLOCK | NODE_INTERP => {
            let stmts = n.as_data.block.statements;
            for i in 0..stmts.len {
                taint_caps_in_subtree(ast, ctx, ast.list(stmts)[i as usize]);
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
                taint_caps_in_subtree(ast, ctx, ast.list(vals)[i as usize]);
            }
        },
        NODE_IF => {
            let ifs = n.as_data.if_stmt;
            taint_caps_in_subtree(ast, ctx, ifs.condition);
            taint_caps_in_subtree(ast, ctx, ifs.then_branch);
            taint_caps_in_subtree(ast, ctx, ifs.else_branch);
        },
        NODE_WHILE => {
            let ws = n.as_while();
            taint_caps_in_subtree(ast, ctx, ws.condition);
            taint_caps_in_subtree(ast, ctx, ws.body);
        },
        NODE_FOR | NODE_INLINE_FOR => {
            let fs = ast.ext_for(id);
            taint_caps_in_subtree(ast, ctx, fs.iterable);
            taint_caps_in_subtree(ast, ctx, fs.body);
        },
        NODE_ASSIGNMENT | NODE_BINARY => {
            let b = n.as_binary();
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
                taint_caps_in_subtree(ast, ctx, ast.list(c.args)[i as usize]);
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
                taint_caps_in_subtree(ast, ctx, ast.list(m.arms)[i as usize]);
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

// Walks a `parallel for` body to verify every access to captured outer bindings and maintain
// lexical scopes for tile loops, range loops, and witness locals.
// Soundness: bare capture uses, range-slice indexing, nested closures, and inline asm conservatively
// mark affected captures as `bad_use` so unanalyzed aliases cannot bypass disjoint-write checks.
fn walk_parfor_body(ast: &Ast, src: str, ctx: &mut ParforCtx, id: NodeId) {
    if id == NODE_NONE {
        return;
    }
    let n = ast.at_const(id);
    switch n.kind {
        // Capture use, indexing, assignment, and `&mut` write tracking.
        NODE_IDENTIFIER => {
            let d = ast.resolution_def(id);
            if d.module == ast.module {
                let ci = find_cap(ctx, d.node);
                if ci >= 0 {
                    ctx.caps[ci as usize].bad_use = true;
                    if ctx.caps[ci as usize].bad_site == NODE_NONE {
                        ctx.caps[ci as usize].bad_site = id;
                    }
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
                            if ctx.caps[cui].bad_site == NODE_NONE {
                                ctx.caps[cui].bad_site = id;
                            }
                        } else {
                            ctx.caps[cui].sites.push(id);
                            prove_index_access(ast, src, ctx, cui, id, ix.index);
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
            let b = n.as_binary();
            let ci = written_cap_root(ast, ctx, b.left);
            if ci >= 0 {
                ctx.caps[ci as usize].written = true;
            }
            walk_parfor_body(ast, src, ctx, b.left);
            walk_parfor_body(ast, src, ctx, b.right);
        },
        NODE_UNARY => {
            let u = n.as_unary();
            if u.op == tt::TokenType::Ampersand && u.qualifier == TYPE_QUAL_MUT {
                let ci = written_cap_root(ast, ctx, u.operand);
                if ci >= 0 {
                    ctx.caps[ci as usize].written = true;
                }
            }
            walk_parfor_body(ast, src, ctx, u.operand);
        },
        // Lexical scopes: blocks restore witness locals; `let` binds immutable witness aliases;
        // `for` pushes inner tile (`0..W`) or disjoint-range (`r.0..r.1`) loop frames.
        NODE_BLOCK | NODE_INTERP => {
            let saved_dl = ctx.distinct_locals.len();
            let saved_rt = ctx.range_tuples.len();
            let saved_rp = ctx.range_pairs.len();
            let stmts = n.as_data.block.statements;
            for i in 0..stmts.len {
                walk_parfor_body(ast, src, ctx, ast.list(stmts)[i as usize]);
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
            let ld = n.as_let();
            walk_parfor_body(ast, src, ctx, ld.value);
            if !ld.is_mutable && ld.value != NODE_NONE && !vec_contains_node(&ctx.mutated, id) {
                let mut wdef = DefId { module: 0, node: NODE_NONE };
                let mut wnode = NODE_NONE;
                if match_witness_index(ast, ctx, ld.value, &mut wdef, &mut wnode) {
                    let nk = ast.at_const(ld.name).kind;
                    if nk == NodeKind::NODE_IDENTIFIER {
                        ctx.distinct_locals.push(DistinctLocal { decl: id, distinct_def: wdef, idx_node: wnode });
                        ctx.range_tuples.push(RangeTupleLocal { decl: id, range_def: wdef, idx_node: wnode });
                    } else if nk == NodeKind::NODE_PATTERN_TUPLE {
                        let ch = ast.at_const(ld.name).as_data.pattern.children;
                        if ch.len == 2 {
                            let c0 = ast.list(ch)[0];
                            let c1 = ast.list(ch)[1];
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
            let fs = ast.ext_for(id);
            walk_parfor_body(ast, src, ctx, fs.iterable);
            let mut pushed_tile = false;
            let mut pushed_range = false;
            let it = ast.peel(fs.iterable, false);
            if ast.at_const(it).kind == NodeKind::NODE_RANGE {
                let rng = ast.at_const(it).as_pattern_range();
                if !rng.inclusive && rng.start != NODE_NONE && rng.end != NODE_NONE {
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
        // Structural recursion over remaining control-flow/expression nodes; opaque constructs taint captures.
        NODE_INLINE_FOR | NODE_FORALL | NODE_EXISTS => {
            let fs = ast.ext_for(id);
            walk_parfor_body(ast, src, ctx, fs.iterable);
            walk_parfor_body(ast, src, ctx, fs.body);
        },
        NODE_EXPRESSION_STATEMENT | NODE_DEFER | NODE_OLD => {
            walk_parfor_body(ast, src, ctx, n.as_data.single.value);
        },
        NODE_RETURN | NODE_TUPLE => {
            let vals = n.as_data.return_stmt.values;
            for i in 0..vals.len {
                walk_parfor_body(ast, src, ctx, ast.list(vals)[i as usize]);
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
            let ws = n.as_while();
            walk_parfor_body(ast, src, ctx, ws.condition);
            walk_parfor_body(ast, src, ctx, ws.body);
        },
        NODE_BINARY => {
            let b = n.as_binary();
            walk_parfor_body(ast, src, ctx, b.left);
            walk_parfor_body(ast, src, ctx, b.right);
        },
        NODE_CALL => {
            let c = n.as_data.call;
            walk_parfor_body(ast, src, ctx, c.callee);
            for i in 0..c.args.len {
                walk_parfor_body(ast, src, ctx, ast.list(c.args)[i as usize]);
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
                walk_parfor_body(ast, src, ctx, ast.list(m.arms)[i as usize]);
            }
        },
        NODE_MATCH_ARM => {
            let a = n.as_data.match_arm;
            walk_parfor_body(ast, src, ctx, a.guard);
            walk_parfor_body(ast, src, ctx, a.body);
        },
        NODE_RANGE => {
            let r = n.as_pattern_range();
            walk_parfor_body(ast, src, ctx, r.start);
            walk_parfor_body(ast, src, ctx, r.end);
        },
        NODE_ARRAY_LITERAL => {
            let els = n.as_data.array_literal.elements;
            for i in 0..els.len {
                walk_parfor_body(ast, src, ctx, ast.list(els)[i as usize]);
            }
        },
        NODE_STRUCT_INITIALIZER => {
            let flds = n.as_data.struct_initializer.fields;
            for i in 0..flds.len {
                walk_parfor_body(ast, src, ctx, ast.list(flds)[i as usize]);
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

fn decl_is_ref(ast: &Ast, decl: NodeId) bool {
    let n = ast.at_const(decl);
    if n.kind == NodeKind::NODE_PARAMETER {
        let p = n.as_parameter();
        return p.ty != NODE_NONE && ast.at_const(p.ty).kind == NodeKind::NODE_REFERENCE_TYPE;
    }
    if n.kind == NodeKind::NODE_LET {
        let ld = n.as_let();
        if ld.ty != NODE_NONE && ast.at_const(ld.ty).kind == NodeKind::NODE_REFERENCE_TYPE {
            return true;
        }
        if ld.value != NODE_NONE {
            let v = ast.peel(ld.value, false);
            if ast.at_const(v).kind == NodeKind::NODE_UNARY && ast.at_const(v).as_unary().op == tt::TokenType::Ampersand {
                return true;
            }
        }
    }
    return false;
}

fn decl_is_mut_binding(ast: &Ast, decl: NodeId) bool {
    let n = ast.at_const(decl);
    if n.kind == NodeKind::NODE_LET {
        return n.as_let().is_mutable;
    }
    if n.kind == NodeKind::NODE_PARAMETER {
        let nm = n.as_data.parameter.name;
        return nm != NODE_NONE && ast.at_const(nm).as_name().is_mutable;
    }
    return false;
}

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

fn rewrite_witness_index(ast: &mut Ast, idx_node: NodeId, shim: DefId) {
    if ast.at_const(idx_node).kind != NodeKind::NODE_INDEX {
        return;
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
    let cl = ast.ext_closure(clos_id);
    if cl.params.len != 1 || cl.captures.len == 0 {
        return lets;
    }
    let i_decl = ast.list(cl.params)[0];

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
        let cdecl = ast.list(cl.captures)[ci as usize];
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
                fail_reason: 0,
                fail_site: NODE_NONE,
                bad_site: NODE_NONE,
            },
        );
    }

    collect_mutated(ast, cl.body, &mut ctx.mutated);
    walk_parfor_body(ast, src, &mut ctx, cl.body);

    let mut promoted = Vector::<NodeId>::new();
    promoted.reserve(ctx.caps.len());
    let mut any_promoted = false;
    for ci in 0..ctx.caps.len() {
        let ok = ctx.caps[ci].written && !ctx.caps[ci].bad_use && ctx.caps[ci].sites.len() != 0 && ctx.caps[ci].kind != PROOF_NONE && ctx.caps[ci].kind != PROOF_FAILED;
        if !ok {
            if ctx.caps[ci].written {
                let mut fsite = ctx.caps[ci].fail_site;
                let mut freason = ctx.caps[ci].fail_reason;
                if fsite == NODE_NONE && ctx.caps[ci].bad_site != NODE_NONE {
                    fsite = ctx.caps[ci].bad_site;
                    freason = PF_FAIL_MIXED;
                }
                if fsite == NODE_NONE && ctx.caps[ci].sites.len() != 0 {
                    fsite = ctx.caps[ci].sites[0];
                    freason = PF_FAIL_MIXED;
                }
                if freason == 0 {
                    freason = PF_FAIL_MIXED;
                }
                if fsite != NODE_NONE {
                    let fsp = ast.at_const(fsite).span;
                    let nsp = ast.decl_name_span(ctx.caps[ci].decl);
                    ast.parfor_disjoint_fails.push(
                        ParforDisjointFail {
                            kw_start: kw.start,
                            kw_end: kw.end,
                            site_start: fsp.start,
                            site_end: fsp.end,
                            name_start: nsp.start,
                            name_end: nsp.end,
                            reason: freason,
                        },
                    );
                }
            }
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

// Grow the resolution table in lockstep with every node added after resolve.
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

// Clone a channel place expression for the post-wait take; sharing one NodeId across two parents
// would alias analysis facts on one id. The parser restricts channel places to names/field paths.
fn clone_place(ast: &mut Ast, id: NodeId) NodeId {
    let n = *ast.at_const(id);
    let copy = if n.kind == NodeKind::NODE_MEMBER {
        let md = n.as_member();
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
