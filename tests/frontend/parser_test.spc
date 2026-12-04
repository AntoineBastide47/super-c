// Self-hosted port of tests/parser_test.c: parser AST-shape coverage (item/statement counts, operator
// precedence/associativity, the generic `>>` token split, the struct-initializer flag, closures,
// ranges, pub/union/attrs flags, error recovery, and depth caps) via tests::harness.
import ast::ast as *;
import lexer::token_type as *;
import tests::harness as h;
import lexer::lexer as lex;
import ast::parser as par;

// Program item `i` (mirror of parser_test.c's `item`): the i-th node in the program's item list.
const fn item_id(a: &Ast, i: u32) NodeId {
    let items = a.at_const(a.root).as_data.program.items;
    return unsafe a.list(items)[i as usize];
}

const fn item(a: &Ast, i: u32) &Node {
    let items = a.at_const(a.root).as_data.program.items;
    let ids = a.list(items);
    return a.at_const(unsafe ids[i as usize]);
}

// The payload top-level item `i` keeps outside its node (`Ast::ext`).
const fn item_ext(a: &Ast, i: u32) &NodeExt {
    let items = a.at_const(a.root).as_data.program.items;
    let ids = a.list(items);
    return a.ext(unsafe ids[i as usize]);
}

@test
fn items_and_types() {
    let src = "struct Pair<T> { left: T, right: T, }\nenum Result<T, E> { Ok(T), Err { error: E }, }\ntype Callback = fn(*const u8, []u8, [u8; 16]) (int, Error);\nconst LIMIT: usize = 16;\nextern \"C\" { type CFile; fn fclose(file: *mut CFile) int; }\n";
    let c = h::parse_ast(src);
    assert(c.errors == 0, "items and types parses");
    let root = c.ast.root;
    assert(c.ast.at_const(root).kind == NodeKind::NODE_PROGRAM, "items and types: expected program root");
    assert(c.ast.at_const(root).as_data.program.items.len == 5, "items and types: expected 5 items");
    assert(item(&c.ast, 0).kind == NodeKind::NODE_STRUCT, "items and types: item 0 should be struct");
    assert(item(&c.ast, 1).kind == NodeKind::NODE_ENUM, "items and types: item 1 should be enum");
    assert(item(&c.ast, 2).kind == NodeKind::NODE_TYPE_ALIAS, "items and types: item 2 should be type alias");
    let cb_id = item(&c.ast, 2).as_data.type_alias.ty;
    assert(
        c.ast.at_const(cb_id).kind == NodeKind::NODE_FUNCTION_TYPE,
        "items and types: callback should be a function type",
    );
    let cb_rets = c.ast.at_const(cb_id).as_data.function_type.returns;
    assert(
        cb_rets.len == 1 && c.ast.at_const(unsafe c.ast.list(cb_rets)[0]).kind == NodeKind::NODE_TUPLE_TYPE,
        "items and types: callback should return a tuple",
    );
    assert(item(&c.ast, 3).kind == NodeKind::NODE_CONST, "items and types: item 3 should be const");
    assert(item(&c.ast, 4).kind == NodeKind::NODE_EXTERN_BLOCK, "items and types: item 4 should be extern");
}

@test
fn associated_new_name() {
    let src = "struct String {}\nextend String { fn new() String { return String {}; } }\n";
    let c = h::parse_ast(src);
    assert(c.errors == 0, "associated new name parses");
    assert(item(&c.ast, 1).kind == NodeKind::NODE_EXTEND, "associated new name: item 1 should be an extension");
    let ext_items = item_ext(&c.ast, 1).extend_def.items;
    let ids = c.ast.list(ext_items);
    let method_id = unsafe ids[0];
    assert(
        c.ast.at_const(method_id).kind == NodeKind::NODE_FUNCTION,
        "associated new name: extension item should be a function",
    );
    let name_id = c.ast.ext(method_id).function.name;
    assert(
        h::ident_is(&c.ast, src.ptr() as *const char, name_id, "new".ptr() as *const char),
        "associated new name: method should be named new",
    );
}

@test
fn functions_and_expressions() {
    let src = "fn transform<T: Copy>(input: Result<Vec<T>, Error>, out: *mut T) int where T: Copy + Free {\n  let mut value: int = 1 + 2 * 3;\n  let item = input.unwrap()[0] as int;\n  if (item >= value && value != 0) { value += item; } else { value = 0; }\n  while (value > 0) { value -= 1; }\n  for entry in input { defer consume(move entry); }\n  return value;\n}\n";
    let c = h::parse_ast(src);
    assert(c.errors == 0, "functions and expressions parses");
    assert(item(&c.ast, 0).kind == NodeKind::NODE_FUNCTION, "functions and expressions: expected function");
    assert(item_ext(&c.ast, 0).function.generics.len == 1, "functions and expressions: expected one generic");
    assert(item_ext(&c.ast, 0).function.params.len == 2, "functions and expressions: expected two parameters");
    assert(item_ext(&c.ast, 0).function.returns.len == 1, "functions and expressions: expected one return");
    assert(
        item_ext(&c.ast, 0).function.where_clause.len == 1,
        "functions and expressions: expected one where predicate",
    );
    let body_id = item_ext(&c.ast, 0).function.body;
    assert(c.ast.at_const(body_id).kind == NodeKind::NODE_BLOCK, "functions and expressions: expected function block");
    assert(
        c.ast.at_const(body_id).as_data.block.statements.len == 6,
        "functions and expressions: expected 6 statements",
    );
}

@test
fn traits_impls_and_match() {
    let src = "interface Factory<T> { type Output; fn make(value: T) Self::Output; }\nextend<T> Box<T> as Factory<T> {\n  type Output = Box<T>;\n  fn make(value: T) Box<T> { return Box::<T> { value: value }; }\n}\nfn classify(c: u8) int {\n  return switch c { case '0'..='9' => 1, Value(x) if x > 0 => x, _ => 0, };\n}\n";
    let c = h::parse_ast(src);
    assert(c.errors == 0, "interfaces extensions and switch parse");
    let root = c.ast.root;
    assert(c.ast.at_const(root).as_data.program.items.len == 3, "interfaces extensions and switch: expected 3 items");
    assert(item(&c.ast, 0).kind == NodeKind::NODE_INTERFACE, "expected interface");
    assert(item(&c.ast, 1).kind == NodeKind::NODE_EXTEND, "expected extension");
    assert(item(&c.ast, 2).kind == NodeKind::NODE_FUNCTION, "expected function");
}

// `unsafe extend`: an item-scope `unsafe` that commits to an extend rather than a function, on the one
// token after it (LL(1)). The flag rides the extend, not the items inside it: what is being asserted is
// the conformance. Nothing requires the marker yet; this pins that it parses and survives.
@test
fn unsafe_extend() {
    let src = "unsafe extend<T> Box<T> as Sync {}\nextend Vector<i32> as Sync {}\nunsafe fn f() {}\n";
    let c = h::parse_ast(src);
    assert(c.errors == 0, "unsafe extend parses");
    assert(item(&c.ast, 0).kind == NodeKind::NODE_EXTEND, "expected an extend");
    assert(unsafe item_ext(&c.ast, 0).extend_def.is_unsafe, "expected the extend to be marked unsafe");
    assert(!unsafe item_ext(&c.ast, 1).extend_def.is_unsafe, "a plain extend stays unmarked");
    assert(item_ext(&c.ast, 2).function.is_unsafe(), "unsafe fn still parses after the new branch");
    h::expect_err_msg(
        "unsafe on a non-fn, non-extend item is rejected",
        "unsafe struct S {}\n",
        "expected 'fn', 'const fn' or 'extend' after 'unsafe' at item scope",
    );
}

@test
fn grouped_parameters_and_returns() {
    let src = "fn slice(self: *mut Self, start, end, len: isize) *mut Self {}\nfn divmod(a, b: int) (int, int) { return (a / b, a % b); }\nfn open(path: str) (file: File, err: IOError) {}\nfn log(message: str) {}\nfn risky(ptr: *mut int) { unsafe { consume(ptr); } unsafe consume(ptr); }\n";
    let c = h::parse_ast(src);
    assert(c.errors == 0, "grouped parameters and returns parses");
    let root = c.ast.root;
    assert(c.ast.at_const(root).as_data.program.items.len == 5, "grouped parameters and returns: expected 5 functions");

    assert(item_ext(&c.ast, 0).function.params.len == 4, "grouped parameters and returns: expected 4 slice parameters");
    assert(item_ext(&c.ast, 0).function.returns.len == 1, "grouped parameters and returns: expected one slice return");

    assert(item_ext(&c.ast, 1).function.params.len == 2, "grouped parameters and returns: expected 2 divmod parameters");
    let dm_rets = item_ext(&c.ast, 1).function.returns;
    assert(
        dm_rets.len == 1 && c.ast.at_const(unsafe c.ast.list(dm_rets)[0]).kind == NodeKind::NODE_TUPLE_TYPE,
        "grouped parameters and returns: divmod returns a tuple",
    );
    let divmod_body_id = item_ext(&c.ast, 1).function.body;
    let dbstmts = c.ast.at_const(divmod_body_id).as_data.block.statements;
    let dstmts = c.ast.list(dbstmts);
    let ret_id = unsafe dstmts[0];
    assert(
        c.ast.at_const(ret_id).kind == NodeKind::NODE_RETURN,
        "grouped parameters and returns: expected return statement",
    );
    let rvals = c.ast.at_const(ret_id).as_data.return_stmt.values;
    assert(
        rvals.len == 1 && c.ast.at_const(unsafe c.ast.list(rvals)[0]).as_data.array_literal.elements.len == 2,
        "grouped parameters and returns: expected the tuple of 2 return values",
    );

    assert(item_ext(&c.ast, 2).function.returns.len == 1, "grouped parameters and returns: expected one tuple result");
    assert(
        item_ext(&c.ast, 2).function.named_returns.len == 2,
        "grouped parameters and returns: expected 2 named returns",
    );
    let open_rets = item_ext(&c.ast, 2).function.named_returns;
    let open_returns = c.ast.list(open_rets);
    let or0 = unsafe open_returns[0];
    let or1 = unsafe open_returns[1];
    assert(c.ast.at_const(or0).kind == NodeKind::NODE_PARAMETER, "expected named return parameter");
    assert(c.ast.at_const(or1).kind == NodeKind::NODE_PARAMETER, "expected named return parameter");

    assert(item_ext(&c.ast, 3).function.returns.len == 0, "grouped parameters and returns: expected no log return");

    let risky_body_id = item_ext(&c.ast, 4).function.body;
    assert(
        c.ast.at_const(risky_body_id).as_data.block.statements.len == 2,
        "grouped parameters and returns: expected 2 unsafe statements",
    );
}

// Precedence: `*` binds tighter than `+`; `-` is left-associative.
@test
fn precedence() {
    {
        let c = h::parse_ast("fn f() i32 { return 1 + 2 * 3; }\n");
        assert(c.errors == 0, "precedence parses");
        let body_id = item_ext(&c.ast, 0).function.body;
        let bstmts = c.ast.at_const(body_id).as_data.block.statements;
        let stmts = c.ast.list(bstmts);
        let ret_id = unsafe stmts[0];
        let rvals = c.ast.at_const(ret_id).as_data.return_stmt.values;
        let vals = c.ast.list(rvals);
        let top_id = unsafe vals[0];
        assert(
            c.ast.at_const(top_id).kind == NodeKind::NODE_BINARY && unsafe c.ast.at_const(top_id).as_data.binary.op == TokenType::Plus,
            "top operator is +",
        );
        let right_id = c.ast.at_const(top_id).as_data.binary.right;
        let left_id = c.ast.at_const(top_id).as_data.binary.left;
        assert(
            unsafe c.ast.at_const(right_id).as_data.binary.op == TokenType::Star,
            "* is the right child (binds tighter)",
        );
        assert(c.ast.at_const(left_id).kind == NodeKind::NODE_LITERAL, "left operand is the literal 1");
    }
    {
        let c = h::parse_ast("fn f() i32 { return 1 - 2 - 3; }\n");
        assert(c.errors == 0, "associativity parses");
        let body_id = item_ext(&c.ast, 0).function.body;
        let bstmts = c.ast.at_const(body_id).as_data.block.statements;
        let stmts = c.ast.list(bstmts);
        let ret_id = unsafe stmts[0];
        let rvals = c.ast.at_const(ret_id).as_data.return_stmt.values;
        let vals = c.ast.list(rvals);
        let top_id = unsafe vals[0];
        assert(
            c.ast.at_const(top_id).kind == NodeKind::NODE_BINARY && unsafe c.ast.at_const(top_id).as_data.binary.op == TokenType::Minus,
            "top operator is -",
        );
        let left_id = c.ast.at_const(top_id).as_data.binary.left;
        assert(
            unsafe c.ast.at_const(left_id).as_data.binary.op == TokenType::Minus,
            "- is left-associative (left child is -)",
        );
    }
}

// Every `>` is already an individual token, so nested generic closers need no parser state.
@test
fn nested_generic_closers() {
    let c = h::parse_ast("type Nested = Vec<Vec<i32>>;\n");
    assert(c.errors == 0, "generic >> split parses");
    let outer_id = item(&c.ast, 0).as_data.type_alias.ty;
    assert(
        c.ast.at_const(outer_id).kind == NodeKind::NODE_TYPE_PATH && c.ast.at_const(outer_id).as_data.type_path.args.len == 1,
        "outer Vec has one type argument",
    );
    let outer_args = c.ast.at_const(outer_id).as_data.type_path.args;
    let args = c.ast.list(outer_args);
    let inner_id = unsafe args[0];
    assert(
        c.ast.at_const(inner_id).kind == NodeKind::NODE_TYPE_PATH && c.ast.at_const(inner_id).as_data.type_path.args.len == 1,
        "inner Vec<i32> parsed from individual '>' tokens",
    );
}

// A type argument `W::<u8>::K` is the member path the braced `{W::<u8>::K}` spells, told from the type
// `W<u8>` by the `<` after its `::`; a turbofish there needs the constant's name after it.
@test
fn bare_instance_constant_argument() {
    let c = h::parse_ast("type A = F<W::<u8>::K, W<u8>>;\n");
    assert(c.errors == 0, "a bare instance constant argument parses");
    let tp = c.ast.at_const(item(&c.ast, 0).as_data.type_alias.ty).as_data.type_path;
    assert(tp.args.len == 2, "two arguments");
    let k = c.ast.at_const(unsafe c.ast.list(tp.args)[0]);
    assert(k.kind == NodeKind::NODE_MEMBER && unsafe k.as_data.member.path, "the constant is a member path");
    assert(
        c.ast.at_const(k.as_data.member.object).kind == NodeKind::NODE_GENERIC_SPECIALIZATION,
        "its qualifier is the written instance",
    );
    let w = c.ast.at_const(unsafe c.ast.list(tp.args)[1]);
    assert(
        w.kind == NodeKind::NODE_TYPE_PATH && c.ast.at_const(unsafe c.ast.list(tp.args)[1]).as_data.type_path.args.len == 1,
        "W<u8> stays a type",
    );
    h::expect_err_msg(
        "a turbofish needs the constant's name after it",
        "type A = F<W::<u8>>;\n",
        "expected '::' and a constant's name after the type arguments",
    );
}

@test
fn rebuilt_greater_operators() {
    let c = h::parse_ast(
        "fn f(a: i32, b: i32, c: i32) { let ge = a >= b; let shr = a >> b; a >>= b; let x = a > b >> c; let y = a >> b > c; a | b >>= c; }\n",
    );
    assert(c.errors == 0, "left-factored greater-than operators parse");
    let ge = h::nth_kind(&c.ast, NodeKind::NODE_BINARY, 0);
    let shr = h::nth_kind(&c.ast, NodeKind::NODE_BINARY, 1);
    let assign = h::nth_kind(&c.ast, NodeKind::NODE_ASSIGNMENT, 0);
    assert(unsafe c.ast.at_const(ge).as_data.binary.op == TokenType::GreaterThanEqual, "'>=' is rebuilt");
    assert(unsafe c.ast.at_const(shr).as_data.binary.op == TokenType::RightShift, "'>>' is rebuilt");
    assert(unsafe c.ast.at_const(assign).as_data.binary.op == TokenType::RightShiftEqual, "'>>=' is rebuilt");
    let gt_shift = h::nth_kind(&c.ast, NodeKind::NODE_BINARY, 3);
    let shift_gt = h::nth_kind(&c.ast, NodeKind::NODE_BINARY, 5);
    assert(
        unsafe c.ast.at_const(gt_shift).as_data.binary.op == TokenType::GreaterThan,
        "shift binds inside relational RHS",
    );
    assert(
        unsafe c.ast.at_const(shift_gt).as_data.binary.op == TokenType::GreaterThan,
        "shift binds inside relational LHS",
    );
    let compound = h::nth_kind(&c.ast, NodeKind::NODE_ASSIGNMENT, 1);
    let compound_left = c.ast.at_const(compound).as_data.binary.left;
    assert(
        unsafe c.ast.at_const(compound_left).as_data.binary.op == TokenType::Pipe,
        "binary expression folds before shift assignment",
    );
}

// The source offset of the first parse error in `src`, or u32 MAX when it parses.
fn first_error_at(src: str) u32 {
    let mut s = String::from_str(src);
    let mut lx = lex::Lexer::new(&mut s, "");
    lx.scan_tokens();
    let mut ps = par::Parser::new(lx.take_tokens(), &s, "");
    ps.build_ast();
    if !ps.has_errors() {
        return 0xFFFFFFFF;
    }
    return ps.errors.errors[0].start;
}

// Only adjacent '>' and '=' tokens glue: a space splits '>>', '>=' and '>>=' into separate tokens,
// and a range end stops before '>>=' as it stops before '='.
@test
fn spaced_greater_operators_do_not_glue() {
    assert(first_error_at("fn f(a: i32) bool { return a > > 2; }\n") == 31, "'> >' is not '>>'");
    assert(first_error_at("fn f(a: i32) bool { return a > = 3; }\n") == 31, "'> =' is not '>='");
    assert(first_error_at("fn f(mut d: i32) { d > > = 1; }\n") == 23, "'> > =' is not '>>='");
    assert(first_error_at("fn f(mut d: i32) { d >> = 1; }\n") == 24, "'>> =' is not '>>='");
    assert(first_error_at("fn f(mut d: i32) { d > >= 1; }\n") == 23, "'> >=' is not '>>='");
    assert(first_error_at("fn f(n: i32) { for i in 0..n >>= 1 { } }\n") == 29, "a range end stops before '>>='");
    assert(first_error_at("fn f(n: i32) { for i in 0..n = 1 { } }\n") == 29, "a range end stops before '='");
}

// The parser records which sugar markers a module holds: the loader pulls in their runtime modules
// from that set without a node scan.
@test
fn sugar_marks_name_each_marker_kind() {
    assert(h::parse_ast("fn f() { g(); }\n").ast.sugar_marks == 0, "no marker");
    let c = h::parse_ast("fn f(n: usize) { launch || {}; parallel for i in 0..n { } }\n");
    assert(c.errors == 0 && c.ast.sugar_marks == (SUGAR_LAUNCH | SUGAR_PARFOR), "launch and parallel for");
    let d = h::parse_ast("fn f() { select { v = rx.recv() => {} } }\n");
    assert(d.errors == 0 && d.ast.sugar_marks == SUGAR_SELECT, "select");
}

// The condition-expression grammar excludes a bare struct initializer, while delimited child
// expressions use the full expression grammar.
@test
fn condition_expression_grammar() {
    {
        let c = h::parse_ast("struct Foo { x: i32, }\nfn f() { let p: Foo = Foo { x: 1, }; }\n");
        assert(c.errors == 0, "struct init value parses");
        let let_id = h::nth_kind(&c.ast, NodeKind::NODE_LET, 0);
        let val_id = c.ast.at_const(let_id).as_data.let_stmt.value;
        assert(c.ast.at_const(val_id).kind == NodeKind::NODE_STRUCT_INITIALIZER, "Foo {} is a struct initializer");
    }
    {
        let c = h::parse_ast("fn g() { if cond { } }\n");
        assert(c.errors == 0, "condition is not struct init parses");
        let iff_id = h::nth_kind(&c.ast, NodeKind::NODE_IF, 0);
        let cond_id = c.ast.at_const(iff_id).as_data.if_stmt.condition;
        let then_id = c.ast.at_const(iff_id).as_data.if_stmt.then_branch;
        assert(c.ast.at_const(cond_id).kind == NodeKind::NODE_IDENTIFIER, "`if cond {}` keeps cond as the value");
        assert(c.ast.at_const(then_id).kind == NodeKind::NODE_BLOCK, "the `{}` is the then-branch");
    }
    assert(
        !h::parse_has_error(
            "struct Foo { x: i32 }\nfn pred(x: Foo) bool { return true; }\nfn g() { if pred(Foo { x: 1 }) { } }\n",
        ),
        "a delimited call argument in a condition accepts a struct initializer",
    );
    assert(
        !h::parse_has_error("struct Foo { x: i32 }\nfn g() { if (Foo { x: 1 }) { } }\n"),
        "a parenthesized condition accepts a struct initializer",
    );
    assert(
        !h::parse_has_error(
            "struct Foo { x: i32 }\nfn values(x: Foo) [Foo; 1] { return [x]; }\nfn g() { for x in values(Foo { x: 1 }) { } }\n",
        ),
        "a delimited call argument in a for iterable accepts a struct initializer",
    );
    // A turbofish or path struct literal takes postfix operators like a plain one.
    {
        let c = h::parse_ast(
            "struct G<T> { v: T }\nfn f() i32 { let a = G::<i32> { v: 4 }.v; let b = m::G { v: [1] }.v[0]; return G::<i32> { v: a }.get(b); }\n",
        );
        assert(c.errors == 0, "postfix operators after a turbofish struct literal parse");
        let let_id = h::nth_kind(&c.ast, NodeKind::NODE_LET, 0);
        let val_id = c.ast.at_const(let_id).as_data.let_stmt.value;
        assert(c.ast.at_const(val_id).kind == NodeKind::NODE_MEMBER, "`G::<i32> { .. }.v` is a member access");
        let obj_id = c.ast.at_const(val_id).as_data.member.object;
        assert(c.ast.at_const(obj_id).kind == NodeKind::NODE_STRUCT_INITIALIZER, "its object is the struct literal");
        let let2 = h::nth_kind(&c.ast, NodeKind::NODE_LET, 1);
        let idx_id = c.ast.at_const(let2).as_data.let_stmt.value;
        assert(c.ast.at_const(idx_id).kind == NodeKind::NODE_INDEX, "`m::G { .. }.v[0]` is an index");
    }
    h::expect_err_msg(
        "a turbofish struct literal is not a condition's value",
        "struct G<T> { v: T }\nfn g() { if G::<i32> { v: 1 }.v == 1 { } }\n",
        "expected ';'",
    );
}

@test
fn soft_keyword_names() {
    let c = h::parse_ast(
        "struct static { va_arg: i32 }\nfn static_assert() {}\nfn f(static_assert: i32) i32 { let va_arg = static_assert; return va_arg; }\n",
    );
    assert(c.errors == 0, "soft keywords remain valid in unambiguous name positions");
    assert(item(&c.ast, 0).kind == NodeKind::NODE_STRUCT, "soft-keyword struct name parses");
    assert(item(&c.ast, 1).kind == NodeKind::NODE_FUNCTION, "soft-keyword function name parses");
}

@test
fn closures() {
    // Compact `|x: i32| expr` -> a NODE_CLOSURE with an expression body; the `|` is not bitwise-or.
    {
        let c = h::parse_ast("fn f() i32 { let g = |x: i32| x + 1; return g(0); }\n");
        assert(c.errors == 0, "compact closure parses");
        let let_id = h::nth_kind(&c.ast, NodeKind::NODE_LET, 0);
        let clo_id = c.ast.at_const(let_id).as_data.let_stmt.value;
        assert(c.ast.at_const(clo_id).kind == NodeKind::NODE_CLOSURE, "`|x| e` parses to a closure");
        assert(unsafe c.ast.ext(clo_id).closure.expr_body, "compact closure has an expression body");
        assert(c.ast.ext(clo_id).closure.params.len == 1, "the closure has one parameter");
    }
    // Anonymous `fn(..) Ret { .. }` -> a NODE_CLOSURE with a block body and an explicit return type.
    {
        let c = h::parse_ast("fn f() i32 { let h = fn(x: i32) i32 { return x * 2; }; return h(0); }\n");
        assert(c.errors == 0, "anonymous fn parses");
        let let_id = h::nth_kind(&c.ast, NodeKind::NODE_LET, 0);
        let clo_id = c.ast.at_const(let_id).as_data.let_stmt.value;
        assert(c.ast.at_const(clo_id).kind == NodeKind::NODE_CLOSURE, "`fn(..) .. {}` parses to a closure");
        assert(!unsafe c.ast.ext(clo_id).closure.expr_body, "anonymous fn has a block body");
        assert(c.ast.ext(clo_id).closure.returns.len == 1, "anonymous fn keeps its explicit return type");
    }
    // Infix `|` is still bitwise-or, not a closure.
    {
        let c = h::parse_ast("fn f() i32 { return 1 | 2; }\n");
        assert(c.errors == 0, "bitwise or parses");
        assert(h::nth_kind(&c.ast, NodeKind::NODE_CLOSURE, 0) == NODE_NONE, "`a | b` is not a closure");
        assert(h::nth_kind(&c.ast, NodeKind::NODE_BINARY, 0) != NODE_NONE, "`a | b` is a binary expression");
    }
    // `F: fn(i32) i32`; a callable bound is a NODE_FUNCTION_TYPE in the generic param's bound list.
    {
        let c = h::parse_ast("fn apply<F: fn(i32) i32 + Eq>(x: i32, f: F) i32 { return f(x); }\n");
        assert(c.errors == 0, "fn-type bound parses");
        let gp_id = h::nth_kind(&c.ast, NodeKind::NODE_GENERIC_PARAM, 0);
        let bounds = c.ast.ext(gp_id).generic_param.bounds;
        assert(bounds.len == 2, "both bounds collected");
        let bids = c.ast.list(bounds);
        let b0 = unsafe bids[0];
        let b1 = unsafe bids[1];
        assert(c.ast.at_const(b0).kind == NodeKind::NODE_FUNCTION_TYPE, "`fn(..) ..` parses as a bound");
        assert(c.ast.at_const(b0).as_data.function_type.params.len == 1, "the bound keeps its signature");
        assert(c.ast.at_const(b1).kind == NodeKind::NODE_TYPE_PATH, "an interface bound still follows `+`");
    }
    // The same form parses in a where clause.
    {
        let c = h::parse_ast("fn apply<F>(x: i32, f: F) i32 where F: fn(i32) i32 { return f(x); }\n");
        assert(c.errors == 0, "fn-type bound in where parses");
        let wp_id = h::nth_kind(&c.ast, NodeKind::NODE_WHERE_PREDICATE, 0);
        let wbounds = c.ast.at_const(wp_id).as_data.where_predicate.bounds;
        let wbids = c.ast.list(wbounds);
        let wb0 = unsafe wbids[0];
        assert(
            wbounds.len == 1 && c.ast.at_const(wb0).kind == NodeKind::NODE_FUNCTION_TYPE,
            "`where F: fn(..) ..` parses",
        );
        assert(!unsafe c.ast.at_const(wb0).as_data.function_type.is_move, "a plain fn bound is not `move`");
    }
    // `fn move(..) ..`: the ownership-marked bound.
    {
        let c = h::parse_ast("fn run<F: fn move(i32) i32>(x: i32, f: F) i32 { return f(x); }\n");
        assert(c.errors == 0, "fn move bound parses");
        let gp_id = h::nth_kind(&c.ast, NodeKind::NODE_GENERIC_PARAM, 0);
        let gbounds = c.ast.ext(gp_id).generic_param.bounds;
        let gbids = c.ast.list(gbounds);
        let gb0 = unsafe gbids[0];
        assert(
            gbounds.len == 1 && c.ast.at_const(gb0).kind == NodeKind::NODE_FUNCTION_TYPE && unsafe c.ast.at_const(gb0).as_data.function_type.is_move,
            "`fn move(..) ..` parses with the move flag",
        );
    }
    // `&dyn I` / `&mut dyn I` fold into ONE NODE_DYN_TYPE; the qualifier carries the flavor.
    {
        let c = h::parse_ast("fn f(a: &dyn Shape, b: &mut dyn Shape, c: Box<dyn Shape>) {}\n");
        assert(c.errors == 0, "dyn types parses");
        let d0 = h::nth_kind(&c.ast, NodeKind::NODE_DYN_TYPE, 0);
        let d1 = h::nth_kind(&c.ast, NodeKind::NODE_DYN_TYPE, 1);
        let d2 = h::nth_kind(&c.ast, NodeKind::NODE_DYN_TYPE, 2);
        assert(
            d0 != NODE_NONE && unsafe c.ast.at_const(d0).as_data.indirect_type.qualifier == TypeQualifier::TYPE_QUAL_CONST,
            "`&dyn I` is one DYN_TYPE node (const flavor)",
        );
        assert(
            d1 != NODE_NONE && unsafe c.ast.at_const(d1).as_data.indirect_type.qualifier == TypeQualifier::TYPE_QUAL_MUT,
            "`&mut dyn I` carries the mut flavor",
        );
        assert(
            d2 != NODE_NONE && unsafe c.ast.at_const(d2).as_data.indirect_type.qualifier == TypeQualifier::TYPE_QUAL_NONE,
            "`Box<dyn I>`'s argument parses with the owned flavor",
        );
        assert(h::nth_kind(&c.ast, NodeKind::NODE_REFERENCE_TYPE, 0) == NODE_NONE, "no reference node wraps a dyn type");
    }
    // `&dyn fn(i32) i32`: a `dyn` over a function type (the anonymous one-method interface).
    {
        let c = h::parse_ast("fn f(cb: &dyn fn(i32) i32) i32 { return cb(1); }\n");
        assert(c.errors == 0, "dyn fn type parses");
        let d0 = h::nth_kind(&c.ast, NodeKind::NODE_DYN_TYPE, 0);
        let inner_ty = c.ast.at_const(d0).as_data.indirect_type.ty;
        assert(
            d0 != NODE_NONE && c.ast.at_const(inner_ty).kind == NodeKind::NODE_FUNCTION_TYPE,
            "`&dyn fn(..) ..` parses as DYN_TYPE over FUNCTION_TYPE",
        );
    }
}

@test
fn error_recovery() {
    // Two malformed lets produce multiple errors (>= 2), proving resync.
    let c = h::parse_ast("fn f() { let x: i32 = ; let y: i32 = ; }\n");
    assert(c.errors >= 2, "two malformed lets produce multiple errors, proving resync");
}

@test
fn bare_conditions_and_ranges() {
    let src = "fn f() {\n  if x { }\n  while y { }\n  for i in 0..10 { }\n  for i in 1..=5 { }\n  for i in ..4 { }\n  for i in 6.. { }\n}\n";
    let c = h::parse_ast(src);
    assert(c.errors == 0, "bare conditions and ranges parses");
    let body_id = item_ext(&c.ast, 0).function.body;
    let bstmts = c.ast.at_const(body_id).as_data.block.statements;
    let stmts = c.ast.list(bstmts);
    assert(bstmts.len == 6, "bare conditions: expected 6 statements");
    let s0 = unsafe stmts[0];
    let s1 = unsafe stmts[1];
    assert(c.ast.at_const(s0).kind == NodeKind::NODE_IF, "bare 'if' parses to NODE_IF");
    assert(c.ast.at_const(s1).kind == NodeKind::NODE_WHILE, "bare 'while' parses to NODE_WHILE");

    let s2 = unsafe stmts[2];
    let it2 = c.ast.ext(s2).for_stmt.iterable;
    assert(c.ast.at_const(it2).kind == NodeKind::NODE_RANGE, "0..10 iterable is NODE_RANGE");
    assert(
        c.ast.at_const(it2).as_data.pattern_range.start != NODE_NONE && c.ast.at_const(it2).as_data.pattern_range.end != NODE_NONE && !unsafe c.ast.at_const(
            it2,
        ).as_data.pattern_range.inclusive,
        "0..10 is an exclusive range with both bounds",
    );
    let s3 = unsafe stmts[3];
    let it3 = c.ast.ext(s3).for_stmt.iterable;
    assert(unsafe c.ast.at_const(it3).as_data.pattern_range.inclusive, "1..=5 is inclusive");
    let s4 = unsafe stmts[4];
    let it4 = c.ast.ext(s4).for_stmt.iterable;
    assert(
        c.ast.at_const(it4).as_data.pattern_range.start == NODE_NONE && c.ast.at_const(it4).as_data.pattern_range.end != NODE_NONE,
        "..4 has no start",
    );
    let s5 = unsafe stmts[5];
    let it5 = c.ast.ext(s5).for_stmt.iterable;
    assert(
        c.ast.at_const(it5).as_data.pattern_range.start != NODE_NONE && c.ast.at_const(it5).as_data.pattern_range.end == NODE_NONE,
        "6.. has no end",
    );

    h::expect_err_msg(
        "bare '..' range is rejected",
        "fn f() { for i in .. { } }\n",
        "a range needs a start and/or an end",
    );
    h::expect_err_msg(
        "inclusive range without an end is rejected",
        "fn f() { for i in 0..= { } }\n",
        "an inclusive range '..=' needs an end",
    );
}

// The postfix `?` early-return operator parses to a NODE_UNARY whose op is the `?` token.
@test
fn question_operator_parse() {
    let c = h::parse_ast("fn f() { let x = g()?; }\n");
    assert(c.errors == 0, "question operator parses");
    let body_id = item_ext(&c.ast, 0).function.body;
    let bstmts = c.ast.at_const(body_id).as_data.block.statements;
    let stmts = c.ast.list(bstmts);
    let let_id = unsafe stmts[0];
    let val_id = c.ast.at_const(let_id).as_data.let_stmt.value;
    assert(
        c.ast.at_const(val_id).kind == NodeKind::NODE_UNARY && unsafe c.ast.at_const(val_id).as_data.unary.op == TokenType::Question,
        "g()? parses to a NODE_UNARY with op '?'",
    );
    let operand_id = c.ast.at_const(val_id).as_data.unary.operand;
    assert(c.ast.at_const(operand_id).kind == NodeKind::NODE_CALL, "the `?` operand is the call g()");
}

// A `lo..hi` in expression position parses to a NODE_RANGE value, bounds + inclusive flag preserved.
@test
fn range_value_expression() {
    let src = "fn f() {\n  let a = 1..5;\n  let b = 0..=9;\n}\n";
    let c = h::parse_ast(src);
    assert(c.errors == 0, "range value expression parses");
    let body_id = item_ext(&c.ast, 0).function.body;
    let bstmts = c.ast.at_const(body_id).as_data.block.statements;
    let stmts = c.ast.list(bstmts);
    let s0 = unsafe stmts[0];
    let av_id = c.ast.at_const(s0).as_data.let_stmt.value;
    assert(c.ast.at_const(av_id).kind == NodeKind::NODE_RANGE, "let a = 1..5 -> NODE_RANGE value");
    assert(
        c.ast.at_const(av_id).as_data.pattern_range.start != NODE_NONE && c.ast.at_const(av_id).as_data.pattern_range.end != NODE_NONE && !unsafe c.ast.at_const(
            av_id,
        ).as_data.pattern_range.inclusive,
        "1..5 has both bounds, exclusive",
    );
    let s1 = unsafe stmts[1];
    let bv_id = c.ast.at_const(s1).as_data.let_stmt.value;
    assert(
        c.ast.at_const(bv_id).kind == NodeKind::NODE_RANGE && unsafe c.ast.at_const(bv_id).as_data.pattern_range.inclusive,
        "0..=9 is an inclusive NODE_RANGE value",
    );
}

@test
fn switch_pattern_ranges() {
    let src = "fn f(n: i32) i32 {\n  return switch n {\n    10..20 => 1,\n    20..=30 => 2,\n    ..5 => 3,\n    99.. => 4,\n    _ => 0,\n  };\n}\n";
    let c = h::parse_ast(src);
    assert(c.errors == 0, "switch pattern ranges parses");
    let body_id = item_ext(&c.ast, 0).function.body;
    let bstmts = c.ast.at_const(body_id).as_data.block.statements;
    let bs = c.ast.list(bstmts);
    let ret_id = unsafe bs[0];
    let rvals = c.ast.at_const(ret_id).as_data.return_stmt.values;
    let rv = c.ast.list(rvals);
    let sw_id = unsafe rv[0];
    assert(c.ast.at_const(sw_id).kind == NodeKind::NODE_MATCH, "switch parses to NODE_MATCH");
    let arms_list = c.ast.at_const(sw_id).as_data.match_expr.arms;
    assert(arms_list.len == 5, "switch: expected 5 arms");
    let arms = c.ast.list(arms_list);
    let a0 = unsafe arms[0];
    let p0 = c.ast.at_const(a0).as_data.match_arm.pattern;
    assert(
        c.ast.at_const(p0).kind == NodeKind::NODE_PATTERN_RANGE && !unsafe c.ast.at_const(p0).as_data.pattern_range.inclusive,
        "10..20 is an exclusive pattern range",
    );
    assert(
        c.ast.at_const(p0).as_data.pattern_range.start != NODE_NONE && c.ast.at_const(p0).as_data.pattern_range.end != NODE_NONE,
        "10..20 has both bounds",
    );
    let a1 = unsafe arms[1];
    let p1 = c.ast.at_const(a1).as_data.match_arm.pattern;
    assert(
        c.ast.at_const(p1).kind == NodeKind::NODE_PATTERN_RANGE && unsafe c.ast.at_const(p1).as_data.pattern_range.inclusive,
        "20..=30 is inclusive",
    );
    let a2 = unsafe arms[2];
    let p2 = c.ast.at_const(a2).as_data.match_arm.pattern;
    assert(
        c.ast.at_const(p2).as_data.pattern_range.start == NODE_NONE && c.ast.at_const(p2).as_data.pattern_range.end != NODE_NONE,
        "..5 has no start",
    );
    let a3 = unsafe arms[3];
    let p3 = c.ast.at_const(a3).as_data.match_arm.pattern;
    assert(
        c.ast.at_const(p3).as_data.pattern_range.start != NODE_NONE && c.ast.at_const(p3).as_data.pattern_range.end == NODE_NONE,
        "99.. has no end",
    );
    let a4 = unsafe arms[4];
    let p4 = c.ast.at_const(a4).as_data.match_arm.pattern;
    assert(c.ast.at_const(p4).kind == NodeKind::NODE_PATTERN_WILDCARD, "_ is a wildcard");

    h::expect_err_msg(
        "bare '..' pattern is rejected",
        "fn f(n: i32) i32 { return switch n { .. => 1, }; }\n",
        "a range needs a start and/or an end",
    );
    h::expect_err_msg(
        "inclusive pattern without an end is rejected",
        "fn f(n: i32) i32 { return switch n { 0..= => 1, }; }\n",
        "an inclusive range '..=' needs an end",
    );
}

// `pub` sets VIS_PUB on structs, functions, methods, and fields; its absence leaves them private.
@test
fn pub_modifiers() {
    let src = "pub struct S { pub x: i32, y: i32, }\nextend S { pub fn shown() {} fn hidden() {} }\npub fn f() {}\nfn g() {}\npub enum E { A, B }\nenum F { C }\npub const K: i32 = 1;\nconst L: i32 = 2;\npub type Ta = i32;\ntype Tb = i32;\n";
    let c = h::parse_ast(src);
    assert(c.errors == 0, "pub modifiers parses");
    assert(
        item(&c.ast, 0).kind == NodeKind::NODE_STRUCT && item_ext(&c.ast, 0).aggregate.vis == VIS_PUB,
        "pub struct is public",
    );
    let members = item_ext(&c.ast, 0).aggregate.members;
    let fields = c.ast.list(members);
    let f0 = unsafe fields[0];
    let f1 = unsafe fields[1];
    assert(c.ast.at_const(f0).as_data.field.vis == VIS_PUB, "pub field x is public");
    assert(c.ast.at_const(f1).as_data.field.vis == VIS_PRIVATE, "non-pub field y is private");
    let ext_items = item_ext(&c.ast, 1).extend_def.items;
    let methods = c.ast.list(ext_items);
    let m0 = unsafe methods[0];
    let m1 = unsafe methods[1];
    assert(c.ast.ext(m0).function.vis == VIS_PUB, "pub method is public");
    assert(c.ast.ext(m1).function.vis == VIS_PRIVATE, "non-pub method is private");
    assert(item_ext(&c.ast, 2).function.vis == VIS_PUB, "pub fn is public");
    assert(item_ext(&c.ast, 3).function.vis == VIS_PRIVATE, "non-pub fn is private");
    assert(
        item(&c.ast, 4).kind == NodeKind::NODE_ENUM && item_ext(&c.ast, 4).aggregate.vis == VIS_PUB,
        "pub enum is public",
    );
    assert(
        item(&c.ast, 5).kind == NodeKind::NODE_ENUM && item_ext(&c.ast, 5).aggregate.vis == VIS_PRIVATE,
        "non-pub enum is private",
    );
    assert(
        item(&c.ast, 6).kind == NodeKind::NODE_CONST && item(&c.ast, 6).as_data.const_def.vis == VIS_PUB,
        "pub const is public",
    );
    assert(
        item(&c.ast, 7).kind == NodeKind::NODE_CONST && item(&c.ast, 7).as_data.const_def.vis == VIS_PRIVATE,
        "non-pub const is private",
    );
    assert(
        item(&c.ast, 8).kind == NodeKind::NODE_TYPE_ALIAS && item(&c.ast, 8).as_data.type_alias.vis == VIS_PUB,
        "pub type is public",
    );
    assert(
        item(&c.ast, 9).kind == NodeKind::NODE_TYPE_ALIAS && item(&c.ast, 9).as_data.type_alias.vis == VIS_PRIVATE,
        "non-pub type is private",
    );
    h::expect_err_msg("pub before a non-item is rejected", "pub let x: i32 = 1;\n", "'pub' may only be applied to");
}

// `pub(module)` and `pub(package)` set their levels.
@test
fn visibility_levels() {
    let src = "pub(module) struct S { pub(module) a: i32, pub(package) b: i32 }\npub(package) fn f() {}\npub(module) const K: i32 = 1;\npub(package) type T = i32;\npub(module) interface I {}\n";
    let c = h::parse_ast(src);
    assert(c.errors == 0, "visibility levels parse");
    assert(item_ext(&c.ast, 0).aggregate.vis == VIS_MODULE, "pub(module) struct");
    let fields = c.ast.list(item_ext(&c.ast, 0).aggregate.members);
    assert(c.ast.at_const(unsafe fields[0]).as_data.field.vis == VIS_MODULE, "pub(module) field");
    assert(c.ast.at_const(unsafe fields[1]).as_data.field.vis == VIS_PACKAGE, "pub(package) field");
    assert(item_ext(&c.ast, 1).function.vis == VIS_PACKAGE, "pub(package) fn");
    assert(item(&c.ast, 2).as_data.const_def.vis == VIS_MODULE, "pub(module) const");
    assert(item(&c.ast, 3).as_data.type_alias.vis == VIS_PACKAGE, "pub(package) type");
    assert(item_ext(&c.ast, 4).interface_def.vis == VIS_MODULE, "pub(module) interface");
    // A tuple type after `pub` is no modifier.
    let t = h::parse_ast("struct W { pub x: (i32, i32) }\n");
    assert(t.errors == 0, "a tuple field type parses");
}

// An untagged `union` parses like a struct (NODE_STRUCT) but is flagged is_union.
// (named `unions`, not `union`, since `union` is a reserved keyword.)
@test
fn unions() {
    {
        let c = h::parse_ast("pub union Bits { pub i: u32, bytes: [u8; 4], }\n");
        assert(c.errors == 0, "union decl parses");
        assert(item(&c.ast, 0).kind == NodeKind::NODE_STRUCT, "union parses as a NODE_STRUCT");
        assert(unsafe item_ext(&c.ast, 0).aggregate.is_union, "union is flagged is_union");
        assert(item_ext(&c.ast, 0).aggregate.vis == VIS_PUB, "pub union is public");
        let members = item_ext(&c.ast, 0).aggregate.members;
        let fields = c.ast.list(members);
        let f0 = unsafe fields[0];
        let f1 = unsafe fields[1];
        assert(c.ast.at_const(f0).as_data.field.vis == VIS_PUB, "pub union field is public");
        assert(c.ast.at_const(f1).as_data.field.vis == VIS_PRIVATE, "non-pub union field is private");
    }
    // A plain struct is not flagged is_union.
    {
        let c = h::parse_ast("struct S { x: i32, }\n");
        assert(c.errors == 0, "struct not union parses");
        assert(!unsafe item_ext(&c.ast, 0).aggregate.is_union, "a struct is not is_union");
    }
}

// Attributes parse into the Ast's attribute table; malformed ones are rejected.
@test
fn attributes() {
    let c = h::parse_ast("@packed\nstruct H { x: u32, }\n@noreturn\n@export(\"sym\")\nfn die() {}\n");
    assert(c.errors == 0, "attributes parses");
    assert(c.ast.attrs.len() == 3, "three attributes recorded");
    assert(item(&c.ast, 0).kind == NodeKind::NODE_STRUCT, "attributed struct parses");
    assert(item(&c.ast, 1).kind == NodeKind::NODE_FUNCTION, "attributed fn parses");
    h::expect_err_msg("unknown attribute rejected", "@frobnicate\nfn m() {}\n", "unknown attribute '@frobnicate'");
    h::expect_err_msg("unknown namespace rejected", "@rust.inline\nfn m() {}\n", "unknown attribute '@rust.inline'");
    h::expect_err_msg(
        "align without an argument rejected",
        "@align\nstruct S { x: i32 }\n",
        "attribute '@align' requires an argument",
    );
    h::expect_err_msg(
        "a namespace is no attribute",
        "@gnu.attribute(\"hot\")\nfn m() {}\n",
        "unknown attribute '@gnu.attribute'",
    );
    h::expect_err_msg(
        "no-arg attribute given an argument rejected",
        "@inline(3)\nfn m() {}\n",
        "attribute '@inline' takes no arguments",
    );
    {
        let recovered = h::parse_ast("@unknown(foo(bar))\nfn m() {}\n");
        assert(recovered.errors != 0, "unknown generic attribute rejected");
        assert(
            recovered.ast.at_const(recovered.ast.root).as_data.program.items.len == 1,
            "balanced unknown attribute arguments do not consume the following item",
        );
    }
}

// Each C-facing attribute has a one-part spelling
@test
fn one_part_c_attributes() {
    let src = "@packed\n@align(8)\nstruct H { x: u32, }\n@inline\n@always_inline\n@noinline\n@cold\n@noreturn\n@used\n@unused\n@export(\"sym\")\nfn f() {}\n@link(\"m\")\nextern \"C\" {\n    @import(\"abs\")\n    fn a(x: i32) i32;\n    @reads(p, n)\n    @writes(q, n)\n    fn g(p: *const u8, q: *mut u8, n: usize);\n    @lane_access\n    fn l(p: *const u8);\n    @value(16, 16)\n    pub type R;\n}\n";
    let a = h::parse_ast(src);
    assert(a.errors == 0, "the one-part spellings parse");
    assert_eq(a.ast.attrs.len(), 16usize);
    let mut names = Vector::<String>::new();
    par::known_attributes(&mut names);
    for i in 0..names.len() {
        let n = names[i].as_str();
        if n.find_byte(b'.') >= 0 || n.find_byte(b'(') >= 0 {
            continue;
        }
        let old = format("@c.{}\nfn f() {{}}\n", n);
        let want = format("unknown attribute '@c.{}'", n);
        h::expect_err_msg("a '@c.' spelling is an unknown attribute", &old, &want);
    }
    h::expect_err_msg("'@source' is no attribute", "@source(\"x.c\")\nextern \"C\" {}\n", "unknown attribute '@source'");
    h::expect_err_msg(
        "'@c.source' is no attribute",
        "@c.source(\"x.c\")\nextern \"C\" {}\n",
        "unknown attribute '@c.source'",
    );
    h::expect_err_msg(
        "a flag attribute given an argument is rejected",
        "@inline(3)\nfn m() {}\n",
        "attribute '@inline' takes no arguments",
    );
    h::expect_err_msg(
        "'@export' without its symbol is rejected",
        "@export\nfn m() {}\n",
        "attribute '@export' requires an argument",
    );
}

// `@test` takes a list of `should_panic` and `timeout = N` in any order, each at most once, N at least 1:
// the record holds the should_panic bit and the timeout above it.
@test
fn test_attribute_list() {
    let c = h::parse_ast(
        "@test(timeout = 7, should_panic)\nfn a() {}\n@test(timeout = 0x10)\nfn b() {}\n@test\nfn c() {}\n",
    );
    assert(c.errors == 0, "the list forms parse");
    assert_eq(c.ast.attrs.len(), 3);
    assert_eq(c.ast.attrs[0].arg, TEST_SHOULD_PANIC | 7u32 << TEST_TIMEOUT_SHIFT);
    assert_eq(c.ast.attrs[1].arg, 16u32 << TEST_TIMEOUT_SHIFT);
    assert_eq(c.ast.attrs[2].arg, 0);
    let test_err = "attribute '@test' accepts 'should_panic' and 'timeout = N' (N seconds, at least 1), each at most once";
    for bad in [
        "timeout",
        "timeout = 0",
        "timeout = 3, timeout = 4",
        "should_panic, should_panic",
        "timeout = 3,",
        "should_panic timeout = 2",
        "slow",
    ] {
        let mut src = String::from_str("@test(");
        src.push_str(bad);
        src.push_str(")\nfn t() {}\n");
        h::expect_err_msg(bad, &src, test_err);
    }
}

// `@align` takes a constant expression besides an integer literal: the record keeps the
// expression's module-arena node and the text between the parentheses; a lone integer literal keeps
// the literal form and adds no node. The record stays 20 bytes.
@test
fn attribute_constant_expression() {
    let src = "const N: u32 = 8;\n@align(N * 2)\nstruct A { x: u8 }\n@align(16)\nstruct B { x: u8 }\n";
    let c = h::parse_ast(src);
    assert(c.errors == 0, "constant-expression attribute parses");
    assert_eq(c.ast.attrs.len(), 2);
    assert(c.ast.attrs[0].expr, "an expression argument is the expression form");
    let e = c.ast.attrs[0].arg;
    assert(!Ast::in_body(e), "the argument is module syntax");
    assert(c.ast.at_const(e).kind == NodeKind::NODE_BINARY, "the argument is the expression node");
    let sp = c.ast.attrs[0].str_span;
    assert(src.slice(sp.start as usize, sp.end as usize) == "N * 2", "the record spans the argument text");
    assert(!c.ast.attrs[1].expr, "a lone integer literal keeps the literal form");
    assert_eq(c.ast.attrs[1].arg, 16);
    // A size guard: one Attr record per attribute of every module; a growth must be deliberate.
    assert_eq(sizeof(Attr), 20);
    h::expect_err_msg(
        "a token after the argument rejected",
        "@align(8 9)\nstruct A { x: u8 }\n",
        "expected ')' after the attribute argument",
    );
    let lit = h::parse_ast("@align(8 + 8)\nstruct A { x: u8 }\n@align(8 as u32)\nstruct B { x: u8 }\n");
    assert(lit.errors == 0, "a literal-headed expression parses");
    assert(lit.ast.at_const(lit.ast.attrs[0].arg).kind == NodeKind::NODE_BINARY, "literal head, binary tail");
    assert(lit.ast.at_const(lit.ast.attrs[1].arg).kind == NodeKind::NODE_CAST, "literal head, cast tail");
}

// A constant-expression argument resolves, checks against the attribute's type and folds like a
// constant initializer; each failure is an error at the argument. Its value is validated like the
// literal form: a power of two from 1 to 4096.
@test
fn attribute_constant_expression_errors() {
    h::expect_err_msg(
        "misspelled name",
        "const WIDTH: u32 = 8;\n@align(WIDHT)\nstruct S { pub x: i32 }\nfn main() i32 { return 0; }\n",
        "cannot find value 'WIDHT'",
    );
    h::expect_err_msg(
        "non-constant argument",
        "static mut G: u32 = 8;\n@align(unsafe G)\nstruct S { pub x: i32 }\nfn main() i32 { return 0; }\n",
        "attribute argument cannot be evaluated at compile time",
    );
    h::expect_err_msg(
        "trapping argument",
        "const Z: u32 = 0;\n@align(8 / Z)\nstruct S { pub x: i32 }\nfn main() i32 { return 0; }\n",
        "attribute argument cannot be evaluated at compile time: division by zero",
    );
    h::expect_err_msg(
        "argument of its own declaration's layout",
        "@align(sizeof(S) as u32)\nstruct S { pub x: i32 }\nfn main() i32 { return 0; }\n",
        "attribute argument cannot be evaluated at compile time",
    );
    h::expect_err_msg(
        "wrong-typed argument",
        "const W: usize = 8;\n@align(W)\nstruct S { pub x: i32 }\nfn main() i32 { return 0; }\n",
        "mismatched types: expected 'u32', found 'usize'",
    );
    h::expect_err_msg(
        "evaluated alignment not a power of two",
        "const W: u32 = 24;\n@align(W)\nstruct S { pub x: i32 }\nfn main() i32 { return 0; }\n",
        "'@align' needs a power of two from 1 to 4096, found 24",
    );
    h::expect_err_msg(
        "literal alignment not a power of two",
        "@align(3)\nstruct S { pub x: i32 }\nfn main() i32 { return 0; }\n",
        "'@align' needs a power of two from 1 to 4096, found 3",
    );
    h::expect_err_msg(
        "zero alignment",
        "@align(0)\nstruct S { pub x: i32 }\nfn main() i32 { return 0; }\n",
        "'@align' needs a power of two from 1 to 4096, found 0",
    );
    h::expect_err_msg(
        "alignment past the limit",
        "@align(8192)\nstruct S { pub x: i32 }\nfn main() i32 { return 0; }\n",
        "'@align' needs a power of two from 1 to 4096, found 8192",
    );
    // The layout reads the value: a declaration checked earlier folds `sizeof` of the aligned one.
    h::expect_ok(
        "layout through the evaluated value",
        "struct T { pub a: [u8; sizeof(S)] }\n@align(Q)\nstruct S { pub x: i32 }\nconst Q: u32 = 16;\nstatic_assert(sizeof(T) == 16);\nstatic_assert(alignof(S) == 16);\nfn main() i32 { return 0; }\n",
    );
}

// `@align` applies where it changes a layout or a C object: a struct or a union (a header type
// too, whose layout Super-C computes) and a `static mut` defined in Super-C. `@packed` applies to a
// struct or a union. On any other owner each is an error, never ignored.
@test
fn layout_attribute_owners() {
    let msg = "'@align' may only be applied to a struct, a union, or a 'static mut' outside an 'extern \"C\"' block";
    h::expect_err_msg(
        "align on a function",
        "@align(16)\nfn f() i32 { return 1; }\nfn main() i32 { return f(); }\n",
        msg,
    );
    h::expect_err_msg("align on a const", "@align(16)\nconst C: i32 = 3;\nfn main() i32 { return C; }\n", msg);
    h::expect_err_msg("align on an enum", "@align(16)\nenum E { A, B }\nfn main() i32 { return 0; }\n", msg);
    h::expect_err_msg("align on a type alias", "@align(16)\ntype T = i32;\nfn main() i32 { return 0; }\n", msg);
    h::expect_err_msg(
        "align on an extern static",
        "extern \"C\" {\n    @align(64)\n    static mut errno_x: i32;\n}\nfn main() i32 { return 0; }\n",
        msg,
    );
    h::expect_err_msg(
        "packed on a function",
        "@packed\nfn g() i32 { return 2; }\nfn main() i32 { return g(); }\n",
        "'@packed' may only be applied to a struct or a union",
    );
    h::expect_ok(
        "align and packed on header structs",
        "extern \"C\" \"lib.h\" {\n    @align(16)\n    struct a16 { pub v: i32 }\n    @packed\n    struct pk { pub t: u8, pub v: i32 }\n}\nstatic_assert(alignof(a16) == 16 && sizeof(pk) == 5);\nfn main() i32 { return 0; }\n",
    );
    h::expect_ok(
        "align on a union and a static",
        "@align(16)\nunion U { a: i32, b: f32 }\n@align(16)\nstatic mut S: i32 = 0;\nfn main() i32 { return alignof(U) as i32 - 16; }\n",
    );
}

// An attribute appears at most once on one declaration, whatever its arguments: two `@align` gave
// the layout service and the C emitter different answers. Several values go in one occurrence.
@test
fn duplicate_attributes() {
    h::expect_err_msg(
        "duplicate align",
        "@align(8)\n@align(32)\nstruct S { x: i32 }\nconst Z: usize = sizeof(S);\nfn main() i32 { return Z as i32; }\n",
        "duplicate attribute '@align'",
    );
    h::expect_err_msg(
        "duplicate packed",
        "@packed @packed\nstruct S { x: i32 }\nfn main() i32 { return 0; }\n",
        "duplicate attribute '@packed'",
    );
    h::expect_err_msg(
        "duplicate platform",
        "@platform(windows)\n@platform(!windows)\nfn f() {}\nfn main() i32 { return 0; }\n",
        "duplicate attribute '@platform'",
    );
    h::expect_err_msg(
        "duplicate derive",
        "@derive(Format)\n@derive(Hash)\nstruct S { pub x: i32 }\nfn main() i32 { return 0; }\n",
        "duplicate attribute '@derive'",
    );
    h::expect_err_msg("duplicate test", "@test\n@test(should_panic)\nfn t() {}\n", "duplicate attribute '@test'");
    h::expect_err_msg(
        "duplicate link",
        "@link(\"m\")\n@link(\"pthread\")\nextern \"C\" { fn sqrt(x: f64) f64; }\nfn main() i32 { return 0; }\n",
        "duplicate attribute '@link'",
    );
    h::expect_err_msg(
        "duplicate reflect on a field",
        "struct S {\n    @reflect(a)\n    @reflect(b)\n    pub x: i32,\n}\nfn main() i32 { return 0; }\n",
        "duplicate attribute '@reflect'",
    );
    h::expect_err_msg(
        "duplicate attribute on a method",
        "struct S {}\nextend S {\n    @cold @cold\n    fn f(self: &Self) {}\n}\nfn main() i32 { return 0; }\n",
        "duplicate attribute '@cold'",
    );
    h::expect_ok(
        "each attribute once",
        "@derive(Format, Eq, Hash)\n@reflect(a, b = 1)\n@platform(windows | macos | linux | wasm | ios | android)\n@align(16)\nstruct S { pub x: i32 }\n@cold\n@noinline\nfn f() {}\nfn main() i32 { f(); return sizeof(S) as i32 - 16; }\n",
    );
}

@test
fn reflect_attribute() {
    let c = h::parse_ast(
        "@reflect(entity, version = 3)\nstruct P {\n    @reflect(render, label = \"Speed\")\n    x: i32,\n    y: u8,\n}\n@reflect(kindtag = \"mode\")\nenum E {\n    @reflect(hidden)\n    A,\n    B,\n}\n",
    );
    assert(c.errors == 0, "@reflect parses at type, field, and variant positions");
    assert(c.ast.metas.len() == 6, "six entries recorded");
    assert(!h::parse_has_error("@reflect(x)\nfn m() {}\n"), "@reflect on a fn accepted (method reflection)");
    h::expect_err_msg(
        "@reflect on a non-declaration rejected",
        "@reflect(x)\nconst C: i32 = 1;\n",
        "'@reflect' applies to a struct, enum, field, variant, or function declaration",
    );
    h::expect_err_msg(
        "argument-less @reflect rejected",
        "@reflect\nstruct S { x: i32, }\n",
        "attribute '@reflect' requires entries",
    );
    h::expect_err_msg(
        "empty @reflect rejected",
        "@reflect()\nstruct S { x: i32, }\n",
        "attribute '@reflect' requires entries",
    );
    h::expect_err_msg(
        "a float value rejected",
        "@reflect(k = 1.5)\nstruct S { x: i32, }\n",
        "a '@reflect' value is an integer, a string, 'true', or 'false'",
    );
    h::expect_err_msg(
        "non-reflect attributes rejected at field position",
        "struct S {\n    @packed\n    x: i32,\n}\n",
        "only '@reflect', '@ordered', '@owned', '@counter' and '@counter_lock' apply to a field declaration",
    );
}

@test
fn derive_attribute() {
    let c = h::parse_ast("@derive(Format, Hash)\nstruct P { x: i32, }\n");
    assert(c.errors == 0, "@derive parses");
    assert(c.ast.at_const(c.ast.root).as_data.program.items.len == 3, "two extends synthesized before the struct");
    assert(item(&c.ast, 0).kind == NodeKind::NODE_EXTEND, "first synthesized extend");
    assert(item(&c.ast, 1).kind == NodeKind::NODE_EXTEND, "second synthesized extend");
    assert(item(&c.ast, 2).kind == NodeKind::NODE_STRUCT, "declaration follows its conformances");
    assert(item_ext(&c.ast, 0).extend_def.items.len == 0, "synthesized conformance is empty");
    {
        let g = h::parse_ast("@derive(Pretty)\nstruct Pair<A: Format, B> { a: A, b: B, }\n");
        assert(g.errors == 0, "@derive on a generic struct parses");
        assert(item_ext(&g.ast, 0).extend_def.generics.len == 2, "extend inherits both type parameters");
    }
    h::expect_err_msg(
        "@derive on a fn rejected",
        "@derive(Format)\nfn m() {}\n",
        "'@derive' may only be applied to a struct, union, or enum declaration",
    );
    h::expect_err_msg(
        "empty @derive list rejected",
        "@derive()\nstruct S { x: i32, }\n",
        "attribute '@derive' requires an interface list",
    );
    h::expect_err_msg(
        "argument-less @derive rejected",
        "@derive\nstruct S { x: i32, }\n",
        "attribute '@derive' requires an interface list",
    );
    h::expect_err_msg(
        "@derive inside an extend rejected",
        "extend i32 { @derive(Format)\npub fn f(self: &i32) i32 { return *self; } }\n",
        "'@derive' may only be applied to a struct, union, or enum declaration",
    );
}

// Regressions for parser bugs from the cross-stage hunt.
@test
fn bug_regressions() {
    // P1: a comparison after a cast must parse as `(a as i32) < b`, not be eaten as generic type args.
    assert(!h::parse_has_error("fn f(a: i32, b: i32) bool { return a as i32 < b; }\n"), "`a as i32 < b` should parse");
    // P2: deeply nested blocks must hit the depth guard and diagnose, not overflow the stack.
    {
        let mut s = String::new();
        s.push_str("fn main() i32 {");
        let mut i = 0;
        while i < 700 {
            s.push_str("{");
            i = i + 1;
        }
        s.push_str(" return 0; ");
        i = 0;
        while i < 700 {
            s.push_str("}");
            i = i + 1;
        }
        s.push_str("}");
        h::expect_err_msg("deeply nested blocks should diagnose, not crash", &s, "nested too deeply");
    }
    // P3: an expression statement exactly at the depth cap consumed no token; the block loop must still
    // make progress instead of spinning on the same token.
    {
        let mut s = String::new();
        s.push_str("fn main() i32 {");
        for _ in 0..255 {
            s.push_str("{");
        }
        s.push_str(" x; ");
        for _ in 0..255 {
            s.push_str("}");
        }
        s.push_str(" return 0; }");
        h::expect_err_msg("an expression at the depth cap should diagnose, not hang", &s, "nested too deeply");
    }
    // P4: `@bench()` at end of input reads no argument past the token stream.
    h::expect_err_msg(
        "empty @bench arguments rejected",
        "@bench()",
        "attribute '@bench' accepts only '(log_results = true)' or '(log_results = false)'",
    );
    // The benchmark runner calls a `@bench` function by module path, which a method has not.
    h::expect_err_msg(
        "@bench on a method rejected",
        "struct S {}\nextend S {\n    @bench\n    pub fn m() {}\n}\n",
        "'@bench' may only be applied to a top-level function",
    );
    h::expect_err_msg(
        "@bench on a const method rejected",
        "struct S {}\nextend S {\n    @bench\n    pub const fn m() {}\n}\n",
        "'@bench' may only be applied to a top-level function",
    );
    h::expect_err_msg(
        "@bench on an unsafe fn rejected",
        "@bench\npub unsafe fn f() {}\n",
        "'@bench' may not be applied to an 'unsafe fn'",
    );
    assert(!h::parse_has_error("@bench\npub fn f() {}\n"), "@bench on a top-level function accepted");
    // P5: a struct-literal path deeper than 16 segments keeps every segment.
    {
        let c = h::parse_ast("fn f() { let x = a::b::c::d::e::f::g::h::i::j::k::l::m::n::o::p::q::T { }; }\n");
        assert(c.errors == 0, "deep struct-literal path parses");
        let mut parts: u32 = 0;
        for n in 0..c.ast.nnodes() {
            let nd = c.ast.at_const(c.ast.nth_id(n));
            if nd.kind == NodeKind::NODE_TYPE_PATH && c.ast.at_const(c.ast.nth_id(n)).as_data.type_path.parts.len > parts {
                parts = c.ast.at_const(c.ast.nth_id(n)).as_data.type_path.parts.len;
            }
        }
        assert_eq(parts, 18);
    }
    // P6: attribute integers use the lexer's literal rules (a leading 0 is decimal), and every
    // attribute after the reserve hint is kept.
    {
        let c = h::parse_ast(
            "@align(016)\nstruct A { x: u8 }\n@align(0o10)\nstruct B { x: u8 }\n@align(0b1_0000)\nstruct D { x: u8 }\n",
        );
        assert(c.errors == 0, "attribute integers parse");
        assert_eq(c.ast.attrs.len(), 3);
        assert_eq(c.ast.attrs[0].arg, 16);
        assert_eq(c.ast.attrs[1].arg, 8);
        assert_eq(c.ast.attrs[2].arg, 16);
        h::expect_err_msg(
            "u32 overflow rejected",
            "@align(0x1_0000_0000)\nstruct A { x: u8 }\n",
            "integer argument does not fit in u32",
        );
    }
    {
        // More attributes than the first reservation (16), each once: every one is kept.
        let c = h::parse_ast(
            "@inline @always_inline @noinline @cold @noreturn @used @unused\n@export(\"x\") @import(\"y\") @unsafe(link_section = \"s\") @platform(linux) @arch(x86_64) @fmt.skip @blocking\n@test @test_init @test_free @bench\nfn f() {}\n",
        );
        assert_eq(c.ast.attrs.len(), 18);
    }
}

// Pathological FLAT expressions are diagnosed, not stack-overflowed: a left-deep binary chain and a
// right-recursive `=` chain, both capped like parenthesized nesting.
@test
fn pathological_depth() {
    {
        let mut s = String::new();
        s.push_str("fn f() i32 { return 1");
        let mut i = 0;
        while i < 8000 {
            s.push_str(" + 1");
            i = i + 1;
        }
        s.push_str("; }\n");
        h::expect_err_msg("over-long binary chain is rejected", &s, "expression nested too deeply");
    }
    {
        let mut s = String::new();
        s.push_str("fn f() { let mut a: i32 = 0; ");
        let mut i = 0;
        while i < 1000 {
            s.push_str("a = ");
            i = i + 1;
        }
        s.push_str("1; }\n");
        h::expect_err_msg("over-deep assignment chain is rejected", &s, "expression nested too deeply");
    }
}

// Lifetime syntax (`'a`). The lexer already emits `'name` as a Label (loop labels share the surface
// form), so every slot below is a single-token `check(Label)` decision: the grammar stays LL(1).
// Lifetime params are parsed into a SEPARATE `lifetimes` list so `generics` stays mono-relevant only
// (lifetimes are erased before monomorphization).
@test
fn lifetimes() {
    let src = "struct Ref<'a> { pub p: &'a i32 }\nfn borrow<'a>(x: &'a i32) &'a i32 { return x; }\nfn two<'a, 'b: 'a, T>(x: &'a T, y: &'b mut T) &'a T where T: 'a { return x; }\nfn none(x: &i32) &i32 { return x; }\n";
    let c = h::parse_ast(src);
    assert(c.errors == 0, "lifetime syntax parses");
    assert(c.ast.at_const(c.ast.root).as_data.program.items.len == 4, "lifetimes: expected 4 items");

    // Struct Ref<'a>: the lifetime lands in `lifetimes`, NOT in `generics`.
    let agg = unsafe item_ext(&c.ast, 0).aggregate;
    let agg_lts = c.ast.lifetimes_of(item_id(&c.ast, 0));
    assert(agg_lts.len == 1, "struct lifetime param recorded");
    assert(agg.generics.len == 0, "struct lifetime is NOT a generic param (erasure is structural)");
    assert(unsafe c.ast.ext(unsafe c.ast.list(agg_lts)[0]).generic_param.is_lifetime, "param flagged is_lifetime");

    // The field's `&'a i32` carries the annotation on the reference type node.
    let fields = agg.members;
    let fty = c.ast.at_const(unsafe c.ast.list(fields)[0]).as_data.field.ty;
    assert(c.ast.at_const(fty).kind == NodeKind::NODE_REFERENCE_TYPE, "field is a reference type");
    assert(c.ast.at_const(fty).as_data.indirect_type.lifetime != NODE_NONE, "&'a T records its lifetime");

    // fn borrow<'a>(..) -> &'a i32
    let f1 = item_ext(&c.ast, 1).function;
    assert(c.ast.lifetimes_of(item_id(&c.ast, 1)).len == 1, "fn lifetime param recorded");
    assert(f1.generics.len == 0, "fn lifetime is not a generic param");

    // fn two<'a, 'b: 'a, T>: two lifetimes (one with an outlives bound) + one real type param
    let f2 = item_ext(&c.ast, 2).function;
    let f2_lts = c.ast.lifetimes_of(item_id(&c.ast, 2));
    assert(f2_lts.len == 2, "two lifetime params");
    assert(f2.generics.len == 1, "T stays the only generic param");
    assert(c.ast.ext(unsafe c.ast.list(f2_lts)[1]).generic_param.bounds.len == 1, "'b: 'a outlives bound recorded");
    assert(f2.where_clause.len == 1, "where T: 'a recorded");

    // An elided reference keeps lifetime == NODE_NONE.
    let f3 = item_ext(&c.ast, 3).function;
    let p0 = c.ast.at_const(unsafe c.ast.list(f3.params)[0]).as_data.parameter.ty;
    assert(c.ast.at_const(p0).as_data.indirect_type.lifetime == NODE_NONE, "elided reference has no lifetime");

    // Lifetime ARGUMENTS at a use site, and lifetimes-before-types is enforced.
    assert(
        !h::parse_has_error(
            "struct S<'a> { pub p: &'a i32 }\nfn f() i32 { let v = 1; let s = S::<'a> { p: &v }; return *s.p; }\n",
        ),
        "lifetime argument parses",
    );
    h::expect_err_msg(
        "lifetime params must precede type params",
        "fn f<T, 'a>(x: &'a T) {}\n",
        "lifetime parameters must come before type parameters",
    );
}

// Slice lifetime sugar: `[]'a T` / `[]'a mut T` put the lifetime right after `[]`, one `Label`
// check as after `&`; `[]T` stays elided.
@test
fn slice_lifetimes() {
    let c = h::parse_ast("fn f<'a>(x: []'a u8, y: []'a mut u8, z: []u8) []'static str<'static> { return z; }\n");
    assert(c.errors == 0, "slice lifetimes parse");
    let fnd = item_ext(&c.ast, 0).function;
    let x = c.ast.at_const(c.ast.at_const(unsafe c.ast.list(fnd.params)[0]).as_data.parameter.ty);
    assert(x.kind == NodeKind::NODE_SLICE_TYPE, "`[]'a T` is a slice type");
    assert(x.as_data.indirect_type.lifetime != NODE_NONE, "`[]'a T` records its lifetime");
    assert(unsafe x.as_data.indirect_type.qualifier == TypeQualifier::TYPE_QUAL_NONE, "`[]'a T` is shared");
    let y = c.ast.at_const(c.ast.at_const(unsafe c.ast.list(fnd.params)[1]).as_data.parameter.ty);
    assert(y.as_data.indirect_type.lifetime != NODE_NONE, "`[]'a mut T` records its lifetime");
    assert(unsafe y.as_data.indirect_type.qualifier == TypeQualifier::TYPE_QUAL_MUT, "`[]'a mut T` is mutable");
    let z = c.ast.at_const(c.ast.at_const(unsafe c.ast.list(fnd.params)[2]).as_data.parameter.ty);
    assert(z.as_data.indirect_type.lifetime == NODE_NONE, "`[]T` is elided");
    h::expect_err_msg("the lifetime precedes `mut`", "fn f(x: []mut 'a u8) {}\n", "expected type");
}

// The grammar batch: a higher-ranked bound `for<'a>` and a lifetime-parameterised associated type.
// Both store their lifetimes in the same side table as a declared `<'a>`, and both wrap them in
// NODE_GENERIC_PARAM so every consumer (side table, checker, formatter) sees one shape.
@test
fn hrtb_and_gat() {
    let src = "fn apply<F: for<'a> fn(&'a i32) i32>(f: F) i32 { return 0; }\ninterface Lend { type Item<'a>; }\n";
    let c = h::parse_ast(src);
    assert(c.errors == 0, "for<'a> and type Item<'a> parse");

    // The bound's lifetimes hang off the BOUND node, not the enclosing function.
    let fnd = item_ext(&c.ast, 0).function;
    let gp = unsafe c.ast.ext(unsafe c.ast.list(fnd.generics)[0]).generic_param;
    let bound = unsafe c.ast.list(gp.bounds)[0];
    let hr = c.ast.lifetimes_of(bound);
    assert(hr.len == 1, "higher-ranked lifetime recorded on the bound");
    assert(unsafe c.ast.ext(unsafe c.ast.list(hr)[0]).generic_param.is_lifetime, "hrtb param flagged is_lifetime");
    assert(c.ast.lifetimes_of(item_id(&c.ast, 0)).len == 0, "the function itself declares no lifetime");

    // The associated type carries its own lifetime param.
    let items = item_ext(&c.ast, 1).interface_def.items;
    let assoc = unsafe c.ast.list(items)[0];
    assert(c.ast.at_const(assoc).kind == NodeKind::NODE_TYPE_ALIAS, "assoc type is a type alias");
    assert(c.ast.lifetimes_of(assoc).len == 1, "GAT lifetime param recorded");
}

// Parser diagnostics by message: each snippet stops at the parse stage with the named first error.
@test
fn diagnostics_by_message() {
    h::expect_err_msg(
        "derive on fn",
        "@derive(Clone)\nfn f() {}\nfn main() i32 { return 0; }\n",
        "'@derive' may only be applied to a struct, union, or enum declaration",
    );
    h::expect_err_msg(
        "no_const on a const",
        "@no_const\nconst K: i32 = 1;\nfn main() i32 { return K - 1; }\n",
        "'@no_const' may only be applied to a struct, union, enum, or function declaration",
    );
    h::expect_err_msg(
        "no_const on a const fn",
        "@no_const\nconst fn f() i32 { return 0; }\nfn main() i32 { return f(); }\n",
        "a '@no_const' function cannot be a 'const fn'",
    );
    h::expect_err_msg(
        "no_const on a const method",
        "struct S {}\nextend S {\n    @no_const\n    pub const fn f(self: &Self) i32 { return 0; }\n}\nfn main() i32 { return S {}.f(); }\n",
        "a '@no_const' function cannot be a 'const fn'",
    );
    h::expect_err_msg(
        "const fn in body",
        "fn main() i32 { const fn g() {} return 0; }\n",
        "'const fn' is only allowed at item scope",
    );
    h::expect_err_msg(
        "two timeouts",
        "import std::parallel::channel as chan;\nimport std::time as time;\nfn main() i32 { let c = chan::Channel::<i32>::bounded(1); let rx = c.receiver(); let d = time::Duration::from_millis(1); select { v = rx.recv() => {} timeout(d) => {} timeout(d) => {} } return 0; }\n",
        "'select' allows at most one 'timeout' and one 'default' arm",
    );
    h::expect_err_msg(
        "timeout arity",
        "fn main() i32 { select { timeout() => {} } return 0; }\n",
        "'timeout' takes one duration",
    );
    h::expect_err_msg(
        "reflect value",
        "struct S { @reflect(k = 1.5) pub x: i32 }\nfn main() i32 { return 0; }\n",
        "a '@reflect' value is an integer, a string, 'true', or 'false'",
    );
    h::expect_err_msg(
        "select arm binder",
        "fn main() i32 { select { (a, b) = rx.recv() => {} } return 0; }\n",
        "a 'select' arm binds a plain name",
    );
    h::expect_err_msg(
        "default binder",
        "fn main() i32 { select { x = default => {} } return 0; }\n",
        "a 'timeout' or 'default' arm binds nothing",
    );
    h::expect_err_msg(
        "designated index",
        "fn main() i32 { let a: [i32; 4] = [[0, 1] = 5]; return 0; }\n",
        "a designated element needs a single index expression",
    );
    h::expect_err_msg(
        "label target",
        "fn main() i32 { 'a: if true {} return 0; }\n",
        "a label must be followed by 'loop', 'while', 'do', or 'for'",
    );
    h::expect_err_msg("empty range", "fn main() i32 { let x = ..; return 0; }\n", "a range needs a start and/or an end");
    h::expect_err_msg(
        "parenthesized return",
        "fn f() (i32) { return 0; }\nfn main() i32 { return 0; }\n",
        "a single unnamed return type must not be parenthesized",
    );
    h::expect_err_msg(
        "one-element tuple",
        "fn f(x: (i32)) {}\nfn main() i32 { return 0; }\n",
        "a tuple type needs at least 2 elements",
    );
    h::expect_err_msg(
        "open inclusive range",
        "fn main() i32 { let x = 0..=; return 0; }\n",
        "an inclusive range '..=' needs an end",
    );
    h::expect_err_msg(
        "mixed named returns",
        "fn f() (a: i32, i32) { return 0, 0; }\nfn main() i32 { return 0; }\n",
        "either all return values are named or none",
    );
    h::expect_err_msg("ABI string", "extern 5 { }\nfn main() i32 { return 0; }\n", "expected ABI string");
    h::expect_err_msg("lifetime slot", "fn f<'a: T, T>() {}\nfn main() i32 { return 0; }\n", "expected a lifetime");
    h::expect_err_msg(
        "platform name",
        "@platform(5)\nfn f() {}\nfn main() i32 { return 0; }\n",
        "expected a platform name: windows, macos, linux, wasm, ios, or android",
    );
    h::expect_err_msg(
        "arch name",
        "@arch(5)\nfn f() {}\nfn main() i32 { return 0; }\n",
        "expected an architecture name: x86_64, aarch64, or wasm32",
    );
    h::expect_err_msg(
        "attribute after dot",
        "@fmt.5\nfn f() {}\nfn main() i32 { return 0; }\n",
        "expected an attribute name after '.'",
    );
    h::expect_err_msg(
        "attribute path",
        "@5\nfn f() {}\nfn main() i32 { return 0; }\n",
        "expected an attribute path after '@'",
    );
    h::expect_err_msg(
        "integer attribute argument",
        "@align()\nstruct S { pub x: i32 }\nfn main() i32 { return 0; }\n",
        "expected an integer argument",
    );
    h::expect_err_msg("missing expression", "fn main() i32 { let x = ; return 0; }\n", "expected expression");
    h::expect_err_msg(
        "extern item",
        "extern \"C\" { let x = 1; }\nfn main() i32 { return 0; }\n",
        "expected extern item",
    );
    h::expect_err_msg("missing identifier", "fn () {}\nfn main() i32 { return 0; }\n", "expected identifier");
    h::expect_err_msg(
        "negated pattern literal",
        "fn main() i32 { switch 1 { -x => {}, _ => {} } return 0; }\n",
        "expected literal",
    );
    h::expect_err_msg("missing pattern", "fn main() i32 { switch 1 { => 1, _ => 0 }; return 0; }\n", "expected pattern");
    h::expect_err_msg(
        "matchertext hole tail",
        "fn main() i32 { let s = M{}\"(a{1 2}b)\"; return 0; }\n",
        "expected the rest of the matchertext literal",
    );
    h::expect_err_msg("top-level item", "5\nfn main() i32 { return 0; }\n", "expected top-level item");
    h::expect_err_msg("bare let", "fn main() i32 { let x; return 0; }\n", "expected type annotation or initializer");
    h::expect_err_msg(
        "extern const value without a header",
        "extern \"C\" { const X: i32 = 1; }\nfn main() i32 { return 0; }\n",
        "a constant with a value of an 'extern \"C\"' block is checked against its C header: the block needs that header",
    );
    h::expect_err_msg(
        "lifetime order",
        "fn f<T, 'a>() {}\nfn main() i32 { return 0; }\n",
        "lifetime parameters must come before type parameters",
    );
    h::expect_err_msg(
        "empty hole",
        "fn main() i32 { let s = M{}\"(a{}b)\"; return 0; }\n",
        "matchertext interpolation hole is empty",
    );
    h::expect_err_msg(
        "nested tuple access",
        "fn main() i32 { let t = ((1, 2), 3); let x = t.0.1; return 0; }\n",
        "nested tuple access needs parentheses: write '(t.0).1'",
    );
    h::expect_err_msg(
        "field attribute",
        "struct S { @test pub x: i32 }\nfn main() i32 { return 0; }\n",
        "only '@reflect', '@ordered', '@owned', '@counter' and '@counter_lock' apply to a field declaration",
    );
    h::expect_err_msg(
        "owned off a field",
        "@owned\nfn f() {}\nfn main() i32 { return 0; }\n",
        "may only be applied to a field",
    );
    h::expect_err_msg(
        "owned on no raw pointer",
        "struct S { @owned pub x: i32 }\nfn main() i32 { return 0; }\n",
        "'@owned' applies to a raw pointer field ('*mut T' or '*const T')",
    );
    h::expect_err_msg(
        "variant attribute",
        "enum E { @test A }\nfn main() i32 { return 0; }\n",
        "only '@reflect' applies to a variant declaration",
    );
    h::expect_err_msg(
        "&const",
        "fn f(x: &const i32) {}\nfn main() i32 { return 0; }\n",
        "references use '&T' or '&mut T', not '&const T'",
    );
    h::expect_err_msg(
        "fmt attribute",
        "@fmt.foo\nfn f() {}\nfn main() i32 { return 0; }\n",
        "unknown attribute; the 'fmt' namespace supports only '@fmt.skip'",
    );
}

@test
fn tuple_let_mut_elements() {
    h::expect_err_msg(
        "tuple let element without mut stays immutable",
        "fn f() (i32, i32) { return (1, 2); }\nfn main() i32 { let (a, mut b) = f(); a += 1; b += 1; return a + b; }\n",
        "cannot assign to this expression",
    );
    h::expect_ok(
        "tuple let takes mut per element",
        "fn f() (i32, i32) { return (1, 2); }\nfn main() i32 { let (_, mut x) = f(); x += 10; let (mut a, b) = f(); a += b; return x + a - 15; }\n",
    );
}

// A method's turbofish stays on its member (`x.m::<A, B>`), so the call keeps the member callee of a
// method call; a path's turbofish wraps the path in a specialization.
@test
fn method_turbofish_shape() {
    let src = "fn f(x: X) { x.m::<'static, u8, i32>(1); X::m::<u8>(&x, 1); }\n";
    let c = h::parse_ast(src);
    assert(c.errors == 0, "method turbofish parses");
    let c0 = h::nth_kind(&c.ast, NodeKind::NODE_CALL, 0);
    let m0 = c.ast.at_const(c.ast.at_const(c0).as_data.call.callee);
    assert(m0.kind == NodeKind::NODE_MEMBER && !unsafe m0.as_data.member.path, "a method call's callee is its member");
    assert(m0.as_data.member.targs.len == 3, "the member holds the turbofish, its lifetime included");
    let c1 = h::nth_kind(&c.ast, NodeKind::NODE_CALL, 1);
    let s1 = c.ast.at_const(c.ast.at_const(c1).as_data.call.callee);
    assert(s1.kind == NodeKind::NODE_GENERIC_SPECIALIZATION, "a path's turbofish wraps the path");
    assert(s1.as_data.specialization.types.len == 1, "the specialization holds the path's turbofish");
}
